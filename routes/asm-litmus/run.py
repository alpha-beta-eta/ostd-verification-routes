#!/usr/bin/env python3
# 运行全部测试并核对结果. 用法见 README.md, 一般经 run.sh 调用.
import concurrent.futures as cf, hashlib, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.environ["HERDLIB"]
HERD = os.environ.get("HERD", "herd7")
JOBS = int(os.environ.get("N", "6"))
HERD_VERSION = "7.58, Rev: exported"
# libdir 下全部 .cat 文件按文件名排序后连在一起的 sha256
CAT_SHA256 = "597c883020f983d44381cead5a81cf70fce588af0d207a07dc122b48880c1dfb"
# 这个 flag 只是说模型把 ISH, OSH, SY 看成同一个域, README 中已说明
KNOWN_FLAGS = {"Assuming-common-inner-shareable-domain"}


def cat_digest():
    h = hashlib.sha256()
    for f in sorted(f for f in os.listdir(LIB) if f.endswith(".cat")):
        h.update(open(os.path.join(LIB, f), "rb").read())
    return h.hexdigest()


def herd(path, case):
    cmd = [HERD, "-set-libdir", LIB]
    if "variant" in case:
        cmd += ["-variant", case["variant"]]
    if "model" in case:
        cmd += ["-model", case["model"]]
    try:
        r = subprocess.run(cmd + [path], capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        return {"verdict": "Timeout", "states": [], "flags": [], "msg": ""}
    return parse(r.stdout, r.stderr)


def parse(out, err):
    """把 herd 的文本输出转成结构化数据. 只在这里解析文本."""
    res = {"verdict": None, "states": [], "flags": [], "msg": err.strip()}
    lines = out.splitlines()
    for i, l in enumerate(lines):
        if m := re.fullmatch(r"States (\d+)", l):
            for s in lines[i + 1 : i + 1 + int(m[1])]:
                res["states"].append({a.strip() for a in s.split(";") if a.strip()})
        elif m := re.fullmatch(r"Flag (.+)", l):
            res["flags"].append(m[1])
        elif m := re.fullmatch(r"Observation \S+ (Never|Sometimes|Always) \d+ \d+", l):
            res["verdict"] = m[1]
    if res["verdict"] is None:
        res["verdict"] = "Rejected"
    elif "*undef*" in res["flags"]:
        res["verdict"] = "Undefined"
    return res


def atoms(path):
    """exists (a /\\ b /\\ c) 中的各个等式."""
    cond = [l for l in open(path, encoding="utf-8") if l.startswith("exists ")]
    assert len(cond) == 1, path
    body = cond[0][len("exists ") :].strip()
    assert body[0] == "(" and body[-1] == ")", path
    return [re.sub(r"^(\w+)=", r"[\1]=", a.strip()) for a in body[1:-1].split("/\\")]


def check(case):
    path = os.path.join(HERE, case["dir"], case["test"] + ".litmus")
    t = time.time()
    r = herd(path, case)
    bad = []
    if r["verdict"] != case["expect"]:
        bad.append(f"应为 {case['expect']}, 实为 {r['verdict']} {r['msg']}")
    for f in r["flags"]:
        if f not in KNOWN_FLAGS and not (f == "*undef*" and case["expect"] == "Undefined"):
            bad.append(f"未知的 flag {f}")
    # Never 不能是空的: 去掉最后一个等式 (读到旧值) 之后, 其余条件要能同时成立
    if case["expect"] == "Never" and r["verdict"] == "Never" and case["dir"] == "tests":
        pre = set(atoms(path)[:-1])
        if not any(pre <= s for s in r["states"]):
            bad.append("前提从未成立, Never 是空的")
    return {**case, "verdict": r["verdict"], "seconds": round(time.time() - t, 1), "bad": bad}


def check_anchors():
    """核对引用: 固定提交的那一行应与登记的原文相同."""
    ast = os.path.expanduser(os.environ.get("ASTERINAS", "~/routes/asterinas"))
    if not os.path.isdir(ast):
        print(f"没有 {ast}, 跳过引用核对")
        return []
    head = subprocess.run(["git", "-C", ast, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if not head.startswith("2912c5390"):
        return [f"asterinas 在 {head}, 应为 2912c5390"]
    bad = []
    anchors = json.load(open(os.path.join(HERE, "anchors.json"), encoding="utf-8"))
    for f, n, text in anchors:
        got = open(os.path.join(ast, f), encoding="utf-8").read().splitlines()[n - 1].strip()
        if got != text:
            bad.append(f"{f}:{n} 是 {got!r}")
    print(f"{len(anchors)} 处引用, {len(bad)} 处不符")
    return bad


def main():
    v = subprocess.run([HERD, "-version"], capture_output=True, text=True).stdout.strip()
    if v != HERD_VERSION:
        sys.exit(f"herd7 版本是 {v}, 只认得 {HERD_VERSION}")
    if cat_digest() != CAT_SHA256:
        sys.exit(f"模型文件与登记的不同: {cat_digest()}")
    cases = [{**c, "dir": "tests"} for c in json.load(open(os.path.join(HERE, "cases.json"), encoding="utf-8"))]
    cases += [{**c, "dir": "probes"} for c in json.load(open(os.path.join(HERE, "probes.json"), encoding="utf-8"))]
    for d in ("tests", "probes"):
        files = {f[:-7] for f in os.listdir(os.path.join(HERE, d)) if f.endswith(".litmus")}
        listed = {c["test"] for c in cases if c["dir"] == d}
        if files != listed:
            sys.exit(f"{d}/ 与清单不一致: {sorted(files ^ listed)}")
    t = time.time()
    with cf.ThreadPoolExecutor(JOBS) as ex:
        results = list(ex.map(check, cases))
    for r in results:
        print("ok  " if not r["bad"] else "FAIL", f"{r['verdict']:<10}{r['seconds']:>6}s", r["dir"] + "/" + r["test"], *r["bad"])
    # 每组至少有一个测试允许不希望的结果, 又至少有一个禁止它, 说明测试有鉴别力
    fails = [r for r in results if r["bad"]]
    for a in check_anchors():
        fails.append(a)
        print("FAIL", a)
    for g in sorted({c["group"] for c in cases if c["dir"] == "tests"}):
        vs = {r["verdict"] for r in results if r.get("group") == g}
        if "Never" not in vs or not vs & {"Sometimes", "Undefined"}:
            fails.append(g)
            print("FAIL", g, "没有鉴别力")
    print(f"{len(results)} 个测试, {len(fails)} 个不符, {time.time() - t:.0f} 秒, herd7 {v}")
    sys.exit(1 if fails else 0)


main()
