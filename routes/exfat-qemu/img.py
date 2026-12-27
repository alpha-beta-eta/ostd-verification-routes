"""Make the exFAT images. Usage: img.py <outdir>; needs mkfs.exfat 1.3.x."""
import struct, subprocess, sys
from pathlib import Path

out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)

def mkfs(name, size, *args):
    p = out / name; p.unlink(missing_ok=True)
    with open(p, "wb") as f: f.truncate(size)
    subprocess.run(["mkfs.exfat", *args, str(p)], check=True, stdout=subprocess.DEVNULL)
    return p

def layout(b):
    fo, fl, co, cc, rc = struct.unpack_from("<IIIII", b, 80)
    ss = 1 << b[108]
    return dict(fat=fo * ss, fatlen=fl * ss, data=co * ss, clusters=cc, root=rc, cs=ss << b[109], ss=ss)

def boot_checksum(b, ss):
    for base in (0, 12 * ss):
        s = 0
        for i in range(11 * ss):
            if i in (106, 107, 112): continue
            s = ((s << 31 | s >> 1) + b[base + i]) & 0xFFFFFFFF
        b[base + 11 * ss: base + 12 * ss] = struct.pack("<I", s) * (ss // 4)

def move_fat(p, sector):
    """Move the FAT so that it ends exactly where the data area starts."""
    b = bytearray(p.read_bytes()); l = layout(b)
    fat = b[l["fat"]: l["fat"] + l["fatlen"]]
    b[l["fat"]: l["fat"] + l["fatlen"]] = bytes(l["fatlen"])
    b[sector * l["ss"]: sector * l["ss"] + l["fatlen"]] = fat
    for base in (0, 12 * l["ss"]): struct.pack_into("<I", b, base + 80, sector)
    boot_checksum(b, l["ss"]); p.write_bytes(b); n = layout(b)
    assert n["fat"] + n["fatlen"] == n["data"] and n["data"] % 4096 == 0

def edit_first_file(p, change):
    """Apply `change(b, i)` to the first file's entry set at offset i; fix its checksum."""
    b = bytearray(p.read_bytes()); l = layout(b)
    root = l["data"] + (l["root"] - 2) * l["cs"]
    i = next(o for o in range(root, root + l["cs"], 32) if b[o] == 0x85)
    n = 32 * (1 + b[i + 1]); assert b[i + 32] == 0xC0
    change(b, i); s = 0
    for k in range(n):
        if k in (2, 3): continue
        s = ((s << 15 | s >> 1) + b[i + k]) & 0xFFFF
    struct.pack_into("<H", b, i + 2, s); p.write_bytes(b)

def craft_start(p, start):
    """Point the file's stream entry at `start`, using the FAT."""
    def change(b, i): b[i + 33] = 1; struct.pack_into("<I", b, i + 32 + 20, start)
    edit_first_file(p, change)

def craft_tz(p):
    """Mark the modification time as local time in UTC+8 (32 quarter hours)."""
    def change(b, i): assert b[i + 23] == 0x80; b[i + 23] = 0x80 | 32
    edit_first_file(p, change)

if __name__ == "__main__":
    mkfs("default.img", 6 << 20)
    mkfs("small.img", 4 << 20)
    move_fat(mkfs("mirror.img", 1 << 20, "-b", "4K", "-c", "4K"), 30)
    mkfs("b512.img", 1 << 20, "-b", "512", "-c", "4K")
    for f in sorted(out.glob("*.img")): print(f.name, layout(f.read_bytes()[:512]))
