"""Crafted images for the defects found here. Usage: images.py <image with one file> <outdir>"""
import struct, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent / "exfat-qemu"))
base, out = Path(sys.argv[1]).read_bytes(), Path(sys.argv[2])
sys.argv = ["img", str(out)] # img.py creates this directory on import
from img import layout, edit_first_file

l = layout(base); root = l["data"] + (l["root"] - 2) * l["cs"]
up = next(o for o in range(root, root + l["cs"], 32) if base[o] == 0x82)
M64 = 2**64 - 1

def save(name, b): (out / name).write_bytes(b)

save("ok.img", base)
for name, size in (("up_max", M64), ("up_63", 1 << 63), ("up_40", 1 << 40)): # size of the upcase table
    b = bytearray(base); struct.pack_into("<Q", b, up + 24, size); save(name + ".img", b)

def first_file(name, change):
    p = out / name; p.write_bytes(base); edit_first_file(p, change)
first_file("file_size.img", lambda b, i: struct.pack_into("<Q", b, i + 32 + 24, M64))   # DataLength
first_file("file_valid.img", lambda b, i: struct.pack_into("<Q", b, i + 32 + 8, M64))   # ValidDataLength
i = next(o for o in range(root, root + l["cs"], 32) if base[o] == 0x85); n = 32 * (1 + base[i + 1])
b = bytearray(base); assert b[i + n] < 0x80 # append a benign vendor allocation entry without clusters
b[i + n: i + n + 32] = bytes([0xE1, 0]) + bytes(range(1, 17)) + bytes(14); b[i + 1] += 1
save("vendor.img", b); edit_first_file(out / "vendor.img", lambda b, i: None) # fixes the checksum

# SectorsPerClusterShift 0xF7: 0xF7 + 9 wraps to 0 in release, so the cluster size becomes 1.
b = bytearray(base); assert l["ss"] == 512
fat, data = 24, 2048
struct.pack_into("<IIIII", b, 80, fat, 1000, data, 100000, 2); b[109] = 0xF7
for c in range(2, 34): struct.pack_into("<I", b, fat * 512 + 4 * c, c + 1 if c < 33 else 0xFFFFFFFF)
b[data * 512: data * 512 + 32] = base[up: up + 32]
save("shift.img", b)
