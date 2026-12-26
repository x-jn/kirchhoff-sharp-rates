#!/usr/bin/env python3
"""Create a deterministic manuscript-only archive from the paper directory."""
from pathlib import Path
import hashlib
import re
import stat
import zipfile


def sources():
    root = Path(__file__).resolve().parents[1] / "paper"
    main = "rates.tex"
    inputs = re.findall(r"^\\input\{(sections/[a-z]+)\}\s*$",
                        (root / main).read_text(encoding="utf-8"), re.M)
    assert inputs and len(inputs) == len(set(inputs))
    names = [main, *(s + ".tex" for s in sorted(inputs))]
    assert set(root.rglob("*.tex")) == {root / s for s in names}
    for name in names:
        file = root / name
        if file.is_symlink() or not file.is_file() or root.resolve() not in file.resolve().parents:
            raise ValueError(f"Unexpected manuscript path: {name}")
        yield name, file.read_bytes()


def main():
    dest = Path("rates-hexagon.zip")
    data = dict(sources())
    with zipfile.ZipFile(dest, "w") as out:
        for name, body in data.items():
            member = zipfile.ZipInfo(name)
            member.create_system = 3
            member.external_attr = (stat.S_IFREG | 0o644) << 16
            out.writestr(member, body, zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(dest) as check:
        assert check.namelist() == list(data)
        assert all(check.read(k) == v for k, v in data.items())
    print(dest, len(data), "TeX files")
    print("SHA-256", hashlib.sha256(dest.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
