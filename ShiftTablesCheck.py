"""Compare the ten Lean inputs with the forest partition tables."""
from ast import literal_eval
from pathlib import Path
import re

from ShiftCheck import tables


def main():
    u, v = tables()
    source = Path(__file__).with_name('ShiftTables.lean').read_text()
    data = dict(re.findall(r"^def ([nxyzrmXYZR]) : Table := (\[.*\])$", source, re.M))
    if len(data) != 10:
        raise ValueError("expected ten tables")
    for name, poly in zip("nxyzrmXYZR", u + v):
        rows = literal_eval(data[name])
        factor = 3670016 if name in "nxyzr" else 114688
        entries = {(i, j): c for j, row in enumerate(rows)
                   for i, c in enumerate(row) if c}
        if entries != (poly * factor).as_dict():
            raise ArithmeticError(f"table mismatch at {name}")
    print("All ten ShiftTables.lean inputs match the forest counts.")


if __name__ == "__main__":
    main()
