"""Verify the public theorem names and reported dependencies for the binary pencil."""
import re
import sys
from pathlib import Path


PREFIX = "Extensions.BinaryPencil."
DECLARATIONS = {
    "skew_det_isSquare": "A finite skew-symmetric matrix over a characteristic-zero field has square determinant.",
    "skew_symmetrize": "Descent of the determinant criterion over an integrally closed domain.",
    "tensor_square": "The two-variable Kronecker pencil with a nonsingular cross form.",
    "polynomial_square": "Square identity for two matrices of independent commuting variables.",
    "A_hermitian": "The order-eight diagonal marker is Hermitian.",
    "B_hermitian": "The order-eight edge marker is Hermitian.",
    "example_square": "The order-eight pair satisfies the universal polynomial identity.",
    "example_generates": "The same pair generates the full complex matrix algebra.",
    "size_eight": "Existence of such a Hermitian generating pair in dimension eight."
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(text):
    seen = set()
    required = {PREFIX+s for s in DECLARATIONS}
    for name, items in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        actual = {v.strip() for v in items.split(",") if v.strip()}
        if name in seen or not actual <= ALLOWED:
            raise ValueError((name, actual))
        seen.add(name)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in seen:
            raise ValueError(name)
        seen.add(name)
    if required != seen:
        raise ValueError(sorted(required ^ seen))
    return sorted(seen)


if __name__ == "__main__":
    names = audit(Path(sys.argv[1]).read_text(encoding="utf-8"))
    print("Dependency audit passed on all nine binary pencil theorems")
    for result in names:
        print(result)
