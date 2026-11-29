"""Enumerate all normalized quantifiers on one to four named individuals."""
from itertools import permutations


def transpose(scope, perm):
    return sum(1 << perm[i] for i in range(len(perm)) if scope & (1 << i))


def check_tables(n):
    top = (1 << n) - 1
    scopes = range(top + 1)
    permutations_of_scopes = [
        [transpose(x, perm) for x in scopes] for perm in permutations(range(n))
    ]
    survivors = set()
    neutral = set()
    total = 1 << (top - 1)
    for middle in range(total):
        # The empty scope is false and the full scope is true.
        table = (1 << top) | (middle << 1)
        q = [(table >> x) & 1 for x in scopes]
        if any(q[x & y] != (q[x] & q[y]) for x in scopes for y in scopes):
            continue
        core = sum(1 << i for i in range(n) if not q[top ^ (1 << i)])
        assert core and all(q[x] == (x & core == core) for x in scopes)
        assert core not in survivors
        survivors.add(core)
        if all(all(q[j] == q[x] for x, j in enumerate(p)) for p in permutations_of_scopes):
            neutral.add(core)
    assert survivors == set(range(1, top + 1))
    assert neutral == {top}
    print(f"{n:>4} {total:>12} {len(survivors):>18} {len(neutral):>12}")


if __name__ == "__main__":
    print("size   normalized   meet-preserving    invariant")
    for size in range(1, 5):
        check_tables(size)
