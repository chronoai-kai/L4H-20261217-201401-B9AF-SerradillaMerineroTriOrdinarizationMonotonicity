from argparse import ArgumentParser
from time import monotonic


def closed(gaps):
    for gap in gaps:
        for a in range(1, gap // 2 + 1):
            if a not in gaps and gap - a not in gaps:
                return False
    return True


def eligible_depth(gaps):
    g = len(gaps)
    if g < 3:
        return 0
    m = next(n for n in range(1, g + 2) if n not in gaps)
    if m > g - 2:
        return 0
    third = sorted(gaps)[-3]
    if not closed(gaps - {third} | {m}):
        return 0
    return sum(n not in gaps for n in range(1, g - 1))


def semigroups(gaps, remaining):
    yield gaps
    if remaining == 0:
        return
    largest = max(gaps, default=0)
    m = next(n for n in range(1, len(gaps) + 2) if n not in gaps)
    for added in range(largest + 1, largest + m + 1):
        candidate = gaps | {added}
        if closed(candidate):
            yield from semigroups(candidate, remaining - 1)


def lift(gaps, m):
    return {1} | {n + (1 if n <= 2 * m else 2) for n in gaps}


def replay(limit):
    visited = verified = 0
    images = set()
    first_failure = None
    first_new = None
    first_cutoff = None
    for gaps in sorted(semigroups(frozenset(), limit), key=lambda s: (len(s), sorted(s))):
        visited += 1
        depth = eligible_depth(gaps)
        if not depth:
            continue
        g, f = len(gaps), max(gaps)
        m = next(n for n in range(1, g + 1) if n not in gaps)
        if not 2 * m < f <= 3 * m:
            continue
        image = lift(gaps, m)
        if g > 2 * m + 2:
            if first_cutoff is None and eligible_depth(image) != depth:
                first_cutoff = (sorted(gaps), depth, eligible_depth(image))
            continue
        assert len(image) == g + 1 and max(image) == f + 2
        assert closed(image) and eligible_depth(image) == depth
        assert frozenset(image) not in images
        images.add(frozenset(image))
        assert next(n for n in range(1, g + 2) if n not in image) == m + 1
        verified += 1
        old = {1} | {n + 1 for n in gaps}
        if first_new is None:
            first_new = (sorted(gaps), sorted(image), m, f, depth)
        if first_failure is None and not closed(old):
            first_failure = (sorted(gaps), sorted(old), sorted(image), m, f, depth)
    print(f"Reached the genus {limit} boundary after visiting {visited} semigroups.")
    print(f"Verified {verified} distinct eligible images.")
    print(f"First tested source, image, m, F, depth = {first_new}.")
    print(f"First failed simple shift, repaired by the new shift = {first_failure}.")
    print(f"First depth change above the cutoff = {first_cutoff}.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("max_genus", type=int)
    args = parser.parse_args()
    start = monotonic()
    try:
        replay(args.max_genus)
    finally:
        print(f"Elapsed replay time: {monotonic() - start:.3f} s.")
