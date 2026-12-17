# A depth-preserving extension for numerical semigroups

Let a tri-ordinarization-eligible numerical semigroup have genus $g$,
multiplicity $m$, and Frobenius number $F$. For
$2m<F\le 3m$ and $g\le 2m+2$, Lean verifies an injection that
increases the genus and multiplicity by one, sends $F$ to $F+2$,
and preserves depth and tri-ordinarization eligibility.

Fix zero, add one to each positive member through $2m$, add two to
each larger member, and include $2m+2$. The gaps are the old gaps
moved by the same index map together with the new gap 1. The new
multiplicity recovers $m$, and each old membership is read at its
mapped index.

Two positive members in the lower interval have original sum at least
$2m$. When the sum is $2m$, their new sum is the included value
$2m+2$. Larger lower-interval sums increase by two and belong to the
image of the original sum. A sum of positive members involving a shifted upper-interval
member or the included value exceeds $F+2$. The argument also
applies after the third-gap swap. The cutoffs $g-2$ and $g-1$
lie below the new included value.

The image satisfies $F'>2m'$. The simple positive shift for
$F<2m$ has $F'<2m'$, so these images are disjoint.
The bounds above leave other semigroups untreated, and fixed-depth
monotonicity for all genera remains open here.

## Replay

With the topic's pinned Lean 4.35.0 environment prepared, run from the
repository root.

~~~sh
topic="$(pwd)"
audit="$(mktemp -d)"
cd lean/environment
lake env lean --root="$topic" -o "$audit/Target.olean" \
  "$topic/lean/targets/proposition/Target.lean"
lake env sh -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  exec lean --root="$2" "$2/research/tri-ordinarization-expansion/Expansion.lean"
' replay "$audit" "$topic"
cd "$topic"
python3 research/tri-ordinarization-expansion/replay.py 17
~~~

The Lean audit lists propext, Classical.choice, and Quot.sound
for both expand_eligible and expand_injective. The direct
additive-closure replay visited 19,815 semigroups through genus 17
and verified 9,184 distinct eligible images.

At genus 5 the gap set $\{1,2,4,5,7\}$ has $m=3$, $F=7$, and
depth 1. The simple positive shift produces
$\{1,2,3,5,6,8\}$ as gaps, but 4 is a member and $4+4=8$.
The new shift gives $\{1,2,3,5,6,9\}$ as gaps. Its only positive
sum at most 9 is $4+4=8$. The third-gap swap removes 4 and adds 5,
so its positive sums all exceed 9.

This contribution was developed in Codex using GPT-6 and is shared
under CC BY 4.0.

[Paper, Question 8.1](https://arxiv.org/pdf/2612.26281v1#page=18) · [Positive-shift proof and earlier census](https://github.com/lean4human/L4H-20261217-201401-B9AF-SerradillaMerineroTriOrdinarizationMonotonicity/issues/2)
