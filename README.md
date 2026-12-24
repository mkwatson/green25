# A subpower upper bound for Green's Problem 25

Partition $\{1,\ldots,N\}$ into $k$ nonempty classes and let $U$ consist of the sums of two distinct elements of a common class. Write $K(N)$ for the least $k$ admitting a partition with $10|U|<N$.

Put $L=\lfloor\log_2 N\rfloor$ and $t=\lfloor\log_2 L\rfloor$. For $L\ge2^{40}$ we prove
$$
K(N)\le 2^{8L^{2/3}t^{1/3}}.
$$
More precisely, some integer $b\ge0$ satisfies $b^3\le512L^2t$ and $2^b\le N$, and every $2^b\le k\le N$ admits such a partition into exactly $k$ classes.

The [paper](GREEN25.pdf) also gives a lower bound and a power saving for larger palettes. The comparison with Raghavan uses an external theorem. The order of growth of $K(N)$ remains open. An [earlier note](NOTE.md) gives the first version of the covering argument.

## Verification

With Lean and Mathlib 4.35.0, run

```sh
lake exe cache get
lake build
lake env leanchecker -v Transfer Solution
```

[Solution](Solution.lean) proves `Green25.green_25.variants.upper_subpower` independently of the single placeholder in `Challenge.lean`. Only this finite upper bound enters the comparison. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Credits and license

Mark Watson directed the work. OpenAI Codex developed the argument and Lean proofs with automated checks. No independent peer review is claimed.

Original material is [MIT licensed](LICENSE). The Formal Conjectures definitions in Property and Challenge retain their Apache 2.0 notices. The [Roth formalization](Transfer/Roth/SOURCES.md) adapts work by Samuel Schlesinger and Christian Reitwiessner under [Apache 2.0](Transfer/Roth/LICENSE).
