# A subpower upper bound for Green's Problem 25

Partition $\{1,\ldots,N\}$ into $k$ nonempty classes. Let $U$ consist of the sums of two **distinct** elements of the same class. The first $k$ for which some partition has $10|U|<N$ is $K(N)$.

**PROVED in Lean.** Put $L=\lfloor\log_2 N\rfloor$ and $t=\lfloor\log_2 L\rfloor$. If $L\ge 2^{40}$, some integer $b\ge 0$ satisfies

$$
b^3\le 512L^2t,\qquad 2^b\le N.
$$

For every $k$ from $2^b$ through $N$ there is a partition into exactly $k$ classes with $10|U|<N$. In particular,

$$
K(N)\le 2^{8L^{2/3}t^{1/3}}.
$$

The growth rate of $K(N)$ remains open. The [paper](GREEN25.pdf) also treats a lower bound, the cost of varying the scales and a power saving for larger palettes. The comparison with Raghavan's preprint uses an external result and is outside the formal claim.

## Reading the proof

The construction groups integers by block and digit parity. Two distinct integers in one class have an integral digit midpoint. A covering argument on successive distance ranges confines these midpoints to a small common set. Splitting classes then gives every admissible count above the cutoff.

* [Challenge](Challenge.lean) states the finite result using the [Formal Conjectures predicate](https://github.com/google-deepmind/formal-conjectures/blob/ca3d298ab9e94dbd5ad36bbfc6a761b63f136201/FormalConjectures/GreensOpenProblems/25.lean). Its single placeholder is intentional. [Solution](Solution.lean) proves the same statement as `Green25.green_25.variants.upper_subpower`.
* [Upper](Transfer/Upper.lean) proves the stronger count with an extra factor $2^{\lfloor t/64\rfloor}$ on the left. [First](Transfer/First.lean) defines $K$ and proves the cubed logarithmic inequality `Green25.upper_K`.
* [Shells](Transfer/Green25Shell.lean) and [variable scales](Transfer/Threshold.lean) give the earlier constructions `Transfer.Shell.green25` and `Transfer.Scale.green25_all`.
* [Answers](Transfer/Answers.lean) also proves the qualitative upper statement with this project's own witness. The comparison uses the separate finite variant above.

## Checking the result

Lean and Mathlib are pinned to 4.35.0. From the project root on a Lean build host, run

```sh
lake exe cache get
lake build
lake env leanchecker -v Solution
```

[Comparator configuration](comparator.json) selects only the upper variant. The Solution imports the proof directly and has no dependency on the Challenge. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

## Credits

Mark Watson directed the work. OpenAI Codex developed the argument and Lean proofs with automated checks. No independent peer review is claimed. See [formalization.yaml](formalization.yaml) for sources and scope.

Original material is under the [MIT license](LICENSE). The Formal Conjectures definitions in [Property](Transfer/Property.lean) and [Challenge](Challenge.lean) retain their Apache 2.0 notices. The [Roth formalization](Transfer/Roth/SOURCES.md) includes adapted work by Samuel Schlesinger and Christian Reitwiessner. The [Apache 2.0 text](Transfer/Roth/LICENSE) applies to those third-party materials.
