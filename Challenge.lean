/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- Definitions from Formal Conjectures, adapted here with Mathlib imports only.
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Log
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

@[expose] public section
namespace Finset

variable {α : Type*} [Add α] [DecidableEq α]

/--
The restricted sumset of a set $S$, denoted $S \hat{+} S$, is the set
$\lbrace s_1 + s_2 : s_1, s_2 \in S, s_1 \neq s_2 \rbrace$.
-/
def restrictedSumset (S : Finset α) : Finset α :=
  S.offDiag.image (fun p => p.1 + p.2)

end Finset

open Finset
namespace Green25

/--
For which values of $k$ is the following true: whenever we partition $[N] =
A_1 \cup \dots \cup A_k$,
$\left|\bigcup^k_{i=1} (A_i \hat{+} A_i)\right| \geq \frac{1}{10} N$?
-/
def Property25 (k N : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ N ∧
  ∀ P : Finpartition (Icc 1 N), #P.parts = k →
  10 * #(P.parts.biUnion Finset.restrictedSumset) ≥ N

/--
Write $L=\lfloor\log_2 N\rfloor$ and $t=\lfloor\log_2 L\rfloor$. For $L\ge 2^{40}$,
there is a cutoff $2^b \le N$ with $b^3 \le 512 L^2 t$. For every $2^b \le k \le N$,
some partition into $k$ parts has fewer than $N/10$ distinct restricted sums.
-/
theorem green_25.variants.upper_subpower (N : ℕ) (h : 2 ^ 40 ≤ Nat.log 2 N) :
    let L := Nat.log 2 N
    let t := Nat.log 2 L
    ∃ b : ℕ, b ^ 3 ≤ 512 * L ^ 2 * t ∧ 2 ^ b ≤ N ∧
      ∀ k : ℕ, 2 ^ b ≤ k → k ≤ N → ¬ Property25 k N := by
  sorry

end Green25
