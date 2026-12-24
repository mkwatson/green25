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

-- Adapted from google-deepmind/formal-conjectures at ca3d298ab9e94dbd5ad36bbfc6a761b63f136201.
-- The imports are local. The two definitions below are unchanged.
public import Transfer.Partition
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

/-- The earlier construction used a specialization to naturals. -/
lemma sum_eq {s : Finset ℕ} (P : Finpartition s) :
    P.parts.biUnion Finset.restrictedSumset = Transfer.sums P := rfl

/-- Delete the diagonal entries which have an off-diagonal witness, in any class.
The remaining entries in a fixed row give a progression-free set. -/
theorem deletion {s : Finset ℕ} (P : Finpartition s) (A : Finset ℕ) (hA : A ∈ P.parts) :
    ThreeAPFree (↑(A.filter fun x => x + x ∉ Transfer.sums P) : Set ℕ) := by
  intro x hx y hy z hz h
  obtain ⟨hx', _⟩ := mem_filter.mp hx
  obtain ⟨_, hy'⟩ := mem_filter.mp hy
  obtain ⟨hz', _⟩ := mem_filter.mp hz
  by_contra hn
  have hne : x ≠ z := by omega
  exact hy' (mem_biUnion.mpr ⟨A, hA, mem_image.mpr
    ⟨(x, z), mem_offDiag.mpr ⟨hx', hz', hne⟩, h⟩⟩)

/-- Xie and Huang's count with the actual Roth number of each class. -/
theorem count {s : Finset ℕ} (P : Finpartition s) :
    #s ≤ #(Transfer.sums P) + ∑ A ∈ P.parts, addRothNumber A := by
  let U := Transfer.sums P
  let F := fun A : Finset ℕ => A.filter fun x => x + x ∉ U
  let D := s.filter fun x => x + x ∈ U
  have hd : #D ≤ #U := by
    have hi : Set.InjOn (fun x : ℕ => x + x) D := by intro x _ y _ h; dsimp at h; omega
    rw [← card_image_iff.mpr hi]
    exact card_le_card (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hx).2)
  have hb : F s ⊆ P.parts.biUnion F := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    obtain ⟨A, hA, hx⟩ := P.exists_mem hx
    exact mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨hx, hn⟩⟩
  have hc : #D + #(F s) = #s := card_filter_add_card_filter_not _
  exact hc.ge.trans (Nat.add_le_add hd ((card_le_card hb).trans
    (card_biUnion_le.trans (sum_le_sum fun A hA =>
      (deletion P A hA).le_addRothNumber (filter_subset _ _)))))

theorem roth {N : ℕ} (P : Finpartition (Icc 1 N)) :
    N ≤ #(P.parts.biUnion Finset.restrictedSumset) + #P.parts * rothNumberNat N := by
  have h : addRothNumber (Icc 1 N) = rothNumberNat N := by
    rw [← Ico_add_one_right_eq_Icc, addRothNumber_Ico]
    simp
  have h' := count P
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h'
  apply h'.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _A ∈ P.parts, addRothNumber (Icc 1 N) :=
      sum_le_sum fun _ hA => addRothNumber.mono (P.subset hA)
    _ = _ := by simp [h]

end Green25
