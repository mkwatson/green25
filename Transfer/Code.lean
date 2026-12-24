module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset

namespace Transfer

/-- Words of length `d` over an alphabet of size `m`. -/
abbrev Word (m d : ℕ) := Fin d → Fin m

variable {m d : ℕ}

/-- Hamming distance, counting the coordinates where the words differ. -/
def dist (x y : Word m d) : ℕ := #{i | x i ≠ y i}

lemma dist_symm (x y : Word m d) : dist x y = dist y x := by
  simp [dist, ne_comm]

/-- A single product weight counts every choice of the set of matching positions. -/
lemma ball [NeZero m] (x : Word m d) :
    #{y : Word m d | m * dist x y ≤ d} ≤ 4 ^ d := by
  let w := fun (i : Fin d) (b : Fin m) => if x i = b then m + 1 else 1
  have hw (i : Fin d) : ∑ b : Fin m, w i b = 2 * m := by
    have e (b : Fin m) : w i b = (if b = x i then m else 0) + 1 := by
      by_cases h : b = x i <;> simp [w, h, eq_comm]
    simp_rw [e, sum_add_distrib]
    simp [two_mul]
  let B := univ.filter fun y : Word m d => m * dist x y ≤ d
  have lower (y : Word m d) (hy : y ∈ B) :
      m ^ d ≤ 2 ^ d * ∏ i, w i (y i) := by
    have hd := (mem_filter.mp hy).2
    have ht : m ^ dist x y ≤ 2 ^ d :=
      calc
        _ ≤ (2 ^ m) ^ dist x y := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (m * dist x y) := (pow_mul ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hd
    let t := #{i | x i = y i}
    have hc : dist x y + t = d := by
      simpa [t, dist, add_comm] using
        card_filter_add_card_filter_not (s := univ) (fun i => x i = y i)
    calc
      _ = m ^ dist x y * m ^ t := by rw [← pow_add, hc]
      _ ≤ 2 ^ d * (m + 1) ^ t := Nat.mul_le_mul ht (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by simp [w, prod_ite, t]
  have hm : 0 < m := NeZero.pos m
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m ^ d by positivity)
  calc
    _ = ∑ _y ∈ B, m ^ d := by simp [B]
    _ ≤ ∑ y ∈ B, 2 ^ d * ∏ i, w i (y i) := sum_le_sum lower
    _ ≤ ∑ y : Word m d, 2 ^ d * ∏ i, w i (y i) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = 2 ^ d * ∏ i, ∑ b, w i b := by rw [← mul_sum, Fintype.prod_sum w]
    _ = _ := by simp_rw [hw]; simp [← mul_pow, ← mul_assoc]

/-- Greedy separation inside the digit cube. -/
lemma greedyBy (D : Word m d → Word m d → ℕ) (hs : ∀ x y, D x y = D y x)
    (a b K : ℕ) (bound : ∀ x : Word m d, #{y : Word m d | a * D x y ≤ b} ≤ K) :
    ∃ c : Word m d → Fin (K + 1),
      ∀ x y, c x = c y → x ≠ y → b < a * D x y := by
  let C := Fin (K + 1)
  suffices ∀ s : Finset (Word m d), ∃ c : Word m d → C,
      ∀ x ∈ s, ∀ y ∈ s, c x = c y → x ≠ y → b < a * D x y by
    obtain ⟨c, hc⟩ := this univ
    exact ⟨c, fun x y => hc x (mem_univ x) y (mem_univ y)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c, hc⟩ := ih
    let B := univ.filter fun y : Word m d => a * D x y ≤ b
    have hsmall : #(B.image c) < #(univ : Finset C) := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (bound x))
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hsmall
    have big (y : Word m d) (e : k = c y) : b < a * D x y := by
      by_contra! h
      exact hk (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, h⟩, e.symm⟩)
    have ne (y) (hy : y ∈ s) : y ≠ x := fun h => hx (h ▸ hy)
    refine ⟨fun a => if a = x then k else c a, ?_⟩
    intro a ha b hb h e
    rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · exact (e (ha'.trans hb'.symm)).elim
    · subst a
      exact big b (by simpa [ne b hb'] using h)
    · subst b
      rw [hs]
      exact big a (by simpa [ne a ha'] using h.symm)
    · exact hc a ha' b hb' (by simpa [ne a ha', ne b hb'] using h) e

lemma greedy (a b K : ℕ) (bound : ∀ x : Word m d, #{y : Word m d | a * dist x y ≤ b} ≤ K) :
    ∃ c : Word m d → Fin (K + 1),
      ∀ x y, c x = c y → x ≠ y → b < a * dist x y :=
  greedyBy dist dist_symm a b K bound

lemma code [NeZero m] (d : ℕ) :
    ∃ c : Word m d → Fin (4 ^ d + 1),
      ∀ x y, c x = c y → x ≠ y → d < m * dist x y :=
  greedy m d (4 ^ d) ball

end Transfer
