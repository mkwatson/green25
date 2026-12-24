module
public import Transfer.Cluster
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The harmonic cost of exhausting one scale. -/
@[expose] public section
open Finset Real
namespace Transfer.Shell
noncomputable section
variable {d : ℕ} {X : Type} {r δ : ℝ}

lemma pay {u v a t P B : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) (hp : 0 < P) (hb : 0 < B)
    (he : u = v + a) (ht : 0 ≤ t)
    (hs : 1 / (4 * P) * (u - u / 2) + u / (4 * B) * t ≤ a) :
    1 ≤ 16 * P * (log (u + 1) - log (v + 1)) ∧ t ≤ 8 * B * (log (u + 1) - log (v + 1)) := by
  have hu' : 0 < u := by linarith
  have ha : u / (8 * P) ≤ a := by
    linarith [show 0 ≤ u / (4 * B) * t by positivity,
      show u / (8 * P) = 1 / (4 * P) * (u - u / 2) by ring]
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hcost : u / (4 * B) * t ≤ a := by
    linarith [show 0 ≤ 1 / (4 * P) * (u - u / 2) from mul_nonneg (by positivity) (by linarith)]
  have hl : a / (2 * u) ≤ log (u + 1) - log (v + 1) := by
    have hh := log_le_sub_one_of_pos (by positivity : 0 < (v + 1) / (u + 1))
    rw [log_div (by positivity) (by positivity)] at hh
    apply (div_le_div_of_nonneg_left ha'.le (by positivity : 0 < u + 1)
      (by linarith : u + 1 ≤ 2 * u)).trans
    have he' : a / (u + 1) = 1 - (v + 1) / (u + 1) := by field_simp; linarith
    linarith
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 16 * P))
    field_simp
    linarith [(div_le_iff₀ (by positivity : 0 < 8 * P)).mp ha]
  · apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 8 * B))
    field_simp at hcost ⊢
    linarith

/-- Every monochromatic pair in the distance band has all its midpoints in `T`. -/
def respects (v : X → V d) (s : ℝ) (U T : Finset X) (f : X → ℕ) :=
  ∀ x ∈ U, ∀ y ∈ U, f x = f y → s ≤ 2 * dist (v x) (v y) → dist (v x) (v y) ≤ s →
    ∀ w, v x + v y = v w + v w → w ∈ T

theorem cover [Fintype X] (v : X → V d) (hr : 0 < r) (hδ : 0 < δ) (h1 : δ ≤ 1)
    {P B : ℝ} (hp : 0 < P) (hb : 0 < B)
    (hp' : (1 + δ) ^ d ≤ P) (hb' : Fintype.card X * (innerFactor δ) ^ d ≤ B)
    (U : Finset X) :
    ∃ (k : ℕ) (T : Finset X) (f : X → ℕ),
      (∀ x ∈ U, f x < k) ∧ respects v (δ * r) U T f ∧
      k ≤ 16 * P * log (U.card + 1) ∧ T.card ≤ 8 * B * log (U.card + 1) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U = ∅
    · exact ⟨0, ∅, fun _ => 0, by simp [h], by simp [h, respects], by simp [h], by simp [h]⟩
    have hu : (1 : ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hu' : 0 < (U.card : ℝ) := by linarith
    have hα : 1 / (4 * P) * (1 + δ) ^ d ≤ 1 / 4 := by
      field_simp
      linarith
    have hβ : (U.card : ℝ) / (4 * B) * Fintype.card X * (innerFactor δ) ^ d ≤ U.card / 4 := by
      field_simp
      exact hb'
    obtain ⟨A, D, ha, hs, hc⟩ := cluster v hr hδ h1 (by positivity) (by positivity) hα hβ U
    have he : (U.card : ℝ) = #(U \ A) + (A.card : ℝ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card ha).symm
    obtain ⟨hpay, hd⟩ := pay hu (by positivity) hp hb he (by positivity) hc
    have hsub : U \ A ⊂ U := by
      refine ⟨sdiff_subset, fun ht => ?_⟩
      rw [show U \ A = U from Subset.antisymm sdiff_subset ht] at hpay
      simp at hpay
      linarith
    obtain ⟨k, T, f, hf, hok, hk, ht⟩ := ih _ hsub
    let g x := if x ∈ A then k else f x
    refine ⟨k + 1, D ∪ T, g, ?_, ?_, ?_, ?_⟩
    · intro x hx
      unfold g
      split
      · omega
      · rename_i hna
        exact (hf _ (mem_sdiff.mpr ⟨hx, hna⟩)).trans (Nat.lt_succ_self _)
    · intro x hx y hy heq hl hh w hw
      unfold g at heq
      split_ifs at heq with hx' hy' hy'
      · exact mem_union_left _ (hs x hx' y hy' hl hh w hw)
      · exact ((hf y (mem_sdiff.mpr ⟨hy, hy'⟩)).ne heq.symm).elim
      · exact ((hf x (mem_sdiff.mpr ⟨hx, hx'⟩)).ne heq).elim
      · exact mem_union_right _ (hok x (mem_sdiff.mpr ⟨hx, hx'⟩) y
          (mem_sdiff.mpr ⟨hy, hy'⟩) heq hl hh w hw)
    · push_cast
      linarith only [hpay, hk]
    · have hdt : (#(D ∪ T) : ℝ) ≤ D.card + (T.card : ℝ) := by exact_mod_cast card_union_le D T
      linarith only [hdt, hd, ht]

end

end Transfer.Shell
