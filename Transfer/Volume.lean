module
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Selecting one centre by integrating the number of hits at three radii. -/
@[expose] public section
open Finset MeasureTheory Metric
namespace Transfer.Shell
noncomputable section

/-- Euclidean space of dimension `d`. -/
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {X : Type} (v : X → V d)

/-- Indices whose image lies in the closed ball of radius `r` about `z`. -/
def hits (U : Finset X) (r : ℝ) (z : V d) : Finset X :=
  U.filter fun a => dist z (v a) ≤ r

lemma integrate (U : Finset X) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z => (#(hits v U r z) : ℝ)) ∧
    (∫ z, (#(hits v U r z) : ℝ)) =
      U.card * (r ^ d * volume.real (ball (0 : V d) 1)) := by
  let f (a : X) := (closedBall (v a) r).indicator (fun _ => (1 : ℝ))
  have hi (a : X) (_ : a ∈ U) : Integrable (f a) := by
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have he : (fun z => (#(hits v U r z) : ℝ)) = fun z => ∑ a ∈ U, f a z := by
    funext z
    simp [hits, f, Set.indicator, mem_closedBall]
  have hv (a : X) : (∫ z, f a z) = r ^ d * volume.real (ball (0 : V d) 1) := by
    unfold f
    rw [integral_indicator_const _ measurableSet_closedBall,
      Measure.addHaar_real_closedBall _ _ hr]
    simp [V]
  rw [he]
  refine ⟨integrable_finsetSum U hi, ?_⟩
  rw [integral_finsetSum U hi]
  simp [hv]

/-- The first term pays for making points unavailable in this colour.
The second pays for all possible midpoints, including previously coloured ones. -/
theorem pick [Fintype X] (U W : Finset X) {r a b α β : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : α * W.card * a ^ d + β * (Fintype.card X) * b ^ d < U.card) :
    ∃ z : V d, α * #(hits v W (a * r) z) + β * #(hits v univ (b * r) z) <
      (#(hits v U r z) : ℝ) := by
  by_contra! he
  obtain ⟨iu, hu⟩ := integrate v U hr.le
  obtain ⟨iw, hw⟩ := integrate v W (mul_nonneg ha hr.le)
  obtain ⟨ix, hx⟩ := integrate v univ (mul_nonneg hb hr.le)
  have hh := integral_mono iu ((iw.const_mul α).add (ix.const_mul β)) he
  simp only [Pi.add_apply] at hh
  rw [integral_add (iw.const_mul α) (ix.const_mul β), integral_const_mul,
    integral_const_mul, hw, hx, hu, card_univ, mul_pow, mul_pow] at hh
  have hp : 0 < volume.real (ball (0 : V d) 1) := by
    exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  linarith only [hh, mul_lt_mul_of_pos_right h
    (mul_pos (pow_pos hr d) hp)]

end

end Transfer.Shell
