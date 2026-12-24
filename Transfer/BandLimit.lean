module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A limit on certifying small palettes by multiplying separated-ball
costs and adding concentric ball volumes. No assertion about an arbitrary
partition follows from this limit. -/
@[expose] public section
open Finset Real
namespace Green25
noncomputable section

/-- A distance band [s exp(-u),s], covered using balls of radius s/δ. -/
structure Band where
  /-- Ambient dimension. -/
  d : ℕ
  /-- Logarithmic width of the band. -/
  u : ℝ
  /-- Ratio of the upper distance to the covering radius. -/
  δ : ℝ
  hu : 0 ≤ u
  hδ : 0 < δ
  h1 : δ ≤ 1

namespace Band
variable (a : Band)

/-- The ratio of the band width to the exponential scale. -/
def q := a.δ / exp a.u

/-- Exact radius ratio given by the parallelogram law, raised to the dimension. -/
def volume := (√(1 - a.q ^ 2 / 4)) ^ a.d

lemma nonneg : 0 ≤ a.volume := by unfold volume; positivity

lemma log_cost : (2 / 3 : ℝ) * a.δ ≤ log (1 + a.δ) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (sub_nonneg.mpr a.h1) a.hδ.le (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, log_one,
    show (1 - a.δ) * 1 + a.δ * 2 = 1 + a.δ by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_left
    (show 2 / 3 ≤ log 2 by linarith [log_two_gt_d9]) a.hδ.le]

lemma vol_lower : exp (-(a.d : ℝ) * a.q ^ 2 / 6) ≤ a.volume := by
  have hq : 0 ≤ a.q := div_nonneg a.hδ.le (exp_pos _).le
  have hq' : a.q ≤ 1 := div_le_one_of_le₀ (a.h1.trans (one_le_exp_iff.mpr a.hu)) (exp_pos _).le
  have hs : a.q ^ 2 ≤ 1 := by nlinarith
  have hp : 0 < 1 - a.q ^ 2 / 4 := by linarith
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hi : (1 - a.q ^ 2 / 4)⁻¹ ≤ a.q ^ 2 / 3 + 1 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg a.q)]
  unfold volume
  rw [← le_log_iff_exp_le (by positivity), log_pow, log_sqrt hp.le]
  linarith only [mul_le_mul_of_nonneg_left (by linarith : -a.q ^ 2 / 3 ≤ log (1 - a.q ^ 2 / 4))
    (Nat.cast_nonneg (α := ℝ) a.d)]

lemma width {B : ℝ} (hd : a.d ≤ B) (hv : a.volume ≤ 1 / 10) :
    2 * a.u ≤ log B := by
  have hs := log_le_log (exp_pos _) (a.vol_lower.trans
    (hv.trans (by norm_num : (1 : ℝ) / 10 ≤ 2⁻¹)))
  rw [log_exp, log_inv] at hs
  have he : 1 ≤ (a.d : ℝ) * a.q ^ 2 := by linarith [log_two_gt_d9]
  unfold q at he
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at he
  have hh : exp a.u ^ 2 ≤ B := he.trans ((mul_le_of_le_one_right (by positivity)
    (show a.δ ^ 2 ≤ 1 by nlinarith [a.hδ, a.h1])).trans hd)
  have h := log_le_log (by positivity) hh
  rw [log_pow, log_exp] at h
  norm_num at h
  exact h

private lemma small_log {x : ℝ} (hx : 24 ≤ x) : √x * x ≤ exp (x / 3) := by
  have hp : 0 < x := by linarith
  have hl : log 12 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num), show (3 : ℝ) = (↑(3 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact (by norm_num : (12 : ℝ) ≤ (5 / 2) ^ 3).trans (pow_le_pow_left₀ (by norm_num)
      (by linarith [exp_one_gt_d9]) _)
  have hu := log_le_sub_one_of_pos (by positivity : 0 < x / 12)
  rw [log_div hp.ne' (by norm_num)] at hu
  calc
    _ ≤ x * x := mul_le_mul_of_nonneg_right
      (le_of_sq_le_sq (by rw [sq_sqrt hp.le]; nlinarith) hp.le) hp.le
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (by positivity), log_mul hp.ne' hp.ne']
      linarith

lemma pay_span {D A : ℝ} (hL : 0 ≤ A) (hd : a.d ≤ D) (h : A ≤ a.d * a.q ^ 2) :
    √A * (a.d * a.u) ≤ 3 / 8 * √D * (a.d * a.δ) := by
  have hD' := (Nat.cast_nonneg (α := ℝ) a.d).trans hd
  have hu := a.hu
  have hδ := a.hδ
  have hs : √A ≤ √D * a.q := by
    have hq : 0 < a.q := div_pos hδ (exp_pos _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hL, mul_pow, sq_sqrt hD']
    exact h.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  unfold q at hs
  rw [← mul_div_assoc, le_div_iff₀ (exp_pos _)] at hs
  have ht : 8 / 3 * a.u ≤ exp a.u := by
    have h₁ := mul_le_mul_of_nonneg_right
      (by linarith [exp_one_gt_d9] : 8 / 3 ≤ exp 1) hu
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (a.u - 1)) (exp_pos 1).le
    rw [← exp_add, show 1 + (a.u - 1) = a.u by ring] at h₂
    linarith
  linarith only [mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans hs) (Nat.cast_nonneg (α := ℝ) a.d)]

/-- Each band pays for its log width either through dilation or through volume. -/
lemma pay {B D : ℝ} (hp : 0 < B) (hB : 24 ≤ log B) (hd : a.d ≤ D) (hD : D ≤ B)
    (hv : a.volume ≤ 1 / 10) :
    √(log B) * (a.d * a.u) ≤
      3 / 8 * √D * (a.d * a.δ) + 1 / 2 * √B * D * a.volume := by
  have hD' := (Nat.cast_nonneg (α := ℝ) a.d).trans hd
  have hL : 0 ≤ log B := by linarith
  have hv' := a.nonneg
  have hδ := a.hδ
  have hu := a.hu
  rcases le_total (log B) (a.d * a.q ^ 2) with h | h
  · exact le_add_of_le_of_nonneg (a.pay_span hL hd h) (by positivity)
  · have hc : exp (log B / 3) ≤ √B * a.volume := by
      have hl : exp (-(log B) / 6) ≤ a.volume :=
        (exp_le_exp.mpr (by linarith : -(log B) / 6 ≤ -(a.d : ℝ) * a.q ^ 2 / 6)).trans a.vol_lower
      apply le_trans _ (mul_le_mul_of_nonneg_left hl (sqrt_nonneg B))
      rw [← exp_log (sqrt_pos.mpr hp), ← exp_add, log_sqrt hp.le]
      apply le_of_eq
      congr 1
      ring
    have hh : √(log B) * (2 * a.u) ≤ √B * a.volume :=
      (mul_le_mul_of_nonneg_left (a.width (hd.trans hD) hv) (sqrt_nonneg _)).trans
        ((small_log hB).trans hc)
    apply le_add_of_nonneg_of_le (by positivity)
    linarith only [mul_le_mul hd hh (by positivity) hD']

end Band

/-- In a product of digit blocks, covering each full logarithmic distance
interval pays for the logarithm of the size of the product. Overlaps are allowed. -/
theorem covered_span {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → Band) (d : ι → ℕ) (w : ι → ℝ) (s : (Σ i, κ i) → ℝ)
    (hd : ∀ i j, (a ⟨i, j⟩).d = d i)
    (cover : ∀ i, Set.Icc 0 (w i) ⊆ ⋃ j, Set.Icc (s ⟨i, j⟩) (s ⟨i, j⟩ + (a ⟨i, j⟩).u)) :
    ∑ i, (d i : ℝ) * w i ≤ ∑ b, (a b).d * (a b).u := by
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro i _
  simp_rw [hd, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) (cover i)).trans
    (MeasureTheory.measure_iUnion_fintype_le _ _)
  simp only [Real.volume_Icc, sub_zero, add_sub_cancel_left] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (a ⟨i, j⟩).hu),
    ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun j _ => (a ⟨i, j⟩).hu)] at h
  exact h

private lemma split_cost {D y B : ℝ} (hd : 0 ≤ D) (hy : 0 ≤ y) (hb : D + y ≤ B) :
    √D * y ≤ 2 / 5 * √B * B := by
  have hp : 0 ≤ B := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hd, mul_pow, mul_pow, sq_sqrt hp]
  linarith only [pow_le_pow_left₀ (by positivity) hb 3,
    mul_nonneg (sq_nonneg (2 * D - y)) (show 0 ≤ D + 4 * y by positivity),
    show 0 ≤ D * y ^ 2 by positivity]

private lemma total_cost {ι : Type*} [Fintype ι] (a : ι → Band) {D C : ℝ}
    (hd : 0 ≤ D) (hc : D * log 2 + ∑ i, (a i).d * log (1 + (a i).δ) ≤ C) :
    D + ∑ i, (a i).d * (a i).δ ≤ 3 / 2 * C := by
  let y := ∑ i, (a i).d * (a i).δ
  change D + y ≤ _
  have hr : 2 / 3 * y ≤ ∑ i, (a i).d * log (1 + (a i).δ) := by
    unfold y
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (a i).log_cost (Nat.cast_nonneg _)
  linarith only [hr, hc,
    mul_le_mul_of_nonneg_left (show 2 / 3 ≤ log 2 by linarith [log_two_gt_d9]) hd]

/-- If the permitted volume is exponentially small, the saving exponent
has at most cubic dependence on the fraction of bits spent on colours. -/
theorem saving_limit {ι : Type*} [Fintype ι] (a : ι → Band) {D V C A : ℝ}
    (hd : 0 ≤ D) (hmax : ∀ i, ((a i).d : ℝ) ≤ D) (hV : 0 < V) (hA : 0 ≤ A)
    (hspan : V ≤ ∑ i, (a i).d * (a i).u)
    (hc : D * log 2 + ∑ i, (a i).d * log (1 + (a i).δ) ≤ C)
    (hv : ∀ i, (a i).volume ≤ exp (-A)) :
    256 * A * V ^ 2 ≤ 3 * C ^ 3 := by
  let y := ∑ i, (a i).d * (a i).δ
  have hy : 0 ≤ y := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (a i).hδ.le
  have ht : D + y ≤ 3 / 2 * C := total_cost a hd hc
  have he (i) : 6 * A ≤ (a i).d * (a i).q ^ 2 := by
    have hh := exp_le_exp.mp ((a i).vol_lower.trans (hv i))
    linarith
  have hp : √(6 * A) * V ≤ 3 / 8 * √D * y := by
    unfold y
    apply (mul_le_mul_of_nonneg_left hspan (sqrt_nonneg _)).trans
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun i _ => (a i).pay_span (by positivity) (hmax i) (he i)
  have hs := pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow, sq_sqrt (by positivity), mul_pow, mul_pow, sq_sqrt hd] at hs
  linarith only [hs, pow_le_pow_left₀ (by positivity) ht 3,
    mul_nonneg (sq_nonneg (2 * D - y)) (show 0 ≤ D + 4 * y by positivity)]

/-- Even granting just one parity charge, no log-covering fee and exact inner radii,
arbitrary log widths and arbitrary dimensions cannot improve the order of the budget.
All real-valued sizes in this statement use natural logarithms. -/
theorem band_limit {ι : Type*} [Fintype ι] (a : ι → Band) {D V C : ℝ}
    (hd : 0 ≤ D) (hmax : ∀ i, ((a i).d : ℝ) ≤ D) (hV : 0 < V)
    (hspan : V ≤ ∑ i, (a i).d * (a i).u)
    (hc : D * log 2 + ∑ i, (a i).d * log (1 + (a i).δ) ≤ C)
    (hv : ∑ i, (a i).volume ≤ 1 / 10) :
    4 * V ^ 2 * log V ≤ (max (exp 24) C) ^ 3 := by
  let y := ∑ i, (a i).d * (a i).δ
  let B := 3 / 2 * max (exp 24) C
  have hbp : exp 24 ≤ B := by
    unfold B
    linarith [le_max_left (exp 24) C, exp_pos 24]
  have hp := (exp_pos _).trans_le hbp
  have hb : 24 ≤ log B := (le_log_iff_exp_le hp).mpr hbp
  have hl : 0 < log B := by linarith
  have hy : 0 ≤ y := sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (a i).hδ.le
  have hs : D + y ≤ B :=
    (total_cost a hd hc).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have hD : D ≤ B := by linarith
  have hh : √(log B) * V ≤ 1 / 5 * √B * B := by
    have hpays := sum_le_sum (s := univ) fun i _ => (a i).pay hp hb (hmax i) hD
      ((single_le_sum (fun j _ => (a j).nonneg) (mem_univ i)).trans hv)
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hpays
    apply (mul_le_mul_of_nonneg_left hspan (sqrt_nonneg _)).trans
    apply hpays.trans
    have hvol : 1 / 2 * √B * D * (∑ i, (a i).volume) ≤ 1 / 2 * √B * B * (1 / 10) := by
      apply mul_le_mul _ hv (sum_nonneg fun i _ => (a i).nonneg) (by positivity)
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    have hsplit := split_cost hd hy hs
    unfold y at hsplit
    linarith only [hsplit, hvol]
  have hsq := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow, sq_sqrt hl.le, mul_pow, mul_pow, sq_sqrt hp.le] at hsq
  have hsmall : V ^ 2 ≤ B ^ 3 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hb (sq_nonneg V), sq_nonneg V]
  have hlog := log_le_log (by positivity) hsmall
  rw [log_pow, log_pow] at hlog
  norm_num at hlog
  have hmain : 4 * V ^ 2 * log V ≤ 6 / 25 * B ^ 3 := by
    linarith only [hsq, mul_le_mul_of_nonneg_left hlog (sq_nonneg V)]
  apply hmain.trans
  unfold B
  have hh' := (exp_pos 24).trans_le (le_max_left (exp 24) C)
  linarith only [pow_nonneg hh'.le 3]

end

end Green25
