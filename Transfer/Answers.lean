module
public import Transfer.Fold

/-! An explicit subpower witness in the format of the Formal Conjectures upper problem. -/
@[expose] public section
open Asymptotics Filter Finset Real
namespace Green25
noncomputable section

/-- Largest integer exponent up to `L` satisfying the cubic budget. -/
def bitBound (L : ℕ) :=
  Nat.findGreatest (fun b : ℕ => b ^ 3 ≤ 512 * L ^ 2 * Nat.log 2 L) L

/-- Upper bound obtained by rounding the exponent down in base two. -/
def upperBound (N : ℕ) : ℕ := 2 ^ bitBound (Nat.log 2 N)

/-- The comparison function `N / log N`. -/
def bestUpper (N : ℕ) : ℝ := (N : ℝ) / Real.log N

lemma answer_le {N : ℕ} (hn : 0 < N) : upperBound N ≤ N :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show bitBound (Nat.log 2 N) ≤ Nat.log 2 N from Nat.findGreatest_le _)).trans
    (Nat.pow_log_le_self _ hn.ne')

theorem fails {N : ℕ} (h : 2 ^ 40 ≤ Nat.log 2 N) :
    ¬ Property25 (upperBound N) N := by
  obtain ⟨b, hb, hN, hw⟩ := upper N h
  have hh : 2 ^ b ≤ upperBound N :=
    Nat.pow_le_pow_right (by decide) (Nat.le_findGreatest
      (Nat.le_log_of_pow_le (by decide) hN) hb)
  obtain ⟨P, hP, hU⟩ := hw _ hh (answer_le (lt_of_lt_of_le (by positivity) hN))
  intro he
  apply hU.not_ge
  exact (he.2.2 P hP).trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right 10 (by positivity)))

lemma eventually_bits (t : ℕ) : ∀ᶠ N in atTop, 2 ^ t ≤ Nat.log 2 N := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (2 ^ t : ℕ))] with N h
  exact Nat.le_log_of_pow_le (by decide) h

theorem subpower (p : ℕ) :
    ∀ᶠ N in atTop, K N ≤ upperBound N ∧ (upperBound N) ^ p ≤ N := by
  filter_upwards [eventually_bits (max 40 p), eventually_ge_atTop 1] with N h hn
  let L := Nat.log 2 N
  let t := Nat.log 2 L
  have ht : max 40 p ≤ t := Nat.le_log_of_pow_le (by decide) h
  have ht' : 40 ≤ t := by omega
  have hL : 2 ^ 40 ≤ L := (Nat.pow_le_pow_right (by decide) (le_max_left ..)).trans h
  have hbase : 2 ^ t ≤ L := Nat.pow_log_le_self _ (ne_of_gt ((by positivity : 0 < 2 ^ 40).trans_le
      hL))
  have hs : 512 * p ^ 3 * t ≤ L := by
    apply le_trans _ ((Transfer.Tuned.room ht').trans hbase)
    linarith only [Nat.mul_le_mul_right t (Nat.pow_le_pow_left (show p ≤ t by omega) 3),
      show 0 ≤ t ^ 4 by positivity]
  have hb : bitBound L ^ 3 ≤ 512 * L ^ 2 * t :=
    Nat.findGreatest_spec (Nat.zero_le L) (P := fun b : ℕ => b ^ 3 ≤ 512 * L ^ 2 * t) (by simp)
  have hp : bitBound L * p ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ (0 : ℕ))).mp
    rw [mul_pow]
    linarith only [Nat.mul_le_mul_right (p ^ 3) hb, Nat.mul_le_mul_left (L ^ 2) hs]
  constructor
  · exact le_of_not_gt fun he => fails hL ((property_iff hn).mpr
      ⟨pow_pos (by decide : 0 < 2) _, he⟩)
  · unfold upperBound
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hp).trans (Nat.pow_log_le_self _ (by omega))

theorem green_25.upper :
    (∀ᶠ N in atTop, 1 ≤ upperBound N ∧ upperBound N ≤ N) ∧
    (fun N => (upperBound N : ℝ)) =o[atTop] bestUpper ∧
    ¬ ∀ᶠ N in atTop, Property25 (upperBound N) N := by
  refine ⟨?_, isLittleO_iff.mpr ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hn
    exact ⟨pow_pos (by decide : 0 < 2) _, answer_le hn⟩
  · intro c hc
    have small := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [small.def hc, subpower 2, eventually_ge_atTop 2] with N h hs hn
    have hlog : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from hn))
    have hsq : (upperBound N : ℝ) ≤ √N :=
      le_sqrt_of_sq_le (by exact_mod_cast hs.2)
    simp only [Function.comp_apply, ← sqrt_eq_rpow, Real.norm_of_nonneg hlog.le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
    unfold bestUpper
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc, le_div_iff₀ hlog]
    calc
      _ ≤ √N * (c * √N) := mul_le_mul hsq h hlog.le (sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm, ← sq, Real.sq_sqrt (by positivity)]
  · intro he
    obtain ⟨N, hN, hP⟩ := ((eventually_bits 40).and he).exists
    exact fails hN hP

end

end Green25
