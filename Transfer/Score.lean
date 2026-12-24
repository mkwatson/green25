module
public import Transfer.Code

@[expose] public section

/-! Choosing a common rotation by averaging. -/
namespace Transfer
open Finset Real
noncomputable section
variable {m d : ℕ} [NeZero m]

/-- Deficit of a digit's square from the mean square, multiplied by the alphabet size. -/
def score (j : Fin m) : ℝ := (∑ b : Fin m, (b.val : ℝ) ^ 2) - m * (j.val : ℝ) ^ 2

/-- Sum of the digit scores after a common shift. -/
def total (h : Fin m) (x : Word m d) : ℝ := ∑ i, score (x i + h)

omit [NeZero m] in
lemma centered : ∑ j : Fin m, score j = 0 := by
  simp [score, sum_sub_distrib, ← mul_sum]

lemma chooseShift (x : Word m d) : ∃ h : Fin m, 0 ≤ total h x := by
  by_contra! he
  have hz : ∑ h : Fin m, total h x = 0 := by
    unfold total
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    exact (Fintype.sum_equiv (Equiv.addLeft (x i)) _ score (fun _ => rfl)).trans centered
  exact (sum_neg (fun h _ => he h) univ_nonempty).ne hz

omit [NeZero m] in
lemma score_bound (j : Fin m) : |score j| ≤ (m : ℝ) ^ 3 := by
  have hb (a : Fin m) : (a.val : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have : (a.val : ℝ) ≤ m := by exact_mod_cast a.isLt.le
    gcongr
  have h := sum_le_sum (s := univ) (fun a _ => hb a)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hj := mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg (α := ℝ) m)
  have hs : 0 ≤ ∑ b : Fin m, (b.val : ℝ) ^ 2 := by positivity
  unfold score
  rw [abs_le]
  constructor <;> nlinarith [show 0 ≤ (m : ℝ) * (j.val : ℝ) ^ 2 by positivity]

/-- Exponential rate in the score tail bound. -/
def rate (m : ℕ) : ℝ := 1 / (4 * (m : ℝ) ^ 6)

lemma rate_pos : 0 < rate m := by
  have : 0 < m := NeZero.pos m
  unfold rate
  positivity

lemma oneSlot (a : Fin m) :
    exp (2 * rate m * score a) ≤ exp (rate m) + 2 * rate m * score a := by
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (NeZero.one_le (n := m))
  have hm' : 0 < (m : ℝ) := by linarith
  have hsmall : rate m ≤ 1 := by
    unfold rate
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hm (n := 6)]
  let t := 2 * rate m * score a
  have ht : t ^ 2 ≤ rate m := by
    calc
      _ = (2 * rate m * |score a|) ^ 2 := by simp [t, mul_pow]
      _ ≤ (2 * rate m * (m : ℝ) ^ 3) ^ 2 := by
        have := rate_pos (m := m)
        gcongr
        exact score_bound a
      _ = _ := by unfold rate; field_simp; norm_num
  have h1 : |t| ≤ 1 := by nlinarith [sq_abs t]
  have h2 := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le h1)
  change exp t ≤ exp (rate m) + t
  linarith [add_one_le_exp (rate m)]

lemma moment (h : Fin m) (d : ℕ) :
    ∑ x : Word m d, exp (2 * rate m * total h x) ≤
      (m : ℝ) ^ d * exp (d * rate m) := by
  let w (j : Fin m) := exp (2 * rate m * score j)
  have h1 : ∑ j : Fin m, w (j + h) ≤ m * exp (rate m) := by
    rw [Fintype.sum_equiv (Equiv.addRight h) (fun j => w (j + h)) w (fun _ => rfl)]
    refine (sum_le_sum (s := univ) (fun j _ => oneSlot j)).trans ?_
    simp [sum_add_distrib, ← mul_sum, centered]
  calc
    _ = ∏ _i : Fin d, ∑ j : Fin m, w (j + h) := by
      rw [Fintype.prod_sum (fun (_ : Fin d) (j : Fin m) => w (j + h))]
      apply sum_congr rfl
      intro x _
      simp only [total, mul_sum, Real.exp_sum, w]
    _ ≤ ∏ _i : Fin d, (m : ℝ) * exp (rate m) := by
      rw [prod_const, prod_const]
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => (exp_pos _).le)) h1 _
    _ = _ := by simp [mul_pow, Real.exp_nat_mul]


/-- Words for which some shift gives a score at least the dimension. -/
def rare (m d : ℕ) : Finset (Word m d) := by
  classical
  exact univ.filter fun x => ∃ h, (d : ℝ) ≤ total h x

omit [NeZero m] in
lemma mem_rare (x : Word m d) : x ∈ rare m d ↔ ∃ h, (d : ℝ) ≤ total h x := by
  classical
  simp [rare]

/-- Charge a word to any witnessing rotation, then sum over the whole cube. -/
lemma rare_card :
    ((rare m d).card : ℝ) * exp (d * rate m) ≤ (m : ℝ) * m ^ d := by
  let W (x : Word m d) (h : Fin m) := exp (2 * rate m * total h x)
  have top (x : Word m d) (hx : x ∈ rare m d) :
      exp ((d : ℝ) * rate m) * exp (d * rate m) ≤ ∑ h, W x h := by
    obtain ⟨h, hh⟩ := (mem_rare x).mp hx
    apply le_trans _ (single_le_sum (f := W x) (fun _ _ => (exp_pos _).le) (mem_univ h))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hh (rate_pos (m := m)).le]
  apply le_of_mul_le_mul_right _ (exp_pos ((d : ℝ) * rate m))
  calc
    _ = ∑ _x ∈ rare m d, exp ((d : ℝ) * rate m) * exp (d * rate m) := by simp [mul_assoc]
    _ ≤ ∑ x ∈ rare m d, ∑ h, W x h := sum_le_sum top
    _ ≤ ∑ x : Word m d, ∑ h, W x h := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => (exp_pos _).le))
    _ = ∑ h, ∑ x, W x h := sum_comm
    _ ≤ ∑ _h : Fin m, (m : ℝ) ^ d * exp (d * rate m) := sum_le_sum (fun h _ => moment h d)
    _ = _ := by simp [mul_assoc]

end

end Transfer
