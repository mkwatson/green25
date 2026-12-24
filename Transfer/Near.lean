module
public import Transfer.Balls

/-! Separate the shortest pairs at a cost independent of the alphabet size. -/
@[expose] public section
open Finset
namespace Transfer.Near
variable {m d n : ℕ}

/-- Absolute difference of two digits. -/
def step (a b : Fin m) := if a.val ≤ b.val then b.val - a.val else a.val - b.val

/-- Squared Euclidean distance between the two words. -/
def energy (x y : Word m d) := ∑ i, (step (x i) (y i)) ^ 2

lemma symm (x y : Word m d) : energy x y = energy y x := by
  apply sum_congr rfl
  intro i _
  have : step (x i) (y i) = step (y i) (x i) := by
    unfold step
    split_ifs <;> omega
  rw [this]

lemma row (a : Fin m) : ∑ b, (1 / 2 : ℝ) ^ (step a b) ^ 2 ≤ 4 := by
  let f := fun b : Fin m => (step a b, decide (a.val ≤ b.val))
  have hf : Function.Injective f := by
    intro b c he
    simp only [f, step, Prod.mk.injEq] at he
    have e : a.val ≤ b.val ↔ a.val ≤ c.val := by
      constructor
      · intro h; apply of_decide_eq_true; rw [← he.2]; exact decide_eq_true h
      · intro h; apply of_decide_eq_true; rw [he.2]; exact decide_eq_true h
    split_ifs at he <;> omega
  let S := (range m) ×ˢ (univ : Finset Bool)
  have hs : univ.image f ⊆ S := by
    intro p hp
    obtain ⟨b, _, rfl⟩ := mem_image.mp hp
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩
    change step a b < m
    unfold step
    split <;> omega
  have geom (k : ℕ) : ∑ i ∈ range k, (1 / 2 : ℝ) ^ i + 2 * (1 / 2 : ℝ) ^ k = 2 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ, pow_succ]; linarith
  calc
    _ ≤ ∑ b, (1 / 2 : ℝ) ^ step a b :=
      sum_le_sum fun b _ => pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show step a b ≤ (step a b) ^ 2 by nlinarith)
    _ = ∑ p ∈ univ.image f, (1 / 2 : ℝ) ^ p.1 := by rw [sum_image hf.injOn]
    _ ≤ ∑ p ∈ S, (1 / 2 : ℝ) ^ p.1 := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = 2 * ∑ i ∈ range m, (1 / 2 : ℝ) ^ i := by simp [S, sum_product, mul_sum, two_mul]
    _ ≤ _ := by linarith [geom m, show 0 ≤ (1 / 2 : ℝ) ^ m by positivity]

theorem count (x : Word m d) : #{y : Word m d | energy x y ≤ d} ≤ 8 ^ d := by
  let w := fun (i : Fin d) (b : Fin m) => (1 / 2 : ℝ) ^ (step (x i) b) ^ 2
  let B := univ.filter fun y : Word m d => energy x y ≤ d
  have lower (y : Word m d) (hy : y ∈ B) : 1 ≤ (2 : ℝ) ^ d * ∏ i, w i (y i) := by
    change 1 ≤ (2 : ℝ) ^ d * ∏ i, (1 / 2 : ℝ) ^ (step (x i) (y i)) ^ 2
    rw [prod_pow_eq_pow_sum]
    calc
      _ = (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (mem_filter.mp hy).2) (by positivity)
  suffices (#B : ℝ) ≤ 8 ^ d by exact_mod_cast this
  calc
    _ = ∑ _y ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ B, (2 : ℝ) ^ d * ∏ i, w i (y i) := sum_le_sum lower
    _ ≤ ∑ y : Word m d, (2 : ℝ) ^ d * ∏ i, w i (y i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; unfold w; positivity)
    _ = (2 : ℝ) ^ d * ∏ i, ∑ b, w i b := by rw [← mul_sum, Fintype.prod_sum w]
    _ ≤ (2 : ℝ) ^ d * ∏ _i : Fin d, (4 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold w
      gcongr with i
      exact row (x i)
    _ = _ := by norm_num [← mul_pow]

open Shell

lemma square (x y : Word m d) : Dist.dist (point x) (point y) ^ 2 = (energy x y : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, energy, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, Nat.cast_pow, sq_abs]
  change (((x i).val : ℝ) - (y i).val) ^ 2 = (step (x i) (y i) : ℝ) ^ 2
  unfold step
  split
  · next h => rw [Nat.cast_sub h]; ring
  · next h => rw [Nat.cast_sub (le_of_not_ge h)]

lemma diameter (x y : Word (2 ^ n) d) : energy x y ≤ d * (2 ^ n) ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin d, (2 ^ n) ^ 2 := by
      apply sum_le_sum
      intro i _
      apply Nat.pow_le_pow_left
      unfold step
      split <;> omega
    _ = _ := by simp

/-- Rescale the embedded word by the inverse square root of the dimension. -/
noncomputable def unitPoint (x : Word m d) : V d := (Real.sqrt d)⁻¹ • point x

lemma spread (hd : 0 < d) (x y : Word (2 ^ n) d) (he : d < energy x y) :
    1 ≤ Dist.dist (unitPoint x) (unitPoint y) ∧
    Dist.dist (unitPoint x) (unitPoint y) ≤ 2 ^ n := by
  have hh : (0 : ℝ) < d := by positivity
  have h : Dist.dist (unitPoint x) (unitPoint y) ^ 2 = (energy x y : ℝ) / d := by
    unfold unitPoint
    rw [dist_smul₀, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hh.le,
      square, div_eq_inv_mul]
  constructor
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [h, one_pow, le_div_iff₀ hh, one_mul]
    exact_mod_cast he.le
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h, div_le_iff₀ hh, mul_comm]
    exact_mod_cast diameter x y

end Transfer.Near
