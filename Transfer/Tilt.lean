module
public import Transfer.Cuts

/-! An exponential estimate uniform in the period and the rotation. -/
@[expose] public section
open Real Finset
namespace Transfer.Scale
noncomputable section
variable {p m d n : ℕ}

/-- Average arc weight over the alphabet. -/
def mu (m p : ℕ) := (∑ j : Fin m, arc p (j.val % p)) / (m : ℝ)

/-- Centred arc weight divided by the square of the period. -/
def signal (p : ℕ) (j : Fin m) := (arc p (j.val % p) - mu m p) / (p : ℝ) ^ 2

/-- Sum of the centred signals after a shift. -/
def value (p : ℕ) (h : Fin m) (x : Word m d) := ∑ i, signal p (x i + h)

lemma divsum {ι : Type} [Fintype ι] (f : ι → ℝ) (b : ℝ) :
    ∑ i, f i / b = (∑ i, f i) / b := by simp only [div_eq_mul_inv, ← sum_mul]

lemma center [NeZero m] (p : ℕ) : ∑ j : Fin m, signal p j = 0 := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp [signal, divsum, sum_sub_distrib, mu, mul_div_cancel₀ _ hm]

lemma bound [NeZero m] (hp : 0 < p) (j : Fin m) : |signal p j| ≤ 1 := by
  have hm := NeZero.pos m
  have hv (a : Fin m) : 0 ≤ arc p (a.val % p) ∧ arc p (a.val % p) ≤ (p : ℝ) ^ 2 := by
    have : ((a.val % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt _ hp
    unfold arc
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (a.val % p)]
  have hlo : 0 ≤ mu m p :=
    div_nonneg (sum_nonneg fun i _ => (hv i).1) (by positivity)
  have hhi : mu m p ≤ (p : ℝ) ^ 2 := by
    unfold mu
    rw [div_le_iff₀ (by positivity), mul_comm]
    simpa using sum_le_sum (s := univ) (fun a _ => (hv a).2)
  rw [signal, abs_div, abs_of_nonneg (sq_nonneg (p : ℝ)), div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith [(hv j).1, (hv j).2]

lemma value_eq (hp : p ∣ m) (h : Fin m) (x : Word m d) :
    value p h x = (energy p h.val x - d * mu m p) / (p : ℝ) ^ 2 := by
  simp only [value, signal, Fin.val_add, Nat.mod_mod_of_dvd _ hp, divsum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, energy]

lemma Best.nonneg [NeZero m] {x : Word m d} {h : Fin m} (he : Best p x h.val)
    (hp : p ∣ m) : 0 ≤ value p h x := by
  have hz : ∑ t : Fin m, value p t x = 0 := by
    unfold value
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    exact (Fintype.sum_equiv (Equiv.addLeft (x i)) _ (signal p) (fun _ => rfl)).trans (center p)
  by_contra! ht
  apply (sum_neg _ (univ_nonempty (α := Fin m))).ne hz
  intro t _
  apply lt_of_le_of_lt _ ht
  rw [value_eq hp, value_eq hp]
  exact div_le_div_of_nonneg_right (sub_le_sub (he t.val) le_rfl) (sq_nonneg _)

/-- Normalization used in the exponential moment estimate. -/
def tilt (n : ℕ) : ℝ := 1 / (32 * (n : ℝ) ^ 3)

lemma tilt_pos (hn : 1 ≤ n) : 0 < tilt n := by
  have : 0 < n := hn
  unfold tilt
  positivity

lemma slot [NeZero m] (hp : 0 < p) (hn : 1 ≤ n) (j : Fin m) :
    exp (tilt n * signal p j) ≤ exp (tilt n ^ 2) + tilt n * signal p j := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht := tilt_pos hn
  have hu : tilt n ≤ 1 := by
    unfold tilt
    have h2 := one_le_pow₀ h1 (n := 3)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ha : |tilt n * signal p j| ≤ tilt n := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (bound hp _)
  have hb := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (ha.trans hu))
  have hc := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hc
  linarith [add_one_le_exp (tilt n ^ 2)]

lemma tilted [NeZero m] (hp : 0 < p) (hn : 1 ≤ n) (h : Fin m) (d : ℕ) :
    ∑ x : Word m d, exp (tilt n * value p h x) ≤
      (m : ℝ) ^ d * exp (d * tilt n ^ 2) := by
  let w (j : Fin m) := exp (tilt n * signal p j)
  have h1 : ∑ j : Fin m, w (j + h) ≤ m * exp (tilt n ^ 2) := by
    rw [Fintype.sum_equiv (Equiv.addRight h) (fun j => w (j + h)) w (fun _ => rfl)]
    refine (sum_le_sum (s := univ) (fun j _ => slot hp hn j)).trans ?_
    simp [sum_add_distrib, ← mul_sum, center]
  calc
    _ = ∏ _i : Fin d, ∑ j : Fin m, w (j + h) := by
      rw [Fintype.prod_sum (fun (_ : Fin d) (j : Fin m) => w (j + h))]
      apply sum_congr rfl
      intro x _
      simp only [value, mul_sum, Real.exp_sum, w]
    _ ≤ ∏ _i : Fin d, (m : ℝ) * exp (tilt n ^ 2) := by
      rw [prod_const, prod_const]
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => (exp_pos _).le)) h1 _
    _ = _ := by simp [mul_pow, Real.exp_nat_mul]

/-- Indices of the dyadic periods through exponent `2 * n`. -/
abbrev Levels (n : ℕ) := Fin (2 * n + 1)

/-- Words with a large signal at some dyadic period and shift. -/
def thin (m n d : ℕ) : Finset (Word m d) := by
  classical
  exact univ.filter fun x => ∃ a : Levels n, ∃ h : Fin m,
    4 * tilt n * d ≤ value (2 ^ a.val) h x

end

end Transfer.Scale
