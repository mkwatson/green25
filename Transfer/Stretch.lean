module
public import Transfer.Partition
public import Transfer.Levels
public import Transfer.Grid

/-! An explicit bound for every interval and every admissible number of colours. -/
@[expose] public section
open Finset Real
namespace Transfer.Scale
variable {n d m N k : ℕ}

lemma paint_bound (hn : 4 ≤ n) (hm : m = 2 ^ (2 * n)) (hd : n ^ 2 ≤ d) :
    Fintype.card (Paint m n d) ≤ n ^ (80 * d) := by
  let u := d / n + 1
  have hp : 0 < n := by omega
  have ha : 2 * (4 * n) ≤ n ^ 3 := by
    have hs : 8 ≤ n ^ 2 := by nlinarith
    linarith only [Nat.mul_le_mul_right n hs]
  have hb : m ≤ n ^ (2 * n) := hm.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hc : cost n d + 1 ≤ n ^ (12 * u + 1) := by
    change n ^ (12 * u) + 1 ≤ _
    rw [pow_succ]
    have hh : 0 < n ^ (12 * u) := by positivity
    nlinarith
  have ht : n * (d / n) ≤ d := Nat.mul_div_le _ _
  have hu : n * u ≤ d + n := by unfold u; rw [mul_add, mul_one]; omega
  have hfin : 3 * d + (2 * n + (12 * u + 1)) * (2 * n + 1) ≤ 80 * d := by
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 2 * n + 1 ≤ 3 * n by omega)) _)
    nlinarith
  simp only [Paint, Levels, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ (n ^ 3) ^ d * (n ^ (2 * n) * n ^ (12 * u + 1)) ^ (2 * n + 1) := by gcongr
    _ = n ^ (3 * d + (2 * n + (12 * u + 1)) * (2 * n + 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hp hfin

variable {r : ℕ}

lemma toll (hn : 4 ≤ n) (hr : n < 2 ^ r) (hd : 32768 * n ^ 6 * r ≤ d) :
    (20 : ℝ) * 2 ^ r * ↑(2 * n + 1 : ℕ) * ↑(32 * n ^ 3 : ℕ) < exp ((d : ℝ) * tilt n ^ 2) := by
  have hr' : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, pow_zero] at hr
    omega
  have hsmall : 20 * 2 ^ r * (2 * n + 1) * (32 * n ^ 3) ≤ 2 ^ (17 * r) := by
    calc
      _ ≤ 2 ^ 5 * 2 ^ r * 2 ^ (r + 2) * (2 ^ 5 * (2 ^ r) ^ 3) := by
        have h : 2 * n + 1 ≤ 2 ^ (r + 2) := by rw [pow_add]; omega
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) h)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr.le _))
      _ = 2 ^ (5 + r + (r + 2) + (5 + r * 3)) := by rw [← pow_mul]; simp only [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < n := by omega
  have ht : 32 * (r : ℝ) ≤ (d : ℝ) * tilt n ^ 2 := by
    have h : 32768 * (n : ℝ) ^ 6 * r ≤ d := by exact_mod_cast hd
    unfold tilt
    field_simp
    linarith
  calc
    _ ≤ (2 : ℝ) ^ (17 * r) := by exact_mod_cast hsmall
    _ ≤ exp 1 ^ (17 * r) := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
    _ < _ := by
      rw [← exp_nat_mul, exp_lt_exp]
      push_cast
      linarith [show 0 < (r : ℝ) by positivity]

theorem multiscale (hn : 4 ≤ n) (hr : n < 2 ^ r) (hm : m = 2 ^ (2 * n))
    (hd : 32768 * n ^ 6 * r ≤ d) (lo : m ^ d ≤ N) (hi : N < m ^ (d + 1))
    (hk : n ^ (84 * d) ≤ k) (hi' : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * 2 ^ r*#(sums P) < N := by
  have hpos : 0 < n := by omega
  have hm' : 0 < m := by rw [hm]; positivity
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) lo
  have hm0 : NeZero m := ⟨hm'.ne'⟩
  have hr' : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, pow_zero] at hr
    omega
  have hd' : n ^ 2 ≤ d := by
    have := Nat.pow_le_pow_right hpos (by decide : 2 ≤ 6)
    have := Nat.le_mul_of_pos_right (32768 * n ^ 6) hr'
    omega
  have hk' : m * Fintype.card (Paint m n d) ≤ k := by
    have hb : m ≤ n ^ (2 * n) := hm.le.trans (Nat.pow_le_pow_left (by omega) _)
    apply le_trans (Nat.mul_le_mul hb (paint_bound hn hm hd')) _
    rw [← pow_add]
    exact (Nat.pow_le_pow_right hpos (by nlinarith : 2 * n + 80 * d ≤ 84 * d)).trans hk
  obtain ⟨F, hF⟩ := cube (d := d) hn hm
  obtain ⟨P, hp, hs⟩ := blocks lo hi hk' hi' (thin m n d) F hF
  refine ⟨P, hp, ?_⟩
  suffices 10 * (2 : ℝ) ^ r * (sums P).card < N by exact_mod_cast this
  have hS : (↑(sums P).card : ℝ) * m ^ d ≤ 2 * N * (thin m n d).card := by exact_mod_cast hs
  have ht := thin_card (d := d) (by omega : 1 ≤ n) hm
  apply lt_of_mul_lt_mul_right _ (exp_pos ((d : ℝ) * tilt n ^ 2)).le
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (m : ℝ) ^ d by positivity)
  calc
    _ = 10 * (2 : ℝ) ^ r * ((sums P).card * m ^ d) * exp ((d : ℝ) * tilt n ^ 2) := by ring
    _ ≤ 10 * (2 : ℝ) ^ r * (2 * N * (thin m n d).card) * exp ((d : ℝ) * tilt n ^ 2) := by gcongr
    _ = (N : ℝ) * (20 * 2 ^ r) * ((thin m n d).card * exp ((d : ℝ) * tilt n ^ 2)) := by ring
    _ ≤ (N : ℝ) * (20 * 2 ^ r) * (↑(2 * n + 1 : ℕ) * ↑(32 * n ^ 3 : ℕ) * m ^ d) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (N : ℝ) * (20 * 2 ^ r * ↑(2 * n + 1 : ℕ) * ↑(32 * n ^ 3 : ℕ)) * m ^ d := by ring
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (toll hn hr hd)
        (by positivity)) (by positivity)

/-- The parameter r prescribes the saving in the restricted sums. -/
theorem green25_stretch (n r N k : ℕ) (hn : 4 ≤ n) (hr : n < 2 ^ r)
    (hN : 2 ^ (65536 * n ^ 7 * r) ≤ N)
    (hk : n ^ (84 * Nat.log (2 ^ (2 * n)) N) ≤ k) (hi : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * 2 ^ r*#(sums P) < N := by
  let m := 2 ^ (2 * n)
  have hp : 1 < m := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hb : m ^ (32768 * n ^ 6 * r) ≤ N := by
    unfold m
    rw [← pow_mul, show 2 * n * (32768 * n ^ 6 * r) = 65536 * n ^ 7 * r by ring]
    exact hN
  exact multiscale hn hr (m := m) rfl (Nat.le_log_of_pow_le hp hb)
    (Nat.pow_log_le_self m hn'.ne') (Nat.lt_pow_succ_log_self hp N) hk hi

end Transfer.Scale
