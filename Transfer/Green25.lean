module
public import Transfer.Partition

/-! Quantitative form of the upper bound for Green's Problem 25. -/
@[expose] public section
namespace Transfer
open Finset Real Filter

lemma palette_cost {m n p k : ℕ} (hp : 0 < p) (hm : 32 ^ (2 * p) ≤ m)
    (hn : m ≤ n) (hk : m ^ n ≤ k ^ p) :
    m * 4 ^ (n + 1) * (4 ^ (n + 1) + 1) ≤ k := by
  have hpw : 0 < 32 ^ (2 * p) := by positivity
  have hn' : 1 ≤ n := hpw.trans_le (hm.trans hn)
  have h1 : m ≤ 2 ^ n := hn.trans Nat.lt_two_pow_self.le
  have h2 : 4 ^ (n + 1) + 1 ≤ 2 * 4 ^ (n + 1) := by
    have : 0 < 4 ^ (n + 1) := by positivity
    omega
  have h3 : m * 4 ^ (n + 1) * (4 ^ (n + 1) + 1) ≤ 32 ^ (n + 1) := by
    calc
      _ ≤ 2 ^ n * 4 ^ (n + 1) * (2 * 4 ^ (n + 1)) := by gcongr
      _ = 2 ^ (n + 1) * 4 ^ (n + 1) * 4 ^ (n + 1) := by rw [pow_succ 2]; ring
      _ = _ := by rw [← mul_pow, ← mul_pow]; rfl
  refine h3.trans ?_
  by_contra! h
  apply (Nat.pow_lt_pow_left h hp.ne').not_ge
  calc
    _ = 32 ^ ((n + 1) * p) := (pow_mul ..).symm
    _ ≤ 32 ^ (n * 2 * p) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right p (by omega))
    _ = (32 ^ (2 * p)) ^ n := by rw [← pow_mul]; ring_nf
    _ ≤ m ^ n := Nat.pow_le_pow_left hm _
    _ ≤ _ := hk

/-- Keep half the exponential saving to absorb endpoints and rotations. -/
lemma saving {m d N S : ℕ} [NeZero m] (hN : 0 < N) (hd : 80 * m ^ 8 ≤ d)
    (hi : N ≤ m ^ d) (lo : m ^ d ≤ N * m)
    (h : (S : ℝ) * exp (d * rate m) ≤ (m : ℝ) * m ^ d) :
    10 * S < N ∧ (10 * S) ^ (8 * m ^ 7) * N < N ^ (8 * m ^ 7) := by
  let t : ℝ := (d : ℝ) * rate m / 2
  have hm := NeZero.pos m
  have hm' : 0 < (m : ℝ) := by positivity
  have hn' : 0 < (N : ℝ) := by positivity
  have hl : 10 * (m : ℝ) ^ 2 ≤ t := by
    dsimp [t, rate]
    field_simp
    have hh : 80 * (m : ℝ) ^ 8 ≤ d := by exact_mod_cast hd
    linarith
  have he : 10 * (m : ℝ) ^ 2 < exp t := by linarith [add_one_le_exp t]
  have he' : 1 ≤ exp t := by linarith [add_one_le_exp t, sq_nonneg (m : ℝ)]
  have hmain : 10 * (S : ℝ) * exp t < N := by
    apply lt_of_mul_lt_mul_right _ (exp_pos t).le
    calc
      _ = 10 * ((S : ℝ) * exp (d * rate m)) := by
        rw [mul_assoc, ← Real.exp_add, show t + t = (d : ℝ) * rate m by unfold t; ring, mul_assoc]
      _ ≤ 10 * ((m : ℝ) * m ^ d) := by gcongr
      _ ≤ 10 * ((m : ℝ) * (N * m)) := by
        have : (m : ℝ) ^ d ≤ (N : ℝ) * m := by exact_mod_cast lo
        gcongr
      _ = (N : ℝ) * (10 * (m : ℝ) ^ 2) := by ring
      _ < _ := mul_lt_mul_of_pos_left he hn'
  constructor
  · have hh : 10 * (S : ℝ) < N :=
      lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) he') hmain
    exact_mod_cast hh
  · let q := 8 * m ^ 7
    have hq : q ≠ 0 := by unfold q; positivity
    have ht : (q : ℝ) * t = (d : ℝ) * m := by
      unfold q t rate
      push_cast
      field_simp
      ring
    have big : (N : ℝ) ≤ exp t ^ q := by
      rw [← Real.exp_nat_mul, ht, Real.exp_nat_mul]
      apply le_trans (show (N : ℝ) ≤ (m : ℝ) ^ d by exact_mod_cast hi)
      exact pow_le_pow_left₀ hm'.le (by linarith [add_one_le_exp (m : ℝ)]) _
    have out : (10 * (S : ℝ)) ^ q * N < (N : ℝ) ^ q := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left big (by positivity))
      rw [← mul_pow]
      exact pow_lt_pow_left₀ hmain (by positivity) hq
    exact_mod_cast out

/-- A finite threshold, with no divisibility condition on N. -/
theorem green25_finite (m p N k : ℕ) (hp : 0 < p) (hm : 32 ^ (2 * p) ≤ m)
    (hN : m ^ (80 * m ^ 8) ≤ N) (hk : N ≤ k ^ p) (hkN : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * #(sums P) < N ∧
      (10 * #(sums P)) ^ (8 * m ^ 7) * N < N ^ (8 * m ^ 7) := by
  have h2 : 1 < m := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (32 : ℕ)) (by omega)) hm
  have : NeZero m := ⟨by omega⟩
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  let n := Nat.log m N
  have hl : 80 * m ^ 8 ≤ n := Nat.le_log_of_pow_le h2 hN
  have hm' : m ≤ n := by
    have : m ^ 1 ≤ m ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at this
    omega
  have lo : m ^ n ≤ N := Nat.pow_log_le_self _ hn.ne'
  have hi : N ≤ m ^ (n + 1) := (Nat.lt_pow_succ_log_self h2 N).le
  have hcost := palette_cost hp hm hm' (lo.trans hk)
  obtain ⟨P, hp', hs⟩ := interval hi hcost hkN
  have low : m ^ (n + 1) ≤ N * m := by rw [pow_succ]; exact Nat.mul_le_mul_right _ lo
  exact ⟨P, hp', saving hn (hl.trans (Nat.le_succ _)) hi low hs⟩

/-- Above every fixed positive power the restricted union can save a fixed power.
The dependence of both the starting length and the saving on p is explicit. -/
theorem green25 (p : ℕ) (hp : 0 < p) (N k : ℕ) (hN : 2 ^ (2 ^ (100 * p)) ≤ N)
    (hk : N ≤ k ^ p) (hkN : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * #(sums P) < N ∧
      (10 * #(sums P)) ^ (8 * (2 ^ (10 * p)) ^ 7) * N < N ^ (8 * (2 ^ (10 * p)) ^ 7) := by
  let m := 2 ^ (10 * p)
  have hbase : 32 ^ (2 * p) ≤ m := by
    unfold m
    rw [show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul, show 5 * (2 * p) = 10 * p by omega]
  have h1 : 10 * p ≤ m := Nat.lt_two_pow_self.le
  have h2 : 80 ≤ m :=
    le_trans (show 80 ≤ 2 ^ 10 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hh : m ^ (80 * m ^ 8) ≤ 2 ^ (2 ^ (100 * p)) := by
    calc
      _ = 2 ^ ((10 * p) * (80 * m ^ 8)) := (pow_mul ..).symm
      _ ≤ 2 ^ (m * (m * m ^ 8)) := by gcongr
      _ = 2 ^ (m ^ 10) := by rw [show m * (m * m ^ 8) = m ^ 10 by ring]
      _ = _ := by unfold m; rw [← pow_mul, show (10 * p) * 10 = 100 * p by omega]
  exact green25_finite m p N k hp hbase (hh.trans hN) hk hkN

end Transfer
