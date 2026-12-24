module
public import Transfer.Balls

/-! Logarithmic exponent two thirds for the first failing colour count. -/
@[expose] public section
open Finset
namespace Transfer.Shell

/-- The consecutive cutoffs in the length of the interval. -/
def start (t : ℕ) := 2 ^ (1024 * (2 ^ t) ^ 3 * t)

/-- Colour bound for the shell construction at parameter `t`. -/
def colours (t : ℕ) := 2 ^ (1048576 * (2 ^ t) ^ 2 * t)

lemma range_of_length {t N : ℕ} (ht : 4 ≤ t) (lo : start t ≤ N) (hi : N < start (t + 1)) :
    Range t (2 ^ t) (Nat.log (2 ^ (2 ^ t)) N) := by
  let n : ℕ := 2 ^ t
  have hn : 0 < n := by positivity
  have hm : 1 < 2 ^ n := one_lt_pow₀ (by decide) hn.ne'
  have hp : 0 < N := lt_of_lt_of_le (by unfold start; positivity) lo
  refine ⟨ht, rfl, ?_, ?_⟩
  · apply Nat.le_log_of_pow_le hm
    change (2 ^ n) ^ (1024 * n ^ 2 * t) ≤ N
    rw [← pow_mul, show n * (1024 * n ^ 2 * t) = 1024 * n ^ 3 * t by ring]
    exact lo
  · have hu : N < (2 ^ n) ^ (16384 * n ^ 2 * t) := by
      apply hi.trans_le
      unfold start
      rw [pow_succ 2 t, ← pow_mul 2 n]
      apply Nat.pow_le_pow_right (by decide)
      change 1024 * (n * 2) ^ 3 * (t + 1) ≤ _
      linarith only [Nat.mul_le_mul_left (8192 * n ^ 3) (show 1 ≤ t by omega)]
    by_contra! h
    exact hu.not_ge ((Nat.pow_le_pow_right (by positivity : 0 < 2 ^ n) h.le).trans
      (Nat.pow_log_le_self _ hp.ne'))

/-- Any prescribed number of nonempty parts in the indicated range. -/
theorem threshold (t N k : ℕ) (ht : 4 ≤ t) (lo : start t ≤ N) (hi : N < start (t + 1))
    (hk : colours t ≤ k) (hkN : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * 2 ^ t*#(sums P) < N := by
  have hp : 0 < N := lt_of_lt_of_le (by unfold start; positivity) lo
  exact intervals (range_of_length ht lo hi) (Nat.pow_log_le_self _ hp.ne')
    (Nat.lt_pow_succ_log_self (one_lt_pow₀ (by decide) (by positivity)) N) hk hkN

lemma admissible {t : ℕ} (ht : 10 ≤ t) : colours t ≤ start t := by
  unfold colours start
  apply Nat.pow_le_pow_right (by decide)
  have h : 1024 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  linarith only [Nat.mul_le_mul_right (1024 * (2 ^ t) ^ 2 * t) h]

theorem green25 (t₀ N : ℕ) (ht₀ : 10 ≤ t₀) (hN : start t₀ ≤ N) :
    ∃ t : ℕ, t₀ ≤ t ∧ start t ≤ N ∧ N < start (t + 1) ∧
      ∃ P : Finpartition (Icc 1 N), #P.parts = colours t ∧ 10 * 2 ^ t*#(sums P) < N := by
  classical
  let S := (range (N + 1)).filter fun t => start t ≤ N
  have major (t : ℕ) (h : start t ≤ N) : t ∈ S := by
    have hs : t < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left t
      (by positivity : 0 < 1024 * (2 ^ t) ^ 3)) (Nat.lt_two_pow_self.trans_le h)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
  have hs : S.Nonempty := ⟨t₀, major t₀ hN⟩
  let t := S.max' hs
  have ht : t₀ ≤ t := le_max' _ _ (major t₀ hN)
  have hlo : start t ≤ N := (mem_filter.mp (max'_mem S hs)).2
  have hhi : N < start (t + 1) := by
    by_contra! h
    exact (Nat.lt_succ_self t).not_ge (le_max' _ _ (major _ h))
  exact ⟨t, ht, hlo, hhi, threshold t N _ (by omega) hlo hhi le_rfl
    ((admissible (ht₀.trans ht)).trans hlo)⟩

end Transfer.Shell
