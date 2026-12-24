module
public import Transfer.Stretch

/-! Choose the scale after the interval length is given. -/
@[expose] public section
open Finset
namespace Transfer

lemma mem_restricted {s : Finset ℕ} {u : ℕ} :
    u ∈ restricted s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ a + b = u := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, he⟩ := mem_image.mp h
    obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hp
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact mem_image.mpr ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hn⟩, he⟩

namespace Scale

lemma lengths (n : ℕ) {N : ℕ} (hN : 0 < N) :
    (n ^ (84 * Nat.log (2 ^ (2 * n)) N)) ^ n ≤ N ^ (42 * (Nat.log 2 n + 1)) := by
  let m := 2 ^ (2 * n)
  let t := Nat.log m N
  let b := Nat.log 2 n + 1
  have hb : n ≤ 2 ^ b := (Nat.lt_pow_succ_log_self (by decide) n).le
  calc
    _ ≤ ((2 ^ b) ^ (84 * t)) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _
    _ = (m ^ t) ^ (42 * b) := by
      unfold m
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self m hN.ne') _

/-- Each colour count above the threshold fails. The parameter r can be
chosen as small as the binary length of n, or as large as n and beyond. -/
theorem threshold (n r N k : ℕ) (hn : 4 ≤ n) (hr : n < 2 ^ r)
    (hN : 2 ^ (65536 * n ^ 7 * r) ≤ N)
    (hk : N ^ (42 * (Nat.log 2 n + 1)) ≤ k ^ n) (hi : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * 2 ^ r*#(sums P) < N := by
  apply green25_stretch n r N k hn hr hN _ hi
  by_contra! h
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  exact (Nat.pow_lt_pow_left h (by omega : n ≠ 0)).not_ge ((lengths n hpos).trans hk)

/-- A partition for every sufficiently large N, with simultaneous savings
in the number of colours and the fraction of attainable sums. -/
theorem green25_all (n₀ N : ℕ) (h₀ : 4 ≤ n₀) (hN : 2 ^ (65536 * n₀ ^ 7 * (Nat.log 2 n₀ + 1)) ≤ N) :
    ∃ n : ℕ, n₀ ≤ n ∧ 2 ^ (65536 * n ^ 7 * (Nat.log 2 n + 1)) ≤ N ∧
      N < 2 ^ (65536 * (n + 1) ^ 7 * (Nat.log 2 (n + 1) + 1)) ∧
      ∃ P : Finpartition (Icc 1 N), (#P.parts) ^ n ≤ N ^ (42 * (Nat.log 2 n + 1)) ∧
        10 * 2 ^ (Nat.log 2 n + 1)*#(sums P) < N := by
  classical
  let S := (range (N + 1)).filter fun n => 2 ^ (65536 * n ^ 7 * (Nat.log 2 n + 1)) ≤ N
  have major (u : ℕ) (h : 2 ^ (65536 * u ^ 7 * (Nat.log 2 u + 1)) ≤ N) : u ∈ S := by
    have h₁ : u ≤ u ^ 7 := by
      by_cases h0 : u = 0
      · simp [h0]
      · simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by decide : 1 ≤ 7)
    have h₂ : 65536 * u ^ 7 * (Nat.log 2 u + 1) < N := Nat.lt_two_pow_self.trans_le h
    have : 65536 * u ^ 7 < N := (Nat.le_mul_of_pos_right (65536 * u ^ 7)
      (Nat.succ_pos (Nat.log 2 u))).trans_lt h₂
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
  have hs : S.Nonempty := ⟨n₀, major n₀ hN⟩
  let n := S.max' hs
  have hbase : n₀ ≤ n := le_max' _ _ (major n₀ hN)
  have hn : 4 ≤ n := h₀.trans hbase
  have hu : 2 ^ (65536 * n ^ 7 * (Nat.log 2 n + 1)) ≤ N := (mem_filter.mp (max'_mem S hs)).2
  refine ⟨n, hbase, hu, ?_, ?_⟩
  · by_contra! h
    exact (Nat.lt_succ_self n).not_ge (le_max' _ _ (major _ h))
  let k := n ^ (84 * Nat.log (2 ^ (2 * n)) N)
  have hk := lengths n (lt_of_lt_of_le (by positivity) hu)
  by_cases h : k ≤ N
  · obtain ⟨P, hp, hw⟩ := green25_stretch n (Nat.log 2 n + 1) N k hn
      (Nat.lt_pow_succ_log_self (by decide) n) hu le_rfl h
    exact ⟨P, by rw [hp]; exact hk, hw⟩
  · refine ⟨⊥, ?_, ?_⟩
    · rw [Finpartition.card_bot]
      have hc : #(Icc 1 N) ≤ k := by simpa using (le_of_not_ge h)
      exact (Nat.pow_le_pow_left hc n).trans hk
    · have hs' : sums (⊥ : Finpartition (Icc 1 N)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro u hx
        obtain ⟨s, hp, hmem⟩ := mem_biUnion.mp hx
        obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hp
        simp [mem_restricted] at hmem
      rw [hs', card_empty, mul_zero]
      exact lt_of_lt_of_le (by positivity) hu

end Scale
end Transfer
