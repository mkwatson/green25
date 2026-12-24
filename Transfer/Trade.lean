module
public import Transfer.Near
public import Transfer.Upper

/-! A power saving with a cubic dependence on the reciprocal colour exponent. -/
@[expose] public section
open Finset
namespace Transfer.Tuned
open Shell
variable {L n t d k N p : ℕ}

lemma shortCode (H : Budget L t n d)
    (lo : (2 ^ n) ^ d ≤ N) (hi : N < (2 ^ n) ^ (d + 1))
    (hk : 2 ^ (8 * d) ≤ k) (hkN : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * 2 ^ (t / 64)*#(sums P) < N := by
  have hM : Fintype.card (Word (2 ^ n) d) = (2 ^ n) ^ d := by simp [Word]
  have hn := H.width
  have hd := H.spare
  have hJ : 4 * (n + 1) ≤ 5 * n := by omega
  obtain ⟨f, T, hT, hf⟩ := assemble (F := 21 * 2 ^ (t / 64)) (Nat.succ_pos n)
    Near.unitPoint (band H hJ Near.unitPoint hM)
  obtain ⟨g, hg⟩ := greedyBy (m := 2 ^ n) Near.energy Near.symm 1 d (8 ^ d)
    (by simpa only [one_mul] using (Near.count (m := 2 ^ n) (d := d)))
  let c := fun x => (g x, f x)
  have hmid (x y) (h : c x = c y) (hxy : x ≠ y)
      (w) (hw : point x + point y = point w + point w) : w ∈ T := by
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    have he := hg x y ha hxy
    rw [one_mul] at he
    obtain ⟨hl, hu⟩ := Near.spread (by omega) x y he
    apply hf x y hb hl hu w
    unfold Near.unitPoint
    rw [← smul_add, ← smul_add, hw]
  obtain ⟨F, hF⟩ := parity c T hmid
  refine finish lo hi ?_ hkN T F hF (hT.trans hM.le)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  have hf' : fee n d * (n + 1) ≤ 2 * d := by
    have hfee : 100 * n * fee n d ≤ 145 * d := Nat.mul_div_le _ _
    have he : 4 * (n + 1) ≤ 5 * n := by omega
    linarith only [hfee, Nat.mul_le_mul_right (fee n d) he, show 0 ≤ d by omega]
  have hu : 8 ^ d + 1 ≤ 2 ^ (3 * d + 1) := by
    rw [pow_succ, pow_mul]
    change 8 ^ d + 1 ≤ 8 ^ d * 2
    have : 0 < 8 ^ d := by positivity
    omega
  change fee n d * n.succ ≤ 2 * d at hf'
  apply le_trans _ hk
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu))).trans
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma halfExp (ht : 64 ≤ t) : t + 1 ≤ 2 ^ (t / 2) := by
  have h (j : ℕ) (hj : 4 ≤ j) : 2 * j + 2 ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have := h (t / 2) (by omega)
  omega

lemma parameters (hp : 0 < p) (hn : n = 8 * p)
    (hL : 33 * n ^ 3 * (64 + 6 * Nat.log 2 p) ≤ L) :
    ∃ d t, Budget L t n d ∧ 64 ≤ t ∧ L < 33 * n ^ 3 * (t + 1) := by
  have hn' : 8 ≤ n := by omega
  let t := L / (33 * n ^ 3)
  have ht : 64 + 6 * Nat.log 2 p ≤ t :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have hl : 33 * n ^ 3 * t ≤ L := Nat.mul_div_le _ _
  have hu : L < 33 * n ^ 3 * (t + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div L (33 * n ^ 3)
    have := Nat.mod_lt L (by positivity : 0 < 33 * n ^ 3)
    unfold t
    omega
  have hbits : L < 2 ^ (t + 1) := by
    have ha : 33 * n ^ 3 ≤ 2 ^ (18 + 3 * Nat.log 2 p) := by
      have he := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le 3
      rw [← pow_mul, show (Nat.log 2 p).succ * 3 = 3 + 3 * Nat.log 2 p by omega, pow_add] at he
      rw [hn, pow_add]
      linarith only [he, show 0 ≤ 2 ^ (3 * Nat.log 2 p) by positivity]
    apply hu.trans_le
    apply (Nat.mul_le_mul ha (halfExp (by omega : 64 ≤ t))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨L / n, t, ⟨by omega, hbits, hn', ?_, Nat.mul_div_le _ _, ?_⟩, by omega, hu⟩
  · rw [Nat.le_div_iff_mul_le (by omega)]
    linarith only [hl]
  · rw [mul_add, mul_one]
    have := Nat.mod_lt L (by omega : 0 < n)
    have := Nat.mod_add_div L n
    omega

end Transfer.Tuned

namespace Green25
open Transfer.Tuned

/-- In the regime k ≥ N^(1/p), the exponent saved in the union is at least
1/(2162688 p³). The required bit length is O(p³ log(2p)). -/
theorem power {p N k : ℕ} (hp : 0 < p)
    (hN : 16896 * p ^ 3 * (64 + 6 * Nat.log 2 p) ≤ Nat.log 2 N)
    (hk : N ≤ k ^ p) (hkN : k ≤ N) :
    let Q := 2162688 * p ^ 3
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧
      (10 * #(P.parts.biUnion Finset.restrictedSumset)) ^ Q * N < N ^ Q := by
  intro Q
  let n := 8 * p
  let L := Nat.log 2 N
  have hL : 33 * n ^ 3 * (64 + 6 * Nat.log 2 p) ≤ L := by
    rw [show 33 * n ^ 3 = 16896 * p ^ 3 by unfold n; ring]
    exact hN
  obtain ⟨d, t, H, ht, hu⟩ := parameters hp (show n = 8 * p from rfl) hL
  have hn : N ≠ 0 := by
    intro h
    rw [h, Nat.log_zero_right] at hN
    exact (not_lt.mpr hN) (by positivity)
  have lo : (2 ^ n) ^ d ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) H.short).trans (Nat.pow_log_le_self _ hn)
  have hi : N < (2 ^ n) ^ (d + 1) := by
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
      (Nat.pow_le_pow_right (by decide) H.long)
  have hc : 2 ^ (8 * d) ≤ k := by
    by_contra! h
    apply (Nat.pow_lt_pow_left h hp.ne').not_ge
    rw [← pow_mul, show 8 * d * p = n * d by unfold n; ring, pow_mul]
    exact lo.trans hk
  obtain ⟨P, hP, hU⟩ := shortCode H lo hi hc hkN
  refine ⟨P, hP, ?_⟩
  have hQ : L + 1 ≤ t / 64 * Q := by
    calc
      _ ≤ 33 * n ^ 3 * (t + 1) := hu
      _ ≤ 33 * n ^ 3 * (128 * (t / 64)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by unfold n Q; ring
  have hpow : N ≤ (2 ^ (t / 64)) ^ Q := by
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide) hQ)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow)
  rw [← mul_pow, mul_right_comm]
  exact Nat.pow_lt_pow_left hU (by unfold Q; positivity)

end Green25
