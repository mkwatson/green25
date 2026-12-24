module
public import Transfer.Balls
public import Transfer.Budget
public import Transfer.Property

/-! Uniform finite bound for every length, with the cube of the palette bit count. -/
@[expose] public section
open Finset Real
namespace Transfer.Tuned
open Shell
noncomputable section
variable {L t n d N k : ℕ}

lemma band (H : Budget L t n d) {X : Type} [Fintype X] {J : ℕ} (hJ : 4 * J ≤ 5 * n)
    (v : X → V d)
    (hM : Fintype.card X = (2 ^ n) ^ d) (s : ℝ) (hs : 0 < s) :
    ∃ (f : X → Fin (2 ^ fee n d)) (T : Finset X),
      21 * 2 ^ (t / 64) * J*#T ≤ Fintype.card X ∧
      ∀ x y, f x = f y → s ≤ 2 * Dist.dist (v x) (v y) → Dist.dist (v x) (v y) ≤ s →
        ∀ w, v x + v y = v w + v w → w ∈ T := by
  have hn := H.pos
  have hδ : 1 / (n : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : 1 ≤
      1 * n)
  let M := ((2 : ℝ) ^ n) ^ d
  have hb : (Fintype.card X : ℝ) * innerFactor (1 / (n : ℝ)) ^ d ≤ M / exp (33 * t / 32) := by
    rw [hM, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left H.inner (by unfold M; positivity : 0 ≤ M)).trans_eq (by ring)
  obtain ⟨k, T, f, hf, hg, hk, hT⟩ := cover (P := (1 + 1 / (n : ℝ)) ^ d) v
    (show 0 < (n : ℝ) * s by positivity) (by positivity) hδ (by positivity)
    (by unfold M; positivity) le_rfl hb univ
  rw [show 1 / (n : ℝ) * (n * s) = s by field_simp] at hg
  rw [card_univ, hM, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hk hT
  have hk' : k ≤ 2 ^ fee n d := by exact_mod_cast hk.trans H.outer
  refine ⟨fun x => ⟨f x, (hf x (mem_univ x)).trans_le hk'⟩, T, ?_, ?_⟩
  · rw [hM]
    have h : 21 * (2 : ℝ) ^ (t / 64) * J * T.card ≤ M := by
      apply (mul_le_mul_of_nonneg_left hT (by positivity :
        (0 : ℝ) ≤ 21 * 2 ^ (t / 64) * J)).trans
      calc
        _ ≤ 21 * (2 : ℝ) ^ (t / 64) * J * (8 * (M / exp (33 * t / 32)) * 2 ^ (t + 1)) := by
          have := H.length
          have : 0 < M := by unfold M; positivity
          gcongr
        _ = (21 * (2 : ℝ) ^ (t / 64) * J * 8 * 2 ^ (t + 1)) * (M / exp (33 * t / 32)) := by ring
        _ ≤ exp (33 * t / 32) * (M / exp (33 * t / 32)) :=
          mul_le_mul_of_nonneg_right (H.allowance hJ) (by unfold M; positivity)
        _ = _ := mul_div_cancel₀ _ (exp_pos _).ne'
    unfold M at h
    exact_mod_cast h
  · intro x y he
    exact hg x (mem_univ _) y (mem_univ _) (congrArg Fin.val he)

lemma finish {C : Type} [Fintype C]
    (lo : (2 ^ n) ^ d ≤ N) (hi : N < (2 ^ n) ^ (d + 1))
    (hc : 2 ^ n * Fintype.card C ≤ k) (hkN : k ≤ N)
    (T : Finset (Word (2 ^ n) d)) (F : Word (2 ^ n) d → C)
    (hF : ∀ x y, F x = F y → x ≠ y →
      mid x y ∈ T ∧ readout x + readout y = 2 * readout (mid x y))
    (hT : 21 * 2 ^ (t / 64) * #T ≤ (2 ^ n) ^ d) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * 2 ^ (t / 64) * #(sums P) < N := by
  classical
  obtain ⟨P, hp, hs⟩ := blocks lo hi hc hkN T F hF
  refine ⟨P, hp, ?_⟩
  have hn : 0 < N := lt_of_lt_of_le (by positivity) lo
  suffices 10 * 2 ^ (t / 64) * #(sums P) * (2 ^ n) ^ d < N * (2 ^ n) ^ d from
      Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 10 * 2 ^ (t / 64) * (#(sums P) * (2 ^ n) ^ d) := by ring
    _ ≤ 10 * 2 ^ (t / 64) * (2 * N*#T) := Nat.mul_le_mul_left _ hs
    _ = N * (20 * 2 ^ (t / 64) * #T) := by ring
    _ < N * (2 ^ n) ^ d := Nat.mul_lt_mul_of_pos_left (by
      have : 0 < (2 ^ n) ^ d := by positivity
      linarith only [hT, this]) hn

theorem intervals (H : Budget L t n d) (hwidth : 22 * t ≤ n)
    (lo : (2 ^ n) ^ d ≤ N) (hi : N < (2 ^ n) ^ (d + 1))
    (hk : 2 ^ cost t n d ≤ k) (hkN : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * 2 ^ (t / 64) * #(sums P) < N := by
  have hM : Fintype.card (Word (2 ^ n) d) = (2 ^ n) ^ d := by simp [Word]
  have hj : 0 < bands n t := by unfold bands; omega
  have hd : d ≤ 2 ^ (t + 1) :=
    (Nat.le_mul_of_pos_left d H.pos).trans (H.short.trans H.bits.le)
  have hD : t + 1 + 2 * n ≤ 2 * (bands n t - 1) := by have := H.large; unfold bands; omega
  have hj' : 4 * bands n t ≤ 5 * n := by have := H.large; unfold bands; omega
  obtain ⟨f, T, hT, hf⟩ := assemble (F := 21 * 2 ^ (t / 64)) hj point (band H hj' point hM)
  obtain ⟨F, hF⟩ := parity f T (fun x y h hne =>
    hf x y h (spread hd hD x y hne).1 (spread hd hD x y hne).2)
  have hc : 2 ^ n * Fintype.card ((Fin d → Fin 2) × (Fin (bands n t) → Fin (2 ^ fee n d))) ≤ k := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact hk
  exact finish lo hi hc hkN T F hF (hT.trans hM.le)

end

end Transfer.Tuned

namespace Green25
open Transfer.Tuned

/-- The result holds for every admissible number of parts at or above the cutoff. -/
theorem upper (N : ℕ) (h : 2 ^ 40 ≤ Nat.log 2 N) :
    let L := Nat.log 2 N
    let t := Nat.log 2 L
    ∃ b : ℕ, b ^ 3 ≤ 512 * L ^ 2 * t ∧ 2 ^ b ≤ N ∧ ∀ k, 2 ^ b ≤ k → k ≤ N →
      ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧
        10 * 2 ^ (t / 64) * #(P.parts.biUnion Finset.restrictedSumset) < N := by
  intro L t
  have hp : N ≠ 0 := by
    intro e
    rw [e, Nat.log_zero_right] at h
    exact (by decide : ¬2 ^ 40 ≤ (0 : ℕ)) h
  obtain ⟨n, d, H, hw, hh⟩ := chooseWidth h
  have hl : 2 ^ L ≤ N := Nat.pow_log_le_self _ hp
  have hu : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨cost t n d, (H.fit hw hh).2, (Nat.pow_le_pow_right (by decide) (H.fit hw hh).1).trans hl,
      ?_⟩
  intro k hk hkN
  exact intervals H hw
    (by rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) H.short).trans hl)
    (by rw [← pow_mul]; exact hu.trans_le (Nat.pow_le_pow_right (by decide) H.long)) hk hkN

end Green25
