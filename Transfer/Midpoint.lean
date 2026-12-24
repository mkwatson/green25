module
public import Transfer.Score

/-! Equal colours force an integral midpoint with large total score. -/
@[expose] public section
namespace Transfer
open Finset
variable {m d : ℕ}

/-- Integer part of the average of two digits. -/
def half (a b : Fin m) : Fin m := ⟨(a.val + b.val) / 2, by omega⟩

/-- Parity and the carry produced by the shift. -/
def mark (h a : Fin m) : Fin 2 × Bool :=
  (⟨a.val % 2, by omega⟩, decide (m ≤ a.val + h.val))

lemma aligned {h a b : Fin m} (he : mark h a = mark h b) :
    a.val + b.val = 2 * (half a b).val ∧
    (a + h).val + (b + h).val = 2 * (half a b + h).val ∧
    (a + h).val + b.val = (b + h).val + a.val := by
  have hp := congrArg (fun z => z.1.val) he
  have hw := congrArg Prod.snd he
  simp only [mark, decide_eq_decide] at hw
  simp only [mark] at hp
  simp only [Fin.val_add_eq_ite, half]
  split_ifs <;> omega

lemma gain {h a b : Fin m} (he : mark h a = mark h b) :
    score (a + h) + score (b + h) + 2 * m * (if a ≠ b then 1 else 0 : ℝ)
      ≤ 2 * score (half a b + h) := by
  obtain ⟨hp, hw, ha⟩ := aligned he
  have ht : ((a + h).val : ℝ) + (b + h).val = 2 * ((half a b + h).val : ℝ) := by
    exact_mod_cast hw
  have hs : (4 : ℝ) * (if a ≠ b then 1 else 0 : ℝ) ≤
      (((a + h).val : ℝ) - (b + h).val) ^ 2 := by
    split
    · have hr : (a + h).val + 2 ≤ (b + h).val ∨ (b + h).val + 2 ≤ (a + h).val := by omega
      have hr' : ((a + h).val : ℝ) + 2 ≤ (b + h).val ∨
          ((b + h).val : ℝ) + 2 ≤ (a + h).val := by exact_mod_cast hr
      rcases hr' with hl | hl <;> nlinarith
    · simpa using sq_nonneg (((a + h).val : ℝ) - (b + h).val)
  have hsq := congrArg (fun z : ℝ => (m : ℝ) * z ^ 2) ht
  unfold score
  linarith only [hsq, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

/-- Coordinatewise integer midpoint. -/
def mid (x y : Word m d) : Word m d := fun i => half (x i) (y i)

/-- Interpret a word as a base-`m` integer, least significant digit first. -/
def readout (x : Word m d) := ∑ i, (x i).val * m ^ i.val

lemma readout_surj [NeZero m] (n : ℕ) (hn : n < m ^ d) :
    ∃ x : Word m d, readout x = n := by
  have hm := NeZero.pos m
  induction d generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    refine ⟨Fin.elim0, ?_⟩
    simpa [readout] using (show 0 = n by omega)
  | succ d ih =>
    rw [pow_succ] at hn
    obtain ⟨x, hx⟩ := ih (n / m) ((Nat.div_lt_iff_lt_mul hm).mpr hn)
    refine ⟨Fin.cons (α := fun _ => Fin m) ⟨n % m, Nat.mod_lt n hm⟩ x, ?_⟩
    rw [readout, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ,
        pow_succ]
    simp_rw [← mul_assoc, ← sum_mul]
    rw [← readout, hx, mul_comm (n / m), Nat.mod_add_div]

variable [NeZero m]

omit [NeZero m] in
lemma midpoint {h : Fin m} {x y : Word m d} (hx : 0 ≤ total h x) (hy : 0 ≤ total h y)
    (hd : d < m * dist x y) (he : ∀ i, mark h (x i) = mark h (y i)) :
    mid x y ∈ rare m d ∧ readout x + readout y = 2 * readout (mid x y) := by
  constructor
  · refine (mem_rare _).mpr ⟨h, ?_⟩
    have hs := sum_le_sum (s := univ) fun i _ => gain (he i)
    simp only [sum_add_distrib, ← mul_sum, sum_boole] at hs
    have hd' : (d : ℝ) < m * (dist x y : ℝ) := by exact_mod_cast hd
    unfold total at hx hy ⊢
    unfold dist at hd'
    unfold mid
    linarith
  · rw [readout, readout, ← sum_add_distrib, readout, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul, (aligned (he i)).1, mul_assoc]
    rfl

/-- A shift, a parity and carry per digit, and the final colour index. -/
abbrev Palette (m d : ℕ) := Fin m × (Fin d → Fin 2 × Bool) × Fin (4 ^ d + 1)

theorem cube (m d : ℕ) [NeZero m] :
    ∃ F : Word m d → Palette m d, ∀ x y, F x = F y → x ≠ y →
      mid x y ∈ rare m d ∧ readout x + readout y = 2 * readout (mid x y) := by
  choose r hr using (chooseShift (m := m) (d := d))
  obtain ⟨c, hc⟩ := code (m := m) d
  refine ⟨fun x => (r x, fun i => mark (r x) (x i), c x), ?_⟩
  intro x y he hn
  obtain ⟨h1, h2, h3⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have hy := hr y
  rw [← h1] at hy h2
  exact midpoint (hr x) hy (hc _ _ h3 hn) (congrFun h2)

end Transfer
