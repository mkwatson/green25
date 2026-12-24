module
public import Transfer.Code

/-! A rotation maximizing a periodic parabola has few digits next to a cut. -/
@[expose] public section
open Finset
namespace Transfer.Scale
noncomputable section
variable {p n d m h r u : ℕ}

/-- The quadratic weight `r (p - r)` on a period of length `p`. -/
def arc (p r : ℕ) : ℝ := (r : ℝ) * ((p : ℝ) - r)

/-- The residue lies within the specified margin of an endpoint. -/
def near (p u r : ℕ) : Prop := r < u ∨ p ≤ r + u
instance : Decidable (near p u r) := by unfold near; infer_instance

lemma bend (hr : r < p) (hu : 4 * u ≤ p) :
    (if near p u r then 2 * (p : ℝ) * u else 0) ≤
    arc p ((r + 2 * u) % p) + arc p ((r + (p - 2 * u)) % p) - 2 * arc p r + 8 * (u : ℝ) ^ 2 := by
  have plus : (r + 2 * u) % p = if p ≤ r + 2 * u then r + 2 * u - p else r + 2 * u := by
    split
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have minus : (r + (p - 2 * u)) % p = if 2 * u ≤ r then r - 2 * u else p + r - 2 * u := by
    split
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [plus, minus]
  have hp : (0 : ℝ) ≤ p := by positivity
  unfold arc near
  split_ifs with ha hb hc <;> try omega
  all_goals
    repeat rw [Nat.cast_sub (by omega)]
    push_cast
    try linarith only
  all_goals
    first
    | have lt : (r : ℝ) ≤ u := by exact_mod_cast (by omega : r ≤ u)
      nlinarith
    | have gt : (p : ℝ) ≤ (r : ℝ) + u := by exact_mod_cast (by omega : p ≤ r + u)
      nlinarith
    | have le : (r : ℝ) ≤ 2 * u := by exact_mod_cast (by omega : r ≤ 2 * u)
      nlinarith
    | have ge : (p : ℝ) ≤ (r : ℝ) + 2 * u := by exact_mod_cast (by omega : p ≤ r + 2 * u)
      nlinarith

/-- Sum of the arc weights after a common shift modulo `p`. -/
def energy (p h : ℕ) (x : Word m d) := ∑ i, arc p (((x i).val + h) % p)

/-- A shift maximizing the arc energy. -/
def Best (p : ℕ) (x : Word m d) (h : ℕ) := ∀ a, energy p a x ≤ energy p h x

lemma bestExists [NeZero m] (hp : p ∣ m) (x : Word m d) :
    ∃ h : Fin m, Best p x h.val := by
  obtain ⟨h, _, he⟩ := exists_max_image (univ : Finset (Fin m)) (fun t => energy p t.val x)
    univ_nonempty
  refine ⟨h, fun a => ?_⟩
  let t : Fin m := ⟨a % m, Nat.mod_lt _ (NeZero.pos m)⟩
  apply le_trans _ (he t (mem_univ _))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  change arc p (((x i).val + a) % p) = arc p (((x i).val + a % m) % p)
  rw [Nat.add_mod (x i).val a p, Nat.add_mod (x i).val (a % m) p, Nat.mod_mod_of_dvd _ hp]

/-- Coordinates near a cut after the common shift. -/
def edge (p n h : ℕ) (x : Word m d) : Finset (Fin d) :=
  univ.filter fun i => near p (p / n) (((x i).val + h) % p)

lemma Best.edges {x : Word m d} (he : Best p x h) (hn : 4 ≤ n) (hp : 0 < p) :
    n * #(edge p n h x) ≤ 4 * d := by
  let u := p / n
  have hu : n * u ≤ p := Nat.mul_div_le _ _
  have hu' : 4 * u ≤ p := (Nat.mul_le_mul_right _ hn).trans hu
  by_cases h0 : u = 0
  · have hE : edge p n h x = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i _
      simp [near, show p / n = 0 from h0, Nat.mod_lt _ hp]
    simp [hE]
  have hplus := he (h + 2 * u)
  have hminus := he (h + (p - 2 * u))
  have ht := sum_le_sum (s := univ) fun (i : Fin d) _ =>
    bend (Nat.mod_lt ((x i).val + h) hp) hu'
  simp only [Nat.mod_add_mod, add_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter] at ht
  change 2 * (p : ℝ) * ((edge p n h x).card * (u : ℝ)) ≤
    energy p (h + 2 * u) x + energy p (h + (p - 2 * u)) x - 2 * energy p h x + 8 * (d * (u : ℝ) ^
        2) at ht
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hb : (p : ℝ) * (edge p n h x).card ≤ 4 * d * (u : ℝ) := by
    apply le_of_mul_le_mul_right _ hu0
    linarith
  have hb' : p * (edge p n h x).card ≤ 4 * d * u := by exact_mod_cast hb
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h0)
  exact le_trans (by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ hu) hb'

end

end Transfer.Scale
