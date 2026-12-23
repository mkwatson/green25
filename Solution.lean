module

public import Transfer.Upper

public section
namespace Green25

/--
Write $L=\lfloor\log_2 N\rfloor$ and $t=\lfloor\log_2 L\rfloor$. For $L\ge 2^{40}$,
there is a cutoff $2^b \le N$ with $b^3 \le 512 L^2 t$. For every $2^b \le k \le N$,
some partition into $k$ parts has fewer than $N/10$ distinct restricted sums.
-/
theorem green_25.variants.upper_subpower (N : ℕ) (h : 2 ^ 40 ≤ Nat.log 2 N) :
    let L := Nat.log 2 N
    let t := Nat.log 2 L
    ∃ b : ℕ, b ^ 3 ≤ 512 * L ^ 2 * t ∧ 2 ^ b ≤ N ∧
      ∀ k : ℕ, 2 ^ b ≤ k → k ≤ N → ¬ Property25 k N := by
  intro L t
  obtain ⟨b, hb, hN, parts⟩ := upper N h
  refine ⟨b, hb, hN, ?_⟩
  intro k hk hkN good
  obtain ⟨P, hP, small⟩ := parts k hk hkN
  exact small.not_ge ((good.2.2 P hP).trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right 10 (by positivity))))

end Green25
