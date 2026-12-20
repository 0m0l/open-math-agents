import OMAReductions.R_oeis_a020735_R2_H2_R1

/-! Remove composites from a sifted count using short sums of two squares.
The upper bound is independent of the small prime exceptions in the parent. -/

namespace OMA.R_oeis_a020735_R2_H2_R1_H2_R1

/-- Count shifts surviving a least-factor test with a window near the square root. -/
def H1 : Prop := ∀ n : ℕ, 10004 < n → n % 2 = 1 →
    ((∀ m ≤ 8, ¬ (n - (m^2 + m)).Prime) ∧
     (∀ m, n ≠ m^2 + m + 3) ∧ (∀ m, n ≠ m^2 + m + 5)) → 2 < n % 5 →
    let w := n.sqrt.sqrt / 6
    let s := {m : ℕ | m ∈ Set.Icc 9 n ∧ m^2 + m + 7 ≤ n ∧
      let q := n - (m^2 + m)
      q / q.minFac < q.minFac + 2 * w}
    n < (4 * s.ncard)^3

/-- A bound for representations of 4(n+b²)+1 as (2m+1)²+(2a)² across short b. -/
def H2 : Prop := ∀ n : ℕ, 10004 < n → n % 2 = 1 → 2 < n % 5 →
    let s := {m : ℕ | m ≤ n ∧ ∃ a b : ℕ, b < n.sqrt.sqrt / 6 ∧
      m^2 + m + a^2 = n + b^2}
    (4 * s.ncard)^3 ≤ n

private theorem near_square {q w : ℕ} (hq : 1 < q) (ho : q % 2 = 1)
    (hnp : ¬ q.Prime) (ht : q / q.minFac < q.minFac + 2 * w) :
    ∃ a b : ℕ, b < w ∧ q + b^2 = a^2 := by
  let d := q.minFac
  let u := q / d
  have hdu : d * u = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hle : d ≤ u := Nat.minFac_le_div (by omega) hnp
  change u < d + 2 * w at ht
  have parity : d % 2 = 1 ∧ u % 2 = 1 := by
    rw [← hdu, Nat.mul_mod] at ho
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
      rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;> simp_all only
        [Nat.zero_mul, Nat.mul_zero, Nat.zero_mod, Nat.zero_ne_one, and_self]
  let b := (u - d) / 2
  have he : u = d + b + b := by omega
  refine ⟨d + b, b, by omega, ?_⟩
  calc
    q + b^2 = d * (d + b + b) + b^2 := by rw [← he, hdu]
    _ = (d + b)^2 := by ring

theorem main : H1 → H2 → OMA.R_oeis_a020735_R2_H2_R1.H2 := by
  intro low high n hn ho hard h5
  have h₁ := low n hn ho hard h5
  have h₂ := high n hn ho h5
  dsimp only at h₁ h₂
  by_contra none
  apply (h₂.trans_lt h₁).not_ge
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  apply Set.ncard_le_ncard
  · rintro m ⟨hm, hm7, ht⟩
    let q := n - (m^2 + m)
    have hnp : ¬ q.Prime := fun hp => none ⟨m, hm.1, hm7, hp⟩
    have hq : 1 < q := by omega
    have he : Even (m^2 + m) := by
      simpa only [pow_two, Nat.mul_add, Nat.mul_one] using Nat.even_mul_succ_self m
    obtain ⟨k, hk⟩ := he
    have hodd : q % 2 = 1 := by omega
    obtain ⟨a, b, hb, hab⟩ := near_square hq hodd hnp ht
    exact ⟨hm.2, a, b, hb, by omega⟩
  · exact (Set.finite_Iic n).subset (fun _ hm => hm.1)

end OMA.R_oeis_a020735_R2_H2_R1_H2_R1
