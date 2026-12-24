import OMAReductions.R_oeis_a332786_R1_H1_R2

/-!
A332786, prime-index obstruction. Both remaining tests use integer recurrences.
Here b(n) is n! times the weighted sum before subtracting 1/n, and h(n)
is n! times the nth harmonic number. The first test links their low digits.
The second needs higher precision only on the exceptional harmonic indices.
The factor 7 retains the exceptional prime 7 without any cancellation.
-/

namespace OMA.R_oeis_a332786_R1_H1_R2_H2_R2

open OMA.S_oeis_a332786

/-- A low-order congruence after clearing denominators. -/
def H1 : Prop :=
  ∀ b h : ℕ → ℤ, b 0 = 0 →
    (∀ n : ℕ, b (n+1) = (n+1 : ℤ) * b n + (n.factorial : ℤ) * 2^n) →
    h 0 = 0 → (∀ n : ℕ, h (n+1) = (n+1 : ℤ) * h n + n.factorial) →
    ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p : ℤ)^4 ∣ 8 * (b p - (p-1).factorial) - 7 * p * h (p-1)

/-- Exclude a sixth digit of divisibility only at the harmonic exceptions. -/
def H2 : Prop :=
  ∀ b h : ℕ → ℤ, b 0 = 0 →
    (∀ n : ℕ, b (n+1) = (n+1 : ℤ) * b n + (n.factorial : ℤ) * 2^n) →
    h 0 = 0 → (∀ n : ℕ, h (n+1) = (n+1 : ℤ) * h n + n.factorial) →
    ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p : ℤ)^3 ∣ 7 * h (p-1) → ¬ (p : ℤ)^6 ∣ b p - (p-1).factorial

lemma weighted (b : ℕ → ℤ) (h0 : b 0 = 0)
    (hb : ∀ n : ℕ, b (n+1) = (n+1 : ℤ) * b n + (n.factorial : ℤ) * 2^n)
    (n : ℕ) : (b n : ℚ) =
      (n.factorial : ℚ) * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ)^(k-1) / k := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hs : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm : n+1 ∉ Finset.Icc 1 n := by simp
    rw [hb, hs, Finset.sum_insert hm, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    rw [ih]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

lemma clear_six (x : ℚ) (A : ℤ) (p : ℕ) (hp : p.Prime)
    (he : (A : ℚ) = (p.factorial : ℚ) * x)
    (hd : (p : ℤ)^5 ∣ x.num) : (p : ℤ)^6 ∣ A := by
  have den : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have eq : (A : ℚ) * x.den = (p.factorial : ℚ) * x.num := by
    rw [he, mul_assoc, ← (div_eq_iff den).mp (Rat.num_div_den x)]
  have eq' : A * (x.den : ℤ) = (p.factorial : ℤ) * x.num := by exact_mod_cast eq
  have en : A.natAbs * x.den = p.factorial * x.num.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs eq'
  have dn : p^5 ∣ x.num.natAbs := by
    obtain ⟨u, hu⟩ := hd
    refine ⟨u.natAbs, ?_⟩
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hu
  have dp : p ∣ x.num.natAbs := (dvd_pow_self p (by decide : 5 ≠ 0)).trans dn
  have co : p.Coprime x.den := x.reduced.coprime_dvd_left dp
  have big : p^6 ∣ A.natAbs * x.den := by
    rw [en, show p^6 = p * p^5 by ring]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial hp.pos le_rfl) dn
  have dn6 := (co.pow_left 6).dvd_of_dvd_mul_right big
  have hz : (p : ℤ)^6 ∣ (A.natAbs : ℤ) := by exact_mod_cast dn6
  rw [Int.natCast_natAbs] at hz
  rcases le_total 0 A with ha | ha
  · rwa [abs_of_nonneg ha] at hz
  · simpa [abs_of_nonpos ha] using hz

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1_H1_R2.H2 := by
  intro low high p hp hp5 hd
  let b : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) 0
    (fun n t => (n+1 : ℤ) * t + (n.factorial : ℤ) * 2^n)
  let h : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) 0
    (fun n t => (n+1 : ℤ) * t + n.factorial)
  have hb (n : ℕ) : b (n+1) = (n+1 : ℤ) * b n + (n.factorial : ℤ) * 2^n := rfl
  have hh (n : ℕ) : h (n+1) = (n+1 : ℤ) * h n + n.factorial := rfl
  let x := (-1 / p : ℚ) + ∑ k ∈ Finset.Icc 1 p, (2 : ℚ)^(k-1) / k
  let A : ℤ := b p - (p-1).factorial
  have fac : (p.factorial : ℚ) = (p : ℚ) * (p-1).factorial := by
    have he := Nat.factorial_succ (p-1)
    rw [Nat.sub_add_cancel hp.pos] at he
    exact_mod_cast he
  have scale : (A : ℚ) = (p.factorial : ℚ) * x := by
    dsimp only [A, x]
    push_cast
    rw [weighted b rfl hb, fac]
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    <;> ring
  have six : (p : ℤ)^6 ∣ A := clear_six x A p hp scale hd
  have four : (p : ℤ)^4 ∣ A := (pow_dvd_pow (p : ℤ) (by decide : 4 ≤ 6)).trans six
  have link : (p : ℤ)^4 ∣ 8 * A - 7 * p * h (p-1) := low b h rfl hb rfl hh p hp hp5
  have mult : (p : ℤ)^4 ∣ 8 * A := dvd_mul_of_dvd_right four _
  have harm : (p : ℤ)^4 ∣ 7 * p * h (p-1) := by
    simpa only [sub_sub_cancel] using dvd_sub mult link
  have exc : (p : ℤ)^3 ∣ 7 * h (p-1) := by
    obtain ⟨z, hz⟩ := harm
    refine ⟨z, ?_⟩
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination hz
  exact high b h rfl hb rfl hh p hp hp5 exc six

end OMA.R_oeis_a332786_R1_H1_R2_H2_R2
