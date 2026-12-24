import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2

/-!
# The trinomial obstruction (CasasAlvero R1.H1.R2.H1)

Reduction by @osvo. Proof: by the Erdos-Szekeres argument, `C(n,l)` and `C(n,m)` share a prime
`p`: `C(n,l) C(l,m) = C(n,m) C(n-m,l-m)`, so coprimality would give `C(n,l) ∣ C(n-m,l-m)`, but
`0 < C(n-m,l-m) < C(n,l)`. After cancelling `(B-1)^(n-l)` (here `B ≥ 2`), the prime `p` divides
the left side through `D^(n-m)`, while it divides neither `A - 1` nor `D - 1`.
-/

namespace W71Casas

/-- `C(n-m, l-m) < C(n, l)` for `0 < m < l` and `l + 1 < n`. -/
theorem small_lt (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l + 1 < n) :
    (n - m).choose (l - m) < n.choose l := by
  have h1 : (n - m).choose (l - m) = (n - m).choose (n - l) := by
    rw [← Nat.choose_symm (show l - m ≤ n - m by omega)]
    congr 1
    omega
  have h2 : n.choose l = n.choose (n - l) := (Nat.choose_symm (by omega)).symm
  rw [h1, h2]
  have h3 : (n - m).choose (n - l) ≤ (n - 1).choose (n - l) :=
    Nat.choose_le_choose _ (by omega)
  have h4 : (n - 1).choose (n - l) < n.choose (n - l) := by
    obtain ⟨a, ha⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n - l = b + 1 := ⟨n - l - 1, by omega⟩
    rw [hb, ha, Nat.choose_succ_succ', show a + 1 - 1 = a by omega]
    have : 0 < a.choose b := Nat.choose_pos (by omega)
    omega
  omega

/-- Erdos-Szekeres: `C(n, l)` and `C(n, m)` share a prime factor. -/
theorem common_prime (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l + 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose l ∧ p ∣ n.choose m := by
  have key : n.choose l * l.choose m = n.choose m * (n - m).choose (l - m) :=
    Nat.choose_mul (by omega)
  have hE : 0 < (n - m).choose (l - m) := Nat.choose_pos (by omega)
  by_contra hno
  have hcop : Nat.Coprime (n.choose l) (n.choose m) := by
    by_contra hc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hno ⟨p, hp, h1, h2⟩
  have hdvd : n.choose l ∣ (n - m).choose (l - m) :=
    hcop.dvd_of_dvd_mul_left ⟨l.choose m, by rw [← key]⟩
  have := Nat.le_of_dvd hE hdvd
  have := small_lt m l n hm hml hln
  omega

theorem trinomial (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l + 1 < n) :
    let A : ℤ := n.choose m
    let B : ℤ := l.choose m
    let D : ℤ := n.choose l
    (D * (B - 1)) ^ (n - m) * (A - B) ^ (n - l) ≠
      (A - 1) ^ (n - m) * ((D - 1) * (B - 1)) ^ (n - l) := by
  intro A B D heq
  obtain ⟨p, hp, hpD, hpA⟩ := common_prime m l n hm hml hln
  have hB2 : 2 ≤ l.choose m := by
    have := Nat.choose_pos (show m ≤ l by omega)
    have hne : l.choose m ≠ 1 := by
      intro h1
      rcases Nat.choose_eq_one_iff.mp h1 with h | h <;> omega
    omega
  have hB1 : (B - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ B := by
      show (2 : ℤ) ≤ ((l.choose m : ℕ) : ℤ)
      exact_mod_cast hB2
    omega
  have hsplit : n - m = (n - l) + (l - m) := by omega
  have hcancel : D ^ (n - m) * (B - 1) ^ (l - m) * (A - B) ^ (n - l) =
      (A - 1) ^ (n - m) * (D - 1) ^ (n - l) := by
    have hpow : (B - 1) ^ (n - l) ≠ 0 := pow_ne_zero _ hB1
    apply mul_right_cancel₀ hpow
    calc D ^ (n - m) * (B - 1) ^ (l - m) * (A - B) ^ (n - l) * (B - 1) ^ (n - l)
        = (D * (B - 1)) ^ (n - m) * (A - B) ^ (n - l) := by
          rw [mul_pow, hsplit, pow_add (B - 1)]; ring
      _ = (A - 1) ^ (n - m) * ((D - 1) * (B - 1)) ^ (n - l) := heq
      _ = (A - 1) ^ (n - m) * (D - 1) ^ (n - l) * (B - 1) ^ (n - l) := by
          rw [mul_pow]; ring
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpD' : (p : ℤ) ∣ D := by
    show (p : ℤ) ∣ ((n.choose l : ℕ) : ℤ)
    exact_mod_cast hpD
  have hpA' : (p : ℤ) ∣ A := by
    show (p : ℤ) ∣ ((n.choose m : ℕ) : ℤ)
    exact_mod_cast hpA
  have hl : (p : ℤ) ∣ D ^ (n - m) * (B - 1) ^ (l - m) * (A - B) ^ (n - l) := by
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_right
    exact dvd_pow hpD' (by omega)
  rw [hcancel] at hl
  have hnot1 : ¬ (p : ℤ) ∣ 1 := by
    intro h
    exact hpZ.not_isUnit (isUnit_of_dvd_one h)
  rcases hpZ.dvd_or_dvd hl with h | h
  · have h' := hpZ.dvd_of_dvd_pow h
    exact hnot1 (by simpa using dvd_sub hpA' h')
  · have h' := hpZ.dvd_of_dvd_pow h
    exact hnot1 (by simpa using dvd_sub hpD' h')

end W71Casas

theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2.H1 := by
  intro m l n hm hml hln
  exact W71Casas.trinomial m l n hm hml hln
