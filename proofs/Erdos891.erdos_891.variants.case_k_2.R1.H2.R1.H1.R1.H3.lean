import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
private theorem excludeResidue {u x n m t r : ℕ}
    (h₁ : x^t ≡ 1 [MOD m]) (h₂ : u*x^r ≡ 1 [MOD m])
    (he : n = t * (n/t) + r) (hm : 1 < m)
    (hl : m + 1 < u*x^n) (hp : (u*x^n-1).Prime) : False := by
  have h : u*x^n ≡ 1 [MOD m] := by
    calc
      _ = u*((x^t)^(n/t)*x^r) := by rw [← pow_mul, ← pow_add, ← he]
      _ ≡ u*(1^(n/t)*x^r) [MOD m] := ((h₁.pow _).mul_right _).mul_left _
      _ ≡ 1 [MOD m] := by simpa using h₂
  have hd : m ∣ u*x^n-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ u*x^n)).mp h.symm
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1.H3 := by
  refine ⟨?_,?_,?_⟩
  · intro b hb hp h
    have h2 := hp.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := h2
    have h3 : ¬ 3 ∣ b := by
      intro hd
      have := (Nat.dvd_prime hp).mp hd
      omega
    by_contra ne
    have hne : b % 6 ≠ 3 := by
      intro hres
      exact h3 ⟨2*(b/6)+1,by omega⟩
    have he : b-1 = 6*((b-1)/6)+4 := by omega
    have hl : 3^4 ≤ 3^(b-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact excludeResidue (m:=7) (by decide) (by decide) he (by decide) (by omega) h
  · intro a ha _ h he
    have hen : a-1 = 10*((a-1)/10)+2 := by omega
    have hl : 2^4 ≤ 2^(a-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact excludeResidue (m:=11) (by decide) (by decide) hen (by decide) (by omega) h
  · intro a ha hp h
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    by_contra ne
    have he : a-2 = 4*((a-2)/4)+1 := by omega
    have hl : 2^4 ≤ 2^(a-2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact excludeResidue (m:=5) (by decide) (by decide) he (by decide) (by omega) h
