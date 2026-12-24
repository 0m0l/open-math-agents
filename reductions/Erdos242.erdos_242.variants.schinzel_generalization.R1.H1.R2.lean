import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1

/-!
Large prime factors suffice by scaling. For each remaining prime we need
only one usable power, since its expansion scales to every multiple.
If all maximal prime powers are at most B then n divides B factorial.
-/

open Filter

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R2

def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∀ᶠ p : ℕ in atTop,
    p.Prime → 0 < p%a → p%a+2 < a →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a/p : ℚ) = 1/x+1/y+1/z

def H2 : Prop :=
  ∀ a p : ℕ, 4 ≤ a → p.Prime →
    ∃ k : ℕ, (∀ d : ℕ, d ∣ p^k → 2*a ≤ d → 0 < d%a ∧ d%a+2 < a) →
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
        (a/(p^k : ℕ) : ℚ) = 1/x+1/y+1/z

def H3 : Prop :=
  ∀ B n : ℕ, B.factorial < n →
    ∃ p k : ℕ, p.Prime ∧ p^k ∣ n ∧ B < p^k

section Proof

private theorem large_power : H3 := by
  intro B n hn
  have hpos := Nat.factorial_pos B
  have hn0 : n ≠ 0 := by omega
  by_contra! h
  suffices n ∣ B.factorial from (not_le_of_gt hn) (Nat.le_of_dvd hpos this)
  apply (Nat.factorization_le_iff_dvd hn0 hpos.ne').mp
  intro p
  by_cases hp : p.Prime
  · apply (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    exact Nat.dvd_factorial (pow_pos hp.pos _)
      (h p _ hp ((hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem scale_expansion {a d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (h : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a/d : ℚ) = 1/x+1/y+1/z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a/n : ℚ) = 1/x+1/y+1/z := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨x,y,z,hx,hxy,hyz,hEq⟩ := h
  have hk0 : 0 < k := by
    by_contra! h
    have hk' := Nat.eq_zero_of_le_zero h
    rw [hk',mul_zero] at hk
    omega
  refine ⟨x*k,y*k,z*k,(Nat.mul_pos (by omega) hk0),Nat.mul_lt_mul_of_pos_right hxy hk0,
    Nat.mul_lt_mul_of_pos_right hyz hk0,?_⟩
  have hh := congrArg (fun r : ℚ => r/(k : ℚ)) hEq
  simpa only [hk,Nat.cast_mul,div_div,add_div] using hh

theorem main : H1 → H2 → H3 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1.H1 := by
  intro hPrime hFixed hPower a ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hPrime a ha)
  choose! e he using fun (p : ℕ) (hp : p.Prime) => hFixed a p ha hp
  let M := max N (2*a)
  let B := (Finset.range M).sup (fun p => p ^ e p)
  filter_upwards [eventually_gt_atTop B.factorial] with n hn
  intro hDiv
  obtain ⟨p,k,hp,hd,hbig⟩ := hPower B n hn
  have hnpos : 0 < n := lt_trans (Nat.factorial_pos B) hn
  by_cases hM : M ≤ p
  · have hk : k ≠ 0 ∨ p^k = 1 := by
      by_cases h : k = 0 <;> simp [h]
    have hB : 1 ≤ B := by
      have hm : 1 < M := by unfold M; omega
      exact le_trans (show 1 ≤ 1 ^ e 1 by simp)
        (Finset.le_sup (f := fun q => q ^ e q) (Finset.mem_range.mpr hm))
    have hpn : p ∣ n := dvd_trans (dvd_pow_self p (hk.resolve_right (by omega))) hd
    obtain ⟨hl,hr⟩ := hDiv p hpn (le_trans (le_max_right _ _) hM)
    exact scale_expansion hnpos hpn (hN p (le_trans (le_max_left _ _) hM) hp hl hr)
  · have hb : p ^ e p ≤ B := Finset.le_sup (f := fun q => q ^ e q)
      (Finset.mem_range.mpr (lt_of_not_ge hM))
    have hek : e p ≤ k := by
      by_contra! h
      exact (not_le_of_gt hbig) ((Nat.pow_le_pow_right hp.pos h.le).trans hb)
    have hdn : p ^ e p ∣ n := dvd_trans (pow_dvd_pow p hek) hd
    exact scale_expansion hnpos hdn (he p hp (fun d h => hDiv d (dvd_trans h hdn)))

end Proof

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1_H1_R2
