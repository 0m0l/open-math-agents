import OMAReductions.R_oeis_a087670_R1

/-! Remove already canceled factors. Before the first cancellation,
the only source of a new prime factor is the floor of the current
rational iterate. Separate prime-power denominators, where testing a
single residue suffices, from denominators with several prime factors. -/
namespace OMA.R_oeis_a087670_R1_H2_R1
open OMA.S_oeis_a087670

def H1 : Prop := ∀ p e u : ℕ, p.Prime → Odd p → 2≤e → Nat.Coprime u (p^e) →
  (∃ n k : ℕ, 0<n ∧ b n k = (u:ℚ)/(p^e : ℕ)) →
  ∃ t : ℕ, ((((fun v : ℕ => v*(v/p^e))^[t] u)/p^e)%p)=0

def H2 : Prop := ∀ d u : ℕ, Odd d → 1<d → ¬d.Prime →
  (¬ ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ d=p^e) → Nat.Coprime u d →
  (∃ n k : ℕ, 0<n ∧ b n k = (u:ℚ)/d) →
  ∃ t : ℕ, 1 < Nat.gcd d (((fun v : ℕ => v*(v/d))^[t] u)/d)

theorem main : H1 → H2 → OMA.R_oeis_a087670_R1.H2 := by
  intro one many d u odd hd composite reach
  by_cases coprime : Nat.Coprime u d
  · by_cases power : ∃ p e : ℕ, p.Prime ∧ 2≤e ∧ d=p^e
    · obtain ⟨p,e,pp,he,rfl⟩ := power
      have pd : p∣p^e := dvd_pow_self _ (by omega)
      have op : Odd p := by
        apply pp.odd_of_ne_two
        intro hp
        apply Nat.not_even_iff_odd.mpr odd
        apply even_iff_two_dvd.mpr
        simpa only [hp] using (dvd_pow_self 2 (by omega : e≠0))
      obtain ⟨t,ht⟩ := one p e u pp op he coprime reach
      refine ⟨t+1,p,pp,pd,?_⟩
      rw [Function.iterate_succ_apply']
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero ht) _
    · obtain ⟨t,ht⟩ := many d u odd hd composite power coprime reach
      obtain ⟨p,pp,hp⟩ := Nat.exists_prime_and_dvd (show Nat.gcd d _ ≠ 1 from ne_of_gt ht)
      refine ⟨t+1,p,pp,hp.trans (Nat.gcd_dvd_left _ _),?_⟩
      rw [Function.iterate_succ_apply']
      exact dvd_mul_of_dvd_right (hp.trans (Nat.gcd_dvd_right _ _)) _
  · change Nat.gcd u d ≠ 1 at coprime
    obtain ⟨p,pp,hp⟩ := Nat.exists_prime_and_dvd coprime
    exact ⟨0,p,pp,hp.trans (Nat.gcd_dvd_right _ _),hp.trans (Nat.gcd_dvd_left _ _)⟩

end OMA.R_oeis_a087670_R1_H2_R1
