import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H3.R1.H1`

We prove both parts of `H1`:
1. **Primitive-shift GCD factorization**: for any `k > 0` and strictly increasing positive
   `g : Fin k → ℕ`, let `d := Finset.univ.gcd g`. Since `g ⟨0, hk⟩ > 0` and `d ∣ g ⟨0, hk⟩`,
   we have `0 < d`. Setting `g' i := g i / d` satisfies `g i = d * g' i`, preserves strict
   monotonicity and positivity, and yields `Finset.univ.gcd g' = 1` because
   `d * Finset.univ.gcd g' ∣ d`.
2. **Canonical-residue congruence invariance**: if `a ≡ b [MOD q]` and `0 < q, d` with
   `1 ≤ a, b`, then `(a * d) % q = (b * d) % q`, and splitting on whether the common remainder
   is `0` or positive gives `(a * d - 1) % q = (b * d - 1) % q`.
-/

private lemma pred_mod_eq_of_mod_eq {q x y : ℕ} (hq : 0 < q) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x % q = y % q) : (x - 1) % q = (y - 1) % q := by
  have hpred : ∀ z : ℕ, 1 ≤ z →
      (z - 1) % q = if z % q = 0 then q - 1 else z % q - 1 := by
    intro z hz
    have hdiv := Nat.div_add_mod z q
    by_cases h0 : z % q = 0
    · rw [if_pos h0]
      rw [h0, add_zero] at hdiv
      have hqpos : 1 ≤ z / q := by
        by_contra hlt
        have hzero : z / q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
        rw [hzero, mul_zero] at hdiv
        omega
      have hz1 : z - 1 = q * (z / q - 1) + (q - 1) := by
        have h1 : q * (z / q) = q * (z / q - 1) + q := by
          calc q * (z / q) = q * ((z / q - 1) + 1) := by congr 1; omega
            _ = q * (z / q - 1) + q := by rw [mul_add, mul_one]
        omega
      rw [hz1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h0]
      have hlt : z % q < q := Nat.mod_lt z hq
      have hz1 : z - 1 = q * (z / q) + (z % q - 1) := by omega
      rw [hz1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hpred x hx, hpred y hy, hxy]

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H3_R1.H1 := by
  constructor
  · intro k g hk hmono hpos
    let d : ℕ := Finset.univ.gcd g
    have hd_dvd : ∀ i : Fin k, d ∣ g i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hzero : 0 ∣ g ⟨0, hk⟩ := by
        have h := hd_dvd ⟨0, hk⟩
        rw [hd0] at h
        exact h
      have hgi : g ⟨0, hk⟩ = 0 := zero_dvd_iff.mp hzero
      have hgt := hpos ⟨0, hk⟩
      omega
    let g' : Fin k → ℕ := fun i => g i / d
    have hg_eq : ∀ i : Fin k, g i = d * g' i := fun i =>
      (Nat.mul_div_cancel' (hd_dvd i)).symm
    have hmono' : StrictMono g' := by
      intro i j hij
      have hlt : d * g' i < d * g' j := by
        rw [← hg_eq i, ← hg_eq j]
        exact hmono hij
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hpos' : ∀ i : Fin k, 0 < g' i := by
      intro i
      by_contra h0
      have hg0 : g' i = 0 := by omega
      have hgi : g i = 0 := by rw [hg_eq i, hg0, mul_zero]
      have hgt := hpos i
      omega
    have hgcd' : Finset.univ.gcd g' = 1 := by
      let c : ℕ := Finset.univ.gcd g'
      have hdc_dvd : d * c ∣ d := by
        apply Finset.dvd_gcd
        intro i _
        rw [hg_eq i]
        exact mul_dvd_mul_left d (Finset.gcd_dvd (Finset.mem_univ i))
      obtain ⟨t, ht⟩ := hdc_dvd
      have hct : c * t = 1 := by
        have h1 : d * (c * t) = d * 1 := by
          calc d * (c * t) = d * c * t := (mul_assoc d c t).symm
            _ = d := ht.symm
            _ = d * 1 := (mul_one d).symm
        exact Nat.mul_left_cancel hd_pos h1
      exact Nat.eq_one_of_mul_eq_one_right hct
    exact ⟨d, g', hd_pos, hmono', hpos', hgcd', hg_eq⟩
  · intro q d a b hq hd ha hb hab
    have hmul : (a * d) % q = (b * d) % q := hab.mul_right d
    have hpred := pred_mod_eq_of_mod_eq hq (Nat.mul_pos ha hd) (Nat.mul_pos hb hd) hmul
    rw [hpred]
