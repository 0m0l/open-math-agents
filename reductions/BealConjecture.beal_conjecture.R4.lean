import FormalConjectures.Wikipedia.BealConjecture

/-!
# Reduction of the Beal Conjecture via Pairwise Coprimality and Exact Parity Symmetry

Proves unconditionally that any counterexample `A^x + B^y = C^z` (`x, y, z > 2`) with
`Finset.gcd {A, B, C} id = 1` is pairwise coprime and has exactly one even base among `A, B, C`.
Using `A ↔ B` symmetry, reduces the Beal conjecture to the two normalized parity branches:
`Even A ∧ Odd B ∧ Odd C` (`H1`) and `Odd A ∧ Odd B ∧ Even C` (`H2`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R4

open BealConjecture

private lemma pairwise_coprime_of_gcd_one {A B C x y z : ℕ}
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (heq : A ^ x + B ^ y = C ^ z) (hgcd : Finset.gcd {A, B, C} id = 1) :
    Nat.Coprime A B ∧ Nat.Coprime A C ∧ Nat.Coprime B C := by
  have hdvd_gcd : ∀ p : ℕ, p ∣ A → p ∣ B → p ∣ C → p ∣ 1 := by
    intro p hA hB hC
    rw [← hgcd]
    apply Finset.dvd_gcd
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
  have hcop : ∀ u v w e₁ e₂ e₃ : ℕ, 0 < e₁ → 0 < e₂ → 0 < e₃ →
      (u ^ e₁ + v ^ e₂ = w ^ e₃ ∨ u ^ e₁ + w ^ e₃ = v ^ e₂ ∨ w ^ e₃ + v ^ e₂ = u ^ e₁) →
      (∀ p : ℕ, p ∣ u → p ∣ v → p ∣ w → p ∣ 1) →
      Nat.Coprime u v := by
    intro u v w e₁ e₂ e₃ h1 h2 h3 hrel hdiv
    refine Nat.coprime_of_dvd fun p hp hpu hpv => ?_
    have hpu' : p ∣ u ^ e₁ := dvd_pow hpu (by omega)
    have hpv' : p ∣ v ^ e₂ := dvd_pow hpv (by omega)
    have hpw' : p ∣ w ^ e₃ := by
      rcases hrel with h | h | h
      · rw [← h]; exact dvd_add hpu' hpv'
      · exact (Nat.dvd_add_right hpu').mp (h ▸ hpv')
      · exact (Nat.dvd_add_left hpv').mp (h ▸ hpu')
    have hpw : p ∣ w := hp.dvd_of_dvd_pow hpw'
    exact hp.not_dvd_one (hdiv p hpu hpv hpw)
  refine ⟨?_, ?_, ?_⟩
  · exact hcop A B C x y z (by omega) (by omega) (by omega) (Or.inl heq) hdvd_gcd
  · exact hcop A C B x z y (by omega) (by omega) (by omega) (Or.inr (Or.inl heq))
      (fun p hA hC hB => hdvd_gcd p hA hB hC)
  · exact hcop B C A y z x (by omega) (by omega) (by omega) (Or.inr (Or.inl (by rw [add_comm]; exact heq)))
      (fun p hB hC hA => hdvd_gcd p hA hB hC)

private lemma exact_parity_of_coprime {A B C x y z : ℕ}
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (heq : A ^ x + B ^ y = C ^ z)
    (hAB : Nat.Coprime A B) (hAC : Nat.Coprime A C) (hBC : Nat.Coprime B C) :
    (Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C) := by
  have not_both_even : ∀ u v : ℕ, Nat.Coprime u v → ¬ (Even u ∧ Even v) := by
    intro u v huv ⟨hu, hv⟩
    have h2 : 2 ∣ Nat.gcd u v := Nat.dvd_gcd (even_iff_two_dvd.mp hu) (even_iff_two_dvd.mp hv)
    rw [huv.gcd_eq_one] at h2
    omega
  have hpow_mod : ∀ u e : ℕ, 0 < e → u ^ e % 2 = u % 2 := by
    intro u e he
    rw [Nat.pow_mod]
    have hlt : u % 2 < 2 := Nat.mod_lt u (by decide)
    interval_cases (u % 2)
    · rw [zero_pow (by omega)]; rfl
    · rw [one_pow]; rfl
  have hmod : (A % 2 + B % 2) % 2 = C % 2 := by
    have h1 := congrArg (· % 2) heq
    rw [Nat.add_mod, hpow_mod A x (by omega), hpow_mod B y (by omega), hpow_mod C z (by omega)] at h1
    exact h1
  rcases Nat.even_or_odd A with hA | hA <;>
    rcases Nat.even_or_odd B with hB | hB <;>
    rcases Nat.even_or_odd C with hC | hC
  · exact False.elim (not_both_even A B hAB ⟨hA, hB⟩)
  · exact False.elim (not_both_even A B hAB ⟨hA, hB⟩)
  · exact False.elim (not_both_even A C hAC ⟨hA, hC⟩)
  · exact Or.inl ⟨hA, hB, hC⟩
  · exact False.elim (not_both_even B C hBC ⟨hB, hC⟩)
  · exact Or.inr (Or.inl ⟨hA, hB, hC⟩)
  · exact Or.inr (Or.inr ⟨hA, hB, hC⟩)
  · exfalso
    rw [Nat.odd_iff] at hA hB hC
    omega

/-- Normalized even-left branch: no pairwise coprime positive integers `A, B, C` with `Even A`,
`Odd B`, `Odd C` satisfy `A^x + B^y = C^z` for `x, y, z > 2`. -/
def H1 : Prop :=
  ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    Even A → Odd B → Odd C →
    A ^ x + B ^ y ≠ C ^ z

/-- Even-sum branch: no pairwise coprime positive integers `A, B, C` with `Odd A`, `Odd B`,
`Even C` satisfy `A^x + B^y = C^z` for `x, y, z > 2`. -/
def H2 : Prop :=
  ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    Odd A → Odd B → Even C →
    A ^ x + B ^ y ≠ C ^ z

theorem main : H1 → H2 → type_of% @BealConjecture.beal_conjecture := by
  intro hEvenL hEvenR A B C x y z hA hB hC hx hy hz heq
  by_contra hle
  have hgcd_pos : 0 < Finset.gcd ({A, B, C} : Finset ℕ) id := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdA : (0 : ℕ) ∣ A := h0 ▸ Finset.gcd_dvd (by simp : A ∈ ({A, B, C} : Finset ℕ))
    exact hA (zero_dvd_iff.mp hdA)
  have hgcd1 : Finset.gcd ({A, B, C} : Finset ℕ) id = 1 := by omega
  obtain ⟨hAB, hAC, hBC⟩ := pairwise_coprime_of_gcd_one hx hy hz heq hgcd1
  rcases exact_parity_of_coprime hx hy hz heq hAB hAC hBC with
    ⟨hAe, hBo, hCo⟩ | ⟨hAo, hBe, hCo⟩ | ⟨hAo, hBo, hCe⟩
  · exact hEvenL hA hB hC hx hy hz hAB hAC hBC hAe hBo hCo heq
  · exact hEvenL hB hA hC hy hx hz hAB.symm hBC hAC hBe hAo hCo (by rw [add_comm]; exact heq)
  · exact hEvenR hA hB hC hx hy hz hAB hAC hBC hAo hBo hCe heq

end OMA.R_BealConjecture_beal_conjecture_R4
