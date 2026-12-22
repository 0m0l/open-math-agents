import OMAReductions.R_mo_306499_R1

-- Step mo-306499.R1.H1: hypothesis H1 of reduction mo-306499.R1
-- Credit: @StefanSpengler
-- H1 := ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) → OMA.S_mo_306499.t (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x

/-!
# The one-step formula for the exp-divisor game

For `a` not a perfect power, the solutions of `c ^ d = a ^ g` (with `g ≠ 0`) are exactly
`d ∣ g`, `c = a ^ (g / d)`. So the proper exp-divisors of `a ^ g` are the divisors of `g` and
the powers `a ^ e` for the proper divisors `e` of `g`, and `t (a ^ g)` is the product over the
union of the two sets.
-/

namespace OMA.Aux_mo_306499_R1_H1

open Finset

/-- A number that is not a perfect power is at least `2`. -/
theorem two_le_of_nonpow {a : ℕ} (ha : ∀ b k : ℕ, b ^ k = a → k = 1) : 2 ≤ a := by
  by_contra h
  have h01 : a = 0 ∨ a = 1 := by omega
  rcases h01 with rfl | rfl
  · have := ha 0 2 (by norm_num)
    omega
  · have := ha 1 2 (by norm_num)
    omega

/-- The solutions of `c ^ d = a ^ g` when `a` is not a perfect power. -/
theorem eq_pow_of_pow_eq {a g c d : ℕ} (ha : ∀ b k : ℕ, b ^ k = a → k = 1) (hg : g ≠ 0)
    (h : c ^ d = a ^ g) : d ∣ g ∧ c = a ^ (g / d) := by
  obtain ⟨z, hz1, hz2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hg) h.symm
  have h1 : d / Nat.gcd g d = 1 := ha z _ hz1.symm
  have hdg : Nat.gcd g d = d := by
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right g d)
    rw [h1, one_mul] at h2
    exact h2
  have hdvd : d ∣ g := by
    rw [← hdg]
    exact Nat.gcd_dvd_left g d
  refine ⟨hdvd, ?_⟩
  rw [h1, pow_one] at hz1
  rw [hdg] at hz2
  rw [hz2, ← hz1]

/-- The proper exp-divisors of `a ^ g`. -/
theorem expDivisors_pow {a g : ℕ} (ha : ∀ b k : ℕ, b ^ k = a → k = 1) (hg : g ≠ 0) :
    OMA.S_mo_306499.expDivisors (a ^ g) =
      g.divisors ∪ g.properDivisors.image (fun e => a ^ e) := by
  have ha2 : 2 ≤ a := two_le_of_nonpow ha
  have hlt : g < a ^ g := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left ha2 g)
  ext x
  simp only [OMA.S_mo_306499.expDivisors, mem_erase, mem_biUnion, mem_filter, mem_product,
    mem_range, mem_insert, mem_singleton, mem_union, mem_image, Nat.mem_divisors,
    Nat.mem_properDivisors, Prod.exists]
  constructor
  · rintro ⟨hxn, c, d, ⟨-, hcd⟩, hx | hx⟩
    · obtain ⟨hdvd, hc'⟩ := eq_pow_of_pow_eq ha hg hcd
      right
      refine ⟨g / d, ⟨Nat.div_dvd_of_dvd hdvd, ?_⟩, ?_⟩
      · by_contra hge
        have hgd : g / d = g := le_antisymm (Nat.div_le_self _ _) (not_lt.mp hge)
        apply hxn
        rw [hx, hc', hgd]
      · rw [hx, hc']
    · left
      obtain ⟨hdvd, -⟩ := eq_pow_of_pow_eq ha hg hcd
      rw [hx]
      exact ⟨hdvd, hg⟩
  · rintro (⟨hx, -⟩ | ⟨e, ⟨he, heg⟩, rfl⟩)
    · have hxle : x ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hx
      refine ⟨by omega, a ^ (g / x), x, ⟨⟨?_, by omega⟩, ?_⟩, Or.inr rfl⟩
      · exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _))
      · rw [← pow_mul, Nat.div_mul_cancel hx]
    · refine ⟨?_, a ^ e, g / e, ⟨⟨?_, ?_⟩, ?_⟩, Or.inl rfl⟩
      · exact (Nat.pow_lt_pow_right (by omega) heg).ne
      · exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) heg.le)
      · have := Nat.div_le_self g e
        omega
      · rw [← pow_mul, Nat.mul_div_cancel' he]

end OMA.Aux_mo_306499_R1_H1

theorem OMA.solution : OMA.R_mo_306499_R1.H1 := by
  intro a g ha
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [OMA.S_mo_306499.t]
  · have ha2 : 2 ≤ a := OMA.Aux_mo_306499_R1_H1.two_le_of_nonpow ha
    have hlt : g < a ^ g := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left ha2 g)
    have h1 : ¬ a ^ g ≤ 1 := by omega
    simp only [OMA.S_mo_306499.t, if_neg h1]
    rw [OMA.Aux_mo_306499_R1_H1.expDivisors_pow ha hg.ne']
