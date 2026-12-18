import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2

/-! A prime-factor condition for packing the terms of a nine-term window. -/

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R2.H1.R3 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R2.H1
-- Credit: @julianibarz

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R3

open Finset

/-- A positive proportion of nine-term windows at cofinally many scales are
smooth with a bounded total weight of the larger prime factors in each term. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ J : ℕ, ∃ Y ≥ J, 32 ≤ Y ∧
    Y^3 < C * ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
      ∀ i < 9,
        let factors := (m - i).primeFactorsList
        (∀ p ∈ factors, p ≤ Y) ∧
          (factors.map (fun p => if 2 * p^3 ≤ Y then 0 else if p^2 ≤ Y then 1 else 2)).sum ≤ 8)).card

/-- Pair the weight-one factors, give the weight-two factors separate places,
and fit the weight-zero factors into the four resulting factors. -/
def H2 : Prop :=
  ∀ (Y : ℕ) (l : List ℕ), 1 ≤ Y →
    (∀ p ∈ l, 0 < p ∧ p ≤ Y) →
    (l.map (fun p => if 2 * p^3 ≤ Y then 0 else if p^2 ≤ Y then 1 else 2)).sum ≤ 8 →
    l.prod ≤ 2 * Y^3 →
    ∃ a b c d : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ d ≤ Y ∧ a*b*c*d = l.prod

theorem certificate_of_four (Y a b c d : ℕ) (hY : 32 ≤ Y)
    (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y) (hd : d ≤ Y)
    (hlo : Y^3 < a*b*c*d) (hhi : a*b*c*d ≤ 2*Y^3) :
    ∃ u v w : ℕ, u ≤ Y ∧ v ≤ Y ∧ w ≤ Y ∧
      2*Y^2 ≤ u*v*w ∧ u*v*w ∣ a*b*c*d := by
  have cert (u v w z : ℕ) (hu : u ≤ Y) (hv : v ≤ Y) (hw : w ≤ Y)
      (hz : 2*z ≤ Y) (heq : u*v*w*z = a*b*c*d) :
      ∃ u v w : ℕ, u ≤ Y ∧ v ≤ Y ∧ w ≤ Y ∧
        2*Y^2 ≤ u*v*w ∧ u*v*w ∣ a*b*c*d := by
    have hsize : (2*Y^2)*Y ≤ (u*v*w)*Y := calc
      (2*Y^2)*Y = 2*Y^3 := by ring
      _ ≤ 2*(a*b*c*d) := Nat.mul_le_mul_left _ (Nat.le_of_lt hlo)
      _ = (u*v*w)*(2*z) := by rw [← heq]; ring
      _ ≤ (u*v*w)*Y := Nat.mul_le_mul_left _ hz
    exact ⟨u, v, w, hu, hv, hw, Nat.le_of_mul_le_mul_right hsize (by omega), z, heq.symm⟩
  have hsmall : 2*a ≤ Y ∨ 2*b ≤ Y ∨ 2*c ≤ Y ∨ 2*d ≤ Y := by
    by_contra! h
    obtain ⟨ha', hb', hc', hd'⟩ := h
    have hlt : Y^4 < (2*a)*(2*b)*(2*c)*(2*d) := calc
      Y^4 = Y*Y*Y*Y := by ring
      _ < (2*a)*(2*b)*(2*c)*(2*d) := by gcongr
    have hle : (2*a)*(2*b)*(2*c)*(2*d) ≤ Y^4 := calc
      _ = 16*(a*b*c*d) := by ring
      _ ≤ 16*(2*Y^3) := Nat.mul_le_mul_left _ hhi
      _ = 32*Y^3 := by ring
      _ ≤ Y*Y^3 := Nat.mul_le_mul_right _ hY
      _ = Y^4 := by ring
    exact (not_lt_of_ge hle) hlt
  rcases hsmall with ha' | hb' | hc' | hd'
  · exact cert b c d a hb hc hd ha' (by ac_rfl)
  · exact cert a c d b ha hc hd hb' (by ac_rfl)
  · exact cert a b d c ha hb hd hc' (by ac_rfl)
  · exact cert a b c d ha hb hc hd' rfl

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨C, hcount⟩ hpack
  refine ⟨C, ?_⟩
  intro J
  obtain ⟨Y, hYJ, hY, hpoints⟩ := hcount J
  refine ⟨Y, hYJ, by omega, hpoints.trans_le (Nat.mul_le_mul_left C ?_)⟩
  apply card_le_card
  intro m hm
  obtain ⟨hm, hprofile⟩ := mem_filter.mp hm
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
  refine mem_filter.mpr ⟨hm, ?_⟩
  intro i hi
  let x := m - i
  have hxlo : Y^3 < x := by dsimp [x]; omega
  have hxhi : x ≤ 2*Y^3 := by dsimp [x]; omega
  have hprod : x.primeFactorsList.prod = x := Nat.prod_primeFactorsList (by omega)
  obtain ⟨hsmooth, hcost⟩ := hprofile i hi
  have hfactors : ∀ p ∈ x.primeFactorsList, 0 < p ∧ p ≤ Y := by
    intro p hp
    exact ⟨(Nat.prime_of_mem_primeFactorsList hp).pos, hsmooth p hp⟩
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hprod'⟩ :=
    hpack Y x.primeFactorsList (by omega) hfactors hcost (hprod.symm ▸ hxhi)
  have hx : a*b*c*d = x := hprod'.trans hprod
  change ∃ u v w : ℕ, u ≤ Y ∧ v ≤ Y ∧ w ≤ Y ∧ 2*Y^2 ≤ u*v*w ∧ u*v*w ∣ x
  rw [← hx]
  exact certificate_of_four Y a b c d hY ha hb hc hd (hx.symm ▸ hxlo) (hx.symm ▸ hxhi)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R3
