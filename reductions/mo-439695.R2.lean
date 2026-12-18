import OMAStatements.S_mo_439695

/-!
Credit: @bigdegenenergy

A normal Sylow subgroup of prime order is cyclic. Conjugation on it takes
values in an abelian group, so a real element maps to an element whose square
is one. If the real element has odd order, its image is therefore trivial.
The complementary case is when no Sylow `r`-subgroup is normal.
-/

namespace OMA.R_mo_439695_R2

open OMA.S_mo_439695 (IsReal DividesOnce)

/-- Normal Sylow case, requiring only the real element of order coprime to `r`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (r : ℕ),
    r.Prime → DividesOnce G r →
    (∃ P : Sylow r G, (P : Subgroup G).Normal) →
    ∀ a : G, IsReal a → Odd (orderOf a) → (orderOf a).Coprime r →
    ∃ g : G, orderOf g = orderOf a * r

/-- Remaining case: every Sylow `r`-subgroup is nonnormal. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ),
    p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
    DividesOnce G p → DividesOnce G q → DividesOnce G r →
    (∀ P : Sylow r G, ¬ (P : Subgroup G).Normal) →
    (∃ a : G, orderOf a = p * q ∧ IsReal a) →
    (∃ b : G, orderOf b = q * r ∧ IsReal b) →
    (∃ c : G, orderOf c = r * p ∧ IsReal c) →
    ∃ g : G, orderOf g = p * q * r

theorem normalSylowCase : H1 := by
  intro G _ _ r hr hrOnce hnormal a ha hodd hcop
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨P, hP⟩ := hnormal
  let R : Subgroup G := P
  let : R.Normal := hP
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hlow := (hr.dvd_iff_one_le_factorization hn).mp
    (show r ∣ Nat.card G from by simpa only [Nat.card_eq_fintype_card] using hrOnce.1)
  have hhigh : ¬ 2 ≤ (Nat.card G).factorization r := by
    intro h
    apply hrOnce.2
    simpa only [Nat.card_eq_fintype_card] using (hr.pow_dvd_iff_le_factorization hn).mpr h
  have hfactor : (Nat.card G).factorization r = 1 := by omega
  have hcard : Nat.card R = r := by
    change Nat.card P = r
    rw [P.card_eq_multiplicity, hfactor, pow_one]
  let : IsCyclic R := isCyclic_of_card_dvd_prime hcard.dvd
  let e := IsCyclic.mulAutMulEquiv R
  let f := e.toMonoidHom.comp (MulAut.conjNormal (H := R))
  obtain ⟨u, hu⟩ := ha
  have hinv : f a = (f a)⁻¹ := by
    have hm : f u * f a * (f u)⁻¹ = (f a)⁻¹ := by
      simpa only [map_mul, map_inv] using congrArg f hu
    rwa [mul_comm (f u) (f a), mul_assoc, mul_inv_cancel, mul_one] at hm
  have hsq : f a ^ 2 = 1 := by
    calc
      f a ^ 2 = f a * f a := pow_two _
      _ = f a * (f a)⁻¹ := congrArg (fun b => f a * b) hinv
      _ = 1 := mul_inv_cancel _
  have hpow : f a ^ orderOf a = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hf : f a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    hodd.coprime_two_left (orderOf_dvd_of_pow_eq_one hsq) (orderOf_dvd_of_pow_eq_one hpow))
  have hconj : MulAut.conjNormal (H := R) a = 1 := by
    apply e.injective
    change f a = e 1
    rw [hf, map_one]
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := R) r hcard.symm.dvd
  have hbG : orderOf (b : G) = r :=
    (orderOf_injective R.subtype Subtype.coe_injective b).trans hb
  have hcomm : Commute a (b : G) := by
    have hh : a * (b : G) * a⁻¹ = (b : G) := by
      rw [← MulAut.conjNormal_apply, hconj]
      rfl
    have hh' := congrArg (fun t : G => t * a) hh
    change a * (b : G) = (b : G) * a
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh'
  refine ⟨a * (b : G), ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hbG]), hbG]

theorem main : H1 → H2 → type_of% @OMA.S_mo_439695.main := by
  classical
  intro h1 h2 G _ _ p q r hp hq hr hop hoq hor hpq hqr hrp hpOnce hqOnce hrOnce ha hb hc
  by_cases hnormal : ∃ P : Sylow r G, (P : Subgroup G).Normal
  · obtain ⟨a, haOrder, haReal⟩ := ha
    have hcop : (p * q).Coprime r := by
      have hpr : p.Coprime r := by simpa using Nat.coprime_pow_primes 1 1 hp hr hrp.symm
      have hqr' : q.Coprime r := by simpa using Nat.coprime_pow_primes 1 1 hq hr hqr
      exact hpr.mul_left hqr'
    simpa only [haOrder] using
      h1 G r hr hrOnce hnormal a haReal (haOrder ▸ (hop.mul hoq : Odd (p * q)))
        (haOrder ▸ hcop)
  · exact h2 G p q r hp hq hr hop hoq hor hpq hqr hrp hpOnce hqOnce hrOnce
      (fun P hP => hnormal ⟨P, hP⟩) ha hb hc

end OMA.R_mo_439695_R2
