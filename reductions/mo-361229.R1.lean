import OMAStatements.S_mo_361229

namespace OMA.R_mo_361229_R1

open OMA.S_mo_361229

/-- Reducedness of the target is detected by an isomorphic abstract completion. -/
def H1 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R],
    (profCompl R ≃+* profCompl S) → IsReduced S

/-- A positive-characteristic integral source forces the target to have one irreducible component. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharP R p],
    (profCompl R ≃+* profCompl S) → Nat.card (minimalPrimes S) = 1

/-- A characteristic-zero integral source forces the target to have one irreducible component. -/
def H3 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharZero R],
    (profCompl R ≃+* profCompl S) → Nat.card (minimalPrimes S) = 1

lemma isDomain_iff_reduced_one_component (A : Type) [CommRing A] :
    IsDomain A ↔ IsReduced A ∧ Nat.card (minimalPrimes A) = 1 := by
  classical
  constructor
  · intro hd
    let : IsDomain A := hd
    refine ⟨inferInstance, ?_⟩
    rw [IsDomain.minimalPrimes_eq_singleton_bot A]
    exact Nat.card_unique
  · rintro ⟨hr, h1⟩
    obtain ⟨P, hP⟩ := Nat.card_eq_one_iff_exists.mp h1
    have hs : minimalPrimes A = {P.1} := by
      ext I
      exact ⟨fun h => congrArg Subtype.val (hP ⟨I,h⟩),
        fun h => (Set.mem_singleton_iff.mp h) ▸ P.2⟩
    have hi : sInf (minimalPrimes A) = nilradical A :=
      Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A))
    rw [hs, sInf_singleton, nilradical_eq_bot_iff.mpr hr] at hi
    have hp : (⊥ : Ideal A).IsPrime := hi ▸ P.2.1.1
    exact (RingEquiv.quotientBot A).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_361229.main := by
  intro reduced positive arithmetic R S _ _ hR hS he domain
  letI : Algebra.FiniteType ℤ R := hR
  letI : Algebra.FiniteType ℤ S := hS
  letI : IsDomain R := domain
  obtain ⟨e⟩ := he
  refine (isDomain_iff_reduced_one_component S).mpr ⟨reduced R S e, ?_⟩
  rcases CharP.exists' R with hc | ⟨p, hp, hc⟩
  · letI : CharZero R := hc
    exact arithmetic R S e
  · letI : Fact p.Prime := hp
    letI : CharP R p := hc
    exact positive p R S e

end OMA.R_mo_361229_R1
