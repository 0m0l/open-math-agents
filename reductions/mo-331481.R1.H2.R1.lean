import OMAReductions.R_mo_331481_R1

-- Credit: @bigdegenenergy

namespace OMA.R_mo_331481_R1_H2_R1

open CategoryTheory AlgebraicGeometry OMA.S_mo_331481

/-- Structural input for the Picard group: discard a prime-to-p divisible
subgroup, leaving a finitely generated abelian group. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → IsIntegral X → IsProjectiveOver f →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let P : Type 1 := (unitsSheaf X).H 1
    ∃ (A : Type 1) (_ : AddCommGroup A) (_ : AddGroup.FG A) (q : P →+ A),
      Function.Surjective q ∧
      ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : P, q x = 0 →
        ∃ y : P, q y = 0 ∧ l • y = x

/-- Exact multiplication-quotient counts for finitely generated groups. -/
def H2 : Prop :=
  ∀ (A : Type 1) [AddCommGroup A] [AddGroup.FG A],
    ∃ (d : ℕ) (T : Type 1) (_ : AddCommGroup T), Finite T ∧
      ∀ m : ℕ, Nat.card (A ⧸ (m • AddMonoidHom.id A).range) =
        m ^ d * Nat.card (T ⧸ (m • AddMonoidHom.id T).range)

section

private lemma discard {P A : Type*} [AddCommGroup P] [AddCommGroup A]
    (q : P →+ A) (hq : Function.Surjective q) (m : ℕ)
    (hD : ∀ x : P, q x = 0 → ∃ y : P, q y = 0 ∧ m • y = x) :
    Nat.card (P ⧸ (m • AddMonoidHom.id P).range) =
      Nat.card (A ⧸ (m • AddMonoidHom.id A).range) := by
  have hcomap : ((m • AddMonoidHom.id A).range.comap q) =
      (m • AddMonoidHom.id P).range := by
    ext x
    simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_range,
      AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨z, rfl⟩ := hq a
      have hk : q (x - m • z) = 0 := by rw [map_sub, map_nsmul, ha, sub_self]
      obtain ⟨y, _, hy⟩ := hD _ hk
      exact ⟨y + z, by rw [nsmul_add, hy, sub_add_cancel]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨q y, (map_nsmul q m y).symm⟩
  rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card, ← hcomap,
    AddSubgroup.index_comap_of_surjective _ hq]

private lemma finite_stable (T : Type*) [AddCommGroup T] [Finite T] (l : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (l ^ N • AddMonoidHom.id T).range =
      (l ^ n • AddMonoidHom.id T).range := by
  letI : Finite (AddSubgroup T) := Finite.of_injective
    (fun S : AddSubgroup T => (S : Set T)) SetLike.coe_injective
  letI : WellFoundedLT (AddSubgroup T) := ⟨Finite.wellFounded_of_trans_of_irrefl (· < ·)⟩
  apply WellFoundedLT.antitone_chain_condition
  intro a b hab x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨y, rfl⟩ := hx
  exact ⟨l ^ k • y, by simp [pow_add, mul_smul]⟩

private lemma growth (h : H2) (P A : Type 1) [AddCommGroup P] [AddCommGroup A]
    [AddGroup.FG A] (p : ℕ) (q : P →+ A) (hq : Function.Surjective q)
    (hD : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : P, q x = 0 →
      ∃ y : P, q y = 0 ∧ l • y = x) :
    ∃ d : ℕ, ∀ l : ℕ, l.Prime → l ≠ p → ∃ N : ℕ, ∀ n ≥ N,
      Nat.card (P ⧸ (l ^ (n + 1) • AddMonoidHom.id P).range) =
        l ^ d * Nat.card (P ⧸ (l ^ n • AddMonoidHom.id P).range) := by
  obtain ⟨d, T, hT, hfin, hcard⟩ := h A
  letI : AddCommGroup T := hT
  letI : Finite T := hfin
  refine ⟨d, fun l hl hlp => ?_⟩
  have hpow (n : ℕ) : ∀ x : P, q x = 0 → ∃ y : P, q y = 0 ∧ l ^ n • y = x := by
    induction n with
    | zero => intro x hx; exact ⟨x, hx, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy0, hy⟩ := ih x hx
      obtain ⟨z, hz0, hz⟩ := hD l hl hlp y hy0
      exact ⟨z, hz0, by simpa only [pow_succ, mul_smul, hz] using hy⟩
  obtain ⟨N, hN⟩ := finite_stable T l
  refine ⟨N, fun n hn => ?_⟩
  rw [discard q hq _ (hpow (n + 1)), discard q hq _ (hpow n), hcard, hcard,
    ← hN _ hn, ← hN _ (Nat.le_succ_of_le hn), pow_succ, mul_pow]
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_331481_R1.H2 := by
  intro hgeom hfg p hp K hK hA hfd X f hs hi hj
  obtain ⟨A, hAgroup, hAfg, q, hq, hD⟩ := hgeom p K X f hs hi hj
  exact @growth hfg _ A _ hAgroup hAfg p q hq hD

end

end OMA.R_mo_331481_R1_H2_R1
