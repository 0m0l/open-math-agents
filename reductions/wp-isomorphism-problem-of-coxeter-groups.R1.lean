import OMAStatements.S_wp_isomorphism_problem_of_coxeter_groups
import Mathlib

/-!
Run two independent searches on a pair of matrices. The first looks for
a positive certificate. The second compares their finite quotients, one
finite group at a time. Neither search needs a computable time bound.
The rigidity input concerns only abstract groups and has no effectiveness
requirement.
-/

namespace OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1
open OMA.S_wp_isomorphism_problem_of_coxeter_groups

/-- Positive certificates for isomorphism of finite presentations.
A syntax error can also be certified, so the search handles arbitrary lists. -/
def H1 : Prop :=
  ∃ yes : (List (List ℕ) × List (List ℕ)) × ℕ → Bool, Computable yes ∧
    (∀ (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)),
      (∃ i, yes ((encode A, encode B), i) = true) ↔ Nonempty (A.Group ≃* B.Group)) ∧
    ∀ x : List (List ℕ) × List (List ℕ),
      (¬ ∃ (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)),
        x = (encode A, encode B)) → ∃ i, yes (x, i) = true

/-- Effective enumeration of finite quotient tests on a single presentation.
The same index must test the same finite group in every rank. -/
def H2 : Prop :=
  ∃ test : List (List ℕ) × ℕ → Bool, Computable test ∧
    (∀ i : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ∀ (m : ℕ) (A : CoxeterMatrix (Fin m)),
        test (encode A, i) = true ↔ ∃ f : A.Group →* G, Function.Surjective f) ∧
    ∀ (G : Type) [Group G] [Finite G], ∃ i : ℕ,
      ∀ (m : ℕ) (A : CoxeterMatrix (Fin m)),
        test (encode A, i) = true ↔ ∃ f : A.Group →* G, Function.Surjective f

/-- Rigidity inside the class under equality of finite quotient spectra. -/
def H3 : Prop :=
  ∀ (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)),
    (∀ (G : Type) [Group G] [Finite G],
      (∃ f : A.Group →* G, Function.Surjective f) ↔
      (∃ f : B.Group →* G, Function.Surjective f)) →
    Nonempty (A.Group ≃* B.Group)

lemma transport {X Y G : Type} [Group X] [Group Y] [Group G] (e : X ≃* Y) :
    (∃ f : X →* G, Function.Surjective f) ↔ (∃ f : Y →* G, Function.Surjective f) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_isomorphism_problem_of_coxeter_groups.main := by
  rintro ⟨yes, cy, pos, bad⟩ ⟨test, ct, sound, full⟩ rigid
  let X := List (List ℕ) × List (List ℕ)
  let stop : X → ℕ → Prop := fun x i =>
    yes (x, i) = true ∨ test (x.1, i) ≠ test (x.2, i)
  have term : ∀ x, ∃ i, stop x i := by
    intro x
    by_contra h
    have silent : ∀ i, ¬ stop x i := not_exists.mp h
    have valid : ∃ (m n : ℕ) (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)),
        x = (encode A, encode B) := by
      by_contra hx
      obtain ⟨i, hi⟩ := bad x hx
      exact silent i (.inl hi)
    obtain ⟨m,n,A,B,rfl⟩ := valid
    have iso := rigid m n A B (by
      intro G _ _
      obtain ⟨i, hi⟩ := full G
      have eq : test (encode A, i) = test (encode B, i) := by
        by_contra hn
        exact silent i (.inr hn)
      rw [← hi m A, ← hi n B, eq])
    obtain ⟨i, hi⟩ := (pos m n A B).mpr iso
    exact silent i (.inl hi)
  let _ : DecidableRel stop := fun x i => by unfold stop; infer_instance
  have cs : ComputablePred (fun z : X × ℕ => stop z.1 z.2) := by
    let l : X × ℕ → Bool := fun z => test (z.1.1,z.2)
    let r : X × ℕ → Bool := fun z => test (z.1.2,z.2)
    have cl : Computable l := ct.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    have cr : Computable r := ct.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)
    refine ⟨inferInstance, ?_⟩
    have c := cy.cond (Computable.const true)
      (cl.cond (cr.cond (Computable.const false) (Computable.const true)) cr)
    apply c.of_eq
    intro z
    change (bif yes z then true else bif l z then (bif r z then false else true) else r z) =
      decide (yes z = true ∨ l z ≠ r z)
    have truth : ∀ a b d : Bool,
        (bif a then true else bif b then (bif d then false else true) else d) =
          decide (a = true ∨ b ≠ d) := by decide
    exact truth (yes z) (l z) (r z)
  have cf := Computable.find (P := stop) cs term
  refine ⟨fun x => yes (x, Nat.find (term x)), cy.comp (Computable.id.pair cf), ?_⟩
  intro m n A B
  let x : X := (encode A, encode B)
  let i := Nat.find (term x)
  constructor
  · exact fun h => (pos m n A B).mp ⟨i, h⟩
  rintro ⟨e⟩
  have hs : stop x i := Nat.find_spec (term x)
  rcases hs with h | h
  · exact h
  obtain ⟨G, g, fin, spec⟩ := sound i
  have same := (spec m A).trans ((transport (G := G) e).trans (spec n B).symm)
  exact (h (Bool.eq_iff_iff.mpr same)).elim

end OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1
