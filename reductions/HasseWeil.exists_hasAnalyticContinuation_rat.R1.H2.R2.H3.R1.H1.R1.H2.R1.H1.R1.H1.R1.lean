import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @drdedge

/-!
# Restricted Galois comparison for residual characters

Only the determinant and the two trace labels are required at the chosen
elements. Equality of traces is confined to the subgroup whose tags are
squares. This gives a sufficient route to agreement of all tested products.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

open UpperHalfPlane
open scoped Classical MatrixGroups

/-- A pair of two-dimensional representations agreeing on a square-class subgroup. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (¬ ∃ (C : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ T : ℕ → Module.End ℤ (ℕ → ℤ),
    (∀ p : ℕ, ∀ a : ℕ → ℤ, ∀ n : ℕ,
      T p a n = a (p*n) + if p ∣ n then (p : ℤ)*a (n/p) else 0) →
    ∃ S : ℕ, 0 < S ∧ ∀ bound b : ℕ,
      let P := {p : ℕ // p.Prime ∧ ¬ p ∣ S^2 ∧ p ≤ bound}
      let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
      ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧
      ∃ D m : ℕ, 0 < D ∧ 0 < m ∧ D ∣ S ∧ m ∣ S ∧
      ∃ χ : R →+* ZMod ℓ,
        (∀ a : R, (∀ x : ℕ → ℤ,
          (∃ f : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
            ∀ n, (qExpansion 1 f).coeff n = (x n : ℂ)) →
          ∀ n : ℕ, 0 < n → n.Coprime S → a.val x n = 0) → χ a = 0) ∧
        let G := (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
        ∃ (ρ τ : G →* GL (Fin 2) (ZMod ℓ)) (q : G →* ZMod m) (g : P → G),
          (∀ x, IsSquare (q x) → (ρ x).val.trace = (τ x).val.trace) ∧
          ∀ p : P, q (g p) = (p.val : ZMod m) ∧
            (ρ (g p)).val.det = (τ (g p)).val.det ∧
            (ρ (g p)).val.trace = χ ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩ ∧
            (τ (g p)).val.trace = (E.LFunction p.val : ZMod ℓ)

/-- Trace products over the square-class subgroup can be computed on that subgroup. -/
def H2 : Prop :=
  ∀ (G I : Type) [Group G] (ℓ m : ℕ)
    (ρ τ : G →* GL (Fin 2) (ZMod ℓ)) (q : G →* ZMod m) (g : I → G),
    (∀ i, (ρ (g i)).val.det = (τ (g i)).val.det) →
    (∀ x, IsSquare (q x) → (ρ x).val.trace = (τ x).val.trace) →
    ∀ l : List I, IsSquare (l.map (fun i => q (g i))).prod →
      (l.map (fun i => (ρ (g i)).val.trace)).prod =
        (l.map (fun i => (τ (g i)).val.trace)).prod

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro reps comparison A B hab E hn T act
  obtain ⟨S,hS,h⟩ := reps A B hab hn T act
  refine ⟨S,hS,?_⟩
  intro bound b
  let P := {p : ℕ // p.Prime ∧ ¬ p ∣ S^2 ∧ p ≤ bound}
  let R := Algebra.adjoin ℤ (Set.range fun p : P => T p)
  let gen (p : P) : R := ⟨T p, Algebra.subset_adjoin ⟨p,rfl⟩⟩
  obtain ⟨ℓ,hb,hℓ,D,m,hD,hm,hDS,hmS,χ,hχ,ρ,τ,q,g,ht,hg⟩ := h bound b
  refine ⟨ℓ,hb,hℓ,D,m,hD,hm,hDS,hmS,χ,hχ,?_⟩
  intro l hl
  have hq : (fun i : P => q (g i)) = (fun i : P => (i.val : ZMod m)) :=
    funext (fun i => (hg i).1)
  have hr : (fun i : P => (ρ (g i)).val.trace) = (fun i : P => χ (gen i)) :=
    funext (fun i => (hg i).2.2.1)
  have hs : (fun i : P => (τ (g i)).val.trace) = (fun i : P => (E.LFunction i.val : ZMod ℓ)) :=
    funext (fun i => (hg i).2.2.2)
  have e := comparison _ P ℓ m ρ τ q g (fun i => (hg i).2.1) ht l (by rw [hq]; exact hl)
  rw [hr,hs] at e
  exact e

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
