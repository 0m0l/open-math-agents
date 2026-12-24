import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Opposite

noncomputable section

/-- The second square is nonzero in the indicated degrees on the bar model
of the group of order two. The bar model uses vertex labels modulo
simultaneous translation. -/
def H1 : Prop :=
  let F := ModuleCat.of (ZMod 2) (ZMod 2)
  let H := fun d => (SSet.homologyFunctor (op F) d).leftOp
  let A : SSet.{0} :=
    { obj := fun Δ => {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
      map := fun f => ↾fun v => ⟨fun i =>
        v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
      map_id := by intro Δ; ext v i; change v.val i - v.val 0 = v.val i
                   rw [v.property, sub_zero]
      map_comp := by intro Δ Δ' Δ'' f g; ext v i; dsimp; abel }
  ∀ d : ℕ, 3 ≤ d → d.choose 2 % 2 = 1 →
    ∃ sq : H d ⟶ H (d + 2), sq.app (op A) ≠ 0

/-- Cohomology of the bar model is one-dimensional over the coefficient field. -/
def H2 : Prop :=
  let F := ModuleCat.of (ZMod 2) (ZMod 2)
  let H := fun d => (SSet.homologyFunctor (op F) d).leftOp
  let A : SSet.{0} :=
    { obj := fun Δ => {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
      map := fun f => ↾fun v => ⟨fun i =>
        v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
      map_id := by intro Δ; ext v i; change v.val i - v.val 0 = v.val i
                   rw [v.property, sub_zero]
      map_comp := by intro Δ Δ' Δ'' f g; ext v i; dsimp; abel }
  ∀ d : ℕ, Nonempty ((H d).obj (op A) ≅ F)

/-- Restriction along a simplicial classifying map for the antipodal cover
is surjective in top degree. -/
def H3 : Prop :=
  let F := ModuleCat.of (ZMod 2) (ZMod 2)
  let H := fun d => (SSet.homologyFunctor (op F) d).leftOp
  let A : SSet.{0} :=
    { obj := fun Δ => {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
      map := fun f => ↾fun v => ⟨fun i =>
        v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
      map_id := by intro Δ; ext v i; change v.val i - v.val 0 = v.val i
                   rw [v.property, sub_zero]
      map_comp := by intro Δ Δ' Δ'' f g; ext v i; dsimp; abel }
  ∀ n : ℕ, 6 ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
    ∃ f : TopCat.toSSet.obj (TopCat.of P) ⟶ A, Epi ((H (n - 1)).map f.op)

private lemma epi_of_nonzero_to_line {M N : ModuleCat.{0} (ZMod 2)}
    (f : M ⟶ N) (e : N ≅ ModuleCat.of (ZMod 2) (ZMod 2)) (h : f ≠ 0) : Epi f := by
  have hex : ∃ a : M, f a ≠ 0 := by
    by_contra! he
    apply h
    apply ModuleCat.hom_ext
    ext a
    exact he a
  obtain ⟨a, ha⟩ := hex
  have hinj : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hne : e.hom (f a) ≠ 0 := by
    intro he
    exact ha (hinj (he.trans (map_zero e.hom.hom).symm))
  have h_one : e.hom (f a) = 1 :=
    (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne
  apply (ModuleCat.epi_iff_surjective _).2
  intro x
  refine ⟨e.hom x • a, hinj ?_⟩
  change e.hom.hom (f.hom (e.hom x • a)) = e.hom x
  rw [map_smul, map_smul]
  change e.hom x * e.hom (f a) = e.hom x
  rw [h_one, mul_one]

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1.H2 := by
  intro h₁ h₂ h₃ n hn hodd
  have hd : 3 ≤ n - 3 := by omega
  have ht : n - 3 + 2 = n - 1 := by omega
  obtain ⟨f, hf⟩ := h₃ n hn
  obtain ⟨sq, hsq⟩ := h₁ (n - 3) hd hodd
  obtain ⟨e⟩ := h₂ (n - 3 + 2)
  rw [← ht] at hf ⊢
  refine ⟨Functor.whiskerLeft TopCat.toSSet.op sq, ?_⟩
  have hc := epi_comp' (epi_of_nonzero_to_line _ e hsq) hf
  rw [← sq.naturality f.op] at hc
  exact @epi_of_epi _ _ _ _ _ _ _ hc

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1
