import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1

open CategoryTheory Opposite

noncomputable section

/-- There exists a simplicial map from the singular simplicial set of real projective space
to the bar model of ZMod 2 whose induced map on top-degree mod-2 cohomology is nonzero. -/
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
  ∀ n : ℕ, 6 ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
    ∃ f : TopCat.toSSet.obj (TopCat.of P) ⟶ A, (H (n - 1)).map f.op ≠ 0

/-- The top-degree mod-2 singular cohomology of real projective space is at most
one-dimensional over ZMod 2. -/
def H2 : Prop :=
  let F := ModuleCat.of (ZMod 2) (ZMod 2)
  let H := fun d => (SSet.homologyFunctor (op F) d).leftOp
  ∀ n : ℕ, 6 ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
    ∃ g : F ⟶ (H (n - 1)).obj (op (TopCat.toSSet.obj (TopCat.of P))), Epi g

private lemma epi_of_nonzero_of_epi_from_line {M N : ModuleCat.{0} (ZMod 2)}
    (φ : M ⟶ N) (g : ModuleCat.of (ZMod 2) (ZMod 2) ⟶ N)
    (hφ : φ ≠ 0) (hg : Epi g) : Epi φ := by
  have hex : ∃ a : M, φ a ≠ 0 := by
    by_contra! he
    apply hφ
    apply ModuleCat.hom_ext
    ext a
    exact he a
  obtain ⟨a, ha⟩ := hex
  have hgsurj : Function.Surjective g := (ModuleCat.epi_iff_surjective g).1 hg
  obtain ⟨c₀, hc₀⟩ := hgsurj (φ a)
  have hc₀1 : c₀ = 1 := by
    have hne : c₀ ≠ 0 := by
      rintro rfl
      change g.hom 0 = φ a at hc₀
      rw [map_zero] at hc₀
      exact ha hc₀.symm
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide +kernel) c₀ hne
  rw [hc₀1] at hc₀
  apply (ModuleCat.epi_iff_surjective φ).2
  intro y
  obtain ⟨c, rfl⟩ := hgsurj y
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide +kernel) c with rfl | rfl
  · refine ⟨0, ?_⟩
    change φ.hom 0 = g.hom 0
    simp
  · exact ⟨a, hc₀.symm⟩

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1.H3 := by
  intro h₁ h₂ n hn
  obtain ⟨f, hf⟩ := h₁ n hn
  obtain ⟨g, hg⟩ := h₂ n hn
  exact ⟨f, epi_of_nonzero_of_epi_from_line _ g hf hg⟩

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H3_R1
