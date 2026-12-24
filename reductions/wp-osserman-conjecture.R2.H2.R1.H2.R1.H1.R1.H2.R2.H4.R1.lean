import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

private lemma sphere_iso (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (TopCat.of {u : Fin n → ℝ // dotProduct u u = 1} ≅ TopCat.sphere (n - 1)) := by
  have h : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [TopCat.sphere, h]
  refine ⟨TopCat.isoOfHomeo ?_⟩
  let homeo := (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm
  have he (x : Fin n → ℝ) : dotProduct x x = 1 ↔
      homeo x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    change _ ↔ WithLp.toLp 2 x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_eq_one]
    simp only [dotProduct, pow_two]
  exact (homeo.subtype he).trans Homeomorph.ulift.symm

private lemma cohomology_map_eq_of_homotopic {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) (d : ℕ) :
    let H := ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
      (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
    H.map (TopCat.ofHom f).op = H.map (TopCat.ofHom g).op := by
  obtain ⟨D⟩ := h
  have ht : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := D
  exact congrArg Quiver.Hom.unop
    (ht.congr_homologyMap_singularChainComplexFunctor
      (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2))) d)

private lemma epi_app_of_compare {F G : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2)} (sq : F ⟶ G)
    {Y Z : TopCat.{0}ᵒᵖ} (q : Y ⟶ Z) [Epi (F.map q)] [Epi (sq.app Z)]
    [IsIso (G.map q)] : Epi (sq.app Y) := by
  apply (epi_comp_iff_of_isIso (sq.app Y) (G.map q)).mp
  rw [← sq.naturality q]
  infer_instance

private lemma map_zero_of_square {F G : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2)} (sq : F ⟶ G)
    {X Y : TopCat.{0}ᵒᵖ} (g : Y ⟶ X) (hX : IsZero (F.obj X))
    [Epi (sq.app Y)] : G.map g = 0 := by
  apply (cancel_epi (sq.app Y)).1
  rw [← sq.naturality g, hX.eq_zero_of_src (sq.app X), comp_zero, comp_zero]

/-- Mod-two cohomology of the sphere, using singular chains with coefficients
in the opposite module category to obtain singular cochains. -/
def H1 : Prop :=
  let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
    (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
  ∀ n : ℕ, 6 ≤ n →
    IsZero ((H (n - 3)).obj (Opposite.op (TopCat.sphere (n - 1)))) ∧
    ¬ IsZero ((H (n - 1)).obj (Opposite.op (TopCat.sphere (n - 1))))

/-- The natural Steenrod square of degree two is surjective in these projective degrees
when its binomial coefficient is odd. -/
def H2 : Prop :=
  let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
    (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
  ∀ n : ℕ, 6 ≤ n → (n - 3).choose 2 % 2 = 1 →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
    ∃ sq : H (n - 3) ⟶ H (n - 1), Epi (sq.app (Opposite.op (TopCat.of P)))

/-- Cohomology comparison for collapsing the projective subspace of dimension n - 4. -/
def H3 : Prop :=
  let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
    (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
  ∀ n : ℕ, 6 ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let A : U → U → Prop := fun x y => x.val = y.val ∨ x.val = -y.val
    let R : U → U → Prop := fun x y =>
      x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin n, (j : ℕ) < 3 → x.val j = 0 ∧ y.val j = 0
    let q : C(Quot A, Quot R) :=
      ⟨Quot.lift (Quot.mk R) (fun _ _ h => Quot.sound (h.imp_right Or.inl)),
        continuous_quot_lift _ continuous_quot_mk⟩
    Epi ((H (n - 3)).map (TopCat.ofHom q).op) ∧ IsIso ((H (n - 1)).map (TopCat.ofHom q).op)

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2.H4 := by
  intro h₁ h₂ h₃ n hn hodd
  dsimp only
  intro p _ b h
  let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
    (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
  let U := {u : Fin n → ℝ // dotProduct u u = 1}
  let A : U → U → Prop := fun x y => x.val = y.val ∨ x.val = -y.val
  let R : U → U → Prop := fun x y =>
    x.val = y.val ∨ x.val = -y.val ∨
    ∀ j : Fin n, (j : ℕ) < 3 → x.val j = 0 ∧ y.val j = 0
  let q : C(Quot A, Quot R) :=
    ⟨Quot.lift (Quot.mk R) (fun _ _ h => Quot.sound
      (h.imp_right Or.inl)), continuous_quot_lift _ continuous_quot_mk⟩
  obtain ⟨hbottom, htop⟩ := h₁ n hn
  obtain ⟨sq, hsq⟩ := h₂ n hn hodd
  obtain ⟨hquotBottom, hquotTop⟩ := h₃ n hn
  let X := Opposite.op (TopCat.of U)
  let Y := Opposite.op (TopCat.of (Quot R))
  let Z := Opposite.op (TopCat.of (Quot A))
  let g : Y ⟶ X := (TopCat.ofHom b).op
  let f : X ⟶ Y := (TopCat.ofHom p).op
  obtain ⟨e⟩ := sphere_iso n (by omega)
  let es := (H (n - 3)).mapIso e.op.symm
  let et := (H (n - 1)).mapIso e.op.symm
  have hbottom' : IsZero ((H (n - 3)).obj X) := es.isZero_iff.mpr hbottom
  have hsqEpi : Epi (sq.app Y) :=
    @epi_app_of_compare _ _ sq Y Z (TopCat.ofHom q).op hquotBottom hsq hquotTop
  have hbzero : (H (n - 1)).map g = 0 := map_zero_of_square sq g hbottom'
  have hmap : (H (n - 1)).map (𝟙 X) = (H (n - 1)).map (f ≫ g) :=
    cohomology_map_eq_of_homotopic h (n - 1)
  rw [(H (n - 1)).map_id X, (H (n - 1)).map_comp f g, hbzero, comp_zero] at hmap
  exact htop (et.isZero_iff.mp ((IsZero.iff_id_eq_zero _).mpr hmap))

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1
