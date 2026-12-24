import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-
The sphere S^11 has no four orthonormal continuous tangent vector fields.

This is the argument of Steenrod and Whitehead with the square of degree four. Four tangent fields
give a section of the bundle of orthonormal five-frames in R^12 over S^11. Cellular approximation
moves this section into the frames obtained by one reflection of the standard frame. These frames
form the stunted projective space RP^11 / RP^6, so its pinch onto S^11 gets a homotopy right inverse.
A natural operation from degree 7 to degree 11 that is surjective on RP^11 excludes this, because
the binomial coefficient 7 over 4 is odd and the cohomology of S^11 in degree 7 is zero.

Remaining hypotheses:
* H1: Whitehead's cell structure on orthonormal five-frames.
* H2: cellular approximation for a map from a sphere to a finite-dimensional complex.
* H3: mod-two cohomology of the sphere and of the collapse map RP^(n-1) to RP^(n-1) / RP^(n-6).
* H4: the operation of degree four is surjective on the real projective space of dimension 11.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2

open scoped BigOperators ContinuousMap
open unitInterval Topology Topology.RelCWComplex
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

/-- Whitehead's finite cell structure on orthonormal five-frames. All cells of
dimension below n consist of frames obtained by a single reflection. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let V := {v : Fin 5 → Fin n → ℝ //
      ∀ a b, dotProduct (v a) (v b) = if a = b then 1 else 0}
    ∃ c : RelCWComplex (Set.univ : Set V) ∅,
      letI := c
      RelCWComplex.FiniteDimensional (Set.univ : Set V) (D := ∅) ∧
        ∀ v : V, v ∈ skeletonLT (Set.univ : Set V) n →
          ∃ x : U, ∀ a : Fin 5,
            v.val a = (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
              (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)

/-- Cellular approximation into the skeleton of the sphere dimension, for a
map from a sphere to a finite-dimensional CW complex. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ K : Type, ∀ [TopologicalSpace K] [T2Space K]
    [RelCWComplex (Set.univ : Set K) ∅],
    RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅) →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    ∀ f : C(U, K), ∃ g : C(U, K), f.Homotopic g ∧
      ∀ u, g u ∈ skeletonLT (Set.univ : Set K) n

/-- Mod-two cohomology of the sphere in the bottom and top degree of the square, and the
comparison for the collapse of the projective subspace of dimension n - 6. -/
def H3 : Prop :=
  let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
    (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
  ∀ n : ℕ, 12 ≤ n →
    (IsZero ((H (n - 5)).obj (Opposite.op (TopCat.sphere (n - 1)))) ∧
      ¬ IsZero ((H (n - 1)).obj (Opposite.op (TopCat.sphere (n - 1))))) ∧
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let A : U → U → Prop := fun x y => x.val = y.val ∨ x.val = -y.val
    let R : U → U → Prop := fun x y =>
      x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin n, (j : ℕ) < 5 → x.val j = 0 ∧ y.val j = 0
    let q : C(Quot A, Quot R) :=
      ⟨Quot.lift (Quot.mk R) (fun _ _ h => Quot.sound (h.imp_right Or.inl)),
        continuous_quot_lift _ continuous_quot_mk⟩
    Epi ((H (n - 5)).map (TopCat.ofHom q).op) ∧ IsIso ((H (n - 1)).map (TopCat.ofHom q).op)

/-- A natural operation from degree 7 to degree 11 (the Steenrod square of degree four) is
surjective on the real projective space of dimension 11. -/
def H4 : Prop :=
  let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
    (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
  let U := {u : Fin 12 → ℝ // dotProduct u u = 1}
  let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
  ∃ sq : H 7 ⟶ H 11, Epi (sq.app (Opposite.op (TopCat.of P)))

section Reflection

variable {n : ℕ}

lemma isCompact_unitSphere : IsCompact {u : Fin n → ℝ | ∑ i, u i * u i = 1} := by
  have hclosed : IsClosed {u : Fin n → ℝ | ∑ i, u i * u i = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed fun u hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : u i * u i ≤ ∑ j : Fin n, u j * u j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  rw [hu] at hi
  rw [Real.norm_eq_abs]
  have hsq : |u i| ^ 2 ≤ 1 := by
    rw [sq_abs, sq]
    exact hi
  nlinarith [abs_nonneg (u i)]

lemma householder_orth {x : Fin n → ℝ} (hx : ∑ i, x i * x i = 1) :
    (1 - (2 : ℝ) • Matrix.vecMulVec x x).transpose = 1 - (2 : ℝ) • Matrix.vecMulVec x x ∧
    (1 - (2 : ℝ) • Matrix.vecMulVec x x) * (1 - (2 : ℝ) • Matrix.vecMulVec x x) = 1 := by
  have hx' : dotProduct x x = 1 := hx
  have hsq : Matrix.vecMulVec x x * Matrix.vecMulVec x x = Matrix.vecMulVec x x := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hx', one_smul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    congr 2
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring

lemma reflection_entry (hn : 5 ≤ n) (x : Fin n → ℝ) (a : Fin 5) (j : Fin n) :
    ((1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun i => if (i : ℕ) = (a : ℕ) then 1 else 0)) j =
      (if (j : ℕ) = (a : ℕ) then 1 else 0) - 2 * x j * x ⟨a, by omega⟩ := by
  let b : Fin n := ⟨a, by omega⟩
  have hb : (fun i : Fin n => if (i : ℕ) = (a : ℕ) then (1 : ℝ) else 0) =
      Pi.single b 1 := by
    funext i
    simp [Pi.single_apply, b, Fin.ext_iff]
  rw [hb, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_single_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul,
    Pi.single_apply, Fin.ext_iff, b]
  ring

/-- The fibers of the reflection-frame map identify antipodes and collapse the unit
normals perpendicular to the five standard frame vectors. -/
lemma reflection_fibers (hn : 5 ≤ n) (x y : Fin n → ℝ) :
    (∀ a : Fin 5, (1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) =
      (1 - (2 : ℝ) • Matrix.vecMulVec y y).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)) ↔
    x = y ∨ x = -y ∨ ∀ j : Fin n, (j : ℕ) < 5 → x j = 0 ∧ y j = 0 := by
  have eqv : (∀ a : Fin 5, (1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) =
      (1 - (2 : ℝ) • Matrix.vecMulVec y y).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)) ↔
      ∀ a : Fin n, (a : ℕ) < 5 → ∀ j, x j * x a = y j * y a := by
    constructor
    · intro h a ha j
      have he := congrFun (h ⟨a, ha⟩) j
      rw [reflection_entry hn, reflection_entry hn] at he
      change (if (j : ℕ) = (a : ℕ) then (1 : ℝ) else 0) - 2 * x j * x a =
        (if (j : ℕ) = (a : ℕ) then (1 : ℝ) else 0) - 2 * y j * y a at he
      linarith only [he]
    · intro h a
      funext j
      rw [reflection_entry hn, reflection_entry hn, mul_assoc, mul_assoc,
        h ⟨a, by omega⟩ a.isLt j]
  rw [eqv]
  constructor
  · intro h
    by_cases hex : ∃ a : Fin n, (a : ℕ) < 5 ∧ x a ≠ 0
    · obtain ⟨a, ha, hax⟩ := hex
      rcases mul_self_eq_mul_self_iff.1 (h a ha a) with he | he
      · left
        funext j
        exact mul_right_cancel₀ hax ((h a ha j).trans (by rw [← he]))
      · right; left
        funext j
        apply mul_right_cancel₀ hax
        simpa only [Pi.neg_apply, he, neg_mul_neg] using h a ha j
    · right; right
      intro a ha
      have hx : x a = 0 := by
        by_contra hax
        exact hex ⟨a, ha, hax⟩
      refine ⟨hx, mul_self_eq_zero.1 ?_⟩
      simpa [hx] using (h a ha a).symm
  · rintro (rfl | h | h) a ha j
    · rfl
    · simp [h]
    · rw [(h a ha).1, (h a ha).2, mul_zero, mul_zero]

end Reflection

lemma sphere_iso (n : ℕ) (hn : 1 ≤ n) :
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

lemma cohomology_map_eq_of_homotopic {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) (d : ℕ) :
    let H := ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
      (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
    H.map (TopCat.ofHom f).op = H.map (TopCat.ofHom g).op := by
  obtain ⟨D⟩ := h
  have ht : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := D
  exact congrArg Quiver.Hom.unop
    (ht.congr_homologyMap_singularChainComplexFunctor
      (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2))) d)

lemma epi_app_of_compare {F G : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2)} (sq : F ⟶ G)
    {Y Z : TopCat.{0}ᵒᵖ} (q : Y ⟶ Z) [Epi (F.map q)] [Epi (sq.app Z)]
    [IsIso (G.map q)] : Epi (sq.app Y) := by
  apply (epi_comp_iff_of_isIso (sq.app Y) (G.map q)).mp
  rw [← sq.naturality q]
  infer_instance

lemma map_zero_of_square {F G : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2)} (sq : F ⟶ G)
    {X Y : TopCat.{0}ᵒᵖ} (g : Y ⟶ X) (hX : IsZero (F.obj X))
    [Epi (sq.app Y)] : G.map g = 0 := by
  apply (cancel_epi (sq.app Y)).1
  rw [← sq.naturality g, hX.eq_zero_of_src (sq.app X), comp_zero, comp_zero]

/-- The top-cell pinch of the stunted real projective space has no homotopy right inverse. -/
lemma no_section (h₃ : H3) (n : ℕ) (hn : 12 ≤ n)
    (h₄ : let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
        (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
      let U := {u : Fin n → ℝ // dotProduct u u = 1}
      let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
      ∃ sq : H (n - 5) ⟶ H (n - 1), Epi (sq.app (Opposite.op (TopCat.of P)))) :
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let W := Quot fun (x y : U) =>
      x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin n, (j : ℕ) < 5 → x.val j = 0 ∧ y.val j = 0
    ∀ p : C(W, U),
      (∀ x : U, (p (Quot.mk _ x)).val =
        (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
          (fun j => if (j : ℕ) = 0 then 1 else 0)) →
      ∀ b : C(U, W), ¬ (ContinuousMap.id U).Homotopic (p.comp b) := by
  dsimp only
  intro p _ b h
  let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
    (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
  let U := {u : Fin n → ℝ // dotProduct u u = 1}
  let A : U → U → Prop := fun x y => x.val = y.val ∨ x.val = -y.val
  let R : U → U → Prop := fun x y =>
    x.val = y.val ∨ x.val = -y.val ∨
    ∀ j : Fin n, (j : ℕ) < 5 → x.val j = 0 ∧ y.val j = 0
  let q : C(Quot A, Quot R) :=
    ⟨Quot.lift (Quot.mk R) (fun _ _ h => Quot.sound
      (h.imp_right Or.inl)), continuous_quot_lift _ continuous_quot_mk⟩
  obtain ⟨⟨hbottom, htop⟩, hquotBottom, hquotTop⟩ := h₃ n hn
  obtain ⟨sq, hsq⟩ := h₄
  let X := Opposite.op (TopCat.of U)
  let Y := Opposite.op (TopCat.of (Quot R))
  let Z := Opposite.op (TopCat.of (Quot A))
  let g : Y ⟶ X := (TopCat.ofHom b).op
  let f : X ⟶ Y := (TopCat.ofHom p).op
  obtain ⟨e⟩ := sphere_iso n (by omega)
  let es := (H (n - 5)).mapIso e.op.symm
  let et := (H (n - 1)).mapIso e.op.symm
  have hbottom' : IsZero ((H (n - 5)).obj X) := es.isZero_iff.mpr hbottom
  have hsqEpi : Epi (sq.app Y) :=
    @epi_app_of_compare _ _ sq Y Z (TopCat.ofHom q).op hquotBottom hsq hquotTop
  have hbzero : (H (n - 1)).map g = 0 := map_zero_of_square sq g hbottom'
  have hmap : (H (n - 1)).map (𝟙 X) = (H (n - 1)).map (f ≫ g) :=
    cohomology_map_eq_of_homotopic h (n - 1)
  rw [(H (n - 1)).map_id X, (H (n - 1)).map_comp f g, hbzero, comp_zero] at hmap
  exact htop (et.isZero_iff.mp ((IsZero.iff_id_eq_zero _).mpr hmap))

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  rintro ⟨w, hwc, hwu, hww⟩
  have key : ∀ n : ℕ, 12 ≤ n →
      (let H := fun d => ((singularHomologyFunctor ((ModuleCat.{0} (ZMod 2))ᵒᵖ) d).obj
        (Opposite.op (ModuleCat.of (ZMod 2) (ZMod 2)))).leftOp
       let U := {u : Fin n → ℝ // dotProduct u u = 1}
       let P := Quot fun (x y : U) => x.val = y.val ∨ x.val = -y.val
       ∃ sq : H (n - 5) ⟶ H (n - 1), Epi (sq.app (Opposite.op (TopCat.of P)))) →
      ∀ w : Fin 4 → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) →
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) →
      (∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0) → False := by
    clear hwc hwu hww w
    intro n hn hs w hwc hwu hww
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let V := {v : Fin 5 → Fin n → ℝ //
      ∀ a b, dotProduct (v a) (v b) = if a = b then 1 else 0}
    let F : U → Fin 5 → Fin n → ℝ := fun u => Fin.cons u.val (fun a => w a u.val)
    have hF : Continuous F := by
      apply continuous_pi
      intro a
      refine Fin.cases ?_ (fun b => ?_) a
      · exact continuous_subtype_val
      · exact continuousOn_iff_continuous_domRestrict.1 (hwc b)
    have hFV (u : U) : ∀ a b, dotProduct (F u a) (F u b) = if a = b then 1 else 0 := by
      have h00 : dotProduct u.val u.val = 1 := u.property
      intro a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simpa [F] using h00
      · have h : dotProduct u.val (w b u.val) = 0 := hwu b _ h00
        simpa [F, (Fin.succ_ne_zero b).symm] using h
      · have h : dotProduct u.val (w a u.val) = 0 := hwu a _ h00
        rw [dotProduct_comm] at h
        simpa [F, Fin.succ_ne_zero a] using h
      · have h : dotProduct (w a u.val) (w b u.val) = if a = b then 1 else 0 := hww a b _ h00
        simpa [F, Fin.succ_inj] using h
    let f : C(U, V) := ⟨fun u => ⟨F u, hFV u⟩, hF.subtype_mk hFV⟩
    obtain ⟨cw, hcw⟩ := h₁ n hn
    letI : RelCWComplex (Set.univ : Set V) ∅ := cw
    obtain ⟨hdim, hske⟩ := hcw
    obtain ⟨g, ⟨D⟩, hg⟩ := h₂ n (by omega) V hdim f
    have hn0 (v : V) : dotProduct (v.val 0) (v.val 0) = 1 := by
      simpa using v.property 0 0
    let eval : C(V, U) :=
      ⟨fun v => ⟨v.val 0, hn0 v⟩,
        ((continuous_apply 0).comp continuous_subtype_val).subtype_mk hn0⟩
    let R : U → U → Prop := fun x y =>
      x.val = y.val ∨ x.val = -y.val ∨
        ∀ j : Fin n, (j : ℕ) < 5 → x.val j = 0 ∧ y.val j = 0
    let W := Quot R
    let A : U → Fin 5 → Fin n → ℝ := fun x a =>
      (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
        (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)
    have hA : Continuous A := by
      apply continuous_pi
      intro a
      apply continuous_pi
      intro j
      simp_rw [A, reflection_entry (show 5 ≤ n by omega)]
      exact continuous_const.sub
        ((continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).mul
          ((continuous_apply _).comp continuous_subtype_val))
    have hker (x y : U) : A x = A y ↔ R x y :=
      ⟨fun h => (reflection_fibers (by omega) x.val y.val).1 (congrFun h),
        fun h => funext ((reflection_fibers (by omega) x.val y.val).2 h)⟩
    let A' : U → Set.range A := fun x => ⟨A x, ⟨x, rfl⟩⟩
    have hA' : ∀ x y, R x y → A' x = A' y :=
      fun x y hr => Subtype.ext ((hker x y).2 hr)
    let L : W → Set.range A := Quot.lift A' hA'
    have hLc : Continuous L := continuous_quot_lift hA' (hA.subtype_mk _)
    have hLb : Function.Bijective L := by
      constructor
      · intro w z
        induction w using Quot.inductionOn with
        | _ x =>
          induction z using Quot.inductionOn with
          | _ y =>
            intro he
            exact Quot.sound ((hker x y).1 (congrArg Subtype.val he))
      · rintro ⟨v, x, rfl⟩
        exact ⟨Quot.mk R x, rfl⟩
    let : CompactSpace U := isCompact_iff_compactSpace.1 isCompact_unitSphere
    let e : W ≃ₜ Set.range A :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective L hLb) hLc
    have hAn (x : U) : dotProduct (A x 0) (A x 0) = 1 := by
      obtain ⟨ht, hs⟩ := householder_orth x.property
      let v : Fin n → ℝ := fun j => if (j : ℕ) = 0 then 1 else 0
      have hv : v = Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
        funext j
        simp [v, Pi.single_apply, Fin.ext_iff]
      change dotProduct ((1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec v)
        ((1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec v) = 1
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, Matrix.mulVec_mulVec,
        hs, Matrix.one_mulVec, hv, dotProduct_single_one, Pi.single_eq_same]
    have hPn (v : Set.range A) : dotProduct (v.val 0) (v.val 0) = 1 := by
      obtain ⟨x, hx⟩ := v.property
      rw [← hx]
      exact hAn x
    let P : C(Set.range A, U) :=
      ⟨fun v => ⟨v.val 0, hPn v⟩,
        ((continuous_apply 0).comp continuous_subtype_val).subtype_mk hPn⟩
    let p : C(W, U) := P.comp (e : C(W, Set.range A))
    have hBg (u : U) : (g u).val ∈ Set.range A := by
      obtain ⟨x, hx⟩ := hske (g u) (hg u)
      exact ⟨x, (funext hx).symm⟩
    let B : C(U, Set.range A) :=
      ⟨fun u => ⟨(g u).val, hBg u⟩,
        (continuous_subtype_val.comp g.continuous).subtype_mk hBg⟩
    let b : C(U, W) := (e.symm : C(Set.range A, W)).comp B
    have hid : eval.comp f = ContinuousMap.id U := by ext u; rfl
    have hpb : eval.comp g = p.comp b := by
      apply ContinuousMap.ext
      intro u
      change eval (g u) = P (e (e.symm (B u)))
      rw [e.apply_symm_apply]
      rfl
    exact no_section h₃ n hn hs p (fun _ => rfl) b
      ⟨((ContinuousMap.Homotopy.refl eval).comp D).cast hid hpb⟩
  exact key 12 le_rfl h₄ w hwc hwu hww

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2
