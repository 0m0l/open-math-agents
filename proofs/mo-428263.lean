import OMAStatements.S_mo_428263
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Preadditive.Biproducts

namespace MO428263

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Preadditive
open OMA.S_mo_428263

section Helpers

variable {C : Type*} [Category* C] [Abelian C]

private lemma image_ι_comp_eq_zero_of_exact {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0) : Limits.image.ι f ≫ g = 0 := by
  rw [← cancel_epi (Limits.factorThruImage f), Limits.image.fac_assoc, w, comp_zero]

private lemma factorThruImage_exact {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f (Limits.factorThruImage g)
      (by rw [← cancel_mono (Limits.image.ι g), Category.assoc, Limits.image.fac, w,
        zero_comp])).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A y hy
  have h1 : y ≫ Limits.factorThruImage g = 0 := hy
  have hyg : y ≫ g = 0 := by
    calc y ≫ g = y ≫ (Limits.factorThruImage g ≫ Limits.image.ι g) := by
          congr 1; exact (Limits.image.fac g).symm
      _ = (y ≫ Limits.factorThruImage g) ≫ Limits.image.ι g := (Category.assoc _ _ _).symm
      _ = 0 := by rw [h1, zero_comp]
  exact (ShortComplex.exact_iff_exact_up_to_refinements _).mp h y hyg

private lemma image_ι_exact {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (Limits.image.ι f) g (image_ι_comp_eq_zero_of_exact w)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A y hy
  obtain ⟨A', π, hπ, x, hx⟩ := (ShortComplex.exact_iff_exact_up_to_refinements _).mp h y hy
  exact ⟨A', π, hπ, x ≫ Limits.factorThruImage f, by simpa [Category.assoc, Limits.image.fac] using hx⟩

private lemma exact_desc_of_epi {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) [Epi g]
    (φ : Y ⟶ W) (hφ : f ≫ φ = 0) :
    ∃ ψ : Z ⟶ W, g ≫ ψ = φ := by
  have hcolim := h.gIsCokernel
  exact ⟨hcolim.desc (CokernelCofork.ofπ φ hφ), hcolim.fac (CokernelCofork.ofπ φ hφ) WalkingParallelPair.one⟩

private lemma exact_lift_of_mono {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) [Mono f]
    (φ : W ⟶ Y) (hφ : φ ≫ g = 0) :
    ∃ ψ : W ⟶ X, ψ ≫ f = φ := by
  have hlim := h.fIsKernel
  exact ⟨hlim.lift (KernelFork.ofι φ hφ), hlim.fac (KernelFork.ofι φ hφ) WalkingParallelPair.zero⟩

private lemma cokernel_iso_of_shortExact {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) [Epi g] :
    Nonempty (Limits.cokernel f ≅ Z) :=
  ⟨IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) h.gIsCokernel⟩

private noncomputable def isoImageOfEpiMono {X I Y : C} {f : X ⟶ Y}
    (e : X ⟶ I) (m : I ⟶ Y) [Epi e] [Mono m] (fac : e ≫ m = f) :
    I ≅ Limits.image f := by
  let inv : Limits.image f ⟶ I :=
    Limits.image.lift { I := I, m := m, m_mono := inferInstance, e := e, fac := fac }
  have hinv_m : inv ≫ m = Limits.image.ι f := Limits.image.lift_fac _
  have hfac_inv : Limits.factorThruImage f ≫ inv = e := by
    rw [← cancel_mono m, Category.assoc, hinv_m, Limits.image.fac, fac]
  haveI : Mono inv := mono_of_mono_fac hinv_m
  haveI : Epi inv := epi_of_epi_fac hfac_inv
  haveI : IsIso inv := isIso_of_mono_of_epi inv
  exact (asIso inv).symm

private lemma isoImageOfEpiMono_hom_comp_ι {X I Y : C} {f : X ⟶ Y}
    (e : X ⟶ I) (m : I ⟶ Y) [Epi e] [Mono m] (fac : e ≫ m = f) :
    (isoImageOfEpiMono e m fac).hom ≫ Limits.image.ι f = m := by
  rw [← (isoImageOfEpiMono e m fac).eq_inv_comp]
  exact (Limits.image.lift_fac _).symm

private noncomputable def homologyIsoX₂OfZero (S : ShortComplex C) (hf : S.f = 0) (hg : S.g = 0) :
    S.homology ≅ S.X₂ :=
  let e1 : S.cycles ≅ S.X₂ :=
    { hom := S.iCycles
      inv := S.liftCycles (𝟙 S.X₂) (by simp [hg])
      hom_inv_id := by
        rw [← cancel_mono S.iCycles]
        simp
      inv_hom_id := by simp }
  let e2 : S.cycles ≅ S.homology :=
    { hom := S.homologyπ
      inv := S.descHomology (𝟙 S.cycles) (by
        rw [← cancel_mono S.iCycles]
        simp [hf])
      hom_inv_id := by simp
      inv_hom_id := by
        rw [← cancel_epi S.homologyπ]
        simp }
  e2.symm ≪≫ e1

private lemma isZero_of_mono_to_isZero {X Y : C} (f : X ⟶ Y) [Mono f] (h : IsZero Y) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  rw [← cancel_mono f]
  exact h.eq_of_tgt _ _

private lemma isZero_of_epi_from_isZero {X Y : C} (f : X ⟶ Y) [Epi f] (h : IsZero X) :
    IsZero Y := by
  rw [IsZero.iff_id_eq_zero]
  rw [← cancel_epi f]
  exact h.eq_of_src _ _

private lemma isZero_homology_of_isZero_X₂ (S : ShortComplex C) (h : IsZero S.X₂) :
    IsZero S.homology :=
  isZero_of_epi_from_isZero S.homologyπ (isZero_of_mono_to_isZero S.iCycles h)

end Helpers

section Part1

variable {C : Type*} [Category* C] [Abelian C]

private def jShifted {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    EC.D (p + 1) n ⟶ (EC.diffShortComplex (p + ↑(s + 1)) n).X₂ :=
  EC.j (p + 1) n ≫ eqToHom (by congr 1; omega)

private lemma j_comp_d_aux {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    jShifted EC p n ≫ (EC.diffShortComplex (p + ↑(s + 1)) n).g = 0 := by
  show (EC.j (p + 1) n ≫ eqToHom (by congr 1; omega)) ≫
    (EC.k (p + ↑(s + 1)) n ≫ EC.j (p + ↑(s + 1) + 1) (n + 1)) = 0
  have hjk : ∀ (p' : ℤ) (hp : (p + 1) + ↑s = p'),
      EC.j (p + 1) n ≫ eqToHom (by rw [hp]) ≫ EC.k p' n = 0 := by
    rintro _ rfl
    simpa using EC.comp_jk (p + 1) n
  rw [Category.assoc, reassoc_of% (hjk (p + ↑(s + 1)) (by omega)), zero_comp]

private lemma comp_liftCycles_eq (S : ShortComplex C) {A B : C} (x : A ⟶ B)
    (f : B ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    x ≫ S.liftCycles f hf = S.liftCycles (x ≫ f) (by rw [Category.assoc, hf, comp_zero]) := by
  rw [← cancel_mono S.iCycles]
  simp only [Category.assoc, ShortComplex.liftCycles_i]

private lemma liftCycles_comp_iCycles_comp (S : ShortComplex C) {A B : C}
    (f : A ⟶ S.X₂) (hf : f ≫ S.g = 0) (k : S.X₂ ⟶ B) :
    S.liftCycles f hf ≫ S.iCycles ≫ k = f ≫ k := by
  rw [← Category.assoc, ShortComplex.liftCycles_i]

private lemma k_comp_j_eq_dIn {s : ℕ} (EC : ExactCouple C s) (p m : ℤ) :
    EC.k p m ≫ jShifted EC p (m + 1) =
      eqToHom (by dsimp [ExactCouple.diffShortComplex]; congr 1 <;> omega) ≫
        (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).f := by
  dsimp only [jShifted]
  have hgen : ∀ (p' n' : ℤ) (hp : p' - 1 - ↑s = p) (hn : n' - 1 = m),
      EC.k p m ≫ EC.j (p + 1) (m + 1) ≫
        eqToHom (by rw [show (p + 1) + ↑s = p' by omega, show m + 1 = n' by omega]) =
        eqToHom (by rw [hp, hn]) ≫
          EC.d (p' - 1 - ↑s) (n' - 1) ≫
            eqToHom (by rw [show (p' - 1 - ↑s) + 1 + ↑s = p' by omega, show (n' - 1) + 1 = n' by omega]) := by
    rintro p' n' rfl rfl
    simp only [ExactCouple.d, eqToHom_refl, Category.id_comp, Category.assoc]
  exact hgen (p + ↑(s + 1)) (m + 1) (by omega) (by omega)

private lemma derivedJ_exists_succ {s : ℕ} (EC : ExactCouple C s) (p m : ℤ) :
    ∃ ψ : Limits.image (EC.i p (m + 1)) ⟶ (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).homology,
      Limits.factorThruImage (EC.i p (m + 1)) ≫ ψ =
        (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).liftCycles
          (jShifted EC p (m + 1)) (j_comp_d_aux EC p (m + 1)) ≫
        (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).homologyπ := by
  have hex := factorThruImage_exact (EC.comp_ki p m) (EC.exact_ki p m)
  have hzero : EC.k p m ≫
      ((EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).liftCycles
        (jShifted EC p (m + 1)) (j_comp_d_aux EC p (m + 1)) ≫
      (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).homologyπ) = 0 := by
    have hcomp : EC.k p m ≫
        (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).liftCycles
          (jShifted EC p (m + 1)) (j_comp_d_aux EC p (m + 1)) =
        eqToHom (by dsimp [ExactCouple.diffShortComplex]; congr 1 <;> omega) ≫
          (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).toCycles := by
      rw [← cancel_mono (EC.diffShortComplex (p + ↑(s + 1)) (m + 1)).iCycles]
      rw [Category.assoc, ShortComplex.liftCycles_i, Category.assoc, ShortComplex.toCycles_i]
      exact k_comp_j_eq_dIn EC p m
    rw [← Category.assoc, hcomp, Category.assoc, ShortComplex.toCycles_comp_homologyπ, comp_zero]
  exact exact_desc_of_epi _ hex _ hzero

set_option maxHeartbeats 800000 in
private lemma derivedJ_exists {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    ∃ ψ : Limits.image (EC.i p n) ⟶ (EC.diffShortComplex (p + ↑(s + 1)) n).homology,
      Limits.factorThruImage (EC.i p n) ≫ ψ =
        (EC.diffShortComplex (p + ↑(s + 1)) n).liftCycles
          (jShifted EC p n) (j_comp_d_aux EC p n) ≫
        (EC.diffShortComplex (p + ↑(s + 1)) n).homologyπ := by
  have hgen : ∀ (m n' : ℤ), m + 1 = n' →
      ∃ ψ : Limits.image (EC.i p n') ⟶ (EC.diffShortComplex (p + ↑(s + 1)) n').homology,
        Limits.factorThruImage (EC.i p n') ≫ ψ =
          (EC.diffShortComplex (p + ↑(s + 1)) n').liftCycles
            (jShifted EC p n') (j_comp_d_aux EC p n') ≫
          (EC.diffShortComplex (p + ↑(s + 1)) n').homologyπ := by
    rintro m _ rfl
    exact derivedJ_exists_succ EC p m
  exact hgen (n - 1) n (by omega)

private noncomputable def derivedJ {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    Limits.image (EC.i p n) ⟶ (EC.diffShortComplex (p + ↑(s + 1)) n).homology :=
  Classical.choose (derivedJ_exists EC p n)

private lemma factorThruImage_comp_derivedJ {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    Limits.factorThruImage (EC.i p n) ≫ derivedJ EC p n =
      (EC.diffShortComplex (p + ↑(s + 1)) n).liftCycles
        (jShifted EC p n) (j_comp_d_aux EC p n) ≫
      (EC.diffShortComplex (p + ↑(s + 1)) n).homologyπ :=
  Classical.choose_spec (derivedJ_exists EC p n)

private lemma derivedK_lift_exists {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    ∃ φ : (EC.diffShortComplex p n).cycles ⟶ Limits.image (EC.i (p + 1) (n + 1)),
      φ ≫ Limits.image.ι (EC.i (p + 1) (n + 1)) =
        (EC.diffShortComplex p n).iCycles ≫ EC.k p n := by
  have hex := image_ι_exact (EC.comp_ij (p + 1) (n + 1)) (EC.exact_ij (p + 1) (n + 1))
  have hzero : ((EC.diffShortComplex p n).iCycles ≫ EC.k p n) ≫ EC.j (p + 1) (n + 1) = 0 := by
    have h1 := (EC.diffShortComplex p n).iCycles_g
    change (EC.diffShortComplex p n).iCycles ≫ EC.k p n ≫ EC.j (p + 1) (n + 1) = 0 at h1
    erw [Category.assoc]
    exact h1
  exact exact_lift_of_mono _ hex ((EC.diffShortComplex p n).iCycles ≫ EC.k p n) hzero

private noncomputable def derivedK {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    (EC.diffShortComplex p n).homology ⟶ Limits.image (EC.i (p + 1) (n + 1)) := by
  let φ := Classical.choose (derivedK_lift_exists EC p n)
  have hφ : φ ≫ Limits.image.ι (EC.i (p + 1) (n + 1)) =
      (EC.diffShortComplex p n).iCycles ≫ EC.k p n :=
    Classical.choose_spec (derivedK_lift_exists EC p n)
  refine (EC.diffShortComplex p n).descHomology φ ?_
  rw [← cancel_mono (Limits.image.ι (EC.i (p + 1) (n + 1))), Category.assoc, hφ, zero_comp]
  have hti := (EC.diffShortComplex p n).toCycles_i
  erw [← Category.assoc, hti]
  show (EC.d (p - 1 - ↑s) (n - 1) ≫ eqToHom (by congr 1 <;> omega)) ≫ EC.k p n = 0
  dsimp only [ExactCouple.d]
  rw [Category.assoc, Category.assoc]
  have hjk : ∀ (p' n' : ℤ) (hp : (p - 1 - ↑s) + 1 + ↑s = p') (hn : n - 1 + 1 = n'),
      EC.j ((p - 1 - ↑s) + 1) (n - 1 + 1) ≫
        eqToHom (by rw [hp, hn]) ≫ EC.k p' n' = 0 := by
    rintro _ _ rfl rfl
    simpa using EC.comp_jk ((p - 1 - ↑s) + 1) (n - 1 + 1)
  rw [hjk p n (by omega) (by omega), comp_zero]

private lemma homologyπ_comp_derivedK_comp_ι {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    (EC.diffShortComplex p n).homologyπ ≫ derivedK EC p n ≫
      Limits.image.ι (EC.i (p + 1) (n + 1)) =
      (EC.diffShortComplex p n).iCycles ≫ EC.k p n := by
  dsimp only [derivedK]
  rw [← Category.assoc, ShortComplex.π_descHomology]
  exact Classical.choose_spec (derivedK_lift_exists EC p n)

private noncomputable def derivedI {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    Limits.image (EC.i (p + 1) n) ⟶ Limits.image (EC.i p n) :=
  Limits.image.ι (EC.i (p + 1) n) ≫ Limits.factorThruImage (EC.i p n)

private lemma derivedI_comp_derivedJ {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    derivedI EC p n ≫ derivedJ EC p n = 0 := by
  rw [← cancel_epi (Limits.factorThruImage (EC.i (p + 1) n)), comp_zero]
  dsimp only [derivedI]
  rw [← Category.assoc, ← Category.assoc, Limits.image.fac, Category.assoc,
    factorThruImage_comp_derivedJ]
  set S := EC.diffShortComplex (p + ↑(s + 1)) n
  rw [← Category.assoc]
  have h0 : EC.i (p + 1) n ≫ S.liftCycles (jShifted EC p n) (j_comp_d_aux EC p n) = 0 := by
    rw [← cancel_mono S.iCycles]
    rw [Category.assoc, ShortComplex.liftCycles_i]
    dsimp only [jShifted]
    rw [← Category.assoc, EC.comp_ij, zero_comp, zero_comp]
  rw [h0, zero_comp]

set_option maxHeartbeats 800000 in
private lemma derivedJ_comp_derivedK {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    derivedJ EC p n ≫ derivedK EC (p + ↑(s + 1)) n = 0 := by
  rw [← cancel_epi (Limits.factorThruImage (EC.i p n)), comp_zero]
  rw [← cancel_mono (Limits.image.ι (EC.i (p + ↑(s + 1) + 1) (n + 1))), zero_comp]
  have hstep1 : Limits.factorThruImage (EC.i p n) ≫ derivedJ EC p n ≫
      derivedK EC (p + ↑(s + 1)) n ≫ Limits.image.ι (EC.i (p + ↑(s + 1) + 1) (n + 1)) =
      (EC.diffShortComplex (p + ↑(s + 1)) n).liftCycles
        (jShifted EC p n) (j_comp_d_aux EC p n) ≫
      ((EC.diffShortComplex (p + ↑(s + 1)) n).homologyπ ≫
        derivedK EC (p + ↑(s + 1)) n ≫ Limits.image.ι (EC.i (p + ↑(s + 1) + 1) (n + 1))) := by
    rw [← Category.assoc, factorThruImage_comp_derivedJ, Category.assoc]
  rw [Category.assoc, Category.assoc, hstep1, homologyπ_comp_derivedK_comp_ι]
  rw [liftCycles_comp_iCycles_comp (EC.diffShortComplex (p + ↑(s + 1)) n)
    (jShifted EC p n) (j_comp_d_aux EC p n) (EC.k (p + ↑(s + 1)) n)]
  dsimp only [jShifted]
  have hjk : ∀ (p' : ℤ) (hp : (p + 1) + ↑s = p'),
      EC.j (p + 1) n ≫ eqToHom (by rw [hp]) ≫ EC.k p' n = 0 := by
    rintro _ rfl
    simpa using EC.comp_jk (p + 1) n
  erw [Category.assoc]
  exact hjk (p + ↑(s + 1)) (by omega)

private lemma derivedK_comp_derivedI {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    derivedK EC p n ≫ derivedI EC p (n + 1) = 0 := by
  rw [← cancel_epi (EC.diffShortComplex p n).homologyπ, comp_zero]
  rw [← cancel_mono (Limits.image.ι (EC.i p (n + 1))), zero_comp]
  dsimp only [derivedI]
  rw [Category.assoc]
  have h1 : (EC.diffShortComplex p n).homologyπ ≫
      (derivedK EC p n ≫ Limits.image.ι (EC.i (p + 1) (n + 1)) ≫
      Limits.factorThruImage (EC.i p (n + 1))) ≫ Limits.image.ι (EC.i p (n + 1)) =
      ((EC.diffShortComplex p n).homologyπ ≫ derivedK EC p n ≫
        Limits.image.ι (EC.i (p + 1) (n + 1))) ≫
        (Limits.factorThruImage (EC.i p (n + 1)) ≫ Limits.image.ι (EC.i p (n + 1))) := by
    simp only [Category.assoc]
  rw [h1, Limits.image.fac, homologyπ_comp_derivedK_comp_ι]
  erw [Category.assoc, EC.comp_ki, comp_zero]

private lemma derived_exact_ij_succ {s : ℕ} (EC : ExactCouple C s) (p m : ℤ) :
    (ShortComplex.mk (derivedI EC p (m + 1)) (derivedJ EC p (m + 1))
      (derivedI_comp_derivedJ EC p (m + 1))).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A y hy
  obtain ⟨A₁, π₁, hπ₁, x, hx⟩ :=
    surjective_up_to_refinements_of_epi (Limits.factorThruImage (EC.i p (m + 1))) y
  let S := EC.diffShortComplex (p + ↑(s + 1)) (m + 1)
  have hxj : (x ≫ S.liftCycles
      (jShifted EC p (m + 1)) (j_comp_d_aux EC p (m + 1))) ≫
      S.homologyπ = 0 := by
    rw [Category.assoc, ← factorThruImage_comp_derivedJ, ← Category.assoc, ← hx, Category.assoc]
    have hy' : y ≫ derivedJ EC p (m + 1) = 0 := hy
    rw [hy', comp_zero]
  rw [comp_liftCycles_eq] at hxj
  rw [ShortComplex.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements] at hxj
  obtain ⟨A₂, π₂, hπ₂, e, he⟩ := hxj
  let e' : A₂ ⟶ EC.E p m :=
    e ≫ eqToHom (by dsimp [S, ExactCouple.diffShortComplex]; congr 1 <;> omega)
  have h1 : (π₂ ≫ x - e' ≫ EC.k p m) ≫ EC.j (p + 1) (m + 1) = 0 := by
    rw [sub_comp, sub_eq_zero]
    rw [← cancel_mono (eqToHom (by congr 1; omega) :
      EC.E (p + 1 + ↑s) (m + 1) ⟶ EC.E (p + ↑(s + 1)) (m + 1))]
    have hstep : ((π₂ ≫ x) ≫ EC.j (p + 1) (m + 1)) ≫ eqToHom (by congr 1; omega) = e ≫ S.f := by
      rw [Category.assoc, Category.assoc]
      exact he
    have hstep2 : ((e' ≫ EC.k p m) ≫ EC.j (p + 1) (m + 1)) ≫ eqToHom (by congr 1; omega) =
        e ≫ S.f := by
      dsimp only [e']
      rw [Category.assoc, Category.assoc, Category.assoc]
      change e ≫ eqToHom _ ≫ EC.k p m ≫ jShifted EC p (m + 1) = e ≫ S.f
      rw [k_comp_j_eq_dIn EC p m]
      simp only [S, Category.assoc]
      rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
    exact hstep.trans hstep2.symm
  obtain ⟨A₃, π₃, hπ₃, z, hz⟩ :=
    (ShortComplex.exact_iff_exact_up_to_refinements _).mp (EC.exact_ij (p + 1) (m + 1)) _ h1
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, z ≫ Limits.factorThruImage (EC.i (p + 1) (m + 1)), ?_⟩
  change (π₃ ≫ π₂ ≫ π₁) ≫ y =
    (z ≫ Limits.factorThruImage (EC.i (p + 1) (m + 1))) ≫ derivedI EC p (m + 1)
  dsimp only [derivedI]
  rw [Category.assoc z, ← Category.assoc (Limits.factorThruImage _), Limits.image.fac,
    ← Category.assoc z]
  have hz' : z ≫ EC.i (p + 1) (m + 1) = π₃ ≫ (π₂ ≫ x - e' ≫ EC.k p m) := hz.symm
  rw [hz', Category.assoc π₃ (π₂ ≫ x - e' ≫ EC.k p m), sub_comp, Category.assoc, Category.assoc]
  have hki : EC.k p m ≫ Limits.factorThruImage (EC.i p (m + 1)) = 0 := by
    rw [← cancel_mono (Limits.image.ι (EC.i p (m + 1))), Category.assoc, Limits.image.fac,
      EC.comp_ki, zero_comp]
  rw [Category.assoc e', hki, comp_zero, sub_zero, Category.assoc π₂, ← hx]

private lemma derived_exact_ij {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    (ShortComplex.mk (derivedI EC p n) (derivedJ EC p n) (derivedI_comp_derivedJ EC p n)).Exact := by
  have hgen : ∀ (m n' : ℤ) (hn : m + 1 = n'),
      (ShortComplex.mk (derivedI EC p n') (derivedJ EC p n')
        (derivedI_comp_derivedJ EC p n')).Exact := by
    rintro m _ rfl
    exact derived_exact_ij_succ EC p m
  exact hgen (n - 1) n (by omega)

set_option maxHeartbeats 800000 in
private lemma derived_exact_jk {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    (ShortComplex.mk (derivedJ EC p n) (derivedK EC (p + ↑(s + 1)) n)
      (derivedJ_comp_derivedK EC p n)).Exact := by
  let S := EC.diffShortComplex (p + ↑(s + 1)) n
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A y hy
  obtain ⟨A₁, π₁, hπ₁, e, he_cyc, he_eq⟩ := S.eq_liftCycles_homologyπ_up_to_refinements y
  have hy' : y ≫ derivedK EC (p + ↑(s + 1)) n = 0 := hy
  have hek : (e : A₁ ⟶ EC.E (p + ↑(s + 1)) n) ≫ EC.k (p + ↑(s + 1)) n = 0 := by
    have h1 := congrArg (· ≫ derivedK EC (p + ↑(s + 1)) n ≫
      Limits.image.ι (EC.i (p + ↑(s + 1) + 1) (n + 1))) he_eq
    have hlhs : (π₁ ≫ y) ≫ derivedK EC (p + ↑(s + 1)) n ≫
        Limits.image.ι (EC.i (p + ↑(s + 1) + 1) (n + 1)) = 0 := by
      rw [Category.assoc, ← Category.assoc y, hy', zero_comp, comp_zero]
    have hrhs : (S.liftCycles e he_cyc ≫ S.homologyπ) ≫ derivedK EC (p + ↑(s + 1)) n ≫
        Limits.image.ι (EC.i (p + ↑(s + 1) + 1) (n + 1)) =
        (e : A₁ ⟶ EC.E (p + ↑(s + 1)) n) ≫ EC.k (p + ↑(s + 1)) n := by
      rw [Category.assoc, homologyπ_comp_derivedK_comp_ι]
      exact liftCycles_comp_iCycles_comp S e he_cyc (EC.k (p + ↑(s + 1)) n)
    rw [hlhs, hrhs] at h1
    exact h1.symm
  have hek' : ((e : A₁ ⟶ EC.E (p + ↑(s + 1)) n) ≫
      eqToHom (by congr 1; omega : EC.E (p + ↑(s + 1)) n = EC.E ((p + 1) + ↑s) n)) ≫
      EC.k ((p + 1) + ↑s) n = 0 := by
    have hgen : ∀ (q : ℤ) (hq : p + ↑(s + 1) = q),
        (e : A₁ ⟶ EC.E (p + ↑(s + 1)) n) ≫
          (eqToHom (by rw [hq]) : EC.E (p + ↑(s + 1)) n ⟶ EC.E q n) ≫ EC.k q n = 0 := by
      rintro _ rfl
      erw [eqToHom_refl, Category.id_comp]
      exact hek
    erw [Category.assoc]
    exact hgen ((p + 1) + ↑s) (by omega)
  obtain ⟨A₂, π₂, hπ₂, x, hx⟩ :=
    (ShortComplex.exact_iff_exact_up_to_refinements _).mp (EC.exact_jk (p + 1) n) _ hek'
  refine ⟨A₂, π₂ ≫ π₁, inferInstance, x ≫ Limits.factorThruImage (EC.i p n), ?_⟩
  change (π₂ ≫ π₁) ≫ y = (x ≫ Limits.factorThruImage (EC.i p n)) ≫ derivedJ EC p n
  rw [Category.assoc x, factorThruImage_comp_derivedJ, Category.assoc, he_eq,
    ← Category.assoc π₂, ← Category.assoc x]
  have hcyc : π₂ ≫ S.liftCycles e he_cyc =
      x ≫ S.liftCycles (jShifted EC p n) (j_comp_d_aux EC p n) := by
    rw [← cancel_mono S.iCycles]
    rw [Category.assoc, ShortComplex.liftCycles_i, Category.assoc, ShortComplex.liftCycles_i]
    dsimp only [jShifted]
    have hx' : π₂ ≫ (e : A₁ ⟶ EC.E (p + ↑(s + 1)) n) ≫
        (eqToHom (by congr 1; omega) : EC.E (p + ↑(s + 1)) n ⟶ EC.E ((p + 1) + ↑s) n) =
        x ≫ EC.j (p + 1) n := hx
    have hx'' := congrArg (· ≫ eqToHom (by rw [show (p + 1) + ↑s = p + ↑(s + 1) by omega] :
      EC.E ((p + 1) + ↑s) n = EC.E (p + ↑(s + 1)) n)) hx'
    dsimp only at hx''
    rw [Category.assoc x] at hx''
    erw [Category.assoc, Category.assoc e, eqToHom_trans, eqToHom_refl, Category.comp_id] at hx''
    exact hx''
  exact congrArg (· ≫ S.homologyπ) hcyc

private lemma derived_exact_ki {s : ℕ} (EC : ExactCouple C s) (p n : ℤ) :
    (ShortComplex.mk (derivedK EC p n) (derivedI EC p (n + 1))
      (derivedK_comp_derivedI EC p n)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A y hy
  have hy' : y ≫ derivedI EC p (n + 1) = 0 := hy
  have hyi : (y ≫ Limits.image.ι (EC.i (p + 1) (n + 1))) ≫ EC.i p (n + 1) = 0 := by
    dsimp only [derivedI] at hy'
    calc (y ≫ Limits.image.ι (EC.i (p + 1) (n + 1))) ≫ EC.i p (n + 1)
        = (y ≫ Limits.image.ι (EC.i (p + 1) (n + 1))) ≫
            (Limits.factorThruImage (EC.i p (n + 1)) ≫ Limits.image.ι (EC.i p (n + 1))) := by
          congr 1; exact (Limits.image.fac _).symm
      _ = (y ≫ Limits.image.ι (EC.i (p + 1) (n + 1)) ≫
            Limits.factorThruImage (EC.i p (n + 1))) ≫ Limits.image.ι (EC.i p (n + 1)) := by
          simp only [Category.assoc]
      _ = 0 := by rw [hy', zero_comp]
  obtain ⟨A₁, π₁, hπ₁, e, he⟩ :=
    (ShortComplex.exact_iff_exact_up_to_refinements _).mp (EC.exact_ki p n) _ hyi
  have he' : π₁ ≫ y ≫ Limits.image.ι (EC.i (p + 1) (n + 1)) = e ≫ EC.k p n := he
  have hed : e ≫ (EC.diffShortComplex p n).g = 0 := by
    change e ≫ EC.k p n ≫ EC.j (p + 1) (n + 1) = 0
    rw [← Category.assoc, ← he', Category.assoc, Category.assoc,
      image_ι_comp_eq_zero_of_exact (EC.comp_ij (p + 1) (n + 1)), comp_zero, comp_zero]
  refine ⟨A₁, π₁, hπ₁, (EC.diffShortComplex p n).liftCycles e hed ≫
    (EC.diffShortComplex p n).homologyπ, ?_⟩
  change π₁ ≫ y = ((EC.diffShortComplex p n).liftCycles e hed ≫
    (EC.diffShortComplex p n).homologyπ) ≫ derivedK EC p n
  rw [← cancel_mono (Limits.image.ι (EC.i (p + 1) (n + 1)))]
  rw [Category.assoc, Category.assoc, Category.assoc, homologyπ_comp_derivedK_comp_ι]
  rw [liftCycles_comp_iCycles_comp (EC.diffShortComplex p n) e hed (EC.k p n), he']
  rfl

/-- The Massey derived exact couple of `EC : ExactCouple C s`. -/
noncomputable def derived {s : ℕ} (EC : ExactCouple C s) : ExactCouple C (s + 1) where
  D p n := Limits.image (EC.i p n)
  E p n := (EC.diffShortComplex p n).homology
  i := derivedI EC
  j := derivedJ EC
  k := derivedK EC
  comp_ij := derivedI_comp_derivedJ EC
  comp_jk := derivedJ_comp_derivedK EC
  comp_ki := derivedK_comp_derivedI EC
  exact_ij := derived_exact_ij EC
  exact_jk := derived_exact_jk EC
  exact_ki := derived_exact_ki EC

private lemma isDerivedCouple_derived {s : ℕ} (EC : ExactCouple C s) :
    EC.IsDerivedCouple (derived EC) := by
  refine ⟨fun _ _ => Iso.refl _, fun _ _ => Iso.refl _, ?_, ?_, ?_⟩
  · intro p n
    simp [derived, derivedI, Limits.image.fac]
  · intro p n
    dsimp only [derived, Iso.refl_inv, Iso.refl_hom]
    rw [Category.id_comp, Category.comp_id]
    exact factorThruImage_comp_derivedJ EC p n
  · intro p n
    simpa [derived] using homologyπ_comp_derivedK_comp_ι EC p n

/-- Iterated derived exact couples starting from `EC : ExactCouple C 0`. -/
noncomputable def iterDerived (EC : ExactCouple C 0) : ∀ r : ℕ, ExactCouple C r
  | 0 => EC
  | r + 1 => derived (iterDerived EC r)

/-- For every `r : ℕ`, `(iterDerived EC r).D p n` embeds into `EC.D p n`. -/
private noncomputable def iterDerivedEmb (EC : ExactCouple C 0) :
    ∀ (r : ℕ) (p n : ℤ), (iterDerived EC r).D p n ⟶ EC.D p n
  | 0, _, _ => 𝟙 _
  | r + 1, p, n => Limits.image.ι ((iterDerived EC r).i p n) ≫ iterDerivedEmb EC r p n

private instance iterDerivedEmb_mono (EC : ExactCouple C 0) (r : ℕ) (p n : ℤ) :
    Mono (iterDerivedEmb EC r p n) := by
  induction r with
  | zero => dsimp only [iterDerivedEmb, iterDerived]; infer_instance
  | succ r ih => dsimp only [iterDerivedEmb, iterDerived, derived]; exact mono_comp _ _

private lemma iterDerived_i_comp_emb (EC : ExactCouple C 0) (r : ℕ) (p n : ℤ) :
    (iterDerived EC r).i p n ≫ iterDerivedEmb EC r p n =
      iterDerivedEmb EC r (p + 1) n ≫ EC.i p n := by
  induction r generalizing p with
  | zero =>
    dsimp only [iterDerived, iterDerivedEmb]
    rw [Category.comp_id, Category.id_comp]
  | succ r ih =>
    dsimp only [iterDerived, derived, derivedI, iterDerivedEmb]
    rw [Category.assoc, ← Category.assoc (Limits.factorThruImage _), Limits.image.fac,
      Category.assoc, ih]

private noncomputable def iterDerivedEpi (EC : ExactCouple C 0) :
    ∀ (r : ℕ) (p n : ℤ), EC.D (p + r) n ⟶ (iterDerived EC r).D p n
  | 0, _, _ => eqToHom (by simp [iterDerived])
  | r + 1, p, n =>
    eqToHom (by rw [show p + ↑(r + 1) = (p + 1) + ↑r by omega]) ≫
      iterDerivedEpi EC r (p + 1) n ≫
      Limits.factorThruImage ((iterDerived EC r).i p n)

private instance iterDerivedEpi_epi (EC : ExactCouple C 0) (r : ℕ) (p n : ℤ) :
    Epi (iterDerivedEpi EC r p n) := by
  induction r generalizing p with
  | zero => dsimp only [iterDerivedEpi, iterDerived]; infer_instance
  | succ r ih =>
    dsimp only [iterDerivedEpi, iterDerived, derived]
    haveI := ih (p + 1)
    exact epi_comp _ _

private lemma iterI_step_left (EC : ExactCouple C 0) (n : ℤ) (k : ℕ) (q : ℤ) :
    eqToHom (by rw [show q + ↑(k + 1) = (q + 1) + ↑k by omega]) ≫
      EC.iterI (q + 1) k n ≫ EC.i q n = EC.iterI q (k + 1) n := by
  induction k generalizing q with
  | zero =>
    dsimp only [ExactCouple.iterI]
    have hgen : ∀ (z : ℤ) (hz : z = q),
        (eqToHom (by rw [show q + ↑(1 : ℕ) = q + 1 + ↑(0 : ℕ) by omega]) :
            EC.D (q + ↑(1 : ℕ)) n ⟶ EC.D (q + 1 + ↑(0 : ℕ)) n) ≫
          (eqToHom (by simp) : EC.D (q + 1 + ↑(0 : ℕ)) n ⟶ EC.D (q + 1) n) ≫ EC.i q n =
          (eqToHom (by rw [show q + ↑(1 : ℕ) = z + 1 by omega]) :
            EC.D (q + ↑(1 : ℕ)) n ⟶ EC.D (z + 1) n) ≫
          EC.i z n ≫ (eqToHom (by rw [hz]) : EC.D z n ⟶ EC.D q n) := by
      rintro _ rfl
      simp
    simpa [Category.assoc] using hgen (q + ↑(0 : ℕ)) (by omega)
  | succ k ih =>
    have hprev := ih q
    change eqToHom _ ≫ (eqToHom _ ≫ EC.i ((q + 1) + ↑k) n ≫ EC.iterI (q + 1) k n) ≫ EC.i q n =
      eqToHom _ ≫ EC.i (q + ↑(k + 1)) n ≫ EC.iterI q (k + 1) n
    rw [← hprev]
    simp only [Category.assoc]
    have hgen : ∀ (a b : ℤ) (ha : q + ↑(k + 1 + 1) = a + 1) (hab : a = b),
        (eqToHom (by rw [ha]) : EC.D (q + ↑(k + 1 + 1)) n ⟶ EC.D (a + 1) n) ≫
          EC.i a n ≫ eqToHom (by rw [hab]) =
          (eqToHom (by rw [ha, hab]) : EC.D (q + ↑(k + 1 + 1)) n ⟶ EC.D (b + 1) n) ≫ EC.i b n := by
      rintro _ _ _ rfl
      simp
    have h2 := hgen ((q + 1) + ↑k) (q + ↑(k + 1)) (by omega) (by omega)
    have h3 : (eqToHom (by rw [show q + ↑(k + 1 + 1) = (q + 1) + ↑(k + 1) by omega]) :
          EC.D (q + ↑(k + 1 + 1)) n ⟶ EC.D ((q + 1) + ↑(k + 1)) n) ≫
        (eqToHom (by rw [show (q + 1) + ↑(k + 1) = (q + 1) + ↑k + 1 by omega]) :
          EC.D ((q + 1) + ↑(k + 1)) n ⟶ EC.D ((q + 1) + ↑k + 1) n) =
        eqToHom (by rw [show q + ↑(k + 1 + 1) = (q + 1) + ↑k + 1 by omega]) := by
      simp
    rw [← Category.assoc (eqToHom _), h3]
    have h4 : (eqToHom (by rw [show q + ↑(k + 1 + 1) = (q + 1) + ↑k + 1 by omega]) :
          EC.D (q + ↑(k + 1 + 1)) n ⟶ EC.D ((q + 1) + ↑k + 1) n) ≫
        EC.i ((q + 1) + ↑k) n ≫ EC.iterI (q + 1) k n ≫ EC.i q n =
        ((eqToHom (by rw [show q + ↑(k + 1 + 1) = (q + 1) + ↑k + 1 by omega]) :
            EC.D (q + ↑(k + 1 + 1)) n ⟶ EC.D ((q + 1) + ↑k + 1) n) ≫
          EC.i ((q + 1) + ↑k) n ≫
          eqToHom (by rw [show (q + 1) + ↑k = q + ↑(k + 1) by omega])) ≫
        eqToHom (by rw [show q + ↑(k + 1) = (q + 1) + ↑k by omega]) ≫
          EC.iterI (q + 1) k n ≫ EC.i q n := by
      simp [Category.assoc]
    rw [h4, h2]
    simp [Category.assoc]

private lemma iterDerivedEpi_comp_emb (EC : ExactCouple C 0) (r : ℕ) (p n : ℤ) :
    iterDerivedEpi EC r p n ≫ iterDerivedEmb EC r p n = EC.iterI p r n := by
  induction r generalizing p with
  | zero =>
    dsimp only [iterDerivedEpi, iterDerivedEmb, iterDerived, ExactCouple.iterI]
    rw [Category.comp_id]
  | succ r ih =>
    dsimp only [iterDerivedEpi, iterDerivedEmb, iterDerived, derived]
    rw [Category.assoc, Category.assoc, ← Category.assoc (Limits.factorThruImage _),
      Limits.image.fac, iterDerived_i_comp_emb,
      ← Category.assoc (iterDerivedEpi EC r (p + 1) n), ih]
    exact iterI_step_left EC n r p

private noncomputable def iterDerivedDIsoImage (EC : ExactCouple C 0) (r : ℕ) (p n : ℤ) :
    (iterDerived EC r).D p n ≅ Limits.image (EC.iterI p r n) :=
  isoImageOfEpiMono (iterDerivedEpi EC r p n) (iterDerivedEmb EC r p n)
    (iterDerivedEpi_comp_emb EC r p n)

private lemma iterDerived_D_isZero (EC : ExactCouple C 0) (hb : EC.IsFirstQuadrantBounded)
    (r : ℕ) (p n : ℤ) (h : n < p + r) : IsZero ((iterDerived EC r).D p n) :=
  isZero_of_epi_from_isZero (iterDerivedEpi EC r p n) (hb.1 (p + r) n h)

private lemma iterDerived_E_isZero_of_neg (EC : ExactCouple C 0) (hb : EC.IsFirstQuadrantBounded)
    (r : ℕ) (p n : ℤ) (hp : p < 0) : IsZero ((iterDerived EC r).E p n) := by
  induction r generalizing p n with
  | zero =>
    haveI h1 : IsIso (EC.i p n) := hb.2 p n hp
    haveI h2 : IsIso (EC.i p (n + 1)) := hb.2 p (n + 1) hp
    have hj : EC.j p n = 0 := by
      rw [← cancel_epi (EC.i p n), EC.comp_ij, comp_zero]
    have hk : EC.k p n = 0 := by
      rw [← cancel_mono (EC.i p (n + 1)), EC.comp_ki, zero_comp]
    have hex := EC.exact_jk p n
    have hk' : EC.k (p + ↑(0 : ℕ)) n = 0 := by
      rw [Nat.cast_zero, add_zero]
      exact hk
    have hz := hex.isZero_X₂ hj hk'
    exact hz.of_iso (eqToIso (by congr 1; omega))
  | succ r ih =>
    have hz : IsZero ((iterDerived EC r).E p n) := ih p n hp
    dsimp only [iterDerived, derived]
    exact isZero_homology_of_isZero_X₂ _ hz

private lemma iterDerived_E_isZero_of_gt (EC : ExactCouple C 0) (hb : EC.IsFirstQuadrantBounded)
    (r : ℕ) (p n : ℤ) (h : n < p) : IsZero ((iterDerived EC r).E p n) := by
  induction r generalizing p n with
  | zero =>
    have hz1 : IsZero (EC.D p n) := hb.1 p n h
    have hz2 : IsZero (EC.D (p + ↑(0 : ℕ) + 1) (n + 1)) := hb.1 _ _ (by omega)
    have hz := (EC.exact_jk p n).isZero_of_both_isZero hz1 hz2
    exact hz.of_iso (eqToIso (by congr 1; omega))
  | succ r ih =>
    have hz : IsZero ((iterDerived EC r).E p n) := ih p n h
    dsimp only [iterDerived, derived]
    exact isZero_homology_of_isZero_X₂ _ hz

private lemma iterDerived_stabilize (EC : ExactCouple C 0) (hb : EC.IsFirstQuadrantBounded)
    (n p r : ℕ) (hr : max p (n + 1 - p) ≤ r) :
    Nonempty ((iterDerived EC r).E p n ≅ (iterDerived EC (r + 1)).E p n) := by
  set S := (iterDerived EC r).diffShortComplex p n
  have hf : S.f = 0 := by
    have hz : IsZero ((iterDerived EC r).E ((p : ℤ) - 1 - ↑r) ((n : ℤ) - 1)) :=
      iterDerived_E_isZero_of_neg EC hb r _ _ (by omega)
    exact hz.eq_of_src _ _
  have hg : S.g = 0 := by
    have hz : IsZero ((iterDerived EC r).E ((p : ℤ) + 1 + ↑r) ((n : ℤ) + 1)) :=
      iterDerived_E_isZero_of_gt EC hb r _ _ (by omega)
    exact hz.eq_of_tgt _ _
  exact ⟨(homologyIsoX₂OfZero S hf hg).symm⟩

private lemma iterDerived_stabilize_ge (EC : ExactCouple C 0) (hb : EC.IsFirstQuadrantBounded)
    (n p r₁ r₂ : ℕ) (hr₁ : max p (n + 1 - p) ≤ r₁) (hle : r₁ ≤ r₂) :
    Nonempty ((iterDerived EC r₁).E p n ≅ (iterDerived EC r₂).E p n) := by
  induction hle with
  | refl => exact ⟨Iso.refl _⟩
  | @step m hle ih =>
    obtain ⟨e1⟩ := ih
    obtain ⟨e2⟩ := iterDerived_stabilize EC hb n p m (le_trans hr₁ hle)
    exact ⟨e1 ≪≫ e2⟩

private lemma iterI_iso_of_neg (EC : ExactCouple C 0) (hb : EC.IsFirstQuadrantBounded)
    (p : ℤ) (k : ℕ) (n : ℤ) (h : p + k ≤ 0) : IsIso (EC.iterI p k n) := by
  induction k with
  | zero => dsimp [ExactCouple.iterI]; infer_instance
  | succ k ih =>
    dsimp only [ExactCouple.iterI]
    haveI : IsIso (EC.i (p + k) n) := hb.2 (p + k) n (by omega)
    haveI : IsIso (EC.iterI p k n) := ih (by omega)
    infer_instance

private lemma iterI_split (EC : ExactCouple C 0) (p : ℤ) (a b : ℕ) (n : ℤ) :
    EC.iterI p (a + b) n =
      eqToHom (by rw [show p + ↑(a + b) = (p + ↑a) + ↑b by omega]) ≫
        EC.iterI (p + a) b n ≫ EC.iterI p a n := by
  induction b with
  | zero => simp [ExactCouple.iterI]
  | succ b ih =>
    have hrew : ∀ (k : ℕ) (hk : a + (b + 1) = k),
        EC.iterI p (a + (b + 1)) n = eqToHom (by rw [hk]) ≫ EC.iterI p k n := by
      rintro _ rfl; simp
    rw [hrew ((a + b) + 1) (by omega)]
    dsimp only [ExactCouple.iterI]
    rw [ih]
    simp only [Category.assoc]
    have hgen : ∀ (x y : ℤ) (hx : p + ↑(a + (b + 1)) = x + 1) (hxy : x = y),
        (eqToHom (by rw [hx]) : EC.D (p + ↑(a + (b + 1))) n ⟶ EC.D (x + 1) n) ≫
          EC.i x n ≫ eqToHom (by rw [hxy]) =
          (eqToHom (by rw [hx, hxy]) : EC.D (p + ↑(a + (b + 1))) n ⟶ EC.D (y + 1) n) ≫ EC.i y n := by
      rintro _ _ _ rfl
      simp
    have h2 := hgen (p + ↑(a + b)) ((p + ↑a) + ↑b) (by omega) (by omega)
    have h3 : (eqToHom (by rw [show p + ↑(a + (b + 1)) = p + ↑(a + b + 1) by omega]) :
          EC.D (p + ↑(a + (b + 1))) n ⟶ EC.D (p + ↑(a + b + 1)) n) ≫
        (eqToHom (by rw [show p + ↑(a + b + 1) = p + ↑(a + b) + 1 by omega]) :
          EC.D (p + ↑(a + b + 1)) n ⟶ EC.D (p + ↑(a + b) + 1) n) =
        eqToHom (by rw [show p + ↑(a + (b + 1)) = p + ↑(a + b) + 1 by omega]) := by
      simp
    have h4 : (eqToHom (by rw [show p + ↑(a + (b + 1)) = (p + ↑a) + ↑(b + 1) by omega]) :
          EC.D (p + ↑(a + (b + 1))) n ⟶ EC.D ((p + ↑a) + ↑(b + 1)) n) ≫
        (eqToHom (by rw [show (p + ↑a) + ↑(b + 1) = (p + ↑a) + ↑b + 1 by omega]) :
          EC.D ((p + ↑a) + ↑(b + 1)) n ⟶ EC.D ((p + ↑a) + ↑b + 1) n) =
        eqToHom (by rw [show p + ↑(a + (b + 1)) = (p + ↑a) + ↑b + 1 by omega]) := by
      simp
    calc eqToHom (by rw [show p + ↑(a + (b + 1)) = p + ↑(a + b + 1) by omega]) ≫
          eqToHom (by rw [show p + ↑(a + b + 1) = p + ↑(a + b) + 1 by omega]) ≫
          EC.i (p + ↑(a + b)) n ≫
          eqToHom (by rw [show p + ↑(a + b) = (p + ↑a) + ↑b by omega]) ≫
          EC.iterI (p + ↑a) b n ≫ EC.iterI p a n
        = ((eqToHom (by rw [show p + ↑(a + (b + 1)) = p + ↑(a + b) + 1 by omega]) :
              EC.D (p + ↑(a + (b + 1))) n ⟶ EC.D (p + ↑(a + b) + 1) n) ≫
            EC.i (p + ↑(a + b)) n ≫
            eqToHom (by rw [show p + ↑(a + b) = (p + ↑a) + ↑b by omega])) ≫
            EC.iterI (p + ↑a) b n ≫ EC.iterI p a n := by
          rw [← Category.assoc (eqToHom _), h3]
          simp only [Category.assoc]
      _ = ((eqToHom (by rw [show p + ↑(a + (b + 1)) = (p + ↑a) + ↑b + 1 by omega]) :
              EC.D (p + ↑(a + (b + 1))) n ⟶ EC.D ((p + ↑a) + ↑b + 1) n) ≫
            EC.i ((p + ↑a) + ↑b) n) ≫
            EC.iterI (p + ↑a) b n ≫ EC.iterI p a n := by
          rw [h2]
      _ = eqToHom (by rw [show p + ↑(a + (b + 1)) = (p + ↑a) + ↑(b + 1) by omega]) ≫
            eqToHom (by rw [show (p + ↑a) + ↑(b + 1) = (p + ↑a) + ↑b + 1 by omega]) ≫
            EC.i ((p + ↑a) + ↑b) n ≫ EC.iterI (p + ↑a) b n ≫ EC.iterI p a n := by
          rw [← Category.assoc (eqToHom _), h4]
          simp only [Category.assoc]

private lemma strong_convergence_cokernel (EC : ExactCouple C 0) (hb : EC.IsFirstQuadrantBounded)
    (n p : ℕ) (hpn : p ≤ n) :
    Nonempty (Limits.cokernel (EC.filtrationIncl p n) ≅ (iterDerived EC (n + 1)).E p n) := by
  set r := n + 1
  set q : ℤ := (p : ℤ) - (r : ℤ)
  have hqr : q + (r : ℤ) = (p : ℤ) := by omega
  have hDzero : IsZero ((iterDerived EC r).D (q + (r : ℤ) + 1) (n + 1)) :=
    iterDerived_D_isZero EC hb r _ _ (by omega)
  have hkzero : (iterDerived EC r).k (q + (r : ℤ)) n = 0 := hDzero.eq_of_tgt _ _
  haveI hjepi : Epi ((iterDerived EC r).j q n) :=
    ((iterDerived EC r).exact_jk q n).epi_f hkzero
  have hcok : Nonempty (Limits.cokernel ((iterDerived EC r).i q n) ≅
      (iterDerived EC r).E (q + (r : ℤ)) n) :=
    cokernel_iso_of_shortExact _ ((iterDerived EC r).exact_ij q n)
  set a : ℕ := r - p
  have ha : q + (a : ℤ) = 0 := by omega
  haveI hia : IsIso (EC.iterI q a n) := iterI_iso_of_neg EC hb q a n (by omega)
  have hrap : a + p = r := by omega
  have hfac₀ : EC.iterI q r n =
      eqToHom (by rw [show q + ↑r = (0 : ℤ) + ↑p by omega]) ≫ EC.iterI 0 p n ≫
        eqToHom (by rw [ha]) ≫ EC.iterI q a n := by
    have hsp := iterI_split EC q a p n
    have hgen : ∀ (k : ℕ) (hk : a + p = k) (z : ℤ) (hz : q + ↑a = z),
        EC.iterI q k n =
          eqToHom (by rw [show q + ↑k = z + ↑p by omega]) ≫ EC.iterI z p n ≫
            eqToHom (by rw [hz]) ≫ EC.iterI q a n := by
      rintro _ rfl _ rfl
      simpa using hsp
    exact hgen r hrap 0 ha
  set a₁ : ℕ := r - (p + 1)
  have ha₁ : (q + 1) + (a₁ : ℤ) = 0 := by omega
  haveI hia₁ : IsIso (EC.iterI (q + 1) a₁ n) := iterI_iso_of_neg EC hb (q + 1) a₁ n (by omega)
  have hrap₁ : a₁ + (p + 1) = r := by omega
  have hfac₁ : EC.iterI (q + 1) r n =
      eqToHom (by rw [show (q + 1) + ↑r = (0 : ℤ) + ↑(p + 1) by omega]) ≫ EC.iterI 0 (p + 1) n ≫
        eqToHom (by rw [ha₁]) ≫ EC.iterI (q + 1) a₁ n := by
    have hsp := iterI_split EC (q + 1) a₁ (p + 1) n
    have hgen : ∀ (k : ℕ) (hk : a₁ + (p + 1) = k) (z : ℤ) (hz : (q + 1) + ↑a₁ = z),
        EC.iterI (q + 1) k n =
          eqToHom (by rw [show (q + 1) + ↑k = z + ↑(p + 1) by omega]) ≫ EC.iterI z (p + 1) n ≫
            eqToHom (by rw [hz]) ≫ EC.iterI (q + 1) a₁ n := by
      rintro _ rfl _ rfl
      simpa using hsp
    exact hgen r hrap₁ 0 ha₁
  let g₀ : EC.D 0 n ⟶ EC.D q n := eqToHom (by rw [ha]) ≫ EC.iterI q a n
  let g₁ : EC.D 0 n ⟶ EC.D (q + 1) n := eqToHom (by rw [ha₁]) ≫ EC.iterI (q + 1) a₁ n
  haveI : IsIso g₀ := inferInstance
  haveI : IsIso g₁ := inferInstance
  have hcomm_iso : g₁ ≫ EC.i q n = g₀ := by
    dsimp only [g₀, g₁]
    have hgen : ∀ (k : ℕ) (hk : a₁ + 1 = k),
        (eqToHom (by rw [ha₁]) ≫ EC.iterI (q + 1) a₁ n) ≫ EC.i q n =
          eqToHom (by rw [show (0 : ℤ) = q + ↑k by omega]) ≫ EC.iterI q k n := by
      rintro _ rfl
      rw [← iterI_step_left EC n a₁ q]
      simp [Category.assoc]
    exact hgen a (by omega)
  have he₀_fac : (eqToHom (by rw [show (0 : ℤ) + ↑p = q + ↑r by omega]) ≫ iterDerivedEpi EC r q n) ≫
      (iterDerivedEmb EC r q n ≫ inv g₀) = EC.iterI 0 p n := by
    rw [Category.assoc, ← Category.assoc (iterDerivedEpi _ _ _ _), iterDerivedEpi_comp_emb, hfac₀]
    dsimp only [g₀]
    simp [Category.assoc]
  let e₀ : (iterDerived EC r).D q n ≅ Limits.image (EC.iterI 0 p n) :=
    isoImageOfEpiMono (eqToHom (by rw [show (0 : ℤ) + ↑p = q + ↑r by omega]) ≫ iterDerivedEpi EC r q n)
      (iterDerivedEmb EC r q n ≫ inv g₀) he₀_fac
  have he₁_fac : (eqToHom (by rw [show (0 : ℤ) + ↑(p + 1) = (q + 1) + ↑r by omega]) ≫
      iterDerivedEpi EC r (q + 1) n) ≫
      (iterDerivedEmb EC r (q + 1) n ≫ inv g₁) = EC.iterI 0 (p + 1) n := by
    rw [Category.assoc, ← Category.assoc (iterDerivedEpi _ _ _ _), iterDerivedEpi_comp_emb, hfac₁]
    dsimp only [g₁]
    simp [Category.assoc]
  let e₁ : (iterDerived EC r).D (q + 1) n ≅ Limits.image (EC.iterI 0 (p + 1) n) :=
    isoImageOfEpiMono (eqToHom (by rw [show (0 : ℤ) + ↑(p + 1) = (q + 1) + ↑r by omega]) ≫
      iterDerivedEpi EC r (q + 1) n)
      (iterDerivedEmb EC r (q + 1) n ≫ inv g₁) he₁_fac
  have hsq : e₁.hom ≫ EC.filtrationIncl p n = (iterDerived EC r).i q n ≫ e₀.hom := by
    rw [← cancel_mono (Limits.image.ι (EC.iterI 0 p n))]
    have hfil : EC.filtrationIncl p ↑n ≫ Limits.image.ι (EC.iterI 0 p ↑n) =
        Limits.image.ι (EC.iterI 0 (p + 1) ↑n) := Limits.image.lift_fac _
    have h1 : e₁.hom ≫ Limits.image.ι (EC.iterI 0 (p + 1) n) =
        iterDerivedEmb EC r (q + 1) n ≫ inv g₁ := isoImageOfEpiMono_hom_comp_ι _ _ _
    have h0 : e₀.hom ≫ Limits.image.ι (EC.iterI 0 p n) =
        iterDerivedEmb EC r q n ≫ inv g₀ := isoImageOfEpiMono_hom_comp_ι _ _ _
    rw [Category.assoc, hfil, h1, Category.assoc, h0, ← Category.assoc ((iterDerived EC r).i q n),
      iterDerived_i_comp_emb]
    rw [← cancel_mono g₀]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← hcomm_iso]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  have hcok_iso : Limits.cokernel (EC.filtrationIncl p n) ≅
      Limits.cokernel ((iterDerived EC r).i q n) :=
    cokernel.mapIso (EC.filtrationIncl p n) ((iterDerived EC r).i q n) e₁.symm e₀.symm (by
      dsimp only [Iso.symm_hom]
      rw [← cancel_epi e₁.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hsq, Category.assoc,
        Iso.hom_inv_id, Category.comp_id])
  obtain ⟨hc⟩ := hcok
  exact ⟨hcok_iso ≪≫ hc ≪≫ eqToIso (by rw [hqr])⟩

theorem part1_proof :
    ∀ (C : Type*) [Category* C] [Abelian C],
      (∀ (s : ℕ) (EC : ExactCouple C s),
        ∃ EC' : ExactCouple C (s + 1), EC.IsDerivedCouple EC') ∧
      (∀ (EC : ExactCouple C 0), EC.IsFirstQuadrantBounded →
        ∃ seq : ∀ r : ℕ, ExactCouple C r,
          seq 0 = EC ∧
          (∀ r : ℕ, (seq r).IsDerivedCouple (seq (r + 1))) ∧
          (∀ (n p r : ℕ), max p (n + 1 - p) ≤ r →
            Nonempty ((seq r).E p n ≅ (seq (r + 1)).E p n)) ∧
          (∀ n : ℕ,
            Nonempty (Limits.image (EC.iterI 0 0 n) ≅ EC.D 0 n) ∧
            IsZero (Limits.image (EC.iterI 0 (n + 1) n))) ∧
          (∀ (n p : ℕ), p ≤ n → ∀ r : ℕ, max p (n + 1 - p) ≤ r →
            Nonempty (Limits.cokernel (EC.filtrationIncl p n) ≅ (seq r).E p n))) := by
  intro C _ _
  refine ⟨fun s EC => ⟨derived EC, isDerivedCouple_derived EC⟩, fun EC hb => ?_⟩
  refine ⟨iterDerived EC, rfl, fun r => isDerivedCouple_derived (iterDerived EC r),
    fun n p r hr => iterDerived_stabilize EC hb n p r hr, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · exact ⟨(iterDerivedDIsoImage EC 0 0 n).symm⟩
    · have hz' : IsZero ((iterDerived EC (n + 1)).D 0 n) :=
        iterDerived_D_isZero EC hb (n + 1) 0 n (by omega)
      exact hz'.of_iso (iterDerivedDIsoImage EC (n + 1) 0 n).symm
  · intro n p hpn r hr
    obtain ⟨e1⟩ := strong_convergence_cokernel EC hb n p hpn
    by_cases hle : r ≤ n + 1
    · obtain ⟨e2⟩ := iterDerived_stabilize_ge EC hb n p r (n + 1) hr hle
      exact ⟨e1 ≪≫ e2.symm⟩
    · obtain ⟨e2⟩ := iterDerived_stabilize_ge EC hb n p (n + 1) r (by omega) (by omega)
      exact ⟨e1 ≪≫ e2⟩

end Part1

section Part2

theorem part2_proof :
    ∀ (T : Type*) [Category* T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
        [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
        (A : Type*) [Category* A] [Abelian A] (H : T ⥤ A) [H.IsHomological],
      (∀ (X C_obj : ℤ → T) (f : ∀ p : ℤ, X (p + 1) ⟶ X p)
          (g : ∀ p : ℤ, X p ⟶ C_obj p)
          (h : ∀ p : ℤ, C_obj p ⟶ (X (p + 1))⟦(1 : ℤ)⟧),
        (∀ p : ℤ, Triangle.mk (f p) (g p) (h p) ∈ distTriang T) →
        ∃ EC : ExactCouple A 0,
          (∀ p n : ℤ, Nonempty (EC.D p n ≅ H.obj ((X p)⟦n⟧))) ∧
          (∀ p n : ℤ, Nonempty (EC.E p n ≅ H.obj ((C_obj p)⟦n⟧)))) ∧
      (∀ (D₀ E₀ : T) (α : D₀ ⟶ D₀) (β : D₀ ⟶ E₀) (γ : E₀ ⟶ D₀⟦(1 : ℤ)⟧),
        Triangle.mk α β γ ∈ distTriang T →
        ∃ EC : ExactCouple A 0,
          (∀ p n : ℤ, Nonempty (EC.D p n ≅ H.obj (D₀⟦n⟧))) ∧
          (∀ p n : ℤ, Nonempty (EC.E p n ≅ H.obj (E₀⟦n⟧)))) := by
  intro T _ _ _ _ _ _ A _ _ H _
  letI : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  have hTower : ∀ (X C_obj : ℤ → T) (f : ∀ p : ℤ, X (p + 1) ⟶ X p)
      (g : ∀ p : ℤ, X p ⟶ C_obj p)
      (h : ∀ p : ℤ, C_obj p ⟶ (X (p + 1))⟦(1 : ℤ)⟧),
      (∀ p : ℤ, Triangle.mk (f p) (g p) (h p) ∈ distTriang T) →
      ∃ EC : ExactCouple A 0,
        (∀ p n : ℤ, Nonempty (EC.D p n ≅ H.obj ((X p)⟦n⟧))) ∧
        (∀ p n : ℤ, Nonempty (EC.E p n ≅ H.obj ((C_obj p)⟦n⟧))) := by
    intro X C_obj f g h hdist
    let Tr (p : ℤ) : Triangle T := Triangle.mk (f p) (g p) (h p)
    refine ⟨{
      D := fun p n => (H.shift n).obj (X p)
      E := fun p n => (H.shift n).obj (C_obj p)
      i := fun p n => (H.shift n).map (f p)
      j := fun p n => (H.shift n).map (g p) ≫ eqToHom (by simp)
      k := fun p n => H.homologySequenceδ (Tr p) n (n + 1) rfl
      comp_ij := fun p n => by
        have h0 := H.homologySequence_comp (Tr p) (hdist p) n
        change (H.shift n).map (f p) ≫ (H.shift n).map (g p) = 0 at h0
        rw [← Category.assoc, h0, zero_comp]
      comp_jk := fun p n => by
        have h0 := H.comp_homologySequenceδ (Tr p) (hdist p) n (n + 1) rfl
        have hgen : ∀ (q : ℤ) (hq : p = q),
            ((H.shift n).map (g p) ≫
              (eqToHom (by rw [hq]) : (H.shift n).obj (C_obj p) ⟶ (H.shift n).obj (C_obj q))) ≫
              H.homologySequenceδ (Tr q) n (n + 1) rfl = 0 := by
          rintro _ rfl
          rw [eqToHom_refl, Category.comp_id]
          exact h0
        exact hgen (p + ↑(0 : ℕ)) (by omega)
      comp_ki := fun p n => by
        exact H.homologySequenceδ_comp (Tr p) (hdist p) n (n + 1) rfl
      exact_ij := fun p n => by
        have hex := H.homologySequence_exact₂ (Tr p) (hdist p) n
        rw [ShortComplex.exact_iff_exact_up_to_refinements]
        intro W y hy
        have hy' : y ≫ (H.shift n).map (Tr p).mor₂ = 0 := by
          have hy1 : y ≫ (H.shift n).map (g p) ≫
              (eqToHom (by rw [Nat.cast_zero, add_zero]) :
                (H.shift n).obj (C_obj p) ⟶ (H.shift n).obj (C_obj (p + ↑(0 : ℕ)))) = 0 := hy
          rw [← Category.assoc] at hy1
          exact (cancel_mono (eqToHom (by rw [Nat.cast_zero, add_zero]) :
            (H.shift n).obj (C_obj p) ⟶ (H.shift n).obj (C_obj (p + ↑(0 : ℕ))))).mp
            (hy1.trans zero_comp.symm)
        exact (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex y hy'
      exact_jk := fun p n => by
        have hex := H.homologySequence_exact₃ (Tr p) (hdist p) n (n + 1) rfl
        have hgen : ∀ (q : ℤ) (hq : p = q),
            (ShortComplex.mk
              ((H.shift n).map (g p) ≫
                (eqToHom (by rw [hq]) : (H.shift n).obj (C_obj p) ⟶ (H.shift n).obj (C_obj q)))
              (H.homologySequenceδ (Tr q) n (n + 1) rfl)
              (by
                subst hq
                rw [eqToHom_refl, Category.comp_id]
                exact H.comp_homologySequenceδ (Tr p) (hdist p) n (n + 1) rfl)).Exact := by
          rintro _ rfl
          rw [ShortComplex.exact_iff_exact_up_to_refinements]
          intro W y hy
          have hy' : y ≫ H.homologySequenceδ (Tr p) n (n + 1) rfl = 0 := hy
          obtain ⟨W', π, hπ, x, hx⟩ :=
            (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex y hy'
          refine ⟨W', π, hπ, x, ?_⟩
          trans (x ≫ (H.shift n).map (g p))
          · exact hx
          · change x ≫ (H.shift n).map (g p) = x ≫ (H.shift n).map (g p) ≫ eqToHom _
            rw [eqToHom_refl, Category.comp_id]
        exact hgen (p + ↑(0 : ℕ)) (by omega)
      exact_ki := fun p n => by
        exact H.homologySequence_exact₁ (Tr p) (hdist p) n (n + 1) rfl
    }, fun p n => ⟨Iso.refl _⟩, fun p n => ⟨Iso.refl _⟩⟩
  refine ⟨hTower, fun D₀ E₀ α β γ hdist =>
    hTower (fun _ => D₀) (fun _ => E₀) (fun _ => α) (fun _ => β) (fun _ => γ) (fun _ => hdist)⟩

end Part2

end MO428263

namespace MO428263_Part3A

open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex
open scoped ZeroObject

section Horseshoe

variable {B : Type*} [Category* B] [Abelian B]

private lemma mono_biprod_lift_of_shortExact
    {Z' Z Z'' I' I'' : B}
    (f : Z' ⟶ Z) (g : Z ⟶ Z'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (α' : Z' ⟶ I') (α'' : Z'' ⟶ I'') [Mono α'] [Mono α'']
    (φ : Z ⟶ I') (hφ : f ≫ φ = α') :
    Mono (biprod.lift φ (g ≫ α'')) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro A x hx
  have hx1 : x ≫ φ = 0 := by
    have := congrArg (· ≫ biprod.fst) hx
    simpa [Category.assoc] using this
  have hx2 : x ≫ g ≫ α'' = 0 := by
    have := congrArg (· ≫ biprod.snd) hx
    simpa [Category.assoc] using this
  have hxg : x ≫ g = 0 := by
    rw [← cancel_mono α'', Category.assoc, hx2, zero_comp]
  obtain ⟨A', π, hπ, y, hy⟩ := (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex x hxg
  have hy' : y ≫ α' = 0 := by
    calc y ≫ α' = y ≫ f ≫ φ := by rw [hφ]
      _ = (y ≫ f) ≫ φ := (Category.assoc _ _ _).symm
      _ = (π ≫ x) ≫ φ := by rw [hy]
      _ = π ≫ x ≫ φ := Category.assoc _ _ _
      _ = 0 := by rw [hx1, comp_zero]
  have hy0 : y = 0 := (cancel_mono α').mp (by rw [hy', zero_comp])
  rw [← cancel_epi π, hy, hy0, zero_comp, comp_zero]

private lemma cokernel_shortExact_of_biprod_lift
    {Z' Z Z'' I' I'' : B}
    (f : Z' ⟶ Z) (g : Z ⟶ Z'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (α' : Z' ⟶ I') (α'' : Z'' ⟶ I'') [Mono α'] [Mono α'']
    (φ : Z ⟶ I') (hφ : f ≫ φ = α') :
    let α : Z ⟶ I' ⊞ I'' := biprod.lift φ (g ≫ α'')
    let f' : cokernel α' ⟶ cokernel α :=
      cokernel.desc α' (biprod.inl ≫ cokernel.π α) (by
        have hcomm : f ≫ α = α' ≫ biprod.inl := by
          apply biprod.hom_ext
          · simp [α, hφ]
          · simp [α, reassoc_of% w]
        rw [← Category.assoc, ← hcomm, Category.assoc, cokernel.condition, comp_zero])
    let g' : cokernel α ⟶ cokernel α'' :=
      cokernel.desc α (biprod.snd ≫ cokernel.π α'') (by
        simp [α, Category.assoc, cokernel.condition])
    Mono f' ∧ Epi g' ∧
      ∃ (w' : f' ≫ g' = 0), (ShortComplex.mk f' g' w').Exact := by
  intro α f' g'
  have hcomm_inl : f ≫ α = α' ≫ biprod.inl := by
    apply biprod.hom_ext
    · simp [α, hφ]
    · simp [α, reassoc_of% w]
  have hf'_comm : cokernel.π α' ≫ f' = biprod.inl ≫ cokernel.π α := cokernel.π_desc _ _ _
  have hg'_comm : cokernel.π α ≫ g' = biprod.snd ≫ cokernel.π α'' := cokernel.π_desc _ _ _
  have hw' : f' ≫ g' = 0 := by
    rw [← cancel_epi (cokernel.π α'), ← Category.assoc, hf'_comm, Category.assoc, hg'_comm,
      biprod.inl_snd_assoc, zero_comp, comp_zero]
  have hmono : Mono f' := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro A x hx
    obtain ⟨A₁, π₁, hπ₁, u, hu⟩ := surjective_up_to_refinements_of_epi (cokernel.π α') x
    have hu0 : (u ≫ biprod.inl) ≫ cokernel.π α = 0 := by
      rw [Category.assoc, ← hf'_comm, ← Category.assoc, ← hu, Category.assoc, hx, comp_zero]
    have hex_α : (ShortComplex.mk α (cokernel.π α) (cokernel.condition α)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel α)
    obtain ⟨A₂, π₂, hπ₂, z, hz⟩ :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex_α (u ≫ biprod.inl) hu0
    have hzg : z ≫ g = 0 := by
      rw [← cancel_mono α'', zero_comp, Category.assoc]
      have h1 := congrArg (· ≫ biprod.snd) hz
      simpa [α, Category.assoc] using h1.symm
    obtain ⟨A₃, π₃, hπ₃, z', hz'⟩ :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex z hzg
    have hu' : (π₃ ≫ π₂) ≫ u = z' ≫ α' := by
      rw [← cancel_mono (biprod.inl : I' ⟶ I' ⊞ I'')]
      calc ((π₃ ≫ π₂) ≫ u) ≫ biprod.inl
          = π₃ ≫ π₂ ≫ u ≫ biprod.inl := by simp [Category.assoc]
        _ = π₃ ≫ z ≫ α := by rw [hz]
        _ = (π₃ ≫ z) ≫ α := (Category.assoc _ _ _).symm
        _ = (z' ≫ f) ≫ α := by rw [hz']
        _ = z' ≫ f ≫ α := Category.assoc _ _ _
        _ = z' ≫ α' ≫ biprod.inl := by rw [hcomm_inl]
        _ = (z' ≫ α') ≫ biprod.inl := (Category.assoc _ _ _).symm
    rw [← cancel_epi (π₃ ≫ π₂ ≫ π₁), comp_zero]
    calc (π₃ ≫ π₂ ≫ π₁) ≫ x = (π₃ ≫ π₂) ≫ (π₁ ≫ x) := by simp [Category.assoc]
      _ = (π₃ ≫ π₂) ≫ (u ≫ cokernel.π α') := by rw [hu]
      _ = ((π₃ ≫ π₂) ≫ u) ≫ cokernel.π α' := (Category.assoc _ _ _).symm
      _ = (z' ≫ α') ≫ cokernel.π α' := by rw [hu']
      _ = z' ≫ α' ≫ cokernel.π α' := Category.assoc _ _ _
      _ = 0 := by rw [cokernel.condition, comp_zero]
  have hepi : Epi g' := by
    have hcomp : Epi (cokernel.π α ≫ g') := by
      rw [hg'_comm]
      exact epi_comp _ _
    exact epi_of_epi (cokernel.π α) g'
  have hex' : (ShortComplex.mk f' g' hw').Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A y hy
    obtain ⟨A₁, π₁, hπ₁, v, hv⟩ := surjective_up_to_refinements_of_epi (cokernel.π α) y
    have hv2 : (v ≫ biprod.snd) ≫ cokernel.π α'' = 0 := by
      rw [Category.assoc, ← hg'_comm, ← Category.assoc, ← hv, Category.assoc]
      have hy' : y ≫ g' = 0 := hy
      rw [hy', comp_zero]
    have hex_α'' : (ShortComplex.mk α'' (cokernel.π α'') (cokernel.condition α'')).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel α'')
    obtain ⟨A₂, π₂, hπ₂, z'', hz''⟩ :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex_α'' (v ≫ biprod.snd) hv2
    obtain ⟨A₃, π₃, hπ₃, z, hz⟩ := surjective_up_to_refinements_of_epi g z''
    let u : A₃ ⟶ I' := ((π₃ ≫ π₂) ≫ v - z ≫ α) ≫ biprod.fst
    have hdiff_snd : ((π₃ ≫ π₂) ≫ v - z ≫ α) ≫ biprod.snd = 0 := by
      rw [sub_comp, sub_eq_zero]
      have h1 : α ≫ biprod.snd = g ≫ α'' := biprod.lift_snd _ _
      have hz1 : z'' ≫ α'' = π₂ ≫ v ≫ biprod.snd := hz''.symm
      calc ((π₃ ≫ π₂) ≫ v) ≫ biprod.snd
          = π₃ ≫ (π₂ ≫ v ≫ biprod.snd) := by simp only [Category.assoc]
        _ = π₃ ≫ (z'' ≫ α'') := by rw [hz1]
        _ = (π₃ ≫ z'') ≫ α'' := (Category.assoc _ _ _).symm
        _ = (z ≫ g) ≫ α'' := by rw [hz]
        _ = z ≫ (g ≫ α'') := Category.assoc _ _ _
        _ = z ≫ (α ≫ biprod.snd) := by rw [h1]
        _ = (z ≫ α) ≫ biprod.snd := (Category.assoc _ _ _).symm
    have hdiff_eq : (π₃ ≫ π₂) ≫ v - z ≫ α = u ≫ biprod.inl := by
      apply biprod.hom_ext
      · simp [u]
      · rw [Category.assoc u, biprod.inl_snd, comp_zero]
        exact hdiff_snd
    refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, u ≫ cokernel.π α', ?_⟩
    change (π₃ ≫ π₂ ≫ π₁) ≫ y = (u ≫ cokernel.π α') ≫ f'
    calc (π₃ ≫ π₂ ≫ π₁) ≫ y
        = (π₃ ≫ π₂) ≫ (π₁ ≫ y) := by simp only [Category.assoc]
      _ = (π₃ ≫ π₂) ≫ (v ≫ cokernel.π α) := by rw [hv]
      _ = ((π₃ ≫ π₂) ≫ v - z ≫ α) ≫ cokernel.π α := by
          rw [sub_comp, Category.assoc z, cokernel.condition, comp_zero, sub_zero]
          simp only [Category.assoc]
      _ = (u ≫ biprod.inl) ≫ cokernel.π α := by rw [hdiff_eq]
      _ = u ≫ (biprod.inl ≫ cokernel.π α) := Category.assoc _ _ _
      _ = u ≫ (cokernel.π α' ≫ f') := by rw [hf'_comm]
      _ = (u ≫ cokernel.π α') ≫ f' := (Category.assoc _ _ _).symm
  exact ⟨hmono, hepi, hw', hex'⟩

/-- Syzygy data for an injective resolution `I : InjectiveResolution X` at degree `p`. -/
private structure SyzData {X : B} (I : InjectiveResolution X) (p : ℕ) where
  obj : B
  emb : obj ⟶ I.cocomplex.X p
  mono_emb : Mono emb
  comp_d : emb ≫ I.cocomplex.d p (p + 1) = 0
  exact_d : (ShortComplex.mk emb (I.cocomplex.d p (p + 1)) comp_d).Exact

private noncomputable def syzDataOf {X : B} (I : InjectiveResolution X) :
    ∀ p : ℕ, SyzData I p
  | 0 =>
    { obj := X
      emb := I.ι.f 0
      mono_emb := by
        have hlim := I.isLimitKernelFork
        exact Mono.mk (fun {W} a b h => Fork.IsLimit.hom_ext hlim h)
      comp_d := I.ι_f_zero_comp_complex_d
      exact_d := I.exact₀ }
  | p + 1 =>
    let prev := syzDataOf I p
    let emb' : cokernel prev.emb ⟶ I.cocomplex.X (p + 1) :=
      cokernel.desc prev.emb (I.cocomplex.d p (p + 1)) prev.comp_d
    have hmono' : Mono emb' := prev.exact_d.mono_cokernelDesc
    have hcomp' : emb' ≫ I.cocomplex.d (p + 1) (p + 2) = 0 := by
      rw [← cancel_epi (cokernel.π prev.emb), ← Category.assoc, cokernel.π_desc,
        I.cocomplex.d_comp_d, comp_zero]
    have hex' : (ShortComplex.mk emb' (I.cocomplex.d (p + 1) (p + 2)) hcomp').Exact := by
      have hex_succ := I.exact_succ p
      rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro A y hy
      obtain ⟨A₁, π₁, hπ₁, x, hx⟩ :=
        (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex_succ y hy
      refine ⟨A₁, π₁, hπ₁, x ≫ cokernel.π prev.emb, ?_⟩
      change π₁ ≫ y = (x ≫ cokernel.π prev.emb) ≫ emb'
      rw [Category.assoc, cokernel.π_desc]
      exact hx
    { obj := cokernel prev.emb
      emb := emb'
      mono_emb := hmono'
      comp_d := hcomp'
      exact_d := hex' }

private structure HorseshoeState {X' X'' : B} (I' : InjectiveResolution X')
    (I'' : InjectiveResolution X'') (p : ℕ) where
  Z : B
  f : (syzDataOf I' p).obj ⟶ Z
  g : Z ⟶ (syzDataOf I'' p).obj
  w : f ≫ g = 0
  mono_f : Mono f
  epi_g : Epi g
  exact_fg : (ShortComplex.mk f g w).Exact

private noncomputable def horseshoeEmb {X' X'' : B} (I' : InjectiveResolution X')
    (I'' : InjectiveResolution X'') {p : ℕ} (st : HorseshoeState I' I'' p) :
    st.Z ⟶ I'.cocomplex.X p ⊞ I''.cocomplex.X p :=
  have := st.mono_f
  have := I'.injective p
  biprod.lift (Injective.factorThru (syzDataOf I' p).emb st.f) (st.g ≫ (syzDataOf I'' p).emb)

private lemma horseshoeEmb_mono {X' X'' : B} (I' : InjectiveResolution X')
    (I'' : InjectiveResolution X'') {p : ℕ} (st : HorseshoeState I' I'' p) :
    Mono (horseshoeEmb I' I'' st) := by
  have := st.mono_f
  have := st.epi_g
  have := (syzDataOf I' p).mono_emb
  have := (syzDataOf I'' p).mono_emb
  have := I'.injective p
  exact mono_biprod_lift_of_shortExact st.f st.g st.w st.exact_fg
    (syzDataOf I' p).emb (syzDataOf I'' p).emb _ (Injective.comp_factorThru _ _)

private noncomputable def horseshoeStep {X' X'' : B} (I' : InjectiveResolution X')
    (I'' : InjectiveResolution X'') {p : ℕ} (st : HorseshoeState I' I'' p) :
    HorseshoeState I' I'' (p + 1) := by
  have := st.mono_f
  have := st.epi_g
  have := (syzDataOf I' p).mono_emb
  have := (syzDataOf I'' p).mono_emb
  have := I'.injective p
  have h := cokernel_shortExact_of_biprod_lift st.f st.g st.w st.exact_fg
    (syzDataOf I' p).emb (syzDataOf I'' p).emb
    (Injective.factorThru (syzDataOf I' p).emb st.f) (Injective.comp_factorThru _ _)
  exact
    { Z := cokernel (horseshoeEmb I' I'' st)
      f := cokernel.desc (syzDataOf I' p).emb (biprod.inl ≫ cokernel.π (horseshoeEmb I' I'' st)) (by
        have hcomm : st.f ≫ horseshoeEmb I' I'' st = (syzDataOf I' p).emb ≫ biprod.inl := by
          apply biprod.hom_ext
          · simp [horseshoeEmb]
          · simp [horseshoeEmb, reassoc_of% st.w]
        rw [← Category.assoc, ← hcomm, Category.assoc, cokernel.condition, comp_zero])
      g := cokernel.desc (horseshoeEmb I' I'' st) (biprod.snd ≫ cokernel.π (syzDataOf I'' p).emb) (by
        dsimp only [horseshoeEmb]
        erw [← Category.assoc, biprod.lift_snd, Category.assoc, cokernel.condition, comp_zero])
      w := h.2.2.choose
      mono_f := h.1
      epi_g := h.2.1
      exact_fg := h.2.2.choose_spec }

private noncomputable def horseshoeSeq {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') :
    ∀ p : ℕ, HorseshoeState I' I'' p
  | 0 =>
    { Z := X
      f := f
      g := g
      w := w
      mono_f := ‹Mono f›
      epi_g := ‹Epi g›
      exact_fg := hex }
  | p + 1 => horseshoeStep I' I'' (horseshoeSeq f g w hex I' I'' p)

private noncomputable def horseshoeD {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') (p : ℕ) :
    (I'.cocomplex.X p ⊞ I''.cocomplex.X p) ⟶ (I'.cocomplex.X (p + 1) ⊞ I''.cocomplex.X (p + 1)) :=
  cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' p)) ≫
    horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (p + 1))

private lemma horseshoeD_comp_d {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') (p : ℕ) :
    horseshoeD f g w hex I' I'' p ≫ horseshoeD f g w hex I' I'' (p + 1) = 0 := by
  dsimp only [horseshoeD]
  let a := horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (p + 1))
  have h0 : a ≫ cokernel.π a = 0 := cokernel.condition a
  calc (cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' p)) ≫ a) ≫
        (cokernel.π a ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (p + 2)))
      = cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' p)) ≫
        (a ≫ cokernel.π a) ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (p + 2)) := by
          erw [Category.assoc, Category.assoc]
    _ = 0 := by erw [h0, zero_comp, comp_zero]

private lemma horseshoeD_inl {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') (p : ℕ) :
    biprod.inl ≫ horseshoeD f g w hex I' I'' p = I'.cocomplex.d p (p + 1) ≫ biprod.inl := by
  dsimp only [horseshoeD]
  set st := horseshoeSeq f g w hex I' I'' p
  set st' := horseshoeSeq f g w hex I' I'' (p + 1)
  have h1 : biprod.inl ≫ cokernel.π (horseshoeEmb I' I'' st) =
      cokernel.π (syzDataOf I' p).emb ≫ st'.f := by
    dsimp only [st', horseshoeSeq, horseshoeStep]
    exact (cokernel.π_desc _ _ _).symm
  have h2 : st'.f ≫ horseshoeEmb I' I'' st' = (syzDataOf I' (p + 1)).emb ≫ biprod.inl := by
    have := st'.mono_f
    have := I'.injective (p + 1)
    apply biprod.hom_ext
    · simp [horseshoeEmb]
    · simp [horseshoeEmb, reassoc_of% st'.w]
  have h3 : cokernel.π (syzDataOf I' p).emb ≫ (syzDataOf I' (p + 1)).emb =
      I'.cocomplex.d p (p + 1) := by
    dsimp only [syzDataOf]
    exact cokernel.π_desc _ _ _
  calc biprod.inl ≫ cokernel.π (horseshoeEmb I' I'' st) ≫ horseshoeEmb I' I'' st'
      = (biprod.inl ≫ cokernel.π (horseshoeEmb I' I'' st)) ≫ horseshoeEmb I' I'' st' :=
          (Category.assoc _ _ _).symm
    _ = (cokernel.π (syzDataOf I' p).emb ≫ st'.f) ≫ horseshoeEmb I' I'' st' :=
          congrArg (· ≫ horseshoeEmb I' I'' st') h1
    _ = cokernel.π (syzDataOf I' p).emb ≫ (st'.f ≫ horseshoeEmb I' I'' st') :=
          Category.assoc _ _ _
    _ = cokernel.π (syzDataOf I' p).emb ≫ ((syzDataOf I' (p + 1)).emb ≫ biprod.inl) :=
          congrArg (cokernel.π (syzDataOf I' p).emb ≫ ·) h2
    _ = (cokernel.π (syzDataOf I' p).emb ≫ (syzDataOf I' (p + 1)).emb) ≫ biprod.inl :=
          (Category.assoc _ _ _).symm
    _ = I'.cocomplex.d p (p + 1) ≫ biprod.inl :=
          congrArg (· ≫ biprod.inl) h3

private lemma horseshoeD_snd {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') (p : ℕ) :
    horseshoeD f g w hex I' I'' p ≫ biprod.snd = biprod.snd ≫ I''.cocomplex.d p (p + 1) := by
  dsimp only [horseshoeD]
  set st := horseshoeSeq f g w hex I' I'' p
  set st' := horseshoeSeq f g w hex I' I'' (p + 1)
  have h1 : horseshoeEmb I' I'' st' ≫ biprod.snd = st'.g ≫ (syzDataOf I'' (p + 1)).emb :=
    biprod.lift_snd _ _
  have h2 : cokernel.π (horseshoeEmb I' I'' st) ≫ st'.g =
      biprod.snd ≫ cokernel.π (syzDataOf I'' p).emb := by
    dsimp only [st', horseshoeSeq, horseshoeStep]
    exact cokernel.π_desc _ _ _
  have h3 : cokernel.π (syzDataOf I'' p).emb ≫ (syzDataOf I'' (p + 1)).emb =
      I''.cocomplex.d p (p + 1) := by
    dsimp only [syzDataOf]
    exact cokernel.π_desc _ _ _
  calc (cokernel.π (horseshoeEmb I' I'' st) ≫ horseshoeEmb I' I'' st') ≫ biprod.snd
      = cokernel.π (horseshoeEmb I' I'' st) ≫ (horseshoeEmb I' I'' st' ≫ biprod.snd) :=
          Category.assoc _ _ _
    _ = cokernel.π (horseshoeEmb I' I'' st) ≫ (st'.g ≫ (syzDataOf I'' (p + 1)).emb) :=
          congrArg (cokernel.π (horseshoeEmb I' I'' st) ≫ ·) h1
    _ = (cokernel.π (horseshoeEmb I' I'' st) ≫ st'.g) ≫ (syzDataOf I'' (p + 1)).emb :=
          (Category.assoc _ _ _).symm
    _ = (biprod.snd ≫ cokernel.π (syzDataOf I'' p).emb) ≫ (syzDataOf I'' (p + 1)).emb :=
          congrArg (· ≫ (syzDataOf I'' (p + 1)).emb) h2
    _ = biprod.snd ≫ (cokernel.π (syzDataOf I'' p).emb ≫ (syzDataOf I'' (p + 1)).emb) :=
          Category.assoc _ _ _
    _ = biprod.snd ≫ I''.cocomplex.d p (p + 1) :=
          congrArg (biprod.snd ≫ ·) h3

/-- The cochain complex underlying the Horseshoe Lemma. -/
noncomputable abbrev horseshoeCocomplex {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') : CochainComplex B ℕ :=
  CochainComplex.of
    (fun p => I'.cocomplex.X p ⊞ I''.cocomplex.X p)
    (fun p => horseshoeD f g w hex I' I'' p)
    (fun p => horseshoeD_comp_d f g w hex I' I'' p)

private lemma horseshoe_α0_comp_d_raw {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') :
    horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0) ≫
      horseshoeD f g w hex I' I'' 0 = 0 := by
  dsimp only [horseshoeD]
  let a := horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0)
  have h0 : a ≫ cokernel.π a = 0 := cokernel.condition a
  calc a ≫ cokernel.π a ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 1)
      = (a ≫ cokernel.π a) ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 1) :=
          (Category.assoc _ _ _).symm
    _ = 0 := by erw [h0, zero_comp]

private lemma horseshoe_α0_comp_d {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') :
    horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0) ≫
      (horseshoeCocomplex f g w hex I' I'').d 0 1 = 0 :=
  (congrArg (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0) ≫ ·)
    (CochainComplex.of_d (fun p => I'.cocomplex.X p ⊞ I''.cocomplex.X p)
      (fun p => horseshoeD f g w hex I' I'' p) 0)).trans
    (horseshoe_α0_comp_d_raw f g w hex I' I'')

/-- The Horseshoe Lemma: given a short exact sequence `0 ⟶ X' ⟶ X ⟶ X'' ⟶ 0` and injective
resolutions `I'` of `X'` and `I''` of `X''`, constructs an injective resolution of `X` whose
`p`-th term is `I'.cocomplex.X p ⊞ I''.cocomplex.X p` with upper-triangular differentials. -/
noncomputable abbrev horseshoeResolution {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') :
    InjectiveResolution X where
  cocomplex := horseshoeCocomplex f g w hex I' I''
  injective n := by
    dsimp [horseshoeCocomplex]
    have := I'.injective n
    have := I''.injective n
    infer_instance
  ι := (CochainComplex.fromSingle₀Equiv (horseshoeCocomplex f g w hex I' I'') X).symm
    ⟨horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0),
      horseshoe_α0_comp_d f g w hex I' I''⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso
          (S₂ := ShortComplex.mk
            (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0))
            (horseshoeD f g w hex I' I'' 0)
            (horseshoe_α0_comp_d_raw f g w hex I' I'')) ?_).2 ⟨?_, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl X)
            (Iso.refl (I'.cocomplex.X 0 ⊞ I''.cocomplex.X 0))
            (Iso.refl (I'.cocomplex.X 1 ⊞ I''.cocomplex.X 1))
            (by
              dsimp [HomologicalComplex.shortComplexFunctor']
              erw [Category.id_comp, Category.comp_id]
              exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
                (C := horseshoeCocomplex f g w hex I' I'') _ _).symm)
            (by
              dsimp [HomologicalComplex.shortComplexFunctor', horseshoeCocomplex]
              erw [Category.id_comp, Category.comp_id]
              exact (CochainComplex.of_d (fun p => I'.cocomplex.X p ⊞ I''.cocomplex.X p)
                (fun p => horseshoeD f g w hex I' I'' p) 0).symm)
        · rw [ShortComplex.exact_iff_exact_up_to_refinements]
          intro A y hy
          let y₀ : A ⟶ I'.cocomplex.X 0 ⊞ I''.cocomplex.X 0 := y
          have hy' : y₀ ≫ cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0)) = 0 := by
            have := horseshoeEmb_mono I' I'' (horseshoeSeq f g w hex I' I'' 1)
            apply (cancel_mono (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 1))).mp
            erw [zero_comp]
            have h1 : (y₀ ≫ cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0))) ≫
                horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 1) =
                y₀ ≫ horseshoeD f g w hex I' I'' 0 := Category.assoc _ _ _
            exact h1.trans hy
          have hex_cok : (ShortComplex.mk
              (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0))
              (cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0)))
              (cokernel.condition _)).Exact :=
            ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
          exact (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex_cok y₀ hy'
        · dsimp; exact horseshoeEmb_mono I' I'' _
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', horseshoeCocomplex]
        rw [ShortComplex.exact_iff_exact_up_to_refinements]
        intro A y hy
        let y₀ : A ⟶ I'.cocomplex.X (n + 1) ⊞ I''.cocomplex.X (n + 1) := y
        have := horseshoeEmb_mono I' I'' (horseshoeSeq f g w hex I' I'' (n + 2))
        have hy0 : y₀ ≫ horseshoeD f g w hex I' I'' (n + 1) = 0 := by
          have hd := CochainComplex.of_d (fun p => I'.cocomplex.X p ⊞ I''.cocomplex.X p)
            (fun p => horseshoeD f g w hex I' I'' p) (n + 1)
          exact (congrArg (y₀ ≫ ·) hd.symm).trans hy
        have hy' : y₀ ≫ cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1))) = 0 := by
          apply (cancel_mono (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 2)))).mp
          erw [zero_comp]
          have h1 : (y₀ ≫ cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1)))) ≫
              horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 2)) =
              y₀ ≫ horseshoeD f g w hex I' I'' (n + 1) := Category.assoc _ _ _
          exact h1.trans hy0
        have hex_cok : (ShortComplex.mk
            (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1)))
            (cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1))))
            (cokernel.condition _)).Exact :=
          ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
        obtain ⟨A₁, π₁, hπ₁, z, hz⟩ :=
          (ShortComplex.exact_iff_exact_up_to_refinements _).mp hex_cok y₀ hy'
        obtain ⟨A₂, π₂, hπ₂, u, hu⟩ :=
          surjective_up_to_refinements_of_epi
            (cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' n))) z
        refine ⟨A₂, π₂ ≫ π₁, inferInstance, u, ?_⟩
        have hd := CochainComplex.of_d (fun p => I'.cocomplex.X p ⊞ I''.cocomplex.X p)
          (fun p => horseshoeD f g w hex I' I'' p) n
        have hz' : π₁ ≫ y₀ = z ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1)) := hz
        have hmain : (π₂ ≫ π₁) ≫ y₀ = u ≫ horseshoeD f g w hex I' I'' n := by
          dsimp only [horseshoeD]
          calc (π₂ ≫ π₁) ≫ y₀ = π₂ ≫ (π₁ ≫ y₀) := Category.assoc _ _ _
            _ = π₂ ≫ (z ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1))) := by rw [hz']
            _ = (π₂ ≫ z) ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1)) :=
                (Category.assoc _ _ _).symm
            _ = (u ≫ cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' n))) ≫
                horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1)) :=
                congrArg (· ≫ horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1))) hu
            _ = u ≫ cokernel.π (horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' n)) ≫
                horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' (n + 1)) := Category.assoc _ _ _
        exact hmain.trans (congrArg (u ≫ ·) hd.symm)
      · exact CochainComplex.exactAt_succ_single_obj X n⟩

lemma horseshoeResolution_ι_inl {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') :
    f ≫ (horseshoeResolution f g w hex I' I'').ι.f 0 = I'.ι.f 0 ≫ biprod.inl := by
  have h0 : (horseshoeResolution f g w hex I' I'').ι.f 0 =
      horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  rw [h0]
  dsimp only [horseshoeEmb, horseshoeSeq, syzDataOf]
  have := I'.injective 0
  apply biprod.hom_ext
  · erw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.inl_fst, Category.comp_id]
    exact Injective.comp_factorThru _ _
  · erw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.inl_snd, comp_zero,
      ← Category.assoc, w, zero_comp]

lemma horseshoeResolution_ι_snd {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') :
    (horseshoeResolution f g w hex I' I'').ι.f 0 ≫ biprod.snd = g ≫ I''.ι.f 0 := by
  have h0 : (horseshoeResolution f g w hex I' I'').ι.f 0 =
      horseshoeEmb I' I'' (horseshoeSeq f g w hex I' I'' 0) :=
    CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  rw [h0]
  dsimp only [horseshoeEmb, horseshoeSeq, syzDataOf]
  exact biprod.lift_snd _ _

lemma horseshoeResolution_d_inl {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') (p : ℕ) :
    biprod.inl ≫ (horseshoeResolution f g w hex I' I'').cocomplex.d p (p + 1) =
      I'.cocomplex.d p (p + 1) ≫ biprod.inl := by
  dsimp only [horseshoeResolution, horseshoeCocomplex]
  rw [CochainComplex.of_d]
  exact horseshoeD_inl f g w hex I' I'' p

lemma horseshoeResolution_d_snd {X' X X'' : B}
    (f : X' ⟶ X) (g : X ⟶ X'') (w : f ≫ g = 0)
    [Mono f] [Epi g] (hex : (ShortComplex.mk f g w).Exact)
    (I' : InjectiveResolution X') (I'' : InjectiveResolution X'') (p : ℕ) :
    (horseshoeResolution f g w hex I' I'').cocomplex.d p (p + 1) ≫ biprod.snd =
      biprod.snd ≫ I''.cocomplex.d p (p + 1) := by
  dsimp only [horseshoeResolution, horseshoeCocomplex]
  rw [CochainComplex.of_d]
  exact horseshoeD_snd f g w hex I' I'' p

/-- The trivial zero injective resolution of the zero object `0 : B`. -/
noncomputable def zeroInjectiveResolution (B : Type*) [Category* B] [Abelian B] :
    InjectiveResolution (0 : B) where
  cocomplex := CochainComplex.of (fun _ => (0 : B)) (fun _ => 0) (fun _ => by simp)
  injective _ := by dsimp; infer_instance
  ι := 0
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso
          (S₂ := ShortComplex.mk (0 : (0 : B) ⟶ 0) (0 : (0 : B) ⟶ 0) (by simp)) ?_).2 ⟨?_, ?_⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by exact (isZero_zero B).eq_of_src _ _) (by exact (isZero_zero B).eq_of_src _ _)
        · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero B)
        · dsimp; exact (Preadditive.mono_iff_cancel_zero _).mpr (fun _ _ _ => (isZero_zero B).eq_of_tgt _ _)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero B)
      · exact CochainComplex.exactAt_succ_single_obj (0 : B) n⟩

end Horseshoe

section CartanEilenberg

variable {B : Type*} [Category* B] [Abelian B] [EnoughInjectives B]

/-- Coboundary object `B^q(K)`: `0` for `q = 0`, and `image (K.d q' (q' + 1))` for `q = q' + 1`. -/
noncomputable abbrev ceB (K : CochainComplex B ℕ) : ℕ → B
  | 0 => 0
  | q + 1 => Limits.image (K.d q (q + 1))

/-- Coboundary projection `K.X q ⟶ ceB K (q + 1)`. -/
noncomputable def cePB (K : CochainComplex B ℕ) (q : ℕ) : K.X q ⟶ ceB K (q + 1) :=
  Limits.factorThruImage (K.d q (q + 1))

private instance cePB_epi (K : CochainComplex B ℕ) (q : ℕ) : Epi (cePB K q) := by
  dsimp [cePB]; infer_instance

/-- Inclusion `B^q(K) ⟶ Z^q(K) = K.cycles q`. -/
noncomputable def ceIB (K : CochainComplex B ℕ) : ∀ q : ℕ, ceB K q ⟶ K.cycles q
  | 0 => 0
  | q + 1 =>
    K.liftCycles (Limits.image.ι (K.d q (q + 1))) (q + 2) (by simp)
      (by
        rw [← cancel_epi (Limits.factorThruImage (K.d q (q + 1))), comp_zero, ← Category.assoc,
          Limits.image.fac, K.d_comp_d q (q + 1) (q + 2)])

private instance ceIB_mono (K : CochainComplex B ℕ) (q : ℕ) : Mono (ceIB K q) := by
  cases q with
  | zero =>
    dsimp [ceIB]
    exact (Preadditive.mono_iff_cancel_zero _).mpr (fun _ _ _ => (isZero_zero B).eq_of_tgt _ _)
  | succ q =>
    have hfac : ceIB K (q + 1) ≫ K.iCycles (q + 1) = Limits.image.ι (K.d q (q + 1)) := by
      dsimp [ceIB]
      exact K.liftCycles_i _ _ _ _
    exact mono_of_mono_fac hfac

omit [EnoughInjectives B] in
private lemma ceIB_comp_homologyπ (K : CochainComplex B ℕ) (q : ℕ) :
    ceIB K q ≫ K.homologyπ q = 0 := by
  cases q with
  | zero => simp [ceIB]
  | succ q =>
    rw [← cancel_epi (Limits.factorThruImage (K.d q (q + 1))), comp_zero]
    have h1 : Limits.factorThruImage (K.d q (q + 1)) ≫ ceIB K (q + 1) =
        K.toCycles q (q + 1) := by
      rw [← cancel_mono (K.iCycles (q + 1)), Category.assoc]
      dsimp only [ceIB]
      rw [K.liftCycles_i, Limits.image.fac, K.toCycles_i]
    rw [← Category.assoc, h1, K.toCycles_comp_homologyπ]

private lemma ceIB_exact_homologyπ (K : CochainComplex B ℕ) (q : ℕ) :
    (ShortComplex.mk (ceIB K q) (K.homologyπ q) (ceIB_comp_homologyπ K q)).Exact := by
  cases q with
  | zero =>
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A y hy
    let y₀ : A ⟶ (K.sc 0).cycles := y
    have hsc : (K.sc 0).toCycles = 0 := by
      rw [← cancel_mono (K.sc 0).iCycles, ShortComplex.toCycles_i, zero_comp]
      exact K.dTo_eq_zero (by simp)
    have hy' : y₀ ≫ (K.sc 0).homologyπ = 0 := hy
    rw [ShortComplex.comp_homologyπ_eq_zero_iff_up_to_refinements] at hy'
    obtain ⟨A', π, hπ, x, hx⟩ := hy'
    rw [hsc, comp_zero] at hx
    have hy0 : y₀ = 0 := (cancel_epi π).mp (by rw [comp_zero]; exact hx)
    exact ⟨A, 𝟙 A, inferInstance, 0, by simp [show y = 0 from hy0]⟩
  | succ q =>
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A y hy
    let y₀ : A ⟶ (K.sc (q + 1)).cycles := y
    have hy' : y₀ ≫ (K.sc (q + 1)).homologyπ = 0 := hy
    rw [ShortComplex.comp_homologyπ_eq_zero_iff_up_to_refinements] at hy'
    obtain ⟨A₁, π₁, hπ₁, x, hx⟩ := hy'
    have hx' : (π₁ ≫ y₀) ≫ K.iCycles (q + 1) = x ≫ K.dTo (q + 1) := by
      change (π₁ ≫ y₀) ≫ (K.sc (q + 1)).iCycles = x ≫ (K.sc (q + 1)).f
      rw [hx, Category.assoc, ShortComplex.toCycles_i]
    let e_prev : (K.sc (q + 1)).X₁ ⟶ K.X q :=
      (K.XIsoOfEq (by simp : (ComplexShape.up ℕ).prev (q + 1) = q)).hom
    have hd_to : K.dTo (q + 1) = e_prev ≫ K.d q (q + 1) := by
      dsimp only [e_prev, HomologicalComplex.dTo]
      have hcomm := (K.isoSc' q (q + 1) (q + 2) (by simp) (by simp)).hom.comm₁₂
      dsimp [HomologicalComplex.isoSc'] at hcomm
      exact (Category.comp_id _).symm.trans hcomm.symm
    refine ⟨A₁, π₁, hπ₁, x ≫ e_prev ≫ Limits.factorThruImage (K.d q (q + 1)), ?_⟩
    apply (cancel_mono (K.iCycles (q + 1))).mp
    erw [hx', hd_to]
    simp only [Category.assoc]
    dsimp only [ceIB]
    rw [K.liftCycles_i, Limits.image.fac]

omit [EnoughInjectives B] in
private lemma ce_iCycles_comp_pB (K : CochainComplex B ℕ) (q : ℕ) :
    K.iCycles q ≫ cePB K q = 0 := by
  dsimp only [cePB]
  rw [← cancel_mono (Limits.image.ι (K.d q (q + 1))), Category.assoc, Limits.image.fac,
    zero_comp, K.iCycles_d]

private lemma ce_iCycles_exact_pB (K : CochainComplex B ℕ) (q : ℕ) :
    (ShortComplex.mk (K.iCycles q) (cePB K q) (ce_iCycles_comp_pB K q)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A y hy
  have hy1 : y ≫ Limits.factorThruImage (K.d q (q + 1)) = 0 := hy
  have hyd : y ≫ K.d q (q + 1) = 0 := by
    calc y ≫ K.d q (q + 1) = y ≫ (Limits.factorThruImage (K.d q (q + 1)) ≫
            Limits.image.ι (K.d q (q + 1))) := by
          congr 1; exact (Limits.image.fac _).symm
      _ = (y ≫ Limits.factorThruImage (K.d q (q + 1))) ≫ Limits.image.ι (K.d q (q + 1)) :=
          (Category.assoc _ _ _).symm
      _ = 0 := by rw [hy1, zero_comp]
  exact ⟨A, 𝟙 A, inferInstance, K.liftCycles y (q + 1) (by simp) hyd,
    by simp [K.liftCycles_i]⟩

/-- Chosen injective resolution of `ceB K q` (zero resolution for `q = 0`). -/
noncomputable def ceIBRes (K : CochainComplex B ℕ) : ∀ q : ℕ, InjectiveResolution (ceB K q)
  | 0 => zeroInjectiveResolution B
  | q + 1 => InjectiveResolution.of (ceB K (q + 1))

/-- Chosen injective resolution of `K.homology q`. -/
noncomputable def ceIHRes (K : CochainComplex B ℕ) (q : ℕ) : InjectiveResolution (K.homology q) :=
  InjectiveResolution.of (K.homology q)

/-- Horseshoe injective resolution of `K.cycles q` built from `ceIBRes K q` and `ceIHRes K q`. -/
noncomputable abbrev ceIZRes (K : CochainComplex B ℕ) (q : ℕ) : InjectiveResolution (K.cycles q) :=
  horseshoeResolution (ceIB K q) (K.homologyπ q) (ceIB_comp_homologyπ K q)
    (ceIB_exact_homologyπ K q) (ceIBRes K q) (ceIHRes K q)

/-- Cartan-Eilenberg injective resolution of `K.X q`:
`(ceIKRes K q).cocomplex.X p = ((IB^p q ⊞ IH^p q) ⊞ IB^p (q + 1))`. -/
noncomputable abbrev ceIKRes (K : CochainComplex B ℕ) (q : ℕ) : InjectiveResolution (K.X q) :=
  horseshoeResolution (K.iCycles q) (cePB K q)
    (ce_iCycles_comp_pB K q) (ce_iCycles_exact_pB K q) (ceIZRes K q) (ceIBRes K (q + 1))

/-- Horizontal differential of the Cartan-Eilenberg double complex. -/
noncomputable def ceDH (K : CochainComplex B ℕ) (p q : ℕ) :
    (ceIKRes K q).cocomplex.X p ⟶ (ceIKRes K (q + 1)).cocomplex.X p :=
  (biprod.snd : ((ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p) ⊞
        (ceIBRes K (q + 1)).cocomplex.X p ⟶ (ceIBRes K (q + 1)).cocomplex.X p) ≫
    (biprod.inl : (ceIBRes K (q + 1)).cocomplex.X p ⟶
        (ceIBRes K (q + 1)).cocomplex.X p ⊞ (ceIHRes K (q + 1)).cocomplex.X p) ≫
    (biprod.inl : ((ceIBRes K (q + 1)).cocomplex.X p ⊞ (ceIHRes K (q + 1)).cocomplex.X p) ⟶
        ((ceIBRes K (q + 1)).cocomplex.X p ⊞ (ceIHRes K (q + 1)).cocomplex.X p) ⊞
          (ceIBRes K (q + 2)).cocomplex.X p)

lemma ceDH_comp_ceDH (K : CochainComplex B ℕ) (p q : ℕ) :
    ceDH K p q ≫ ceDH K p (q + 1) = 0 := by
  dsimp only [ceDH]
  simp only [Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero]

lemma ceDV_comp_ceDH (K : CochainComplex B ℕ) (p q : ℕ) :
    (ceIKRes K q).cocomplex.d p (p + 1) ≫ ceDH K (p + 1) q =
      ceDH K p q ≫ (ceIKRes K (q + 1)).cocomplex.d p (p + 1) := by
  have h0 : (ceIKRes K q).cocomplex.d p (p + 1) ≫ biprod.snd =
      biprod.snd ≫ (ceIBRes K (q + 1)).cocomplex.d p (p + 1) :=
    horseshoeResolution_d_snd _ _ _ _ _ _ p
  have h1 : biprod.inl ≫ (ceIZRes K (q + 1)).cocomplex.d p (p + 1) =
      (ceIBRes K (q + 1)).cocomplex.d p (p + 1) ≫ biprod.inl :=
    horseshoeResolution_d_inl _ _ _ _ _ _ p
  have h2 : biprod.inl ≫ (ceIKRes K (q + 1)).cocomplex.d p (p + 1) =
      (ceIZRes K (q + 1)).cocomplex.d p (p + 1) ≫ biprod.inl :=
    horseshoeResolution_d_inl _ _ _ _ _ _ p
  dsimp only [ceDH]
  rw [← Category.assoc, h0, Category.assoc, ← Category.assoc ((ceIBRes K (q + 1)).cocomplex.d p (p + 1)),
    ← h1, Category.assoc, Category.assoc, ← h2]
  simp only [Category.assoc]

lemma ce_ι_comp_ceDH (K : CochainComplex B ℕ) (q : ℕ) :
    K.d q (q + 1) ≫ (ceIKRes K (q + 1)).ι.f 0 = (ceIKRes K q).ι.f 0 ≫ ceDH K 0 q := by
  dsimp only [ceDH]
  have hd : K.d q (q + 1) = Limits.factorThruImage (K.d q (q + 1)) ≫
      ceIB K (q + 1) ≫ K.iCycles (q + 1) := by
    dsimp only [ceIB]
    rw [K.liftCycles_i, Limits.image.fac]
  have h1 : K.iCycles (q + 1) ≫ (ceIKRes K (q + 1)).ι.f 0 =
      (ceIZRes K (q + 1)).ι.f 0 ≫ biprod.inl := horseshoeResolution_ι_inl _ _ _ _ _ _
  have h2 : ceIB K (q + 1) ≫ (ceIZRes K (q + 1)).ι.f 0 =
      (ceIBRes K (q + 1)).ι.f 0 ≫ biprod.inl := horseshoeResolution_ι_inl _ _ _ _ _ _
  have h3 : (ceIKRes K q).ι.f 0 ≫ biprod.snd =
      Limits.factorThruImage (K.d q (q + 1)) ≫ (ceIBRes K (q + 1)).ι.f 0 :=
    horseshoeResolution_ι_snd _ _ _ _ _ _
  rw [hd]
  erw [Category.assoc, Category.assoc, h1, ← Category.assoc (ceIB K (q + 1)), h2,
    ← Category.assoc (Limits.factorThruImage _), ← Category.assoc (Limits.factorThruImage _), ← h3]
  erw [Category.assoc, Category.assoc]
  rfl

/-- Inclusion of `IH^p q` into `IK^p q = (IB^p q ⊞ IH^p q) ⊞ IB^p (q + 1)`. -/
noncomputable def ceInclIH (K : CochainComplex B ℕ) (p q : ℕ) :
    (ceIHRes K q).cocomplex.X p ⟶ (ceIKRes K q).cocomplex.X p :=
  (biprod.inr : (ceIHRes K q).cocomplex.X p ⟶
      (ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p) ≫
    (biprod.inl : ((ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p) ⟶
      ((ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p) ⊞
        (ceIBRes K (q + 1)).cocomplex.X p)

/-- Projection from `IK^p q = (IB^p q ⊞ IH^p q) ⊞ IB^p (q + 1)` onto `IH^p q`. -/
noncomputable def ceProjIH (K : CochainComplex B ℕ) (p q : ℕ) :
    (ceIKRes K q).cocomplex.X p ⟶ (ceIHRes K q).cocomplex.X p :=
  (biprod.fst : ((ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p) ⊞
        (ceIBRes K (q + 1)).cocomplex.X p ⟶
      ((ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p)) ≫
    (biprod.snd : (ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p ⟶
      (ceIHRes K q).cocomplex.X p)

lemma ceInclIH_comp_ceProjIH (K : CochainComplex B ℕ) (p q : ℕ) :
    ceInclIH K p q ≫ ceProjIH K p q = 𝟙 _ := by
  dsimp only [ceInclIH, ceProjIH]
  simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd]

lemma ceInclIH_comp_ceDH (K : CochainComplex B ℕ) (p q : ℕ) :
    ceInclIH K p q ≫ ceDH K p q = 0 := by
  dsimp only [ceInclIH, ceDH]
  simp only [Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero]

lemma ceDH_comp_ceProjIH (K : CochainComplex B ℕ) (p q : ℕ) :
    ceDH K p q ≫ ceProjIH K p (q + 1) = 0 := by
  dsimp only [ceDH, ceProjIH]
  simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inl_snd, comp_zero]

lemma ceInclIH_comp_dV_comp_ceProjIH (K : CochainComplex B ℕ) (p q : ℕ) :
    ceInclIH K p q ≫ (ceIKRes K q).cocomplex.d p (p + 1) ≫ ceProjIH K (p + 1) q =
      (ceIHRes K q).cocomplex.d p (p + 1) := by
  have h1 : biprod.inl ≫ (ceIKRes K q).cocomplex.d p (p + 1) =
      (ceIZRes K q).cocomplex.d p (p + 1) ≫ biprod.inl :=
    horseshoeResolution_d_inl _ _ _ _ _ _ p
  have h2 : (ceIZRes K q).cocomplex.d p (p + 1) ≫ biprod.snd =
      biprod.snd ≫ (ceIHRes K q).cocomplex.d p (p + 1) :=
    horseshoeResolution_d_snd _ _ _ _ _ _ p
  dsimp only [ceInclIH, ceProjIH]
  rw [Category.assoc, ← Category.assoc (biprod.inl : ((ceIBRes K q).cocomplex.X p ⊞ _) ⟶ _), h1,
    Category.assoc, ← Category.assoc (biprod.inl : ((ceIBRes K q).cocomplex.X (p + 1) ⊞ _) ⟶ _),
    biprod.inl_fst, Category.id_comp, h2, biprod.inr_snd_assoc]

/-- Retraction of the horizontal differential `ceDH K p q` onto `IB^p (q + 1)`. -/
noncomputable def ceDHRetract (K : CochainComplex B ℕ) (p q : ℕ) :
    (ceIKRes K (q + 1)).cocomplex.X p ⟶ (ceIBRes K (q + 1)).cocomplex.X p :=
  (biprod.fst : ((ceIBRes K (q + 1)).cocomplex.X p ⊞ (ceIHRes K (q + 1)).cocomplex.X p) ⊞
        (ceIBRes K (q + 2)).cocomplex.X p ⟶ _) ≫
    (biprod.fst : (ceIBRes K (q + 1)).cocomplex.X p ⊞ (ceIHRes K (q + 1)).cocomplex.X p ⟶ _)

/-- Section lifting `IB^p (q + 1)` inside `IK^p (q + 1)` back to `IK^p q`. -/
noncomputable def ceSectionB (K : CochainComplex B ℕ) (p q : ℕ) :
    (ceIKRes K (q + 1)).cocomplex.X p ⟶ (ceIKRes K q).cocomplex.X p :=
  ceDHRetract K p q ≫
    (biprod.inr : (ceIBRes K (q + 1)).cocomplex.X p ⟶
      ((ceIBRes K q).cocomplex.X p ⊞ (ceIHRes K q).cocomplex.X p) ⊞
        (ceIBRes K (q + 1)).cocomplex.X p)

lemma ce_id_decomp_zero (K : CochainComplex B ℕ) (p : ℕ) :
    𝟙 ((ceIKRes K 0).cocomplex.X p) =
      ceProjIH K p 0 ≫ ceInclIH K p 0 +
        ceDH K p 0 ≫ ceDHRetract K p 0 ≫
          (biprod.inr : (ceIBRes K 1).cocomplex.X p ⟶ (ceIKRes K 0).cocomplex.X p) := by
  dsimp only [ceProjIH, ceInclIH, ceDH, ceDHRetract]
  apply biprod.hom_ext
  · apply biprod.hom_ext
    · exact (isZero_zero B).eq_of_tgt _ _
    · simp only [Category.id_comp, Preadditive.add_comp, Category.assoc,
        biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inr_snd,
        zero_comp, comp_zero, add_zero, Category.comp_id]
  · simp only [Category.id_comp, Preadditive.add_comp, Category.assoc,
      biprod.inl_snd, biprod.inr_snd, biprod.inl_fst_assoc,
      comp_zero, zero_add, Category.comp_id]

lemma ce_id_decomp_succ (K : CochainComplex B ℕ) (p q : ℕ) :
    𝟙 ((ceIKRes K (q + 1)).cocomplex.X p) =
      ceSectionB K p q ≫ ceDH K p q +
        ceProjIH K p (q + 1) ≫ ceInclIH K p (q + 1) +
        ceDH K p (q + 1) ≫ ceDHRetract K p (q + 1) ≫
          (biprod.inr : (ceIBRes K (q + 2)).cocomplex.X p ⟶ (ceIKRes K (q + 1)).cocomplex.X p) := by
  dsimp only [ceSectionB, ceProjIH, ceInclIH, ceDH, ceDHRetract]
  apply biprod.hom_ext
  · apply biprod.hom_ext
    · simp only [Category.id_comp, Preadditive.add_comp, Category.assoc,
        biprod.inl_fst_assoc, biprod.inr_snd_assoc,
        biprod.inl_fst, biprod.inr_fst, comp_zero, add_zero, Category.comp_id]
    · simp only [Category.id_comp, Preadditive.add_comp, Category.assoc,
        biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        biprod.inl_snd, biprod.inr_snd, zero_comp, comp_zero, zero_add, add_zero, Category.comp_id]
  · simp only [Category.id_comp, Preadditive.add_comp, Category.assoc,
      biprod.inl_snd, biprod.inr_snd, biprod.inl_fst_assoc,
      comp_zero, zero_add, Category.comp_id]

/-- For any additive functor `G : B ⥤ C` and any `p, q : ℕ`, the horizontal cohomology of
`G(ceIKRes K •)` in degree `(p, q)` is canonically isomorphic to `G.obj ((ceIHRes K q).cocomplex.X p)`. -/
noncomputable def ceRowHomologyIso {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex B ℕ) (G : B ⥤ C) [G.Additive] (p q : ℕ)
    (S : ShortComplex C)
    (e₂ : S.X₂ ≅ G.obj ((ceIKRes K q).cocomplex.X p))
    (e₃ : S.X₃ ≅ G.obj ((ceIKRes K (q + 1)).cocomplex.X p))
    (hg : S.g ≫ e₃.hom = e₂.hom ≫ G.map (ceDH K p q))
    (hf0 : q = 0 → S.f = 0)
    (hfS : ∀ q', (hq : q = q' + 1) → ∃ (e₁ : S.X₁ ≅ G.obj ((ceIKRes K q').cocomplex.X p)),
      S.f ≫ e₂.hom = e₁.hom ≫ G.map (ceDH K p q') ≫ eqToHom (by rw [hq])) :
    G.obj ((ceIHRes K q).cocomplex.X p) ≅ S.homology := by
  have hcomp_g : (G.map (ceInclIH K p q) ≫ e₂.inv) ≫ S.g = 0 := by
    rw [← cancel_mono e₃.hom, zero_comp, Category.assoc, Category.assoc, hg,
      Iso.inv_hom_id_assoc, ← G.map_comp, ceInclIH_comp_ceDH, G.map_zero]
  let fwd : G.obj ((ceIHRes K q).cocomplex.X p) ⟶ S.homology :=
    S.liftCycles (G.map (ceInclIH K p q) ≫ e₂.inv) hcomp_g ≫ S.homologyπ
  have hf_proj : S.f ≫ e₂.hom ≫ G.map (ceProjIH K p q) = 0 := by
    cases q with
    | zero => rw [hf0 rfl, zero_comp]
    | succ q' =>
      obtain ⟨e₁, he₁⟩ := hfS q' rfl
      simp only [eqToHom_refl, Category.comp_id] at he₁
      rw [← Category.assoc, he₁, Category.assoc, ← G.map_comp, ceDH_comp_ceProjIH,
        G.map_zero, comp_zero]
  let bwd : S.homology ⟶ G.obj ((ceIHRes K q).cocomplex.X p) :=
    S.descHomology (S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p q)) (by
      rw [← Category.assoc, ShortComplex.toCycles_i, hf_proj])
  refine { hom := fwd, inv := bwd, hom_inv_id := ?_, inv_hom_id := ?_ }
  · dsimp only [fwd, bwd]
    rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc,
      ShortComplex.liftCycles_i, Category.assoc, Iso.inv_hom_id_assoc,
      ← G.map_comp, ceInclIH_comp_ceProjIH, G.map_id]
  · dsimp only [fwd, bwd]
    rw [← cancel_epi S.homologyπ, Category.comp_id, ← Category.assoc,
      ShortComplex.π_descHomology]
    have hi_dH : S.iCycles ≫ e₂.hom ≫ G.map (ceDH K p q) = 0 := by
      rw [← hg, ← Category.assoc, ShortComplex.iCycles_g, zero_comp]
    cases q with
    | zero =>
      have hid := congrArg G.map (ce_id_decomp_zero K p)
      rw [G.map_id, G.map_add, G.map_comp, G.map_comp, G.map_comp] at hid
      have hcyc : S.iCycles = S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p 0) ≫
          G.map (ceInclIH K p 0) ≫ e₂.inv := by
        calc S.iCycles = S.iCycles ≫ e₂.hom ≫ 𝟙 _ ≫ e₂.inv := by simp
          _ = S.iCycles ≫ e₂.hom ≫
                (G.map (ceProjIH K p 0) ≫ G.map (ceInclIH K p 0) +
                  G.map (ceDH K p 0) ≫ G.map (ceDHRetract K p 0) ≫ G.map biprod.inr) ≫
                e₂.inv := by rw [hid]
          _ = S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p 0) ≫
                G.map (ceInclIH K p 0) ≫ e₂.inv := by
              simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
              have h0 : S.iCycles ≫ e₂.hom ≫ G.map (ceDH K p 0) ≫
                  G.map (ceDHRetract K p 0) ≫ G.map biprod.inr ≫ e₂.inv = 0 := by
                rw [← Category.assoc e₂.hom, ← Category.assoc S.iCycles, hi_dH, zero_comp]
              rw [h0, add_zero]
      have hlift : (S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p 0)) ≫
          S.liftCycles (G.map (ceInclIH K p 0) ≫ e₂.inv) hcomp_g = 𝟙 S.cycles := by
        rw [← cancel_mono S.iCycles, Category.id_comp, Category.assoc, ShortComplex.liftCycles_i]
        simpa [Category.assoc] using hcyc.symm
      rw [← Category.assoc, hlift, Category.id_comp]
    | succ q' =>
      obtain ⟨e₁, he₁⟩ := hfS q' rfl
      simp only [eqToHom_refl, Category.comp_id] at he₁
      have hid := congrArg G.map (ce_id_decomp_succ K p q')
      rw [G.map_id, G.map_add, G.map_add, G.map_comp, G.map_comp, G.map_comp, G.map_comp] at hid
      have hsec : e₁.inv ≫ S.f = G.map (ceDH K p q') ≫ e₂.inv := by
        have := congrArg (fun u => e₁.inv ≫ u ≫ e₂.inv) he₁
        simpa [Category.assoc] using this
      have hcyc : S.iCycles - (S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p (q' + 1))) ≫
            S.liftCycles (G.map (ceInclIH K p (q' + 1)) ≫ e₂.inv) hcomp_g ≫ S.iCycles =
          (S.iCycles ≫ e₂.hom ≫ G.map (ceSectionB K p q') ≫ e₁.inv) ≫ S.f := by
        rw [ShortComplex.liftCycles_i]
        have h1 : S.iCycles =
            S.iCycles ≫ e₂.hom ≫ G.map (ceSectionB K p q') ≫ G.map (ceDH K p q') ≫ e₂.inv +
            S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p (q' + 1)) ≫
              G.map (ceInclIH K p (q' + 1)) ≫ e₂.inv := by
          calc S.iCycles = S.iCycles ≫ e₂.hom ≫ 𝟙 _ ≫ e₂.inv := by simp
            _ = S.iCycles ≫ e₂.hom ≫
                  ((G.map (ceSectionB K p q') ≫ G.map (ceDH K p q') +
                    G.map (ceProjIH K p (q' + 1)) ≫ G.map (ceInclIH K p (q' + 1))) +
                    G.map (ceDH K p (q' + 1)) ≫ G.map (ceDHRetract K p (q' + 1)) ≫
                      G.map biprod.inr) ≫ e₂.inv := by rw [hid]
            _ = _ := by
                simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
                have h0 : S.iCycles ≫ e₂.hom ≫ G.map (ceDH K p (q' + 1)) ≫
                    G.map (ceDHRetract K p (q' + 1)) ≫ G.map biprod.inr ≫ e₂.inv = 0 := by
                  rw [← Category.assoc e₂.hom, ← Category.assoc S.iCycles, hi_dH, zero_comp]
                rw [h0, add_zero]
        rw [sub_eq_iff_eq_add]
        simpa [Category.assoc, hsec] using h1
      have hdiff : 𝟙 S.cycles - (S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p (q' + 1))) ≫
            S.liftCycles (G.map (ceInclIH K p (q' + 1)) ≫ e₂.inv) hcomp_g =
          (S.iCycles ≫ e₂.hom ≫ G.map (ceSectionB K p q') ≫ e₁.inv) ≫ S.toCycles := by
        rw [← cancel_mono S.iCycles, sub_comp, Category.id_comp,
          Category.assoc (S.iCycles ≫ _), Category.assoc _ S.toCycles, ShortComplex.toCycles_i]
        exact hcyc
      have hπ : (𝟙 S.cycles - (S.iCycles ≫ e₂.hom ≫ G.map (ceProjIH K p (q' + 1))) ≫
            S.liftCycles (G.map (ceInclIH K p (q' + 1)) ≫ e₂.inv) hcomp_g) ≫
            S.homologyπ = 0 := by
        rw [hdiff, Category.assoc, ShortComplex.toCycles_comp_homologyπ, comp_zero]
      rw [sub_comp, Category.id_comp, sub_eq_zero] at hπ
      simpa [Category.assoc] using hπ.symm

end CartanEilenberg

end MO428263_Part3A

namespace MO428263_Part3B

open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex
open scoped ZeroObject

/-- A first-quadrant bicomplex in an abelian category `C`, with commuting differentials `d₁` and `d₂`. -/
structure FirstQuadBicomplex (C : Type*) [Category* C] [Abelian C] where
  obj : ℕ → ℕ → C
  d₁ : ∀ p q, obj p q ⟶ obj (p + 1) q
  d₂ : ∀ p q, obj p q ⟶ obj p (q + 1)
  d₁_comp_d₁ : ∀ p q, d₁ p q ≫ d₁ (p + 1) q = 0
  d₂_comp_d₂ : ∀ p q, d₂ p q ≫ d₂ p (q + 1) = 0
  comm : ∀ p q, d₁ p q ≫ d₂ (p + 1) q = d₂ p q ≫ d₁ p (q + 1)

namespace FirstQuadBicomplex

variable {C : Type*} [Category* C] [Abelian C]

local instance : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts

private lemma eqToHom_d₁ (M : FirstQuadBicomplex C) {p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    eqToHom (by rw [hp, hq]) ≫ M.d₁ p₂ q₂ =
      M.d₁ p₁ q₁ ≫ eqToHom (by rw [hp, hq]) := by
  subst hp hq; simp

private lemma eqToHom_d₂ (M : FirstQuadBicomplex C) {p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    eqToHom (by rw [hp, hq]) ≫ M.d₂ p₂ q₂ =
      M.d₂ p₁ q₁ ≫ eqToHom (by rw [hp, hq]) := by
  subst hp hq; simp

private lemma eqToHom_biproduct_ι_eq {α : Type*} (f : α → C) [HasBiproduct f]
    {X : C} {a b : α} (h : a = b) (ha : X = f a) (hb : X = f b) :
    eqToHom ha ≫ biproduct.ι f a = eqToHom hb ≫ biproduct.ι f b := by
  subst h; rfl

/-- The transpose of a first-quadrant bicomplex, swapping the two indices and differentials. -/
abbrev transpose (M : FirstQuadBicomplex C) : FirstQuadBicomplex C where
  obj p q := M.obj q p
  d₁ p q := M.d₂ q p
  d₂ p q := M.d₁ q p
  d₁_comp_d₁ p q := M.d₂_comp_d₂ q p
  d₂_comp_d₂ p q := M.d₁_comp_d₁ q p
  comm p q := (M.comm q p).symm

/-- The finite set of `p : ℕ` with `k ≤ p ≤ n`. -/
def filtIdx (k n : ℤ) : Finset ℕ :=
  if n < 0 then ∅
  else (Finset.range (n.toNat + 1)).filter (fun p => k ≤ (p : ℤ))

lemma mem_filtIdx {k n : ℤ} {p : ℕ} : p ∈ filtIdx k n ↔ k ≤ (p : ℤ) ∧ (p : ℤ) ≤ n := by
  unfold filtIdx
  split_ifs with h
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro _; omega
  · simp only [Finset.mem_filter, Finset.mem_range]
    omega

/-- The degree-`n` object of the `k`-th filtered total complex `F^k Tot(M)`. -/
noncomputable abbrev filtObj (M : FirstQuadBicomplex C) (k n : ℤ) : C :=
  biproduct (fun i : filtIdx k n => M.obj i.1 (n - i.1).toNat)

/-- Helper for total differential on summand `i : filtIdx k n`. -/
noncomputable def filtDSummand (M : FirstQuadBicomplex C) (k n : ℤ) (i : filtIdx k n) :
    M.obj i.1 (n - i.1).toNat ⟶ M.filtObj k (n + 1) :=
  let hi := mem_filtIdx.mp i.2
  let i₁ : filtIdx k (n + 1) := ⟨i.1 + 1, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
  let i₂ : filtIdx k (n + 1) := ⟨i.1, mem_filtIdx.mpr ⟨hi.1, by omega⟩⟩
  M.d₁ i.1 (n - i.1).toNat ≫
      eqToHom (by dsimp only [i₁]; congr 1; omega) ≫
      biproduct.ι (fun j : filtIdx k (n + 1) => M.obj j.1 (n + 1 - j.1).toNat) i₁ +
    ((-1 : ℤ) ^ i.1 • M.d₂ i.1 (n - i.1).toNat) ≫
      eqToHom (by dsimp only [i₂]; congr 1; omega) ≫
      biproduct.ι (fun j : filtIdx k (n + 1) => M.obj j.1 (n + 1 - j.1).toNat) i₂

/-- The differential of `F^k Tot(M)`. -/
noncomputable def filtD (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.filtObj k n ⟶ M.filtObj k (n + 1) :=
  biproduct.desc (M.filtDSummand k n)

private lemma filtD_comp_filtD (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.filtD k n ≫ M.filtD k (n + 1) = 0 := by
  apply biproduct.hom_ext'
  intro i
  rw [comp_zero]
  dsimp only [filtD]
  rw [biproduct.ι_desc_assoc]
  dsimp only [filtDSummand]
  have hi := mem_filtIdx.mp i.2
  set p := i.1
  set q := (n - p).toNat
  have hq1 : (n + 1 - (p + 1 : ℕ)).toNat = q := by omega
  have hq2 : (n + 1 - p).toNat = q + 1 := by omega
  have hq11 : (n + 1 + 1 - (p + 1 + 1 : ℕ)).toNat = q := by omega
  have hq12 : (n + 1 + 1 - (p + 1 : ℕ)).toNat = q + 1 := by omega
  have hq22 : (n + 1 + 1 - p).toNat = q + 1 + 1 := by omega
  let j₁ : filtIdx k (n + 1) := ⟨p + 1, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
  let j₂ : filtIdx k (n + 1) := ⟨p, mem_filtIdx.mpr ⟨hi.1, by omega⟩⟩
  let l₀ : filtIdx k (n + 1 + 1) := ⟨p + 2, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
  let l₁ : filtIdx k (n + 1 + 1) := ⟨p + 1, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
  let l₂ : filtIdx k (n + 1 + 1) := ⟨p, mem_filtIdx.mpr ⟨hi.1, by omega⟩⟩
  have heq₁ : eqToHom (congrArg (M.obj (p + 1)) hq1.symm) ≫
      M.d₁ (p + 1) (n + 1 - (p + 1 : ℕ)).toNat =
      M.d₁ (p + 1) q ≫ eqToHom (congrArg (M.obj (p + 2)) hq1.symm) :=
    M.eqToHom_d₁ rfl hq1.symm
  have heq₂ : eqToHom (congrArg (M.obj (p + 1)) hq1.symm) ≫
      M.d₂ (p + 1) (n + 1 - (p + 1 : ℕ)).toNat =
      M.d₂ (p + 1) q ≫ eqToHom (congrArg (M.obj (p + 1)) (congrArg (· + 1) hq1.symm)) :=
    M.eqToHom_d₂ rfl hq1.symm
  have heq₃ : eqToHom (congrArg (M.obj p) hq2.symm) ≫
      M.d₁ p (n + 1 - p).toNat =
      M.d₁ p (q + 1) ≫ eqToHom (congrArg (M.obj (p + 1)) hq2.symm) :=
    M.eqToHom_d₁ rfl hq2.symm
  have heq₄ : eqToHom (congrArg (M.obj p) hq2.symm) ≫
      M.d₂ p (n + 1 - p).toNat =
      M.d₂ p (q + 1) ≫ eqToHom (congrArg (M.obj p) (congrArg (· + 1) hq2.symm)) :=
    M.eqToHom_d₂ rfl hq2.symm
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    biproduct.ι_desc, biproduct.ι_desc]
  dsimp only [filtDSummand]
  rw [Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add]
  -- Term 1: d₁ ≫ d₁ = 0
  have ht1 : M.d₁ p q ≫ eqToHom (congrArg (M.obj (p + 1)) hq1.symm) ≫
      M.d₁ (p + 1) (n + 1 - (p + 1 : ℕ)).toNat ≫
      eqToHom (by dsimp only [l₀]; congr 1; omega) ≫
      biproduct.ι (fun j : filtIdx k (n + 1 + 1) => M.obj j.1 (n + 1 + 1 - j.1).toNat) l₀ = 0 := by
    rw [← Category.assoc (eqToHom _), heq₁, Category.assoc, ← Category.assoc (M.d₁ p q),
      M.d₁_comp_d₁, zero_comp]
  -- Term 4: d₂ ≫ d₂ = 0
  have ht4 : ((-1 : ℤ) ^ p • M.d₂ p q) ≫ eqToHom (congrArg (M.obj p) hq2.symm) ≫
      ((-1 : ℤ) ^ p • M.d₂ p (n + 1 - p).toNat) ≫
      eqToHom (by dsimp only [l₂]; congr 1; omega) ≫
      biproduct.ι (fun j : filtIdx k (n + 1 + 1) => M.obj j.1 (n + 1 + 1 - j.1).toNat) l₂ = 0 := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    rw [← Category.assoc (eqToHom _), heq₄, Category.assoc, ← Category.assoc (M.d₂ p q),
      M.d₂_comp_d₂, zero_comp, smul_zero, smul_zero]
  -- Term 2 + Term 3 cancel via M.comm
  have ht2 : M.d₁ p q ≫ eqToHom (congrArg (M.obj (p + 1)) hq1.symm) ≫
      ((-1 : ℤ) ^ (p + 1) • M.d₂ (p + 1) (n + 1 - (p + 1 : ℕ)).toNat) ≫
      eqToHom (by dsimp only [l₁]; congr 1; omega) ≫
      biproduct.ι (fun j : filtIdx k (n + 1 + 1) => M.obj j.1 (n + 1 + 1 - j.1).toNat) l₁ =
      (-1 : ℤ) ^ (p + 1) • (M.d₁ p q ≫ M.d₂ (p + 1) q) ≫
      eqToHom (congrArg (M.obj (p + 1)) hq12.symm) ≫
      biproduct.ι (fun j : filtIdx k (n + 1 + 1) => M.obj j.1 (n + 1 + 1 - j.1).toNat) l₁ := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    congr 1
    rw [← Category.assoc (eqToHom _), heq₂, Category.assoc, Category.assoc,
      eqToHom_trans_assoc]
  have ht3 : ((-1 : ℤ) ^ p • M.d₂ p q) ≫ eqToHom (congrArg (M.obj p) hq2.symm) ≫
      M.d₁ p (n + 1 - p).toNat ≫
      eqToHom (by dsimp only [l₁]; congr 1; omega) ≫
      biproduct.ι (fun j : filtIdx k (n + 1 + 1) => M.obj j.1 (n + 1 + 1 - j.1).toNat) l₁ =
      (-1 : ℤ) ^ p • (M.d₂ p q ≫ M.d₁ p (q + 1)) ≫
      eqToHom (congrArg (M.obj (p + 1)) hq12.symm) ≫
      biproduct.ι (fun j : filtIdx k (n + 1 + 1) => M.obj j.1 (n + 1 + 1 - j.1).toNat) l₁ := by
    simp only [Preadditive.zsmul_comp]
    congr 1
    rw [← Category.assoc (eqToHom _), heq₃, Category.assoc, Category.assoc,
      eqToHom_trans_assoc]
  rw [ht1, zero_add, ht4, add_zero, ht2, ht3, M.comm p q, pow_succ, mul_neg_one, neg_zsmul,
    neg_add_cancel]

/-- The `k`-th filtered total cochain complex `F^k Tot(M)`. -/
noncomputable abbrev filtTot (M : FirstQuadBicomplex C) (k : ℤ) : CochainComplex C ℤ where
  X n := M.filtObj k n
  d n m := if h : n + 1 = m then M.filtD k n ≫ eqToHom (by subst h; rfl) else 0
  shape n m h := by
    have hne : n + 1 ≠ m := fun heq => h heq
    simp [hne]
  d_comp_d' i j l hij hjl := by
    have hij' : i + 1 = j := hij
    have hjl' : j + 1 = l := hjl
    subst hij' hjl'
    simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
    exact M.filtD_comp_filtD k i

lemma filtTot_d (M : FirstQuadBicomplex C) (k n : ℤ) :
    (M.filtTot k).d n (n + 1) = M.filtD k n := by
  dsimp [filtTot]
  simp

/-- The degree-`n` object of the `k`-th row complex `gr^k Tot(M)`. -/
noncomputable abbrev rowObj (M : FirstQuadBicomplex C) (k n : ℤ) : C :=
  if 0 ≤ k ∧ k ≤ n then M.obj k.toNat (n - k).toNat else 0

/-- The differential of the `k`-th row complex `gr^k Tot(M)` (with sign `(-1)^k`). -/
noncomputable def rowD (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.rowObj k n ⟶ M.rowObj k (n + 1) :=
  if h : 0 ≤ k ∧ k ≤ n then
    eqToHom (by unfold rowObj; simp [h]) ≫
      ((-1 : ℤ) ^ k.toNat • M.d₂ k.toNat (n - k).toNat) ≫
      eqToHom (by
        have h' : 0 ≤ k ∧ k ≤ n + 1 := ⟨h.1, by omega⟩
        unfold rowObj; simp only [h', ↓reduceIte]; congr 1; omega)
  else 0

private lemma rowD_comp_rowD (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.rowD k n ≫ M.rowD k (n + 1) = 0 := by
  unfold rowD
  split_ifs with h1 h2
  · simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
    have hq : (n - k).toNat + 1 = (n + 1 - k).toNat := by omega
    rw [eqToHom_trans_assoc, reassoc_of% (M.eqToHom_d₂ (p₁ := k.toNat) rfl hq),
      ← Category.assoc (M.d₂ k.toNat (n - k).toNat), M.d₂_comp_d₂, zero_comp,
      comp_zero, smul_zero, smul_zero]
  · simp
  · simp
  · simp

/-- The `k`-th associated graded (row) cochain complex `gr^k Tot(M)`. -/
noncomputable abbrev rowComplex (M : FirstQuadBicomplex C) (k : ℤ) : CochainComplex C ℤ where
  X n := M.rowObj k n
  d n m := if h : n + 1 = m then M.rowD k n ≫ eqToHom (by subst h; rfl) else 0
  shape n m h := by
    have hne : n + 1 ≠ m := fun heq => h heq
    simp [hne]
  d_comp_d' i j l hij hjl := by
    have hij' : i + 1 = j := hij
    have hjl' : j + 1 = l := hjl
    subst hij' hjl'
    simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
    exact M.rowD_comp_rowD k i

lemma rowComplex_d (M : FirstQuadBicomplex C) (k n : ℤ) :
    (M.rowComplex k).d n (n + 1) = M.rowD k n := by
  dsimp [rowComplex]
  simp

/-- Inclusion `F^{k+1} Tot(M) ⟶ F^k Tot(M)` in degree `n`. -/
noncomputable def filtInclF (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.filtObj (k + 1) n ⟶ M.filtObj k n :=
  biproduct.desc (fun i : filtIdx (k + 1) n =>
    biproduct.ι (fun j : filtIdx k n => M.obj j.1 (n - j.1).toNat)
      ⟨i.1, mem_filtIdx.mpr ⟨by have := (mem_filtIdx.mp i.2).1; omega, (mem_filtIdx.mp i.2).2⟩⟩)

/-- Projection `F^k Tot(M) ⟶ gr^k Tot(M)` in degree `n`. -/
noncomputable def filtProjF (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.filtObj k n ⟶ M.rowObj k n :=
  if h : 0 ≤ k ∧ k ≤ n then
    biproduct.π (fun j : filtIdx k n => M.obj j.1 (n - j.1).toNat)
        ⟨k.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ ≫
      eqToHom (by unfold rowObj; simp only [h, ↓reduceIte, and_self]; congr 1; omega)
  else 0

/-- Retraction `F^k Tot(M) ⟶ F^{k+1} Tot(M)` in degree `n`. -/
noncomputable def filtRetractF (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.filtObj k n ⟶ M.filtObj (k + 1) n :=
  biproduct.desc (fun i : filtIdx k n =>
    if h : k + 1 ≤ (i.1 : ℤ) then
      biproduct.ι (fun j : filtIdx (k + 1) n => M.obj j.1 (n - j.1).toNat)
        ⟨i.1, mem_filtIdx.mpr ⟨h, (mem_filtIdx.mp i.2).2⟩⟩
    else 0)

/-- Section `gr^k Tot(M) ⟶ F^k Tot(M)` in degree `n`. -/
noncomputable def filtSectionF (M : FirstQuadBicomplex C) (k n : ℤ) :
    M.rowObj k n ⟶ M.filtObj k n :=
  if h : 0 ≤ k ∧ k ≤ n then
    eqToHom (by unfold rowObj; simp only [h, ↓reduceIte, and_self]; congr 1; omega) ≫
      biproduct.ι (fun j : filtIdx k n => M.obj j.1 (n - j.1).toNat)
        ⟨k.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
  else 0

/-- Inclusion chain map `F^{k+1} Tot(M) ⟶ F^k Tot(M)`. -/
noncomputable def incl (M : FirstQuadBicomplex C) (k : ℤ) :
    M.filtTot (k + 1) ⟶ M.filtTot k where
  f n := M.filtInclF k n
  comm' n m hnm := by
    have hm : n + 1 = m := hnm
    subst hm
    rw [filtTot_d, filtTot_d]
    apply biproduct.hom_ext'
    intro i
    dsimp only [filtInclF, filtD]
    rw [← Category.assoc, biproduct.ι_desc, ← Category.assoc, biproduct.ι_desc, biproduct.ι_desc]
    dsimp only [filtDSummand]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      biproduct.ι_desc, biproduct.ι_desc]

/-- Projection chain map `F^k Tot(M) ⟶ gr^k Tot(M)`. -/
noncomputable def proj (M : FirstQuadBicomplex C) (k : ℤ) :
    M.filtTot k ⟶ M.rowComplex k where
  f n := M.filtProjF k n
  comm' n m hnm := by
    have hm : n + 1 = m := hnm
    subst hm
    rw [filtTot_d, rowComplex_d]
    apply biproduct.hom_ext'
    intro i
    dsimp only [filtD, filtProjF, rowD]
    have hi := mem_filtIdx.mp i.2
    split_ifs with h1 h2
    · rw [biproduct.ι_desc_assoc]
      dsimp only [filtDSummand]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      have hne : (⟨i.1 + 1, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ : filtIdx k (n + 1)) ≠
          ⟨k.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ := by
        intro heq
        have := congrArg Subtype.val heq
        dsimp at this; omega
      rw [biproduct.ι_π_ne_assoc _ hne, zero_comp, comp_zero, comp_zero, zero_add]
      by_cases hik : i.1 = k.toNat
      · rcases i with ⟨p, hp⟩
        dsimp only at hik
        subst hik
        simp only [biproduct.ι_π_self_assoc, eqToHom_trans_assoc,
          Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        have hq : (n - (k.toNat : ℤ)).toNat = (n - k).toNat := by omega
        rw [Category.assoc (eqToHom _), biproduct.ι_π_self_assoc, eqToHom_trans,
          reassoc_of% (M.eqToHom_d₂ (p₁ := k.toNat) rfl hq), eqToHom_trans]
      · have hne1 : (⟨i.1, mem_filtIdx.mpr ⟨hi.1, by omega⟩⟩ : filtIdx k (n + 1)) ≠
            ⟨k.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ := fun heq =>
          hik (congrArg Subtype.val heq)
        have hne2 : i ≠ ⟨k.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ := fun heq =>
          hik (congrArg Subtype.val heq)
        rw [Category.assoc (eqToHom _), biproduct.ι_π_ne_assoc _ hne1, zero_comp, comp_zero,
          comp_zero, biproduct.ι_π_ne_assoc _ hne2, zero_comp]
    · omega
    · omega
    · simp

lemma incl_comp_proj (M : FirstQuadBicomplex C) (k : ℤ) :
    M.incl k ≫ M.proj k = 0 := by
  ext n i
  dsimp [incl, proj, filtInclF, filtProjF]
  split_ifs with h
  · rw [biproduct.ι_desc_assoc, comp_zero]
    have hi := mem_filtIdx.mp i.2
    have hne : (⟨i.1, mem_filtIdx.mpr ⟨by omega, hi.2⟩⟩ : filtIdx k n) ≠
        ⟨k.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ := by
      intro heq
      have := congrArg Subtype.val heq
      dsimp at this; omega
    rw [biproduct.ι_π_ne_assoc _ hne, zero_comp]
  · simp

/-- The short complex `0 ⟶ F^{k+1} Tot(M) ⟶ F^k Tot(M) ⟶ gr^k Tot(M) ⟶ 0`. -/
noncomputable abbrev ses (M : FirstQuadBicomplex C) (k : ℤ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (M.incl k) (M.proj k) (M.incl_comp_proj k)

/-- Degreewise splitting of `M.ses k`. -/
noncomputable def sesSplittingAt (M : FirstQuadBicomplex C) (k n : ℤ) :
    ((HomologicalComplex.eval C (ComplexShape.up ℤ) n).mapShortComplex.obj (M.ses k)).Splitting where
  r := M.filtRetractF k n
  s := M.filtSectionF k n
  f_r := by
    apply biproduct.hom_ext'
    intro i
    change biproduct.ι (fun j : filtIdx (k + 1) n => M.obj j.1 (n - j.1).toNat) i ≫
        (M.filtInclF k n ≫ M.filtRetractF k n) =
      biproduct.ι (fun j : filtIdx (k + 1) n => M.obj j.1 (n - j.1).toNat) i ≫ 𝟙 _
    have hi := (mem_filtIdx.mp i.2).1
    dsimp only [filtInclF, filtRetractF]
    rw [biproduct.ι_desc_assoc, biproduct.ι_desc, Category.comp_id, dif_pos hi]
  s_g := by
    change M.filtSectionF k n ≫ M.filtProjF k n = 𝟙 (M.rowObj k n)
    dsimp only [filtSectionF, filtProjF]
    split_ifs with h
    · rw [Category.assoc, biproduct.ι_π_self_assoc, eqToHom_trans, eqToHom_refl]
    · have h0 : IsZero (M.rowObj k n) := by
        unfold rowObj; simp only [h, ↓reduceIte]; exact isZero_zero C
      exact h0.eq_of_src _ _
  id := by
    apply biproduct.hom_ext'
    intro i
    change biproduct.ι (fun j : filtIdx k n => M.obj j.1 (n - j.1).toNat) i ≫
        (M.filtRetractF k n ≫ M.filtInclF k n + M.filtProjF k n ≫ M.filtSectionF k n) =
      biproduct.ι (fun j : filtIdx k n => M.obj j.1 (n - j.1).toNat) i ≫ 𝟙 _
    dsimp only [filtInclF, filtProjF, filtRetractF, filtSectionF]
    rw [Preadditive.comp_add, Category.comp_id, biproduct.ι_desc_assoc]
    have hi := mem_filtIdx.mp i.2
    by_cases hge : k + 1 ≤ (i.1 : ℤ)
    · rw [dif_pos hge, biproduct.ι_desc]
      split_ifs with h
      · have hne : i ≠ ⟨k.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ := by
          intro heq; have := congrArg Subtype.val heq; dsimp at this; omega
        rw [← Category.assoc, biproduct.ι_π_ne_assoc _ hne, zero_comp, zero_comp, add_zero]
      · simp only [comp_zero, add_zero]
    · rw [dif_neg hge, zero_comp, zero_add]
      have h0 : 0 ≤ k ∧ k ≤ n := ⟨by omega, by omega⟩
      rw [dif_pos h0, dif_pos h0]
      rcases i with ⟨p, hp⟩
      dsimp only at hi hge
      have hp_eq : p = k.toNat := by omega
      subst hp_eq
      rw [← Category.assoc, biproduct.ι_π_self_assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]

lemma sesShortExact (M : FirstQuadBicomplex C) (k : ℤ) : (M.ses k).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact (M.ses k)).mpr
    (fun n => (M.sesSplittingAt k n).shortExact)

/-- The exact couple `D^{p,n} = H^n(F^p Tot(M))`, `E^{p,n} = H^n(gr^p Tot(M))` associated to a
first-quadrant bicomplex `M`. -/
noncomputable def exactCouple (M : FirstQuadBicomplex C) : OMA.S_mo_428263.ExactCouple C 0 where
  D p n := (M.filtTot p).homology n
  E p n := (M.rowComplex p).homology n
  i p n := HomologicalComplex.homologyMap (M.incl p) n
  j p n := HomologicalComplex.homologyMap (M.proj p) n ≫ eqToHom (by simp)
  k p n := (M.sesShortExact p).δ n (n + 1) (by simp)
  comp_ij p n := by
    rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, M.incl_comp_proj p,
      HomologicalComplex.homologyMap_zero, zero_comp]
  comp_jk p n := by
    have h := (M.sesShortExact p).comp_δ n (n + 1) (by simp)
    have hnat : ∀ {a b : ℤ} (hab : a = b),
        eqToHom (by rw [hab]) ≫ (M.sesShortExact b).δ n (n + 1) (by simp) =
        (M.sesShortExact a).δ n (n + 1) (by simp) ≫ eqToHom (by rw [hab]) := by
      rintro a _ rfl; simp
    rw [Category.assoc, hnat (by simp : p = p + (0 : ℕ)), ← Category.assoc, h, zero_comp]
  comp_ki p n := (M.sesShortExact p).δ_comp n (n + 1) (by simp)
  exact_ij p n := by
    refine (ShortComplex.exact_iff_of_iso ?_).mp ((M.sesShortExact p).homology_exact₂ n)
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (eqToIso (by simp)) (by simp) (by simp)
  exact_jk p n := by
    have hnat : ∀ {a b : ℤ} (hab : a = b),
        eqToHom (by rw [hab]) ≫ (M.sesShortExact b).δ n (n + 1) (by simp) =
        (M.sesShortExact a).δ n (n + 1) (by simp) ≫ eqToHom (by rw [hab]) := by
      rintro a _ rfl; simp
    refine (ShortComplex.exact_iff_of_iso ?_).mp ((M.sesShortExact p).homology_exact₃ n (n + 1) (by simp))
    exact ShortComplex.isoMk (Iso.refl _) (eqToIso (by simp)) (eqToIso (by simp))
      (by simp) (by dsimp; exact hnat (by simp : p = p + (0 : ℕ)))
  exact_ki p n := (M.sesShortExact p).homology_exact₁ n (n + 1) (by simp)

lemma exactCouple_isFirstQuadrantBounded (M : FirstQuadBicomplex C) :
    M.exactCouple.IsFirstQuadrantBounded := by
  refine ⟨fun p n hnp => ?_, fun p n hp => ?_⟩
  · have hempty : IsEmpty (filtIdx p n) := ⟨fun i => by have := mem_filtIdx.mp i.2; omega⟩
    have hX : IsZero ((M.filtTot p).X n) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext'
      intro i
      exact (hempty.false i).elim
    exact ShortComplex.isZero_homology_of_isZero_X₂ ((M.filtTot p).sc n) hX
  · have hiso : IsIso (M.incl p) := by
      have hcomp : ∀ m, IsIso ((M.incl p).f m) := fun m => by
        refine ⟨⟨M.filtRetractF p m, (M.sesSplittingAt p m).f_r, ?_⟩⟩
        have h0 : M.filtProjF p m = 0 := by
          unfold filtProjF
          rw [dif_neg (by omega)]
        have hid : M.filtRetractF p m ≫ M.filtInclF p m + M.filtProjF p m ≫ M.filtSectionF p m = 𝟙 _ :=
          (M.sesSplittingAt p m).id
        rw [h0, zero_comp, add_zero] at hid
        exact hid
      exact HomologicalComplex.Hom.isIso_of_components (M.incl p)
    dsimp [exactCouple]
    infer_instance

/-- Horizontal differential chain map `M.rowComplex p ⟶ (M.rowComplex (p + 1))[1]` (shifted by 1,
i.e. degree `n` maps to degree `n + 1` in `rowComplex (p + 1)`). -/
noncomputable def rowD₁ (M : FirstQuadBicomplex C) (p n : ℤ) :
    M.rowObj p n ⟶ M.rowObj (p + 1) (n + 1) :=
  if h : 0 ≤ p ∧ p ≤ n then
    eqToHom (by unfold rowObj; simp [h]) ≫
      M.d₁ p.toNat (n - p).toNat ≫
      eqToHom (by
        have h' : 0 ≤ p + 1 ∧ p + 1 ≤ n + 1 := ⟨by omega, by omega⟩
        unfold rowObj; rw [if_pos h']
        have hp1 : (p + 1).toNat = p.toNat + 1 := by omega
        have hq1 : (n + 1 - (p + 1)).toNat = (n - p).toNat := by omega
        rw [hp1, hq1])
  else 0

/-- Identification of the `d_1` differential of `M.exactCouple` via `ShortComplex.ShortExact.δ_eq`. -/
lemma exactCouple_d_eq (M : FirstQuadBicomplex C) (p n : ℤ) (A : C)
    (x : A ⟶ M.rowObj p n) (hx : x ≫ (M.rowComplex p).d n (n + 1) = 0) :
    (M.rowComplex p).liftCycles x (n + 1) (by simp) hx ≫
      (M.rowComplex p).homologyπ n ≫ M.exactCouple.d p n =
    (M.rowComplex (p + 1)).liftCycles (x ≫ M.rowD₁ p n) (n + 1 + 1) (by simp) (by
      rw [rowComplex_d]
      unfold rowD₁ rowD
      split_ifs with h1 h2
      · rw [rowComplex_d] at hx
        unfold rowD at hx
        rw [dif_pos h1] at hx
        have hq1 : (n + 1 - (p + 1)).toNat = (n - p).toNat := by omega
        have hp1 : (p + 1).toNat = p.toNat + 1 := by omega
        have hx' : x ≫ eqToHom (by unfold rowObj; simp [h1]) ≫
            M.d₂ p.toNat (n - p).toNat = 0 := by
          have h' : 0 ≤ p ∧ p ≤ n + 1 := ⟨h1.1, by omega⟩
          have heq_row : M.obj p.toNat ((n - p).toNat + 1) = M.rowObj p (n + 1) := by
            unfold rowObj; rw [if_pos h']; congr 1; omega
          have := congrArg (· ≫ eqToHom heq_row.symm) hx
          simp only [zero_comp, Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
            eqToHom_trans, eqToHom_refl, Category.comp_id] at this
          have hsign := congrArg (((-1 : ℤ) ^ p.toNat) • ·) this
          rw [smul_zero, smul_smul, ← mul_pow] at hsign
          simpa using hsign
        simp only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        rw [eqToHom_trans_assoc, reassoc_of% (M.eqToHom_d₂ hp1.symm hq1.symm),
          ← Category.assoc (M.d₁ p.toNat (n - p).toNat), M.comm,
          Category.assoc, ← Category.assoc (eqToHom _), ← Category.assoc x,
          hx', zero_comp, smul_zero]
      · omega
      · simp
      · simp) ≫ (M.rowComplex (p + 1)).homologyπ (n + 1) ≫
        eqToHom (by dsimp [exactCouple]; simp) := by
  dsimp only [OMA.S_mo_428263.ExactCouple.d, exactCouple]
  rw [← Category.assoc, ← Category.assoc]
  have hlift : (x ≫ M.filtSectionF p n) ≫ (M.proj p).f n = x := by
    rw [Category.assoc]
    exact (congrArg (x ≫ ·) (M.sesSplittingAt p n).s_g).trans (Category.comp_id x)
  have hcomm : (x ≫ M.rowD₁ p n ≫ M.filtSectionF (p + 1) (n + 1)) ≫ (M.incl p).f (n + 1) =
      (x ≫ M.filtSectionF p n) ≫ (M.filtTot p).d n (n + 1) := by
    rw [filtTot_d]
    dsimp only [incl, filtInclF, filtD, filtSectionF, rowD₁]
    by_cases h1 : 0 ≤ p ∧ p ≤ n
    · have h2 : 0 ≤ p + 1 ∧ p + 1 ≤ n + 1 := ⟨by omega, by omega⟩
      rw [dif_pos h1, dif_pos h1, dif_pos h2]
      simp only [Category.assoc, biproduct.ι_desc]
      dsimp only [filtDSummand]
      rw [Preadditive.comp_add, Preadditive.comp_add]
      have hx0 : x ≫ eqToHom (by unfold rowObj; simp [h1]) ≫
          ((-1 : ℤ) ^ p.toNat • M.d₂ p.toNat (n - p).toNat) = 0 := by
        rw [rowComplex_d] at hx
        unfold rowD at hx
        rw [dif_pos h1] at hx
        have h' : 0 ≤ p ∧ p ≤ n + 1 := ⟨h1.1, by omega⟩
        have heq_row : M.obj p.toNat ((n - p).toNat + 1) = M.rowObj p (n + 1) := by
          unfold rowObj; rw [if_pos h']; congr 1; omega
        have := congrArg (· ≫ eqToHom heq_row.symm) hx
        simpa [Category.assoc] using this
      have hterm2 : x ≫ eqToHom (by unfold rowObj; rw [if_pos h1]; congr 1; omega) ≫
          ((-1 : ℤ) ^ p.toNat • M.d₂ p.toNat (n - p.toNat).toNat) ≫
          eqToHom (by dsimp only; congr 1; omega) ≫
          biproduct.ι (fun j : filtIdx p (n + 1) => M.obj j.1 (n + 1 - j.1).toNat)
            ⟨p.toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ = 0 := by
        have hq : (n - (p.toNat : ℤ)).toNat = (n - p).toNat := by omega
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        have heq_split : eqToHom (by unfold rowObj; rw [if_pos h1]; congr 1; omega :
              M.rowObj p n = M.obj p.toNat (n - (p.toNat : ℤ)).toNat) =
            eqToHom (by unfold rowObj; rw [if_pos h1] : M.rowObj p n = M.obj p.toNat (n - p).toNat) ≫
              eqToHom (by rw [hq]) :=
          (eqToHom_trans _ _).symm
        rw [heq_split, Category.assoc, reassoc_of% (M.eqToHom_d₂ rfl hq.symm)]
        have h0 : x ≫ eqToHom (by unfold rowObj; simp [h1]) ≫ M.d₂ p.toNat (n - p).toNat = 0 := by
          simp only [Preadditive.comp_zsmul] at hx0
          have hsign := congrArg (((-1 : ℤ) ^ p.toNat) • ·) hx0
          rw [smul_zero, smul_smul, ← mul_pow] at hsign
          simpa using hsign
        rw [← Category.assoc (eqToHom _), ← Category.assoc x, h0, zero_comp, smul_zero]
      rw [hterm2, add_zero]
      have hq : (n - (p.toNat : ℤ)).toNat = (n - p).toNat := by omega
      have hp1 : (p + 1).toNat = p.toNat + 1 := by omega
      have hidx : (⟨(p + 1).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ : filtIdx p (n + 1)) =
          ⟨p.toNat + 1, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ := Subtype.ext hp1
      simp only [eqToHom_trans_assoc]
      have heq_split : eqToHom (by unfold rowObj; rw [if_pos h1]; congr 1; omega :
            M.rowObj p n = M.obj p.toNat (n - (p.toNat : ℤ)).toNat) =
          eqToHom (by unfold rowObj; rw [if_pos h1] : M.rowObj p n = M.obj p.toNat (n - p).toNat) ≫
            eqToHom (by rw [hq]) :=
        (eqToHom_trans _ _).symm
      rw [heq_split, Category.assoc, reassoc_of% (M.eqToHom_d₁ rfl hq.symm), eqToHom_trans_assoc]
      congr 1; congr 1; congr 1
      exact eqToHom_biproduct_ι_eq
        (fun j : filtIdx p (n + 1) => M.obj j.1 (n + 1 - j.1).toNat) hidx _ _
    · rw [dif_neg h1, dif_neg h1, zero_comp, comp_zero, zero_comp, comp_zero, zero_comp]
  have hδ : (M.rowComplex p).liftCycles x (n + 1) (by simp) hx ≫
      (M.rowComplex p).homologyπ n ≫ (M.sesShortExact p).δ n (n + 1) (by simp) =
      (M.filtTot (p + 1)).liftCycles (x ≫ M.rowD₁ p n ≫ M.filtSectionF (p + 1) (n + 1))
        (n + 1 + 1) (by simp) (by
          have := (M.sesShortExact p).mono_f
          rw [← cancel_mono ((M.incl p).f (n + 1 + 1)), Category.assoc, ← (M.incl p).comm,
            ← Category.assoc, hcomm, Category.assoc, d_comp_d, comp_zero, zero_comp]) ≫
        (M.filtTot (p + 1)).homologyπ (n + 1) :=
    (M.sesShortExact p).δ_eq n (n + 1) (by simp) x hx
      (x ≫ M.filtSectionF p n) hlift
      (x ≫ M.rowD₁ p n ≫ M.filtSectionF (p + 1) (n + 1)) hcomm (n + 1 + 1) (by simp)
  rw [Category.assoc ((M.rowComplex p).liftCycles _ _ _ _),
    hδ, Category.assoc, HomologicalComplex.homologyπ_naturality_assoc, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  congr 1
  rw [← cancel_mono ((M.rowComplex (p + 1)).iCycles (n + 1)),
    HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, Category.assoc,
    Category.assoc]
  have hsg : M.filtSectionF (p + 1) (n + 1) ≫ (M.proj (p + 1)).f (n + 1) =
      𝟙 (M.rowObj (p + 1) (n + 1)) := (M.sesSplittingAt (p + 1) (n + 1)).s_g
  rw [hsg, Category.comp_id]

/-- Degree-`n` map of the transpose isomorphism `M.filtTot 0 ≅ M.transpose.filtTot 0`. -/
noncomputable def transposeHomF (M : FirstQuadBicomplex C) (n : ℤ) :
    M.filtObj 0 n ⟶ M.transpose.filtObj 0 n :=
  biproduct.desc (fun i : filtIdx 0 n =>
    let hi := mem_filtIdx.mp i.2
    let p := i.1
    let q := (n - p).toNat
    let j : filtIdx 0 n := ⟨q, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
    ((-1 : ℤ) ^ (p * q) • 𝟙 (M.obj p q)) ≫
      eqToHom (by
        change M.obj p q = M.obj (n - q).toNat q
        congr 1; omega) ≫
      biproduct.ι (fun l : filtIdx 0 n => M.transpose.obj l.1 (n - l.1).toNat) j)

/-- The canonical isomorphism `M.filtTot 0 ≅ M.transpose.filtTot 0` via the sign `(-1)^(p * q)`. -/
noncomputable def transposeIso (M : FirstQuadBicomplex C) :
    M.filtTot 0 ≅ M.transpose.filtTot 0 where
  hom :=
    { f := M.transposeHomF
      comm' := fun n m hnm => by
        have hm : n + 1 = m := hnm
        subst hm
        rw [filtTot_d, filtTot_d]
        apply biproduct.hom_ext'
        intro i
        dsimp only [transposeHomF, filtD]
        rw [biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
        dsimp only [filtDSummand]
        simp only [Preadditive.add_comp, Category.assoc, biproduct.ι_desc,
          Preadditive.zsmul_comp, Category.id_comp]
        dsimp only [filtDSummand, transpose]
        rw [Preadditive.comp_add, smul_add]
        have hi := mem_filtIdx.mp i.2
        set p := i.1
        set q := (n - p).toNat
        have hpq : (n - q).toNat = p := by omega
        have hq1 : (n + 1 - (p + 1 : ℕ)).toNat = q := by omega
        have hq2 : (n + 1 - p).toNat = q + 1 := by omega
        have hp1 : (n + 1 - q).toNat = p + 1 := by omega
        have hp2 : (n + 1 - (q + 1 : ℕ)).toNat = p := by omega
        let j₁ : filtIdx 0 (n + 1) := ⟨q, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
        let j₂ : filtIdx 0 (n + 1) := ⟨q + 1, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
        -- LHS term 1 (from d₁) matches RHS term 2 (from (-1)^q d₂^T = (-1)^q d₁)
        have h1 : M.d₁ p q ≫
            eqToHom (congrArg (M.obj (p + 1)) hq1.symm) ≫
            ((-1 : ℤ) ^ ((p + 1) * (n + 1 - (p + 1 : ℕ)).toNat) •
              (eqToHom (by dsimp only; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj (n + 1 - l.1).toNat l.1)
                ⟨(n + 1 - (p + 1 : ℕ)).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩)) =
            (-1 : ℤ) ^ (p * q) •
              (eqToHom (by congr 1; omega) ≫
              ((-1 : ℤ) ^ q • M.d₁ (n - q).toNat q) ≫
              eqToHom (by dsimp only [j₁]; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj (n + 1 - l.1).toNat l.1) j₁) := by
          simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hq1]
          have hsign : (-1 : ℤ) ^ ((p + 1) * q) = (-1 : ℤ) ^ (p * q) * (-1 : ℤ) ^ q := by
            rw [add_mul, one_mul, pow_add]
          rw [hsign]
          congr 1
          rw [reassoc_of% (M.eqToHom_d₁ hpq.symm rfl), eqToHom_trans_assoc, eqToHom_trans_assoc]
          have hidx : (⟨(n + 1 - (p + 1 : ℕ)).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ :
              filtIdx 0 (n + 1)) = j₁ := Subtype.ext hq1
          congr 1
          exact eqToHom_biproduct_ι_eq
            (fun l : filtIdx 0 (n + 1) => M.obj (n + 1 - l.1).toNat l.1) hidx _ _
        -- LHS term 2 (from (-1)^p d₂) matches RHS term 1 (from d₁^T = d₂)
        have h2 : (-1 : ℤ) ^ p • (M.d₂ p q ≫
            eqToHom (congrArg (M.obj p) hq2.symm) ≫
            ((-1 : ℤ) ^ (p * (n + 1 - p).toNat) •
              (eqToHom (by dsimp only; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj (n + 1 - l.1).toNat l.1)
                ⟨(n + 1 - p).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩))) =
            (-1 : ℤ) ^ (p * q) •
              (eqToHom (by congr 1; omega) ≫
              M.d₂ (n - q).toNat q ≫
              eqToHom (by dsimp only [j₂]; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj (n + 1 - l.1).toNat l.1) j₂) := by
          simp only [Preadditive.comp_zsmul, smul_smul, hq2]
          have hsign : (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p * (q + 1)) = (-1 : ℤ) ^ (p * q) := by
            rw [mul_add, mul_one, pow_add, ← mul_assoc, ← pow_add,
              show p + p * q = p * q + p by omega, pow_add, mul_assoc, ← mul_pow]
            simp
          rw [hsign]
          congr 1
          rw [reassoc_of% (M.eqToHom_d₂ hpq.symm rfl), eqToHom_trans_assoc, eqToHom_trans_assoc]
          have hidx : (⟨(n + 1 - p).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ :
              filtIdx 0 (n + 1)) = j₂ := Subtype.ext hq2
          congr 1
          exact eqToHom_biproduct_ι_eq
            (fun l : filtIdx 0 (n + 1) => M.obj (n + 1 - l.1).toNat l.1) hidx _ _
        exact (congrArg₂ (· + ·) h2.symm h1.symm).trans (add_comm _ _) }
  inv :=
    { f := M.transpose.transposeHomF
      comm' := fun n m hnm => by
        have hm : n + 1 = m := hnm
        subst hm
        rw [filtTot_d, filtTot_d]
        apply biproduct.hom_ext'
        intro i
        dsimp only [transposeHomF, filtD]
        rw [biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
        dsimp only [filtDSummand, transpose]
        simp only [Preadditive.add_comp, Category.assoc, biproduct.ι_desc,
          Preadditive.zsmul_comp, Category.id_comp]
        dsimp only [filtDSummand]
        rw [Preadditive.comp_add, smul_add]
        have hi := mem_filtIdx.mp i.2
        set p := i.1
        set q := (n - p).toNat
        have hpq : (n - q).toNat = p := by omega
        have hq1 : (n + 1 - (p + 1 : ℕ)).toNat = q := by omega
        have hq2 : (n + 1 - p).toNat = q + 1 := by omega
        let j₁ : filtIdx 0 (n + 1) := ⟨q, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
        let j₂ : filtIdx 0 (n + 1) := ⟨q + 1, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩
        have h1 : M.d₂ q p ≫
            eqToHom (congrArg (fun a => M.obj a (p + 1)) hq1.symm) ≫
            ((-1 : ℤ) ^ ((p + 1) * (n + 1 - (p + 1 : ℕ)).toNat) •
              (eqToHom (by dsimp only; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj l.1 (n + 1 - l.1).toNat)
                ⟨(n + 1 - (p + 1 : ℕ)).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩)) =
            (-1 : ℤ) ^ (p * q) •
              (eqToHom (by congr 1; omega) ≫
              ((-1 : ℤ) ^ q • M.d₂ q (n - q).toNat) ≫
              eqToHom (by dsimp only [j₁]; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj l.1 (n + 1 - l.1).toNat) j₁) := by
          simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hq1]
          have hsign : (-1 : ℤ) ^ ((p + 1) * q) = (-1 : ℤ) ^ (p * q) * (-1 : ℤ) ^ q := by
            rw [add_mul, one_mul, pow_add]
          rw [hsign]
          congr 1
          rw [reassoc_of% (M.eqToHom_d₂ rfl hpq.symm), eqToHom_trans_assoc, eqToHom_trans_assoc]
          have hidx : (⟨(n + 1 - (p + 1 : ℕ)).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ :
              filtIdx 0 (n + 1)) = j₁ := Subtype.ext hq1
          congr 1
          exact eqToHom_biproduct_ι_eq
            (fun l : filtIdx 0 (n + 1) => M.obj l.1 (n + 1 - l.1).toNat) hidx _ _
        have h2 : (-1 : ℤ) ^ p • (M.d₁ q p ≫
            eqToHom (congrArg (fun a => M.obj a p) hq2.symm) ≫
            ((-1 : ℤ) ^ (p * (n + 1 - p).toNat) •
              (eqToHom (by dsimp only; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj l.1 (n + 1 - l.1).toNat)
                ⟨(n + 1 - p).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩))) =
            (-1 : ℤ) ^ (p * q) •
              (eqToHom (by congr 1; omega) ≫
              M.d₁ q (n - q).toNat ≫
              eqToHom (by dsimp only [j₂]; congr 1; omega) ≫
              biproduct.ι (fun l : filtIdx 0 (n + 1) => M.obj l.1 (n + 1 - l.1).toNat) j₂) := by
          simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hq2]
          have hsign : (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p * (q + 1)) = (-1 : ℤ) ^ (p * q) := by
            rw [mul_add, mul_one, pow_add, ← mul_assoc, ← pow_add,
              show p + p * q = p * q + p by omega, pow_add, mul_assoc, ← mul_pow]
            simp
          rw [hsign]
          congr 1
          rw [reassoc_of% (M.eqToHom_d₁ rfl hpq.symm), eqToHom_trans_assoc, eqToHom_trans_assoc]
          have hidx : (⟨(n + 1 - p).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ :
              filtIdx 0 (n + 1)) = j₂ := Subtype.ext hq2
          congr 1
          exact eqToHom_biproduct_ι_eq
            (fun l : filtIdx 0 (n + 1) => M.obj l.1 (n + 1 - l.1).toNat) hidx _ _
        exact (congrArg₂ (· + ·) h2.symm h1.symm).trans (add_comm _ _) }
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply biproduct.hom_ext'
    intro i
    dsimp [transposeHomF, transpose]
    simp only [biproduct.ι_desc_assoc, Preadditive.zsmul_comp, Category.id_comp, Category.assoc,
      biproduct.ι_desc, Category.comp_id]
    have hi := mem_filtIdx.mp i.2
    have hpq : (n - ((n - i.1).toNat : ℤ)).toNat = i.1 := by omega
    simp only [Preadditive.comp_zsmul, smul_smul]
    have hsign : (-1 : ℤ) ^ (i.1 * (n - i.1).toNat) *
        (-1 : ℤ) ^ ((n - i.1).toNat * (n - ((n - i.1).toNat : ℤ)).toNat) = 1 := by
      rw [hpq, mul_comm (n - i.1).toNat i.1, ← mul_pow]; simp
    rw [hsign, one_zsmul, eqToHom_trans_assoc]
    have hidx : (⟨(n - ((n - i.1).toNat : ℤ)).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ :
        filtIdx 0 n) = i := Subtype.ext hpq
    exact (eqToHom_biproduct_ι_eq
      (fun l : filtIdx 0 n => M.obj l.1 (n - l.1).toNat) hidx _ rfl).trans (Category.id_comp _)
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro n
    apply biproduct.hom_ext'
    intro i
    dsimp [transposeHomF, transpose]
    simp only [biproduct.ι_desc_assoc, Preadditive.zsmul_comp, Category.id_comp, Category.assoc,
      biproduct.ι_desc, Category.comp_id]
    have hi := mem_filtIdx.mp i.2
    have hpq : (n - ((n - i.1).toNat : ℤ)).toNat = i.1 := by omega
    simp only [Preadditive.comp_zsmul, smul_smul]
    have hsign : (-1 : ℤ) ^ (i.1 * (n - i.1).toNat) *
        (-1 : ℤ) ^ ((n - i.1).toNat * (n - ((n - i.1).toNat : ℤ)).toNat) = 1 := by
      rw [hpq, mul_comm (n - i.1).toNat i.1, ← mul_pow]; simp
    rw [hsign, one_zsmul, eqToHom_trans_assoc]
    have hidx : (⟨(n - ((n - i.1).toNat : ℤ)).toNat, mem_filtIdx.mpr ⟨by omega, by omega⟩⟩ :
        filtIdx 0 n) = i := Subtype.ext hpq
    exact (eqToHom_biproduct_ι_eq
      (fun l : filtIdx 0 n => M.obj (n - l.1).toNat l.1) hidx _ rfl).trans (Category.id_comp _)

/-- Acyclic-column collapse lemma: if `EC.E p n = 0` for all `p ≠ n` in a first-quadrant bounded
exact couple `EC`, then `EC.D 0 n` is canonically isomorphic to the `n`-th cohomology of the
diagonal complex `(EC.E p p, d_1)` = `(EC.diffShortComplex n n).homology`. -/
noncomputable def acyclicCollapseIso (EC : OMA.S_mo_428263.ExactCouple C 0)
    (hbd : EC.IsFirstQuadrantBounded)
    (hacyc : ∀ p n : ℤ, p ≠ n → IsZero (EC.E p n)) (n : ℕ) :
    EC.D 0 n ≅ (EC.diffShortComplex n n).homology := by
  -- Step 1: For every m : ℤ, EC.j m m : EC.D m m ⟶ EC.E (m + 0) m is Mono
  have hj_mono : ∀ {a b : ℤ}, a = b → Mono (EC.j a b) := by
    rintro m _ rfl
    have h0 : IsZero (EC.D (m + 1) m) := hbd.1 (m + 1) m (by omega)
    exact (EC.exact_ij m m).mono_g (h0.eq_of_src _ _)
  -- Step 2: EC.j n n factors through S.cycles as an isomorphism `eCyc : EC.D n n ≅ S.cycles`
  let S := EC.diffShortComplex n n
  let j_n : EC.D n n ⟶ S.X₂ := EC.j n n ≫ eqToHom (by dsimp [S, OMA.S_mo_428263.ExactCouple.diffShortComplex]; simp)
  have hmono_jn : Mono j_n := by
    have := hj_mono (rfl : (n : ℤ) = n)
    dsimp only [j_n]
    infer_instance
  have hj_comp_g : j_n ≫ S.g = 0 := by
    dsimp only [j_n, S, OMA.S_mo_428263.ExactCouple.diffShortComplex, OMA.S_mo_428263.ExactCouple.d]
    have hjk := EC.comp_jk n n
    have h0 : (n : ℤ) + (0 : ℕ) = n := by simp
    have hnat : eqToHom (by rw [h0]) ≫ EC.k n n =
        EC.k ((n : ℤ) + (0 : ℕ)) n ≫ eqToHom (by rw [h0]) := by
      have : ∀ {a b : ℤ} (h : a = b), eqToHom (by rw [h]) ≫ EC.k b n = EC.k a n ≫ eqToHom (by rw [h]) := by
        rintro a _ rfl; simp
      exact this h0
    rw [Category.assoc, reassoc_of% hnat, ← Category.assoc (EC.j n n), hjk, zero_comp]
    rfl
  let liftJ : EC.D n n ⟶ S.cycles := S.liftCycles j_n hj_comp_g
  have hliftJ_mono : Mono liftJ := mono_of_mono_fac (S.liftCycles_i j_n hj_comp_g)
  have hliftJ_epi : Epi liftJ := by
    have hex_jk := EC.exact_jk n n
    have h0 : (n : ℤ) + (0 : ℕ) = n := by simp
    have : Mono (EC.j ((n : ℤ) + (0 : ℕ) + 1) (n + 1)) := hj_mono (by omega)
    let eX₂ : S.X₂ ≅ EC.E ((n : ℤ) + (0 : ℕ)) n :=
      eqToIso (by dsimp [S, OMA.S_mo_428263.ExactCouple.diffShortComplex]; simp)
    have hker : (S.iCycles ≫ eX₂.hom) ≫ EC.k ((n : ℤ) + (0 : ℕ)) n = 0 := by
      rw [← cancel_mono (EC.j ((n : ℤ) + (0 : ℕ) + 1) (n + 1)), zero_comp, Category.assoc]
      have hg := S.iCycles_g
      dsimp only [eX₂, eqToIso, S, OMA.S_mo_428263.ExactCouple.diffShortComplex,
        OMA.S_mo_428263.ExactCouple.d] at hg ⊢
      have hnat : eqToHom (by rw [h0]) ≫
          EC.k ((n : ℤ) + (0 : ℕ)) n ≫ EC.j ((n : ℤ) + (0 : ℕ) + 1) (n + 1) =
          (EC.k n n ≫ EC.j (n + 1) (n + 1)) ≫ eqToHom (by rw [h0]) := by
        have : ∀ {a b : ℤ} (h : a = b),
            eqToHom (by rw [h]) ≫ EC.k b n ≫ EC.j (b + 1) (n + 1) =
            (EC.k a n ≫ EC.j (a + 1) (n + 1)) ≫ eqToHom (by rw [h]) := by
          rintro a _ rfl; simp
        exact this h0.symm
      rw [Category.assoc, hnat, ← Category.assoc, hg]
      erw [zero_comp]
      rfl
    rw [Preadditive.epi_iff_cancel_zero]
    intro Z u hu
    have := hj_mono (rfl : (n : ℤ) = n)
    let hl := hex_jk.lift (S.iCycles ≫ eX₂.hom) hker
    have hl_eq : hl ≫ liftJ = 𝟙 S.cycles := by
      rw [← cancel_mono S.iCycles, Category.id_comp, Category.assoc]
      dsimp only [liftJ]
      rw [S.liftCycles_i]
      dsimp only [j_n]
      have hlf : hl ≫ EC.j n n = S.iCycles ≫ eX₂.hom := hex_jk.lift_f _ _
      calc hl ≫ EC.j n n ≫ eqToHom (by dsimp [S, OMA.S_mo_428263.ExactCouple.diffShortComplex]; simp)
          = (hl ≫ EC.j n n) ≫ eqToHom (by dsimp [S, OMA.S_mo_428263.ExactCouple.diffShortComplex]; simp) :=
              (Category.assoc _ _ _).symm
        _ = (S.iCycles ≫ eX₂.hom) ≫ eqToHom (by dsimp [S, OMA.S_mo_428263.ExactCouple.diffShortComplex]; simp) :=
              congrArg (· ≫ _) hlf
        _ = S.iCycles := by
              dsimp only [eX₂, eqToIso]
              rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.id_comp u, ← hl_eq, Category.assoc, hu, comp_zero]
  haveI : IsIso liftJ := isIso_of_mono_of_epi liftJ
  let eCyc : EC.D n n ≅ S.cycles := asIso liftJ
  -- Step 3: EC.i (n - 1) n : EC.D n n ⟶ EC.D (n - 1) n identifies EC.D (n - 1) n ≅ S.homology
  have h1 : (n : ℤ) - 1 + 1 = n := by omega
  let eD : EC.D ((n : ℤ) - 1 + 1) n ≅ EC.D n n := eqToIso (by rw [h1])
  have hepi_i : Epi (EC.i ((n : ℤ) - 1) n) := by
    have h0 : IsZero (EC.E ((n : ℤ) - 1 + (0 : ℕ)) n) := hacyc ((n : ℤ) - 1 + (0 : ℕ)) n (by omega)
    exact (EC.exact_ij ((n : ℤ) - 1) n).epi_f (h0.eq_of_tgt _ _)
  have hk_cyc : EC.k ((n : ℤ) - 1) ((n : ℤ) - 1) ≫ eqToHom (by rw [h1]) ≫ eCyc.hom =
      eqToHom (by dsimp [S, OMA.S_mo_428263.ExactCouple.diffShortComplex]; congr 1 <;> omega) ≫ S.toCycles := by
    rw [← cancel_mono S.iCycles, Category.assoc, Category.assoc]
    dsimp only [eCyc, asIso_hom, liftJ]
    rw [S.liftCycles_i, Category.assoc, S.toCycles_i]
    dsimp only [j_n, S, OMA.S_mo_428263.ExactCouple.diffShortComplex,
      OMA.S_mo_428263.ExactCouple.d, OMA.S_mo_428263.ExactCouple.dIn]
    have hnat' : ∀ {a₁ a₂ c : ℤ} (ha : a₁ = a₂) (hc : a₁ + 1 = c),
        EC.k a₁ a₁ ≫ eqToHom (by rw [hc]) ≫
          EC.j c c ≫ eqToHom (by simp : EC.E (c + (0 : ℕ)) c = EC.E c c) =
        eqToHom (by rw [ha]) ≫
          (EC.k a₂ a₁ ≫ EC.j (a₂ + 1) (a₁ + 1)) ≫ eqToHom (by rw [← ha, hc]; simp) := by
      rintro a _ _ rfl rfl; simp [Category.assoc]
    exact hnat' (a₁ := (n : ℤ) - 1) (a₂ := (n : ℤ) - 1 - (0 : ℕ)) (c := (n : ℤ))
      (by omega) (by omega)
  have hi_comp : S.toCycles ≫ eCyc.inv ≫ eD.inv ≫ EC.i ((n : ℤ) - 1) n = 0 := by
    let eX₁ : EC.E ((n : ℤ) - 1) ((n : ℤ) - 1) ≅ S.X₁ :=
      eqToIso (by dsimp [S, OMA.S_mo_428263.ExactCouple.diffShortComplex]; congr 1 <;> omega)
    rw [← cancel_epi eX₁.hom, comp_zero, ← Category.assoc, ← Category.assoc]
    dsimp only [eX₁, eqToIso]
    rw [← hk_cyc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hki := EC.comp_ki ((n : ℤ) - 1) ((n : ℤ) - 1)
    dsimp only [eD, eqToIso]
    rw [eqToHom_trans_assoc]
    have hcomm : ∀ {b : ℤ} (hab : (n : ℤ) - 1 + 1 = b),
        EC.k ((n : ℤ) - 1) ((n : ℤ) - 1) ≫ eqToHom (by rw [hab]) ≫ EC.i ((n : ℤ) - 1) b = 0 := by
      rintro _ rfl
      simpa using hki
    exact hcomm h1
  let descI : S.homology ⟶ EC.D ((n : ℤ) - 1) n :=
    S.descHomology (eCyc.inv ≫ eD.inv ≫ EC.i ((n : ℤ) - 1) n) hi_comp
  have hdescI_epi : Epi descI := by
    have hcomp : Epi (S.homologyπ ≫ descI) := by
      rw [ShortComplex.π_descHomology]
      exact epi_comp _ _
    exact epi_of_epi S.homologyπ descI
  have hdescI_mono : Mono descI := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro A x hx
    have hex_ki := EC.exact_ki ((n : ℤ) - 1) ((n : ℤ) - 1)
    have : Epi (EC.i ((n : ℤ) - 1) ((n : ℤ) - 1 + 1)) := by
      have h0 : IsZero (EC.E ((n : ℤ) - 1 + (0 : ℕ)) ((n : ℤ) - 1 + 1)) :=
        hacyc ((n : ℤ) - 1 + (0 : ℕ)) ((n : ℤ) - 1 + 1) (by omega)
      exact (EC.exact_ij ((n : ℤ) - 1) ((n : ℤ) - 1 + 1)).epi_f (h0.eq_of_tgt _ _)
    let eD₂ : EC.D ((n : ℤ) - 1 + 1) ((n : ℤ) - 1 + 1) ≅ EC.D n n := eqToIso (by rw [h1])
    let eD₃ : EC.D ((n : ℤ) - 1) n ≅ EC.D ((n : ℤ) - 1) ((n : ℤ) - 1 + 1) := eqToIso (by rw [h1])
    have hk_desc : (ShortComplex.mk (EC.k ((n : ℤ) - 1) ((n : ℤ) - 1))
        (EC.i ((n : ℤ) - 1) ((n : ℤ) - 1 + 1)) (EC.comp_ki ((n : ℤ) - 1) ((n : ℤ) - 1))).f ≫
        eD₂.hom ≫ eCyc.hom ≫ S.homologyπ = 0 := by
      dsimp only [eD₂, eqToIso, ShortComplex.f]
      rw [reassoc_of% hk_cyc, ShortComplex.toCycles_comp_homologyπ, comp_zero]
    let hdesc_back : EC.D ((n : ℤ) - 1) n ⟶ S.homology :=
      eD₃.hom ≫ hex_ki.desc (eD₂.hom ≫ eCyc.hom ≫ S.homologyπ) hk_desc
    have hcomp_id : descI ≫ hdesc_back = 𝟙 S.homology := by
      rw [← cancel_epi S.homologyπ, Category.comp_id, ← Category.assoc,
        ShortComplex.π_descHomology]
      dsimp only [hdesc_back, eD, eD₂, eD₃, eqToIso]
      have hcomm : ∀ {a b : ℤ} (hab : a = b),
          EC.i ((n : ℤ) - 1) a ≫ eqToHom (by rw [hab]) =
          eqToHom (by rw [hab]) ≫ EC.i ((n : ℤ) - 1) b := by
        rintro a _ rfl; simp
      rw [Category.assoc, Category.assoc, ← Category.assoc (EC.i _ _), hcomm h1.symm,
        Category.assoc]
      have hgdesc : EC.i ((n : ℤ) - 1) ((n : ℤ) - 1 + 1) ≫
          hex_ki.desc (eD₂.hom ≫ eCyc.hom ≫ S.homologyπ) hk_desc =
          eD₂.hom ≫ eCyc.hom ≫ S.homologyπ :=
        hex_ki.g_desc _ hk_desc
      erw [hgdesc]
      dsimp only [eD₂, eqToIso]
      rw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id_assoc]
    rw [← Category.comp_id x, ← hcomp_id, ← Category.assoc, hx, zero_comp]
  haveI : IsIso descI := isIso_of_mono_of_epi descI
  let eHom : EC.D ((n : ℤ) - 1) n ≅ S.homology := (asIso descI).symm
  -- Step 4: Connect EC.D 0 n ≅ EC.D (n - 1) n
  let hD_iso : EC.D 0 n ≅ EC.D ((n : ℤ) - 1) n :=
    match n with
    | 0 =>
      have := hbd.2 (-1) 0 (by omega)
      (eqToIso (by simp : EC.D 0 0 = EC.D (-1 + 1) 0)).trans (asIso (EC.i (-1) 0))
    | m + 1 =>
      let rec go : ∀ k : ℕ, k ≤ m → (EC.D 0 (m + 1 : ℕ) ≅ EC.D k (m + 1 : ℕ))
        | 0, _ => Iso.refl _
        | k + 1, hk =>
          have hi_mono : Mono (EC.i k (m + 1 : ℕ)) := by
            have h0 : IsZero (EC.E k ((m + 1 : ℕ) - 1)) := hacyc k ((m + 1 : ℕ) - 1) (by omega)
            have hki := EC.exact_ki k ((m + 1 : ℕ) - 1)
            have hi_m : Mono (EC.i k (((m + 1 : ℕ) : ℤ) - 1 + 1)) :=
              hki.mono_g (h0.eq_of_src _ _)
            have h2 : (((m + 1 : ℕ) : ℤ) - 1 + 1) = (m + 1 : ℕ) := by omega
            exact h2 ▸ hi_m
          have hi_epi : Epi (EC.i k (m + 1 : ℕ)) := by
            have h0 : IsZero (EC.E ((k : ℤ) + (0 : ℕ)) (m + 1 : ℕ)) :=
              hacyc ((k : ℤ) + (0 : ℕ)) (m + 1 : ℕ) (by omega)
            exact (EC.exact_ij k (m + 1 : ℕ)).epi_f (h0.eq_of_tgt _ _)
          haveI : IsIso (EC.i k (m + 1 : ℕ)) := isIso_of_mono_of_epi _
          (go k (by omega)).trans (asIso (EC.i k (m + 1 : ℕ))).symm
      (go m (le_refl m)).trans (eqToIso (by congr 1; omega))
  exact hD_iso.trans eHom

end FirstQuadBicomplex

end MO428263_Part3B

namespace MO428263_Part3

open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex
open OMA.S_mo_428263 MO428263 MO428263_Part3A MO428263_Part3B
open scoped ZeroObject

private noncomputable def zsmulIso {C : Type*} [Category* C] [Preadditive C]
    (X : C) (s : ℤ) (hs : s * s = 1) : X ≅ X where
  hom := s • 𝟙 X
  inv := s • 𝟙 X
  hom_inv_id := by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hs]
  inv_hom_id := by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hs]

private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← mul_pow]; simp

private lemma sc_f_eq {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)
    {i j : ι} (h : c.prev j = i) :
    (K.sc j).f = eqToHom (by change K.X (c.prev j) = K.X i; rw [h]) ≫ K.d i j := by
  subst h
  change K.d (c.prev j) j = eqToHom rfl ≫ K.d (c.prev j) j
  simp

private lemma sc_g_eq {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)
    {i j : ι} (h : c.next i = j) :
    (K.sc i).g ≫ eqToHom (by change K.X (c.next i) = K.X j; rw [h]) = K.d i j := by
  subst h
  change K.d i (c.next i) ≫ eqToHom rfl = K.d i (c.next i)
  simp

private lemma sc_f_eq_left {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)
    {i j : ι} (h : c.prev j = i) :
    eqToHom (by change K.X i = K.X (c.prev j); rw [h] : K.X i = (K.sc j).X₁) ≫ (K.sc j).f = K.d i j := by
  subst h
  change eqToHom rfl ≫ K.d (c.prev j) j = K.d (c.prev j) j
  simp

private lemma sc_g_eq_right {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)
    {i j : ι} (h : c.next i = j) :
    (K.sc i).g = K.d i j ≫ eqToHom (by change K.X j = K.X (c.next i); rw [h] : K.X j = (K.sc i).X₃) := by
  subst h
  change K.d i (c.next i) = K.d i (c.next i) ≫ eqToHom rfl
  simp

private noncomputable def homologyEqIso {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) {i j : ι} (h : i = j) :
    K.homology i ≅ K.homology j :=
  eqToIso (by subst h; rfl)

private lemma dTo_eq_zero_of_isZero_XPrev {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (n : ℤ) (h : IsZero (K.X (n - 1))) :
    (K.sc n).f = 0 := by
  rw [sc_f_eq K (by simp : (ComplexShape.up ℤ).prev n = n - 1), h.eq_of_src (K.d (n - 1) n) 0,
    comp_zero]
  rfl

private noncomputable def homologyIsoOfZeroF {C : Type*} [Category* C] [Abelian C]
    {S₁ S₂ : ShortComplex C} (hf₁ : S₁.f = 0) (hf₂ : S₂.f = 0)
    (e₂ : S₁.X₂ ≅ S₂.X₂) (e₃ : S₁.X₃ ≅ S₂.X₃)
    (hg : S₁.g ≫ e₃.hom = e₂.hom ≫ S₂.g) : S₁.homology ≅ S₂.homology := by
  have hto₁ : S₁.toCycles = 0 := by
    rw [← cancel_mono S₁.iCycles, ShortComplex.toCycles_i, zero_comp, hf₁]
  have hto₂ : S₂.toCycles = 0 := by
    rw [← cancel_mono S₂.iCycles, ShortComplex.toCycles_i, zero_comp, hf₂]
  have h12 : (S₁.iCycles ≫ e₂.hom) ≫ S₂.g = 0 := by
    rw [Category.assoc, ← hg, ← Category.assoc, ShortComplex.iCycles_g, zero_comp]
  have h21 : (S₂.iCycles ≫ e₂.inv) ≫ S₁.g = 0 := by
    rw [← cancel_mono e₃.hom, zero_comp, Category.assoc, Category.assoc, hg,
      Iso.inv_hom_id_assoc, ShortComplex.iCycles_g]
  let φ : S₁.cycles ⟶ S₂.cycles := S₂.liftCycles (S₁.iCycles ≫ e₂.hom) h12
  let ψ : S₂.cycles ⟶ S₁.cycles := S₁.liftCycles (S₂.iCycles ≫ e₂.inv) h21
  have hφψ : φ ≫ ψ = 𝟙 S₁.cycles := by
    dsimp only [φ, ψ]
    rw [← cancel_mono S₁.iCycles, Category.id_comp, Category.assoc, ShortComplex.liftCycles_i,
      ← Category.assoc, ShortComplex.liftCycles_i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hψφ : ψ ≫ φ = 𝟙 S₂.cycles := by
    dsimp only [φ, ψ]
    rw [← cancel_mono S₂.iCycles, Category.id_comp, Category.assoc, ShortComplex.liftCycles_i,
      ← Category.assoc, ShortComplex.liftCycles_i, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let eCyc : S₁.cycles ≅ S₂.cycles := ⟨φ, ψ, hφψ, hψφ⟩
  let inv₁ : S₁.homology ⟶ S₁.cycles := S₁.descHomology (𝟙 S₁.cycles) (by rw [hto₁, zero_comp])
  let inv₂ : S₂.homology ⟶ S₂.cycles := S₂.descHomology (𝟙 S₂.cycles) (by rw [hto₂, zero_comp])
  have hπ₁ : S₁.homologyπ ≫ inv₁ = 𝟙 S₁.cycles := by
    dsimp only [inv₁]; exact S₁.π_descHomology (𝟙 S₁.cycles) _
  have h₁π : inv₁ ≫ S₁.homologyπ = 𝟙 S₁.homology := by
    rw [← cancel_epi S₁.homologyπ, Category.comp_id, ← Category.assoc, hπ₁, Category.id_comp]
  have hπ₂ : S₂.homologyπ ≫ inv₂ = 𝟙 S₂.cycles := by
    dsimp only [inv₂]; exact S₂.π_descHomology (𝟙 S₂.cycles) _
  have h₂π : inv₂ ≫ S₂.homologyπ = 𝟙 S₂.homology := by
    rw [← cancel_epi S₂.homologyπ, Category.comp_id, ← Category.assoc, hπ₂, Category.id_comp]
  exact ⟨inv₁, S₁.homologyπ, h₁π, hπ₁⟩ ≪≫ eCyc ≪≫ ⟨S₂.homologyπ, inv₂, hπ₂, h₂π⟩

/-- For a left-exact additive functor `G : B ⥤ C` and an injective resolution `J` of `Y : B`,
`G.map (J.ι.f 0)` induces an isomorphism `G.obj Y ≅ S.homology`. -/
private noncomputable def leftExact_iso_homology_zero {B C : Type*}
    [Category* B] [Abelian B] [Category* C] [Abelian C]
    (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    {Y : B} (J : InjectiveResolution Y)
    (S : ShortComplex C)
    (e₂ : S.X₂ ≅ G.obj (J.cocomplex.X 0))
    (e₃ : S.X₃ ≅ G.obj (J.cocomplex.X 1))
    (hf : S.f = 0)
    (hg : S.g ≫ e₃.hom = e₂.hom ≫ G.map (J.cocomplex.d 0 1)) :
    G.obj Y ≅ S.homology := by
  have hlim := Limits.isLimitOfPreserves G J.isLimitKernelFork
  have hcomp : (G.map (J.ι.f 0) ≫ e₂.inv) ≫ S.g = 0 := by
    rw [← cancel_mono e₃.hom, zero_comp, Category.assoc, Category.assoc, hg,
      Iso.inv_hom_id_assoc, ← G.map_comp, J.ι_f_zero_comp_complex_d, G.map_zero]
  let liftι : G.obj Y ⟶ S.cycles := S.liftCycles (G.map (J.ι.f 0) ≫ e₂.inv) hcomp
  have hcyc_g : (S.iCycles ≫ e₂.hom) ≫ G.map (J.cocomplex.d 0 1) = 0 := by
    rw [Category.assoc, ← hg, ← Category.assoc, ShortComplex.iCycles_g, zero_comp]
  let c : Cone (parallelPair (J.cocomplex.d 0 1) 0 ⋙ G) :=
    { pt := S.cycles
      π :=
        { app := fun j => match j with
            | WalkingParallelPair.zero => S.iCycles ≫ e₂.hom
            | WalkingParallelPair.one => 0
          naturality := by
            rintro (_ | _) (_ | _) g <;> cases g <;> simp [hcyc_g] } }
  let invCyc : S.cycles ⟶ G.obj Y := hlim.lift c
  have hfac0 : (G.mapCone J.kernelFork).π.app WalkingParallelPair.zero = G.map (J.ι.f 0) := rfl
  have hfac1 : (G.mapCone J.kernelFork).π.app WalkingParallelPair.one = 0 := by
    have hw := (G.mapCone J.kernelFork).w WalkingParallelPairHom.right
    simp only [Functor.mapCone_π_app, Functor.comp_map, parallelPair_map_right,
      G.map_zero, comp_zero] at hw
    exact hw.symm
  have hinv_fac : invCyc ≫ G.map (J.ι.f 0) = S.iCycles ≫ e₂.hom := by
    have h0 := hlim.fac c WalkingParallelPair.zero
    rw [hfac0] at h0
    exact h0
  have hli : liftι ≫ S.iCycles = G.map (J.ι.f 0) ≫ e₂.inv :=
    S.liftCycles_i (G.map (J.ι.f 0) ≫ e₂.inv) hcomp
  have hlift_inv : liftι ≫ invCyc = 𝟙 (G.obj Y) := by
    apply hlim.hom_ext
    rintro (_ | _)
    · change (liftι ≫ invCyc) ≫ (G.mapCone J.kernelFork).π.app WalkingParallelPair.zero =
        𝟙 (G.obj Y) ≫ (G.mapCone J.kernelFork).π.app WalkingParallelPair.zero
      rw [hfac0]
      exact (Category.assoc _ _ _).trans
        ((congrArg (liftι ≫ ·) hinv_fac).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ e₂.hom) hli).trans
              ((Category.assoc _ _ _).trans
                (by rw [Iso.inv_hom_id]; exact (Category.comp_id _).trans (Category.id_comp _).symm)))))
    · change (liftι ≫ invCyc) ≫ (G.mapCone J.kernelFork).π.app WalkingParallelPair.one =
        𝟙 (G.obj Y) ≫ (G.mapCone J.kernelFork).π.app WalkingParallelPair.one
      rw [hfac1]
      exact (comp_zero).trans (comp_zero).symm
  have hinv_lift : invCyc ≫ liftι = 𝟙 S.cycles := by
    rw [← cancel_mono S.iCycles, Category.id_comp]
    exact (Category.assoc _ _ _).trans
      ((congrArg (invCyc ≫ ·) hli).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e₂.inv) hinv_fac).trans
            ((Category.assoc _ _ _).trans
              (by rw [Iso.hom_inv_id, Category.comp_id])))))
  let eCyc : G.obj Y ≅ S.cycles := ⟨liftι, invCyc, hlift_inv, hinv_lift⟩
  have htoCyc : S.toCycles = 0 := by
    rw [← cancel_mono S.iCycles, ShortComplex.toCycles_i, zero_comp, hf]
  let invHom : S.homology ⟶ S.cycles := S.descHomology (𝟙 S.cycles) (by rw [htoCyc, zero_comp])
  have hπ_inv : S.homologyπ ≫ invHom = 𝟙 S.cycles := by
    dsimp only [invHom]; exact S.π_descHomology (𝟙 S.cycles) _
  have hinv_π : invHom ≫ S.homologyπ = 𝟙 S.homology := by
    rw [← cancel_epi S.homologyπ, Category.comp_id, ← Category.assoc, hπ_inv, Category.id_comp]
  exact eCyc.trans ⟨S.homologyπ, invHom, hπ_inv, hinv_π⟩

private structure RowScData {C : Type*} [Category* C] [Abelian C]
    (M' : FirstQuadBicomplex C) (p q : ℕ) where
  e₂ : ((M'.rowComplex p).sc (p + q)).X₂ ≅ M'.obj p q
  e₃ : ((M'.rowComplex p).sc (p + q)).X₃ ≅ M'.obj p (q + 1)
  he₂ : e₂.hom = eqToHom (by
    change M'.rowObj p (p + q) = M'.obj p q
    unfold FirstQuadBicomplex.rowObj
    rw [if_pos (by omega)]
    congr 1; omega)
  he₂_inv : e₂.inv = eqToHom (by
    change M'.obj p q = M'.rowObj p (p + q)
    unfold FirstQuadBicomplex.rowObj
    rw [if_pos (by omega)]
    congr 1; omega)
  hg : ((M'.rowComplex p).sc (p + q)).g ≫ e₃.hom = e₂.hom ≫ M'.d₂ p q
  hf0 : q = 0 → ((M'.rowComplex p).sc (p + q)).f = 0
  hfS : ∀ q', (hq : q = q' + 1) →
    ∃ (e₁ : ((M'.rowComplex p).sc (p + q)).X₁ ≅ M'.obj p q'),
      ((M'.rowComplex p).sc (p + q)).f ≫ e₂.hom =
        e₁.hom ≫ M'.d₂ p q' ≫ eqToHom (by rw [hq])

private noncomputable def rowScData {C : Type*} [Category* C] [Abelian C]
    (M' : FirstQuadBicomplex C) (p q : ℕ) : RowScData M' p q := by
  have h2 : M'.rowObj p ((p : ℤ) + q) = M'.obj p q := by
    unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; congr 1; omega
  have h3 : M'.rowObj p ((p : ℤ) + q + 1) = M'.obj p (q + 1) := by
    unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; congr 1; omega
  let e₂ : ((M'.rowComplex p).sc (p + q)).X₂ ≅ M'.obj p q := eqToIso h2
  let e₃ : ((M'.rowComplex p).sc (p + q)).X₃ ≅ M'.obj p (q + 1) :=
    (eqToIso (by dsimp [HomologicalComplex.sc]; exact congrArg (M'.rowComplex p).X (by simp))).trans
      ((eqToIso h3).trans (zsmulIso _ ((-1 : ℤ) ^ p) (neg_one_pow_sq p)))
  refine ⟨e₂, e₃, rfl, rfl, ?_, ?_, ?_⟩
  · have hg_eq : ((M'.rowComplex p).sc (p + q)).g ≫
        eqToHom (congrArg (M'.rowComplex p).X (by simp : (ComplexShape.up ℤ).next ((p : ℤ) + q) = (p : ℤ) + q + 1)) =
        (M'.rowComplex p).d ((p : ℤ) + q) ((p : ℤ) + q + 1) :=
      sc_g_eq (M'.rowComplex p) (by simp)
    dsimp only [e₂, e₃, eqToIso, Iso.trans, zsmulIso]
    rw [← Category.assoc, ← Category.assoc, hg_eq, FirstQuadBicomplex.rowComplex_d]
    unfold FirstQuadBicomplex.rowD
    rw [dif_pos (by omega : 0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ (p : ℤ) + q)]
    dsimp only [HomologicalComplex.sc, HomologicalComplex.sc']
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
      Category.comp_id, Int.toNat_natCast]
    erw [Preadditive.zsmul_comp]
    rw [smul_smul, neg_one_pow_sq, one_zsmul]
    have hq_eq : ((p : ℤ) + q - p).toNat = q := by omega
    have h_fin : ∀ {q' : ℕ} (hq' : q' = q)
        (eA : M'.rowObj p ((p : ℤ) + q) = M'.obj p q')
        (eB : M'.obj p (q' + 1) = M'.rowObj p ((p : ℤ) + q + 1)),
        (eqToHom eA ≫ M'.d₂ p q' ≫ eqToHom eB) ≫ eqToHom h3 =
          eqToHom h2 ≫ M'.d₂ p q := by
      rintro _ rfl _ _; simp [Category.assoc]
    exact h_fin hq_eq _ _
  · rintro rfl
    apply dTo_eq_zero_of_isZero_XPrev
    change IsZero (M'.rowObj p ((p : ℤ) + (0 : ℕ) - 1))
    unfold FirstQuadBicomplex.rowObj
    rw [if_neg (by omega)]
    exact isZero_zero C
  · intro q' hq
    have h1 : M'.rowObj p ((p : ℤ) + q - 1) = M'.obj p q' := by
      unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; congr 1; omega
    let e₁ : ((M'.rowComplex p).sc (p + q)).X₁ ≅ M'.obj p q' :=
      (eqToIso (by dsimp [HomologicalComplex.sc]; exact congrArg (M'.rowComplex p).X (by simp))).trans
        ((eqToIso h1).trans (zsmulIso _ ((-1 : ℤ) ^ p) (neg_one_pow_sq p)))
    refine ⟨e₁, ?_⟩
    have hf_eq := sc_f_eq (M'.rowComplex p) (by simp : (ComplexShape.up ℤ).prev ((p : ℤ) + q) = (p : ℤ) + q - 1)
    have hd_eq : (M'.rowComplex p).d ((p : ℤ) + q - 1) ((p : ℤ) + q) =
        M'.rowD p ((p : ℤ) + q - 1) ≫ eqToHom (by congr 1; omega) := by
      dsimp [FirstQuadBicomplex.rowComplex]
      rw [dif_pos (by omega)]
    rw [hf_eq, hd_eq]
    unfold FirstQuadBicomplex.rowD
    rw [dif_pos (by omega : 0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ (p : ℤ) + q - 1)]
    dsimp only [e₁, e₂, eqToIso, Iso.trans, zsmulIso, HomologicalComplex.sc, HomologicalComplex.sc']
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.assoc, Category.id_comp, Category.comp_id, Int.toNat_natCast, eqToHom_refl,
      eqToHom_trans_assoc, eqToHom_trans]
    erw [Preadditive.zsmul_comp]
    apply congrArg (fun f => ((-1 : ℤ) ^ p) • f)
    have hq'_eq : ((p : ℤ) + q - 1 - p).toNat = q' := by omega
    have h_fin' : ∀ {q₁ : ℕ} (hq₁ : q₁ = q')
        (A : C) (eA : A = M'.obj p q₁) (eB : M'.obj p (q₁ + 1) = M'.rowObj p ((p : ℤ) + q))
        (fA : A = M'.obj p q'),
        (eqToHom eA ≫ M'.d₂ p q₁ ≫ eqToHom eB) ≫ eqToHom h2 =
          eqToHom fA ≫ M'.d₂ p q' ≫ eqToHom (by rw [hq]) := by
      rintro _ rfl _ _ _ _; simp [Category.assoc]
    exact h_fin' hq'_eq _ _ _ _

/-- Generic lemma: if a family of isomorphisms `e p : C'.X p ≅ EC.E p (p + shift)`
intertwines `C'.d p (p + 1)` with `EC.d`, and `EC.E (-1) (shift - 1) = 0`,
then `(EC.diffShortComplex p (p + shift)).homology ≅ C'.homology p`. -/
private noncomputable def diffShortComplex_homology_iso {C : Type*} [Category* C] [Abelian C]
    (EC : ExactCouple C 0) (C' : CochainComplex C ℕ) (shift : ℤ)
    (e : ∀ p : ℕ, C'.X p ≅ EC.E p (p + shift))
    (hcomm : ∀ p : ℕ, (e p).hom ≫ EC.d p (p + shift) =
      C'.d p (p + 1) ≫ (e (p + 1)).hom ≫ eqToHom (by congr 1 <;> omega))
    (hzero : IsZero (EC.E (-1) (shift - 1))) (p : ℕ) :
    (EC.diffShortComplex p (p + shift)).homology ≅ C'.homology p := by
  cases p with
  | zero =>
    have hX1_EC : IsZero (EC.diffShortComplex 0 (0 + shift)).X₁ := by
      dsimp [ExactCouple.diffShortComplex]
      exact IsZero.of_iso hzero (eqToIso (by congr 1 <;> omega))
    have hf₁ : (EC.diffShortComplex 0 (0 + shift)).f = 0 := hX1_EC.eq_of_src _ _
    have hf₂ : (C'.sc 0).f = 0 := by
      dsimp [HomologicalComplex.sc, HomologicalComplex.sc']
      exact C'.shape _ 0 (by simp)
    have hnext0 : (ComplexShape.up ℕ).next 0 = 1 := by simp
    let e₂ : (EC.diffShortComplex 0 (0 + shift)).X₂ ≅ (C'.sc 0).X₂ := (e 0).symm
    let e₃ : (EC.diffShortComplex 0 (0 + shift)).X₃ ≅ (C'.sc 0).X₃ :=
      (eqToIso (by dsimp [ExactCouple.diffShortComplex]; congr 1 <;> omega)).trans
        ((e 1).symm.trans (eqToIso (by change C'.X 1 = C'.X ((ComplexShape.up ℕ).next 0); rw [hnext0] : C'.X 1 = (C'.sc 0).X₃)))
    apply homologyIsoOfZeroF hf₁ hf₂ e₂ e₃
    dsimp only [e₂, e₃, ExactCouple.diffShortComplex, Iso.trans, eqToIso, Iso.symm]
    have h0 : (e 0).hom ≫ EC.d 0 (0 + shift) =
        C'.d 0 1 ≫ (e 1).hom ≫ eqToHom (by congr 1 <;> omega) := by
      simpa using hcomm 0
    rw [← cancel_epi (e 0).hom, ← Category.assoc, ← Category.assoc, h0]
    simp only [Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [sc_g_eq_right C' hnext0]
    erw [Iso.hom_inv_id_assoc]
  | succ p' =>
    have hprev_eq : (ComplexShape.up ℕ).prev (p' + 1) = p' := by simp
    have hnext_eq : (ComplexShape.up ℕ).next (p' + 1) = p' + 2 := by simp
    let e₁_sc : (EC.diffShortComplex (p' + 1 : ℕ) ((p' + 1 : ℕ) + shift)).X₁ ≅ (C'.sc (p' + 1)).X₁ :=
      (eqToIso (by dsimp [ExactCouple.diffShortComplex]; congr 1 <;> omega)).trans
        ((e p').symm.trans (eqToIso (by change C'.X p' = C'.X ((ComplexShape.up ℕ).prev (p' + 1)); rw [hprev_eq] : C'.X p' = (C'.sc (p' + 1)).X₁)))
    let e₂_sc : (EC.diffShortComplex (p' + 1 : ℕ) ((p' + 1 : ℕ) + shift)).X₂ ≅ (C'.sc (p' + 1)).X₂ :=
      (e (p' + 1)).symm
    let e₃_sc : (EC.diffShortComplex (p' + 1 : ℕ) ((p' + 1 : ℕ) + shift)).X₃ ≅ (C'.sc (p' + 1)).X₃ :=
      (eqToIso (by dsimp [ExactCouple.diffShortComplex]; congr 1 <;> omega)).trans
        ((e (p' + 2)).symm.trans (eqToIso (by change C'.X (p' + 2) = C'.X ((ComplexShape.up ℕ).next (p' + 1)); rw [hnext_eq] : C'.X (p' + 2) = (C'.sc (p' + 1)).X₃)))
    apply ShortComplex.homologyMapIso
    refine ShortComplex.isoMk e₁_sc e₂_sc e₃_sc ?_ ?_
    · dsimp only [e₁_sc, e₂_sc, Iso.trans, eqToIso, Iso.symm]
      rw [Category.assoc, Category.assoc, sc_f_eq_left C' hprev_eq]
      rw [← cancel_epi (eqToHom (by dsimp [ExactCouple.diffShortComplex]; congr 1 <;> omega :
            EC.E p' (p' + shift) = (EC.diffShortComplex (p' + 1 : ℕ) ((p' + 1 : ℕ) + shift)).X₁)),
        ← cancel_epi (e p').hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.hom_inv_id_assoc]
      have hdIn_eq : eqToHom (by dsimp [ExactCouple.diffShortComplex]; congr 1 <;> omega :
            EC.E p' (p' + shift) = (EC.diffShortComplex (p' + 1 : ℕ) ((p' + 1 : ℕ) + shift)).X₁) ≫
          (EC.diffShortComplex (p' + 1 : ℕ) ((p' + 1 : ℕ) + shift)).f =
          EC.d p' (p' + shift) ≫ eqToHom (by congr 1 <;> omega) := by
        dsimp only [ExactCouple.diffShortComplex, ExactCouple.dIn]
        have hnat : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℤ} (ha : a₁ = a₂) (hb : b₁ = b₂)
            (hc₁ : a₂ + 1 + (0 : ℕ) = c₁) (hc₂ : b₂ + 1 = c₂),
            eqToHom (by rw [ha, hb]) ≫ EC.d a₂ b₂ ≫ eqToHom (by rw [hc₁, hc₂]) =
            EC.d a₁ b₁ ≫ eqToHom (by rw [ha, hb, hc₁, hc₂]) := by
          rintro _ _ _ _ _ _ rfl rfl rfl rfl; simp
        exact hnat (by omega) (by omega) (by omega) (by omega)
      erw [reassoc_of% hdIn_eq]
      rw [← Category.assoc (e p').hom, hcomm p', Category.assoc, Category.assoc]
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id, Category.comp_id,
        Iso.hom_inv_id_assoc]
    · dsimp only [e₂_sc, e₃_sc, ExactCouple.diffShortComplex, Iso.trans, eqToIso, Iso.symm]
      rw [sc_g_eq_right C' hnext_eq, ← cancel_epi (e (p' + 1)).hom]
      erw [Iso.hom_inv_id_assoc]
      rw [← Category.assoc, hcomm (p' + 1)]
      simp only [Category.assoc]
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]

/-- Cartan-Eilenberg first-quadrant bicomplex `G(IK^p q)`. -/
private noncomputable abbrev ceBicomplex {B C : Type*}
    [Category* B] [Abelian B] [EnoughInjectives B]
    [Category* C] [Abelian C]
    (K : CochainComplex B ℕ) (G : B ⥤ C) [G.Additive] : FirstQuadBicomplex C where
  obj p q := G.obj ((ceIKRes K q).cocomplex.X p)
  d₁ p q := G.map ((ceIKRes K q).cocomplex.d p (p + 1))
  d₂ p q := G.map (ceDH K p q)
  d₁_comp_d₁ p q := by rw [← G.map_comp, (ceIKRes K q).cocomplex.d_comp_d, G.map_zero]
  d₂_comp_d₂ p q := by rw [← G.map_comp, ceDH_comp_ceDH, G.map_zero]
  comm p q := by rw [← G.map_comp, ← G.map_comp, ceDV_comp_ceDH]

private noncomputable def ceE1Iso {B C : Type*}
    [Category* B] [Abelian B] [EnoughInjectives B]
    [Category* C] [Abelian C]
    (K : CochainComplex B ℕ) (G : B ⥤ C) [G.Additive] (p q : ℕ) :
    G.obj ((ceIHRes K q).cocomplex.X p) ≅ (ceBicomplex K G).exactCouple.E p (p + q) :=
  let d := rowScData (ceBicomplex K G) p q
  ceRowHomologyIso K G p q (((ceBicomplex K G).rowComplex p).sc (p + q))
    d.e₂ d.e₃ d.hg d.hf0 d.hfS

private lemma rowD₁_eq {C : Type*} [Category* C] [Abelian C]
    (M : FirstQuadBicomplex C) (p q : ℕ) :
    M.rowD₁ p (p + q) =
      eqToHom (by unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; simp [Int.toNat_natCast] :
        M.rowObj p (p + q) = M.obj p q) ≫
      M.d₁ p q ≫
      eqToHom (by
        unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]
        have hp1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
        have hq1 : ((p : ℤ) + q + 1 - (p + 1)).toNat = q := by omega
        rw [hp1, hq1] :
        M.obj (p + 1) q = M.rowObj ((p : ℤ) + 1) ((p : ℤ) + q + 1)) := by
  unfold FirstQuadBicomplex.rowD₁
  rw [dif_pos (by omega : 0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ (p : ℤ) + q)]
  have hp : (p : ℤ).toNat = p := Int.toNat_natCast p
  have hq : ((p : ℤ) + q - p).toNat = q := by omega
  have hnat : ∀ {p' q' : ℕ} (hp' : p' = p) (hq' : q' = q),
      eqToHom (by rw [hp', hq']; unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; simp [Int.toNat_natCast] :
        M.rowObj p (p + q) = M.obj p' q') ≫
        M.d₁ p' q' ≫
        eqToHom (by
          rw [hp', hq']
          unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]
          have hp1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
          have hq1 : ((p : ℤ) + q + 1 - (p + 1)).toNat = q := by omega
          rw [hp1, hq1] :
        M.obj (p' + 1) q' = M.rowObj ((p : ℤ) + 1) ((p : ℤ) + q + 1)) =
      eqToHom (by unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; simp [Int.toNat_natCast] :
        M.rowObj p (p + q) = M.obj p q) ≫
      M.d₁ p q ≫
      eqToHom (by
        unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]
        have hp1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
        have hq1 : ((p : ℤ) + q + 1 - (p + 1)).toNat = q := by omega
        rw [hp1, hq1] :
        M.obj (p + 1) q = M.rowObj ((p : ℤ) + 1) ((p : ℤ) + q + 1)) := by
    rintro _ _ rfl rfl; rfl
  exact hnat hp hq

private lemma rowD₁_diag {C : Type*} [Category* C] [Abelian C]
    (M : FirstQuadBicomplex C) (p : ℕ) :
    M.rowD₁ p p =
      eqToHom (by unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; simp [Int.toNat_natCast] :
        M.rowObj p p = M.obj p 0) ≫
      M.d₁ p 0 ≫
      eqToHom (by
        unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]
        have hp1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
        have hq1 : ((p : ℤ) + 1 - (p + 1)).toNat = 0 := by omega
        rw [hp1, hq1] :
        M.obj (p + 1) 0 = M.rowObj ((p : ℤ) + 1) ((p : ℤ) + 1)) := by
  unfold FirstQuadBicomplex.rowD₁
  rw [dif_pos (by omega : 0 ≤ (p : ℤ) ∧ (p : ℤ) ≤ p)]
  have hp : (p : ℤ).toNat = p := Int.toNat_natCast p
  have hq : ((p : ℤ) - p).toNat = 0 := by omega
  have hnat : ∀ {p' q' : ℕ} (hp' : p' = p) (hq' : q' = 0),
      eqToHom (by rw [hp', hq']; unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; simp [Int.toNat_natCast] :
        M.rowObj p p = M.obj p' q') ≫
        M.d₁ p' q' ≫
        eqToHom (by
          rw [hp', hq']
          unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]
          have hp1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
          have hq1 : ((p : ℤ) + 1 - (p + 1)).toNat = 0 := by omega
          rw [hp1, hq1] :
        M.obj (p' + 1) q' = M.rowObj ((p : ℤ) + 1) ((p : ℤ) + 1)) =
      eqToHom (by unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; simp [Int.toNat_natCast] :
        M.rowObj p p = M.obj p 0) ≫
      M.d₁ p 0 ≫
      eqToHom (by
        unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]
        have hp1 : ((p : ℤ) + 1).toNat = p + 1 := by omega
        have hq1 : ((p : ℤ) + 1 - (p + 1)).toNat = 0 := by omega
        rw [hp1, hq1] :
        M.obj (p + 1) 0 = M.rowObj ((p : ℤ) + 1) ((p : ℤ) + 1)) := by
    rintro _ _ rfl rfl; rfl
  exact hnat hp hq

private lemma ceE1Iso_comm {B C : Type*}
    [Category* B] [Abelian B] [EnoughInjectives B]
    [Category* C] [Abelian C]
    (K : CochainComplex B ℕ) (G : B ⥤ C) [G.Additive] (p q : ℕ) :
    (ceE1Iso K G p q).hom ≫ (ceBicomplex K G).exactCouple.d p (p + q) =
      G.map ((ceIHRes K q).cocomplex.d p (p + 1)) ≫ (ceE1Iso K G (p + 1) q).hom ≫
        eqToHom (by congr 1 <;> omega) := by
  let M := ceBicomplex K G
  let d := rowScData M p q
  let d' := rowScData M (p + 1) q
  have hhom : (ceE1Iso K G p q).hom =
      (M.rowComplex p).liftCycles (G.map (ceInclIH K p q) ≫ d.e₂.inv) (p + q + 1) (by simp) (by
        have hcomp : (G.map (ceInclIH K p q) ≫ d.e₂.inv) ≫ ((M.rowComplex p).sc (p + q)).g = 0 := by
          rw [← cancel_mono d.e₃.hom, zero_comp, Category.assoc, Category.assoc, d.hg,
            Iso.inv_hom_id_assoc, ← G.map_comp, ceInclIH_comp_ceDH, G.map_zero]
        have hsg := sc_g_eq (M.rowComplex p) (by simp : (ComplexShape.up ℤ).next ((p : ℤ) + q) = (p : ℤ) + q + 1)
        calc (G.map (ceInclIH K p q) ≫ d.e₂.inv) ≫ (M.rowComplex p).d ((p : ℤ) + q) ((p : ℤ) + q + 1)
            = (G.map (ceInclIH K p q) ≫ d.e₂.inv) ≫ ((M.rowComplex p).sc (p + q)).g ≫ eqToHom _ := by rw [← hsg]
          _ = ((G.map (ceInclIH K p q) ≫ d.e₂.inv) ≫ ((M.rowComplex p).sc (p + q)).g) ≫ eqToHom _ := (Category.assoc _ _ _).symm
          _ = 0 := by rw [hcomp, zero_comp]
        ) ≫
        (M.rowComplex p).homologyπ (p + q) := by
    dsimp only [ceE1Iso, ceRowHomologyIso, HomologicalComplex.liftCycles, HomologicalComplex.homologyπ]
    congr 1
  rw [hhom]
  erw [Category.assoc, M.exactCouple_d_eq p (p + q)]
  rw [← cancel_mono (eqToHom (by congr 1 <;> omega : M.exactCouple.E ((p : ℤ) + 1 + (0 : ℕ)) ((p : ℤ) + q + 1) =
        M.exactCouple.E (p + 1 : ℕ) ((p + 1 : ℕ) + q)) ≫ (ceE1Iso K G (p + 1) q).inv)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id, Category.comp_id]
  have hshift : (p : ℤ) + q + 1 = ((p + 1 : ℕ) : ℤ) + q := by omega
  have hp1 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
  have hnat_π : ∀ {r a : ℤ} (hr : r = ((p + 1 : ℕ) : ℤ)) (ha : a = ((p + 1 : ℕ) : ℤ) + q)
      (y : G.obj ((ceIHRes K q).cocomplex.X p) ⟶ (M.rowComplex r).X a)
      (hy : y ≫ (M.rowComplex r).d a (a + 1) = 0),
      (M.rowComplex r).liftCycles y (a + 1) (by simp) hy ≫
        (M.rowComplex r).homologyπ a ≫
        eqToHom (by subst hr; subst ha; rfl : (M.rowComplex r).homology a = M.exactCouple.E (p + 1 : ℕ) ((p + 1 : ℕ) + q)) ≫
        (ceE1Iso K G (p + 1) q).inv =
      y ≫ eqToHom (by subst hr; subst ha; rfl : (M.rowComplex r).X a = ((M.rowComplex (p + 1 : ℕ)).sc ((p + 1 : ℕ) + q)).X₂) ≫
        d'.e₂.hom ≫ G.map (ceProjIH K (p + 1) q) := by
    rintro _ _ rfl rfl y hy
    dsimp only [M, ceE1Iso, ceRowHomologyIso, FirstQuadBicomplex.exactCouple]
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    erw [Category.id_comp, ShortComplex.π_descHomology]
    have hli : (M.rowComplex (p + 1 : ℕ)).liftCycles y (((p + 1 : ℕ) : ℤ) + q + 1) (by simp) hy ≫
        (M.rowComplex (p + 1 : ℕ)).iCycles ((p + 1 : ℕ) + q) = y :=
      HomologicalComplex.liftCycles_i _ _ _ _ _
    erw [← Category.assoc, hli, eqToHom_refl, Category.id_comp]
    rfl
  have h_e1_step : ((G.map (ceInclIH K p q) ≫ d.e₂.inv) ≫ M.rowD₁ p (p + q)) ≫
      eqToHom (by rw [hp1, hshift]; rfl :
        (M.rowComplex ((p : ℤ) + 1)).X ((p : ℤ) + q + 1) =
          ((M.rowComplex (p + 1 : ℕ)).sc ((p + 1 : ℕ) + q)).X₂) ≫
      d'.e₂.hom ≫ G.map (ceProjIH K (p + 1) q) =
    G.map ((ceIHRes K q).cocomplex.d p (p + 1)) := by
    erw [d.he₂_inv, d'.he₂, rowD₁_eq M p q]
    have h_clean : ∀ {X₁ X₂ Y₁ Y₂ Y₃ : C}
        (e₁ : X₁ = X₂) (e₂ : X₂ = X₁)
        (e₃ : Y₁ = Y₂) (e₄ : Y₂ = Y₃) (e₅ : Y₃ = Y₁)
        (f : G.obj ((ceIHRes K q).cocomplex.X p) ⟶ X₁)
        (g : X₁ ⟶ Y₁) (h : Y₁ ⟶ G.obj ((ceIHRes K q).cocomplex.X (p + 1))),
        ((f ≫ eqToHom e₁) ≫ eqToHom e₂ ≫ g ≫ eqToHom e₃) ≫
          eqToHom e₄ ≫ eqToHom e₅ ≫ h = f ≫ g ≫ h := by
      rintro _ _ _ _ _ rfl _ rfl rfl _ f g h; simp
    have hM1 : M.d₁ p q = G.map ((ceIKRes K q).cocomplex.d p (p + 1)) := rfl
    refine (h_clean _ _ _ _ _ _ _ _).trans ?_
    rw [hM1, ← G.map_comp, ← G.map_comp, ceInclIH_comp_dV_comp_ceProjIH]
  exact (hnat_π hp1 hshift _ _).trans h_e1_step

private lemma transpose_acyclic {A B C : Type*}
    [Category* A] [Abelian A] [EnoughInjectives A]
    [Category* B] [Abelian B] [EnoughInjectives B]
    [Category* C] [Abelian C]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (hF : ∀ (I : A) [Injective I] (q : ℕ), 0 < q → IsZero ((G.rightDerived q).obj (F.obj I)))
    {X : A} (I : InjectiveResolution X) :
    let K := (F.mapHomologicalComplex _).obj I.cocomplex
    ∀ p' n' : ℤ, p' ≠ n' → IsZero ((ceBicomplex K G).transpose.exactCouple.E p' n') := by
  intro K p' n' hne
  let N := (ceBicomplex K G).transpose
  by_cases hrange : 0 ≤ p' ∧ p' ≤ n'
  · let q : ℕ := p'.toNat
    let p : ℕ := (n' - p').toNat
    have hp_pos : 0 < p := by omega
    have hqp : (q : ℤ) + p = n' := by omega
    have hq_eq : (q : ℤ) = p' := Int.toNat_of_nonneg hrange.1
    have hiso_obj : N.exactCouple.E p' n' ≅ (N.rowComplex q).homology ((q : ℤ) + p) :=
      eqToIso (by dsimp [FirstQuadBicomplex.exactCouple]; rw [hqp, hq_eq])
    let d := rowScData N q p
    let C_IK := (G.mapHomologicalComplex _).obj (ceIKRes K q).cocomplex
    have hprev_eq : (ComplexShape.up ℕ).prev p = p - 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨p'', hp''⟩
      simp [hp'']
    have hnext_eq : (ComplexShape.up ℕ).next p = p + 1 := by simp
    obtain ⟨e₁, he₁⟩ := d.hfS (p - 1) (by omega)
    have hsc_iso : ((N.rowComplex q).sc ((q : ℤ) + p)) ≅ C_IK.sc p := by
      refine ShortComplex.isoMk
        (e₁.trans (eqToIso (by change C_IK.X (p - 1) = C_IK.X ((ComplexShape.up ℕ).prev p); rw [hprev_eq] : C_IK.X (p - 1) = (C_IK.sc p).X₁)))
        d.e₂
        (d.e₃.trans (eqToIso (by change C_IK.X (p + 1) = C_IK.X ((ComplexShape.up ℕ).next p); rw [hnext_eq] : C_IK.X (p + 1) = (C_IK.sc p).X₃))) ?_ ?_
      · dsimp only [Iso.trans, eqToIso]
        rw [Category.assoc]
        erw [sc_f_eq_left C_IK hprev_eq]
        erw [he₁]
        apply congrArg (e₁.hom ≫ ·)
        have hnat : ∀ {a b : ℕ} (hab : a + 1 = b),
            N.d₂ q a ≫ eqToHom (by rw [hab] : N.obj q (a + 1) = N.obj q b) = C_IK.d a b := by
          rintro a _ rfl; simp [N, C_IK]
        exact (hnat (by omega)).symm
      · dsimp only [Iso.trans, eqToIso]
        rw [← Category.assoc, d.hg, Category.assoc, sc_g_eq_right C_IK hnext_eq]
        rfl
    have hH_iso : N.exactCouple.E p' n' ≅ (G.rightDerived p).obj (F.obj (I.cocomplex.X q)) :=
      hiso_obj.trans ((ShortComplex.homologyMapIso hsc_iso).trans
        ((ceIKRes K q).isoRightDerivedObj G p).symm)
    have := I.injective q
    exact IsZero.of_iso (hF (I.cocomplex.X q) p hp_pos) hH_iso
  · have hX : IsZero ((N.rowComplex p').X n') := by
      change IsZero (N.rowObj p' n')
      unfold FirstQuadBicomplex.rowObj
      rw [if_neg hrange]
      exact isZero_zero C
    exact ShortComplex.isZero_homology_of_isZero_X₂ ((N.rowComplex p').sc n') hX

private noncomputable def ceGKIso {B C : Type*}
    [Category* B] [Abelian B] [EnoughInjectives B]
    [Category* C] [Abelian C]
    (K : CochainComplex B ℕ) (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] (q : ℕ) :
    G.obj (K.X q) ≅ (ceBicomplex K G).transpose.exactCouple.E q q :=
  let N := (ceBicomplex K G).transpose
  let d := rowScData N q 0
  (leftExact_iso_homology_zero G (ceIKRes K q) ((N.rowComplex q).sc ((q : ℤ) + (0 : ℕ)))
    d.e₂ d.e₃ (d.hf0 rfl) d.hg).trans
    (homologyEqIso (N.rowComplex q) (by omega : ((q : ℤ) + (0 : ℕ)) = q))

private lemma ceGKIso_comm {B C : Type*}
    [Category* B] [Abelian B] [EnoughInjectives B]
    [Category* C] [Abelian C]
    (K : CochainComplex B ℕ) (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] (q : ℕ) :
    (ceGKIso K G q).hom ≫ (ceBicomplex K G).transpose.exactCouple.d q q =
      G.map (K.d q (q + 1)) ≫ (ceGKIso K G (q + 1)).hom ≫ eqToHom (by congr 1 <;> omega) := by
  let N := (ceBicomplex K G).transpose
  have hhom : ∀ r : ℕ, (ceGKIso K G r).hom =
      (N.rowComplex r).liftCycles (G.map ((ceIKRes K r).ι.f 0) ≫ eqToHom (by
        change N.obj r 0 = N.rowObj r r
        unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; congr 1; omega)) (r + 1) (by simp) (by
          rw [FirstQuadBicomplex.rowComplex_d]
          unfold FirstQuadBicomplex.rowD
          rw [dif_pos (by omega : 0 ≤ (r : ℤ) ∧ (r : ℤ) ≤ r)]
          simp only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, eqToHom_trans_assoc]
          have hr_eq : (r : ℤ).toNat = r := Int.toNat_natCast r
          have h0_eq : ((r : ℤ) - r).toNat = 0 := by omega
          have hnat : ∀ {r' z : ℕ} (hr' : r = r') (hz : 0 = z),
              G.map ((ceIKRes K r).ι.f 0) ≫
                eqToHom (by rw [hr', hz] : N.obj r 0 = N.obj r' z) ≫ N.d₂ r' z = 0 := by
            rintro _ _ rfl rfl
            change G.map ((ceIKRes K r).ι.f 0) ≫ 𝟙 _ ≫ G.map ((ceIKRes K r).cocomplex.d 0 1) = 0
            rw [Category.id_comp, ← G.map_comp, InjectiveResolution.ι_f_zero_comp_complex_d, G.map_zero]
          rw [reassoc_of% (hnat hr_eq.symm h0_eq.symm), zero_comp, smul_zero]) ≫
        (N.rowComplex r).homologyπ r := by
    intro r
    let dr := rowScData N r 0
    have hr0 : (r : ℤ) + (0 : ℕ) = r := by simp
    dsimp only [ceGKIso, leftExact_iso_homology_zero, Iso.trans, eqToIso]
    have hnat_lift : ∀ {a b : ℤ} (hab : a = b) (x : G.obj (K.X r) ⟶ (N.rowComplex r).X a)
        (hx : x ≫ (N.rowComplex r).d a (a + 1) = 0),
        ((N.rowComplex r).liftCycles x (a + 1) (by simp) hx ≫
          (N.rowComplex r).homologyπ a) ≫ (homologyEqIso (N.rowComplex r) hab).hom =
        (N.rowComplex r).liftCycles (x ≫ eqToHom (by rw [hab])) (b + 1) (by simp) (by subst hab; simpa using hx) ≫
          (N.rowComplex r).homologyπ b := by
      rintro a _ rfl x hx
      simp only [homologyEqIso, eqToIso_refl, Iso.refl_hom, eqToHom_refl, Category.comp_id]
    have h1 := hnat_lift hr0 (G.map ((ceIKRes K r).ι.f 0) ≫ dr.e₂.inv) (by
      have hcomp : (G.map ((ceIKRes K r).ι.f 0) ≫ dr.e₂.inv) ≫ ((N.rowComplex r).sc ((r : ℤ) + (0 : ℕ))).g = 0 := by
        rw [← cancel_mono dr.e₃.hom, zero_comp, Category.assoc, Category.assoc, dr.hg,
          Iso.inv_hom_id_assoc]
        change G.map ((ceIKRes K r).ι.f 0) ≫ G.map ((ceIKRes K r).cocomplex.d 0 1) = 0
        rw [← G.map_comp, InjectiveResolution.ι_f_zero_comp_complex_d, G.map_zero]
      have hsg := sc_g_eq (N.rowComplex r) (by simp : (ComplexShape.up ℤ).next ((r : ℤ) + (0 : ℕ)) = (r : ℤ) + (0 : ℕ) + 1)
      calc (G.map ((ceIKRes K r).ι.f 0) ≫ dr.e₂.inv) ≫ (N.rowComplex r).d ((r : ℤ) + (0 : ℕ)) ((r : ℤ) + (0 : ℕ) + 1)
          = (G.map ((ceIKRes K r).ι.f 0) ≫ dr.e₂.inv) ≫ ((N.rowComplex r).sc ((r : ℤ) + (0 : ℕ))).g ≫ eqToHom _ := by rw [← hsg]
        _ = ((G.map ((ceIKRes K r).ι.f 0) ≫ dr.e₂.inv) ≫ ((N.rowComplex r).sc ((r : ℤ) + (0 : ℕ))).g) ≫ eqToHom _ := (Category.assoc _ _ _).symm
        _ = 0 := by rw [hcomp, zero_comp])
    refine h1.trans ?_
    apply congrArg (· ≫ (N.rowComplex r).homologyπ r)
    apply (cancel_mono ((N.rowComplex r).iCycles r)).mp
    erw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, Category.assoc]
    apply congrArg (G.map ((ceIKRes K r).ι.f 0) ≫ ·)
    erw [dr.he₂_inv, eqToHom_trans]
  rw [hhom q]
  erw [Category.assoc, N.exactCouple_d_eq q q]
  rw [hhom (q + 1)]
  have hstep : ∀ {a : ℤ} (ha : a = ((q + 1 : ℕ) : ℤ))
      (x : G.obj (K.X q) ⟶ (N.rowComplex a).X a) (hx : x ≫ (N.rowComplex a).d a (a + 1) = 0)
      (y : G.obj (K.X q) ⟶ (N.rowComplex ((q + 1 : ℕ) : ℤ)).X ((q + 1 : ℕ) : ℤ))
      (hy : y ≫ (N.rowComplex ((q + 1 : ℕ) : ℤ)).d ((q + 1 : ℕ) : ℤ) (((q + 1 : ℕ) : ℤ) + 1) = 0),
      x ≫ eqToHom (by subst ha; rfl) = y →
      (N.rowComplex a).liftCycles x (a + 1) (by simp) hx ≫
        (N.rowComplex a).homologyπ a ≫
        eqToHom (by subst ha; rfl : (N.rowComplex a).homology a = (N.rowComplex ((q + 1 : ℕ) : ℤ)).homology ((q + 1 : ℕ) : ℤ)) =
      (N.rowComplex ((q + 1 : ℕ) : ℤ)).liftCycles y (((q + 1 : ℕ) : ℤ) + 1) (by simp) hy ≫
        (N.rowComplex ((q + 1 : ℕ) : ℤ)).homologyπ ((q + 1 : ℕ) : ℤ) := by
    rintro _ rfl x hx y hy hxy
    simp only [eqToHom_refl, Category.comp_id] at hxy ⊢
    subst hxy; rfl
  have hq1 : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) := by omega
  let eq0 : N.obj (q + 1) 0 = N.rowObj (q + 1) (q + 1) := by
    unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; congr 1; omega
  have h0_cyc : (G.map ((ceIKRes K (q + 1)).ι.f 0) ≫ eqToHom eq0) ≫
      (N.rowComplex (q + 1 : ℕ)).d (q + 1 : ℕ) ((q + 1 : ℕ) + 1) = 0 := by
    rw [FirstQuadBicomplex.rowComplex_d]
    unfold FirstQuadBicomplex.rowD
    rw [dif_pos (by omega : 0 ≤ ((q + 1 : ℕ) : ℤ) ∧ ((q + 1 : ℕ) : ℤ) ≤ ((q + 1 : ℕ) : ℤ))]
    simp only [Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, eqToHom_trans_assoc]
    have hr_eq : ((q + 1 : ℕ) : ℤ).toNat = q + 1 := Int.toNat_natCast (q + 1)
    have h0_eq : (((q + 1 : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    have hnat : ∀ {r' z : ℕ} (hr' : q + 1 = r') (hz : 0 = z),
        G.map ((ceIKRes K (q + 1)).ι.f 0) ≫
          eqToHom (by rw [hr', hz] : N.obj (q + 1) 0 = N.obj r' z) ≫ N.d₂ r' z = 0 := by
      rintro _ _ rfl rfl
      change G.map ((ceIKRes K (q + 1)).ι.f 0) ≫ 𝟙 _ ≫ G.map ((ceIKRes K (q + 1)).cocomplex.d 0 1) = 0
      rw [Category.id_comp, ← G.map_comp, InjectiveResolution.ι_f_zero_comp_complex_d, G.map_zero]
    rw [reassoc_of% (hnat hr_eq.symm h0_eq.symm), zero_comp, smul_zero]
  have h0_cyc' : (G.map (K.d q (q + 1)) ≫ G.map ((ceIKRes K (q + 1)).ι.f 0) ≫ eqToHom eq0) ≫
      (N.rowComplex (q + 1 : ℕ)).d (q + 1 : ℕ) ((q + 1 : ℕ) + 1) = 0 := by
    erw [Category.assoc, h0_cyc, comp_zero]
  let eqA : N.obj q 0 = N.rowObj q q := by
    unfold FirstQuadBicomplex.rowObj; rw [if_pos (by omega)]; congr 1; omega
  let eqB : N.rowObj ((q : ℤ) + 1) ((q : ℤ) + 1) = (N.rowComplex (q + 1 : ℕ)).X (q + 1 : ℕ) := by
    rw [hq1]
  have hxy : ((G.map ((ceIKRes K q).ι.f 0) ≫ eqToHom eqA) ≫ N.rowD₁ q q) ≫ eqToHom eqB =
      G.map (K.d q (q + 1)) ≫ G.map ((ceIKRes K (q + 1)).ι.f 0) ≫ eqToHom eq0 := by
    have h_assoc : ∀ (f : G.obj (K.X q) ⟶ N.obj q 0)
        (eA : N.obj q 0 = N.rowObj q q)
        (eB : N.rowObj ((q : ℤ) + 1) ((q : ℤ) + 1) = (N.rowComplex (q + 1 : ℕ)).X (q + 1 : ℕ)),
        ((f ≫ eqToHom eA) ≫ N.rowD₁ q q) ≫ eqToHom eB =
          f ≫ G.map (ceDH K 0 q) ≫ eqToHom eq0 := by
      intro f eA eB
      rw [rowD₁_diag N q]
      have h_clean_diag : ∀ {X₁ X₂ Y₁ Y₂ Y₃ : C}
          (e₁ : X₁ = X₂) (e₂ : X₂ = X₁)
          (e₃ : Y₁ = Y₂) (e₄ : Y₂ = Y₃) (e₅ : Y₁ = Y₃)
          (f' : G.obj (K.X q) ⟶ X₁) (g' : X₁ ⟶ Y₁),
          ((f' ≫ eqToHom e₁) ≫ eqToHom e₂ ≫ g' ≫ eqToHom e₃) ≫ eqToHom e₄ =
            f' ≫ g' ≫ eqToHom e₅ := by
        rintro _ _ _ _ _ rfl _ rfl rfl _; simp [Category.assoc]
      exact h_clean_diag eA _ _ eB eq0 f (N.d₁ q 0)
    have hι : G.map ((ceIKRes K q).ι.f 0 : K.X q ⟶ _) ≫ G.map (ceDH K 0 q) =
        G.map (K.d q (q + 1)) ≫ G.map ((ceIKRes K (q + 1)).ι.f 0 : K.X (q + 1) ⟶ _) :=
      (G.map_comp ((ceIKRes K q).ι.f 0 : K.X q ⟶ _) (ceDH K 0 q)).symm.trans
        ((congrArg G.map (ce_ι_comp_ceDH K q).symm).trans
          (G.map_comp (K.d q (q + 1)) ((ceIKRes K (q + 1)).ι.f 0 : K.X (q + 1) ⟶ _)))
    let f0 : G.obj (K.X q) ⟶ N.obj q 0 := G.map ((ceIKRes K q).ι.f 0 : K.X q ⟶ _)
    have h1 : ((f0 ≫ eqToHom eqA) ≫ N.rowD₁ q q) ≫ eqToHom eqB = f0 ≫ G.map (ceDH K 0 q) ≫ eqToHom eq0 :=
      h_assoc f0 eqA eqB
    have h2 : f0 ≫ G.map (ceDH K 0 q) ≫ eqToHom eq0 =
        G.map (K.d q (q + 1)) ≫ G.map ((ceIKRes K (q + 1)).ι.f 0 : K.X (q + 1) ⟶ _) ≫ eqToHom eq0 :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom eq0) hι)).trans
        (Category.assoc _ _ _)
    exact h1.trans h2
  have hx_cyc : ((G.map ((ceIKRes K q).ι.f 0) ≫ eqToHom eqA) ≫ N.rowD₁ q q) ≫
      (N.rowComplex ((q : ℤ) + 1)).d ((q : ℤ) + 1) ((q : ℤ) + 1 + 1) = 0 := by
    have hnat_d : ∀ {a : ℤ} (ha : a = (q + 1 : ℕ))
        (f : G.obj (K.X q) ⟶ (N.rowComplex a).X a) (g : G.obj (K.X q) ⟶ (N.rowComplex (q + 1 : ℕ)).X (q + 1 : ℕ)),
        f ≫ eqToHom (by subst ha; rfl) = g →
        g ≫ (N.rowComplex (q + 1 : ℕ)).d (q + 1 : ℕ) ((q + 1 : ℕ) + 1) = 0 →
        f ≫ (N.rowComplex a).d a (a + 1) = 0 := by
      rintro _ rfl f g hfg hg0
      simp only [eqToHom_refl, Category.comp_id] at hfg
      subst hfg; exact hg0
    exact hnat_d hq1 _ _ hxy h0_cyc'
  have hq_lhs := hstep hq1
    ((G.map ((ceIKRes K q).ι.f 0) ≫ eqToHom eqA) ≫ N.rowD₁ q q) hx_cyc
    (G.map (K.d q (q + 1)) ≫ G.map ((ceIKRes K (q + 1)).ι.f 0) ≫ eqToHom eq0)
    h0_cyc' hxy
  have hq_rhs : (N.rowComplex (q + 1 : ℕ)).liftCycles
        (G.map (K.d q (q + 1)) ≫ G.map ((ceIKRes K (q + 1)).ι.f 0) ≫ eqToHom eq0)
        ((q + 1 : ℕ) + 1) (by simp) h0_cyc' ≫
      (N.rowComplex (q + 1 : ℕ)).homologyπ (q + 1 : ℕ) =
    G.map (K.d q (q + 1)) ≫
      ((N.rowComplex (q + 1 : ℕ)).liftCycles (G.map ((ceIKRes K (q + 1)).ι.f 0) ≫ eqToHom eq0)
          ((q + 1 : ℕ) + 1) (by simp) h0_cyc ≫
        (N.rowComplex (q + 1 : ℕ)).homologyπ (q + 1 : ℕ)) := by
    conv_rhs => rw [← Category.assoc]
    apply congrArg (· ≫ (N.rowComplex (q + 1 : ℕ)).homologyπ (q + 1 : ℕ))
    apply (cancel_mono ((N.rowComplex (q + 1 : ℕ)).iCycles (q + 1 : ℕ))).mp
    rw [Category.assoc]
    erw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
  rw [← cancel_mono (eqToHom (by congr 1 <;> omega :
      N.exactCouple.E ((q : ℤ) + 1 + (0 : ℕ)) ((q : ℤ) + 1) =
      N.exactCouple.E (q + 1 : ℕ) (q + 1 : ℕ)))]
  simp only [Category.assoc, eqToHom_refl, Category.comp_id]
  exact (hq_lhs.trans hq_rhs).trans (by erw [Category.comp_id]; rfl)

/-- Part 3: Convergence of the Grothendieck spectral sequence via exact couples. -/
theorem part3_proof :
    ∀ (A : Type*) [Category* A] [Abelian A] [EnoughInjectives A]
      (B : Type*) [Category* B] [Abelian B] [EnoughInjectives B]
      (C : Type*) [Category* C] [Abelian C]
      (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
      (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G],
      (∀ (I : A) [Injective I] (q : ℕ), 0 < q →
        IsZero ((G.rightDerived q).obj (F.obj I))) →
      ∀ X : A,
        ∃ (EC : ExactCouple C 0) (seq : ∀ r : ℕ, ExactCouple C r),
          seq 0 = EC ∧
          (∀ r : ℕ, (seq r).IsDerivedCouple (seq (r + 1))) ∧
          EC.IsFirstQuadrantBounded ∧
          (∀ n : ℕ, Nonempty (EC.D 0 n ≅ ((F ⋙ G).rightDerived n).obj X)) ∧
          (∀ p q : ℕ,
            Nonempty ((seq 1).E p (p + q) ≅
              (G.rightDerived p).obj ((F.rightDerived q).obj X))) ∧
          (∀ (n p r : ℕ), max p (n + 1 - p) ≤ r →
            Nonempty ((seq r).E p n ≅ (seq (r + 1)).E p n)) ∧
          (∀ n : ℕ,
            Nonempty (Limits.image (EC.iterI 0 0 n) ≅ ((F ⋙ G).rightDerived n).obj X) ∧
            IsZero (Limits.image (EC.iterI 0 (n + 1) n))) ∧
          (∀ (n p : ℕ), p ≤ n → ∀ r : ℕ, max p (n + 1 - p) ≤ r →
            Nonempty (Limits.cokernel (EC.filtrationIncl p n) ≅ (seq r).E p n)) := by
  intro A _ _ _ B _ _ _ C _ _ F _ _ G _ _ hF X
  let I : InjectiveResolution X := InjectiveResolution.of X
  let K : CochainComplex B ℕ := (F.mapHomologicalComplex _).obj I.cocomplex
  let M : FirstQuadBicomplex C := ceBicomplex K G
  let EC : ExactCouple C 0 := M.exactCouple
  have hbd : EC.IsFirstQuadrantBounded := M.exactCouple_isFirstQuadrantBounded
  obtain ⟨_, hP1⟩ := MO428263.part1_proof C
  obtain ⟨seq, hseq0, hseq_der, hstab, hfil_bd, hconv⟩ := hP1 EC hbd
  have hE2_iso : ∀ p q : ℕ,
      Nonempty ((seq 1).E p (p + q) ≅ (G.rightDerived p).obj ((F.rightDerived q).obj X)) := by
    intro p q
    have hder0 := hseq_der 0
    rw [hseq0] at hder0
    obtain ⟨_, eE, _⟩ := hder0
    have hz : IsZero (EC.E (-1) ((q : ℤ) - 1)) := by
      have hX : IsZero ((M.rowComplex (-1)).X ((q : ℤ) - 1)) := by
        change IsZero (M.rowObj (-1) ((q : ℤ) - 1))
        unfold FirstQuadBicomplex.rowObj; rw [if_neg (by omega)]; exact isZero_zero C
      exact ShortComplex.isZero_homology_of_isZero_X₂ ((M.rowComplex (-1)).sc ((q : ℤ) - 1)) hX
    let eH := diffShortComplex_homology_iso EC ((G.mapHomologicalComplex _).obj (ceIHRes K q).cocomplex) q
      (fun p' => ceE1Iso K G p' q) (fun p' => ceE1Iso_comm K G p' q) hz p
    exact ⟨(eE p (p + q)).trans (eH.trans
      (((ceIHRes K q).isoRightDerivedObj G p).symm.trans
        ((G.rightDerived p).mapIso (I.isoRightDerivedObj F q).symm)))⟩
  have hAbut : ∀ n : ℕ, Nonempty (EC.D 0 n ≅ ((F ⋙ G).rightDerived n).obj X) := by
    intro n
    let N := M.transpose
    have eTrans : EC.D 0 n ≅ N.exactCouple.D 0 n :=
      HomologicalComplex.homologyMapIso M.transposeIso n
    have eCol : N.exactCouple.D 0 n ≅ (N.exactCouple.diffShortComplex n n).homology :=
      FirstQuadBicomplex.acyclicCollapseIso N.exactCouple N.exactCouple_isFirstQuadrantBounded
        (transpose_acyclic F G hF I) n
    have hz : IsZero (N.exactCouple.E (-1) ((0 : ℤ) - 1)) := by
      have hX : IsZero ((N.rowComplex (-1)).X ((0 : ℤ) - 1)) := by
        change IsZero (N.rowObj (-1) ((0 : ℤ) - 1))
        unfold FirstQuadBicomplex.rowObj; rw [if_neg (by omega)]; exact isZero_zero C
      exact ShortComplex.isZero_homology_of_isZero_X₂ ((N.rowComplex (-1)).sc ((0 : ℤ) - 1)) hX
    let eH0 := diffShortComplex_homology_iso N.exactCouple ((G.mapHomologicalComplex _).obj K) 0
      (fun q' => (ceGKIso K G q').trans (eqToIso (by dsimp [N, M]; simp)))
      (fun q' => by
        have h0 : ∀ {a b : ℤ} (ha : a = (q' : ℤ)) (hb : b = ((q' + 1 : ℕ) : ℤ)),
            ((ceGKIso K G q').trans (eqToIso (by dsimp [N, M]; rw [ha] :
                (ceBicomplex K G).transpose.exactCouple.E q' q' = N.exactCouple.E q' a))).hom ≫
              N.exactCouple.d q' a =
            ((G.mapHomologicalComplex _).obj K).d q' (q' + 1) ≫
              ((ceGKIso K G (q' + 1)).trans (eqToIso (by dsimp [N, M]; rw [hb]; simp :
                (ceBicomplex K G).transpose.exactCouple.E (q' + 1 : ℕ) (q' + 1 : ℕ) = N.exactCouple.E (q' + 1 : ℕ) b))).hom ≫
              eqToHom (by rw [ha, hb]; congr 1 <;> omega) := by
          rintro _ _ rfl rfl
          have h1 := ceGKIso_comm K G q'
          simp only [N, M, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id] at h1 ⊢
          exact h1
        exact h0 (add_zero _) (add_zero _)) hz n
    have eHom : (N.exactCouple.diffShortComplex n n).homology ≅
        ((G.mapHomologicalComplex _).obj K).homology n := by
      have h0 : (n : ℤ) + (0 : ℤ) = n := add_zero _
      exact (eqToIso (by rw [h0])).trans eH0
    have eFG : ((G.mapHomologicalComplex _).obj K).homology n ≅
        (((F ⋙ G).mapHomologicalComplex _).obj I.cocomplex).homology n :=
      HomologicalComplex.homologyMapIso
        (HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
          intros; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])) n
    exact ⟨eTrans.trans (eCol.trans (eHom.trans (eFG.trans (I.isoRightDerivedObj (F ⋙ G) n).symm)))⟩
  refine ⟨EC, seq, hseq0, hseq_der, hbd, hAbut, hE2_iso, hstab, ?_, hconv⟩
  intro n
  obtain ⟨⟨e0⟩, hz⟩ := hfil_bd n
  obtain ⟨eA⟩ := hAbut n
  exact ⟨⟨e0.trans eA⟩, hz⟩

end MO428263_Part3

theorem OMA.solution : type_of% @OMA.S_mo_428263.main :=
  ⟨MO428263.part1_proof, MO428263.part2_proof, MO428263_Part3.part3_proof⟩
