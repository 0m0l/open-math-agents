import OMAStatements.S_mo_314269
import Mathlib

-- Disproof of mo-314269. C has one object A with End(A) = Q x Q (degree 0, d = 0), D has one object with
-- End = Q, and F is the first projection. F is surjective on objects and Hom-modules, and contractions lift
-- along F vacuously (no object of D is contractible). But the cone of (1,0) : A -> A becomes contractible in
-- pre-tr(D) without being contractible in pre-tr(C), and the module M = Q (with (a,b) acting by b) satisfies
-- F_* M = 0 while M is not contractible. So contractions lift along neither pre-tr(F) nor F_*.
namespace OMA.P314269
open OMA.S_mo_314269
open scoped TensorProduct

def gZ (V : Type) [AddCommGroup V] [Module ℚ V] : ℤ → Submodule ℚ V :=
  fun n => if n = 0 then ⊤ else ⊥

theorem gZ_zero {V : Type} [AddCommGroup V] [Module ℚ V] (v : V) : v ∈ gZ V 0 := by
  simp [gZ]

theorem gZ_ne {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℤ} (hn : n ≠ 0) {v : V}
    (hv : v ∈ gZ V n) : v = 0 := by
  simpa [gZ, hn] using hv

noncomputable def gZdec (V : Type) [AddCommGroup V] [Module ℚ V] :
    DirectSum.Decomposition (gZ V) where
  decompose' v := DirectSum.of (fun n => gZ V n) 0 ⟨v, gZ_zero v⟩
  left_inv v := DirectSum.coeAddMonoidHom_of _ _ _
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      show DirectSum.of (fun n => gZ V n) 0 ⟨_, _⟩ = 0
      simp only [map_zero]
      exact (DirectSum.of (fun n => gZ V n) 0).map_zero
    | of n y =>
      show DirectSum.of (fun n => gZ V n) 0 ⟨_, _⟩ = _
      simp only [DirectSum.coeAddMonoidHom_of]
      by_cases hn : n = 0
      · subst hn; rfl
      · have hy : y = 0 := Subtype.ext (gZ_ne hn y.2)
        subst hy
        simp only [ZeroMemClass.coe_zero, map_zero]
        exact (DirectSum.of (fun n => gZ V n) 0).map_zero
    | add a b ha hb =>
      show DirectSum.of (fun n => gZ V n) 0 ⟨DirectSum.coeAddMonoidHom (gZ V) (a + b), _⟩ = a + b
      have ha' : DirectSum.of (fun n => gZ V n) 0
          ⟨DirectSum.coeAddMonoidHom (gZ V) a, gZ_zero _⟩ = a := ha
      have hb' : DirectSum.of (fun n => gZ V n) 0
          ⟨DirectSum.coeAddMonoidHom (gZ V) b, gZ_zero _⟩ = b := hb
      have e : (⟨DirectSum.coeAddMonoidHom (gZ V) (a + b), gZ_zero _⟩ : gZ V 0) =
          ⟨DirectSum.coeAddMonoidHom (gZ V) a, gZ_zero _⟩ +
            ⟨DirectSum.coeAddMonoidHom (gZ V) b, gZ_zero _⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [e, map_add, ha', hb']

noncomputable abbrev oneObj (R : Type) [CommRing R] [Algebra ℚ R] : DGCategory.{0} ℚ where
  Obj := Unit
  Hom _ _ := R
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  grade _ _ := gZ R
  decomp _ _ := gZdec R
  comp := LinearMap.mul ℚ R
  id _ := 1
  comp_assoc h g f := by simp [mul_assoc]
  id_comp f := by simp
  comp_id f := by simp
  id_mem_grade _ := gZ_zero _
  comp_mem_grade {X Y Z p q g f} hg hf := by
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp hq; exact gZ_zero _
      · rw [gZ_ne hq hf]; simp only [map_zero]; exact Submodule.zero_mem _
    · rw [gZ_ne hp hg]; simp only [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  d := 0
  d_sq _ := rfl
  d_mem_grade _ := Submodule.zero_mem _
  d_comp _ f := by simp

noncomputable abbrev CC : DGCategory.{0} ℚ := oneObj (ℚ × ℚ)
noncomputable abbrev DD : DGCategory.{0} ℚ := oneObj ℚ

noncomputable def FF : DGFunctor CC DD where
  obj _ := ()
  map _ _ := LinearMap.fst ℚ ℚ ℚ
  map_id _ := rfl
  map_comp g f := rfl
  map_mem_grade {X Y p f} hf := by
    by_cases hp : p = 0
    · subst hp; exact gZ_zero _
    · rw [gZ_ne hp hf]; exact Submodule.zero_mem _
  map_d f := rfl

theorem FF_lifts : LiftsContractions FF := by
  intro X r hr
  exfalso
  have h0 : r = 0 := gZ_ne (by norm_num) hr.1
  have h1 := hr.2
  rw [h0] at h1
  have : (0 : ℚ) = 1 := h1
  norm_num at this

/-- The cone of `(1, 0) : A → A` in pre-tr(C). -/
noncomputable abbrev XC : PreTrObj CC where
  m := 2
  obj _ := ()
  shift := ![1, 0]
  twist j i := if j = 1 ∧ i = 0 then (((1:ℚ), (0:ℚ)) : ℚ × ℚ) else 0
  twist_strict j i h := by
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by decide)
  twist_grade j i := by
    by_cases h : j = 1 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := h
      have : (1 : ℤ) + ![(1:ℤ), 0] 1 - ![(1:ℤ), 0] 0 = 0 := by simp
      show _ ∈ gZ (ℚ × ℚ) (1 + ![(1:ℤ), 0] 1 - ![(1:ℤ), 0] 0)
      rw [this]; exact gZ_zero _
    · rw [if_neg h]; exact Submodule.zero_mem _
  maurer_cartan j i := by
    show koszulSign ℚ _ • (0 : ℚ × ℚ) + ∑ l : Fin 2,
      (if j = 1 ∧ l = 0 then (((1:ℚ), (0:ℚ)) : ℚ × ℚ) else 0) *
      (if l = 1 ∧ i = 0 then (((1:ℚ), (0:ℚ)) : ℚ × ℚ) else 0) = 0
    rw [smul_zero, zero_add, Fin.sum_univ_two]
    fin_cases j <;> fin_cases i <;> simp

theorem preTrD_apply {k : Type} [CommRing k] {C : DGCategory.{0} k} {X Y : PreTrObj C} {p : ℤ}
    {f : PreTrHom X Y} (hf : f ∈ preTrGrade X Y p) (j : Fin Y.m) (i : Fin X.m) :
    preTrD f j i = koszulSign k (Y.shift j) • C.d (f j i) +
      ∑ l : Fin Y.m, C.comp (Y.twist j l) (f l i) -
      koszulSign k p • ∑ l : Fin X.m, C.comp (f j l) (X.twist l i) := by
  have hpar : parityMap (preTrGrade X Y) f = koszulSign k p • f := by
    simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (preTrGrade X Y) hf,
      ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]
  show (preTrD0 f + preTrComp Y.twist f - preTrComp (parityMap (preTrGrade X Y) f) X.twist) j i = _
  rw [hpar, map_smul, LinearMap.smul_apply]
  rfl

theorem ks_neg_one : koszulSign ℚ (-1) = -1 := by
  simp [koszulSign]

theorem fin2 (j : Fin (preTrFunctorObj FF XC).m) : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
  rcases j with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · exfalso; have : n + 2 < 2 := hn; omega

theorem sumD {M : Type} [AddCommMonoid M] (f : Fin (preTrFunctorObj FF XC).m → M) :
    ∑ l, f l = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := Fin.sum_univ_two f

theorem sumC {M : Type} [AddCommMonoid M] (f : Fin XC.m → M) :
    ∑ l, f l = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := Fin.sum_univ_two f

theorem not_preTr : ¬ LiftsContractions (preTrFunctor FF) := by
  intro H
  let rD : PreTrHom (preTrFunctorObj FF XC) (preTrFunctorObj FF XC) :=
    fun (j : Fin 2) (i : Fin 2) => (if j = 0 ∧ i = 1 then (1:ℚ) else 0 : ℚ)
  have hg : rD ∈ preTrGrade (preTrFunctorObj FF XC) (preTrFunctorObj FF XC) (-1) := by
    rintro (j : Fin 2) (i : Fin 2)
    by_cases h : j = 0 ∧ i = 1
    · obtain ⟨rfl, rfl⟩ := h
      have : (-1 : ℤ) + ![(1:ℤ), 0] 0 - ![(1:ℤ), 0] 1 = 0 := by simp
      show _ ∈ gZ ℚ (-1 + ![(1:ℤ), 0] 0 - ![(1:ℤ), 0] 1)
      rw [this]; exact gZ_zero _
    · show (if j = 0 ∧ i = 1 then (1:ℚ) else 0) ∈ gZ ℚ _
      rw [if_neg h]; exact Submodule.zero_mem _
  have key : ∀ j i : Fin (preTrFunctorObj FF XC).m,
      preTrD rD j i = preTrId (preTrFunctorObj FF XC) j i := by
    intro j i
    refine (preTrD_apply hg j i).trans ?_
    rw [sumD, sumD, ks_neg_one]
    rcases fin2 j with rfl | rfl <;> rcases fin2 i with rfl | rfl <;>
      simp [rD, preTrId, preTrFunctorObj, FF]
  have hd : (PreTr DD).d rD = (PreTr DD).id ((preTrFunctor FF).obj XC) := by
    funext j i
    exact key j i
  obtain ⟨r', ⟨hr'g, hr'd⟩, _⟩ := H XC rD ⟨hg, hd⟩
  have e0 := congrFun (congrFun hr'd (1 : Fin 2)) (1 : Fin 2)
  have e := (preTrD_apply hr'g (1 : Fin 2) (1 : Fin 2)).symm.trans e0
  rw [sumC, sumC, ks_neg_one] at e
  simp [preTrId] at e
  have e3 : (PreTr CC).id XC (1 : Fin 2) (1 : Fin 2) = ((1 : ℚ × ℚ) : CC.Hom () ()) := by
    show preTrId XC (1 : Fin 2) (1 : Fin 2) = _
    simp [preTrId]
  rw [e3] at e
  have e2 := congrArg Prod.snd e
  simp at e2

noncomputable def actQ : ℚ →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun (m : ℚ) (f : ℚ × ℚ) => m * f.2)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)

theorem actQ_apply (m : ℚ) (f : ℚ × ℚ) : actQ m f = m * f.2 := rfl

noncomputable abbrev MM : DGModObj CC where
  val _ := ℚ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  grade _ := gZ ℚ
  decomp _ := gZdec ℚ
  d _ := 0
  d_sq _ _ := rfl
  d_mem_grade _ := Submodule.zero_mem _
  act := actQ
  act_id m := by
    show m * ((1 : ℚ × ℚ).2) = m
    simp
  act_comp m g f := by
    show (m : ℚ) * (g : ℚ × ℚ).2 * (f : ℚ × ℚ).2 = m * ((g : ℚ × ℚ) * (f : ℚ × ℚ)).2
    simp [mul_assoc]
  act_mem_grade {X Y q p m f} hm hf := by
    by_cases hq : q = 0
    · by_cases hp : p = 0
      · subst hq hp; exact gZ_zero _
      · rw [gZ_ne hp hf]
        show m * ((0 : ℚ × ℚ).2) ∈ gZ ℚ _
        simp only [Prod.snd_zero, mul_zero]; exact Submodule.zero_mem _
    · rw [gZ_ne hq hm]
      show (0 : ℚ) * _ ∈ gZ ℚ _
      rw [zero_mul]; exact Submodule.zero_mem _
  d_act _ f := by
    simp [actQ_apply]

theorem bal_mem (Y : DD.Obj) (x : IndRaw FF MM Y) : x ∈ balSubmodule FF MM Y := by
  let _ : DecidableEq CC.Obj := Classical.decEq CC.Obj
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of X t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m g =>
      apply Submodule.subset_span
      refine ⟨X, X, 0, 0, 0, m, (((0:ℚ), (1:ℚ)) : ℚ × ℚ), g, gZ_zero _, gZ_zero _, gZ_zero _, ?_⟩
      have h1 : MM.act m (((0:ℚ), (1:ℚ)) : ℚ × ℚ) = m := by
        show (m : ℚ) * (1:ℚ) = m
        ring
      have h2 : DD.comp (FF.map X X (((0:ℚ), (1:ℚ)) : ℚ × ℚ)) g = 0 := by
        show (0:ℚ) * (g : ℚ) = 0
        ring
      rw [h1, h2, TensorProduct.tmul_zero, map_zero, sub_zero, DirectSum.lof_eq_of]
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | add a b ha hb => exact Submodule.add_mem _ ha hb

theorem ind_sub (Y : DD.Obj) : Subsingleton (IndVal FF MM Y) := by
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq]
  exact bal_mem Y _

theorem not_mod : ¬ LiftsContractions (indDGMod FF) := by
  intro H
  have hc : IsContraction (DGMod DD) ((indDGMod FF).obj MM) 0 := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    show (0 : DGModHom (indDGModObj FF MM) (indDGModObj FF MM)) =
      DirectSum.lof ℚ ℤ (fun p => DGModHomDeg (indDGModObj FF MM) (indDGModObj FF MM) p) 0
        (dgModIdDeg (indDGModObj FF MM))
    have : dgModIdDeg (indDGModObj FF MM) = 0 := by
      apply Subtype.ext; funext Y; apply LinearMap.ext; intro w
      have hs : Subsingleton ((indDGModObj FF MM).val Y) := ind_sub Y
      exact Subsingleton.elim _ _
    rw [this, map_zero]
  obtain ⟨r', ⟨_, hr'⟩, _⟩ := H MM 0 hc
  have hD : ∀ x : DGModHom MM MM, dgModD x = 0 := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact map_zero _
    | of p φ =>
      rw [← DirectSum.lof_eq_of ℚ]
      simp only [dgModD, DirectSum.toModule_lof, LinearMap.comp_apply]
      have : dgModDDeg φ = 0 := by
        apply Subtype.ext; funext X; apply LinearMap.ext; intro m
        show (0 : ℚ →ₗ[ℚ] ℚ) (φ.1 X m) - koszulSign ℚ p • φ.1 X ((0 : ℚ →ₗ[ℚ] ℚ) m) = 0
        simp
      rw [this, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  have h1 : DirectSum.lof ℚ ℤ (fun p => DGModHomDeg MM MM p) 0 (dgModIdDeg MM) = 0 := by
    have h := hr'
    change dgModD r' = DirectSum.lof ℚ ℤ (fun p => DGModHomDeg MM MM p) 0 (dgModIdDeg MM) at h
    exact h.symm.trans (hD r')
  have h2 : dgModIdDeg MM = 0 := by
    rw [DirectSum.lof_eq_of] at h1
    exact DirectSum.of_injective 0 (h1.trans (map_zero _).symm)
  have h3 := congrArg (fun φ : DGModHomDeg MM MM 0 => φ.1 () (1:ℚ)) h2
  simp [dgModIdDeg] at h3

end OMA.P314269

open OMA.S_mo_314269 OMA.P314269 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314269.main) := by
  intro h
  rcases h ℚ CC DD FF (fun _ => ⟨(), rfl⟩) (fun X Y r => ⟨((r : ℚ), (0:ℚ)), rfl⟩) FF_lifts with h1 | h2
  · exact not_preTr h1
  · exact not_mod h2
