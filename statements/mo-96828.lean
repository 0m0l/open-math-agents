import Mathlib

/-!
# The existence of compact Kahler manifolds satisfying h^{1,1} = h^{2,2}

Source: https://mathoverflow.net/questions/96828

Question: Apart from CP^n, are there compact Kahler manifolds whose Hodge numbers
satisfy h^{1,1} = h^{2,2}?

We formalize:
- Complex projective space CP^k as a complex manifold of complex dimension k
  with its standard affine charts.
- Biholomorphisms between complex manifolds (homeomorphisms that are complex
  differentiable in both directions).
- Smooth complex-valued differential k-forms on a complex manifold X of complex
  dimension n, together with the exterior derivative d, the Hodge (p,q)-type
  projection, smooth (p,q)-forms, the Dolbeault operator dbar, Dolbeault
  cohomology H^{p,q}, and Hodge numbers h^{p,q} = finrank_C H^{p,q}.
- Kahler forms (smooth real J-invariant positive closed 2-forms) and Kahler
  manifolds.
- Theorem main: there exists a compact connected Hausdorff second-countable
  complex manifold X of complex dimension n that admits a Kahler form, is not
  biholomorphic to CP^k for any k, and has finite-dimensional Dolbeault
  cohomology groups H^{1,1} and H^{2,2} with h^{1,1}(X) = h^{2,2}(X).
-/

namespace OMA.S_mo_96828

open Filter Set Topology ContinuousAlternatingMap

noncomputable section

/-! ### Complex projective space CP^k -/

/-- Complex projective space of complex dimension k. -/
abbrev CP (k : ℕ) : Type := Projectivization ℂ (Fin (k + 1) → ℂ)

/-- Quotient projection from C^{k+1} \ {0} to CP^k. -/
def cpProj (k : ℕ) (v : {v : Fin (k + 1) → ℂ // v ≠ 0}) : CP k :=
  Projectivization.mk ℂ v.1 v.2

/-- Quotient topology on CP^k. -/
instance instTopologicalSpaceCP (k : ℕ) : TopologicalSpace (CP k) :=
  TopologicalSpace.coinduced (cpProj k) inferInstance

/-- Insert 1 at coordinate i of w : Fin k -> C. -/
def cpInsert {k : ℕ} (i : Fin (k + 1)) (w : Fin k → ℂ) : Fin (k + 1) → ℂ :=
  Fin.insertNth (α := fun _ => ℂ) i 1 w

/-- Standard affine chart on CP^k associated to the i-th homogeneous coordinate. -/
def cpChart (k : ℕ) (i : Fin (k + 1)) : OpenPartialHomeomorph (CP k) (Fin k → ℂ) := by
  have cpInsert_self : ∀ w : Fin k → ℂ, cpInsert i w i = 1 := fun w =>
    Fin.insertNth_apply_same (α := fun _ => ℂ) i 1 w
  have cpInsert_succAbove : ∀ (w : Fin k → ℂ) (j : Fin k), cpInsert i w (i.succAbove j) = w j :=
    fun w j => Fin.insertNth_apply_succAbove (α := fun _ => ℂ) i 1 w j
  have cpInsert_ne_zero : ∀ w : Fin k → ℂ, cpInsert i w ≠ 0 := fun w h => by
    have h1 : cpInsert i w i = 0 := congr_fun h i
    rw [cpInsert_self] at h1
    exact one_ne_zero h1
  have cp_coord_ratio_mk : ∀ (v : Fin (k + 1) → ℂ) (hv : v ≠ 0) (j : Fin k),
      (Projectivization.mk ℂ v hv).rep (i.succAbove j) / (Projectivization.mk ℂ v hv).rep i =
        v (i.succAbove j) / v i := fun v hv j => by
    have hmk := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
    rw [Projectivization.mk_eq_mk_iff ℂ] at hmk
    rcases hmk with ⟨c, hc⟩
    have h1 : (Projectivization.mk ℂ v hv).rep (i.succAbove j) = (c : ℂ) * v (i.succAbove j) := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc (i.succAbove j)).symm
    have h2 : (Projectivization.mk ℂ v hv).rep i = (c : ℂ) * v i := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc i).symm
    rw [h1, h2, mul_div_mul_left _ _ c.ne_zero]
  have cp_rep_coord_ne_zero_iff : ∀ (v : Fin (k + 1) → ℂ) (hv : v ≠ 0),
      (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0 := fun v hv => by
    have hmk := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
    rw [Projectivization.mk_eq_mk_iff ℂ] at hmk
    rcases hmk with ⟨c, hc⟩
    have h2 : (Projectivization.mk ℂ v hv).rep i = (c : ℂ) * v i := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc i).symm
    rw [h2]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero c.ne_zero h⟩
  have cpProj_continuous : Continuous (cpProj k) := continuous_coinduced_rng
  have cpProj_isOpenMap : IsOpenMap (cpProj k) := by
    intro U hU
    change IsOpen (cpProj k ⁻¹' (cpProj k '' U))
    have hpre : cpProj k ⁻¹' (cpProj k '' U) =
        ⋃ c : ℂˣ, (fun v : {v : Fin (k + 1) → ℂ // v ≠ 0} =>
          (⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩ : {v : Fin (k + 1) → ℂ // v ≠ 0})) ⁻¹' U := by
      ext v
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨w, hw, hvw⟩
        have heq : Projectivization.mk ℂ w.1 w.2 = Projectivization.mk ℂ v.1 v.2 := hvw
        rw [Projectivization.mk_eq_mk_iff ℂ w.1 v.1 w.2 v.2] at heq
        rcases heq with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        convert hw using 1
        exact Subtype.ext hc
      · rintro ⟨c, hc⟩
        refine ⟨⟨(c : ℂ) • v.1, smul_ne_zero c.ne_zero v.2⟩, hc, ?_⟩
        change Projectivization.mk ℂ ((c : ℂ) • v.1) _ = Projectivization.mk ℂ v.1 v.2
        rw [Projectivization.mk_eq_mk_iff ℂ]
        exact ⟨c, rfl⟩
    rw [hpre]
    refine isOpen_iUnion fun c => hU.preimage ?_
    have hcont : Continuous (fun v : {v : Fin (k + 1) → ℂ // v ≠ 0} => (c : ℂ) • v.1) := by
      fun_prop
    exact hcont.subtype_mk (fun v => smul_ne_zero c.ne_zero v.2)
  exact
    { toFun := fun p => fun j => p.rep (i.succAbove j) / p.rep i
      invFun := fun w => Projectivization.mk ℂ (cpInsert i w) (cpInsert_ne_zero w)
      source := {p : CP k | p.rep i ≠ 0}
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun w _ => by
        show (Projectivization.mk ℂ (cpInsert i w) (cpInsert_ne_zero w)).rep i ≠ 0
        rw [cp_rep_coord_ne_zero_iff, cpInsert_self]
        exact one_ne_zero
      left_inv' := fun p hp => by
        show Projectivization.mk ℂ (cpInsert i fun j => p.rep (i.succAbove j) / p.rep i) _ = p
        conv_rhs => rw [← Projectivization.mk_rep p]
        rw [Projectivization.mk_eq_mk_iff ℂ]
        refine ⟨(Units.mk0 (p.rep i) hp)⁻¹, ?_⟩
        ext m
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        by_cases hm : m = i
        · subst hm
          rw [cpInsert_self, inv_mul_cancel₀ hp]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
          rw [cpInsert_succAbove, inv_mul_eq_div]
      right_inv' := fun w _ => by
        ext j
        show (Projectivization.mk ℂ (cpInsert i w) (cpInsert_ne_zero w)).rep (i.succAbove j) /
          (Projectivization.mk ℂ (cpInsert i w) (cpInsert_ne_zero w)).rep i = w j
        rw [cp_coord_ratio_mk, cpInsert_succAbove, cpInsert_self, div_one]
      open_source := by
        change IsOpen (cpProj k ⁻¹' {p : CP k | p.rep i ≠ 0})
        have hset : cpProj k ⁻¹' {p : CP k | p.rep i ≠ 0} =
            {v : {v : Fin (k + 1) → ℂ // v ≠ 0} | v.1 i ≠ 0} := by
          ext v
          exact cp_rep_coord_ne_zero_iff v.1 v.2
        rw [hset]
        exact isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
      open_target := isOpen_univ
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun v : {v : {v : Fin (k + 1) → ℂ // v ≠ 0} // v.1 i ≠ 0} =>
            fun j : Fin k => v.1.1 (i.succAbove j) / v.1.1 i) := by
          refine continuous_pi fun j => Continuous.div ?_ ?_ (fun v => v.2)
          · exact (continuous_apply (i.succAbove j)).comp (continuous_subtype_val.comp continuous_subtype_val)
          · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
        have hopen_pre : IsOpen {v : {v : Fin (k + 1) → ℂ // v ≠ 0} | v.1 i ≠ 0} :=
          isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
        let r : {v : {v : Fin (k + 1) → ℂ // v ≠ 0} // v.1 i ≠ 0} → {p : CP k // p.rep i ≠ 0} :=
          fun v => ⟨cpProj k v.1, (cp_rep_coord_ne_zero_iff v.1.1 v.1.2).mpr v.2⟩
        have hr_cont : Continuous r := Continuous.subtype_mk (cpProj_continuous.comp continuous_subtype_val) _
        have hr_surj : Function.Surjective r := by
          rintro ⟨p, hp⟩
          exact ⟨⟨⟨p.rep, p.rep_nonzero⟩, hp⟩, Subtype.ext (Projectivization.mk_rep p)⟩
        have hr_open : IsOpenMap r := by
          intro W hW
          have hW' : IsOpen (Subtype.val '' W : Set {v : Fin (k + 1) → ℂ // v ≠ 0}) :=
            hopen_pre.isOpenMap_subtype_val W hW
          have hIm : IsOpen (cpProj k '' (Subtype.val '' W)) := cpProj_isOpenMap _ hW'
          have heq : r '' W = Subtype.val ⁻¹' (cpProj k '' (Subtype.val '' W)) := by
            ext ⟨p, hp⟩
            simp only [mem_image, mem_preimage, r]
            constructor
            · rintro ⟨⟨v, hv⟩, hvW, hvp⟩
              have hpv : cpProj k v = p := congr_arg Subtype.val hvp
              exact ⟨v, ⟨⟨v, hv⟩, hvW, rfl⟩, hpv⟩
            · rintro ⟨v, ⟨⟨v', hv'⟩, hv'W, rfl⟩, hvp⟩
              exact ⟨⟨v', hv'⟩, hv'W, Subtype.ext hvp⟩
          rw [heq]
          exact hIm.preimage continuous_subtype_val
        have hr_quot : Topology.IsQuotientMap r := hr_open.isQuotientMap hr_cont hr_surj
        rw [hr_quot.continuous_iff]
        refine hcomp.congr fun v => ?_
        ext j
        exact (cp_coord_ratio_mk v.1.1 v.1.2 j).symm
      continuousOn_invFun := by
        rw [continuousOn_univ]
        have hcont : Continuous (fun w : Fin k → ℂ =>
            (⟨cpInsert i w, cpInsert_ne_zero w⟩ : {v : Fin (k + 1) → ℂ // v ≠ 0})) := by
          refine Continuous.subtype_mk ?_ _
          refine continuous_pi fun m => ?_
          by_cases hm : m = i
          · subst hm; simp_rw [cpInsert_self]; exact continuous_const
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
            simp_rw [cpInsert_succAbove]; exact continuous_apply j
        exact cpProj_continuous.comp hcont }

private def cpNonzeroIndex {k : ℕ} (p : CP k) : Fin (k + 1) :=
  Classical.choose (Function.ne_iff.mp p.rep_nonzero)

/-- ChartedSpace structure on CP^k from the standard affine atlas. -/
instance instChartedSpaceCP (k : ℕ) : ChartedSpace (Fin k → ℂ) (CP k) where
  atlas := Set.range (cpChart k)
  chartAt p := cpChart k (cpNonzeroIndex p)
  mem_chart_source p := Classical.choose_spec (Function.ne_iff.mp p.rep_nonzero)
  chart_mem_atlas p := ⟨cpNonzeroIndex p, rfl⟩

/-- Complex manifold structure on CP^k. -/
instance instIsManifoldCP (k : ℕ) :
    IsManifold (modelWithCornersSelf ℂ (Fin k → ℂ)) (⊤ : WithTop ℕ∞) (CP k) := by
  refine isManifold_of_contDiffOn (modelWithCornersSelf ℂ (Fin k → ℂ)) (⊤ : WithTop ℕ∞) (CP k) ?_
  rintro _ _ ⟨i, rfl⟩ ⟨i', rfl⟩
  have cpInsert_self : ∀ w : Fin k → ℂ, cpInsert i w i = 1 := fun w =>
    Fin.insertNth_apply_same (α := fun _ => ℂ) i 1 w
  have cpInsert_succAbove : ∀ (w : Fin k → ℂ) (j : Fin k), cpInsert i w (i.succAbove j) = w j :=
    fun w j => Fin.insertNth_apply_succAbove (α := fun _ => ℂ) i 1 w j
  have cpInsert_ne_zero : ∀ w : Fin k → ℂ, cpInsert i w ≠ 0 := fun w h => by
    have h1 : cpInsert i w i = 0 := congr_fun h i
    rw [cpInsert_self] at h1
    exact one_ne_zero h1
  have cp_coord_ratio_mk : ∀ (v : Fin (k + 1) → ℂ) (hv : v ≠ 0) (j : Fin k),
      (Projectivization.mk ℂ v hv).rep (i'.succAbove j) / (Projectivization.mk ℂ v hv).rep i' =
        v (i'.succAbove j) / v i' := fun v hv j => by
    have hmk := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
    rw [Projectivization.mk_eq_mk_iff ℂ] at hmk
    rcases hmk with ⟨c, hc⟩
    have h1 : (Projectivization.mk ℂ v hv).rep (i'.succAbove j) = (c : ℂ) * v (i'.succAbove j) := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc (i'.succAbove j)).symm
    have h2 : (Projectivization.mk ℂ v hv).rep i' = (c : ℂ) * v i' := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc i').symm
    rw [h1, h2, mul_div_mul_left _ _ c.ne_zero]
  have cp_rep_coord_ne_zero_iff : ∀ (v : Fin (k + 1) → ℂ) (hv : v ≠ 0),
      (Projectivization.mk ℂ v hv).rep i' ≠ 0 ↔ v i' ≠ 0 := fun v hv => by
    have hmk := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
    rw [Projectivization.mk_eq_mk_iff ℂ] at hmk
    rcases hmk with ⟨c, hc⟩
    have h2 : (Projectivization.mk ℂ v hv).rep i' = (c : ℂ) * v i' := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc i').symm
    rw [h2]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero c.ne_zero h⟩
  set S : Set (Fin k → ℂ) :=
    (modelWithCornersSelf ℂ (Fin k → ℂ)).symm ⁻¹' ((cpChart k i).symm.trans (cpChart k i')).source ∩
      Set.range (modelWithCornersSelf ℂ (Fin k → ℂ))
  have hdom : ∀ w ∈ S, cpInsert i w i' ≠ 0 := by
    intro w hw
    have hw' : (Projectivization.mk ℂ (cpInsert i w) (cpInsert_ne_zero w)).rep i' ≠ 0 := hw.1.2
    exact (cp_rep_coord_ne_zero_iff (cpInsert i w) (cpInsert_ne_zero w)).mp hw'
  refine contDiffOn_pi.mpr fun j => ?_
  have heq : Set.EqOn
      (fun w : Fin k → ℂ =>
        ((modelWithCornersSelf ℂ (Fin k → ℂ)) ∘ ((cpChart k i).symm.trans (cpChart k i')) ∘
          (modelWithCornersSelf ℂ (Fin k → ℂ)).symm) w j)
      (fun w : Fin k → ℂ => cpInsert i w (i'.succAbove j) / cpInsert i w i') S := by
    intro w _
    exact cp_coord_ratio_mk (cpInsert i w) (cpInsert_ne_zero w) j
  refine ContDiffOn.congr ?_ heq
  have hcoord : ∀ m : Fin (k + 1), ContDiffOn ℂ (⊤ : WithTop ℕ∞)
      (fun w : Fin k → ℂ => cpInsert i w m) S := by
    intro m
    by_cases hm : m = i
    · subst hm; simp_rw [cpInsert_self]; exact contDiffOn_const
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hm
      simp_rw [cpInsert_succAbove]; exact (contDiff_apply ℂ ℂ l).contDiffOn
  exact (hcoord (i'.succAbove j)).div (hcoord i') hdom

/-! ### Biholomorphisms -/

/-- A biholomorphism between complex manifolds X and Y. -/
structure Biholomorph (n k : ℕ) (X Y : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin k → ℂ) Y] where
  toHomeomorph : X ≃ₜ Y
  mdiff_toFun : MDifferentiable (modelWithCornersSelf ℂ (Fin n → ℂ))
    (modelWithCornersSelf ℂ (Fin k → ℂ)) toHomeomorph
  mdiff_invFun : MDifferentiable (modelWithCornersSelf ℂ (Fin k → ℂ))
    (modelWithCornersSelf ℂ (Fin n → ℂ)) toHomeomorph.symm

/-! ### Smooth complex differential forms and exterior derivative -/

/-- Algebraic complex-valued real-alternating k-forms on C^n. -/
abbrev FormAt (n k : ℕ) : Type := (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ

/-- Local coordinate representation of a pointwise k-form in a chart e. -/
def localRep {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (f : X → FormAt n k) (e : OpenPartialHomeomorph X (Fin n → ℂ)) (z : Fin n → ℂ) : FormAt n k :=
  (f (e.symm z)).compContinuousLinearMap (fderiv ℝ ((chartAt (Fin n → ℂ) (e.symm z)) ∘ e.symm) z)

/-- Smooth complex-valued differential k-forms on a complex manifold X of complex dimension n. -/
structure SmoothForm (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] (k : ℕ) : Type where
  toFun : X → FormAt n k
  smooth_localRep : ∀ e ∈ atlas (Fin n → ℂ) X,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (localRep toFun e) e.target

namespace SmoothForm

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

private def smulRealCLM (c : ℂ) : FormAt n k →L[ℝ] FormAt n k :=
  (c • ContinuousLinearMap.id ℂ (FormAt n k)).restrictScalars ℝ

instance : Zero (SmoothForm n X k) where
  zero := ⟨fun _ => 0, fun e _ => by
    have h : localRep (n := n) (k := k) (fun _ => (0 : FormAt n k)) e = fun _ => 0 := by
      funext z; ext v; simp [localRep]
    rw [h]; exact contDiffOn_const⟩

instance : Add (SmoothForm n X k) where
  add α β := ⟨fun x => α.toFun x + β.toFun x, fun e he => by
    have h : localRep (fun x => α.toFun x + β.toFun x) e =
        fun z => localRep α.toFun e z + localRep β.toFun e z := by
      funext z; ext v; simp [localRep]
    rw [h]
    exact (α.smooth_localRep e he).add (β.smooth_localRep e he)⟩

instance : Neg (SmoothForm n X k) where
  neg α := ⟨fun x => -α.toFun x, fun e he => by
    have h : localRep (fun x => -α.toFun x) e = fun z => -localRep α.toFun e z := by
      funext z; ext v; simp [localRep]
    rw [h]
    exact (α.smooth_localRep e he).neg⟩

instance : Sub (SmoothForm n X k) where
  sub α β := ⟨fun x => α.toFun x - β.toFun x, fun e he => by
    have h : localRep (fun x => α.toFun x - β.toFun x) e =
        fun z => localRep α.toFun e z - localRep β.toFun e z := by
      funext z; ext v; simp [localRep]
    rw [h]
    exact (α.smooth_localRep e he).sub (β.smooth_localRep e he)⟩

instance : SMul ℂ (SmoothForm n X k) where
  smul c α := ⟨fun x => c • α.toFun x, fun e he => by
    have h : localRep (fun x => c • α.toFun x) e = fun z => c • localRep α.toFun e z := by
      funext z; ext v; simp [localRep]
    rw [h]
    exact (smulRealCLM c).contDiff.comp_contDiffOn (α.smooth_localRep e he)⟩

instance : AddCommGroup (SmoothForm n X k) := by
  have hext : ∀ {a b : SmoothForm n X k}, (∀ x, a.toFun x = b.toFun x) → a = b := fun {a b} h => by
    cases a; cases b; congr; funext x; exact h x
  exact
    { add_assoc := fun a b c => hext fun x => add_assoc (a.toFun x) (b.toFun x) (c.toFun x)
      zero_add := fun a => hext fun x => zero_add (a.toFun x)
      add_zero := fun a => hext fun x => add_zero (a.toFun x)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => hext fun x => neg_add_cancel (a.toFun x)
      add_comm := fun a b => hext fun x => add_comm (a.toFun x) (b.toFun x)
      sub_eq_add_neg := fun a b => hext fun x => sub_eq_add_neg (a.toFun x) (b.toFun x) }

instance : Module ℂ (SmoothForm n X k) := by
  have hext : ∀ {a b : SmoothForm n X k}, (∀ x, a.toFun x = b.toFun x) → a = b := fun {a b} h => by
    cases a; cases b; congr; funext x; exact h x
  exact
    { one_smul := fun a => hext fun x => one_smul ℂ (a.toFun x)
      mul_smul := fun c d a => hext fun x => mul_smul c d (a.toFun x)
      smul_zero := fun c => hext fun _ => smul_zero (M := ℂ) (A := FormAt n k) c
      smul_add := fun c a b => hext fun x => smul_add c (a.toFun x) (b.toFun x)
      add_smul := fun c d a => hext fun x => add_smul c d (a.toFun x)
      zero_smul := fun a => hext fun x => zero_smul ℂ (a.toFun x) }

end SmoothForm

/-- Pointwise exterior derivative of a smooth k-form. -/
def extDerivFun {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (α : SmoothForm n X k) (x : X) : FormAt n (k + 1) :=
  extDeriv (localRep α.toFun (chartAt (Fin n → ℂ) x)) (chartAt (Fin n → ℂ) x x)

/-- The exterior derivative d : SmoothForm n X k -> SmoothForm n X (k + 1). -/
def extDerivForm {n k : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X] :
    SmoothForm n X k →ₗ[ℂ] SmoothForm n X (k + 1) where
  toFun α :=
    { toFun := extDerivFun α
      smooth_localRep := fun e he => by
        have htrans : ∀ {e₁ e₂ : OpenPartialHomeomorph X (Fin n → ℂ)},
            e₁ ∈ atlas (Fin n → ℂ) X → e₂ ∈ atlas (Fin n → ℂ) X →
            ContDiffOn ℂ (⊤ : WithTop ℕ∞) (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source := fun he₁ he₂ => by
          have hmem := HasGroupoid.compatible
            (G := contDiffGroupoid (⊤ : WithTop ℕ∞) (modelWithCornersSelf ℂ (Fin n → ℂ))) he₁ he₂
          simpa [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm] using hmem.1
        have hcd_ed : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extDeriv (localRep α.toFun e)) e.target := by
          have hfd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (localRep α.toFun e)) e.target :=
            (α.smooth_localRep e he).fderiv_of_isOpen e.open_target (by simp)
          have hclm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin n → ℂ) ℂ (n := k)) :=
            ContinuousLinearMap.contDiff _
          exact hclm.comp_contDiffOn hfd
        refine hcd_ed.congr fun z hz => ?_
        set x := e.symm z
        set e₀ := chartAt (Fin n → ℂ) x
        have he₀ : e₀ ∈ atlas (Fin n → ℂ) X := chart_mem_atlas (Fin n → ℂ) x
        have hx₀ : x ∈ e₀.source := mem_chart_source (Fin n → ℂ) x
        have hU : (e.symm.trans e₀).source ∈ 𝓝 z :=
          (e.symm.trans e₀).open_source.mem_nhds ⟨hz, hx₀⟩
        set φ : (Fin n → ℂ) → (Fin n → ℂ) := e₀ ∘ e.symm
        have hφ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) φ z :=
          ((htrans he he₀).contDiffAt hU).restrict_scalars ℝ
        have hω : DifferentiableAt ℝ (localRep α.toFun e₀) (φ z) :=
          ((α.smooth_localRep e₀ he₀).contDiffAt (e₀.open_target.mem_nhds (e₀.map_source hx₀))).differentiableAt (by simp)
        have heq : localRep α.toFun e =ᶠ[𝓝 z]
            fun w => (localRep α.toFun e₀ (φ w)).compContinuousLinearMap (fderiv ℝ φ w) := by
          filter_upwards [hU] with w hw
          set xw := e.symm w
          set ec := chartAt (Fin n → ℂ) xw
          have hec : ec ∈ atlas (Fin n → ℂ) X := chart_mem_atlas (Fin n → ℂ) xw
          have hxw_ec : xw ∈ ec.source := mem_chart_source (Fin n → ℂ) xw
          have hw2 : xw ∈ e₀.source := hw.2
          have hU1 : (e.symm.trans e₀).source ∈ 𝓝 w :=
            (e.symm.trans e₀).open_source.mem_nhds hw
          have hU2 : (e₀.symm.trans ec).source ∈ 𝓝 (e₀ xw) :=
            (e₀.symm.trans ec).open_source.mem_nhds ⟨e₀.map_source hw2, by simpa [e₀.left_inv hw2] using hxw_ec⟩
          have hφw : DifferentiableAt ℝ (e₀ ∘ e.symm) w :=
            (((htrans he he₀).contDiffAt hU1).differentiableAt (by simp)).restrictScalars ℝ
          have hψw : DifferentiableAt ℝ (ec ∘ e₀.symm) (e₀ xw) :=
            (((htrans he₀ hec).contDiffAt hU2).differentiableAt (by simp)).restrictScalars ℝ
          have heq_nhds : (ec ∘ e.symm) =ᶠ[𝓝 w] ((ec ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) := by
            filter_upwards [hU1] with u hu
            have hu2 : e.symm u ∈ e₀.source := hu.2
            show ec (e.symm u) = ec (e₀.symm (e₀ (e.symm u)))
            rw [e₀.left_inv hu2]
          have hderiv : fderiv ℝ (ec ∘ e.symm) w =
              (fderiv ℝ (ec ∘ e₀.symm) (e₀ xw)).comp (fderiv ℝ (e₀ ∘ e.symm) w) := by
            rw [heq_nhds.fderiv_eq]
            exact fderiv_comp w hψw hφw
          ext v
          have hinv : e₀.symm (e₀ (e.symm w)) = e.symm w := e₀.left_inv hw2
          simp only [localRep, ContinuousAlternatingMap.compContinuousLinearMap_apply, φ,
            Function.comp_apply, hinv]
          change α.toFun xw (fun j => fderiv ℝ (ec ∘ e.symm) w (v j)) =
            α.toFun xw (fun j => fderiv ℝ (ec ∘ e₀.symm) (e₀ xw) (fderiv ℝ (e₀ ∘ e.symm) w (v j)))
          rw [hderiv]
          rfl
        rw [heq.extDeriv_eq, extDeriv_pullback (f := φ) hω hφ le_top]
        rfl }
  map_add' α β := by
    have hfun : ∀ x, extDerivFun (α + β) x = extDerivFun α x + extDerivFun β x := fun x => by
      set e := chartAt (Fin n → ℂ) x
      have he : e ∈ atlas (Fin n → ℂ) X := chart_mem_atlas (Fin n → ℂ) x
      have hx : e x ∈ e.target := e.map_source (mem_chart_source (Fin n → ℂ) x)
      have hα : DifferentiableAt ℝ (localRep α.toFun e) (e x) :=
        ((α.smooth_localRep e he).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
      have hβ : DifferentiableAt ℝ (localRep β.toFun e) (e x) :=
        ((β.smooth_localRep e he).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
      have hadd : localRep (fun y => α.toFun y + β.toFun y) e =
          fun z => localRep α.toFun e z + localRep β.toFun e z := by
        funext z; ext v; simp [localRep]
      change extDeriv (localRep (fun y => α.toFun y + β.toFun y) e) (e x) =
        extDeriv (localRep α.toFun e) (e x) + extDeriv (localRep β.toFun e) (e x)
      rw [hadd]
      exact extDeriv_fun_add hα hβ
    have hext : ∀ {a b : SmoothForm n X (k + 1)}, (∀ x, a.toFun x = b.toFun x) → a = b := fun {a b} h => by
      cases a; cases b; congr; funext x; exact h x
    exact hext hfun
  map_smul' c α := by
    have hfun : ∀ x, extDerivFun (c • α) x = c • extDerivFun α x := fun x => by
      set e := chartAt (Fin n → ℂ) x
      have he : e ∈ atlas (Fin n → ℂ) X := chart_mem_atlas (Fin n → ℂ) x
      have hx : e x ∈ e.target := e.map_source (mem_chart_source (Fin n → ℂ) x)
      have hα : DifferentiableAt ℝ (localRep α.toFun e) (e x) :=
        ((α.smooth_localRep e he).contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
      have hsm : localRep (fun y => c • α.toFun y) e = fun z => c • localRep α.toFun e z := by
        funext z; ext v; simp [localRep]
      show extDeriv (localRep (fun y => c • α.toFun y) e) (e x) =
        c • extDeriv (localRep α.toFun e) (e x)
      rw [hsm]
      set L : FormAt n k →L[ℝ] FormAt n k :=
        (c • ContinuousLinearMap.id ℂ (FormAt n k)).restrictScalars ℝ
      have hsc : DifferentiableAt ℝ (fun z => c • localRep α.toFun e z) (e x) :=
        L.differentiableAt.comp (e x) hα
      ext v
      rw [extDeriv_apply hsc, ContinuousAlternatingMap.smul_apply, extDeriv_apply hα,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      set Lc : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
      have hev : DifferentiableAt ℝ (fun z => localRep α.toFun e z (j.removeNth v)) (e x) :=
        ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (j.removeNth v)).differentiableAt).comp (e x) hα
      have hcmul : fderiv ℝ (fun z => c * localRep α.toFun e z (j.removeNth v)) (e x) =
          Lc.comp (fderiv ℝ (fun z => localRep α.toFun e z (j.removeNth v)) (e x)) :=
        (Lc.hasFDerivAt.comp (e x) hev.hasFDerivAt).fderiv
      change ((-1 : ℤ) ^ (j : ℕ)) •
          (fderiv ℝ (fun z => c * localRep α.toFun e z (j.removeNth v)) (e x)) (v j) =
        c * (((-1 : ℤ) ^ (j : ℕ)) •
          (fderiv ℝ (fun z => localRep α.toFun e z (j.removeNth v)) (e x)) (v j))
      rw [hcmul]
      simp only [ContinuousLinearMap.comp_apply, Lc, ContinuousLinearMap.coe_restrictScalars',
        _root_.smul_apply, ContinuousLinearMap.id_apply, zsmul_eq_mul, smul_eq_mul]
      ring
    simp only [RingHom.id_apply]
    have hext : ∀ {a b : SmoothForm n X (k + 1)}, (∀ x, a.toFun x = b.toFun x) → a = b := fun {a b} h => by
      cases a; cases b; congr; funext x; exact h x
    exact hext hfun

/-! ### Hodge (p, q) projection and Dolbeault cohomology -/

/-- Scalar weight for decomposing a real-linear slot into (1,0) and (0,1) parts. -/
def hodgeWeight (isHol applyI : Bool) : ℂ :=
  match isHol, applyI with
  | true, false => 1
  | true, true => -Complex.I
  | false, false => 1
  | false, true => Complex.I

private def applyBoolI {n k : ℕ} (ε : Fin k → Bool) (v : Fin k → Fin n → ℂ) :
    Fin k → Fin n → ℂ :=
  fun j => if ε j then Complex.I • v j else v j

private def projPQAlt {n : ℕ} (p q : ℕ) (ω : FormAt n (p + q)) :
    (Fin n → ℂ) [⋀^Fin (p + q)]→ₗ[ℝ] ℂ where
  toFun v :=
    ((2 : ℂ) ^ (p + q))⁻¹ *
      ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
        ∑ ε : Fin (p + q) → Bool,
          (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) *
            ω (applyBoolI ε v)
  map_update_add' v j x y := by
    have hupd : ∀ (ε : Fin (p + q) → Bool) (w : Fin n → ℂ),
        applyBoolI ε (Function.update v j w) =
          Function.update (applyBoolI ε v) j (if ε j then Complex.I • w else w) := fun ε w => by
      ext m; by_cases hm : m = j
      · subst hm; simp [applyBoolI]
      · simp [applyBoolI, hm]
    simp only [hupd]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [← mul_add]
    congr 1
    by_cases h : ε j
    · simp only [h, ↓reduceIte, smul_add]
      exact ω.map_update_add _ _ _ _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ω.map_update_add _ _ _ _
  map_update_smul' v j r x := by
    have hupd : ∀ (ε : Fin (p + q) → Bool) (w : Fin n → ℂ),
        applyBoolI ε (Function.update v j w) =
          Function.update (applyBoolI ε v) j (if ε j then Complex.I • w else w) := fun ε w => by
      ext m; by_cases hm : m = j
      · subst hm; simp [applyBoolI]
      · simp [applyBoolI, hm]
    simp only [Complex.real_smul]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [mul_left_comm]
    congr 1
    rw [hupd, hupd]
    by_cases h : ε j
    · have hsmul : Complex.I • (r • x) = r • (Complex.I • x) := by rw [smul_comm]
      simp [h, hsmul, Complex.real_smul]
    · simp [h, Complex.real_smul]
  map_eq_zero_of_eq' v a b hab hne := by
    set σ := Equiv.swap a b
    have hsum :
        (∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)) =
        -(∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)) := by
      have hreindS :
          (∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
            ∑ ε : Fin (p + q) → Bool,
              (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)) =
          ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
            ∑ ε : Fin (p + q) → Bool,
              (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S.map σ.toEmbedding)) (ε j)) * ω (applyBoolI ε v) := by
        symm
        refine Finset.sum_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_powersetCard] at hS ⊢
          exact ⟨Finset.subset_univ _, by simp [hS.2]⟩
        · intro S₁ _ S₂ _ h
          exact Finset.map_injective σ.toEmbedding h
        · intro S hS
          refine ⟨S.map σ.symm.toEmbedding, ?_, ?_⟩
          · rw [Finset.mem_powersetCard] at hS ⊢
            exact ⟨Finset.subset_univ _, by simp [hS.2]⟩
          · ext j; simp [σ]
        · intro S _; rfl
      conv_lhs => rw [hreindS]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_neg_distrib]
      have hreindE := Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))
        (fun ε : Fin (p + q) → Bool =>
          -((∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)))
      rw [← hreindE]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hprod :
          ∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S.map σ.toEmbedding)) (ε j) =
          ∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε (σ.symm j)) := by
        refine Fintype.prod_equiv σ.symm _ _ fun j => ?_
        simp [σ]
        rfl
      have hval : applyBoolI ε v = (applyBoolI (fun j => ε (σ.symm j)) v) ∘ σ := by
        ext j
        have hvσ : v (σ j) = v j := by
          by_cases hj1 : j = a
          · subst hj1; simp [σ, hab]
          · by_cases hj2 : j = b
            · subst hj2; simp [σ, hab]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
        simp [applyBoolI, σ, hvσ]
      have hperm : ω ((applyBoolI (fun j => ε (σ.symm j)) v) ∘ σ) =
          -(ω (applyBoolI (fun j => ε (σ.symm j)) v)) := by
        have hp := ω.toAlternatingMap.map_perm (applyBoolI (fun j => ε (σ.symm j)) v) σ
        rw [Equiv.Perm.sign_swap hne] at hp
        simpa using hp
      rw [hprod, hval, hperm]
      have harrow : (Equiv.arrowCongr σ (Equiv.refl Bool)) ε = fun j => ε (σ.symm j) := rfl
      rw [harrow]
      ring
    have hzero : (∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)) = 0 :=
      CharZero.eq_neg_self_iff.mp hsum
    rw [hzero, mul_zero]

/-- Hodge (p, q)-type projection on algebraic (p + q)-forms on C^n. -/
def projPQ (n p q : ℕ) : FormAt n (p + q) →L[ℂ] FormAt n (p + q) := by
  have hbound : ∀ (ω : FormAt n (p + q)) (v : Fin (p + q) → Fin n → ℂ),
      ‖projPQAlt p q ω v‖ ≤ (Nat.choose (p + q) p : ℝ) * ‖ω‖ * ∏ j, ‖v j‖ := fun ω v => by
    have hw_norm : ∀ b₁ b₂ : Bool, ‖hodgeWeight b₁ b₂‖ = 1 := fun b₁ b₂ => by
      cases b₁ <;> cases b₂ <;> simp [hodgeWeight]
    have ha_norm : ∀ (ε : Fin (p + q) → Bool) (j : Fin (p + q)), ‖applyBoolI ε v j‖ = ‖v j‖ :=
      fun ε j => by by_cases h : ε j <;> simp [applyBoolI, h, norm_smul]
    show ‖((2 : ℂ) ^ (p + q))⁻¹ *
      ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
        ∑ ε : Fin (p + q) → Bool,
          (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)‖ ≤
      (Nat.choose (p + q) p : ℝ) * ‖ω‖ * ∏ j, ‖v j‖
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have h1 :
        ‖∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)‖ ≤
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            ‖(∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    have h2 :
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            ‖(∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)‖ ≤
        ∑ _S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ _ε : Fin (p + q) → Bool, (‖ω‖ * ∏ j, ‖v j‖) := by
      refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun ε _ => ?_
      rw [norm_mul, norm_prod]
      simp only [hw_norm, Finset.prod_const_one, one_mul]
      exact (ω.le_opNorm (applyBoolI ε v)).trans_eq (by simp [ha_norm])
    have h3 : ((2 : ℝ) ^ (p + q))⁻¹ *
        ∑ _S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ _ε : Fin (p + q) → Bool, (‖ω‖ * ∏ j, ‖v j‖) =
        (Nat.choose (p + q) p : ℝ) * ‖ω‖ * ∏ j, ‖v j‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Finset.card_powersetCard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ (p + q) ≠ 0 := by positivity
      field_simp [hpow]
    calc ((2 : ℝ) ^ (p + q))⁻¹ *
          ‖∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
            ∑ ε : Fin (p + q) → Bool,
              (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI ε v)‖
        ≤ ((2 : ℝ) ^ (p + q))⁻¹ *
          ∑ _S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
            ∑ _ε : Fin (p + q) → Bool, (‖ω‖ * ∏ j, ‖v j‖) := by
          exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (Nat.choose (p + q) p : ℝ) * ‖ω‖ * ∏ j, ‖v j‖ := h3
  exact LinearMap.mkContinuous
    { toFun := fun ω =>
        (projPQAlt p q ω).mkContinuous ((Nat.choose (p + q) p : ℝ) * ‖ω‖) (hbound ω)
      map_add' := fun ω₁ ω₂ => by
        ext v
        change projPQAlt p q (ω₁ + ω₂) v = projPQAlt p q ω₁ v + projPQAlt p q ω₂ v
        simp only [projPQAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
          ContinuousAlternatingMap.add_apply]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ε _ => ?_
        ring
      map_smul' := fun c ω => by
        ext v
        change projPQAlt p q (c • ω) v = c * projPQAlt p q ω v
        simp only [projPQAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        ring }
    (Nat.choose (p + q) p : ℝ)
    (fun ω => (projPQAlt p q ω).mkContinuous_norm_le (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg ω)) (hbound ω))

/-- Global Hodge (p, q)-type projection on smooth (p + q)-forms on a complex manifold. -/
def projPQForm (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (p q : ℕ) : SmoothForm n X (p + q) →ₗ[ℂ] SmoothForm n X (p + q) where
  toFun α :=
    { toFun := fun x => projPQ n p q (α.toFun x)
      smooth_localRep := fun e he => by
        have hcomp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun z => projPQ n p q (localRep α.toFun e z)) e.target :=
          ((projPQ n p q).restrictScalars ℝ).contDiff.comp_contDiffOn (α.smooth_localRep e he)
        refine hcomp.congr fun z hz => ?_
        set x := e.symm z
        set ec := chartAt (Fin n → ℂ) x
        have hec : ec ∈ atlas (Fin n → ℂ) X := chart_mem_atlas (Fin n → ℂ) x
        have hU : (e.symm.trans ec).source ∈ 𝓝 z :=
          (e.symm.trans ec).open_source.mem_nhds ⟨hz, mem_chart_source (Fin n → ℂ) x⟩
        have hmem := HasGroupoid.compatible
          (G := contDiffGroupoid (⊤ : WithTop ℕ∞) (modelWithCornersSelf ℂ (Fin n → ℂ))) he hec
        have htrans : ContDiffOn ℂ (⊤ : WithTop ℕ∞) (ec ∘ e.symm) (e.symm.trans ec).source := by
          simpa [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm] using hmem.1
        have hdiff : DifferentiableAt ℂ (ec ∘ e.symm) z :=
          (htrans.contDiffAt hU).differentiableAt (by simp)
        have hfd : fderiv ℝ (ec ∘ e.symm) z = (fderiv ℂ (ec ∘ e.symm) z).restrictScalars ℝ :=
          (hdiff.hasFDerivAt.restrictScalars ℝ).fderiv
        show (projPQ n p q (α.toFun x)).compContinuousLinearMap (fderiv ℝ (ec ∘ e.symm) z) =
          projPQ n p q ((α.toFun x).compContinuousLinearMap (fderiv ℝ (ec ∘ e.symm) z))
        rw [hfd]
        ext v
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        change ((2 : ℂ) ^ (p + q))⁻¹ *
            ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
              ∑ ε : Fin (p + q) → Bool,
                (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) *
                  α.toFun x (applyBoolI ε fun j => fderiv ℂ (ec ∘ e.symm) z (v j)) =
          ((2 : ℂ) ^ (p + q))⁻¹ *
            ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
              ∑ ε : Fin (p + q) → Bool,
                (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) *
                  α.toFun x (fun j => fderiv ℂ (ec ∘ e.symm) z (applyBoolI ε v j))
        congr 1
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun ε _ => ?_
        congr 2
        ext j
        by_cases h : ε j <;> simp [applyBoolI, h] }
  map_add' α β := by
    have hext : ∀ {a b : SmoothForm n X (p + q)}, (∀ x, a.toFun x = b.toFun x) → a = b := fun {a b} h => by
      cases a; cases b; congr; funext x; exact h x
    exact hext fun x => (projPQ n p q).map_add (α.toFun x) (β.toFun x)
  map_smul' c α := by
    simp only [RingHom.id_apply]
    have hext : ∀ {a b : SmoothForm n X (p + q)}, (∀ x, a.toFun x = b.toFun x) → a = b := fun {a b} h => by
      cases a; cases b; congr; funext x; exact h x
    exact hext fun x => (projPQ n p q).map_smul c (α.toFun x)

/-- Smooth (p, q)-forms on a complex manifold X, defined as the range of the Hodge (p, q)-projection. -/
def SmoothPQForm (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (p q : ℕ) : Submodule ℂ (SmoothForm n X (p + q)) :=
  LinearMap.range (projPQForm n X p q)

/-- The Dolbeault operator dbar : Omega^{p,q}(X) -> Omega^{p,q+1}(X). -/
def dbar (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (p q : ℕ) : SmoothPQForm n X p q →ₗ[ℂ] SmoothPQForm n X p (q + 1) where
  toFun α := ⟨projPQForm n X p (q + 1) (extDerivForm α.1), ⟨extDerivForm α.1, rfl⟩⟩
  map_add' α β := Subtype.ext (by simp)
  map_smul' c α := Subtype.ext (by simp)

/-- Dolbeault cohomology H^{p,q}_{dbar}(X) of a complex manifold X. -/
def DolbeaultCohomology (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (p : ℕ) : ℕ → Type
  | 0 => LinearMap.ker (dbar n X p 0)
  | q + 1 =>
    LinearMap.ker (dbar n X p (q + 1)) ⧸
      (LinearMap.range (dbar n X p q)).comap (LinearMap.ker (dbar n X p (q + 1))).subtype

instance instAddCommGroupDolbeault (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (p : ℕ) : ∀ q, AddCommGroup (DolbeaultCohomology n X p q)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (dbar n X p 0)))
  | q + 1 => inferInstanceAs (AddCommGroup (LinearMap.ker (dbar n X p (q + 1)) ⧸ _))

instance instModuleDolbeault (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (p : ℕ) : ∀ q, Module ℂ (DolbeaultCohomology n X p q)
  | 0 => inferInstanceAs (Module ℂ (LinearMap.ker (dbar n X p 0)))
  | q + 1 => inferInstanceAs (Module ℂ (LinearMap.ker (dbar n X p (q + 1)) ⧸ _))

/-- Hodge number h^{p,q}(X) = dim_C H^{p,q}_{dbar}(X). -/
def hodgeNumber (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (p q : ℕ) : ℕ :=
  Module.finrank ℂ (DolbeaultCohomology n X p q)

/-! ### Kahler forms and Kahler manifolds -/

/-- A smooth 2-form on a complex manifold is a Kahler form if it is real-valued,
J-invariant (type (1,1)), positive definite, and closed (d omega = 0). -/
def IsKahlerForm {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X]
    (ω : SmoothForm n X 2) : Prop :=
  (∀ x u v, (ω.toFun x ![u, v]).im = 0) ∧
  (∀ x u v, ω.toFun x ![Complex.I • u, Complex.I • v] = ω.toFun x ![u, v]) ∧
  (∀ x u, u ≠ 0 → 0 < (ω.toFun x ![u, Complex.I • u]).re) ∧
  extDerivForm ω = 0

/-- A complex manifold is Kahler if it admits a Kahler form. -/
def IsKahlerManifold (n : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X] : Prop :=
  ∃ ω : SmoothForm n X 2, IsKahlerForm ω

/-- There exists a compact connected Kahler manifold not biholomorphic to CP^k
for any k whose Hodge numbers satisfy h^{1,1}(X) = h^{2,2}(X). -/
theorem main :
    ∃ (n : ℕ) (X : Type)
      (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : CompactSpace X) (_ : ConnectedSpace X)
      (_ : ChartedSpace (Fin n → ℂ) X)
      (_ : IsManifold (modelWithCornersSelf ℂ (Fin n → ℂ)) (⊤ : WithTop ℕ∞) X),
      IsKahlerManifold n X ∧
      (∀ k : ℕ, ¬ Nonempty (Biholomorph n k X (CP k))) ∧
      FiniteDimensional ℂ (DolbeaultCohomology n X 1 1) ∧
      FiniteDimensional ℂ (DolbeaultCohomology n X 2 2) ∧
      hodgeNumber n X 1 1 = hodgeNumber n X 2 2 := by
  sorry

end

end OMA.S_mo_96828
