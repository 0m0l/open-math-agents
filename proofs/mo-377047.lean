import OMAStatements.S_mo_377047

-- Problem: mo-377047
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377047.main) := by ...). No sorry, no axiom, no native_decide.

open OMA.S_mo_377047 Set Function Filter Topology Module Manifold
open scoped ContDiff Manifold
noncomputable section
namespace FiberTrans
section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem dim_level (s : Set X) (F : X → Y) (b : Y)
    (h : ∀ x ∈ s, F x = b ∧ ContDiffAt ℝ 1 F x ∧ Surjective (fderiv ℝ F x)) :
    dimH s ≤ ↑(finrank ℝ X - finrank ℝ Y) := by
  haveI := FiniteDimensional.complete ℝ X
  have localBound : ∀ x : s, ∃ u ∈ 𝓝 x.val,
      dimH (s ∩ u) ≤ ↑(finrank ℝ X - finrank ℝ Y) := by
    rintro ⟨x,hx⟩
    obtain ⟨hb,hc,hs⟩ := h x hx
    have hd := hc.hasStrictFDerivAt one_ne_zero
    have hr := LinearMap.range_eq_top.mpr hs
    let e := hd.implicitToOpenPartialHomeomorph F _ hr
    obtain ⟨K,t,ht,hl⟩ := (hd.to_implicitFunction hr).exists_lipschitzOnWith
    have he : Tendsto (fun z => (e z).2) (𝓝 x) (𝓝 0) := by
      simpa [e] using (e.continuousAt (hd.mem_implicitToOpenPartialHomeomorph_source hr)).snd.tendsto
    refine ⟨_, inter_mem (he ht) (hd.eq_implicitFunction hr), ?_⟩
    refine (dimH_mono ?_).trans (hl.dimH_image_le.trans
      ((dimH_mono (subset_univ t)).trans ?_))
    · rintro z ⟨hz,htz,hez⟩
      exact ⟨(e z).2, htz, by rw [hb, ← (h z hz).1]; exact hez⟩
    · rw [Real.dimH_univ_eq_finrank]
      have hdim := (fderiv ℝ F x).toLinearMap.finrank_range_add_finrank_ker
      rw [hr, finrank_top] at hdim
      exact Nat.cast_le.mpr (by omega)
  choose u hu hdim using localBound
  have lind : IsLindelof s := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨r,hr,hcov⟩ := lind.elim_countable_subcover (fun i => interior (u i))
    (fun _ => isOpen_interior) fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩
  refine (dimH_mono (show s ⊆ ⋃ i ∈ r, s ∩ u i from ?_)).trans ?_
  · intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨i,hi,hx,interior_subset hxi⟩
  · rw [dimH_bUnion hr]
    exact iSup₂_le fun i _ => hdim i

open ContinuousLinearMap in
theorem triangular {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : X → Y} {g : X → Z} {T : X → V →L[ℝ] Z} {x : X} (v : V)
    (hh : ContDiffAt ℝ 1 h x) (hg : ContDiffAt ℝ 1 g x) (ht : ContDiffAt ℝ 1 T x)
    (hs : Surjective (fderiv ℝ h x)) (hs' : Surjective (T x)) :
    let F := fun p : X × V => (h p.1, g p.1 + T p.1 p.2)
    ContDiffAt ℝ 1 F (x,v) ∧ Surjective (fderiv ℝ F (x,v)) := by
  constructor
  · exact (hh.comp _ contDiffAt_fst).prodMk ((hg.comp _ contDiffAt_fst).add
      ((ht.comp _ contDiffAt_fst).clm_apply contDiffAt_snd))
  · have dh := (hh.differentiableAt one_ne_zero).hasFDerivAt.comp (f := Prod.fst) (x,v) hasFDerivAt_fst
    have dg := (hg.differentiableAt one_ne_zero).hasFDerivAt.comp (f := Prod.fst) (x,v) hasFDerivAt_fst
    have dt := (ht.differentiableAt one_ne_zero).hasFDerivAt.comp (f := Prod.fst) (x,v) hasFDerivAt_fst
    erw [(dh.prodMk (dg.add (dt.clm_apply hasFDerivAt_snd))).fderiv]
    rintro ⟨y,z⟩
    obtain ⟨u,hu⟩ := hs y
    obtain ⟨w,hw⟩ := hs' (z - fderiv ℝ g x u - fderiv ℝ T x u v)
    refine ⟨(u,w), Prod.ext hu ?_⟩
    change fderiv ℝ g x u + (T x w + fderiv ℝ T x u v) = z
    rw [hw]
    abel

abbrev Inc (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  ((X × Y) × (Z →L[ℝ] ℝ)) × (X →L[ℝ] Y)

open ContinuousLinearMap in
def incidence (H : X × Y → Z) (w : Z) (p : Inc X Y Z) :=
  ((H p.1.1, p.1.2 w),
   (p.1.2.comp (fderiv ℝ H p.1.1)).comp (inl ℝ X Y) +
   ((p.1.2.comp (fderiv ℝ H p.1.1)).comp (inr ℝ X Y)).comp p.2)

open ContinuousLinearMap in
theorem regular_inc {H : X × Y → Z} {w : Z} {p : Inc X Y Z}
    (hc : ContDiffAt ℝ ∞ H p.1.1) (hs : Surjective (fderiv ℝ H p.1.1))
    (hp : incidence H w p = ((0,1),0)) :
    ContDiffAt ℝ 1 (incidence H w) p ∧ Surjective (fderiv ℝ (incidence H w) p) := by
  rcases p with ⟨⟨r,a⟩,L⟩
  let D := fderiv ℝ H r
  have ha : a w = 1 := congrArg (fun z => z.1.2) hp
  have hz : ∀ u, a (D (u,L u)) = 0 := by
    intro u
    have e := D.map_add (u,0) (0,L u)
    rw [Prod.mk_add_mk, add_zero, zero_add] at e
    rw [e,map_add]
    exact congrArg (fun z => z.2 u) hp
  obtain ⟨⟨u,v⟩,hu⟩ := hs w
  have hv : a (D (0,v - L u)) = 1 := by
    have e := D.map_sub (u,v) (u,L u)
    rw [Prod.mk_sub_mk, sub_self] at e
    rw [e,map_sub,hz,sub_zero,show D (u,v) = w from hu,ha]
  let A := fun z : (X × Y) × (Z →L[ℝ] ℝ) => z.2.comp (fderiv ℝ H z.1)
  have hA : ContDiffAt ℝ 1 A (r,a) :=
    contDiffAt_snd.clm_comp ((hc.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).comp _ contDiffAt_fst)
  apply triangular (h := fun z : (X × Y) × (Z →L[ℝ] ℝ) => (H z.1,z.2 w))
    (g := fun z => (A z).comp (inl ℝ X Y))
    (T := fun z => compL ℝ X Y ℝ ((A z).comp (inr ℝ X Y))) L
  · exact ((hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp _ contDiffAt_fst).prodMk
      (contDiffAt_snd.clm_apply contDiffAt_const)
  · exact hA.clm_comp contDiffAt_const
  · exact contDiffAt_const.clm_apply (hA.clm_comp contDiffAt_const)
  · have dh := (hc.differentiableAt (by simp)).hasFDerivAt.comp (r,a) hasFDerivAt_fst
    have da := (apply ℝ ℝ w).hasFDerivAt.comp (r,a) hasFDerivAt_snd
    erw [(dh.prodMk da).fderiv]
    rintro ⟨z,t⟩
    obtain ⟨b,hb⟩ := hs z
    refine ⟨(b,t • a), Prod.ext hb ?_⟩
    change t * a w = t
    rw [ha,mul_one]
  · intro l
    refine ⟨l.smulRight (v - L u), ?_⟩
    ext x
    change a (D (0,l x • (v - L u))) = l x
    rw [show ((0 : X),l x • (v - L u)) = l x • ((0 : X),v - L u) by simp,
      map_smul,map_smul,hv,smul_eq_mul,mul_one]

open TopologicalSpace
theorem annihilator (D : X →L[ℝ] Z) (hd : ¬ Surjective D) :
    ∃ (n : ℕ) (a : Z →L[ℝ] ℝ), a (denseSeq Z n) = 1 ∧ ∀ x, a (D x) = 0 := by
  have h : D.toLinearMap.range < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hd)
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top h inferInstance
  let g : Z →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hn : {z | g z ≠ 0}.Nonempty := by
    by_contra h0
    apply hf
    ext z
    exact Classical.byContradiction fun hz => h0 ⟨z,hz⟩
  obtain ⟨n,hn⟩ := (denseRange_denseSeq Z).exists_mem_open (isOpen_ne_fun g.continuous continuous_const) hn
  refine ⟨n,(g (denseSeq Z n))⁻¹ • g,inv_mul_cancel₀ hn, fun x => ?_⟩
  have hx : f (D x) ∈ Submodule.map f D.toLinearMap.range :=
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)
  rw [he,Submodule.mem_bot] at hx
  change _ * f (D x) = _
  rw [hx,mul_zero]

def graph (p : Y × (X →L[ℝ] Y)) (x : X) := (x,p.1 + p.2 x)

theorem dense_graph (H : X × Y → Z) :
    Dense {p : Y × (X →L[ℝ] Y) | ∀ x, H (graph p x) = 0 →
      ContDiffAt ℝ ∞ H (graph p x) → Surjective (fderiv ℝ H (graph p x)) →
      Surjective (fderiv ℝ (H ∘ graph p) x)} := by
  have dg (p : Y × (X →L[ℝ] Y)) (x : X) (hc : ContDiffAt ℝ ∞ H (graph p x)) :
      ∀ u, fderiv ℝ (H ∘ graph p) x u = fderiv ℝ H (graph p x) (u,p.2 u) := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (p.2.hasFDerivAt.const_add p.1)
    intro u
    rw [fderiv_comp x (hc.differentiableAt (by simp)) h.differentiableAt]
    unfold graph
    erw [h.fderiv]
    rfl
  cases subsingleton_or_nontrivial Y
  · apply dense_univ.mono
    intro p _ x _ hc hs z
    obtain ⟨⟨u,v⟩,hu⟩ := hs z
    exact ⟨u, by rw [dg p x hc,Subsingleton.elim (p.2 u) v]; exact hu⟩
  let s (n : ℕ) := {p : Inc X Y Z | ContDiffAt ℝ ∞ H p.1.1 ∧
    Surjective (fderiv ℝ H p.1.1) ∧ incidence H (denseSeq Z n) p = ((0,1),0)}
  let P := fun p : Inc X Y Z => (p.1.1.2 - p.2 p.1.1.1,p.2)
  have hP : ContDiff ℝ 1 P := by unfold P; fun_prop
  have bd : dimH (⋃ n, P '' s n) ≤ ↑(finrank ℝ (Y × (X →L[ℝ] Y)) - 1) := by
    rw [dimH_iUnion]
    refine iSup_le fun n => le_trans (dimH_image_le_of_locally_lipschitzOn ?_) ?_
    · intro p _
      obtain ⟨K,t,ht,hl⟩ := (hP.contDiffAt (x := p)).exists_lipschitzOnWith
      exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
    · refine (dim_level (s n) (incidence H (denseSeq Z n)) ((0,1),0)
        (fun p hp => ⟨hp.2.2,regular_inc hp.1 hp.2.1 hp.2.2⟩)).trans ?_
      have rank (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
          finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
        rw [← LinearMap.toContinuousLinearMap.finrank_eq,finrank_linearMap,finrank_self,mul_one]
      simp only [Inc,finrank_prod,rank,finrank_self]
      exact Nat.cast_le.mpr (by omega)
  apply (dense_compl_of_dimH_lt_finrank (bd.trans_lt (Nat.cast_lt.mpr
    (Nat.sub_lt finrank_pos one_pos)))).mono
  intro p hp x hx hc hs
  by_contra hd
  obtain ⟨n,a,ha,he⟩ := annihilator _ hd
  apply hp
  refine mem_iUnion.mpr ⟨n, ((graph p x,a),p.2), ⟨hc,hs,Prod.ext (Prod.ext hx ha) ?_⟩, ?_⟩
  · ext u
    specialize he u
    rw [dg p x hc u] at he
    simp only [incidence,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,← map_add,
      Prod.mk_add_mk,add_zero,zero_add]
    exact he
  · simp [P,graph]
end

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem surj_open : IsOpen {D : X →L[ℝ] Y | Surjective D} := by
  haveI := FiniteDimensional.complete ℝ Y
  apply isOpen_iff_mem_nhds.mpr
  intro D hd
  obtain ⟨r,hr⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  let R : Y →L[ℝ] X := LinearMap.toContinuousLinearMap r
  have e : D.comp R = 1 := ContinuousLinearMap.ext fun x => LinearMap.congr_fun hr x
  have h : Continuous (fun L : X →L[ℝ] Y => L.comp R) := by fun_prop
  filter_upwards [h.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds
    (show IsUnit (D.comp R) by rw [e]; exact isUnit_one))] with L hl
  exact Surjective.of_comp (ContinuousLinearMap.isUnit_iff_bijective.mp hl).2

end

theorem tube {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
    {K : Set U} (hk : IsCompact K) {t : T} {R : T → U → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z : T × U in 𝓝 (t,x), R z.1 z.2) :
    ∀ᶠ y in 𝓝 t, ∀ x ∈ K, R y x := by
  obtain ⟨u,v,hu,_,htu,hv,hr⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) hk
    (isOpen_interior (s := {z : T × U | R z.1 z.2})) (by
      rintro ⟨a,x⟩ ⟨ha,hx⟩
      change a = t at ha
      subst a
      exact mem_interior_iff_mem_nhds.mpr (h x hx))
  filter_upwards [hu.mem_nhds (htu rfl)] with y hy x hx
  exact interior_subset (s := {z : T × U | R z.1 z.2}) (hr (show (y,x) ∈ u ×ˢ v from ⟨hy,hv hx⟩))

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem jet (F : X → Y → Z) (p : X × Y) (h : ContDiffAt ℝ ∞ (uncurry F) p) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun z : X × Y => iteratedFDeriv ℝ j (F z.1) z.2) p := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Y Z).symm.contDiff.contDiffAt.comp _ h
  | succ j ih =>
    have h' : ContDiffAt ℝ ∞ (fun z : X × Y => fderiv ℝ (iteratedFDeriv ℝ j (F z.1)) z.2) p := by
      apply ContDiffAt.fderiv (f := fun z : X × Y => iteratedFDeriv ℝ j (F z.1))
        (g := Prod.snd) _ contDiffAt_snd (n := ∞) (by simp)
      exact ih.comp (f := fun z : (X × Y) × Y => (z.1.1,z.2)) (p,p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    simp only [iteratedFDeriv_succ_eq_comp_left,comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Y) Z).symm.contDiff.contDiffAt.comp _ h'
end

section
variable {b m n c i j : ℕ} {B M N : Type}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {p : M → B} {q : N → B}
local instance weak : TopologicalSpace (BundleMaps m n B M N p q) := weakCInfTopology m n B M N p q

theorem family_cont {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (F : P → (BundleMaps m n B M N p q))
    (hf : ContMDiff (𝓘(ℝ,P).prod (𝓡 m)) (𝓡 n) ∞ (fun z : P × M => (F z.1).val z.2)) :
    Continuous F := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨g,k,e,d,K,ε,he,hd,hK,hKe,hg,_,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change F t ∈ weakBasicSet _ _ _ _ _ _ _ g k e d K ε at ht
  have h : ∀ᶠ a in 𝓝 t, ∀ x ∈ K, (F a).val (e.symm x) ∈ d.source ∧
      ∀ l ≤ k, ‖iteratedFDeriv ℝ l (d ∘ (F a).val ∘ e.symm) x -
        iteratedFDeriv ℝ l (d ∘ g.val ∘ e.symm) x‖ < ε := by
    apply tube hK
    intro x hx
    have he' := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓡 m) he (hKe hx)
    have h1 : ContMDiffAt 𝓘(ℝ,P × Euc m) (𝓡 n) ∞
        (fun z => (F z.1).val (e.symm z.2)) (t,x) :=
      (hf _).comp (f := fun z : P × Euc m => (z.1,e.symm z.2)) _
        ((contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
          (he'.comp _ (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)))
    refine Eventually.and (h1.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (ht.1 x hx))) ?_
    apply (eventually_all_finite (finite_Iic k)).mpr
    intro l hl
    have h2 := (jet (fun a => d ∘ (F a).val ∘ e.symm) (t,x)
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (I := 𝓡 n) hd (ht.1 x hx)).comp_of_eq h1 rfl)) l).continuousAt
    have h3 := (jet (fun _ : P => d ∘ g.val ∘ e.symm) (t,x)
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (I := 𝓡 n) hd (hg x hx)).comp_of_eq
          ((g.property.1 _).comp_of_eq (he'.comp (f := Prod.snd) (t,x) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)) rfl) rfl)) l).continuousAt
    exact (h2.sub h3).norm.preimage_mem_nhds (gt_mem_nhds (ht.2 l hl x hx))
  filter_upwards [h] with a ha
  exact ⟨fun x hx => (ha x hx).1, fun l hl x hx => (ha x hx).2 l hl⟩

variable {e : OpenPartialHomeomorph M (Euc m)} {d : OpenPartialHomeomorph N (Euc n)}
  {x : Euc m}

theorem joint (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N) (hx : x ∈ e.target)
    (f : (BundleMaps m n B M N p q)) (hf : f.val (e.symm x) ∈ d.source) (l : ℕ) :
    (∀ᶠ z : (BundleMaps m n B M N p q) × Euc m in 𝓝 (f,x), z.1.val (e.symm z.2) ∈ d.source) ∧
    ContinuousAt (fun z : (BundleMaps m n B M N p q) × Euc m => iteratedFDeriv ℝ l (d ∘ z.1.val ∘ e.symm) z.2) (f,x) := by
  have hc := (f.property.1 _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he hx)
  obtain ⟨K,hK,hxK,hKe⟩ := exists_compact_subset (isOpen_interior
    (s := e.target ∩ (f.val ∘ e.symm) ⁻¹' d.source))
    (mem_interior_iff_mem_nhds.mpr (inter_mem (e.open_target.mem_nhds hx)
      (hc.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hf))))
  have aux (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z : (BundleMaps m n B M N p q) × Euc m in 𝓝 (f,x),
      z.1.val (e.symm z.2) ∈ d.source ∧
      dist (iteratedFDeriv ℝ l (d ∘ z.1.val ∘ e.symm) z.2)
        (iteratedFDeriv ℝ l (d ∘ f.val ∘ e.symm) z.2) < ε := by
    let U := weakBasicSet m n B M N p q f l e d K ε
    have hu : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨f,l,e,d,K,ε,he,hd,hK,fun y hy => (interior_subset (hKe hy)).1,
        fun y hy => (interior_subset (hKe hy)).2,hε,rfl⟩
    have hfu : f ∈ U := ⟨fun y hy => (interior_subset (hKe hy)).2,
      fun _ _ _ _ => by simpa using hε⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hu.mem_nhds hfu),
      continuousAt_snd.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hxK)] with z hz hy
    rw [dist_eq_norm]
    exact ⟨hz.1 _ hy,hz.2 l le_rfl _ hy⟩
  refine ⟨(aux 1 one_pos).mono fun _ h => h.1, ?_⟩
  have h1 := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas hd hf).comp_of_eq hc rfl)
  have h2 := (jet (fun _ : ℝ => d ∘ f.val ∘ e.symm) (0,x)
    (h1.comp (f := Prod.snd) (0,x) contDiffAt_snd) l).continuousAt.comp
      (f := fun z : (BundleMaps m n B M N p q) × Euc m => ((0 : ℝ),z.2)) (x := (f,x))
      (continuousAt_const.prodMk_nhds continuousAt_snd)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [aux _ (half_pos hε), Metric.tendsto_nhds.mp h2 (ε/2) (half_pos hε)]
    with z hz hz'
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hz.2 hz').trans_eq (add_halves ε))

def good (p : M → B) (q : N → B) (e : OpenPartialHomeomorph M (Euc m))
    (d : OpenPartialHomeomorph N (Euc n)) (π : Euc n →L[ℝ] (Fin c → ℝ))
    (K : Set (Euc m)) (C : Set N) : Set (BundleMaps m n B M N p q) :=
  {f | ∀ x ∈ K, f.val (e.symm x) ∈ C →
    Surjective (π.comp (fderiv ℝ (d ∘ f.val ∘ e.symm) x))}

theorem eval_cont (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    (hx : x ∈ e.target) (f : (BundleMaps m n B M N p q)) :
    ContinuousAt (fun z : (BundleMaps m n B M N p q) × Euc m => z.1.val (e.symm z.2)) (f,x) := by
  let d := chartAt (Euc n) (f.val (e.symm x))
  have h : f.val (e.symm x) ∈ d.source := mem_chart_source _ _
  obtain ⟨hs,hc⟩ := joint he (IsManifold.chart_mem_maximalAtlas _ (I := 𝓡 n)) hx f h 0
  have h0 : ContinuousAt (fun z : (BundleMaps m n B M N p q) × Euc m => d (z.1.val (e.symm z.2))) (f,x) := by
    simpa only [Function.comp_def,continuousMultilinearCurryFin0_apply,iteratedFDeriv_zero_apply]
      using (continuousMultilinearCurryFin0 ℝ (Euc m) (Euc n)).continuous.continuousAt.comp hc
  apply ((d.symm.continuousAt (d.map_source h)).comp (x := (f,x))
    (f := fun z : (BundleMaps m n B M N p q) × Euc m => d (z.1.val (e.symm z.2))) h0).congr
  filter_upwards [hs] with z hz
  exact d.left_inv hz

theorem good_open (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N)
    (π : Euc n →L[ℝ] (Fin c → ℝ))
    {K : Set (Euc m)} (hk : IsCompact K) (hke : K ⊆ e.target)
    {C : Set N} (hc : IsClosed C) (hcd : C ⊆ d.source) :
    IsOpen (good p q e d π K C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  apply tube hk (R := fun g : (BundleMaps m n B M N p q) => fun u => g.val (e.symm u) ∈ C →
    Surjective (π.comp (fderiv ℝ (d ∘ g.val ∘ e.symm) u)))
  intro u hu
  by_cases hy : f.val (e.symm u) ∈ C
  · have h1 := (joint he hd (hke hu) f (hcd hy) 1).2
    have h2 : ContinuousAt (fun z : (BundleMaps m n B M N p q) × Euc m =>
        fderiv ℝ (d ∘ z.1.val ∘ e.symm) z.2) (f,u) := by
      have eq (F : Euc m → Euc n) (x : Euc m) :
          continuousMultilinearCurryFin1 ℝ (Euc m) (Euc n) (iteratedFDeriv ℝ 1 F x) =
          fderiv ℝ F x := by ext; simp [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
      simpa only [Function.comp_def,eq] using
        (continuousMultilinearCurryFin1 ℝ (Euc m) (Euc n)).continuous.continuousAt.comp h1
    have h3 := (continuousAt_const (y := π)).clm_comp h2
    filter_upwards [h3.preimage_mem_nhds (surj_open.mem_nhds (hf u hu hy))] with z hz _
    exact hz
  · filter_upwards [(eval_cont he (hke hu) f).preimage_mem_nhds
      (hc.isOpen_compl.mem_nhds hy)] with z hz h
    exact (hz h).elim

variable [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace (Euc b) B] [IsManifold (𝓡 b) ∞ B]

structure Box (b n j : ℕ) {B N : Type}
    [TopologicalSpace B] [ChartedSpace (Euc b) B]
    [TopologicalSpace N] [ChartedSpace (Euc n) N] (q : N → B) where
  U : Set B
  D : N → B × Euc j
  R : B × Euc j → N
  op : IsOpen U
  smooth : ContMDiff (𝓡 n) (𝓡 b) ∞ q
  hd : ContMDiffOn (𝓡 n) ((𝓡 b).prod (𝓡 j)) ∞ D (q ⁻¹' U)
  hr : ContMDiffOn ((𝓡 b).prod (𝓡 j)) (𝓡 n) ∞ R (U ×ˢ univ)
  left : ∀ x, q x ∈ U → (D x).1 = q x ∧ R (D x) = x
  right : ∀ z, z.1 ∈ U → q (R z) = z.1 ∧ D (R z) = z

theorem box_at (h : IsSmoothFiberBundle b n j B N q) (y : B) :
    ∃ t : Box b n j q, y ∈ t.U := by
  obtain ⟨U,D,R,ho,hy,hd,hr,hl,hi⟩ := h.2.2.2 y
  exact ⟨⟨U,D,R,ho,h.2.1,hd,hr,hl,fun z hz => hi z ⟨hz,trivial⟩⟩,hy⟩

variable (t : Box b n j q)

theorem Box.dc {y : N} (hy : q y ∈ t.U) :
    ContMDiffAt (𝓡 n) ((𝓡 b).prod (𝓡 j)) ∞ t.D y :=
  t.hd.contMDiffAt ((t.op.preimage t.smooth.continuous).mem_nhds hy)

theorem Box.rc {z : B × Euc j} (hz : z.1 ∈ t.U) :
    ContMDiffAt ((𝓡 b).prod (𝓡 j)) (𝓡 n) ∞ t.R z :=
  t.hr.contMDiffAt ((t.op.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩)

def move (f : (BundleMaps m n B M N p q)) (x : M) (y : Euc j) :=
  t.R (p x,(t.D (f.val x)).2 + y)

theorem move_zero (f : (BundleMaps m n B M N p q)) {x : M} (hx : p x ∈ t.U) :
    move t f x 0 = f.val x := by
  have h := t.left (f.val x) (by rwa [f.property.2])
  unfold move
  rw [add_zero,← f.property.2 x,← h.1,Prod.mk.eta,h.2]


theorem perturb (hp : ContMDiff (𝓡 m) (𝓡 b) ∞ p)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    {K : Set (Euc m)} (hk : IsCompact K) (hke : K ⊆ e.target)
    (ht : ∀ u ∈ K, p (e.symm u) ∈ t.U) (f : (BundleMaps m n B M N p q)) :
    ∃ F : (Euc j × (Euc m →L[ℝ] Euc j)) → (BundleMaps m n B M N p q), Continuous F ∧ F 0 = f ∧
      ∀ a u, u ∈ K → ∀ᶠ v in 𝓝 u,
        (F a).val (e.symm v) = move t f (e.symm v) (a.1 + a.2 v) := by
  classical
  letI := ChartedSpace.locallyCompactSpace (Euc m) M
  let W := e.source ∩ p ⁻¹' t.U
  have ho : IsOpen W := e.open_source.inter (t.op.preimage hp.continuous)
  have hs : e.symm '' K ⊆ W := image_subset_iff.mpr
    fun u hu => ⟨e.map_target (hke hu),ht u hu⟩
  have hK := (hk.image_of_continuousOn (e.continuousOn_symm.mono hke)).isClosed
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 m) (n := ⊤)
    ho.isClosed_compl hK (disjoint_compl_left.mono_right hs)
  let G (a : (Euc j × (Euc m →L[ℝ] Euc j))) (z : M) := if z ∈ W then
      move t f z (χ z • (a.1 + a.2 (e z))) else f.val z
  have hg : ContMDiff (𝓘(ℝ,(Euc j × (Euc m →L[ℝ] Euc j))).prod (𝓡 m)) (𝓡 n) ∞ (uncurry G) := by
    rintro ⟨a,z⟩
    by_cases hz : z ∈ W
    · have hz' : q (f.val z) ∈ t.U := by rw [f.property.2]; exact hz.2
      have hD := ((t.dc hz').comp z (f.property.1 z)).snd
      have he' := contMDiffAt_of_mem_maximalAtlas he hz.1
      have ha : ContMDiffAt (𝓘(ℝ,(Euc j × (Euc m →L[ℝ] Euc j))).prod (𝓡 m)) 𝓘(ℝ,(Euc j × (Euc m →L[ℝ] Euc j))) ∞ Prod.fst (a,z) :=
        contMDiffAt_fst
      have hz'' : ContMDiffAt (𝓘(ℝ,(Euc j × (Euc m →L[ℝ] Euc j))).prod (𝓡 m)) (𝓡 m) ∞ Prod.snd (a,z) :=
        contMDiffAt_snd
      have ha1 := (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).comp (a,z) ha
      have ha2 := (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd).comp (a,z) ha
      have hA := (χ.contMDiff z).comp (a,z) hz''
      have hB := ha1.add (ha2.clm_apply (he'.comp (a,z) hz''))
      have hC := ((hp z).comp (a,z) hz'').prodMk
        ((hD.comp (a,z) hz'').add (hA.smul hB))
      apply ((t.rc (z := (_, _)) hz.2).comp_of_eq hC rfl).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.preimage_mem_nhds (ho.mem_nhds hz)] with y hy
      exact if_pos hy
    · apply ((f.property.1 z).comp (f := Prod.snd) (a,z) contMDiffAt_snd).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        (h0.filter_mono (nhds_le_nhdsSet (show z ∈ Wᶜ from hz)))] with y hy
      change χ y.2 = 0 at hy
      change G y.1 y.2 = f.val y.2
      unfold G
      split
      · rename_i h
        rw [hy,zero_smul,move_zero t f h.2]
      · rfl
  have hG (a : (Euc j × (Euc m →L[ℝ] Euc j))) : ContMDiff (𝓡 m) (𝓡 n) ∞ (G a) ∧ ∀ z, q (G a z) = p z := by
    constructor
    · exact hg.comp (f := fun z => (a,z)) (contMDiff_const.prodMk contMDiff_id)
    · intro z
      unfold G
      split
      · rename_i h
        exact (t.right (_,_) h.2).1
      · exact f.property.2 z
  refine ⟨fun a => ⟨G a,hG a⟩,family_cont _ hg,Subtype.ext (funext fun z => ?_),?_⟩
  · change G 0 z = f.val z
    unfold G
    split
    · rename_i h
      simp [move_zero t f h.2]
    · rfl
  · intro a u hu
    have he' := e.symm.continuousAt (hke hu)
    filter_upwards [he'.preimage_mem_nhds (ho.mem_nhds (hs (mem_image_of_mem _ hu))),
      he'.preimage_mem_nhds (h1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hu))),
      e.open_target.mem_nhds (hke hu)] with v hv hv1 hv2
    change χ (e.symm v) = 1 at hv1
    change G a (e.symm v) = _
    unfold G
    change e.symm v ∈ W at hv
    rw [if_pos hv,hv1,one_smul,e.right_inv hv2]

theorem split_surj {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {G : Y → X} {x : X} {y : Y}
    (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G y)
    (he : G y = x) (hi : F ∘ G =ᶠ[𝓝 y] id) :
    Surjective (fderiv ℝ F x) := by
  subst x
  have e := hi.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),fderiv_id] at e
  exact fun v => ⟨fderiv ℝ G y v,congrArg (fun D : Y →L[ℝ] Y => D v) e⟩

def chartMove (e : OpenPartialHomeomorph M (Euc m)) (f : (BundleMaps m n B M N p q)) (z : Euc m × Euc j) :=
  move t f (e.symm z.1) z.2

theorem move_submersion (hp : IsSmoothFiberBundle b m i B M p)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N)
    (f : (BundleMaps m n B M N p q)) (z : Euc m × Euc j) (hx : z.1 ∈ e.target)
    (ht : p (e.symm z.1) ∈ t.U) (hy : chartMove t e f z ∈ d.source) :
    ContDiffAt ℝ ∞ (d ∘ chartMove t e f) z ∧
    Surjective (fderiv ℝ (d ∘ chartMove t e f) z) := by
  let x := e.symm z.1
  let y := chartMove t e f z
  have hq : q y = p x := (t.right (p x, (t.D (f.val x)).2 + z.2) ht).1
  have hfx : q (f.val x) ∈ t.U := by rw [f.property.2]; exact ht
  have hX : ContMDiffAt 𝓘(ℝ,Euc m × Euc j) (𝓡 m) ∞ (fun v => e.symm v.1) z :=
    (contMDiffAt_symm_of_mem_maximalAtlas he hx).comp (f := Prod.fst) z
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
  have hD := ((t.dc hfx).comp x (f.property.1 x)).snd
  have hY : ContMDiffAt 𝓘(ℝ,Euc m × Euc j) (𝓡 n) ∞ (chartMove t e f) z :=
    (t.rc (z := (p x, (t.D (f.val x)).2 + z.2)) ht).comp_of_eq
      (((hp.2.1 x).comp_of_eq hX rfl).prodMk ((hD.comp_of_eq hX rfl).add
        (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))) rfl
  have hf := contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas hd hy).comp z hY)
  refine ⟨hf,?_⟩
  obtain ⟨s,hs⟩ := box_at hp (p x)
  let L := fun v : N => s.R (q v,(s.D x).2)
  have hL : L y = x := by
    unfold L
    rw [hq,← (s.left x hs).1,Prod.mk.eta,(s.left x hs).2]
  have hLc : ContMDiffAt (𝓡 n) (𝓡 m) ∞ L y :=
    (s.rc (z := (p x,(s.D x).2)) hs).comp_of_eq
      ((t.smooth y).prodMk contMDiffAt_const) (by simp [hq])
  let G := fun v : N => (e (L v), (t.D v).2 - (t.D (f.val (L v))).2)
  have hG : ContMDiffAt (𝓡 n) 𝓘(ℝ,Euc m × Euc j) ∞ G y :=
    ((contMDiffAt_of_mem_maximalAtlas he (e.map_target hx)).comp_of_eq hLc hL).prodMk_space
      ((t.dc (y := y) (by rw [hq]; exact ht)).snd.sub (hD.comp_of_eq hLc hL))
  have hgy : G y = z := by
    unfold G
    rw [hL,show t.D y = (p x,(t.D (f.val x)).2 + z.2) from (t.right _ ht).2]
    exact Prod.ext (e.right_inv hx) (add_sub_cancel_left _ _)
  refine split_surj (G := G ∘ d.symm) (y := d y) hf
    (contMDiffAt_iff_contDiffAt.mp (hG.comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas hd (d.map_source hy)) (d.left_inv hy)))
    (by rw [comp_apply,d.left_inv hy,hgy]) ?_
  have hlocal : ∀ᶠ v in 𝓝 y, chartMove t e f (G v) = v := by
    filter_upwards [hLc.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (hL.symm ▸ e.map_target hx : L y ∈ e.source)),
      (t.op.preimage t.smooth.continuous).mem_nhds (show y ∈ q ⁻¹' t.U from show q y ∈ t.U by rw [hq]; exact ht),
      (s.op.preimage t.smooth.continuous).mem_nhds (show y ∈ q ⁻¹' s.U from show q y ∈ s.U by rw [hq]; exact hs)]
      with v hv hv' hv''
    have hvl : p (L v) = q v := (s.right (q v,(s.D x).2) hv'').1
    change t.R (p (e.symm (e (L v))), (t.D (f.val (e.symm (e (L v))))).2 +
      ((t.D v).2 - (t.D (f.val (L v))).2)) = v
    rw [e.left_inv hv,add_sub_cancel,hvl,← (t.left v hv').1,Prod.mk.eta,(t.left v hv').2]
  have hh := (d.symm.continuousAt (d.map_source hy)).tendsto
  rw [d.left_inv hy] at hh
  filter_upwards [hh.eventually hlocal,d.eventually_right_inverse (d.map_source hy)] with u hu hu'
  exact (congrArg d hu).trans hu'

theorem good_dense (hp : IsSmoothFiberBundle b m i B M p)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N)
    {π : Euc n →L[ℝ] (Fin c → ℝ)} (hπ : Surjective π)
    {K : Set (Euc m)} (hk : IsCompact K) (hke : K ⊆ e.target)
    (ht : ∀ u ∈ K, p (e.symm u) ∈ t.U)
    {C : Set N} (hcd : C ⊆ d.source) (hz : ∀ y ∈ C, π (d y) = 0) :
    Dense (good p q e d π K C) := by
  intro f
  obtain ⟨F,hF,h0,hg⟩ := perturb t hp.2.1 he hk hke ht f
  let H := π ∘ d ∘ chartMove t e f
  rw [← h0]
  apply map_mem_closure hF (dense_graph H 0)
  intro a ha u hu hy
  have eq : (d ∘ (F a).val ∘ e.symm) =ᶠ[𝓝 u] ((d ∘ chartMove t e f) ∘ graph a) := by
    filter_upwards [hg a u hu] with v hv
    exact congrArg d hv
  have hm : chartMove t e f (graph a u) ∈ C := by
    rw [(hg a u hu).self_of_nhds] at hy
    exact hy
  obtain ⟨hc,hs⟩ := move_submersion t hp he hd f (graph a u) (hke hu) (ht u hu) (hcd hm)
  have hH : ContDiffAt ℝ ∞ H (graph a u) := π.contDiff.contDiffAt.comp _ hc
  have hS : Surjective (fderiv ℝ H (graph a u)) := by
    unfold H
    rw [fderiv_comp _ π.differentiableAt (hc.differentiableAt (by simp)),π.fderiv]
    exact hπ.comp hs
  have ht' := ha u (hz _ hm) hH hS
  have hG : DifferentiableAt ℝ (graph a) u := by unfold graph; fun_prop
  have dh := (hc.differentiableAt (by simp)).comp u hG
  change Surjective (fderiv ℝ (π ∘ ((d ∘ chartMove t e f) ∘ graph a)) u) at ht'
  rw [fderiv_comp _ π.differentiableAt dh,π.fderiv] at ht'
  rw [eq.fderiv_eq]
  exact ht'

end

section Assembly
variable {b m n c i j : ℕ} {B M N : Type}
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace (Euc b) B] [IsManifold (𝓡 b) ∞ B]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {p : M → B} {q : N → B}

local instance weakA : TopologicalSpace (BundleMaps m n B M N p q) :=
  weakCInfTopology m n B M N p q

def proj (hc : c ≤ n) : Euc n →L[ℝ] (Fin c → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin c => EuclideanSpace.proj (Fin.castLE hc k)

theorem proj_apply (hc : c ≤ n) (w : Euc n) (k : Fin c) :
    proj hc w k = w (Fin.castLE hc k) := rfl

theorem proj_surj (hc : c ≤ n) : Surjective (proj hc) := by
  intro t
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun k => if h : k.val < c then t ⟨k.val, h⟩ else 0), ?_⟩
  funext k
  rw [proj_apply]
  simp

theorem slice_chart {W : Set N} {W' : Set (Euc n)} {Φ : N → Euc n} {Ψ : Euc n → N}
    (hW : IsOpen W) (hW' : IsOpen W')
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ W) (hΨ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ψ W')
    (h1 : ∀ z ∈ W, Φ z ∈ W' ∧ Ψ (Φ z) = z) (h2 : ∀ w ∈ W', Ψ w ∈ W ∧ Φ (Ψ w) = w) :
    ∃ d : OpenPartialHomeomorph N (Euc n), d ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N ∧
      d.source = W ∧ ⇑d = Φ := by
  let d : OpenPartialHomeomorph N (Euc n) :=
    { toFun := Φ
      invFun := Ψ
      source := W
      target := W'
      map_source' := fun z hz => (h1 z hz).1
      map_target' := fun w hw => (h2 w hw).1
      left_inv' := fun z hz => (h1 z hz).2
      right_inv' := fun w hw => (h2 w hw).2
      open_source := hW
      open_target := hW'
      continuousOn_toFun := hΦ.continuousOn
      continuousOn_invFun := hΨ.continuousOn }
  exact ⟨d, d.mem_maximalAtlas_of_contMDiffOn hΦ hΨ, rfl, rfl⟩

theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M)
    {d : OpenPartialHomeomorph N (Euc n)} (hd : d ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N)
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) {x : M} (hx : x ∈ e.source)
    (hfx : f x ∈ d.source) {π : Euc n →L[ℝ] E}
    (hs : Surjective (π.comp (fderiv ℝ (d ∘ f ∘ e.symm) (e x)))) :
    Surjective (π.comp (fderiv ℝ (d ∘ f ∘ (extChartAt (𝓡 m) x).symm)
      (extChartAt (𝓡 m) x x))) := by
  set c₀ := chartAt (Euc m) x with hc₀def
  have h0 : ⇑(extChartAt (𝓡 m) x).symm = ⇑c₀.symm := by simp [c₀]
  have h0' : extChartAt (𝓡 m) x x = c₀ x := by simp [c₀]
  rw [h0, h0']
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxc : x ∈ c₀.source := mem_chart_source _ x
  have hxt : c₀ x ∈ c₀.target := c₀.map_source hxc
  have hT : ContDiffAt ℝ ∞ (e ∘ c₀.symm) (c₀ x) := by
    have h := (contMDiffAt_of_mem_maximalAtlas he
      (show c₀.symm (c₀ x) ∈ e.source by rw [c₀.left_inv hxc]; exact hx)).comp (c₀ x)
      (contMDiffAt_symm_of_mem_maximalAtlas hc₀ hxt)
    exact contMDiffAt_iff_contDiffAt.mp h
  have hG : ContDiffAt ℝ ∞ (c₀ ∘ e.symm) (e x) := by
    have h := (contMDiffAt_of_mem_maximalAtlas hc₀
      (show e.symm (e x) ∈ c₀.source by rw [e.left_inv hx]; exact hxc)).comp (e x)
      (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx))
    exact contMDiffAt_iff_contDiffAt.mp h
  have hTs : Surjective (fderiv ℝ (e ∘ c₀.symm) (c₀ x)) := by
    refine split_surj hT hG (by simp only [comp_apply]; rw [e.left_inv hx]) ?_
    have hcont := e.continuousAt_symm (e.map_source hx)
    have hmem : e.symm (e x) ∈ c₀.source := by rw [e.left_inv hx]; exact hxc
    filter_upwards [hcont.preimage_mem_nhds (c₀.open_source.mem_nhds hmem),
      e.open_target.mem_nhds (e.map_source hx)] with v hv hv'
    simp only [comp_apply, id]
    rw [c₀.left_inv hv, e.right_inv hv']
  have hF : ContDiffAt ℝ ∞ (d ∘ f ∘ e.symm) (e x) := by
    have h1 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e.symm (e x) :=
      contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
    have h2 : ContMDiffAt (𝓡 m) (𝓡 n) ∞ (f ∘ e.symm) (e x) := (hf _).comp (e x) h1
    have h3 : ContMDiffAt (𝓡 m) (𝓡 n) ∞ (d ∘ f ∘ e.symm) (e x) :=
      (contMDiffAt_of_mem_maximalAtlas hd
        (show f (e.symm (e x)) ∈ d.source by rw [e.left_inv hx]; exact hfx)).comp (e x) h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  have heq : d ∘ f ∘ c₀.symm =ᶠ[𝓝 (c₀ x)] (d ∘ f ∘ e.symm) ∘ (e ∘ c₀.symm) := by
    filter_upwards [(c₀.continuousAt_symm hxt).preimage_mem_nhds
      (e.open_source.mem_nhds (show c₀.symm (c₀ x) ∈ e.source by
        rw [c₀.left_inv hxc]; exact hx))] with v hv
    simp only [comp_apply]
    rw [e.left_inv hv]
  have hpt : (e ∘ c₀.symm) (c₀ x) = e x := by simp only [comp_apply]; rw [c₀.left_inv hxc]
  rw [heq.fderiv_eq, fderiv_comp _ (by rw [hpt]; exact hF.differentiableAt (by simp))
    (hT.differentiableAt (by simp)), hpt]
  intro w
  obtain ⟨v₁, hv₁⟩ := hs w
  obtain ⟨v, hv⟩ := hTs v₁
  exact ⟨v, by simp only [ContinuousLinearMap.comp_apply] at hv₁ ⊢; rw [hv]; exact hv₁⟩

theorem assemble (hp : IsSmoothFiberBundle b m i B M p) (hq : IsSmoothFiberBundle b n j B N q)
    {A : Set N} (hA : IsClosedEmbeddedSubmanifold n c N A) :
    ∃ S : ℕ → Set (BundleMaps m n B M N p q),
      (∀ k : ℕ, IsOpen (S k) ∧ Dense (S k)) ∧
      (⋂ k : ℕ, S k) ⊆ {f | IsTransverseTo m n c M N f.val A} := by
  obtain ⟨hc, hAc, hsl⟩ := hA
  haveI := ChartedSpace.locallyCompactSpace (Euc m) M
  haveI := ChartedSpace.locallyCompactSpace (Euc n) N
  have mdata : ∀ x : M, ∃ (e : OpenPartialHomeomorph M (Euc m)) (K : Set (Euc m))
      (t : Box b n j q),
      e ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M ∧ IsCompact K ∧ K ⊆ e.target ∧
      (∀ u ∈ K, p (e.symm u) ∈ t.U) ∧ x ∈ e.source ∧ e x ∈ interior K := by
    intro x
    obtain ⟨t, ht⟩ := box_at hq (p x)
    set e := chartAt (Euc m) x
    have hxs : x ∈ e.source := mem_chart_source _ x
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' (p ⁻¹' t.U)) :=
      e.isOpen_inter_preimage_symm (t.op.preimage hp.2.1.continuous)
    have hxO : e x ∈ e.target ∩ e.symm ⁻¹' (p ⁻¹' t.U) :=
      ⟨e.map_source hxs, by simp only [mem_preimage]; rw [e.left_inv hxs]; exact ht⟩
    obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO hxO
    exact ⟨e, K, t, IsManifold.chart_mem_maximalAtlas x, hK, fun u hu => (hKO hu).1,
      fun u hu => (hKO hu).2, hxs, hxK⟩
  choose E K T hE hK hKE hKT hxE hxK using mdata
  have adata : ∀ y : A, ∃ (W : Set N) (W' : Set (Euc n)) (Φ : N → Euc n) (Ψ : Euc n → N)
      (d : OpenPartialHomeomorph N (Euc n)) (V : Set N),
      (IsOpen W ∧ IsOpen W' ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ W ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ψ W' ∧
      (∀ z ∈ W, Φ z ∈ W' ∧ Ψ (Φ z) = z) ∧
      (∀ w ∈ W', Ψ w ∈ W ∧ Φ (Ψ w) = w) ∧
      Φ '' (A ∩ W) = {w : Euc n | w ∈ W' ∧ ∀ j : Fin n, j.val < c → w j = 0}) ∧
      d ∈ IsManifold.maximalAtlas (𝓡 n) ∞ N ∧ d.source = W ∧ ⇑d = Φ ∧
      IsCompact V ∧ y.val ∈ interior V ∧ V ⊆ W := by
    rintro ⟨y, hy⟩
    obtain ⟨W, W', Φ, Ψ, hW, hyW, hW', hΦ, hΨ, h1, h2, himg⟩ := hsl y hy
    obtain ⟨d, hd, hds, hdΦ⟩ := slice_chart hW hW' hΦ hΨ h1 h2
    obtain ⟨V, hV, hyV, hVW⟩ := exists_compact_subset hW hyW
    exact ⟨W, W', Φ, Ψ, d, V, ⟨hW, hW', hΦ, hΨ, h1, h2, himg⟩, hd, hds, hdΦ, hV, hyV, hVW⟩
  choose W W' Φ Ψ D V hsl' hD hDs hDΦ hV hyV hVW using adata
  obtain ⟨T₁, hT₁, hcov₁⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : M => (E x).source ∩ E x ⁻¹' interior (K x))
    (fun x => (E x).isOpen_inter_preimage isOpen_interior)
  obtain ⟨T₂, hT₂, hcov₂⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : A => interior (V y)) (fun _ => isOpen_interior)
  let G : M × A → Set (BundleMaps m n B M N p q) := fun z =>
    good p q (E z.1) (D z.2) (proj hc) (K z.1) (A ∩ V z.2)
  have hCd : ∀ y : A, A ∩ V y ⊆ (D y).source := fun y z hz => by
    rw [hDs]; exact hVW y hz.2
  have hGo : ∀ z, IsOpen (G z) := fun z =>
    good_open (hE z.1) (hD z.2) (proj hc) (hK z.1) (hKE z.1)
      (hAc.inter (hV z.2).isClosed) (hCd z.2)
  have hGd : ∀ z, Dense (G z) := by
    intro z
    refine good_dense (T z.1) hp (hE z.1) (hD z.2) (proj_surj hc) (hK z.1) (hKE z.1) (hKT z.1)
      (hCd z.2) ?_
    intro y hy
    funext k
    rw [hDΦ, proj_apply]
    have hmem : Φ z.2 y ∈ Φ z.2 '' (A ∩ W z.2) := ⟨y, ⟨hy.1, hVW z.2 hy.2⟩, rfl⟩
    rw [(hsl' z.2).2.2.2.2.2.2] at hmem
    exact hmem.2 _ (by simp)
  have key : ∀ f : BundleMaps m n B M N p q, (∀ z ∈ T₁ ×ˢ T₂, f ∈ G z) →
      IsTransverseTo m n c M N f.val A := by
    intro f hf x₀ hx₀
    have h1 : x₀ ∈ ⋃ x ∈ T₁, (E x).source ∩ E x ⁻¹' interior (K x) := by
      rw [hcov₁]; exact mem_iUnion.mpr ⟨x₀, hxE x₀, hxK x₀⟩
    obtain ⟨x, hxT, hx⟩ := mem_iUnion₂.mp h1
    have h2 : f.val x₀ ∈ ⋃ y ∈ T₂, interior (V y) := by
      rw [hcov₂]; exact mem_iUnion.mpr ⟨⟨f.val x₀, hx₀⟩, hyV _⟩
    obtain ⟨y, hyT, hy⟩ := mem_iUnion₂.mp h2
    have hg := hf (x, y) ⟨hxT, hyT⟩ (E x x₀) (interior_subset hx.2) (by
      rw [(E x).left_inv hx.1]; exact ⟨hx₀, interior_subset hy⟩)
    have htr := transfer (hE x) (hD y) f.property.1 hx.1
      (hCd y ⟨hx₀, interior_subset hy⟩) hg
    rw [hDΦ] at htr
    obtain ⟨hW, hW', hΦ, hΨ, h1, h2, himg⟩ := hsl' y
    refine ⟨W y, W' y, Φ y, Ψ y, hW, hVW y (interior_subset hy), hW', hΦ, hΨ, h1, h2, himg, ?_⟩
    intro w
    obtain ⟨v, hv⟩ := htr (proj hc w)
    refine ⟨v, fun k hk => ?_⟩
    have := congrFun hv ⟨k.val, hk⟩
    simpa [proj_apply] using this
  have hJ : (T₁ ×ˢ T₂).Countable := hT₁.prod hT₂
  rcases (T₁ ×ˢ T₂).eq_empty_or_nonempty with he | hne
  · refine ⟨fun _ => univ, fun _ => ⟨isOpen_univ, dense_univ⟩, fun f _ => key f ?_⟩
    rw [he]
    intro z hz
    exact absurd hz (notMem_empty z)
  · obtain ⟨g, hg⟩ := hJ.exists_eq_range hne
    refine ⟨fun k => G (g k), fun k => ⟨hGo _, hGd _⟩, fun f hf => key f ?_⟩
    intro z hz
    rw [hg] at hz
    obtain ⟨k, rfl⟩ := hz
    exact mem_iInter.mp hf k

end Assembly

end FiberTrans

theorem OMA.solution : type_of% @OMA.S_mo_377047.main := by
  intro dB dM dN fM fN c B M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q A hp hq hA
  exact FiberTrans.assemble hp hq hA
