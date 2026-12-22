import OMAStatements.S_mo_439448
import Mathlib

/-!
Leaves of bounded genus. Leaves are compared through the parities of plaque counts of
their co-oriented lifts in a finite family of flow boxes: two leaves with the same finite
data interlace, so plaque counts are uniformly bounded; the first Betti number is then
bounded by the square of the number of plaques (nerve argument).
-/


namespace OMA.P_mo_439448
open AlgebraicTopology CategoryTheory Limits Simplicial

universe v

abbrev RQ : ModuleCat.{v} ℚ := ModuleCat.of ℚ (ULift.{v} ℚ)
noncomputable abbrev SX (X : Type v) [TopologicalSpace X] : SSet.{v} := TopCat.toSSet.obj (TopCat.of X)
noncomputable abbrev KX (X : Type v) [TopologicalSpace X] : ChainComplex (ModuleCat.{v} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{v} ℚ)).obj RQ.{v}).obj (TopCat.of X)
abbrev D1 := stdSimplex ℝ (Fin 2)
noncomputable def v0 : D1 := ⟨_, single_mem_stdSimplex ℝ 0⟩
noncomputable def v1 : D1 := ⟨_, single_mem_stdSimplex ℝ 1⟩

variable {X : Type v} [TopologicalSpace X]

noncomputable def io {n : ℕ} (x : (SX X).obj (Opposite.op ⦋n⦌)) : RQ.{v} ⟶ (KX X).X n :=
  (SX X).ιChainComplex x

noncomputable def ee {n : ℕ} (x : (SX X).obj (Opposite.op ⦋n⦌)) : (KX X).X n :=
  (io x).hom ⟨1⟩

theorem exists_desc {n : ℕ} {W : Type v} [AddCommGroup W] [Module ℚ W]
    (f : (SX X).obj (Opposite.op ⦋n⦌) → W) :
    ∃ L : (KX X).X n →ₗ[ℚ] W, ∀ x, L (ee x) = f x := by
  let g : ∀ x : (SX X).obj (Opposite.op ⦋n⦌), RQ.{v} ⟶ ModuleCat.of ℚ W := fun x =>
    ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ W (f x)).comp
      (ULift.moduleEquiv : ULift.{v} ℚ ≃ₗ[ℚ] ℚ).toLinearMap)
  let hc := (SX X).isColimitChainComplexXCofan RQ.{v} n
  let F : (KX X).X n ⟶ ModuleCat.of ℚ W := hc.desc (Cofan.mk _ g)
  refine ⟨F.hom, fun x => ?_⟩
  have h : io x ≫ F = g x := hc.fac (Cofan.mk _ g) ⟨x⟩
  have h2 := ConcreteCategory.congr_hom h (⟨1⟩ : ULift.{v} ℚ)
  refine Eq.trans h2 ?_
  simp [g]

theorem span_ee {n : ℕ} (S : Submodule ℚ ((KX X).X n)) (h : ∀ x, ee x ∈ S) (c : (KX X).X n) :
    c ∈ S := by
  have key : ModuleCat.ofHom S.mkQ = 0 := by
    refine SSet.chainComplex_hom_ext (X := SX X) (R := RQ.{v}) (n := n) (fun x => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    have hq : q = q.down • (⟨1⟩ : ULift.{v} ℚ) := by
      apply ULift.ext; simp
    rw [hq, map_smul, map_smul]
    congr 1
    exact (Submodule.Quotient.mk_eq_zero S).2 (h x)
  have := ConcreteCategory.congr_hom key c
  exact (Submodule.Quotient.mk_eq_zero S).1 this

noncomputable def pt (x : X) : (SX X).obj (Opposite.op ⦋0⦌) :=
  ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm (ContinuousMap.const _ x)

noncomputable def sx (f : C(D1, X)) : (SX X).obj (Opposite.op ⦋1⦌) :=
  ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌)).symm f

theorem sx_surj (x : (SX X).obj (Opposite.op ⦋1⦌)) : ∃ f, sx f = x :=
  ⟨(TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌) x, Equiv.symm_apply_apply _ _⟩

theorem face0 (f : C(D1, X)) : (SX X).δ 0 (sx f) = pt (f v1) := by
  apply ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).injective
  rw [pt, Equiv.apply_symm_apply]
  ext p
  have : (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) p : D1) = v1 := by
    ext i
    have hq : p = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subsingleton.elim _ _
    rw [hq, stdSimplex.map_vertex]
    fin_cases i <;> simp [v1, stdSimplex.vertex] <;> rfl
  change f (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) p) = f v1
  rw [this]

theorem face1 (f : C(D1, X)) : (SX X).δ 1 (sx f) = pt (f v0) := by
  apply ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).injective
  rw [pt, Equiv.apply_symm_apply]
  ext p
  have : (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) p : D1) = v0 := by
    ext i
    have hq : p = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subsingleton.elim _ _
    rw [hq, stdSimplex.map_vertex]
    fin_cases i <;> simp [v0, stdSimplex.vertex] <;> rfl
  change f (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) p) = f v0
  rw [this]

theorem d_ee (f : C(D1, X)) :
    ((KX X).d 1 0).hom (ee (sx f)) = ee (pt (f v1)) - ee (pt (f v0)) := by
  have h := (SX X).ιChainComplex_d (R := RQ.{v}) (n := 0) (sx f)
  have h2 := ConcreteCategory.congr_hom h (⟨1⟩ : ULift.{v} ℚ)
  refine Eq.trans h2 ?_
  rw [Fin.sum_univ_two, face0, face1]
  simp [ee, io, sub_eq_add_neg]
  rfl

noncomputable def BB (X : Type v) [TopologicalSpace X] : Submodule ℚ ((KX X).X 1) :=
  LinearMap.range ((KX X).d 2 1).hom

theorem push {Y : Type v} [TopologicalSpace Y] (k : C(X, Y)) :
    ∃ L : (KX X).X 1 →ₗ[ℚ] (KX Y).X 1, (∀ f, L (ee (sx f)) = ee (sx (k.comp f))) ∧
      ∀ c ∈ BB X, L c ∈ BB Y := by
  let m : KX X ⟶ KX Y :=
    ((singularChainComplexFunctor (ModuleCat.{v} ℚ)).obj RQ.{v}).map (TopCat.ofHom k)
  refine ⟨(m.f 1).hom, fun f => ?_, ?_⟩
  · have h := SSet.ι_chainComplexMap_f (SX X) (SX Y) (TopCat.toSSet.map (TopCat.ofHom k)) RQ.{v} (sx f)
    exact ConcreteCategory.congr_hom h (⟨1⟩ : ULift.{v} ℚ)
  · rintro _ ⟨b, rfl⟩
    refine ⟨(m.f 2).hom b, ?_⟩
    exact ConcreteCategory.congr_hom (m.comm 2 1) b

theorem hzero [ContractibleSpace X] :
    IsZero (((singularHomologyFunctor (ModuleCat.{v} ℚ) 1).obj RQ.{v}).obj (TopCat.of X)) := by
  obtain ⟨x0, ⟨H⟩⟩ := id_nullhomotopic X
  let P := TopCat.of PUnit.{v+1}
  let p : TopCat.of X ⟶ P := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let q : P ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const _ x0)
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) (p ≫ q) := H
  let Fu := (singularHomologyFunctor (ModuleCat.{v} ℚ) 1).obj RQ.{v}
  have h1 : Fu.map (𝟙 (TopCat.of X)) = Fu.map (p ≫ q) :=
    H'.congr_homologyMap_singularChainComplexFunctor RQ.{v} 1
  have hz : IsZero (Fu.obj P) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ 1 _ _ one_ne_zero
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (Fu.obj (TopCat.of X)) = 0
  rw [← Fu.map_id, h1, Fu.map_comp, hz.eq_of_tgt (Fu.map p) 0, zero_comp]

theorem cyc_bd [ContractibleSpace X] (c : (KX X).X 1) (h : ((KX X).d 1 0).hom c = 0) :
    c ∈ BB X := by
  have hz : (KX X).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact hzero
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hz
  obtain ⟨b, hb⟩ := hz c h
  exact ⟨b, hb⟩

/-- Triangles inside the image of a contractible space are boundaries. -/
theorem tri {D : Type v} [TopologicalSpace D] [ContractibleSpace D] (k : C(D, X))
    (f g h : C(D1, D)) (h1 : f v1 = g v0) (h2 : f v0 = h v0) (h3 : g v1 = h v1) :
    ee (sx (k.comp f)) + ee (sx (k.comp g)) - ee (sx (k.comp h)) ∈ BB X := by
  obtain ⟨L, hL, hB⟩ := push k
  have := hB (ee (sx f) + ee (sx g) - ee (sx h)) (cyc_bd _ (by
    rw [map_sub, map_add, d_ee, d_ee, d_ee, h1, h2, h3]; abel))
  rwa [map_sub, map_add, hL, hL, hL] at this

/-- The same, for a contractible subset. -/
theorem triS (D : Set X) [ContractibleSpace D]
    (f g h : C(D1, X)) (hf : ∀ t, f t ∈ D) (hg : ∀ t, g t ∈ D) (hh : ∀ t, h t ∈ D)
    (h1 : f v1 = g v0) (h2 : f v0 = h v0) (h3 : g v1 = h v1) :
    ee (sx f) + ee (sx g) - ee (sx h) ∈ BB X :=
  tri (D := D) ⟨Subtype.val, continuous_subtype_val⟩
    ⟨fun t => ⟨f t, hf t⟩, by fun_prop⟩ ⟨fun t => ⟨g t, hg t⟩, by fun_prop⟩
    ⟨fun t => ⟨h t, hh t⟩, by fun_prop⟩ (Subtype.ext h1) (Subtype.ext h2) (Subtype.ext h3)

theorem exPath {Y : Type*} [TopologicalSpace Y] {S : Set Y} {a b : Y} (h : JoinedIn S a b) :
    ∃ f : C(D1, Y), f v0 = a ∧ f v1 = b ∧ ∀ t, f t ∈ S := by
  refine ⟨h.somePath.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩, ?_, ?_, ?_⟩
  · change h.somePath (stdSimplexHomeomorphUnitInterval ⟨_, single_mem_stdSimplex _ 0⟩) = a
    rw [stdSimplexHomeomorphUnitInterval_zero]; simp
  · change h.somePath (stdSimplexHomeomorphUnitInterval ⟨_, single_mem_stdSimplex _ 1⟩) = b
    rw [stdSimplexHomeomorphUnitInterval_one]; simp
  · intro t; exact h.somePath_mem _

instance : ContractibleSpace D1 := (convex_stdSimplex ℝ (Fin 2)).contractibleSpace ⟨_, v0.2⟩
instance : ContractibleSpace (ULift.{v} D1) := Homeomorph.ulift.contractibleSpace

theorem triG (γ : C(D1, X)) (f g h : C(D1, D1)) (h1 : f v1 = g v0) (h2 : f v0 = h v0)
    (h3 : g v1 = h v1) :
    ee (sx (γ.comp f)) + ee (sx (γ.comp g)) - ee (sx (γ.comp h)) ∈ BB X :=
  tri (D := ULift.{v} D1) ⟨fun t => γ t.down, by fun_prop⟩
    ⟨fun t => ⟨f t⟩, by fun_prop⟩ ⟨fun t => ⟨g t⟩, by fun_prop⟩ ⟨fun t => ⟨h t⟩, by fun_prop⟩
    (ULift.ext _ _ h1) (ULift.ext _ _ h2) (ULift.ext _ _ h3)

theorem rank_aux {Z H W : Type v} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup H] [Module ℚ H]
    [AddCommGroup W] [Module ℚ W] (f : Z →ₗ[ℚ] W) (g : Z →ₗ[ℚ] H)
    (hg : Function.Surjective g) (h : ∀ z, f z = 0 → g z = 0) :
    Module.rank ℚ H ≤ Module.rank ℚ W := by
  have h1 : Module.rank ℚ H ≤ Module.rank ℚ (Z ⧸ LinearMap.ker f) := by
    refine LinearMap.rank_le_of_surjective ((LinearMap.ker f).liftQ g (fun z hz => h z hz)) ?_
    intro y
    obtain ⟨z, rfl⟩ := hg y
    exact ⟨(LinearMap.ker f).mkQ z, Submodule.liftQ_apply _ _ _⟩
  refine h1.trans ?_
  rw [f.quotKerEquivRange.rank_eq]
  exact Submodule.rank_le _

theorem H1_bound {ι : Type} [Fintype ι] (V : ι → Set X) (hVo : ∀ i, IsOpen (V i))
    (hVc : ∀ i, IsPathConnected (V i)) (hcov : ∀ x, ∃ i, x ∈ V i)
    (hD : ∀ i j, (V i ∩ V j).Nonempty → ∃ D : Set X, V i ∪ V j ⊆ D ∧ ContractibleSpace D) :
    Module.rank ℚ (((singularHomologyFunctor (ModuleCat.{v} ℚ) 1).obj RQ.{v}).obj (TopCat.of X))
      ≤ ((Fintype.card ι * Fintype.card ι : ℕ) : Cardinal) := by
  classical
  choose P hP using hcov
  choose c hc using fun i => (hVc i).nonempty
  -- edges
  have hr : ∀ i j, ∃ f : C(D1, X), (V i ∩ V j).Nonempty →
      ∃ D : Set X, V i ∪ V j ⊆ D ∧ ContractibleSpace D ∧ f v0 = c i ∧ f v1 = c j ∧
        ∀ t, f t ∈ D := by
    intro i j
    by_cases hij : (V i ∩ V j).Nonempty
    · obtain ⟨D, hs, hDc⟩ := hD i j hij
      have hpc : IsPathConnected D := isPathConnected_iff_pathConnectedSpace.2 inferInstance
      obtain ⟨f, h0, h1, h2⟩ := exPath (hpc.joinedIn (c i) (hs (Or.inl (hc i))) (c j)
        (hs (Or.inr (hc j))))
      exact ⟨f, fun _ => ⟨D, hs, hDc, h0, h1, h2⟩⟩
    · exact ⟨ContinuousMap.const _ (c i), fun h => absurd h hij⟩
  choose r hr using hr
  have hb : ∀ x i, x ∈ V i → ∃ f : C(D1, X), f v0 = x ∧ f v1 = c i ∧ ∀ t, f t ∈ V i :=
    fun x i hx => exPath ((hVc i).joinedIn x hx (c i) (hc i))
  choose b hb0 hb1 hb2 using fun x => hb x (P x) (hP x)
  let W := ι × ι → ULift.{v} ℚ
  let rr : W →ₗ[ℚ] (KX X).X 1 := ∑ p : ι × ι,
    (LinearMap.toSpanSingleton ℚ _ (ee (sx (r p.1 p.2)))).comp
      ((ULift.moduleEquiv : ULift.{v} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.comp (LinearMap.proj p))
  have hrr : ∀ i j, rr (Pi.single (i, j) ⟨1⟩) = ee (sx (r i j)) := by
    intro i j
    simp only [rr, LinearMap.sum_apply]
    rw [Finset.sum_eq_single (i, j)]
    · change ((Pi.single (i, j) ⟨1⟩ : W) (i, j)).down • ee (sx (r i j)) = _
      rw [Pi.single_eq_same, one_smul]
    · intro p _ hp
      change ((Pi.single (i, j) ⟨1⟩ : W) p).down • ee (sx (r p.1 p.2)) = 0
      rw [Pi.single_eq_of_ne hp]
      exact zero_smul _ _
    · simp
  let Good : C(D1, X) → Prop := fun f =>
    ∃ v : W, ee (sx f) - rr v + ee (sx (b (f v1))) - ee (sx (b (f v0))) ∈ BB X
  -- small paths are good
  have small : ∀ (f : C(D1, X)) i, (∀ t, f t ∈ V i) → Good f := by
    intro f i hf
    obtain ⟨s1, h10, h11, h12⟩ := hb (f v0) i (hf v0)
    obtain ⟨s2, h20, h21, h22⟩ := hb (f v1) i (hf v1)
    obtain ⟨D, hs, hDc, q0, q1, q2⟩ := hr (P (f v0)) i ⟨f v0, hP _, hf _⟩
    obtain ⟨D', hs', hDc', q0', q1', q2'⟩ := hr i (P (f v1)) ⟨f v1, hf _, hP _⟩
    obtain ⟨D'', hs'', hDc''⟩ := hD i i ⟨f v0, hf _, hf _⟩
    have e1 := triS D (b (f v0)) (r (P (f v0)) i) s1 (fun t => hs (Or.inl (hb2 _ t))) q2
      (fun t => hs (Or.inr (h12 t))) (by rw [hb1, q0]) (by rw [hb0, h10]) (by rw [q1, h11])
    have e2 := triS D' s2 (r i (P (f v1))) (b (f v1)) (fun t => hs' (Or.inl (h22 t))) q2'
      (fun t => hs' (Or.inr (hb2 _ t))) (by rw [h21, q0']) (by rw [hb0, h20]) (by rw [hb1, q1'])
    have e3 := triS D'' f s2 s1 (fun t => hs'' (Or.inl (hf t))) (fun t => hs'' (Or.inl (h22 t)))
      (fun t => hs'' (Or.inl (h12 t))) (by rw [h20]) (by rw [h10]) (by rw [h21, h11])
    refine ⟨Pi.single (P (f v0), i) ⟨1⟩ + Pi.single (i, P (f v1)) ⟨1⟩, ?_⟩
    rw [map_add, hrr, hrr]
    have := (BB X).sub_mem ((BB X).sub_mem e3 e1) e2
    convert this using 1
    abel
  have good_all : ∀ γ : C(D1, X), Good γ := by
    intro γ
    have : LocallyPathConnectedSpace D1 := (convex_stdSimplex ℝ (Fin 2)).locallyPathConnectedSpace
    let G : D1 → D1 → Prop := fun x y => ∃ f : C(D1, D1), f v0 = x ∧ f v1 = y ∧ Good (γ.comp f)
    have ex : ∀ x y : D1, ∃ f : C(D1, D1), f v0 = x ∧ f v1 = y := by
      intro x y
      obtain ⟨f, h0, h1, -⟩ := exPath (S := Set.univ) (isPathConnected_univ.joinedIn x trivial y trivial)
      exact ⟨f, h0, h1⟩
    have loc : ∀ x, ∀ᶠ y in nhds x, G x y := by
      intro x
      have ho : IsOpen (γ ⁻¹' V (P (γ x))) := (hVo _).preimage γ.continuous
      have hm : pathComponentIn (γ ⁻¹' V (P (γ x))) x ∈ nhds x :=
        (ho.pathComponentIn x).mem_nhds (mem_pathComponentIn_self (hP _))
      filter_upwards [hm] with y hy
      obtain ⟨f, h0, h1, h2⟩ := exPath (S := γ ⁻¹' V (P (γ x))) (a := x) (b := y) hy
      exact ⟨f, h0, h1, small _ _ h2⟩
    have tr : ∀ x y z, G x y → G y z → G x z := by
      rintro x y z ⟨f, f0, f1, v, hv⟩ ⟨g, g0, g1, w, hw⟩
      obtain ⟨h, h0, h1⟩ := ex x z
      have e := triG γ f g h (by rw [f1, g0]) (by rw [f0, h0]) (by rw [g1, h1])
      refine ⟨h, h0, h1, v + w, ?_⟩
      simp only [ContinuousMap.comp_apply, f0, f1, g0, g1, h0, h1] at hv hw ⊢
      rw [map_add]
      have := (BB X).sub_mem ((BB X).add_mem hv hw) e
      convert this using 1
      abel
    have sy : ∀ x y, G x y → G y x := by
      rintro x y ⟨f, f0, f1, v, hv⟩
      obtain ⟨g, g0, g1⟩ := ex y x
      let k : C(D1, D1) := ContinuousMap.const _ x
      have e := triG γ f g k (by rw [f1, g0]) (by rw [f0]; rfl) (by rw [g1]; rfl)
      have e' := triG γ k k k rfl rfl rfl
      refine ⟨g, g0, g1, -v, ?_⟩
      simp only [ContinuousMap.comp_apply, f0, f1, g0, g1] at hv ⊢
      rw [map_neg]
      have := (BB X).add_mem ((BB X).sub_mem e hv) e'
      convert this using 1
      abel
    have main : ∀ x y, G x y := by
      intro x y
      have : Std.Symm G := ⟨sy⟩
      exact PreconnectedSpace.induction₂ G loc ⟨tr⟩ x y
    obtain ⟨f, f0, f1, v, hv⟩ := main v0 v1
    let k : C(D1, D1) := ContinuousMap.const _ v1
    have e := triG γ (ContinuousMap.id _) k f rfl (by rw [f0]; rfl) (by rw [f1]; rfl)
    have e' := triG γ k k k rfl rfl rfl
    refine ⟨v, ?_⟩
    simp only [ContinuousMap.comp_apply, f0, f1] at hv
    have := (BB X).sub_mem ((BB X).add_mem hv e) e'
    rw [ContinuousMap.comp_id] at this
    convert this using 1
    abel
  choose vv hvv using good_all
  obtain ⟨Ψ, hΨ⟩ := exists_desc (X := X) (n := 1) (W := W)
    (fun x => vv ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌) x))
  obtain ⟨β, hβ⟩ := exists_desc (X := X) (n := 0) (W := (KX X).X 1)
    (fun x => ee (sx (b ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌) x (default : stdSimplex ℝ (Fin 1))))))
  have hβ' : ∀ x, β (ee (pt x)) = ee (sx (b x)) := by
    intro x; rw [hβ, pt, Equiv.apply_symm_apply]; rfl
  have hΨ' : ∀ f, Ψ (ee (sx f)) = vv f := by
    intro f; rw [hΨ, sx, Equiv.apply_symm_apply]
  have key : ∀ c, c - rr (Ψ c) + β (((KX X).d 1 0).hom c) ∈ BB X := by
    intro c
    let T : (KX X).X 1 →ₗ[ℚ] (KX X).X 1 :=
      LinearMap.id - rr.comp Ψ + β.comp ((KX X).d 1 0).hom
    refine span_ee ((BB X).comap T) (fun x => ?_) c
    obtain ⟨f, rfl⟩ := sx_surj x
    change ee (sx f) - rr (Ψ (ee (sx f))) + β (((KX X).d 1 0).hom (ee (sx f))) ∈ BB X
    rw [hΨ', d_ee, map_sub, hβ', hβ']
    convert hvv f using 1
    abel
  have hW : Module.rank ℚ W = ((Fintype.card ι * Fintype.card ι : ℕ) : Cardinal) := by
    have e : W ≃ₗ[ℚ] ULift.{v} (ι × ι → ℚ) :=
      (LinearEquiv.piCongrRight fun _ => (ULift.moduleEquiv : ULift.{v} ℚ ≃ₗ[ℚ] ℚ)).trans
        ULift.moduleEquiv.symm
    rw [e.rank_eq, rank_ulift, rank_fun']
    simp
  rw [← hW]
  refine rank_aux (Z := (KX X).cycles 1) (Ψ.comp ((KX X).iCycles 1).hom)
    ((KX X).homologyπ 1).hom ?_ ?_
  · exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  · intro z hz
    have hk := key (((KX X).iCycles 1).hom z)
    have hd : ((KX X).d 1 0).hom (((KX X).iCycles 1).hom z) = 0 :=
      ConcreteCategory.congr_hom ((KX X).iCycles_d 1 0) z
    have hz' : Ψ (((KX X).iCycles 1).hom z) = 0 := hz
    rw [hz', hd, map_zero, map_zero, sub_zero, add_zero] at hk
    obtain ⟨y, hy⟩ := hk
    have hz2 : z = ((KX X).toCycles 2 1).hom y := by
      apply (ModuleCat.mono_iff_injective ((KX X).iCycles 1)).1 inferInstance
      refine hy.symm.trans ?_
      exact (ConcreteCategory.congr_hom ((KX X).toCycles_i 2 1) y).symm
    rw [hz2]
    exact ConcreteCategory.congr_hom ((KX X).toCycles_comp_homologyπ 2 1) y

end OMA.P_mo_439448

namespace OMA.P_mo_439448
open Topology Set

/-- Oriented box inclusion: same local order of the two transverse functions. -/
def Incl {M O : Type*} [TopologicalSpace M] (U : O → Set M) (τ : O → M → ℝ) (a b : O) : Prop :=
  U a ⊆ U b ∧ ∀ x ∈ U a, ∀ᶠ y in 𝓝 x,
    (τ a x < τ a y ↔ τ b x < τ b y) ∧ (τ a y < τ a x ↔ τ b y < τ b x)

inductive Orb {M O : Type*} [TopologicalSpace M] (U : O → Set M) (τ : O → M → ℝ)
    (L : Set M) (x0 : M) (a0 : O) : M → O → Prop
  | base : Orb U τ L x0 a0 x0 a0
  | pl {x y a} : Orb U τ L x0 a0 x a → y ∈ L → y ∈ U a → τ a y = τ a x → Orb U τ L x0 a0 y a
  | up {x a b} : Orb U τ L x0 a0 x a → Incl U τ a b → x ∈ U a → Orb U τ L x0 a0 x b
  | down {x a b} : Orb U τ L x0 a0 x b → Incl U τ a b → x ∈ U a → Orb U τ L x0 a0 x a

theorem count_local (A : Set ℝ) (hA : A.Finite) (r : ℝ) :
    ∀ᶠ r' in 𝓝 r, ((A ∩ Iio r').ncard : ZMod 2) =
      (A ∩ Iio r).ncard + (open Classical in if r ∈ A ∧ r < r' then 1 else 0) := by
  classical
  have h1 : ∀ᶠ r' in 𝓝 r, ∀ s ∈ A, s ≠ r → (s < r' ↔ s < r) := by
    rw [Filter.eventually_all_finite hA]
    intro s _
    by_cases hs : s = r
    · exact Filter.Eventually.of_forall fun _ h => absurd hs h
    · rcases lt_or_gt_of_ne hs with h | h
      · filter_upwards [lt_mem_nhds h] with r' hr' _ using ⟨fun _ => h, fun _ => hr'⟩
      · filter_upwards [gt_mem_nhds h] with r' hr' _
        exact ⟨fun h' => absurd h' (not_lt.2 hr'.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [h1] with r' hr'
  by_cases hc : r ∈ A ∧ r < r'
  · have : A ∩ Iio r' = insert r (A ∩ Iio r) := by
      ext s
      simp only [mem_inter_iff, mem_Iio, mem_insert_iff]
      constructor
      · rintro ⟨hs, hs'⟩
        by_cases h : s = r
        · exact Or.inl h
        · exact Or.inr ⟨hs, (hr' s hs h).1 hs'⟩
      · rintro (rfl | ⟨hs, hs'⟩)
        · exact hc
        · exact ⟨hs, (hr' s hs hs'.ne).2 hs'⟩
    rw [this, ncard_insert_of_notMem (by simp) (hA.subset inter_subset_left), if_pos hc]
    push_cast; rfl
  · have : A ∩ Iio r' = A ∩ Iio r := by
      ext s
      simp only [mem_inter_iff, mem_Iio]
      refine and_congr_right fun hs => ?_
      by_cases h : s = r
      · subst h
        exact ⟨fun h => absurd ⟨hs, h⟩ hc, fun h => absurd h (lt_irrefl _)⟩
      · exact hr' s hs h
    rw [this, if_neg hc, add_zero]

/-- If parities of counts agree along `A`, then `A` has at most one more point than `B`. -/
theorem interlace (A B : Set ℝ) (hA : A.Finite) (hB : B.Finite) (u : ZMod 2)
    (h : ∀ c ∈ A, ((A ∩ Iio c).ncard : ZMod 2) + (B ∩ Iio c).ncard = u) :
    A.ncard ≤ B.ncard + 1 := by
  have mono : ∀ c c', c ≤ c' → (B ∩ Iio c).ncard ≤ (B ∩ Iio c').ncard := fun c c' hcc =>
    ncard_le_ncard (inter_subset_inter_right _ (Iio_subset_Iio hcc)) (hB.subset inter_subset_left)
  have strict : ∀ c ∈ A, ∀ c' ∈ A, c < c' → (B ∩ Iio c).ncard < (B ∩ Iio c').ncard := by
    intro c hc c' hc' hcc
    obtain ⟨m, ⟨hmA, hcm⟩, hmin⟩ := (hA.subset (inter_subset_left (t := Ioi c))).exists_minimal
      ⟨c', hc', hcc⟩
    have hmin' : ∀ s ∈ A, c < s → m ≤ s := fun s hs hcs => by
      by_contra hlt
      exact hlt (hmin ⟨hs, hcs⟩ (not_le.1 hlt).le)
    have e : A ∩ Iio m = insert c (A ∩ Iio c) := by
      ext s
      simp only [mem_inter_iff, mem_Iio, mem_insert_iff]
      constructor
      · rintro ⟨hs, hsm⟩
        rcases lt_trichotomy s c with h | h | h
        · exact Or.inr ⟨hs, h⟩
        · exact Or.inl h
        · exact absurd (hmin' s hs h) (not_le.2 hsm)
      · rintro (rfl | ⟨hs, h⟩)
        · exact ⟨hc, hcm⟩
        · exact ⟨hs, h.trans hcm⟩
    have e1 := h c hc
    have e2 := h m hmA
    rw [e, ncard_insert_of_notMem (by simp) (hA.subset inter_subset_left)] at e2
    have hne : (B ∩ Iio c).ncard ≠ (B ∩ Iio m).ncard := by
      intro heq
      rw [← heq, ← e1] at e2
      push_cast at e2
      have : (1 : ZMod 2) = 0 := by linear_combination e2
      exact absurd this (by decide)
    exact lt_of_lt_of_le (lt_of_le_of_ne (mono c m hcm.le) hne) (mono m c' (hmin' c' hc' hcc))
  have hinj : InjOn (fun c => (B ∩ Iio c).ncard) A := by
    intro c hc c' hc' heq
    rcases lt_trichotomy c c' with h | h | h
    · exact absurd heq (strict c hc c' hc' h).ne
    · exact h
    · exact absurd heq (strict c' hc' c hc h).ne'
  have hmaps : ∀ c ∈ A, (fun c => (B ∩ Iio c).ncard) c ∈ ((Finset.range (B.ncard + 1) : Finset ℕ) : Set ℕ) := by
    intro c _
    simp only [Finset.coe_range, mem_Iio]
    exact Nat.lt_succ_of_le (ncard_le_ncard inter_subset_left hB)
  have := ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
  rwa [ncard_coe_finset, Finset.card_range] at this

section
variable {M O : Type*} [TopologicalSpace M] (U : O → Set M) (τ : O → M → ℝ) (neg : O → O)

/-- Closed leaf sets. -/
structure Leaf (L : Set M) : Prop where
  ne : L.Nonempty
  cl : IsClosed L
  pc : IsPreconnected L
  fin : ∀ a, (τ a '' (U a ∩ L)).Finite
  loc : ∀ a, ∀ x ∈ U a, x ∈ L → ∀ᶠ y in 𝓝 x, (y ∈ L ↔ τ a y = τ a x)

variable {U τ neg}

theorem incl_neg (hneg : ∀ a, U (neg a) = U a ∧ ∀ x, τ (neg a) x = -τ a x)
    {a b : O} (h : Incl U τ a b) : Incl U τ (neg a) (neg b) := by
  refine ⟨by rw [(hneg a).1, (hneg b).1]; exact h.1, fun x hx => ?_⟩
  rw [(hneg a).1] at hx
  filter_upwards [h.2 x hx] with y hy
  simpa only [(hneg a).2, (hneg b).2, neg_lt_neg_iff] using And.symm hy

theorem plaque_sub {L : Set M} (hL : Leaf U τ L) (hUo : ∀ a, IsOpen (U a))
    (hpl : ∀ a s, IsPreconnected {x | x ∈ U a ∧ τ a x = s}) {a : O} {x y : M}
    (hx : x ∈ U a) (hy : y ∈ U a) (hxL : x ∈ L) (h : τ a y = τ a x) : y ∈ L := by
  let P := {z | z ∈ U a ∧ τ a z = τ a x}
  let W := {z | ∀ᶠ w in 𝓝 z, w ∈ U a → τ a w = τ a x → w ∈ L}
  have hWo : IsOpen W := isOpen_setOfPred_eventually_nhds
  have hPW : P ⊆ W ∪ Lᶜ := by
    intro z hz
    by_cases hzL : z ∈ L
    · left
      filter_upwards [hL.loc a z hz.1 hzL] with w hw _ hw2
      exact hw.2 (hw2.trans hz.2.symm)
    · exact Or.inr hzL
  by_contra hyL
  obtain ⟨z, hzP, hzW, hzL⟩ := hpl a (τ a x) W Lᶜ hWo hL.cl.isOpen_compl hPW
    ⟨x, ⟨hx, rfl⟩, by
      filter_upwards [hL.loc a x hx hxL] with w hw _ hw2
      exact hw.2 hw2⟩ ⟨y, ⟨hy, h⟩, hyL⟩
  exact hzL ((hzW.self_of_nhds) hzP.1 hzP.2)

theorem Orb.mem {L : Set M} {x0 a0} (h0 : x0 ∈ L) (h1 : x0 ∈ U a0) {x a}
    (h : Orb U τ L x0 a0 x a) : x ∈ L ∧ x ∈ U a := by
  induction h with
  | base => exact ⟨h0, h1⟩
  | pl _ h1 h2 _ _ => exact ⟨h1, h2⟩
  | up _ h1 _ ih => exact ⟨ih.1, h1.1 ih.2⟩
  | down _ _ h2 ih => exact ⟨ih.1, h2⟩

def lev (U : O → Set M) (τ : O → M → ℝ) (L : Set M) (x0 : M) (a0 : O) (a : O) : Set ℝ :=
  {s | ∃ x, Orb U τ L x0 a0 x a ∧ τ a x = s}

theorem lev_sub {L : Set M} {x0 a0} (h0 : x0 ∈ L) (h1 : x0 ∈ U a0) (a : O) :
    lev U τ L x0 a0 a ⊆ τ a '' (U a ∩ L) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, ⟨(hx.mem h0 h1).2, (hx.mem h0 h1).1⟩, rfl⟩

theorem mem_lev {L : Set M} (hL : Leaf U τ L) (hUo : ∀ a, IsOpen (U a))
    (hpl : ∀ a s, IsPreconnected {x | x ∈ U a ∧ τ a x = s})
    {x0 a0} (h0 : x0 ∈ L) (h1 : x0 ∈ U a0) {a : O} {x : M} (hx : x ∈ U a) :
    τ a x ∈ lev U τ L x0 a0 a ↔ Orb U τ L x0 a0 x a := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hm := hy.mem h0 h1
    exact hy.pl (plaque_sub hL hUo hpl hm.2 hx hm.1 hyx.symm) hx hyx.symm
  · exact fun h => ⟨x, h, rfl⟩

noncomputable def hh (U : O → Set M) (τ : O → M → ℝ) (L : Set M) (x0 : M) (a0 : O) (a : O)
    (x : M) : ZMod 2 := ((lev U τ L x0 a0 a ∩ Iio (τ a x)).ncard : ZMod 2)

theorem hh_const {L : Set M} (hL : Leaf U τ L) (hUo : ∀ a, IsOpen (U a))
    (hτ : ∀ a, ContinuousOn (τ a) (U a)) (hUc : ∀ a, IsPreconnected (U a))
    (hpl : ∀ a s, IsPreconnected {x | x ∈ U a ∧ τ a x = s})
    {x0 a0} (h0 : x0 ∈ L) (h1 : x0 ∈ U a0) {a b : O} (hab : Incl U τ a b) :
    ∃ c : ZMod 2, ∀ x ∈ U a, hh U τ L x0 a0 a x = hh U τ L x0 a0 b x + c := by
  classical
  let f : M → ZMod 2 := fun x => hh U τ L x0 a0 a x - hh U τ L x0 a0 b x
  have hloc : ∀ x ∈ U a, ∀ᶠ y in 𝓝 x, f y = f x := by
    intro x hx
    have ca : ContinuousAt (τ a) x := (hτ a).continuousAt ((hUo a).mem_nhds hx)
    have cb : ContinuousAt (τ b) x := (hτ b).continuousAt ((hUo b).mem_nhds (hab.1 hx))
    have ea := ca.eventually (count_local _ ((hL.fin a).subset (lev_sub h0 h1 a)) (τ a x))
    have eb := cb.eventually (count_local _ ((hL.fin b).subset (lev_sub h0 h1 b)) (τ b x))
    filter_upwards [ea, eb, hab.2 x hx] with y hya hyb hy
    have hiff : (τ a x ∈ lev U τ L x0 a0 a ∧ τ a x < τ a y) ↔
        (τ b x ∈ lev U τ L x0 a0 b ∧ τ b x < τ b y) := by
      rw [mem_lev hL hUo hpl h0 h1 hx, mem_lev hL hUo hpl h0 h1 (hab.1 hx), hy.1]
      exact and_congr_left fun _ => ⟨fun h => h.up hab hx, fun h => h.down hab hx⟩
    simp only [f, hh]
    rw [hya, hyb]
    simp only [hiff]
    ring
  by_cases hne : (U a).Nonempty
  · obtain ⟨z, hz⟩ := hne
    refine ⟨f z, fun x hx => ?_⟩
    have : f x = f z := by
      refine (hUc a).induction₂ (fun x y => f x = f y) (fun x hx => ?_) ?_ ?_ hx hz
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hloc x hx)] with y hy using hy.symm
      · intro x y z _ _ _ h1 h2; exact h1.trans h2
      · intro x y _ _ h; exact h.symm
    rw [← this]; simp only [f]; ring
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- Every small box around a leaf point is reached in one of its two orientations. -/
theorem cover {L : Set M} (hL : Leaf U τ L) (hUo : ∀ a, IsOpen (U a)) {sm : Set O}
    (hcov : ∀ x, ∃ a ∈ sm, x ∈ U a)
    (hneg : ∀ a, U (neg a) = U a ∧ ∀ x, τ (neg a) x = -τ a x)
    (hnn : ∀ a, neg (neg a) = a) (hsm : ∀ a ∈ sm, neg a ∈ sm)
    (hinc : ∀ x, ∃ l, ∀ a ∈ sm, x ∈ U a → Incl U τ a l ∨ Incl U τ (neg a) l)
    {x0 a0} (h0 : x0 ∈ L) (h1 : x0 ∈ U a0) (ha0 : a0 ∈ sm) :
    ∀ x ∈ L, ∀ a ∈ sm, x ∈ U a → Orb U τ L x0 a0 x a ∨ Orb U τ L x0 a0 x (neg a) := by
  have link : ∀ x a b, a ∈ sm → b ∈ sm → x ∈ U b → Orb U τ L x0 a0 x a →
      Orb U τ L x0 a0 x b ∨ Orb U τ L x0 a0 x (neg b) := by
    intro x a b ha hb hxb hxa
    have hxa' := (hxa.mem h0 h1).2
    obtain ⟨l, hl⟩ := hinc x
    have hxnb : x ∈ U (neg b) := by rw [(hneg b).1]; exact hxb
    have key : ∀ m, Incl U τ a m → (Incl U τ b m ∨ Incl U τ (neg b) m) →
        Orb U τ L x0 a0 x b ∨ Orb U τ L x0 a0 x (neg b) := by
      intro m ham hbm
      rcases hbm with h | h
      · exact Or.inl ((hxa.up ham hxa').down h hxb)
      · exact Or.inr ((hxa.up ham hxa').down h hxnb)
    rcases hl a ha hxa' with h | h
    · exact key l h (hl b hb hxb)
    · have h' := incl_neg hneg h
      rw [hnn] at h'
      refine key (neg l) h' ?_
      rcases hl b hb hxb with q | q
      · exact Or.inr (incl_neg hneg q)
      · have q' := incl_neg hneg q
        rw [hnn] at q'
        exact Or.inl q'
  let E : Set M := {x | ∃ a ∈ sm, Orb U τ L x0 a0 x a}
  have locE : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, y ∈ L → (y ∈ E ↔ x ∈ E) := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hcov x
    filter_upwards [hL.loc a x hxa hx, (hUo a).mem_nhds hxa] with y hy hya hyL
    have e := hy.1 hyL
    have hxn : x ∈ U (neg a) := by rw [(hneg a).1]; exact hxa
    have hyn : y ∈ U (neg a) := by rw [(hneg a).1]; exact hya
    have e' : τ (neg a) y = τ (neg a) x := by rw [(hneg a).2, (hneg a).2, e]
    constructor
    · rintro ⟨b, hb, h⟩
      rcases link y b a hb ha hya h with h | h
      · exact ⟨a, ha, h.pl hx hxa e.symm⟩
      · exact ⟨neg a, hsm a ha, h.pl hx hxn e'.symm⟩
    · rintro ⟨b, hb, h⟩
      rcases link x b a hb ha hxa h with h | h
      · exact ⟨a, ha, h.pl hyL hya e⟩
      · exact ⟨neg a, hsm a ha, h.pl hyL hyn e'⟩
  have all : ∀ x ∈ L, x ∈ E := by
    intro x hx
    have : (x ∈ E ↔ x0 ∈ E) := by
      refine hL.pc.induction₂ (fun x y => (x ∈ E ↔ y ∈ E)) (fun x hx => ?_) ?_ ?_ hx h0
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (locE x hx), self_mem_nhdsWithin] with y hy hyL
          using (hy hyL).symm
      · intro x y z _ _ _ h1 h2; exact h1.trans h2
      · intro x y _ _ h; exact h.symm
    exact this.2 ⟨a0, ha0, Orb.base⟩
  intro x hx a ha hxa
  obtain ⟨b, hb, h⟩ := all x hx
  exact link x b a hb ha hxa h

theorem leaf_disj {L L' : Set M} (hL : Leaf U τ L) (hL' : Leaf U τ L')
    (hcov : ∀ x, ∃ a, x ∈ U a) {x : M} (hx : x ∈ L) (hx' : x ∈ L') : L ⊆ L' := by
  intro y hy
  have : (y ∈ L' ↔ x ∈ L') := by
    refine hL.pc.induction₂ (fun x y => (x ∈ L' ↔ y ∈ L')) (fun z hz => ?_) ?_ ?_ hy hx
    · by_cases hz' : z ∈ L'
      · obtain ⟨a, ha⟩ := hcov z
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hL.loc a z ha hz),
          mem_nhdsWithin_of_mem_nhds (hL'.loc a z ha hz'), self_mem_nhdsWithin] with w h1 h2 hw
        exact ⟨fun _ => h2.2 (h1.1 hw), fun _ => hz'⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hL'.cl.isOpen_compl.mem_nhds hz')] with w hw
        exact ⟨fun h => absurd h hz', fun h => absurd h hw⟩
    · intro x y z _ _ _ h1 h2; exact h1.trans h2
    · intro x y _ _ h; exact h.symm
  exact this.2 hx'

theorem leaf_bound [Finite O] {sm : Set O} (hUo : ∀ a, IsOpen (U a))
    (hτ : ∀ a, ContinuousOn (τ a) (U a)) (hUc : ∀ a, IsPreconnected (U a))
    (hpl : ∀ a s, IsPreconnected {x | x ∈ U a ∧ τ a x = s})
    (hcov : ∀ x, ∃ a ∈ sm, x ∈ U a)
    (hneg : ∀ a, U (neg a) = U a ∧ ∀ x, τ (neg a) x = -τ a x)
    (hnn : ∀ a, neg (neg a) = a) (hsm : ∀ a ∈ sm, neg a ∈ sm)
    (hinc : ∀ x, ∃ l, ∀ a ∈ sm, x ∈ U a → Incl U τ a l ∨ Incl U τ (neg a) l) :
    ∃ N : ℕ, ∀ L, Leaf U τ L → ∀ a ∈ sm, (τ a '' (U a ∩ L)).ncard ≤ N := by
  classical
  -- base points and data
  have hbase : ∀ L : {L // Leaf U τ L}, ∃ p : M × O, p.1 ∈ L.1 ∧ p.1 ∈ U p.2 ∧ p.2 ∈ sm := by
    rintro ⟨L, hL⟩
    obtain ⟨x, hx⟩ := hL.ne
    obtain ⟨a, ha, hxa⟩ := hcov x
    exact ⟨(x, a), hx, hxa, ha⟩
  choose bp hb0 hb1 hb2 using hbase
  have hdat : ∀ L : {L // Leaf U τ L}, ∃ c : O × O → ZMod 2, ∀ a b, Incl U τ a b → ∀ x ∈ U a,
      hh U τ L.1 (bp L).1 (bp L).2 a x = hh U τ L.1 (bp L).1 (bp L).2 b x + c (a, b) := by
    intro L
    have : ∀ p : O × O, ∃ c : ZMod 2, Incl U τ p.1 p.2 → ∀ x ∈ U p.1,
        hh U τ L.1 (bp L).1 (bp L).2 p.1 x = hh U τ L.1 (bp L).1 (bp L).2 p.2 x + c := by
      intro p
      by_cases hp : Incl U τ p.1 p.2
      · obtain ⟨c, hc⟩ := hh_const L.2 hUo hτ hUc hpl (hb0 L) (hb1 L) hp
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose c hc using this
    exact ⟨c, fun a b hab => hc (a, b) hab⟩
  choose c hc using hdat
  -- comparison of two leaves with the same data
  have cmp : ∀ L L' : {L // Leaf U τ L}, c L = c L' → ∀ a,
      (lev U τ L.1 (bp L).1 (bp L).2 a).ncard ≤ (lev U τ L'.1 (bp L').1 (bp L').2 a).ncard + 1 := by
    intro L L' hcc a
    let u : M → O → ZMod 2 := fun x a =>
      hh U τ L.1 (bp L).1 (bp L).2 a x + hh U τ L'.1 (bp L').1 (bp L').2 a x
    have hstep : ∀ a b, Incl U τ a b → ∀ x ∈ U a, u x a = u x b := by
      intro a b hab x hx
      simp only [u]
      rw [hc L a b hab x hx, hc L' a b hab x hx, hcc]
      have : (c L' (a, b)) + c L' (a, b) = 0 := CharTwo.add_self_eq_zero _
      linear_combination this
    have hu : ∀ x a, Orb U τ L.1 (bp L).1 (bp L).2 x a → u x a = u (bp L).1 (bp L).2 := by
      intro x a h
      induction h with
      | base => rfl
      | pl _ _ _ he ih => rw [← ih]; simp only [u, hh, he]
      | up _ hab hx ih => rw [← ih]; exact (hstep _ _ hab _ hx).symm
      | down _ hab hx ih => rw [← ih]; exact hstep _ _ hab _ hx
    refine interlace _ _ ((L.2.fin a).subset (lev_sub (hb0 L) (hb1 L) a))
      ((L'.2.fin a).subset (lev_sub (hb0 L') (hb1 L') a)) (u (bp L).1 (bp L).2) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hu x a hx
  -- uniform bound of the level sets of the lifts
  have hrep : ∀ d : O × O → ZMod 2, ∃ n : ℕ, ∀ L : {L // Leaf U τ L}, c L = d → ∀ a,
      (lev U τ L.1 (bp L).1 (bp L).2 a).ncard ≤ n := by
    intro d
    by_cases h : ∃ L', c L' = d
    · obtain ⟨L', hL'⟩ := h
      haveI := Fintype.ofFinite O
      refine ⟨(Finset.univ.sup fun a => (lev U τ L'.1 (bp L').1 (bp L').2 a).ncard) + 1,
        fun L hL a => (cmp L L' (hL.trans hL'.symm) a).trans ?_⟩
      exact Nat.succ_le_succ (Finset.le_sup (f := fun a =>
        (lev U τ L'.1 (bp L').1 (bp L').2 a).ncard) (Finset.mem_univ a))
    · exact ⟨0, fun L hL => absurd ⟨L, hL⟩ h⟩
  choose n hn using hrep
  haveI := Fintype.ofFinite O
  haveI : Fintype (ZMod 2) := ZMod.fintype 2
  refine ⟨Finset.univ.sup n + Finset.univ.sup n, fun L hL a ha => ?_⟩
  let LL : {L // Leaf U τ L} := ⟨L, hL⟩
  have h1 : ∀ a, (lev U τ L (bp LL).1 (bp LL).2 a).ncard ≤ Finset.univ.sup n := fun a =>
    (hn (c LL) LL rfl a).trans (Finset.le_sup (f := n) (Finset.mem_univ _))
  have hsub : τ a '' (U a ∩ L) ⊆ lev U τ L (bp LL).1 (bp LL).2 a ∪
      (fun r => -r) '' lev U τ L (bp LL).1 (bp LL).2 (neg a) := by
    rintro _ ⟨x, ⟨hxa, hxL⟩, rfl⟩
    rcases cover hL hUo hcov hneg hnn hsm hinc (hb0 LL) (hb1 LL) (hb2 LL) x hxL a ha hxa
      with h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨τ (neg a) x, ⟨x, h, rfl⟩, by simp [(hneg a).2]⟩
  have fa := (hL.fin a).subset (lev_sub (hb0 LL) (hb1 LL) a)
  have fn := (hL.fin (neg a)).subset (lev_sub (hb0 LL) (hb1 LL) (neg a))
  calc _ ≤ _ := ncard_le_ncard hsub (fa.union (fn.image _))
    _ ≤ _ := ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add (h1 a) ((ncard_image_le fn).trans (h1 (neg a)))

end
end OMA.P_mo_439448
namespace OMA.P_mo_439448
open Topology Set Manifold OMA.S_mo_439448
open scoped ContDiff Manifold

section calcs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem flat {g : V → ℝ} {z0 : V} (hg : ContDiffAt ℝ 1 g z0)
    (hs : Function.Surjective (fderiv ℝ g z0)) :
    ∃ (K : Submodule ℝ V) (Ψ : OpenPartialHomeomorph V (ℝ × K)), z0 ∈ Ψ.source ∧
      (∀ z, (Ψ z).1 = g z) ∧ ContDiffAt ℝ 1 Ψ.symm (Ψ z0) ∧ DifferentiableAt ℝ Ψ z0 := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hst : HasStrictFDerivAt g (fderiv ℝ g z0) z0 := hg.hasStrictFDerivAt one_ne_zero
  have hr : (fderiv ℝ g z0).range = ⊤ := LinearMap.range_eq_top.2 hs
  have hk := (fderiv ℝ g z0).ker_closedComplemented_of_finiteDimensional_range
  let φ := HasStrictFDerivAt.implicitFunctionDataOfComplemented g (fderiv ℝ g z0) hst hr hk
  let Ψ := hst.implicitToOpenPartialHomeomorphOfComplemented g _ hr hk
  have hsrc : z0 ∈ Ψ.source := hst.mem_implicitToOpenPartialHomeomorphOfComplemented_source hr hk
  have hd := φ.hasStrictFDerivAt.hasFDerivAt
  have hinv : Ψ.symm (Ψ z0) = z0 := Ψ.left_inv hsrc
  have hcd : ContDiffAt ℝ 1 Ψ z0 := by
    have : ContDiffAt ℝ 1 (fun y => (g y, Classical.choose hk (y - z0))) z0 := by
      refine hg.prodMk ?_
      exact (Classical.choose hk).contDiff.contDiffAt.comp z0 (contDiffAt_id.sub contDiffAt_const)
    exact this
  refine ⟨_, Ψ, hsrc, fun z => rfl, ?_, hcd.differentiableAt one_ne_zero⟩
  refine Ψ.contDiffAt_symm (Ψ.map_source hsrc) (f₀' :=
    φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv φ.range_rightDeriv
          φ.isCompl_ker) ?_ ?_
  · rw [hinv]; exact hd
  · rw [hinv]; exact hcd

theorem compat_aux {g1 g2 : V → ℝ} {z0 : V} (h1 : ContDiffAt ℝ 1 g1 z0)
    (h2 : ContDiffAt ℝ 1 g2 z0) (s1 : Function.Surjective (fderiv ℝ g1 z0))
    (s2 : Function.Surjective (fderiv ℝ g2 z0))
    (hk : ∀ᶠ z in 𝓝 z0, ∀ w, fderiv ℝ g1 z w = 0 → fderiv ℝ g2 z w = 0) :
    (∃ N ∈ 𝓝 z0, ∀ y ∈ N, ∀ z ∈ N, (g1 y < g1 z ↔ g2 y < g2 z)) ∨
    (∃ N ∈ 𝓝 z0, ∀ y ∈ N, ∀ z ∈ N, (g1 y < g1 z ↔ g2 z < g2 y)) := by
  obtain ⟨K, Ψ, hsrc, hfst, hsy, hdΨ⟩ := flat h1 s1
  have hinv : Ψ.symm (Ψ z0) = z0 := Ψ.left_inv hsrc
  have ht : Ψ z0 ∈ Ψ.target := Ψ.map_source hsrc
  let G : ℝ × K → ℝ := fun p => g2 (Ψ.symm p)
  have hG : ContDiffAt ℝ 1 G (Ψ z0) := by
    have : ContDiffAt ℝ 1 g2 (Ψ.symm (Ψ z0)) := by rw [hinv]; exact h2
    exact this.comp (Ψ z0) hsy
  have hc : ContinuousAt Ψ.symm (Ψ z0) := Ψ.continuousAt_symm ht
  have hc' : Filter.Tendsto Ψ.symm (𝓝 (Ψ z0)) (𝓝 z0) := by
    have := hc.tendsto; rwa [hinv] at this
  have e0 : ∀ᶠ p in 𝓝 (Ψ z0), ∀ k : K, fderiv ℝ G p (0, k) = 0 := by
    filter_upwards [Ψ.open_target.eventually_mem ht |>.eventually_nhds, hsy.eventually (by simp),
      hc'.eventually (h1.eventually (by simp)), hc'.eventually (h2.eventually (by simp)),
      hc'.eventually hk] with p q1 q2 q3 q4 q5 k
    have d0 := (q2.differentiableAt one_ne_zero).hasFDerivAt
    have d1 := (q3.differentiableAt one_ne_zero).hasFDerivAt.comp p d0
    have d2 := (q4.differentiableAt one_ne_zero).hasFDerivAt.comp p d0
    have d3 : HasFDerivAt (g1 ∘ Ψ.symm) (ContinuousLinearMap.fst ℝ ℝ K) p := by
      refine hasFDerivAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [q1] with q hq
      change g1 (Ψ.symm q) = q.1
      rw [← hfst, Ψ.right_inv hq]
    have e := congrArg (fun L : ℝ × K →L[ℝ] ℝ => L (0, k)) (d1.unique d3)
    have := q5 (fderiv ℝ Ψ.symm p (0, k)) (by simpa using e)
    rw [show fderiv ℝ G p = _ from d2.fderiv]
    simpa using this
  let lam : ℝ × K → ℝ := fun p => fderiv ℝ G p (1, 0)
  have hdec : ∀ p : ℝ × K, (∀ k : K, fderiv ℝ G p (0, k) = 0) → ∀ q : ℝ × K,
      fderiv ℝ G p q = q.1 * lam p := by
    intro p hp q
    have : q = q.1 • ((1 : ℝ), (0 : K)) + ((0 : ℝ), q.2) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, hp, add_zero, smul_eq_mul]
  have hlam0 : lam (Ψ z0) ≠ 0 := by
    intro h0
    have hz : ∀ q, fderiv ℝ G (Ψ z0) q = 0 := by
      intro q; rw [hdec _ e0.self_of_nhds, h0, mul_zero]
    have d1 : HasFDerivAt g2 ((fderiv ℝ G (Ψ z0)).comp (fderiv ℝ Ψ z0)) z0 := by
      refine ((hG.differentiableAt one_ne_zero).hasFDerivAt.comp z0
        hdΨ.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [Ψ.open_source.mem_nhds hsrc] with y hy
      change g2 y = g2 (Ψ.symm (Ψ y))
      rw [Ψ.left_inv hy]
    obtain ⟨w, hw⟩ := s2 1
    rw [d1.fderiv] at hw
    have : (0 : ℝ) = 1 := by rw [← hw]; exact (hz _).symm
    exact zero_ne_one this
  have hlc : ContinuousAt lam (Ψ z0) :=
    (hG.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hball : ∀ᶠ p in 𝓝 (Ψ z0), (∀ k : K, fderiv ℝ G p (0, k) = 0) ∧ DifferentiableAt ℝ G p ∧
      (0 < lam (Ψ z0) * lam p) := by
    refine e0.and (Filter.Eventually.and ?_ ?_)
    · filter_upwards [hG.eventually (by simp)] with p hp using hp.differentiableAt one_ne_zero
    · exact (continuousAt_const.mul hlc).eventually (lt_mem_nhds (mul_self_pos.2 hlam0))
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 hball
  have mvt : ∀ p ∈ Metric.ball (Ψ z0) ε, ∀ q ∈ Metric.ball (Ψ z0) ε,
      ∃ l, 0 < lam (Ψ z0) * l ∧ G q - G p = (q.1 - p.1) * l := by
    intro p hp q hq
    obtain ⟨z, hz, he⟩ := domain_mvt (f := G) (f' := fderiv ℝ G)
      (fun x hx => (hB x hx).2.1.hasFDerivAt.hasFDerivWithinAt) (convex_ball (Ψ z0) ε) hp hq
    have hzB := (convex_ball (Ψ z0) ε).segment_subset hp hq hz
    exact ⟨lam z, (hB z hzB).2.2, by rw [he, hdec z (hB z hzB).1]; rfl⟩
  have hN : Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ z0) ε ∈ 𝓝 z0 :=
    Filter.inter_mem (Ψ.open_source.mem_nhds hsrc)
      ((Ψ.continuousAt hsrc).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  have key : ∀ y ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ z0) ε,
      ∀ z ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ z0) ε,
      ∃ l, 0 < lam (Ψ z0) * l ∧ g2 z - g2 y = (g1 z - g1 y) * l := by
    intro y hy z hz
    obtain ⟨l, hl, he⟩ := mvt _ hy.2 _ hz.2
    refine ⟨l, hl, ?_⟩
    simp only [G] at he
    rwa [Ψ.left_inv hy.1, Ψ.left_inv hz.1, hfst, hfst] at he
  rcases lt_or_gt_of_ne hlam0 with hneg | hpos
  · right
    refine ⟨_, hN, fun y hy z hz => ?_⟩
    obtain ⟨l, hl, he⟩ := key y hy z hz
    have hl' : l < 0 := by
      by_contra h
      exact absurd hl (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg.le (not_lt.1 h)))
    constructor
    · intro h
      have := mul_neg_of_pos_of_neg (sub_pos.2 h) hl'
      linarith
    · intro h
      by_contra h'
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (not_lt.1 h')) hl'.le
      linarith
  · left
    refine ⟨_, hN, fun y hy z hz => ?_⟩
    obtain ⟨l, hl, he⟩ := key y hy z hz
    have hl' : 0 < l := by
      by_contra h
      exact absurd hl (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 h)))
    constructor
    · intro h
      have := mul_pos (sub_pos.2 h) hl'
      linarith
    · intro h
      by_contra h'
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 h')) hl'.le
      linarith
end calcs

universe u v
section geo
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 3) M] [IsManifold (𝓡 3) ∞ M]
  (F : CodimensionOneFoliation M)

theorem chart_facts {c : OpenPartialHomeomorph M (E 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {p x : M} (hx : x ∈ c.source)
    (hxp : x ∈ F.domain p) :
    ContDiffAt ℝ 1 (fun z => F.transverse p (c.symm z)) (c x) ∧
    fderiv ℝ (fun z => F.transverse p (c.symm z)) (c x) =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.transverse p) x).comp
        ((mfderiv (𝓡 3) (𝓡 3) c.symm (c x) : E 3 →L[ℝ] E 3)) ∧
    Function.Surjective (fderiv ℝ (fun z => F.transverse p (c.symm z)) (c x)) := by
  have hinv : c.symm (c x) = x := c.left_inv hx
  have hT : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.transverse p) x :=
    (F.smooth_transverse p).contMDiffAt ((F.isOpen_domain p).mem_nhds hxp)
  have hcs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm (c x) :=
    contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)
  have hcx : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c x := contMDiffAt_of_mem_maximalAtlas hc hx
  have hT' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.transverse p) (c.symm (c x)) := by
    rw [hinv]; exact hT
  have hcomp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => F.transverse p (c.symm z)) (c x) :=
    hT'.comp (c x) hcs
  have hcd : ContDiffAt ℝ ∞ (fun z => F.transverse p (c.symm z)) (c x) := hcomp.contDiffAt
  have hf : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => F.transverse p (c.symm z)) (c x)
      (fderiv ℝ (fun z => F.transverse p (c.symm z)) (c x)) :=
    (hcd.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  refine ⟨hcd.of_le (by exact_mod_cast le_top), ?_, ?_⟩
  · have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (F.transverse p) (c.symm (c x))
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.transverse p) x) := by
      have := (hT.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [hinv]; exact this
    have h2 := (hcs.mdifferentiableAt (by simp)).hasMFDerivAt
    exact hasMFDerivAt_unique hf (h1.comp (c x) h2)
  · have h2 := (hcx.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := hf.comp x h2
    have h4 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (F.transverse p) x _ := h3.congr_of_eventuallyEq (by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      change F.transverse p y = F.transverse p (c.symm (c y))
      rw [c.left_inv hy])
    intro r
    obtain ⟨w, hw⟩ := F.submersion p x hxp r
    rw [h4.mfderiv] at hw
    exact ⟨mfderiv (𝓡 3) (𝓡 3) c x w, hw⟩

theorem compat {p q x : M} (hp : x ∈ F.domain p) (hq : x ∈ F.domain q) :
    (∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, (F.transverse p y < F.transverse p z ↔
      F.transverse q y < F.transverse q z)) ∨
    (∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, (F.transverse p y < F.transverse p z ↔
      F.transverse q z < F.transverse q y)) := by
  let c := chartAt (E 3) x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ x
  obtain ⟨a1, -, a3⟩ := chart_facts F hc hx hp
  obtain ⟨b1, -, b3⟩ := chart_facts F hc hx hq
  have hcs : Filter.Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  have hk : ∀ᶠ z in 𝓝 (c x), ∀ w, fderiv ℝ (fun z => F.transverse p (c.symm z)) z w = 0 →
      fderiv ℝ (fun z => F.transverse q (c.symm z)) z w = 0 := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx),
      hcs.eventually ((F.isOpen_domain p).mem_nhds hp),
      hcs.eventually ((F.isOpen_domain q).mem_nhds hq)] with z hz h1 h2 w hw
    have e1 := (chart_facts F hc (c.map_target hz) h1).2.1
    have e2 := (chart_facts F hc (c.map_target hz) h2).2.1
    rw [c.right_inv hz] at e1 e2
    rw [e1] at hw
    rw [e2]
    exact (F.same_kernel p q _ h1 h2 _).1 hw
  have hpull : ∀ N ∈ 𝓝 (c x), c.source ∩ c ⁻¹' N ∈ 𝓝 x := fun N hN =>
    Filter.inter_mem (c.open_source.mem_nhds hx) ((c.continuousAt hx).preimage_mem_nhds hN)
  rcases compat_aux a1 b1 a3 b3 hk with ⟨N, hN, h⟩ | ⟨N, hN, h⟩
  · refine Or.inl ⟨_, hpull N hN, fun y hy z hz => ?_⟩
    have := h _ hy.2 _ hz.2
    rwa [c.left_inv hy.1, c.left_inv hz.1] at this
  · refine Or.inr ⟨_, hpull N hN, fun y hy z hz => ?_⟩
    have := h _ hy.2 _ hz.2
    rwa [c.left_inv hy.1, c.left_inv hz.1] at this

theorem both_sides {p x : M} (hp : x ∈ F.domain p) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ y ∈ N, F.transverse p x < F.transverse p y := by
  let c := chartAt (E 3) x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ x
  obtain ⟨a1, -, a3⟩ := chart_facts F hc hx hp
  have hm := (a1.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 a3)
  have hcs : Filter.Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  have h2 := Filter.image_mem_map (m := fun z => F.transverse p (c.symm z)) (hcs hN)
  rw [hm, c.left_inv hx] at h2
  obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ := ((nhdsWithin_le_nhds h2 : _ ∈ 𝓝[>] (F.transverse p x))
    |> fun h => (Filter.inter_mem h self_mem_nhdsWithin)) |> Filter.nonempty_of_mem
  exact ⟨c.symm z, hz, hr⟩

/-- Flow boxes. -/
structure Box (p : M) (U : Set M) : Prop where
  sub : U ⊆ F.domain p
  op : IsOpen U
  pc : IsPreconnected U
  ct : ∀ s, {y | y ∈ U ∧ F.transverse p y = s}.Nonempty →
    ContractibleSpace {y | y ∈ U ∧ F.transverse p y = s}
  cp : ∃ K, IsCompact K ∧ U ⊆ K ∧ K ⊆ F.domain p

theorem exists_box (x : M) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ U, Box F x U ∧ x ∈ U ∧ U ⊆ W := by
  let c := chartAt (E 3) x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source _ x
  obtain ⟨a1, -, a3⟩ := chart_facts F hc hx (F.mem_domain x)
  obtain ⟨K, Ψ, hsrc, hfst, -, -⟩ := flat a1 a3
  let φ := c.trans Ψ
  have hxφ : x ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.trans_source]; exact ⟨hx, hsrc⟩
  have hφ1 : ∀ y ∈ φ.source, (φ y).1 = F.transverse x y := by
    intro y hy
    have hy' : y ∈ c.source := by
      simp only [φ, OpenPartialHomeomorph.trans_source] at hy; exact hy.1
    change (Ψ (c y)).1 = _
    rw [hfst, c.left_inv hy']
  have htgt : φ x ∈ φ.target := φ.map_source hxφ
  have hn : φ.target ∩ φ.symm ⁻¹' (W ∩ F.domain x) ∈ 𝓝 (φ x) := by
    refine Filter.inter_mem (φ.open_target.mem_nhds htgt) ?_
    refine (φ.continuousAt_symm htgt).preimage_mem_nhds ?_
    rw [φ.left_inv hxφ]
    exact Filter.inter_mem hW ((F.isOpen_domain x).mem_nhds (F.mem_domain x))
  obtain ⟨ε, hε, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  have hBt : Metric.ball (φ x) ε ⊆ φ.target := fun q hq =>
    (hB (Metric.ball_subset_closedBall hq)).1
  have mem_U : ∀ y, y ∈ φ.symm '' Metric.ball (φ x) ε → y ∈ φ.source ∧ φ y ∈ Metric.ball (φ x) ε := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨φ.map_target (hBt hq), ?_⟩
    rw [φ.right_inv (hBt hq)]; exact hq
  haveI : ProperSpace (ℝ × K) := FiniteDimensional.proper ℝ _
  refine ⟨φ.symm '' Metric.ball (φ x) ε, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hB (Metric.ball_subset_closedBall hq)).2.2
  · exact φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hBt
  · exact (convex_ball (φ x) ε).isPreconnected.image _ (φ.continuousOn_symm.mono hBt)
  · intro s hs
    let C : Set (ℝ × K) := Metric.ball (φ x) ε ∩ {q | q.1 = s}
    have hCc : Convex ℝ C := by
      refine (convex_ball (φ x) ε).inter ?_
      exact (convex_singleton s).linear_preimage (LinearMap.fst ℝ ℝ K)
    let A : Set M := {y | y ∈ φ.symm '' Metric.ball (φ x) ε ∧ F.transverse x y = s}
    have hA1 : ∀ y ∈ A, φ y ∈ C := fun y hy =>
      ⟨(mem_U y hy.1).2, (hφ1 y (mem_U y hy.1).1).trans hy.2⟩
    have hA2 : ∀ q ∈ C, φ.symm q ∈ A := fun q hq =>
      ⟨⟨q, hq.1, rfl⟩, by
        rw [← hφ1 _ (φ.map_target (hBt hq.1)), φ.right_inv (hBt hq.1)]; exact hq.2⟩
    have hCne : C.Nonempty := by
      obtain ⟨y, hy⟩ := hs
      exact ⟨φ y, hA1 y hy⟩
    haveI : ContractibleSpace C := hCc.contractibleSpace hCne
    let e : A ≃ₜ C :=
      { toFun := fun y => ⟨φ y, hA1 y y.2⟩
        invFun := fun q => ⟨φ.symm q, hA2 q q.2⟩
        left_inv := fun y => Subtype.ext (φ.left_inv (mem_U y y.2.1).1)
        right_inv := fun q => Subtype.ext (φ.right_inv (hBt q.2.1))
        continuous_toFun := Continuous.subtype_mk
          (continuousOn_iff_continuous_domRestrict.1
            (φ.continuousOn.mono fun y hy => (mem_U y hy.1).1)) _
        continuous_invFun := Continuous.subtype_mk
          (continuousOn_iff_continuous_domRestrict.1
            (φ.continuousOn_symm.mono fun q hq => hBt hq.1)) _ }
    exact e.contractibleSpace
  · refine ⟨φ.symm '' Metric.closedBall (φ x) ε, ?_, image_mono Metric.ball_subset_closedBall, ?_⟩
    · exact (isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono fun q hq => (hB hq).1)
    · rintro _ ⟨q, hq, rfl⟩
      exact (hB hq).2.2
  · exact ⟨φ x, Metric.mem_ball_self hε, φ.left_inv hxφ⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hB (Metric.ball_subset_closedBall hq)).2.1

variable {S : Type v} [TopologicalSpace S] [ChartedSpace (E 2) S] [IsManifold (𝓡 2) ∞ S]

theorem leaf_const {i : S → M} (hi : IsLeafEmbedding F i) {p : M} {a : S}
    (ha : i a ∈ F.domain p) : ∀ᶠ a' in 𝓝 a, F.transverse p (i a') = F.transverse p (i a) := by
  have hicm : ContMDiff (𝓡 2) (𝓡 3) ∞ i := hi.1.isImmersion.contMDiff
  let f : S → ℝ := fun a' => F.transverse p (i a')
  let A : Set S := i ⁻¹' F.domain p
  have hA : IsOpen A := (F.isOpen_domain p).preimage hicm.continuous
  let e := chartAt (E 2) a
  have he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S := IsManifold.chart_mem_maximalAtlas a
  have hae : a ∈ e.source := mem_chart_source _ a
  have hd : ∀ z ∈ e.target, e.symm z ∈ A →
      HasFDerivAt (fun z => f (e.symm z)) (0 : E 2 →L[ℝ] ℝ) z := by
    intro z hz hzA
    have h1 := (((F.smooth_transverse p).contMDiffAt ((F.isOpen_domain p).mem_nhds hzA)).mdifferentiableAt
        (n := ∞) (by simp)).hasMFDerivAt
    have h2 := ((hicm (e.symm z)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := ((contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h4 := (h1.comp (e.symm z) h2).comp z h3
    refine HasFDerivAt.congr_fderiv (f := fun z => f (e.symm z)) h4.hasFDerivAt ?_
    apply ContinuousLinearMap.ext
    intro w
    exact (F.same_kernel _ p _ (F.mem_domain _) hzA _).1 (hi.2 (e.symm z) _)
  have hn : e.target ∩ e.symm ⁻¹' A ∈ 𝓝 (e a) := by
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hae)) ?_
    refine (e.continuousAt_symm (e.map_source hae)).preimage_mem_nhds ?_
    rw [e.left_inv hae]; exact hA.mem_nhds ha
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 hn
  have hconst : ∀ z ∈ Metric.ball (e a) ε, f (e.symm z) = f (e.symm (e a)) := by
    intro z hz
    refine (convex_ball (e a) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun z => f (e.symm z))
      (fun w hw => (hd w (hB hw).1 (hB hw).2).differentiableAt.differentiableWithinAt)
      (fun w hw => ?_) hz (Metric.mem_ball_self hε)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
    exact (hd w (hB hw).1 (hB hw).2).fderiv
  filter_upwards [e.open_source.mem_nhds hae,
    (e.continuousAt hae).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with a' h1 h2
  have := hconst _ h2
  rwa [e.left_inv h1, e.left_inv hae] at this

theorem leaf_loc {i : S → M} (hi : IsLeafEmbedding F i) {p : M} {a : S}
    (ha : i a ∈ F.domain p) :
    ∀ᶠ y in 𝓝 (i a), (y ∈ range i ↔ F.transverse p y = F.transverse p (i a)) := by
  have h := hi.1.isImmersion.isImmersionAt a
  let c := h.codChart
  let d := h.domChart
  let eq := h.equiv
  have hcA : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := h.codChart_mem_maximalAtlas
  have hac : i a ∈ c.source := h.mem_codChart_source
  have had : a ∈ d.source := h.mem_domChart_source
  have hsub : ∀ a' ∈ d.source, i a' ∈ c.source := fun a' h' => h.source_subset_preimage_source h'
  have hw : ∀ u ∈ d.target, c (i (d.symm u)) = eq (u, 0) := by
    intro u hu
    have hu' : u ∈ (h.domChart.extend (𝓡 2)).target := by
      simpa [OpenPartialHomeomorph.extend_target] using hu
    have := h.writtenInCharts hu'
    simpa using this
  obtain ⟨g1, -, g3⟩ := chart_facts F hcA hac ha
  let g : E 3 → ℝ := fun z => F.transverse p (c.symm z)
  let w0 : E 2 × h.complement := (d a, 0)
  have hw0 : eq w0 = c (i a) := by
    have := hw (d a) (d.map_source had)
    rw [d.left_inv had] at this
    exact this.symm
  have hgs : HasStrictFDerivAt g (fderiv ℝ g (c (i a))) (eq w0) := by
    rw [hw0]; exact g1.hasStrictFDerivAt one_ne_zero
  let G : E 2 × h.complement → ℝ := fun w => g (eq w)
  let G' : E 2 × h.complement →L[ℝ] ℝ :=
    (fderiv ℝ g (c (i a))).comp (eq : E 2 × h.complement →L[ℝ] E 3)
  have hG : HasStrictFDerivAt G G' w0 := hgs.comp w0 eq.hasStrictFDerivAt
  have hG's : Function.Surjective G' := g3.comp eq.surjective
  -- constancy in the first variable
  have hu0 : ∀ᶠ u in 𝓝 (d a), G (u, 0) = G w0 := by
    have ht : Filter.Tendsto d.symm (𝓝 (d a)) (𝓝 a) := by
      have := (d.continuousAt_symm (d.map_source had)).tendsto
      rwa [d.left_inv had] at this
    filter_upwards [d.open_target.mem_nhds (d.map_source had),
      ht.eventually (leaf_const F hi ha)] with u hu h2
    simp only [G, g]
    rw [hw0, ← hw u hu, c.left_inv (hsub _ (d.map_target hu)), c.left_inv hac]
    exact h2
  have hG'0 : ∀ u : E 2, G' (u, 0) = 0 := by
    intro u
    have d1 : HasFDerivAt (fun u : E 2 => G (u, 0))
        (G'.comp (ContinuousLinearMap.inl ℝ (E 2) h.complement)) (d a) := by
      have h1 : HasFDerivAt (fun u : E 2 => (u, (0 : h.complement)))
        (ContinuousLinearMap.inl ℝ (E 2) h.complement) (d a) :=
        (ContinuousLinearMap.inl ℝ (E 2) h.complement).hasFDerivAt
      exact HasFDerivAt.comp (d a) (g := G) hG.hasFDerivAt h1
    have d2 : HasFDerivAt (fun u : E 2 => G (u, 0)) (0 : E 2 →L[ℝ] ℝ) (d a) :=
      (hasFDerivAt_const (G w0) (d a)).congr_of_eventuallyEq hu0
    exact congrArg (fun L : E 2 →L[ℝ] ℝ => L u) (d1.unique d2)
  haveI fd1 : FiniteDimensional ℝ (E 2 × h.complement) := eq.symm.toLinearEquiv.finiteDimensional
  haveI fd2 : FiniteDimensional ℝ h.complement :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (E 2) h.complement) Prod.snd_surjective
  have hrank : Module.finrank ℝ h.complement = Module.finrank ℝ ℝ := by
    have e1 := eq.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at e1
    rw [Module.finrank_self]; omega
  let H : h.complement →ₗ[ℝ] ℝ := G'.toLinearMap.comp (LinearMap.inr ℝ (E 2) h.complement)
  have hHs : Function.Surjective H := by
    intro r
    obtain ⟨⟨u, v⟩, hv⟩ := hG's r
    refine ⟨v, ?_⟩
    change G' (0, v) = r
    have : ((u, v) : E 2 × h.complement) = (u, 0) + (0, v) := by simp
    rw [this, map_add, hG'0, zero_add] at hv
    exact hv
  have hHi : Function.Injective H :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hHs
  obtain ⟨κ, hκ0, hκ⟩ := H.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hHi)
  have hκ' : ∀ v, ‖v‖ ≤ κ * ‖H v‖ := fun v => ZeroHomClass.bound_of_antilipschitz H hκ v
  have hκp : (0 : ℝ) < κ := by exact_mod_cast hκ0
  have hlo := hG.isLittleO.def (c := 1 / (2 * κ)) (by positivity)
  have ht2 : Filter.Tendsto (fun w : E 2 × h.complement => (w, (w.1, (0 : h.complement))))
      (𝓝 w0) (𝓝 (w0, w0)) := by
    have : Continuous (fun w : E 2 × h.complement => (w, (w.1, (0 : h.complement)))) := by fun_prop
    exact this.tendsto w0
  have hv0 : ∀ᶠ w in 𝓝 w0, G w = G (w.1, 0) → w.2 = 0 := by
    filter_upwards [ht2.eventually hlo] with w hw1 hw2
    have e1 : w - (w.1, 0) = (0, w.2) := by ext <;> simp
    simp only [hw2, sub_self, zero_sub, norm_neg, e1] at hw1
    have e2 : ‖((0 : E 2), w.2)‖ = ‖w.2‖ := by simp [Prod.norm_def]
    rw [e2] at hw1
    have e3 : ‖H w.2‖ ≤ 1 / (2 * κ) * ‖w.2‖ := hw1
    have e4 := (hκ' w.2).trans (mul_le_mul_of_nonneg_left e3 hκp.le)
    have e5 : (κ : ℝ) * (1 / (2 * κ) * ‖w.2‖) = ‖w.2‖ / 2 := by field_simp
    rw [e5] at e4
    have : ‖w.2‖ ≤ 0 := by linarith [norm_nonneg w.2]
    exact norm_le_zero_iff.1 this
  have ht3 : Filter.Tendsto (fun y => eq.symm (c y)) (𝓝 (i a)) (𝓝 w0) := by
    have h1 : ContinuousAt (fun y => eq.symm (c y)) (i a) :=
      eq.symm.continuous.continuousAt.comp (c.continuousAt hac)
    have : eq.symm (c (i a)) = w0 := by rw [← hw0]; exact eq.symm_apply_apply _
    rw [← this]; exact h1
  have ht4 : Filter.Tendsto (fun w : E 2 × h.complement => w.1) (𝓝 w0) (𝓝 (d a)) :=
    continuous_fst.tendsto w0
  have hdir := leaf_const F hi ha
  rw [hi.1.isEmbedding.isInducing.nhds_eq_comap, Filter.eventually_comap] at hdir
  filter_upwards [hdir, c.open_source.mem_nhds hac, ht3.eventually hv0,
    ht3.eventually (ht4.eventually hu0),
    ht3.eventually (ht4.eventually (d.open_target.mem_nhds (d.map_source had)))]
    with y q1 q2 q3 q4 q5
  constructor
  · rintro ⟨a', rfl⟩; exact q1 a' rfl
  · intro hy
    have e1 : G (eq.symm (c y)) = F.transverse p y := by
      simp only [G, g]; rw [eq.apply_symm_apply, c.left_inv q2]
    have e2 : G w0 = F.transverse p (i a) := by
      simp only [G, g]; rw [hw0, c.left_inv hac]
    have e3 := q3 (by rw [e1, hy, ← e2]; exact q4.symm)
    refine ⟨d.symm (eq.symm (c y)).1, ?_⟩
    have q5' : (eq.symm (c y)).1 ∈ d.target := q5
    apply c.injOn (hsub _ (d.map_target q5')) q2
    rw [hw _ q5', ← e3]
    exact eq.apply_symm_apply _

end geo
end OMA.P_mo_439448

namespace OMA.P_mo_439448
open Topology Set Manifold OMA.S_mo_439448
open scoped ContDiff Manifold
universe u v

section final
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 3) M] [IsManifold (𝓡 3) ∞ M]
  (F : CodimensionOneFoliation M)

theorem orient {p q : M} {A B : Set M} (hA : Box F p A) (hB : Box F q B) (hAB : A ⊆ B) :
    (∀ x ∈ A, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, (F.transverse p y < F.transverse p z ↔
      F.transverse q y < F.transverse q z)) ∨
    (∀ x ∈ A, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, (F.transverse p y < F.transverse p z ↔
      F.transverse q z < F.transverse q y)) := by
  let P : Set M := {x | ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, (F.transverse p y < F.transverse p z ↔
      F.transverse q y < F.transverse q z)}
  let Q : Set M := {x | ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, (F.transverse p y < F.transverse p z ↔
      F.transverse q z < F.transverse q y)}
  have hP : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨N, hN, h⟩
    obtain ⟨N', h1, h2, h3⟩ := mem_nhds_iff.1 hN
    filter_upwards [h2.mem_nhds h3] with y hy using ⟨N, mem_nhds_iff.2 ⟨N', h1, h2, hy⟩, h⟩
  have hQ : IsOpen Q := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨N, hN, h⟩
    obtain ⟨N', h1, h2, h3⟩ := mem_nhds_iff.1 hN
    filter_upwards [h2.mem_nhds h3] with y hy using ⟨N, mem_nhds_iff.2 ⟨N', h1, h2, hy⟩, h⟩
  have hcov : A ⊆ P ∪ Q := fun x hx => compat F (hA.sub hx) (hB.sub (hAB hx))
  have hdis : ∀ x ∈ A, x ∈ P → x ∈ Q → False := by
    rintro x hx ⟨N, hN, h⟩ ⟨N', hN', h'⟩
    obtain ⟨y, hy, hxy⟩ := both_sides F (hA.sub hx) (Filter.inter_mem hN hN')
    have e1 := (h x (mem_of_mem_nhds hN) y hy.1).1 hxy
    have e2 := (h' x (mem_of_mem_nhds hN') y hy.2).1 hxy
    exact lt_asymm e1 e2
  by_cases h : A ⊆ P
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hxP⟩ := not_subset.1 h
    have hxQ := (hcov hx).resolve_left hxP
    intro y hy
    rcases hcov hy with hyP | hyQ
    · obtain ⟨z, hz, hzP, hzQ⟩ := hA.pc P Q hP hQ hcov ⟨y, hy, hyP⟩ ⟨x, hx, hxQ⟩
      exact (hdis z hz hzP hzQ).elim
    · exact hyQ

/-- Box family, oriented. -/
def OU {J : Type*} (bU : J → Set M) (o : J × Bool) : Set M := bU o.1
def Oτ {J : Type*} (bp : J → M) (o : J × Bool) (x : M) : ℝ :=
  bif o.2 then F.transverse (bp o.1) x else -F.transverse (bp o.1) x

theorem incl_or {J : Type*} {bU : J → Set M} {bp : J → M} (hb : ∀ j, Box F (bp j) (bU j))
    {j l : J} (h : bU j ⊆ bU l) (b : Bool) :
    Incl (OU bU) (Oτ F bp) (j, b) (l, true) ∨ Incl (OU bU) (Oτ F bp) (j, !b) (l, true) := by
  have hself : ∀ {x : M} {N : Set M}, N ∈ 𝓝 x → x ∈ N := fun h => mem_of_mem_nhds h
  rcases orient F (hb j) (hb l) h with h1 | h1 <;> cases b
  · right
    refine ⟨h, fun x hx => ?_⟩
    obtain ⟨N, hN, hh⟩ := h1 x hx
    filter_upwards [hN] with y hy
    exact ⟨hh x (hself hN) y hy, hh y hy x (hself hN)⟩
  · left
    refine ⟨h, fun x hx => ?_⟩
    obtain ⟨N, hN, hh⟩ := h1 x hx
    filter_upwards [hN] with y hy
    exact ⟨hh x (hself hN) y hy, hh y hy x (hself hN)⟩
  · left
    refine ⟨h, fun x hx => ?_⟩
    obtain ⟨N, hN, hh⟩ := h1 x hx
    filter_upwards [hN] with y hy
    refine ⟨neg_lt_neg_iff.trans (hh y hy x (hself hN)), neg_lt_neg_iff.trans (hh x (hself hN) y hy)⟩
  · right
    refine ⟨h, fun x hx => ?_⟩
    obtain ⟨N, hN, hh⟩ := h1 x hx
    filter_upwards [hN] with y hy
    refine ⟨neg_lt_neg_iff.trans (hh y hy x (hself hN)), neg_lt_neg_iff.trans (hh x (hself hN) y hy)⟩

variable {S : Type v} [TopologicalSpace S] [ChartedSpace (E 2) S] [IsManifold (𝓡 2) ∞ S]

theorem fin_levels [T2Space M] [CompactSpace S] {i : S → M} (hi : IsLeafEmbedding F i)
    {p : M} {U : Set M} (hU : Box F p U) : (F.transverse p '' (U ∩ range i)).Finite := by
  obtain ⟨K, hK, hUK, hKd⟩ := hU.cp
  have hcl : IsCompact (range i) := isCompact_range hi.1.isEmbedding.continuous
  have hKL : IsCompact (K ∩ range i) := hK.inter_right hcl.isClosed
  obtain ⟨t, ht⟩ := hKL.elim_nhds_subcover'
    (fun x _ => {y | y ∈ range i → F.transverse p y = F.transverse p x}) (by
      rintro x ⟨hx, a, rfl⟩
      filter_upwards [leaf_loc F hi (hKd hx)] with y hy using hy.1)
  refine (t.finite_toSet.image (fun x => F.transverse p x.1)).subset ?_
  rintro _ ⟨y, ⟨hy, hyL⟩, rfl⟩
  have := ht ⟨hUK hy, hyL⟩
  simp only [mem_iUnion] at this
  obtain ⟨x, hxt, hx⟩ := this
  exact ⟨x, hxt, (hx hyL).symm⟩

theorem the_main [T2Space M] [SecondCountableTopology M] [CompactSpace M] :
    ∃ G : ℕ, 0 < G ∧
        ∀ (S : Type v) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
          [CompactSpace S] [ConnectedSpace S] [ChartedSpace (E 2) S] [IsManifold (𝓡 2) ∞ S]
          (i : S → M),
          IsOrientableSurface S → IsLeafEmbedding F i →
            Module.rank ℚ (rationalFirstHomology S) ≤ ((2 * G : ℕ) : Cardinal) := by
  classical
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  -- big boxes
  choose B hB hxB _ using fun x : M => exists_box F x (W := univ) Filter.univ_mem
  obtain ⟨tb, htb⟩ := CompactSpace.elim_nhds_subcover B (fun x => (hB x).op.mem_nhds (hxB x))
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set M))
    (c := fun x : tb => B x) isCompact_univ (fun x => (hB x).op) (by
      intro x _
      have : x ∈ ⋃ y ∈ tb, B y := by rw [htb]; trivial
      simp only [mem_iUnion] at this ⊢
      obtain ⟨y, hy, h⟩ := this
      exact ⟨⟨y, hy⟩, h⟩)
  -- small boxes
  choose A hA hxA hAs using fun x : M => exists_box F x (Metric.ball_mem_nhds x (half_pos hδ))
  obtain ⟨ts, hts⟩ := CompactSpace.elim_nhds_subcover A (fun x => (hA x).op.mem_nhds (hxA x))
  let J := tb ⊕ ts
  let bp : J → M := Sum.elim (fun x => x.1) (fun x => x.1)
  let bU : J → Set M := Sum.elim (fun x => B x.1) (fun x => A x.1)
  have hb : ∀ j, Box F (bp j) (bU j) := by
    rintro (x | x)
    · exact hB x
    · exact hA x
  have hstar : ∀ x : M, ∃ l : tb, ∀ j : ts, x ∈ A j → A j ⊆ B l := by
    intro x
    obtain ⟨l, hl⟩ := hleb x trivial
    refine ⟨l, fun j hj y hy => hl ?_⟩
    have h1 := Metric.mem_ball.1 (hAs j hj)
    have h2 := Metric.mem_ball.1 (hAs j hy)
    rw [Metric.mem_ball]
    calc dist y x ≤ dist y j + dist x j := dist_triangle_right _ _ _
      _ < δ := by linarith
  have hcovs : ∀ x : M, ∃ j : ts, x ∈ A j := by
    intro x
    have : x ∈ ⋃ y ∈ ts, A y := by rw [hts]; trivial
    simp only [mem_iUnion] at this
    obtain ⟨y, hy, h⟩ := this
    exact ⟨⟨y, hy⟩, h⟩
  let neg : J × Bool → J × Bool := fun o => (o.1, !o.2)
  let sm : Set (J × Bool) := {o | ∃ j : ts, o.1 = Sum.inr j}
  have hUo : ∀ a, IsOpen (OU bU a) := fun a => (hb a.1).op
  have hpl0 : ∀ j s, IsPreconnected {x | x ∈ bU j ∧ F.transverse (bp j) x = s} := by
    intro j s
    by_cases hne : {x | x ∈ bU j ∧ F.transverse (bp j) x = s}.Nonempty
    · haveI := (hb j).ct s hne
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    · rw [not_nonempty_iff_eq_empty.1 hne]; exact isPreconnected_empty
  have hpl : ∀ a s, IsPreconnected {x | x ∈ OU bU a ∧ Oτ F bp a x = s} := by
    rintro ⟨j, b⟩ s
    cases b
    · convert hpl0 j (-s) using 3 with x
      refine and_congr_right fun _ => ?_
      change -F.transverse (bp j) x = s ↔ _
      constructor <;> intro h <;> linarith
    · exact hpl0 j s
  have hτ : ∀ a, ContinuousOn (Oτ F bp a) (OU bU a) := by
    rintro ⟨j, b⟩
    have := ((F.smooth_transverse (bp j)).continuousOn).mono (hb j).sub
    cases b
    · exact this.neg
    · exact this
  obtain ⟨N, hN⟩ := leaf_bound (U := OU bU) (τ := Oτ F bp) (neg := neg) (sm := sm) hUo hτ
    (fun a => (hb a.1).pc) hpl
    (fun x => by
      obtain ⟨j, hj⟩ := hcovs x
      exact ⟨(Sum.inr j, true), ⟨j, rfl⟩, hj⟩)
    (fun a => ⟨rfl, fun x => by rcases a with ⟨j, _ | _⟩ <;> simp [Oτ, neg]⟩)
    (fun a => by simp [neg])
    (fun a ⟨j, hj⟩ => ⟨j, hj⟩)
    (fun x => by
      obtain ⟨l, hl⟩ := hstar x
      refine ⟨(Sum.inl l, true), ?_⟩
      rintro ⟨_, b⟩ ⟨j, rfl⟩ hx
      exact incl_or F hb (j := Sum.inr j) (l := Sum.inl l) (hl j hx) b)
  refine ⟨(ts.card * N) * (ts.card * N) + 1, Nat.succ_pos _, ?_⟩
  intro S _ _ _ _ _ _ _ i _ hi
  have hemb := hi.1.isEmbedding
  have hloc : ∀ j, ∀ x ∈ bU j, x ∈ range i →
      ∀ᶠ y in 𝓝 x, (y ∈ range i ↔ F.transverse (bp j) y = F.transverse (bp j) x) := by
    rintro j _ hx ⟨a, rfl⟩
    exact leaf_loc F hi ((hb j).sub hx)
  have hfin : ∀ j, (F.transverse (bp j) '' (bU j ∩ range i)).Finite := fun j =>
    fin_levels F hi (hb j)
  have hL : Leaf (OU bU) (Oτ F bp) (range i) := by
    refine ⟨range_nonempty i, (isCompact_range hemb.continuous).isClosed,
      isPreconnected_range hemb.continuous, ?_, ?_⟩
    · rintro ⟨j, b⟩
      cases b
      · refine ((hfin j).image (fun r => -r)).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · exact hfin j
    · rintro ⟨j, b⟩ x hx hxL
      filter_upwards [hloc j x hx hxL] with y hy
      cases b
      · exact hy.trans neg_inj.symm
      · exact hy
  have hcount : ∀ j : ts, (F.transverse j.1 '' (A j ∩ range i)).ncard ≤ N := fun j =>
    hN _ hL (Sum.inr j, true) ⟨j, rfl⟩
  -- plaques
  let P : (j : J) → ℝ → Set M := fun j s => {y | y ∈ bU j ∧ F.transverse (bp j) y = s}
  have hPL : ∀ j s x, x ∈ P j s → x ∈ range i → P j s ⊆ range i := by
    intro j s x hx hxL y hy
    exact plaque_sub hL hUo hpl (a := (j, true)) hx.1 hy.1 hxL (hy.2.trans hx.2.symm)
  have hctr : ∀ j s x, x ∈ P j s → x ∈ range i → ContractibleSpace (i ⁻¹' P j s) := by
    intro j s x hx hxL
    haveI : ContractibleSpace (P j s) := (hb j).ct s ⟨x, hx⟩
    exact (hemb.homeomorphOfSubsetRange (hPL j s x hx hxL)).contractibleSpace
  let ι0 := Σ j : ts, (F.transverse j.1 '' (A j ∩ range i) : Set ℝ)
  haveI : ∀ j : ts, Fintype (F.transverse j.1 '' (A j ∩ range i) : Set ℝ) := fun j =>
    (hfin (Sum.inr j)).fintype
  have hcard : Fintype.card ι0 ≤ ts.card * N := by
    rw [Fintype.card_sigma]
    calc _ ≤ ∑ j : ts, N := Finset.sum_le_sum fun j _ => by
          rw [← Nat.card_eq_fintype_card]; exact hcount j
      _ = _ := by simp
  let en := (Fintype.equivFin ι0).symm
  let V : Fin (Fintype.card ι0) → Set S := fun k => i ⁻¹' P (Sum.inr (en k).1) (en k).2.1
  have hVpt : ∀ k, ∃ x, x ∈ P (Sum.inr (en k).1) (en k).2.1 ∧ x ∈ range i := by
    intro k
    obtain ⟨x, hx, he⟩ := (en k).2.2
    exact ⟨x, ⟨hx.1, he⟩, hx.2⟩
  have hbound := H1_bound (X := S) V ?_ ?_ ?_ ?_
  · refine le_trans hbound ?_
    rw [Nat.cast_le, Fintype.card_fin]
    have := Nat.mul_le_mul hcard hcard
    omega
  · intro k
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have h1 := hemb.continuous.continuousAt.eventually (hloc _ _ ha.1 ⟨a, rfl⟩)
    have h2 := hemb.continuous.continuousAt.eventually
      ((hb (Sum.inr (en k).1)).op.mem_nhds ha.1)
    filter_upwards [h1, h2] with a' q1 q2
    exact ⟨q2, (q1.1 ⟨a', rfl⟩).trans ha.2⟩
  · intro k
    obtain ⟨x, hx, hxL⟩ := hVpt k
    haveI := hctr _ _ x hx hxL
    exact isPathConnected_iff_pathConnectedSpace.2 (inferInstanceAs (PathConnectedSpace
      (i ⁻¹' P (Sum.inr (en k).1) (en k).2.1)))
  · intro a
    obtain ⟨j, hj⟩ := hcovs (i a)
    let z : ι0 := ⟨j, ⟨F.transverse j.1 (i a), ⟨i a, ⟨hj, ⟨a, rfl⟩⟩, rfl⟩⟩⟩
    refine ⟨en.symm z, ?_⟩
    change i a ∈ P (Sum.inr (en (en.symm z)).1) (en (en.symm z)).2.1
    rw [Equiv.apply_symm_apply]
    exact ⟨hj, rfl⟩
  · rintro k k' ⟨a, ha, ha'⟩
    obtain ⟨l, hl⟩ := hstar (i a)
    have hsub : ∀ k, a ∈ V k → V k ⊆ i ⁻¹' P (Sum.inl l) (F.transverse l.1 (i a)) := by
      intro k ha b hb'
      have hAl : A (en k).1 ⊆ B l := hl _ ha.1
      have hsubL := hPL _ _ (i a) ha ⟨a, rfl⟩
      refine ⟨hAl hb'.1, ?_⟩
      refine (hpl0 (Sum.inr (en k).1) (en k).2.1).induction₂
        (fun x y => F.transverse l.1 x = F.transverse l.1 y) (fun x hx => ?_) ?_ ?_ hb' ha
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (hloc (Sum.inl l) x (hAl hx.1) (hsubL hx)), self_mem_nhdsWithin] with y h1 h2
        exact (h1.1 (hsubL h2)).symm
      · intro x y z _ _ _ h1 h2; exact h1.trans h2
      · intro x y _ _ h; exact h.symm
    refine ⟨_, union_subset (hsub k ha) (hsub k' ha'), ?_⟩
    exact hctr (Sum.inl l) _ (i a) ⟨hl _ ha.1 ha.1, rfl⟩ ⟨a, rfl⟩

end final
end OMA.P_mo_439448

theorem OMA.solution : type_of% @OMA.S_mo_439448.main := by
  intro M _ _ _ _ _ _ F
  exact OMA.P_mo_439448.the_main F
