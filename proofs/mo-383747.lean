import OMAStatements.S_mo_383747
import Mathlib

-- Problem: mo-383747
-- Upstream: https://mathoverflow.net/questions/383747
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_383747
namespace OMA.Aux_mo_383747
variable {V R H T : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup R] [Module ℝ R]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℝ T]
  {i : V →+ R} {j : H →+ T} {J : R →ₗ[ℝ] R}
  {E : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} {B : R →ₗ[ℝ] R →ₗ[ℝ] ℝ}

abbrev rs (i : V →+ R) (U : Submodule ℚ V) := Submodule.span ℝ (i '' (U : Set V))

lemma gen {U : Submodule ℚ V} {v : V} (hv : v ∈ U) : i v ∈ rs i U :=
  Submodule.subset_span ⟨v,hv,rfl⟩

lemma allspan (hi : IsRealification i) (x : R) :
    x ∈ Submodule.span ℝ (Set.range i) := by
  obtain ⟨_,n,b,c,h⟩ := hi
  rw [← c.sum_repr x]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b k,h k⟩)

lemma extendMap (hi : IsRealification i) (f : V →+ T)
    (hf : ∀ (q : ℚ) v, f (q • v) = (q : ℝ) • f v) :
    ∃ F : R →ₗ[ℝ] T, ∀ v, F (i v) = f v := by
  obtain ⟨hi,n,b,c,h⟩ := hi
  refine ⟨c.constr ℝ (fun k => f (b k)), fun v => ?_⟩
  rw [← b.sum_repr v]
  simp only [map_sum, hi, hf, map_smul, h, Module.Basis.constr_basis]

lemma descend (hi : IsRealification i) {U : Submodule ℚ V} {v : V}
    (hv : i v ∈ rs i U) : v ∈ U := by
  by_contra hn
  obtain ⟨f,hf,hU⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨F,hF⟩ := extendMap hi ((algebraMap ℚ ℝ).toAddMonoidHom.comp f.toAddMonoidHom)
    (by intros; simp)
  have he (u : V) : F (i u) = (f u : ℝ) := by simpa using hF u
  have hl : rs i U ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, he, LinearMap.mem_ker.mp (hU hu), Rat.cast_zero]
  have hz := LinearMap.mem_ker.mp (hl hv)
  rw [he] at hz
  exact hf (by exact_mod_cast hz)

lemma inj (hi : IsRealification i) : Function.Injective i := by
  intro x y he
  have h : x - y ∈ (⊥ : Submodule ℚ V) := descend hi (by rw [map_sub,he,sub_self]; exact zero_mem _)
  exact sub_eq_zero.mp h

lemma kerSpan (hi : IsRealification i) (hj : IsRealification j)
    (f : V →ₗ[ℚ] H) (F : R →ₗ[ℝ] T) (he : ∀ v, F (i v) = j (f v)) :
    rs i f.ker = F.ker := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, he, LinearMap.mem_ker.mp hv, map_zero]
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _ f.range_rangeRestrict
  obtain ⟨t,ht⟩ := s.exists_extend
  obtain ⟨L,hL⟩ := extendMap hj (i.comp t.toAddMonoidHom) (by intros; simp [hi.1])
  let D := LinearMap.id - L.comp F
  have hl : Submodule.span ℝ (Set.range i) ≤ (rs i f.ker).comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change i v - L (F (i v)) ∈ rs i f.ker
    rw [he,hL]
    change i v - i (t (f v)) ∈ _
    rw [← map_sub]
    apply gen
    have h1 : t (f v) = s (f.rangeRestrict v) := LinearMap.congr_fun ht (f.rangeRestrict v)
    have h2 : f (s (f.rangeRestrict v)) = f v :=
      congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))
    rw [LinearMap.mem_ker,map_sub,h1,h2,sub_self]
  intro x hx
  have hm : x - L (F x) ∈ rs i f.ker := hl (allspan hi x)
  rwa [LinearMap.mem_ker.mp hx,map_zero,sub_zero] at hm

lemma binj (hp : IsPolarization i J E B) : Function.Injective B := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  have := hp.2.2.2 x hn
  simp [hx] at this

lemma bij (hi : IsRealification i) (hp : IsPolarization i J E B) : Function.Bijective E := by
  obtain ⟨_,n,b,c,h⟩ := id hi
  let := Module.Finite.of_basis b
  have hin : Function.Injective E := by
    intro x y he
    apply inj hi
    apply binj hp
    apply c.ext
    intro k
    rw [← h,hp.1,hp.1,he]
  exact ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hin⟩

lemma spans (hi : IsRealification i) (hp : IsPolarization i J E B) (U : Submodule ℚ V) :
    realSpanDual i (U.map E) = (rs i U).map B := by
  obtain ⟨_,n,b,c,h⟩ := hi
  unfold realSpanDual rs
  rw [Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,ha⟩
    refine ⟨i u,⟨u,hu,rfl⟩,c.ext fun k => ?_⟩
    rw [← h,ha,hp.1]
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨E u,⟨u,hu,rfl⟩,hp.1 u⟩

lemma corr (hi : IsRealification i) (hj : IsComplexStructure J)
    (hp : IsPolarization i J E B) (U : Submodule ℚ V) :
    IsHodgeSubspace i J U ↔ IsDualHodgeSubspace i J (U.map E) := by
  have hd (x : R) : dualJ J (B x) = B (-J x) := by
    ext y
    change B x (J y) = B (-J x) y
    rw [← hp.2.2.1 x (J y),hj,map_neg,map_neg,LinearMap.neg_apply]
  unfold IsDualHodgeSubspace
  rw [spans hi hp]
  constructor
  · rintro hu _ ⟨x,hx,rfl⟩
    exact ⟨_,(rs i U).neg_mem (hu x hx),(hd x).symm⟩
  · intro hw x hx
    obtain ⟨y,hy,he⟩ := hw _ ⟨x,hx,rfl⟩
    rw [hd] at he
    rw [binj hp he] at hy
    exact (rs i U).neg_mem_iff.mp hy


lemma vanish (hp : IsPolarization i J E B)
    {U D : Submodule ℚ V} (ho : ∀ u ∈ U, ∀ d ∈ D, E u d = 0)
    {x y : R} (hx : x ∈ rs i U) (hy : y ∈ rs i D) : B x y = 0 := by
  have hl : rs i U ≤ LinearMap.ker (B.flip y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    have hr : rs i D ≤ LinearMap.ker (B (i u)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d,hd,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,hp.1,ho u hu d hd,Rat.cast_zero]
    exact hr hy
  exact hl hx

lemma decomp (hi : IsRealification i) (hj : IsComplexStructure J)
    (hp : IsPolarization i J E B) (U : Submodule ℚ V) (hu : IsHodgeSubspace i J U) :
    IsCompl U (dualAnn (U.map E)) ∧ IsHodgeSubspace i J (dualAnn (U.map E)) ∧
    Function.Bijective (restrictDual (U.map E) U) := by
  obtain ⟨_,n,b,_,_⟩ := id hi
  let := Module.Finite.of_basis b
  let D := dualAnn (U.map E)
  have ho : ∀ u ∈ U, ∀ d ∈ D, E u d = 0 :=
    fun u h _ hd => hd _ ⟨u,h,rfl⟩
  have hz (x : R) (hx : x ∈ rs i U) (he : ∀ y ∈ rs i U, B y x = 0) : x = 0 := by
    by_contra hn
    have ht := hp.2.2.1 (J x) x
    rw [hj,map_neg,LinearMap.neg_apply,he _ (hu _ hx)] at ht
    exact (ne_of_gt (hp.2.2.2 x hn)) (neg_eq_zero.mp ht)
  let f : V →ₗ[ℚ] Module.Dual ℚ U :=
    (LinearMap.dualMap U.subtype).comp E.flip
  have hk : f.ker = D := by
    ext v
    constructor
    · intro hv
      rintro _ ⟨u,h,rfl⟩
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨u,h⟩
    · intro hv
      apply LinearMap.mem_ker.mpr
      ext u
      exact ho u u.property v hv
  have hin : Function.Injective (f.comp U.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u he
    have hd : (u : V) ∈ D := hk ▸ (show (u : V) ∈ f.ker from he)
    apply Subtype.ext
    apply inj hi
    change i u = i 0
    rw [map_zero]
    exact hz _ (gen u.property) fun _ hy => vanish hp ho hy (gen hd)
  let e := LinearEquiv.ofBijective (f.comp U.subtype)
    ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hin⟩
  let p := e.symm.toLinearMap.comp f
  have hc : IsCompl U D := by
    have he : p.ker = D := by
      rw [← hk]
      ext v
      change e.symm (f v) = 0 ↔ f v = 0
      simp
    rw [← he]
    exact LinearMap.isCompl_of_proj (f := p) fun u => e.symm_apply_apply u
  refine ⟨hc,?_,?_⟩
  · intro x hx
    have hl : Submodule.span ℝ (Set.range i) ≤ rs i U ⊔ rs i D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,rfl⟩
      obtain ⟨u,hu',d,hd,rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ U ⊔ D by rw [hc.sup_eq_top]; trivial)
      exact Submodule.mem_sup.mpr ⟨_,gen hu',_,gen hd,(map_add i u d).symm⟩
    obtain ⟨u,hu',d,hd,he⟩ := Submodule.mem_sup.mp (hl (allspan hi (J x)))
    have h0 : u = 0 := by
      apply hz u hu'
      intro y hy
      have ha := hp.2.2.1 (J y) x
      rw [hj,map_neg,LinearMap.neg_apply,vanish hp ho (hu y hy) hx,
        ← he,map_add,vanish hp ho hy hd,add_zero] at ha
      exact neg_eq_zero.mp ha
    rw [h0,zero_add] at he
    exact he ▸ hd
  · have hinj : Function.Injective (restrictDual (U.map E) U) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      apply Subtype.ext
      ext v
      obtain ⟨u,h,d,hd,rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ U ⊔ D by rw [hc.sup_eq_top]; trivial)
      have h1 : w.val u = 0 := LinearMap.congr_fun hw ⟨u,h⟩
      change w.val (u+d) = 0
      rw [map_add,h1,hd _ w.property,zero_add]
    refine ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
    rw [Subspace.dual_finrank_eq]
    exact (LinearEquiv.ofBijective E (bij hi hp)).finrank_map_eq U


lemma pull (hi : IsRealification i) (hj : IsComplexStructure J)
    (hp : IsPolarization i J E B) (W : Submodule ℚ (Module.Dual ℚ V))
    (hw : IsDualHodgeSubspace i J W) :
    IsHodgeSubspace i J (W.comap E) ∧ (W.comap E).map E = W ∧
    IsCompl (W.comap E) (dualAnn W) ∧ IsHodgeSubspace i J (dualAnn W) ∧
    Function.Bijective (restrictDual W (W.comap E)) := by
  have he := Submodule.map_comap_eq_of_surjective (bij hi hp).2 W
  have hu := (corr hi hj hp (W.comap E)).mpr (by rwa [he])
  have hd := decomp hi hj hp _ hu
  rw [he] at hd
  exact ⟨hu,he,hd⟩

lemma ellReal : IsRealification ellRealify := by
  refine ⟨?_,2,Pi.basisFun ℚ (Fin 2),Pi.basisFun ℝ (Fin 2),?_⟩
  · intro q v
    ext k
    simp [ellRealify]
  · intro k
    ext l
    simp [ellRealify,Pi.single_apply,apply_ite]

lemma rot {U : Submodule ℚ (Fin 2 → ℚ)} (hu : IsHodgeSubspace ellRealify ellJ U)
    (v : Fin 2 → ℚ) (hv : v ∈ U) : ![-v 1,v 0] ∈ U := by
  apply descend ellReal
  have he : ellRealify ![-v 1,v 0] = ellJ (ellRealify v) := by
    ext k
    fin_cases k <;> simp [ellRealify,ellJ]
  rw [he]
  exact hu _ (gen hv)

lemma ellSimple (U : Submodule ℚ (Fin 2 → ℚ)) (hu : IsHodgeSubspace ellRealify ellJ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hd : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro he
    apply hn
    ext k
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  apply Submodule.eq_top_iff'.mpr
  intro w
  have he : ((v 0*w 0 + v 1*w 1)/(v 0^2+v 1^2)) • v +
      ((v 0*w 1 - v 1*w 0)/(v 0^2+v 1^2)) • ![-v 1,v 0] = w := by
    ext k
    fin_cases k <;> simp <;> field_simp <;> ring
  exact he ▸ U.add_mem (U.smul_mem _ hv) (U.smul_mem _ (rot hu v hv))

lemma ellPol : IsPolarization ellRealify ellJ ellE ellER := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    simp [ellRealify,ellE,ellER]
  · intro x
    simp [ellER,mul_comm]
  · intro x y
    simp [ellJ,ellER]
    ring
  · intro x hn
    simp [ellJ,ellER]
    by_contra! h
    apply hn
    ext k
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

end OMA.Aux_mo_383747
open OMA.Aux_mo_383747

theorem OMA.solution : type_of% @OMA.S_mo_383747.main := by
  refine ⟨?_,?_,?_,ellReal,?_,ellPol,?_,ellSimple⟩
  · intro V R _ _ _ _ i J E B hi hj hp
    exact ⟨bij hi hp,corr hi hj hp⟩
  · intro V R _ _ _ _ i J E B hi hj hp W hw
    obtain ⟨hu,he,hc,hd,hr⟩ := pull hi hj hp W hw
    refine ⟨hu,fun x _ => hp.2.2.2 x,?_,hd,hc,hr,?_⟩
    · intro v
      constructor
      · intro h w hw'
        obtain ⟨u,rfl⟩ := (bij hi hp).2 w
        exact h u hw'
      · exact fun h u hu' => h (E u) hu'
    · intro U _
      constructor
      · intro h
        rw [← h,Submodule.comap_map_eq_of_injective (bij hi hp).1]
      · rintro rfl
        exact he
  · intro V R H T _ _ _ _ _ _ _ _ i J E B j K g G hi hj hp hj' hg hG
    let W := g.ker
    let U := W.comap E
    have he : U.map E = W := Submodule.map_comap_eq_of_surjective (bij hi hp).2 W
    have hs : rs i U = (G.comp B).ker :=
      kerSpan hi hj' (g.comp E) (G.comp B) fun v => hg (E v) (B (i v)) (hp.1 v)
    have hw : IsDualHodgeSubspace i J W := by
      unfold IsDualHodgeSubspace
      rw [← he,spans hi hp,hs]
      rintro _ ⟨x,hx,rfl⟩
      have hy : dualJ J (B x) = B (-J x) := by
        ext y
        change B x (J y) = B (-J x) y
        rw [← hp.2.2.1 x (J y),hj,map_neg,map_neg,LinearMap.neg_apply]
      refine ⟨-J x,?_,hy.symm⟩
      change G (B (-J x)) = 0
      rw [← hy,hG,show G (B x) = 0 from hx,map_zero]
    obtain ⟨hu,_,hc,_,hr⟩ := pull hi hj hp W hw
    refine ⟨hw,U,⟨hu,he,hc,hr⟩,?_⟩
    intro L h
    change L = W.comap E
    rw [← show L.map E = W from h.2.1,Submodule.comap_map_eq_of_injective (bij hi hp).1]
  · intro x
    ext k
    fin_cases k <;> simp [ellJ]
  · intro h
    have hm := rot h ![1,0] (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    have := congrFun ha 1
    simp at this

