import OMAStatements.S_mo_133651
import Mathlib
open OMA.S_mo_133651
open scoped InnerProductSpace Classical
namespace OMA_Helpers
noncomputable section

variable {I J G : Type} [Group G]
def D (I : Type) : HilbertBasis I ℂ (Space I) := ⟨LinearIsometryEquiv.refl _ _⟩
lemma coord (i : I) (v : Space I) : ⟪delta i,v⟫_ℂ = v i :=
  ((D I).repr_apply_apply v i).symm
def U (e : J ≃ I) : Space I ≃ₗᵢ[ℂ] Space J :=
  (HilbertBasis.mk ((D I).orthonormal.comp e e.injective) (by
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,(D I).dense_span])).repr
lemma uc (e : J ≃ I) (v : Space I) (j : J) : U e v j = v (e j) := by
  unfold U
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.coe_mk]
  exact coord _ _
def shift (e : Equiv.Perm I) : Op I :=
  (U e.symm).toContinuousLinearEquiv.toContinuousLinearMap
lemma sc (e : Equiv.Perm I) (v : Space I) (i : I) : shift e v (e i) = v i := by
  change U e.symm v (e i) = _
  rw [uc,e.symm_apply_apply]
lemma sd (e : Equiv.Perm I) (i : I) : shift e (delta i) = delta (e i) := by
  apply lp.ext
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [sc]
  simp [delta,lp.single_apply,Pi.single_apply]
lemma extOp {a b : Op I} (h : ∀ i, a (delta i) = b (delta i)) : a = b := by
  apply ContinuousLinearMap.ext
  intro v
  have x := a.hasSum ((D I).hasSum_repr v)
  have y := b.hasSum ((D I).hasSum_repr v)
  change ∀ i, a (D I i) = b (D I i) at h
  simp only [map_smul,h] at x y
  exact x.unique y
lemma sa (e : Equiv.Perm I) : star (shift e) = shift e.symm := by
  apply extOp
  intro i
  apply lp.ext
  funext j
  change (shift e).adjoint (delta i) j = U e (delta i) j
  rw [← coord,ContinuousLinearMap.adjoint_inner_right,sd,coord,uc]
def L (g : G) := shift (Equiv.mulLeft g)
def R (g : G) := shift (Equiv.mulRight g)
@[simp] lemma ll (g i : G) : L g (delta i) = delta (g*i) := sd _ _
@[simp] lemma rr (g i : G) : R g (delta i) = delta (i*g) := sd _ _
lemma lc (g i : G) (v : Space G) : L g v (g*i) = v i := sc (Equiv.mulLeft g) v i
lemma rc (g i : G) (v : Space G) : R g v (i*g) = v i := sc (Equiv.mulRight g) v i
lemma ce {a b : Op I} (h : Commute a b) (v : Space I) : a (b v) = b (a v) :=
  DFunLike.congr_fun h.eq v
lemma gen (S : Subgroup G) : generators S = L '' (S : Set G) := by
  ext a
  constructor
  · rintro ⟨g,hg,h⟩
    refine ⟨g,hg,ContinuousLinearMap.ext fun v => lp.ext ?_⟩
    funext x
    exact (uc (Equiv.mulLeft g).symm v x).trans (h v x).symm
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,hg,fun v x => uc (Equiv.mulLeft g).symm v x⟩
def alg (s : Set (Op I)) : VonNeumannAlgebra (Space I) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ s
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro a ha
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      intro b hb
      exact ⟨ha b (fun c hc => ((StarSubalgebra.mem_centralizer_iff ℂ).mp hc b hb).1.symm),
        ha (star b) (fun c hc => ((StarSubalgebra.mem_centralizer_iff ℂ).mp hc b hb).2.symm)⟩
    · exact fun a ha b hb => (hb a ha).symm
lemma alg_eq (s : Set (Op I)) (hs : ∀ a ∈ s, star a ∈ s) :
    (alg s : Set (Op I)) = Set.centralizer s := by
  ext a
  change a ∈ StarSubalgebra.centralizer ℂ s ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h b hb => (h b hb).1,fun h b hb => ⟨h b hb,h _ (hs b hb)⟩⟩
lemma sl (g : G) : star (L g) = L g⁻¹ := by
  unfold L
  rw [sa]
  congr 1
  ext
  rfl
lemma sr (g : G) : star (R g) = R g⁻¹ := by
  unfold R
  rw [sa]
  congr 1
  ext
  rfl
def A (S : Subgroup G) := alg (alg (generators S) : Set (Op G))
lemma reg (S : Subgroup G) : (A S : Set (Op G)) = regular S := by
  unfold A regular
  rw [alg_eq _ (fun _ h => star_mem h),alg_eq,gen]
  rw [gen]
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g⁻¹,S.inv_mem hg,(sl g).symm⟩

abbrev M (G : Type) [Group G] := A (⊤ : Subgroup G)
lemma la {S : Subgroup G} {g : G} (hg : g ∈ S) : L g ∈ A S := by
  rw [← SetLike.mem_coe,reg,regular,gen]
  exact fun b hb => (hb _ ⟨g,hg,rfl⟩).symm
lemma am (S : Subgroup G) : A S ≤ M G := by
  intro a ha
  rw [← SetLike.mem_coe,reg,regular,gen] at ha
  rw [← SetLike.mem_coe,M,reg,regular,gen]
  exact fun b hb => ha b (fun _ ⟨g,_,e⟩ => hb _ ⟨g,Subgroup.mem_top g,e⟩)
lemma comm {a : Op G} (ha : a ∈ M G) (g : G) : Commute a (R g) := by
  rw [← SetLike.mem_coe,M,reg,regular,gen] at ha
  apply Commute.symm
  apply ha
  rintro _ ⟨i,_,rfl⟩
  apply extOp
  intro j
  simp [mul_assoc]
lemma col {a : Op G} (ha : a ∈ M G) (g : G) : a (delta g) = R g (a (delta 1)) := by
  rw [← ce (comm ha g),rr,one_mul]
lemma conv {a : Op G} (ha : a ∈ M G) (i j : G) :
    a (delta j) i = a (delta 1) (i*j⁻¹) := by
  rw [col ha j,← rc j (i*j⁻¹),inv_mul_cancel_right]
lemma sep {a b : Op G} (ha : a ∈ M G) (hb : b ∈ M G)
    (h : a (delta 1) = b (delta 1)) : a = b := by
  apply extOp
  intro i
  rw [col ha,col hb,h]
lemma cyclic {a b : Op G} (ha : a ∈ M G) (hb : b ∈ M G) : tr (a*b) = tr (b*a) := by
  have x := (D G).hasSum_inner_mul_inner (a.adjoint (delta 1)) (b (delta 1))
  have y := (Equiv.inv G).hasSum_iff.mpr
    ((D G).hasSum_inner_mul_inner (b.adjoint (delta 1)) (a (delta 1)))
  have d : ⇑(D G) = delta := rfl
  simp only [d,ContinuousLinearMap.adjoint_inner_left,Function.comp_def,Equiv.inv_apply,coord] at x y
  refine HasSum.unique x ?_
  convert y using 1 <;> try rfl
  funext i
  rw [conv ha 1 i,conv hb 1 i⁻¹,one_mul,one_mul,inv_inv,mul_comm]
lemma pos (a : Op G) : tr (star a*a) = ⟪a (delta 1),a (delta 1)⟫_ℂ := by
  change a.adjoint (a (delta 1)) 1 = _
  rw [← coord,ContinuousLinearMap.adjoint_inner_right]
lemma iso {a : Op G} (ha : a ∈ M G) : ‖star a (delta 1)‖ = ‖a (delta 1)‖ := by
  have e := (pos (star a)).symm
  rw [star_star,cyclic ha (star_mem ha),pos,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at e
  have h : ‖star a (delta 1)‖^2 = ‖a (delta 1)‖^2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable (P : VonNeumannAlgebra (Space G))
def E : Submodule ℂ (Space G) where
  carrier := {v | ∃ b ∈ P, v = b (delta 1)}
  zero_mem' := ⟨0,zero_mem _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,add_mem ha hb,rfl⟩
  smul_mem' := by
    rintro z _ ⟨a,ha,rfl⟩
    exact ⟨z • a,P.toStarSubalgebra.smul_mem ha z,rfl⟩
abbrev V := (E P).topologicalClosure
lemma vm {a : Op G} (ha : a ∈ P) : a (delta 1) ∈ V P :=
  (E P).le_topologicalClosure (show a (delta 1) ∈ E P from ⟨a,ha,rfl⟩)
lemma recover (hp : P ≤ M G) (a : Op G) (ha : a ∈ M G)
    (hv : a (delta 1) ∈ V P) : a ∈ P := by
  rw [← SetLike.mem_coe,← P.centralizer_centralizer]
  intro b hb
  apply extOp
  intro j
  apply lp.ext
  funext i
  change b (a (delta j)) i = a (b (delta j)) i
  have aux (c : Op G) (v : Space G) :
      c v i = ⟪(star c) (delta i),v⟫_ℂ := by
    rw [← coord,← ContinuousLinearMap.adjoint_inner_left c]
    rfl
  let W := {p : Space G × Space G | ⟪delta i,b (R j p.1)⟫_ℂ = ⟪R i p.2,b (delta j)⟫_ℂ}
  have hw : IsClosed W := isClosed_eq (by fun_prop) (by fun_prop)
  have he (c : Op G) (hc : c ∈ P) : (c (delta 1),star c (delta 1)) ∈ W := by
    change ⟪delta i,b (R j (c (delta 1)))⟫_ℂ = ⟪R i (star c (delta 1)),b (delta j)⟫_ℂ
    rw [coord,← col (hp hc),← col (hp (star_mem hc)),← aux c]
    rw [ce (show Commute b c from (hb c hc).symm)]
  have ht : (a (delta 1),star a (delta 1)) ∈ W := by
    apply hw.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    change a (delta 1) ∈ closure (E P : Set (Space G)) at hv
    obtain ⟨_,⟨c,hc,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hv ε hε
    refine ⟨_,he c hc,?_⟩
    have h := iso (sub_mem ha (hp hc))
    simp only [star_sub,sub_apply] at h
    rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm,h]
    rw [dist_eq_norm] at hd
    exact ⟨hd,hd⟩
  rw [col ha j,aux a,col (star_mem ha) i,← coord]
  exact ht
lemma inside (hp : P ≤ M G) (a : Op G) (ha : a ∈ M G)
    (h : ∀ i, a (delta 1) i ≠ 0 → L i ∈ P) : a ∈ P := by
  apply recover P hp a ha
  apply (E P).isClosed_topologicalClosure.mem_of_tendsto ((D G).hasSum_repr (a (delta 1)))
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro i _
  change a (delta 1) i • delta i ∈ V P
  by_cases e : a (delta 1) i = 0
  · rw [e,zero_smul]
    exact zero_mem _
  apply Submodule.smul_mem
  simpa only [ll,mul_one] using vm P (h i e)

omit [Group G] in
lemma proj (W : Submodule ℂ (Space G)) [W.HasOrthogonalProjection] (a : Op G)
    (h : ∀ v ∈ W, a v ∈ W) (k : ∀ v ∈ W, star a v ∈ W) :
    Commute a W.starProjection := by
  apply ContinuousLinearMap.ext
  intro v
  change a (W.starProjection v) = W.starProjection (a v)
  have pm (x : Space G) : W.starProjection x ∈ W := (W.orthogonalProjectionOnto x).property
  have pi' (x w : Space G) (hw : w ∈ W) : ⟪w,W.starProjection x⟫_ℂ = ⟪w,x⟫_ℂ := by
    have e : ⟪w,x - W.starProjection x⟫_ℂ = 0 := Submodule.sub_starProjection_mem_orthogonal x w hw
    rw [inner_sub_right] at e
    exact (sub_eq_zero.mp e).symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have m := W.sub_mem (h _ (pm v)) (pm (a v))
  rw [inner_sub_right,pi' _ _ m,← ContinuousLinearMap.adjoint_inner_left a,
    pi' _ (a.adjoint _) (k _ m),ContinuousLinearMap.adjoint_inner_left,sub_self]
lemma proper {S : Subgroup G} {i : G} (hi : i ∉ S) : A S < M G := by
  refine lt_of_le_not_ge (am S) fun h => ?_
  let T := Submodule.span ℂ (delta '' (S : Set G))
  let W := T.topologicalClosure
  have st (g : G) (hg : g ∈ S) : ∀ v ∈ W, L g v ∈ W := by
    have le : T ≤ W.comap (L g).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change L g (delta j) ∈ W
      rw [ll]
      exact T.le_topologicalClosure (Submodule.subset_span ⟨_,S.mul_mem hg hj,rfl⟩)
    exact fun _ hv => closure_minimal (t := L g ⁻¹' (W : Set (Space G))) le
      (T.isClosed_topologicalClosure.preimage (L g).continuous) hv
  have hc : W.starProjection ∈ Set.centralizer (generators S) := by
    rw [gen]
    rintro _ ⟨g,hg,rfl⟩
    exact (proj W _ (st g hg) (by rw [sl]; exact st _ (S.inv_mem hg))).eq
  have hl := h (la (Subgroup.mem_top i))
  rw [← SetLike.mem_coe,reg,regular] at hl
  have e := ce (show Commute W.starProjection (L i) from hl _ hc) (delta 1)
  have hm : delta (1:G) ∈ W := T.le_topologicalClosure (Submodule.subset_span ⟨1,S.one_mem,rfl⟩)
  rw [Submodule.starProjection_eq_self_iff.mpr hm,ll,mul_one] at e
  have hh : T ≤ LinearMap.ker (innerSL ℂ (delta i)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change ⟪delta i,delta j⟫_ℂ = 0
    rw [coord]
    simp [delta,lp.single_apply,show i ≠ j from fun e => hi (e ▸ hj)]
  have z : ⟪delta i,delta i⟫_ℂ = 0 :=
    closure_minimal (t := {x | ⟪delta i,x⟫_ℂ = 0}) hh (isClosed_eq (by fun_prop) continuous_const)
      (Submodule.starProjection_eq_self_iff.mp e)
  exact (D G).orthonormal.ne_zero i (inner_self_eq_zero.mp z)
omit [Group G] in
lemma orbit (v : Space G) (i : G) (f : ℕ → G) (hf : Function.Injective f)
    (h : ∀ n, v (f n) = v i) : v i = 0 := by
  have hs := (((D G).hasSum_inner_mul_inner v v).summable.comp_injective hf).tendsto_cofinite_zero
  have hc (j : G) : ⟪v,delta j⟫_ℂ = starRingEnd ℂ (v j) := by
    rw [← inner_conj_symm,coord]
  simp only [Function.comp_def,hc,show ⇑(D G) = delta from rfl,coord,h] at hs
  have hz : starRingEnd ℂ (v i) * v i = 0 := tendsto_nhds_unique tendsto_const_nhds hs
  simpa using hz

structure F where
  x : ℚ
  s : ℚˣ
  y : ℚ
  t : ℚˣ
  u : ℚ
lemma F.ext {a b : F} (h : a.x = b.x) (i : a.s = b.s) (j : a.y = b.y) (k : a.t = b.t)
    (l : a.u = b.u) : a = b := by cases a; cases b; simp_all
instance : Countable F :=
  Function.Injective.countable (f := fun a : F => (a.x,a.s.val,a.y,a.t.val,a.u)) (by
    intro a b e
    simp only [Prod.mk.injEq] at e
    exact F.ext e.1 (Units.ext e.2.1) e.2.2.1 (Units.ext e.2.2.2.1) e.2.2.2.2)
instance : One F := ⟨⟨0,1,0,1,0⟩⟩
instance : Mul F where
  mul a b := ⟨a.x+a.s.val*b.x,a.s*b.s,a.y+a.t.val*b.y+a.u*b.x,a.t*b.t,a.t.val*b.u+a.u*b.s.val⟩
instance : Inv F where
  inv a := ⟨-(a.s⁻¹).val*a.x,a.s⁻¹,(a.t⁻¹).val*(a.u*(a.s⁻¹).val*a.x-a.y),
    a.t⁻¹,-(a.t⁻¹).val*a.u*(a.s⁻¹).val⟩
@[simp] lemma mx (a b : F) : (a*b).x = a.x+a.s.val*b.x := rfl
@[simp] lemma ms (a b : F) : (a*b).s = a.s*b.s := rfl
@[simp] lemma my (a b : F) : (a*b).y = a.y+a.t.val*b.y+a.u*b.x := rfl
@[simp] lemma mt (a b : F) : (a*b).t = a.t*b.t := rfl
@[simp] lemma mu (a b : F) : (a*b).u = a.t.val*b.u+a.u*b.s.val := rfl
@[simp] lemma ivx (a : F) : (a⁻¹).x = -(a.s⁻¹).val*a.x := rfl
@[simp] lemma ivs (a : F) : (a⁻¹).s = a.s⁻¹ := rfl
@[simp] lemma ivy (a : F) : (a⁻¹).y = (a.t⁻¹).val*(a.u*(a.s⁻¹).val*a.x-a.y) := rfl
@[simp] lemma ivt (a : F) : (a⁻¹).t = a.t⁻¹ := rfl
@[simp] lemma ivu (a : F) : (a⁻¹).u = -(a.t⁻¹).val*a.u*(a.s⁻¹).val := rfl
lemma ofOne : (1:F) = ⟨0,1,0,1,0⟩ := rfl
instance : Group F where
  mul_assoc a b c := by apply F.ext <;> simp [mul_assoc] <;> ring
  one_mul a := by apply F.ext <;> simp [ofOne]
  mul_one a := by apply F.ext <;> simp [ofOne]
  inv_mul_cancel a := by
    apply F.ext <;> simp [ofOne]
    ring
def S : Subgroup F where
  carrier := {g | g.x = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a.x = 0 at ha
    change b.x = 0 at hb
    change a.x+a.s.val*b.x = 0
    simp [ha,hb]
  inv_mem' := by
    intro a ha
    change a.x = 0 at ha
    change -(a.s⁻¹).val*a.x = 0
    simp [ha]
def ker (g : F) := g.x = 0 ∧ g.s = 1
lemma conjInf (a : F) (ha : a ≠ 1) :
    ∃ f : ℕ → F, (∀ n, ker (f n)) ∧ Function.Injective (fun n => f n * a * (f n)⁻¹) := by
  by_cases ht : a.t = 1
  · by_cases hx : a.x = 0 ∧ a.s = 1
    · have h : a.y ≠ 0 ∨ a.u ≠ 0 := by
        by_contra! h
        exact ha (F.ext hx.1 hx.2 h.1 ht h.2)
      let z (n : ℕ) := Units.mk0 ((n : ℚ)+1) (by positivity)
      refine ⟨fun n => ⟨0,1,0,z n,0⟩,fun n => ⟨rfl,rfl⟩,?_⟩
      intro m n e
      rcases h with h|h
      · have q := congrArg F.y e
        simp [z] at q
        exact q.resolve_right h
      · have q := congrArg F.u e
        simp [z] at q
        exact q.resolve_right h
    refine ⟨fun n => ⟨0,1,0,1,n⟩,fun n => ⟨rfl,rfl⟩,?_⟩
    intro m n e
    have q := congrArg F.y e
    have p := congrArg F.u e
    simp at q p
    by_contra ne
    have d : (m:ℚ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    apply hx
    constructor
    · exact q.resolve_left ne
    · apply Units.ext
      rw [ht] at p
      simp only [Units.val_one] at p ⊢
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((m:ℚ)-n)*(a.s.val-1) = 0 by linarith)).resolve_left d)
  refine ⟨fun n => ⟨0,1,n,1,0⟩,fun n => ⟨rfl,rfl⟩,?_⟩
  intro m n e
  have q := congrArg F.y e
  simp at q
  have d : 1-a.t.val ≠ 0 := sub_ne_zero.mpr (fun h => ht (Units.ext h.symm))
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp (show ((m:ℚ)-n)*(1-a.t.val) = 0 by linarith)).resolve_right d)

lemma stable (hp : P ≤ M G) {g : G} (hg : L g ∈ P) :
    Commute (L g) (V P).starProjection ∧ Commute (R g) (V P).starProjection := by
  have st (i : G) (hi : L i ∈ P) (a : Op G) (h : a = L i ∨ a = R i) :
      ∀ v ∈ V P, a v ∈ V P := by
    have le : (E P : Set (Space G)) ⊆ a ⁻¹' (V P : Set (Space G)) := by
      rintro _ ⟨b,hb,rfl⟩
      change a (b (delta 1)) ∈ V P
      rcases h with rfl|rfl
      · exact vm P (mul_mem hi hb)
      · rw [← col (hp hb)]
        simpa only [mul_apply_eq_comp,ll,mul_one] using vm P (mul_mem hb hi)
    exact fun _ hv => closure_minimal le ((E P).isClosed_topologicalClosure.preimage a.continuous) hv
  have hj : L g⁻¹ ∈ P := sl g ▸ star_mem hg
  exact ⟨proj _ _ (st g hg _ (.inl rfl)) (st _ hj _ (.inl (sl g))),
    proj _ _ (st g hg _ (.inr rfl)) (st _ hj _ (.inr (sr g)))⟩
lemma extract (B : VonNeumannAlgebra (Space F)) (hn : A S ≤ B) (hp : B ≤ M F)
    (a : Op F) (ha : a ∈ B) (i : F) (hi : a (delta 1) i ≠ 0) : L i ∈ B := by
  let Q := (V B).starProjection
  let v := Q (delta i)
  have he : v = v i • delta i := by
    apply lp.ext
    funext j
    change v j = v i * delta i j
    by_cases h : j = i
    · simp [h,delta,lp.single_apply]
    simp only [delta,lp.single_apply,Pi.single_apply,if_neg h,mul_zero]
    obtain ⟨f,hf,ho⟩ := conjInf (j*i⁻¹) (fun e => h (mul_inv_eq_one.mp e))
    apply orbit v j (fun n => f n*(j*i⁻¹)*(f n)⁻¹*i) (fun _ _ e => ho (mul_right_cancel e))
    intro n
    let g := f n
    let b := i⁻¹*g⁻¹*i
    have hg : g ∈ S := (hf n).1
    have hb : b ∈ S := by
      change (i⁻¹*(f n)⁻¹*i).x = 0
      simp [(hf n).1,(hf n).2]
    have fix : L g (R b v) = v := by
      unfold v Q
      rw [ce (stable B hp (hn (la hb))).2,ce (stable B hp (hn (la hg))).1,rr,ll,
        show g*(i*b) = i by unfold b; group]
    rw [show f n*(j*i⁻¹)*(f n)⁻¹*i = g*(j*b) by unfold b g; group]
    exact (congrArg (fun x : Space F => x (g*(j*b))) fix.symm).trans ((lc g (j*b) _).trans (rc b j v))
  have hz : v i ≠ 0 := by
    intro z
    have hv : v = 0 := he.trans (by rw [z,zero_smul])
    have e : ⟪a (delta 1),delta i - v⟫_ℂ = 0 :=
      Submodule.sub_starProjection_mem_orthogonal _ _ (vm B ha)
    rw [hv,sub_zero,← inner_conj_symm,coord] at e
    exact hi (by simpa using e)
  apply recover B hp _ (la (Subgroup.mem_top i))
  rw [ll,mul_one]
  have hv : v ∈ V B := ((V B).orthogonalProjectionOnto (delta i)).property
  rw [he] at hv
  simpa [hz] using (V B).smul_mem (v i)⁻¹ hv
lemma maximal (B : VonNeumannAlgebra (Space F)) (hn : A S ≤ B) (hp : B ≤ M F) :
    B = A S ∨ B = M F := by
  by_cases he : ∀ i, L i ∈ B → i ∈ S
  · left
    refine le_antisymm ?_ hn
    intro a ha
    exact inside _ (am S) _ (hp ha) fun i hi => la (he i (extract B hn hp _ ha i hi))
  push Not at he
  obtain ⟨i,hi,his⟩ := he
  right
  refine le_antisymm hp ?_
  intro a ha
  apply inside _ hp _ ha
  intro j _
  by_cases hj : j ∈ S
  · exact hn (la hj)
  change j.x ≠ 0 at hj
  change i.x ≠ 0 at his
  let g : F := ⟨0,Units.mk0 (j.x/i.x) (div_ne_zero hj his),0,1,0⟩
  have hh : (g*i)⁻¹*j ∈ S := by
    change ((g*i)⁻¹*j).x = 0
    rw [mx,ivx,ivs,show (g*i).x = j.x by simp [g,his]]
    ring
  have h : L j = L g * L i * L ((g*i)⁻¹*j) := by
    apply extOp
    intro k
    simp only [mul_apply_eq_comp,ll]
    congr 1
    group
  rw [h]
  exact mul_mem (mul_mem (hn (la (show g ∈ S from rfl))) hi) (hn (la hh))
lemma irr (a : Op F) (ha : a ∈ M F) (hc : ∀ b ∈ A S, a*b = b*a) :
    ∃ z : ℂ, a = z • (1 : Op F) := by
  refine ⟨tr a,sep ha ((M F).toStarSubalgebra.smul_mem (one_mem _) _) ?_⟩
  apply lp.ext
  funext i
  change a (delta 1) i = tr a * delta (1:F) i
  by_cases hi : i = 1
  · simp [hi,tr,delta,lp.single_apply]
  simp only [delta,lp.single_apply,Pi.single_apply,if_neg hi,mul_zero]
  obtain ⟨f,hf,ho⟩ := conjInf i hi
  apply orbit _ i _ ho
  intro n
  have eq := ce (show Commute a (L (f n)) from hc _ (la (show f n ∈ S from (hf n).1))) (delta 1)
  rw [ll,mul_one] at eq
  exact (conv ha (f n*i) (f n)).symm.trans (by rw [eq,lc]; rfl)

def act : F →* Equiv.Perm ℚ where
  toFun g :=
    { toFun := fun q => g.x+g.s.val*q
      invFun := fun q => (g.s⁻¹).val*(q-g.x)
      left_inv := by intro q; simp
      right_inv := by intro q; simp }
  map_one' := by ext q; change 0+(1:ℚ)*q = q; ring
  map_mul' := by
    intro g h
    ext q
    change (g*h).x+(g*h).s.val*q = g.x+g.s.val*(h.x+h.s.val*q)
    simp
    ring
abbrev Tup (n : ℕ) := Fin (n+1) → ℚ
variable {n : ℕ}
def idx (x : Tup n) : Fin (n+1) := Classical.epsilon fun i => x i ≠ x 0
def diff (x : Tup n) := x (idx x) - x 0
lemma flat (x : Tup n) (h : diff x = 0) (i : Fin (n+1)) : x i = x 0 := by
  by_contra e
  exact (show x (idx x) ≠ x 0 from Classical.epsilon_spec (p := fun j => x j ≠ x 0) ⟨i,e⟩)
    (sub_eq_zero.mp h)
def aff (a b : ℚ) (x : Tup n) : Tup n := fun i => a+b*x i
lemma da (a b : ℚ) (hb : b ≠ 0) (x : Tup n) : diff (aff a b x) = b*diff x := by
  have e : idx (aff a b x) = idx x := by
    unfold idx
    congr 1
    funext j
    simp [aff,hb]
  unfold diff
  rw [e]
  unfold aff
  ring
def normed (x : Tup n) := aff (-(x 0)/diff x) (diff x)⁻¹ x
abbrev Shape (n : ℕ) := {x : Tup n // x 0 = 0 ∧ diff x = 1}
def shape (x : Tup n) (h : diff x ≠ 0) : Shape n :=
  ⟨normed x,by simp [normed,aff,div_eq_mul_inv,mul_comm],by
    unfold normed
    rw [da _ _ (inv_ne_zero h),inv_mul_cancel₀ h]⟩
lemma many (n : ℕ) : Infinite (Shape (n+2)) := by
  let x (q : ℚ) : Tup (n+2) := fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else q
  have z (q : ℚ) : x q 0 = 0 := rfl
  have o (q : ℚ) : x q ⟨1,by omega⟩ = 1 := rfl
  have t (q : ℚ) : x q ⟨2,by omega⟩ = q := rfl
  have h (q : ℚ) : diff (x q) ≠ 0 := fun e => one_ne_zero ((o q).symm.trans ((flat _ e _).trans (z q)))
  apply Infinite.of_injective (fun q => shape (x q) (h q))
  intro p q e
  have c (i : Fin (n+2+1)) := congrFun (congrArg Subtype.val e) i
  have u := c ⟨1,by omega⟩
  have v := c ⟨2,by omega⟩
  simp only [shape,normed,aff,z,o,t,neg_zero,zero_div,zero_add,mul_one] at u v
  rw [u] at v
  exact mul_left_cancel₀ (inv_ne_zero (h q)) v
abbrev Code (n : ℕ) := ℚ × Option (ℚˣ × Shape n)
def enc (x : Tup n) : Code n :=
  (x 0,if h : diff x = 0 then none else some (Units.mk0 _ h,shape x h))
def dec (p : Code n) : Tup n :=
  match p.2 with
  | none => fun _ => p.1
  | some (b,y) => aff p.1 b.val y.val
def pack (n : ℕ) : Tup n ≃ Code n where
  toFun := enc
  invFun := dec
  left_inv := by
    intro x
    by_cases h : diff x = 0
    · funext i
      simpa [dec,enc,h] using (flat x h i).symm
    funext i
    simp [dec,enc,h,shape,normed,aff]
    field_simp
    ring
  right_inv := by
    rintro ⟨a,_|⟨b,y⟩⟩
    · simp [dec,enc,diff]
    change enc (aff a b.val y.val) = _
    have d : diff (aff a b.val y.val) = b.val := by rw [da _ _ b.ne_zero,y.property.2,mul_one]
    have z : aff a b.val y.val 0 = a := by simp [aff,y.property.1]
    unfold enc
    rw [dif_neg (show diff (aff a b.val y.val) ≠ 0 by rw [d]; exact b.ne_zero),z]
    congr 3
    · exact Units.ext d
    · apply Subtype.ext
      funext i
      change normed (aff a b.val y.val) i = y.val i
      unfold normed
      rw [z,d]
      simp only [aff]
      field_simp
      ring

def push (g : F) (p : Code n) : Code n :=
  (act g p.1,p.2.map fun t => (g.s*t.1,t.2))
lemma dp (g : F) (p : Code n) : (pack n).symm (push g p) = fun j => act g ((pack n).symm p j) := by
  change dec (push g p) = fun j => g.x+g.s.val*dec p j
  rcases p with ⟨a,_|⟨b,y⟩⟩
  · rfl
  funext j
  change g.x+g.s.val*a+(g.s*b).val*y.val j = g.x+g.s.val*(a+b.val*y.val j)
  rw [Units.val_mul]
  ring
lemma stab : stabilizes act := by
  let : Infinite (Shape 2) := many 0
  let : Infinite (Shape 3) := many 1
  let e : Shape 2 ≃ Shape 3 := nonempty_equiv_of_countable.some
  let c : Code 2 ≃ Code 3 := Equiv.prodCongr (Equiv.refl _) (Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _) e))
  have cp (g : F) (p : Code 2) : c (push g p) = push g (c p) := by
    rcases p with ⟨a,_|⟨b,y⟩⟩ <;> rfl
  let t := (pack 2).trans (c.trans (pack 3).symm)
  have ht (g : F) (x : Tup 2) : t (fun j => act g (x j)) = fun j => act g (t x j) := by
    obtain ⟨p,rfl⟩ := (pack 2).symm.surjective x
    rw [← dp]
    simp only [t,Equiv.trans_apply,Equiv.apply_symm_apply,cp]
    exact dp _ _
  let m : Labels F 3 ≃ Labels F 4 := Equiv.prodCongr (Equiv.refl _) t
  refine ⟨U m,?_⟩
  intro a b v w h y
  rw [uc,uc,show m (move act a b y) = move act a b (m y) from Prod.ext rfl (ht a y.2),h]
def X (q : ℚ) : F := ⟨q,1,0,1,0⟩
end
end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_133651.main := by
  refine ⟨F,inferInstance,inferInstance,act,S,A S,M F,?_,?_,?_,?_,reg S,reg ⊤,
    proper (show X 1 ∉ S from one_ne_zero),fun _ h _ k => cyclic h k,?_,irr,maximal,stab⟩
  · apply Infinite.of_injective (fun q : ℚ => (⟨⟨0,1,q,1,0⟩,rfl⟩ : S))
    exact fun _ _ e => congrArg (fun a : S => a.val.y) e
  · apply Infinite.of_injective (fun q : ℚ => (X q : F ⧸ S))
    intro p q e
    have h := QuotientGroup.eq.mp e
    change ((X p)⁻¹*X q).x = 0 at h
    simp [X] at h
    linarith
  · intro b
    change b.x = 0 ↔ b.x+b.s.val*0 = 0
    simp
  · intro q
    exact ⟨X q,by change q+(1:ℚ)*0 = q; ring⟩
  · intro a ha e
    rw [pos,inner_self_eq_zero] at e
    exact sep ha (zero_mem _) e
