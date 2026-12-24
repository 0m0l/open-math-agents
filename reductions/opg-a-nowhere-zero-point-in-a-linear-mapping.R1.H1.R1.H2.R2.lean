import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1
import Mathlib

/-!
# Eliminating directions by repeated coincidences
Credit: @connoranderson
-/

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R2
open Finset Module Matrix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bad5b394f55f7fc79752b8a7331615194c0854b9/proofs/opg-a-nowhere-zero-point-in-a-linear-mapping.R1.H1.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Credit: @menelikbaye-digitalmethod for the next three lemmas
-- and for the earlier two-coincidence construction.
namespace JaegerForms
open Module Matrix
variable {F I J V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Any independent family of linear forms is part of a coordinate system. -/
theorem complete_forms (f : I → Module.Dual F V) (hf : LinearIndependent F f) :
    ∃ E : V ≃ₗ[F] (Fin (finrank F V) → F),
      ∀ i, ∃ k, ∀ x, E x k = f i x := by
  classical
  let h := hf.linearIndepOn_id
  let s := h.extend (Set.subset_univ (Set.range f))
  let b : Basis s F (Module.Dual F V) := Basis.extend h
  let := Fintype.ofFinite s
  have hc : Fintype.card s = finrank F V := by
    rw [← finrank_eq_card_basis b,Subspace.dual_finrank_eq]
  let e := Fintype.equivFinOfCardEq hc
  let b' := b.reindex e
  let E := (Module.evalEquiv F V).trans (b'.constr (M' := F) F).symm
  refine ⟨E,fun i => ?_⟩
  let j : s := ⟨f i,h.subset_extend _ (Set.mem_range_self i)⟩
  refine ⟨e j,fun x => ?_⟩
  change (b'.constr F).symm (Module.evalEquiv F V x) (e j) = _
  rw [Basis.constr_symm_apply]
  change (b.reindex e (e j)) x = _
  rw [Basis.reindex_apply,Equiv.symm_apply_apply]
  exact congrArg (fun l : Module.Dual F V => l x) (Basis.extend_apply_self h j)

/-- The square-matrix nowhere-zero theorem in dimension dim V implies the
corresponding result for two independent families of forms on V. -/
theorem avoid_two_families (f : I → Module.Dual F V) (g : J → Module.Dual F V)
    (hf : LinearIndependent F f) (hg : LinearIndependent F g)
    (hn : ∀ A : Matrix (Fin (finrank F V)) (Fin (finrank F V)) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) :
    ∃ u : V, (∀ i, f i u ≠ 0) ∧ ∀ j, g j u ≠ 0 := by
  classical
  obtain ⟨E,he⟩ := complete_forms f hf
  obtain ⟨G,hg'⟩ := complete_forms g hg
  let L := E.symm.trans G
  let A := L.toLinearMap.toMatrix'
  have act (v) : A.mulVec v = L v := L.toLinearMap.toMatrix'_mulVec v
  have inj : Function.Injective A.mulVec := fun x y eqn =>
    L.injective (by simpa only [act] using eqn)
  obtain ⟨x,y,hx,hy,hxy⟩ := hn A (A.isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj))
  refine ⟨E.symm x,fun i => ?_,fun j => ?_⟩
  · obtain ⟨k,hk⟩ := he i
    rw [← hk,E.apply_symm_apply]
    exact hx k
  · obtain ⟨k,hk⟩ := hg' j
    rw [← hk]
    change L x k ≠ 0
    rw [← act,hxy]
    exact hy k

omit [FiniteDimensional F V] in
/-- Coordinate forms of a surjective linear map are independent. -/
theorem independent_coordinates [Fintype I] (Z : V →ₗ[F] (I → F))
    (hZ : Function.Surjective Z) :
    LinearIndependent F (fun i => (LinearMap.proj i).comp Z) := by
  classical
  let b := Pi.basisFun F I
  have h := b.dualBasis.linearIndependent.map' Z.dualMap
    (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective hZ))
  have eqn : (fun i : I => (LinearMap.proj i).comp Z) = (Z.dualMap ∘ b.dualBasis) := by
    funext i
    ext x
    change Z x i = b.dualBasis i (Z x)
    rw [Basis.dualBasis_apply]
    exact (Pi.basisFun_repr F I (Z x) i).symm
  rw [eqn]
  exact h

end JaegerForms

section Restriction
open JaegerForms
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
lemma restrict_surjective (X : V →ₗ[F] W) (sx : Function.Surjective X)
    (L : Module.Dual F V) {u : V} (hx : X u = 0) (hu : L u ≠ 0) :
    Function.Surjective (X.comp (LinearMap.ker L).subtype) := by
  intro y
  obtain ⟨v, hv⟩ := sx y
  let w := v - (L v / L u) • u
  have hw : L w = 0 := by simp [w,div_mul_cancel₀ _ hu]
  exact ⟨⟨w,hw⟩,by change X w = y; simp [w,hx,hv]⟩

lemma hyperplane_rank (L : Module.Dual F V) {u : V} (hu : L u ≠ 0) :
    finrank F (LinearMap.ker L) + 1 = finrank F V := by
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    exact hu (show u ∈ LinearMap.ker L by rw [h]; exact Submodule.mem_top)
  have hl := Submodule.finrank_lt hne
  have hr := L.finrank_range_add_finrank_ker
  have hb := (LinearMap.range L).finrank_le
  rw [Module.finrank_self] at hb
  omega

omit [FiniteDimensional F V] in
lemma kernel_element {I : Type*} [Fintype I] (X : V →ₗ[F] (I → F))
    (h : Fintype.card I < finrank F V) : ∃ u : V, X u = 0 ∧ u ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker X)
  intro he
  have hh := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
  rw [Module.finrank_pi] at hh
  omega

omit [FiniteDimensional F V] in
lemma common_difference (S : Finset (Module.Dual F V)) (hz : 0 ∈ S)
    (u w : V) (hu : ∃ f ∈ S, f u ≠ 0) (hw : ∃ g ∈ S, g w ≠ 0) :
    ∃ f ∈ S, ∃ g ∈ S, (f - g) u ≠ 0 ∧ (f - g) w ≠ 0 := by
  obtain ⟨f,hf,hfu⟩ := hu
  obtain ⟨g,hg,hgw⟩ := hw
  by_cases hfw : f w = 0
  · by_cases hgu : g u = 0
    · exact ⟨f,hf,g,hg,by simp [hgu,hfu],by simp [hfw,hgw]⟩
    · exact ⟨g,hg,0,hz,by simpa using hgu,by simpa using hgw⟩
  · exact ⟨f,hf,0,hz,by simpa using hfu,by simpa using hfw⟩

end Restriction

section Compression

open JaegerForms
variable {F I J : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]

/-- Each cut costs one dimension but merges at least two forms.
Both prescribed coordinate projections remain onto. -/
theorem compress {n : ℕ}
    (smaller : ∀ m < n, ∀ A : Matrix (Fin m) (Fin m) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y)
    (k : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (X : V →ₗ[F] (I → F)) (Y : V →ₗ[F] (J → F))
      (S : Finset (Module.Dual F V)), 0 ∈ S → S.card ≤ k →
      Function.Surjective X → Function.Surjective Y →
      (∀ u, X u = 0 → (∀ f ∈ S, f u = 0) → u = 0) →
      (∀ u, Y u = 0 → (∀ f ∈ S, f u = 0) → u = 0) →
      finrank F V < n →
      S.card + Fintype.card I < finrank F V + Fintype.card F →
      S.card + Fintype.card J < finrank F V + Fintype.card F →
      ∃ u : V, (∀ i, X u i ≠ 0) ∧ (∀ j, Y u j ≠ 0) ∧
        ∃ t : F, ∀ f ∈ S, f u ≠ t := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ _ X Y S hz hk sx sy sepX sepY hn hx hy
    by_cases h : S.card < Fintype.card F
    · obtain ⟨u,hx',hy'⟩ := avoid_two_families _ _ (independent_coordinates X sx)
        (independent_coordinates Y sy) (smaller _ hn)
      have hc : (S.image (fun f => f u)).card < (univ : Finset F).card :=
        card_image_le.trans_lt (by simpa using h)
      obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hc
      exact ⟨u,hx',hy', t,fun f hf he => ht (mem_image.mpr ⟨f,hf,he⟩)⟩
    obtain ⟨u,hux,hu⟩ := kernel_element X (by omega)
    obtain ⟨w,hwy,hw⟩ := kernel_element Y (by omega)
    obtain ⟨f,hf,g,hg,h₁,h₂⟩ := common_difference S hz u w
      (by by_contra! h'; exact hu (sepX u hux h'))
      (by by_contra! h'; exact hw (sepY w hwy h'))

    let L := f-g
    let U := LinearMap.ker L
    let ι := U.subtype
    let R := fun l : Module.Dual F V => l.comp ι
    let T := S.image R
    have hd : finrank F U + 1 = finrank F V := hyperplane_rank L h₁
    have eq : R f = R g := by
      apply LinearMap.ext
      intro x
      exact sub_eq_zero.mp (show (f-g) x.val = 0 from x.property)
    have hc : T.card < S.card := by
      apply lt_of_le_of_ne card_image_le
      intro he
      change (S.image R).card = S.card at he
      have hfg := (Finset.card_image_iff.mp he) hf hg eq
      exact h₁ (by rw [hfg,sub_self];rfl)
    have ht : 0 ∈ T := mem_image.mpr ⟨0,hz,by ext; simp [R]⟩
    have rest (z : U) (h : ∀ l ∈ T, l z = 0) : ∀ l ∈ S, l z.val = 0 :=
      fun l hl => h (R l) (mem_image.mpr ⟨l,hl,rfl⟩)
    obtain ⟨z,hz₁,hz₂,t,ht'⟩ := ih T.card (by omega) (X.comp ι) (Y.comp ι) T ht le_rfl
      (restrict_surjective X sx L hux h₁) (restrict_surjective Y sy L hwy h₂)
      (fun z h₀ h => Subtype.ext (sepX z.val h₀ (rest z h)))
      (fun z h₀ h => Subtype.ext (sepY z.val h₀ (rest z h))) (by omega) (by omega) (by omega)
    exact ⟨z.val,hz₁,hz₂,t,fun l hl => ht' (R l) (mem_image.mpr ⟨l,hl,rfl⟩)⟩

end Compression

section Application

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] in
lemma static_sur (v : Fin n → F) :
    Function.Surjective (show (Fin n → F) →ₗ[F] ({i // v i = 0} → F)
      from LinearMap.pi fun i => LinearMap.proj i.val) := by
  intro y
  exact ⟨fun k => if h : v k = 0 then y ⟨k,h⟩ else 0,funext fun k => dif_pos k.property⟩

omit [Fintype F] in
lemma support_count (v : Fin n → F) :
    Fintype.card {i // v i = 0} + Fintype.card {i // v i ≠ 0} = n := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  simpa using card_filter_add_card_filter_not (s := univ) (fun i => v i = 0)

omit [Fintype F] [DecidableEq F] in
lemma shift_coord {u v t : F} (h : v ≠ 0) (h' : v⁻¹ * u ≠ t) : u - t * v ≠ 0 := by
  intro he
  apply h'
  rw [sub_eq_zero.mp he,mul_comm t v,inv_mul_cancel_left₀ h]

/-- A direction whose two supports each miss the field size by at least two
can always be eliminated, irrespective of their sum. -/
theorem sparse_direction
    (smaller : ∀ m < n, ∀ A : Matrix (Fin m) (Fin m) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y)
    (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det) (v : Fin n → F) (hne : v ≠ 0)
    (hv : Fintype.card {i // v i ≠ 0} + 2 ≤ Fintype.card F)
    (hw : Fintype.card {i // A.mulVec v i ≠ 0} + 2 ≤ Fintype.card F) :
    ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  let w := A.mulVec v
  change Fintype.card {i // w i ≠ 0} + 2 ≤ Fintype.card F at hw
  obtain ⟨i₀,h₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let L : Module.Dual F (Fin n → F) := (v i₀)⁻¹ • LinearMap.proj i₀
  have hl : L v ≠ 0 := by
    change (v i₀)⁻¹ * v i₀ ≠ 0
    exact mul_ne_zero (inv_ne_zero h₀) h₀
  let U := LinearMap.ker L
  let ι := U.subtype
  have hd : finrank F U + 1 = n := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using hyperplane_rank L hl
  let X : (Fin n → F) →ₗ[F] ({i // v i = 0} → F) :=
    LinearMap.pi fun i => LinearMap.proj i.val
  let Y : (Fin n → F) →ₗ[F] ({i // w i = 0} → F) :=
    (show (Fin n → F) →ₗ[F] ({i // w i = 0} → F) from
      LinearMap.pi fun i => LinearMap.proj i.val).comp A.mulVecLin
  have ha' := A.isUnit_iff_isUnit_det.mpr ha
  have sy : Function.Surjective Y := (static_sur w).comp (mulVec_surjective_iff_isUnit.mpr ha')
  have sx' := restrict_surjective X (static_sur v) L (funext fun i => i.property) hl
  have sy' := restrict_surjective Y sy L (funext fun i => i.property) hl
  let f : {i // v i ≠ 0} → Module.Dual F U := fun i =>
    (v i.val)⁻¹ • (LinearMap.proj i.val).comp ι
  let g : {i // w i ≠ 0} → Module.Dual F U := fun i =>
    (w i.val)⁻¹ • (LinearMap.proj i.val).comp (A.mulVecLin.comp ι)
  let S := univ.image f ∪ univ.image g
  have mf (i) : f i ∈ S := mem_union_left _ (mem_image_of_mem f (mem_univ i))
  have mg (j) : g j ∈ S := mem_union_right _ (mem_image_of_mem g (mem_univ j))
  have hz : 0 ∈ S := by
    have e : f ⟨i₀,h₀⟩ = 0 := by
      apply LinearMap.ext
      exact fun z => z.property
    exact e ▸ mf ⟨i₀,h₀⟩
  have hc : S.card ≤ Fintype.card {i // v i ≠ 0} + Fintype.card {i // w i ≠ 0} := by
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans_eq card_univ) (card_image_le.trans_eq card_univ))
  have sepX (z : U) (hx : X z.val = 0) (h : ∀ l ∈ S, l z = 0) : z = 0 := by
    apply Subtype.ext
    funext i
    by_cases hi : v i = 0
    · exact congrFun hx ⟨i,hi⟩
    · have e : (v i)⁻¹ * z.val i = 0 := h _ (mf ⟨i,hi⟩)
      exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero hi)
  have sepY (z : U) (hy : Y z.val = 0) (h : ∀ l ∈ S, l z = 0) : z = 0 := by
    apply Subtype.ext
    apply mulVec_injective_iff_isUnit.mpr ha'
    change A.mulVec z.val = A.mulVec 0
    rw [mulVec_zero]
    funext i
    by_cases hi : w i = 0
    · exact congrFun hy ⟨i,hi⟩
    · have e : (w i)⁻¹ * A.mulVec z.val i = 0 := h _ (mg ⟨i,hi⟩)
      exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero hi)
  have hvc := support_count v
  have hwc := support_count w
  obtain ⟨z,hx,hy,t,ht⟩ := compress smaller S.card (X.comp ι) (Y.comp ι) S hz le_rfl
    sx' sy' sepX sepY (by omega) (by omega) (by omega)
  refine ⟨z.val - t • v,A.mulVec z.val - t • w,?_,?_,?_⟩
  · intro i
    change z.val i - t * v i ≠ 0
    by_cases hi : v i = 0
    · rw [hi,mul_zero,sub_zero]
      exact hx ⟨i,hi⟩
    · exact shift_coord hi (ht _ (mf ⟨i,hi⟩))
  · intro i
    change A.mulVec z.val i - t * w i ≠ 0
    by_cases hi : w i = 0
    · rw [hi,mul_zero,sub_zero]
      exact hy ⟨i,hi⟩
    · exact shift_coord hi (ht _ (mg ⟨i,hi⟩))
  · change A.mulVecLin (z.val - t • v) = A.mulVecLin z.val - t • A.mulVecLin v
    rw [map_sub,map_smul]

omit [Fintype F] in
lemma weight_compl (x : Fin n → F) (s : Finset (Fin n)) :
    (s.filter fun i => x i ≠ 0).card + (sᶜ.filter fun i => x i ≠ 0).card =
    (univ.filter fun i => x i ≠ 0).card := by
  rw [← card_union_of_disjoint ((disjoint_compl_right (a := s)).mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union]
  simp

omit [Fintype F] in
lemma zero_bound (x : Fin n → F) (s : Finset (Fin n)) (h : ∀ i ∈ s, x i = 0) :
    (univ.filter fun i => x i ≠ 0).card ≤ n - s.card := by
  have hs : (univ.filter fun i => x i ≠ 0) ⊆ sᶜ :=
    fun i hi => mem_compl.mpr (fun hx => (mem_filter.mp hi).2 (h i hx))
  simpa only [card_compl,Fintype.card_fin] using card_le_card hs

omit [Fintype F] in
/-- Below the balanced dimension, impose the same number of zeros on both sides. -/
lemma dimension_bound (A : Matrix (Fin n) (Fin n) F) {k : ℕ} (hk : k ≤ n)
    (rigid : ∀ x : Fin n → F, (univ.filter fun i => x i ≠ 0).card ≤ k →
      (univ.filter fun i => A.mulVec x i ≠ 0).card ≤ k → x = 0) : 2*k ≤ n := by
  by_contra! hl
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show n - k ≤ (univ : Finset (Fin n)).card by simp)
  let Z : (Fin n → F) →ₗ[F] ((↥s ⊕ ↥s) → F) := LinearMap.pi (Sum.elim
    (fun i => LinearMap.proj i.val) (fun i => (LinearMap.proj i.val).comp A.mulVecLin))
  obtain ⟨x,hx,hne⟩ := kernel_element Z (by
    rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_sum,Fintype.card_coe,hs]
    omega)
  apply hne
  apply rigid
  · exact (zero_bound x s (fun i hi => congrFun hx (.inl ⟨i,hi⟩))).trans (by omega)
  · exact (zero_bound (A.mulVec x) s (fun i hi =>
      congrFun hx (.inr ⟨i,hi⟩))).trans (by omega)

omit [Fintype F] in
/-- On the boundary every half-input, half-output selection is itself a basis. -/
lemma mixed_basis (A : Matrix (Fin n) (Fin n) F) {k : ℕ} (hn : n = 2*k)
    (rigid : ∀ x : Fin n → F, (univ.filter fun i => x i ≠ 0).card ≤ k →
      (univ.filter fun i => A.mulVec x i ≠ 0).card ≤ k → x = 0)
    (s t : Finset (Fin n)) (hs : s.card = k) (ht : t.card = k) :
    ∃ E : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ x,
      (univ.filter fun i => E x i ≠ 0).card =
        (s.filter fun i => x i ≠ 0).card + (t.filter fun i => A.mulVec x i ≠ 0).card := by
  let e : Fin n ≃ (↥s ⊕ ↥t) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,hs,ht]
    omega)
  let f : (↥s ⊕ ↥t) → Module.Dual F (Fin n → F) := Sum.elim
    (fun i => LinearMap.proj i.val) (fun i => (LinearMap.proj i.val).comp A.mulVecLin)
  let Z : (Fin n → F) →ₗ[F] (Fin n → F) := LinearMap.pi fun i => f (e i)
  have hZ : Function.Injective Z := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h (j) : f j x = 0 := by
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun hx i
    apply rigid
    · exact (zero_bound x s (fun i hi => h (.inl ⟨i,hi⟩))).trans (by omega)
    · exact (zero_bound (A.mulVec x) t (fun i hi => h (.inr ⟨i,hi⟩))).trans (by omega)
  refine ⟨LinearEquiv.ofInjectiveEndo Z hZ,fun x => ?_⟩
  rw [card_filter,card_filter,card_filter]
  refine (e.sum_comp (fun j => if f j x ≠ 0 then 1 else (0 : ℕ))).trans ?_
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_coe_sort s (fun i => if x i ≠ 0 then 1 else (0 : ℕ)))
    (sum_coe_sort t (fun i => if A.mulVec x i ≠ 0 then 1 else (0 : ℕ)))

omit [Fintype F] in
lemma full_weight (x : Fin n → F) :
    (univ.filter fun i => x i ≠ 0).card = n ↔ ∀ i, x i ≠ 0 := by
  simpa using (card_filter_eq_iff (s := univ) (p := fun i => x i ≠ 0))

/-- Repartition the coordinates into two new bases, splitting the moving
coordinates as evenly as needed. -/
theorem repartition
    (smaller : ∀ m < n, ∀ A : Matrix (Fin m) (Fin m) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y)
    (A : Matrix (Fin n) (Fin n) F) {k : ℕ} (hk : k + 2 = Fintype.card F) (hn : n = 2*k)
    (rigid : ∀ x : Fin n → F, (univ.filter fun i => x i ≠ 0).card ≤ k →
      (univ.filter fun i => A.mulVec x i ≠ 0).card ≤ k → x = 0)
    (v : Fin n → F) (hne : v ≠ 0) (hv : (univ.filter fun i => v i ≠ 0).card ≤ k)
    (hw : (univ.filter fun i => v i ≠ 0).card +
      (univ.filter fun i => A.mulVec v i ≠ 0).card ≤ n) :
    ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  have h₁ := card_filter_add_card_filter_not (s := univ) (fun i => v i = 0)
  rw [card_univ,Fintype.card_fin] at h₁
  change (univ.filter fun i => v i = 0).card + (univ.filter fun i => v i ≠ 0).card = n at h₁
  have h₂ : k < (univ.filter fun i => A.mulVec v i ≠ 0).card :=
    lt_of_not_ge (fun h => hne (rigid v hv h))
  obtain ⟨s,hs,cs⟩ := exists_subset_card_eq
    (show k ≤ (univ.filter fun i => v i = 0).card by omega)
  obtain ⟨t,ht,ct⟩ := exists_subset_card_eq h₂.le
  obtain ⟨E,e⟩ := mixed_basis A hn rigid s t cs ct
  obtain ⟨G,g⟩ := mixed_basis A hn rigid sᶜ tᶜ
    (by rw [card_compl,Fintype.card_fin]; omega) (by rw [card_compl,Fintype.card_fin]; omega)
  have total (x) : (univ.filter fun i => E x i ≠ 0).card +
      (univ.filter fun i => G x i ≠ 0).card =
      (univ.filter fun i => x i ≠ 0).card + (univ.filter fun i => A.mulVec x i ≠ 0).card := by
    rw [e,g,add_add_add_comm,weight_compl,weight_compl]
  have ev : (univ.filter fun i => E v i ≠ 0).card = k := by
    have es : (s.filter fun i => v i ≠ 0) = ∅ :=
      filter_eq_empty_iff.mpr fun i hi h => h (mem_filter.mp (hs hi)).2
    have et : (t.filter fun i => A.mulVec v i ≠ 0).card = t.card :=
      card_filter_eq_iff.mpr fun i hi => (mem_filter.mp (ht hi)).2
    rw [e,es,card_empty,et,zero_add,ct]
  let L := E.symm.trans G
  let B := L.toLinearMap.toMatrix'
  have act (x) : B.mulVec x = L x := L.toLinearMap.toMatrix'_mulVec x
  have act' (x) : B.mulVec (E x) = G x := by rw [act]; simp [L]
  have binj : Function.Injective B.mulVec := fun x y h =>
    L.injective (by simpa only [act] using h)
  have hb := B.isUnit_iff_isUnit_det.mp (mulVec_injective_iff_isUnit.mp binj)
  obtain ⟨x,y,hx,hy,hxy⟩ := sparse_direction smaller B hb (E v) (by simpa using hne)
    (by rw [Fintype.card_subtype,ev,hk])
    (by rw [Fintype.card_subtype,act']; have := total v; omega)
  obtain ⟨z,rfl⟩ := E.surjective x
  rw [act'] at hxy
  subst y
  have hc := total z
  rw [(full_weight _).mpr hx,(full_weight _).mpr hy] at hc
  have hle (u : Fin n → F) : (univ.filter fun i => u i ≠ 0).card ≤ n := by
    simpa only [card_univ,Fintype.card_fin] using card_filter_le univ (fun i => u i ≠ 0)
  have hu := hle z
  have := hle (A.mulVec z)
  exact ⟨z,A.mulVec z,(full_weight _).mp (by omega),(full_weight _).mp (by omega),rfl⟩

/-- Over a field with fewer elements than rows, a one- or two-coordinate
direction has combined weight at most n, by repetition of a coordinate ratio. -/
theorem short_direction (A : Matrix (Fin n) (Fin n) F) (h : Fintype.card F < n)
    (hn : 2 ≤ n) :
    ∃ v : Fin n → F, v ≠ 0 ∧ (univ.filter fun i => v i ≠ 0).card ≤ 2 ∧
      (univ.filter fun i => v i ≠ 0).card + (univ.filter fun i => A.mulVec v i ≠ 0).card ≤ n := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  let x : Fin n → F := Pi.single a 1
  let y : Fin n → F := Pi.single b 1
  by_cases hy : ∀ i, A.mulVec y i ≠ 0
  · let r (i) := A.mulVec x i / A.mulVec y i
    obtain ⟨i,j,hij,hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r
      (by rw [Fintype.card_fin]; exact h)
    let v := x - r i • y
    have hv : v ≠ 0 := by
      intro he
      have := congrFun he a
      simp [v,x,y,Pi.single_eq_of_ne hab] at this
    have cs : (univ.filter fun l => v l ≠ 0).card ≤ 2 := by
      rw [← card_pair hab]
      apply card_le_card
      intro l hl
      by_contra hx
      simp only [mem_insert,mem_singleton,not_or] at hx
      exact (mem_filter.mp hl).2 (by
        simp [v,x,y,Pi.single_eq_of_ne hx.1,Pi.single_eq_of_ne hx.2])
    have cz : ∀ l ∈ ({i,j} : Finset (Fin n)), A.mulVec v l = 0 := by
      intro l hl
      have e : r i = r l := by
        simp only [mem_insert,mem_singleton] at hl
        rcases hl with rfl|rfl
        · rfl
        · exact hr
      change A.mulVecLin (x - r i • y) l = 0
      rw [e,map_sub,map_smul]
      change A.mulVec x l - (A.mulVec x l / A.mulVec y l) * A.mulVec y l = 0
      rw [div_mul_cancel₀ _ (hy l),sub_self]
    have hc := zero_bound (A.mulVec v) _ cz
    rw [card_pair hij] at hc
    exact ⟨v,hv,cs,by omega⟩
  · push Not at hy
    obtain ⟨i,hi⟩ := hy
    have cs : (univ.filter fun l => y l ≠ 0).card ≤ 1 := by
      rw [← card_singleton b]
      apply card_le_card
      intro l hl
      exact mem_singleton.mpr (by
        by_contra h'
        exact (mem_filter.mp hl).2 (Pi.single_eq_of_ne h' _))
    have hc := zero_bound (A.mulVec y) {i} (by simpa)
    rw [card_singleton] at hc
    exact ⟨y,by intro he; have := congrFun he b; simp [y] at this,by omega,by omega⟩

end Application

section Obstruction
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Necessary conditions on any counterexample of minimal dimension over its field. -/
theorem obstruction (hq : 5 ≤ Fintype.card F)
    (smaller : ∀ m < n, ∀ A : Matrix (Fin m) (Fin m) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y)
    (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det)
    (bad : ¬ ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) :
    2 * Fintype.card F - 3 ≤ n ∧
    ∀ v : Fin n → F, v ≠ 0 →
      Fintype.card F - 1 ≤ (univ.filter fun i => v i ≠ 0).card ∨
      Fintype.card F - 1 ≤ (univ.filter fun i => A.mulVec v i ≠ 0).card := by
  let k := Fintype.card F - 2
  have hk : k + 2 = Fintype.card F := by omega
  have rigid : ∀ x : Fin n → F, (univ.filter fun i => x i ≠ 0).card ≤ k →
      (univ.filter fun i => A.mulVec x i ≠ 0).card ≤ k → x = 0 := by
    intro x hx hy
    by_contra hne
    exact bad (sparse_direction smaller A ha x hne
      (by rw [Fintype.card_subtype];omega) (by rw [Fintype.card_subtype];omega))
  refine ⟨?_,?_⟩
  · have hpos : 0 < n := by
      by_contra! h
      have : n = 0 := by omega
      subst n
      exact bad ⟨0,A.mulVec 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,rfl⟩
    have low : k ≤ n := by
      by_contra! h
      have le (u : Fin n → F) : (univ.filter fun i => u i ≠ 0).card ≤ k := by
        exact (card_filter_le _ _).trans (by rw [card_univ,Fintype.card_fin]; omega)
      have e := rigid (fun _ => 1) (le _) (le _)
      exact one_ne_zero (congrFun e ⟨0,hpos⟩)
    have hd := dimension_bound A low rigid
    by_contra! h
    have he : n = 2*k := by omega
    obtain ⟨v,hne,hv,hw⟩ := short_direction A (by omega) (by omega)
    exact bad (repartition smaller A hk he rigid v hne (by omega) hw)
  · intro v hne
    by_contra! hv
    exact hne (rigid v (by omega) (by omega))

/-- The complete dimension range up to and including twice the field size minus four. -/
theorem nowhere_zero_upto (hq : 5 ≤ Fintype.card F) (hn : n ≤ 2 * Fintype.card F - 4) :
    ∀ (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A ha
    by_contra h
    have hb := (obstruction hq (fun m hmn => ih m hmn (by omega)) A ha h).1
    omega

end Obstruction

/-- Tight support. A direction with both weights at most p-1 is available. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p → (p ≤ 61 ∨ p = 79) →
    ∀ (n : ℕ), 2 * p - 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      (∀ v : Fin n → ZMod p, v ≠ 0 →
        p - 1 ≤ (univ.filter fun i => v i ≠ 0).card ∨
        p - 1 ≤ (univ.filter fun i => A.mulVec v i ≠ 0).card) →
      (∃ v : Fin n → ZMod p, v ≠ 0 ∧
        (univ.filter fun i => v i ≠ 0).card ≤ p - 1 ∧
        (univ.filter fun i => A.mulVec v i ≠ 0).card ≤ p - 1) →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- Strict support. Every direction has weight at least p on some side. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p → (p ≤ 61 ∨ p = 79) →
    ∀ (n : ℕ), 2 * p - 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      (∀ v : Fin n → ZMod p, v ≠ 0 →
        p ≤ (univ.filter fun i => v i ≠ 0).card ∨
        p ≤ (univ.filter fun i => A.mulVec v i ≠ 0).card) →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1.H2 := by
  intro first larger p prime hp rangeP n hn
  clear hn
  have h5 : 5 ≤ p := by
    have : p ≠ 4 := by
      intro e
      have pr := prime.out
      rw [e] at pr
      exact (by decide : ¬ Nat.Prime 4) pr
    omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A ha
    by_contra h
    have hb := obstruction (by rw [ZMod.card];exact h5) ih A ha h
    rw [ZMod.card] at hb
    by_cases ht : ∃ v : Fin n → ZMod p, v ≠ 0 ∧
        (univ.filter fun i => v i ≠ 0).card ≤ p - 1 ∧
        (univ.filter fun i => A.mulVec v i ≠ 0).card ≤ p - 1
    · exact h (first p hp rangeP n hb.1 A ha hb.2 ht)
    · apply h
      apply larger p hp rangeP n hb.1 A ha
      intro v hv
      by_contra! hw
      exact ht ⟨v,hv,by omega,by omega⟩

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R2
