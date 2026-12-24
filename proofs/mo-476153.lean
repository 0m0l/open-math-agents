import OMAStatements.S_mo_476153

/-!
Represent the norm closure of the finite rank operators on a proper
isometric copy of the Hilbert space. We prove the bidual identification
directly by finite dimensional compression and Hahn-Banach.
-/

open InnerProductSpace ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexConjugate lp
noncomputable section
namespace OMA.Corner

abbrev H := ℓ²(ℕ, ℂ)
abbrev B := H →L[ℂ] H
abbrev D (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] ℂ

def R : Submodule ℂ B :=
  Submodule.span ℂ {T | ∃ x y : H, T = rankOne ℂ x y}

lemma rank_mem (x y : H) : rankOne ℂ x y ∈ R :=
  Submodule.subset_span ⟨x,y,rfl⟩

lemma mult_mem (T S : B) (h : S ∈ R) : T * S ∈ R := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    rw [mul_def, comp_rankOne]
    exact rank_mem _ _
  | zero => simp
  | add _ _ _ _ hi hj => rw [mul_add]; exact R.add_mem hi hj
  | smul a _ _ hi => rw [mul_smul_comm]; exact R.smul_mem a hi

def finiteOps : NonUnitalStarSubalgebra ℂ B where
  carrier := R
  zero_mem' := R.zero_mem
  add_mem' := R.add_mem
  smul_mem' := fun a {_} h => R.smul_mem a h
  mul_mem' := fun {_ _} _ h => mult_mem _ _ h
  star_mem' := by
    intro T h
    change T ∈ R at h
    change star T ∈ R
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,y,rfl⟩ := hz
      rw [star_eq_adjoint, adjoint_rankOne]
      exact rank_mem _ _
    | zero => simp
    | add _ _ _ _ hi hj => rw [star_add]; exact R.add_mem hi hj
    | smul a _ _ hi => rw [star_smul]; exact R.smul_mem _ hi

def K := finiteOps.topologicalClosure

lemma inc {T : B} (h : T ∈ R) : T ∈ K :=
  subset_closure (s := (finiteOps : Set B)) h

abbrev I := Finset H
def W (s : I) := Submodule.span ℂ (s : Set H)
instance (s : I) : FiniteDimensional ℂ (W s) := by unfold W; infer_instance
def P (s : I) := (W s).starProjection

lemma Pfix (x : H) : ∀ᶠ s : I in atTop, P s x = x := by
  classical
  filter_upwards [eventually_ge_atTop ({x} : I)] with s hs
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span
    (hs (Finset.mem_singleton_self x)))

lemma Psum (s : I) : ∃ (n : ℕ) (b : Fin n → H), P s = ∑ i, rankOne ℂ (b i) (b i) := by
  let e := stdOrthonormalBasis ℂ (W s)
  refine ⟨_,fun i => (e i : H), ?_⟩
  ext x : 1
  have h := congrArg ((W s).subtypeL) (e.sum_repr ((W s).orthogonalProjectionOnto x))
  rw [map_sum] at h
  rw [_root_.sum_apply]
  symm
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  simp [OrthonormalBasis.repr_apply_apply]
  rfl

lemma Pr (s : I) : P s ∈ R := by
  obtain ⟨n,b,h⟩ := Psum s
  rw [h]
  exact R.sum_mem fun i _ => rank_mem _ _

def cut (s : I) : B →L[ℂ] K :=
  ((P s).precomp H).codRestrict K.toSubmodule fun T => inc (mult_mem T _ (Pr s))

lemma cut_bound (s : I) (T : B) : ‖cut s T‖ ≤ ‖T‖ := by
  change ‖T ∘L P s‖ ≤ _
  exact (T.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (W s).starProjection_norm_le)

lemma unchanged {T : B} (h : T ∈ R) : ∀ᶠ s : I in atTop, T ∘L P s = T := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    filter_upwards [Pfix y] with s hs
    rw [rankOne_comp, show adjoint (P s) = P s from (W s).starProjection_isSymmetric.isSelfAdjoint, hs]
  | zero => simp
  | add _ _ _ _ hi hj =>
    filter_upwards [hi,hj] with s h g
    rw [add_comp,h,g]
  | smul a _ _ hi =>
    filter_upwards [hi] with s h
    rw [smul_comp,h]

def incl : K →L[ℂ] B := K.toSubmodule.subtypeL
def ev (x : H) : K →L[ℂ] H := (apply ℂ H x).comp incl
def test (x y : H) : D K := (innerSL ℂ y).comp (ev x)

lemma test_bound (x y : H) : ‖test x y‖ ≤ ‖y‖ * ‖x‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro U
  change ‖⟪y, U.val x⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖y‖ * (‖U.val‖ * ‖x‖) := mul_le_mul_of_nonneg_left (U.val.le_opNorm _) (norm_nonneg _)
    _ = _ := by change ‖y‖ * (‖U‖ * ‖x‖) = _; ring

def simple : Submodule ℂ (D K) :=
  Submodule.span ℂ {f | ∃ x y, f = test x y}

def column (x : H) : H →L[ℂ] K :=
  ((rankOne ℂ (E := H) (F := H)).flip x).codRestrict K.toSubmodule
    (fun y => inc (rank_mem y x))

lemma simple_cut (f : D K) (s : I) : f.comp ((cut s).comp incl) ∈ simple := by
  obtain ⟨n,b,h⟩ := Psum s
  let y := fun i => (toDual ℂ H).symm (f.comp (column (b i)))
  have eq : f.comp ((cut s).comp incl) = ∑ i, test (b i) (y i) := by
    ext U : 1
    rw [_root_.sum_apply]
    change f (cut s U.val) = _
    have e : cut s U.val = ∑ i, column (b i) (U.val (b i)) := by
      apply Subtype.ext
      change U.val ∘L P s = incl (∑ i, column (b i) (U.val (b i)))
      rw [h, map_sum]
      change (compL ℂ H H H U.val) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact comp_rankOne (b i) (b i) U.val
    rw [e, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (toDual_symm_apply (y := f.comp (column (b i))) (x := U.val (b i))).symm
  rw [eq]
  exact simple.sum_mem fun i _ => Submodule.subset_span ⟨_,_,rfl⟩

/-- On complementary input spaces, the two pieces of an operator can be
combined at a cost of at most the Euclidean norm of their coefficients. -/
lemma block_bound (s : I) (T U : K) (ht : ‖T‖ ≤ 1) (hu : ‖U‖ ≤ 1) (a b : ℂ) :
    ‖a • cut s T.val + b • (U - cut s U.val)‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  change ‖a • (T.val ∘L P s) + b • (U.val - U.val ∘L P s)‖ ≤ _
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  let Q := (W s)ᗮ.starProjection
  have e : U.val x - U.val (P s x) = U.val (Q x) := by
    rw [show Q = ContinuousLinearMap.id ℂ H - P s from (W s).starProjection_orthogonal]
    simp
  simp only [add_apply, smul_apply, sub_apply, comp_apply, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h (V : K) (hv : ‖V‖ ≤ 1) (z : H) : ‖V.val z‖ ≤ ‖z‖ :=
    (V.val.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg z) hv)
  calc
    _ ≤ ‖a‖ * ‖P s x‖ + ‖b‖ * ‖Q x‖ := by
      gcongr
      · exact h T ht _
      · exact h U hu _
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Submodule.norm_sq_eq_add_norm_sq_starProjection x (W s)]
      change _ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖P s x‖ ^ 2 + ‖Q x‖ ^ 2)
      nlinarith [sq_nonneg (‖a‖ * ‖Q x‖ - ‖b‖ * ‖P s x‖)]

lemma dual_block (s : I) (T U : K) (ht : ‖T‖ ≤ 1) (hu : ‖U‖ ≤ 1) (f : D K) :
    ‖f (cut s T.val)‖ ^ 2 + ‖f (U - cut s U.val)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let a := f (cut s T.val)
  let b := f (U - cut s U.val)
  let r := ‖a‖ ^ 2 + ‖b‖ ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have hh := (f.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (block_bound s T U ht hu (conj a) (conj b)) (norm_nonneg f))
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, RCLike.norm_conj,
    RCLike.norm_conj] at hh
  change ‖conj a * a + conj b * b‖ ≤ ‖f‖ * Real.sqrt r at hh
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hh
  change r ≤ _
  nlinarith [Real.sq_sqrt hr, sq_nonneg (Real.sqrt r - ‖f‖)]

lemma norm_witness (f : D K) {r : ℝ} (hr : r < ‖f‖) :
    ∃ T : K, T.val ∈ R ∧ ‖T‖ < 1 ∧ r < ‖f T‖ := by
  obtain ⟨U,hU,hf⟩ := f.exists_lt_apply_of_lt_opNorm hr
  have h : ∀ᶠ V : K in 𝓝 U, ‖V‖ < 1 ∧ r < ‖f V‖ :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hU)).and
      (f.continuous.norm.continuousAt.eventually (lt_mem_nhds hf))
  rw [nhds_subtype, eventually_comap] at h
  have hm : U.val ∈ closure (R : Set B) := U.property
  obtain ⟨T,hT,hpT⟩ := mem_closure_iff_frequently.mp hm |>.and_eventually h |>.exists
  exact ⟨⟨T, inc hT⟩, hT, hpT _ rfl⟩

set_option maxHeartbeats 800000 in
lemma approx (f : D K) (ε : ℝ) (he : 0 < ε) :
    ∃ g ∈ simple, ‖f - g‖ ≤ ε := by
  by_cases hf : ‖f‖ ≤ ε
  · exact ⟨0, simple.zero_mem, by simpa⟩
  have hlt : Real.sqrt (‖f‖ ^ 2 - ε ^ 2) < ‖f‖ :=
    (Real.sqrt_lt (by nlinarith) (by positivity)).mpr (by nlinarith)
  obtain ⟨T,hT,ht,hfT⟩ := norm_witness f hlt
  obtain ⟨s,hs⟩ := (unchanged hT).exists
  have heq : cut s T.val = T := Subtype.ext hs
  refine ⟨_, simple_cut f s, opNorm_le_of_unit_norm he.le ?_⟩
  intro U hu
  have b := dual_block s T U ht.le hu.le f
  rw [heq] at b
  change ‖f U - f (cut s U.val)‖ ≤ ε
  rw [← map_sub]
  apply le_of_sq_le_sq _ he.le
  have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr hfT
  rw [Real.sq_sqrt (by nlinarith)] at hsq
  linarith

set_option maxHeartbeats 1400000 in
/-- Every bounded operator induces a bidual element. On the span of
matrix coefficients its value is already determined on a finite cut. -/
lemma extend_test (T : B) : ∃ F : D (D K), ‖F‖ ≤ ‖T‖ ∧
    ∀ x y : H, F (test x y) = ⟪y,T x⟫_ℂ := by
  have h (f : D K) (hf : f ∈ simple) :
      ∃ z : ℂ, ∀ᶠ s in atTop, f (cut s T) = z := by
    induction hf using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x,y,rfl⟩ := ha
      refine ⟨⟪y,T x⟫_ℂ, ?_⟩
      filter_upwards [Pfix x] with s hs
      change ⟪y,T (P s x)⟫_ℂ = _
      rw [hs]
    | zero => exact ⟨0, Eventually.of_forall fun _ => rfl⟩
    | add a b _ _ ia ib =>
      obtain ⟨z,hz⟩ := ia
      obtain ⟨w,hw⟩ := ib
      refine ⟨z+w, ?_⟩
      filter_upwards [hz,hw] with s hs ht using congrArg₂ (· + ·) hs ht
    | smul c _ _ ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨c • z, ?_⟩
      filter_upwards [hz] with s hs using congrArg (c • ·) hs
  choose g hg using fun f : simple => h f.val f.property
  let L : simple →ₗ[ℂ] ℂ :=
    { toFun := g
      map_add' := by
        intro a b
        obtain ⟨s,ha,hb,hab⟩ := ((hg a).and ((hg b).and (hg (a+b)))).exists
        exact hab.symm.trans (congrArg₂ (· + ·) ha hb)
      map_smul' := by
        intro c a
        obtain ⟨s,ha,hca⟩ := ((hg a).and (hg (c • a))).exists
        exact hca.symm.trans (congrArg (c • ·) ha) }
  have bd (a : simple) : ‖L a‖ ≤ ‖T‖ * ‖a‖ := by
    obtain ⟨s,hs⟩ := (hg a).exists
    change ‖g a‖ ≤ _
    rw [← hs, mul_comm]
    exact (a.val.le_opNorm _).trans (mul_le_mul_of_nonneg_left (cut_bound _ _) (norm_nonneg _))
  obtain ⟨F,hF,hFn⟩ := exists_extension_norm_eq simple (L.mkContinuous ‖T‖ bd)
  refine ⟨F, hFn.le.trans (opNorm_le_bound _ (norm_nonneg _) bd), ?_⟩
  intro x y
  let a : simple := ⟨test x y, Submodule.subset_span ⟨x,y,rfl⟩⟩
  obtain ⟨s,hs,hx⟩ := ((hg a).and (Pfix x)).exists
  change F a.val = _
  rw [hF a]
  change g a = _
  rw [← hs]
  change ⟪y,T (P s x)⟫_ℂ = _
  rw [hx]

set_option maxHeartbeats 1000000 in
lemma unique_test (F G : D (D K)) (h : ∀ x y : H, F (test x y) = G (test x y)) : F = G := by
  have hs : (simple : Set (D K)) ⊆ {f | F f = G f} := by
    intro f hf
    change f ∈ simple at hf
    change F f = G f
    induction hf using Submodule.span_induction with
    | mem a ha => obtain ⟨x,y,rfl⟩ := ha; exact h _ _
    | zero => simp
    | add _ _ _ _ hi hj => rw [map_add, map_add, hi, hj]
    | smul c _ _ hi => rw [map_smul, map_smul, hi]
  ext f : 1
  apply closure_minimal hs (isClosed_eq F.continuous G.continuous)
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨g,hg,hfg⟩ := approx f (ε/2) (by positivity)
  exact ⟨g,hg, by rw [dist_eq_norm]; linarith⟩

def evalOp : H →L[ℂ] K →L[ℂ] H := (incl.precomp H).comp (apply ℂ H)

def form (F : D (D K)) : H →L⋆[ℂ] D H :=
  ((compL ℂ H (D K) ℂ F).comp ((evalOp.precomp (D K)).comp
    (compL ℂ K H ℂ))).comp (innerSL ℂ)

def op (F : D (D K)) : B := adjoint (continuousLinearMapOfBilin (form F))

lemma op_apply (F : D (D K)) (x y : H) : ⟪y, op F x⟫_ℂ = F (test x y) := by
  rw [op, adjoint_inner_right, continuousLinearMapOfBilin_apply]
  rfl

lemma op_norm (F : D (D K)) : ‖op F‖ = ‖F‖ := by
  apply le_antisymm
  · refine opNorm_le_of_re_inner_le (norm_nonneg _) fun x y hx hy => ?_
    refine (RCLike.re_le_norm _).trans ?_
    rw [← inner_conj_symm, RCLike.norm_conj, op_apply]
    refine (F.le_opNorm _).trans ?_
    apply mul_le_of_le_one_right (norm_nonneg _)
    simpa only [hx, hy, one_mul] using test_bound x y
  · obtain ⟨G,hg,h⟩ := extend_test (op F)
    have eq : F = G := unique_test F G fun x y => (op_apply F x y).symm.trans (h x y).symm
    exact (congrArg norm eq).le.trans hg

set_option maxHeartbeats 1200000 in
def opIsometry : D (D K) →ₗᵢ[ℂ] B where
  toFun := op
  map_add' := by
    intro F G
    ext x : 1
    apply ext_inner_left ℂ
    intro y
    rw [add_apply, inner_add_right, op_apply, op_apply, op_apply, add_apply]
  map_smul' := by
    intro c F
    ext x : 1
    apply ext_inner_left ℂ
    intro y
    change ⟪y, op (c • F) x⟫_ℂ = ⟪y, c • op F x⟫_ℂ
    rw [inner_smul_right, op_apply, op_apply, smul_apply, smul_eq_mul]
  norm_map' := op_norm

def opIso : D (D K) ≃ₗᵢ[ℂ] B :=
  LinearIsometryEquiv.ofSurjective opIsometry (by
    intro T
    obtain ⟨F,_,h⟩ := extend_test T
    refine ⟨F, ?_⟩
    ext x : 1
    exact ext_inner_left ℂ fun y => (op_apply F x y).trans (h x y))

def basis : HilbertBasis ℕ ℂ H := default

lemma sepH : TopologicalSpace.SeparableSpace H := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  have h := ((Set.countable_range basis).isSeparable.span (R := ℂ)).closure
  change TopologicalSpace.IsSeparable
    ((Submodule.span ℂ (Set.range basis)).topologicalClosure : Set H) at h
  rw [basis.dense_span] at h
  exact h

def v : H →ₗᵢ[ℂ] H :=
  (basis.orthonormal.comp Nat.succ Nat.succ_injective).orthogonalFamily.linearIsometry

lemma v_orth (x : H) : ⟪basis 0, v x⟫_ℂ = 0 := by
  have h := (basis.orthonormal.comp Nat.succ Nat.succ_injective).orthogonalFamily
  change innerSL ℂ (basis 0) (h.linearIsometry x) = 0
  rw [h.linearIsometry_apply, (innerSL ℂ (basis 0)).map_tsum (h.summable_of_lp x)]
  refine (tsum_congr (g := fun _ : ℕ => (0 : ℂ)) ?_).trans tsum_zero
  intro i
  change ⟪basis 0, x i • basis (Nat.succ i)⟫_ℂ = 0
  rw [inner_smul_right, basis.orthonormal.2 (Ne.symm (Nat.succ_ne_zero i)), mul_zero]

abbrev V : B := v.toContinuousLinearMap

lemma unshift (x : H) : adjoint V (v x) = x :=
  DFunLike.congr_fun v.adjoint_comp_self x

def pack (T : B) : B := V ∘L (T ∘L adjoint V)

lemma pack_apply (T : B) (x : H) : pack T (v x) = v (T x) := by
  change v (T (adjoint V (v x))) = _
  rw [unshift]

lemma pack_norm (T : B) : ‖pack T‖ = ‖T‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖v (T (adjoint V x))‖ ≤ _
    rw [v.norm_map]
    refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ((adjoint V).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [adjoint.norm_map]
    exact v.norm_toContinuousLinearMap_le
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [pack_apply, v.norm_map] using (pack T).le_opNorm (v x)

def j : K →ₗᵢ[ℂ] B where
  toFun T := pack T.val
  map_add' := by
    intro T U
    change pack (T.val + U.val) = _
    rw [pack, add_comp, comp_add]
    rfl
  map_smul' := by
    intro a T
    change pack (a • T.val) = _
    rw [pack, smul_comp, comp_smul]
    rfl
  norm_map' := fun T => pack_norm T.val

def corner : NonUnitalStarSubalgebra ℂ B where
  carrier := Set.range j
  zero_mem' := ⟨0, map_zero j⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b, map_add j a b⟩
  smul_mem' := by
    rintro c _ ⟨a,rfl⟩
    exact ⟨c • a, map_smul j c a⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a*b, ?_⟩
    ext x : 1
    change v (a.val (b.val (adjoint V x))) =
      pack a.val (v (b.val (adjoint V x)))
    rw [pack_apply]
  star_mem' := by
    rintro _ ⟨a,rfl⟩
    refine ⟨star a, ?_⟩
    change pack (star a.val) = star (pack a.val)
    rw [star_eq_adjoint, star_eq_adjoint, pack, pack, adjoint_comp, adjoint_comp,
      adjoint_adjoint, comp_assoc]

lemma closed_corner : IsClosed (corner : Set B) := by
  have h : IsClosed (K : Set B) := isClosed_closure
  let : CompleteSpace K := h.completeSpace_coe
  exact j.isometry.isClosedEmbedding.isClosed_range

def onto : K ≃ₗᵢ[ℂ] corner := j.equivRange

def dualIso {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y) : D X ≃ₗᵢ[ℂ] D Y where
  toLinearEquiv := (e.toContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)).toLinearEquiv
  norm_map' := fun f => f.opNorm_comp_linearIsometryEquiv e.symm

lemma missing : (corner : Set B) ≠ {T : B | IsCompactOperator T} := by
  intro he
  let u := basis 0
  have hu : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖u‖ = 1 from basis.orthonormal.1 0]
    simp
  have h : rankOne ℂ u u ∈ (corner : Set B) := by
    rw [he, rankOne_def']
    exact ((isCompactOperator_id (E := ℂ)).comp_clm (innerSL ℂ u)).clm_comp
      (toSpanSingleton ℂ u)
  obtain ⟨T,hT⟩ := h
  have hz : ⟪u,j T u⟫_ℂ = 0 := v_orth _
  rw [hT, rankOne_apply, hu, one_smul, hu] at hz
  exact one_ne_zero hz

def bidualIso : D (D corner) ≃ₗᵢ[ℂ] B :=
  (dualIso (dualIso onto)).symm.trans opIso

end OMA.Corner

open OMA.Corner

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476153.main) := by
  intro h
  let : TopologicalSpace.SeparableSpace H := sepH
  exact missing (h H corner closed_corner ⟨bidualIso⟩)
