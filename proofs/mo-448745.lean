import OMAStatements.S_mo_448745
open OMA.S_mo_448745 Filter Topology
noncomputable section
namespace OMA_Helpers
abbrev B := H →L[ℂ] H

set_option maxHeartbeats 800000 in
def u (i : ℕ) : H := lp.single 2 i 1
set_option maxHeartbeats 800000 in
lemma uu (j i : ℕ) : u j i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i; simp [u]
  · simp [u,h]
set_option maxHeartbeats 800000 in
lemma ent (x : H) (i : ℕ) : inner ℂ (u i) x = x i := by
  rw [u, lp.inner_single_left]
  simp
set_option maxHeartbeats 800000 in
lemma entry (T : B) (i j : ℕ) : (star T : B) (u j) i = star (T (u i) j) := by
  rw [← ent, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← ent]
  exact (inner_conj_symm _ _).symm
set_option maxHeartbeats 800000 in
lemma bext {T U : B} (h : ∀ i j, T (u j) i = U (u j) i) : T = U := by
  have he : star T = star U := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    have hu : T (u i) = U (u i) := lp.ext (funext fun j => h j i)
    rw [← ent, ← ent ((star U : B) x), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, hu]
  exact star_injective he
set_option maxHeartbeats 800000 in
lemma hs (x : H) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x
set_option maxHeartbeats 800000 in
lemma fs (x : H) (s : Finset ℕ) : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  ge_of_tendsto (hs x) (eventually_atTop.2 ⟨s, fun _ ht =>
    Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _⟩)
set_option maxHeartbeats 800000 in
def build (f : H → ℕ → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ x s, ∑ i ∈ s, ‖f x i‖^2 ≤ (C * ‖x‖)^2)
    (ha : ∀ x y i, f (x+y) i = f x i + f y i)
    (hm : ∀ (c : ℂ) x i, f (c • x) i = c * f x i) : B :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨f x, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
        (by simpa using summable_of_sum_le (fun i => sq_nonneg _) (hb x))⟩
      map_add' := fun x y => lp.ext (funext (ha x y))
      map_smul' := fun c x => lp.ext (funext (hm c x)) }
    C (by
      intro x
      exact le_of_sq_le_sq (le_of_tendsto (hs _) (Eventually.of_forall (hb x))) (by positivity))
set_option maxHeartbeats 800000 in
def pick (k : ℕ → ℕ) (hk : Function.Injective k) : B :=
  build (fun x i => x (k i)) 1 zero_le_one (by
    intro x s
    rw [one_mul]
    simpa only [Finset.sum_image hk.injOn] using fs x (s.image k))
    (by intros; rfl) (by intros; rfl)
abbrev I := ℕ × ℕ
set_option maxHeartbeats 800000 in
def p := (Denumerable.eqv (ℕ × ℕ × ℕ)).symm
set_option maxHeartbeats 800000 in
def b (i : ℕ) : I := ((p i).1, (p i).2.1 + (p i).2.2)
set_option maxHeartbeats 800000 in
def g (i : ℕ) := (p i).2.2
set_option maxHeartbeats 800000 in
def r (a : I) (j : ℕ) := p.symm (a.1,a.2-j,j)
set_option maxHeartbeats 800000 in
lemma br {a : I} {j : ℕ} (h : j ≤ a.2) : b (r a j) = a := by
  simp [b,r,Nat.sub_add_cancel h]
set_option maxHeartbeats 800000 in
lemma rg (i : ℕ) : r (b i) (g i) = i := by simp [b,r,g]
set_option maxHeartbeats 800000 in
lemma gr (a : I) : Function.LeftInverse g (r a) := by intro i; simp [g,r]
set_option maxHeartbeats 800000 in
def S (a : I) := (Finset.range (a.2+1)).image (r a)
@[simp] lemma memS (a : I) (i : ℕ) : i ∈ S a ↔ b i = a := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact br (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · rintro rfl
    exact Finset.mem_image.mpr ⟨g i, Finset.mem_range.mpr (by simp [g,b]), rg i⟩

set_option maxHeartbeats 800000 in
def good (k : ℕ → ℕ) := ∀ a, Set.InjOn k (S a : Set ℕ)
set_option maxHeartbeats 800000 in
lemma gg : good g := by
  intro a i hi j hj h
  have x := rg i
  have y := rg j
  rw [(memS a i).mp hi,h] at x
  rw [(memS a j).mp hj] at y
  exact x.symm.trans y

set_option maxHeartbeats 800000 in
def part (k : ℕ → ℕ) (a : I) : B :=
  ∑ j ∈ S a, (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).smulRight (u (k j))

set_option maxHeartbeats 800000 in
lemma pa (k : ℕ → ℕ) (a : I) (x : H) (i : ℕ) :
    part k a x i = ∑ j ∈ S a, x j * (if i = k j then 1 else 0) := by
  simp only [part, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, uu]
  rfl

set_option maxHeartbeats 800000 in
lemma pu (k : ℕ → ℕ) (a : I) (j : ℕ) :
    part k a (u j) = if b j = a then u (k j) else 0 := by
  apply lp.ext
  funext i
  rw [pa]
  simp only [uu, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', memS]
  split <;> simp [uu]

set_option maxHeartbeats 800000 in
lemma pn {k : ℕ → ℕ} (hk : good k) (a : I) (x : H) :
    ‖part k a x‖^2 = ∑ j ∈ S a, ‖x j‖^2 := by
  have t := hs (part k a x)
  refine (t.unique (hasSum_sum_of_ne_finset_zero (s := (S a).image k) ?_)).trans ?_
  · intro i hi
    have hz : part k a x i = 0 := by
      rw [pa]
      exact Finset.sum_eq_zero fun j hj => by
        rw [if_neg (show i ≠ k j from fun h => hi (Finset.mem_image.mpr ⟨j,hj,h.symm⟩)), mul_zero]
    simp [hz]
  · rw [Finset.sum_image (hk a)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : part k a x (k j) = x j := by
      rw [pa, Finset.sum_eq_single_of_mem j hj]
      · simp
      · intro l hl hn
        rw [if_neg (show k j ≠ k l from fun h => hn (hk a hj hl h).symm), mul_zero]
    rw [he]

set_option maxHeartbeats 800000 in
lemma bound {k : ℕ → ℕ} (hk : good k) (T : B) (x : H) (s : Finset ℕ) :
    ∑ i ∈ s, ‖T (part k (b i) x) (k i)‖^2 ≤ (‖T‖ * ‖x‖)^2 := by
  let t := s.image b
  rw [← Finset.sum_fiberwise_of_maps_to (t := t) (g := b)
    (fun i hi => Finset.mem_image_of_mem _ hi), mul_pow]
  calc
    _ ≤ ∑ a ∈ t, ‖T‖^2 * ∑ j ∈ S a, ‖x j‖^2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      let v := s.filter (fun i => b i = a)
      have hv : v ⊆ S a := fun i hi => (memS a i).mpr (Finset.mem_filter.mp hi).2
      have hh := fs (T (part k a x)) (v.image k)
      rw [Finset.sum_image ((hk a).mono hv)] at hh
      rw [← pn hk, ← mul_pow]
      refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (part k a x)) 2)
      refine le_trans (le_of_eq ?_) hh
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.sum_biUnion]
      · exact mul_le_mul_of_nonneg_left (fs x _) (sq_nonneg _)
      · intro a _ c _ hn
        exact Finset.disjoint_left.mpr fun i hi hj =>
          hn (((memS a i).mp hi).symm.trans ((memS c i).mp hj))

set_option maxHeartbeats 800000 in
def block (k : ℕ → ℕ) (hk : good k) (T : B) : B :=
  build (fun x : H => fun i => T (part k (b i) x) (k i)) ‖T‖ (norm_nonneg _) (bound hk T)
    (by intros; simp) (by intros; simp)

set_option maxHeartbeats 800000 in
lemma block_e (k : ℕ → ℕ) (hk : good k) (T : B) (i j : ℕ) :
    block k hk T (u j) i = if b j = b i then T (u (k j)) (k i) else 0 := by
  change T (part k (b i) (u j)) (k i) = _
  rw [pu]
  split <;> simp

set_option maxHeartbeats 800000 in
def P (a : I) := part id a
set_option maxHeartbeats 800000 in
lemma ps (a : I) : star (P a) = P a := by
  apply bext
  intro i j
  rw [entry, P, pu, pu]
  by_cases h : i = j
  · subst i; split <;> simp [uu]
  · split <;> split <;> simp [uu,h,Ne.symm h]

set_option maxHeartbeats 800000 in
def A : VonNeumannAlgebra H :=
  ⟨StarSubalgebra.centralizer ℂ (Set.range P), Set.centralizer_centralizer_centralizer _⟩
abbrev Y := A.toStarSubalgebra

set_option maxHeartbeats 800000 in
lemma mem (T : B) : T ∈ A.toStarSubalgebra ↔
    ∀ i j, b j ≠ b i → T (u j) i = 0 := by
  change (∀ m ∈ Set.range P ∪ star (Set.range P), m * T = T * m) ↔ _
  have pc (a : I) (x : H) (i : ℕ) : P a x i = if b i = a then x i else 0 := by
    rw [P, pa]
    simp [mul_ite,Finset.sum_ite_eq]
  constructor
  · intro h i j hn
    have q := congrArg (fun R : B => R (u j) i) (h (P (b i)) (Or.inl ⟨b i,rfl⟩))
    change P (b i) (T (u j)) i = T (P (b i) (u j)) i at q
    rw [pc, if_pos rfl, P, pu, if_neg hn] at q
    simpa using q
  · intro h m hm
    obtain ⟨a,rfl⟩ : m ∈ Set.range P := by
      rcases hm with hm|hm
      · exact hm
      · obtain ⟨a,ha⟩ : star m ∈ Set.range P := hm
        exact ⟨a,by rw [← ps a,ha,star_star]⟩
    apply bext
    intro i j
    change P a (T (u j)) i = T (P a (u j)) i
    rw [pc,P,pu]
    by_cases h' : b j = b i
    · simp [h']; split <;> simp
    · split <;> split <;> simp [h i j h']

set_option maxHeartbeats 800000 in
lemma finiteA : IsFinite A := by
  intro v hv
  let T : B := v.val
  have ht : ∀ x, (star T : B) (T x) = x := fun x =>
    congrArg (fun w : Y => w.val x) hv
  have inv (a : I) (x : H) : P a (T x) = T (P a x) := by
    have q : ∀ m ∈ Set.range P ∪ star (Set.range P), m * T = T * m := v.property
    exact congrArg (fun w : B => w x) (q (P a) (Or.inl ⟨a,rfl⟩))
  apply Subtype.ext
  apply bext
  intro i j
  let a := b j
  let W := (P a - ContinuousLinearMap.id ℂ H).ker
  have hw (x : H) : x ∈ W ↔ P a x = x := sub_eq_zero
  haveI : FiniteDimensional ℂ W := by
    have le : W ≤ Submodule.span ℂ (u '' (S a : Set ℕ)) := by
      intro x hx
      rw [← (hw x).mp hx, P, part, ContinuousLinearMap.sum_apply]
      exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_image_of_mem u hl))
    haveI := FiniteDimensional.span_of_finite ℂ ((S a).finite_toSet.image u)
    exact Submodule.finiteDimensional_of_le le
  let L : W →ₗ[ℂ] W := T.toLinearMap.restrict (p := W) (q := W) (by
    intro x hx
    apply (hw _).mpr
    change P a (T x) = T x
    rw [inv,(hw x).mp hx])
  have hi : Function.Injective L := fun x y h => Subtype.ext
    (Function.LeftInverse.injective (show Function.LeftInverse (star T : B) T from ht)
      (congrArg Subtype.val h))
  have hj : u j ∈ W := (hw _).mpr (by rw [P,pu,if_pos rfl]; rfl)
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨_,hj⟩
  have h : T x.val = u j := congrArg Subtype.val hx
  change T ((star T : B) (u j)) i = u j i
  rw [← h,ht]

set_option maxHeartbeats 800000 in
def enc (k : ℕ → ℕ) (hk : good k) : B →L[ℂ] Y :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟨block k hk T,(mem _).mpr fun i j h => by rw [block_e,if_neg h]⟩
      map_add' := fun T W => by
        apply Subtype.ext
        change block k hk (T+W) = block k hk T + block k hk W
        apply bext
        intro i j
        simp only [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply, block_e]
        split <;> simp
      map_smul' := fun c T => by
        apply Subtype.ext
        change block k hk (c • T) = c • block k hk T
        apply bext
        intro i j
        simp only [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, block_e]
        split <;> simp }
    1 (by
      intro T
      rw [one_mul]
      change ‖block k hk T‖ ≤ ‖T‖
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      exact le_of_sq_le_sq (le_of_tendsto (hs _) (Eventually.of_forall (bound hk T x))) (by positivity))

set_option maxHeartbeats 800000 in
def R (n : ℕ) := pick (r (0,n)) (Function.LeftInverse.injective (gr (0,n)))

set_option maxHeartbeats 800000 in
lemma rn (n : ℕ) : ‖R n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_tendsto (hs _)
  apply Eventually.of_forall
  intro s
  change ∑ i ∈ s, ‖x (r (0,n) i)‖^2 ≤ _
  rw [one_mul]
  simpa only [Finset.sum_image (Function.LeftInverse.injective (gr (0,n))).injOn] using
    fs x (s.image (r (0,n)))

set_option maxHeartbeats 800000 in
def D (T : Y) (x : H) (i n : ℕ) := R n (T.val ((star (R n) : B) x)) i
set_option maxHeartbeats 800000 in
def U := Ultrafilter.of (atTop : Filter ℕ)
set_option maxHeartbeats 800000 in
def V (T : Y) (x : H) (i : ℕ) := limUnder U (D T x i)

set_option maxHeartbeats 800000 in
lemma dn (T : Y) (x : H) (n : ℕ) :
    ‖R n (T.val ((star (R n) : B) x))‖ ≤ ‖T.val‖ * ‖x‖ := by
  have hh (L : B) (h : ‖L‖ ≤ 1) (y : H) : ‖L y‖ ≤ ‖y‖ :=
    (L.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  exact (hh _ (rn n) _).trans ((T.val.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hh _ (by rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]; exact rn n) _) (norm_nonneg _)))

set_option maxHeartbeats 800000 in
lemma vt (T : Y) (x : H) (i : ℕ) : Tendsto (D T x i) U (𝓝 (V T x i)) := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) (‖T.val‖ * ‖x‖)).ultrafilter_le_nhds'
    (U.map (D T x i)) (by
      change ∀ᶠ n in (U : Filter ℕ), D T x i n ∈ _
      exact Eventually.of_forall fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
          (R n (T.val ((star (R n) : B) x))) i).trans (dn T x n))
  exact tendsto_nhds_limUnder ⟨z,hz⟩

set_option maxHeartbeats 800000 in
lemma vb (T : Y) (x : H) (s : Finset ℕ) :
    ∑ i ∈ s, ‖V T x i‖^2 ≤ (‖T.val‖ * ‖x‖)^2 := by
  apply le_of_tendsto (tendsto_finsetSum s fun i _ => (vt T x i).norm.pow 2)
  exact Eventually.of_forall fun n => (fs _ s).trans
    (pow_le_pow_left₀ (norm_nonneg _) (dn T x n) 2)

set_option maxHeartbeats 800000 in
def dec (T : Y) : B :=
  build (V T) ‖T.val‖ (norm_nonneg _) (vb T)
    (fun x y i => tendsto_nhds_unique (vt T (x+y) i) (by
      unfold D; simpa [D] using (vt T x i).add (vt T y i)))
    (fun c x i => tendsto_nhds_unique (vt T (c • x) i) (by
      unfold D; simpa [D] using (vt T x i).const_mul c))

set_option maxHeartbeats 800000 in
def out : Y →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := dec
      map_add' := fun T W => by
        apply bext
        intro i j
        change V (T+W) (u j) i = V T (u j) i + V W (u j) i
        exact tendsto_nhds_unique (vt _ _ _) (by
          unfold D; simpa [D] using (vt T (u j) i).add (vt W (u j) i))
      map_smul' := fun c T => by
        apply bext
        intro i j
        change V (c • T) (u j) i = c * V T (u j) i
        exact tendsto_nhds_unique (vt _ _ _) (by
          unfold D; simpa [D] using (vt T (u j) i).const_mul c) }
    1 (by
      intro T
      rw [one_mul]
      change ‖dec T‖ ≤ ‖T.val‖
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      exact le_of_sq_le_sq (le_of_tendsto (hs _) (Eventually.of_forall (vb T x))) (by positivity))

set_option maxHeartbeats 800000 in
lemma pickstar (k : ℕ → ℕ) (h : Function.Injective k) (j : ℕ) :
    (star (pick k h) : B) (u j) = u (k j) := by
  apply lp.ext
  funext i
  rw [entry]
  change star (u i (k j)) = _
  simp [uu,eq_comm]

set_option maxHeartbeats 800000 in
lemma recover (T : B) : out (enc g gg T) = T := by
  apply bext
  intro i j
  apply tendsto_nhds_unique (vt (enc g gg T) (u j) i)
  apply tendsto_const_nhds.congr'
  apply Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with n hi hj
  unfold D R
  rw [pickstar]
  change T (u j) i = block g gg T (u (r (0,n) j)) (r (0,n) i)
  rw [block_e, br (a := (0,n)) hj, br (a := (0,n)) hi, if_pos rfl, gr (0,n) j, gr (0,n) i]

set_option maxHeartbeats 800000 in
def e := Equiv.boolProdNatEquivNat.symm
set_option maxHeartbeats 800000 in
def k (t : Bool) (i : ℕ) := p.symm (e.symm (t,(p i).1), (p i).2)
set_option maxHeartbeats 800000 in
lemma ke (t s : Bool) (i j : ℕ) : k t i = k s j ↔ t = s ∧ i = j := by
  simp only [k,Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  rw [and_assoc, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]
set_option maxHeartbeats 800000 in
lemma ki (t : Bool) : Function.Injective (k t) :=
  fun i j h => ((ke t t i j).mp h).2
set_option maxHeartbeats 800000 in
lemma cover (l : ℕ) : ∃ t i, l = k t i := by
  refine ⟨(e (p l).1).1, p.symm ((e (p l).1).2,(p l).2), ?_⟩
  simp [k]
set_option maxHeartbeats 800000 in
lemma bk (t s : Bool) (i j : ℕ) : b (k t i) = b (k s j) ↔ t = s ∧ b i = b j := by
  simp [b,k,and_assoc]

set_option maxHeartbeats 800000 in
def L (t : Bool) := pick (k t) (ki t)
set_option maxHeartbeats 800000 in
lemma Lu (t s : Bool) (j : ℕ) : L t (u (k s j)) = if t = s then u j else 0 := by
  apply lp.ext
  funext i
  change u (k s j) (k t i) = _
  by_cases h : t = s <;> simp [uu,ke,h]

set_option maxHeartbeats 800000 in
lemma Ls (t s : Bool) (x : H) (i : ℕ) :
    (star (L t) : B) x (k s i) = if t = s then x i else 0 := by
  rw [← ent, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, Lu]
  split <;> simp [ent]

set_option maxHeartbeats 800000 in
def left (t : Bool) := ContinuousLinearMap.mul ℂ B (L t)
set_option maxHeartbeats 800000 in
def back (t : Bool) := ContinuousLinearMap.mul ℂ B (star (L t))
set_option maxHeartbeats 800000 in
def sqB : B ≃L[ℂ] B × B :=
  ContinuousLinearEquiv.equivOfInverse ((left false).prod (left true))
    ((back false).coprod (back true)) (by
      intro T
      apply bext
      intro l j
      obtain ⟨s,i,rfl⟩ := cover l
      change (star (L false) : B) (L false (T (u j))) (k s i) +
        (star (L true) : B) (L true (T (u j))) (k s i) = _
      rw [Ls,Ls]
      cases s <;> simp <;> rfl)
    (by
      rintro ⟨T,W⟩
      apply Prod.ext
      · apply bext
        intro i j
        change ((star (L false) : B) (T (u j)) + (star (L true) : B) (W (u j))) (k false i) = T (u j) i
        simp [Ls]
      · apply bext
        intro i j
        change ((star (L false) : B) (T (u j)) + (star (L true) : B) (W (u j))) (k true i) = W (u j) i
        simp [Ls])

set_option maxHeartbeats 800000 in
def inc : Y →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := fun T => T.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by intro T; rw [one_mul]; exact le_rfl)

set_option maxHeartbeats 800000 in
def proj := enc id (fun _ => Function.injective_id.injOn)

set_option maxHeartbeats 800000 in
lemma proj_e (T : B) (i j : ℕ) :
    (proj T).val (u j) i = if b j = b i then T (u j) i else 0 :=
  block_e id (fun _ => Function.injective_id.injOn) T i j

set_option maxHeartbeats 800000 in
lemma retract (T : Y) : proj (inc T) = T := by
  apply Subtype.ext
  apply bext
  intro i j
  rw [proj_e]
  split
  · rfl
  · exact ((mem _).mp T.property _ _ ‹_›).symm

set_option maxHeartbeats 800000 in
def cut (t : Bool) : Y →L[ℂ] Y :=
  (enc (k t) (fun _ => (ki t).injOn)).comp inc

set_option maxHeartbeats 800000 in
lemma cut_e (t : Bool) (T : Y) (i j : ℕ) :
    (cut t T).val (u j) i = T.val (u (k t j)) (k t i) := by
  refine (block_e (k t) (fun _ => (ki t).injOn) T.val i j).trans ?_
  split
  · rfl
  · rename_i h
    exact ((mem _).mp T.property _ _ fun he => h ((bk _ _ _ _).mp he).2).symm

set_option maxHeartbeats 800000 in
def put (t : Bool) : Y →L[ℂ] Y :=
  proj.comp ((back t).comp (((ContinuousLinearMap.mul ℂ B).flip (L t)).comp inc))

set_option maxHeartbeats 800000 in
lemma put_e (t s w : Bool) (T : Y) (i j : ℕ) :
    (put t T).val (u (k w j)) (k s i) =
      if t = s ∧ t = w then T.val (u j) i else 0 := by
  change (proj (star (L t) * (T.val * L t))).val (u (k w j)) (k s i) = _
  rw [proj_e]
  simp only [bk]
  change (if w = s ∧ b j = b i then
    (star (L t) : B) (T.val (L t (u (k w j)))) (k s i) else 0) = _
  rw [Ls,Lu]
  by_cases h : b j = b i
  · cases t <;> cases s <;> cases w <;> simp [h]
  · simp [h,(mem _).mp T.property i j h]

set_option maxHeartbeats 800000 in
def sqY : Y ≃L[ℂ] Y × Y :=
  ContinuousLinearEquiv.equivOfInverse ((cut false).prod (cut true))
    ((put false).coprod (put true)) (by
      intro T
      apply Subtype.ext
      apply bext
      intro l m
      obtain ⟨s,i,rfl⟩ := cover l
      obtain ⟨w,j,rfl⟩ := cover m
      change (put false (cut false T)).val (u (k w j)) (k s i) +
        (put true (cut true T)).val (u (k w j)) (k s i) = _
      rw [put_e,put_e,cut_e,cut_e]
      by_cases h : w = s
      · subst w; cases s <;> simp
      · rw [(mem _).mp T.property (k s i) (k w j) (fun he => h ((bk _ _ _ _).mp he).1)]
        cases s <;> cases w <;> simp_all)
    (by
      rintro ⟨T,W⟩
      have hh (t : Bool) (i j : ℕ) :
          (cut t (put false T + put true W)).val (u j) i =
            if t then W.val (u j) i else T.val (u j) i := by
        rw [cut_e]
        change (put false T).val (u (k t j)) (k t i) +
          (put true W).val (u (k t j)) (k t i) = _
        rw [put_e,put_e]
        cases t <;> simp
      exact Prod.ext (Subtype.ext (bext (hh false))) (Subtype.ext (bext (hh true))))

set_option maxHeartbeats 800000 in
def absorb {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (f : X →L[ℂ] Z) (g : Z →L[ℂ] X) (h : Function.RightInverse g f)
    (d : Z ≃L[ℂ] Z × Z) : X ≃L[ℂ] Z × X :=
  let a := ContinuousLinearEquiv.equivOfRightInverse f g h
  a.trans ((d.prodCongr (ContinuousLinearEquiv.refl ℂ _)).trans
    ((ContinuousLinearEquiv.prodAssoc ℂ _ _ _).trans
      ((ContinuousLinearEquiv.refl ℂ Z).prodCongr a.symm)))

end OMA_Helpers
open OMA_Helpers

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_448745.main := by
  refine ⟨A, finiteA, ⟨?_⟩⟩
  exact (absorb out (enc g gg) recover sqB).trans
    ((ContinuousLinearEquiv.prodComm ℂ B Y).trans (absorb proj inc retract sqY).symm)
