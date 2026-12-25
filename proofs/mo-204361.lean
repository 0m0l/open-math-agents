import OMAStatements.S_mo_204361
open OMA.S_mo_204361

/-
Embed X by adjoining one finite block of coordinates for each of a sequence
of overlapping quotients of X. The coordinates of a vector need only have
finite support on a dense subspace. We impose the corresponding identities
there and pass to the quotient by their closed linear span.

The two uniform estimates have different sources. Uniform convexity controls
sums of separated increments in X, giving the lower bound on the embedding.
A binary construction replaces each finite quotient by a finite space with
well-controlled basis projections. It works with any fixed exponent p > 1.
All norms used in the construction preserve one common convexity inequality.
-/
noncomputable section
open Filter Topology Set
namespace ConvexHost
universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- E grows and K shrinks. The lifts are chosen separately for each vector.
-- In particular no linear finite-rank approximation of the identity is assumed.
structure Flag (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  E : ℕ → Submodule ℝ X
  K : ℕ → Submodule ℝ X
  em : Monotone E
  km : Antitone K
  e0 : E 0 = ⊥
  k0 : K 0 = ⊤
  fd : ∀ i, FiniteDimensional ℝ (E i)
  closed : ∀ i, IsClosed (K i : Set X)
  sep : ∀ i, ∀ x ∈ E i, ∀ y ∈ K i, ‖x‖ ≤ 2 * ‖x - y‖
  lift : ∀ i (x : X), ∃ y ∈ E (i+1), x - y ∈ K i ∧ ‖y‖ ≤ 4 * ‖x‖
  dense : Dense (⋃ i, (E i : Set X))

lemma contract [UniformConvexSpace X] :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧ ∀ (x y : X) (t : ℝ), ‖x‖ ≤ t → ‖y‖ ≤ t →
      ‖x‖ ≤ 2 * ‖x-y‖ → ‖x + y‖ ≤ c * t := by
  obtain ⟨δ,hδ,h⟩ := exists_forall_closed_ball_dist_add_le_two_sub X
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨max (3/2) (2-δ), by positivity, max_lt (by norm_num) (by linarith), ?_⟩
  intro x y t hx hy he
  have ht := (norm_nonneg x).trans hx
  by_cases hxt : ‖x‖ ≤ t / 2
  · apply (norm_add_le x y).trans
    exact le_trans (by linarith : ‖x‖ + ‖y‖ ≤ 3 / 2 * t)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  have ht' : 0 < t := by linarith
  have hl : ∀ z : X, ‖t⁻¹ • z‖ = ‖z‖ / t := by
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
  have h' := h (x := t⁻¹ • x) (by rw [hl, div_le_iff₀ ht']; linarith)
    (y := t⁻¹ • y) (by rw [hl, div_le_iff₀ ht']; linarith)
    (by rw [← smul_sub, hl, le_div_iff₀ ht']; linarith)
  rw [← smul_add, hl, div_le_iff₀ ht'] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

-- Removing the median leaves at most half the mass on either side.
lemma median (s : Finset ℕ) (w : ℕ → ℝ) (hw : 0 < ∑ i ∈ s, w i) :
    ∃ m ∈ s, (∑ i ∈ s with i < m, w i) ≤ (∑ i ∈ s, w i)/2 ∧
      (∑ i ∈ s with m < i, w i) ≤ (∑ i ∈ s, w i)/2 := by
  classical
  let t := (∑ i ∈ s, w i)/2
  let P := fun m : ℕ => t < ∑ i ∈ s with i ≤ m, w i
  have hs : s.Nonempty := Finset.nonempty_of_ne_empty (by rintro rfl; simp at hw)
  have hex : ∃ m, P m := by
    refine ⟨s.max' hs, ?_⟩
    have heq : s.filter (· ≤ s.max' hs) = s := Finset.filter_true_of_mem (fun i hi => Finset.le_max' s i hi)
    unfold P
    rw [heq]
    unfold t
    linarith
  let m := Nat.find hex
  have hm : t < ∑ i ∈ s with i ≤ m, w i := Nat.find_spec hex
  have hl : (∑ i ∈ s with i < m, w i) ≤ t := by
    by_cases h : m = 0
    · simp [h, t]; positivity
    have hmin := Nat.find_min hex (show m - 1 < m by omega)
    have hpred : s.filter (· < m) = s.filter (· ≤ m - 1) := by
      ext i
      simp only [Finset.mem_filter]
      apply and_congr_right; intro _; omega
    rw [hpred]
    exact le_of_not_gt hmin
  have hmem : m ∈ s := by
    by_contra hn
    have heq : s.filter (· ≤ m) = s.filter (· < m) := by
      ext i
      simp only [Finset.mem_filter]
      have : i ∈ s → i ≠ m := by rintro hi rfl; contradiction
      grind
    rw [heq] at hm
    exact (not_lt.mpr hl) hm
  refine ⟨m,hmem,hl,?_⟩
  have hh := Finset.sum_filter_add_sum_filter_not s (· ≤ m) w
  simp only [not_le] at hh
  unfold t at hm
  linarith

lemma splitSum {G : Type*} [AddCommMonoid G] (s : Finset ℕ) {m : ℕ} (hm : m ∈ s)
    (f : ℕ → G) :
    ∑ i ∈ s, f i = ((∑ i ∈ s with i < m, f i) + (∑ i ∈ s with m < i, f i)) + f m := by
  have hr : (∑ i ∈ s, if i = m then f i else 0) = f m := by
    rw [Finset.sum_ite_eq', if_pos hm]
  conv => rhs; arg 2; rw [← hr]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all <;> omega

lemma small_power (a : ℝ) (ha : 0 < a) (ha2 : a < 2) :
    ∃ p : ℝ, 1 < p ∧ a ^ p < 2 := by
  have h : Continuous (fun p : ℝ => a ^ p) := Real.continuous_const_rpow ha.ne'
  have h' : ∀ᶠ p : ℝ in 𝓝[>] (1 : ℝ), a ^ p < 2 :=
    (h.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using ha2)))
  exact (eventually_mem_nhdsWithin.and h').exists

def Upper (F : Flag X) (p C : ℝ) :=
  ∀ (f : ℕ → X), (∀ i, f i ∈ F.E (i+2)) → (∀ i, f i ∈ F.K i) →
    ∀ s : Finset ℕ, ‖∑ i ∈ s, f i‖ ^ p ≤ C * ∑ i ∈ s, ‖f i‖ ^ p

-- For increments in E (i+2) intersect K i, sums strictly before and after
-- m lie in E (m+1) and K (m+1). The contraction c < 2 absorbs both halves.
-- Taking c < a with a^p < 2 leaves room for the single omitted increment.
set_option maxHeartbeats 800000 in
theorem separated_estimate [UniformConvexSpace X] (F : Flag X) :
    ∃ p C : ℝ, 1 < p ∧ 0 < C ∧ Upper F p C := by
  obtain ⟨c,hc,hc2,h⟩ := contract (X := X)
  obtain ⟨a,hca,ha2⟩ := exists_between hc2
  have ha := hc.trans hca
  obtain ⟨p,hp,h2⟩ := small_power a ha ha2
  have hp0 : 0 < p := by linarith
  let d := (a-c)⁻¹
  have hd : 0 < d := inv_pos.mpr (by linarith)
  have hd' : (a-c)*d = 1 := mul_inv_cancel₀ (by linarith)
  refine ⟨p,(a*d)^p,hp,by positivity,?_⟩
  intro f he hk s
  let w := fun i => ‖f i‖ ^ p
  have hw : ∀ i, 0 ≤ w i := fun i => Real.rpow_nonneg (norm_nonneg _) _
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hpos : 0 < ∑ i ∈ s, w i
    · obtain ⟨m,hm,hl,hr⟩ := median s w hpos
      let l := s.filter (· < m)
      let r := s.filter (m < ·)
      let t := (∑ i ∈ s, w i) ^ p⁻¹
      have ht : 0 < t := Real.rpow_pos_of_pos hpos _
      have htp : t ^ p = ∑ i ∈ s, w i := Real.rpow_inv_rpow hpos.le hp0.ne'
      have bound (b : Finset ℕ) (hb : b ⊂ s)
          (hle : (∑ i ∈ b, w i) ≤ (∑ i ∈ s, w i) / 2) :
          ‖∑ i ∈ b, f i‖ ≤ d*t := by
        apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0).mp
        apply (ih b hb).trans
        rw [Real.mul_rpow ha.le hd.le, Real.mul_rpow hd.le ht.le, htp]
        change a^p * d^p * (∑ i ∈ b, w i) ≤ _
        have hb0 := Finset.sum_nonneg (s := b) (fun i _ => hw i)
        have : a^p * (∑ i ∈ b, w i) ≤ ∑ i ∈ s, w i := by nlinarith
        rw [mul_comm (a ^ p), mul_assoc]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hbl := bound l ⟨Finset.filter_subset _ _, fun hh =>
        (lt_irrefl m) (Finset.mem_filter.mp (hh hm)).2⟩ hl
      have hbr := bound r ⟨Finset.filter_subset _ _, fun hh =>
        (lt_irrefl m) (Finset.mem_filter.mp (hh hm)).2⟩ hr
      have hl' : ∑ i ∈ l, f i ∈ F.E (m+1) := by
        apply Submodule.sum_mem
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        exact F.em (by omega : i+2 ≤ m+1) (he i)
      have hr' : ∑ i ∈ r, f i ∈ F.K (m+1) := by
        apply Submodule.sum_mem
        intro i hi
        exact F.km (Finset.mem_filter.mp hi).2 (hk i)
      have hsum := h _ _ _ hbl hbr (F.sep _ _ hl' _ hr')
      have hfm : ‖f m‖ ≤ t := by
        apply (Real.rpow_le_rpow_iff (norm_nonneg _) ht.le hp0).mp
        rw [htp]
        exact Finset.single_le_sum (f := w) (fun i _ => hw i) hm
      change _ ≤ (a * d) ^ p * (∑ i ∈ s, w i)
      rw [← htp, ← Real.mul_rpow (by positivity) ht.le, splitSum s hm f]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hp0.le
      exact (norm_add_le _ _).trans ((add_le_add hsum hfm).trans
        (by nlinarith [congrArg (fun z => z*t) hd']))
    · have hz : ∑ i ∈ s, f i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_contra hn
        have hi' : 0 < w i := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _
        exact hpos (hi'.trans_le (Finset.single_le_sum (f := w) (fun j _ => hw j) hi))
      rw [hz, norm_zero, Real.zero_rpow hp0.ne']
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hw i))


-- On the quotient sphere, translate a linear section by kernel vectors.
-- Compactness leaves finitely many translations, hence one finite range space.
lemma finite_lift (K : Submodule ℝ X) [IsClosed (K : Set X)] [FiniteDimensional ℝ (X ⧸ K)] :
    ∃ E : Submodule ℝ X, FiniteDimensional ℝ E ∧
      ∀ x : X, ∃ y ∈ E, x - y ∈ K ∧ ‖y‖ ≤ 4 * ‖x‖ := by
  classical
  obtain ⟨s,hs⟩ := Module.projective_lifting_property K.mkQ LinearMap.id K.mkQ_surjective
  have hsec : ∀ z, K.mkQ (s z) = z := fun z => LinearMap.congr_fun hs z
  let U := fun v : K => {z : X ⧸ K | ‖s z + (v : X)‖ < 4}
  have ho : ∀ v, IsOpen (U v) := fun v =>
    isOpen_lt ((s.continuous_of_finiteDimensional.add continuous_const).norm) continuous_const
  have hcov : Metric.sphere (0 : X ⧸ K) 1 ⊆ ⋃ v : K, U v := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    obtain ⟨x,hx,hxx⟩ := Submodule.Quotient.norm_mk_lt z (show (0 : ℝ) < 1 by norm_num)
    have hv : x - s z ∈ K := (Submodule.Quotient.eq K).mp (hx.trans (hsec z).symm)
    refine mem_iUnion.mpr ⟨⟨_,hv⟩, ?_⟩
    change ‖s z + (x - s z)‖ < 4
    rw [add_sub_cancel]
    linarith
  let := FiniteDimensional.proper_real (X ⧸ K)
  obtain ⟨t,ht⟩ := (isCompact_sphere (0 : X ⧸ K) 1).elim_finite_subcover U ho hcov
  let V := Submodule.span ℝ (Subtype.val '' (t : Set K))
  have : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (t.finite_toSet.image _)
  let E := LinearMap.range s ⊔ V
  refine ⟨E, inferInstance, ?_⟩
  intro x
  let z := K.mkQ x
  by_cases hz : z = 0
  · exact ⟨0, E.zero_mem, by rw [sub_zero]; exact (Submodule.Quotient.mk_eq_zero K).mp hz,
      by rw [norm_zero]; positivity⟩
  have hn := norm_pos_iff.mpr hz
  let a := ‖z‖⁻¹ • z
  have ha : a ∈ Metric.sphere 0 1 := by
    simp [a, norm_smul, hn.ne']
  obtain ⟨v,hv,hv'⟩ := mem_iUnion₂.mp (ht ha)
  refine ⟨‖z‖ • (s a + v.val), E.smul_mem _ (Submodule.add_mem_sup
    (LinearMap.mem_range_self s a) (Submodule.subset_span ⟨v,hv,rfl⟩)), ?_, ?_⟩
  · apply (Submodule.Quotient.eq K).mp
    change z = K.mkQ _
    have hzv : K.mkQ v.val = 0 := (Submodule.Quotient.mk_eq_zero K).mpr v.property
    rw [map_smul, map_add, hsec, hzv, add_zero, smul_inv_smul₀ hn.ne']
  · change ‖s a + v.val‖ < 4 at hv'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn]
    have hz' : ‖z‖ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le K x
    nlinarith

structure Stage (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  E : Submodule ℝ X
  K : Submodule ℝ X
  fd : FiniteDimensional ℝ E
  codim : FiniteDimensional ℝ (X ⧸ K)
  closed : IsClosed (K : Set X)
  sep : ∀ x ∈ E, ∀ y ∈ K, ‖x‖ ≤ 2 * ‖x - y‖

lemma stage_next (A : Stage X) (x₀ : X) :
    ∃ B : Stage X, A.E ≤ B.E ∧ B.K ≤ A.K ∧ x₀ ∈ B.E ∧
      ∀ x : X, ∃ y ∈ B.E, x - y ∈ A.K ∧ ‖y‖ ≤ 4 * ‖x‖ := by
  classical
  have := A.fd
  have := A.codim
  have : IsClosed (A.K : Set X) := A.closed
  obtain ⟨G,hG,h⟩ := finite_lift A.K
  let E := A.E ⊔ G ⊔ Submodule.span ℝ {x₀}
  have : FiniteDimensional ℝ E := by unfold E; infer_instance
  let := FiniteDimensional.proper_real E
  let D := {f : X →L[ℝ] ℝ // ‖f‖ = 1}
  let U := fun f : D => {x : E | 1 / 2 < f.val x.val}
  have ho : ∀ f, IsOpen (U f) := fun f =>
    isOpen_lt continuous_const (f.val.continuous.comp continuous_subtype_val)
  have hc : Metric.sphere (0 : E) 1 ⊆ ⋃ f, U f := by
    intro v hv
    rw [Metric.mem_sphere, dist_zero_right] at hv
    change ‖v.val‖ = 1 at hv
    obtain ⟨f,hf,hfv⟩ := exists_dual_vector ℝ v.val (by rw [hv]; norm_num)
    refine mem_iUnion.mpr ⟨⟨f,hf⟩, ?_⟩
    change 1 / 2 < f v.val
    rw [hfv,hv]
    norm_num
  obtain ⟨t,ht⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U ho hc
  let L := A.K.mkQL.prod (ContinuousLinearMap.pi fun i : t => i.val.val)
  let K := LinearMap.ker L.toLinearMap
  have hK : K ≤ A.K := by
    intro v hv
    change L v = 0 at hv
    exact (Submodule.Quotient.mk_eq_zero A.K).mp (congrArg Prod.fst hv)
  have hk : FiniteDimensional ℝ (X ⧸ K) :=
    FiniteDimensional.of_injective _ L.toLinearMap.quotKerEquivRange.injective
  have hsep : ∀ x ∈ E, ∀ y ∈ K, ‖x‖ ≤ 2 * ‖x-y‖ := by
    intro x hx y hy
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; positivity
    have hn := norm_pos_iff.mpr hx0
    have hball : ‖x‖⁻¹ • (⟨x,hx⟩ : E) ∈ Metric.sphere 0 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul]
      change ‖‖x‖⁻¹‖ * ‖x‖ = 1
      simp [hn.ne']
    obtain ⟨f,hf,hf'⟩ := mem_iUnion₂.mp (ht hball)
    change 1 / 2 < f.val (‖x‖⁻¹ • x) at hf'
    rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hn] at hf'
    change L y = 0 at hy
    have hz : f.val y = 0 := congrFun (congrArg Prod.snd hy) (⟨f,hf⟩ : t)
    have hb := f.val.le_opNorm (x-y)
    rw [map_sub,hz,sub_zero,f.property,one_mul, Real.norm_eq_abs] at hb
    linarith [le_abs_self (f.val x)]
  refine ⟨⟨E,K,inferInstance,hk,L.isClosed_ker,hsep⟩,le_sup_left.trans le_sup_left,hK,
    (le_sup_right : Submodule.span ℝ {x₀} ≤ E) (Submodule.subset_span (Set.mem_singleton x₀)),?_⟩
  intro x
  obtain ⟨y,hy,hxy,hy'⟩ := h x
  exact ⟨y, (le_sup_right.trans le_sup_left : G ≤ E) hy,hxy,hy'⟩

lemma exists_flag (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] : Nonempty (Flag X) := by
  classical
  let init : Stage X := ⟨⊥,⊤,inferInstance, by infer_instance,
    by simp, by intro x hx y hy; change x = 0 at hx; rw [hx, norm_zero]; positivity⟩
  let d := TopologicalSpace.denseSeq X
  let T : ℕ → Stage X := Nat.rec init (fun i A => (stage_next A (d i)).choose)
  have ht (i : ℕ) : (T i).E ≤ (T (i+1)).E ∧ (T (i+1)).K ≤ (T i).K ∧ d i ∈ (T (i+1)).E ∧
      ∀ x : X, ∃ y ∈ (T (i+1)).E, x - y ∈ (T i).K ∧ ‖y‖ ≤ 4 * ‖x‖ :=
    (stage_next (T i) (d i)).choose_spec
  refine ⟨⟨fun i => (T i).E, fun i => (T i).K, monotone_nat_of_le_succ (fun i => (ht i).1),
    antitone_nat_of_succ_le (fun i => (ht i).2.1),rfl,rfl,fun i => (T i).fd,
    fun i => (T i).closed, fun i => (T i).sep,fun i => (ht i).2.2.2,?_⟩⟩
  apply Dense.mono _ (TopologicalSpace.denseRange_denseSeq X)
  rintro _ ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨i+1,(ht i).2.2.1⟩

namespace Flag
variable (F : Flag X)
-- The i-th coordinate ignores both the old space and the distant tail.
def W (i : ℕ) := F.K (i+2) ⊔ F.E i
theorem isClosedW (i : ℕ) : IsClosed (F.W i : Set X) := by
  have := F.fd i
  exact Submodule.isClosed_sup_finiteDimensional _ _ (F.closed _)

theorem finiteW (i : ℕ) : FiniteDimensional ℝ (X ⧸ F.W i) := by
  have := F.fd (i+2+1)
  apply FiniteDimensional.of_surjective ((F.W i).mkQ.comp (F.E (i+2+1)).subtype)
  intro z
  obtain ⟨x,rfl⟩ := (F.W i).mkQ_surjective z
  obtain ⟨y,hy,hy',_⟩ := F.lift (i+2) x
  exact ⟨⟨y,hy⟩, ((Submodule.Quotient.eq (F.W i)).mpr
    ((le_sup_left : F.K (i+2) ≤ F.W i) hy')).symm⟩

def Q (i : ℕ) := (F.W i).mkQ
theorem qnorm (i : ℕ) (x : X) : ‖F.Q i x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le _ _

theorem qzero (i : ℕ) (x : X) (hx : x ∈ F.E i) : F.Q i x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_right : F.E i ≤ F.W i) hx)

-- Match x modulo K i and approximate it modulo K (i+2) with an error
-- controlled by its i-th quotient coordinate.
lemma localApprox (i : ℕ) (x : X) :
    ∃ y : X, y ∈ F.E (i+1) ∧ x - y ∈ F.K i ∧
      (i = 0 → y = 0) ∧ (x ∈ F.E i → y = x) ∧
      ∃ z : X, x - y - z ∈ F.K (i+2) ∧ ‖z‖ ≤ 10 * ‖F.Q i x‖ := by
  by_cases hx : x ∈ F.E i
  · refine ⟨x,F.em (Nat.le_succ _) hx, by simp, ?_,fun _ => rfl,0,by simp,?_⟩
    · intro h
      rw [h,F.e0] at hx
      exact hx
    · rw [norm_zero]; positivity
  have hi := F.isClosedW i
  have rep : ∃ v : X, x - v ∈ F.W i ∧ ‖v‖ ≤ 2 * ‖F.Q i x‖ := by
    by_cases hq : F.Q i x = 0
    · exact ⟨0, (Submodule.Quotient.eq _).mp (by simpa [Q, Submodule.mkQ_apply] using hq),
        by rw [norm_zero]; positivity⟩
    obtain ⟨v,hv,hv'⟩ := Submodule.Quotient.norm_mk_lt (F.Q i x) (norm_pos_iff.mpr hq)
    exact ⟨v,(Submodule.Quotient.eq _).mp hv.symm,by linarith⟩
  obtain ⟨v,hv,hv'⟩ := rep
  obtain ⟨k,hk,e,he,heq⟩ := Submodule.mem_sup.mp hv
  have haux : ∃ u ∈ F.E (i+1), v - u ∈ F.K i ∧ ‖u‖ ≤ 4 * ‖v‖ ∧ (i = 0 → u = 0) := by
    by_cases h : i = 0
    · exact ⟨0,by simp,by rw [h,F.k0]; trivial, by rw [norm_zero]; positivity, fun _ => rfl⟩
    obtain ⟨u,hu,hu',hu''⟩ := F.lift i v
    exact ⟨u,hu,hu',hu'',fun hi => (h hi).elim⟩
  obtain ⟨u,hu,hu',hub,hu0⟩ := haux
  refine ⟨e+u,Submodule.add_mem _ (F.em (Nat.le_succ _) he) hu, ?_,?_,
    fun h => (hx h).elim,v-u,?_,(norm_sub_le _ _).trans (by linarith)⟩
  · rw [show x - (e + u) = k + (v - u) by rw [← sub_eq_iff_eq_add.mpr heq.symm]; abel]
    exact Submodule.add_mem _ (F.km (by omega : i ≤ i+2) hk) hu'
  · intro h
    rw [h,F.e0] at he
    rw [hu0 h,add_zero]
    exact he
  · convert hk using 1
    rw [← sub_eq_iff_eq_add.mpr heq.symm]
    abel

lemma add_pow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b)^p ≤ 2^p * (a^p + b^p) := by
  have hs : a+b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  refine (Real.rpow_le_rpow (by positivity) hs hp).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total a b with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

-- Successive differences telescope to x. The two neighboring quotient
-- coordinates control each difference because K (i+2) separates E (i+2).
set_option maxHeartbeats 800000 in
theorem lower {p C : ℝ} (hp : 0 < p) (hC : 0 < C) (hu : Upper F p C)
    (x : X) (N : ℕ) (hx : x ∈ F.E N) :
    ‖x‖^p ≤ C * (20^p * 2^p) * 2 * ∑ i ∈ Finset.range (N+1), ‖F.Q i x‖^p := by
  choose y hy hk h0 hlast z hz hb using (fun i => F.localApprox i x)
  let f := fun i => y (i+1) - y i
  have he (i : ℕ) : f i ∈ F.E (i+2) :=
    Submodule.sub_mem _ (hy _) (F.em (Nat.le_succ _) (hy i))
  have hd (i : ℕ) : f i ∈ F.K i := by
    rw [show f i = x - y i - (x - y (i+1)) by unfold f; abel]
    exact Submodule.sub_mem _ (hk i) (F.km (Nat.le_succ _) (hk (i+1)))
  have hsum := hu f he hd (Finset.range N)
  have eq : ∑ i ∈ Finset.range N, f i = x := by
    unfold f
    rw [Finset.sum_range_sub y, hlast N hx,h0 0 rfl,sub_zero]
  rw [eq] at hsum
  let w := fun i => ‖F.Q i x‖^p
  have hw (i : ℕ) : 0 ≤ w i := by unfold w; positivity
  have hstep (i : ℕ) : ‖f i‖^p ≤ 20^p * 2^p * (w i + w (i+1)) := by
    have hh := F.sep _ _ (he i) _ ((F.K (i+2)).sub_mem (hz i)
        (F.km (Nat.le_succ (i+2)) (hz (i+1))))
    rw [show f i - (x - y i - z i - (x - y (i+1) - z (i+1))) = z i - z (i+1) by
        unfold f; abel] at hh
    have hh' : ‖f i‖ ≤ 20 * (‖F.Q i x‖ + ‖F.Q (i+1) x‖) := by
      linarith [norm_sub_le (z i) (z (i+1)), hb i, hb (i+1)]
    refine (Real.rpow_le_rpow (norm_nonneg _) hh' hp.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_pow (norm_nonneg _) (norm_nonneg _) hp.le) (by positivity)
  apply hsum.trans
  rw [mul_assoc C, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  refine (Finset.sum_le_sum (fun i _ => hstep i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc (20^p * 2^p) 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := Finset.sum_range_succ w N
  have h2 := Finset.sum_range_succ' w N
  change _ ≤ 2 * ∑ i ∈ Finset.range (N+1), w i
  linarith [hw N, hw 0]
end Flag

-- A quantitative version of uniform convexity which adds over p-sums.
def Gap (p η d : ℝ) (Y : Type*) [NormedAddCommGroup Y] :=
  ∀ x y : Y, ‖x+y‖^p + d * ‖x-y‖^p ≤
    (2^p / 2 + d*η) * (‖x‖^p + ‖y‖^p)

-- After scaling the larger norm to one, compactness for the smaller norm
-- gives a positive gap even when the norms of the two vectors differ.
lemma scalar_gap {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b) (hb2 : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (min (1+t) b)^p + c ≤ 2^p / 2 * (1+t^p) := by
  have hp0 : 0 < p := by linarith
  let g := fun t : ℝ => 2^p / 2 * (1+t^p) - (min (1+t) b)^p
  have gc : Continuous g := by unfold g; fun_prop (disch := positivity)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    gc.continuousOn
  refine ⟨g t,?_,fun s hs => by have : g t ≤ g s := hm hs; unfold g at *; linarith⟩
  apply sub_pos.mpr
  have ht0 := ht.1
  rcases eq_or_ne t 1 with h|h
  · rw [h, Real.one_rpow, show (1 : ℝ)+1 = 2 by norm_num, min_eq_right hb2.le]
    linarith [Real.rpow_lt_rpow hb hb2 hp0]
  have hlt := (strictConvexOn_rpow hp).2 (show (1 : ℝ) ∈ Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1))
    (show t ∈ Ici 0 from ht0) (Ne.symm h) (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hlt
  rw [show (1:ℝ)/2*1+1/2*t = (1+t)/2 by ring,
    Real.div_rpow (by positivity) (by norm_num), div_lt_iff₀ (by positivity)] at hlt
  apply lt_of_le_of_lt (Real.rpow_le_rpow (le_min (by positivity) hb)
    (min_le_left (1+t) b) hp0.le)
  linarith

lemma scalar_avg {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    (1+t)^p ≤ 2^p / 2 * (1+t^p) := by
  have hl := (strictConvexOn_rpow hp).convexOn.2 (show (1 : ℝ) ∈ Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1))
    (show t ∈ Ici 0 from ht) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hl
  rw [show (1:ℝ)/2*1+1/2*t = (1+t)/2 by ring,
    Real.div_rpow (by positivity) (by norm_num), div_le_iff₀ (by positivity)] at hl
  linarith

lemma gap_unit (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X]
    {p η : ℝ} (hp : 1 < p) (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : X, ‖x‖ = 1 → ‖y‖ ≤ 1 →
      ‖x+y‖^p + d * ‖x-y‖^p ≤ (2^p/2+d*η)*(1+‖y‖^p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨δ,hδ,h⟩ := exists_forall_closed_ball_dist_add_le_two_sub X
    (Real.rpow_pos_of_pos he p⁻¹)
  let b := max 0 (2-δ)
  obtain ⟨c,hc,hg⟩ := scalar_gap hp (show 0 ≤ b from le_max_left _ _)
    (by unfold b; exact max_lt (by norm_num) (by linarith))
  let d := c / 2^p
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro x y hx hy
  have hall : ‖x+y‖ ≤ 1 + ‖y‖ := (norm_add_le _ _).trans (by rw [hx])
  rw [add_mul]
  by_cases hs : ‖x-y‖^p ≤ η
  · refine add_le_add ((Real.rpow_le_rpow (norm_nonneg _) hall hp0.le).trans
      (scalar_avg hp (norm_nonneg _))) ?_
    exact (mul_le_mul_of_nonneg_left hs hd.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hsep : η ^ p⁻¹ ≤ ‖x-y‖ :=
    (Real.rpow_inv_le_iff_of_pos he.le (norm_nonneg _) hp0).mpr (le_of_not_ge hs)
  have hb : ‖x+y‖ ≤ b := (h hx.le hy hsep).trans (le_max_right _ _)
  have h1 := Real.rpow_le_rpow (norm_nonneg _) (le_min hall hb) hp0.le
  have h2 := Real.rpow_le_rpow (norm_nonneg _)
      ((norm_sub_le x y).trans (by linarith : ‖x‖ + ‖y‖ ≤ 2)) hp0.le
  have h3 : d * ‖x-y‖^p ≤ c := by
    apply (mul_le_mul_of_nonneg_left h2 hd.le).trans
    exact (div_mul_cancel₀ c (by positivity : (2:ℝ)^p ≠ 0)).le
  exact ((add_le_add h1 h3).trans (hg _ ⟨norm_nonneg _,hy⟩)).trans
    (le_add_of_nonneg_right (by positivity))

lemma gap_exists (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X]
    {p η : ℝ} (hp : 1 < p) (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ Gap p η d X := by
  have hp0 : 0 < p := by linarith
  obtain ⟨d,hd,h⟩ := gap_unit X hp he
  have aux (x y : X) (hxy : ‖y‖ ≤ ‖x‖) :
      ‖x+y‖^p+d*‖x-y‖^p ≤ (2^p/2+d*η)*(‖x‖^p+‖y‖^p) := by
    by_cases hx : x = 0
    · rw [hx, norm_zero] at hxy
      have hy : y = 0 := norm_le_zero_iff.mp hxy
      simp [hx, hy, Real.zero_rpow hp0.ne']
    have hn := norm_pos_iff.mpr hx
    have ha (v : X) : ‖‖x‖⁻¹ • v‖ = ‖v‖ / ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
    have hh := h (‖x‖⁻¹ • x) (‖x‖⁻¹ • y) (by rw [ha,div_self hn.ne'])
      (by rw [ha, div_le_iff₀ hn, one_mul]; assumption)
    rw [← smul_add, ← smul_sub, ha, ha, ha, Real.div_rpow (norm_nonneg _) hn.le,
        Real.div_rpow (norm_nonneg _) hn.le, Real.div_rpow (norm_nonneg _) hn.le] at hh
    have hd' : 0 < ‖x‖^p := by positivity
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hd'] at hh
    apply hh.trans
    rw [mul_assoc, add_mul 1, one_mul, div_mul_cancel₀ _ hd'.ne']
  refine ⟨d,hd,fun x y => ?_⟩
  rcases le_total ‖y‖ ‖x‖ with hh|hh
  · exact aux x y hh
  · rw [add_comm x y,norm_sub_rev, add_comm (‖x‖^p)]
    exact aux y x hh


omit [NormedSpace ℝ X] in
lemma gap_uniform {p : ℝ} (hp : 0 < p)
    (h : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ Gap p η d X) : UniformConvexSpace X := by
  constructor
  intro ε hε
  have he : 0 < ε^p := by positivity
  obtain ⟨d,hd,hg⟩ := h (ε^p/4) (by positivity)
  let t := max 0 (2^p - d * ε^p / 2)
  have ht : 0 ≤ t := le_max_left _ _
  have hu : t < 2^p := max_lt (by positivity) (by nlinarith)
  have hlt : t ^ p⁻¹ < 2 := by
    have h' := Real.rpow_lt_rpow ht hu (by positivity : 0 < p⁻¹)
    rwa [Real.rpow_rpow_inv (by norm_num) hp.ne'] at h'
  refine ⟨2 - t^p⁻¹,sub_pos.mpr hlt,?_⟩
  intro x hx y hy hxy
  rw [sub_sub_cancel]
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) ht hp).mpr
  have hh := hg x y
  rw [hx,hy,Real.one_rpow] at hh
  apply le_trans _ (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hxy hp.le) hd.le]

-- Lift both vectors with arbitrarily small excess in their norms.
lemma gap_quotient {p η d : ℝ} (hp : 0 < p) (he : 0 < η) (hd : 0 < d)
    (h : Gap p η d X) (S : Submodule ℝ X) [IsClosed (S : Set X)] : Gap p η d (X ⧸ S) := by
  intro x y
  let f := fun t : ℝ => (2^p/2 + d*η)*((‖x‖+t)^p+(‖y‖+t)^p)
  have hc : Continuous f := by unfold f; fun_prop (disch := positivity)
  suffices ‖x+y‖^p + d*‖x-y‖^p ≤ f 0 by simpa [f]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨u,hu,hu'⟩ := Submodule.Quotient.norm_mk_lt x (show 0 < t from ht)
  obtain ⟨v,hv,hv'⟩ := Submodule.Quotient.norm_mk_lt y (show 0 < t from ht)
  have ha : ‖x+y‖ ≤ ‖u+v‖ := by
    rw [← hu,← hv,← Submodule.mkQ_apply,← Submodule.mkQ_apply,← map_add]
    exact Submodule.Quotient.norm_mk_le _ _
  have hb : ‖x-y‖ ≤ ‖u-v‖ := by
    rw [← hu,← hv,← Submodule.mkQ_apply,← Submodule.mkQ_apply,← map_sub]
    exact Submodule.Quotient.norm_mk_le _ _
  exact (add_le_add (Real.rpow_le_rpow (norm_nonneg _) ha hp.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hb hp.le) hd.le)).trans
    ((h u v).trans (mul_le_mul_of_nonneg_left (add_le_add
      (Real.rpow_le_rpow (norm_nonneg _) hu'.le hp.le)
      (Real.rpow_le_rpow (norm_nonneg _) hv'.le hp.le)) (by positivity)))

open scoped ENNReal
lemma gap_lp {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) {η d : ℝ}
    (hg : ∀ i, Gap p.toReal η d (V i)) : Gap p.toReal η d (lp V p) := by
  intro x y
  exact hasSum_le (fun i => hg i (x i) (y i))
    ((lp.hasSum_norm hp (x+y)).add ((lp.hasSum_norm hp (x-y)).mul_left d))
    (((lp.hasSum_norm hp x).add (lp.hasSum_norm hp y)).mul_left _)

lemma prod_pow {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) (v : WithLp p (A × B)) :
    ‖v‖^p.toReal = ‖v.fst‖^p.toReal + ‖v.snd‖^p.toReal := by
  rw [WithLp.prod_norm_eq_add hp, one_div, Real.rpow_inv_rpow (by positivity) hp.ne']

lemma gap_prod {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal) {η d : ℝ}
    (ha : Gap p.toReal η d A) (hb : Gap p.toReal η d B) :
    Gap p.toReal η d (WithLp p (A × B)) := by
  intro x y
  simp only [prod_pow hp, WithLp.add_fst, WithLp.add_snd,WithLp.sub_fst,WithLp.sub_snd]
  linarith [ha x.fst y.fst, hb x.snd y.snd]

-- At each fork, the norm to the p-th power is the norm of the total to the
-- p-th power plus a^p times the sum of the two descendant costs.
structure Weights (p : ℝ≥0∞) where
  gt : 1 < p.toReal
  a : ℝ
  D : ℝ
  B : ℝ
  a0 : 0 < a
  d0 : 0 < D
  big : 1+D ≤ B
  rate : 2*a^p.toReal/2^p.toReal < 1
  split : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (1+D)*(x+y)^p.toReal ≤
    a^p.toReal*((B-1)*x^p.toReal+D*y^p.toReal)

lemma weights_exist {p : ℝ≥0∞} (hp : 1 < p.toReal) : Nonempty (Weights p) := by
  let q := p.toReal
  have hq : 0 < q := lt_trans zero_lt_one hp
  have h2 : 2 < (2 : ℝ)^q := by
    simpa using (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hp)
  obtain ⟨A,hA,hA'⟩ := exists_between (show (1 : ℝ) < 2^q/2 by linarith)
  have hA0 : 0 < A := by linarith
  let a := A^q⁻¹
  have ha : a^q = A := Real.rpow_inv_rpow hA0.le hq.ne'
  let D := 2/(A-1)
  have hD : 0 < D := div_pos (by norm_num) (by linarith)
  have hdiv : D*(A-1) = 2 := div_mul_cancel₀ _ (by linarith)
  have he : ∃ t : ℝ, 0 < t ∧ (1+D)*(t+1)^q < A*D := by
    have hc : Continuous (fun t : ℝ => (1+D)*(t+1)^q) := by fun_prop (disch := positivity)
    have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), (1+D)*(t+1)^q < A*D :=
      hc.continuousWithinAt.tendsto.eventually
        (gt_mem_nhds (by simp only [zero_add, Real.one_rpow, mul_one]; linarith))
    exact (eventually_mem_nhdsWithin.and ht).exists
  obtain ⟨t,ht,ht'⟩ := he
  let B := 1 + D + (1+D)*(1+t⁻¹)^q/A
  have hB : 1+D ≤ B := le_add_of_nonneg_right (by positivity)
  have hb : 0 ≤ B-1 := by linarith
  have hb' : (1+D)*(1+t⁻¹)^q ≤ A*(B-1) := by
    unfold B
    rw [show 1+D+(1+D)*(1+t⁻¹)^q/A-1 = D+(1+D)*(1+t⁻¹)^q/A by ring,
      mul_add, mul_div_cancel₀ _ hA0.ne']
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨⟨hp,a,D,B,by unfold a; positivity,hD,hB,?_,?_⟩⟩
  · change 2*a^q/2^q < 1
    rw [ha,div_lt_iff₀ (by positivity)]
    linarith
  intro x y hx hy
  change (1+D)*(x+y)^q ≤ a^q*((B-1)*x^q+D*y^q)
  rw [ha,mul_add]
  rcases le_total x (t*y) with h|h
  · have h1 : x+y ≤ (t+1)*y := by linarith
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 hq.le)
      (by positivity : 0 ≤ 1+D)).trans ?_
    rw [Real.mul_rpow (by positivity) hy, ← mul_assoc, ← mul_assoc A D]
    exact (mul_le_mul_of_nonneg_right ht'.le (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  · have h1 : x+y ≤ (1+t⁻¹)*x := by
      rw [add_mul,one_mul,← div_eq_inv_mul]
      exact add_le_add_right ((le_div_iff₀ ht).mpr (by linarith)) _
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 hq.le)
      (by positivity : 0 ≤ 1+D)).trans ?_
    rw [Real.mul_rpow (by positivity) hx, ← mul_assoc, ← mul_assoc A (B-1)]
    exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))

-- Ordered finite bases, with the prefix projection left purely algebraic.
structure Row (V : Type u) [AddCommGroup V] [Module ℝ V] where
  n : ℕ
  pos : 0 < n
  e : ℕ → V
  c : ℕ → V →ₗ[ℝ] ℝ
  bi : ∀ i j, i < n → j < n → c i (e j) = if i = j then 1 else 0
  total : ∀ v, ∑ i ∈ Finset.range n, (c i v) • e i = v

namespace Row
variable {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def cut (R : Row V) (k : ℕ) : V →ₗ[ℝ] V :=
  ∑ i ∈ Finset.range k, (R.c i).smulRight (R.e i)

lemma apply_cut (R : Row V) (k : ℕ) (v : V) :
    R.cut k v = ∑ i ∈ Finset.range k, (R.c i v) • R.e i := by
  simp [cut, LinearMap.sum_apply]

lemma cut_end (R : Row V) (v : V) : R.cut R.n v = v := by
  rw [apply_cut, R.total]

variable (L : Row V) (R : Row W)
def vec (i : ℕ) : V × W :=
  if i < L.n then (L.e i,0) else (0,R.e (i-L.n))

def coef (i : ℕ) : V × W →ₗ[ℝ] ℝ :=
  if i < L.n then (L.c i).comp (LinearMap.fst ℝ _ _) else
    (R.c (i-L.n)).comp (LinearMap.snd ℝ _ _)

lemma cut_left (k : ℕ) (hk : k ≤ L.n) (v : V × W) :
    (∑ i ∈ Finset.range k, (coef L R i v) • vec L R i) = (L.cut k v.1,0) := by
  rw [apply_cut]
  apply Prod.ext
  · simp only [Prod.fst_sum,Prod.smul_fst]
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_range.mp hi).trans_le hk
    simp [coef,vec,h]
  · simp only [Prod.snd_sum,Prod.smul_snd]
    apply Finset.sum_eq_zero
    intro i hi
    have h := (Finset.mem_range.mp hi).trans_le hk
    simp [vec,h]

lemma cut_right (k : ℕ) (v : V × W) :
    (∑ i ∈ Finset.range (L.n+k), (coef L R i v) • vec L R i) = (v.1,R.cut k v.2) := by
  rw [Finset.sum_range_add,cut_left L R _ le_rfl,L.cut_end,apply_cut]
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,coef,vec]

def join : Row (V × W) where
  n := L.n + R.n
  pos := by have := L.pos; omega
  e := vec L R
  c := coef L R
  bi := by
    intro i j hi hj
    by_cases h1 : i < L.n
    · by_cases h2 : j < L.n
      · simp only [coef, vec, if_pos h1, if_pos h2, LinearMap.comp_apply,
          LinearMap.fst_apply, L.bi i j h1 h2]
      · simp [coef,vec,h1,h2,show i ≠ j by omega]
    · by_cases h2 : j < L.n
      · simp [coef,vec,h1,h2,show i ≠ j by omega]
      · simp only [coef,vec, if_neg h1,if_neg h2,LinearMap.comp_apply,LinearMap.snd_apply,
          R.bi (i-L.n) (j-L.n) (by omega) (by omega), show i-L.n = j-L.n ↔ i=j by omega]
  total := by intro v; rw [cut_right L R,R.cut_end]

lemma join_left (k : ℕ) (hk : k ≤ L.n) (v : V × W) :
    (L.join R).cut k v = (L.cut k v.1,0) := by rw [apply_cut]; exact cut_left L R k hk v

lemma join_right (k : ℕ) (v : V × W) :
    (L.join R).cut (L.n+k) v = (v.1,R.cut k v.2) := by rw [apply_cut]; exact cut_right L R k v

end Row

variable {p : ℝ≥0∞} {Q : Type u} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

lemma Weights.qpos (w : Weights p) : 0 < p.toReal := zero_lt_one.trans w.gt
lemma Weights.bone (w : Weights p) : 1 ≤ w.B :=
  (le_add_of_nonneg_right w.d0.le).trans w.big

-- The total map S goes back to Q. The extra term for the total of
-- a prefix pays for the single branch through which a cut passes.
structure Packet (w : Weights p) (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  V : Type u
  [gr : NormedAddCommGroup V]
  [sp : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  row : Row V
  S : V →ₗ[ℝ] Q
  small : ∀ v, ‖S v‖ ≤ ‖v‖
  good : ∀ η d, Gap p.toReal η d Q → Gap p.toReal η d ℝ → Gap p.toReal η d V
  pref : ∀ k, k ≤ row.n → ∀ v,
    ‖row.cut k v‖^p.toReal + w.D * ‖S (row.cut k v)‖^p.toReal ≤ w.B * ‖v‖^p.toReal

namespace Packet

variable {w : Weights p}
instance instGroup (P : Packet w Q) : NormedAddCommGroup P.V := P.gr
instance instSpace (P : Packet w Q) : NormedSpace ℝ P.V := P.sp
instance instFD (P : Packet w Q) : FiniteDimensional ℝ P.V := P.fd

lemma singleton (w : Weights p) (x : Q) :
    ∃ P : Packet w Q, x ∈ LinearMap.range P.S := by
  let R : Row (ULift.{u} ℝ) :=
    { n := 1
      pos := by decide
      e := fun _ => ULift.up 1
      c := fun _ => ULift.moduleEquiv.toLinearMap
      bi := by
        intro i j hi hj
        rw [if_pos (by omega : i = j)]
        rfl
      total := by
        intro v
        rw [Finset.sum_range_one]
        apply ULift.ext
        change v.down * 1 = v.down
        rw [mul_one] }
  let t := ‖x‖ + 1
  have ht : 0 < t := by unfold t; positivity
  let S : ULift.{u} ℝ →ₗ[ℝ] Q := ULift.moduleEquiv.toLinearMap.smulRight (t⁻¹ • x)
  have hS (v : ULift.{u} ℝ) : ‖S v‖ ≤ ‖v‖ := by
    change ‖v.down • t⁻¹ • x‖ ≤ ‖v‖
    rw [norm_smul, norm_smul,ULift.norm_down,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < t⁻¹)]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [← div_eq_inv_mul,div_le_iff₀ ht,one_mul]
    unfold t
    linarith
  have hg : ∀ η d, Gap p.toReal η d Q → Gap p.toReal η d ℝ → Gap p.toReal η d (ULift.{u} ℝ) :=
    fun _ _ _ h x y => h x.down y.down
  have hcut : ∀ k, k ≤ R.n → ∀ v, ‖R.cut k v‖^p.toReal +
      w.D * ‖S (R.cut k v)‖^p.toReal ≤ w.B * ‖v‖^p.toReal := by
    intro k hk v
    have hp := w.qpos
    have hD := w.d0
    have hB := w.bone
    rcases (show k = 0 ∨ k = R.n by change k ≤ 1 at hk; change k = 0 ∨ k = 1; omega) with h|h
    · rw [h,Row.apply_cut]
      simp [Real.zero_rpow hp.ne']
      exact mul_nonneg (zero_le_one.trans hB) (by positivity)
    rw [h,Row.cut_end]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hS v) hp.le) hD.le)).trans ?_
    simpa [add_mul] using mul_le_mul_of_nonneg_right w.big
      (show 0 ≤ ‖v‖^p.toReal by positivity)
  refine ⟨{ V := ULift.{u} ℝ, row := R, S := S, small := hS, good := hg, pref := hcut },?_⟩
  exact ⟨ULift.up t,show t • t⁻¹ • x = x from smul_inv_smul₀ ht.ne' _⟩

lemma induced_packet {V Y : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : Row V) (S : V →ₗ[ℝ] Q)
    (J : V →ₗ[ℝ] Y) (hj : Function.Injective J)
    (hs : ∀ v, ‖S v‖ ≤ ‖J v‖)
    (hg : ∀ η d, Gap p.toReal η d Q → Gap p.toReal η d ℝ → Gap p.toReal η d Y)
    (hc : ∀ k, k ≤ R.n → ∀ v,
      ‖J (R.cut k v)‖^p.toReal + w.D * ‖S (R.cut k v)‖^p.toReal ≤ w.B * ‖J v‖^p.toReal) :
    ∃ P : Packet w Q, ∃ L : V →ₗ[ℝ] P.V, ∀ v, P.S (L v) = S v ∧ ‖L v‖ = ‖J v‖ := by
  let := NormedAddCommGroup.induced V Y J hj
  let := NormedSpace.induced ℝ V Y J
  have hV : ∀ η d, Gap p.toReal η d Q → Gap p.toReal η d ℝ → Gap p.toReal η d V := by
    intro η d hq hr x y
    have h := hg η d hq hr (J x) (J y)
    rw [← map_add,← map_sub] at h
    exact h
  exact ⟨{ V := V, row := R, S := S, small := hs, good := hV, pref := hc },
    LinearMap.id, fun _ => ⟨rfl,rfl⟩⟩

-- On a cut in the right child the whole left child has been read.
-- The split inequality charges this child once and uses the inductive
-- estimate on the right child. A cut in the left child uses the zero case.
set_option maxHeartbeats 800000 in
lemma fork_bound (U V : Packet w Q) {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : U.V × V.V →ₗ[ℝ] Q) (J : U.V × V.V →ₗ[ℝ] Y)
    (hs : ∀ z, S z = U.S z.1 + V.S z.2)
    (hj : ∀ z, ‖J z‖^p.toReal = ‖S z‖^p.toReal +
      w.a^p.toReal * (‖z.1‖^p.toReal + ‖z.2‖^p.toReal)) :
    ∀ k, k ≤ (U.row.join V.row).n → ∀ z,
    ‖J ((U.row.join V.row).cut k z)‖^p.toReal +
      w.D * ‖S ((U.row.join V.row).cut k z)‖^p.toReal ≤ w.B * ‖J z‖^p.toReal := by
  intro k hk z
  have hp := w.qpos
  have hd := w.d0
  have ha := w.a0
  have hb : 0 < w.B := zero_lt_one.trans_le w.bone
  rw [hj,hj z]
  have hZ : 0 ≤ w.B*‖S z‖^p.toReal := by positivity
  by_cases h : k ≤ U.row.n
  · rw [Row.join_left _ _ _ h, hs (U.row.cut k z.1,0)]
    simp only [map_zero,add_zero,norm_zero,Real.zero_rpow hp.ne']
    have h1 := w.split 0 ‖U.S (U.row.cut k z.1)‖ le_rfl (norm_nonneg _)
    simp only [zero_add,Real.zero_rpow hp.ne',mul_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left (U.pref k h z.1)
      (show 0 ≤ w.a^p.toReal by positivity)
    linarith only [h1,h2,hZ,show 0 ≤ w.a^p.toReal*w.B*‖z.2‖^p.toReal by positivity]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    have hm := Nat.le_of_add_le_add_left (show U.row.n+m ≤ U.row.n+V.row.n from hk)
    rw [Row.join_right,hs (z.1,V.row.cut m z.2)]
    let v := V.row.cut m z.2
    have h1 := w.split ‖z.1‖ ‖V.S v‖ (norm_nonneg _) (norm_nonneg _)
    have hnorm := (norm_add_le (U.S z.1) (V.S v)).trans
      (add_le_add (U.small z.1) le_rfl)
    have h2 := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hnorm hp.le)
      (by positivity : 0 ≤ 1+w.D)).trans h1
    have h3 := mul_le_mul_of_nonneg_left (V.pref m hm z.2)
      (show 0 ≤ w.a^p.toReal by positivity)
    dsimp only [v] at h2 ⊢
    linarith only [h2,h3,hZ]

variable [Fact (1 ≤ p)]

lemma fork (U V : Packet w Q) :
    ∃ P : Packet w Q, ∃ L : U.V × V.V →ₗ[ℝ] P.V, ∀ z,
      P.S (L z) = U.S z.1 + V.S z.2 ∧
      ‖L z‖^p.toReal = ‖U.S z.1 + V.S z.2‖^p.toReal +
        w.a^p.toReal * (‖z.1‖^p.toReal + ‖z.2‖^p.toReal) := by
  let S := U.S.coprod V.S
  let Y := WithLp p (Q × WithLp p (U.V × V.V))
  let J : U.V × V.V →ₗ[ℝ] Y :=
    (WithLp.linearEquiv p ℝ _).symm.toLinearMap.comp
      (S.prod (w.a • (WithLp.linearEquiv p ℝ _).symm.toLinearMap))
  have hs (z : U.V × V.V) : S z = U.S z.1 + V.S z.2 := rfl
  have hi : Function.Injective J := by
    intro x y h
    have h' : w.a • (WithLp.toLp p x) = w.a • (WithLp.toLp p y) :=
      congrArg (fun z : Y => z.snd) h
    exact WithLp.toLp_injective p (smul_right_injective _ w.a0.ne' h')
  have hp := w.qpos
  have ha := w.a0
  have hj (z : U.V × V.V) : ‖J z‖^p.toReal = ‖S z‖^p.toReal +
      w.a^p.toReal * (‖z.1‖^p.toReal + ‖z.2‖^p.toReal) := by
    rw [prod_pow hp]
    change ‖S z‖^p.toReal + ‖w.a • WithLp.toLp p z‖^p.toReal = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, Real.mul_rpow ha.le
      (norm_nonneg _), prod_pow hp]
    rfl
  have hsmall (z) : ‖S z‖ ≤ ‖J z‖ := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
    rw [hj]
    exact le_add_of_nonneg_right (by positivity)
  have hg : ∀ η d, Gap p.toReal η d Q → Gap p.toReal η d ℝ → Gap p.toReal η d Y :=
    fun η d hq hr => gap_prod hp hq (gap_prod hp (U.good η d hq hr) (V.good η d hq hr))
  obtain ⟨P,L,hL⟩ := induced_packet (U.row.join V.row) S J hi hsmall hg
    (fork_bound U V S J hs hj)
  exact ⟨P,L,fun z => ⟨(hL z).1, by rw [(hL z).2,hj,hs]⟩⟩

lemma contains_finite (w : Weights p) (s : Finset Q) :
    ∃ P : Packet w Q, ∀ x ∈ s, x ∈ LinearMap.range P.S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨P,_⟩ := singleton w (0 : Q)
    exact ⟨P,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨U,hu⟩ := singleton w x
    obtain ⟨V,hv⟩ := ih
    obtain ⟨P,L,hl⟩ := fork U V
    refine ⟨P,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy'
    · obtain ⟨u,hu⟩ := hu
      exact ⟨L (u,0), by rw [(hl _).1]; simp [hu]⟩
    · obtain ⟨v,hv⟩ := hv y hy'
      exact ⟨L (0,v), by rw [(hl _).1]; simp [hv]⟩

lemma covers (w : Weights p) (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] :
    ∃ P : Packet w Q, ∃ J : Q →ₗ[ℝ] P.V, ∀ x, P.S (J x) = x := by
  classical
  let b := Module.finBasis ℝ Q
  obtain ⟨P,hP⟩ := contains_finite w (Finset.univ.image b)
  have hr : LinearMap.range P.S = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hP _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  obtain ⟨J,hJ⟩ := P.S.exists_rightInverse_of_surjective hr
  exact ⟨P,J,fun x => LinearMap.congr_fun hJ x⟩

def rateVal (w : Weights p) := 2*w.a^p.toReal/2^p.toReal
def level (w : Weights p) := (1-rateVal w)⁻¹

omit [Fact (1 ≤ p)] in
lemma rate_pos (w : Weights p) : 0 < rateVal w := by
  have := w.a0
  unfold rateVal
  positivity

omit [Fact (1 ≤ p)] in
lemma level_pos (w : Weights p) : 0 < level w :=
  inv_pos.mpr (sub_pos.mpr w.rate)

-- Repeatedly place half a section in each of two identical children.
-- The old cost contracts by 2*a^p/2^p. Thus the cost of the starting
-- finite-dimensional section can be absorbed regardless of its size.
lemma grow (P : Packet w Q) (J : Q →ₗ[ℝ] P.V) (hj : ∀ x, P.S (J x) = x)
    (K : ℝ) (hb : ∀ x, ‖J x‖^p.toReal ≤ K*‖x‖^p.toReal) (n : ℕ) :
    ∃ U : Packet w Q, ∃ L : Q →ₗ[ℝ] U.V, ∀ x, U.S (L x) = x ∧
      ‖L x‖^p.toReal ≤ (level w + rateVal w ^ n * K)*‖x‖^p.toReal := by
  induction n with
  | zero =>
    refine ⟨P,J,fun x => ⟨hj x,(hb x).trans ?_⟩⟩
    rw [pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (level_pos w).le) (by positivity)
  | succ n ih =>
    obtain ⟨U,L,hl⟩ := ih
    obtain ⟨V,I,hi⟩ := fork U U
    let A := (2 : ℝ)⁻¹ • L
    refine ⟨V,I.comp (A.prod A),?_⟩
    intro x
    have hax : U.S (A x) + U.S (A x) = x := by
      change U.S ((2:ℝ)⁻¹ • L x) + U.S ((2:ℝ)⁻¹ • L x) = x
      rw [map_smul,(hl x).1,← add_smul,show (2:ℝ)⁻¹+2⁻¹ = 1 by norm_num,one_smul]
    have hpow : ‖A x‖^p.toReal = ‖L x‖^p.toReal / 2^p.toReal := by
      change ‖(2:ℝ)⁻¹ • L x‖^p.toReal = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),
        ← div_eq_inv_mul, Real.div_rpow (norm_nonneg _) (by norm_num)]
    change V.S (I (A x,A x)) = x ∧ ‖I (A x,A x)‖^p.toReal ≤ _
    rw [(hi _).1, (hi _).2]
    simp only [hax,hpow,true_and]
    have hlo : (1-rateVal w)*level w = 1 :=
      mul_inv_cancel₀ (sub_pos.mpr w.rate).ne'
    calc
      _ = ‖x‖^p.toReal + rateVal w * ‖L x‖^p.toReal := by unfold rateVal; ring
      _ ≤ ‖x‖^p.toReal + rateVal w * ((level w+rateVal w^n*K)*‖x‖^p.toReal) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hl x).2 (rate_pos w).le)
      _ = _ := by rw [pow_succ]; linear_combination -(‖x‖^p.toReal) * hlo

def scale (w : Weights p) := (level w + 1) ^ p.toReal⁻¹
omit [Fact (1 ≤ p)] in
lemma scale_pos (w : Weights p) : 0 < scale w := by
  have := level_pos w
  unfold scale
  positivity

lemma extension (w : Weights p) (Q : Type u) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] :
    ∃ P : Packet w Q, ∃ J : Q →ₗ[ℝ] P.V, ∀ x, P.S (J x) = x ∧ ‖J x‖ ≤ scale w * ‖x‖ := by
  obtain ⟨P,J,hj⟩ := covers w Q
  let K := ‖LinearMap.toContinuousLinearMap J‖^p.toReal
  have hp := w.qpos
  have hb (x : Q) : ‖J x‖^p.toReal ≤ K * ‖x‖^p.toReal := by
    have hh := Real.rpow_le_rpow (norm_nonneg _)
      ((LinearMap.toContinuousLinearMap J).le_opNorm x) hp.le
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hh
    exact hh
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_pos w).le w.rate).mul_const K
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨U,L,hl⟩ := grow P J hj K hb n
  refine ⟨U,L,fun x => ⟨(hl x).1,?_⟩⟩
  have ha := scale_pos w
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp).mp
  apply (hl x).2.trans
  rw [Real.mul_rpow ha.le (norm_nonneg _),scale, Real.rpow_inv_rpow
    (add_nonneg (level_pos w).le zero_le_one) hp.ne']
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hn.le) (by positivity)

end Packet

end ConvexHost
namespace ConvexHost
universe u
open scoped ENNReal

variable {V : ℕ → Type u} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

-- Concatenation in the original order. A prefix consists of whole rows
-- followed by a uniformly bounded projection of one vanishing coordinate.
namespace OrderRows

variable (R : ∀ i, Row (V i))
def start (i : ℕ) := ∑ j ∈ Finset.range i, (R j).n
lemma start_zero : start R 0 = 0 := by simp [start]
lemma start_step (i : ℕ) : start R (i+1) = start R i + (R i).n :=
  Finset.sum_range_succ _ _
lemma strict : StrictMono (start R) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start_step]
  exact Nat.lt_add_of_pos_right (R i).pos

lemma idx_exists (n : ℕ) : ∃ i, start R i ≤ n ∧ n < start R (i+1) := by
  have hx : ∃ i, n < start R (i+1) := ⟨n, (Nat.lt_succ_self n).trans_le ((strict R).id_le _)⟩
  refine ⟨Nat.find hx,?_,Nat.find_spec hx⟩
  by_cases h : Nat.find hx = 0
  · rw [h,start_zero]; omega
  have hl := Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hx)] at hl
  exact le_of_not_gt hl

def idx (n : ℕ) := (idx_exists R n).choose
def off (n : ℕ) := n - start R (idx R n)
lemma idx_le (n : ℕ) : start R (idx R n) ≤ n := (idx_exists R n).choose_spec.1
lemma idx_lt (n : ℕ) : n < start R (idx R n + 1) := (idx_exists R n).choose_spec.2
lemma off_lt (n : ℕ) : off R n < (R (idx R n)).n := by
  have h := idx_lt R n
  rw [start_step] at h
  have := idx_le R n
  unfold off
  omega
lemma repr_idx (n : ℕ) : start R (idx R n) + off R n = n :=
  Nat.add_sub_of_le (idx_le R n)
lemma idx_eq (i k : ℕ) (hk : k < (R i).n) : idx R (start R i + k) = i := by
  let n := start R i + k
  have hlo := idx_le R n
  have hhi := idx_lt R n
  have hl : start R i < start R (idx R n+1) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hhi
  have hr : start R (idx R n) < start R (i+1) := by
    rw [start_step]
    exact lt_of_le_of_lt hlo (Nat.add_lt_add_left hk _)
  have a := (strict R).lt_iff_lt.mp hl
  have b := (strict R).lt_iff_lt.mp hr
  change idx R n = i
  omega
lemma idx_tendsto : Tendsto (idx R) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (start R i)] with n hn
  have : i < idx R n + 1 := (strict R).lt_iff_lt.mp (hn.trans_lt (idx_lt R n))
  omega

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : ∀ i, V i →L[ℝ] Y) (C : ∀ i, Y →L[ℝ] V i)

def vec (n : ℕ) : Y := B (idx R n) ((R (idx R n)).e (off R n))
variable [∀ i, FiniteDimensional ℝ (V i)]
def fn (n : ℕ) : Y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((R (idx R n)).c (off R n))).comp (C (idx R n))

omit [∀ i, FiniteDimensional ℝ (V i)] in
lemma vec_eq (i k : ℕ) (hk : k < (R i).n) :
    vec R B (start R i+k) = B i ((R i).e k) := by
  simp only [vec,off,idx_eq R i k hk,Nat.add_sub_cancel_left]
  rw [idx_eq R i k hk]

lemma fn_eq (i k : ℕ) (hk : k < (R i).n) (y : Y) :
    fn R C (start R i+k) y = (R i).c k (C i y) := by
  simp only [fn,off,idx_eq R i k hk,Nat.add_sub_cancel_left]
  change (R (idx R (start R i + k))).c k (C (idx R (start R i + k)) y) = _
  rw [idx_eq R i k hk]

lemma in_block (i k : ℕ) (hk : k ≤ (R i).n) (y : Y) :
    (∑ j ∈ Finset.range k, fn R C (start R i+j) y • vec R B (start R i+j)) =
      B i ((R i).cut k (C i y)) := by
  rw [Row.apply_cut,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have ha := (Finset.mem_range.mp hj).trans_le hk
  rw [fn_eq R C i j ha,vec_eq R B i j ha,map_smul]

lemma end_block (i : ℕ) (y : Y) :
    (∑ j ∈ Finset.range (start R i), fn R C j y • vec R B j) =
      ∑ j ∈ Finset.range i, B j (C j y) := by
  induction i with
  | zero => simp [start_zero]
  | succ i ih =>
    rw [start_step,Finset.sum_range_add,ih,Finset.sum_range_succ,in_block R B C i _ le_rfl,
      Row.apply_cut,(R i).total]

lemma sum_eq (n : ℕ) (y : Y) :
    (∑ j ∈ Finset.range n, fn R C j y • vec R B j) =
      (∑ j ∈ Finset.range (idx R n), B j (C j y)) +
      B (idx R n) ((R (idx R n)).cut (off R n) (C (idx R n) y)) := by
  conv => lhs; rw [← repr_idx R n]
  rw [Finset.sum_range_add,end_block R B C, in_block R B C _ _ (off_lt R n).le]

lemma toBasis
    (hB : ∀ i v, ‖B i v‖ ≤ ‖v‖)
    (hcut : ∃ K : ℝ, ∀ i k, k ≤ (R i).n → ∀ v, ‖(R i).cut k v‖ ≤ K * ‖v‖)
    (hdiag : ∀ i v, C i (B i v) = v)
    (hoff : ∀ i j, i ≠ j → ∀ v, C i (B j v) = 0)
    (hseq : ∀ y, Tendsto (fun n => ∑ i ∈ Finset.range n, B i (C i y)) atTop (𝓝 y))
    (hnull : ∀ y, Tendsto (fun i => ‖C i y‖) atTop (𝓝 0)) :
    Nonempty (SchauderBasis ℝ Y) := by
  refine ⟨{ basis := vec R B, coord := fn R C, ortho := ?_, expansion := ?_ }⟩
  · intro m n
    simp only [Pi.single_apply]
    let i := idx R m
    let j := idx R n
    let a := off R m
    let b := off R n
    have hmi : start R i + a = m := repr_idx R _
    have hnj : start R j + b = n := repr_idx R _
    have ha : a < (R i).n := off_lt R m
    have hb : b < (R j).n := off_lt R n
    conv => lhs; rw [← hmi,← hnj]
    rw [fn_eq R C i a ha,vec_eq R B j b hb]
    by_cases h : i = j
    · rw [h] at ha hmi ⊢
      rw [hdiag,(R j).bi a b ha hb]
      split_ifs <;> first | rfl | omega
    · rw [hoff i j h,map_zero,if_neg]
      intro hmn
      exact h (congrArg (idx R) hmn)
  · intro y
    obtain ⟨K,hK⟩ := hcut
    have ht := ((hnull y).comp (idx_tendsto R)).const_mul K
    rw [mul_zero] at ht
    have ht' : Tendsto (fun n => B (idx R n) ((R (idx R n)).cut (off R n)
        (C (idx R n) y))) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ ht
      exact fun n => (hB _ _).trans (hK _ _ (off_lt R n).le _)
    have h := ((hseq y).comp (idx_tendsto R)).add ht'
    rw [add_zero] at h
    rw [HasSum,SummationFilter.conditional_filter_eq_map_range,tendsto_map'_iff]
    exact h.congr (fun n => (sum_eq R B C n y).symm)
end OrderRows

end ConvexHost
namespace ConvexHost
universe u
open scoped ENNReal

abbrev Ambient (X : Type u) (V : ℕ → Type u) [∀ i, NormedAddCommGroup (V i)]
    (p : ℝ≥0∞) := WithLp p (X × lp V p)

-- A is bounded coordinate by coordinate. Summability of the whole sequence
-- is only needed on D, where all but finitely many coordinates vanish.
structure Chart (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : ℕ → Type u) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  hp : 0 < p.toReal
  D : Submodule ℝ X
  dense : Dense (D : Set X)
  A : ∀ i, X →L[ℝ] V i
  L : ℝ
  pos : 0 < L
  bound : ∀ i x, ‖A i x‖ ≤ L * ‖x‖
  terminal : ∀ x ∈ D, ∃ n, ∀ i ≥ n, A i x = 0
  matchUp : ∀ n x, ∃ y ∈ D, ‖y‖ ≤ 4 * ‖x‖ ∧ (∀ i, i+2 ≤ n → A i x = A i y) ∧
    (∀ i, n < i → A i y = 0)
  lower : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ D, ∀ v : lp V p,
    (∀ i, v i + A i x = 0) → ‖x‖ ≤ M * ‖v‖

namespace Chart
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : ℕ → Type u} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Chart X V p)

def raw (i : ℕ) : Ambient X V p →L[ℝ] V i :=
  (lp.evalCLM ℝ V p i).comp (WithLp.sndL p ℝ X (lp V p)) +
    (T.A i).comp (WithLp.fstL p ℝ X (lp V p))

lemma raw_apply (i : ℕ) (z : Ambient X V p) : T.raw i z = z.snd i + T.A i z.fst := rfl

-- Identify the copy of x in the first summand with its coordinates in
-- the second summand. The continuous coordinate maps vanish on the relation
-- and therefore also on its closure.
def relation : Submodule ℝ (Ambient X V p) where
  carrier := {z | z.fst ∈ T.D ∧ ∀ i, T.raw i z = 0}
  add_mem' := by
    intro x y hx hy
    exact ⟨T.D.add_mem hx.1 hy.1,fun i => by rw [map_add,hx.2 i,hy.2 i,zero_add]⟩
  zero_mem' := ⟨T.D.zero_mem,fun i => map_zero _⟩
  smul_mem' := by
    intro a x hx
    exact ⟨T.D.smul_mem a hx.1,fun i => by rw [map_smul,hx.2 i,smul_zero]⟩

def closedRel := T.relation.topologicalClosure
instance relClosed : IsClosed (T.closedRel : Set (Ambient X V p)) :=
  T.relation.isClosed_topologicalClosure

abbrev Y := Ambient X V p ⧸ T.closedRel

def C (i : ℕ) : T.Y →L[ℝ] V i :=
  T.closedRel.liftQL (T.raw i) (T.relation.topologicalClosure_minimal
    (fun _ hz => hz.2 i) (T.raw i).isClosed_ker)

lemma c_apply (i : ℕ) (z : Ambient X V p) :
    T.C i (T.closedRel.mkQ z) = z.snd i + T.A i z.fst := rfl

def left : X →L[ℝ] T.Y :=
  T.closedRel.mkQL.comp (LinearMap.mkContinuous
    ((WithLp.linearEquiv p ℝ _).symm.toLinearMap.comp
      (LinearMap.inl ℝ X (lp V p))) 1 (by
        intro x
        rw [one_mul]
        exact (WithLp.norm_toLp_fst p X (lp V p) x).le))

def right : lp V p →L[ℝ] T.Y :=
  T.closedRel.mkQL.comp (LinearMap.mkContinuous
    ((WithLp.linearEquiv p ℝ _).symm.toLinearMap.comp
      (LinearMap.inr ℝ X (lp V p))) 1 (by
        intro v
        rw [one_mul]
        exact (WithLp.norm_toLp_snd p X (lp V p) v).le))

lemma left_eq (x : X) : T.left x = T.closedRel.mkQ (WithLp.toLp p (x,0)) := rfl
lemma right_eq (v : lp V p) : T.right v = T.closedRel.mkQ (WithLp.toLp p (0,v)) := rfl
lemma left_bound (x : X) : ‖T.left x‖ ≤ ‖x‖ :=
  (Submodule.Quotient.norm_mk_le T.closedRel (WithLp.toLp p (x,0))).trans
    (WithLp.norm_toLp_fst p X (lp V p) x).le
lemma right_bound (v : lp V p) : ‖T.right v‖ ≤ ‖v‖ :=
  (Submodule.Quotient.norm_mk_le T.closedRel (WithLp.toLp p (0,v))).trans
    (WithLp.norm_toLp_snd p X (lp V p) v).le

def B (i : ℕ) : V i →L[ℝ] T.Y := T.right.comp (lp.singleContinuousLinearMap ℝ V p i)

lemma B_eq (i : ℕ) (v : V i) : T.B i v = T.right (lp.single p i v) := rfl
lemma B_bound (i : ℕ) (v : V i) : ‖T.B i v‖ ≤ ‖v‖ :=
  (T.right_bound (lp.single p i v)).trans
    (lp.norm_single (ENNReal.toReal_pos_iff.mp T.hp).1 i v).le

lemma cleft (i : ℕ) (x : X) : T.C i (T.left x) = T.A i x := by
  rw [T.left_eq,T.c_apply]
  change 0 + T.A i x = _
  simp
lemma cright (i : ℕ) (v : lp V p) : T.C i (T.right v) = v i := by
  rw [T.right_eq,T.c_apply]
  change v i + T.A i 0 = _
  simp

lemma diag (i : ℕ) (v : V i) : T.C i (T.B i v) = v := by
  rw [T.B_eq,T.cright,lp.single_apply_self]

lemma off (i j : ℕ) (h : i ≠ j) (v : V j) : T.C i (T.B j v) = 0 := by
  rw [T.B_eq,T.cright,lp.single_apply_ne _ _ _ h]

lemma decode (y : T.Y) : ∃ x v, y = T.left x + T.right v := by
  obtain ⟨z,rfl⟩ := T.closedRel.mkQ_surjective y
  refine ⟨z.fst,z.snd,?_⟩
  rw [T.left_eq,T.right_eq,← map_add,← WithLp.toLp_add]
  simp [Prod.mk_add_mk]
  rfl

-- On the closed relation the first component is bounded by the second.
-- Apply this to the difference of two representatives of the image of x.
lemma inverse_bound : ∃ K : NNReal, AntilipschitzWith K T.left := by
  obtain ⟨M,hM,hl⟩ := T.lower
  have hrel : ∀ z ∈ T.closedRel, ‖z.fst‖ ≤ M * ‖z.snd‖ := by
    have hc : IsClosed {z : Ambient X V p | ‖z.fst‖ ≤ M * ‖z.snd‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro z hz
    change z ∈ closure (T.relation : Set _) at hz
    exact closure_minimal (s := (T.relation : Set _))
      (fun {v} hv => hl _ hv.1 v.snd hv.2) hc hz
  refine ⟨⟨(1+M)*2,by positivity⟩,T.left.antilipschitz_of_bound ?_⟩
  intro x
  change ‖x‖ ≤ (1+M)*2*‖T.left x‖
  have hb (z : Ambient X V p) (hz : T.closedRel.mkQ z = T.left x) :
      ‖x‖ ≤ (1+M)*‖z‖ := by
    have hh := hrel _ ((Submodule.Quotient.eq T.closedRel).mp hz.symm)
    change ‖x - z.fst‖ ≤ M * ‖0 - z.snd‖ at hh
    rw [zero_sub,norm_neg] at hh
    have ht := norm_sub_norm_le x z.fst
    linarith [WithLp.norm_fst_le X z, mul_le_mul_of_nonneg_left
      (WithLp.norm_snd_le X z) hM.le]
  by_cases hx : T.left x = 0
  · have hh := hb 0 (by rw [map_zero,hx])
    simpa [hx] using hh
  obtain ⟨z,hz,hz'⟩ := Submodule.Quotient.norm_mk_lt (T.left x) (norm_pos_iff.mpr hx)
  apply (hb z hz).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def sumA (n : ℕ) : X →L[ℝ] T.Y := ∑ i ∈ Finset.range n, (T.B i).comp (T.A i)

lemma sumA_apply (n : ℕ) (x : X) :
    T.sumA n x = ∑ i ∈ Finset.range n, T.B i (T.A i x) := by
  simp [sumA]

lemma sumA_step (n : ℕ) (x : X) :
    T.sumA (n+1) x = T.sumA n x + T.B n (T.A n x) := by
  rw [T.sumA_apply,Finset.sum_range_succ,T.sumA_apply]

lemma exact_sum {x : X} (hx : x ∈ T.D) {n : ℕ} (hn : ∀ i ≥ n, T.A i x = 0) :
    T.sumA n x = T.left x := by
  let v := ∑ i ∈ Finset.range n, lp.single (E := V) p i (T.A i x)
  have he (j : ℕ) : v j = T.A j x := by
    unfold v
    rw [lp.coeFn_sum,Finset.sum_apply]
    by_cases hj : j < n
    · rw [Finset.sum_eq_single j, lp.single_apply_self]
      · intro i _ hi
        exact lp.single_apply_ne _ _ _ (Ne.symm hi)
      · intro h
        exact False.elim (h (Finset.mem_range.mpr hj))
    · rw [hn j (le_of_not_gt hj)]
      apply Finset.sum_eq_zero
      intro i hi
      exact lp.single_apply_ne _ _ _ (fun hh => hj (hh.symm ▸ Finset.mem_range.mp hi))
  have hv : T.sumA n x = T.right v := by
    unfold v
    rw [T.sumA_apply,map_sum]
    rfl
  rw [hv,T.right_eq,T.left_eq]
  symm
  apply (Submodule.Quotient.eq _).mpr
  apply T.relation.le_topologicalClosure
  refine ⟨?_,fun i => ?_⟩
  · change x - 0 ∈ T.D
    simpa using hx
  · rw [map_sub]
    change 0 + T.A i x - (v i + T.A i 0) = 0
    rw [he,map_zero,zero_add,add_zero,sub_self]

-- Replace x by a bounded lift y agreeing on all rows before n.
-- The expansion of y terminates after two further rows.
lemma sumA_bound (n : ℕ) (x : X) : ‖T.sumA n x‖ ≤ (4 + 9*T.L)*‖x‖ := by
  have hl := T.pos
  cases n with
  | zero => rw [T.sumA_apply,Finset.range_zero,Finset.sum_empty,norm_zero]; positivity
  | succ n =>
    obtain ⟨y,hy,hb,he,ht⟩ := T.matchUp (n+1) x
    have heq : T.sumA n x = T.sumA n y := by
      rw [T.sumA_apply,T.sumA_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [he i (by have := Finset.mem_range.mp hi; omega)]
    have hh := T.exact_sum hy (n := n+2) (fun i hi => ht i hi)
    rw [T.sumA_step,T.sumA_step] at hh
    have hr : T.sumA (n+1) x = T.left y - T.B (n+1) (T.A (n+1) y) -
        T.B n (T.A n y) + T.B n (T.A n x) := by
      rw [T.sumA_step,heq,← hh,add_sub_cancel_right,add_sub_cancel_right]
    rw [hr]
    have hba (i : ℕ) (z : X) : ‖T.B i (T.A i z)‖ ≤ T.L * ‖z‖ :=
      (T.B_bound _ _).trans (T.bound _ _)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) (hba _ _)).trans ?_
    refine (add_le_add (add_le_add (norm_sub_le _ _) (hba _ _)) le_rfl).trans ?_
    linarith [T.left_bound y,hba (n+1) y, mul_le_mul_of_nonneg_left hb hl.le]

lemma sumA_tendsto (x : X) : Tendsto (fun n => T.sumA n x) atTop (𝓝 (T.left x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL := T.pos
  have hp : 0 < 5 + 9*T.L := by positivity
  obtain ⟨y,hy,he⟩ := T.dense.exists_dist_lt x (div_pos hε hp)
  obtain ⟨N,hN⟩ := T.terminal y hy
  rw [dist_eq_norm,lt_div_iff₀ hp] at he
  filter_upwards [eventually_ge_atTop N] with n hn
  have hy' := T.exact_sum hy (n := n) (fun i hi => hN i (hn.trans hi))
  rw [dist_eq_norm, show T.sumA n x - T.left x = T.sumA n (x-y) - T.left (x-y) by
    rw [map_sub,map_sub,hy']; abel]
  exact (norm_sub_le _ _).trans_lt (by linarith [T.sumA_bound n (x-y),T.left_bound (x-y)])

lemma seq_tendsto (y : T.Y) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, T.B i (T.C i y)) atTop (𝓝 y) := by
  obtain ⟨x,v,rfl⟩ := T.decode y
  have ht := (T.right.continuous.tendsto v).comp
    (lp.hasSum_single (ENNReal.toReal_pos_iff.mp T.hp).2.ne v).tendsto_sum_nat
  refine ((T.sumA_tendsto x).add ht).congr ?_
  intro n
  simp only [Function.comp_apply,T.sumA_apply,map_sum,map_add,T.cleft,T.cright,
    Finset.sum_add_distrib,T.B_eq,lp.single_add]

lemma normC_tendsto (y : T.Y) :
    Tendsto (fun i => ‖T.C i y‖) atTop (𝓝 0) := by
  obtain ⟨x,v,rfl⟩ := T.decode y
  have hv : Tendsto (fun i => ‖v i‖) atTop (𝓝 0) := by
    have h := (lp.hasSum_single (ENNReal.toReal_pos_iff.mp T.hp).2.ne v).summable.tendsto_atTop_zero
    simpa only [norm_zero,lp.norm_single (ENNReal.toReal_pos_iff.mp T.hp).1] using h.norm
  have hx : Tendsto (fun i => ‖T.A i x‖) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun a ha => Eventually.of_forall (fun i => ha.trans_le (norm_nonneg _)),?_⟩
    intro ε hε
    obtain ⟨z,hz,he⟩ := T.dense.exists_dist_lt x (div_pos hε T.pos)
    obtain ⟨N,hN⟩ := T.terminal z hz
    rw [dist_eq_norm,lt_div_iff₀ T.pos,mul_comm] at he
    filter_upwards [eventually_ge_atTop N] with i hi
    have hh := T.bound i (x-z)
    rw [map_sub,hN i hi,sub_zero] at hh
    exact hh.trans_lt he
  have ht := hx.add hv
  rw [add_zero] at ht
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro i
  rw [map_add,T.cleft,T.cright]
  exact norm_add_le _ _
end Chart

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

-- A line in a nonzero X inherits its convexity inequality. For the zero
-- space use the inequality from the scalar field to cover the extra rows.
lemma gap_both (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [UniformConvexSpace X]
    {p η : ℝ} (hp : 1 < p) (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ Gap p η d X ∧ Gap p η d ℝ := by
  rcases subsingleton_or_nontrivial X with hs|hs
  · obtain ⟨d,hd,h⟩ := gap_exists ℝ hp he
    refine ⟨d,hd,?_,h⟩
    intro x y
    simp [Subsingleton.elim x 0,Subsingleton.elim y 0,Real.zero_rpow
      (show p ≠ 0 by linarith)]
  obtain ⟨d,hd,h⟩ := gap_exists X hp he
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hx]
  refine ⟨d,hd,h,?_⟩
  intro a b
  simpa only [← add_smul,← sub_smul,norm_smul,hv,mul_one] using h (a • v) (b • v)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : ℕ → Type u}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

lemma chart_uniform [UniformConvexSpace X] (T : Chart X V p) (hp : 1 < p.toReal)
    (hg : ∀ η d : ℝ, 0 < η → 0 < d → Gap p.toReal η d X → Gap p.toReal η d ℝ →
      ∀ i, Gap p.toReal η d (V i)) : UniformConvexSpace T.Y := by
  apply gap_uniform T.hp
  intro η he
  obtain ⟨d,hd,hx,hr⟩ := gap_both X hp he
  exact ⟨d,hd,gap_quotient T.hp he hd
    (gap_prod T.hp hx (gap_lp T.hp (hg η d he hd hx hr))) T.closedRel⟩

lemma chart_basis [∀ i, FiniteDimensional ℝ (V i)] (T : Chart X V p)
    (R : ∀ i, Row (V i)) (hcut : ∃ K : ℝ, ∀ i k, k ≤ (R i).n →
      ∀ v, ‖(R i).cut k v‖ ≤ K * ‖v‖) : Nonempty (SchauderBasis ℝ T.Y) :=
  OrderRows.toBasis R T.B T.C T.B_bound hcut T.diag T.off T.seq_tendsto T.normC_tendsto

-- Factor each quotient map through the section of a finite packet.
-- Its total map recovers the quotient coordinate contractively.
set_option maxHeartbeats 1600000 in
lemma realize [CompleteSpace X] [UniformConvexSpace X] (F : Flag X)
    (w : Weights p) {C : ℝ} (hc : 0 < C) (hu : Upper F p.toReal C) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      CompleteSpace Y ∧ UniformConvexSpace Y ∧ Nonempty (SchauderBasis ℝ Y) ∧
      ∃ (f : X →L[ℝ] Y) (K : NNReal), AntilipschitzWith K f := by
  classical
  have hp := w.qpos
  have hW : ∀ i, IsClosed (F.W i : Set X) := F.isClosedW
  have hfin : ∀ i, FiniteDimensional ℝ (X ⧸ F.W i) := F.finiteW
  choose P J h using fun i => Packet.extension w (X ⧸ F.W i)
  let E := fun i => (P i).V
  let A : ∀ i, X →L[ℝ] E i := fun i =>
    (LinearMap.toContinuousLinearMap (J i)).comp (F.W i).mkQL
  have ha (i : ℕ) (x : X) : A i x = J i (F.Q i x) := rfl
  have hz (i : ℕ) (x : X) (hx : x ∈ F.E i) : A i x = 0 := by
    rw [ha,F.qzero i x hx,map_zero]
  have hL := Packet.scale_pos w
  have hab (i : ℕ) (x : X) : ‖A i x‖ ≤ Packet.scale w * ‖x‖ := by
    rw [ha]
    exact (h i _).2.trans (mul_le_mul_of_nonneg_left (F.qnorm i x) hL.le)
  let D := ⨆ i, F.E i
  have hd (x : X) : x ∈ D ↔ ∃ i, x ∈ F.E i :=
    Submodule.mem_iSup_of_directed _ F.em.directed_le
  have hdens : Dense (D : Set X) := by
    apply Dense.mono _ F.dense
    intro x hx
    exact (hd x).mpr (mem_iUnion.mp hx)
  have hterm (x : X) (hx : x ∈ D) : ∃ n, ∀ i ≥ n, A i x = 0 := by
    obtain ⟨n,hn⟩ := (hd x).mp hx
    exact ⟨n,fun i hi => hz i x (F.em hi hn)⟩
  have hmatch (n : ℕ) (x : X) : ∃ y ∈ D, ‖y‖ ≤ 4 * ‖x‖ ∧
      (∀ i, i+2 ≤ n → A i x = A i y) ∧ (∀ i, n < i → A i y = 0) := by
    obtain ⟨y,hy,hky,hby⟩ := F.lift n x
    refine ⟨y,(hd y).mpr ⟨_,hy⟩,hby,?_,fun i hi => hz i y (F.em hi hy)⟩
    intro i hi
    rw [ha,ha]
    exact congrArg (J i) ((Submodule.Quotient.eq (F.W i)).mpr
      ((le_sup_left : F.K (i+2) ≤ F.W i) (F.km hi hky)))
  let M := C * (20^p.toReal * 2^p.toReal) * 2
  have hm : 0 < M := by unfold M; positivity
  have hlow (x : X) (hx : x ∈ D) (v : lp E p) (hv : ∀ i, v i + A i x = 0) :
      ‖x‖ ≤ M^p.toReal⁻¹ * ‖v‖ := by
    obtain ⟨n,hn⟩ := (hd x).mp hx
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp).mp
    rw [Real.mul_rpow (by positivity) (norm_nonneg _),Real.rpow_inv_rpow hm.le hp.ne']
    refine (F.lower hp hc hu x n hn).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (lp.sum_rpow_le_norm_rpow hp v (Finset.range (n+1)))) hm.le)
    apply Finset.sum_le_sum
    intro i _
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    have he : v i = -A i x := eq_neg_of_add_eq_zero_left (hv i)
    rw [he,norm_neg,ha]
    exact ((congrArg norm (h i (F.Q i x)).1).symm.le).trans ((P i).small _)
  let T : Chart X E p :=
    { hp := hp
      D := D
      dense := hdens
      A := A
      L := Packet.scale w
      pos := hL
      bound := hab
      terminal := hterm
      matchUp := hmatch
      lower := ⟨M^p.toReal⁻¹, by positivity, hlow⟩ }
  let R : ∀ i, Row (E i) := fun i => (P i).row
  have hcut : ∃ K : ℝ, ∀ i k, k ≤ (R i).n → ∀ v, ‖(R i).cut k v‖ ≤ K * ‖v‖ := by
    refine ⟨w.B^p.toReal⁻¹,fun i k hk v => ?_⟩
    have hb : 0 < w.B := zero_lt_one.trans_le w.bone
    have hd0 := w.d0
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp).mp
    rw [Real.mul_rpow (by positivity) (norm_nonneg _),Real.rpow_inv_rpow hb.le hp.ne']
    exact (le_add_of_nonneg_right (mul_nonneg hd0.le (Real.rpow_nonneg (norm_nonneg _) _))).trans
      ((P i).pref k hk v)
  have huc : UniformConvexSpace T.Y := by
    apply chart_uniform T w.gt
    intro η d hη hd' hx hr i
    exact (P i).good η d (gap_quotient hp hη hd' hx (F.W i)) hr
  have hb := chart_basis T R hcut
  obtain ⟨K,hK⟩ := T.inverse_bound
  have hcomplete : ∀ i, CompleteSpace (E i) := fun i => FiniteDimensional.complete ℝ (E i)
  exact ⟨T.Y,inferInstance,inferInstance,inferInstance,huc,hb,T.left,K,hK⟩

end ConvexHost
end

open ConvexHost in
theorem OMA.solution : type_of% @OMA.S_mo_204361.main := by
  intro X _ _ _ _ _
  obtain ⟨F⟩ := exists_flag X
  obtain ⟨q,C,hq,hC,h⟩ := separated_estimate F
  let p := ENNReal.ofReal q
  have he : p.toReal = q := ENNReal.toReal_ofReal (by linarith)
  have : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have hp : 1 < p.toReal := he.symm ▸ hq
  obtain ⟨w⟩ := weights_exist hp
  exact realize F w hC (by rw [he]; exact h)
