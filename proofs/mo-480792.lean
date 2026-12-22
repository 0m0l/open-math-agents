import OMAStatements.S_mo_480792
open CategoryTheory OMA.S_mo_480792 InnerProductSpace
open scoped Classical
noncomputable section
namespace OMA_Helpers
universe u
abbrev V (I : Type u) := lp (fun _ : I => ℂ) 2
abbrev B (I : Type u) := V I →L[ℂ] V I
variable {I J : Type u}
def d (i : I) : V I := lp.single 2 i 1

lemma coord (i : I) (x : V I) : inner ℂ (d i) x = x i := by
  simp [d, lp.inner_single_left]

lemma dn (i : I) : ‖d i‖ = 1 := by
  simp [d, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

lemma don : Orthonormal ℂ (d (I := I)) := by
  refine ⟨dn, fun i j h => ?_⟩
  change inner ℂ (d i) (d j) = 0
  rw [coord]
  simp [d, lp.single_apply, h]

lemma supp (x : V I) : (Function.support x).Countable := by
  have h := (lp.summable_inner (𝕜 := ℂ) x x).countable_support
  exact h.mono (by intro i; simp [Function.mem_support])

lemma orth {x y : V I} (h : ∀ i, x i ≠ 0 → y i = 0) : inner ℂ x y = 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) x y).unique ?_
  apply hasSum_zero.congr_fun
  intro i
  by_cases hi : x i = 0
  · simp [hi]
  · simp [h i hi]

lemma realize {x y : ℕ → V I} (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ∃ T : B I, ∀ n, T (x n) = y n ∧ star T (y n) = x n := by
  let U := hx.orthogonalFamily.linearIsometry.toContinuousLinearMap
  let W := hy.orthogonalFamily.linearIsometry.toContinuousLinearMap
  have hu (n : ℕ) : U (d n) = x n := by
    simp [U, d, OrthogonalFamily.linearIsometry_apply_single]
  have hw (n : ℕ) : W (d n) = y n := by
    simp [W, d, OrthogonalFamily.linearIsometry_apply_single]
  refine ⟨W.comp (ContinuousLinearMap.adjoint U), fun n => ?_⟩
  rw [← hu, ← hw, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  simp only [ContinuousLinearMap.comp_apply]
  have au : ContinuousLinearMap.adjoint U (U (d n)) = d n :=
    DFunLike.congr_fun hx.orthogonalFamily.linearIsometry.adjoint_comp_self (d n)
  have aw : ContinuousLinearMap.adjoint W (W (d n)) = d n :=
    DFunLike.congr_fun hy.orthogonalFamily.linearIsometry.adjoint_comp_self (d n)
  rw [au, aw]
  exact ⟨rfl,rfl⟩

-- At each step avoid the supports of the rows meeting the current image.
lemma spread (L : V I →L[ℂ] V J) (hl : ∀ i, ‖L (d i)‖ ≤ 1)
    (s : Set I) (hs : ¬ s.Countable) (n : ℕ) :
    ∃ x : V I, ‖x‖ ^ 2 = (n : ℝ) ∧ Function.support x ⊆ s ∧ ∀ j, ‖L x j‖ ≤ 1 := by
  induction n with
  | zero => exact ⟨0, by simp, fun a ha => (ha rfl).elim, by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,hxs,hxl⟩ := ih
    let t := ⋃ j ∈ Function.support (L x), Function.support (ContinuousLinearMap.adjoint L (d j))
    have ht : t.Countable := (supp (L x)).biUnion fun j _ => supp _
    obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp (show ¬ s ⊆ Function.support x ∪ t from
      fun h => hs (((supp x).union ht).mono h))
    simp only [Set.mem_union, not_or, Function.mem_support, not_not] at hi'
    refine ⟨d i + x, ?_, ?_, ?_⟩
    · have h : inner ℂ (d i) x = 0 := (coord i x).trans hi'.1
      have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
      simp only [← sq, dn, hx] at hh
      rw [hh]
      push_cast
      ring
    · intro a ha
      by_cases h : a = i
      · exact h.symm ▸ hi
      apply hxs
      change (d i + x) a ≠ 0 at ha
      rw [lp.coeFn_add, Pi.add_apply, show d i a = 0 by simp [d, lp.single_apply, h], zero_add] at ha
      exact ha
    · intro j
      rw [map_add, lp.coeFn_add, Pi.add_apply]
      by_cases h : L x j = 0
      · rw [h, add_zero]
        exact (lp.norm_apply_le_norm (by norm_num) _ _).trans (hl i)
      have hz : ContinuousLinearMap.adjoint L (d j) i = 0 :=
        Classical.byContradiction fun hn => hi'.2 (Set.mem_iUnion₂.mpr ⟨j,h,hn⟩)
      rw [← coord, ← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, coord, hz, map_zero, zero_add]
      exact hxl j

lemma flat (L : V I →L[ℂ] V J) (hl : ∀ i, ‖L (d i)‖ ≤ 1)
    (s : Set I) (hs : ¬ s.Countable) (n : ℕ) :
    ∃ x : V I, ‖x‖ = 1 ∧ Function.support x ⊆ s ∧ ∀ j, ‖L x j‖ ≤ 1 / (n + 1 : ℝ) := by
  obtain ⟨x,hx,hxs,hxl⟩ := spread L hl s hs ((n+1)^2)
  push_cast at hx
  have hn : ‖x‖ = (n : ℝ) + 1 := by nlinarith [norm_nonneg x]
  let c : ℂ := ((n : ℂ) + 1)⁻¹
  have hc : ‖c‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [show c = (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ by simp [c], norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨c • x, ?_, ?_, ?_⟩
  · rw [norm_smul, hc, hn, inv_mul_cancel₀ (by positivity)]
  · intro a ha
    apply hxs
    intro hz
    exact ha (by simp [hz])
  · intro j
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, norm_smul, hc, one_div]
    exact mul_le_of_le_one_right (by positivity) (hxl j)

variable {X : Type u} [Groupoid.{u} X] [TopologicalSpace X] [TopologicalSpace (Arr X)]

omit [TopologicalSpace X] [TopologicalSpace (Arr X)] in
lemma div_inj {a c b : Arr X} (h : a.src = b.src) (k : c.src = b.src)
    (w : divide a b h = divide c b k) : a = c := by
  rcases a with ⟨x,y,f⟩
  rcases c with ⟨z,t,g⟩
  rcases b with ⟨u,v,l⟩
  change x = u at h
  change z = u at k
  subst x z
  have ht : y = t := congrArg Arr.tgt w
  subst t
  simp [divide] at w
  simpa using w

def Core (X : Type u) [Groupoid.{u} X] [TopologicalSpace (Arr X)] (T : B (Arr X)) :=
  ∃ f : Arr X → ℂ, Continuous f ∧ HasCompactSupport f ∧
    ∀ a b : Arr X, T (d b) a =
      if h : a.src = b.src then f (divide a b h) else 0

def Sparse (T : B J) := ∃ n : ℕ, ∀ b : J, ∃ s : Finset J, s.card ≤ n ∧
    ∀ a, T (d b) a ≠ 0 → a ∈ s

-- A finite cover by source charts bounds the number of entries in every column.
lemma sparse (h : Etale X) {T : B (Arr X)} (hT : Core X T) : Sparse T := by
  obtain ⟨f, -, hf, ht⟩ := hT
  choose U hu he using h.1
  obtain ⟨t, hcov⟩ := IsCompact.elim_finite_subcover hf (fun a => (U a).source)
    (fun a => (U a).open_source) (fun a _ => Set.mem_iUnion.mpr ⟨a, hu a⟩)
  refine ⟨t.card, fun b => ?_⟩
  let S := {a : Arr X | T (d b) a ≠ 0}
  have hw (a : S) : ∃ k : a.val.src = b.src, ∃ i ∈ t, divide a.val b k ∈ (U i).source := by
    have ha := a.property
    change T (d b) a.val ≠ 0 at ha
    rw [ht] at ha
    split at ha
    next k =>
      obtain ⟨j,hj,hmem⟩ := Set.mem_iUnion₂.mp (hcov (subset_tsupport f ha))
      exact ⟨k,j,hj,hmem⟩
    next => contradiction
  choose k i hi hm using hw
  have inj : Function.Injective (fun a : S => (⟨i a, hi a⟩ : ↥t)) := by
    intro a c hac
    have eq : i a = i c := congrArg Subtype.val hac
    have hc : divide c.val b (k c) ∈ (U (i a)).source := eq.symm ▸ hm c
    apply Subtype.ext
    apply div_inj (k a) (k c)
    apply (U (i a)).injOn (hm a) hc
    rw [← he (i a)]
    rfl
  let _ : Fintype S := Fintype.ofInjective _ inj
  refine ⟨S.toFinset, ?_, fun a ha => Set.mem_toFinset.mpr ha⟩
  simpa using Fintype.card_le_of_injective _ inj

lemma estimate (A : B J) (b : J) (s : Finset J)
    (hs : ∀ a, A (d b) a ≠ 0 → a ∈ s) (v : V J) (r : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ r) :
    ‖inner ℂ (A (d b)) v‖ ≤ s.card * (‖A‖ * r) := by
  have he : inner ℂ (A (d b)) v = ∑ j ∈ s, inner ℂ (A (d b) j) (v j) := by
    refine (lp.hasSum_inner (𝕜 := ℂ) (A (d b)) v).unique (hasSum_sum_of_ne_finset_zero ?_)
    intro j hj
    rw [show A (d b) j = 0 by exact Classical.byContradiction fun hn => hj (hs j hn),
      inner_zero_left]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hv j) (norm_nonneg _) (norm_nonneg _))
  apply (lp.norm_apply_le_norm (by norm_num) _ _).trans
  simpa [dn] using A.le_opNorm (d b)

variable (φ : B I →⋆ₙₐ[ℂ] B J) (hφ : Isometry φ)
include hφ
lemma iso_norm (A : B I) : ‖φ A‖ = ‖A‖ := by
  simpa using hφ.dist_eq A 0

lemma column (i : I) (b : J) :
    ∃ L : V I →L[ℂ] V J, (∀ x, L x = φ (rankOne ℂ x (d i)) (d b)) ∧
      ∀ x, ‖L x‖ ≤ ‖x‖ := by
  let F : V I →ₗ[ℂ] V J :=
    { toFun := fun x => φ (rankOne ℂ x (d i)) (d b)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have le (x : V I) : ‖F x‖ ≤ ‖x‖ := by
    refine le_trans ((φ (rankOne ℂ x (d i))).le_opNorm (d b)) ?_
    rw [iso_norm φ hφ, norm_rankOne, dn, dn, mul_one, mul_one]
  exact ⟨F.mkContinuous 1 (by simpa using le), fun _ => rfl, le⟩

lemma detects (i : I) : ∃ b : J, 0 < ‖φ (rankOne ℂ (d i) (d i)) (d b)‖ := by
  let P := φ (rankOne ℂ (d i) (d i))
  by_contra! h
  have hp : P = 0 := by
    have hz (x : V J) : ContinuousLinearMap.adjoint P x = 0 := by
      apply lp.ext
      funext j
      change (ContinuousLinearMap.adjoint P x) j = 0
      rw [← coord, ContinuousLinearMap.adjoint_inner_right,
        show P (d j) = 0 from norm_le_zero_iff.mp (h j), inner_zero_left]
    have he : ContinuousLinearMap.adjoint P = 0 := ContinuousLinearMap.ext hz
    simpa using congrArg (ContinuousLinearMap.adjoint) he
  have hn : ‖P‖ = 1 := by unfold P; rw [iso_norm φ hφ, norm_rankOne, dn, mul_one]
  simp [hp] at hn

-- Uncountably many nonzero projections give a common lower bound along a sequence.
lemma inputs [Uncountable I] :
    ∃ (i : ℕ → I) (b : ℕ → J) (c : ℝ), Function.Injective i ∧ 0 < c ∧
      ∀ n, c ≤ ‖φ (rankOne ℂ (d (i n)) (d (i n))) (d (b n))‖ ^ 2 := by
  choose a ha using detects φ hφ
  let s (n : ℕ) := {i : I | 1 / (n + 1 : ℝ) ≤ ‖φ (rankOne ℂ (d i) (d i)) (d (a i))‖ ^ 2}
  have hi : ∃ n, (s n).Infinite := by
    by_contra! h
    apply Set.not_countable_univ (α := I)
    apply (Set.countable_iUnion fun n => (h n).countable).mono
    intro i _
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (pow_pos (ha i) 2)
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  obtain ⟨n,hn⟩ := hi
  let f := hn.natEmbedding
  exact ⟨fun k => (f k).val, fun k => a (f k), 1 / (n + 1 : ℝ),
    Subtype.val_injective.comp f.injective, by positivity, fun k => (f k).property⟩

omit hφ in
lemma pairing (T : B I) (i : I) (b : J) (y : V I) (h : star T y = d i) :
    ‖inner ℂ (φ T (d b)) (φ (rankOne ℂ y (d i)) (d b))‖ =
      ‖φ (rankOne ℂ (d i) (d i)) (d b)‖ ^ 2 := by
  let P := rankOne ℂ (d i) (d i)
  have he : star T * rankOne ℂ y (d i) = star P * P := by
    have hp : star P = P := by simp [P, ContinuousLinearMap.star_eq_adjoint]
    rw [hp]
    apply ContinuousLinearMap.ext
    intro z
    simp [P, h, inner_self_eq_norm_sq_to_K, dn]
  have aux (A B : B I) : inner ℂ (φ A (d b)) (φ B (d b)) =
      inner ℂ (d b) (φ (star A * B) (d b)) := by
    rw [map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [aux, he, ← aux]
  simp [P, inner_self_eq_norm_sq_to_K]

omit hφ
abbrev Idx := ℕ × ULift.{u} ℝ

lemma slices (n : ℕ) : ¬ {i : Idx.{u} | i.1 = n}.Countable := by
  intro h
  have hc := h.preimage (f := fun r : ℝ => (n, ULift.up r)) (by
    intro x y he
    exact congrArg (fun z : Idx.{u} => z.2.down) he)
  exact Set.not_countable_univ (α := ℝ) (hc.mono fun _ _ => rfl)

lemma inf : ¬ FiniteDimensional ℂ (V Idx.{u}) := by
  intro hf
  have : Finite Idx.{u} := (don (I := Idx.{u})).linearIndependent.finite
  exact not_finite Idx.{u}

lemma obstruction (ψ : B Idx.{u} →⋆ₙₐ[ℂ] B J) (hψ : Isometry ψ) :
    ∃ T : B Idx.{u}, ψ T ∉ closure {A : B J | Sparse A} := by
  obtain ⟨i,b,c,hi,hc,hb⟩ := inputs ψ hψ
  choose L hL hle using fun n => column ψ hψ (i n) (b n)
  -- Separate slices give orthogonal unit vectors with uniformly small image coordinates.
  choose y hy hys hyL using fun n => flat (L n)
    (fun k => (hle n (d k)).trans (dn k).le) _ (slices n) n
  have ho : Orthonormal ℂ y := by
    refine ⟨hy, fun m n h => orth ?_⟩
    intro a ha
    by_contra hn
    exact h ((show a.1 = m from hys m ha).symm.trans (hys n hn))
  obtain ⟨T,ht⟩ := realize (don.comp i hi) ho
  refine ⟨T, fun h => ?_⟩
  obtain ⟨A,hA,hd⟩ := Metric.mem_closure_iff.mp h (c/2) (by positivity)
  obtain ⟨N,hN⟩ := (show Sparse A from hA)
  obtain ⟨n,hn⟩ := exists_nat_gt ((N : ℝ) * ‖A‖ / (c/2))
  have small : (N : ℝ) * (‖A‖ * (1 / (n + 1 : ℝ))) < c/2 := by
    rw [← mul_assoc, ← div_eq_mul_one_div, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  obtain ⟨s,hs,hsa⟩ := hN (b n)
  -- Pair the column with the image of the corresponding rank-one operator.
  have low : c ≤ ‖inner ℂ (ψ T (d (b n))) (L n (y n))‖ := by
    rw [hL, pairing ψ T (i n) (b n) (y n) (ht n).2]
    exact hb n
  have high := estimate A (b n) s hsa (L n (y n)) _ (hyL n)
  have mid : ‖inner ℂ (A (d (b n))) (L n (y n))‖ < c/2 :=
    high.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hs) (by positivity)) small)
  have err : ‖inner ℂ ((ψ T - A) (d (b n))) (L n (y n))‖ < c/2 := by
    refine (norm_inner_le_norm _ _).trans_lt ?_
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ((hle n _).trans (hy n).le))
    apply lt_of_le_of_lt ((ψ T - A).le_opNorm _)
    rwa [dn, mul_one, ← dist_eq_norm]
  rw [sub_apply, inner_sub_left] at err
  have htri := norm_add_le (inner ℂ (ψ T (d (b n))) (L n (y n)) -
    inner ℂ (A (d (b n))) (L n (y n))) (inner ℂ (A (d (b n))) (L n (y n)))
  rw [sub_add_cancel] at htri
  linarith

end OMA_Helpers

open OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480792.main) := by
  intro h
  obtain ⟨X,g,t,t',h2,hl,he,φ,hφ,hr⟩ := h _ OMA_Helpers.inf
  obtain ⟨T,ht⟩ := obstruction φ hφ
  apply ht
  have hm : φ T ∈ reduced X := by rw [← hr]; exact ⟨T, rfl⟩
  exact closure_mono (s := {A : B (Arr X) | Core X A}) (fun _ ha => sparse he ha) hm
