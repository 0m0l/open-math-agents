import OMAStatements.S_mo_105395

open OMA.S_mo_105395
open Filter Set Submodule
open scoped Topology ENNReal

namespace InfiniteSimplex

theorem common_pairing_zero {I H : Type} [Infinite I] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v n : I → H} {c : ℝ} (h : FacetNormals v n)
    (hp : ∀ i j, i ≠ j → inner ℝ (n i) (n j) = c) : c = 0 := by
  obtain ⟨hfull, hnorm, hfacet, _⟩ := h
  let S : Set H := {x | ∃ i ∈ (Set.univ : Set I), ∃ j ∈ (Set.univ : Set I), x = v i - v j}
  have hspan (x : H) (hx : x ∈ Submodule.span ℝ S) :
      ∀ᶠ i in cofinite, inner ℝ (n i) x = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨j, _, k, _, rfl⟩ := hx
        filter_upwards [eventually_cofinite_ne j, eventually_cofinite_ne k] with i hij hik
        apply (hfacet i (v j - v k)).mp
        exact (Submodule.le_topologicalClosure _) (Submodule.subset_span
          ⟨j, by simpa using hij.symm, k, by simpa using hik.symm, rfl⟩)
    | zero => exact Eventually.of_forall fun _ => inner_zero_right _
    | add x y _ _ hx hy =>
        filter_upwards [hx, hy] with i hxi hyi
        rw [inner_add_right, hxi, hyi, add_zero]
    | smul a x _ hx =>
        filter_upwards [hx] with i hxi
        rw [inner_smul_right, hxi, mul_zero]
  by_contra hc
  obtain ⟨j⟩ := (inferInstance : Nonempty I)
  have hcl : n j ∈ closure (Submodule.span ℝ S : Set H) := by
    change n j ∈ directions v Set.univ
    rw [hfull]
    exact Submodule.mem_top
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hcl |c| (abs_pos.mpr hc)
  obtain ⟨i, hi, hij⟩ := ((hspan x hx).and (eventually_cofinite_ne j)).exists
  have hb := abs_real_inner_le_norm (n i) (n j - x)
  rw [inner_sub_right, hi, sub_zero, hp i j hij, hnorm i, one_mul, ← dist_eq_norm] at hb
  exact (not_lt_of_ge hb) hd

def weight (k i : ℕ) : ℝ := if i = 0 then (k : ℝ) + 2 else 1

theorem weight_pos (k i : ℕ) : 0 < weight k i := by
  unfold weight
  split <;> positivity

noncomputable def coord (i : ℕ) : Model := lp.single 2 i 1

noncomputable def vertex (k i : ℕ) : Model := lp.single 2 i (weight k i)

theorem vertex_inner (k i : ℕ) (w : Model) : inner ℝ (vertex k i) w = weight k i * w i := by
  rw [vertex, lp.inner_single_left]
  exact real_inner_comm _ _

theorem coord_inner (i : ℕ) (w : Model) : inner ℝ (coord i) w = w i := by
  simp [coord, lp.inner_single_left, RCLike.inner_apply]

theorem model_orthogonal (k : ℕ) (s : Set ℕ) (hs : ∀ᶠ i in cofinite, i ∈ s) (w : Model) :
    w ∈ (directions (vertex k) s)ᗮ ↔ ∀ i ∈ s, w i = 0 := by
  rw [directions, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  constructor
  · intro hw j hj
    have hsame (i : ℕ) (hi : i ∈ s) : weight k i * w i = weight k j * w j := by
      have hz := hw (vertex k i - vertex k j) (Submodule.subset_span ⟨i, hi, j, hj, rfl⟩)
      rwa [inner_sub_left, vertex_inner, vertex_inner, sub_eq_zero] at hz
    have hlim : Tendsto (fun i : ℕ => ‖w i‖ ^ 2) cofinite (𝓝 0) := by
      have hsum := Memℓp.summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (lp.memℓp w)
      have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      simpa only [he, Real.rpow_natCast] using hsum.tendsto_cofinite_zero
    let b : ℝ := weight k j * w j
    have he : (fun i : ℕ => ‖w i‖ ^ 2) =ᶠ[cofinite] (fun _ => ‖b‖ ^ 2) := by
      filter_upwards [hs, eventually_cofinite_ne (0 : ℕ)] with i hi hi0
      have hw' := hsame i hi
      rw [show weight k i = 1 by simp [weight, hi0], one_mul] at hw'
      change ‖w i‖ ^ 2 = ‖weight k j * w j‖ ^ 2
      rw [hw']
    have hz : ‖b‖ ^ 2 = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hlim
    have hb : b = 0 := norm_eq_zero.mp (by nlinarith)
    exact (mul_eq_zero.mp hb).resolve_left (weight_pos k j).ne'
  · intro hw u hu
    have hle : Submodule.span ℝ {x | ∃ i ∈ s, ∃ j ∈ s, x = vertex k i - vertex k j} ≤
        (ℝ ∙ w)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, j, hj, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
        rw [inner_sub_left, vertex_inner, vertex_inner, hw i hi, hw j hj, mul_zero,
          mul_zero, sub_zero])
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu)

theorem model_facets (k : ℕ) : FacetNormals (vertex k) coord := by
  have hbi (s : Set ℕ) : directions (vertex k) s = (directions (vertex k) s)ᗮᗮ := by
    unfold directions
    rw [Submodule.orthogonal_closure, Submodule.orthogonal_orthogonal_eq_closure]
  have htop : (directions (vertex k) Set.univ)ᗮ = ⊥ := by
    ext w
    rw [model_orthogonal k Set.univ (Eventually.of_forall fun _ => Set.mem_univ _),
      Submodule.mem_bot]
    constructor
    · intro hz
      ext i
      exact hz i (Set.mem_univ i)
    · rintro rfl i _
      rfl
  refine ⟨by rw [hbi, htop, Submodule.bot_orthogonal_eq_top], ?_, ?_, ?_⟩
  · intro i
    rw [coord, lp.norm_single (by norm_num)]
    exact norm_one
  · intro i x
    have horth : (directions (vertex k) ({i}ᶜ : Set ℕ))ᗮ = ℝ ∙ coord i := by
      ext w
      have hs : ∀ᶠ j in cofinite, j ∈ ({i}ᶜ : Set ℕ) := eventually_cofinite_ne i
      rw [model_orthogonal k _ hs, Submodule.mem_span_singleton]
      constructor
      · intro hw
        refine ⟨w i, ?_⟩
        ext j
        by_cases hji : j = i
        · subst j; change w i * coord i i = w i; rw [coord, lp.single_apply_self, mul_one]
        · have hj := hw j (by simpa using hji)
          change w i * coord i j = w j
          rw [coord, lp.single_apply_ne _ _ _ hji, mul_zero, hj]
      · rintro ⟨a, rfl⟩ j hj
        have hji : j ≠ i := by simpa using hj
        change a * coord i j = 0
        rw [coord, lp.single_apply_ne _ _ _ hji, mul_zero]
    rw [hbi, horth, Submodule.mem_orthogonal_singleton_iff_inner_right]
  · intro i j hij
    rw [inner_sub_right, coord_inner, coord_inner]
    rw [vertex, vertex, lp.single_apply_self, lp.single_apply_ne _ _ _ hij, sub_zero]
    exact weight_pos _ _

theorem dist_sq (k i j : ℕ) (hij : i ≠ j) :
    dist (vertex k i) (vertex k j) ^ 2 = weight k i ^ 2 + weight k j ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, vertex_inner]
  have hv : vertex k j i = 0 := lp.single_apply_ne _ _ _ hij
  rw [hv, mul_zero, mul_zero, sub_zero]
  simp only [vertex, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, sq_abs]

theorem dist_max (k i j : ℕ) :
    dist (vertex k i) (vertex k j) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 + 1 := by
  by_cases hij : i = j
  · subst j; simp; positivity
  · rw [dist_sq k i j hij]
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simp [weight, hi, hj]
    · by_cases hj : j = 0
      · simp [weight, hi, hj, add_comm]
      · simp only [weight, if_neg hi, if_neg hj, one_pow]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem dist_max_attained (k : ℕ) :
    dist (vertex k 0) (vertex k 1) ^ 2 = ((k : ℝ) + 2) ^ 2 + 1 := by
  rw [dist_sq k 0 1 (by decide)]
  simp [weight]

end InfiniteSimplex

theorem OMA.solution : type_of% @OMA.S_mo_105395.main := by
  open InfiniteSimplex in
  constructor
  · intro I H _ _ _ _ v n c h hp
    exact common_pairing_zero h hp
  · refine ⟨vertex, fun _ => coord, fun k => ⟨model_facets k, ?_⟩, ?_⟩
    · intro i j hij
      rw [coord_inner]
      exact lp.single_apply_ne _ _ _ hij
    · intro k l hkl
      rintro ⟨e, he⟩
      have a : ((k : ℝ) + 2) ^ 2 + 1 ≤ ((l : ℝ) + 2) ^ 2 + 1 := by
        rw [← dist_max_attained k, he]
        exact dist_max l (e 0) (e 1)
      have b : ((l : ℝ) + 2) ^ 2 + 1 ≤ ((k : ℝ) + 2) ^ 2 + 1 := by
        have hs := he (e.symm 0) (e.symm 1)
        simp only [Equiv.apply_symm_apply] at hs
        rw [← dist_max_attained l, ← hs]
        exact dist_max k (e.symm 0) (e.symm 1)
      have hsq : ((k : ℝ) + 2) ^ 2 = ((l : ℝ) + 2) ^ 2 := by linarith
      have hcast : (k : ℝ) = (l : ℝ) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
        · linarith
        · nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
      exact hkl (by exact_mod_cast hcast)
