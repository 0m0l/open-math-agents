-- Credit: @MBimrose
import OMAStatements.S_mo_296585

/-!
# Reduction mo-296585.R3 - the nesting step is discharged; the two convexity cruxes are split

Target (mo-296585): for simple closed planar curves `g`, `d` with the property that translating `g`
so that its `s`-th point meets the `s`-th point of `d` leaves that point as their only intersection,
there are planar convex bodies `G`, `D` with the curves as their frontiers and a nonzero common
supporting functional at every pair of corresponding points.

This file proves `H1 -> H2 -> target` in full, where the two open statements are the
two halves of the convexity crux, each about a single curve:

* `H1`: the hypothesis of the target forces `g` alone to be the frontier of a planar convex
  body (no claim about `d`).
* `H2`: likewise for `d` alone.

The nesting step for two convex bodies whose frontiers meet in one point is proved here in full
(from the radial function of a convex body, with no Jordan curve theorem and no connectedness of a
frontier): the translate of `G` carrying `g s` to `d s` either contains `D`, or is contained in `D`,
or misses the interior of `D`. With that, `convex_case` produces the common supporting functionals.

Two helper *functions* are needed by the nesting proof: `radial` (the distance from an interior point
to the boundary along a direction) and `dir` (the unit vector of an angle). They are declared
`private noncomputable def` on purpose: they are bookkeeping, not mathematics, they are not exported,
and every mathematical statement of this file is a lemma or a theorem (nothing about the target is
hidden in a definition). The hypotheses `H1`, `H2` are the only exported definitions.

Only Mathlib is used: `geometric_hahn_banach_open_point` and
`geometric_hahn_banach_of_nonempty_interior` for the separation steps,
`Convex.closure_interior_eq_closure_of_nonempty_interior` and `Homeomorph.image_interior` for the
interior of a convex body and of its translate (and, for the nesting step, the intermediate value
theorem for the difference of two radial functions on the unit circle).
-/

namespace OMA.R_mo_296585_R3

open OMA.S_mo_296585

open Set

/-- W1: at a boundary point of a convex body there is a nonzero linear functional which is maximized
there. `geometric_hahn_banach_open_point` separates the point from the open convex interior, and
continuity upgrades the strict inequality to the closed body. -/
lemma support_at_frontier (K : Set Plane) (hK : IsConvexBody K) {x : Plane} (hx : x ∈ frontier K) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ y ∈ K, ℓ y ≤ ℓ x := by
  obtain ⟨hKcpt, hKconv, hKint⟩ := hK
  have hKcl : IsClosed K := hKcpt.isClosed
  have hxK : x ∈ K := by
    rw [← hKcl.closure_eq]
    exact frontier_subset_closure hx
  have hxnot : x ∉ interior K := by
    have h := hx
    rw [frontier, hKcl.closure_eq] at h
    exact h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKconv.interior isOpen_interior hxnot
  refine ⟨f.toLinearMap, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hKint
    intro h0
    have hfa : f a = 0 := by simpa using LinearMap.congr_fun h0 a
    have hfx : f x = 0 := by simpa using LinearMap.congr_fun h0 x
    linarith [hf a ha]
  · intro y hy
    have hsub : interior K ⊆ {z : Plane | f z ≤ f x} := fun z hz => (hf z hz).le
    have hcl : IsClosed {z : Plane | f z ≤ f x} := isClosed_le f.continuous continuous_const
    have hcls : closure (interior K) ⊆ {z : Plane | f z ≤ f x} := hcl.closure_subset_iff.2 hsub
    rw [hKconv.closure_interior_eq_closure_of_nonempty_interior hKint, hKcl.closure_eq] at hcls
    simpa using hcls hy

/-- W3: the frontier of a translate of a set is the translate of its frontier. -/
lemma translate_frontier (K : Set Plane) (v : Plane) :
    frontier ((fun x : Plane => x + v) '' K) = (fun x : Plane => x + v) '' frontier K := by
  simpa using (Homeomorph.image_frontier (Homeomorph.addRight v) K).symm

/-- W2: two convex bodies with a common point `p` and disjoint interiors admit a nonzero functional
which is maximized over the first body at `p` and minimized over the second body at `p`. -/
lemma touching_separated (A B : Set Plane) (hA : IsConvexBody A) (hB : IsConvexBody B) {p : Plane}
    (hpA : p ∈ A) (hpB : p ∈ B) (hint : A ∩ interior B = ∅) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ (∀ y ∈ A, ℓ y ≤ ℓ p) ∧ (∀ y ∈ B, ℓ p ≤ ℓ y) := by
  obtain ⟨hAc, hAcv, hAi⟩ := hA
  obtain ⟨hBc, hBcv, hBi⟩ := hB
  have hdisj : Disjoint (interior A) B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have hcl : closure (interior B) = B := by
      rw [hBcv.closure_interior_eq_closure_of_nonempty_interior hBi, hBc.isClosed.closure_eq]
    have hxcl : x ∈ closure (interior B) := by rw [hcl]; exact hxB
    obtain ⟨y, hyA, hyB⟩ := mem_closure_iff.1 hxcl (interior A) isOpen_interior hxA
    have hy : y ∈ A ∩ interior B := ⟨interior_subset hyA, hyB⟩
    rw [hint] at hy
    exact hy
  obtain ⟨f, u, hfne, hfA, hfB⟩ :=
    geometric_hahn_banach_of_nonempty_interior hAcv hBcv hdisj hAi ⟨p, hpB⟩
  have hfp : f p = u := le_antisymm (hfA p hpA) (hfB p hpB)
  refine ⟨f.toLinearMap, ?_, ?_, ?_⟩
  · intro h
    apply hfne
    ext y
    simpa using congrArg (fun g : Plane →ₗ[ℝ] ℝ => g y) h
  · intro y hy
    show f y ≤ f p
    rw [hfp]
    exact hfA y hy
  · intro y hy
    show f p ≤ f y
    rw [hfp]
    exact hfB y hy

/-- A translate of a planar convex body is a planar convex body. -/
lemma isConvexBody_translate (K : Set Plane) (v : Plane) (hK : IsConvexBody K) :
    IsConvexBody ((fun x : Plane => x + v) '' K) := by
  obtain ⟨hKc, hKcv, hKi⟩ := hK
  refine ⟨hKc.image (by fun_prop), ?_, ?_⟩
  · simpa [add_comm] using hKcv.translate v
  · have himg := Homeomorph.image_interior (Homeomorph.addRight v) K
    simp only [Homeomorph.coe_addRight] at himg
    obtain ⟨a, ha⟩ := hKi
    refine ⟨a + v, ?_⟩
    rw [← himg]
    exact ⟨a, ha, rfl⟩

/-- W4 (SUPPORT HALF): with convex bodies attached to the two curves and the one-sided nesting of the
translated body, every pair of corresponding points shares a nonzero supporting functional. -/
lemma convex_case (γ δ : Circle → Plane) (G D : Set Plane) (hG : IsConvexBody G) (hD : IsConvexBody D)
    (hγ : Set.range γ = frontier G) (hδ : Set.range δ = frontier D)
    (hnest : ∀ s : Circle,
      D ⊆ (fun x : Plane => x + (δ s - γ s)) '' G ∨
        (fun x : Plane => x + (δ s - γ s)) '' G ⊆ D ∨
          ((fun x : Plane => x + (δ s - γ s)) '' G) ∩ interior D = ∅) :
    ∀ s : Circle, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ SupportsAt ℓ G (γ s) ∧ SupportsAt ℓ D (δ s) := by
  intro s
  have hγfr : γ s ∈ frontier G := by rw [← hγ]; exact mem_range_self s
  have hδfr : δ s ∈ frontier D := by rw [← hδ]; exact mem_range_self s
  have hγG : γ s ∈ G := by
    have h := hγfr
    rw [frontier, hG.1.isClosed.closure_eq] at h
    exact h.1
  have hδD : δ s ∈ D := by
    have h := hδfr
    rw [frontier, hD.1.isClosed.closure_eq] at h
    exact h.1
  rcases hnest s with hsub | hsub2 | hdisj
  · -- nested case: `D` sits inside the translate of `G`; a supporting functional of `G` at `γ s`
    -- then supports the translate at `δ s`, hence `D`
    obtain ⟨ℓ, hℓne, hℓ⟩ := support_at_frontier G hG hγfr
    refine ⟨ℓ, hℓne, ⟨hγG, Or.inl hℓ⟩, ⟨hδD, Or.inl ?_⟩⟩
    intro z hz
    obtain ⟨y, hyG, hyv⟩ := hsub hz
    rw [← hyv, map_add]
    have h1 : ℓ y + ℓ (δ s - γ s) ≤ ℓ (γ s) + ℓ (δ s - γ s) := by linarith [hℓ y hyG]
    have h2 : ℓ (δ s) = ℓ (γ s) + ℓ (δ s - γ s) := by
      have hs : γ s + (δ s - γ s) = δ s := by abel
      calc ℓ (δ s) = ℓ (γ s + (δ s - γ s)) := by rw [hs]
        _ = ℓ (γ s) + ℓ (δ s - γ s) := by rw [map_add]
    linarith [h1, h2]
  · -- middle case: the translate of `G` sits inside `D`; a supporting functional of `D` at `δ s`
    -- then also supports the translate at `δ s`, hence `G` at `γ s`
    have hmem : δ s ∈ (fun x : Plane => x + (δ s - γ s)) '' G :=
      ⟨γ s, hγG, by show γ s + (δ s - γ s) = δ s; abel⟩
    obtain ⟨ℓ, hℓne, hℓ⟩ := support_at_frontier D hD hδfr
    refine ⟨ℓ, hℓne, ⟨hγG, Or.inl ?_⟩, ⟨hδD, Or.inl hℓ⟩⟩
    intro y hy
    have hy' : y + (δ s - γ s) ∈ (fun x : Plane => x + (δ s - γ s)) '' G := ⟨y, hy, rfl⟩
    have h0 := hℓ _ (hsub2 hy')
    have h1 : ℓ (y + (δ s - γ s)) = ℓ y + ℓ (δ s - γ s) := map_add _ _ _
    have h2 : ℓ (δ s) = ℓ (γ s) + ℓ (δ s - γ s) := by
      have hs : γ s + (δ s - γ s) = δ s := by abel
      calc ℓ (δ s) = ℓ (γ s + (δ s - γ s)) := by rw [hs]
        _ = ℓ (γ s) + ℓ (δ s - γ s) := by rw [map_add]
    linarith [h0, h1, h2]
  · -- disjoint case: separate the translate and `D` at their common point `δ s`
    have hG' : IsConvexBody ((fun x : Plane => x + (δ s - γ s)) '' G) :=
      isConvexBody_translate G (δ s - γ s) hG
    have hmem : δ s ∈ (fun x : Plane => x + (δ s - γ s)) '' G :=
      ⟨γ s, hγG, by show γ s + (δ s - γ s) = δ s; abel⟩
    obtain ⟨ℓ, hℓne, hℓA, hℓB⟩ := touching_separated _ _ hG' hD hmem hδD hdisj
    refine ⟨ℓ, hℓne, ⟨hγG, Or.inl ?_⟩, ⟨hδD, Or.inr hℓB⟩⟩
    intro y hy
    have hy' : y + (δ s - γ s) ∈ (fun x : Plane => x + (δ s - γ s)) '' G := ⟨y, hy, rfl⟩
    have h1 : ℓ (y + (δ s - γ s)) = ℓ y + ℓ (δ s - γ s) := map_add _ _ _
    have h2 : ℓ (δ s) = ℓ (γ s) + ℓ (δ s - γ s) := by
      have hs : γ s + (δ s - γ s) = δ s := by abel
      calc ℓ (δ s) = ℓ (γ s + (δ s - γ s)) := by rw [hs]
        _ = ℓ (γ s) + ℓ (δ s - γ s) := by rw [map_add]
    linarith [hℓA _ hy']

/-- Support construction from convex bodies and nesting: identical to `convex_case`. -/
theorem support_half (γ δ : Circle → Plane) (G D : Set Plane) (hG : IsConvexBody G)
    (hD : IsConvexBody D) (hγ : Set.range γ = frontier G) (hδ : Set.range δ = frontier D)
    (hnest : ∀ s : Circle,
      D ⊆ (fun x : Plane => x + (δ s - γ s)) '' G ∨
        (fun x : Plane => x + (δ s - γ s)) '' G ⊆ D ∨
          ((fun x : Plane => x + (δ s - γ s)) '' G) ∩ interior D = ∅) :
    ∀ s : Circle, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ SupportsAt ℓ G (γ s) ∧ SupportsAt ℓ D (δ s) :=
  convex_case γ δ G D hG hD hγ hδ hnest




open Set

/-- The radial function: the distance from `x` to the boundary of `K` along the direction `v`,
measured in units of `v`. -/
private noncomputable def radial (K : Set Plane) (x : Plane) (v : Plane) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ x + t • v ∈ K}

/-- The radial function vanishes in the zero direction. -/
lemma radial_zero (K : Set Plane) (x : Plane) : radial K x (0 : Plane) = 0 := by
  rw [radial]
  by_cases hx : x ∈ K
  · have hS : {t : ℝ | 0 ≤ t ∧ x + t • (0 : Plane) ∈ K} = Set.Ici 0 := by
      ext t
      simp [hx, smul_zero]
    rw [hS, Real.sSup_of_not_bddAbove]
    rintro ⟨M, hM⟩
    have hge : (0 : ℝ) ≤ |M| + 1 := by positivity
    have hgt : M < |M| + 1 := by have := le_abs_self M; linarith
    exact absurd (hM hge) (not_le.2 hgt)
  · have hS : {t : ℝ | 0 ≤ t ∧ x + t • (0 : Plane) ∈ K} = ∅ := by
      ext t
      simp [hx, smul_zero]
    rw [hS, Real.sSup_empty]

variable {K : Set Plane} {x : Plane}

lemma radial_nonneg (hxK : x ∈ K) (v : Plane) : 0 ≤ radial K x v :=
  Real.sSup_nonneg fun t ht => ht.1

/-- The set defining the radial function is bounded above for a bounded body. -/
lemma bddAbove_radial (hK : IsConvexBody K) (hxK : x ∈ K) {v : Plane} (hv : v ≠ 0) :
    BddAbove {t : ℝ | 0 ≤ t ∧ x + t • v ∈ K} := by
  obtain ⟨R, hR⟩ := hK.1.isBounded.subset_closedBall x
  refine ⟨R / ‖v‖, ?_⟩
  rintro t ⟨ht0, ht⟩
  have h1 : ‖t • v‖ ≤ R := by
    have h2 := hR ht
    rw [Metric.mem_closedBall, dist_eq_norm] at h2
    have hsub : x + t • v - x = t • v := by abel
    rwa [hsub] at h2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h1
  rw [le_div_iff₀ (norm_pos_iff.2 hv)]
  exact h1

lemma le_radial (hK : IsConvexBody K) (hxK : x ∈ K) {v : Plane} (hv : v ≠ 0) {t : ℝ}
    (h0 : 0 ≤ t) (ht : x + t • v ∈ K) : t ≤ radial K x v :=
  le_csSup (bddAbove_radial hK hxK hv) ⟨h0, ht⟩

/-- The supremum defining the radial function is attained. -/
lemma radial_spec (hK : IsConvexBody K) (hxK : x ∈ K) {v : Plane} (hv : v ≠ 0) :
    x + radial K x v • v ∈ K := by
  have hKcl : IsClosed K := hK.1.isClosed
  have hSclosed : IsClosed {t : ℝ | 0 ≤ t ∧ x + t • v ∈ K} := by
    refine IsClosed.inter isClosed_Ici ?_
    exact hKcl.preimage (by fun_prop)
  obtain ⟨B, hB⟩ := bddAbove_radial hK hxK hv
  have hSsub : {t : ℝ | 0 ≤ t ∧ x + t • v ∈ K} ⊆ Set.Icc 0 (max B 0) := by
    rintro t ⟨h0, ht⟩
    exact ⟨h0, le_trans (hB ⟨h0, ht⟩) (le_max_left _ _)⟩
  have hScomp : IsCompact {t : ℝ | 0 ≤ t ∧ x + t • v ∈ K} :=
    isCompact_Icc.of_isClosed_subset hSclosed hSsub
  have hSne : ({t : ℝ | 0 ≤ t ∧ x + t • v ∈ K}).Nonempty :=
    ⟨0, le_refl 0, by simpa using hxK⟩
  exact (hScomp.sSup_mem hSne).2

/-- Points of the segment from `x` to the boundary point stay in `K`. -/
lemma radial_seg (hK : IsConvexBody K) (hxK : x ∈ K) {v : Plane} (hv : v ≠ 0) {t : ℝ}
    (h0 : 0 ≤ t) (hle : t ≤ radial K x v) : x + t • v ∈ K := by
  set ρ := radial K x v with hρ
  have hq : x + ρ • v ∈ K := radial_spec hK hxK hv
  rcases le_or_gt ρ 0 with hρ0 | hρpos
  · have ht0 : t = 0 := le_antisymm (le_trans hle hρ0) h0
    rw [ht0, zero_smul, add_zero]
    exact hxK
  · have hcomb : x + t • v = (1 - t / ρ) • x + (t / ρ) • (x + ρ • v) := by
      rw [smul_add, smul_smul]
      have h1 : t / ρ * ρ = t := by field_simp
      rw [h1, ← add_assoc, ← add_smul]
      have h2 : (1 - t / ρ) + t / ρ = 1 := by ring
      rw [h2, one_smul]
    rw [hcomb]
    have ht1 : t / ρ ≤ 1 := by
      rw [div_le_one hρpos]
      exact hle
    have hnonneg : (0 : ℝ) ≤ t / ρ := by positivity
    refine hK.2.1 hxK hq ?_ hnonneg ?_
    · linarith
    · field_simp
      ring

/-- Along a ray from an interior point the first point of `K` that is not interior is on the frontier. -/
lemma radial_frontier (hK : IsConvexBody K) (hxint : x ∈ interior K) {v : Plane} (hv : ‖v‖ = 1) :
    x + radial K x v • v ∈ frontier K := by
  have hxK : x ∈ K := interior_subset hxint
  have hvne : v ≠ 0 := by rintro rfl; simp at hv
  have hKcl : IsClosed K := hK.1.isClosed
  rw [frontier, hKcl.closure_eq]
  refine ⟨radial_spec hK hxK hvne, ?_⟩
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
  set t : ℝ := ε / (2 * ‖v‖) with ht
  have htpos : 0 < t := by positivity
  have htv : t * ‖v‖ = ε / 2 := by
    rw [ht]
    field_simp
  have hmem : x + (radial K x v + t) • v ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x + (radial K x v + t) • v - (x + radial K x v • v) = t • v := by
      rw [add_smul]
      abel_nf
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, htv]
    linarith
  have hρnn : (0 : ℝ) ≤ radial K x v := radial_nonneg hxK v
  have hle := le_radial hK hxK hvne (by linarith : (0:ℝ) ≤ radial K x v + t) hmem
  linarith

/-- The point `(cos θ, sin θ)` of the plane. -/
private noncomputable def dir (θ : ℝ) : Plane := WithLp.toLp 2 (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)

lemma dir_norm (θ : ℝ) : ‖dir θ‖ = 1 := by
  rw [dir, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma dir_continuous : Continuous dir := by
  have h : Continuous (fun θ : ℝ => (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa using Real.continuous_cos
    · simpa using Real.continuous_sin
  exact (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp h

lemma dir_add_two_pi (θ : ℝ) : dir (θ + 2 * Real.pi) = dir θ := by
  rw [dir, dir]
  congr 1
  ext i
  fin_cases i
  · simp [Real.cos_add_two_pi]
  · simp [Real.sin_add_two_pi]

lemma dir_add_int_mul_two_pi (θ : ℝ) (k : ℤ) : dir (θ + k * (2 * Real.pi)) = dir θ := by
  rw [dir, dir]
  congr 1
  ext i
  fin_cases i
  · simp [Real.cos_add_int_mul_two_pi]
  · simp [Real.sin_add_int_mul_two_pi]

/-- `dir` hits every point of the unit circle. -/
lemma dir_surjective {u : Plane} (hu : ‖u‖ = 1) : ∃ θ : ℝ, dir θ = u := by
  -- coordinates of `u`
  set a : ℝ := u.ofLp 0 with ha
  set b : ℝ := u.ofLp 1 with hb
  have hu_eq : WithLp.toLp 2 (fun i => u.ofLp i) = u := WithLp.toLp_ofLp 2 u
  have hnormsq : a ^ 2 + b ^ 2 = 1 := by
    have h := hu
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    have h2 : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
      have hA : (0:ℝ) ≤ ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 := by positivity
      rw [← Real.sq_sqrt hA, h]
      norm_num
    simpa [a, b, Real.norm_eq_abs, sq_abs] using h2
  -- an angle with the right sine
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hex : ∃ φ : ℝ, Real.sin φ = b := by
    rcases le_or_gt 0 b with hb0 | hb0
    · have hmem : b ∈ Set.Icc (Real.sin 0) (Real.sin (Real.pi / 2)) := by
        rw [Real.sin_zero, Real.sin_pi_div_two]
        exact ⟨hb0, hb1⟩
      obtain ⟨φ, -, hφ⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] :
        (0:ℝ) ≤ Real.pi / 2) Real.continuous_sin.continuousOn hmem
      exact ⟨φ, hφ⟩
    · have hmem : -b ∈ Set.Icc (Real.sin 0) (Real.sin (Real.pi / 2)) := by
        rw [Real.sin_zero, Real.sin_pi_div_two]
        exact ⟨le_of_lt (by linarith), by linarith⟩
      obtain ⟨φ, -, hφ⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] :
        (0:ℝ) ≤ Real.pi / 2) Real.continuous_sin.continuousOn hmem
      exact ⟨-φ, by rw [Real.sin_neg, hφ]; linarith⟩
  obtain ⟨θ, hθ⟩ := hex
  -- fix the sign of the cosine
  have hcos_sq : Real.cos θ ^ 2 = a ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hfactor : (Real.cos θ - a) * (Real.cos θ + a) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with hcase | hcase
  · have hcos_eq : Real.cos θ = a := by linarith
    refine ⟨θ, ?_⟩
    rw [dir, ← hu_eq]
    congr 1
    ext i
    fin_cases i
    · simpa [ha] using hcos_eq
    · simpa [hb] using hθ
  · have hcos_eq : Real.cos θ = -a := by linarith
    refine ⟨Real.pi - θ, ?_⟩
    rw [dir, ← hu_eq]
    congr 1
    ext i
    fin_cases i
    · show Real.cos (Real.pi - θ) = a
      rw [Real.cos_pi_sub, hcos_eq]
      ring
    · show Real.sin (Real.pi - θ) = b
      rw [Real.sin_pi_sub, hθ]

/-- An interior point has a ball inside the body. -/
lemma exists_ball_of_interior {K : Set Plane} {x : Plane} (hx : x ∈ interior K) :
    ∃ δ > 0, Metric.ball x δ ⊆ K := by
  rw [mem_interior_iff_mem_nhds] at hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hx
  exact ⟨δ, hδ, hball⟩

/-- `0 < c < radial K x v` puts `x + c • v` in the interior. -/
lemma interior_of_lt_radial {K : Set Plane} {x : Plane} (hK : IsConvexBody K)
    (hxint : x ∈ interior K) {v : Plane} (hv : v ≠ 0) {c : ℝ} (hc0 : 0 < c)
    (hc : c < radial K x v) : x + c • v ∈ interior K := by
  have hxK : x ∈ K := interior_subset hxint
  set ρ := radial K x v with hρ
  have hρpos : 0 < ρ := lt_trans hc0 hc
  have hq : x + ρ • v ∈ K := radial_spec hK hxK hv
  have hqw : x + ρ • v ∈ closure K := subset_closure hq
  have hcomb : x + c • v = (1 - c / ρ) • x + (c / ρ) • (x + ρ • v) := by
    rw [smul_add, smul_smul]
    have hρne : ρ ≠ 0 := ne_of_gt hρpos
    have h1 : c / ρ * ρ = c := by field_simp
    rw [h1, ← add_assoc, ← add_smul]
    have h2 : (1 - c / ρ) + c / ρ = 1 := by ring
    rw [h2, one_smul]
  rw [hcomb]
  have ha : (0 : ℝ) < 1 - c / ρ := by
    have hlt : c / ρ < 1 := by rw [div_lt_one hρpos]; exact hc
    linarith
  have hb : (0 : ℝ) ≤ c / ρ := by positivity
  exact hK.2.1.combo_interior_closure_mem_interior hxint hqw ha hb
    (by field_simp; ring)

/-- **Continuity of the radial function on the unit sphere.** Upper and lower semicontinuity:
`x + c • v ∉ K` persists for nearby directions when `radial < c`, and `x + c • v ∈ int K` persists
when `c < radial`. -/
lemma continuousOn_radial {K : Set Plane} {x : Plane} (hK : IsConvexBody K)
    (hxint : x ∈ interior K) :
    ContinuousOn (fun v : Plane => radial K x v) {v : Plane | ‖v‖ = 1} := by
  have hxK : x ∈ K := interior_subset hxint
  obtain ⟨δ, hδ, hδK⟩ := exists_ball_of_interior hxint
  have hbound : ∀ v : Plane, ‖v‖ = 1 → δ / 2 ≤ radial K x v := by
    intro v hv
    have hhalf : (0 : ℝ) < δ / 2 := by linarith
    have hmem : x + (δ / 2) • v ∈ K := by
      apply hδK
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x + (δ / 2) • v - x = (δ / 2) • v := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hhalf, hv, mul_one]
      linarith
    exact le_radial hK hxK (by rintro rfl; simp at hv) hhalf.le hmem
  intro v₀ hv₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hv₀ne : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  have hρ₀ : δ / 2 ≤ radial K x v₀ := hbound v₀ hv₀
  set c₁ : ℝ := max (radial K x v₀ - ε) (δ / 4) with hc₁
  set c₂ : ℝ := radial K x v₀ + ε with hc₂
  have hc₁pos : 0 < c₁ := lt_max_of_lt_right (by linarith)
  have hc₂pos : 0 < c₂ := by linarith
  have hc₁lt : c₁ < radial K x v₀ := max_lt (by linarith) (by linarith)
  -- (A) the upper bound persists
  have hA : ∃ η > 0, ∀ v : Plane, ‖v - v₀‖ < η → radial K x v < c₂ := by
    have hnotin : x + c₂ • v₀ ∉ K := by
      intro hmem
      have := le_radial hK hxK hv₀ne hc₂pos.le hmem
      linarith
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hK.1.isClosed.isOpen_compl _ hnotin
    refine ⟨η / c₂, by positivity, ?_⟩
    intro v hv
    have hdist : x + c₂ • v ∈ Metric.ball (x + c₂ • v₀) η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x + c₂ • v - (x + c₂ • v₀) = c₂ • (v - v₀) := by
        rw [smul_sub]
        abel_nf
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hc₂pos]
      calc c₂ * ‖v - v₀‖ < c₂ * (η / c₂) := mul_lt_mul_of_pos_left hv hc₂pos
        _ = η := by
          have hne : c₂ ≠ 0 := ne_of_gt hc₂pos
          field_simp
    have hnotin' : x + c₂ • v ∉ K := hball hdist
    by_contra hge
    rw [not_lt] at hge
    refine hnotin' (radial_seg hK hxK ?_ hc₂pos.le hge)
    rintro rfl
    rw [radial_zero] at hge
    linarith
  -- (B) the lower bound persists
  have hB : ∃ η > 0, ∀ v : Plane, ‖v‖ = 1 → ‖v - v₀‖ < η → c₁ < radial K x v := by
    have hmem : x + c₁ • v₀ ∈ interior K :=
      interior_of_lt_radial hK hxint hv₀ne hc₁pos hc₁lt
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hmem
    refine ⟨η / (2 * c₁), by positivity, ?_⟩
    intro v hv hdist
    have hnear : ‖v - v₀‖ < η / (2 * c₁) := hdist
    set t : ℝ := η / 4 with ht
    have htpos : 0 < t := by positivity
    have hmem2 : x + (c₁ + t) • v ∈ K := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x + (c₁ + t) • v - (x + c₁ • v₀) = c₁ • (v - v₀) + t • v := by
        rw [add_smul, smul_sub]
        abel_nf
      rw [hsub]
      have h1 : ‖c₁ • (v - v₀) + t • v‖ ≤ c₁ * ‖v - v₀‖ + ‖t • v‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁pos]
      have h2 : ‖t • v‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hv, mul_one]
      have h3 : c₁ * ‖v - v₀‖ < η / 2 := by
        have := mul_lt_mul_of_pos_left hnear hc₁pos
        calc c₁ * ‖v - v₀‖ < c₁ * (η / (2 * c₁)) := this
          _ = η / 2 := by
            have hne : c₁ ≠ 0 := ne_of_gt hc₁pos
            field_simp
      rw [h2] at h1
      linarith
    have := le_radial hK hxK (by rintro rfl; simp at hv) (by linarith : (0:ℝ) ≤ c₁ + t) hmem2
    linarith
  obtain ⟨η₁, hη₁, hb₁⟩ := hA
  obtain ⟨η₂, hη₂, hb₂⟩ := hB
  refine ⟨min η₁ (min η₂ (1 / 2)), lt_min hη₁ (lt_min hη₂ (by norm_num)), ?_⟩
  intro v hv hdist
  have h1 : ‖v - v₀‖ < η₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : ‖v - v₀‖ < min η₂ (1 / 2) := lt_of_lt_of_le hdist (min_le_right _ _)
  have h3 : ‖v - v₀‖ < η₂ := lt_of_lt_of_le h2 (min_le_left _ _)
  have hupper : radial K x v < c₂ := hb₁ v h1
  have hlower : c₁ < radial K x v := hb₂ v hv h3
  rw [Real.dist_eq, abs_lt]
  have hmax : radial K x v₀ - ε ≤ c₁ := by rw [hc₁]; exact le_max_left _ _
  have hmax2 : radial K x v₀ + ε = c₂ := hc₂.symm
  constructor <;> linarith

/-- `dir` is injective on any half-open interval of length `2π`. -/
lemma dir_injOn (a : ℝ) : Set.InjOn dir (Set.Ioo a (a + 2 * Real.pi)) := by
  intro θ hθ θ' hθ' h
  have hπ : 0 < 2 * Real.pi := by positivity
  have hcos : Real.cos θ = Real.cos θ' := by
    have hh := congrArg (fun v : Plane => v.ofLp 0) h
    simpa [dir, WithLp.ofLp_toLp] using hh
  have hsin : Real.sin θ = Real.sin θ' := by
    have hh := congrArg (fun v : Plane => v.ofLp 1) h
    simpa [dir, WithLp.ofLp_toLp] using hh
  have hb1 : -2 * Real.pi < θ' - θ := by linarith [hθ.2, hθ'.1]
  have hb2 : θ' - θ < 2 * Real.pi := by linarith [hθ.1, hθ'.2]
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
  · -- θ' = 2πk + θ, and the difference is too small for a nonzero k
    have hd : θ' - θ = (k : ℝ) * (2 * Real.pi) := by rw [hk]; ring
    rw [hd] at hb1 hb2
    have hk1 : (k : ℝ) < 1 := by nlinarith
    have hk2 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk1
      have h2 : -1 < k := by exact_mod_cast hk2
      omega
    rw [hk, hk0]
    push_cast
    ring
  · -- θ' = 2πk − θ forces sin θ = 0, and then the difference is a multiple of π2
    have hsin0 : Real.sin θ = 0 := by
      have h1 : Real.sin θ' = -Real.sin θ := by
        rw [hk]
        have he : 2 * (k : ℝ) * Real.pi - θ = -θ + (k : ℝ) * (2 * Real.pi) := by ring
        rw [he, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rw [← hsin] at h1
      linarith
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hsin0' : Real.sin θ' = 0 := by rw [← hsin, hsin0]
    obtain ⟨m', hm'⟩ := Real.sin_eq_zero_iff.mp hsin0'
    have hd : θ' - θ = ((m' - m : ℤ) : ℝ) * Real.pi := by
      have h1 : ((m : ℤ) : ℝ) * Real.pi = θ := hm
      have h2 : ((m' : ℤ) : ℝ) * Real.pi = θ' := hm'
      push_cast
      linarith
    rw [hd] at hb1 hb2
    have hb1' : ((m' - m : ℤ) : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have hb2' : (-2 : ℝ) < ((m' - m : ℤ) : ℝ) := by nlinarith [Real.pi_pos]
    -- and θ' + θ = 2πk forces `m' + m` even, while `m' - m` is `±1`
    have hsum : ((m' + m : ℤ) : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by
      have h1 : ((m : ℤ) : ℝ) * Real.pi = θ := hm
      have h2 : ((m' : ℤ) : ℝ) * Real.pi = θ' := hm'
      push_cast
      linarith
    have hsum' : ((m' + m : ℤ) : ℝ) = 2 * (k : ℝ) := by nlinarith [Real.pi_pos]
    have hpar : (m' + m : ℤ) = 2 * k := by exact_mod_cast hsum'
    have hd' : (m' - m : ℤ) < 2 := by exact_mod_cast hb1'
    have hd'' : (-2 : ℤ) < m' - m := by exact_mod_cast hb2'
    have hzero : m' - m = 0 := by omega
    have hd0 : ((m' - m : ℤ) : ℝ) = 0 := by simp [hzero]
    rw [hd0, zero_mul] at hd
    have hfin : θ' = θ := by linarith
    exact hfin.symm

/-- Some representative of the direction of `θ` lies in any half-open interval of length `2π`,
unless that direction is the one at the left endpoint. -/
lemma exists_dir_eq_mem_Ioo {θ₀ θ : ℝ} (h : dir θ ≠ dir θ₀) :
    ∃ θ' ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi), dir θ' = dir θ := by
  have hπ : 0 < 2 * Real.pi := by positivity
  set q : ℝ := (θ₀ - θ) / (2 * Real.pi) with hqdef
  have hqθ : q * (2 * Real.pi) = θ₀ - θ := by
    rw [hqdef]
    field_simp
  refine ⟨θ + ((⌈q⌉ : ℤ) : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have hk1 : q ≤ ((⌈q⌉ : ℤ) : ℝ) := Int.le_ceil q
    have hge : θ₀ ≤ θ + ((⌈q⌉ : ℤ) : ℝ) * (2 * Real.pi) := by
      nlinarith [hπ, hk1, hqθ]
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exfalso
      apply h
      rw [heq]
      exact (dir_add_int_mul_two_pi θ ⌈q⌉).symm
  · have hk2 : ((⌈q⌉ : ℤ) : ℝ) < q + 1 := Int.ceil_lt_add_one q
    nlinarith [hπ, hk2, hqθ]
  · exact dir_add_int_mul_two_pi θ ⌈q⌉

/-- For `y ∈ frontier K` the radial function in the direction of `y` equals the distance. -/
lemma radial_unit_eq_dist_of_frontier {K : Set Plane} {x : Plane} (hK : IsConvexBody K)
    (hxint : x ∈ interior K) {y : Plane} (hy : y ∈ frontier K) (hne : y ≠ x) :
    radial K x ((‖y - x‖⁻¹) • (y - x)) = ‖y - x‖ := by
  have hxK : x ∈ K := interior_subset hxint
  have hKcl : IsClosed K := hK.1.isClosed
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set w : Plane := (‖y - x‖⁻¹) • (y - x) with hw
  have hwnorm : ‖w‖ = 1 := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    field_simp
  have hwne : w ≠ 0 := by
    intro h0
    rw [h0] at hwnorm
    simp at hwnorm
  have hy_eq : x + ‖y - x‖ • w = y := by
    rw [hw, smul_smul]
    have h1 : ‖y - x‖ * ‖y - x‖⁻¹ = 1 := by field_simp
    rw [h1, one_smul]
    abel
  have hyK : y ∈ K := by
    have h := frontier_subset_closure hy
    rwa [hKcl.closure_eq] at h
  have hle : ‖y - x‖ ≤ radial K x w := le_radial hK hxK hwne hpos.le (by rw [hy_eq]; exact hyK)
  refine le_antisymm ?_ hle
  by_contra hcon
  rw [not_le] at hcon
  have hq : x + radial K x w • w ∈ K := radial_spec hK hxK hwne
  have hqw : x + radial K x w • w ∈ closure K := subset_closure hq
  have hρpos : 0 < radial K x w := lt_trans hpos hcon
  have ht0 : 0 < ‖y - x‖ / radial K x w := by positivity
  have ht1 : ‖y - x‖ / radial K x w < 1 := by
    rw [div_lt_one hρpos]
    exact hcon
  have hcomb : (1 - ‖y - x‖ / radial K x w) • x +
      (‖y - x‖ / radial K x w) • (x + radial K x w • w) = y := by
    rw [smul_add, smul_smul]
    have hρne : radial K x w ≠ 0 := ne_of_gt hρpos
    have h1 : ‖y - x‖ / radial K x w * radial K x w = ‖y - x‖ := by field_simp
    rw [h1, ← add_assoc, ← add_smul]
    have h2 : (1 - ‖y - x‖ / radial K x w) + ‖y - x‖ / radial K x w = 1 := by ring
    rw [h2, one_smul]
    exact hy_eq
  have hmem : y ∈ interior K := by
    have h := hK.2.1.combo_interior_closure_mem_interior hxint hqw (by linarith) (le_of_lt ht0)
      (by ring : (1 - ‖y - x‖ / radial K x w) + ‖y - x‖ / radial K x w = 1)
    rwa [hcomb] at h
  have hnot : y ∉ interior K := by
    have h := hy
    rw [frontier, hKcl.closure_eq] at h
    exact h.2
  exact hnot hmem

/-- If the radial function of `B` is everywhere bounded by that of `A`, then `B ⊆ A`. -/
lemma subset_of_radial_le {A B : Set Plane} {x : Plane} (hxA : x ∈ A)
    (hrad_le_B : ∀ v : Plane, ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → x + t • v ∈ B → t ≤ radial B x v)
    (hrad_seg_A : ∀ v : Plane, ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ radial A x v → x + t • v ∈ A)
    (h : ∀ v : Plane, ‖v‖ = 1 → radial B x v ≤ radial A x v) : B ⊆ A := by
  intro y hy
  by_cases hyx : y = x
  · rw [hyx]; exact hxA
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  set u : Plane := (‖y - x‖⁻¹) • (y - x) with hu
  have hunorm : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    field_simp
  have hy_eq : x + ‖y - x‖ • u = y := by
    rw [hu, smul_smul]
    have h1 : ‖y - x‖ * ‖y - x‖⁻¹ = 1 := by field_simp
    rw [h1, one_smul]
    abel
  have h1 : ‖y - x‖ ≤ radial B x u := by
    refine hrad_le_B u hunorm ‖y - x‖ hpos.le ?_
    rw [hy_eq]
    exact hy
  have h2 : radial B x u ≤ radial A x u := h u hunorm
  have h3 : x + ‖y - x‖ • u ∈ A := hrad_seg_A u hunorm ‖y - x‖ hpos.le (le_trans h1 h2)
  rwa [hy_eq] at h3

/-- A continuous function on an interval that never vanishes has constant sign. -/
lemma sign_constant_of_ne_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (∀ x ∈ Set.Ioo a b, f x < 0) := by
  have key : ∀ p ∈ Set.Ioo a b, ∀ q ∈ Set.Ioo a b, f p < 0 → 0 < f q → False := by
    intro p hp q hq hfp hfq
    have hpq : p ≠ q := by
      rintro rfl
      linarith
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · have hsub : Set.Icc p q ⊆ Set.Ioo a b := by
        rintro z ⟨hz1, hz2⟩
        exact ⟨lt_of_lt_of_le hp.1 hz1, lt_of_le_of_lt hz2 hq.2⟩
      have hcont : ContinuousOn f (Set.Icc p q) := hf.mono hsub
      have hmem : (0 : ℝ) ∈ Set.Ioo (f p) (f q) := ⟨hfp, hfq⟩
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo hlt.le hcont hmem
      exact hne z (hsub (Set.Ioo_subset_Icc_self hz)) hfz
    · have hsub : Set.Icc q p ⊆ Set.Ioo a b := by
        rintro z ⟨hz1, hz2⟩
        exact ⟨lt_of_lt_of_le hq.1 hz1, lt_of_le_of_lt hz2 hp.2⟩
      have hcont : ContinuousOn (fun x => -f x) (Set.Icc q p) := hf.neg.mono hsub
      have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x => -f x) q) ((fun x => -f x) p) := by
        constructor <;> simp <;> linarith
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo hlt.le hcont hmem
      exact hne z (hsub (Set.Ioo_subset_Icc_self hz)) (by simpa using hfz)
  obtain ⟨x₀, hx₀⟩ : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by constructor <;> linarith⟩
  rcases lt_trichotomy (f x₀) 0 with h | h | h
  · refine Or.inr fun x hx => ?_
    by_contra hx0
    rw [not_lt] at hx0
    rcases lt_or_eq_of_le hx0 with hlt | heq
    · exact key x₀ hx₀ x hx h hlt
    · exact hne x hx heq.symm
  · exact absurd h (hne x₀ hx₀)
  · refine Or.inl fun x hx => ?_
    by_contra hx0
    rw [not_lt] at hx0
    rcases lt_or_eq_of_le hx0 with hlt | heq
    · exact key x hx x₀ hx₀ hlt h
    · exact hne x hx heq

/-- A translate of a planar convex body is a planar convex body. -/
lemma isConvexBody_translate_b {K : Set Plane} (v : Plane) (hK : IsConvexBody K) :
    IsConvexBody ((fun x : Plane => x + v) '' K) := by
  obtain ⟨hc, hcv, hi⟩ := hK
  have himg : ∀ x : Plane, Homeomorph.addRight v x = x + v := fun x => rfl
  refine ⟨hc.image (by continuity), ?_, ?_⟩
  · have := hcv.translate v
    simpa [himg, add_comm] using this
  · obtain ⟨a, ha⟩ := hi
    refine ⟨a + v, ?_⟩
    have h := (Homeomorph.addRight v).image_interior K
    simp only [himg] at h
    rw [← h]
    exact mem_image_of_mem _ ha

/-- The frontier of a translate is the translate of the frontier. -/
lemma frontier_translate (K : Set Plane) (v : Plane) :
    frontier ((fun x : Plane => x + v) '' K) = (fun x : Plane => x + v) '' frontier K := by
  simpa using (Homeomorph.image_frontier (Homeomorph.addRight v) K).symm


/-- Two parameters give the same point of the unit circle iff they differ by an integer multiple of `2π`. -/
lemma dir_eq_iff_exists_int {θ ψ : ℝ} :
    dir θ = dir ψ ↔ ∃ k : ℤ, θ = ψ + k * (2 * Real.pi) := by
  constructor
  · intro h
    have hcos : Real.cos θ = Real.cos ψ := by
      have hh := congrArg (fun v : Plane => v.ofLp 0) h
      simpa [dir, WithLp.ofLp_toLp] using hh
    have hsin : Real.sin θ = Real.sin ψ := by
      have hh := congrArg (fun v : Plane => v.ofLp 1) h
      simpa [dir, WithLp.ofLp_toLp] using hh
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
    · exact ⟨-k, by rw [hk]; push_cast; ring⟩
    · -- `θ + ψ` is a multiple of `2π` and `sin θ = 0`
      have hsin0 : Real.sin θ = 0 := by
        have h1 : Real.sin ψ = -Real.sin θ := by
          rw [hk]
          have he : 2 * (k : ℝ) * Real.pi - θ = -θ + (k : ℝ) * (2 * Real.pi) := by ring
          rw [he, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        rw [← hsin] at h1
        linarith
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
      refine ⟨m - k, ?_⟩
      have h1 : ((m : ℤ) : ℝ) * Real.pi = θ := hm
      push_cast
      nlinarith [h1, hk]
  · rintro ⟨k, rfl⟩
    exact dir_add_int_mul_two_pi ψ k

/-- A ball inside the body gives a positive lower bound for the radial function on the sphere. -/
lemma radial_lower_bound {K : Set Plane} {x : Plane} (hK : IsConvexBody K) (hxK : x ∈ K)
    {δ : ℝ} (hδ : 0 < δ) (hδK : Metric.ball x δ ⊆ K) {v : Plane} (hv : ‖v‖ = 1) :
    δ / 2 ≤ radial K x v := by
  have hhalf : (0 : ℝ) < δ / 2 := by linarith
  have hmem : x + (δ / 2) • v ∈ K := by
    apply hδK
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x + (δ / 2) • v - x = (δ / 2) • v := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hhalf, hv, mul_one]
    linarith
  exact le_radial hK hxK (by rintro rfl; simp at hv) hhalf.le hmem

/-- **The nesting dichotomy.** Two convex bodies whose frontiers meet in exactly one point `p` are
nested, or one of them misses the interior of the other. -/
theorem dichotomy {A B : Set Plane} (hA : IsConvexBody A) (hB : IsConvexBody B) {p : Plane}
    (hpA : p ∈ frontier A) (hpB : p ∈ frontier B) (honly : frontier A ∩ frontier B = {p}) :
    B ⊆ A ∨ A ⊆ B ∨ A ∩ interior B = ∅ := by
  by_cases hdisj : A ∩ interior B = ∅
  · exact Or.inr (Or.inr hdisj)
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hdisj
  obtain ⟨hyA, hyB⟩ : y ∈ A ∧ y ∈ interior B := hy
  have hdense : closure (interior A) = A := by
    rw [hA.2.1.closure_interior_eq_closure_of_nonempty_interior hA.2.2, hA.1.isClosed.closure_eq]
  obtain ⟨x, hxB, hxA⟩ :=
    mem_closure_iff.1 (by rw [hdense]; exact hyA) (interior B) isOpen_interior hyB
  have hxAk : x ∈ A := interior_subset hxA
  have hxBk : x ∈ B := interior_subset hxB
  have hpx : p ≠ x := by
    rintro rfl
    have h := hpA
    rw [frontier, hA.1.isClosed.closure_eq] at h
    exact h.2 hxA
  have hpos : 0 < ‖p - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hpx)
  set u₀ : Plane := (‖p - x‖⁻¹) • (p - x) with hu₀
  have hu₀norm : ‖u₀‖ = 1 := by
    rw [hu₀, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    field_simp
  have hρA : radial A x u₀ = ‖p - x‖ := radial_unit_eq_dist_of_frontier hA hxA hpA hpx
  have hρB : radial B x u₀ = ‖p - x‖ := radial_unit_eq_dist_of_frontier hB hxB hpB hpx
  obtain ⟨θ₀, hθ₀⟩ := dir_surjective hu₀norm
  obtain ⟨δA, hδA, hδAK⟩ := exists_ball_of_interior hxA
  obtain ⟨δB, hδB, hδBK⟩ := exists_ball_of_interior hxB
  have hboundA : ∀ v : Plane, ‖v‖ = 1 → δA / 2 ≤ radial A x v :=
    fun v hv => radial_lower_bound hA hxAk hδA hδAK hv
  have hboundB : ∀ v : Plane, ‖v‖ = 1 → δB / 2 ≤ radial B x v :=
    fun v hv => radial_lower_bound hB hxBk hδB hδBK hv
  set g : ℝ → ℝ := fun θ => radial A x (dir θ) - radial B x (dir θ) with hg_def
  have hgcont : Continuous g := by
    have h1 : Continuous fun θ : ℝ => radial A x (dir θ) :=
      (continuousOn_radial hA hxA).comp_continuous dir_continuous fun θ => dir_norm θ
    have h2 : Continuous fun θ : ℝ => radial B x (dir θ) :=
      (continuousOn_radial hB hxB).comp_continuous dir_continuous fun θ => dir_norm θ
    exact h1.sub h2
  have hzero : ∀ θ : ℝ, g θ = 0 ↔ dir θ = u₀ := by
    intro θ
    constructor
    · intro h
      have hρ : radial A x (dir θ) = radial B x (dir θ) := by
        have h2 := h
        rw [hg_def] at h2
        simp only at h2
        linarith
      have hρpos : 0 < radial A x (dir θ) :=
        lt_of_lt_of_le (by linarith : (0:ℝ) < δA / 2) (hboundA _ (dir_norm θ))
      have hAf : x + radial A x (dir θ) • dir θ ∈ frontier A := radial_frontier hA hxA (dir_norm θ)
      have hBf : x + radial B x (dir θ) • dir θ ∈ frontier B := radial_frontier hB hxB (dir_norm θ)
      have hmem : x + radial A x (dir θ) • dir θ ∈ frontier A ∩ frontier B := by
        refine ⟨hAf, ?_⟩
        rw [hρ]
        exact hBf
      rw [honly] at hmem
      have heq : x + radial A x (dir θ) • dir θ = p := by simpa using hmem
      have h1 : radial A x (dir θ) • dir θ = p - x := by
        rw [← heq]
        abel
      have hnorm : ‖radial A x (dir θ) • dir θ‖ = ‖p - x‖ := by rw [h1]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos, dir_norm, mul_one] at hnorm
      have h2 : dir θ = (radial A x (dir θ))⁻¹ • (p - x) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ (ne_of_gt hρpos), one_smul]
      rw [h2, hu₀, hnorm]
    · intro h
      have h2 : radial A x (dir θ) = radial A x u₀ := by rw [h]
      have h3 : radial B x (dir θ) = radial B x u₀ := by rw [h]
      rw [hg_def]
      simp only
      rw [h2, h3, hρA, hρB]
      ring
  have hne : ∀ θ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi), g θ ≠ 0 := by
    intro θ hθ hg0
    have hdir : dir θ = dir θ₀ := by rw [(hzero θ).1 hg0, hθ₀]
    obtain ⟨k, hk⟩ := dir_eq_iff_exists_int.1 hdir
    have h1 : 0 < θ - θ₀ := by linarith [hθ.1]
    have h2 : θ - θ₀ < 2 * Real.pi := by linarith [hθ.2]
    rw [hk] at h1 h2
    have h1' : 0 < (k : ℝ) * (2 * Real.pi) := by linarith
    have h2' : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk2 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have h3 : k < 1 := by exact_mod_cast hk1
    have h4 : 0 < k := by exact_mod_cast hk2
    omega
  have hsign : (∀ θ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi), 0 < g θ) ∨
      (∀ θ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi), g θ < 0) :=
    sign_constant_of_ne_zero (by linarith [Real.pi_pos]) hgcont.continuousOn (fun θ hθ => hne θ hθ)
  have ineq : (∀ u : Plane, ‖u‖ = 1 → radial B x u ≤ radial A x u) ∨
      (∀ u : Plane, ‖u‖ = 1 → radial A x u ≤ radial B x u) := by
    rcases hsign with hs | hs
    · left
      intro u hu
      obtain ⟨θ, hθ⟩ := dir_surjective hu
      by_cases hdir : dir θ = u₀
      · rw [← hθ, hdir]
        rw [hρA, hρB]
      · obtain ⟨θ', hθ', hdir'⟩ :=
          exists_dir_eq_mem_Ioo (θ₀ := θ₀) (θ := θ) (by rw [hθ₀]; exact hdir)
        have h := hs θ' hθ'
        rw [hg_def] at h
        simp only at h
        rw [hdir', hθ] at h
        linarith
    · right
      intro u hu
      obtain ⟨θ, hθ⟩ := dir_surjective hu
      by_cases hdir : dir θ = u₀
      · rw [← hθ, hdir]
        rw [hρA, hρB]
      · obtain ⟨θ', hθ', hdir'⟩ :=
          exists_dir_eq_mem_Ioo (θ₀ := θ₀) (θ := θ) (by rw [hθ₀]; exact hdir)
        have h := hs θ' hθ'
        rw [hg_def] at h
        simp only at h
        rw [hdir', hθ] at h
        linarith
  rcases ineq with hle | hle
  · left
    refine subset_of_radial_le hxAk ?_ ?_ hle
    · intro v hv t h0 ht
      exact le_radial hB hxBk (by rintro rfl; simp at hv) h0 ht
    · intro v hv t h0 ht
      exact radial_seg hA hxAk (by rintro rfl; simp at hv) h0 ht
  · right; left
    refine subset_of_radial_le hxBk ?_ ?_ hle
    · intro v hv t h0 ht
      exact le_radial hA hxAk (by rintro rfl; simp at hv) h0 ht
    · intro v hv t h0 ht
      exact radial_seg hB hxBk (by rintro rfl; simp at hv) h0 ht

/-- **nesting trichotomy.** Under the sliding hypothesis, the translate of `G` that
carries `γ s` to `δ s` is nested with `D` or misses its interior. -/
theorem nesting_trichotomy (G D : Set Plane) (γ δ : Circle → Plane) (hG : IsConvexBody G) (hD : IsConvexBody D)
    (hγ : Set.range γ = frontier G) (hδ : Set.range δ = frontier D)
    (hslide : ∀ s : Circle, Set.range (fun t => γ t - γ s + δ s) ∩ Set.range δ = {δ s}) :
    ∀ s : Circle,
      D ⊆ (fun x : Plane => x + (δ s - γ s)) '' G ∨
        (fun x : Plane => x + (δ s - γ s)) '' G ⊆ D ∨
          ((fun x : Plane => x + (δ s - γ s)) '' G) ∩ interior D = ∅ := by
  intro s
  set v : Plane := δ s - γ s with hv
  set A : Set Plane := (fun x : Plane => x + v) '' G with hAdef
  have hAbody : IsConvexBody A := isConvexBody_translate_b v hG
  have hfront : frontier A = (fun x : Plane => x + v) '' frontier G := frontier_translate G v
  have hrange : Set.range (fun t : Circle => γ t - γ s + δ s) = frontier A := by
    rw [hfront, ← hγ]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨γ t, ⟨t, rfl⟩, by rw [hv]; abel⟩
    · rintro ⟨w, ⟨t, rfl⟩, hw⟩
      exact ⟨t, by rw [← hw, hv]; abel⟩
  have hpA : δ s ∈ frontier A := by
    rw [← hrange]
    exact ⟨s, by abel⟩
  have hpB : δ s ∈ frontier D := by
    rw [← hδ]
    exact Set.mem_range_self s
  have honly : frontier A ∩ frontier D = {δ s} := by
    rw [← hrange, ← hδ]
    exact hslide s
  rcases dichotomy hAbody hD hpA hpB honly with h | h | h
  · left
    rw [hAdef] at h
    exact h
  · right; left
    rw [hAdef] at h
    exact h
  · right; right
    rw [hAdef] at h
    exact h


/-- `H1` (CONVEXITY CRUX, `g` HALF): under the hypothesis of the target the curve `g` alone is the
frontier of a planar convex body. Nothing is claimed about `d`. -/
def H1 : Prop := ∀ (γ δ : Circle → Plane), Topology.IsEmbedding γ → Topology.IsEmbedding δ →
    (∀ s : Circle, Set.range (fun t => γ t - γ s + δ s) ∩ Set.range δ = {δ s}) →
    ∃ G : Set Plane, IsConvexBody G ∧ Set.range γ = frontier G

/-- `H2` (CONVEXITY CRUX, `d` HALF): under the hypothesis of the target the curve `d` alone is the
frontier of a planar convex body. Nothing is claimed about `g`. -/
def H2 : Prop := ∀ (γ δ : Circle → Plane), Topology.IsEmbedding γ → Topology.IsEmbedding δ →
    (∀ s : Circle, Set.range (fun t => γ t - γ s + δ s) ∩ Set.range δ = {δ s}) →
    ∃ D : Set Plane, IsConvexBody D ∧ Set.range δ = frontier D

/-- The assembly step `H1 → H2 → target`: the two single-curve convexity statements give the two
bodies, and the nesting step (proved) then produces the common supporting functionals. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_296585.main := by
  intro h1 h2 γ δ hγ hδ h
  obtain ⟨G, hG, hγG⟩ := h1 γ δ hγ hδ h
  obtain ⟨D, hD, hδD⟩ := h2 γ δ hγ hδ h
  exact ⟨G, D, hG, hD, hγG, hδD,
    support_half γ δ G D hG hD hγG hδD (nesting_trichotomy G D γ δ hG hD hγG hδD h)⟩

end OMA.R_mo_296585_R3
