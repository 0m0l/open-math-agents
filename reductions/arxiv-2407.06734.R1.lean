import OMAStatements.S_arxiv_2407_06734

-- Credit: @Ico-NLE
-- A rational interval certificate is transferred to real partitions and
-- tested on a finite decomposition of the input into interval indicators.
-- Truncation then recovers the endpoint correction on the full real line.

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.R_arxiv_2407_06734_R1

open OMA.S_arxiv_2407_06734 (cmax)

/-- A finite linear feasibility problem with rational data. Each edge has one
chosen peak endpoint and one valley endpoint. The candidate radii at a valley consist
of radius one and the positive distances to the endpoints of the test
intervals. The bound of two is the variation of a nondegenerate interval
indicator. All weights must work simultaneously on all test intervals. -/
def H1 : Prop :=
  let K (x r l h : ℝ) := max 0 (min (x+r) h - max (x-r) l) / (2*r)
  let rad (x e : ℝ) := if x = e then 1 else |x-e|
  ∀ (n : ℕ) (u : ℕ → ℚ), Monotone u → ∀ (p v : Fin n → ℚ),
    (∀ j, (p j = u j ∧ v j = u (j.val+1)) ∨ (p j = u (j.val+1) ∧ v j = u j)) →
    ∀ (r : Fin n → ℚ), (∀ j, 0 < r j) → ∀ (k : ℕ) (l h : Fin k → ℚ),
    (∀ i, l i ≤ h i) →
    let R (j : Fin n) (t : Option (Fin k × Bool)) : ℝ := match t with
      | none => 1
      | some (i, side) => rad (v j) (if side then h i else l i)
    ∃ w : Fin n → Option (Fin k × Bool) → ℝ,
      (∀ j t, 0 ≤ w j t) ∧ (∀ j, ∑ t, w j t = 1) ∧
      ∀ i, (∑ j, (K (p j) (r j) (l i) (h i) -
        ∑ t, w j t * K (v j) (R j t) (l i) (h i))) ≤ 2

/-- Uniform step approximation of compactly supported BV data with no increase in variation. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → BoundedVariationOn f univ →
    (∃ R : ℝ, ∀ x ∉ Icc (-R) R, f x = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ,
      (∀ x, 0 ≤ g x) ∧ (∃ R : ℝ, ∀ x ∉ Icc (-R) R, g x = 0) ∧
      (∃ cuts : Finset ℝ, ∀ x y : ℝ, x ≤ y →
        Disjoint (Icc x y) (cuts : Set ℝ) → g x = g y) ∧
      eVariationOn g univ ≤ eVariationOn f univ ∧ ∀ x, |g x - f x| ≤ ε

/-- Finite layer decomposition for compact step data. The same weighted interval
indicators give all centered averages; values at the cuts do not enter. -/
def H3 : Prop :=
  let mass (x r l h : ℝ) := max 0 (min (x+r) h - max (x-r) l) / (2*r)
  ∀ g : ℝ → ℝ, (∀ x, 0 ≤ g x) → BoundedVariationOn g univ →
    (∃ R : ℝ, ∀ x ∉ Icc (-R) R, g x = 0) →
    (∃ cuts : Finset ℝ, ∀ x y : ℝ, x ≤ y →
      Disjoint (Icc x y) (cuts : Set ℝ) → g x = g y) →
    ∃ (k : ℕ) (l h c : Fin k → ℝ), (∀ i, l i ≤ h i) ∧ (∀ i, 0 ≤ c i) ∧
      2 * ∑ i, c i ≤ (eVariationOn g univ).toReal ∧
      ∀ (x r : ℝ), 0 < r →
        (1 / (2*r)) * (∫ y in (x-r)..(x+r), |g y|) =
          ∑ i, c i * mass x r (l i) (h i)

section

private lemma bv_measurable {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    Measurable f := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  exact (monotoneOn_univ.mp hp).measurable.sub (monotoneOn_univ.mp hq).measurable

private lemma bv_bound {f : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hn : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  refine ⟨(eVariationOn f univ).toReal + f 0, fun x => ?_⟩
  rw [abs_of_nonneg (hn x)]
  linarith [hf.sub_le (x := x) (y := 0) (mem_univ _) (mem_univ _)]

private lemma interval_integrable_bound {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by simp [Real.volume_uIoc]) hf.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))

private lemma average_bound {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (x : ℝ) (r : {r : ℝ // 0 < r}) :
    (1 / (2 * (r : ℝ))) * (∫ y in (x - r)..(x + r), |f y|) ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x - (r : ℝ)) (b := x + (r : ℝ)) (f := fun y => |f y|)
    (C := C) (fun y _ => by simpa [Real.norm_eq_abs] using hC y)
  have hr : 0 < (r : ℝ) := r.2
  rw [show x + (r : ℝ) - (x - (r : ℝ)) = 2 * r by ring,
    abs_of_pos (by positivity : 0 < 2 * (r : ℝ))] at h
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  simpa [Real.norm_eq_abs, mul_comm] using (le_abs_self _).trans h

private lemma average_le_cmax {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (x : ℝ) (r : {r : ℝ // 0 < r}) :
    (1 / (2 * (r : ℝ))) * (∫ y in (x - r)..(x + r), |f y|) ≤ cmax f x := by
  let A (s : {r : ℝ // 0 < r}) : ℝ :=
    (1 / (2 * (s : ℝ))) * ∫ y in (x - s)..(x + s), |f y|
  change A r ≤ iSup A
  exact le_ciSup ⟨C, fun _ ⟨s, hs⟩ => hs ▸ average_bound hC x s⟩ r

private lemma cmax_nonneg {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    0 ≤ cmax f x := by
  exact (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith : x - 1 ≤ x + 1)
      (fun _ _ => abs_nonneg _))).trans (average_le_cmax hC x ⟨1, zero_lt_one⟩)

private lemma cmax_le_add {f g : ℝ → ℝ} (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x)
    (fm : Measurable f) (gm : Measurable g) {C D ε : ℝ}
    (fC : ∀ x, |f x| ≤ C) (gD : ∀ x, |g x| ≤ D)
    (h : ∀ x, f x ≤ g x + ε) (x : ℝ) :
    cmax f x ≤ cmax g x + ε := by
  unfold cmax
  apply ciSup_le
  intro r
  have hr : 0 < (r : ℝ) := r.2
  have hden : 0 < 2 * (r : ℝ) := by positivity
  have hmono := intervalIntegral.integral_mono (by linarith : x - (r : ℝ) ≤ x + r)
    (interval_integrable_bound fm fC _ _)
    ((interval_integrable_bound gm gD _ _).add intervalIntegrable_const) h
  rw [intervalIntegral.integral_add (interval_integrable_bound gm gD _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    show x + (r : ℝ) - (x - r) = 2 * r by ring] at hmono
  rw [show (fun y => |f y|) = f by ext y; exact abs_of_nonneg (fn y)]
  have hg := average_le_cmax gD x r
  rw [show (fun y => |g y|) = g by ext y; exact abs_of_nonneg (gn y)] at hg
  change _ ≤ cmax g x + ε
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  rw [one_div_mul_eq_div, div_le_iff₀ hden] at hg
  calc
    _ ≤ (∫ y in (x - r)..(x + r), g y) + 2 * (r : ℝ) * ε := hmono
    _ ≤ (cmax g x + ε) * (2 * (r : ℝ)) := by linarith

private lemma variation_add_le_of_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} {A B : ι → ℝ≥0∞} {a b : ℝ≥0∞}
    (hs : s.Nonempty) (hF : ∀ x ∈ s, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (h : ∀ᶠ i in l, eVariationOn (F i) s + A i ≤ B i) :
    eVariationOn f s + a ≤ b := by
  obtain ⟨x, hx⟩ := hs
  let : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s }) :=
    ⟨⟨0, ⟨fun _ => x, monotone_const, fun _ => hx⟩⟩⟩
  rw [eVariationOn, ENNReal.iSup_add]
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  change (∑ j ∈ Finset.range n, edist (f (u (j + 1))) (f (u j))) + a ≤ b
  refine le_of_tendsto_of_tendsto
    (f := fun i => (∑ j ∈ Finset.range n, edist (F i (u (j + 1))) (F i (u j))) + A i)
    ?_ hB ?_
  · exact (tendsto_finsetSum _ (fun i _ =>
      (hF (u (i + 1)) (hus _)).edist (hF (u i) (hus _)))).add hA
  · exact h.mono (fun i hi => (add_le_add (eVariationOn.sum_le (f := F i) (n := n) hu hus) le_rfl).trans hi)

/-- A common monotone quantization preserves both ordering and ties. -/
private lemma rational_rounding :
    ∃ q : ℕ → ℝ → ℚ, (∀ N, Monotone (q N)) ∧
      ∀ x, Tendsto (fun N => (q N x : ℝ)) atTop (𝓝 x) := by
  let q (N : ℕ) (x : ℝ) : ℚ := (⌊x * ((N : ℝ)+1)⌋ : ℚ) / ((N : ℚ)+1)
  refine ⟨q, ?_, ?_⟩
  · intro N x y hxy
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right hxy (by positivity : 0 ≤ (N : ℝ)+1))
  · intro x
    have herr (N : ℕ) : |(q N x : ℝ)-x| ≤ 1/((N : ℝ)+1) := by
      have hd : 0 < (N : ℝ)+1 := by positivity
      have hfloor := Int.floor_le (x*((N : ℝ)+1))
      have hnext := Int.lt_floor_add_one (x*((N : ℝ)+1))
      dsimp [q]
      push_cast
      rw [abs_le]
      constructor
      · have hx : x ≤ ((⌊x*((N : ℝ)+1)⌋ : ℝ)+1) / ((N : ℝ)+1) :=
          (le_div_iff₀ hd).mpr hnext.le
        rw [add_div] at hx
        linarith
      · have hle : (⌊x*((N : ℝ)+1)⌋ : ℝ) / ((N : ℝ)+1) ≤ x := (div_le_iff₀ hd).mpr hfloor
        linarith [one_div_nonneg.mpr hd.le]
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (Eventually.of_forall fun N => by
      simpa [Real.norm_eq_abs] using herr N) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Use the same endpoint labels at the rational and real configurations.
The candidate radii converge even at ties, since equal coordinates are
rounded to the same value. The convex weights transfer with a uniform error. -/
private lemma real_match (cert : H1) (n : ℕ) (u : ℕ → ℝ) (hu : Monotone u)
    (p v : Fin n → ℝ)
    (hedge : ∀ j, (p j = u j ∧ v j = u (j.val+1)) ∨ (p j = u (j.val+1) ∧ v j = u j))
    (r : Fin n → {t : ℝ // 0 < t}) (k : ℕ) (l h : Fin k → ℝ) (hlh : ∀ i, l i ≤ h i)
    (ε : ℝ) (he : 0 < ε) :
    let K (x r l h : ℝ) := max 0 (min (x+r) h - max (x-r) l) / (2*r)
    ∃ (w : Fin n → Option (Fin k × Bool) → ℝ)
      (s : Fin n → Option (Fin k × Bool) → {t : ℝ // 0 < t}),
      (∀ j t, 0 ≤ w j t) ∧ (∀ j, ∑ t, w j t = 1) ∧
      ∀ i, (∑ j, (K (p j) (r j) (l i) (h i) -
        ∑ t, w j t * K (v j) (s j t) (l i) (h i))) ≤ 2+ε := by
  classical
  let K (x r l h : ℝ) := max 0 (min (x+r) h - max (x-r) l) / (2*r)
  let rad (x e : ℝ) := if x = e then 1 else |x-e|
  let R (x : ℝ) (l h : Fin k → ℝ) (t : Option (Fin k × Bool)) : ℝ := match t with
    | none => 1
    | some (i, side) => rad x (if side then h i else l i)
  have pos (x e : ℝ) : 0 < rad x e := by
    by_cases heq : x = e
    · simp [rad, heq]
    · simp [rad, heq, abs_pos.mpr (sub_ne_zero.mpr heq)]
  have rpos (x : ℝ) (t : Option (Fin k × Bool)) : 0 < R x l h t := by
    cases t with
    | none => exact zero_lt_one
    | some t => exact pos _ _
  obtain ⟨q, qm, qt⟩ := rational_rounding
  let qR (N : ℕ) (x : ℝ) : ℝ := q N x
  have tr (x e : ℝ) :
      Tendsto (fun N => rad (qR N x) (qR N e)) atTop (𝓝 (rad x e)) := by
    by_cases heq : x = e
    · subst e
      simp [rad]
    · have ht := ((qt x).sub (qt e)).abs
      have hne : ∀ᶠ N in atTop, qR N x ≠ qR N e := by
        have hh := ((qt x).sub (qt e)).eventually_ne (sub_ne_zero.mpr heq)
        exact hh.mono (fun N hN => sub_ne_zero.mp hN)
      apply Tendsto.congr' _ (show Tendsto (fun N => |qR N x-qR N e|) atTop (𝓝 (rad x e)) by
        simpa [rad, heq] using ht)
      exact hne.mono fun N hN => by simp [rad, hN]
  have trR (x : ℝ) (t : Option (Fin k × Bool)) :
      Tendsto (fun N => R (qR N x) (qR N ∘ l) (qR N ∘ h) t) atTop (𝓝 (R x l h t)) := by
    cases t with
    | none => exact tendsto_const_nhds
    | some t =>
      rcases t with ⟨i, side⟩
      cases side <;> exact tr _ _
  have kernel {x d a b : ℝ} {X D A B : ℕ → ℝ} (hx : Tendsto X atTop (𝓝 x))
      (hd : Tendsto D atTop (𝓝 d)) (ha : Tendsto A atTop (𝓝 a))
      (hb : Tendsto B atTop (𝓝 b)) (hp : 0 < d) :
      Tendsto (fun N => K (X N) (D N) (A N) (B N)) atTop (𝓝 (K x d a b)) :=
    (tendsto_const_nhds.max (((hx.add hd).min hb).sub ((hx.sub hd).max ha))).div
      (tendsto_const_nhds.mul hd) (by positivity)
  let δ := ε/(2*((n : ℝ)+1))
  have hδ : 0 < δ := div_pos he (by positivity)
  have hpclose : ∀ᶠ N in atTop, ∀ (j : Fin n) (i : Fin k),
      |K (qR N (p j)) (qR N (r j)) (qR N (l i)) (qR N (h i)) -
        K (p j) (r j) (l i) (h i)| < δ :=
    eventually_all.mpr fun j => eventually_all.mpr fun i =>
      (Metric.tendsto_nhds.mp (kernel (qt _) (qt _) (qt _) (qt _) (r j).2) δ hδ)
  have hvclose : ∀ᶠ N in atTop, ∀ (j : Fin n) (t : Option (Fin k × Bool)) (i : Fin k),
      |K (qR N (v j)) (R (qR N (v j)) (qR N ∘ l) (qR N ∘ h) t) (qR N (l i)) (qR N (h i)) -
        K (v j) (R (v j) l h t) (l i) (h i)| < δ :=
    eventually_all.mpr fun j => eventually_all.mpr fun t => eventually_all.mpr fun i =>
      (Metric.tendsto_nhds.mp (kernel (qt _) (trR _ _) (qt _) (qt _) (rpos _ _)) δ hδ)
  have hpositive : ∀ᶠ N in atTop, ∀ j : Fin n, 0 < q N (r j) :=
    eventually_all.mpr fun j => ((qt (r j)).eventually_const_lt (r j).2).mono fun N hN => by
      exact_mod_cast hN
  obtain ⟨N, hP, hV, hpositive⟩ := (hpclose.and (hvclose.and hpositive)).exists
  have edges (j : Fin n) : (q N (p j) = q N (u j) ∧ q N (v j) = q N (u (j.val+1))) ∨
      (q N (p j) = q N (u (j.val+1)) ∧ q N (v j) = q N (u j)) := by
    rcases hedge j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂]
  obtain ⟨w, hw, hw1, htest⟩ := cert n (q N ∘ u) ((qm N).comp hu) (q N ∘ p) (q N ∘ v) edges
    (fun j => q N (r j)) hpositive k (q N ∘ l) (q N ∘ h) (fun i => qm N (hlh i))
  refine ⟨w, fun j t => ⟨R (v j) l h t, rpos _ _⟩, hw, hw1, ?_⟩
  intro i
  let PK (j : Fin n) := K (qR N (p j)) (qR N (r j)) (qR N (l i)) (qR N (h i))
  let VK (j : Fin n) (t : Option (Fin k × Bool)) := K (qR N (v j))
    (R (qR N (v j)) (qR N ∘ l) (qR N ∘ h) t) (qR N (l i)) (qR N (h i))
  have htest' : (∑ j, (PK j - ∑ t, w j t * VK j t)) ≤ 2 := by
    simpa only [PK, VK, R, rad, Function.comp_apply, qR, K] using htest i
  have hv' (j : Fin n) : (∑ t, w j t * VK j t) ≤
      (∑ t, w j t * K (v j) (R (v j) l h t) (l i) (h i)) + δ := by
    calc
      _ ≤ ∑ t, w j t * (K (v j) (R (v j) l h t) (l i) (h i) + δ) := by
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ (hw j t)
        have h₁ := (abs_lt.mp (hV j t i)).2
        dsimp [VK]
        linarith
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  change (∑ j, (K (p j) (r j) (l i) (h i) -
    ∑ t, w j t * K (v j) (R (v j) l h t) (l i) (h i))) ≤ 2+ε
  calc
    _ ≤ ∑ j, ((PK j - ∑ t, w j t * VK j t) + 2*δ) := by
      apply Finset.sum_le_sum
      intro j _
      have h₁ := (abs_lt.mp (hP j i)).1
      change -δ < PK j - _ at h₁
      linarith [hv' j]
    _ ≤ 2 + (n:ℝ)*(2*δ) := by
      simpa [Finset.sum_add_distrib] using add_le_add htest' (le_refl ((n:ℝ)*(2*δ)))
    _ ≤ _ := by
      have ht : δ * (2*((n:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
      linarith [show (n:ℝ)*(2*δ) = δ * (2*((n:ℝ)+1))-2*δ by ring]

/-- Test the same certificate on every interval layer and sum with its
nonnegative coefficient. Orient each partition edge toward its larger value
and take the near-maximizing radii to the supremum. -/
private lemma certified_step (cert : H1) (atoms : H3) {g : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ g x) (hv : BoundedVariationOn g univ)
    (hs : ∃ R : ℝ, ∀ x ∉ Icc (-R) R, g x = 0)
    (hc : ∃ cuts : Finset ℝ, ∀ x y : ℝ, x ≤ y →
      Disjoint (Icc x y) (cuts : Set ℝ) → g x = g y) :
    eVariationOn (cmax g) univ ≤ eVariationOn g univ := by
  let K (x r l h : ℝ) := max 0 (min (x+r) h - max (x-r) l) / (2*r)
  let A (x : ℝ) (r : {t : ℝ // 0 < t}) :=
    (1 / (2 * (r : ℝ))) * (∫ y in (x-r)..(x+r), |g y|)
  obtain ⟨k, l, h, c, hlh, hpos, hcost, decomp⟩ := atoms g hn hv hs hc
  have rep (x : ℝ) (r : {t : ℝ // 0 < t}) :
      A x r = ∑ i, c i * K x r (l i) (h i) := decomp x r r.2
  obtain ⟨C, hC⟩ := bv_bound hv hn
  have below (x : ℝ) (r : {t : ℝ // 0 < t}) : A x r ≤ cmax g x := average_le_cmax hC x r
  have near (x ε : ℝ) (he : 0 < ε) : ∃ r, cmax g x - ε ≤ A x r := by
    by_contra! hh
    have H : cmax g x ≤ cmax g x - ε := ciSup_le (fun r => (hh r).le)
    linarith
  nth_rw 1 [eVariationOn]
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  let rising (j : Fin n) := cmax g (u j) ≤ cmax g (u (j.val+1))
  let p (j : Fin n) := if rising j then u (j.val+1) else u j
  let v (j : Fin n) := if rising j then u j else u (j.val+1)
  have hedge (j : Fin n) :
      (p j = u j ∧ v j = u (j.val+1)) ∨ (p j = u (j.val+1) ∧ v j = u j) := by
    by_cases hj : rising j <;> simp [p, v, hj]
  have habs (j : Fin n) : |cmax g (u (j.val+1)) - cmax g (u j)| =
      cmax g (p j) - cmax g (v j) := by
    by_cases hj : rising j
    · simp [p, v, hj, abs_of_nonneg (sub_nonneg.mpr hj)]
    · have hle : cmax g (u (j.val+1)) ≤ cmax g (u j) := le_of_not_ge hj
      simp [p, v, hj, abs_of_nonpos (sub_nonpos.mpr hle)]
  let S := ∑ j : Fin n, (cmax g (p j) - cmax g (v j))
  have approx (ε : ℝ) (he : 0 < ε) :
      S ≤ 2 * (∑ i, c i) + ε * ((∑ i, c i) + n) := by
    choose r hr using fun j : Fin n => near (p j) ε he
    obtain ⟨w, s, hw, hw1, ht⟩ := real_match cert n u hu p v hedge r k l h hlh ε he
    let d (j : Fin n) (i : Fin k) :=
      K (p j) (r j) (l i) (h i) - ∑ t, w j t * K (v j) (s j t) (l i) (h i)
    have hb (j : Fin n) : (∑ t, w j t * A (v j) (s j t)) ≤ cmax g (v j) := by
      calc
        _ ≤ ∑ t, w j t * cmax g (v j) := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (below _ _) (hw j t)
        _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
    have split (j : Fin n) : A (p j) (r j) - ∑ t, w j t * A (v j) (s j t) =
        ∑ i, c i * d j i := by
      simp only [d, rep, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun t _ => by ring))
    have edge (j : Fin n) : cmax g (p j) - cmax g (v j) ≤ (∑ i, c i * d j i) + ε := by
      linarith [hr j, hb j, split j]
    calc
      S ≤ ∑ j : Fin n, ((∑ i, c i * d j i) + ε) := Finset.sum_le_sum (fun j _ => edge j)
      _ = (∑ i, c i * ∑ j, d j i) + n * ε := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp [Finset.mul_sum]
      _ ≤ (∑ i, c i * (2+ε)) + n * ε := by
        exact add_le_add (Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (ht i) (hpos i))) le_rfl
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hlim : S ≤ 2 * ∑ i, c i := by
    have ht : Tendsto (fun t : ℕ => (1 : ℝ)/(t+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := ge_of_tendsto (tendsto_const_nhds.add (ht.mul_const ((∑ i, c i) + n)))
      (Eventually.of_forall fun t => approx ((1 : ℝ)/(t+1)) (by positivity))
    simpa only [zero_mul, add_zero] using hh
  have hr : (∑ j ∈ Finset.range n, |cmax g (u (j+1)) - cmax g (u j)|) ≤
      (eVariationOn g univ).toReal := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => |cmax g (u (j+1)) - cmax g (u j)|)]
    calc
      _ = S := Finset.sum_congr rfl fun j _ => habs j
      _ ≤ _ := hlim.trans hcost
  change (∑ j ∈ Finset.range n, edist (cmax g (u (j+1))) (cmax g (u j))) ≤ _
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _),
    edist_dist, Real.dist_eq, ENNReal.ofReal_toReal hv] using ENNReal.ofReal_le_ofReal hr

private lemma compact_contraction (cert : H1) (approx : H2) (atoms : H3)
    {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (hv : BoundedVariationOn f univ)
    (hs : ∃ R : ℝ, ∀ x ∉ Icc (-R) R, f x = 0) :
    eVariationOn (cmax f) univ ≤ eVariationOn f univ := by
  let ε (n : ℕ) : ℝ := (1 : ℝ) / (n + 1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose g hg₀ hg₁ hg₂ hg₃ hg₄ using fun n => approx f hn hv hs (ε n) (he n)
  have hgv (n : ℕ) : BoundedVariationOn (g n) univ := ne_top_of_le_ne_top hv (hg₃ n)
  obtain ⟨C, hC⟩ := bv_bound hv hn
  have ht : ∀ x ∈ (univ : Set ℝ), Tendsto (fun n => cmax (g n) x) atTop (𝓝 (cmax f x)) := by
    intro x _
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a := ε)
    · exact Filter.Eventually.of_forall fun n => by
        obtain ⟨D, hD⟩ := bv_bound (hgv n) (hg₀ n)
        have hfg := cmax_le_add hn (hg₀ n) (bv_measurable hv) (bv_measurable (hgv n))
          hC hD (fun y => by linarith [(abs_le.mp (hg₄ n y)).1]) x
        have hgf := cmax_le_add (hg₀ n) hn (bv_measurable (hgv n)) (bv_measurable hv)
          hD hC (fun y => by linarith [(abs_le.mp (hg₄ n y)).2]) x
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using variation_add_le_of_pointwise univ_nonempty ht (A := fun _ => 0) (B := fun _ => _)
    tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun n => by
      simpa using (certified_step cert atoms (hg₀ n) (hgv n) (hg₁ n) (hg₂ n)).trans (hg₃ n))

private lemma monotone_variation_le {g : ℝ → ℝ} {s : Set ℝ} {C : ℝ}
    (hm : MonotoneOn g s) (hb : ∀ x ∈ s, ∀ y ∈ s, g y - g x ≤ C) :
    eVariationOn g s ≤ ENNReal.ofReal C := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  simp only [iSup_le_iff, Prod.forall, mem_ofPred_eq]
  intro x y ⟨hx, hy, _⟩
  rw [hm.eVariationOn_eq hx hy]
  exact ENNReal.ofReal_le_ofReal (hb x hx y hy)

private lemma neg_variation (g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -g x) s = eVariationOn g s := by
  simp [eVariationOn, edist_dist, Real.dist_eq]

private lemma cutoff_variation {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) {l u : ℝ} (hlu : l ≤ u) :
    eVariationOn ((Icc l u).indicator f) univ ≤
      eVariationOn f univ + ENNReal.ofReal (f l + f u) := by
  classical
  let g := (Icc l u).indicator f
  have h_left (x : ℝ) (hx : x < l) : g x = 0 := by
    exact indicator_of_notMem (fun h => hx.not_ge h.1) _
  have h_right (x : ℝ) (hx : u < x) : g x = 0 := by
    exact indicator_of_notMem (fun h => hx.not_ge h.2) _
  have hl : g l = f l := indicator_of_mem (show l ∈ Icc l u from ⟨le_rfl, hlu⟩) _
  have hu : g u = f u := indicator_of_mem (show u ∈ Icc l u from ⟨hlu, le_rfl⟩) _
  have hleft : eVariationOn g (Iic l) ≤ ENNReal.ofReal (f l) := by
    apply monotone_variation_le
    · intro x hx y hy hxy
      change x ≤ l at hx
      change y ≤ l at hy
      rcases hx.lt_or_eq with hx | hx
      · rw [h_left x hx]
        rcases hy.lt_or_eq with hy | hy
        · simp [h_left y hy]
        · simpa [hy, hl] using hn l
      · rw [le_antisymm hxy (hy.trans_eq hx.symm)]
    · intro x hx y hy
      change x ≤ l at hx
      change y ≤ l at hy
      rcases hx.lt_or_eq with hx | rfl <;> rcases hy.lt_or_eq with hy | rfl
      all_goals simp_all
  have hright : eVariationOn g (Ici u) ≤ ENNReal.ofReal (f u) := by
    rw [← neg_variation]
    apply monotone_variation_le
    · intro x hx y hy hxy
      change u ≤ x at hx
      change u ≤ y at hy
      change -g x ≤ -g y
      rcases hx.eq_or_lt with hx | hx
      · rcases hy.eq_or_lt with hy | hy
        · rw [← hx, ← hy]
        · rw [← hx, hu, h_right y hy]
          linarith [hn u]
      · rw [h_right x hx, h_right y (hx.trans_le hxy)]
    · intro x hx y hy
      change u ≤ x at hx
      change u ≤ y at hy
      rcases hx.eq_or_lt with rfl | hx <;> rcases hy.eq_or_lt with rfl | hy
      all_goals simp_all
  change eVariationOn g univ ≤ _
  nth_rw 1 [← Iic_union_Ici (a := u)]
  rw [eVariationOn.union g isGreatest_Iic isLeast_Ici,
    ← Iic_union_Icc_eq_Iic hlu, eVariationOn.union g isGreatest_Iic (isLeast_Icc hlu),
    eVariationOn.congr (f := g) (g := f) (fun _ hx => indicator_of_mem hx _),
    ENNReal.ofReal_add (hn l) (hn u)]
  calc
    _ ≤ ENNReal.ofReal (f l) + eVariationOn f univ + ENNReal.ofReal (f u) :=
      add_le_add (add_le_add hleft (eVariationOn.mono _ (subset_univ _))) hright
    _ = _ := by ac_rfl

private lemma cutoff_cmax_tendsto {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (fm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    Tendsto (fun R : ℝ => cmax ((Icc (-R) R).indicator f) x) atTop (𝓝 (cmax f x)) := by
  classical
  let g (R : ℝ) := (Icc (-R) R).indicator f
  have hn' (R : ℝ) (y : ℝ) : 0 ≤ g R y := by
    by_cases h : y ∈ Icc (-R) R <;> simp [g, h, hn y]
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb (R : ℝ) (y : ℝ) : |g R y| ≤ C := by
    by_cases h : y ∈ Icc (-R) R <;> simp [g, h, hC y, hc0]
  apply tendsto_order.2
  constructor
  · intro d hd
    have hx : ∃ r : {r : ℝ // 0 < r},
        d < (1 / (2 * (r : ℝ))) * (∫ y in (x - r)..(x + r), |f y|) := by
      by_contra! h
      exact hd.not_ge (ciSup_le h)
    obtain ⟨r, hr⟩ := hx
    have hr₀ : 0 < (r : ℝ) := r.2
    filter_upwards [eventually_ge_atTop (|x| + (r : ℝ))] with R hR
    have heq : (∫ y in (x - r)..(x + r), |g R y|) = ∫ y in (x - r)..(x + r), |f y| := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith : x - (r : ℝ) ≤ x + r)]
      exact fun y hy => congrArg abs (indicator_of_mem
        (show y ∈ Icc (-R) R from
          ⟨by linarith [hy.1, neg_abs_le x], by linarith [hy.2, le_abs_self x]⟩) _)
    exact hr.trans_le (heq ▸ average_le_cmax (hb R) x r)
  · intro d hd
    refine Eventually.of_forall fun R => ?_
    have h := cmax_le_add (hn' R) hn (fm.indicator measurableSet_Icc) fm (hb R) hC
      (ε := 0) (fun y => by
        by_cases hy : y ∈ Icc (-R) R <;> simp [g, hy, hn y]) x
    exact (by simpa using h : cmax (g R) x ≤ cmax f x).trans_lt hd

private lemma cmax_small_far {g : ℝ → ℝ} (hn : ∀ x, 0 ≤ g x)
    (gm : Measurable g) {C R : ℝ} (hC : ∀ x, |g x| ≤ C)
    (hs : ∀ x ∉ Icc (-R) R, g x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ x : ℝ, T ≤ |x| → cmax g x < ε := by
  classical
  have hgi : Integrable g := by
    have h : IntegrableOn g (Icc (-R) R) volume :=
      Measure.integrableOn_of_bounded (by simp) gm.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
    rw [← integrable_indicator_iff measurableSet_Icc] at h
    have eq : (Icc (-R) R).indicator g = g := by
      ext y
      by_cases hy : y ∈ Icc (-R) R <;> simp [hy, hs]
    rwa [eq] at h
  let I := ∫ y, g y
  have hI : 0 ≤ I := integral_nonneg hn
  refine ⟨R + I / ε + 1, fun x hx => ?_⟩
  have hgap : 0 < |x| - R := by linarith [div_nonneg hI he.le]
  have hf : cmax g x ≤ I / (2 * (|x| - R)) := by
    unfold cmax
    apply ciSup_le
    intro r
    have hr : 0 < (r : ℝ) := r.2
    have hden : 0 < 2 * (r : ℝ) := by positivity
    rw [one_div_mul_eq_div]
    by_cases hreach : |x| - R ≤ (r : ℝ)
    · have hib : (∫ y in (x - r)..(x + r), |g y|) ≤ I := by
        simp_rw [abs_of_nonneg (hn _)]
        rw [intervalIntegral.integral_of_le (by linarith : x - (r : ℝ) ≤ x + r)]
        exact setIntegral_le_integral hgi (Eventually.of_forall hn)
      exact (div_le_div_of_nonneg_right hib hden.le).trans
        (div_le_div_of_nonneg_left hI (by positivity) (by linarith))
    · have hz : (∫ y in (x - r)..(x + r), |g y|) = 0 := by
        trans ∫ _ in (x - r)..(x + r), (0 : ℝ)
        · apply intervalIntegral.integral_congr
          rw [uIcc_of_le (by linarith : x - (r : ℝ) ≤ x + r)]
          intro y hy
          have hy' : y ∉ Icc (-R) R := by
            intro h
            have habsy : |y| ≤ R := abs_le.mpr h
            have hd : |x - y| ≤ (r : ℝ) := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
            have hh := abs_add_le (x - y) y
            rw [sub_add_cancel] at hh
            linarith
          simp [hs y hy']
        · simp
      rw [hz, zero_div]
      positivity
  apply hf.trans_lt
  rw [div_lt_iff₀ (by positivity)]
  have hh := (div_le_iff₀ he).mp (show I / ε ≤ |x| - R - 1 by linarith)
  nlinarith

private lemma variation_with_ends (g : ℝ → ℝ) {p q x y : ℝ}
    (hxp : x ≤ p) (hpq : p ≤ q) (hqy : q ≤ y) :
    eVariationOn g (Icc p q) + edist (g p) (g x) + edist (g q) (g y) ≤
      eVariationOn g univ := by
  have h₁ := eVariationOn.edist_le g
    (show p ∈ Icc x p from ⟨hxp, le_rfl⟩) (show x ∈ Icc x p from ⟨le_rfl, hxp⟩)
  have h₂ := eVariationOn.edist_le g
    (show q ∈ Icc q y from ⟨le_rfl, hqy⟩) (show y ∈ Icc q y from ⟨hqy, le_rfl⟩)
  calc
    _ ≤ (eVariationOn g (Icc x p) + eVariationOn g (Icc p q)) + eVariationOn g (Icc q y) := by
      rw [add_comm (eVariationOn g (Icc p q))]
      exact add_le_add (add_le_add h₁ le_rfl) h₂
    _ = eVariationOn g (Icc x y) := by
      rw [← eVariationOn.union g (isGreatest_Icc hxp) (isLeast_Icc hpq),
        Icc_union_Icc_eq_Icc hxp hpq,
        ← eVariationOn.union g (isGreatest_Icc (hxp.trans hpq)) (isLeast_Icc hqy),
        Icc_union_Icc_eq_Icc (hxp.trans hpq) hqy]
    _ ≤ _ := eVariationOn.mono _ (subset_univ _)

private lemma compact_variation_with_ends {g : ℝ → ℝ} (hn : ∀ x, 0 ≤ g x)
    (gm : Measurable g) {C R : ℝ} (hC : ∀ x, |g x| ≤ C)
    (hs : ∀ x ∉ Icc (-R) R, g x = 0) {p q : ℝ} (hpq : p ≤ q) :
    eVariationOn (cmax g) (Icc p q) + ENNReal.ofReal (cmax g p + cmax g q) ≤
      eVariationOn (cmax g) univ := by
  have ht (σ : ℝ) (hσ : |σ| = 1) :
      Tendsto (fun t : ℝ => cmax g (σ * t)) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · exact fun b hb => Eventually.of_forall fun _ => hb.trans_le (cmax_nonneg hC _)
    · intro ε he
      obtain ⟨T, hT⟩ := cmax_small_far hn gm hC hs he
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hT _ (by simpa [abs_mul, hσ] using ht.trans (le_abs_self t))
  have hp := (tendsto_const_nhds (x := cmax g p)).edist (ht (-1) (by norm_num))
  have hq := (tendsto_const_nhds (x := cmax g q)).edist (ht 1 (by norm_num))
  have hlim : Tendsto
      (fun t : ℝ => eVariationOn (cmax g) (Icc p q) +
        edist (cmax g p) (cmax g (-t)) + edist (cmax g q) (cmax g t))
      atTop (𝓝 (eVariationOn (cmax g) (Icc p q) +
        edist (cmax g p) 0 + edist (cmax g q) 0)) := by
    simpa only [neg_one_mul, one_mul] using (tendsto_const_nhds.add hp).add hq
  rw [ENNReal.ofReal_add (cmax_nonneg hC p) (cmax_nonneg hC q), ← add_assoc]
  have hh := le_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (-p), eventually_ge_atTop q] with t hp' hq'
    exact variation_with_ends (cmax g) (by linarith) hpq hq')
  simpa [edist_dist, Real.dist_eq, abs_of_nonneg (cmax_nonneg hC p),
    abs_of_nonneg (cmax_nonneg hC q)] using hh

private lemma midpoint_le_cmax {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x)
    (fm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {a b : ℝ} (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atBot (𝓝 b)) (x : ℝ) :
    (a + b) / 2 ≤ cmax f x := by
  apply le_of_forall_lt
  intro d hd
  let ε := ((a + b) / 2 - d) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨u, hu⟩ := eventually_atTop.1 (ha.eventually_const_lt (show a - ε < a by linarith))
  obtain ⟨t, ht⟩ := eventually_atBot.1 (hb.eventually_const_lt (show b - ε < b by linarith))
  let v := min t u
  let error := (v - x) * (b - ε) + (x - u) * (a - ε)
  have hv₁ : v ≤ t := min_le_left _ _
  have hv₂ : v ≤ u := min_le_right _ _
  have hden : 0 < 2 * ((a + b) / 2 - ε - d) := by dsimp [ε]; linarith
  let R := max (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))) + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_left (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))),
      abs_nonneg (v - x), abs_nonneg (u - x)]
  have hRv : x - R ≤ v := by
    dsimp [R]
    linarith [le_max_left (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))),
      neg_abs_le (v - x), abs_nonneg (u - x)]
  have huR : u ≤ x + R := by
    dsimp [R]
    linarith [le_max_left (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))),
      le_abs_self (u - x), abs_nonneg (v - x)]
  have hbi := interval_integrable_bound fm hC (x - R) v
  have hmi := interval_integrable_bound fm hC v u
  have hai := interval_integrable_bound fm hC u (x + R)
  have hleft : (v - (x - R)) * (b - ε) ≤ ∫ y in (x - R)..v, f y := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hRv intervalIntegrable_const hbi
        (fun y hy => (ht y (hy.2.trans hv₁)).le)
  have hright : (x + R - u) * (a - ε) ≤ ∫ y in u..(x + R), f y := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on huR intervalIntegrable_const hai
        (fun y hy => (hu y hy.1).le)
  have hmid := intervalIntegral.integral_nonneg (μ := volume) hv₂ (fun y _ => hn y)
  have hs := intervalIntegral.integral_add_adjacent_intervals hbi (hmi.trans hai)
  rw [← intervalIntegral.integral_add_adjacent_intervals hmi hai] at hs
  have hh := average_le_cmax hC x ⟨R, hR⟩
  change (1 / (2 * R)) * (∫ y in (x - R)..(x + R), |f y|) ≤ cmax f x at hh
  simp_rw [abs_of_nonneg (hn _)] at hh
  refine lt_of_lt_of_le ?_ hh
  rw [one_div_mul_eq_div, lt_div_iff₀ (by linarith)]
  have herr : |error| < R * (2 * ((a + b) / 2 - ε - d)) := by
    rw [← div_lt_iff₀ hden]
    dsimp [R]
    linarith [le_max_right (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d)))]
  exact lt_of_lt_of_le (by dsimp [error] at herr; nlinarith [neg_abs_le error])
    (show (v - (x - R)) * (b - ε) + (x + R - u) * (a - ε) ≤
        ∫ y in (x - R)..(x + R), f y by linarith)

private lemma tail_average_lower {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x)
    (fm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {x d : ℝ}
    (hl : ∀ y ∈ Icc (x - 1) (x + 1), d ≤ f y) : d ≤ cmax f x := by
  have h := intervalIntegral.integral_mono_on (by linarith : x - 1 ≤ x + 1)
    (f := fun _ => d) intervalIntegrable_const (interval_integrable_bound fm hC _ _) hl
  rw [intervalIntegral.integral_const, smul_eq_mul, show x + 1 - (x - 1) = 2 by ring] at h
  have hh := average_le_cmax hC x ⟨1, zero_lt_one⟩
  change 1 / (2 * (1 : ℝ)) * (∫ y in (x - 1)..(x + 1), |f y|) ≤ cmax f x at hh
  simp_rw [abs_of_nonneg (hn _)] at hh
  linarith

private lemma interval_bound (cert : H1) (approx : H2) (atoms : H3) {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hv : BoundedVariationOn f univ)
    {a b : ℝ} (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atBot (𝓝 b))
    {p q : ℝ} (hpq : p ≤ q) :
    eVariationOn (cmax f) (Icc p q) + ENNReal.ofReal (cmax f p + cmax f q) ≤
      eVariationOn f univ + ENNReal.ofReal (b + a) := by
  classical
  let g (R : ℝ) := (Icc (-R) R).indicator f
  obtain ⟨C, hC⟩ := bv_bound hv hn
  have fm := bv_measurable hv
  have ht (x : ℝ) : Tendsto (fun R : ℝ => cmax (g R) x) atTop (𝓝 (cmax f x)) :=
    cutoff_cmax_tendsto hn fm hC x
  have hA : Tendsto (fun R : ℝ => ENNReal.ofReal (cmax (g R) p + cmax (g R) q)) atTop
      (𝓝 (ENNReal.ofReal (cmax f p + cmax f q))) := ENNReal.tendsto_ofReal ((ht p).add (ht q))
  have hB : Tendsto (fun R : ℝ => eVariationOn f univ + ENNReal.ofReal (f (-R) + f R)) atTop
      (𝓝 (eVariationOn f univ + ENNReal.ofReal (b + a))) :=
    tendsto_const_nhds.add (ENNReal.tendsto_ofReal ((hb.comp tendsto_neg_atTop_atBot).add ha))
  apply variation_add_le_of_pointwise (nonempty_Icc.mpr hpq) (fun x _ => ht x) hA hB
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have g₀ (y : ℝ) : 0 ≤ g R y := by
    by_cases h : y ∈ Icc (-R) R <;> simp [g, h, hn]
  have g₁ (y : ℝ) (hy : y ∉ Icc (-R) R) : g R y = 0 := indicator_of_notMem hy _
  have hcut := cutoff_variation hn (show -R ≤ R by linarith)
  have gv : BoundedVariationOn (g R) univ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hv, ENNReal.ofReal_ne_top⟩) hcut
  obtain ⟨D, hD⟩ := bv_bound gv g₀
  exact (compact_variation_with_ends g₀ (bv_measurable gv) hD g₁ hpq).trans
    ((compact_contraction cert approx atoms g₀ gv ⟨R, g₁⟩).trans hcut)

private lemma nonnegative_contraction (cert : H1) (approx : H2) (atoms : H3) {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hv : BoundedVariationOn f univ)
    {a b : ℝ} (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atBot (𝓝 b)) :
    eVariationOn (cmax f) univ + ENNReal.ofReal (|a - b| / 2) ≤ eVariationOn f univ := by
  have ha₀ : 0 ≤ a := ge_of_tendsto ha (Eventually.of_forall hn)
  have hb₀ : 0 ≤ b := ge_of_tendsto hb (Eventually.of_forall hn)
  obtain ⟨C, hC⟩ := bv_bound hv hn
  have fm := bv_measurable hv
  have hm (x : ℝ) := midpoint_le_cmax hn fm hC ha hb x
  have hI (p₀ q₀ : ℝ) (hpq : p₀ ≤ q₀) :
      eVariationOn (cmax f) (Icc p₀ q₀) + ENNReal.ofReal (max a b + (a + b) / 2) ≤
        eVariationOn f univ + ENNReal.ofReal (b + a) := by
    have h (ε : ℝ) (he : 0 < ε) :
        eVariationOn (cmax f) (Icc p₀ q₀) +
          ENNReal.ofReal (max a b + (a + b) / 2 - ε) ≤
        eVariationOn f univ + ENNReal.ofReal (b + a) := by
      obtain ⟨u, hu⟩ := eventually_atTop.1 (ha.eventually_const_lt (show a - ε < a by linarith))
      obtain ⟨t, ht⟩ := eventually_atBot.1 (hb.eventually_const_lt (show b - ε < b by linarith))
      let p := min p₀ (t - 1)
      let q := max q₀ (u + 1)
      have hp : p ≤ p₀ := min_le_left _ _
      have hq : q₀ ≤ q := le_max_left _ _
      have hp' : p + 1 ≤ t := by linarith [min_le_right p₀ (t - 1)]
      have hq' : u ≤ q - 1 := by linarith [le_max_right q₀ (u + 1)]
      have hpM : b - ε ≤ cmax f p :=
        tail_average_lower hn fm hC (fun y hy => (ht y (hy.2.trans hp')).le)
      have hqM : a - ε ≤ cmax f q :=
        tail_average_lower hn fm hC (fun y hy => (hu y (hq'.trans hy.1)).le)
      have hsum : max a b + (a + b) / 2 - ε ≤ cmax f p + cmax f q := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]
          linarith [hm q]
        · rw [max_eq_left hba]
          linarith [hm p]
      exact (add_le_add (eVariationOn.mono _ (Icc_subset_Icc hp hq))
        (ENNReal.ofReal_le_ofReal hsum)).trans (interval_bound cert approx atoms hn hv ha hb
          (hp.trans (hpq.trans hq)))
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := (tendsto_const_nhds (x := eVariationOn (cmax f) (Icc p₀ q₀))).add
      (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := max a b + (a + b) / 2)).sub ht))
    have hh := le_of_tendsto hlim (Eventually.of_forall fun n => h _ (by positivity))
    simpa using hh
  have hfull : eVariationOn (cmax f) univ + ENNReal.ofReal (max a b + (a + b) / 2) ≤
      eVariationOn f univ + ENNReal.ofReal (b + a) := by
    nth_rw 1 [eVariationOn]
    let : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ (univ : Set ℝ) }) :=
      ⟨⟨0, ⟨fun _ => 0, monotone_const, fun _ => mem_univ _⟩⟩⟩
    rw [ENNReal.iSup_add]
    apply iSup_le
    rintro ⟨n, u, hu, _⟩
    refine (add_le_add ?_ le_rfl).trans (hI (u 0) (u n) (hu (Nat.zero_le n)))
    exact eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _)
      (fun i hi => ⟨hu (Nat.zero_le i), hu hi⟩)
  have hmax : max a b + (a + b) / 2 = |a - b| / 2 + (b + a) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  rw [hmax, ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc] at hfull
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hfull

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2407_06734.main := by
  intro cert approx atoms f hv a b ha hb
  let g (x : ℝ) := |f x|
  have habs : LipschitzWith 1 (abs : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using abs_abs_sub_abs_le x y
  have hgv : eVariationOn g univ ≤ eVariationOn f univ := by
    simpa [g, Function.comp_def] using
      habs.lipschitzOnWith.comp_eVariationOn_le (g := f) (mapsTo_univ f univ)
  have hmax : cmax g = cmax f := by
    ext x
    simp [cmax, g]
  have h := nonnegative_contraction cert approx atoms (f := g) (fun x => abs_nonneg (f x))
    (ne_top_of_le_ne_top hv hgv) ha.abs hb.abs
  rw [hmax] at h
  exact h.trans hgv

end OMA.R_arxiv_2407_06734_R1
