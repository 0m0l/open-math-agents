import OMAStatements.S_mo_290597

namespace OMA.P_mo_290597

open OMA.S_mo_290597
open scoped BigOperators Topology
open Filter

variable {n : ℕ} {ι : Type}

lemma value_le [Fintype ι] [Nonempty ι] (p : ι → Form n) (x : Point n) (i : ι) :
    value p x ≤ p i x :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

lemma value_attained [Fintype ι] [Nonempty ι] (p : ι → Form n) (x : Point n) :
    ∃ i, value p x = p i x := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image fun i => p i x) (Finset.univ_nonempty.image _))
  exact ⟨i, hi.symm⟩

lemma along (a : Form n) (x v : Point n) (t : ℝ) :
    a (x + t • v) = a x + t * a.linear v := by
  have h := a.map_vadd x (t • v)
  simpa [vadd_eq_add, add_comm, smul_eq_mul] using h

lemma continuous_along (a : Form n) (x v : Point n) :
    Continuous (fun t : ℝ => a (x + t • v)) := by
  simp_rw [along]
  exact continuous_const.add (continuous_id.mul continuous_const)

lemma exists_positive_of_eventually {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ t > 0, P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t :=
    h.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hpos.and h').exists

lemma midpoint_binomial (l r : Form n) (x v : Point n) (t : ℝ) :
    min (l (x + t • v)) (r (x + t • v)) +
      min (l (x + (-t) • v)) (r (x + (-t) • v)) ≤ 2 * min (l x) (r x) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_min
  · have h := add_le_add
      (min_le_left (l (x + t • v)) (r (x + t • v)))
      (min_le_left (l (x + (-t) • v)) (r (x + (-t) • v)))
    simp only [along] at h ⊢
    linarith
  · have h := add_le_add
      (min_le_right (l (x + t • v)) (r (x + t • v)))
      (min_le_right (l (x + (-t) • v)) (r (x + (-t) • v)))
    simp only [along] at h ⊢
    linarith

lemma midpoint_binomial_strict (l r : Form n) (x v : Point n) {t : ℝ} (ht : 0 < t)
    (h : l x = r x) (hv : l.linear v ≠ r.linear v) :
    min (l (x + t • v)) (r (x + t • v)) +
      min (l (x + (-t) • v)) (r (x + (-t) • v)) < 2 * min (l x) (r x) := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · have h' := add_le_add
      (min_le_left (l (x + t • v)) (r (x + t • v)))
      (min_le_right (l (x + (-t) • v)) (r (x + (-t) • v)))
    simp only [along] at h' ⊢
    rw [h, min_self]
    rw [h] at h'
    nlinarith [mul_pos ht (sub_pos.mpr hv)]
  · have h' := add_le_add
      (min_le_right (l (x + t • v)) (r (x + t • v)))
      (min_le_left (l (x + (-t) • v)) (r (x + (-t) • v)))
    simp only [along] at h' ⊢
    rw [h, min_self]
    rw [h] at h'
    nlinarith [mul_pos ht (sub_pos.mpr hv)]

lemma no_bend_linear [Fintype ι] [Nonempty ι] (p : ι → Form n)
    (x v : Point n) (hb : x ∉ Bend p) :
    ∃ t : ℝ, 0 < t ∧ value p (x + t • v) + value p (x + (-t) • v) = 2 * value p x := by
  classical
  obtain ⟨i, hi⟩ := value_attained p x
  have hle j := (value_le p x j)
  simp_rw [hi] at hle
  have hnear (j : ι) : ∀ᶠ t : ℝ in 𝓝 0, p i (x + t • v) ≤ p j (x + t • v) := by
    rcases (hle j).lt_or_eq with hj | hj
    · have hc := (continuous_along (p i) x v).continuousAt.eventually_lt
          (continuous_along (p j) x v).continuousAt
          (by simpa using hj : p i (x + (0 : ℝ) • v) < p j (x + (0 : ℝ) • v))
      exact hc.mono fun _ h => h.le
    · have hl : (p i).linear = (p j).linear :=
        not_ne_iff.mp fun h => hb ⟨i, j, h, hj, hle⟩
      exact Filter.Eventually.of_forall fun t => by simp only [along, hj, hl, le_refl]
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, p i (x + t • v) ≤ p j (x + t • v) :=
    Filter.eventually_all.mpr hnear
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, p i (x + (-t) • v) ≤ p j (x + (-t) • v) :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa only [neg_zero] using
        (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto).eventually hall
  obtain ⟨t, ht, hp, hm⟩ := exists_positive_of_eventually (hall.and hneg)
  have hv (y : Point n) (h : ∀ j, p i y ≤ p j y) : value p y = p i y := by
    obtain ⟨j, hj⟩ := value_attained p y
    exact le_antisymm (value_le p y i) (hj ▸ h j)
  refine ⟨t, ht, ?_⟩
  rw [hv _ hp, hv _ hm, hi]
  simp only [along]
  ring

/-- A nonconstant binomial forces a strict midpoint inequality across its zero hyperplane. -/
lemma factor_zero_mem_bend [Fintype ι] [Nonempty ι] {k : ℕ} (p : ι → Form n)
    (l r : Fin k → Form n) (h : ∀ x, value p x = ∑ i, min (l i x) (r i x))
    (i : Fin k) (v : Point n) (hv : (l i).linear v ≠ (r i).linear v)
    (x : Point n) (hx : l i x = r i x) : x ∈ Bend p := by
  classical
  by_contra hb
  obtain ⟨t, ht, he⟩ := no_bend_linear p x v hb
  have hstrict := Finset.sum_lt_sum
    (fun j (_ : j ∈ Finset.univ) => midpoint_binomial (l j) (r j) x v t)
    ⟨i, Finset.mem_univ _, midpoint_binomial_strict (l i) (r i) x v (t := t) ht hx hv⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h, ← h, ← h] at hstrict
  exact (ne_of_lt hstrict) he

/-- Finitely many affine forms that are individually nonzero on a hyperplane
are simultaneously nonzero at some point of that hyperplane. -/
lemma simultaneous_nonzero {κ : Type} (a : κ → Form n) (d : Form n) (s : Finset κ)
    (hzero : ∃ x, d x = 0)
    (h : ∀ i ∈ s, ∃ x, d x = 0 ∧ a i x ≠ 0) :
    ∃ x, d x = 0 ∧ ∀ i ∈ s, a i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨x, hx⟩ := hzero
      exact ⟨x, hx, by simp⟩
  | @insert i s his ih =>
      obtain ⟨x, hx, hs⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      obtain ⟨y, hy, hiy⟩ := h i (Finset.mem_insert_self i s)
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ s, a j (x + t • (y - x)) ≠ 0 := by
        apply (Finset.eventually_all s).2
        intro j hj
        exact (continuous_along (a j) x (y - x)).continuousAt.eventually_ne
          (by simpa using hs j hj)
      by_cases hi : a i x = 0
      · obtain ⟨t, ht, hts⟩ := exists_positive_of_eventually hnear
        refine ⟨x + t • (y - x), ?_, ?_⟩
        · have hd : d.linear (y - x) = 0 := by
            simpa [hx, hy, vsub_eq_sub] using d.linearMap_vsub y x
          simp [along, hx, hd]
        · intro j hj
          rcases Finset.mem_insert.mp hj with he | hj
          · subst j
            have ha : (a i).linear (y - x) ≠ 0 := by
              have ha := (a i).linearMap_vsub y x
              rw [vsub_eq_sub, vsub_eq_sub, hi, sub_zero] at ha
              rw [ha]
              exact hiy
            simpa [along, hi] using mul_ne_zero ht.ne' ha
          · exact hts j hj
      · refine ⟨x, hx, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hs j hj

lemma zero_point (d : Form n) (v : Point n) (hv : d.linear v ≠ 0) (x : Point n) :
    d (x + (-d x / d.linear v) • v) = 0 := by
  rw [along, div_mul_cancel₀ _ hv]
  ring

lemma proportional (d e : Form n) (v : Point n) (hv : d.linear v ≠ 0)
    (h : ∀ x, d x = 0 → e x = 0) (he : e.linear ≠ 0) :
    ∃ scale : ℝ, scale ≠ 0 ∧ ∀ x, e x = scale * d x := by
  have heq (x : Point n) : e x = (e.linear v / d.linear v) * d x := by
    have hh := h _ (zero_point d v hv x)
    rw [along] at hh
    have hh' : -d x / d.linear v * e.linear v = -(e.linear v / d.linear v * d x) := by
      ring
    rw [hh'] at hh
    linarith
  refine ⟨_, ?_, heq⟩
  intro h0
  apply he
  apply LinearMap.ext
  intro x
  have h1 := heq x
  have h2 := heq 0
  simp only [h0, zero_mul] at h1 h2
  have h3 := e.linearMap_vsub x 0
  simpa [vsub_eq_sub, h1, h2] using h3

lemma factor_candidates [Fintype ι] [Nonempty ι] {k : ℕ} (p : ι → Form n)
    (l r : Fin k → Form n) (h : ∀ x, value p x = ∑ i, min (l i x) (r i x))
    (i : Fin k) :
    ∃ (b : Form n) (j : ι × ι) (w : ℝ), 0 ≤ w ∧
      ∀ x, min (l i x) (r i x) = b x + w * hinge p j x := by
  classical
  let d := l i - r i
  by_cases hd : d.linear = 0
  · have hconst (x : Point n) : d x = d 0 := by
      simpa [hd] using along d 0 x 1
    have aux (x : Point n) : l i x - r i x = d 0 := hconst x
    obtain ⟨j⟩ := ‹Nonempty ι›
    by_cases h0 : d 0 ≤ 0
    · refine ⟨l i, (j,j), 0, le_rfl, fun x => ?_⟩
      simp [min_eq_left (show l i x ≤ r i x by linarith [aux x])]
    · refine ⟨r i, (j,j), 0, le_rfl, fun x => ?_⟩
      simp [min_eq_right (show r i x ≤ l i x by linarith [aux x])]
  · obtain ⟨v, hv⟩ : ∃ v, d.linear v ≠ 0 := by
      by_contra! hz
      exact hd (LinearMap.ext hz)
    have hv' : (l i).linear v ≠ (r i).linear v := by
      intro he
      apply hv
      change (l i).linear v - (r i).linear v = 0
      rw [he, sub_self]
    let θ : ι × ι → Form n := fun j => p j.1 - p j.2
    let s := Finset.univ.filter fun j : ι × ι => (p j.1).linear ≠ (p j.2).linear
    have hcover (x : Point n) (hx : d x = 0) : ∃ j ∈ s, θ j x = 0 := by
      have hx' : l i x = r i x := sub_eq_zero.mp hx
      obtain ⟨a, b, hab, he, _⟩ := factor_zero_mem_bend p l r h i v hv' x hx'
      exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, sub_eq_zero.mpr he⟩
    obtain ⟨j, hj, hz⟩ : ∃ j ∈ s, ∀ x, d x = 0 → θ j x = 0 := by
      by_contra! hn
      obtain ⟨x, hx, hne⟩ := simultaneous_nonzero θ d s ⟨_, zero_point d v hv 0⟩ hn
      obtain ⟨j, hj, hjx⟩ := hcover x hx
      exact hne j hj hjx
    have hθ : (θ j).linear ≠ 0 := by
      change (p j.1).linear - (p j.2).linear ≠ 0
      exact sub_ne_zero.mpr (Finset.mem_filter.mp hj).2
    obtain ⟨scale, hscale, he⟩ := proportional d (θ j) v hv hz hθ
    have rep (j' : ι × ι) (w : ℝ) (hw : 0 ≤ w)
        (hq : ∀ x, d x = w * (p j'.1 x - p j'.2 x)) :
        ∀ x, min (l i x) (r i x) = r i x + w * hinge p j' x := by
      intro x
      unfold hinge
      rw [mul_min_of_nonneg _ _ hw, mul_zero, ← hq]
      change min (l i x) (r i x) = r i x + min (l i x - r i x) 0
      rcases le_total (l i x) (r i x) with h' | h'
      · rw [min_eq_left h', min_eq_left (sub_nonpos.mpr h')]
        ring
      · rw [min_eq_right h', min_eq_right (sub_nonneg.mpr h'), add_zero]
    rcases lt_or_gt_of_ne hscale with hn | hp
    · refine ⟨r i, (j.2,j.1), (-scale)⁻¹, inv_nonneg.mpr (by linarith), ?_⟩
      apply rep _ _ (inv_nonneg.mpr (by linarith))
      intro x
      have he' : p j.1 x - p j.2 x = scale * d x := he x
      field_simp
      linarith
    · refine ⟨r i, j, scale⁻¹, inv_nonneg.mpr hp.le, ?_⟩
      apply rep _ _ (inv_nonneg.mpr hp.le)
      intro x
      have he' : p j.1 x - p j.2 x = scale * d x := he x
      field_simp
      linarith

def affineEval (x : Point n) : Form n →+ ℝ where
  toFun a := a x
  map_zero' := rfl
  map_add' _ _ := rfl

lemma affine_sum_apply {κ : Type} (s : Finset κ) (a : κ → Form n) (x : Point n) :
    (∑ i ∈ s, a i) x = ∑ i ∈ s, a i x :=
  map_sum (affineEval x) _ _

lemma affine_coords (a : Form n) (x : Point n) :
    a x = a 0 + ∑ i, a.linear (Pi.single i 1) * x i := by
  classical
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  calc
    a x = a 0 + a.linear x := by simpa using along a 0 x 1
    _ = _ := by
      conv_lhs => rw [hx]
      simp [map_sum, smul_eq_mul, mul_comm]

lemma factor_iff_weighted [Fintype ι] [Nonempty ι] (p : ι → Form n) :
    BinomialFactorable (value p) ↔
      ∃ (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ), (∀ j, 0 ≤ w j) ∧
        ∀ x, value p x = b + (∑ i, u i * x i) + ∑ j, w j * hinge p j x := by
  classical
  constructor
  · rintro ⟨k, l, r, he⟩
    choose b h q hq hre using factor_candidates p l r he
    let a := ∑ i, b i
    let w := fun j => ∑ i : Fin k, if h i = j then q i else 0
    refine ⟨a 0, fun i => a.linear (Pi.single i 1), w, fun j => ?_, fun x => ?_⟩
    · exact Finset.sum_nonneg fun i _ => by split <;> simp [hq i]
    · rw [← affine_coords a, he]
      simp_rw [hre]
      rw [Finset.sum_add_distrib]
      change _ = (∑ i, b i) x + _
      rw [affine_sum_apply]
      congr 1
      symm
      simp only [w, Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset (ι × ι))),
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rintro ⟨b, u, w, hw, he⟩
    let a : Form n := AffineMap.const ℝ (Point n) b + ∑ i, u i • AffineMap.proj i
    let l : Option (ι × ι) → Form n := fun j => j.elim a fun h => w h • (p h.1 - p h.2)
    let r : Option (ι × ι) → Form n := fun j => j.elim a fun _ => 0
    let e := Fintype.equivFin (Option (ι × ι))
    refine ⟨_, l ∘ e.symm, r ∘ e.symm, fun x => ?_⟩
    have hsum := Equiv.sum_comp e.symm (fun j => min (l j x) (r j x))
    trans ∑ j : Option (ι × ι), min (l j x) (r j x)
    swap
    · simpa only [Function.comp_apply] using hsum.symm
    rw [Fintype.sum_option, he]
    have ha : a x = b + ∑ i, u i * x i := by
      simp [a, affine_sum_apply, smul_eq_mul]
    change _ = min (a x) (a x) + ∑ j, min ((w j • (p j.1 - p j.2)) x) 0
    rw [min_self, ha]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold hinge
    rw [mul_min_of_nonneg _ _ (hw j), mul_zero]
    rfl

noncomputable def featureEquation (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ)
    [Fintype ι] : Features n ι →ₗ[ℝ] ℝ :=
  LinearMap.proj (.inr none) - (b • LinearMap.proj (.inl none) +
    (∑ i, u i • LinearMap.proj (.inl (some i))) +
      ∑ h, w h • LinearMap.proj (.inr (some h)))

lemma featureEquation_apply [Fintype ι] [Nonempty ι] (p : ι → Form n) (x : Point n)
    (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ) :
    featureEquation b u w (features p x) =
      value p x - (b + (∑ i, u i * x i) + ∑ j, w j * hinge p j x) := by
  simp [featureEquation, features, LinearMap.sum_apply, smul_eq_mul]

lemma finite_test [Fintype ι] [Nonempty ι] (p : ι → Form n) :
    ∃ s : Finset (Point n),
      Submodule.span ℝ (features p '' (↑s : Set (Point n))) =
        Submodule.span ℝ (Set.range (features p)) ∧
      (BinomialFactorable (value p) ↔
        ∃ (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ), (∀ h, 0 ≤ w h) ∧
          ∀ x ∈ s, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x) := by
  classical
  let V := Submodule.span ℝ (Set.range (features p))
  have hfg : V.FG := isNoetherian_def.mp inferInstance V
  obtain ⟨v, hv, hvspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have preimages : ∀ f : v, ∃ x, features p x = f.val :=
    fun f => hv (by exact f.property)
  choose point hpoint using preimages
  let s : Finset (Point n) := Finset.univ.image point
  have hs : features p '' (↑s : Set (Point n)) = (↑v : Set (Features n ι)) := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hpoint]
      exact g.property
    · intro hf
      exact ⟨point ⟨f, hf⟩, Finset.mem_image.mpr ⟨⟨f,hf⟩, Finset.mem_univ _, rfl⟩,
        hpoint ⟨f,hf⟩⟩
  refine ⟨s, by rw [hs, ← hvspan], ?_⟩
  rw [factor_iff_weighted]
  constructor
  · rintro ⟨b, u, w, hw, he⟩
    exact ⟨b, u, w, hw, fun x _ => he x⟩
  · rintro ⟨b, u, w, hw, he⟩
    refine ⟨b, u, w, hw, fun x => ?_⟩
    have hs' : Submodule.span ℝ (features p '' (↑s : Set (Point n))) = V := by rw [hs, ← hvspan]
    have hker : V ≤ (featureEquation b u w).ker := by
      rw [← hs', Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      change features p y ∈ (featureEquation b u w).ker
      rw [LinearMap.mem_ker, featureEquation_apply, he y hy, sub_self]
    have hx := hker (Submodule.subset_span (Set.mem_range_self x))
    rw [LinearMap.mem_ker, featureEquation_apply, sub_eq_zero] at hx
    exact hx

/-- Scaling removes the constant terms, so the odd part of a homogeneous
binomial sum is linear. -/
lemma homogeneous_odd_add {f : Point n → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (h : BinomialFactorable f) (x y : Point n) :
    f (x + y) - f (-(x + y)) = (f x - f (-x)) + (f y - f (-y)) := by
  obtain ⟨k, l, r, he⟩ := h
  have linearPart (z : Point n) : f z = ∑ i, min ((l i).linear z) ((r i).linear z) := by
    let g (t : ℝ) := ∑ i, min ((l i).linear z + t * l i 0) ((r i).linear z + t * r i 0)
    have hg : Continuous g := by
      unfold g
      fun_prop
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hconst : g =ᶠ[𝓝[>] (0 : ℝ)] fun _ => f z := hpos.mono fun t ht => by
      have hh := he (t⁻¹ • z)
      rw [hf _ (inv_nonneg.mpr ht.le)] at hh
      have hh' := congrArg (t * ·) hh
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, Finset.mul_sum] at hh'
      rw [hh']
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_min_of_nonneg _ _ ht.le]
      have hscale (a : Form n) : t * a (t⁻¹ • z) = a.linear z + t * a 0 := by
        have ha := along a 0 z t⁻¹
        rw [zero_add] at ha
        rw [ha, mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, add_comm]
      rw [hscale, hscale]
    have hg' : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hf' : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (f z)) :=
      tendsto_const_nhds.congr' hconst.symm
    simpa [g] using tendsto_nhds_unique hf' hg'
  have hodd (z : Point n) : f z - f (-z) = ∑ i, ((l i).linear z + (r i).linear z) := by
    rw [linearPart z, linearPart (-z), ← Finset.sum_sub_distrib]
    simp only [map_neg]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total ((l i).linear z) ((r i).linear z) with hle | hle
    · rw [min_eq_left hle, min_eq_right (neg_le_neg hle)]
      ring
    · rw [min_eq_right hle, min_eq_left (neg_le_neg hle)]
      ring
  simp only [hodd, map_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def exponent (extra : Bool) (i j k : Fin 3) : ℕ :=
  1 + (if k = j then 0 else 1) + (if extra = true ∧ k = 0 then 0 else 1) +
    (if k = i then if extra then 2 else 1 else 0)

lemma exponent_pos (extra : Bool) (i j k : Fin 3) : 0 < exponent extra i j k := by
  unfold exponent
  omega

lemma fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  omega

lemma zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
lemma zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
lemma one_ne_zero : (1 : Fin 3) ≠ 0 := by decide
lemma one_ne_two : (1 : Fin 3) ≠ 2 := by decide
lemma two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
lemma two_ne_one : (2 : Fin 3) ≠ 1 := by decide

lemma exponent_degree (extra : Bool) (i j : Fin 3) : ∑ k, exponent extra i j k = 9 := by
  rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;> cases extra <;>
    norm_num [Fin.sum_univ_three, exponent, zero_ne_one, zero_ne_two, one_ne_zero, one_ne_two,
      two_ne_zero, two_ne_one]

def pairIndex : Fin 9 ≃ Fin 3 × Fin 3 := (@finProdFinEquiv 3 3).symm

noncomputable def samplePolynomial (extra : Bool) (s : Fin 9) : Form 3 :=
  monomial (exponent extra (pairIndex s).1 (pairIndex s).2) 0

noncomputable def base (extra : Bool) (x : Point 3) : ℝ :=
  3 * (x 0 + x 1 + x 2) - (if extra then x 0 else 0)

def mult (extra : Bool) : ℝ := if extra then 2 else 1

lemma mult_pos (extra : Bool) : 0 < mult extra := by cases extra <;> norm_num [mult]

lemma example_apply (extra : Bool) (i j : Fin 3) (x : Point 3) :
    samplePolynomial extra (pairIndex.symm (i,j)) x = base extra x + mult extra * x i - x j := by
  simp only [samplePolynomial, Equiv.apply_symm_apply, monomial]
  rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;> cases extra <;>
    norm_num [base, mult, exponent, Fin.sum_univ_three, affine_sum_apply, smul_eq_mul,
      zero_ne_one, zero_ne_two, one_ne_zero, one_ne_two, two_ne_zero, two_ne_one] <;> ring

lemma example_apply_index (extra : Bool) (s : Fin 9) (x : Point 3) :
    samplePolynomial extra s x = base extra x + mult extra * x (pairIndex s).1 - x (pairIndex s).2 := by
  simpa using example_apply extra (pairIndex s).1 (pairIndex s).2 x

noncomputable def low (x : Point 3) : ℝ := min (x 0) (min (x 1) (x 2))
noncomputable def high (x : Point 3) : ℝ := max (x 0) (max (x 1) (x 2))

lemma low_le (x : Point 3) (i : Fin 3) : low x ≤ x i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma le_high (x : Point 3) (i : Fin 3) : x i ≤ high x := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma low_attained (x : Point 3) : ∃ i, low x = x i := by
  unfold low
  rcases min_choice (x 0) (min (x 1) (x 2)) with h | h
  · exact ⟨0,h⟩
  · rcases min_choice (x 1) (x 2) with h' | h'
    · exact ⟨1,h.trans h'⟩
    · exact ⟨2,h.trans h'⟩

lemma high_attained (x : Point 3) : ∃ i, high x = x i := by
  unfold high
  rcases max_choice (x 0) (max (x 1) (x 2)) with h | h
  · exact ⟨0,h⟩
  · rcases max_choice (x 1) (x 2) with h' | h'
    · exact ⟨1,h.trans h'⟩
    · exact ⟨2,h.trans h'⟩

lemma example_value (extra : Bool) (x : Point 3) :
    value (samplePolynomial extra) x = base extra x + mult extra * low x - high x := by
  obtain ⟨i, hi⟩ := low_attained x
  obtain ⟨j, hj⟩ := high_attained x
  obtain ⟨s, hs⟩ := value_attained (samplePolynomial extra) x
  apply le_antisymm
  · simpa [example_apply, hi, hj] using value_le (samplePolynomial extra) x (pairIndex.symm (i,j))
  · rw [hs, example_apply_index]
    linarith [mul_le_mul_of_nonneg_left (low_le x (pairIndex s).1) (mult_pos extra).le,
      le_high x (pairIndex s).2]

lemma example_minimizes (extra : Bool) (x : Point 3) (s : Fin 9) :
    (∀ j, samplePolynomial extra s x ≤ samplePolynomial extra j x) ↔
      x (pairIndex s).1 = low x ∧ x (pairIndex s).2 = high x := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := value_attained (samplePolynomial extra) x
    have hh := le_antisymm (hj ▸ h j) (value_le (samplePolynomial extra) x s)
    rw [example_apply_index, example_value] at hh
    have hlo := low_le x (pairIndex s).1
    have hhi := le_high x (pairIndex s).2
    have hc := mult_pos extra
    constructor <;> by_contra! hn
    · have h' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hlo (Ne.symm hn)) hc
      linarith
    · have h' := mul_le_mul_of_nonneg_left hlo hc.le
      exact hn (by linarith)
  · rintro ⟨hl, hh⟩ j
    have he : samplePolynomial extra s x = value (samplePolynomial extra) x := by
      rw [example_apply_index, example_value, hl, hh]
    rw [he]
    exact value_le (samplePolynomial extra) x j

lemma example_ne_linear (extra : Bool) (i j k : Fin 3) (h : i ≠ j) :
    (samplePolynomial extra (pairIndex.symm (i,k))).linear ≠
      (samplePolynomial extra (pairIndex.symm (j,k))).linear ∧
    (samplePolynomial extra (pairIndex.symm (k,i))).linear ≠
      (samplePolynomial extra (pairIndex.symm (k,j))).linear := by
  have he {a b : Fin 9} (heq : (samplePolynomial extra a).linear = (samplePolynomial extra b).linear)
      (y : Point 3) : samplePolynomial extra a y = samplePolynomial extra b y := by
    have hzero (s : Fin 9) : samplePolynomial extra s 0 = 0 := by
      cases extra <;> simp [example_apply_index, base, mult]
    have ha := along (samplePolynomial extra a) 0 y 1
    have hb := along (samplePolynomial extra b) 0 y 1
    simp only [zero_add, one_smul, hzero, one_mul] at ha hb
    rw [ha, hb, heq]
  constructor <;> intro hf
  · have hh := he hf (Pi.single i (1 : ℝ))
    simp only [example_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm] at hh
    linarith [mult_pos extra]
  · have hh := he hf (Pi.single i (1 : ℝ))
    simp only [example_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm] at hh
    linarith

lemma tied_extreme (x : Point 3) {i j : Fin 3} (h : i ≠ j) (he : x i = x j) :
    x i = low x ∨ x i = high x := by
  by_contra! hn
  obtain ⟨a, ha⟩ := low_attained x
  obtain ⟨b, hb⟩ := high_attained x
  have hal : x a < x i := lt_of_le_of_ne (ha ▸ low_le x i) (ha ▸ hn.1.symm)
  have hbl : x i < x b := lt_of_le_of_ne (hb ▸ le_high x i) (hb ▸ hn.2)
  have hai : a ≠ i := fun hh => (ne_of_lt hal) (congrArg x hh)
  have haj : a ≠ j := fun hh => (ne_of_lt hal) ((congrArg x hh).trans he.symm)
  have hbi : b ≠ i := fun hh => (ne_of_lt hbl) (congrArg x hh).symm
  have hbj : b ≠ j := fun hh => (ne_of_lt hbl) (he.trans (congrArg x hh).symm)
  have hab : a ≠ b := fun hh => (ne_of_lt (hal.trans hbl)) (congrArg x hh)
  simp only [Fin.ne_iff_vne] at *
  omega

lemma example_bend (extra : Bool) (x : Point 3) :
    x ∈ Bend (samplePolynomial extra) ↔ ∃ i j : Fin 3, i ≠ j ∧ x i = x j := by
  constructor
  · rintro ⟨s,t,hst,he,hm⟩
    have hs := (example_minimizes extra x s).mp hm
    have ht := (example_minimizes extra x t).mp fun i => he ▸ hm i
    by_cases h : (pairIndex s).1 = (pairIndex t).1
    · refine ⟨_, _, ?_, hs.2.trans ht.2.symm⟩
      intro h'
      exact hst (by rw [pairIndex.injective (Prod.ext h h')])
    · exact ⟨_, _, h, hs.1.trans ht.1.symm⟩
  · rintro ⟨i,j,h,he⟩
    rcases tied_extreme x h he with hlo | hhi
    · obtain ⟨k,hk⟩ := high_attained x
      refine ⟨pairIndex.symm (i,k), pairIndex.symm (j,k),
        (example_ne_linear extra i j k h).1, by simp [example_apply, he], ?_⟩
      apply (example_minimizes extra x _).mpr
      simpa using And.intro hlo hk.symm
    · obtain ⟨k,hk⟩ := low_attained x
      refine ⟨pairIndex.symm (k,i), pairIndex.symm (k,j),
        (example_ne_linear extra i j k h).2, by simp [example_apply, he], ?_⟩
      apply (example_minimizes extra x _).mpr
      simpa using And.intro hk.symm hhi

lemma low_high_rescale (x : Point 3) (t : ℝ) (ht : 0 ≤ t) :
    low (t • x) = t * low x ∧ high (t • x) = t * high x := by
  simp [low, high, Pi.smul_apply, smul_eq_mul, mul_min_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]

lemma example_factorable : BinomialFactorable (value (samplePolynomial false)) := by
  let l : Fin 3 → Form 3 := fun i => (3 : ℝ) • AffineMap.proj i
  let r : Fin 3 → Form 3 := fun i => (2 : ℝ) • AffineMap.proj i + AffineMap.proj (i + 1)
  refine ⟨3, l, r, fun x => ?_⟩
  rw [example_value]
  rw [Fin.sum_univ_three]
  simp [base, mult, low, high, l, r, smul_eq_mul,
    show (0 : Fin 3) + 1 = 1 by decide,
    show (1 : Fin 3) + 1 = 2 by decide,
    show (2 : Fin 3) + 1 = 0 by decide]
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma example_not_factorable : ¬ BinomialFactorable (value (samplePolynomial true)) := by
  intro h
  have hh (t : ℝ) (ht : 0 ≤ t) (x : Point 3) :
      value (samplePolynomial true) (t • x) = t * value (samplePolynomial true) x := by
    rw [example_value, example_value, (low_high_rescale x t ht).1, (low_high_rescale x t ht).2]
    simp [base, Pi.smul_apply, smul_eq_mul]
    ring
  let x : Point 3 := fun i => if i = 0 then 1 else 0
  let y : Point 3 := fun i => if i = 1 then 1 else 0
  have he := homogeneous_odd_add hh h x y
  norm_num [example_value, x, y, base, mult, low, high, min_def, max_def,
    Pi.add_apply, Pi.neg_apply, zero_ne_one, zero_ne_two, one_ne_zero, one_ne_two,
    two_ne_zero, two_ne_one] at he

lemma projective_counterexample :
    ∃ (D m k : ℕ) (a : Fin (m + 1) → Fin 3 → ℕ) (b : Fin (k + 1) → Fin 3 → ℕ)
        (c : Fin (m + 1) → ℝ) (d : Fin (k + 1) → ℝ),
      (∀ i j, 0 < a i j) ∧ (∀ i j, 0 < b i j) ∧
      (∀ i, ∑ j, a i j = D) ∧ (∀ i, ∑ j, b i j = D) ∧
      let p := fun i => monomial (a i) (c i)
      let q := fun i => monomial (b i) (d i)
      Bend p = Bend q ∧ BinomialFactorable (value p) ∧ ¬ BinomialFactorable (value q) := by
  refine ⟨9, 8, 8, fun i => exponent false (pairIndex i).1 (pairIndex i).2,
    fun i => exponent true (pairIndex i).1 (pairIndex i).2, fun _ => 0, fun _ => 0,
    fun _ _ => exponent_pos .., fun _ _ => exponent_pos ..,
    fun _ => exponent_degree .., fun _ => exponent_degree .., ?_, example_factorable,
    example_not_factorable⟩
  change Bend (samplePolynomial false) = Bend (samplePolynomial true)
  ext x
  rw [example_bend, example_bend]

end OMA.P_mo_290597

theorem OMA.solution : type_of% @OMA.S_mo_290597.main := by
  constructor
  · intro n ι _ _ a c _
    exact OMA.P_mo_290597.finite_test (fun i => OMA.S_mo_290597.monomial (a i) (c i))
  · exact OMA.P_mo_290597.projective_counterexample
