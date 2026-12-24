import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H3_R1
import Mathlib

/-!
# A factor of dilation degree `n` splits off as a volume

Credit: @bigdegenenergy

The volume of relative translations with a dilated polytope `s • Q` is a polynomial in `s` of
degree at most `n`. Dominated convergence identifies its coefficient of degree `n`: it is the
volume of `Q` times the volume without `Q`. The first sections (polynomiality, permutation
invariance, Fubini) are the ones of the proof of `arxiv-2504.16678.R1.H3.R1.H2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H2
open MeasureTheory Set Filter Topology OMA.S_arxiv_2504_16678
open scoped Pointwise

section InclusionExclusion

open Classical in
/-- one if the set is nonempty, else zero -/
noncomputable def ne {X : Type*} (S : Set X) : ℝ := if S.Nonempty then 1 else 0

lemma ne_of {X : Type*} {S : Set X} (h : S.Nonempty) : ne S = 1 := if_pos h
lemma ne_not {X : Type*} {S : Set X} (h : ¬ S.Nonempty) : ne S = 0 := if_neg h

variable {ι : Type*}

lemma cut {X : Set (ι → ℝ)} (hX : Convex ℝ X) (a : ι) :
    ne X - ne (X ∩ {l | 1 ≤ l a}) = ne (X ∩ {l | l a ≤ 1}) - ne (X ∩ {l | l a = 1}) := by
  by_cases h0 : X.Nonempty
  swap
  · have h : ∀ Y : Set (ι → ℝ), ne (X ∩ Y) = 0 := fun Y => ne_not fun h => h0 h.left
    rw [h, h, h, ne_not h0]
  rw [ne_of h0]
  by_cases h1 : (X ∩ {l | 1 ≤ l a}).Nonempty
  · by_cases h2 : (X ∩ {l | l a ≤ 1}).Nonempty
    · have h3 : (X ∩ {l | l a = 1}).Nonempty := by
        obtain ⟨x, hx, hx1⟩ := h1
        obtain ⟨y, hy, hy1⟩ := h2
        have hc := (hX.linear_image (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a)).ordConnected
        obtain ⟨z, hz, hz1⟩ := hc.out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hy1, hx1⟩
        exact ⟨z, hz, hz1⟩
      rw [ne_of h1, ne_of h2, ne_of h3]
    · have h3 : ¬ (X ∩ {l | l a = 1}).Nonempty := fun ⟨z, hz, h⟩ => h2 ⟨z, hz, le_of_eq h⟩
      rw [ne_of h1, ne_not h2, ne_not h3]; norm_num
  · have h2 : (X ∩ {l | l a ≤ 1}).Nonempty := by
      obtain ⟨x, hx⟩ := h0
      refine ⟨x, hx, ?_⟩
      change x a ≤ 1
      by_contra h
      exact h1 ⟨x, hx, (not_le.mp h).le⟩
    have h3 : ¬ (X ∩ {l | l a = 1}).Nonempty := fun ⟨z, hz, h⟩ => h1 ⟨z, hz, ge_of_eq h⟩
    rw [ne_not h1, ne_of h2, ne_not h3]

lemma ie [DecidableEq ι] (S : Finset ι) : ∀ {L : Set (ι → ℝ)}, Convex ℝ L →
    (∀ l ∈ L, ∃ i ∈ S, 1 ≤ l i) →
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ne (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro L _ hcov
    have : ¬ L.Nonempty := fun ⟨l, hl⟩ => by simpa using hcov l hl
    simp [ne_not this]
  | @insert a S ha ih =>
    intro L hL hcov
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have hT : ∀ T : Finset ι, Convex ℝ (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) := fun T => by
      refine hL.inter ?_
      intro x hx y hy p q hp hq hpq i hi
      have := hx i hi
      have := hy i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have key : ∀ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ne (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) +
        (-1 : ℝ) ^ (insert a T).card * ne (L ∩ {l | ∀ i ∈ insert a T, 1 ≤ l i}) =
        (-1 : ℝ) ^ T.card * (ne (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) -
          ne ((L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ {l | 1 ≤ l a})) := by
      intro T hTS
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hTS h)
      have : L ∩ {l | ∀ i ∈ insert a T, 1 ≤ l i} =
          (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ {l | 1 ≤ l a} := by
        ext l
        simp only [mem_inter_iff, mem_setOf_eq, Finset.forall_mem_insert]
        tauto
      rw [Finset.card_insert_of_notMem haT, this, pow_succ]
      ring
    rw [Finset.sum_congr rfl key]
    by_cases hB : ∃ m ∈ L, m a < 1
    · obtain ⟨m, hm, hma⟩ := hB
      have hcov' : ∀ l ∈ L, l a ≤ 1 → ∃ i ∈ S, 1 ≤ l i := by
        intro l hl hla
        by_contra hcon
        push Not at hcon
        have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ S, (1 - t) * l i + t * m i < 1 := by
          rw [Filter.eventually_all_finset]
          intro i hi
          have hc : Continuous fun t : ℝ => (1 - t) * l i + t * m i := by fun_prop
          have : Tendsto (fun t : ℝ => (1 - t) * l i + t * m i) (𝓝 0) (𝓝 (l i)) := by
            simpa using hc.tendsto 0
          exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (hcon i hi)))
        have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
          nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
        obtain ⟨t, h1, h2, h3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
        have h3 : 0 < t := h3
        have hmem := hL hl hm (by linarith : 0 ≤ 1 - t) h3.le (by ring)
        obtain ⟨i, hi, h4⟩ := hcov _ hmem
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · exact absurd (h1 i hi) (not_lt.mpr h4)
      have e : ∀ T : Finset ι, ∀ Y : Set (ι → ℝ), (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ Y =
          (L ∩ Y) ∩ {l | ∀ i ∈ T, 1 ≤ l i} := fun T Y => inter_right_comm _ _ _
      simp_rw [cut (hT _) a, mul_sub, Finset.sum_sub_distrib, e]
      rw [ih, ih, sub_zero]
      · refine hL.inter ?_
        intro x hx y hy p q hp hq hpq
        have hx : x a = 1 := hx
        have hy : y a = 1 := hy
        simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
        linarith
      · exact fun l hl => hcov' l hl.1 (le_of_eq hl.2)
      · refine hL.inter ?_
        intro x hx y hy p q hp hq hpq
        have hx : x a ≤ 1 := hx
        have hy : y a ≤ 1 := hy
        simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · exact fun l hl => hcov' l hl.1 hl.2
    · push Not at hB
      refine Finset.sum_eq_zero fun T _ => ?_
      have : (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}) ∩ {l | 1 ≤ l a} = L ∩ {l | ∀ i ∈ T, 1 ≤ l i} :=
        inter_eq_left.mpr fun l hl => hB l hl.1
      rw [this, sub_self, mul_zero]

end InclusionExclusion

section Poly
open Polynomial

/-- sequences given by a polynomial of degree at most `n` -/
def PolyN (n : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ s : ℕ, f s = p.eval (s : ℝ)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
    exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun s => by simp [h1, h2]⟩
  smul_mem' := by
    rintro c f ⟨p, hp, h1⟩
    exact ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, fun s => by simp [h1]⟩

lemma poly_of_diff (f : ℕ → ℝ) (m : ℕ) (h : ∀ s, (fwdDiff 1)^[m] f s = 0) :
    ∃ p : ℝ[X], ∀ s : ℕ, f s = p.eval (s : ℝ) := by
  have hz : ∀ k, m ≤ k → (fwdDiff 1)^[k] f 0 = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_add_apply]
    have h0 : (fwdDiff 1)^[m] f = 0 := funext h
    rw [h0]
    have : ∀ j : ℕ, (fwdDiff 1)^[j] (0 : ℕ → ℝ) = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]; funext x; simp [fwdDiff]
    rw [this]; rfl
  refine ⟨∑ k ∈ Finset.range m, C ((fwdDiff 1)^[k] f 0 / (k.factorial : ℝ)) *
    descPochhammer ℝ k, fun s => ?_⟩
  have h1 := shift_eq_sum_fwdDiff_iter 1 f s 0
  rw [smul_eq_mul, mul_one, zero_add] at h1
  rw [h1, eval_finset_sum]
  have h2 : ∀ k, (C ((fwdDiff 1)^[k] f 0 / (k.factorial : ℝ)) * descPochhammer ℝ k).eval (s : ℝ) =
      s.choose k • (fwdDiff 1)^[k] f 0 := by
    intro k
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      nsmul_eq_mul]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  simp_rw [h2]
  have a1 : ∑ k ∈ Finset.range (s + 1), s.choose k • (fwdDiff 1)^[k] f 0 =
      ∑ k ∈ Finset.range (s + 1 + m), s.choose k • (fwdDiff 1)^[k] f 0 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  have a2 : ∑ k ∈ Finset.range m, s.choose k • (fwdDiff 1)^[k] f 0 =
      ∑ k ∈ Finset.range (s + 1 + m), s.choose k • (fwdDiff 1)^[k] f 0 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [hz k hk, smul_zero]
  rw [a1, a2]

lemma deg_bound (p : ℝ[X]) (n : ℕ) (c : ℝ) (h : ∀ s : ℕ, |p.eval (s : ℝ)| ≤ c * ((s : ℝ) + 1) ^ n) :
    p.natDegree ≤ n := by
  by_contra hcon
  push Not at hcon
  have hq : ((X + C (1 : ℝ)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have hq0 : (X + C (1 : ℝ)) ^ n ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero _)
  have hdeg : ((X + C (1 : ℝ)) ^ n).degree < p.degree := by
    apply degree_lt_degree; rw [hq]; exact hcon
  have ht := (abs_div_tendsto_atTop_of_degree_gt p _ hdeg hq0).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨s, hs⟩ := (ht.eventually (eventually_gt_atTop c)).exists
  simp only [Function.comp, eval_pow, eval_add, eval_X, eval_C] at hs
  have hp : 0 < ((s : ℝ) + 1) ^ n := by positivity
  rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp] at hs
  exact absurd (h s) (not_le.mpr hs)

lemma pw_eq (n d s : ℕ) : projectionWeight n d s =
    (Lagrange.basis (Finset.Icc 1 (n+1)) (fun j : ℕ => (j : ℝ)) s).coeff d := by
  unfold projectionWeight Lagrange.basis Lagrange.basisDivisor
  simp only [mul_comm]

/-- the weights extract a coefficient -/
lemma pw_coeff (n d : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * q.eval (((s.val+1 : ℕ) : ℝ)) = q.coeff d := by
  have hdeg : q.degree < (Finset.Icc 1 (n+1)).card := by
    rw [Nat.card_Icc]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : q.natDegree < n + 1 + 1 - 1)
  have h := Lagrange.eq_interpolate (s := Finset.Icc 1 (n+1)) (v := fun j : ℕ => (j : ℝ))
    (fun a _ b _ hab => Nat.cast_injective hab) hdeg
  conv_rhs => rw [h, Lagrange.interpolate_apply, finset_sum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => projectionWeight n d (s+1) * q.eval (((s+1 : ℕ) : ℝ)))]
  rw [← Finset.sum_image (s := Finset.range (n+1)) (g := fun s => s + 1)
    (f := fun s => projectionWeight n d s * q.eval ((s : ℕ) : ℝ))
    (fun a _ b _ hab => by simpa using hab)]
  have : (Finset.range (n+1)).image (fun s => s + 1) = Finset.Icc 1 (n+1) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul, pw_eq, mul_comm]

lemma pw_scale (n d m : ℕ) {f : ℕ → ℝ} (hf : f ∈ PolyN n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * f (m * (s.val+1)) =
      (m : ℝ) ^ d * ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * f (s.val+1) := by
  obtain ⟨p, hp, h⟩ := hf
  simp only [h]
  rw [pw_coeff n d p hp]
  have h2 := pw_coeff n d (p.comp (C (m:ℝ) * X))
    ((natDegree_comp_le).trans (by
      calc p.natDegree * (C (m:ℝ) * X).natDegree ≤ p.natDegree * 1 :=
            Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        _ ≤ n := by omega))
  rw [comp_C_mul_X_coeff] at h2
  rw [mul_comm, ← h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_comp, eval_mul, eval_C, eval_X]
  push_cast; ring

lemma pw_total (n : ℕ) {f : ℕ → ℝ} (hf : f ∈ PolyN n) :
    ∑ d ∈ Finset.range (n+1), ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * f (s.val+1) =
      f 1 := by
  obtain ⟨p, hp, h⟩ := hf
  simp only [h, pw_coeff n _ p hp]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp

end Poly

section Volume

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [FiniteDimensional ℝ Z] (μ : Measure Z) [μ.IsAddHaarMeasure]

lemma mem_smul_hull {S : Finset Z} (hS : S.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : Z) :
    x ∈ c • convexHull ℝ (S : Set Z) ↔
      ∃ w : Z → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = c ∧ ∑ y ∈ S, w y • y = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := Finset.mem_convexHull'.mp hy
    refine ⟨fun y => c * w y, fun y hy => mul_nonneg hc (h1 y hy), ?_, ?_⟩
    · rw [← Finset.mul_sum, h2, mul_one]
    · simp_rw [mul_smul]
      rw [← Finset.smul_sum, h3]
  · rintro ⟨w, h1, h2, rfl⟩
    rcases hc.eq_or_lt with rfl | hc
    · have h0 : ∀ y ∈ S, w y = 0 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h2
      rw [Finset.sum_eq_zero fun y hy => by rw [h0 y hy, zero_smul]]
      obtain ⟨y, hy⟩ := hS
      exact ⟨y, subset_convexHull ℝ _ hy, zero_smul _ _⟩
    · refine ⟨∑ y ∈ S, (w y / c) • y, Finset.mem_convexHull'.mpr ⟨fun y => w y / c,
        fun y hy => div_nonneg (h1 y hy) hc.le, ?_, rfl⟩, ?_⟩
      · rw [← Finset.sum_div, h2, div_self hc.ne']
      · change c • _ = _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hc.ne']

lemma vol_diff {M : Set Z} (hM : IsCompact M) (hMc : Convex ℝ M) (S : Finset Z)
    (hS : S.Nonempty) (s : ℕ) :
    (fwdDiff 1)^[S.card] (fun s : ℕ => (μ (M + (s : ℝ) • convexHull ℝ (S : Set Z))).toReal) s
      = 0 := by
  classical
  set K := convexHull ℝ (S : Set Z) with hK
  have hKk : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  set A : ℕ → Set Z := fun j => M + ((s + (S.card - j) : ℕ) : ℝ) • K with hA
  have hAk : ∀ j, IsCompact (A j) := fun j => hM.add (hKk.smul _)
  have hpt : ∀ z : Z, ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
      (A T.card).indicator (fun _ => (1 : ℝ)) (z - ∑ y ∈ T, y) = 0 := by
    intro z
    set L : Set (Z → ℝ) := {l | (∀ y ∈ S, 0 ≤ l y) ∧ ∑ y ∈ S, l y = s + S.card ∧
      z - ∑ y ∈ S, l y • y ∈ M} with hL
    have hLc : Convex ℝ L := by
      rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ p q hp hq hpq
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · have := x1 i hi
        have := y1 i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x2, y2, ← add_mul, hpq,
          one_mul]
      · have := hMc x3 y3 hp hq hpq
        have e : p • (z - ∑ y ∈ S, x y • y) + q • (z - ∑ i ∈ S, y i • i) =
            z - ∑ i ∈ S, (p • x + q • y) i • i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
            Finset.sum_add_distrib, ← Finset.smul_sum]
          have : z = (p + q) • z := by rw [hpq, one_smul]
          conv_rhs => rw [this]
          module
        rw [e] at this; exact this
    have hcov : ∀ l ∈ L, ∃ i ∈ S, 1 ≤ l i := by
      rintro l ⟨l1, l2, l3⟩
      by_contra hcon
      push Not at hcon
      have := Finset.sum_lt_sum_of_nonempty hS hcon
      rw [l2] at this
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      linarith
    rw [← ie S hLc hcov]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS := Finset.mem_powerset.mp hT
    congr 1
    have hcard : ((s + (S.card - T.card) : ℕ) : ℝ) = s + S.card - T.card := by
      rw [Nat.cast_add, Nat.cast_sub (Finset.card_le_card hTS)]; ring
    have hs1 : ∑ y ∈ S, (if y ∈ T then (1:ℝ) else 0) = T.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS]; simp
    have hs2 : ∑ y ∈ S, (if y ∈ T then (1:ℝ) else 0) • y = ∑ y ∈ T, y := by
      simp_rw [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS]
    have hiff : z - ∑ y ∈ T, y ∈ A T.card ↔ (L ∩ {l | ∀ i ∈ T, 1 ≤ l i}).Nonempty := by
      constructor
      · rintro ⟨m, hm, k, hk, h⟩
        obtain ⟨w, w1, w2, w3⟩ := (mem_smul_hull hS (Nat.cast_nonneg _) k).mp hk
        refine ⟨fun y => w y + if y ∈ T then 1 else 0, ⟨fun y hy => ?_, ?_, ?_⟩, fun y hy => ?_⟩
        · have := w1 y hy
          change 0 ≤ w y + _
          split_ifs <;> linarith
        · rw [Finset.sum_add_distrib, w2, hs1, hcard]; ring
        · simp_rw [add_smul]
          rw [Finset.sum_add_distrib, w3, hs2]
          have h : m + k = z - ∑ y ∈ T, y := h
          have : z - (k + ∑ y ∈ T, y) = m := by rw [add_comm k, ← sub_sub, ← h]; abel
          rw [this]; exact hm
        · change 1 ≤ w y + _
          rw [if_pos hy]; linarith [w1 y (hTS hy)]
      · rintro ⟨l, ⟨l1, l2, l3⟩, l4⟩
        refine ⟨_, l3, ∑ y ∈ S, (l y - if y ∈ T then (1:ℝ) else 0) • y,
          (mem_smul_hull hS (Nat.cast_nonneg _) _).mpr
            ⟨fun y => l y - if y ∈ T then 1 else 0, fun y hy => ?_, ?_, rfl⟩, ?_⟩
        · change 0 ≤ l y - _
          split_ifs with h
          · linarith [l4 y h]
          · linarith [l1 y hy]
        · rw [Finset.sum_sub_distrib, l2, hs1, hcard]
        · simp_rw [sub_smul]
          rw [Finset.sum_sub_distrib, hs2]
          change _ + _ = _
          abel
    by_cases h : z - ∑ y ∈ T, y ∈ A T.card
    · rw [indicator_of_mem h, ne_of (hiff.mp h)]
    · rw [indicator_of_notMem h, ne_not fun h' => h (hiff.mpr h')]
  have hint : ∀ T : Finset Z, Integrable (fun z => (-1 : ℝ) ^ T.card *
      (A T.card).indicator (fun _ => (1 : ℝ)) (z - ∑ y ∈ T, y)) μ := fun T => by
    refine Integrable.const_mul ?_ _
    exact ((integrable_indicator_iff (hAk _).measurableSet).mpr
      (integrableOn_const (hAk _).measure_lt_top.ne)).comp_sub_right _
  have hI : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (μ (A T.card)).toReal = 0 := by
    have h1 : ∫ z, ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
      (A T.card).indicator (fun _ => (1 : ℝ)) (z - ∑ y ∈ T, y) ∂μ = 0 := by
      simp_rw [hpt]; simp
    rw [integral_finsetSum _ fun T _ => hint T] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun z => (A T.card).indicator (fun _ => (1 : ℝ)) z),
      integral_indicator_const _ (hAk _).measurableSet, smul_eq_mul, mul_one]
    rfl
  rw [Finset.sum_powerset_apply_card (fun j => (-1 : ℝ) ^ j * (μ (A j)).toReal)] at hI
  rw [fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect, ← hI]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ S.card := by rw [Finset.mem_range] at hj; omega
  have e1 : S.card + 1 - 1 - j = S.card - j := by omega
  have e2 : S.card - (S.card - j) = j := by omega
  rw [e1, e2, Nat.choose_symm hj]
  simp only [hA, smul_eq_mul, mul_one, nsmul_eq_mul, zsmul_eq_mul]
  push_cast; ring

lemma vol_growth {n : ℕ} (J : (Fin n → ℝ) →ₗ[ℝ] Z) {M : Set Z} (hM : IsCompact M)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    ∃ c : ℝ, ∀ s : ℕ, (μ (M + (s : ℝ) • (J '' K))).toReal ≤ c * ((s : ℝ) + 1) ^ n := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge R0
  set D : Set Z := M + J '' (Icc 0 1) with hD
  have hDk : IsCompact D := hM.add (isCompact_Icc.image J.continuous_of_finiteDimensional)
  refine ⟨(2 * R + 1) ^ n * (μ D).toReal, fun s => ?_⟩
  set y : (Fin n → Fin (2 * s * R + 1)) → (Fin n → ℝ) := fun j i => (j i : ℝ) - s * R with hy
  have hsub : M + (s : ℝ) • (J '' K) ⊆ ⋃ j, (fun z => J (y j) + z) '' D := by
    rintro _ ⟨m, hm, _, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    have hki : ∀ i, |k i| ≤ R := fun i =>
      ((norm_le_pi_norm k i).trans (hR0 k hk)).trans hR
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h0 : ∀ i, 0 ≤ s * k i + s * R := fun i => by
      have := (abs_le.mp (hki i)).1; nlinarith
    have hlt : ∀ i, ⌊s * k i + s * R⌋₊ < 2 * s * R + 1 := fun i => by
      rw [Nat.lt_succ_iff]
      apply Nat.floor_le_of_le
      have := (abs_le.mp (hki i)).2
      push_cast; nlinarith
    set j : Fin n → Fin (2 * s * R + 1) := fun i => ⟨⌊s * k i + s * R⌋₊, hlt i⟩ with hj
    have hji : ∀ i, ((j i : ℕ) : ℝ) = (⌊s * k i + s * R⌋₊ : ℝ) := fun i => rfl
    rw [mem_iUnion]
    refine ⟨j, m + J ((s : ℝ) • k - y j),
      ⟨m, hm, J ((s : ℝ) • k - y j), ⟨(s : ℝ) • k - y j, ?_, rfl⟩, rfl⟩, ?_⟩
    · constructor
      · intro i
        have := Nat.floor_le (h0 i)
        simp only [hy, hji, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · intro i
        have := Nat.lt_floor_add_one (s * k i + s * R)
        simp only [hy, hji, Pi.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · change J (y j) + (m + J ((s : ℝ) • k - y j)) = m + (s : ℝ) • J k
      rw [map_sub, map_smul]; abel
  have hle : μ (M + (s : ℝ) • (J '' K)) ≤ ((2 * s * R + 1) ^ n : ℕ) * μ D := by
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    simp only [image_add_left, measure_preimage_add]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hfin := hDk.measure_lt_top (μ := μ)
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin.ne) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  refine h1.trans ?_
  have e : (2 * (R:ℝ) + 1) ^ n * (μ D).toReal * ((s : ℝ) + 1) ^ n =
      ((2 * (R:ℝ) + 1) * ((s : ℝ) + 1)) ^ n * (μ D).toReal := by rw [mul_pow]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have : (0:ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith

lemma vol_poly {n : ℕ} (J : (Fin n → ℝ) →ₗ[ℝ] Z) {M : Set Z} (hM : IsCompact M)
    (hMc : Convex ℝ M) (P : Polytope n) :
    (fun s : ℕ => (μ (M + (s : ℝ) • (J '' P.val))).toReal) ∈ PolyN n := by
  classical
  obtain ⟨_, S, rfl⟩ := P
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, by simp, fun s => by simp⟩
  have hK := S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨c, hc⟩ := vol_growth μ J hM hK
  have e : J '' convexHull ℝ (S : Set (Fin n → ℝ)) = convexHull ℝ ((S.image J : Finset Z) : Set Z) := by
    rw [Finset.coe_image]; exact J.image_convexHull _
  obtain ⟨p, hp⟩ := poly_of_diff (fun s : ℕ => (μ (M + (s : ℝ) •
    convexHull ℝ ((S.image J : Finset Z) : Set Z))).toReal) _
      (vol_diff μ hM hMc (S.image J) (hS.image J))
  refine ⟨p, deg_bound p n c fun s => ?_, fun s => ?_⟩
  · rw [← hp s, abs_of_nonneg ENNReal.toReal_nonneg, ← e]; exact hc s
  · rw [← hp s, ← e]

end Volume

section Lists

variable {n : ℕ}

/-- compact convex -/
def Kc (K : Set (Space n)) : Prop := IsCompact K ∧ Convex ℝ K

/-- all members compact convex -/
def CC (l : List (Set (Space n))) : Prop := ∀ K ∈ l, Kc K

lemma CC.cons {K : Set (Space n)} {l : List (Set (Space n))} (hK : Kc K) (hl : CC l) :
    CC (K :: l) := by
  intro A hA
  rcases List.mem_cons.mp hA with rfl | hA
  · exact hK
  · exact hl A hA

lemma CC.append {l l' : List (Set (Space n))} (h : CC l) (h' : CC l') : CC (l ++ l') := by
  intro A hA
  rcases List.mem_append.mp hA with hA | hA
  · exact h A hA
  · exact h' A hA

lemma Kc.smul {K : Set (Space n)} (hK : Kc K) (c : ℝ) : Kc (c • K) := ⟨hK.1.smul c, hK.2.smul c⟩

lemma poly_Kc (P : Polytope n) : Kc P.val := by
  obtain ⟨P, s, rfl⟩ := P
  exact ⟨s.finite_toSet.isCompact_convexHull ℝ, convex_convexHull ℝ _⟩

lemma poly_smul (c : ℝ) (P : Polytope n) : ∃ Q : Polytope n, Q.val = c • P.val := by
  classical
  obtain ⟨P, s, rfl⟩ := P
  refine ⟨⟨_, s.image (fun x => c • x), rfl⟩, ?_⟩
  change convexHull ℝ _ = _
  rw [Finset.coe_image, image_smul, convexHull_smul]

lemma poly_neg (P : Polytope n) : ∃ Q : Polytope n, Q.val = (fun x : Space n => -x) '' P.val := by
  obtain ⟨Q, hQ⟩ := poly_smul (-1) P
  refine ⟨Q, hQ.trans ?_⟩
  rw [← image_smul]
  exact image_congr fun x _ => by simp

/-- the translation set -/
def TS (A : Set (Space n)) (l : List (Set (Space n))) : Set (Fin l.length → Space n) :=
  {z | ∃ x ∈ A, ∀ i, x - z i ∈ l.get i}

lemma rtv_cons (A : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: l) = (volume (TS A l)).toReal := rfl

/-- the diagonal map -/
def diag (n m : ℕ) : Space n →ₗ[ℝ] (Fin m → Space n) := LinearMap.pi fun _ => LinearMap.id

/-- translations with base point zero -/
def MM (l : List (Set (Space n))) : Set (Fin l.length → Space n) := {z | ∀ i, -z i ∈ l.get i}

lemma TS_eq (A : Set (Space n)) (l : List (Set (Space n))) :
    TS A l = MM l + diag n l.length '' A := by
  ext z
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨fun i => z i - x, fun i => ?_, _, ⟨x, hx, rfl⟩, ?_⟩
    · have := h i
      rwa [← neg_sub] at this
    · funext i; exact sub_add_cancel _ _
  · rintro ⟨m, hm, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, fun i => ?_⟩
    have h : x - (m i + x) ∈ l.get i := by
      have := hm i
      rwa [show x - (m i + x) = -m i by abel]
    exact h

lemma MM_compact {l : List (Set (Space n))} (hl : CC l) : IsCompact (MM l) := by
  have : MM l = univ.pi fun i => -(l.get i) := by
    ext z; simp [MM]
  rw [this]
  exact isCompact_univ_pi fun i => (hl _ (List.get_mem l i)).1.neg

lemma MM_convex {l : List (Set (Space n))} (hl : CC l) : Convex ℝ (MM l) := by
  have : MM l = univ.pi fun i => -(l.get i) := by
    ext z; simp [MM]
  rw [this]
  exact convex_pi fun i _ => (hl _ (List.get_mem l i)).2.neg

lemma TS_compact {A : Set (Space n)} {l : List (Set (Space n))} (hA : IsCompact A) (hl : CC l) :
    IsCompact (TS A l) := by
  rw [TS_eq]
  exact (MM_compact hl).add (hA.image (diag n l.length).continuous_of_finiteDimensional)

lemma TS_convex {A : Set (Space n)} {l : List (Set (Space n))} (hA : Convex ℝ A) (hl : CC l) :
    Convex ℝ (TS A l) := by
  rw [TS_eq]
  exact (MM_convex hl).add (hA.linear_image _)

lemma rtv_poly (P : Polytope n) {l : List (Set (Space n))} (hl : CC l) :
    (fun s : ℕ => relativeTranslationVolume (((s : ℝ) • P.val) :: l)) ∈ PolyN n := by
  have h := vol_poly (volume : Measure (Fin l.length → Space n)) (diag n l.length)
    (MM_compact hl) (MM_convex hl) P
  convert h using 1
  funext s
  rw [rtv_cons, TS_eq]
  have : diag n l.length '' ((s : ℝ) • P.val) = (s : ℝ) • (diag n l.length '' P.val) := by
    rw [← image_smul, ← image_smul, image_image, image_image]
    exact image_congr fun x _ => map_smul _ _ _
  rw [this]

/-- reindexing and scaling -/
lemma rtv_reindex (K : Set (Space n)) (l l' : List (Set (Space n))) (c : ℝ) (hc : 0 < c)
    (e : Fin l'.length ≃ Fin l.length) (he : ∀ i, l'.get i = c • l.get (e i)) :
    relativeTranslationVolume ((c • K) :: l') =
      c ^ (n * l.length) * relativeTranslationVolume (K :: l) := by
  have h : (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl (Space n))) ⁻¹'
      (TS (c • K) l') = c • TS K l := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨c⁻¹ • x, (mem_smul_set_iff_inv_smul_mem₀ hc.ne' _ _).mp hx, fun i => ?_⟩
      have h1 : x - z (e (e.symm i)) ∈ l'.get (e.symm i) := h (e.symm i)
      rw [he, e.apply_symm_apply, mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_sub] at h1
      exact h1
    · rintro ⟨x, hx, h⟩
      refine ⟨c • x, smul_mem_smul_set hx, fun i => ?_⟩
      change c • x - z (e i) ∈ l'.get i
      rw [he, mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_sub, inv_smul_smul₀ hc.ne']
      exact h (e i)
  have hv := (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl (Space n))
    (MeasurePreserving.id _)).measure_preimage_equiv (TS (c • K) l')
  rw [rtv_cons, rtv_cons, ← hv, h, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
  congr 2
  simp [Module.finrank_pi_fintype, mul_comm]

lemma perm_equiv {α : Type*} {l l' : List α} (h : l.Perm l') :
    ∃ e : Fin l'.length ≃ Fin l.length, ∀ i, l'.get i = l.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => rfl⟩
  | @cons a l l' _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨((finSuccEquiv l'.length).trans (Equiv.optionCongr e)).trans
      (finSuccEquiv l.length).symm, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have : (((finSuccEquiv l'.length).trans (Equiv.optionCongr e)).trans
        (finSuccEquiv l.length).symm) j.succ = (e j).succ := by simp
      rw [this]
      exact he j
  | swap a b l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Equiv.swap_apply_left]; rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · have : Equiv.swap (0 : Fin (l.length + 2)) 1 (Fin.succ 0) = 0 :=
          Equiv.swap_apply_right _ _
        rw [this]; rfl
      · have : Equiv.swap (0 : Fin (l.length + 2)) 1 j.succ.succ = j.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))
        rw [this]; rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    exact ⟨e2.trans e1, fun i => (h2 i).trans (h1 _)⟩

lemma rtv_perm_tail (K : Set (Space n)) {l l' : List (Set (Space n))} (h : l.Perm l') :
    relativeTranslationVolume (K :: l) = relativeTranslationVolume (K :: l') := by
  obtain ⟨e, he⟩ := perm_equiv h
  have := rtv_reindex K l l' 1 one_pos e (fun i => by rw [one_smul]; exact he i)
  rw [one_smul, one_pow, one_mul] at this
  exact this.symm

/-- change of base point -/
def flip (n m : ℕ) : (Fin (m+1) → Space n) →ₗ[ℝ] (Fin (m+1) → Space n) where
  toFun z := Fin.cons (-z 0) (fun j => z j.succ - z 0)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Pi.add_apply]; abel
    · simp only [Fin.cons_succ, Pi.add_apply]; abel
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Pi.smul_apply, RingHom.id_apply, smul_neg]
    · simp only [Fin.cons_succ, Pi.smul_apply, RingHom.id_apply, smul_sub]

lemma flip_flip (n m : ℕ) : (flip n m).comp (flip n m) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change -(-z 0) = z 0; exact neg_neg _
  · change (z j.succ - z 0) - (-z 0) = z j.succ; abel

lemma rtv_swap (A B : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: B :: l) = relativeTranslationVolume (B :: A :: l) := by
  have hd : LinearMap.det (flip n l.length) * LinearMap.det (flip n l.length) = 1 := by
    rw [← LinearMap.det_comp, flip_flip, LinearMap.det_id]
  have hd0 : LinearMap.det (flip n l.length) ≠ 0 := fun h => by rw [h] at hd; simp at hd
  have habs : |(LinearMap.det (flip n l.length))⁻¹| = 1 := by
    rw [abs_inv]
    have : |LinearMap.det (flip n l.length)| = 1 := by
      rcases mul_self_eq_one_iff.mp hd with h | h <;> rw [h] <;> simp
    rw [this, inv_one]
  have h : (flip n l.length) ⁻¹' (TS B (A :: l)) = TS A (B :: l) := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      have h0 : y - (-z 0) ∈ A := h 0
      refine ⟨y - (-z 0), h0, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change y - (-z 0) - z 0 ∈ B
        rwa [show y - (-z 0) - z 0 = y by abel]
      · have hj : y - (z j.succ - z 0) ∈ l.get j := h j.succ
        change y - (-z 0) - z j.succ ∈ l.get j
        rwa [show y - (-z 0) - z j.succ = y - (z j.succ - z 0) by abel]
    · rintro ⟨x, hx, h⟩
      have h0 : x - z 0 ∈ B := h 0
      refine ⟨x - z 0, h0, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · change x - z 0 - (-z 0) ∈ A
        rwa [show x - z 0 - (-z 0) = x by abel]
      · have hj : x - z j.succ ∈ l.get j := h j.succ
        change x - z 0 - (z j.succ - z 0) ∈ l.get j
        rwa [show x - z 0 - (z j.succ - z 0) = x - z j.succ by abel]
  have hv := Measure.addHaar_preimage_linearMap (volume : Measure (Fin (l.length+1) → Space n))
    hd0 (TS B (A :: l))
  rw [habs, ENNReal.ofReal_one, one_mul] at hv
  rw [rtv_cons, rtv_cons, ← h]
  exact congrArg ENNReal.toReal hv

/-- invariance under permutation -/
def PI (φ : List (Set (Space n)) → ℝ) : Prop := ∀ l l', l.Perm l' → φ l = φ l'

lemma rtv_PI : PI (relativeTranslationVolume (n := n)) := by
  intro l l' h
  induction h with
  | nil => rfl
  | cons a h _ => exact rtv_perm_tail a h
  | swap a b l => exact rtv_swap b a l
  | trans _ _ h1 h2 => exact h1.trans h2

/-- the scalar product as an iterated sum -/
noncomputable def S : List (Factor n) → (List (Set (Space n)) → ℝ) → ℝ
  | [], φ => φ []
  | p :: L, φ => ∑ s : Fin (n+1), projectionWeight n p.1 (s.val+1) *
      S L (fun l => φ ((((s.val+1 : ℕ) : ℝ) • p.2) :: l))

lemma sum_S (L : List (Factor n)) : ∀ φ : List (Set (Space n)) → ℝ,
    ∑ t : Fin L.length → Fin (n+1),
      (∏ i : Fin L.length, projectionWeight n (L.get i).1 ((t i).val+1)) *
        φ (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) = S L φ := by
  induction L with
  | nil =>
    intro φ
    change ∑ t : Fin 0 → Fin (n+1), (∏ i : Fin 0, _) * φ [] = φ []
    simp
  | cons p L ih =>
    intro φ
    change ∑ t : Fin (L.length + 1) → Fin (n+1), _ = _
    rw [← (Fin.consEquiv (fun _ : Fin (L.length + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · exact Fin.prod_univ_succ _
    · exact congrArg φ (List.ofFn_succ)

lemma sp_eq (L : List (Factor n)) : scalarProduct L = S L relativeTranslationVolume :=
  sum_S L _

lemma PI.cons {φ : List (Set (Space n)) → ℝ} (h : PI φ) (A : Set (Space n)) :
    PI fun l => φ (A :: l) := fun _ _ hl => h _ _ (hl.cons A)

lemma S_perm {L L' : List (Factor n)} (h : L.Perm L') : ∀ φ : List (Set (Space n)) → ℝ, PI φ →
    S L φ = S L' φ := by
  induction h with
  | nil => intro φ _; rfl
  | cons a h ih =>
    intro φ hφ
    exact Finset.sum_congr rfl fun s _ => by rw [ih _ (hφ.cons _)]
  | swap a b l =>
    intro φ hφ
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have : ∀ A B : Set (Space n), (fun l => φ (A :: B :: l)) = fun l => φ (B :: A :: l) :=
      fun A B => funext fun l => hφ _ _ (List.Perm.swap _ _ _)
    rw [this]; ring
  | trans _ _ h1 h2 => intro φ hφ; exact (h1 φ hφ).trans (h2 φ hφ)

/-- finite linear combinations of evaluations at compact convex lists of fixed length -/
def IsRep (H : (List (Set (Space n)) → ℝ) → ℝ) (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (ls : J → List (Set (Space n))),
    (∀ j, CC (ls j) ∧ (ls j).length = m) ∧ ∀ φ, H φ = ∑ j, c j * φ (ls j)

lemma rep_S (L : List (Factor n)) (hL : ∀ p ∈ L, Kc p.2) : IsRep (S L) L.length := by
  induction L with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => ⟨?_, rfl⟩, fun φ => ?_⟩
    · intro K hK; simp at hK
    · simp [S]
  | cons p L ih =>
    obtain ⟨J, _, c, ls, h1, h2⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    refine ⟨Fin (n+1) × J, inferInstance, fun q => projectionWeight n p.1 (q.1.val+1) * c q.2,
      fun q => (((q.1.val+1 : ℕ) : ℝ) • p.2) :: ls q.2, fun q => ⟨?_, ?_⟩, fun φ => ?_⟩
    · exact CC.cons ((hL p List.mem_cons_self).smul _) (h1 q.2).1
    · rw [List.length_cons, (h1 q.2).2, List.length_cons]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

lemma rep_sum {α : Type*} (x : List α) (c : α → ℝ) (H : α → (List (Set (Space n)) → ℝ) → ℝ)
    (m : ℕ) (h : ∀ a, IsRep (H a) m) : IsRep (fun φ => (x.map fun a => c a * H a φ).sum) m := by
  induction x with
  | nil => exact ⟨Empty, inferInstance, fun _ => 0, fun _ => [], fun j => j.elim, fun φ => by simp⟩
  | cons a x ih =>
    obtain ⟨J, _, d, ls, h1, h2⟩ := h a
    obtain ⟨J', _, d', ls', h1', h2'⟩ := ih
    refine ⟨J ⊕ J', inferInstance, Sum.elim (fun j => c a * d j) d', Sum.elim ls ls',
      fun j => ?_, fun φ => ?_⟩
    · rcases j with j | j
      · exact h1 j
      · exact h1' j
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [List.map_cons, List.sum_cons, h2, Finset.mul_sum, ← h2']
      simp only [mul_assoc]

lemma rep_poly {H : (List (Set (Space n)) → ℝ) → ℝ} {m : ℕ} (hH : IsRep H m)
    (φ : ℕ → List (Set (Space n)) → ℝ) (h : ∀ l, CC l → (fun s => φ s l) ∈ PolyN n) :
    (fun s => H (φ s)) ∈ PolyN n := by
  obtain ⟨J, _, c, ls, h1, h2⟩ := hH
  have : (fun s => H (φ s)) = ∑ j, c j • fun s => φ s (ls j) := by
    funext s
    rw [h2, Finset.sum_apply]; rfl
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h _ (h1 j).1)

/-- permutation invariant and polynomial in dilations -/
def Good (φ : List (Set (Space n)) → ℝ) : Prop :=
  PI φ ∧ ∀ (P : Polytope n) (l : List (Set (Space n))), CC l →
    (fun s : ℕ => φ (((s : ℝ) • P.val) :: l)) ∈ PolyN n

lemma Good.cons {φ : List (Set (Space n)) → ℝ} (h : Good φ) (Q : Polytope n) :
    Good fun l => φ (Q.val :: l) := by
  refine ⟨h.1.cons _, fun P l hl => ?_⟩
  have := h.2 P (Q.val :: l) (hl.cons (poly_Kc Q))
  convert this using 1
  funext s
  exact h.1 _ _ (List.Perm.swap _ _ _)

lemma hom (L : List (Factor n)) (hL : ∀ p ∈ L, ∃ P : Polytope n, P.val = p.2) :
    ∀ φ : List (Set (Space n)) → ℝ, Good φ →
      S L (fun l => φ (l.map fun A => (2 : ℝ) • A)) = 2 ^ (L.map Prod.fst).sum * S L φ := by
  induction L with
  | nil => intro φ _; simp [S]
  | cons p L ih =>
    intro φ hφ
    have hL' : ∀ q ∈ L, ∃ P : Polytope n, P.val = q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨P, hP⟩ := hL p List.mem_cons_self
    have hrep : IsRep (S L) L.length := rep_S L fun q hq => by
      obtain ⟨Q, hQ⟩ := hL' q hq
      rw [← hQ]; exact poly_Kc Q
    have hp : (fun t : ℕ => S L (fun l => φ (((t : ℝ) • P.val) :: l))) ∈ PolyN n :=
      rep_poly hrep (fun t l => φ (((t : ℝ) • P.val) :: l)) fun l hl => hφ.2 P l hl
    have h1 := pw_scale n p.1 2 hp
    simp only [S, List.map_cons, List.sum_cons]
    rw [← hP]
    have h2 : ∀ s : Fin (n+1), S L (fun l => φ (((2 : ℝ) • ((s.val+1 : ℕ) : ℝ) • P.val) ::
        l.map fun A => (2 : ℝ) • A)) = 2 ^ (L.map Prod.fst).sum *
        S L (fun l => φ ((((2 * (s.val+1) : ℕ) : ℝ) • P.val) :: l)) := fun s => by
      obtain ⟨Q, hQ⟩ := poly_smul ((2 * (s.val+1) : ℕ) : ℝ) P
      have e : (2 : ℝ) • ((s.val+1 : ℕ) : ℝ) • P.val = Q.val := by
        rw [hQ, smul_smul]; push_cast; rfl
      rw [e, ← hQ]
      exact ih hL' _ (hφ.cons Q)
    simp_rw [h2]
    have h3 : ∀ s : Fin (n+1), projectionWeight n p.1 (s.val+1) * (2 ^ (L.map Prod.fst).sum *
        S L (fun l => φ ((((2 * (s.val+1) : ℕ) : ℝ) • P.val) :: l))) =
        2 ^ (L.map Prod.fst).sum * (projectionWeight n p.1 (s.val+1) *
        S L (fun l => φ ((((2 * (s.val+1) : ℕ) : ℝ) • P.val) :: l))) := fun s => by ring
    simp_rw [h3]
    rw [← Finset.mul_sum, h1, pow_add]
    push_cast; ring

lemma rtv_double (l : List (Set (Space n))) (hl : l ≠ []) :
    relativeTranslationVolume (l.map fun A => (2 : ℝ) • A) =
      2 ^ (n * (l.length - 1)) * relativeTranslationVolume l := by
  obtain ⟨K, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.map_cons]
  exact rtv_reindex K l _ 2 two_pos (finCongr (List.length_map _)) fun i => by simp

lemma sp_zero (L : List (Factor n)) (hL : ∀ p ∈ L, ∃ P : Polytope n, P.val = p.2) (hne : L ≠ [])
    (hd : (L.map Prod.fst).sum ≠ n * (L.length - 1)) : scalarProduct L = 0 := by
  have h1 := hom L hL _ ⟨rtv_PI, fun P l hl => rtv_poly P hl⟩
  obtain ⟨J, _, c, ls, h2, h3⟩ := rep_S L fun q hq => by
    obtain ⟨Q, hQ⟩ := hL q hq
    rw [← hQ]; exact poly_Kc Q
  have h4 : S L (fun l => relativeTranslationVolume (l.map fun A => (2 : ℝ) • A)) =
      2 ^ (n * (L.length - 1)) * S L relativeTranslationVolume := by
    rw [h3, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hl : ls j ≠ [] := fun h => by
      have := (h2 j).2
      rw [h] at this
      exact hne (List.length_eq_zero_iff.mp this.symm)
    rw [rtv_double _ hl, (h2 j).2]; ring
  rw [h4] at h1
  rw [sp_eq]
  by_contra h0
  have h5 := mul_right_cancel₀ h0 h1
  exact hd (Nat.pow_right_injective le_rfl (by exact_mod_cast h5)).symm

end Lists

section Products

variable {n : ℕ}

/-- intersection with a translate -/
def KK (A B : Set (Space n)) (z : Space n) : Set (Space n) := A ∩ {x | x - z ∈ B}

lemma KK_Kc {A B : Set (Space n)} (hA : Kc A) (hB : Kc B) (z : Space n) : Kc (KK A B z) := by
  refine ⟨hA.1.inter_right (hB.1.isClosed.preimage (by fun_prop : Continuous fun x : Space n => x - z)),
    hA.2.inter ?_⟩
  intro x hx y hy a b ha hb hab
  have := hB.2 hx hy ha hb hab
  have e : a • (x - z) + b • (y - z) = a • x + b • y - z := by
    have : z = (a + b) • z := by rw [hab, one_smul]
    conv_rhs => rw [this]
    module
  rw [e] at this
  exact this

/-- Fubini for one factor -/
lemma merge {A B : Set (Space n)} (hA : Kc A) (hB : Kc B) {l : List (Set (Space n))} (hl : CC l) :
    Integrable (fun z : Space n => relativeTranslationVolume (KK A B z :: l)) ∧
    relativeTranslationVolume (A :: B :: l) =
      ∫ z : Space n, relativeTranslationVolume (KK A B z :: l) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l.length + 1) => Space n) 0 with he
  set T : Set (Space n × (Fin l.length → Space n)) :=
    {p | ∃ x ∈ A, x - p.1 ∈ B ∧ ∀ i, x - p.2 i ∈ l.get i} with hT
  have hTc : IsCompact T := by
    have h1 : T = (fun p : Space n × Space n × (Fin l.length → Space n) =>
        (p.1 - p.2.1, fun i => p.1 - p.2.2 i)) '' (A ×ˢ B ×ˢ (univ.pi fun i => l.get i)) := by
      ext p
      constructor
      · rintro ⟨x, hx, h1, h2⟩
        exact ⟨(x, x - p.1, fun i => x - p.2 i), ⟨hx, h1, fun i _ => h2 i⟩, by
          ext <;> simp⟩
      · rintro ⟨⟨x, c, q⟩, ⟨hx, hc, hq⟩, rfl⟩
        exact ⟨x, hx, by simpa using hc, fun i => by simpa using hq i (mem_univ i)⟩
    rw [h1]
    exact (hA.1.prod (hB.1.prod (isCompact_univ_pi fun i => (hl _ (List.get_mem l i)).1))).image
      (by fun_prop)
  have hTm : MeasurableSet T := hTc.measurableSet
  have hsl : ∀ z, Prod.mk z ⁻¹' T = TS (KK A B z) l := by
    intro z; ext y
    constructor
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨x, ⟨hx, h1⟩, h2⟩
    · rintro ⟨x, ⟨hx, h1⟩, h2⟩
      exact ⟨x, hx, h1, h2⟩
  have hvol : volume T = ∫⁻ z, volume (TS (KK A B z) l) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hTm]
    simp_rw [hsl]
  have hmeas : Measurable fun z => volume (TS (KK A B z) l) := by
    have := measurable_measure_prodMk_left (ν := (volume : Measure (Fin l.length → Space n))) hTm
    simp_rw [hsl] at this; exact this
  have hfin : ∫⁻ z, volume (TS (KK A B z) l) ≠ ⊤ := by
    rw [← hvol]; exact hTc.measure_lt_top.ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin, ?_⟩
  simp only [rtv_cons]
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin), ← hvol]
  have : TS A (B :: l) = e ⁻¹' T := by
    ext z
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, h 0, fun i => h i.succ⟩
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨x, hx, fun i => Fin.cases h1 h2 i⟩
  rw [this]
  exact congrArg ENNReal.toReal ((volume_preserving_piFinSuccAbove
    (fun _ : Fin (l.length + 1) => Space n) 0).measure_preimage_equiv _)

lemma CC_append_ls {l l' : List (Set (Space n))} (h : CC l) (h' : CC l') : CC (l ++ l') :=
  h.append h'

/-- a functional that kills every single factor kills every product -/
lemma kill_products {H : (List (Set (Space n)) → ℝ) → ℝ} {m : ℕ} (hH : IsRep H m)
    (h0 : ∀ K, Kc K → H (fun l => relativeTranslationVolume (K :: l)) = 0) :
    ∀ Bs : List (Set (Space n)), CC Bs → ∀ K, Kc K →
      H (fun l => relativeTranslationVolume (K :: (Bs ++ l))) = 0 := by
  intro Bs
  induction Bs with
  | nil => intro _ K hK; exact h0 K hK
  | cons B Bs ih =>
    intro hBs K hK
    have hB : Kc B := hBs B List.mem_cons_self
    have hBs' : CC Bs := fun A hA => hBs A (List.mem_cons_of_mem _ hA)
    obtain ⟨J, _, c, ls, h1, h2⟩ := hH
    have hm := fun j => merge hK hB (hBs'.append (h1 j).1)
    have hz : ∀ z, ∑ j, c j * relativeTranslationVolume (KK K B z :: (Bs ++ ls j)) = 0 :=
      fun z => by rw [← h2 (fun l => relativeTranslationVolume (KK K B z :: (Bs ++ l)))]
                  exact ih hBs' _ (KK_Kc hK hB z)
    rw [h2]
    have h3 : ∀ j, c j * relativeTranslationVolume (K :: (B :: Bs ++ ls j)) =
        ∫ z, c j * relativeTranslationVolume (KK K B z :: (Bs ++ ls j)) := fun j => by
      rw [integral_const_mul, ← (hm j).2]; rfl
    simp_rw [h3]
    rw [← integral_finsetSum _ fun j _ => (hm j).1.const_mul _]
    simp_rw [hz]; simp

/-- approximation of a compact convex set by polytopes -/
lemma approx {K : Set (Space n)} (hK : Kc K) : ∃ Q : ℕ → Polytope n, ∀ l, CC l →
    Tendsto (fun m => relativeTranslationVolume ((Q m).val :: l)) atTop
      (𝓝 (relativeTranslationVolume (K :: l))) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · refine ⟨fun _ => ⟨∅, ∅, by simp⟩, fun l _ => tendsto_const_nhds⟩
  haveI : Nonempty K := hKn.to_subtype
  set u : ℕ → Space n := fun k => (TopologicalSpace.denseSeq K k : Space n) with hu
  have huK : ∀ k, u k ∈ K := fun k => (TopologicalSpace.denseSeq K k).2
  set P : ℕ → Set (Space n) := fun m =>
    convexHull ℝ (((Finset.range m).image u : Finset (Space n)) : Set (Space n)) with hP
  have hmono : Monotone P := fun a b hab => convexHull_mono (by
    exact_mod_cast Finset.image_subset_image (Finset.range_mono hab))
  have hPK : ∀ m, P m ⊆ K := fun m => convexHull_min (by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact huK k) hK.2
  have hdense : K ⊆ closure (⋃ m, P m) := by
    have h1 : K ⊆ closure (range u) := by
      intro x hx
      have := (TopologicalSpace.denseRange_denseSeq K) ⟨x, hx⟩
      have h2 := image_closure_subset_closure_image (continuous_subtype_val (p := (· ∈ K)))
        (mem_image_of_mem _ this)
      rwa [← range_comp] at h2
    refine h1.trans (closure_mono ?_)
    rintro _ ⟨k, rfl⟩
    refine mem_iUnion.mpr ⟨k + 1, subset_convexHull ℝ _ ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.self_mem_range_succ k))
  refine ⟨fun m => ⟨P m, _, rfl⟩, fun l hl => ?_⟩
  have hTmono : Monotone fun m => TS (P m) l := fun a b hab z ⟨x, hx, h⟩ => ⟨x, hmono hab hx, h⟩
  have hTK : ∀ m, TS (P m) l ⊆ TS K l := fun m z ⟨x, hx, h⟩ => ⟨x, hPK m hx, h⟩
  have hUc : Convex ℝ (⋃ m, TS (P m) l) :=
    (hTmono.directed_le).convex_iUnion fun m => TS_convex (convex_convexHull ℝ _) hl
  have hcl : TS K l ⊆ closure (⋃ m, TS (P m) l) := by
    rintro z ⟨x, hx, h⟩
    have hc : Continuous fun y : Space n => (fun i : Fin l.length => y - (x - z i)) := by fun_prop
    have h2 := image_closure_subset_closure_image hc (mem_image_of_mem _ (hdense hx))
    have h3 : (fun i : Fin l.length => x - (x - z i)) = z := by funext i; abel
    simp only [h3] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨m, y, hm, fun i => ?_⟩
    change y - (y - (x - z i)) ∈ l.get i
    rw [sub_sub_cancel]; exact h i
  have hvol : volume (⋃ m, TS (P m) l) = volume (TS K l) := by
    apply le_antisymm (measure_mono (iUnion_subset hTK))
    refine (measure_mono hcl).trans ?_
    rw [closure_eq_self_union_frontier]
    refine (measure_union_le _ _).trans ?_
    rw [hUc.addHaar_frontier volume, add_zero]
  have ht := tendsto_measure_iUnion_atTop (μ := volume) hTmono
  rw [hvol] at ht
  exact (ENNReal.tendsto_toReal (TS_compact hK.1 hl).measure_lt_top.ne).comp ht

/-- cube of side `2 r` -/
def cube (n : ℕ) (r : ℝ) : Set (Space n) := Icc (fun _ => -r) (fun _ => r)

lemma cube_Kc (r : ℝ) : Kc (cube n r) := ⟨isCompact_Icc, convex_Icc _ _⟩

lemma cube_vol {r : ℝ} (hr : 0 ≤ r) : (volume (cube n r)).toReal = (2 * r) ^ n := by
  rw [cube, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => by linarith)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; ring

lemma mem_cube {r : ℝ} {x : Space n} : x ∈ cube n r ↔ ∀ i, |x i| ≤ r := by
  simp only [cube, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma rtv_mono {A B : Set (Space n)} (h : A ⊆ B) (hB : Kc B) {l : List (Set (Space n))} (hl : CC l) :
    relativeTranslationVolume (A :: l) ≤ relativeTranslationVolume (B :: l) := by
  rw [rtv_cons, rtv_cons]
  exact ENNReal.toReal_mono (TS_compact hB.1 hl).measure_lt_top.ne
    (measure_mono fun z ⟨x, hx, hz⟩ => ⟨x, h hx, hz⟩)

lemma rtv_translate (B : Set (Space n)) (z : Space n) (l : List (Set (Space n))) :
    relativeTranslationVolume ({x | x - z ∈ B} :: l) = relativeTranslationVolume (B :: l) := by
  rw [rtv_cons, rtv_cons]
  have : TS {x | x - z ∈ B} l = (fun w => w + fun _ => -z) ⁻¹' TS B l := by
    ext w
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x - z, hx, fun i => ?_⟩
      change x - z - (w i + -z) ∈ l.get i
      rw [show x - z - (w i + -z) = x - w i by abel]; exact h i
    · rintro ⟨x, hx, h⟩
      refine ⟨x + z, by simpa using hx, fun i => ?_⟩
      have h : x - (w i + -z) ∈ l.get i := h i
      rwa [show x - (w i + -z) = x + z - w i by abel] at h
  rw [this, measure_preimage_add_right]

/-- a huge cube acts as the unit up to its volume -/
lemma cube_limit {l : List (Set (Space n))} (hl : CC l) (hne : l ≠ []) :
    Tendsto (fun R : ℕ => relativeTranslationVolume (cube n R :: l) / (2 * (R : ℝ)) ^ n) atTop
      (𝓝 (relativeTranslationVolume l)) := by
  obtain ⟨B, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hB : Kc B := hl B List.mem_cons_self
  have hl' : CC l := fun A hA => hl A (List.mem_cons_of_mem _ hA)
  obtain ⟨r0, hr0⟩ := hB.1.isBounded.exists_norm_le
  obtain ⟨r, hr⟩ := exists_nat_ge r0
  have hBr : ∀ x ∈ B, ∀ i, |x i| ≤ r := fun x hx i =>
    ((norm_le_pi_norm x i).trans (hr0 x hx)).trans hr
  set v := relativeTranslationVolume (B :: l) with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hr1 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hci : ∀ (t c : ℝ), Integrable ((cube n t).indicator fun _ => c) := fun t c =>
    (integrable_indicator_iff (cube_Kc t).1.measurableSet).mpr
      (integrableOn_const (cube_Kc t).1.measure_lt_top.ne)
  have hcI : ∀ t : ℝ, 0 ≤ t → ∫ z, (cube n t).indicator (fun _ => v) z = (2 * t) ^ n * v :=
    fun t ht => by
      rw [integral_indicator_const _ (cube_Kc t).1.measurableSet, smul_eq_mul]
      congr 1
      exact cube_vol ht
  have hup : ∀ R : ℕ, relativeTranslationVolume (cube n R :: B :: l) ≤ (2 * ((R:ℝ) + r)) ^ n * v := by
    intro R
    obtain ⟨h1, h2⟩ := merge (cube_Kc (n := n) R) hB hl'
    rw [h2, ← hcI _ (by positivity)]
    refine integral_mono h1 (hci _ _) fun z => ?_
    change relativeTranslationVolume (KK (cube n R) B z :: l) ≤ _
    by_cases hz : z ∈ cube n (R + r)
    · rw [indicator_of_mem hz, hv, ← rtv_translate B z l]
      refine rtv_mono inter_subset_right ?_ hl'
      have h3 : {x | x - z ∈ B} = KK {x | x - z ∈ B} {x | x - z ∈ B} 0 := by
        ext x; simp [KK]
      refine ⟨?_, ?_⟩
      · have : {x | x - z ∈ B} = (fun x => x + z) '' B := by
          ext x
          exact ⟨fun h => ⟨x - z, h, sub_add_cancel _ _⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [this]; exact hB.1.image (by fun_prop)
      · have : {x | x - z ∈ B} = (fun x => x + z) '' B := by
          ext x
          exact ⟨fun h => ⟨x - z, h, sub_add_cancel _ _⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [this]
        have h5 := hB.2.translate z
        simpa [add_comm] using h5
    · rw [indicator_of_notMem hz]
      have : KK (cube n R) B z = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hx, hxz⟩
        apply hz
        rw [mem_cube] at hx ⊢
        intro i
        have h4 := hBr _ hxz i
        have h5 := hx i
        rw [Pi.sub_apply] at h4
        rw [abs_le] at h4 h5 ⊢
        constructor <;> linarith
      rw [this, rtv_cons]
      have : TS (∅ : Set (Space n)) l = ∅ := by
        ext w; simp [TS]
      simp [this]
  have hlo : ∀ R : ℕ, r ≤ R → (2 * ((R:ℝ) - r)) ^ n * v ≤
      relativeTranslationVolume (cube n R :: B :: l) := by
    intro R hR
    have hR' : (r:ℝ) ≤ R := by exact_mod_cast hR
    obtain ⟨h1, h2⟩ := merge (cube_Kc (n := n) R) hB hl'
    rw [h2, ← hcI _ (by linarith)]
    refine integral_mono (hci _ _) h1 fun z => ?_
    change _ ≤ relativeTranslationVolume (KK (cube n R) B z :: l)
    by_cases hz : z ∈ cube n (R - r)
    · rw [indicator_of_mem hz, hv, ← rtv_translate B z l]
      refine rtv_mono ?_ (KK_Kc (cube_Kc _) hB z) hl'
      intro x hx
      refine ⟨?_, hx⟩
      rw [mem_cube] at hz ⊢
      intro i
      have h4 := hBr _ hx i
      have h5 := hz i
      rw [Pi.sub_apply] at h4
      rw [abs_le] at h4 h5 ⊢
      constructor <;> linarith
    · rw [indicator_of_notMem hz]; exact ENNReal.toReal_nonneg
  have hinv : Tendsto (fun R : ℕ => (r : ℝ) / R) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have t1 : Tendsto (fun R : ℕ => (1 - (r:ℝ) / R) ^ n * v) atTop (𝓝 v) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub hinv).pow n |>.mul_const v
    simpa using this
  have t2 : Tendsto (fun R : ℕ => (1 + (r:ℝ) / R) ^ n * v) atTop (𝓝 v) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).add hinv).pow n |>.mul_const v
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (r + 1)] with R hR
    have hR0 : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (hlo R (by omega))
    rw [mul_right_comm, ← mul_pow]
    congr 2; field_simp
  · filter_upwards [eventually_ge_atTop (r + 1)] with R hR
    have hR0 : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    rw [div_le_iff₀ (by positivity)]
    refine (hup R).trans (le_of_eq ?_)
    rw [mul_right_comm, ← mul_pow]
    congr 2; field_simp

/-- a functional that kills every single factor kills the plain volume -/
lemma kill_unit {H : (List (Set (Space n)) → ℝ) → ℝ} {m : ℕ} (hH : IsRep H m) (hm : m ≠ 0)
    (h0 : ∀ K, Kc K → H (fun l => relativeTranslationVolume (K :: l)) = 0) :
    H relativeTranslationVolume = 0 := by
  obtain ⟨J, _, c, ls, h1, h2⟩ := hH
  have ht : Tendsto (fun R : ℕ => ∑ j, c j *
      (relativeTranslationVolume (cube n R :: ls j) / (2 * (R : ℝ)) ^ n)) atTop
      (𝓝 (∑ j, c j * relativeTranslationVolume (ls j))) :=
    tendsto_finset_sum _ fun j _ => (cube_limit (h1 j).1 fun h => hm (by
      rw [← (h1 j).2, h]; rfl)).const_mul _
  have hz : ∀ R : ℕ, ∑ j, c j *
      (relativeTranslationVolume (cube n R :: ls j) / (2 * (R : ℝ)) ^ n) = 0 := fun R => by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← h2 (fun l => relativeTranslationVolume (cube n R :: l)),
      h0 _ (cube_Kc _), zero_div]
  simp_rw [hz] at ht
  rw [h2]
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma list_sum_comm {α ι : Type*} [Fintype ι] (x : List α) (c : α → ℝ) (w : ι → ℝ)
    (g : α → ι → ℝ) : (x.map fun a => c a * ∑ s, w s * g a s).sum =
      ∑ s, w s * (x.map fun a => c a * g a s).sum := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, List.sum_cons, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [List.map_cons, List.sum_cons]; ring

/-- killing all polytopes in the correct degree means killing all compact convex sets -/
lemma kill_single {α : Type*} (hn : 0 < n) (x : List α) (c : α → ℝ) (F : α → List (Factor n))
    (r : ℕ) (hr : r ≤ n) (hF : ∀ a, ∀ p ∈ F a, ∃ P : Polytope n, P.val = p.2)
    (hlen : ∀ a, (F a).length = r) (hsum : ∀ a, ((F a).map Prod.fst).sum = r * (n - 1))
    (h : ∀ Q : Polytope n, (x.map fun a => c a * scalarProduct (F a ++ [(r, Q.val)])).sum = 0) :
    ∀ K, Kc K →
      (x.map fun a => c a * S (F a) fun l => relativeTranslationVolume (K :: l)).sum = 0 := by
  have hrep : IsRep (fun φ => (x.map fun a => c a * S (F a) φ).sum) r :=
    rep_sum x c (fun a => S (F a)) r fun a => by
      rw [← hlen a]
      exact rep_S _ fun p hp => by
        obtain ⟨P, hP⟩ := hF a p hp
        rw [← hP]; exact poly_Kc P
  have hQ : ∀ Q : Polytope n,
      (x.map fun a => c a * S (F a) fun l => relativeTranslationVolume (Q.val :: l)).sum = 0 := by
    intro Q
    have hp := rep_poly hrep (fun (t : ℕ) l => relativeTranslationVolume (((t : ℝ) • Q.val) :: l))
      fun l hl => rtv_poly Q hl
    have h1 := pw_total n hp
    simp only [Nat.cast_one, one_smul] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [← list_sum_comm x c (fun s : Fin (n+1) => projectionWeight n d (s.val+1))
      (fun a s => S (F a) fun l => relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) :: l))]
    have h2 : ∀ a, ∑ s : Fin (n+1), projectionWeight n d (s.val+1) *
        S (F a) (fun l => relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) :: l)) =
        scalarProduct ((d, Q.val) :: F a) := fun a => (sp_eq ((d, Q.val) :: F a)).symm
    simp_rw [h2]
    by_cases hdr : d = r
    · subst hdr
      rw [← h Q]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [sp_eq, sp_eq, S_perm (List.perm_append_singleton _ _).symm _ rtv_PI]
    · have h3 : ∀ a, scalarProduct ((d, Q.val) :: F a) = 0 := fun a => by
        apply sp_zero
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨Q, rfl⟩
          · exact hF a p hp
        · exact List.cons_ne_nil _ _
        · rw [List.map_cons, List.sum_cons, hsum, List.length_cons, hlen, Nat.add_sub_cancel]
          intro he
          apply hdr
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at he
          nlinarith
      simp [h3]
  intro K hK
  obtain ⟨Q, hQK⟩ := approx hK
  obtain ⟨J, _, d, ls, h1, h2⟩ := hrep
  have ht : Tendsto (fun m => ∑ j, d j * relativeTranslationVolume ((Q m).val :: ls j)) atTop
      (𝓝 (∑ j, d j * relativeTranslationVolume (K :: ls j))) :=
    tendsto_finset_sum _ fun j _ => (hQK _ (h1 j).1).const_mul _
  have hz : ∀ m, ∑ j, d j * relativeTranslationVolume ((Q m).val :: ls j) = 0 := fun m => by
    rw [← h2 (fun l => relativeTranslationVolume ((Q m).val :: l))]; exact hQ (Q m)
  simp_rw [hz] at ht
  refine (h2 (fun l => relativeTranslationVolume (K :: l))).trans ?_
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- a killed combination stays killed after any further factors -/
lemma kill_pre {α : Type*} (x : List α) (c : α → ℝ) (F : α → List (Factor n)) (r : ℕ)
    (hr : r ≠ 0) (hF : ∀ a, ∀ p ∈ F a, ∃ P : Polytope n, P.val = p.2)
    (hlen : ∀ a, (F a).length = r)
    (h : ∀ K, Kc K →
      (x.map fun a => c a * S (F a) fun l => relativeTranslationVolume (K :: l)).sum = 0)
    (pre : List (Factor n)) (hpre : ∀ p ∈ pre, Kc p.2) :
    (x.map fun a => c a * scalarProduct (pre ++ F a)).sum = 0 := by
  have hrep : IsRep (fun φ => (x.map fun a => c a * S (F a) φ).sum) r :=
    rep_sum x c (fun a => S (F a)) r fun a => by
      rw [← hlen a]
      exact rep_S _ fun p hp => by
        obtain ⟨P, hP⟩ := hF a p hp
        rw [← hP]; exact poly_Kc P
  have hB := kill_products hrep h
  have hN : ∀ pre : List (Factor n), (∀ p ∈ pre, Kc p.2) → ∀ Bs, CC Bs → ∀ K, Kc K →
      (x.map fun a => c a * S (pre ++ F a) fun l =>
        relativeTranslationVolume (K :: (Bs ++ l))).sum = 0 := by
    intro pre
    induction pre with
    | nil => intro _ Bs hBs K hK; exact hB Bs hBs K hK
    | cons p pre ih =>
      intro hp Bs hBs K hK
      simp only [List.cons_append, S]
      rw [list_sum_comm x c (fun s : Fin (n+1) => projectionWeight n p.1 (s.val+1))
        (fun a s => S (pre ++ F a) fun l =>
          relativeTranslationVolume (K :: (Bs ++ (((s.val+1 : ℕ) : ℝ) • p.2) :: l)))]
      refine Finset.sum_eq_zero fun s _ => ?_
      have h1 := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (Bs ++ [((s.val+1 : ℕ) : ℝ) • p.2])
        (hBs.append (CC.cons ((hp p List.mem_cons_self).smul _) (fun A hA => by simp at hA))) K hK
      simp only [List.append_assoc, List.singleton_append] at h1
      rw [h1, mul_zero]
  simp_rw [sp_eq]
  rcases pre with _ | ⟨p, pre⟩
  · exact kill_unit hrep hr h
  · simp only [List.cons_append, S]
    rw [list_sum_comm x c (fun s : Fin (n+1) => projectionWeight n p.1 (s.val+1))
      (fun a s => S (pre ++ F a) fun l =>
        relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • p.2) :: l))]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h1 := hN pre (fun q hq => hpre q (List.mem_cons_of_mem _ hq)) []
      (fun A hA => by simp at hA) _ ((hpre p List.mem_cons_self).smul ((s.val+1 : ℕ) : ℝ))
    simp only [List.nil_append] at h1
    rw [h1, mul_zero]

end Products


/-! ### A factor of dilation degree `n` -/

section Top
open Polynomial

variable {n : ℕ}

lemma top_limit (Q : Set (Space n)) (hQ : Kc Q) {l : List (Set (Space n))} (hl : CC l)
    (hne : l ≠ []) :
    Tendsto (fun s : ℕ => relativeTranslationVolume (((s : ℝ) • Q) :: l) / (s : ℝ) ^ n) atTop
      (𝓝 ((volume Q).toReal * relativeTranslationVolume l)) := by
  obtain ⟨B, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hB : Kc B := hl B List.mem_cons_self
  have hl' : CC l := fun A hA => hl A (List.mem_cons_of_mem _ hA)
  set v := relativeTranslationVolume (B :: l) with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  obtain ⟨b, hb⟩ := hB.1.isBounded.exists_norm_le
  obtain ⟨q, hq⟩ := hQ.1.isBounded.exists_norm_le
  have hshift : ∀ z, Kc {x | x - z ∈ B} := fun z => by
    have : {x | x - z ∈ B} = (fun x => x + z) '' B := by
      ext x
      exact ⟨fun h => ⟨x - z, h, sub_add_cancel _ _⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [this]
    refine ⟨hB.1.image (by fun_prop), ?_⟩
    have h5 := hB.2.translate z
    simpa [add_comm] using h5
  set g : ℕ → Space n → ℝ := fun s z =>
    relativeTranslationVolume (KK ((s : ℝ) • Q) B z :: l) with hg
  have hgint : ∀ s, Integrable (g s) := fun s => (merge (hQ.smul s) hB hl').1
  have hgv : ∀ s z, g s z ≤ v := fun s z => by
    rw [hv, ← rtv_translate B z l]
    exact rtv_mono inter_subset_right (hshift z) hl'
  have hg0 : ∀ s z, 0 ≤ g s z := fun s z => ENNReal.toReal_nonneg
  have hgE : ∀ (s : ℕ) z, KK ((s : ℝ) • Q) B z = ∅ → g s z = 0 := fun s z h => by
    have h2 : TS (∅ : Set (Space n)) l = ∅ := by ext w; simp [TS]
    simp only [hg]
    rw [h, rtv_cons, h2]; simp
  have hgF : ∀ (s : ℕ) z, {x | x - z ∈ B} ⊆ (s : ℝ) • Q → g s z = v := fun s z h => by
    have h2 : KK ((s : ℝ) • Q) B z = {x | x - z ∈ B} :=
      Subset.antisymm inter_subset_right fun x hx => ⟨h hx, hx⟩
    simp only [hg]
    rw [h2, rtv_translate]
  have hscale : ∀ s : ℕ, 1 ≤ s →
      relativeTranslationVolume (((s : ℝ) • Q) :: B :: l) / (s : ℝ) ^ n =
        ∫ y, g s ((s : ℝ) • y) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    rw [Measure.integral_comp_smul volume (g s) (s : ℝ), Module.finrank_fin_fun, (merge (hQ.smul s) hB hl').2,
      abs_of_pos (by positivity), smul_eq_mul]
    simp only [hg]
    ring
  have hlim : Tendsto (fun s : ℕ => ∫ y, g s ((s : ℝ) • y)) atTop
      (𝓝 (∫ y, Q.indicator (fun _ => v) y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : Space n) (q + |b|)).indicator fun _ => v) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      exact ((integrable_comp_smul_iff volume (g s) hs0).2 (hgint s)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with s hs
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (hg0 _ _)]
      by_cases hy : y ∈ Metric.closedBall (0 : Space n) (q + |b|)
      · rw [indicator_of_mem hy]; exact hgv _ _
      · rw [indicator_of_notMem hy]
        have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
        have hs0 : (0 : ℝ) < s := by linarith
        apply le_of_eq
        apply hgE
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hxQ, hx⟩
        have hx' : x - (s : ℝ) • y ∈ B := hx
        rw [mem_smul_set_iff_inv_smul_mem₀ hs0.ne'] at hxQ
        apply hy
        rw [mem_closedBall_zero_iff]
        have e : y = (s : ℝ)⁻¹ • x - (s : ℝ)⁻¹ • (x - (s : ℝ) • y) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]; abel
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add (hq _ hxQ) ?_)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div, div_le_iff₀ hs0]
        have h1 := (hb _ hx').trans (le_abs_self b)
        nlinarith [abs_nonneg b]
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    · have hfr : ∀ᵐ y ∂(volume : Measure (Space n)), y ∉ frontier Q :=
        measure_eq_zero_iff_ae_notMem.1 (hQ.2.addHaar_frontier volume)
      filter_upwards [hfr] with y hy
      have hbs : Tendsto (fun s : ℕ => (|b| + 1) / (s : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      by_cases hyQ : y ∈ Q
      · rw [indicator_of_mem hyQ]
        have hyi : y ∈ interior Q := by
          by_contra h; exact hy ⟨subset_closure hyQ, h⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hyi
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hbs.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with s hs hs1
        have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
        symm
        apply hgF
        intro x hx
        have hx' : x - (s : ℝ) • y ∈ B := hx
        rw [mem_smul_set_iff_inv_smul_mem₀ hs0.ne']
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have e : (s : ℝ)⁻¹ • x - y = (s : ℝ)⁻¹ • (x - (s : ℝ) • y) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div]
        refine lt_of_le_of_lt ?_ hs
        have := hb _ hx'
        have := le_abs_self b
        gcongr; linarith
      · rw [indicator_of_notMem hyQ]
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hQ.1.isClosed.isOpen_compl y hyQ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hbs.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with s hs hs1
        have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
        symm
        apply hgE
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hxQ, hx⟩
        have hx' : x - (s : ℝ) • y ∈ B := hx
        rw [mem_smul_set_iff_inv_smul_mem₀ hs0.ne'] at hxQ
        refine hball ?_ hxQ
        rw [Metric.mem_ball, dist_eq_norm]
        have e : (s : ℝ)⁻¹ • x - y = (s : ℝ)⁻¹ • (x - (s : ℝ) • y) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_eq_div]
        refine lt_of_le_of_lt ?_ hs
        have := hb _ hx'
        have := le_abs_self b
        gcongr; linarith
  rw [integral_indicator_const _ hQ.1.measurableSet, smul_eq_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact (hscale s hs).symm

/-- Extraction of the degree-`n` part. -/
lemma top_coeff (P : Polytope n) {l : List (Set (Space n))} (hl : CC l) (hne : l ≠ []) :
    ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
      relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • P.val) :: l) =
      (volume P.val).toReal * relativeTranslationVolume l := by
  obtain ⟨p, hp, hpe⟩ := rtv_poly P hl
  have h1 : ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
      relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • P.val) :: l) = p.coeff n := by
    rw [← pw_coeff n n p hp]
    exact Finset.sum_congr rfl fun s _ => by rw [← hpe (s.val+1)]
  rw [h1]
  refine tendsto_nhds_unique ?_ (top_limit P.val (poly_Kc P) hl hne)
  set q : ℝ[X] := p - C (p.coeff n) * X ^ n with hq
  have hqd : q.degree < (X ^ n : ℝ[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    intro m hm
    rw [hq, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · rw [if_neg hm.ne', coeff_eq_zero_of_natDegree_lt (hp.trans_lt hm)]; simp
  have h2 := (Polynomial.div_tendsto_atTop_zero_of_degree_lt q (X ^ n) hqd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h3 := h2.const_add (p.coeff n)
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have h4 := hpe s
  simp only at h4
  simp only [Function.comp_apply]
  rw [h4, hq, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring

lemma top_factor (L : List (Factor n)) (hL : ∀ p ∈ L, Kc p.2) (hne : L ≠ []) (Q : Polytope n) :
    scalarProduct (L ++ [(n, Q.val)]) = (volume Q.val).toReal * scalarProduct L := by
  have hperm : (L ++ [(n, Q.val)]).Perm ((n, Q.val) :: L) := List.perm_append_singleton _ _
  rw [sp_eq, S_perm hperm _ rtv_PI, sp_eq]
  show ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
      S L (fun l => relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) :: l)) = _
  simp only [← sum_S, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcc : CC (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) := by
    intro A hA
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact (hL _ (List.get_mem L i)).smul _
  have hn : (List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_ofFn] at this
    exact hne (List.length_eq_zero_iff.1 this)
  have h := top_coeff Q hcc hn
  calc _ = (∏ i : Fin L.length, projectionWeight n (L.get i).1 ((t i).val+1)) *
        ∑ s : Fin (n+1), projectionWeight n n (s.val+1) *
          relativeTranslationVolume ((((s.val+1 : ℕ) : ℝ) • Q.val) ::
            List.ofFn fun i : Fin L.length => (((t i).val+1 : ℕ) : ℝ) • (L.get i).2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [h]; ring

end Top

theorem final : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H2 := by
  intro n hn P Q
  apply top_factor
  · intro p hp
    obtain ⟨R, -, rfl⟩ := List.mem_map.1 hp
    exact poly_Kc R
  · intro h
    have := congrArg List.length h
    simp [generatorFactors] at this
    omega

end OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H3_R1.H2 :=
  OMA.P_arxiv_2504_16678_R1_H3_R1_H3_R1_H2.final
