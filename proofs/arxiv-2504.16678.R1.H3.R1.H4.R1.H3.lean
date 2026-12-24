import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1
import Mathlib

/-!
# The class of a product of generators determines its density

Part of the file is the subdivision formula for the pairing with a polytope `Q`. The new part
compares a cross-polytope in `h^⊥` with its hull with one more vertex `-ε h`. The exposed faces
differ only on a thin cone, so only the flat of `h` and points near the ray of `h` contribute.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H3.A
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

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H3.A

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H3.B
open MeasureTheory Set Filter Topology OMA.S_arxiv_2504_16678
open scoped Pointwise

section Lexi

variable {I : Type*} [Fintype I]

/-- negative in the lexicographic order given by a list of functionals -/
def Neg : List ((I → ℝ) →ₗ[ℝ] ℝ) → (I → ℝ) → Prop
  | [], _ => False
  | f :: fs, d => f d < 0 ∨ (f d = 0 ∧ Neg fs d)

lemma Neg.smul {fs : List ((I → ℝ) →ₗ[ℝ] ℝ)} {d : I → ℝ} (h : Neg fs d) {e : ℝ} (he : 0 < e) :
    Neg fs (e • d) := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    rcases h with h | ⟨h, h'⟩
    · left; rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg he h
    · right; exact ⟨by rw [map_smul, h, smul_zero], ih h'⟩

lemma exists_min (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) : ∀ K : Set (I → ℝ), IsCompact K → K.Nonempty →
    ∃ l ∈ K, ∀ m ∈ K, ¬ Neg fs (m - l) := by
  induction fs with
  | nil => rintro K _ ⟨l, hl⟩; exact ⟨l, hl, fun m _ h => h⟩
  | cons f fs ih =>
    intro K hK hKn
    have hf : Continuous f := f.continuous_of_finiteDimensional
    obtain ⟨l0, hl0, hmin⟩ := hK.exists_isMinOn hKn hf.continuousOn
    obtain ⟨l, ⟨hl, hl1⟩, h⟩ := ih (K ∩ {m | f m = f l0})
      (hK.inter_right (isClosed_eq hf continuous_const)) ⟨l0, hl0, rfl⟩
    have hl1 : f l = f l0 := hl1
    refine ⟨l, hl, fun m hm hn => ?_⟩
    have h0 : f l0 ≤ f m := hmin hm
    rcases hn with hn | ⟨hn, hn'⟩
    · rw [map_sub] at hn; linarith
    · rw [map_sub] at hn
      exact h m ⟨hm, show f m = f l0 by linarith⟩ hn'

lemma zero_of_not_neg (fs : List ((I → ℝ) →ₗ[ℝ] ℝ)) (d : I → ℝ) (h1 : ¬ Neg fs d)
    (h2 : ¬ Neg fs (-d)) : ∀ f ∈ fs, f d = 0 := by
  induction fs with
  | nil => intro f hf; simp at hf
  | cons g fs ih =>
    have a1 : ¬ g d < 0 := fun h => h1 (Or.inl h)
    have a2 : ¬ g (-d) < 0 := fun h => h2 (Or.inl h)
    rw [map_neg] at a2
    have a3 : g d = 0 := by linarith
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact a3
    · exact ih (fun h => h1 (Or.inr ⟨a3, h⟩))
        (fun h => h2 (Or.inr ⟨by rw [map_neg, a3, neg_zero], h⟩)) f hf

end Lexi

section Cells

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (κ : I → Fin k)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [FiniteDimensional ℝ Z] (μ : Measure Z) [μ.IsAddHaarMeasure] (w : I → Z)

/-- evaluation of a combination -/
noncomputable def B : (I → ℝ) →ₗ[ℝ] Z := Fintype.linearCombination ℝ w

lemma B_apply (l : I → ℝ) : B w l = ∑ j, l j • w j := Fintype.linearCombination_apply _ _ _

/-- colour sums -/
noncomputable def col : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun i => ∑ j ∈ Finset.univ.filter (fun j => κ j = i), LinearMap.proj j

lemma col_apply (l : I → ℝ) (i : Fin k) :
    col κ l i = ∑ j ∈ Finset.univ.filter (fun j => κ j = i), l j := by
  simp [col]

/-- the order: first a given cost, then the coordinates -/
noncomputable def ord (c : I → ℝ) : List ((I → ℝ) →ₗ[ℝ] ℝ) :=
  Fintype.linearCombination ℝ c :: (Finset.univ : Finset I).toList.map (fun j => LinearMap.proj j)

lemma zero_of_ord {c d : I → ℝ} (h1 : ¬ Neg (ord c) d) (h2 : ¬ Neg (ord c) (-d)) : d = 0 := by
  have h := zero_of_not_neg _ d h1 h2
  funext j
  refine h (LinearMap.proj j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, by simp, rfl⟩))

/-- lexicographically minimal representation -/
def Opt (c l : I → ℝ) : Prop :=
  ∀ m : I → ℝ, (∀ j, 0 ≤ m j) → col κ m = col κ l → B w m = B w l → ¬ Neg (ord c) (m - l)

/-- support exactly `τ` -/
def Sup (τ : Finset I) (l : I → ℝ) : Prop := (∀ j ∈ τ, 0 < l j) ∧ ∀ j, j ∉ τ → l j = 0

lemma Sup.nonneg {τ : Finset I} {l : I → ℝ} (h : Sup τ l) (j : I) : 0 ≤ l j := by
  by_cases hj : j ∈ τ
  · exact (h.1 j hj).le
  · exact (h.2 j hj).ge

omit [DecidableEq I] in
lemma small {τ : Finset I} {l d : I → ℝ} (h : ∀ j ∈ τ, 0 < l j) :
    ∃ e : ℝ, 0 < e ∧ ∀ j ∈ τ, 0 < l j + e * d j := by
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j ∈ τ, 0 < l j + e * d j := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hc : Continuous fun e : ℝ => l j + e * d j := by fun_prop
    have : Tendsto (fun e : ℝ => l j + e * d j) (𝓝 0) (𝓝 (l j)) := by simpa using hc.tendsto 0
    exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds (h j hj)))
  obtain ⟨e, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h2, h1⟩

lemma opt_unique {c l m : I → ℝ} (hl : ∀ j, 0 ≤ l j) (hm : ∀ j, 0 ≤ m j) (h1 : Opt κ w c l)
    (h2 : Opt κ w c m) (hc : col κ m = col κ l) (hB : B w m = B w l) : m = l := by
  have a1 := h1 m hm hc hB
  have a2 := h2 l hl hc.symm hB.symm
  rw [← neg_sub] at a2
  exact sub_eq_zero.mp (zero_of_ord a1 a2)

lemma opt_transfer {τ : Finset I} {c l m : I → ℝ} (hl : Sup τ l) (hm : Sup τ m)
    (h : Opt κ w c l) : Opt κ w c m := by
  intro m' hm' hc hB hn
  obtain ⟨e, he, h1⟩ := small (d := m' - m) hl.1
  refine h (l + e • (m' - m)) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (h1 j hj).le
    · have a1 := hl.2 j hj
      have a2 := hm.2 j hj
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, a1, a2, sub_zero, zero_add]
      exact mul_nonneg he.le (hm' j)
  · rw [map_add, map_smul, map_sub, hc, sub_self, smul_zero, add_zero]
  · rw [map_add, map_smul, map_sub, hB, sub_self, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hn.smul he

/-- the support is a cell of the decomposition -/
def Cell (c : I → ℝ) (τ : Finset I) : Prop := ∀ l, Sup τ l → Opt κ w c l

/-- the points in the cell -/
def U (τ : Finset I) (t : Fin k → ℝ) : Set Z := B w '' {l | Sup τ l ∧ col κ l = t}

/-- the sum of the dilated bodies -/
def ZZ (t : Fin k → ℝ) : Set Z := B w '' {l | (∀ j, 0 ≤ l j) ∧ col κ l = t}

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma exists_opt (c : I → ℝ) (t : Fin k → ℝ) {z : Z} (hz : z ∈ ZZ κ w t) :
    ∃ l, (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z ∧ Opt κ w c l := by
  obtain ⟨l0, ⟨h0, h1⟩, h2⟩ := hz
  set K : Set (I → ℝ) := {l | (∀ j, 0 ≤ l j) ∧ col κ l = t ∧ B w l = z} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))) ?_ ?_
    · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · have : {l : I → ℝ | ∀ j, 0 ≤ l j} = ⋂ j, {l | 0 ≤ l j} := by ext; simp
        have h : IsClosed {l : I → ℝ | ∀ j, 0 ≤ l j} := by
          rw [this]
          exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
        exact h
      · exact isClosed_eq (col κ).continuous_of_finiteDimensional continuous_const
      · exact isClosed_eq (B w).continuous_of_finiteDimensional continuous_const
    · rintro l ⟨a1, a2, _⟩
      refine ⟨a1, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1 i) (by simp)
  obtain ⟨l, ⟨a1, a2, a3⟩, h⟩ := exists_min (ord c) K hKc ⟨l0, h0, h1, h2⟩
  exact ⟨l, a1, a2, a3, fun m m1 m2 m3 => h m ⟨m1, m2.trans a2, m3.trans a3⟩⟩

lemma sup_support {l : I → ℝ} (h : ∀ j, 0 ≤ l j) :
    Sup (Finset.univ.filter fun j => l j ≠ 0) l := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact lt_of_le_of_ne (h j) (Ne.symm (Finset.mem_filter.mp hj).2)
  · by_contra h0
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)

/-- directions in a cell of one colour -/
def X (τ : Finset I) (i : Fin k) : Submodule ℝ (I → ℝ) where
  carrier := {d | (∀ j, ¬ (j ∈ τ ∧ κ j = i) → d j = 0) ∧ ∑ j, d j = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨fun j hj => by simp [a1 j hj, b1 j hj], by simp [Finset.sum_add_distrib, a2, b2]⟩
  smul_mem' := by
    rintro r a ⟨a1, a2⟩
    exact ⟨fun j hj => by simp [a1 j hj], by simp [← Finset.mul_sum, a2]⟩

/-- colour components of a direction -/
def dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    ∀ i, X κ τ i := fun i => ⟨fun j => if κ j = i then d j else 0, by
  refine ⟨fun j hj => ?_, ?_⟩
  · change (if κ j = i then d j else 0) = 0
    split_ifs with h
    · exact h1 j fun hj' => hj ⟨hj', h⟩
    · rfl
  · rw [← Finset.sum_filter, ← col_apply, h2]; rfl⟩

/-- total direction -/
def tot (τ : Finset I) : (∀ i, X κ τ i) →ₗ[ℝ] (I → ℝ) :=
  ∑ i, (X κ τ i).subtype.comp (LinearMap.proj i)

lemma tot_apply (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ d j = (d (κ j)).1 j := by
  have : tot κ τ d j = ∑ i, (d i).1 j := by simp [tot]
  rw [this, Finset.sum_eq_single (κ j)]
  · intro i _ hi
    exact (d i).2.1 j fun h => hi h.2.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma tot_dec (τ : Finset I) (d : I → ℝ) (h1 : ∀ j, j ∉ τ → d j = 0) (h2 : col κ d = 0) :
    tot κ τ (dec κ τ d h1 h2) = d := by
  funext j
  rw [tot_apply]
  change (if κ j = κ j then d j else 0) = d j
  rw [if_pos rfl]

lemma tot_supp (τ : Finset I) (d : ∀ i, X κ τ i) (j : I) (hj : j ∉ τ) : tot κ τ d j = 0 := by
  rw [tot_apply]; exact (d (κ j)).2.1 j fun h => hj h.1

lemma tot_col (τ : Finset I) (d : ∀ i, X κ τ i) : col κ (tot κ τ d) = 0 := by
  funext i
  rw [col_apply]
  have h := (d i).2.2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => κ j = i)] at h
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ κ j = i), add_zero] at h
  · rw [Pi.zero_apply, ← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [tot_apply, (Finset.mem_filter.mp hj).2]
  · intro j hj
    exact (d i).2.1 j fun h => (Finset.mem_filter.mp hj).2 h.2

/-- scaling by colours on directions -/
def scl (τ : Finset I) (t : Fin k → ℝ) : (∀ i, X κ τ i) →ₗ[ℝ] (∀ i, X κ τ i) :=
  LinearMap.pi fun i => t i • LinearMap.proj i

lemma det_scl (τ : Finset I) (t : Fin k → ℝ) :
    LinearMap.det (scl κ τ t) = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  set b := Pi.basis fun i => Module.finBasis ℝ (X κ τ i) with hb
  have h1 : ∀ j, scl κ τ t (b j) = t j.1 • b j := by
    rintro ⟨i, a⟩
    funext i'
    change t i' • (b ⟨i, a⟩ i') = t i • (b ⟨i, a⟩ i')
    by_cases h : i' = i
    · rw [h]
    · have : b ⟨i, a⟩ i' = 0 := by rw [hb, Pi.basis_apply]; exact Pi.single_eq_of_ne h _
      rw [this, smul_zero, smul_zero]
  have h2 : LinearMap.toMatrix b b (scl κ τ t) = Matrix.diagonal fun j => t j.1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), smul_zero]
  rw [← LinearMap.det_toMatrix b, h2, Matrix.det_diagonal, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma tot_scl (τ : Finset I) (t : Fin k → ℝ) (d : ∀ i, X κ τ i) (j : I) :
    tot κ τ (scl κ τ t d) j = t (κ j) * tot κ τ d j := by
  rw [tot_apply, tot_apply]; rfl

lemma U_scale {c : I → ℝ} {τ : Finset I} (hτ : Cell κ w c τ) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) :
    (μ (U κ w τ t)).toReal = (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) ∧
    (μ (U κ w τ 1) ≠ 0 → Module.finrank ℝ Z = ∑ i, Module.finrank ℝ (X κ τ i) ∧
      ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0) := by
  have hsc : ∀ {s t : Fin k → ℝ}, (∀ i, 0 < s i) → ∀ {l : I → ℝ}, Sup τ l → col κ l = t →
      Sup τ (fun j => s (κ j) * l j) ∧ col κ (fun j => s (κ j) * l j) = s * t := by
    intro s t hs l hl hc
    refine ⟨⟨fun j hj => mul_pos (hs _) (hl.1 j hj), fun j hj => by
      change s (κ j) * l j = 0
      rw [hl.2 j hj, mul_zero]⟩, ?_⟩
    funext i
    rw [col_apply, Pi.mul_apply, ← hc, col_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  by_cases hne : ∃ l, Sup τ l ∧ col κ l = 1
  swap
  · have e1 : U κ w τ 1 = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hne ⟨l, hl⟩
    have e2 : U κ w τ t = ∅ := by
      rw [U, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro l ⟨h1, h2⟩
      have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
      refine hne ⟨_, h3.1, h3.2.trans ?_⟩
      funext i; exact inv_mul_cancel₀ (ht i).ne'
    rw [e1, e2]; simp
  obtain ⟨l0, hl0, hc0⟩ := hne
  set B' : (∀ i, X κ τ i) →ₗ[ℝ] Z := (B w).comp (tot κ τ) with hB'
  have hker : ∀ D : I → ℝ, (∀ j, j ∉ τ → D j = 0) → col κ D = 0 → B w D = 0 → D = 0 := by
    intro D h1 h2 h3
    obtain ⟨e, he, h4⟩ := small (d := D) hl0.1
    have hs : Sup τ (l0 + e • D) := ⟨h4, fun j hj => by simp [hl0.2 j hj, h1 j hj]⟩
    have := opt_unique κ w hl0.nonneg hs.nonneg (hτ _ hl0) (hτ _ hs)
      (by rw [map_add, map_smul, h2, smul_zero, add_zero])
      (by rw [map_add, map_smul, h3, smul_zero, add_zero])
    have h5 : e • D = 0 := by simpa using this
    exact (smul_eq_zero.mp h5).resolve_left he.ne'
  have hinj : Function.Injective B' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have h1 := hker (tot κ τ d) (tot_supp κ τ d) (tot_col κ τ d) hd
    funext i
    apply Subtype.ext
    funext j
    by_cases hj : κ j = i
    · subst hj; rw [← tot_apply, h1]; rfl
    · exact (d i).2.1 j fun h => hj h.2
  have hdiff : ∀ {s : Fin k → ℝ} {l m : I → ℝ}, Sup τ l → col κ l = s → Sup τ m → col κ m = s →
      ∃ d, tot κ τ d = m - l := by
    intro s l m h1 h2 h3 h4
    exact ⟨_, tot_dec κ τ (m - l) (fun j hj => by simp [h1.2 j hj, h3.2 j hj])
      (by rw [map_sub, h2, h4, sub_self])⟩
  have hsingle : ∀ i, ∀ d ∈ X κ τ i, B w d = 0 → d = 0 := by
    rintro i d ⟨h1, h2⟩ h3
    refine hker d (fun j hj => h1 j fun h => hj h.1) ?_ h3
    funext i'
    rw [col_apply, Pi.zero_apply]
    by_cases hi : i' = i
    · subst hi
      rw [← h2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact (h1 j fun h' => h h'.2).symm
    · refine Finset.sum_eq_zero fun j hj => h1 j fun h => hi ?_
      rw [← (Finset.mem_filter.mp hj).2, h.2]
  by_cases hsurj : Function.Surjective B'
  · set e := LinearEquiv.ofBijective B' ⟨hinj, hsurj⟩ with he
    refine ⟨?_, fun _ => ⟨?_, hsingle⟩⟩
    · set A : Z →ₗ[ℝ] Z := (e : _ →ₗ[ℝ] Z) ∘ₗ (scl κ τ t ∘ₗ (e.symm : Z →ₗ[ℝ] _)) with hA
      have hdet : LinearMap.det A = ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
        rw [hA, LinearMap.det_conj, det_scl]
      set tl : (I → ℝ) → (I → ℝ) := fun l j => t (κ j) * l j with htl
      have hU : U κ w τ t = (fun z => (B w (tl l0) - A (B w l0)) + z) '' (A '' U κ w τ 1) := by
        have key : ∀ l, Sup τ l → col κ l = 1 →
            (B w (tl l0) - A (B w l0)) + A (B w l) = B w (tl l) := by
          intro l h1 h2
          obtain ⟨d, hd⟩ := hdiff hl0 hc0 h1 h2
          have h3 : B w l = B w l0 + e d := by
            change _ = _ + B w (tot κ τ d)
            rw [hd, map_sub]; abel
          have h4 : tl l = tl l0 + tot κ τ (scl κ τ t d) := by
            funext j
            rw [Pi.add_apply, tot_scl, hd]
            simp only [htl, Pi.sub_apply]; ring
          have h5 : A (e d) = B w (tot κ τ (scl κ τ t d)) := by
            change e (scl κ τ t (e.symm (e d))) = _
            rw [e.symm_apply_apply]; rfl
          rw [h3, h4, map_add, map_add, h5]; abel
        ext z
        constructor
        · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
          have h3 := hsc (s := t⁻¹) (fun i => inv_pos.mpr (ht i)) h1 h2
          have h4 : t⁻¹ * t = 1 := by funext i; exact inv_mul_cancel₀ (ht i).ne'
          refine ⟨_, ⟨_, ⟨_, ⟨h3.1, h3.2.trans h4⟩, rfl⟩, rfl⟩, ?_⟩
          refine (key _ h3.1 (h3.2.trans h4)).trans ?_
          congr 1
          funext j
          simp only [htl, Pi.inv_apply]
          rw [← mul_assoc, mul_inv_cancel₀ (ht _).ne', one_mul]
        · rintro ⟨_, ⟨_, ⟨l, ⟨h1, h2⟩, rfl⟩, rfl⟩, rfl⟩
          have h3 := hsc ht h1 h2
          exact ⟨_, ⟨h3.1, h3.2.trans (mul_one _)⟩, (key l h1 h2).symm⟩
      rw [hU, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (Finset.prod_pos fun i _ => pow_pos (ht i) _), mul_comm]
    · rw [← e.finrank_eq, Module.finrank_pi_fintype]
  · have hz : ∀ s : Fin k → ℝ, μ (U κ w τ s) = 0 := by
      intro s
      by_cases hs : ∃ l, Sup τ l ∧ col κ l = s
      · obtain ⟨l, h1, h2⟩ := hs
        have hsub : U κ w τ s ⊆ (fun z => B w l + z) '' (LinearMap.range B' : Set Z) := by
          rintro _ ⟨m, ⟨h3, h4⟩, rfl⟩
          obtain ⟨d, hd⟩ := hdiff h1 h2 h3 h4
          refine ⟨B' d, ⟨d, rfl⟩, ?_⟩
          change B w l + B w (tot κ τ d) = _
          rw [hd, map_sub]; abel
        refine measure_mono_null hsub ?_
        rw [image_add_left, measure_preimage_add]
        exact Measure.addHaar_submodule μ _ fun h => hsurj (LinearMap.range_eq_top.mp h)
      · have : U κ w τ s = ∅ := by
          rw [U, image_eq_empty, eq_empty_iff_forall_notMem]; exact fun l hl => hs ⟨l, hl⟩
        rw [this, measure_empty]
    rw [hz, hz]
    exact ⟨by simp, fun h => absurd rfl h⟩

lemma U_convex (τ : Finset I) (t : Fin k → ℝ) : Convex ℝ (U κ w τ t) := by
  refine Convex.linear_image ?_ (B w)
  rintro x ⟨⟨x1, x2⟩, x3⟩ y ⟨⟨y1, y2⟩, y3⟩ a b ha hb hab
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · have := x1 j hj
    have := y1 j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa
    · have := mul_pos ha (x1 j hj)
      have := mul_nonneg hb (y1 j hj).le
      linarith
  · simp [x2 j hj, y2 j hj]
  · rw [map_add, map_smul, map_smul, x3, y3, ← add_smul, hab, one_smul]

open Classical in
/-- the volume is a sum of monomials with nonnegative coefficients -/
lemma vol_cells (c : I → ℝ) (t : Fin k → ℝ) (ht : ∀ i, 0 < t i) :
    (μ (ZZ κ w t)).toReal = ∑ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ),
      (μ (U κ w τ 1)).toReal * ∏ i, t i ^ Module.finrank ℝ (X κ τ i) := by
  have hU : ZZ κ w t = ⋃ τ ∈ Finset.univ.filter (fun τ => Cell κ w c τ), U κ w τ t := by
    ext z
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hz
      obtain ⟨l, h1, h2, h3, h4⟩ := exists_opt κ w c t hz
      exact ⟨_, fun m hm => opt_transfer κ w (sup_support h1) hm h4, l, ⟨sup_support h1, h2⟩, h3⟩
    · rintro ⟨τ, _, l, ⟨h1, h2⟩, h3⟩
      exact ⟨l, ⟨h1.nonneg, h2⟩, h3⟩
  have hd : Set.Pairwise (↑(Finset.univ.filter (fun τ => Cell κ w c τ)) : Set (Finset I))
      (Function.onFun (AEDisjoint μ) fun τ => U κ w τ t) := by
    intro τ hτ σ hσ hne
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨m, ⟨h4, h5⟩, h6⟩
    have hτ := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
    have hσ := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    have := opt_unique κ w h1.nonneg h4.nonneg (hτ _ h1) (hσ _ h4) (h5.trans h2.symm)
      (h6.trans h3.symm)
    subst this
    apply hne
    ext j
    constructor
    · intro hj; by_contra hj'; exact (h1.1 j hj).ne' (h4.2 j hj')
    · intro hj; by_contra hj'; exact (h4.1 j hj).ne' (h1.2 j hj')
  have hfin : ∀ τ, μ (U κ w τ t) ≠ ⊤ := by
    intro τ
    have hb : Bornology.IsBounded {l : I → ℝ | Sup τ l ∧ col κ l = t} := by
      refine (isCompact_Icc (a := (0 : I → ℝ)) (b := fun j => t (κ j))).isBounded.subset ?_
      rintro l ⟨a1, a2⟩
      refine ⟨a1.nonneg, fun j => ?_⟩
      rw [← a2]
      change l j ≤ col κ l (κ j)
      rw [col_apply]
      exact Finset.single_le_sum (f := l) (fun i _ => a1.nonneg i) (by simp)
    have hK := hb.isCompact_closure.image (B w).continuous_of_finiteDimensional
    exact ((measure_mono (image_mono subset_closure)).trans_lt hK.measure_lt_top).ne
  rw [hU, measure_biUnion_finset₀ hd fun τ _ => (U_convex κ w τ t).nullMeasurableSet μ,
    ENNReal.toReal_sum fun τ _ => hfin τ]
  exact Finset.sum_congr rfl fun τ hτ => (U_scale κ μ w (Finset.mem_filter.mp hτ).2 ht).1

end Cells

section Bodies

variable {m n : ℕ}

section Poly
open Polynomial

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

end Poly

/-- the translation set -/
def TS (A : Set (Space n)) (l : List (Set (Space n))) : Set (Fin l.length → Space n) :=
  {z | ∃ x ∈ A, ∀ i, x - z i ∈ l.get i}

lemma rtv_cons (A : Set (Space n)) (l : List (Set (Space n))) :
    relativeTranslationVolume (A :: l) = (volume (TS A l)).toReal := rfl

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

section Hull
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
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

end Hull


lemma pw_mono (n d e : ℕ) (he : e ≤ n) :
    ∑ s : Fin (n+1), projectionWeight n d (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e =
      if d = e then 1 else 0 := by
  have h := pw_coeff n d (Polynomial.X ^ e) (by rw [Polynomial.natDegree_X_pow]; exact he)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  exact h

lemma S_ofFn : ∀ (m : ℕ) (f : Fin m → Factor n) (φ : List (Set (Space n)) → ℝ),
    S (List.ofFn f) φ = ∑ t : Fin m → Fin (n+1),
      (∏ i, projectionWeight n (f i).1 ((t i).val+1)) *
        φ (List.ofFn fun i => (((t i).val+1 : ℕ) : ℝ) • (f i).2) := by
  intro m
  induction m with
  | zero => intro f φ; simp [S]
  | succ m ih =>
    intro f φ
    rw [List.ofFn_succ, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    · rw [Fin.prod_univ_succ]; rfl
    · refine congrArg φ ?_
      rw [List.ofFn_succ]; rfl

/-- differences with the first point -/
def Phi (m n : ℕ) : (Fin (m+1) → Space n) →ₗ[ℝ] (Fin m → Space n) :=
  LinearMap.pi fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) 0 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => Space n) i.succ

lemma Phi_apply (y : Fin (m+1) → Space n) (i : Fin m) : Phi m n y i = y 0 - y i.succ := rfl

lemma rtv_ofFn (C : Fin (m+1) → Set (Space n)) :
    relativeTranslationVolume (List.ofFn C) = (volume (Phi m n '' univ.pi C)).toReal := by
  rw [List.ofFn_succ, rtv_cons]
  set g : Fin m → Set (Space n) := fun i => C i.succ with hg
  set e : Fin (List.ofFn g).length ≃ Fin m := finCongr List.length_ofFn with he
  have hget : ∀ i, (List.ofFn g).get i = g (e i) := fun i => List.get_ofFn g i
  have h : (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl (Space n))) ⁻¹'
      (Phi m n '' univ.pi C) = TS (C 0) (List.ofFn g) := by
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨y 0, hy 0 (mem_univ _), fun i => ?_⟩
      have h1 : y 0 - y (e i).succ = z (e.symm (e i)) := congrFun h (e i)
      rw [e.symm_apply_apply] at h1
      rw [hget, ← h1, sub_sub_cancel]
      exact hy _ (mem_univ _)
    · rintro ⟨x, hx, h⟩
      refine ⟨Fin.cons x fun i => x - z (e.symm i), ?_, ?_⟩
      · intro i _
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hx
        · have := h (e.symm j)
          rw [hget, e.apply_symm_apply] at this
          exact this
      · funext i
        change x - (x - z (e.symm i)) = z (e.symm i)
        exact sub_sub_cancel _ _
  rw [← h]
  exact congrArg ENNReal.toReal ((volume_preserving_arrowCongr' e (MeasurableEquiv.refl (Space n))
    (MeasurePreserving.id _)).measure_preimage_equiv _)

lemma Phi_single (y : Fin (m+1) → Space n) :
    Phi m n y = ∑ i, Phi m n (Pi.single i (y i)) := by
  rw [← map_sum, Finset.univ_sum_single]

/-- the functional of a conormal -/
def dl (u : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun := dot u
  map_add' x y := by simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma ker_finrank {u : Space n} (hu : u ≠ 0) : Module.finrank ℝ (LinearMap.ker (dl u)) = n - 1 := by
  have hs : Function.Surjective (dl u) := by
    apply LinearMap.surjective
    intro h
    apply hu
    have h1 : dot u u = 0 := congrArg (fun f => f u) h
    simp only [dot] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h1
    funext i
    exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))
  have h := LinearMap.finrank_range_add_finrank_ker (dl u)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- the exposed face -/
def Fa (K : Set (Space n)) (u : Space n) (a : ℝ) : Set (Space n) := {x ∈ K | dot u x = a}

lemma face_span {K : Set (Space n)} {u : Space n} {a : ℝ} (hu : u ≠ 0)
    (h : Module.finrank ℝ (affineSpan ℝ (Fa K u a)).direction = n - 1) :
    vectorSpan ℝ (Fa K u a) = LinearMap.ker (dl u) := by
  rw [direction_affineSpan] at h
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 : dl u x = a := hx.2
    have h2 : dl u y = a := hy.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, h1, h2, sub_self]
  · rw [h, ker_finrank hu]

/-- the facet cell has positive volume -/
lemma facet_vol {C : Fin (m+1) → Set (Space (m+1))} (hC : ∀ i, IsCompact (C i))
    (hCc : ∀ i, Convex ℝ (C i)) {u : Fin (m+1) → Space (m+1)} {a : Fin (m+1) → ℝ}
    (hu : LinearIndependent ℝ u) (hne : ∀ i, (Fa (C i) (u i) (a i)).Nonempty)
    (hr : ∀ i, Module.finrank ℝ (affineSpan ℝ (Fa (C i) (u i) (a i))).direction = m + 1 - 1) :
    volume (Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i)) ≠ 0 := by
  classical
  set W := Phi m (m+1) '' univ.pi fun i => Fa (C i) (u i) (a i) with hW
  choose y0 hy0 using hne
  have hWc : Convex ℝ W := by
    refine Convex.linear_image (convex_pi fun i _ => ?_) _
    intro x hx y hy p q hp hq hpq
    refine ⟨hCc i hx.1 hy.1 hp hq hpq, ?_⟩
    have h1 : dl (u i) x = a i := hx.2
    have h2 : dl (u i) y = a i := hy.2
    change dl (u i) (p • x + q • y) = a i
    rw [map_add, map_smul, map_smul, h1, h2, ← add_smul, hpq, one_smul]
  have hWn : W.Nonempty := ⟨_, y0, fun i _ => hy0 i, rfl⟩
  have hsing : ∀ i, ∀ v ∈ LinearMap.ker (dl (u i)),
      Phi m (m+1) (Pi.single i v) ∈ vectorSpan ℝ W := by
    intro i v hv
    rw [← face_span (hu.ne_zero i) (hr i), vectorSpan_def] at hv
    have hle : Submodule.span ℝ (Fa (C i) (u i) (a i) -ᵥ Fa (C i) (u i) (a i)) ≤
        (vectorSpan ℝ W).comap ((Phi m (m+1)).comp
          (LinearMap.single ℝ (fun _ : Fin (m+1) => Space (m+1)) i)) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hup : ∀ x ∈ Fa (C i) (u i) (a i), Phi m (m+1) (Function.update y0 i x) ∈ W := by
        intro x hx
        refine ⟨_, fun j _ => ?_, rfl⟩
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hx
        · rw [Function.update_of_ne hj]; exact hy0 j
      have h1 := vsub_mem_vectorSpan ℝ (hup x hx) (hup y hy)
      rw [vsub_eq_sub, ← map_sub] at h1
      have h2 : Function.update y0 i x - Function.update y0 i y = Pi.single i (x - y) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      rw [h2] at h1
      exact h1
    exact hle hv
  have htop : vectorSpan ℝ W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    set A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of u with hA
    have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.mp hu
    set r : Fin (m+1) → ℝ := Fin.cons 0 fun i => dot (u i.succ) (z i) with hrr
    set x : Space (m+1) := A⁻¹.mulVec r with hx
    have hAx : A.mulVec x = r := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAu),
        Matrix.one_mulVec]
    have hd : ∀ i, dot (u i) x = r i := fun i => congrFun hAx i
    set y : Fin (m+1) → Space (m+1) := Fin.cons x fun i => x - z i with hy
    have hz : z = Phi m (m+1) y := by
      funext i
      change z i = x - (x - z i)
      rw [sub_sub_cancel]
    rw [hz, Phi_single]
    refine Submodule.sum_mem _ fun i _ => hsing i _ ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hd 0
    · change dl (u j.succ) (x - z j) = 0
      rw [map_sub]
      have h1 : dl (u j.succ) x = dl (u j.succ) (z j) := hd j.succ
      rw [h1, sub_self]
  have hint : (interior W).Nonempty := by
    rw [hWc.interior_nonempty_iff_affineSpan_eq_top]
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ((affineSpan_nonempty ℝ).mpr hWn),
      direction_affineSpan, htop]
  exact ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)).ne'

lemma hull_mem {T : Finset (Space n)} (hT : T.Nonempty) {c : ℝ} (hc : 0 < c) (x : Space n) :
    x ∈ c • convexHull ℝ (T : Set (Space n)) ↔
      ∃ g : T → ℝ, (∀ s, 0 ≤ g s) ∧ ∑ s, g s = c ∧ ∑ s, g s • (s : Space n) = x := by
  classical
  rw [mem_smul_hull hT hc.le]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨fun s => w s, fun s => h1 s s.2, ?_, ?_⟩
    · rw [← h2]; exact Finset.sum_coe_sort T w
    · rw [← h3]; exact Finset.sum_coe_sort T fun s => w s • s
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨fun y => if h : y ∈ T then g ⟨y, h⟩ else 0, fun y hy => ?_, ?_, ?_⟩
    · change 0 ≤ dite _ _ _
      rw [dif_pos hy]; exact h1 _
    · rw [← h2, ← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun s _ => by simp
    · rw [← h3, ← Finset.sum_coe_sort T fun y => (if h : y ∈ T then g ⟨y, h⟩ else 0) • y]
      exact Finset.sum_congr rfl fun s _ => by simp

variable (T : Fin (m+1) → Finset (Space n))

/-- all vertices of all bodies -/
abbrev Ix := Σ i : Fin (m+1), T i

/-- colour of a vertex -/
def ka (j : Ix T) : Fin (m+1) := j.1

/-- vector of a vertex -/
noncomputable def ww (j : Ix T) : Fin m → Space n := Phi m n (Pi.single j.1 (j.2 : Space n))

open Classical in
lemma col_ka (l : Ix T → ℝ) (i : Fin (m+1)) : col (ka T) l i = ∑ s : T i, l ⟨i, s⟩ := by
  rw [col_apply, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun s _ => if_pos rfl
  · intro i' _ h
    exact Finset.sum_eq_zero fun s _ => if_neg h
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma B_ww (l : Ix T → ℝ) :
    B (ww T) l = Phi m n (fun i => ∑ s : T i, l ⟨i, s⟩ • (s : Space n)) := by
  rw [B_apply, Phi_single, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (∑ s : T i, l ⟨i, s⟩ • (s : Space n)) =
      ∑ s : T i, l ⟨i, s⟩ • (Pi.single i (s : Space n) : Fin (m+1) → Space n) := by
    rw [← LinearMap.single_apply (R := ℝ) (φ := fun _ : Fin (m+1) => Space n), map_sum]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).symm

open Classical in
lemma ZZ_eq (hT : ∀ i, (T i).Nonempty) {t : Fin (m+1) → ℝ} (ht : ∀ i, 0 < t i) :
    ZZ (ka T) (ww T) t =
      Phi m n '' univ.pi fun i => t i • convexHull ℝ (T i : Set (Space n)) := by
  ext z
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, fun i _ => ?_, (B_ww T l).symm⟩
    exact (hull_mem (hT i) (ht i) _).mpr ⟨fun s => l ⟨i, s⟩, fun s => h1 _, by
      rw [← col_ka, h2], rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have h := fun i => (hull_mem (hT i) (ht i) _).mp (hy i (mem_univ i))
    choose g h1 h2 h3 using h
    refine ⟨fun j => g j.1 j.2, ⟨fun j => h1 _ _, ?_⟩, ?_⟩
    · funext i; rw [col_ka]; exact h2 i
    · rw [B_ww]
      congr 1
      funext i; exact h3 i

end Bodies



section Gen
variable {m n : ℕ} (T : Fin (m+1) → Finset (Space n))

def prism {n : ℕ} (F : Set (Space n)) (a : Space n) : Set (Space n) :=
  {y | ∃ x ∈ F, ∃ t ∈ Icc (0 : ℝ) 1, y = x + t • a}

/-- the face of `K` exposed by `b` -/
def Ex {n : ℕ} (K : Set (Space n)) (b : Space n) : Set (Space n) :=
  {x | x ∈ K ∧ ∀ z ∈ K, dl b z ≤ dl b x}

noncomputable def YY (l : Ix T → ℝ) (i : Fin (m+1)) : Space n :=
  ∑ s : T i, l ⟨i, s⟩ • (s : Space n)

lemma dl_YY (b : Space n) (l : Ix T → ℝ) (i : Fin (m+1)) :
    dl b (YY T l i) = ∑ s : T i, l ⟨i, s⟩ * dl b (s : Space n) := by
  unfold YY
  rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]

lemma mem_hullT (i : Fin (m+1)) (s : T i) :
    (s : Space n) ∈ convexHull ℝ (T i : Set (Space n)) :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr s.2)

lemma U_sub_ZZ (τ : Finset (Ix T)) : U (ka T) (ww T) τ 1 ⊆ ZZ (ka T) (ww T) 1 := by
  rintro z ⟨l, ⟨p1, p2⟩, p3⟩
  exact ⟨l, ⟨p1.nonneg, p2⟩, p3⟩

open Classical in
lemma U_fin (hT : ∀ i, (T i).Nonempty) (τ : Finset (Ix T)) :
    volume (U (ka T) (ww T) τ 1) ≠ ⊤ := by
  have hK : IsCompact (Phi m n '' univ.pi fun i =>
      (1 : Fin (m+1) → ℝ) i • convexHull ℝ (T i : Set (Space n))) :=
    (isCompact_univ_pi fun i => ((T i).finite_toSet.isCompact_convexHull ℝ).smul _).image
      (Phi m n).continuous_of_finiteDimensional
  rw [← ZZ_eq T hT (t := 1) fun _ => one_pos] at hK
  exact ((measure_mono (U_sub_ZZ T τ)).trans_lt hK.measure_lt_top).ne

/-- the direction space of a colour of a cell, in the ambient space -/
noncomputable def Dr (τ : Finset (Ix T)) (i : Fin (m+1)) : X (ka T) τ i →ₗ[ℝ] Space n :=
  (Fintype.linearCombination ℝ fun j : Ix T => (j.2 : Space n)).comp (X (ka T) τ i).subtype

open Classical in
lemma YY_X (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) (k : Fin (m+1)) :
    YY T d.1 k = if k = i then Dr T τ i d else 0 := by
  have hz : ∀ i'', i'' ≠ i → ∑ s : T i'', d.1 ⟨i'', s⟩ • (s : Space n) = 0 := fun i'' h =>
    Finset.sum_eq_zero fun s _ => by rw [d.2.1 ⟨i'', s⟩ fun h' => h h'.2, zero_smul]
  split_ifs with h
  · subst h
    show _ = Fintype.linearCombination ℝ (fun j : Ix T => (j.2 : Space n)) d.1
    rw [Fintype.linearCombination_apply, Fintype.sum_sigma,
      Finset.sum_eq_single k (fun i'' _ h => hz i'' h) (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  · exact hz k h

/-- the scalar product is the sum of the volumes of the cells of type `(m, ..., m)` -/
lemma sp_cells (hT : ∀ i, (T i).Nonempty) (q : Fin (m+1) → ℕ) (c : Ix T → ℝ) : by
    classical exact scalarProduct (List.ofFn fun i =>
      ((q i, convexHull ℝ (T i : Set (Space n))) : Factor n)) =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ),
        (volume (U (ka T) (ww T) τ 1)).toReal *
          (if ∀ i, Module.finrank ℝ (X (ka T) τ i) = q i then 1 else 0) := by
  classical
  set G := Finset.univ.filter (fun τ => Cell (ka T) (ww T) c τ) with hG
  set v : Finset (Ix T) → ℝ := fun τ =>
    (volume (U (ka T) (ww T) τ 1)).toReal with hv
  set e : Finset (Ix T) → Fin (m+1) → ℕ := fun τ i => Module.finrank ℝ (X (ka T) τ i) with he
  have hbd : ∀ τ ∈ G, volume (U (ka T) (ww T) τ 1) ≠ 0 → ∀ i, e τ i ≤ n := by
    intro τ hτ hne i
    obtain ⟨-, g2⟩ := (U_scale (ka T) volume (ww T) (Finset.mem_filter.mp hτ).2
      (t := 1) fun _ => one_pos).2 hne
    have hPi : Function.Injective (Dr T τ i) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      refine g2 i d.1 d.2 ?_
      rw [B_ww]
      have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space n)) = 0 := by
        funext k
        have := YY_X T τ i d k
        rw [hd, ite_self] at this
        exact this
      rw [this, map_zero]
    exact (LinearMap.finrank_le_finrank_of_injective hPi).trans (Module.finrank_fin_fun ℝ).le
  rw [sp_eq, S_ofFn]
  have h4 : ∀ t : Fin (m+1) → Fin (n+1), relativeTranslationVolume (List.ofFn fun i =>
      (((t i).val+1 : ℕ) : ℝ) • convexHull ℝ (T i : Set (Space n))) =
      ∑ τ ∈ G, v τ * ∏ i, ((((t i).val+1 : ℕ) : ℝ)) ^ e τ i := fun t => by
    have ht : ∀ i, (0:ℝ) < (((t i).val+1 : ℕ) : ℝ) := fun i => by positivity
    rw [rtv_ofFn, ← ZZ_eq T hT ht]
    exact vol_cells (ka T) volume (ww T) c _ ht
  simp only [h4]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  by_cases hv0 : volume (U (ka T) (ww T) τ 1) = 0
  · have : v τ = 0 := by simp only [hv]; rw [hv0]; rfl
    rw [show (volume (U (ka T) (ww T) τ 1)).toReal = 0 from this]
    simp [this]
  have h5 : ∏ i, ∑ s : Fin (n+1),
      projectionWeight n (q i) (s.val+1) * (((s.val+1 : ℕ) : ℝ)) ^ e τ i =
      if ∀ i, Module.finrank ℝ (X (ka T) τ i) = q i then (1:ℝ) else 0 := by
    rw [Finset.prod_congr rfl fun i _ => pw_mono n (q i) (e τ i) (hbd τ hτ hv0 i)]
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => if_pos (h i).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)
  rw [← h5, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]; ring

lemma dl_add (a b x : Space n) : dl (a + b) x = dl a x + dl b x := by
  show dot _ _ = dot _ _ + dot _ _
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dl_smul (c : ℝ) (a x : Space n) : dl (c • a) x = c * dl a x := by
  show dot _ _ = _ * dot _ _
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dl_sum {ι : Type*} (S : Finset ι) (a : ι → Space n) (x : Space n) :
    dl (∑ i ∈ S, a i) x = ∑ i ∈ S, dl (a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => show dot _ _ = _; simp [dot]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dl_add, ih]

lemma dl_self_zero {a : Space n} (h : dl a a = 0) : a = 0 := by
  have h1 : ∑ i, a i * a i = 0 := h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).mp h1
  funext i
  exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ _))

/-- a nonnegative perturbation does not improve a cell -/
lemma perturb (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (d : Ix T → ℝ)
    (h1 : ∀ j, j ∉ τ → 0 ≤ d j) (h2 : ∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) (δ : Space n)
    (h3 : ∀ k, YY T d k = δ) : ¬ Neg (ord c) d := by
  classical
  intro hneg
  set l : Ix T → ℝ := fun j => if j ∈ τ then 1 else 0 with hl
  have hsup : Sup τ l := ⟨fun j hj => by simp [hl, hj], fun j hj => by simp [hl, hj]⟩
  obtain ⟨ε, hε, hs⟩ := small (τ := τ) (l := l) (d := d) hsup.1
  refine hcell l hsup (l + ε • d) (fun j => ?_) ?_ ?_ ?_
  · by_cases hj : j ∈ τ
    · exact (hs j hj).le
    · show 0 ≤ l j + ε * d j
      rw [hsup.2 j hj, zero_add]; exact mul_nonneg hε.le (h1 j hj)
  · rw [map_add, map_smul]
    have : col (ka T) d = 0 := by funext k; rw [col_ka]; exact h2 k
    rw [this, smul_zero, add_zero]
  · rw [map_add, map_smul]
    have : B (ww T) d = 0 := by
      rw [B_ww]
      funext i
      rw [Phi_apply]
      show YY T d 0 - YY T d i.succ = 0
      rw [h3, h3, sub_self]
    rw [this, smul_zero, add_zero]
  · rw [add_sub_cancel_left]; exact hneg.smul hε

lemma YY_add (l l' : Ix T → ℝ) (k : Fin (m+1)) : YY T (l + l') k = YY T l k + YY T l' k := by
  unfold YY
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => add_smul _ _ _

noncomputable def facetMass {n : ℕ} (P : Set (Space n)) (u : Space n) : ℝ :=
  (volume {y : Space n | ∃ x ∈ P, (∀ z ∈ P, dot u z ≤ dot u x) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • u}).toReal

def unitConormals {n : ℕ} (E : Lines n) (u : E → Space n) : Prop :=
  ∀ L : E, u L ∈ L.1 ∧ dot (u L) (u L) = 1

lemma facetMass_eq {n : ℕ} (P : Set (Space n)) (u : Space n) :
    facetMass P u = (volume (prism (Ex P u) u)).toReal := by
  unfold facetMass
  congr 2
  ext y
  constructor
  · rintro ⟨x, h1, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, h3⟩
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨x, h1, h2, h3⟩

lemma Ex_compact {n : ℕ} {K : Set (Space n)} (hK : IsCompact K) (b : Space n) :
    IsCompact (Ex K b) := by
  have : Ex K b = K ∩ ⋂ z ∈ K, {x | dl b z ≤ dl b x} := by
    ext x; simp [Ex]
  rw [this]
  exact hK.inter_right (isClosed_biInter fun z _ =>
    isClosed_le continuous_const (dl b).continuous_of_finiteDimensional)

lemma Ex_level {n : ℕ} (K : Set (Space n)) (b : Space n) : ∃ a, ∀ x ∈ Ex K b, dl b x = a := by
  by_cases h : (Ex K b).Nonempty
  · obtain ⟨e, he⟩ := h
    exact ⟨dl b e, fun x hx => le_antisymm (he.2 x hx.1) (hx.2 e he.1)⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

lemma par_of_ker {a a' : Space n} (ha : dl a a = 1)
    (h : LinearMap.ker (dl a) = LinearMap.ker (dl a')) : ∃ c : ℝ, c • a = a' := by
  refine ⟨dl a a', ?_⟩
  have h1 : a' - dl a a' • a ∈ LinearMap.ker (dl a) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self]
  have h2 := h1
  rw [h, LinearMap.mem_ker] at h2
  rw [LinearMap.mem_ker] at h1
  have h3 : dl (a' - dl a a' • a) (a' - dl a a' • a) = 0 := by
    have e : ∀ x, dl (a' - dl a a' • a) x = dl a' x - dl a a' * dl a x := fun x => by
      rw [sub_eq_add_neg, ← neg_smul, dl_add, dl_smul]; ring
    rw [e, h1, h2, mul_zero, sub_zero]
  exact (sub_eq_zero.1 (dl_self_zero h3)).symm

lemma Dr_YY (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) : Dr T τ i d = YY T d.1 i := by
  classical
  rw [YY_X, if_pos rfl]

lemma X_sum (τ : Finset (Ix T)) (i : Fin (m+1)) (d : X (ka T) τ i) :
    ∑ s : T i, d.1 ⟨i, s⟩ = 0 := by
  have h := d.2.2
  rw [Fintype.sum_sigma, Finset.sum_eq_single i] at h
  · exact h
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun s _ => d.2.1 _ fun h => hk' h.2
  · intro h; exact absurd (Finset.mem_univ _) h

lemma range_le (τ : Finset (Ix T)) (i : Fin (m+1)) (b : Space n) (a : ℝ)
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → dl b (s : Space n) = a) :
    LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl b) := by
  rintro _ ⟨d, rfl⟩
  rw [LinearMap.mem_ker, Dr_YY, dl_YY]
  calc _ = ∑ s : T i, d.1 ⟨i, s⟩ * a := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
        · rw [h s hs]
        · rw [d.2.1 _ fun h => hs h.1, zero_mul, zero_mul]
    _ = 0 := by rw [← Finset.sum_mul, X_sum, zero_mul]

lemma range_le_span (τ : Finset (Ix T)) (i : Fin (m+1)) (F : Set (Space n))
    (h : ∀ s : T i, (⟨i, s⟩ : Ix T) ∈ τ → (s : Space n) ∈ F) (e : Space n) (he : e ∈ F) :
    LinearMap.range (Dr T τ i) ≤ vectorSpan ℝ F := by
  rintro _ ⟨d, rfl⟩
  have : Dr T τ i d = ∑ s : T i, d.1 ⟨i, s⟩ • ((s : Space n) - e) := by
    rw [Dr_YY]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, X_sum, zero_smul, sub_zero]; rfl
  rw [this]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
  · exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (h s hs) he)
  · rw [d.2.1 _ fun h => hs h.1, zero_smul]; exact Submodule.zero_mem _

lemma sign_facts {r : ℝ} (h : r ≠ 0) :
    |Real.sign r| = 1 ∧ Real.sign r * Real.sign r = 1 ∧ |r| * Real.sign r = r := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; norm_num
  · rw [Real.sign_of_pos h, abs_of_pos h]; norm_num

end Gen

section Gen2
variable {m n : ℕ} (T : Fin (m+1) → Finset (Space n))

/-- cost of a vertex: `-ξ` on the first body -/
noncomputable def cst (ξ : Space n) (j : Ix T) : ℝ := if j.1 = 0 then -dl ξ j.2 else 0

lemma cost_YY (ξ : Space n) (l : Ix T → ℝ) :
    Fintype.linearCombination ℝ (cst T ξ) l = -dl ξ (YY T l 0) := by
  rw [Fintype.linearCombination_apply, Fintype.sum_sigma, Finset.sum_eq_single 0]
  · rw [dl_YY, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [cst]
  · intro i _ hi
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [cst, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- all vertices of the cell lie in the faces exposed by `b` -/
def In (b : Fin (m+1) → Space n) (τ : Finset (Ix T)) : Prop :=
  ∀ j ∈ τ, (j.2 : Space n) ∈ Ex (convexHull ℝ (T j.1 : Set (Space n))) (b j.1)

open Classical in
lemma face_cells (hT : ∀ i, (T i).Nonempty) (ξ : Space n) (b : Fin (m+1) → Space n)
    (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i) (hξ : ∀ x, dl ξ x = ∑ i, r i * dl (b i) x) :
    Phi m n '' univ.pi (fun i => Ex (convexHull ℝ (T i : Set (Space n))) (b i)) =
      ⋃ τ ∈ (Finset.univ.filter fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧ In T b τ),
        U (ka T) (ww T) τ 1 := by
  ext z
  simp only [mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : ∀ i, y i ∈ (1:ℝ) • convexHull ℝ (T i : Set (Space n)) := fun i => by
      rw [one_smul]; exact (hy i (mem_univ i)).1
    have h := fun i => (hull_mem (hT i) one_pos _).mp (hy' i)
    choose g g1 g2 g3 using h
    set l : Ix T → ℝ := fun j => g j.1 j.2 with hl
    have l1 : ∀ j, 0 ≤ l j := fun j => g1 _ _
    have l2 : col (ka T) l = 1 := by funext i; rw [col_ka]; exact g2 i
    have lY : ∀ i, YY T l i = y i := fun i => g3 i
    have l3 : B (ww T) l = Phi m n y := by
      rw [B_ww]; congr 1; funext i; exact g3 i
    obtain ⟨l', p1, p2, p3, p4⟩ := exists_opt (ka T) (ww T) (cst T ξ) 1 (z := Phi m n y)
      ⟨l, ⟨l1, l2⟩, l3⟩
    have q2 : ∀ i, ∑ s : T i, l' ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, p2]; rfl
    have p5 : dl ξ (y 0) ≤ dl ξ (YY T l' 0) := by
      by_contra h
      push Not at h
      refine p4 l l1 (l2.trans p2.symm) (l3.trans p3.symm) (Or.inl ?_)
      rw [map_sub, cost_YY, cost_YY, lY]; linarith
    have hYK : ∀ i, YY T l' i ∈ convexHull ℝ (T i : Set (Space n)) := fun i => by
      have := (hull_mem (hT i) one_pos (YY T l' i)).mpr ⟨fun s => l' ⟨i, s⟩, fun s => p1 _, q2 i, rfl⟩
      rwa [one_smul] at this
    -- the two representations differ by a common translation
    have hδ : ∀ i, YY T l' i - y i = YY T l' 0 - y 0 := by
      intro i
      refine Fin.cases rfl (fun i => ?_) i
      have h1 : Phi m n (YY T l') = Phi m n y := by rw [← p3, B_ww]; rfl
      have h2 := congrFun h1 i
      rw [Phi_apply, Phi_apply] at h2
      have h3 : YY T l' i.succ = YY T l' 0 - (y 0 - y i.succ) := by rw [← h2]; abel
      rw [h3]; abel
    set δ := YY T l' 0 - y 0 with hδd
    have hle : ∀ i, dl (b i) δ ≤ 0 := fun i => by
      rw [← hδ i, map_sub]
      linarith [(hy i (mem_univ i)).2 _ (hYK i)]
    have hge : 0 ≤ ∑ i, r i * dl (b i) δ := by
      rw [← hξ, hδd, map_sub]; linarith
    have hz : ∀ i, dl (b i) δ = 0 := by
      have h1 : ∀ i ∈ Finset.univ, r i * dl (b i) δ ≤ 0 := fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hr i).le (hle i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonpos h1).1 (le_antisymm (Finset.sum_nonpos h1) hge)
      exact fun i => (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_left (hr i).ne'
    refine ⟨Finset.univ.filter fun j => l' j ≠ 0, ⟨fun k hk =>
      opt_transfer (ka T) (ww T) (sup_support p1) hk p4, ?_⟩, l', ⟨sup_support p1, p2⟩, p3⟩
    rintro ⟨i, s⟩ hj
    have hj : l' ⟨i, s⟩ ≠ 0 := (Finset.mem_filter.1 hj).2
    have hM : dl (b i) (YY T l' i) = dl (b i) (y i) := by
      have := hz i
      rw [← hδ i, map_sub] at this; linarith
    have hsum : ∑ s : T i, l' ⟨i, s⟩ * (dl (b i) (y i) - dl (b i) (s : Space n)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, q2, ← dl_YY, hM]; ring
    have hnn : ∀ s ∈ (Finset.univ : Finset (T i)),
        0 ≤ l' ⟨i, s⟩ * (dl (b i) (y i) - dl (b i) (s : Space n)) := fun s _ =>
      mul_nonneg (p1 _) (by linarith [(hy i (mem_univ i)).2 _ (mem_hullT T i s)])
    have h4 := ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum) s (Finset.mem_univ s)
    have h5 : dl (b i) (y i) - dl (b i) (s : Space n) = 0 := (mul_eq_zero.1 h4).resolve_left hj
    refine ⟨mem_hullT T i s, fun z hz => ?_⟩
    have := (hy i (mem_univ i)).2 z hz
    show dl (b i) z ≤ dl (b i) (s : Space n)
    linarith
  · rintro ⟨τ, ⟨-, hin⟩, l, ⟨hl, hcol⟩, rfl⟩
    have q2 : ∀ i, ∑ s : T i, l ⟨i, s⟩ = 1 := fun i => by rw [← col_ka, hcol]; rfl
    refine ⟨YY T l, fun i _ => ⟨?_, fun z hz => ?_⟩, (B_ww T l).symm⟩
    · have := (hull_mem (hT i) one_pos (YY T l i)).mpr ⟨fun s => l ⟨i, s⟩, fun s => hl.nonneg _, q2 i, rfl⟩
      rwa [one_smul] at this
    · rw [dl_YY]
      calc dl (b i) z = ∑ s : T i, l ⟨i, s⟩ * dl (b i) z := by rw [← Finset.sum_mul, q2, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hs : (⟨i, s⟩ : Ix T) ∈ τ
          · exact mul_le_mul_of_nonneg_left ((hin _ hs).2 z hz) (hl.nonneg _)
          · rw [hl.2 _ hs, zero_mul, zero_mul]

open Classical in
lemma face_vol_cells (hT : ∀ i, (T i).Nonempty) (ξ : Space n) (b : Fin (m+1) → Space n)
    (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i) (hξ : ∀ x, dl ξ x = ∑ i, r i * dl (b i) x) :
    (volume (Phi m n '' univ.pi
      (fun i => Ex (convexHull ℝ (T i : Set (Space n))) (b i)))).toReal =
      ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧ In T b τ),
        (volume (U (ka T) (ww T) τ 1)).toReal := by
  rw [face_cells T hT ξ b r hr hξ, measure_biUnion_finset₀, ENNReal.toReal_sum]
  · exact fun τ _ => U_fin T hT τ
  · intro τ hτ τ' hτ' hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro z ⟨l, ⟨h1, h2⟩, h3⟩ ⟨l', ⟨h1', h2'⟩, h3'⟩
    apply hne
    have hc := (Finset.mem_filter.1 hτ).2.1 l h1
    have hc' := (Finset.mem_filter.1 hτ').2.1 l' h1'
    have := opt_unique (ka T) (ww T) h1.nonneg h1'.nonneg hc hc' (h2'.trans h2.symm) (h3'.trans h3.symm)
    subst this
    ext j
    constructor
    · intro hj; by_contra h; exact (h1.1 j hj).ne' (h1'.2 j h)
    · intro hj; by_contra h; exact (h1'.1 j hj).ne' (h1.2 j h)
  · exact fun τ _ => (U_convex (ka T) (ww T) τ 1).nullMeasurableSet volume

lemma YY_fsum {ι : Type*} (S : Finset ι) (l : ι → Ix T → ℝ) (k : Fin (m+1)) :
    YY T (∑ i ∈ S, l i) k = ∑ i ∈ S, YY T (l i) k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [YY]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, YY_add, ih]

/-- combine directions of all colours -/
lemma combine (τ : Finset (Ix T)) (v : Fin (m+1) → Space n)
    (hv : ∀ i, v i ∈ LinearMap.range (Dr T τ i)) :
    ∃ d : Ix T → ℝ, (∀ j, j ∉ τ → d j = 0) ∧ (∀ k, ∑ s : T k, d ⟨k, s⟩ = 0) ∧
      ∀ k, YY T d k = v k := by
  classical
  choose d hd using hv
  refine ⟨∑ i, (d i).1, fun j hj => ?_, fun k => ?_, fun k => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (d i).2.1 j fun h => hj h.1
  · simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hk : k = i
    · subst hk
      have h := (d k).2.2
      rw [Fintype.sum_sigma, Finset.sum_eq_single k] at h
      · exact h
      · intro k' _ hk'
        exact Finset.sum_eq_zero fun s _ => (d k).2.1 _ fun h => hk' h.2
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun s _ => (d i).2.1 _ fun h => hk h.2
  · rw [YY_fsum, Finset.sum_eq_single k]
    · rw [YY_X, if_pos rfl, hd]
    · intro i _ hi; rw [YY_X, if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h

end Gen2

section Dens
variable {r n : ℕ}

lemma dl_neg (a x : Space n) : dl (-a) x = -dl a x := by
  rw [← neg_one_smul ℝ a, dl_smul]; ring

lemma dl_sub (a b x : Space n) : dl (a - b) x = dl a x - dl b x := by
  rw [sub_eq_add_neg, dl_add, dl_neg]; ring

lemma dl_comm (a x : Space n) : dl a x = dl x a := by
  show dot _ _ = dot _ _
  simp only [dot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### Volume of a product of faces -/

lemma prod_vol (G : Set (Space n)) (hG : IsCompact G) (F : Fin r → Set (Space n))
    (hF : ∀ i, IsCompact (F i)) (a : Fin r → Space n) (lv : Fin r → ℝ)
    (hlv : ∀ i, ∀ x ∈ F i, dl (a i) x = lv i) (ha : ∀ i, dl (a i) (a i) = 1)
    (q : (Fin r → ℝ) → Space n) (hq : Continuous q)
    (hqA : ∀ x ∈ G, q (fun i => dl (a i) x) = x) :
    (volume (Phi r n '' univ.pi (Fin.cons G F : Fin (r+1) → Set (Space n)))).toReal =
      (volume ((fun x i => dl (a i) x) '' G : Set (Fin r → ℝ))).toReal *
        ∏ i, (volume (prism (F i) (a i))).toReal := by
  set K := Phi r n '' univ.pi (Fin.cons G F : Fin (r+1) → Set (Space n)) with hK
  have hc : ∀ i, Continuous (dl (a i)) := fun i => (dl (a i)).continuous_of_finiteDimensional
  have hKc : IsCompact K := by
    refine (isCompact_univ_pi fun i => ?_).image (Phi r n).continuous_of_finiteDimensional
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hG
    · exact hF i
  have hAc : IsCompact ((fun x i => dl (a i) x) '' G : Set (Fin r → ℝ)) :=
    hG.image (continuous_pi fun i => hc i)
  have hprc : ∀ i, IsCompact (prism (F i) (a i)) := by
    intro i
    have : prism (F i) (a i) = (fun p : Space n × ℝ => p.1 + p.2 • a i) '' (F i ×ˢ Icc (0 : ℝ) 1) := by
      ext y
      constructor
      · rintro ⟨x, hx, t, ht, rfl⟩; exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact ⟨x, hx, t, ht, rfl⟩
    rw [this]
    exact ((hF i).prod isCompact_Icc).image (by fun_prop)
  set C : Set ((Fin r → ℝ) × (Fin r → Space n)) := Icc 0 1 ×ˢ K with hC
  set D : Set ((Fin r → ℝ) × (Fin r → Space n)) :=
    ((fun x i => dl (a i) x) '' G) ×ˢ univ.pi fun i => prism (F i) (a i) with hD
  let Ψ1 : (Fin r → ℝ) × (Fin r → Space n) → (Fin r → ℝ) × (Fin r → Space n) :=
    fun p => (id p.1, p.2 - fun _ => q p.1)
  let Ψ2' : (Fin r → Space n) × (Fin r → ℝ) → (Fin r → Space n) × (Fin r → ℝ) :=
    fun p => (id p.1, p.2 + fun i => dl (a i) (p.1 i) - lv i)
  let Ψ3 : (Fin r → ℝ) × (Fin r → Space n) → (Fin r → ℝ) × (Fin r → Space n) :=
    fun p => (id p.1, (fun i => p.1 i • a i) - p.2)
  have m1 : MeasurePreserving Ψ1 (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun h p => p - fun _ => q h) ?_ ?_
    · have : Continuous fun p : (Fin r → ℝ) × (Fin r → Space n) => p.2 - fun _ => q p.1 := by
        fun_prop
      exact this.measurable
    · exact Filter.Eventually.of_forall fun h => (measurePreserving_sub_right volume _).map_eq
  have m2 : MeasurePreserving Ψ2' (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun (p : Fin r → Space n) (h : Fin r → ℝ) => h + fun i => dl (a i) (p i) - lv i) ?_ ?_
    · have : Continuous fun p : (Fin r → Space n) × (Fin r → ℝ) =>
          p.2 + fun i => dl (a i) (p.1 i) - lv i := by
        refine continuous_snd.add (continuous_pi fun i => ?_)
        exact ((hc i).comp ((continuous_apply i).comp continuous_fst)).sub continuous_const
      exact this.measurable
    · exact Filter.Eventually.of_forall fun h => (measurePreserving_add_right volume _).map_eq
  have m3 : MeasurePreserving Ψ3 (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun (s : Fin r → ℝ) (p : Fin r → Space n) => (fun i => s i • a i) - p) ?_ ?_
    · have : Continuous fun p : (Fin r → ℝ) × (Fin r → Space n) =>
          (fun i => p.1 i • a i) - p.2 := by fun_prop
      exact this.measurable
    · exact Filter.Eventually.of_forall fun h => (Measure.measurePreserving_sub_left volume _).map_eq
  have mm := m3.comp (Measure.measurePreserving_swap.comp (m2.comp
    (Measure.measurePreserving_swap.comp m1)))
  set Ψ := Ψ3 ∘ Prod.swap ∘ Ψ2' ∘ Prod.swap ∘ Ψ1 with hΨ
  have hΨ1 : ∀ h p i, (Ψ (h, p)).1 i = h i + (dl (a i) (p i - q h) - lv i) := fun _ _ _ => rfl
  have hΨ2 : ∀ h p i, (Ψ (h, p)).2 i = (Ψ (h, p)).1 i • a i - (p i - q h) := fun _ _ _ => rfl
  have hpre : Ψ ⁻¹' C = D := by
    ext ⟨h, p⟩
    constructor
    · rintro ⟨⟨h0, h1⟩, y, hy, hz⟩
      have hx : y 0 ∈ G := hy 0 (mem_univ _)
      have hyi : ∀ i : Fin r, y i.succ ∈ F i := fun i => hy i.succ (mem_univ _)
      have hzi : ∀ i, y 0 - y i.succ = (Ψ (h, p)).1 i • a i - (p i - q h) := fun i => by
        rw [← hΨ2, ← hz]; rfl
      have e : ∀ i, dl (a i) (y 0) = h i := fun i => by
        have h3 := congrArg (dl (a i)) (hzi i)
        rw [map_sub, map_sub, map_smul, ha, hlv i _ (hyi i), hΨ1, smul_eq_mul] at h3
        linarith
      have e' : (fun i => dl (a i) (y 0)) = h := funext e
      have hqh : q h = y 0 := by rw [← e']; exact hqA _ hx
      refine ⟨⟨y 0, hx, e'⟩, fun i _ => ⟨y i.succ, hyi i, (Ψ (h, p)).1 i, ⟨h0 i, h1 i⟩, ?_⟩⟩
      have h3 := hzi i
      rw [hqh] at h3
      have : p i = y 0 - (y 0 - y i.succ) + (Ψ (h, p)).1 i • a i := by rw [h3]; abel
      show p i = _
      rw [this]; abel
    · rintro ⟨⟨x, hx, hxh⟩, hp⟩
      have hxh : (fun i => dl (a i) x) = h := hxh
      have hqh : q h = x := by rw [← hxh]; exact hqA x hx
      choose y hy t ht hyt using fun i => hp i (mem_univ i)
      have hyt : ∀ i, p i = y i + t i • a i := hyt
      have e1 : ∀ i, (Ψ (h, p)).1 i = t i := fun i => by
        rw [hΨ1, hqh, hyt, map_sub, map_add, map_smul, ha, hlv i _ (hy i), ← hxh, smul_eq_mul]
        ring
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, Fin.cons x y, fun i _ => ?_, ?_⟩
      · show 0 ≤ (Ψ (h, p)).1 i; rw [e1]; exact (ht i).1
      · show (Ψ (h, p)).1 i ≤ 1; rw [e1]; exact (ht i).2
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact hx
        · exact hy i
      · funext i
        rw [Phi_apply]
        show x - y i = (Ψ (h, p)).2 i
        rw [hΨ2, e1, hqh, hyt]; abel
  have hCm : MeasurableSet C := (isCompact_Icc.prod hKc).measurableSet
  have hvol := mm.measure_preimage hCm.nullMeasurableSet
  have hvol' : (volume.prod volume) D = (volume.prod volume) C := by rw [← hpre]; exact hvol
  rw [hC, hD, Measure.prod_prod, Measure.prod_prod, volume_pi_pi] at hvol'
  have h1 : volume (Icc (0 : Fin r → ℝ) 1) = 1 := by rw [Real.volume_Icc_pi]; simp
  rw [h1, one_mul] at hvol'
  rw [← hvol', ENNReal.toReal_mul, ENNReal.toReal_prod]

/-! ### Covolumes -/

noncomputable def gr (a : Fin r → Space n) : ℝ :=
  Matrix.det (Matrix.of fun i j => dot (a i) (a j))

lemma gr_nonneg (a : Fin r → Space n) : 0 ≤ gr a := by
  have h : (Matrix.of fun i j => dot (a i) (a j)) = Matrix.of a * (Matrix.of a).conjTranspose := by
    ext i j
    simp [Matrix.mul_apply, dot]
  unfold gr
  rw [h]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).det_nonneg

lemma gr_ne (a : Fin r → Space n) (ha : LinearIndependent ℝ a) : gr a ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hv
  have h1 : ∀ j, dl (∑ i, v i • a i) (a j) = 0 := fun j => by
    rw [dl_sum]
    refine Eq.trans ?_ (congrFun hv0 j)
    simp only [dl_smul]
    rfl
  have h2 : ∑ i, v i • a i = 0 := by
    apply dl_self_zero
    conv_lhs => rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h1, smul_zero]
  funext i
  exact Fintype.linearIndependent_iff.1 ha v h2 i

lemma covol (a b : Fin r → Space n) (h : Submodule.span ℝ (range a) = Submodule.span ℝ (range b))
    (hb : LinearIndependent ℝ b) (G : Set (Space n)) :
    (volume ((fun x i => dl (a i) x) '' G : Set (Fin r → ℝ))).toReal = Real.sqrt (gr a) *
      ((volume ((fun x i => dl (b i) x) '' G : Set (Fin r → ℝ))).toReal / Real.sqrt (gr b)) := by
  have hM : ∀ i, ∃ c : Fin r → ℝ, ∑ j, c j • b j = a i := fun i => by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).1 ?_
    rw [← h]; exact Submodule.subset_span ⟨i, rfl⟩
  choose M hM using hM
  have h1 : ((fun x i => dl (a i) x) '' G : Set (Fin r → ℝ)) =
      Matrix.toLin' (Matrix.of M) '' ((fun x i => dl (b i) x) '' G) := by
    rw [image_image]
    refine image_congr fun x _ => ?_
    funext i
    rw [Matrix.toLin'_apply, ← hM i, dl_sum]
    simp only [dl_smul]
    rfl
  have h2 : gr a = (Matrix.of M).det * (Matrix.of M).det * gr b := by
    have : (Matrix.of fun i j => dot (a i) (a j)) =
        Matrix.of M * (Matrix.of fun i j => dot (b i) (b j)) * (Matrix.of M).transpose := by
      ext i j
      rw [Matrix.mul_apply]
      show dl (a i) (a j) = _
      rw [← hM j, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm, Matrix.mul_apply, ← hM i, dl_sum]
      simp only [dl_smul]
      rfl
    unfold gr
    rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have h3 : Real.sqrt (gr b) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne (gr_nonneg b) (gr_ne b hb).symm)).ne'
  rw [h1, Measure.addHaar_image_linearMap, LinearMap.det_toLin', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), h2, Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self_eq_abs]
  field_simp

/-! ### Dimension counts -/

noncomputable def dlB (n : ℕ) : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a x => dl a x) (fun a b x => dl_add a b x) (fun c a x => dl_smul c a x)
    (fun a x y => map_add _ _ _) (fun c a x => map_smul _ _ _)

lemma dlB_inj (A B : Submodule ℝ (Space n)) (h : ∀ a ∈ A, (∀ b ∈ B, dl a b = 0) → a = 0) :
    Function.Injective ((dlB n).domRestrict₁₂ A B) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, ha⟩ h0
  apply Subtype.ext
  exact h a ha fun b hb => LinearMap.congr_fun h0 ⟨b, hb⟩

lemma fr_le (A B : Submodule ℝ (Space n)) (h : ∀ a ∈ A, (∀ b ∈ B, dl a b = 0) → a = 0) :
    Module.finrank ℝ A ≤ Module.finrank ℝ B := by
  have := LinearMap.finrank_le_finrank_of_injective (dlB_inj A B h)
  rwa [Subspace.dual_finrank_eq] at this

lemma sep_symm (A B : Submodule ℝ (Space n)) (h : ∀ a ∈ A, (∀ b ∈ B, dl a b = 0) → a = 0)
    (he : Module.finrank ℝ A = Module.finrank ℝ B) :
    ∀ b ∈ B, (∀ a ∈ A, dl b a = 0) → b = 0 := by
  intro b hb h0
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; exact he)).1 (dlB_inj A B h)
  have : (⟨b, hb⟩ : B) = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro f
    obtain ⟨⟨a, ha⟩, rfl⟩ := hs f
    show dl a b = 0
    rw [dl_comm]; exact h0 a ha
  exact congrArg Subtype.val this

/-! ### Rays, generic functionals, and the finite set of flats with points -/

variable {ι : Type} (u : ι → Space n)

def ray (p : ι × Bool) : Space n := if p.2 then u p.1 else -u p.1

lemma ray_cases (p : ι × Bool) : ray u p = u p.1 ∨ ray u p = -u p.1 := by
  unfold ray; split_ifs <;> simp

lemma ray_zero (p : ι × Bool) (x : Space n) : dl (ray u p) x = 0 ↔ dl (u p.1) x = 0 := by
  rcases ray_cases u p with h | h
  · rw [h]
  · rw [h, dl_neg, neg_eq_zero]

lemma ray_unit (hu : ∀ j, dl (u j) (u j) = 1) (p : ι × Bool) : dl (ray u p) (ray u p) = 1 := by
  rcases ray_cases u p with h | h
  · rw [h, hu]
  · rw [h, dl_neg, map_neg, hu]; ring

def W (S : Finset (Space n)) : Submodule ℝ (Space n) := vectorSpan ℝ (S : Set (Space n))

def Gen (V : Finset (Space n)) (ξ : Space n) : Prop :=
  ∀ (A : Finset ι) (S : Finset (Space n)), S ⊆ V → ∀ δ ∈ W S, δ ≠ 0 → (∀ j ∈ A, dl (u j) δ = 0) →
    ∃ δ' ∈ W S, (∀ j ∈ A, dl (u j) δ' = 0) ∧ dl ξ δ' ≠ 0

lemma exists_Gen [Finite ι] (V : Finset (Space n)) : ∃ ξ, Gen u V ξ := by
  classical
  let I := {p : Finset ι × V.powerset // ∃ δ ∈ W p.2.1, δ ≠ 0 ∧ ∀ j ∈ p.1, dl (u j) δ = 0}
  choose d h1 h2 h3 using fun p : I => p.2
  obtain ⟨ξ, hξ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : I => dl (d p)) (fun p => ⟨d p, fun h => h2 p (dl_self_zero h)⟩)
  refine ⟨ξ, fun A S hS δ hδ h0 hA => ?_⟩
  let p : I := ⟨(A, ⟨S, Finset.mem_powerset.2 hS⟩), δ, hδ, h0, hA⟩
  exact ⟨d p, h1 p, h3 p, by rw [dl_comm]; exact hξ p⟩

def KK (r : ℕ) (V : Finset (Space n)) (ξ : Space n) : Set (Submodule ℝ (Space n) × Space n) :=
  {p | Module.finrank ℝ p.1 = r ∧ p.2 ∈ p.1 ∧ ∃ A : Finset ι, p.1 = Submodule.span ℝ (u '' A) ∧
    ∃ S ⊆ V, (∀ δ ∈ W S, dl (ξ - p.2) δ = 0) ∧ ∀ v ∈ p.1, (∀ δ ∈ W S, dl v δ = 0) → v = 0}

lemma KK_finite [Finite ι] (V : Finset (Space n)) (ξ : Space n) : (KK u r V ξ).Finite := by
  classical
  have hs : KK u r V ξ ⊆ ⋃ q : Finset ι × V.powerset, {p | p.2 ∈ p.1 ∧
      p.1 = Submodule.span ℝ (u '' q.1) ∧ (∀ δ ∈ W q.2.1, dl (ξ - p.2) δ = 0) ∧
      ∀ v ∈ p.1, (∀ δ ∈ W q.2.1, dl v δ = 0) → v = 0} := by
    rintro p ⟨-, h2, A, h3, S, h4, h5, h6⟩
    exact mem_iUnion.2 ⟨(A, ⟨S, Finset.mem_powerset.2 h4⟩), h2, h3, h5, h6⟩
  refine (Set.finite_iUnion fun q => Set.Subsingleton.finite ?_).subset hs
  rintro ⟨F, η⟩ ⟨a1, a2, a3, a4⟩ ⟨F', η'⟩ ⟨b1, b2, b3, b4⟩
  have hF : F = F' := a2.trans b2.symm
  subst hF
  have : η - η' = 0 := a4 _ (F.sub_mem a1 b1) fun δ hδ => by
    have h1 := a3 δ hδ
    have h2 := b3 δ hδ
    simp only [dl_sub] at h1 h2 ⊢
    linarith
  rw [sub_eq_zero.1 this]

lemma dl_span {A : Set (Space n)} {δ v : Space n} (h : ∀ a ∈ A, dl a δ = 0)
    (hv : v ∈ Submodule.span ℝ A) : dl v δ = 0 := by
  have : Submodule.span ℝ A ≤ LinearMap.ker (dl δ) := by
    rw [Submodule.span_le]; intro a ha
    show dl δ a = 0
    rw [dl_comm]; exact h a ha
  rw [dl_comm]; exact this hv

/-- the points of `KK` are generic in their flats -/
lemma KK_generic {V : Finset (Space n)} {ξ : Space n} (hξ : Gen u V ξ)
    {p : Submodule ℝ (Space n) × Space n} [Finite ι] (hp : p ∈ KK u r V ξ) (A : Set ι)
    (hA : Submodule.span ℝ (u '' A) < p.1) : p.2 ∉ Submodule.span ℝ (u '' A) := by
  classical
  obtain ⟨h1, h2, B, h3, S, h4, h5, h6⟩ := hp
  intro hη
  have hlt := Submodule.finrank_lt_finrank_of_lt hA
  have hle := fr_le p.1 (W S) h6
  have hex : ∃ δ ∈ W S, δ ≠ 0 ∧ ∀ a ∈ u '' A, dl a δ = 0 := by
    by_contra hcon
    push Not at hcon
    have := fr_le (W S) (Submodule.span ℝ (u '' A)) fun δ hδ h0 => by
      by_contra hne
      obtain ⟨a, ha, h7⟩ := hcon δ hδ hne
      exact h7 (by rw [dl_comm]; exact h0 a (Submodule.subset_span ha))
    omega
  obtain ⟨δ, hδ, hδ0, h7⟩ := hex
  obtain ⟨δ', g1, g2, g3⟩ := hξ A.toFinite.toFinset S h4 δ hδ hδ0
    fun j hj => h7 _ ⟨j, (Set.Finite.mem_toFinset _).1 hj, rfl⟩
  apply g3
  have e1 : dl p.2 δ' = 0 := dl_span (fun a ha => by
    obtain ⟨j, hj, rfl⟩ := ha
    exact g2 j ((Set.Finite.mem_toFinset _).2 hj)) hη
  have e2 := h5 δ' g1
  rw [dl_sub, e1, sub_zero] at e2
  exact e2

end Dens

section Final
variable {r n : ℕ} (T : Fin (r+1) → Finset (Space n)) {ι : Type} (u : ι → Space n)

lemma YY_one {m : ℕ} (T : Fin (m+1) → Finset (Space n)) (i : Fin (m+1)) (q : T i) (k : Fin (m+1)) :
    YY T (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ)) k = if k = i then (q : Space n) else 0 := by
  classical
  unfold YY
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl, Finset.sum_eq_single q]
    · rw [Pi.single_eq_same, one_smul]
    · intro q' _ hq'
      rw [Pi.single_eq_of_ne, zero_smul]
      intro h; exact hq' (by simpa using h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [Pi.single_eq_of_ne, zero_smul]
    intro h; exact hk (congrArg Sigma.fst h)

lemma sum_one {m : ℕ} (T : Fin (m+1) → Finset (Space n)) (i : Fin (m+1)) (q : T i) (k : Fin (m+1)) :
    ∑ s : T k, (Pi.single (⟨i, q⟩ : Ix T) (1:ℝ) : Ix T → ℝ) ⟨k, s⟩ = if k = i then 1 else 0 := by
  classical
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl, Finset.sum_eq_single q]
    · rw [Pi.single_eq_same]
    · intro q' _ hq'
      rw [Pi.single_eq_of_ne]
      intro h; exact hq' (by simpa using h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [Pi.single_eq_of_ne]
    intro h; exact hk (congrArg Sigma.fst h)

/-- first order optimality of a cell -/
lemma move (ξ : Space n) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) (cst T ξ) τ) (i : Fin (r+1)) (s j : T i)
    (hj : (⟨i, j⟩ : Ix T) ∈ τ) (δ : Space n)
    (hδ : ∀ k, δ - (if k = i then (s : Space n) - (j : Space n) else 0) ∈
      LinearMap.range (Dr T τ k)) : dl ξ δ ≤ 0 := by
  classical
  obtain ⟨d, d1, d2, d3⟩ := combine T τ _ hδ
  have hneg1 : ∀ (l : Ix T → ℝ) k, YY T (-l) k = -YY T l k := fun l k => by simp [YY]
  have hY : ∀ k, YY T (d + (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ))) k
      = δ := fun k => by
    rw [YY_add, YY_add, hneg1, d3, YY_one, YY_one]
    split_ifs <;> abel
  have hN := perturb T _ τ hcell
    (d + (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ)))
    (fun q hq => by
      have h1 : (Pi.single (⟨i, j⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q = 0 :=
        Pi.single_eq_of_ne (fun h => hq (by rw [h]; exact hj)) _
      have h2 : 0 ≤ (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) : Ix T → ℝ) q := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, h1, d1 q hq]; linarith)
    (fun k => by
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [d2, sum_one, sum_one]; ring) δ hY
  have hc : ¬ Fintype.linearCombination ℝ (cst T ξ)
      (d + (Pi.single (⟨i, s⟩ : Ix T) (1:ℝ) + -Pi.single (⟨i, j⟩ : Ix T) (1:ℝ))) < 0 :=
    fun h => hN (Or.inl h)
  rw [cost_YY, hY] at hc
  linarith

/-- basic facts on a cell of positive volume -/
lemma cell_basic (c : Ix T → ℝ) (τ : Finset (Ix T)) (hcell : by
      classical exact Cell (ka T) (ww T) c τ) (hv : volume (U (ka T) (ww T) τ 1) ≠ 0) :
    (∀ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) = Module.finrank ℝ (X (ka T) τ i)) ∧
    ∑ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) = r * n ∧
    (∀ i, ∃ s : T i, (⟨i, s⟩ : Ix T) ∈ τ) ∧
    ∀ δ, (∀ i, δ ∈ LinearMap.range (Dr T τ i)) → δ = 0 := by
  classical
  obtain ⟨g1, g2⟩ := (U_scale (ka T) volume (ww T) (c := c) (by convert hcell) (t := 1)
    fun _ => one_pos).2 hv
  have hPi : ∀ i, Function.Injective (Dr T τ i) := fun i => by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    apply Subtype.ext
    refine g2 i d.1 d.2 ?_
    rw [B_ww]
    have : (fun k => ∑ s : T k, d.1 ⟨k, s⟩ • (s : Space n)) = 0 := by
      funext k
      have := YY_X T τ i d k
      rw [hd, ite_self] at this
      exact this
    rw [this, map_zero]
  have hrk : ∀ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) =
      Module.finrank ℝ (X (ka T) τ i) := fun i => LinearMap.finrank_range_of_inj (hPi i)
  refine ⟨hrk, ?_, fun i => ?_, fun δ hδ => ?_⟩
  · simp only [hrk]
    rw [← g1, Module.finrank_pi_fintype]
    simp
  · have : (U (ka T) (ww T) τ 1).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; rw [h] at hv; exact hv measure_empty
    obtain ⟨_, l, ⟨hl, hcol⟩, -⟩ := this
    by_contra hcon
    push Not at hcon
    have h1 : ∑ s : T i, l ⟨i, s⟩ = 1 := by rw [← col_ka, hcol]; rfl
    rw [Finset.sum_eq_zero fun s _ => hl.2 _ (hcon s)] at h1
    exact zero_ne_one h1
  · obtain ⟨d, d1, d2, d3⟩ := combine T τ (fun _ => δ) hδ
    have e1 := perturb T _ τ hcell d (fun j hj => (d1 j hj).ge) d2 δ d3
    have e2 := perturb T _ τ hcell (-d) (fun j hj => by simp [d1 j hj])
      (fun k => by
        show ∑ s : T k, -(d ⟨k, s⟩) = 0
        rw [Finset.sum_neg_distrib, d2, neg_zero]) (-δ) (fun k => by
        rw [← d3 k]; simp [YY])
    have := zero_of_ord e1 e2
    rw [← d3 0, this]; simp [YY]

open Classical in
/-- vertices of a colour of a cell -/
noncomputable def vs (τ : Finset (Ix T)) (i : Fin (r+1)) : Finset (Space n) :=
  (T i).filter fun s => ∃ h : s ∈ T i, (⟨i, ⟨s, h⟩⟩ : Ix T) ∈ τ

lemma mem_vs (τ : Finset (Ix T)) (i : Fin (r+1)) (s : T i) (h : (⟨i, s⟩ : Ix T) ∈ τ) :
    (s : Space n) ∈ vs T τ i := by
  classical
  exact Finset.mem_filter.2 ⟨s.2, s.2, h⟩

lemma vs_sub (τ : Finset (Ix T)) (i : Fin (r+1)) : vs T τ i ⊆ T i := by
  classical
  exact Finset.filter_subset _ _

lemma range_eq (τ : Finset (Ix T)) (i : Fin (r+1)) (hne : ∃ s : T i, (⟨i, s⟩ : Ix T) ∈ τ) :
    LinearMap.range (Dr T τ i) = W (vs T τ i) := by
  classical
  obtain ⟨e, he⟩ := hne
  apply le_antisymm
  · exact range_le_span T τ i _ (fun s hs => Finset.mem_coe.2 (mem_vs T τ i s hs)) e
      (Finset.mem_coe.2 (mem_vs T τ i e he))
  · unfold W
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨-, ha1, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    set d : Ix T → ℝ := Pi.single (⟨i, ⟨a, ha1⟩⟩ : Ix T) (1:ℝ) - Pi.single (⟨i, ⟨b, hb1⟩⟩ : Ix T) (1:ℝ)
      with hd
    have hdX : d ∈ X (ka T) τ i := by
      refine ⟨fun j hj => ?_, ?_⟩
      · have h1 : j ≠ ⟨i, ⟨a, ha1⟩⟩ := fun h => hj (by rw [h]; exact ⟨ha2, rfl⟩)
        have h2 : j ≠ ⟨i, ⟨b, hb1⟩⟩ := fun h => hj (by rw [h]; exact ⟨hb2, rfl⟩)
        rw [hd, Pi.sub_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero]
      · rw [hd]
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
          if_true, sub_self]
    refine ⟨⟨d, hdX⟩, ?_⟩
    rw [Dr_YY]
    have hneg1 : ∀ (l : Ix T → ℝ) k, YY T (-l) k = -YY T l k := fun l k => by simp [YY]
    show YY T d i = a - b
    rw [hd, sub_eq_add_neg, YY_add, hneg1, YY_one, YY_one, if_pos rfl, if_pos rfl]
    exact (sub_eq_add_neg _ _).symm

/-- a tuple of rays spans `F`, and `η` is in its open cone -/
def Good (F : Submodule ℝ (Space n)) (η : Space n) (g : Fin r → ι × Bool) : Prop :=
  Submodule.span ℝ (range fun i => ray u (g i)) = F ∧
    ∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (g i)

/-- the exposing functionals -/
def bv (ξ η : Space n) (g : Fin r → ι × Bool) : Fin (r+1) → Space n :=
  Fin.cons (ξ - η) fun i => ray u (g i)

lemma gen_sep {V : Finset (Space n)} {ξ : Space n} (hξ : Gen u V ξ) {S : Finset (Space n)}
    (hS : S ⊆ V) {F : Submodule ℝ (Space n)} {η : Space n} {g : Fin r → ι × Bool}
    (hg : Good u F η g) (h : ∀ δ ∈ W S, dl (ξ - η) δ = 0) :
    ∀ δ ∈ W S, (∀ i, dl (ray u (g i)) δ = 0) → δ = 0 := by
  classical
  intro δ hδ h0
  by_contra hne
  obtain ⟨δ', h1, h2, h3⟩ := hξ (Finset.univ.image fun i => (g i).1) S hS δ hδ hne (by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
    exact (ray_zero u _ _).1 (h0 i))
  apply h3
  obtain ⟨-, t, -, ht⟩ := hg
  have e1 : dl η δ' = 0 := by
    rw [ht, dl_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dl_smul, (ray_zero u _ _).2 (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), mul_zero]
  have e2 := h δ' h1
  rw [dl_sub, e1, sub_zero] at e2
  exact e2

/-- the exposing functionals of a cell fix its direction spaces -/
lemma key (hn : 0 < n) (hu : ∀ j, dl (u j) (u j) = 1) {ξ : Space n} (hξ : Gen u (T 0) ξ)
    (c : Ix T → ℝ) (τ : Finset (Ix T))
    (hcell : by classical exact Cell (ka T) (ww T) c τ) (hv : volume (U (ka T) (ww T) τ 1) ≠ 0)
    {F : Submodule ℝ (Space n)} {η : Space n} (hF : Module.finrank ℝ F = r)
    {g : Fin r → ι × Bool} (hg : Good u F η g) (hin : In T (bv u ξ η g) τ) :
    (∀ δ ∈ LinearMap.range (Dr T τ 0), dl (ξ - η) δ = 0) ∧
    (∀ i : Fin r, LinearMap.range (Dr T τ i.succ) = LinearMap.ker (dl (ray u (g i)))) ∧
    Module.finrank ℝ (LinearMap.range (Dr T τ 0)) = r ∧
    ∀ δ ∈ LinearMap.range (Dr T τ 0), (∀ v ∈ F, dl δ v = 0) → δ = 0 := by
  obtain ⟨-, b2, b3, -⟩ := cell_basic T c τ hcell hv
  have hle : ∀ i, LinearMap.range (Dr T τ i) ≤ LinearMap.ker (dl (bv u ξ η g i)) := fun i => by
    obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T i : Set (Space n))) (bv u ξ η g i)
    exact range_le T τ i _ a fun s hs => ha _ (hin _ hs)
  have h0 : ∀ δ ∈ LinearMap.range (Dr T τ 0), dl (ξ - η) δ = 0 := fun δ hδ => hle 0 hδ
  have hsep : ∀ δ ∈ LinearMap.range (Dr T τ 0), (∀ v ∈ F, dl δ v = 0) → δ = 0 := by
    intro δ hδ h1
    rw [range_eq T τ 0 (b3 0)] at hδ h0
    refine gen_sep u hξ (vs_sub T τ 0) hg h0 δ hδ fun i => ?_
    rw [dl_comm]
    exact h1 _ (by rw [← hg.1]; exact Submodule.subset_span ⟨i, rfl⟩)
  have hr0 : ∀ i, ray u (g i) ≠ 0 := fun i h => by
    have := ray_unit u hu (g i); rw [h, map_zero] at this; exact zero_ne_one this
  have hker : ∀ i, Module.finrank ℝ (LinearMap.ker (dl (ray u (g i)))) = n - 1 := fun i =>
    ker_finrank (hr0 i)
  set q : Fin (r+1) → ℕ := Fin.cons r fun _ => n - 1 with hq
  have hle' : ∀ i ∈ (Finset.univ : Finset (Fin (r+1))),
      Module.finrank ℝ (LinearMap.range (Dr T τ i)) ≤ q i := by
    intro i _
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (fr_le _ F hsep).trans hF.le
    · exact (Submodule.finrank_mono (hle i.succ)).trans (hker i).le
  have hsum : ∑ i, Module.finrank ℝ (LinearMap.range (Dr T τ i)) = ∑ i, q i := by
    rw [b2, Fin.sum_univ_succ]
    show r * n = r + ∑ _i : Fin r, (n - 1)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hall := (Finset.sum_eq_sum_iff_of_le hle').1 hsum
  exact ⟨h0, fun i => Submodule.eq_of_le_of_finrank_eq (hle i.succ)
    ((hall i.succ (Finset.mem_univ _)).trans (hker i).symm), hall 0 (Finset.mem_univ _), hsep⟩

lemma span_ray (g : Fin r → ι × Bool) : Submodule.span ℝ (range fun i => ray u (g i)) =
    Submodule.span ℝ (range fun i => u (g i).1) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : u (g i).1 ∈ Submodule.span ℝ (range fun i => u (g i).1) :=
      Submodule.subset_span ⟨i, rfl⟩
    show ray u (g i) ∈ _
    rcases ray_cases u (g i) with h1 | h1
    · rw [h1]; exact h
    · rw [h1]; exact Submodule.neg_mem _ h
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : ray u (g i) ∈ Submodule.span ℝ (range fun i => ray u (g i)) :=
      Submodule.subset_span ⟨i, rfl⟩
    show u (g i).1 ∈ _
    rcases ray_cases u (g i) with h1 | h1
    · rw [← h1]; exact h
    · have := Submodule.neg_mem _ h
      rw [h1, neg_neg] at this; exact this

lemma uniq (hn : 0 < n) (hu : ∀ j, dl (u j) (u j) = 1)
    (hne : ∀ L M : ι, (∃ c : ℝ, c • u L = u M) → L = M) {ξ : Space n} (hξ : Gen u (T 0) ξ)
    (c : Ix T → ℝ) (τ : Finset (Ix T))
    (hcell : by classical exact Cell (ka T) (ww T) c τ) (hv : volume (U (ka T) (ww T) τ 1) ≠ 0)
    {F F' : Submodule ℝ (Space n)} {η η' : Space n} (hF : Module.finrank ℝ F = r)
    (hF' : Module.finrank ℝ F' = r) {g g' : Fin r → ι × Bool} (hg : Good u F η g)
    (hg' : Good u F' η' g') (hin : In T (bv u ξ η g) τ) (hin' : In T (bv u ξ η' g') τ) :
    F = F' ∧ η = η' ∧ g = g' := by
  obtain ⟨a1, a2, a3, a4⟩ := key T u hn hu hξ c τ hcell hv hF hg hin
  obtain ⟨b1, b2, b3, b4⟩ := key T u hn hu hξ c τ hcell hv hF' hg' hin'
  have hidx : ∀ i, (g i).1 = (g' i).1 := fun i => by
    refine hne _ _ (par_of_ker (hu _) ?_)
    have h := (a2 i).symm.trans (b2 i)
    ext x
    have h1 : x ∈ LinearMap.ker (dl (ray u (g i))) ↔ x ∈ LinearMap.ker (dl (ray u (g' i))) := by
      rw [h]
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ray_zero, ray_zero] at h1
    exact h1
  have hFF : F = F' := by
    rw [← hg.1, ← hg'.1, span_ray, span_ray]
    simp only [hidx]
  subst hFF
  obtain ⟨hs, t, ht, hη⟩ := hg
  obtain ⟨hs', t', ht', hη'⟩ := hg'
  have hmem : ∀ i, ray u (g i) ∈ F := fun i => by rw [← hs]; exact Submodule.subset_span ⟨i, rfl⟩
  have hmem' : ∀ i, ray u (g' i) ∈ F := fun i => by rw [← hs']; exact Submodule.subset_span ⟨i, rfl⟩
  have hηη : η - η' = 0 := by
    refine sep_symm _ F a4 (a3.trans hF.symm) _ (F.sub_mem ?_ ?_) fun δ hδ => ?_
    · rw [hη]; exact F.sum_mem fun i _ => F.smul_mem _ (hmem i)
    · rw [hη']; exact F.sum_mem fun i _ => F.smul_mem _ (hmem' i)
    · have h1 := a1 δ hδ
      have h2 := b1 δ hδ
      rw [dl_sub] at h1 h2 ⊢
      linarith
  have hηη : η = η' := sub_eq_zero.1 hηη
  refine ⟨rfl, hηη, ?_⟩
  have hli : LinearIndependent ℝ fun i => ray u (g i) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    show r = Module.finrank ℝ (Submodule.span ℝ (range fun i => ray u (g i)))
    rw [hs, hF]
  have hsg : ∀ i, ∃ s : ℝ, ray u (g' i) = s • ray u (g i) ∧ (0 < s → (g i).2 = (g' i).2) := by
    intro i
    unfold ray
    rw [← hidx i]
    cases (g i).2 <;> cases (g' i).2
    · exact ⟨1, by simp, fun _ => rfl⟩
    · exact ⟨-1, by simp, fun h => by norm_num at h⟩
    · exact ⟨-1, by simp, fun h => by norm_num at h⟩
    · exact ⟨1, by simp, fun _ => rfl⟩
  choose s hs1 hs2 using hsg
  have h0 : ∑ i, (t i - t' i * s i) • ray u (g i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hη, hηη, hη', sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [hs1 i, smul_smul]
  have h1 := Fintype.linearIndependent_iff.1 hli _ h0
  funext i
  refine Prod.ext (hidx i) (hs2 i ?_)
  have h2 : t' i * s i = t i := by linarith [h1 i]
  by_contra hs
  have h3 := mul_nonpos_of_nonneg_of_nonpos (ht' i).le (not_lt.1 hs)
  linarith [ht i]

lemma mem_Ex (i : Fin (r+1)) (b : Space n) (j : T i)
    (h : ∀ s : T i, dl b (s : Space n) ≤ dl b (j : Space n)) :
    (j : Space n) ∈ Ex (convexHull ℝ (T i : Set (Space n))) b := by
  refine ⟨mem_hullT T i j, fun z hz => ?_⟩
  have hsub : (T i : Set (Space n)) ⊆ {z | dl b z ≤ dl b (j : Space n)} := fun z hz =>
    h ⟨z, Finset.mem_coe.1 hz⟩
  exact convexHull_min hsub (convex_halfSpace_le (dl b).isLinear _) hz

lemma normal_of (hn : 0 < n) (A : Submodule ℝ (Space n)) (hA : Module.finrank ℝ A = n - 1) :
    ∃ w : Space n, w ≠ 0 ∧ A = LinearMap.ker (dl w) := by
  have hlt : A < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top, Module.finrank_fin_fun] at hA
    omega
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hfw : f = dl (fun k => f (Pi.single k 1)) := by
    ext k
    show f (Pi.single k 1) = dot _ _
    simp [dot, Pi.single_apply]
  have hne : (fun k => f (Pi.single k 1)) ≠ (0 : Space n) := by
    intro h
    apply hf0
    rw [hfw, h]
    ext k
    show dot _ _ = _
    simp [dot]
  refine ⟨fun k => f (Pi.single k 1), hne, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [← hfw]; exact hf
  · rw [hA, ker_finrank hne]

/-- supporting functionals of facets are multiples of members of the family -/
def Fac (K : Set (Space n)) : Prop := ∀ v : Space n, v ≠ 0 → (∃ a : ℝ,
  (∀ x ∈ K, dot v x ≤ a) ∧ {x ∈ K | dot v x = a}.Nonempty ∧
  Module.finrank ℝ (affineSpan ℝ {x ∈ K | dot v x = a}).direction = n - 1) →
    ∃ L, ∃ k : ℝ, v = k • u L

lemma exist [Finite ι] (hn : 0 < n) {ξ : Space n} (hξ : Gen u (T 0) ξ)
    (hP : ∀ i : Fin r, Fac u (convexHull ℝ (T i.succ : Set (Space n)))) (τ : Finset (Ix T))
    (hcell : by classical exact Cell (ka T) (ww T) (cst T ξ) τ)
    (hv : volume (U (ka T) (ww T) τ 1) ≠ 0)
    (h0 : Module.finrank ℝ (LinearMap.range (Dr T τ 0)) = r)
    (h1 : ∀ i : Fin r, Module.finrank ℝ (LinearMap.range (Dr T τ i.succ)) = n - 1) :
    ∃ p ∈ KK u r (T 0) ξ, ∃ g : Fin r → ι × Bool, Good u p.1 p.2 g ∧ In T (bv u ξ p.2 g) τ := by
  classical
  obtain ⟨-, -, b3, b4⟩ := cell_basic T _ τ hcell hv
  choose w hw0 hw using fun i => normal_of hn _ (h1 i)
  set A := LinearMap.range (Dr T τ 0) with hA
  let L : A →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi fun i => (dl (w i)).comp A.subtype
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro δ hδ
    apply Subtype.ext
    refine b4 _ fun i => ?_
    refine Fin.cases δ.2 (fun i => ?_) i
    rw [hw i]; exact congrFun hδ i
  have hLs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [h0]; simp)).1 hLinj
  have hE : ∀ h : Fin r → ℝ, ∃ δ ∈ A, ∀ i, dl (w i) δ = h i := fun h => by
    obtain ⟨δ, hδ⟩ := hLs h
    exact ⟨δ.1, δ.2, fun i => congrFun hδ i⟩
  choose e he1 he2 using fun i : Fin r => hE (Pi.single i 1)
  have huniq : ∀ δ ∈ A, (∀ i, dl (w i) δ = 0) → δ = 0 := fun δ hδ h => by
    have : (⟨δ, hδ⟩ : A) = 0 := hLinj (by rw [map_zero]; funext i; exact h i)
    exact congrArg Subtype.val this
  set σ : Fin r → ℝ := fun i => dl ξ (e i) with hσ
  have hξA : ∀ δ ∈ A, dl ξ δ = ∑ i, σ i * dl (w i) δ := by
    intro δ hδ
    have h2 : δ - ∑ i, dl (w i) δ • e i = 0 := by
      refine huniq _ (A.sub_mem hδ (A.sum_mem fun i _ => A.smul_mem _ (he1 i))) fun k => ?_
      rw [map_sub, map_sum, Finset.sum_eq_single k]
      · rw [map_smul, he2, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self]
      · intro i _ hi; rw [map_smul, he2, Pi.single_eq_of_ne hi.symm, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [sub_eq_zero] at h2
    nth_rewrite 1 [h2]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  set η : Space n := ∑ i, σ i • w i with hη
  have hηd : ∀ x, dl η x = ∑ i, σ i * dl (w i) x := fun x => by
    rw [hη, dl_sum]; exact Finset.sum_congr rfl fun i _ => dl_smul _ _ _
  have hω : ∀ δ ∈ A, dl (ξ - η) δ = 0 := fun δ hδ => by
    rw [dl_sub, hξA δ hδ, hηd, sub_self]
  -- optimality on the bodies
  have hopt : ∀ i : Fin r, ∀ j : T i.succ, (⟨i.succ, j⟩ : Ix T) ∈ τ →
      (j : Space n) ∈ Ex (convexHull ℝ (T i.succ : Set (Space n))) (σ i • w i) := by
    intro i j hj
    refine mem_Ex T _ _ j fun s => ?_
    obtain ⟨δ, hδ, hδ'⟩ := hE (Pi.single i (dl (w i) (s : Space n) - dl (w i) (j : Space n)))
    have := move T ξ τ hcell i.succ s j hj δ fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [if_neg (Fin.succ_ne_zero i).symm, sub_zero]; exact hδ
      · rw [hw k, LinearMap.mem_ker, map_sub, hδ']
        by_cases hk : k = i
        · subst hk; rw [if_pos rfl, Pi.single_eq_same, map_sub, sub_self]
        · rw [if_neg fun h => hk (Fin.succ_injective _ h), Pi.single_eq_of_ne hk, map_zero, sub_zero]
    rw [hξA δ hδ, Finset.sum_eq_single i] at this
    · rw [hδ', Pi.single_eq_same] at this
      rw [dl_smul, dl_smul]; linarith
    · intro k _ hk; rw [hδ', Pi.single_eq_of_ne hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hopt0 : ∀ j : T 0, (⟨0, j⟩ : Ix T) ∈ τ →
      (j : Space n) ∈ Ex (convexHull ℝ (T 0 : Set (Space n))) (ξ - η) := by
    intro j hj
    refine mem_Ex T _ _ j fun s => ?_
    obtain ⟨δ, hδ, hδ'⟩ := hE fun i => dl (w i) ((s : Space n) - (j : Space n))
    have h2 : ∀ i, dl (w i) ((s : Space n) - (j : Space n) - δ) = 0 := fun i => by
      rw [map_sub, hδ', sub_self]
    have := move T ξ τ hcell 0 s j hj ((s : Space n) - (j : Space n) - δ) fun k => by
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [if_pos rfl]
        have : (s : Space n) - (j : Space n) - δ - ((s : Space n) - (j : Space n)) = -δ := by abel
        rw [this]; exact A.neg_mem hδ
      · rw [if_neg (Fin.succ_ne_zero k), sub_zero, hw k]; exact h2 k
    have h3 : dl ξ ((s : Space n) - (j : Space n) - δ) =
        dl (ξ - η) (s : Space n) - dl (ξ - η) (j : Space n) := by
      have h4 : dl η ((s : Space n) - (j : Space n) - δ) = 0 := by
        rw [hηd]; exact Finset.sum_eq_zero fun i _ => by rw [h2, mul_zero]
      have h5 := hω δ hδ
      have h6 : dl ξ ((s : Space n) - (j : Space n) - δ) =
          dl (ξ - η) ((s : Space n) - (j : Space n) - δ) := by rw [dl_sub, h4, sub_zero]
      rw [h6, map_sub, map_sub, h5, sub_zero]
    rw [h3] at this; linarith
  -- facets
  have hfac : ∀ i, σ i ≠ 0 → ∃ L, ∃ k : ℝ, k ≠ 0 ∧ w i = k • u L := by
    intro i hσi
    obtain ⟨s, hs⟩ := b3 i.succ
    have hm := hopt i s hs
    have hkk : LinearMap.ker (dl (σ i • w i)) = LinearMap.ker (dl (w i)) := by
      ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker, dl_smul, mul_eq_zero, or_iff_right hσi]
    obtain ⟨L, k, hk⟩ := hP i (σ i • w i) (smul_ne_zero hσi (hw0 i))
      ⟨dl (σ i • w i) (s : Space n), hm.2, ⟨s, hm.1, rfl⟩, by
        rw [direction_affineSpan]
        have e : vectorSpan ℝ {x ∈ convexHull ℝ (T i.succ : Set (Space n)) |
            dot (σ i • w i) x = dl (σ i • w i) (s : Space n)} = LinearMap.ker (dl (w i)) := by
          apply le_antisymm
          · rw [← hkk, vectorSpan_def, Submodule.span_le]
            rintro _ ⟨x, hx, y, hy, rfl⟩
            show dl (σ i • w i) (x - y) = 0
            rw [map_sub, sub_eq_zero]
            exact hx.2.trans hy.2.symm
          · rw [← hw i]
            exact range_le_span T τ i.succ _ (fun s' hs' => ⟨(hopt i s' hs').1,
              le_antisymm (hm.2 _ (hopt i s' hs').1) ((hopt i s' hs').2 _ hm.1)⟩)
              s ⟨hm.1, rfl⟩
        rw [e, ker_finrank (hw0 i)]⟩
    have hw' : w i = ((σ i)⁻¹ * k) • u L := by
      rw [mul_smul, ← hk, smul_smul, inv_mul_cancel₀ hσi, one_smul]
    exact ⟨L, (σ i)⁻¹ * k, fun h => hw0 i (by rw [hw', h, zero_smul]), hw'⟩
  have hAW : A = W (vs T τ 0) := range_eq T τ 0 (b3 0)
  have hσ0 : ∀ i, σ i ≠ 0 := by
    intro i0 hi0
    haveI := Fintype.ofFinite ι
    have hδ0 : e i0 ≠ 0 := fun h => by
      have := he2 i0 i0; rw [h, map_zero, Pi.single_eq_same] at this; exact zero_ne_one this
    obtain ⟨δ', d1, d2, d3⟩ := hξ
      (Finset.univ.filter fun L => ∃ i, σ i ≠ 0 ∧ ∃ k : ℝ, k ≠ 0 ∧ w i = k • u L) (vs T τ 0)
      (vs_sub T τ 0) (e i0) (by rw [← hAW]; exact he1 i0) hδ0 (by
        intro M hM
        obtain ⟨-, i, hi, k, hk, hwk⟩ := Finset.mem_filter.1 hM
        have h2 := he2 i0 i
        rw [hwk, dl_smul, Pi.single_eq_of_ne (show i ≠ i0 from fun h => hi (by rw [h]; exact hi0))] at h2
        exact (mul_eq_zero.1 h2).resolve_left hk)
    apply d3
    rw [hξA δ' (by rw [hAW]; exact d1)]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : σ i = 0
    · rw [hi, zero_mul]
    · obtain ⟨M, k, hk, hwk⟩ := hfac i hi
      rw [hwk, dl_smul, d2 M (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, k, hk, hwk⟩),
        mul_zero, mul_zero]
  choose M k hk hwk using fun i => hfac i (hσ0 i)
  have hsk : ∀ i, σ i * k i ≠ 0 := fun i => mul_ne_zero (hσ0 i) (hk i)
  set g : Fin r → ι × Bool := fun i => (M i, decide (0 < σ i * k i)) with hg
  have hray : ∀ i, |σ i * k i| • ray u (g i) = σ i • w i := by
    intro i
    rw [hwk i, smul_smul]
    unfold ray
    by_cases h : 0 < σ i * k i
    · simp only [hg, h, decide_true, if_true, abs_of_pos h]
    · have h' : σ i * k i < 0 := lt_of_le_of_ne (not_lt.1 h) (hsk i)
      simp only [hg, h, decide_false, abs_of_neg h']
      simp
  have hgood : Good u (Submodule.span ℝ (range fun i => ray u (g i))) η g :=
    ⟨rfl, fun i => |σ i * k i|, fun i => abs_pos.2 (hsk i), by
      rw [hη]; exact Finset.sum_congr rfl fun i _ => (hray i).symm⟩
  set F := Submodule.span ℝ (range fun i => ray u (g i)) with hF
  have hsep : ∀ δ ∈ A, (∀ v ∈ F, dl δ v = 0) → δ = 0 := by
    intro δ hδ h2
    refine huniq δ hδ fun i => ?_
    have h3 := h2 (ray u (g i)) (Submodule.subset_span ⟨i, rfl⟩)
    rw [dl_comm, ray_zero] at h3
    rw [hwk i, dl_smul]
    show _ * dl (u (g i).1) δ = 0
    rw [h3, mul_zero]
  have hFr : Module.finrank ℝ F = r := by
    apply le_antisymm
    · have := finrank_range_le_card (R := ℝ) fun i => ray u (g i)
      rwa [Fintype.card_fin] at this
    · have := fr_le A F hsep
      rwa [h0] at this
  have hηF : η ∈ F := by
    obtain ⟨-, t, -, ht⟩ := hgood
    rw [ht]
    exact F.sum_mem fun i _ => F.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨(F, η), ⟨hFr, hηF, Finset.univ.image M, ?_, vs T τ 0, vs_sub T τ 0, ?_, ?_⟩, g, hgood, ?_⟩
  · show F = _
    rw [hF, span_ray, Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
    rfl
  · rw [← hAW]; exact hω
  · rw [← hAW]; exact sep_symm A F hsep (h0.trans hFr.symm)
  · rintro ⟨i, s⟩ hs
    revert s
    refine Fin.cases (fun s hs => hopt0 s hs) (fun i s hs => ?_) i
    have hm := hopt i s hs
    refine ⟨hm.1, fun z hz => ?_⟩
    have h2 := hm.2 z hz
    rw [← hray i, dl_smul, dl_smul] at h2
    exact le_of_mul_le_mul_left h2 (abs_pos.2 (hsk i))

/-! ### Volume over one tuple of rays -/

lemma W_const {S : Finset (Space n)} {b : Space n} {a : ℝ} (h : ∀ s ∈ S, dl b s = a) :
    ∀ δ ∈ W S, dl b δ = 0 := by
  have : W S ≤ LinearMap.ker (dl b) := by
    unfold W
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show dl b (x - y) = 0
    rw [map_sub, h x (Finset.mem_coe.1 hx), h y (Finset.mem_coe.1 hy), sub_self]
  exact fun δ hδ => this hδ

lemma face_dir (V : Finset (Space n)) (hV : V.Nonempty) (b : Space n) : ∃ S ⊆ V,
    (∀ s ∈ S, s ∈ Ex (convexHull ℝ (V : Set (Space n))) b) ∧
    ∀ x ∈ Ex (convexHull ℝ (V : Set (Space n))) b, ∀ y ∈ Ex (convexHull ℝ (V : Set (Space n))) b,
      x - y ∈ W S := by
  classical
  set G := Ex (convexHull ℝ (V : Set (Space n))) b with hG
  have hh : ∀ x ∈ G, x ∈ convexHull ℝ ((V.filter fun s => s ∈ G : Finset (Space n)) : Set (Space n)) := by
    intro x hx
    obtain ⟨g, g1, g2, g3⟩ := (hull_mem hV one_pos x).1 (by rw [one_smul]; exact hx.1)
    have hle : ∀ s : V, dl b (s : Space n) ≤ dl b x := fun s =>
      hx.2 _ (subset_convexHull ℝ _ (Finset.mem_coe.2 s.2))
    have h1 : ∑ s, g s * (dl b x - dl b (s : Space n)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, g2, one_mul]
      nth_rewrite 1 [← g3]
      rw [map_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (g1 s) (sub_nonneg.2 (hle s))).1 h1
    have h3 : ∀ s : V, g s ≠ 0 → (s : Space n) ∈ G := fun s hs => by
      have h4 := (mul_eq_zero.1 (h2 s (Finset.mem_univ s))).resolve_left hs
      refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 s.2), fun z hz => ?_⟩
      have := hx.2 z hz
      linarith
    have h5 : ∑ s ∈ Finset.univ.filter (fun s => g s ≠ 0), g s • (s : Space n) = x := by
      rw [← g3]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
      have : g s = 0 := by by_contra h; exact hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [this, zero_smul]
    rw [← h5]
    refine (convex_convexHull ℝ _).sum_mem (fun s _ => g1 s) ?_ fun s hs => ?_
    · rw [Finset.sum_filter_ne_zero, g2]
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨s.2, h3 s (Finset.mem_filter.1 hs).2⟩))
  refine ⟨V.filter fun s => s ∈ G, Finset.filter_subset _ _, fun s hs => (Finset.mem_filter.1 hs).2,
    fun x hx y hy => ?_⟩
  unfold W
  rw [← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ (hh x hx))
    (convexHull_subset_affineSpan _ (hh y hy))

open Classical in
/-- a basis of the flat -/
noncomputable def bas (r : ℕ) (F : Submodule ℝ (Space n)) : Fin r → Space n :=
  if h : ∃ b : Fin r → Space n, LinearIndependent ℝ b ∧ Submodule.span ℝ (range b) = F then
    h.choose else 0

/-- the weight of a flat with a point -/
noncomputable def kap (r : ℕ) (V : Finset (Space n)) (ξ : Space n)
    (p : Submodule ℝ (Space n) × Space n) : ℝ :=
  (volume ((fun x i => dl (bas r p.1 i) x) '' Ex (convexHull ℝ (V : Set (Space n))) (ξ - p.2) :
    Set (Fin r → ℝ))).toReal / Real.sqrt (gr (bas r p.1))

open Classical in
lemma tuple_vol (hT : ∀ i, (T i).Nonempty) (hu : ∀ j, dl (u j) (u j) = 1) {ξ : Space n}
    (hξ : Gen u (T 0) ξ) (p : Submodule ℝ (Space n) × Space n) (hp : Module.finrank ℝ p.1 = r)
    (g : Fin r → ι × Bool) (hg : Good u p.1 p.2 g) :
    ∑ τ ∈ Finset.univ.filter (fun τ => Cell (ka T) (ww T) (cst T ξ) τ ∧ In T (bv u ξ p.2 g) τ),
      (volume (U (ka T) (ww T) τ 1)).toReal =
    kap r (T 0) ξ p * (Real.sqrt (gr fun i => ray u (g i)) *
      ∏ i, facetMass (convexHull ℝ (T i.succ : Set (Space n))) (ray u (g i))) := by
  have hli : LinearIndependent ℝ fun i => ray u (g i) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    show r = Module.finrank ℝ (Submodule.span ℝ (range fun i => ray u (g i)))
    rw [hg.1, hp]
  have hb : ∃ b : Fin r → Space n, LinearIndependent ℝ b ∧ Submodule.span ℝ (range b) = p.1 :=
    ⟨_, hli, hg.1⟩
  have hbas : LinearIndependent ℝ (bas r p.1) ∧ Submodule.span ℝ (range (bas r p.1)) = p.1 := by
    unfold bas; rw [dif_pos hb]; exact hb.choose_spec
  obtain ⟨hs, t, ht, hη⟩ := id hg
  set b := bv u ξ p.2 g with hbdef
  set G := Ex (convexHull ℝ (T 0 : Set (Space n))) (ξ - p.2) with hG
  set Fa' : Fin r → Set (Space n) := fun i =>
    Ex (convexHull ℝ (T i.succ : Set (Space n))) (ray u (g i)) with hFa
  have hset : (fun i => Ex (convexHull ℝ (T i : Set (Space n))) (b i)) =
      (Fin.cons G Fa' : Fin (r+1) → Set (Space n)) := by
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  have hc : ∀ i, IsCompact (convexHull ℝ (T i : Set (Space n))) := fun i =>
    (T i).finite_toSet.isCompact_convexHull ℝ
  choose lv hlv using fun i : Fin r =>
    Ex_level (convexHull ℝ (T i.succ : Set (Space n))) (ray u (g i))
  -- an affine section
  obtain ⟨q, hq, hqA⟩ : ∃ q : (Fin r → ℝ) → Space n, Continuous q ∧
      ∀ x ∈ G, q (fun i => dl (ray u (g i)) x) = x := by
    by_cases hne : G.Nonempty
    swap
    · exact ⟨fun _ => 0, continuous_const, fun x hx => absurd ⟨x, hx⟩ hne⟩
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨S, hS, hS1, hS2⟩ := face_dir (T 0) (hT 0) (ξ - p.2)
    obtain ⟨a, ha⟩ := Ex_level (convexHull ℝ (T 0 : Set (Space n))) (ξ - p.2)
    have hsep := gen_sep u hξ hS hg (W_const fun s hs => ha s (hS1 s hs))
    let L : W S →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi fun i => (dl (ray u (g i))).comp (W S).subtype
    have hL : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro δ hδ
      exact Subtype.ext (hsep δ.1 δ.2 fun i => congrFun hδ i)
    obtain ⟨J, hJ⟩ := LinearMap.exists_leftInverse_of_injective L hL
    have hcont : Continuous ((W S).subtype.comp J) :=
      ((W S).subtype.comp J).continuous_of_finiteDimensional
    refine ⟨fun h => x0 + (W S).subtype.comp J (h - fun i => dl (ray u (g i)) x0), ?_, ?_⟩
    · exact continuous_const.add (hcont.comp (continuous_id.sub continuous_const))
    · intro x hx
      have h1 : (fun i => dl (ray u (g i)) x) - (fun i => dl (ray u (g i)) x0) =
          L ⟨x - x0, hS2 x hx x0 hx0⟩ := by
        funext i
        show _ - _ = dl (ray u (g i)) (x - x0)
        rw [map_sub]
      show x0 + (W S).subtype (J ((fun i => dl (ray u (g i)) x) - fun i => dl (ray u (g i)) x0)) = x
      rw [h1]
      have h2 := LinearMap.congr_fun hJ ⟨x - x0, hS2 x hx x0 hx0⟩
      have h3 : J (L ⟨x - x0, hS2 x hx x0 hx0⟩) = ⟨x - x0, hS2 x hx x0 hx0⟩ := h2
      rw [h3]
      show x0 + (x - x0) = x
      abel
  rw [← face_vol_cells T hT ξ b (Fin.cons 1 t) (fun i => by
      refine Fin.cases one_pos (fun i => ht i) i) (fun x => by
      rw [Fin.sum_univ_succ]
      show dl ξ x = 1 * dl (ξ - p.2) x + ∑ i, t i * dl (ray u (g i)) x
      have : dl p.2 x = ∑ i, t i * dl (ray u (g i)) x := by
        nth_rewrite 1 [hη]
        rw [dl_sum]; exact Finset.sum_congr rfl fun i _ => dl_smul _ _ _
      rw [← this, dl_sub]; ring), hset,
    prod_vol G (Ex_compact (hc 0) _) Fa' (fun i => Ex_compact (hc i.succ) _) (fun i => ray u (g i))
      lv hlv (fun i => ray_unit u hu _) q hq hqA,
    covol (fun i => ray u (g i)) (bas r p.1) (hg.1.trans hbas.2.symm) hbas.1 G]
  have hm : ∀ i, (volume (prism (Fa' i) (ray u (g i)))).toReal =
      facetMass (convexHull ℝ (T i.succ : Set (Space n))) (ray u (g i)) := fun i =>
    (facetMass_eq _ _).symm
  simp only [hm]
  unfold kap
  ring

open Classical in
/-- the pairing with the class of a polytope is a combination of densities -/
lemma pairing [Fintype ι] (hn : 0 < n) (hT : ∀ i, (T i).Nonempty) (hu : ∀ j, dl (u j) (u j) = 1)
    (hne : ∀ L M : ι, (∃ c : ℝ, c • u L = u M) → L = M) {ξ : Space n} (hξ : Gen u (T 0) ξ)
    (hP : ∀ i : Fin r, Fac u (convexHull ℝ (T i.succ : Set (Space n))))
    (K : Finset (Submodule ℝ (Space n) × Space n)) (hKm : ∀ p ∈ KK u r (T 0) ξ, p ∈ K)
    (hKr : ∀ p ∈ K, Module.finrank ℝ p.1 = r) :
    scalarProduct (List.ofFn fun i => (((Fin.cons r fun _ => n - 1 : Fin (r+1) → ℕ) i,
      convexHull ℝ (T i : Set (Space n))) : Factor n)) =
    ∑ p ∈ K, kap r (T 0) ξ p *
      ∑ g : Fin r → ι × Bool, if Good u p.1 p.2 g then Real.sqrt (gr fun i => ray u (g i)) *
        ∏ i, facetMass (convexHull ℝ (T i.succ : Set (Space n))) (ray u (g i)) else 0 := by
  set G := Finset.univ.filter fun τ => Cell (ka T) (ww T) (cst T ξ) τ with hG
  have hR : ∀ p ∈ K, kap r (T 0) ξ p * (∑ g : Fin r → ι × Bool, if Good u p.1 p.2 g then
      Real.sqrt (gr fun i => ray u (g i)) *
        ∏ i, facetMass (convexHull ℝ (T i.succ : Set (Space n))) (ray u (g i)) else 0) =
      ∑ g : Fin r → ι × Bool, ∑ τ ∈ G, (volume (U (ka T) (ww T) τ 1)).toReal *
        if Good u p.1 p.2 g ∧ In T (bv u ξ p.2 g) τ then 1 else 0 := by
    intro p hp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : Good u p.1 p.2 g
    · rw [if_pos hg, ← tuple_vol T u hT hu hξ p (hKr p hp) g hg, ← Finset.filter_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : In T (bv u ξ p.2 g) τ
      · rw [if_pos h, if_pos ⟨hg, h⟩, mul_one]
      · rw [if_neg h, if_neg fun h' => h h'.2, mul_zero]
    · rw [if_neg hg, mul_zero]
      exact (Finset.sum_eq_zero fun τ _ => by rw [if_neg fun h => hg h.1, mul_zero]).symm
  rw [Finset.sum_congr rfl hR, ← Finset.sum_product', Finset.sum_comm]
  refine (sp_cells T hT _ (cst T ξ)).trans ?_
  have hGG : (Finset.univ.filter fun τ => by classical exact Cell (ka T) (ww T) (cst T ξ) τ) = G := by
    ext τ; simp only [hG, Finset.mem_filter]
  refine Finset.sum_congr (by convert hGG) fun τ hτ => ?_
  have hcell : Cell (ka T) (ww T) (cst T ξ) τ := by
    have := (Finset.mem_filter.1 hτ).2
    convert this
  rw [← Finset.mul_sum]
  by_cases hv : volume (U (ka T) (ww T) τ 1) = 0
  · rw [hv]; simp
  congr 1
  obtain ⟨b1, -, -, -⟩ := cell_basic T (cst T ξ) τ (by convert hcell) hv
  by_cases hty : ∀ i, Module.finrank ℝ (X (ka T) τ i) = (Fin.cons r fun _ => n - 1 : Fin (r+1) → ℕ) i
  · rw [if_pos hty]
    obtain ⟨p, hp, g, hg, hin⟩ := exist T u hn hξ hP τ (by convert hcell) hv
      ((b1 0).trans (hty 0)) fun i => (b1 i.succ).trans (hty i.succ)
    rw [Finset.sum_eq_single (p, g)]
    · exact (if_pos ⟨hg, hin⟩).symm
    · rintro ⟨p', g'⟩ hm hne2
      refine if_neg fun h => hne2 ?_
      have hp' := hKr p' (Finset.mem_product.1 hm).1
      obtain ⟨e1, e2, e3⟩ := uniq T u hn hu hne hξ (cst T ξ) τ (by convert hcell) hv hp' hp.1
        h.1 hg h.2 hin
      exact Prod.ext (Prod.ext e1 e2) e3
    · intro h
      exact absurd (Finset.mem_product.2 ⟨hKm p hp, Finset.mem_univ _⟩) h
  · rw [if_neg hty]
    refine (Finset.sum_eq_zero ?_).symm
    rintro ⟨p', g'⟩ hm
    refine if_neg fun h => hty ?_
    have hp' := hKr p' (Finset.mem_product.1 hm).1
    obtain ⟨-, k2, k3, -⟩ := key T u hn hu hξ (cst T ξ) τ (by convert hcell) hv hp' h.1 h.2
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (b1 0).symm.trans k3
    · refine (b1 i.succ).symm.trans ?_
      rw [k2 i, ker_finrank fun h0 => ?_]
      · rfl
      · have := ray_unit u hu (g' i); rw [h0, map_zero] at this; exact zero_ne_one this

/-! ### Lists of polytopes -/

open Classical in
noncomputable def density {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin l.length → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin l.length → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, l.get i (ray u (f i))
    else 0

open Classical in
lemma density_len [Fintype ι] (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ))
    (h : l.length = r) : density u F η l = ∑ g : Fin r → ι × Bool,
      if Good u F η g then Real.sqrt (gr fun i => ray u (g i)) *
        ∏ i, l.get (Fin.cast h.symm i) (ray u (g i)) else 0 := by
  subst h
  unfold density
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : Good u F η g
  · rw [if_pos hg]; exact if_pos hg
  · rw [if_neg hg]; exact if_neg hg

lemma empty_zero {m : ℕ} (f : Fin (m+1) → Factor n) (i : Fin (m+1)) (h : (f i).2 = ∅) :
    scalarProduct (List.ofFn f) = 0 := by
  rw [sp_eq, S_ofFn]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [rtv_ofFn, Set.univ_pi_eq_empty (i := i) (by rw [h, smul_set_empty])]
  simp

lemma pair_list [Fintype ι] (hn : 0 < n) (hu : ∀ j, dl (u j) (u j) = 1)
    (hne : ∀ L M : ι, (∃ c : ℝ, c • u L = u M) → L = M) (V : Finset (Space n)) (hV : V.Nonempty)
    {ξ : Space n} (hξ : Gen u V ξ) (l : List (Polytope n)) (hl : l.length = r)
    (hP : ∀ P ∈ l, Fac u P.val)
    (K : Finset (Submodule ℝ (Space n) × Space n)) (hKm : ∀ p ∈ KK u r V ξ, p ∈ K)
    (hKr : ∀ p ∈ K, Module.finrank ℝ p.1 = r) :
    scalarProduct (generatorFactors l ++ [(r, convexHull ℝ (V : Set (Space n)))]) =
      ∑ p ∈ K, kap r V ξ p *
        density u p.1 p.2 (l.map fun P => facetMass P.val) := by
  classical
  have hlm : (l.map fun P => facetMass P.val).length = r := by rw [List.length_map, hl]
  choose T hT using fun i : Fin r => (l.get (Fin.cast hl.symm i)).2
  have hperm : (generatorFactors l ++ [(r, convexHull ℝ (V : Set (Space n)))]).Perm
      ((r, convexHull ℝ (V : Set (Space n))) :: generatorFactors l) := List.perm_append_singleton _ _
  rw [A.sp_eq, A.S_perm hperm _ A.rtv_PI, ← A.sp_eq]
  set T' : Fin (r+1) → Finset (Space n) := Fin.cons V T with hT'
  have hlist : ((r, convexHull ℝ (V : Set (Space n))) :: generatorFactors l : List (Factor n)) =
      List.ofFn fun i => (((Fin.cons r fun _ => n - 1 : Fin (r+1) → ℕ) i,
        convexHull ℝ (T' i : Set (Space n))) : Factor n) := by
    rw [List.ofFn_succ]
    refine congrArg₂ List.cons rfl ?_
    unfold generatorFactors
    apply List.ext_getElem
    · rw [List.length_map, List.length_ofFn, hl]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_ofFn]
      refine Prod.ext rfl ?_
      exact (hT ⟨i, by rw [List.length_ofFn] at h2; exact h2⟩).symm
  rw [hlist]
  simp only [density_len u _ _ _ hlm]
  have hget : ∀ i : Fin r, (l.map fun P => facetMass P.val).get (Fin.cast hlm.symm i) =
      facetMass (convexHull ℝ (T i : Set (Space n))) := fun i => by
    rw [hT i, List.get_eq_getElem, List.getElem_map]
    rfl
  simp only [hget]
  by_cases hem : ∀ i, (T i).Nonempty
  · have hT0 : ∀ i, (T' i).Nonempty := fun i => by
      refine Fin.cases hV (fun i => hem i) i
    have hP' : ∀ i : Fin r, Fac u (convexHull ℝ (T' i.succ : Set (Space n))) := fun i => by
      show Fac u (convexHull ℝ (T i : Set (Space n)))
      rw [hT i]; exact hP _ (List.get_mem _ _)
    refine (pairing T' u hn hT0 hu hne hξ hP' K hKm hKr).trans ?_
    rfl
  · push Not at hem
    obtain ⟨i, hi⟩ := hem
    have h0 : convexHull ℝ (T i : Set (Space n)) = ∅ := by rw [hi]; simp
    rw [empty_zero _ i.succ h0]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    rw [Finset.sum_eq_zero fun g _ => ?_, mul_zero]
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      rw [h0]; unfold facetMass; simp
    · rfl

end Final

open scoped Classical in
lemma face_hull {n : ℕ} (V : Finset (Space n)) (hV : V.Nonempty) (b : Space n) :
    ∀ x ∈ Ex (convexHull ℝ (V : Set (Space n))) b, x ∈ convexHull ℝ
      ((V.filter fun s => s ∈ Ex (convexHull ℝ (V : Set (Space n))) b : Finset (Space n)) :
        Set (Space n)) := by
  classical
  set G := Ex (convexHull ℝ (V : Set (Space n))) b with hG
  intro x hx
  obtain ⟨g, g1, g2, g3⟩ := (hull_mem hV one_pos x).1 (by rw [one_smul]; exact hx.1)
  have hle : ∀ s : V, dl b (s : Space n) ≤ dl b x := fun s =>
    hx.2 _ (subset_convexHull ℝ _ (Finset.mem_coe.2 s.2))
  have h1 : ∑ s, g s * (dl b x - dl b (s : Space n)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, g2, one_mul]
    nth_rewrite 1 [← g3]
    rw [map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (g1 s) (sub_nonneg.2 (hle s))).1 h1
  have h3 : ∀ s : V, g s ≠ 0 → (s : Space n) ∈ G := fun s hs => by
    have h4 := (mul_eq_zero.1 (h2 s (Finset.mem_univ s))).resolve_left hs
    refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 s.2), fun z hz => ?_⟩
    have := hx.2 z hz
    linarith
  have h5 : ∑ s ∈ Finset.univ.filter (fun s => g s ≠ 0), g s • (s : Space n) = x := by
    rw [← g3]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
    have : g s = 0 := by by_contra h; exact hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [this, zero_smul]
  rw [← h5]
  refine (convex_convexHull ℝ _).sum_mem (fun s _ => g1 s) ?_ fun s hs => ?_
  · rw [Finset.sum_filter_ne_zero, g2]
  · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨s.2, h3 s (Finset.mem_filter.1 hs).2⟩))

section Detect
variable {r n : ℕ} {ι : Type} (u : ι → Space n)

lemma ev_ne (a b : ℝ) (hb : b ≠ 0) : ∀ᶠ s in 𝓝[≠] (0 : ℝ), a + s * b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [ha, zero_add]; exact mul_ne_zero hs hb
  · have hc : Tendsto (fun s : ℝ => a + s * b) (𝓝 0) (𝓝 a) := by
      have : Continuous fun s : ℝ => a + s * b := by fun_prop
      simpa using this.tendsto 0
    exact nhdsWithin_le_nhds (hc.eventually_ne ha)

lemma Gen_near [Finite ι] (V : Finset (Space n)) (ξ₀ : Space n) (N : Set (Space n)) (hN : N ∈ 𝓝 ξ₀) :
    ∃ ξ ∈ N, Gen u V ξ := by
  classical
  let I := {p : Finset ι × V.powerset // ∃ δ ∈ W p.2.1, δ ≠ 0 ∧ ∀ j ∈ p.1, dl (u j) δ = 0}
  choose d h1 h2 h3 using fun p : I => p.2
  obtain ⟨ζ, hζ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun p : I => dl (d p)) (fun p => ⟨d p, fun h => h2 p (dl_self_zero h)⟩)
  have e1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ p : I, dl (d p) ξ₀ + s * dl (d p) ζ ≠ 0 :=
    Filter.eventually_all.2 fun p => ev_ne _ _ (hζ p)
  have e2 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ξ₀ + s • ζ ∈ N := by
    have : Continuous fun s : ℝ => ξ₀ + s • ζ := by fun_prop
    have h := this.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact nhdsWithin_le_nhds (h hN)
  obtain ⟨s, hs1, hs2⟩ := (e1.and e2).exists
  refine ⟨_, hs2, fun A S hS δ hδ h0 hA => ?_⟩
  let p : I := ⟨(A, ⟨S, Finset.mem_powerset.2 hS⟩), δ, hδ, h0, hA⟩
  refine ⟨d p, h1 p, h3 p, ?_⟩
  rw [dl_comm, map_add, map_smul]; exact hs1 p

lemma Good_smul {F : Submodule ℝ (Space n)} {η : Space n} {c : ℝ} (hc : 0 < c) (g : Fin r → ι × Bool)
    (h : Good u F η g) : Good u F (c • η) g := by
  obtain ⟨h1, t, ht, h2⟩ := h
  refine ⟨h1, fun i => c * t i, fun i => mul_pos hc (ht i), ?_⟩
  rw [h2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

lemma span_lt (F : Submodule ℝ (Space n)) (hF : Module.finrank ℝ F = r) (g : Fin r → ι × Bool)
    (hg : Submodule.span ℝ (range fun i => ray u (g i)) = F) (i : Fin r) (η : Space n)
    (t : Fin r → ℝ) (hη : η = ∑ i, t i • ray u (g i)) (ht : t i = 0) :
    ∃ A : Set ι, Submodule.span ℝ (u '' A) < F ∧ η ∈ Submodule.span ℝ (u '' A) := by
  classical
  set s : Finset (Fin r) := Finset.univ.erase i with hs
  refine ⟨((s.image fun j => (g j).1 : Finset ι) : Set ι), ?_, ?_⟩
  · have hle : Submodule.span ℝ (u '' ((s.image fun j => (g j).1 : Finset ι) : Set ι)) ≤ F := by
      rw [← hg, span_ray, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
      exact Submodule.subset_span ⟨k, rfl⟩
    refine lt_of_le_of_ne hle fun h => ?_
    have h1 : Module.finrank ℝ (Submodule.span ℝ
        (((s.image fun j => u (g j).1 : Finset (Space n))) : Set (Space n))) ≤
        (s.image fun j => u (g j).1).card := finrank_span_finset_le_card _
    have h2 : u '' ((s.image fun j => (g j).1 : Finset ι) : Set ι) =
        ((s.image fun j => u (g j).1 : Finset (Space n)) : Set (Space n)) := by
      ext x; simp
    rw [← h2, h, hF] at h1
    have h3 := h1.trans Finset.card_image_le
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h3
    have := i.2
    omega
  · rw [hη]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, ht, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have h : u (g j).1 ∈ Submodule.span ℝ
          (u '' ((s.image fun j => (g j).1 : Finset ι) : Set ι)) :=
        Submodule.subset_span ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)), rfl⟩
      rcases ray_cases u (g j) with h1 | h1
      · rw [h1]; exact h
      · rw [h1]; exact Submodule.neg_mem _ h

/-- the set of cones over a generic point is locally constant -/
lemma loc [Finite ι] (F : Submodule ℝ (Space n)) (hF : Module.finrank ℝ F = r) (η₀ : Space n)
    (h0 : η₀ ∈ F)
    (hgen : ∀ A : Set ι, Submodule.span ℝ (u '' A) < F → η₀ ∉ Submodule.span ℝ (u '' A)) :
    ∀ᶠ η in 𝓝 η₀, η ∈ F → ∀ g : Fin r → ι × Bool, Good u F η g ↔ Good u F η₀ g := by
  have key : ∀ g : Fin r → ι × Bool, ∀ᶠ η in 𝓝 η₀, η ∈ F → (Good u F η g ↔ Good u F η₀ g) := by
    intro g
    by_cases hg : Submodule.span ℝ (range fun i => ray u (g i)) = F
    swap
    · exact Filter.Eventually.of_forall fun η _ =>
        ⟨fun h => absurd h.1 hg, fun h => absurd h.1 hg⟩
    have hli : LinearIndependent ℝ fun i => ray u (g i) := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      show r = Module.finrank ℝ (Submodule.span ℝ (range fun i => ray u (g i)))
      rw [hg, hF]
    obtain ⟨J, hJ⟩ := LinearMap.exists_leftInverse_of_injective
      (Fintype.linearCombination ℝ fun i => ray u (g i)) (by
        rw [LinearMap.ker_eq_bot']
        intro t ht
        rw [Fintype.linearCombination_apply] at ht
        funext i
        exact Fintype.linearIndependent_iff.1 hli t ht i)
    have hJ' : ∀ t : Fin r → ℝ, J (∑ i, t i • ray u (g i)) = t := fun t => by
      have := LinearMap.congr_fun hJ t
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply] at this
      exact this
    have hex : ∀ η ∈ F, η = ∑ i, J η i • ray u (g i) := by
      intro η hη
      rw [← hg] at hη
      obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hη
      rw [← ht, hJ']
    have hiff : ∀ η ∈ F, (Good u F η g ↔ ∀ i, 0 < J η i) := by
      intro η hη
      constructor
      · rintro ⟨-, t, ht, h⟩
        rw [h, hJ']; exact ht
      · intro h
        exact ⟨hg, J η, h, hex η hη⟩
    have hne : ∀ i, J η₀ i ≠ 0 := fun i hi => by
      obtain ⟨A, hA1, hA2⟩ := span_lt u F hF g hg i η₀ _ (hex η₀ h0) hi
      exact hgen A hA1 hA2
    have hcont : ∀ i, Continuous fun η => J η i := fun i =>
      (continuous_apply i).comp J.continuous_of_finiteDimensional
    have hs : ∀ᶠ η in 𝓝 η₀, ∀ i, (0 < J η i ↔ 0 < J η₀ i) := by
      refine Filter.eventually_all.2 fun i => ?_
      rcases lt_or_gt_of_ne (hne i) with h | h
      · filter_upwards [((hcont i).tendsto η₀).eventually (gt_mem_nhds h)] with η hη
        exact ⟨fun h' => absurd h' (not_lt.2 hη.le), fun h' => absurd h' (not_lt.2 h.le)⟩
      · filter_upwards [((hcont i).tendsto η₀).eventually (lt_mem_nhds h)] with η hη
        exact ⟨fun _ => h, fun _ => hη⟩
    filter_upwards [hs] with η hη hηF
    rw [hiff η hηF, hiff η₀ h0]
    exact forall_congr' hη
  have := Filter.eventually_all.2 key
  filter_upwards [this] with η hη hηF g using hη g hηF

/-- orthonormal families that separate a subspace -/
lemma orth : ∀ (d : ℕ) (M : Submodule ℝ (Space n)), Module.finrank ℝ M = d →
    ∃ m : ℕ, ∃ e : Fin m → Space n, (∀ i, e i ∈ M) ∧
      (∀ i j, dl (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ x ∈ M, (∀ i, dl x (e i) = 0) → x = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro M hM
    by_cases hb : M = ⊥
    · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x hx _ => by
        rw [hb] at hx; exact (Submodule.mem_bot ℝ).1 hx⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hpos : 0 < dl v v := by
      have h1 : 0 ≤ dl v v := by
        show 0 ≤ ∑ i, v i * v i
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      exact lt_of_le_of_ne h1 fun h => hv0 (dl_self_zero h.symm)
    set w := (Real.sqrt (dl v v))⁻¹ • v with hw
    have hwM : w ∈ M := M.smul_mem _ hv
    have hww : dl w w = 1 := by
      rw [hw, dl_smul, map_smul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le,
        inv_mul_cancel₀ hpos.ne']
    set M' := M ⊓ LinearMap.ker (dl w) with hM'
    have hlt : M' < M := lt_of_le_of_ne inf_le_left fun h => by
      have : w ∈ M' := h ▸ hwM
      have h2 : dl w w = 0 := this.2
      rw [hww] at h2; exact one_ne_zero h2
    obtain ⟨m, e, h1, h2, h3⟩ := ih _ (hM ▸ Submodule.finrank_lt_finrank_of_lt hlt) M' rfl
    refine ⟨m + 1, Fin.cons w e, fun i => ?_, fun i j => ?_, fun x hx h => ?_⟩
    · refine Fin.cases hwM (fun i => (h1 i).1) i
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hww
      · have : dl w (e j) = 0 := (h1 j).2
        simpa [(Fin.succ_ne_zero j).symm] using this
      · have : dl (e i) w = 0 := by rw [dl_comm]; exact (h1 i).2
        simpa using this
      · simpa using h2 i j
    · have h0 : dl x w = 0 := h 0
      exact h3 x ⟨hx, (dl_comm w x).trans h0⟩ fun i => h i.succ

/-- the orthogonal complement -/
def Pp (F : Submodule ℝ (Space n)) : Submodule ℝ (Space n) where
  carrier := {x | ∀ y ∈ F, dl x y = 0}
  zero_mem' := fun y _ => by rw [dl_comm, map_zero]
  add_mem' := fun {a b} ha hb y hy => by rw [dl_add, ha y hy, hb y hy, add_zero]
  smul_mem' := fun c a ha y hy => by rw [dl_smul, ha y hy, mul_zero]

open scoped Classical in
/-- a vertex below the maximum does not change the exposed face -/
lemma Ex_insert [DecidableEq (Space n)] (V : Finset (Space n)) (_hV : V.Nonempty) (v b : Space n) (s : Space n) (hs : s ∈ V)
    (h : dl b v < dl b s) :
    Ex (convexHull ℝ ((insert v V : Finset (Space n)) : Set (Space n))) b =
        Ex (convexHull ℝ (V : Set (Space n))) b := by
  have hsub : convexHull ℝ (V : Set (Space n)) ⊆
      convexHull ℝ ((insert v V : Finset (Space n)) : Set (Space n)) :=
    convexHull_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
  have hsV : s ∈ convexHull ℝ (V : Set (Space n)) := subset_convexHull ℝ _ (Finset.mem_coe.2 hs)
  ext x
  constructor
  · intro hx
    refine ⟨?_, fun z hz => hx.2 z (hsub hz)⟩
    have h1 := face_hull (insert v V) (Finset.insert_nonempty _ _) b x hx
    refine convexHull_mono ?_ h1
    intro y hy
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    rcases Finset.mem_insert.1 h2 with rfl | h2
    · exact absurd (h3.2 s (hsub hsV)) (not_le.2 h)
    · exact Finset.mem_coe.2 h2
  · intro hx
    refine ⟨hsub hx.1, fun z hz => ?_⟩
    have hle : ((insert v V : Finset (Space n)) : Set (Space n)) ⊆ {z | dl b z ≤ dl b x} := by
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact h.le.trans (hx.2 s hsV)
      · exact hx.2 z (subset_convexHull ℝ _ (Finset.mem_coe.2 hz))
    exact convexHull_min hle (convex_halfSpace_le (dl b).isLinear _) hz

lemma kap_nonneg (V : Finset (Space n)) (ξ : Space n) (p : Submodule ℝ (Space n) × Space n) :
    0 ≤ kap r V ξ p := div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)

lemma detect [Fintype ι] (hr : 0 < r) (hrn : r < n) (F₀ : Submodule ℝ (Space n))
    (hF₀ : Module.finrank ℝ F₀ = r) (A₀ : Finset ι) (hA₀ : F₀ = Submodule.span ℝ (u '' A₀))
    (hbas : ∃ b : Fin r → Space n, LinearIndependent ℝ b ∧ Submodule.span ℝ (range b) = F₀)
    (η₀ : Space n) (h0 : η₀ ∈ F₀)
    (hgen : ∀ A : Set ι, Submodule.span ℝ (u '' A) < F₀ → η₀ ∉ Submodule.span ℝ (u '' A))
    (D : Submodule ℝ (Space n) → Space n → ℝ)
    (hD : ∀ F η η', (∀ g : Fin r → ι × Bool, Good u F η g ↔ Good u F η' g) → D F η = D F η')
    (hpair : ∀ V : Finset (Space n), V.Nonempty → ∀ ξ, Gen u V ξ →
      ∀ K : Finset (Submodule ℝ (Space n) × Space n), (∀ p ∈ KK u r V ξ, p ∈ K) →
        (∀ p ∈ K, Module.finrank ℝ p.1 = r) → ∑ p ∈ K, kap r V ξ p * D p.1 p.2 = 0) :
    D F₀ η₀ = 0 := by
  classical
  -- a nearby point outside the other flats
  have hη0 : η₀ ≠ 0 := by
    intro h
    refine hgen ∅ ?_ (by rw [h]; exact Submodule.zero_mem _)
    rw [image_empty, Submodule.span_empty, bot_lt_iff_ne_bot]
    intro hb; rw [hb, finrank_bot] at hF₀; omega
  let I := {A : Finset ι // Module.finrank ℝ (Submodule.span ℝ (u '' (A : Set ι))) = r ∧
    Submodule.span ℝ (u '' (A : Set ι)) ≠ F₀}
  have hI : ∀ A : I, ∃ f : Space n →ₗ[ℝ] ℝ, (∀ x ∈ Submodule.span ℝ (u '' (A.1 : Set ι)), f x = 0) ∧
      ∃ x ∈ F₀, f x ≠ 0 := by
    intro A
    have hnle : ¬ F₀ ≤ Submodule.span ℝ (u '' (A.1 : Set ι)) := fun h =>
      A.2.2 (Submodule.eq_of_le_of_finrank_eq h (hF₀.trans A.2.1.symm)).symm
    obtain ⟨x, hx, hxn⟩ := Set.not_subset.1 hnle
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hxn
    exact ⟨f, fun y hy => hf' hy, x, hx, hf⟩
  choose f hf1 hf2 using hI
  obtain ⟨ζ, hζ⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun A : I => (f A).comp F₀.subtype) (fun A => by
      obtain ⟨x, hx, h⟩ := hf2 A; exact ⟨⟨x, hx⟩, h⟩)
  have hloc := loc u F₀ hF₀ η₀ h0 hgen
  obtain ⟨h, hhF, hh0, hhloc, hhf⟩ : ∃ h ∈ F₀, h ≠ 0 ∧
      (∀ᶠ η in 𝓝 h, η ∈ F₀ → ∀ g : Fin r → ι × Bool, Good u F₀ η g ↔ Good u F₀ η₀ g) ∧
      ∀ A : I, f A h ≠ 0 := by
    have hc : Continuous fun s : ℝ => η₀ + s • (ζ : Space n) := by fun_prop
    have ht := hc.tendsto 0
    simp only [zero_smul, add_zero] at ht
    have e1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ A : I, f A η₀ + s * f A ζ ≠ 0 :=
      Filter.eventually_all.2 fun A => ev_ne _ _ (hζ A)
    have e2 := nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ) (ht.eventually (eventually_eventually_nhds.2 hloc))
    have e3 := nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ) (ht.eventually_ne hη0)
    obtain ⟨s, ⟨s1, s2⟩, s3⟩ := ((e1.and e2).and e3).exists
    refine ⟨η₀ + s • (ζ : Space n), F₀.add_mem h0 (F₀.smul_mem _ ζ.2), s3, s2, fun A => ?_⟩
    rw [map_add, map_smul]; exact s1 A
  have hh : 0 < dl h h := by
    have h1 : 0 ≤ dl h h := by
      show 0 ≤ ∑ i, h i * h i
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (h i)
    exact lt_of_le_of_ne h1 fun h' => hh0 (dl_self_zero h'.symm)
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ η : Space n, ‖η - h‖ < ρ →
      (η ∈ F₀ → ∀ g : Fin r → ι × Bool, Good u F₀ η g ↔ Good u F₀ η₀ g) ∧
      ∀ A : I, f A η ≠ 0 := by
    have e1 : ∀ᶠ η in 𝓝 h, ∀ A : I, f A η ≠ 0 := Filter.eventually_all.2 fun A =>
      ((f A).continuous_of_finiteDimensional.tendsto h).eventually_ne (hhf A)
    obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 (hhloc.and e1)
    exact ⟨ρ, hρ, fun η hη => h1 (by rw [dist_eq_norm]; exact hη)⟩
  -- orthonormal families
  obtain ⟨a, e, he1, he2, he3⟩ := orth _ (F₀ ⊓ LinearMap.ker (dl h)) rfl
  obtain ⟨c, q, hq1, hq2, hq3⟩ := orth _ (Pp F₀) rfl
  have heh : ∀ i, dl h (e i) = 0 := fun i => (he1 i).2
  have hqF : ∀ i, ∀ y ∈ F₀, dl (q i) y = 0 := fun i => hq1 i
  have hc : 0 < c := by
    by_contra hc
    have hc0 : c = 0 := by omega
    subst hc0
    have := fr_le (⊤ : Submodule ℝ (Space n)) F₀ fun x _ hx => hq3 x hx fun i => i.elim0
    rw [finrank_top, Module.finrank_fin_fun, hF₀] at this
    omega
  let i₀ : Fin c := ⟨0, hc⟩
  have hexp : ∀ y ∈ F₀, y = (dl y h / dl h h) • h + ∑ i, dl y (e i) • e i := by
    intro y hy
    have h1 : y - ((dl y h / dl h h) • h + ∑ i, dl y (e i) • e i) = 0 := by
      refine he3 _ ⟨F₀.sub_mem hy (F₀.add_mem (F₀.smul_mem _ hhF)
        (F₀.sum_mem fun i _ => F₀.smul_mem _ (he1 i).1)), ?_⟩ fun j => ?_
      · show dl h (y - ((dl y h / dl h h) • h + ∑ i, dl y (e i) • e i)) = 0
        rw [map_sub, map_add, map_smul, map_sum, Finset.sum_eq_zero fun i _ => by
          rw [map_smul, heh, smul_zero], dl_comm h y, smul_eq_mul, div_mul_cancel₀ _ hh.ne']; ring
      · rw [dl_sub, dl_add, dl_smul, heh, dl_sum, Finset.sum_eq_single j]
        · rw [dl_smul, he2, if_pos rfl]; ring
        · intro i _ hi; rw [dl_smul, he2, if_neg hi, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    exact sub_eq_zero.1 h1
  have hsep : ∀ x, dl x h = 0 → (∀ i, dl x (e i) = 0) → (∀ i, dl x (q i) = 0) → x = 0 := by
    intro x h1 h2 h3
    refine hq3 x (fun y hy => ?_) h3
    rw [hexp y hy, map_add, map_smul, h1, map_sum, Finset.sum_eq_zero fun i _ => by
      rw [map_smul, h2, smul_zero]]
    simp
  have hfull : ∀ x, dl x h = 0 → x = ∑ i, dl x (e i) • e i + ∑ i, dl x (q i) • q i := by
    intro x h1
    refine sub_eq_zero.1 (hsep _ ?_ (fun j => ?_) fun j => ?_)
    · rw [dl_sub, h1, dl_add, dl_sum, dl_sum, Finset.sum_eq_zero fun i _ => by
        rw [dl_smul, dl_comm (e i) h, heh, mul_zero], Finset.sum_eq_zero fun i _ => by
        rw [dl_smul, hqF i h hhF, mul_zero]]; ring
    · rw [dl_sub, dl_add, dl_sum, dl_sum, Finset.sum_eq_single j, Finset.sum_eq_zero fun i _ => by
        rw [dl_smul, hqF i _ (he1 j).1, mul_zero]]
      · rw [dl_smul, he2, if_pos rfl]; ring
      · intro i _ hi; rw [dl_smul, he2, if_neg hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dl_sub, dl_add, dl_sum, dl_sum, Finset.sum_eq_zero fun i _ => by
        rw [dl_smul, dl_comm (e i) (q j), hqF j _ (he1 i).1, mul_zero], Finset.sum_eq_single j]
      · rw [dl_smul, hq2, if_pos rfl]; ring
      · intro i _ hi; rw [dl_smul, hq2, if_neg hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  set C : ℝ := ∑ i, ‖e i‖ + ∑ i, ‖q i‖ with hC
  have hC0 : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hbound : ∀ x M, dl x h = 0 → (∀ i, |dl x (e i)| ≤ M) → (∀ i, |dl x (q i)| ≤ M) →
      ‖x‖ ≤ C * M := by
    intro x M h1 h2 h3
    rw [hfull x h1, hC, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h2 i) (norm_nonneg _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h3 i) (norm_nonneg _)
  -- the two polytopes
  set ε : ℝ := ρ / (C * dl h h + 1) with hε
  have hden : 0 < C * dl h h + 1 := by positivity
  have hε0 : 0 < ε := div_pos hρ hden
  have hεC : C * (ε * dl h h) ≤ ρ := by
    have : C * (ε * dl h h) = ρ * (C * dl h h) / (C * dl h h + 1) := by rw [hε]; ring
    rw [this, div_le_iff₀ hden]
    nlinarith
  set v : Space n := (-ε) • h with hv
  have hbv : ∀ b, dl b v = -(ε * dl b h) := fun b => by rw [hv, map_smul, smul_eq_mul]; ring
  set V' : Finset (Space n) := (Finset.univ.image e ∪ Finset.univ.image fun i => -e i) ∪
    (Finset.univ.image q ∪ Finset.univ.image fun i => -q i) with hV'
  have me : ∀ i, e i ∈ V' := fun i => by simp [hV']
  have me' : ∀ i, -e i ∈ V' := fun i => by simp [hV']
  have mq : ∀ i, q i ∈ V' := fun i => by simp [hV']
  have mq' : ∀ i, -q i ∈ V' := fun i => by simp [hV']
  have mV : ∀ s ∈ V', (∃ i, s = e i) ∨ (∃ i, s = -e i) ∨ (∃ i, s = q i) ∨ ∃ i, s = -q i := by
    intro s hs
    simp only [hV', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
  have hV'n : V'.Nonempty := ⟨_, mq i₀⟩
  set V : Finset (Space n) := insert v V' with hV
  have hVn : V.Nonempty := Finset.insert_nonempty _ _
  have hVV : V' ⊆ V := Finset.subset_insert _ _
  -- the generic functional
  obtain ⟨ξ, ⟨hξ1, hξ2, hξ3⟩, hξ⟩ : ∃ ξ ∈ {ξ : Space n | ‖ξ - h‖ < ρ ∧ 0 < dl ξ (q i₀) ∧
      ∀ i, i ≠ i₀ → |dl ξ (q i)| < dl ξ (q i₀)}, Gen u V ξ := by
    set s₀ : ℝ := ρ / (2 * (‖q i₀‖ + 1)) with hs₀
    have hq0 : 0 ≤ ‖q i₀‖ := norm_nonneg _
    have hs₀0 : 0 < s₀ := by positivity
    refine Gen_near u V (h + s₀ • q i₀) _ (IsOpen.mem_nhds ?_ ⟨?_, ?_, fun i hi => ?_⟩)
    · have hcq : ∀ i, Continuous fun ξ : Space n => dl ξ (q i) := fun i => by
        have : (fun ξ : Space n => dl ξ (q i)) = dl (q i) := by funext ξ; exact dl_comm _ _
        rw [this]; exact (dl (q i)).continuous_of_finiteDimensional
      have o1 : IsOpen {ξ : Space n | ‖ξ - h‖ < ρ} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      have o2 : IsOpen {ξ : Space n | 0 < dl ξ (q i₀)} := isOpen_lt continuous_const (hcq i₀)
      have o3 : IsOpen {ξ : Space n | ∀ i, i ≠ i₀ → |dl ξ (q i)| < dl ξ (q i₀)} := by
        have e : {ξ : Space n | ∀ i, i ≠ i₀ → |dl ξ (q i)| < dl ξ (q i₀)} =
            ⋂ i, {ξ | i ≠ i₀ → |dl ξ (q i)| < dl ξ (q i₀)} := by
          ext ξ; simp only [Set.mem_iInter, Set.mem_setOf_eq]
        rw [e]
        refine isOpen_iInter_of_finite fun i => ?_
        by_cases hi : i = i₀
        · have e2 : {ξ : Space n | i ≠ i₀ → |dl ξ (q i)| < dl ξ (q i₀)} = Set.univ :=
            Set.eq_univ_of_forall fun ξ h' => absurd hi h'
          rw [e2]; exact isOpen_univ
        · have e2 : {ξ : Space n | i ≠ i₀ → |dl ξ (q i)| < dl ξ (q i₀)} =
              {ξ | |dl ξ (q i)| < dl ξ (q i₀)} :=
            Set.ext fun ξ => ⟨fun h' => h' hi, fun h' _ => h'⟩
          rw [e2]; exact isOpen_lt (hcq i).abs (hcq i₀)
      exact o1.inter (o2.inter o3)
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀0, hs₀, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith
    · rw [dl_add, dl_smul, hq2, if_pos rfl, dl_comm h, hqF i₀ h hhF]; linarith
    · rw [dl_add, dl_smul, hq2, if_neg (Ne.symm hi), dl_comm h, hqF i h hhF, dl_add, dl_smul, hq2,
        if_pos rfl, dl_comm h, hqF i₀ h hhF]
      simpa using hs₀0
  have hξ' : Gen u V' ξ := fun A S hS => hξ A S (hS.trans hVV)
  set K := (KK_finite (r := r) u V ξ).toFinset with hK
  have hKm : ∀ p, p ∈ K ↔ p ∈ KK u r V ξ := fun p => Set.Finite.mem_toFinset _
  have s1 := hpair V hVn ξ hξ K (fun p hp => (hKm p).2 hp) fun p hp => ((hKm p).1 hp).1
  have s2 := hpair V' hV'n ξ hξ' K (fun p hp => by
    obtain ⟨p1, p2, A, p3, S, p4, p5⟩ := hp
    exact (hKm p).2 ⟨p1, p2, A, p3, S, p4.trans hVV, p5⟩) fun p hp => ((hKm p).1 hp).1
  -- the basis of the flat
  have hb : LinearIndependent ℝ (bas r F₀) ∧ Submodule.span ℝ (range (bas r F₀)) = F₀ := by
    unfold bas; rw [dif_pos hbas]; exact hbas.choose_spec
  have hbF : ∀ i, bas r F₀ i ∈ F₀ := fun i => by
    have : bas r F₀ i ∈ Submodule.span ℝ (range (bas r F₀)) := Submodule.subset_span ⟨i, rfl⟩
    rwa [hb.2] at this
  -- the flat polytope has weight zero on the flat
  have hzero : ∀ η, kap r V' ξ (F₀, η) = 0 := by
    intro η
    obtain ⟨t, ht⟩ : ∃ t : Fin r → ℝ, ∑ i, t i • bas r F₀ i = h :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by rw [hb.2]; exact hhF)
    let φ : (Fin r → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ t
    have hφ : ∀ x : Space n, φ (fun i => dl (bas r F₀ i) x) = dl h x := fun x => by
      show Fintype.linearCombination ℝ t _ = _
      rw [Fintype.linearCombination_apply, ← ht, dl_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [dl_smul, smul_eq_mul, mul_comm]
    have hsub : ((fun x i => dl (bas r F₀ i) x) '' Ex (convexHull ℝ (V' : Set (Space n))) (ξ - η) :
        Set (Fin r → ℝ)) ⊆ (LinearMap.ker φ : Set (Fin r → ℝ)) := by
      rintro _ ⟨x, hx, rfl⟩
      show φ _ = 0
      rw [hφ]
      have hle : (V' : Set (Space n)) ⊆ (LinearMap.ker (dl h) : Set (Space n)) := by
        intro s hs
        show dl h s = 0
        rcases mV s (Finset.mem_coe.1 hs) with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact heh i
        · rw [map_neg, heh, neg_zero]
        · rw [dl_comm]; exact hqF i h hhF
        · rw [map_neg, dl_comm, hqF i h hhF, neg_zero]
      exact convexHull_min hle (LinearMap.ker (dl h)).convex hx.1
    have hker : LinearMap.ker φ ≠ ⊤ := by
      intro hk
      have h1 : φ (fun i => dl (bas r F₀ i) h) = 0 := by
        have : (fun i => dl (bas r F₀ i) h) ∈ LinearMap.ker φ := by rw [hk]; trivial
        exact this
      rw [hφ] at h1; exact hh.ne' h1
    have := measure_mono_null hsub (Measure.addHaar_submodule volume _ hker)
    unfold kap
    simp only [this, ENNReal.toReal_zero, zero_div]
  -- each difference is a multiple of the density at `h`
  have hterm : ∀ p ∈ K, kap r V ξ p * D p.1 p.2 - kap r V' ξ p * D p.1 p.2 =
      (if p.1 = F₀ then kap r V ξ p else 0) * D F₀ η₀ := by
    intro p hp
    obtain ⟨p1, p2, A, p3, -⟩ := (hKm p).1 hp
    set b := ξ - p.2 with hbdef
    by_cases hlt : ∃ s ∈ V', dl b v < dl b s
    · obtain ⟨s, hs, hs'⟩ := hlt
      have hE : Ex (convexHull ℝ (V : Set (Space n))) b = Ex (convexHull ℝ (V' : Set (Space n))) b := by
        have := Ex_insert V' hV'n v b s hs hs'
        rw [hV]
        exact this
      have hk : kap r V ξ p = kap r V' ξ p := by unfold kap; rw [← hbdef, hE]
      rw [hk, sub_self]
      split_ifs with hF
      · have : p = (F₀, p.2) := Prod.ext hF rfl
        rw [this, hzero, zero_mul]
      · rw [zero_mul]
    · push Not at hlt
      have hb1 : ∀ i, |dl b (e i)| ≤ dl b v := fun i => abs_le.2
        ⟨by have := hlt _ (me' i); rw [map_neg] at this; linarith, hlt _ (me i)⟩
      have hb2 : ∀ i, |dl b (q i)| ≤ dl b v := fun i => abs_le.2
        ⟨by have := hlt _ (mq' i); rw [map_neg] at this; linarith, hlt _ (mq i)⟩
      have hb0 : 0 ≤ dl b v := (abs_nonneg _).trans (hb2 i₀)
      set t : ℝ := -(dl b h) / dl h h with ht
      have htv : dl b v = ε * dl h h * t := by
        rw [hbv, ht]; field_simp
      have ht0 : 0 ≤ t := by
        rw [htv] at hb0
        exact nonneg_of_mul_nonneg_right hb0 (mul_pos hε0 hh)
      set x := b + t • h with hx
      have hx1 : dl x h = 0 := by
        rw [hx, dl_add, dl_smul, ht]; field_simp; ring
      have hx2 : ‖x‖ ≤ C * dl b v := by
        refine hbound x _ hx1 (fun i => ?_) fun i => ?_
        · rw [hx, dl_add, dl_smul, heh, mul_zero, add_zero]; exact hb1 i
        · rw [hx, dl_add, dl_smul, dl_comm h, hqF i h hhF, mul_zero, add_zero]; exact hb2 i
      have ht1 : 0 < 1 + t := by linarith
      set η' := (1 + t)⁻¹ • p.2 with hη'
      have hp2 : p.2 = (1 + t) • η' := by rw [hη', smul_smul, mul_inv_cancel₀ ht1.ne', one_smul]
      have hdiff : η' - h = (1 + t)⁻¹ • ((ξ - h) - x) := by
        have : (ξ - h) - x = p.2 - (1 + t) • h := by
          rw [hx, hbdef, add_smul, one_smul]; abel
        rw [this, smul_sub, smul_smul, inv_mul_cancel₀ ht1.ne', one_smul]
      have hnear : ‖η' - h‖ < ρ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht1), inv_mul_lt_iff₀ ht1]
        have h1 : ‖(ξ - h) - x‖ ≤ ‖ξ - h‖ + ‖x‖ := norm_sub_le _ _
        have h2 : C * dl b v ≤ ρ * t := by
          rw [htv]
          have : C * (ε * dl h h * t) = C * (ε * dl h h) * t := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hεC ht0
        nlinarith
      obtain ⟨n1, n2⟩ := hball η' hnear
      have hη'F : η' ∈ p.1 := p.1.smul_mem _ p2
      have hF : p.1 = F₀ := by
        by_contra hne
        refine n2 ⟨A, by rw [← p3]; exact ⟨p1, hne⟩⟩ (hf1 _ _ ?_)
        show η' ∈ Submodule.span ℝ (u '' (A : Set ι))
        rw [← p3]; exact hη'F
      have hDD : D p.1 p.2 = D F₀ η₀ := by
        rw [hF]
        refine hD _ _ _ fun g => ?_
        rw [← n1 (by rw [← hF]; exact hη'F) g]
        constructor
        · intro hg; exact Good_smul u (inv_pos.2 ht1) g hg
        · intro hg; rw [hp2]; exact Good_smul u ht1 g hg
      have hk0 : kap r V' ξ p = 0 := by
        have : p = (F₀, p.2) := Prod.ext hF rfl
        rw [this]; exact hzero _
      rw [hk0, if_pos hF, hDD]; ring
  have hsum : (∑ p ∈ K, if p.1 = F₀ then kap r V ξ p else 0) * D F₀ η₀ = 0 := by
    rw [Finset.sum_mul, ← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, s1, s2, sub_zero]
  refine (mul_eq_zero.1 hsum).resolve_left ?_
  -- one positive weight
  set η : Space n := ((dl ξ h + dl ξ (q i₀) / ε) / dl h h) • h +
    ∑ i, (dl ξ (e i) - dl ξ (q i₀)) • e i with hη
  have hηF : η ∈ F₀ := F₀.add_mem (F₀.smul_mem _ hhF)
    (F₀.sum_mem fun i _ => F₀.smul_mem _ (he1 i).1)
  have w1 : dl (ξ - η) h = -(dl ξ (q i₀) / ε) := by
    rw [dl_sub, hη, dl_add, dl_smul, dl_sum, Finset.sum_eq_zero fun i _ => by
      rw [dl_smul, dl_comm (e i) h, heh, mul_zero], div_mul_cancel₀ _ hh.ne']; ring
  have wv : dl (ξ - η) v = dl ξ (q i₀) := by rw [hbv, w1]; field_simp
  have we : ∀ j, dl (ξ - η) (e j) = dl ξ (q i₀) := fun j => by
    rw [dl_sub, hη, dl_add, dl_smul, heh, dl_sum, Finset.sum_eq_single j]
    · rw [dl_smul, he2, if_pos rfl]; ring
    · intro i _ hi; rw [dl_smul, he2, if_neg hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have wq : ∀ j, dl (ξ - η) (q j) = dl ξ (q j) := fun j => by
    rw [dl_sub, dl_comm η, hqF j η hηF, sub_zero]
  have hmax : ∀ s ∈ V, dl (ξ - η) s ≤ dl ξ (q i₀) := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact wv.le
    · rcases mV s hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (we i).le
      · rw [map_neg, we]; linarith
      · rw [wq]
        by_cases hi : i = i₀
        · rw [hi]
        · exact (le_abs_self _).trans (hξ3 i hi).le
      · rw [map_neg, wq]
        by_cases hi : i = i₀
        · rw [hi]; linarith
        · exact (neg_le_abs _).trans (hξ3 i hi).le
  set S : Finset (Space n) := insert v (insert (q i₀) (Finset.univ.image e)) with hS
  have hSV : S ⊆ V := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hVV (mq i₀)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
        exact hVV (me i)
  have hSc : ∀ s ∈ S, dl (ξ - η) s = dl ξ (q i₀) := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact wv
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact wq i₀
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
        exact we i
  have hSE : ∀ s ∈ S, s ∈ Ex (convexHull ℝ (V : Set (Space n))) (ξ - η) := by
    intro s hs
    refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 (hSV hs)), fun z hz => ?_⟩
    have hle : (V : Set (Space n)) ⊆ {z | dl (ξ - η) z ≤ dl (ξ - η) s} := fun z hz => by
      show dl (ξ - η) z ≤ dl (ξ - η) s
      rw [hSc s hs]; exact hmax z (Finset.mem_coe.1 hz)
    exact convexHull_min hle (convex_halfSpace_le (dl (ξ - η)).isLinear _) hz
  have hdW : ∀ s ∈ S, s - q i₀ ∈ W S := fun s hs =>
    vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hs)
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hsepW : ∀ x ∈ F₀, (∀ δ ∈ W S, dl x δ = 0) → x = 0 := by
    intro x hx h1
    have hxq : dl x (q i₀) = 0 := by rw [dl_comm]; exact hqF i₀ x hx
    have h2 : ∀ s ∈ S, dl x s = 0 := fun s hs => by
      have := h1 _ (hdW s hs)
      rwa [map_sub, hxq, sub_zero] at this
    have h3 : dl x h = 0 := by
      have := h2 v (Finset.mem_insert_self _ _)
      rw [hbv, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hε0.ne'
    rw [hexp x hx, h3, Finset.sum_eq_zero fun i _ => by
      rw [h2 (e i) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), zero_smul]]
    simp
  have hpK : ((F₀, η) : Submodule ℝ (Space n) × Space n) ∈ K :=
    (hKm _).2 ⟨hF₀, hηF, A₀, hA₀, S, hSV, W_const hSc, hsepW⟩
  have hposk : 0 < kap r V ξ (F₀, η) := by
    set G := Ex (convexHull ℝ (V : Set (Space n))) (ξ - η) with hG
    let L : Space n →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi fun i => dl (bas r F₀ i)
    have hLG : ((fun x i => dl (bas r F₀ i) x) '' G : Set (Fin r → ℝ)) = L '' G := rfl
    have hGc : Convex ℝ G := by
      intro x hx y hy s t hs ht hst
      refine ⟨convex_convexHull ℝ _ hx.1 hy.1 hs ht hst, fun z hz => ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hx.2 z hz) hs
      have h2 := mul_le_mul_of_nonneg_left (hy.2 z hz) ht
      have h3 : dl (ξ - η) z = s * dl (ξ - η) z + t * dl (ξ - η) z := by rw [← add_mul, hst, one_mul]
      linarith
    have htop : vectorSpan ℝ (L '' G) = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      set y : Space n := ∑ i, φ (Pi.single i 1) • bas r F₀ i with hy
      have hyφ : ∀ x, φ (L x) = dl y x := by
        intro x
        have h1 : L x = ∑ i, dl (bas r F₀ i) x • (Pi.single i (1:ℝ) : Fin r → ℝ) := by
          funext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; rfl
          · intro i _ hi; rw [Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, map_sum, hy, dl_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, dl_smul, smul_eq_mul, mul_comm]
      have hy0 : y = 0 := by
        refine hsepW y (F₀.sum_mem fun i _ => F₀.smul_mem _ (hbF i)) ?_
        have hle : W S ≤ LinearMap.ker (dl y) := by
          unfold W
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨s, hs, s', hs', rfl⟩
          show dl y (s - s') = 0
          rw [← hyφ, map_sub]
          exact hφ (vsub_mem_vectorSpan ℝ ⟨s, hSE s (Finset.mem_coe.1 hs), rfl⟩
            ⟨s', hSE s' (Finset.mem_coe.1 hs'), rfl⟩)
        exact fun δ hδ => hle hδ
      have h2 := Fintype.linearIndependent_iff.1 hb.1 _ hy0
      apply hφ0
      ext i
      simpa using h2 i
    have hGne : (L '' G).Nonempty := ⟨_, v, hSE v (Finset.mem_insert_self _ _), rfl⟩
    have hint : (interior (L '' G)).Nonempty := by
      rw [(hGc.linear_image L).interior_nonempty_iff_affineSpan_eq_top]
      exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hGne).2 htop
    have hpos : 0 < volume (L '' G) := Measure.measure_pos_of_nonempty_interior _ hint
    have hfin : volume (L '' G) ≠ ⊤ :=
      ((Ex_compact (V.finite_toSet.isCompact_convexHull ℝ) _).image
        L.continuous_of_finiteDimensional).measure_lt_top.ne
    unfold kap
    refine div_pos ?_ (Real.sqrt_pos.2 (lt_of_le_of_ne (gr_nonneg _) (gr_ne _ hb.1).symm))
    exact ENNReal.toReal_pos hpos.ne' hfin
  refine (lt_of_lt_of_le hposk ?_).ne'
  have := Finset.single_le_sum (f := fun p : Submodule ℝ (Space n) × Space n =>
    if p.1 = F₀ then kap r V ξ p else 0) (fun p _ => by
      show 0 ≤ if p.1 = F₀ then kap r V ξ p else 0
      split_ifs
      · exact kap_nonneg V ξ p
      · exact le_rfl) hpK
  simpa using this

end Detect
end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H3.B

open OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H3 OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H3.B OMA.S_arxiv_2504_16678 in
theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1.H3 := by
  intro n hn E hE u hu k x hx tail ht hpos hlt hz
  classical
  have hu1 : ∀ L, dl (u L) (u L) = 1 := fun L => (hu L).2
  have hu0 : ∀ L, u L ≠ 0 := fun L h => by
    have := hu1 L; rw [h, map_zero] at this; exact zero_ne_one this
  have hpar : ∀ L : E, ∀ v ∈ L.1, ∃ k : ℝ, v = k • u L := by
    intro L v hv
    have h0 : (⟨u L, (hu L).1⟩ : L.1) ≠ 0 := fun h => hu0 L (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 (hE.1 L.1 L.2) ⟨v, hv⟩
    exact ⟨r, (congrArg Subtype.val hr).symm⟩
  have hinj : ∀ L M : E, (∃ c : ℝ, c • u L = u M) → L = M := by
    rintro L M ⟨c, hc⟩
    apply Subtype.ext
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      obtain ⟨k, rfl⟩ := hpar M v hv
      rw [← hc]
      exact L.1.smul_mem _ (L.1.smul_mem _ (hu L).1)
    · rw [hE.1 L.1 L.2, hE.1 M.1 M.2]
  have hfac : ∀ P : Polytope n, supportedBy E P → Fac u P.val := by
    intro P hP v hv0 hv
    obtain ⟨L, hL, hvL⟩ := hP v ⟨hv0, hv⟩
    obtain ⟨k, hk⟩ := hpar ⟨L, hL⟩ v hvL
    exact ⟨⟨L, hL⟩, k, hk⟩
  have hterm : ∀ a ∈ x, ∀ P ∈ List.ofFn a.2 ++ tail, supportedBy E P := by
    intro a ha P hP
    rcases List.mem_append.1 hP with hP | hP
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hP
      exact hx a ha i
    · exact ht P hP
  have hlen : ∀ a : ℝ × (Fin k → Polytope n), (List.ofFn a.2 ++ tail).length = k + tail.length :=
    fun a => by rw [List.length_append, List.length_ofFn]
  unfold vanishesAfter at hz
  rw [if_pos hlt.le] at hz
  set D : Submodule ℝ (Space n) → Space n → ℝ := fun F η => (x.map fun a => a.1 * density u F η
    ((List.ofFn a.2 ++ tail).map fun P => facetMass P.val)).sum with hD
  have hDgood : ∀ F η η', (∀ g : Fin (k + tail.length) → E × Bool, Good u F η g ↔ Good u F η' g) →
      D F η = D F η' := by
    intro F η η' h
    simp only [hD]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    have hl : ((List.ofFn a.2 ++ tail).map fun P => facetMass P.val).length = k + tail.length := by
      rw [List.length_map, hlen]
    rw [density_len u _ _ _ hl, density_len u _ _ _ hl]
    simp only [h]
  have hpair : ∀ V : Finset (Space n), V.Nonempty → ∀ ξ, Gen u V ξ →
      ∀ K : Finset (Submodule ℝ (Space n) × Space n), (∀ p ∈ KK u (k + tail.length) V ξ, p ∈ K) →
        (∀ p ∈ K, Module.finrank ℝ p.1 = k + tail.length) →
          ∑ p ∈ K, kap (k + tail.length) V ξ p * D p.1 p.2 = 0 := by
    intro V hV ξ hξ K hK1 hK2
    have h0 := hz ⟨_, V, rfl⟩
    have h1 : (x.map fun a => a.1 * scalarProduct (generatorFactors (List.ofFn a.2 ++ tail) ++
        [(k + tail.length, convexHull ℝ (V : Set (Space n)))])) =
        x.map fun a => a.1 * ∑ p : K, kap (k + tail.length) V ξ p.1 *
            density u p.1.1 p.1.2 ((List.ofFn a.2 ++ tail).map fun P => facetMass P.val) :=
      List.map_congr_left fun a ha => by
        rw [pair_list u (by omega) hu1 hinj V hV hξ _ (hlen a)
          (fun P hP => hfac P (hterm a ha P hP)) K hK1 hK2]
        rw [Finset.sum_coe_sort K (fun p => kap (k + tail.length) V ξ p *
            density u p.1 p.2 ((List.ofFn a.2 ++ tail).map fun P => facetMass P.val))]
    have h2 : (x.map fun a => a.1 * scalarProduct (generatorFactors (List.ofFn a.2 ++ tail) ++
        [(k + tail.length, convexHull ℝ (V : Set (Space n)))])).sum = 0 := h0
    rw [h1, A.list_sum_comm] at h2
    rw [← Finset.sum_coe_sort K (fun p => kap (k + tail.length) V ξ p * D p.1 p.2)]
    exact h2
  intro F hF η hη hgen
  rw [List.length_map] at hF
  have hgoal : (x.map fun a => a.1 * density u F η
      (List.ofFn (fun i => facetMass (a.2 i).val) ++ tail.map fun P => facetMass P.val)).sum = 0 := by
    have e1 : (x.map fun a => a.1 * density u F η
        (List.ofFn (fun i => facetMass (a.2 i).val) ++ tail.map fun P => facetMass P.val)).sum =
        D F η := by
      simp only [hD]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [List.map_append, List.map_ofFn]
      rfl
    rw [e1]
    by_cases hsp : ∃ g : Fin (k + tail.length) → E × Bool,
        Submodule.span ℝ (Set.range fun i => ray u (g i)) = F
    · obtain ⟨g, hg⟩ := hsp
      refine detect u hpos hlt F hF (Finset.univ.image fun i => (g i).1) ?_ ⟨_, ?_, hg⟩ η hη hgen D
        hDgood hpair
      · rw [← hg, span_ray, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
        rfl
      · rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
        show k + tail.length = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => ray u (g i)))
        rw [hg, hF]
    · simp only [hD]
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
      have hl : ((List.ofFn a.2 ++ tail).map fun P => facetMass P.val).length = k + tail.length := by
        rw [List.length_map, hlen]
      rw [density_len u _ _ _ hl, Finset.sum_eq_zero fun g _ => if_neg fun h => hsp ⟨g, h.1⟩,
        mul_zero]
  have hgoal' : ((x.map fun a => (a.1, fun i => facetMass (a.2 i).val)).map fun a =>
      a.1 * density u F η (List.ofFn a.2 ++ tail.map fun P => facetMass P.val)).sum = 0 := by
    rw [List.map_map]; exact hgoal
  exact hgoal'
