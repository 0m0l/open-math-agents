import OMAStatements.S_mo_222569
import Mathlib

namespace OMA.P_mo_222569

open Set Filter TopologicalSpace
open scoped Topology

private def face {ι : Type*} [Fintype ι] (A : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∀ i ∉ A, x i = 0}

private theorem face_closed {ι : Type*} [Fintype ι] (A : Finset ι) :
    IsClosed (face A) := by
  have h : face A = stdSimplex ℝ ι ∩ ⋂ i ∈ {i | i ∉ A}, {x | x i = 0} := by
    ext x
    simp [face]
  rw [h]
  exact (isClosed_stdSimplex ℝ ι).inter
    (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const)

private theorem face_convex {ι : Type*} [Fintype ι] (A : Finset ι) :
    Convex ℝ (face A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ ι hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  simp [Pi.add_apply, Pi.smul_apply, hx.2 i hi, hy.2 i hi]

private theorem small_weight {a b c : ℝ} (h : a < c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * a + t * b < c := by
  obtain ⟨u, hu, hmul⟩ := exists_pos_mul_lt (sub_pos.mpr h) |b - a|
  let t := min u (1 / 2 : ℝ)
  have ht : 0 < t := lt_min hu (by norm_num)
  refine ⟨t, ht, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (b - a)) ht.le
  have h₂ : |b - a| * t ≤ |b - a| * u :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
  linarith

private theorem mix_bound {ι : Type*} [Fintype ι] {A : Finset ι}
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (face A) f) {M : ℝ}
    (hM : ∀ z ∈ face A, f z ≤ M) {x y : ι → ℝ}
    (hx : x ∈ face A) (hy : y ∈ face A) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hxy : ∀ i, (1 - t) * x i ≤ y i) :
    f y ≤ (1 - t) * f x + t * M := by
  let z : ι → ℝ := fun i => (y i - (1 - t) * x i) / t
  have hz : z ∈ face A := by
    refine ⟨⟨fun i => div_nonneg (sub_nonneg.mpr (hxy i)) ht.le, ?_⟩, ?_⟩
    · change (∑ i, (y i - (1 - t) * x i) / t) = 1
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.1.2, hy.1.2]
      field_simp [ht.ne'] <;> ring
    · intro i hi
      simp [z, hx.2 i hi, hy.2 i hi]
  have hmix : (1 - t) • x + t • z = y := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z]
    field_simp [ht.ne'] <;> ring
  calc
    f y ≤ (1 - t) * f x + t * f z := by
      rw [← hmix]
      exact hf.2 hx hz (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel _ _)
    _ ≤ (1 - t) * f x + t * M :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM z hz) ht.le)

private theorem upper_on_face {ι : Type*} [Fintype ι] {A : Finset ι}
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (face A) f)
    {M : ℝ} (hM : ∀ z ∈ face A, f z ≤ M) :
    UpperSemicontinuousOn f (face A) := by
  intro x hx a ha
  obtain ⟨t, ht, ht₁, hta⟩ := small_weight (b := M) ha
  have hnear : ∀ᶠ y in 𝓝[face A] x, ∀ i, (1 - t) * x i ≤ y i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : 0 < x i
    · have hlt : (1 - t) * x i < x i := by nlinarith [mul_pos ht hi]
      have hc : Tendsto (fun y : ι → ℝ => y i) (𝓝[face A] x) (𝓝 (x i)) :=
        (continuous_apply i).continuousAt.continuousWithinAt
      exact (hc.eventually (eventually_gt_nhds hlt)).mono (fun _ h => h.le)
    · have hzero : x i = 0 := le_antisymm (le_of_not_gt hi) (hx.1.1 i)
      filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [hzero] using (hy : y ∈ face A).1.1 i
  filter_upwards [hnear, self_mem_nhdsWithin] with y hxy hy
  exact (mix_bound hf hM hx hy ht ht₁.le hxy).trans_lt hta

private theorem lower_in_face {ι : Type*} [Fintype ι] {A : Finset ι}
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (face A) f)
    {M : ℝ} (hM : ∀ z ∈ face A, f z ≤ M)
    {x : ι → ℝ} (hx : x ∈ face A) (hpos : ∀ i ∈ A, 0 < x i) :
    LowerSemicontinuousWithinAt f (face A) x := by
  intro a ha
  obtain ⟨t, ht, ht₁, hta⟩ := small_weight (b := M) ha
  have hnear : ∀ᶠ y in 𝓝[face A] x, ∀ i, (1 - t) * y i ≤ x i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i ∈ A
    · have hlt : (1 - t) * x i < x i := by nlinarith [mul_pos ht (hpos i hi)]
      have hc : Continuous (fun y : ι → ℝ => (1 - t) * y i) :=
        continuous_const.mul (continuous_apply i)
      have hc' : Tendsto (fun y : ι → ℝ => (1 - t) * y i) (𝓝[face A] x)
          (𝓝 ((1 - t) * x i)) := hc.continuousAt.continuousWithinAt
      exact (hc'.eventually (eventually_lt_nhds hlt)).mono (fun _ h => h.le)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp [hx.2 i hi, (hy : y ∈ face A).2 i hi]
  filter_upwards [hnear, self_mem_nhdsWithin] with y hyx hy
  by_contra! h
  have hb := mix_bound hf hM hy hx ht ht₁.le hyx
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht₁.le)]

private theorem extend_from_face {ι : Type*} [Fintype ι] {A : Finset ι}
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (face A) f)
    {M : ℝ} (hM : ∀ x ∈ face A, |f x| ≤ M) :
    ∃ h : C(ι → ℝ, ℝ), ∀ x ∈ face A, (∀ i ∈ A, 0 < x i) → h x = f x := by
  -- The closed epigraph supplies the lower semicontinuous boundary values.
  let E : Set ((ι → ℝ) × ℝ) := {p | p.1 ∈ face A ∧ f p.1 ≤ p.2}
  let column (x : ι → ℝ) : Set ℝ := {r | (x, r) ∈ closure E}
  let g (x : ι → ℝ) := sInf (column x)
  have below : ∀ p ∈ closure E, -M ≤ p.2 := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_snd)
    intro p hp
    exact ((abs_le.mp (hM p.1 hp.1)).1).trans hp.2
  have in_face : ∀ p ∈ closure E, p.1 ∈ face A :=
    closure_minimal (fun _ hp => hp.1) ((face_closed A).preimage continuous_fst)
  have nonempty_col {x : ι → ℝ} (hx : x ∈ face A) : (column x).Nonempty :=
    ⟨f x, subset_closure ⟨hx, le_rfl⟩⟩
  have bounded_col (x : ι → ℝ) : BddBelow (column x) :=
    ⟨-M, fun r hr => below (x, r) hr⟩
  have g_in {x : ι → ℝ} (hx : x ∈ face A) : (x, g x) ∈ closure E := by
    have hc : IsClosed (column x) :=
      isClosed_closure.preimage (continuous_const.prodMk continuous_id)
    exact hc.csInf_mem (nonempty_col hx) (bounded_col x)
  have g_le {x : ι → ℝ} (hx : x ∈ face A) : g x ≤ f x :=
    csInf_le (bounded_col x) (subset_closure ⟨hx, le_rfl⟩)
  have epi_eq : {p : (ι → ℝ) × ℝ | p.1 ∈ face A ∧ g p.1 ≤ p.2} = closure E := by
    ext p
    constructor
    · rintro ⟨hx, hr⟩
      let shift : ((ι → ℝ) × ℝ) → ((ι → ℝ) × ℝ) :=
        fun q => (q.1, q.2 + (p.2 - g p.1))
      have hs : Continuous shift :=
        continuous_fst.prodMk (continuous_snd.add continuous_const)
      have hm : MapsTo shift E E := by
        intro q hq
        exact ⟨hq.1, hq.2.trans (le_add_of_nonneg_right (sub_nonneg.mpr hr))⟩
      have hp := (hm.closure hs) (g_in hx)
      simpa [shift] using hp
    · intro hp
      exact ⟨in_face p hp, csInf_le (bounded_col p.1) hp⟩
  have hgconvex : ConvexOn ℝ (face A) g := by
    apply convexOn_of_convex_epigraph
    rw [epi_eq]
    exact hf.convex_epigraph.closure
  have hglower : LowerSemicontinuousOn g (face A) :=
    (lowerSemicontinuousOn_iff_isClosed_epigraph (face_closed A)).mpr
      (by rw [epi_eq]; exact isClosed_closure)
  have hgcont : ContinuousOn g (face A) :=
    continuousOn_iff_lower_upperSemicontinuousOn.mpr
      ⟨hglower, upper_on_face hgconvex
        (fun x hx => (g_le hx).trans (abs_le.mp (hM x hx)).2)⟩
  have hagree (x : ι → ℝ) (hx : x ∈ face A) (hpos : ∀ i ∈ A, 0 < x i) :
      g x = f x := by
    apply le_antisymm (g_le hx)
    by_contra! hlt
    obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
    have := mem_closure_iff_nhdsWithin_neBot.mp (g_in hx)
    have hmem : ∀ᶠ p in 𝓝[E] (x, g x), p ∈ E := self_mem_nhdsWithin
    have hfst : Tendsto Prod.fst (𝓝[E] (x, g x)) (𝓝[face A] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_fst.continuousAt.continuousWithinAt,
          hmem.mono fun _ hq => hq.1⟩
    have hsnd : Tendsto Prod.snd (𝓝[E] (x, g x)) (𝓝 (g x)) :=
      continuous_snd.continuousAt.continuousWithinAt
    have hflo := lower_in_face hf (fun y hy => (abs_le.mp (hM y hy)).2) hx hpos
    have he : ∀ᶠ p in 𝓝[E] (x, g x), False := by
      filter_upwards [hfst.eventually (hflo c hc₂),
        hsnd.eventually (eventually_lt_nhds hc₁), hmem] with p hp hp' hpE
      exact ((hp.trans_le (hpE : p ∈ E).2).trans hp').false
    obtain ⟨_, h⟩ := he.exists
    exact h
  let F : C(face A, ℝ) := ⟨fun x => g x.val, continuousOn_iff_continuous_domRestrict.mp hgcont⟩
  obtain ⟨h, hh⟩ := F.exists_restrict_eq (face_closed A)
  refine ⟨h, fun x hx hpos => ?_⟩
  calc
    h x = g x := congrArg (fun p : C(face A, ℝ) => p ⟨x, hx⟩) hh
    _ = f x := hagree x hx hpos

theorem approximation (D : ℕ) :
    ∃ g : ℕ → stdSimplex ℝ (Fin (D + 1)) → ℝ,
      ∀ f : (Fin (D + 1) → ℝ) → ℝ,
        ConvexOn ℝ (stdSimplex ℝ (Fin (D + 1))) f →
        (∃ M : ℝ, ∀ x ∈ stdSimplex ℝ (Fin (D + 1)), |f x| ≤ M) →
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n ≥ N, ∃ a : ℕ → ℝ,
            ∀ x : stdSimplex ℝ (Fin (D + 1)),
              |f x.val - ∑ j ∈ Finset.range n, a j * g j x| ≤ ε := by
  classical
  let ι := Fin (D + 1)
  let S := stdSimplex ℝ ι
  -- Positive coordinates determine the relative face containing a point.
  let label (x : S) : Finset ι := Finset.univ.filter (fun i => 0 < x.val i)
  obtain ⟨denseSeq, hdense⟩ := exists_dense_seq C(S, ℝ)
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (Finset ι → ℕ)
  refine ⟨fun n x => denseSeq (enumerate n (label x)) x, ?_⟩
  rintro f hf ⟨M, hM⟩ ε hε
  have hfaces (A : Finset ι) : ∃ h : C(S, ℝ),
      ∀ x : S, label x = A → h x = f x.val := by
    obtain ⟨h, hh⟩ := extend_from_face
      (hf.subset (fun _ h => h.1) (face_convex A)) (fun x hx => hM x hx.1)
    refine ⟨⟨fun x => h x.val, h.continuous.comp continuous_subtype_val⟩,
      fun x hx => ?_⟩
    have hlabel (i : ι) : i ∈ label x ↔ 0 < x.val i := by simp [label]
    apply hh x.val
    · refine ⟨x.property, fun i hi => ?_⟩
      exact le_antisymm (le_of_not_gt (fun h => hi (hx ▸ (hlabel i).mpr h)))
        (x.property.1 i)
    · intro i hi
      exact (hlabel i).mp (hx.symm ▸ hi)
  choose h hh using hfaces
  choose index hindex using (fun A : Finset ι => hdense.exists_dist_lt (h A) hε)
  obtain ⟨k, hk⟩ := henumerate index
  refine ⟨k + 1, fun n hn => ⟨fun j => if j = k then 1 else 0, ?_⟩⟩
  intro x
  have hkn : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hkn, if_true, hk]
  rw [← hh (label x) x rfl, ← Real.dist_eq]
  exact ((ContinuousMap.dist_apply_le_dist x).trans_lt (hindex (label x))).le

end OMA.P_mo_222569

theorem OMA.solution : type_of% @OMA.S_mo_222569.main := by
  exact OMA.P_mo_222569.approximation
