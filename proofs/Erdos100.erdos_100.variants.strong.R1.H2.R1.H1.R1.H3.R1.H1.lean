import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1_H1

open Erdos100
open scoped EuclideanGeometry

private lemma finset_separated_max_ge_card :
    ∀ (k : ℕ) (S : Finset ℝ), S.card = k →
      (∀ x ∈ S, (1 : ℝ) ≤ x) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ |x - y|) →
      ∀ hk : 0 < k, ∃ m ∈ S, (k : ℝ) ≤ m := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro S hcard hge1 hsep _
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hSne
    have hm_mem : m ∈ S := Finset.max'_mem S hSne
    cases k with
    | zero =>
      exact ⟨m, hm_mem, by simpa using hge1 m hm_mem⟩
    | succ k' =>
      let S' := S.erase m
      have hcard' : S'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hge1' : ∀ x ∈ S', (1 : ℝ) ≤ x := fun x hx => hge1 x (Finset.mem_of_mem_erase hx)
      have hsep' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → (1 : ℝ) ≤ |x - y| :=
        fun x hx y hy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨m', hm'_mem, hm'_ge⟩ := ih S' hcard' hge1' hsep' (Nat.succ_pos k')
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem
      have hm'_in : m' ∈ S := Finset.mem_of_mem_erase hm'_mem
      have hm'_le : m' ≤ m := Finset.le_max' S m' hm'_in
      have hdiff : (1 : ℝ) ≤ m - m' := by
        have habs := hsep m hm_mem m' hm'_in hm'_ne.symm
        rwa [abs_of_nonneg (sub_nonneg.mpr hm'_le)] at habs
      refine ⟨m, hm_mem, ?_⟩
      push_cast at hm'_ge ⊢
      linarith

private lemma ncard_distances_le_diam (A : Finset ℝ²)
    (hsep : Erdos100.DistancesSeparated A) :
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) ≤
      Metric.diam (A : Set ℝ²) := by
  classical
  let S : Set ℝ := { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }
  have hS_fin : S.Finite := by
    refine ((A.finite_toSet.prod A.finite_toSet).image (fun pq : ℝ² × ℝ² => dist pq.1 pq.2)).subset ?_
    rintro d ⟨p, hp, q, hq, _, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card S hS_fin]
  by_cases hne : hS_fin.toFinset.Nonempty
  · have hpos : 0 < hS_fin.toFinset.card := Finset.card_pos.mpr hne
    have hge1 : ∀ x ∈ hS_fin.toFinset, (1 : ℝ) ≤ x := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hx
      have hne0 : dist p q ≠ dist p p := by
        rw [dist_self]
        exact dist_ne_zero.mpr hpq
      have h1 := hsep p q p p hp hq hp hp hne0
      rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h1
      exact h1
    have hsepS : ∀ x ∈ hS_fin.toFinset, ∀ y ∈ hS_fin.toFinset, x ≠ y → (1 : ℝ) ≤ |x - y| := by
      intro x hx y hy hxy
      rw [Set.Finite.mem_toFinset] at hx hy
      obtain ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩ := hx
      obtain ⟨p₂, hp₂, q₂, hq₂, _, rfl⟩ := hy
      exact hsep p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hxy
    obtain ⟨m, hm_mem, hm_ge⟩ :=
      finset_separated_max_ge_card hS_fin.toFinset.card hS_fin.toFinset rfl hge1 hsepS hpos
    rw [Set.Finite.mem_toFinset] at hm_mem
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hm_mem
    exact le_trans hm_ge (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [Metric.diam_nonneg]

private lemma line_diam (A : Finset ℝ²)
    (hsep : Erdos100.DistancesSeparated A)
    (hcol : Collinear ℝ (A : Set ℝ²)) (hne : A.Nonempty) :
    (A.card : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²) := by
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p0 ∈ (A : Set ℝ²) from hp0)).mp hcol
  have hv' : ∀ p ∈ A, ∃ r : ℝ, p = r • v +ᵥ p0 := fun p hp => hv p (Finset.mem_coe.mpr hp)
  choose! r hr using hv'
  obtain ⟨pm, hpm, hmin⟩ := A.exists_min_image r ⟨p0, hp0⟩
  have hdist : ∀ p ∈ A, dist pm p = (r p - r pm) * ‖v‖ := by
    intro p hp
    have e1 := hr p hp
    have e2 := hr pm hpm
    calc dist pm p = dist (r pm • v +ᵥ p0) (r p • v +ᵥ p0) := by rw [← e1, ← e2]
      _ = (r p - r pm) * ‖v‖ := by
        rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmin p hp))]
  have hinj : Set.InjOn (fun p => dist pm p) (A : Set ℝ²) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : dist pm p = dist pm q := hpq
    rw [hdist p hp', hdist q hq'] at hpq'
    by_cases hv0 : v = 0
    · calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [hv0, smul_zero, smul_zero]
        _ = q := (hr q hq').symm
    · have h1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) hpq'
      have h2 : r p = r q := by linarith
      calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [h2]
        _ = q := (hr q hq').symm
  have hbd : ∀ p ∈ A, dist pm p ≤ Metric.diam (A : Set ℝ²) := fun p hp =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hpm)
      (Finset.mem_coe.mpr hp)
  have hinj2 : Set.InjOn (fun p => ⌊dist pm p⌋₊) (A : Set ℝ²) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : ⌊dist pm p⌋₊ = ⌊dist pm q⌋₊ := hpq
    apply hinj hp hq
    show dist pm p = dist pm q
    by_contra hneq
    have h1 := hsep pm p pm q hpm hp' hpm hq' hneq
    have h2 := Nat.floor_le (dist_nonneg (x := pm) (y := p))
    have h3 := Nat.floor_le (dist_nonneg (x := pm) (y := q))
    have h4 := Nat.lt_floor_add_one (dist pm p)
    have h5 := Nat.lt_floor_add_one (dist pm q)
    rw [hpq'] at h2 h4
    have h6 : |dist pm p - dist pm q| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hcard : A.card ≤ ⌊Metric.diam (A : Set ℝ²)⌋₊ + 1 := by
    rw [← Finset.card_image_of_injOn hinj2, ← Finset.card_range (⌊Metric.diam (A : Set ℝ²)⌋₊ + 1)]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (hbd p hp))
  have h7 : ((⌊Metric.diam (A : Set ℝ²)⌋₊ : ℕ) : ℝ) ≤ Metric.diam (A : Set ℝ²) :=
    Nat.floor_le Metric.diam_nonneg
  have h8 : (A.card : ℝ) ≤ (⌊Metric.diam (A : Set ℝ²)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private lemma dist_sq_eq_coords (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private noncomputable def cx (p q z : ℝ²) : ℝ :=
  (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1)

private noncomputable def cy (p q z : ℝ²) : ℝ :=
  (z 0 - p 0) * (-(q 1 - p 1)) + (z 1 - p 1) * (q 0 - p 0)

private lemma cx_sq_add_cy_sq (p q z : ℝ²) :
    cx p q z ^ 2 + cy p q z ^ 2 = dist p q ^ 2 * dist p z ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords p z]
  simp only [cx, cy]
  ring

private lemma cx_sub_sq_add_cy_sq (p q z : ℝ²) :
    (cx p q z - dist p q ^ 2) ^ 2 + cy p q z ^ 2 = dist p q ^ 2 * dist q z ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords q z]
  simp only [cx, cy]
  ring

private lemma cx_cy_diff_sq (p q z₁ z₂ : ℝ²) :
    (cx p q z₁ - cx p q z₂) ^ 2 + (cy p q z₁ - cy p q z₂) ^ 2 =
      dist p q ^ 2 * dist z₁ z₂ ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords z₁ z₂]
  simp only [cx, cy]
  ring

private lemma two_circle_fiber_card_le_two {p q : ℝ²} (hpq : p ≠ q)
    (B : Finset ℝ²) (r s : ℝ) :
    (B.filter (fun z => (dist p z, dist q z) = (r, s))).card ≤ 2 := by
  classical
  set F := B.filter (fun z => (dist p z, dist q z) = (r, s))
  have hdpos : 0 < dist p q ^ 2 := pow_pos (dist_pos.mpr hpq) 2
  have hinj : Set.InjOn (fun z : ℝ² => if 0 ≤ cy p q z then true else false) (F : Set ℝ²) := by
    intro z₁ hz₁ z₂ hz₂ hdec
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
    have hr₁ : dist p z₁ = r := (Prod.mk.inj h1).1
    have hs₁ : dist q z₁ = s := (Prod.mk.inj h1).2
    have hr₂ : dist p z₂ = r := (Prod.mk.inj h2).1
    have hs₂ : dist q z₂ = s := (Prod.mk.inj h2).2
    have ha₁ := cx_sq_add_cy_sq p q z₁
    have hb₁ := cx_sub_sq_add_cy_sq p q z₁
    have ha₂ := cx_sq_add_cy_sq p q z₂
    have hb₂ := cx_sub_sq_add_cy_sq p q z₂
    rw [hr₁] at ha₁
    rw [hs₁] at hb₁
    rw [hr₂] at ha₂
    rw [hs₂] at hb₂
    have hcx_eq : cx p q z₁ = cx p q z₂ := by
      have hsub1 : 2 * dist p q ^ 2 * cx p q z₁ - dist p q ^ 4 =
          dist p q ^ 2 * (r ^ 2 - s ^ 2) := by
        linarith
      have hsub2 : 2 * dist p q ^ 2 * cx p q z₂ - dist p q ^ 4 =
          dist p q ^ 2 * (r ^ 2 - s ^ 2) := by
        linarith
      have hmul : 2 * dist p q ^ 2 * (cx p q z₁ - cx p q z₂) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exfalso; linarith
      · linarith
    have hcy_sq : cy p q z₁ ^ 2 = cy p q z₂ ^ 2 := by
      rw [hcx_eq] at ha₁
      linarith
    have hcy_eq : cy p q z₁ = cy p q z₂ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcy_sq with hpos | hneg
      · exact hpos
      · by_cases h0 : 0 ≤ cy p q z₁
        · have h0' : 0 ≤ cy p q z₂ := by
            by_contra hlt
            simp [h0, hlt] at hdec
          linarith
        · have h0' : ¬ 0 ≤ cy p q z₂ := by
            intro hge
            simp [h0, hge] at hdec
          linarith
    have hdz := cx_cy_diff_sq p q z₁ z₂
    rw [hcx_eq, hcy_eq] at hdz
    have hdz0 : dist p q ^ 2 * dist z₁ z₂ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hdz0 with h0 | h0
    · exfalso; linarith
    · exact dist_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hcard : F.card ≤ (Finset.univ : Finset Bool).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  simpa using hcard

private lemma gap_le_max'_sub_min' {S : Finset ℝ} (hne : S.Nonempty)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (1 : ℝ) ≤ |s - t|) :
    (S.card : ℝ) - 1 ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (1 : ℝ) ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : (1 : ℝ) ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

private lemma kanold_two_circle (A : Finset ℝ²)
    (hsep : Erdos100.DistancesSeparated A) :
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    (A.card : ℝ) - 2 ≤
      2 * ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ) *
        (2 * dist p q + 1) := by
  classical
  intro p hp q hq hpq
  set D : Set ℝ := { d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }
  have hD_fin : D.Finite := by
    refine ((A.finite_toSet.prod A.finite_toSet).image (fun uv : ℝ² × ℝ² => dist uv.1 uv.2)).subset ?_
    rintro d ⟨u, hu, v, hv, _, rfl⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  set Df : Finset ℝ := hD_fin.toFinset
  have hD_card : D.ncard = Df.card := Set.ncard_eq_toFinset_card D hD_fin
  rw [hD_card]
  have hD_sep : ∀ x ∈ Df, ∀ y ∈ Df, x ≠ y → (1 : ℝ) ≤ |x - y| := by
    intro x hx y hy hxy
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨u₁, hu₁, v₁, hv₁, _, rfl⟩ := hx
    obtain ⟨u₂, hu₂, v₂, hv₂, _, rfl⟩ := hy
    exact hsep u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hxy
  set B : Finset ℝ² := (A.erase p).erase q
  have hq_erase : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hB_card : B.card = A.card - 2 := by
    rw [Finset.card_erase_of_mem hq_erase, Finset.card_erase_of_mem hp]
    omega
  have hA_ge2 : 2 ≤ A.card := by
    have := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
    omega
  have hB_cast : (B.card : ℝ) = (A.card : ℝ) - 2 := by
    rw [hB_card, Nat.cast_sub hA_ge2, Nat.cast_ofNat]
  rw [← hB_cast]
  set f : ℝ² → ℝ × ℝ := fun z => (dist p z, dist q z)
  set Pairs : Finset (ℝ × ℝ) := (Df ×ˢ Df).filter (fun rs => |rs.1 - rs.2| ≤ dist p q)
  have hf_mem : ∀ z ∈ B, f z ∈ Pairs := by
    intro z hz
    have hzq : z ≠ q := (Finset.mem_erase.mp hz).1
    have hzp : z ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzA : z ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hrD : dist p z ∈ Df := (Set.Finite.mem_toFinset hD_fin).mpr ⟨p, hp, z, hzA, hzp.symm, rfl⟩
    have hsD : dist q z ∈ Df := (Set.Finite.mem_toFinset hD_fin).mpr ⟨q, hq, z, hzA, hzq.symm, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrD, hsD⟩, ?_⟩
    rw [abs_le]
    constructor
    · linarith [dist_triangle q p z, dist_comm q p]
    · linarith [dist_triangle p q z]
  have hB_le_pairs : B.card ≤ 2 * Pairs.card := by
    calc B.card = ∑ rs ∈ Pairs, (B.filter (fun z => f z = rs)).card := by
          exact Finset.card_eq_sum_card_fiberwise (fun z hz => hf_mem z (Finset.mem_coe.mp hz))
      _ ≤ ∑ _rs ∈ Pairs, 2 := by
          apply Finset.sum_le_sum
          intro rs _
          exact two_circle_fiber_card_le_two hpq B rs.1 rs.2
      _ = 2 * Pairs.card := by simp [mul_comm]
  have hPairs_le : (Pairs.card : ℝ) ≤ (Df.card : ℝ) * (2 * dist p q + 1) := by
    have hPairs_sum : Pairs.card ≤ ∑ r ∈ Df, (Df.filter (fun s => |r - s| ≤ dist p q)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Df)
        (fun rs hrs => Finset.mem_coe.mpr
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hrs)).1).1)]
      apply Finset.sum_le_sum
      intro r _
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro rs hrs
        have hrs' := Finset.mem_filter.mp (Finset.mem_coe.mp hrs)
        have hp1 := Finset.mem_filter.mp hrs'.1
        have hp2 := Finset.mem_product.mp hp1.1
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp2.2, ?_⟩)
        rw [← hrs'.2]
        exact hp1.2
      · intro rs₁ hrs₁ rs₂ hrs₂ h2
        have h1_eq : rs₁.1 = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hrs₁)).2
        have h2_eq : rs₂.1 = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hrs₂)).2
        exact Prod.ext (h1_eq.trans h2_eq.symm) h2
    have hPairs_sum_R : (Pairs.card : ℝ) ≤
        ∑ r ∈ Df, ((Df.filter (fun s => |r - s| ≤ dist p q)).card : ℝ) := by
      have hcast : (Pairs.card : ℝ) ≤
          ((∑ r ∈ Df, (Df.filter (fun s => |r - s| ≤ dist p q)).card : ℕ) : ℝ) := by
        exact_mod_cast hPairs_sum
      simpa [Nat.cast_sum] using hcast
    calc (Pairs.card : ℝ)
        ≤ ∑ r ∈ Df, ((Df.filter (fun s => |r - s| ≤ dist p q)).card : ℝ) := hPairs_sum_R
      _ ≤ ∑ _r ∈ Df, (2 * dist p q + 1) := by
          apply Finset.sum_le_sum
          intro r _
          set Sr := Df.filter (fun s => |r - s| ≤ dist p q)
          by_cases hSne : Sr.Nonempty
          · have hSsep : ∀ s ∈ Sr, ∀ t ∈ Sr, s ≠ t → (1 : ℝ) ≤ |s - t| := fun s hs t ht =>
              hD_sep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
            have hgap := gap_le_max'_sub_min' hSne hSsep
            have hmax := (abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem Sr hSne)).2).1
            have hmin := (abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem Sr hSne)).2).2
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
            simp only [Finset.card_empty, Nat.cast_zero]
            linarith [dist_nonneg (x := p) (y := q)]
      _ = (Df.card : ℝ) * (2 * dist p q + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hB_cast_le : (B.card : ℝ) ≤ 2 * (Pairs.card : ℝ) := by exact_mod_cast hB_le_pairs
  linarith

private lemma one_le_diam_of_card_ge_two (B : Finset ℝ²)
    (hB2 : 2 ≤ B.card) (hBsep : Erdos100.DistancesSeparated B) :
    1 ≤ Metric.diam (B : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hne0 : dist p q ≠ dist p p := by
    rw [dist_self]
    exact dist_ne_zero.mpr hpq
  have h1 := hBsep p q p p hp hq hp hp hne0
  rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h1
  exact le_trans h1 (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
    (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq))

private lemma distancesSeparated_subset {B A : Finset ℝ²} (hBA : B ⊆ A)
    (hAsep : Erdos100.DistancesSeparated A) :
    Erdos100.DistancesSeparated B := by
  intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂
  exact hAsep p₁ q₁ p₂ q₂ (hBA hp₁) (hBA hq₁) (hBA hp₂) (hBA hq₂)

theorem solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro M hM A hA2 hAsep hAlt
  let S : Finset (Finset ℝ²) := A.powerset.filter (fun B' => 2 ≤ B'.card)
  have hAS : A ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hA2⟩
  have hSne : S.Nonempty := ⟨A, hAS⟩
  obtain ⟨B, hBS, hBmax⟩ :=
    S.exists_max_image (fun B' : Finset ℝ² => (B'.card : ℝ) / Metric.diam (B' : Set ℝ²)) hSne
  have hBmem := Finset.mem_filter.mp hBS
  have hBA : B ⊆ A := Finset.mem_powerset.mp hBmem.1
  have hB2 : 2 ≤ B.card := hBmem.2
  have hBsep : Erdos100.DistancesSeparated B := distancesSeparated_subset hBA hAsep
  have hBdiam1 : 1 ≤ Metric.diam (B : Set ℝ²) := one_le_diam_of_card_ge_two B hB2 hBsep
  have hAdiam1 : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam_of_card_ge_two A hA2 hAsep
  have hBdiam_pos : 0 < Metric.diam (B : Set ℝ²) := by linarith
  have hAdiam_pos : 0 < Metric.diam (A : Set ℝ²) := by linarith
  have hBratio : M < (B.card : ℝ) / Metric.diam (B : Set ℝ²) := by
    have h1 : M < (A.card : ℝ) / Metric.diam (A : Set ℝ²) := (lt_div_iff₀ hAdiam_pos).mpr hAlt
    have h2 : (A.card : ℝ) / Metric.diam (A : Set ℝ²) ≤ (B.card : ℝ) / Metric.diam (B : Set ℝ²) :=
      hBmax A hAS
    linarith
  have hBlt : M * Metric.diam (B : Set ℝ²) < (B.card : ℝ) := (lt_div_iff₀ hBdiam_pos).mp hBratio
  have hBncol : ¬ Collinear ℝ (B : Set ℝ²) := by
    intro hcol
    have hline := line_diam B hBsep hcol (Finset.card_pos.mp (by omega))
    nlinarith [hM, hBdiam1, hBlt, hline]
  have hBmax_sub : ∀ B' ⊆ B, 2 ≤ B'.card →
      (B'.card : ℝ) * Metric.diam (B : Set ℝ²) ≤ (B.card : ℝ) * Metric.diam (B' : Set ℝ²) := by
    intro B' hB'B hB'2
    have hB'A : B' ⊆ A := hB'B.trans hBA
    have hB'S : B' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'A, hB'2⟩
    have hB'sep : Erdos100.DistancesSeparated B' := distancesSeparated_subset hB'A hAsep
    have hB'diam1 : 1 ≤ Metric.diam (B' : Set ℝ²) := one_le_diam_of_card_ge_two B' hB'2 hB'sep
    have hB'diam_pos : 0 < Metric.diam (B' : Set ℝ²) := by linarith
    have hle := hBmax B' hB'S
    rw [div_le_div_iff₀ hB'diam_pos hBdiam_pos] at hle
    exact hle
  have hBmin_dist : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → M < 8 * dist p q := by
    intro p hp q hq hpq
    have hk_le : ({ d : ℝ | ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ d = dist u v }.ncard : ℝ) ≤
        Metric.diam (B : Set ℝ²) := ncard_distances_le_diam B hBsep
    have hkan := kanold_two_circle B hBsep p hp q hq hpq
    have h2d1_nonneg : 0 ≤ 2 * dist p q + 1 := by linarith [dist_nonneg (x := p) (y := q)]
    have hmul : 2 * ({ d : ℝ | ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ d = dist u v }.ncard : ℝ) *
        (2 * dist p q + 1) ≤ 2 * Metric.diam (B : Set ℝ²) * (2 * dist p q + 1) := by
      apply mul_le_mul_of_nonneg_right _ h2d1_nonneg
      linarith
    have hkan' : (B.card : ℝ) - 2 ≤ 4 * Metric.diam (B : Set ℝ²) * dist p q + 2 * Metric.diam (B : Set ℝ²) := by
      linarith
    have hlt_mul : M * Metric.diam (B : Set ℝ²) < 8 * Metric.diam (B : Set ℝ²) * dist p q := by
      nlinarith [hM, hBdiam1, hBlt, hkan']
    exact lt_of_mul_lt_mul_right (by linarith : M * Metric.diam (B : Set ℝ²) < (8 * dist p q) * Metric.diam (B : Set ℝ²)) hBdiam_pos.le
  exact ⟨B, hBA, hB2, hBsep, hBlt, hBncol, hBmax_sub, hBmin_dist, hBdiam1⟩

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1_H1.solution
