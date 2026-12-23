import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H2

open Erdos100
open scoped EuclideanGeometry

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

theorem solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro A hsep p hp q hq hpq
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

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H2.solution
