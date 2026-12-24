import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Diametral-endpoint sparsity and strict distance separation for
Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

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

lemma two_circle_fiber_card_le_two {p q : ℝ²} (hpq : p ≠ q)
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

lemma finset_strictly_gt1_max_gt_card :
    ∀ (k : ℕ) (S : Finset ℝ), S.card = k →
      (∀ x ∈ S, (1 : ℝ) < x) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ |x - y|) →
      ∀ hk : 0 < k, ∃ m ∈ S, (k : ℝ) < m := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro S hcard hgt1 hsep _
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hSne
    have hm_mem : m ∈ S := Finset.max'_mem S hSne
    cases k with
    | zero =>
      exact ⟨m, hm_mem, by simpa using hgt1 m hm_mem⟩
    | succ k' =>
      let S' := S.erase m
      have hcard' : S'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hgt1' : ∀ x ∈ S', (1 : ℝ) < x := fun x hx => hgt1 x (Finset.mem_of_mem_erase hx)
      have hsep' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → (1 : ℝ) ≤ |x - y| :=
        fun x hx y hy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨m', hm'_mem, hm'_gt⟩ := ih S' hcard' hgt1' hsep' (Nat.succ_pos k')
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem
      have hm'_in : m' ∈ S := Finset.mem_of_mem_erase hm'_mem
      have hm'_le : m' ≤ m := Finset.le_max' S m' hm'_in
      have hdiff : (1 : ℝ) ≤ m - m' := by
        have habs := hsep m hm_mem m' hm'_in hm'_ne.symm
        rwa [abs_of_nonneg (sub_nonneg.mpr hm'_le)] at habs
      refine ⟨m, hm_mem, ?_⟩
      push_cast at hm'_gt ⊢
      linarith

lemma same_floor_eq_dist {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {x₀ z₀ z : ℝ²} (hx₀ : x₀ ∈ A) (hz₀ : z₀ ∈ A) (hz : z ∈ A)
    (heq : Nat.floor (dist x₀ z) = Nat.floor (dist x₀ z₀)) :
    dist x₀ z = dist x₀ z₀ := by
  by_contra hneq
  have h1 := hsep x₀ z x₀ z₀ hx₀ hz hx₀ hz₀ hneq
  have h2 := Nat.floor_le (dist_nonneg (x := x₀) (y := z))
  have h3 := Nat.floor_le (dist_nonneg (x := x₀) (y := z₀))
  have h4 := Nat.lt_floor_add_one (dist x₀ z)
  have h5 := Nat.lt_floor_add_one (dist x₀ z₀)
  rw [heq] at h2 h4
  have h6 : |dist x₀ z - dist x₀ z₀| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

lemma same_comp_floor_eq_dist {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v z₀ z : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hz₀ : z₀ ∈ A) (hz : z ∈ A)
    (hle₀ : dist v z₀ ≤ dist u v) (hle : dist v z ≤ dist u v)
    (heq : Nat.floor (dist u v - dist v z) = Nat.floor (dist u v - dist v z₀)) :
    dist v z = dist v z₀ := by
  by_contra hneq
  have h1 := hsep v z v z₀ hv hz hv hz₀ hneq
  have h2 := Nat.floor_le (sub_nonneg.mpr hle)
  have h3 := Nat.floor_le (sub_nonneg.mpr hle₀)
  have h4 := Nat.lt_floor_add_one (dist u v - dist v z)
  have h5 := Nat.lt_floor_add_one (dist u v - dist v z₀)
  rw [heq] at h2 h4
  have h6 : |dist v z - dist v z₀| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

open Erdos100
open scoped EuclideanGeometry
open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  classical
  intro A hA2 hsep hunit
  have hgt1 : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 < dist p q := by
    intro p hp q hq hpq
    have hne0 : dist p q ≠ dist p p := by
      rw [dist_self]
      exact dist_ne_zero.mpr hpq
    have hge1 := hsep p q p p hp hq hp hp hne0
    rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hge1
    exact lt_of_le_of_ne hge1 (Ne.symm (hunit p hp q hq))
  have hk_diam : ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) <
      Metric.diam (A : Set ℝ²) := by
    let S : Set ℝ := { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }
    have hS_fin : S.Finite := by
      refine ((A.finite_toSet.prod A.finite_toSet).image (fun pq : ℝ² × ℝ² => dist pq.1 pq.2)).subset ?_
      rintro d ⟨p, hp, q, hq, _, rfl⟩
      exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
    rw [Set.ncard_eq_toFinset_card S hS_fin]
    obtain ⟨p₀, hp₀, q₀, hq₀, hp₀q₀⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hne : hS_fin.toFinset.Nonempty := by
      refine ⟨dist p₀ q₀, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨p₀, hp₀, q₀, hq₀, hp₀q₀, rfl⟩
    have hpos : 0 < hS_fin.toFinset.card := Finset.card_pos.mpr hne
    have hgt1S : ∀ x ∈ hS_fin.toFinset, (1 : ℝ) < x := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hx
      exact hgt1 p hp q hq hpq
    have hsepS : ∀ x ∈ hS_fin.toFinset, ∀ y ∈ hS_fin.toFinset, x ≠ y → (1 : ℝ) ≤ |x - y| := by
      intro x hx y hy hxy
      rw [Set.Finite.mem_toFinset] at hx hy
      obtain ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩ := hx
      obtain ⟨p₂, hp₂, q₂, hq₂, _, rfl⟩ := hy
      exact hsep p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hxy
    obtain ⟨m, hm_mem, hm_gt⟩ :=
      finset_strictly_gt1_max_gt_card hS_fin.toFinset.card hS_fin.toFinset rfl hgt1S hsepS hpos
    rw [Set.Finite.mem_toFinset] at hm_mem
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hm_mem
    exact lt_of_lt_of_le hm_gt (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
  refine ⟨hgt1, hk_diam, ?_⟩
  obtain ⟨p₀, hp₀, q₀, hq₀, hp₀q₀⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  set pairs : Finset (ℝ² × ℝ²) := A ×ˢ A
  have hpairs_ne : pairs.Nonempty := ⟨(p₀, q₀), Finset.mem_product.mpr ⟨hp₀, hq₀⟩⟩
  obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ :=
    Finset.exists_max_image pairs (fun pq : ℝ² × ℝ² => dist pq.1 pq.2) hpairs_ne
  have hu : u ∈ A := (Finset.mem_product.mp huv_mem).1
  have hv : v ∈ A := (Finset.mem_product.mp huv_mem).2
  have hle_uv : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ dist u v :=
    fun p hp q hq => huv_max (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
  have huv_ne : u ≠ v := by
    have h1 := hgt1 p₀ hp₀ q₀ hq₀ hp₀q₀
    have h2 := hle_uv p₀ hp₀ q₀ hq₀
    intro heq
    subst heq
    rw [dist_self] at h2
    linarith
  have hdiam_eq : dist u v = Metric.diam (A : Set ℝ²) := by
    apply le_antisymm
    · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hu hv
    · exact Metric.diam_le_of_forall_dist_le dist_nonneg hle_uv
  refine ⟨u, hu, v, hv, huv_ne, hdiam_eq, ?_, ?_⟩
  · intro r hr
    set F := A.filter (fun z => dist u z = r)
    let f : ℝ² → ℕ := fun z => Nat.floor (dist u v - dist v z)
    have hf_maps : ∀ z ∈ F, f z ∈ Finset.range (Nat.floor r + 1) := by
      intro z hz
      have hzA : z ∈ A := (Finset.mem_filter.mp hz).1
      have hzr : dist u z = r := (Finset.mem_filter.mp hz).2
      have htri : dist u v - dist v z ≤ r := by
        have := dist_triangle u z v
        rw [hzr, dist_comm z v] at this
        linarith
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono htri
    have hfib_le : ∀ b ∈ Finset.range (Nat.floor r + 1),
        (F.filter (fun z => f z = b)).card ≤ 2 := by
      intro b _
      set Fb := F.filter (fun z => f z = b)
      by_cases hne : Fb.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hz₀F : z₀ ∈ F := (Finset.mem_filter.mp hz₀).1
        have hz₀A : z₀ ∈ A := (Finset.mem_filter.mp hz₀F).1
        have hz₀b : f z₀ = b := (Finset.mem_filter.mp hz₀).2
        have hsub : Fb ⊆ A.filter (fun z => (dist u z, dist v z) = (r, dist v z₀)) := by
          intro z hz
          have hzF : z ∈ F := (Finset.mem_filter.mp hz).1
          have hzA : z ∈ A := (Finset.mem_filter.mp hzF).1
          have hzr : dist u z = r := (Finset.mem_filter.mp hzF).2
          have hzb : f z = b := (Finset.mem_filter.mp hz).2
          have hvz : dist v z = dist v z₀ :=
            same_comp_floor_eq_dist hsep hu hv hz₀A hzA
              (hle_uv v hv z₀ hz₀A) (hle_uv v hv z hzA) (by rw [← hz₀b] at hzb; exact hzb)
          exact Finset.mem_filter.mpr ⟨hzA, Prod.ext hzr hvz⟩
        exact le_trans (Finset.card_le_card hsub)
          (two_circle_fiber_card_le_two huv_ne A r (dist v z₀))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hfib := Finset.card_eq_sum_card_fiberwise (s := F)
      (t := Finset.range (Nat.floor r + 1)) (f := f) hf_maps
    calc F.card
        = ∑ b ∈ Finset.range (Nat.floor r + 1), (F.filter (fun z => f z = b)).card := hfib
      _ ≤ ∑ _b ∈ Finset.range (Nat.floor r + 1), 2 := Finset.sum_le_sum hfib_le
      _ = 2 * (Nat.floor r + 1) := by simp [mul_comm]
  · intro R hR
    set G := A.filter (fun z => dist u z ≤ R)
    let g : ℝ² → ℕ × ℕ := fun z => (Nat.floor (dist u z), Nat.floor (dist u v - dist v z))
    set T := Finset.range (Nat.floor R + 1) ×ˢ Finset.range (Nat.floor R + 1)
    have hg_maps : ∀ z ∈ G, g z ∈ T := by
      intro z hz
      have hzR : dist u z ≤ R := (Finset.mem_filter.mp hz).2
      have htri : dist u v - dist v z ≤ R := by
        have := dist_triangle u z v
        rw [dist_comm z v] at this
        linarith
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_mono hzR
      · rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_mono htri
    have hfib_le : ∀ ab ∈ T, (G.filter (fun z => g z = ab)).card ≤ 2 := by
      intro ab _
      set Gab := G.filter (fun z => g z = ab)
      by_cases hne : Gab.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hz₀G : z₀ ∈ G := (Finset.mem_filter.mp hz₀).1
        have hz₀A : z₀ ∈ A := (Finset.mem_filter.mp hz₀G).1
        have hz₀ab : g z₀ = ab := (Finset.mem_filter.mp hz₀).2
        have hsub : Gab ⊆ A.filter (fun z => (dist u z, dist v z) = (dist u z₀, dist v z₀)) := by
          intro z hz
          have hzG : z ∈ G := (Finset.mem_filter.mp hz).1
          have hzA : z ∈ A := (Finset.mem_filter.mp hzG).1
          have hzab : g z = ab := (Finset.mem_filter.mp hz).2
          have hpair : g z = g z₀ := hzab.trans hz₀ab.symm
          have h1 : (g z).1 = (g z₀).1 := congrArg Prod.fst hpair
          have h2 : (g z).2 = (g z₀).2 := congrArg Prod.snd hpair
          have huz : dist u z = dist u z₀ := same_floor_eq_dist hsep hu hz₀A hzA h1
          have hvz : dist v z = dist v z₀ :=
            same_comp_floor_eq_dist hsep hu hv hz₀A hzA
              (hle_uv v hv z₀ hz₀A) (hle_uv v hv z hzA) h2
          exact Finset.mem_filter.mpr ⟨hzA, Prod.ext huz hvz⟩
        exact le_trans (Finset.card_le_card hsub)
          (two_circle_fiber_card_le_two huv_ne A (dist u z₀) (dist v z₀))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hfib := Finset.card_eq_sum_card_fiberwise (s := G) (t := T) (f := g) hg_maps
    calc G.card
        = ∑ ab ∈ T, (G.filter (fun z => g z = ab)).card := hfib
      _ ≤ ∑ _ab ∈ T, 2 := Finset.sum_le_sum hfib_le
      _ = 2 * (Nat.floor R + 1) ^ 2 := by
          simp [T, Finset.card_product, sq, mul_comm]
