import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- gap_le: copied from the proved line case of the parent tree

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

open scoped EuclideanGeometry

lemma gap_le {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

/-- The chord between two points of the arc. -/
lemma chord {p q : ℝ²} {a b r θ t s : ℝ} (hr : 0 < r) (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi)
    (p0 : p 0 = a + r * Real.cos (t + θ)) (p1 : p 1 = b + r * Real.sin (t + θ))
    (q0 : q 0 = a + r * Real.cos (s + θ)) (q1 : q 1 = b + r * Real.sin (s + θ)) :
    dist p q = 2 * r * Real.sin ((t - s) / 2) := by
  have hs : 0 ≤ Real.sin ((t - s) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [hsq, p0, p1, q0, q1]
  have h1 : Real.cos (t - s) = 1 - 2 * Real.sin ((t - s) / 2) ^ 2 := by
    have := Real.cos_two_mul ((t - s) / 2)
    rw [show 2 * ((t - s) / 2) = t - s by ring] at this
    linarith [Real.sin_sq_add_cos_sq ((t - s) / 2)]
  have h2 : Real.cos (t - s) = Real.cos (t + θ) * Real.cos (s + θ) + Real.sin (t + θ) * Real.sin (s + θ) := by
    rw [← Real.cos_sub]; ring_nf
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (t + θ) + r ^ 2 * Real.sin_sq_add_cos_sq (s + θ)
    + 2 * r ^ 2 * h2 - 2 * r ^ 2 * h1

/-- One-separated distinct values in an interval are few. -/
lemma count {S : Finset ℝ²} {f : ℝ² → ℝ} {lo hi : ℝ} (hlh : lo ≤ hi + 1)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ |f p - f q|)
    (hlo : ∀ p ∈ S, lo ≤ f p) (hhi : ∀ p ∈ S, f p ≤ hi) : (S.card : ℝ) ≤ hi - lo + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have hi' : Set.InjOn f S := by
    intro p hp q hq h
    by_contra hpq
    have := hinj p hp q hq hpq
    rw [h, sub_self, abs_zero] at this
    linarith
  rw [← Finset.card_image_of_injOn hi']
  have hne' := hne.image f
  have h := gap_le hne' (c := 1) (by
    intro s hs t ht hst
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact hinj p hp q hq (fun h => hst (by rw [h])))
  obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp ((S.image f).max'_mem hne')
  obtain ⟨q, hq, hq'⟩ := Finset.mem_image.mp ((S.image f).min'_mem hne')
  linarith [hhi p hp, hlo q hq]

/-- The numerical contradiction: the half chord is too short for the full chord. -/
lemma numeric {N r σ d : ℝ} (hN : 0 < N) (hr : 0 < r) (hrN : r ≤ N) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 101 / 200 * N) (hd1 : 989 / 1000 * N ≤ d)
    (key : r ^ 2 * d ^ 2 = 4 * r ^ 2 * σ ^ 2 - σ ^ 4) : False := by
  have hσ2 := pow_le_pow_left₀ hσ0 hσ1 2
  have hd2 := pow_le_pow_left₀ (by positivity) hd1 2
  have hr2 := pow_le_pow_left₀ hr.le hrN 2
  rw [mul_pow] at hσ2 hd2
  rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring] at key
  have hM : 0 < N ^ 2 := by positivity
  have hR : 0 < r ^ 2 := by positivity
  generalize N ^ 2 = M at *
  generalize r ^ 2 = R at *
  generalize σ ^ 2 = s at *
  generalize d ^ 2 = e at *
  have h4 : s ^ 2 = R * (4 * s - e) := by linarith
  have h5 : 0 ≤ 4 * s - e := nonneg_of_mul_nonneg_right (h4 ▸ sq_nonneg s) hR
  have e1 : s ^ 2 ≤ M * (4 * s - e) := h4 ▸ mul_le_mul_of_nonneg_right hr2 h5
  have e2 : 0 ≤ (10201 / 40000 * M - s) * (4 * M - s - 10201 / 40000 * M) :=
    mul_nonneg (by linarith) (by linarith)
  have e3 := mul_le_mul_of_nonneg_left hd2 hM.le
  have e4 := mul_pos hM hM
  linarith [show (10201 / 40000 * M - s) * (4 * M - s - 10201 / 40000 * M) =
      10201 / 10000 * (M * M) - (10201 / 40000) ^ 2 * (M * M) - 4 * (M * s) + s ^ 2 by ring,
    show M * (4 * s - e) = 4 * (M * s) - M * e by ring,
    show M * ((989 / 1000) ^ 2 * M) = (989 / 1000) ^ 2 * (M * M) by ring]

/-- Two endpoint counts on an arc. -/
lemma arc_false {A B : Finset ℝ²} (hsep : Erdos100.DistancesSeparated A) (hBA : B ⊆ A)
    {N D a b r θ : ℝ} (hN : 1000 ≤ N) (hr : 0 < r) (hrN : r ≤ N)
    (harc : ∀ p ∈ B, ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi ∧
        p 0 = a + r * Real.cos (t + θ) ∧ p 1 = b + r * Real.sin (t + θ))
    (hD : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (hDN : D < N - 1) (hB : 99 * N ≤ 100 * (B.card : ℝ)) :
    False := by
  classical
  choose! τ h0 hpi hx hy using harc
  have hne : B.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < B.card := by linarith
    exact_mod_cast this)
  obtain ⟨u, hu, humin⟩ := B.exists_min_image τ hne
  obtain ⟨v, hv, hvmax⟩ := B.exists_max_image τ hne
  have hch : ∀ p ∈ B, ∀ q ∈ B, τ q ≤ τ p → dist p q = 2 * r * Real.sin ((τ p - τ q) / 2) :=
    fun p hp q hq h => chord hr (h0 q hq) h (hpi p hp) (hx p hp) (hy p hp) (hx q hq) (hy q hq)
  have hτ : ∀ p ∈ B, ∀ q ∈ B, τ p = τ q → p = q := by
    intro p hp q hq h
    have := hch p hp q hq h.ge
    rw [h, sub_self, zero_div, Real.sin_zero, mul_zero] at this
    exact dist_eq_zero.mp this
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ Real.pi → 2 * r * Real.sin (x / 2) ≤ 2 * r * Real.sin (y / 2) := by
    intro x y h1 h2 h3
    exact mul_le_mul_of_nonneg_left
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith))
      (by linarith)
  have hsin : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ Real.pi → y ≤ Real.pi →
      2 * r * Real.sin (x / 2) = 2 * r * Real.sin (y / 2) → x = y := by
    intro x y h1 h2 h3 h4 h
    have h' := mul_left_cancel₀ (by positivity : (2 * r) ≠ 0) h
    have := Real.injOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ h'
    linarith
  have hiu : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ |dist p u - dist q u| := by
    intro p hp q hq hpq
    refine hsep p u q u (hBA hp) (hBA hu) (hBA hq) (hBA hu) (fun h => hpq (hτ p hp q hq ?_))
    rw [hch p hp u hu (humin p hp), hch q hq u hu (humin q hq)] at h
    have := hsin _ _ (sub_nonneg.mpr (humin p hp)) (sub_nonneg.mpr (humin q hq))
      (by linarith [hpi p hp, h0 u hu]) (by linarith [hpi q hq, h0 u hu]) h
    linarith
  have hiv : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ |dist v p - dist v q| := by
    intro p hp q hq hpq
    refine hsep v p v q (hBA hv) (hBA hp) (hBA hv) (hBA hq) (fun h => hpq (hτ p hp q hq ?_))
    rw [hch v hv p hp (hvmax p hp), hch v hv q hq (hvmax q hq)] at h
    have := hsin _ _ (sub_nonneg.mpr (hvmax p hp)) (sub_nonneg.mpr (hvmax q hq))
      (by linarith [hpi v hv, h0 p hp]) (by linarith [hpi v hv, h0 q hq]) h
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = τ v - τ u := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by linarith [humin v hv]
  have hTpi : T ≤ Real.pi := by linarith [hpi v hv, h0 u hu]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 2 * r * Real.sin (T / 2 / 2) := ⟨_, rfl⟩
  have hd : dist v u = 2 * r * Real.sin (T / 2) := by rw [hT]; exact hch v hv u hu (humin v hv)
  have hdD : dist v u ≤ D := hD v (hBA hv) u (hBA hu)
  have hσd : σ ≤ dist v u := by
    rw [hσ, hd]; exact hmono _ _ (by linarith) (by linarith) hTpi
  -- all points seen from u
  have c1 : (B.card : ℝ) ≤ dist v u - 0 + 1 :=
    count (f := fun p => dist p u) (by linarith [dist_nonneg (x := v) (y := u)]) hiu
      (fun p _ => dist_nonneg) (fun p hp => by
        show dist p u ≤ dist v u
        rw [hch p hp u hu (humin p hp), hd]
        exact hmono _ _ (sub_nonneg.mpr (humin p hp)) (by linarith [hvmax p hp]) hTpi)
  -- the far half from u and the far half from v
  have c2 : ((B.filter (fun p => T / 2 ≤ τ p - τ u)).card : ℝ) ≤ D - σ + 1 :=
    count (f := fun p => dist p u) (by linarith)
      (fun p hp q hq => hiu p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
      (fun p hp => by
        obtain ⟨hp, h⟩ := Finset.mem_filter.mp hp
        show σ ≤ dist p u
        rw [hch p hp u hu (humin p hp), hσ]
        exact hmono _ _ (by linarith) h (by linarith [hpi p hp, h0 u hu]))
      (fun p hp => hD p (hBA (Finset.mem_filter.mp hp).1) u (hBA hu))
  have c3 : ((B.filter (fun p => ¬ T / 2 ≤ τ p - τ u)).card : ℝ) ≤ D - σ + 1 :=
    count (f := fun p => dist v p) (by linarith)
      (fun p hp q hq => hiv p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
      (fun p hp => by
        obtain ⟨hp, h⟩ := Finset.mem_filter.mp hp
        show σ ≤ dist v p
        rw [hch v hv p hp (hvmax p hp), hσ]
        exact hmono _ _ (by linarith) (by linarith [not_le.mp h]) (by linarith [hpi v hv, h0 p hp]))
      (fun p hp => hD v (hBA hv) p (hBA (Finset.mem_filter.mp hp).1))
  have c4 : ((B.filter (fun p => T / 2 ≤ τ p - τ u)).card : ℝ) +
      (B.filter (fun p => ¬ T / 2 ≤ τ p - τ u)).card = B.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := B) (fun p => T / 2 ≤ τ p - τ u)
  have hσ1 : σ ≤ 101 / 200 * N := by linarith
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
  have hd1 : 989 / 1000 * N ≤ dist v u := by linarith
  -- d ^ 2 = 4 σ ^ 2 - σ ^ 4 / r ^ 2
  have key : r ^ 2 * dist v u ^ 2 = 4 * r ^ 2 * σ ^ 2 - σ ^ 4 := by
    have h := Real.sin_two_mul (T / 2 / 2)
    rw [show 2 * (T / 2 / 2) = T / 2 by ring] at h
    rw [hd, hσ, h]
    linear_combination (16 * r ^ 4 * Real.sin (T / 2 / 2) ^ 2) * Real.sin_sq_add_cos_sq (T / 2 / 2)
  exact numeric (by linarith) hr hrN hσ0 hσ1 hd1 key

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 1000] with n hn A hcard hsep hs
  obtain ⟨B, hBA, a, b, r, θ, hr, hrn, harc, hB⟩ := hs
  by_contra hlt
  exact OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.arc_false hsep hBA (N := n) (by exact_mod_cast hn) hr hrn harc
    (fun p hp q hq => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
    (not_le.mp hlt) (by exact_mod_cast hB)
