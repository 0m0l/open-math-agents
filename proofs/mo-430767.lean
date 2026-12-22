import OMAStatements.S_mo_430767
import Mathlib

namespace MO430767

open Set

noncomputable def pu (u x : ℝ) : ℝ :=
  min (3*(1/2+u)*x) (max ((1/2+u) - 6*u*(x - 1/3)) ((1/2-u) + 3*(1/2+u)*(x - 2/3)))

lemma pu_cont (u : ℝ) : Continuous (pu u) := by unfold pu; fun_prop

lemma pu_zero (u : ℝ) (hu : 0 < u) : pu u 0 = 0 := by
  unfold pu
  simp only [mul_zero]
  exact min_eq_left (le_max_of_le_left (by nlinarith))

lemma pu_one (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) : pu u 1 = 1 := by
  unfold pu
  have h1 : max ((1/2+u) - 6*u*(1 - 1/3)) ((1/2-u) + 3*(1/2+u)*(1 - 2/3)) = 1 := by
    rw [max_eq_right (by nlinarith)]; ring
  rw [h1]; apply min_eq_right; nlinarith

lemma pu_lt_one (u x : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hx : 0 ≤ x) (hx1 : x < 1) :
    pu u x < 1 := by
  unfold pu
  rcases le_or_gt x (1/3) with h | h
  · exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
  · refine lt_of_le_of_lt (min_le_right _ _) (max_lt (by nlinarith) (by nlinarith))

lemma pu_ge (u x : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hx : 1/3 ≤ x) (hx1 : x ≤ 1) :
    1/2 - u ≤ pu u x := by
  unfold pu
  apply le_min (by nlinarith)
  rcases le_or_gt x (2/3) with h | h
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

lemma pu_le (u x : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hx : 0 ≤ x) (hx1 : x ≤ 2/3) :
    pu u x ≤ 1/2 + u := by
  unfold pu
  rcases le_or_gt x (1/3) with h | h
  · exact le_trans (min_le_left _ _) (by nlinarith)
  · exact le_trans (min_le_right _ _) (max_le (by nlinarith) (by nlinarith))

lemma pu_pos (u x : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < pu u x := by
  unfold pu
  apply lt_min (by nlinarith)
  rcases le_or_gt x (2/3) with h | h
  · exact lt_max_of_lt_left (by nlinarith)
  · exact lt_max_of_lt_right (by nlinarith)

lemma pu_nonneg (u x : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ pu u x := by
  rcases hx.lt_or_eq with h | h
  · exact (pu_pos u x hu hu' h hx1).le
  · subst h; rw [pu_zero u hu]

lemma pu_le_one (u x : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    pu u x ≤ 1 := by
  rcases hx1.lt_or_eq with h | h
  · exact (pu_lt_one u x hu hu' hx h).le
  · subst h; rw [pu_one u hu hu']

lemma pu_third (u : ℝ) (hu : 0 < u) : pu u (1/3) = 1/2 + u := by
  unfold pu
  rw [max_eq_left (by nlinarith)]
  rw [min_eq_left (by nlinarith)]; ring

lemma pu_twothird (u : ℝ) (hu : 0 < u) : pu u (2/3) = 1/2 - u := by
  unfold pu
  rw [max_eq_left (by nlinarith), min_eq_right (by nlinarith)]; ring

lemma pu_mid (u x : ℝ) (hu : 0 < u) (hx : 1/3 ≤ x) (hx1 : x ≤ 2/3) :
    pu u x = (1/2+u) - 6*u*(x - 1/3) := by
  unfold pu
  rw [max_eq_left (by nlinarith), min_eq_right (by nlinarith)]

lemma pu_small (u x : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hx : 0 ≤ x) (hx1 : x ≤ 1/12) :
    pu u x ≤ 3/16 := by
  unfold pu
  exact le_trans (min_le_left _ _) (by nlinarith)

lemma uniq_u (u v : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4) (hv : 0 < v) (hv' : v ≤ 1/4)
    (s : ℝ → ℝ) (hs : ContinuousOn s (Icc (1/12) 1))
    (hs01 : ∀ t ∈ Icc (1/12:ℝ) 1, s t ∈ Icc (0:ℝ) 1)
    (heq : ∀ t ∈ Icc (1/12:ℝ) 1, pu u (s t) = pu v t) : u = v := by
  have m1 : (1:ℝ) ∈ Icc (1/12:ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have m0 : (1/12:ℝ) ∈ Icc (1/12:ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have m3 : (1/3:ℝ) ∈ Icc (1/12:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m23 : (2/3:ℝ) ∈ Icc (1/12:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases lt_trichotomy u v with h | h | h
  · exfalso
    -- s(1/3) > 2/3 and s(2/3) < 1/3
    have a1 : 2/3 < s (1/3) := by
      by_contra hc; push Not at hc
      have := pu_le u (s (1/3)) hu hu' (hs01 _ m3).1 hc
      rw [heq _ m3, pu_third v hv] at this; linarith
    have a2 : s (2/3) < 1/3 := by
      by_contra hc; push Not at hc
      have := pu_ge u (s (2/3)) hu hu' hc (hs01 _ m23).2
      rw [heq _ m23, pu_twothird v hv] at this; linarith
    have hs' : ContinuousOn s (Icc (1/3) (2/3)) := hs.mono (Icc_subset_Icc (by norm_num) (by norm_num))
    obtain ⟨τ1, hτ1, hsτ1⟩ := intermediate_value_Icc' (by norm_num : (1/3:ℝ) ≤ 2/3) hs'
      ⟨a2.le.trans (by norm_num), a1.le⟩
    have hs'' : ContinuousOn s (Icc τ1 (2/3)) := hs'.mono (Icc_subset_Icc hτ1.1 le_rfl)
    obtain ⟨τ2, hτ2, hsτ2⟩ := intermediate_value_Icc' hτ1.2 hs''
      ⟨a2.le, by rw [hsτ1]; norm_num⟩
    have mτ1 : τ1 ∈ Icc (1/12:ℝ) 1 := ⟨by linarith [hτ1.1], by linarith [hτ1.2]⟩
    have mτ2 : τ2 ∈ Icc (1/12:ℝ) 1 := ⟨by linarith [hτ1.1, hτ2.1], by linarith [hτ2.2]⟩
    have e1 := heq τ1 mτ1
    have e2 := heq τ2 mτ2
    rw [hsτ1, pu_twothird u hu, pu_mid v τ1 hv hτ1.1 hτ1.2] at e1
    rw [hsτ2, pu_third u hu, pu_mid v τ2 hv (by linarith [hτ1.1, hτ2.1]) hτ2.2] at e2
    nlinarith [hτ2.1]
  · exact h
  · exfalso
    have b1 : s 1 = 1 := by
      by_contra hc
      have hlt : s 1 < 1 := lt_of_le_of_ne (hs01 _ m1).2 hc
      have := pu_lt_one u (s 1) hu hu' (hs01 _ m1).1 hlt
      rw [heq _ m1, pu_one v hv hv'] at this; linarith
    have b0 : s (1/12) < 1/3 := by
      by_contra hc; push Not at hc
      have := pu_ge u (s (1/12)) hu hu' hc (hs01 _ m0).2
      rw [heq _ m0] at this
      have := pu_small v (1/12) hv hv' (by norm_num) le_rfl
      linarith
    obtain ⟨τa, hτa, hsτa⟩ := intermediate_value_Icc (by norm_num : (1/12:ℝ) ≤ 1) hs
      ⟨b0.le, by rw [b1]; norm_num⟩
    have hs'' : ContinuousOn s (Icc τa 1) := hs.mono (Icc_subset_Icc hτa.1 le_rfl)
    obtain ⟨τb, hτb, hsτb⟩ := intermediate_value_Icc hτa.2 hs''
      (show (2/3:ℝ) ∈ Icc (s τa) (s 1) from ⟨by rw [hsτa]; norm_num, by rw [b1]; norm_num⟩)
    have mτb : τb ∈ Icc (1/12:ℝ) 1 := ⟨by linarith [hτa.1, hτb.1], hτb.2⟩
    have ea := heq τa hτa
    have eb := heq τb mτb
    rw [hsτa, pu_third u hu] at ea
    rw [hsτb, pu_twothird u hu] at eb
    have c1 : 2/3 < τa := by
      by_contra hc; push Not at hc
      have := pu_le v τa hv hv' (by linarith [hτa.1]) hc
      linarith
    have c2 : τb < 1/3 := by
      by_contra hc; push Not at hc
      have := pu_ge v τb hv hv' hc hτb.2
      linarith
    linarith [hτb.1]

end MO430767

namespace MO430767

open Set Real

lemma cos_sum (y : ℝ) : Real.cos y + Real.cos (y - 2*π/3) = Real.cos (y - π/3) := by
  have c23 : Real.cos (2*π/3) = -(1/2) := by
    rw [show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s23 : Real.sin (2*π/3) = Real.sin (π/3) := by
    rw [show 2*π/3 = π - π/3 by ring, Real.sin_pi_sub]
  rw [Real.cos_sub, Real.cos_sub, c23, s23, Real.cos_pi_div_three]; ring

lemma disj1 (y : ℝ) (h : 1/2 < Real.cos y) : Real.cos (y - 2*π/3) < 1/2 := by
  have := cos_sum y; have := Real.cos_le_one (y - π/3); linarith

lemma disj2 (y : ℝ) (h : 1/2 < Real.cos y) : Real.cos (y + 2*π/3) < 1/2 := by
  have e := cos_sum (y + 2*π/3)
  rw [show y + 2*π/3 - 2*π/3 = y by ring] at e
  have := Real.cos_le_one (y + 2*π/3 - π/3); linarith

lemma junction (y : ℝ) (h1 : 1/2 ≤ Real.cos y) (h2 : 1/2 ≤ Real.cos (y - 2*π/3)) :
    ∃ n : ℤ, y = π/3 + n * (2*π) := by
  have e := cos_sum y
  have h3 : Real.cos (y - π/3) = 1 := le_antisymm (Real.cos_le_one _) (by linarith)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h3
  exact ⟨n, by linarith⟩

lemma stay (g : ℝ → ℝ) (α β : ℝ) (hab : α ≤ β) (hg : ContinuousOn g (Icc α β))
    (hc : ∀ x ∈ Icc α β, 1/2 ≤ Real.cos (g x)) (n m : ℤ)
    (hα : g α = -(π/3) + n*(2*π)) (hβ : g β = π/3 + m*(2*π)) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hab hg
      (show -π + n*(2*π) ∈ Icc (g β) (g α) from
        ⟨by rw [hβ]; nlinarith [Real.pi_pos], by rw [hα]; nlinarith [Real.pi_pos]⟩)
    have := hc x hx
    rw [hgx, show -π + (n:ℝ)*(2*π) = -π + (n:ℤ)*(2*π) by rfl, Real.cos_add_int_mul_two_pi,
      Real.cos_neg, Real.cos_pi] at this
    linarith
  · have hm : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hab hg
      (show π + n*(2*π) ∈ Icc (g α) (g β) from
        ⟨by rw [hα]; nlinarith [Real.pi_pos], by rw [hβ]; nlinarith [Real.pi_pos]⟩)
    have := hc x hx
    rw [hgx, Real.cos_add_int_mul_two_pi, Real.cos_pi] at this
    linarith

noncomputable def φ : Fin 3 → ℝ := ![π/3, π, 5*π/3]

noncomputable def uu : Fin 3 → ℝ := ![1/12, 1/6, 1/4]

lemma uu_pos (k : Fin 3) : 0 < uu k := by fin_cases k <;> simp [uu] <;> norm_num

lemma uu_le (k : Fin 3) : uu k ≤ 1/4 := by fin_cases k <;> simp [uu] <;> norm_num

lemma uu_inj (j k : Fin 3) (h : uu j = uu k) : j = k := by
  fin_cases j <;> fin_cases k <;> simp [uu] at h ⊢ <;> norm_num at h

noncomputable def w (k : Fin 3) : Circle := Circle.exp (φ k)

noncomputable def A (k : Fin 3) (z : Circle) : ℝ :=
  2 * ((z:ℂ) * (starRingEnd ℂ) (w k : ℂ)).re - 1

lemma A_cont (k : Fin 3) : Continuous (A k) := by
  unfold A
  have : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
  exact (continuous_const.mul (Complex.continuous_re.comp (this.mul continuous_const))).sub
    continuous_const

lemma A_exp (k : Fin 3) (θ : ℝ) : A k (Circle.exp θ) = 2 * Real.cos (θ - φ k) - 1 := by
  unfold A w
  rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_add]
  have : (θ:ℂ) * Complex.I + (starRingEnd ℂ) ((φ k : ℂ) * Complex.I) =
      ((θ - φ k : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma A_w (k : Fin 3) : A k (w k) = 1 := by
  unfold w; rw [A_exp, sub_self, Real.cos_zero]; norm_num

lemma L4 (y c : ℝ) (hc : 1/2 < Real.cos y)
    (hcase : c = 2*π/3 ∨ c = -(2*π/3) ∨ c = 4*π/3 ∨ c = -(4*π/3)) :
    Real.cos (y - c) < 1/2 := by
  rcases hcase with rfl | rfl | rfl | rfl
  · exact disj1 y hc
  · rw [sub_neg_eq_add]; exact disj2 y hc
  · rw [show y - 4*π/3 = (y + 2*π/3) - 2*π by ring, Real.cos_sub_two_pi]; exact disj2 y hc
  · rw [show y - -(4*π/3) = (y - 2*π/3) + 2*π by ring, Real.cos_add_two_pi]; exact disj1 y hc

lemma A_disj (j k : Fin 3) (hjk : j ≠ k) (z : Circle) (h : 0 < A j z) : A k z < 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  rw [A_exp] at h ⊢
  have hc : 1/2 < Real.cos (θ - φ j) := by linarith
  suffices Real.cos (θ - φ k) < 1/2 by linarith
  rw [show θ - φ k = (θ - φ j) - (φ k - φ j) by ring]
  apply L4 _ _ hc
  fin_cases j <;> fin_cases k <;> simp [φ] at hjk ⊢ <;>
    first
    | (left; ring1)
    | (right; left; ring1)
    | (right; right; left; ring1)
    | (right; right; right; ring1)

noncomputable def b (t : ℝ) : ℝ := max 0 (min (4*t) (2 - 4*t))

lemma b_cont : Continuous b := by unfold b; fun_prop

lemma b_le_one (t : ℝ) : b t ≤ 1 := by
  unfold b
  apply max_le (by norm_num)
  rcases le_or_gt t (1/4) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma b_quarter_mul (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : b (t/4) = t := by
  unfold b
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma b_of_ge (t : ℝ) (h : 1/2 ≤ t) : b t = 0 := by
  unfold b
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

abbrev Cyl := Circle × unitInterval

noncomputable def h (k : Fin 3) (q : Cyl) : ℝ := min (max 0 (A k q.1)) (b q.2)

lemma h_cont (k : Fin 3) : Continuous (h k) := by
  unfold h
  exact (continuous_const.max ((A_cont k).comp continuous_fst)).min
    (b_cont.comp (continuous_subtype_val.comp continuous_snd))

lemma h_nonneg (k : Fin 3) (q : Cyl) : 0 ≤ h k q := by
  unfold h
  apply le_min (le_max_left _ _)
  unfold b; exact le_max_left _ _

lemma h_le_one (k : Fin 3) (q : Cyl) : h k q ≤ 1 := (min_le_right _ _).trans (b_le_one _)

lemma h_zero_of (k : Fin 3) (q : Cyl) (hA : A k q.1 ≤ 0) : h k q = 0 := by
  unfold h
  rw [max_eq_left hA]
  exact le_antisymm (min_le_left _ _) (le_min le_rfl (by unfold b; exact le_max_left _ _))

lemma h_pos_A (k : Fin 3) (q : Cyl) (hq : 0 < h k q) : 0 < A k q.1 := by
  by_contra hc; push Not at hc; rw [h_zero_of k q hc] at hq; exact lt_irrefl _ hq

lemma h_disj (j k : Fin 3) (hjk : j ≠ k) (q : Cyl) (hq : 0 < h j q) : h k q = 0 :=
  h_zero_of k q (A_disj j k hjk q.1 (h_pos_A j q hq)).le

noncomputable def fR (q : Cyl) : ℝ :=
  pu (uu 0) (h 0 q) + pu (uu 1) (h 1 q) + pu (uu 2) (h 2 q)

lemma fR_cont : Continuous fR := by
  unfold fR
  exact (((pu_cont _).comp (h_cont 0)).add ((pu_cont _).comp (h_cont 1))).add
    ((pu_cont _).comp (h_cont 2))

lemma fR_eq (j : Fin 3) (q : Cyl) (hj : ∀ k, k ≠ j → h k q = 0) :
    fR q = pu (uu j) (h j q) := by
  unfold fR
  have z : ∀ k, pu (uu k) 0 = 0 := fun k => pu_zero _ (uu_pos k)
  fin_cases j
  · rw [hj 1 (by decide), hj 2 (by decide), z, z]; simp
  · rw [hj 0 (by decide), hj 2 (by decide), z, z]; simp
  · rw [hj 0 (by decide), hj 1 (by decide), z, z]; simp

lemma exists_j (q : Cyl) : ∃ j, ∀ k, k ≠ j → h k q = 0 := by
  by_cases hq : ∃ j, 0 < h j q
  · obtain ⟨j, hj⟩ := hq
    exact ⟨j, fun k hk => h_disj j k (Ne.symm hk) q hj⟩
  · push Not at hq
    exact ⟨0, fun k _ => le_antisymm (hq k) (h_nonneg k q)⟩

lemma fR_mem (q : Cyl) : fR q ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j, hj⟩ := exists_j q
  rw [fR_eq j q hj]
  exact ⟨pu_nonneg _ _ (uu_pos j) (uu_le j) (h_nonneg j q) (h_le_one j q),
    pu_le_one _ _ (uu_pos j) (uu_le j) (h_nonneg j q) (h_le_one j q)⟩

lemma fR_pos (q : Cyl) (hq : 0 < fR q) : ∃ j, 0 < h j q := by
  by_contra hc; push Not at hc
  obtain ⟨j, hj⟩ := exists_j q
  rw [fR_eq j q hj, le_antisymm (hc j) (h_nonneg j q), pu_zero _ (uu_pos j)] at hq
  exact lt_irrefl _ hq

lemma fR_on (j : Fin 3) (q : Cyl) (hq : 0 < h j q) : fR q = pu (uu j) (h j q) :=
  fR_eq j q (fun k hk => h_disj j k (Ne.symm hk) q hq)

noncomputable def fI (q : Cyl) : unitInterval := ⟨fR q, fR_mem q⟩

lemma fI_cont : Continuous fI := fR_cont.subtype_mk _

end MO430767

namespace MO430767

open Set Real

lemma h_zero_of_b (k : Fin 3) (q : Cyl) (hb : b q.2 = 0) : h k q = 0 := by
  unfold h; rw [hb]; exact min_eq_right (le_max_left _ _)

lemma h_w (k : Fin 3) (q : Cyl) (hq : q.1 = w k) : h k q = min 1 (b q.2) := by
  unfold h; rw [hq, A_w, max_eq_right zero_le_one]

lemma others_zero (k : Fin 3) (q : Cyl) (hq : q.1 = w k) : ∀ j, j ≠ k → h j q = 0 :=
  fun j hj => h_zero_of j q (A_disj k j (Ne.symm hj) q.1 (by rw [hq, A_w]; norm_num)).le

noncomputable def seg (k : Fin 3) (t : ℝ) : Cyl :=
  (w k, Set.projIcc (0:ℝ) 1 zero_le_one (t/4))

lemma seg_cont (k : Fin 3) : Continuous (seg k) :=
  continuous_const.prodMk (continuous_projIcc.comp (continuous_id.div_const 4))

lemma seg_snd (k : Fin 3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ((seg k t).2 : ℝ) = t/4 := by
  unfold seg; rw [Set.projIcc_of_mem]; constructor <;> linarith

lemma h_seg (k : Fin 3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : h k (seg k t) = t := by
  rw [h_w k _ rfl, seg_snd k t h0 h1, b_quarter_mul t h0 h1, min_eq_right h1]

lemma fR_seg (k : Fin 3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : fR (seg k t) = pu (uu k) t := by
  rw [fR_eq k _ (others_zero k _ rfl), h_seg k t h0 h1]

lemma one_comp (S : Set Cyl) (hS : IsPreconnected S) (hcov : ∀ x ∈ S, ∃ j, 0 < h j x) :
    ∃ j, ∀ x ∈ S, 0 < h j x := by
  let V : Fin 3 → Set Cyl := fun j => {x | 0 < h j x}
  have hV : ∀ j, IsOpen (V j) := fun j => isOpen_lt continuous_const (h_cont j)
  have hd : ∀ a c : Fin 3, a ≠ c → Disjoint (V a) (V c) := fun a c hac =>
    Set.disjoint_left.2 (fun x ha hc => by
      have := h_disj a c hac x ha
      simp only [V, mem_setOf_eq] at hc; rw [this] at hc; exact lt_irrefl _ hc)
  have hcov' : S ⊆ V 0 ∪ (V 1 ∪ V 2) := by
    intro x hx
    obtain ⟨j, hj⟩ := hcov x hx
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  rcases hS.subset_or_subset (hV 0) ((hV 1).union (hV 2))
      (Disjoint.union_right (hd 0 1 (by decide)) (hd 0 2 (by decide))) hcov' with h0 | h12
  · exact ⟨0, h0⟩
  · rcases hS.subset_or_subset (hV 1) (hV 2) (hd 1 2 (by decide)) h12 with h1 | h2
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

lemma claimJ (r : Cyl → Cyl) (hr : Continuous r) (hfR : ∀ x, fR (r x) = fR x) (k : Fin 3) :
    ∀ t ∈ Icc (1/12:ℝ) 1, 0 < h k (r (seg k t)) := by
  have hpre : IsPreconnected ((r ∘ seg k) '' Icc (1/12:ℝ) 1) :=
    isPreconnected_Icc.image _ (hr.comp (seg_cont k)).continuousOn
  obtain ⟨j, hj⟩ := one_comp _ hpre (by
    rintro x ⟨t, ht, rfl⟩
    apply fR_pos
    simp only [Function.comp, hfR]
    rw [fR_seg k t (by linarith [ht.1]) ht.2]
    exact pu_pos _ _ (uu_pos k) (uu_le k) (by linarith [ht.1]) ht.2)
  have hj' : ∀ t ∈ Icc (1/12:ℝ) 1, 0 < h j (r (seg k t)) := fun t ht => hj _ ⟨t, ht, rfl⟩
  have hjk : j = k := by
    apply uu_inj
    apply uniq_u (uu j) (uu k) (uu_pos j) (uu_le j) (uu_pos k) (uu_le k)
      (fun t => h j (r (seg k t))) ((h_cont j).comp (hr.comp (seg_cont k))).continuousOn
    · intro t _; exact ⟨h_nonneg _ _, h_le_one _ _⟩
    · intro t ht
      rw [← fR_on j _ (hj' t ht), hfR, fR_seg k t (by linarith [ht.1]) ht.2]
  intro t ht; have := hj' t ht; rwa [hjk] at this

noncomputable def quarter : unitInterval := ⟨1/4, by constructor <;> norm_num⟩

noncomputable def arcp (θ : ℝ) : Cyl := (Circle.exp θ, quarter)

lemma arcp_cont : Continuous arcp := Circle.exp.continuous.prodMk continuous_const

lemma b_quarter : b (quarter : ℝ) = 1 := by
  unfold b quarter; norm_num

lemma arc_pos (k : Fin 3) (θ : ℝ) (hθ : θ ∈ Ioo (φ k - π/3) (φ k + π/3)) :
    0 < A k (Circle.exp θ) := by
  rw [A_exp]
  have h1 : |θ - φ k| < π/3 := abs_sub_lt_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have h2 : Real.cos (π/3) < Real.cos |θ - φ k| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
  rw [Real.cos_abs, Real.cos_pi_div_three] at h2
  linarith

lemma claimH (r : Cyl → Cyl) (hr : Continuous r) (hfR : ∀ x, fR (r x) = fR x) (k : Fin 3) :
    ∀ θ ∈ Ioo (φ k - π/3) (φ k + π/3), 0 < A k (r (arcp θ)).1 := by
  have hV : ∀ θ ∈ Ioo (φ k - π/3) (φ k + π/3), 0 < h k (arcp θ) := by
    intro θ hθ
    unfold h arcp
    rw [b_quarter]
    exact lt_min (lt_max_of_lt_right (arc_pos k θ hθ)) one_pos
  have hpre : IsPreconnected ((r ∘ arcp) '' Ioo (φ k - π/3) (φ k + π/3)) :=
    isPreconnected_Ioo.image _ (hr.comp arcp_cont).continuousOn
  obtain ⟨j, hj⟩ := one_comp _ hpre (by
    rintro x ⟨θ, hθ, rfl⟩
    apply fR_pos
    simp only [Function.comp, hfR]
    rw [fR_on k _ (hV θ hθ)]
    exact pu_pos _ _ (uu_pos k) (uu_le k) (hV θ hθ) (h_le_one _ _))
  have hmid : φ k ∈ Ioo (φ k - π/3) (φ k + π/3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hseg : arcp (φ k) = seg k 1 := by
    unfold arcp seg w quarter
    congr 1
    rw [Set.projIcc_of_mem _ (by constructor <;> norm_num)]
  have h1 := claimJ r hr hfR k 1 ⟨by norm_num, le_rfl⟩
  have h2 := hj _ ⟨φ k, hmid, rfl⟩
  simp only [Function.comp] at h2
  rw [hseg] at h2
  have hjk : j = k := by
    by_contra hne
    have := h_disj j k hne _ h2
    rw [this] at h1; exact lt_irrefl _ h1
  intro θ hθ
  have := hj _ ⟨θ, hθ, rfl⟩
  rw [hjk] at this
  exact h_pos_A k _ this

lemma closure_step (L : ℝ → ℝ) (hL : Continuous L) (c lo hi : ℝ) (hlohi : lo < hi)
    (hh : ∀ x ∈ Ioo lo hi, 1/2 < Real.cos (L x - c)) :
    ∀ x ∈ Icc lo hi, 1/2 ≤ Real.cos (L x - c) := by
  have hcl : IsClosed {x | 1/2 ≤ Real.cos (L x - c)} :=
    isClosed_le continuous_const (Real.continuous_cos.comp (hL.sub continuous_const))
  have hsub : Ioo lo hi ⊆ {x | 1/2 ≤ Real.cos (L x - c)} := fun x hx => (hh x hx).le
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioo hlohi.ne] at this
  exact fun x hx => this hx

lemma final (L : ℝ → ℝ) (hL : Continuous L) (h01 : L 0 = L 1)
    (c0 : ∀ x ∈ Icc (0:ℝ) (1/3), 1/2 ≤ Real.cos (L x - π/3))
    (c1 : ∀ x ∈ Icc (1/3:ℝ) (2/3), 1/2 ≤ Real.cos (L x - π))
    (c2 : ∀ x ∈ Icc (2/3:ℝ) 1, 1/2 ≤ Real.cos (L x - 5*π/3)) : False := by
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) (1/3) := ⟨le_rfl, by norm_num⟩
  have m13a : (1/3:ℝ) ∈ Icc (0:ℝ) (1/3) := ⟨by norm_num, le_rfl⟩
  have m13b : (1/3:ℝ) ∈ Icc (1/3:ℝ) (2/3) := ⟨le_rfl, by norm_num⟩
  have m23a : (2/3:ℝ) ∈ Icc (1/3:ℝ) (2/3) := ⟨by norm_num, le_rfl⟩
  have m23b : (2/3:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have m1 : (1:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- junction at 1/3
  obtain ⟨n1, hn1⟩ := junction (L (1/3) - π/3) (c0 _ m13a)
    (by rw [show L (1/3) - π/3 - 2*π/3 = L (1/3) - π by ring]; exact c1 _ m13b)
  obtain ⟨n2, hn2⟩ := junction (L (2/3) - π) (c1 _ m23a)
    (by rw [show L (2/3) - π - 2*π/3 = L (2/3) - 5*π/3 by ring]; exact c2 _ m23b)
  obtain ⟨n0, hn0⟩ := junction (L 1 - 5*π/3) (c2 _ m1)
    (by
      rw [show L 1 - 5*π/3 - 2*π/3 = (L 0 - π/3) - 2*π by rw [h01]; ring, Real.cos_sub_two_pi]
      exact c0 _ m0)
  have s0 := stay (fun x => L x - π/3) 0 (1/3) (by norm_num)
    ((hL.sub continuous_const).continuousOn) c0 (n0 + 1) n1
    (by push_cast; rw [h01]; linarith) (by linarith)
  have s1 := stay (fun x => L x - π) (1/3) (2/3) (by norm_num)
    ((hL.sub continuous_const).continuousOn) c1 n1 n2
    (by linarith) (by linarith)
  have s2 := stay (fun x => L x - 5*π/3) (2/3) 1 (by norm_num)
    ((hL.sub continuous_const).continuousOn) c2 n2 n0
    (by linarith) (by linarith)
  omega

end MO430767

namespace MO430767

open Set Real

lemma fI_surj : Function.Surjective fI := by
  intro y
  have hc : ContinuousOn (pu (uu 0)) (Icc 0 1) := (pu_cont _).continuousOn
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc zero_le_one hc
    (show (y:ℝ) ∈ Icc (pu (uu 0) 0) (pu (uu 0) 1) by
      rw [pu_zero _ (uu_pos 0), pu_one _ (uu_pos 0) (uu_le 0)]; exact y.2)
  refine ⟨seg 0 x, Subtype.ext ?_⟩
  show fR (seg 0 x) = y
  rw [fR_seg 0 x hx.1 hx.2, hxy]

lemma fI_top : ∃ U : Set Cyl, IsOpen U ∧
    (Set.univ ×ˢ ({(1 : unitInterval)} : Set unitInterval)) ⊆ U ∧
    ∃ c : unitInterval, ∀ p ∈ U, fI p = c := by
  refine ⟨{q | (1/2:ℝ) < (q.2:ℝ)},
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd), ?_, ⟨0, ?_⟩⟩
  · rintro ⟨z, t⟩ ⟨_, ht⟩
    simp only [mem_singleton_iff] at ht
    simp only [mem_setOf_eq, ht]; norm_num
  · intro q hq
    apply Subtype.ext
    show fR q = 0
    have hb : b q.2 = 0 := b_of_ge _ (le_of_lt hq)
    unfold fR
    rw [h_zero_of_b 0 q hb, h_zero_of_b 1 q hb, h_zero_of_b 2 q hb, pu_zero _ (uu_pos 0),
      pu_zero _ (uu_pos 1), pu_zero _ (uu_pos 2)]
    norm_num

noncomputable def ht (t : unitInterval) : unitInterval :=
  ⟨1 - 3/4 * (t:ℝ), by constructor <;> nlinarith [t.2.1, t.2.2]⟩

lemma ht_cont : Continuous ht :=
  (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _

lemma ht_zero : ht 0 = 1 := by apply Subtype.ext; simp [ht]

lemma ht_one : ht 1 = quarter := by apply Subtype.ext; simp [ht, quarter]; norm_num

lemma main_contra (r : Cyl → Cyl) (hr : Continuous r) (q0 : Cyl)
    (hq0 : ∀ z : Circle, r (z, 1) = q0) (hfr : fI ∘ r = fI) : False := by
  have hfR : ∀ x, fR (r x) = fR x := fun x => congrArg Subtype.val (congrFun hfr x)
  let Hm : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => (r (Circle.exp (2*π*(p.2:ℝ)), ht p.1)).1,
     continuous_fst.comp (hr.comp ((Circle.exp.continuous.comp
       (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).prodMk
       (ht_cont.comp continuous_fst)))⟩
  have cov := Circle.isCoveringMap_exp
  obtain ⟨θ0, hθ0⟩ := Circle.exp_surjective q0.1
  let f0 : C(unitInterval, ℝ) := ContinuousMap.const _ θ0
  have H_0 : ∀ a, Hm (0, a) = Circle.exp (f0 a) := by
    intro a
    show (r (Circle.exp (2*π*(a:ℝ)), ht 0)).1 = Circle.exp θ0
    rw [ht_zero, hq0, hθ0]
  let Γ := cov.liftHomotopy Hm f0 H_0
  have hΓ : ∀ p, Circle.exp (Γ p) = Hm p := fun p =>
    congrFun (cov.liftHomotopy_lifts Hm f0 H_0) p
  have hΓ0 : ∀ a, Γ (0, a) = θ0 := fun a => cov.liftHomotopy_zero Hm f0 H_0 a
  have he : (Circle.exp ∘ fun t => Γ (t, 0)) = (Circle.exp ∘ fun t => Γ (t, 1)) := by
    funext t
    show Circle.exp (Γ (t, 0)) = Circle.exp (Γ (t, 1))
    rw [hΓ, hΓ]
    show (r (Circle.exp (2*π*((0:unitInterval):ℝ)), ht t)).1 =
      (r (Circle.exp (2*π*((1:unitInterval):ℝ)), ht t)).1
    simp
  have hends : (fun t => Γ (t, 0)) = (fun t => Γ (t, 1)) :=
    cov.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
      (Γ.continuous.comp (continuous_id.prodMk continuous_const)) he 0
      (by simp only [hΓ0])
  let L : ℝ → ℝ := fun x => Γ (1, Set.projIcc 0 1 zero_le_one x)
  have hL : Continuous L := Γ.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hL01 : L 0 = L 1 := by
    have := congrFun hends 1
    show Γ (1, projIcc 0 1 zero_le_one 0) = Γ (1, projIcc 0 1 zero_le_one 1)
    rw [projIcc_left, projIcc_right]; exact this
  have hLexp : ∀ x ∈ Icc (0:ℝ) 1, Circle.exp (L x) = (r (arcp (2*π*x))).1 := by
    intro x hx
    show Circle.exp (Γ (1, projIcc 0 1 zero_le_one x)) = _
    rw [hΓ]
    show (r (Circle.exp (2*π*((projIcc 0 1 zero_le_one x : unitInterval):ℝ)), ht 1)).1 = _
    rw [projIcc_of_mem _ hx, ht_one]; rfl
  have arcc : ∀ (k : Fin 3) (lo hi : ℝ), 0 ≤ lo → lo < hi → hi ≤ 1 →
      (∀ x ∈ Ioo lo hi, 2*π*x ∈ Ioo (φ k - π/3) (φ k + π/3)) →
      ∀ x ∈ Icc lo hi, 1/2 ≤ Real.cos (L x - φ k) := by
    intro k lo hi h0 hlh h1 hmap
    apply closure_step L hL (φ k) lo hi hlh
    intro x hx
    have hpos := claimH r hr hfR k (2*π*x) (hmap x hx)
    rw [← hLexp x ⟨by linarith [hx.1], by linarith [hx.2]⟩, A_exp] at hpos
    linarith
  have p0 : φ 0 = π/3 := by simp [φ]
  have p1 : φ 1 = π := by simp [φ]
  have p2 : φ 2 = 5*π/3 := by simp [φ]
  have hpi := Real.pi_pos
  apply final L hL hL01
  · intro x hx
    have := arcc 0 0 (1/3) le_rfl (by norm_num) (by norm_num)
      (by intro y hy; rw [p0]; constructor <;> nlinarith [hy.1, hy.2]) x hx
    rwa [p0] at this
  · intro x hx
    have := arcc 1 (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num)
      (by intro y hy; rw [p1]; constructor <;> nlinarith [hy.1, hy.2]) x hx
    rwa [p1] at this
  · intro x hx
    have := arcc 2 (2/3) 1 (by norm_num) (by norm_num) le_rfl
      (by intro y hy; rw [p2]; constructor <;> nlinarith [hy.1, hy.2]) x hx
    rwa [p2] at this

end MO430767

theorem OMA.solution : type_of% @OMA.S_mo_430767.main := by
  intro H
  obtain ⟨r, hr, ⟨q0, hq0⟩, hfr⟩ :=
    H MO430767.fI MO430767.fI_cont MO430767.fI_surj MO430767.fI_top
  exact MO430767.main_contra r hr q0 hq0 hfr
