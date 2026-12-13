import OMAStatements.S_mo_234811

open OMA.S_mo_234811
open scoped BigOperators Classical

namespace OMA.P_mo_234811

lemma two_pow_sub_one_ge (k : ℕ) (hk : 2 ≤ k) : k ≤ 2 ^ k - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · interval_cases m <;> norm_num
    · have h1 := ih (by omega)
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega

lemma tangent_ineq_two {a t : ℝ} :
    t * (1 - t) ≤ a * (1 - a) + (1 - 2 * a) * (t - a) := by
  nlinarith [sq_nonneg (t - a)]

lemma hasDerivAt_poly_h (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (fun u : ℝ => (1 - u) ^ m * (1 - ((m : ℝ) + 2) * u))
      (((m : ℝ) + 1) * (1 - x) ^ (m - 1) * (((m : ℝ) + 2) * x - 2)) x := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ m) ((m : ℝ) * (1 - x) ^ (m - 1) * (0 - 1)) x :=
    h1.pow m
  have hmul : HasDerivAt (fun u : ℝ => ((m : ℝ) + 2) * u) (((m : ℝ) + 2) * 1) x :=
    (hasDerivAt_id x).const_mul ((m : ℝ) + 2)
  have h3 : HasDerivAt (fun u : ℝ => 1 - ((m : ℝ) + 2) * u) (0 - ((m : ℝ) + 2) * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub hmul
  have hprod := h2.fun_mul h3
  have hpow : (1 - x) ^ m = (1 - x) ^ (m - 1) * (1 - x) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  refine hprod.congr_deriv ?_
  rw [hpow]
  ring

lemma hasDerivAt_poly_d (m : ℕ) (a x : ℝ) :
    HasDerivAt
      (fun u : ℝ =>
        a * (1 - a) ^ (m + 1) +
        (1 - a) ^ m * (1 - ((m : ℝ) + 2) * a) * (u - a) -
        u * (1 - u) ^ (m + 1))
      ((1 - a) ^ m * (1 - ((m : ℝ) + 2) * a) -
        (1 - x) ^ m * (1 - ((m : ℝ) + 2) * x)) x := by
  have hc : HasDerivAt (fun _ : ℝ => a * (1 - a) ^ (m + 1)) 0 x := hasDerivAt_const x _
  have hsub : HasDerivAt (fun u : ℝ => u - a) 1 x :=
    (hasDerivAt_id x).sub_const a
  have hlin : HasDerivAt
      (fun u : ℝ => (1 - a) ^ m * (1 - ((m : ℝ) + 2) * a) * (u - a))
      ((1 - a) ^ m * (1 - ((m : ℝ) + 2) * a) * 1) x :=
    hsub.const_mul ((1 - a) ^ m * (1 - ((m : ℝ) + 2) * a))
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 - x) ^ m * (0 - 1)) x :=
    h1.pow (m + 1)
  have h3 : HasDerivAt (fun u : ℝ => u * (1 - u) ^ (m + 1))
      (1 * (1 - x) ^ (m + 1) + x * (((m + 1 : ℕ) : ℝ) * (1 - x) ^ m * (0 - 1))) x :=
    (hasDerivAt_id x).fun_mul h2
  have hall := (hc.fun_add hlin).fun_sub h3
  refine hall.congr_deriv ?_
  push_cast
  rw [pow_succ]
  ring

lemma tangent_ineq (k : ℕ) (hk : 2 ≤ k) {a t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : (k : ℝ) * a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t) ^ (k - 1) ≤
      a * (1 - a) ^ (k - 1) + (1 - a) ^ (k - 2) * (1 - (k : ℝ) * a) * (t - a) := by
  by_cases hk2 : k = 2
  · subst hk2
    simpa using tangent_ineq_two (a := a) (t := t)
  · have hk3 : 3 ≤ k := by omega
    set m := k - 2 with hm_def
    have hm1 : 1 ≤ m := by omega
    have hk_eq : k = m + 2 := by omega
    have hk1_eq : k - 1 = m + 1 := by omega
    rw [hk1_eq, hk_eq]
    push_cast
    set h : ℝ → ℝ := fun u => (1 - u) ^ m * (1 - ((m : ℝ) + 2) * u)
    set d : ℝ → ℝ := fun u =>
      a * (1 - a) ^ (m + 1) + h a * (u - a) - u * (1 - u) ^ (m + 1)
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have ha_le1 : a ≤ 1 := by
      have : ((m : ℝ) + 2) * a ≤ 1 := by
        rw [hk_eq] at ha1; push_cast at ha1; exact ha1
      nlinarith
    have ha_le_crit : a ≤ 2 / ((m : ℝ) + 2) := by
      rw [le_div_iff₀ hm2_pos]
      have : ((m : ℝ) + 2) * a ≤ 1 := by
        rw [hk_eq] at ha1; push_cast at ha1; exact ha1
      linarith
    have hcrit_le1 : 2 / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hm2_pos]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have h_deriv : ∀ x, deriv h x = ((m : ℝ) + 1) * (1 - x) ^ (m - 1) * (((m : ℝ) + 2) * x - 2) :=
      fun x => (hasDerivAt_poly_h m hm1 x).deriv
    have h_diff : Differentiable ℝ h := fun x => (hasDerivAt_poly_h m hm1 x).differentiableAt
    have h_anti : AntitoneOn h (Set.Icc 0 (2 / ((m : ℝ) + 2))) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) h_diff.continuous.continuousOn
        h_diff.differentiableOn
      intro x hx
      have hx' : x ∈ Set.Icc 0 (2 / ((m : ℝ) + 2)) := interior_subset hx
      rw [h_deriv x]
      have h1x : 0 ≤ 1 - x := by linarith [hx'.2, hcrit_le1]
      have h2x : ((m : ℝ) + 2) * x - 2 ≤ 0 := by
        have := (le_div_iff₀ hm2_pos).mp hx'.2
        linarith
      have hpos : 0 ≤ ((m : ℝ) + 1) * (1 - x) ^ (m - 1) := by positivity
      nlinarith
    have h_mono : MonotoneOn h (Set.Icc (2 / ((m : ℝ) + 2)) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) h_diff.continuous.continuousOn
        h_diff.differentiableOn
      intro x hx
      have hx' : x ∈ Set.Icc (2 / ((m : ℝ) + 2)) 1 := interior_subset hx
      rw [h_deriv x]
      have h1x : 0 ≤ 1 - x := by linarith [hx'.2]
      have h2x : 0 ≤ ((m : ℝ) + 2) * x - 2 := by
        have := (div_le_iff₀ hm2_pos).mp hx'.1
        linarith
      have hpos : 0 ≤ ((m : ℝ) + 1) * (1 - x) ^ (m - 1) := by positivity
      nlinarith
    have ha_nonneg : 0 ≤ h a := by
      dsimp only [h]
      have h1a : 0 ≤ 1 - a := by linarith
      have h2a : 0 ≤ 1 - ((m : ℝ) + 2) * a := by
        have : ((m : ℝ) + 2) * a ≤ 1 := by
          rw [hk_eq] at ha1; push_cast at ha1; exact ha1
        linarith
      positivity
    have h_one : h 1 = 0 := by
      dsimp only [h]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    have d_deriv : ∀ x, deriv d x = h a - h x :=
      fun x => (hasDerivAt_poly_d m a x).deriv
    have d_diff : Differentiable ℝ d := fun x => (hasDerivAt_poly_d m a x).differentiableAt
    have d_a : d a = 0 := by
      dsimp only [d]
      ring
    suffices hdt : 0 ≤ d t by
      dsimp only [d, h] at hdt
      linarith
    rcases le_total t a with hta | hat
    · have d_anti : AntitoneOn d (Set.Icc 0 a) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) d_diff.continuous.continuousOn
          d_diff.differentiableOn
        intro x hx
        have hx' : x ∈ Set.Icc 0 a := interior_subset hx
        rw [d_deriv x]
        have hle : h a ≤ h x := h_anti ⟨hx'.1, le_trans hx'.2 ha_le_crit⟩ ⟨ha0, ha_le_crit⟩ hx'.2
        linarith
      rw [← d_a]
      exact d_anti ⟨ht0, hta⟩ ⟨ha0, le_rfl⟩ hta
    · have d_mono : MonotoneOn d (Set.Icc a 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) d_diff.continuous.continuousOn
          d_diff.differentiableOn
        intro x hx
        have hx' : x ∈ Set.Icc a 1 := interior_subset hx
        rw [d_deriv x]
        rcases le_total x (2 / ((m : ℝ) + 2)) with hxc | hcx
        · have hle : h x ≤ h a := h_anti ⟨ha0, ha_le_crit⟩ ⟨le_trans ha0 hx'.1, hxc⟩ hx'.1
          linarith
        · have hle : h x ≤ h 1 := h_mono ⟨hcx, hx'.2⟩ ⟨hcrit_le1, le_rfl⟩ hx'.2
          linarith
      rw [← d_a]
      exact d_mono ⟨le_rfl, ha_le1⟩ ⟨hat, ht1⟩ hat

lemma sum_tangent_bound {α : Type*} (s : Finset α) (k : ℕ) (hk : 2 ≤ k)
    (hs : s.card = 2 ^ k - 1) (x : α → ℝ) (hx : ∀ u ∈ s, 0 ≤ x u) :
    (∑ u ∈ s, x u * ((∑ v ∈ s, x v) - x u) ^ (k - 1)) ≤
      (∑ v ∈ s, x v) ^ k * ((((2 ^ k - 1 : ℕ) : ℝ) - 1) / ((2 ^ k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
  set S := ∑ v ∈ s, x v
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hx
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · have hzero : ∀ u ∈ s, x u = 0 := (Finset.sum_eq_zero_iff_of_nonneg hx).mp hS0.symm
    have hLHS : (∑ u ∈ s, x u * (S - x u) ^ (k - 1)) = 0 :=
      Finset.sum_eq_zero (fun u hu => by simp [hzero u hu])
    rw [hLHS, ← hS0]
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  · set m : ℝ := ((2 ^ k - 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by
      dsimp only [m]
      have : 1 ≤ 2 ^ k - 1 := by have := two_pow_sub_one_ge k hk; omega
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
    set a : ℝ := 1 / m
    have ha0 : 0 ≤ a := by positivity
    have ha1 : (k : ℝ) * a ≤ 1 := by
      dsimp only [a]
      rw [mul_one_div, div_le_one hm_pos]
      dsimp only [m]
      exact_mod_cast two_pow_sub_one_ge k hk
    have hsum_t : (∑ u ∈ s, x u / S) = 1 := by
      rw [← Finset.sum_div, div_self (ne_of_gt hSpos)]
    have hstep : (∑ u ∈ s, (x u / S) * (1 - x u / S) ^ (k - 1)) ≤ (1 - a) ^ (k - 1) := by
      calc (∑ u ∈ s, (x u / S) * (1 - x u / S) ^ (k - 1))
          ≤ ∑ u ∈ s, (a * (1 - a) ^ (k - 1) +
              (1 - a) ^ (k - 2) * (1 - (k : ℝ) * a) * (x u / S - a)) := by
            apply Finset.sum_le_sum
            intro u hu
            have htu0 : 0 ≤ x u / S := div_nonneg (hx u hu) (le_of_lt hSpos)
            have htu1 : x u / S ≤ 1 := by
              rw [div_le_one hSpos]
              exact Finset.single_le_sum hx hu
            exact tangent_ineq k hk ha0 ha1 htu0 htu1
        _ = (s.card : ℝ) * (a * (1 - a) ^ (k - 1)) +
              (1 - a) ^ (k - 2) * (1 - (k : ℝ) * a) * ((∑ u ∈ s, x u / S) - (s.card : ℝ) * a) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (1 - a) ^ (k - 1) := by
            rw [hs, hsum_t]
            have hma : m * a = 1 := by dsimp only [a]; field_simp
            have hsc : ((2 ^ k - 1 : ℕ) : ℝ) = m := rfl
            rw [hsc]
            rw [← mul_assoc, hma]
            ring
    have h1a : 1 - a = (m - 1) / m := by
      dsimp only [a]
      field_simp
    rw [h1a] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg (le_of_lt hSpos) k)
    have hLHS : S ^ k * (∑ u ∈ s, (x u / S) * (1 - x u / S) ^ (k - 1)) =
        ∑ u ∈ s, x u * (S - x u) ^ (k - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      have hSk : S ^ k = S * S ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hSk]
      have hne : S ≠ 0 := ne_of_gt hSpos
      have hsub : S * (1 - x u / S) = S - x u := by field_simp
      calc S * S ^ (k - 1) * (x u / S * (1 - x u / S) ^ (k - 1))
          = (S * (x u / S)) * (S * (1 - x u / S)) ^ (k - 1) := by
              rw [mul_pow]; ring
        _ = x u * (S - x u) ^ (k - 1) := by
              rw [mul_div_cancel₀ _ hne, hsub]
    rwa [hLHS] at hmul

lemma card_vec_space {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {k : ℕ} (hdim : Module.finrank (ZMod 2) E = k) :
    Fintype.card E = 2 ^ k := by
  have e : E ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearEquiv.ofFinrankEq E (Fin k → ZMod 2) (by rw [hdim, Module.finrank_fin_fun])
  rw [Fintype.card_congr e.toEquiv]
  simp [ZMod.card]

lemma card_nonzero_vec_space {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {k : ℕ} (hdim : Module.finrank (ZMod 2) E = k) :
    (Finset.univ.filter (fun e : E => e ≠ 0)).card = 2 ^ k - 1 := by
  have hcard : Fintype.card E = 2 ^ k := card_vec_space hdim
  have hcompl : Finset.univ.filter (fun e : E => e ≠ 0) = Finset.univ.erase (0 : E) := by
    ext e
    simp [eq_comm]
  rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]

lemma finrank_quotient_span_singleton {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [Finite E] {k : ℕ} (hdim : Module.finrank (ZMod 2) E = k + 1) {u : E} (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (E ⧸ Submodule.span (ZMod 2) {u}) = k := by
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u} : Set E)) = 1 :=
    finrank_span_singleton hu
  have hadd := Submodule.finrank_quotient_add_finrank (Submodule.span (ZMod 2) ({u} : Set E))
  omega

lemma linearIndependent_cons_iff {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    {k : ℕ} (v : Fin (k + 1) → E) :
    LinearIndependent (ZMod 2) v ↔
      v 0 ≠ 0 ∧
      LinearIndependent (ZMod 2)
        (fun i : Fin k => (Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {v 0}) (v i.succ))) := by
  let q : E →ₗ[ZMod 2] E ⧸ Submodule.span (ZMod 2) ({v 0} : Set E) :=
    (Submodule.span (ZMod 2) ({v 0} : Set E)).mkQ
  constructor
  · intro hv
    refine ⟨hv.ne_zero 0, ?_⟩
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    have hmem : (∑ i : Fin k, g i • v i.succ) ∈ Submodule.span (ZMod 2) ({v 0} : Set E) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change q (∑ i : Fin k, g i • v i.succ) = 0
      simpa only [map_sum, map_smul, q, Submodule.mkQ_apply] using hg
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    let g' : Fin (k + 1) → ZMod 2 := Fin.cons (-c) g
    have hsum : ∑ i : Fin (k + 1), g' i • v i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [g', Fin.cons_zero, Fin.cons_succ]
      rw [← hc, neg_smul, neg_add_cancel]
    intro i
    have := hv g' hsum i.succ
    simpa [g'] using this
  · rintro ⟨hv0, hq⟩
    rw [Fintype.linearIndependent_iff] at hq ⊢
    intro g hg
    have hqsum : ∑ i : Fin k, g i.succ •
        Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {v 0}) (v i.succ) = 0 := by
      have hmap : q (∑ i : Fin (k + 1), g i • v i) = 0 := by
        rw [hg, map_zero]
      rw [Fin.sum_univ_succ, map_add, map_smul] at hmap
      have hv0q : q (v 0) = 0 :=
        Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span (Set.mem_singleton _))
      rw [hv0q, smul_zero, zero_add, map_sum] at hmap
      simpa only [map_smul, q, Submodule.mkQ_apply] using hmap
    have hsucc : ∀ i : Fin k, g i.succ = 0 := hq (fun i => g i.succ) hqsum
    have h0 : g 0 = 0 := by
      rw [Fin.sum_univ_succ] at hg
      have hrest : ∑ i : Fin k, g i.succ • v i.succ = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hsucc i, zero_smul])
      rw [hrest, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv0
    intro i
    refine Fin.cases h0 hsucc i

lemma sum_ordered_bases_succ {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (k : ℕ) (x : E → ℝ) :
    (∑ v : {v : Fin (k + 1) → E // LinearIndependent (ZMod 2) v}, ∏ i : Fin (k + 1), x (v.1 i)) =
      ∑ u ∈ Finset.univ.filter (fun e : E => e ≠ 0),
        x u * ∑ w : {w : Fin k → (E ⧸ Submodule.span (ZMod 2) {u}) // LinearIndependent (ZMod 2) w},
          ∏ i : Fin k,
            (∑ e ∈ Finset.univ.filter
              (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i),
              x e) := by
  let S := {v : Fin (k + 1) → E // LinearIndependent (ZMod 2) v}
  let T := Σ u : {u : E // u ≠ 0},
    Σ w : {w : Fin k → (E ⧸ Submodule.span (ZMod 2) {u.1}) // LinearIndependent (ZMod 2) w},
      ∀ i : Fin k, {e : E // Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u.1}) e = w.1 i}
  let eST : S ≃ T :=
    { toFun := fun v =>
        let h := (linearIndependent_cons_iff v.1).mp v.2
        ⟨⟨v.1 0, h.1⟩,
          ⟨⟨fun i => Submodule.Quotient.mk (v.1 i.succ), h.2⟩,
            fun i => ⟨v.1 i.succ, rfl⟩⟩⟩
      invFun := fun ⟨u, w, f⟩ =>
        ⟨Fin.cons u.1 (fun i => (f i).1), by
          rw [linearIndependent_cons_iff]
          refine ⟨u.2, ?_⟩
          change LinearIndependent (ZMod 2)
            (fun i : Fin k => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u.1}) (f i).1)
          have hfun : (fun i : Fin k => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u.1}) (f i).1) = w.1 :=
            funext (fun i => (f i).2)
          rw [hfun]
          exact w.2⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext i
        refine Fin.cases rfl (fun j => rfl) i
      right_inv := fun ⟨u, w, f⟩ => by
        refine Sigma.ext (Subtype.ext rfl) (heq_of_eq ?_)
        have hw : (fun i : Fin k => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u.1}) (f i).1) = w.1 :=
          funext (fun i => (f i).2)
        refine Sigma.ext (Subtype.ext hw) ?_
        have h_heq : ∀ (w1 w2 : Fin k → (E ⧸ Submodule.span (ZMod 2) {u.1})) (h : w1 = w2)
            (f1 : ∀ i, {e : E // Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u.1}) e = w1 i})
            (f2 : ∀ i, {e : E // Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u.1}) e = w2 i}),
            (∀ i, (f1 i).1 = (f2 i).1) → HEq f1 f2 := by
          rintro w1 _ rfl f1 f2 h
          rw [heq_iff_eq]
          funext i
          exact Subtype.ext (h i)
        exact h_heq _ _ hw _ _ (fun _ => rfl) }
  have h1 : (∑ v : S, ∏ i : Fin (k + 1), x (v.1 i)) =
      ∑ t : T, x t.1.1 * ∏ i : Fin k, x (t.2.2 i).1 := by
    rw [Fintype.sum_equiv eST]
    intro v
    rw [Fin.prod_univ_succ]
    rfl
  rw [h1]
  rw [Fintype.sum_sigma]
  let F : E → ℝ := fun u =>
    ∑ p : Σ w : {w : Fin k → (E ⧸ Submodule.span (ZMod 2) {u}) // LinearIndependent (ZMod 2) w},
      ∀ i : Fin k, {e : E // Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i},
      x u * ∏ i : Fin k, x (p.2 i).1
  have h2 : (∑ u : {u : E // u ≠ 0}, F u.1) =
      ∑ u ∈ Finset.univ.filter (fun e : E => e ≠ 0),
        x u * ∑ w : {w : Fin k → (E ⧸ Submodule.span (ZMod 2) {u}) // LinearIndependent (ZMod 2) w},
          ∏ i : Fin k,
            (∑ e ∈ Finset.univ.filter
              (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i),
              x e) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun e : E => e ≠ 0)) (fun _ => by simp) F]
    apply Finset.sum_congr rfl
    intro u _
    dsimp only [F]
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only
    rw [← Fintype.prod_sum (fun i (e : {e : E // Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i}) => x e.1)]
    apply Finset.prod_congr rfl
    intro i _
    exact (Finset.sum_subtype
      (Finset.univ.filter (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i))
      (fun _ => by simp) x).symm
  exact h2

lemma sum_quotient_nonzero {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (x : E → ℝ) {u : E} (hu : u ≠ 0) :
    (∑ w ∈ Finset.univ.filter (fun w : E ⧸ Submodule.span (ZMod 2) {u} => w ≠ 0),
      ∑ e ∈ Finset.univ.filter
        (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w), x e) =
    (∑ e ∈ Finset.univ.filter (fun e : E => e ≠ 0), x e) - x u := by
  let q : E → E ⧸ Submodule.span (ZMod 2) {u} := Submodule.Quotient.mk
  have hLHS : (∑ w ∈ Finset.univ.filter (fun w => w ≠ 0),
      ∑ e ∈ Finset.univ.filter (fun e : E => q e = w), x e) =
      ∑ e ∈ Finset.univ.filter (fun e : E => q e ≠ 0), x e := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hq; exact ⟨q e, hq, rfl⟩
    · intro w1 _ w2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact hne (he1.symm.trans he2)
  rw [hLHS]
  have hfilt : Finset.univ.filter (fun e : E => q e ≠ 0) =
      (Finset.univ.filter (fun e : E => e ≠ 0)).erase u := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, q]
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨fun heu => h ⟨1, by rw [one_smul, heu]⟩, fun he0 => h ⟨0, by rw [zero_smul, he0]⟩⟩
    · rintro ⟨heu, he0⟩ ⟨c, hc⟩
      have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> [left; right] <;> rfl
      rcases hc01 with rfl | rfl
      · simp only [zero_smul] at hc; exact he0 hc.symm
      · simp only [one_smul] at hc; exact heu hc.symm
  rw [hfilt]
  exact Finset.sum_erase_eq_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)

lemma prod_shift_two (k : ℕ) :
    ((2 : ℝ) ^ (k + 1) - 1) * (2 : ℝ) ^ k * (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i)) =
      ∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ (k + 1) - 2 ^ i) := by
  rw [Finset.prod_range_succ']
  simp only [pow_zero]
  have hmul : (2 : ℝ) ^ k * (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i)) =
      ∏ i ∈ Finset.range k, ((2 : ℝ) ^ (k + 1) - 2 ^ (i + 1)) := by
    calc (2 : ℝ) ^ k * (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i))
        = (∏ _i ∈ Finset.range k, (2 : ℝ)) * (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i)) := by
            rw [Finset.prod_const, Finset.card_range]
      _ = ∏ i ∈ Finset.range k, ((2 : ℝ) * ((2 : ℝ) ^ k - 2 ^ i)) := by
            rw [← Finset.prod_mul_distrib]
      _ = ∏ i ∈ Finset.range k, ((2 : ℝ) ^ (k + 1) - 2 ^ (i + 1)) := by
            apply Finset.prod_congr rfl
            intro i _
            ring
  rw [mul_assoc, hmul, mul_comm]

lemma ordered_bases_sum_le :
    ∀ k : ℕ, 1 ≤ k →
    ∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E],
      Module.finrank (ZMod 2) E = k →
      ∀ (x : E → ℝ), (∀ v : E, v ≠ 0 → 0 ≤ x v) →
      (∑ v : {v : Fin k → E // LinearIndependent (ZMod 2) v}, ∏ i : Fin k, x (v.1 i)) ≤
        (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i)) *
          ((∑ v ∈ Finset.univ.filter (fun e : E => e ≠ 0), x v) / ((2 : ℝ) ^ k - 1)) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro E _ _ _ hdim x hx
    by_cases hm : m = 0
    · subst hm
      have hcard_nz : (Finset.univ.filter (fun e : E => e ≠ 0)).card = 1 := by
        simpa using card_nonzero_vec_space hdim
      have hsum : (∑ v : {v : Fin 1 → E // LinearIndependent (ZMod 2) v}, ∏ i : Fin 1, x (v.1 i)) =
          ∑ v ∈ Finset.univ.filter (fun e : E => e ≠ 0), x v := by
        let e1 : {v : Fin 1 → E // LinearIndependent (ZMod 2) v} ≃ {u : E // u ≠ 0} :=
          { toFun := fun v => ⟨v.1 0, v.2.ne_zero 0⟩
            invFun := fun u => ⟨fun _ => u.1, by
              rw [Fintype.linearIndependent_iff]
              intro g hg i
              fin_cases i
              simpa [u.2] using hg⟩
            left_inv := fun v => by apply Subtype.ext; funext i; fin_cases i; rfl
            right_inv := fun u => by apply Subtype.ext; rfl }
        rw [Fintype.sum_equiv e1 _ (fun u => x u.1) (fun v => by simp [e1])]
        exact (Finset.sum_subtype (Finset.univ.filter (fun e : E => e ≠ 0)) (fun _ => by simp) x).symm
      rw [hsum]
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hstep1 := sum_ordered_bases_succ m x
      rw [hstep1]
      set S := ∑ v ∈ Finset.univ.filter (fun e : E => e ≠ 0), x v
      have h1 : (∑ u ∈ Finset.univ.filter (fun e : E => e ≠ 0),
          x u * ∑ w : {w : Fin m → (E ⧸ Submodule.span (ZMod 2) {u}) // LinearIndependent (ZMod 2) w},
            ∏ i : Fin m,
              (∑ e ∈ Finset.univ.filter
                (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i),
                x e)) ≤
          ∑ u ∈ Finset.univ.filter (fun e : E => e ≠ 0),
            x u * ((∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i)) *
              ((S - x u) / ((2 : ℝ) ^ m - 1)) ^ m) := by
        apply Finset.sum_le_sum
        intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
        apply mul_le_mul_of_nonneg_left _ (hx u hu0)
        have hdimQ : Module.finrank (ZMod 2) (E ⧸ Submodule.span (ZMod 2) {u}) = m :=
          finrank_quotient_span_singleton hdim hu0
        let y : (E ⧸ Submodule.span (ZMod 2) {u}) → ℝ := fun w =>
          ∑ e ∈ Finset.univ.filter
            (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w), x e
        have hy : ∀ w : E ⧸ Submodule.span (ZMod 2) {u}, w ≠ 0 → 0 ≤ y w := by
          intro w hw
          apply Finset.sum_nonneg
          intro e he
          have heq : Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w :=
            (Finset.mem_filter.mp he).2
          have he0 : e ≠ 0 := by
            intro h0; rw [h0, Submodule.Quotient.mk_zero] at heq; exact hw heq.symm
          exact hx e he0
        have hih := ih hm1 (E ⧸ Submodule.span (ZMod 2) {u}) hdimQ y hy
        have hy_sum : (∑ w ∈ Finset.univ.filter (fun w : E ⧸ Submodule.span (ZMod 2) {u} => w ≠ 0), y w) =
            S - x u := sum_quotient_nonzero x hu0
        rw [hy_sum] at hih
        exact hih
      have h2 : (∑ u ∈ Finset.univ.filter (fun e : E => e ≠ 0),
          x u * ((∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i)) *
            ((S - x u) / ((2 : ℝ) ^ m - 1)) ^ m)) =
          ((∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i)) / ((2 : ℝ) ^ m - 1) ^ m) *
            ∑ u ∈ Finset.univ.filter (fun e : E => e ≠ 0), x u * (S - x u) ^ m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [div_pow]
        ring
      have hcoeff_nonneg : 0 ≤ (∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i)) / ((2 : ℝ) ^ m - 1) ^ m := by
        have hnum : 0 ≤ ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i) := by
          apply Finset.prod_nonneg
          intro i hi
          have him : i < m := Finset.mem_range.mp hi
          have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m :=
            pow_le_pow_right₀ (by norm_num) (le_of_lt him)
          linarith
        have hden : 0 < ((2 : ℝ) ^ m - 1) := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
          linarith
        positivity
      have h3 := sum_tangent_bound (Finset.univ.filter (fun e : E => e ≠ 0)) (m + 1)
        (by omega) (card_nonzero_vec_space hdim) x (fun u hu => hx u (Finset.mem_filter.mp hu).2)
      simp only [Nat.add_sub_cancel] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hcoeff_nonneg
      have hcast_m1 : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        push_cast
        rfl
      have hden_m : (2 : ℝ) ^ m - 1 ≠ 0 := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
        linarith
      have hden_m1 : (2 : ℝ) ^ (m + 1) - 1 ≠ 0 := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hRHS_eq :
          ((∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i)) / ((2 : ℝ) ^ m - 1) ^ m) *
            (S ^ (m + 1) * ((((2 ^ (m + 1) - 1 : ℕ) : ℝ) - 1) / ((2 ^ (m + 1) - 1 : ℕ) : ℝ)) ^ m) =
          (∏ i ∈ Finset.range (m + 1), ((2 : ℝ) ^ (m + 1) - 2 ^ i)) *
            (S / ((2 : ℝ) ^ (m + 1) - 1)) ^ (m + 1) := by
        rw [hcast_m1]
        have hsub2 : ((2 : ℝ) ^ (m + 1) - 1) - 1 = 2 * ((2 : ℝ) ^ m - 1) := by ring
        rw [hsub2, div_pow, mul_pow, div_pow, ← prod_shift_two m]
        have hpow_m1 : ((2 : ℝ) ^ (m + 1) - 1) ^ (m + 1) =
            ((2 : ℝ) ^ (m + 1) - 1) ^ m * ((2 : ℝ) ^ (m + 1) - 1) := by rw [pow_succ]
        rw [hpow_m1]
        field_simp [hden_m, hden_m1]
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ _ := h4
        _ = _ := hRHS_eq

lemma card_fiber_quotient_span {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {u : E} (hu : u ≠ 0) (w : E ⧸ Submodule.span (ZMod 2) {u}) :
    (Finset.univ.filter (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w)).card = 2 := by
  obtain ⟨e0, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  have hset : Finset.univ.filter
      (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e =
        Submodule.Quotient.mk e0) = {e0, e0 + u} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [Submodule.Quotient.eq, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> [left; right] <;> rfl
      rcases hc01 with rfl | rfl
      · simp only [zero_smul] at hc
        left; exact sub_eq_zero.mp hc.symm
      · simp only [one_smul] at hc
        right
        have h1 : e = e0 + u := by
          have := eq_add_of_sub_eq hc.symm
          rw [add_comm] at this
          exact this
        exact h1
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  rw [hset, Finset.card_pair]
  intro h
  have : u = 0 := by
    have := eq_sub_of_add_eq' h.symm
    simpa using this
  exact hu this

lemma card_ordered_bases :
    ∀ k : ℕ, 1 ≤ k →
    ∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E],
      Module.finrank (ZMod 2) E = k →
      (Fintype.card {v : Fin k → E // LinearIndependent (ZMod 2) v} : ℝ) =
        ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro E _ _ _ hdim
    by_cases hm : m = 0
    · subst hm
      have hsum : (Fintype.card {v : Fin 1 → E // LinearIndependent (ZMod 2) v} : ℝ) =
          (Finset.univ.filter (fun e : E => e ≠ 0)).card := by
        let e1 : {v : Fin 1 → E // LinearIndependent (ZMod 2) v} ≃ {u : E // u ≠ 0} :=
          { toFun := fun v => ⟨v.1 0, v.2.ne_zero 0⟩
            invFun := fun u => ⟨fun _ => u.1, by
              rw [Fintype.linearIndependent_iff]
              intro g hg i
              fin_cases i
              simpa [u.2] using hg⟩
            left_inv := fun v => by apply Subtype.ext; funext i; fin_cases i; rfl
            right_inv := fun u => by apply Subtype.ext; rfl }
        rw [Fintype.card_congr e1]
        simp [Fintype.card_subtype]
      rw [hsum, card_nonzero_vec_space hdim]
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hstep := sum_ordered_bases_succ m (fun _ : E => (1 : ℝ))
      simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, one_mul] at hstep
      rw [hstep]
      have hterm : ∀ u ∈ Finset.univ.filter (fun e : E => e ≠ 0),
          (∑ w : {w : Fin m → (E ⧸ Submodule.span (ZMod 2) {u}) // LinearIndependent (ZMod 2) w},
            ∏ i : Fin m,
              ((Finset.univ.filter
                (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i)).card : ℝ)) =
          (2 : ℝ) ^ m * ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i) := by
        intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
        have hdimQ : Module.finrank (ZMod 2) (E ⧸ Submodule.span (ZMod 2) {u}) = m :=
          finrank_quotient_span_singleton hdim hu0
        have hprod : ∀ w : {w : Fin m → (E ⧸ Submodule.span (ZMod 2) {u}) // LinearIndependent (ZMod 2) w},
            (∏ i : Fin m,
              ((Finset.univ.filter
                (fun e : E => Submodule.Quotient.mk (p := Submodule.span (ZMod 2) {u}) e = w.1 i)).card : ℝ)) =
            (2 : ℝ) ^ m := by
          intro w
          simp only [card_fiber_quotient_span hu0, Nat.cast_ofNat, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        simp_rw [hprod]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih hm1 _ hdimQ, mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_nonzero_vec_space hdim]
      have hcast : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        push_cast; rfl
      rw [hcast, ← mul_assoc, prod_shift_two m]

lemma factorial_mul_infoSets {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (Nat.factorial k : ℝ) * (infoSets G : ℝ) =
      ∑ v : {v : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) v},
        ∏ i : Fin k, ((Finset.univ.filter (fun j : Fin n => G.transpose j = v.1 i)).card : ℝ) := by
  let col : Fin n → (Fin k → ZMod 2) := fun j => G.transpose j
  let OrdInfo := {f : Fin k → Fin n // LinearIndependent (ZMod 2) (fun i => col (f i))}
  let UnordInfo := {S : Finset (Fin n) // S.card = k ∧ LinearIndependent (ZMod 2) (fun j : S => col j.1)}
  have hinfo : infoSets G = Fintype.card UnordInfo := by
    unfold infoSets
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    rfl
  let e1 : OrdInfo ≃ Σ S : UnordInfo, (Fin k ≃ S.1) :=
    { toFun := fun f =>
        have hinj : Function.Injective f.1 := by
          intro i1 i2 h
          exact f.2.injective (congrArg col h)
        let S : Finset (Fin n) := Finset.univ.image f.1
        have hScard : S.card = k := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        let ef : Fin k ≃ S :=
          Equiv.ofBijective (fun i => ⟨f.1 i, Finset.mem_image_of_mem f.1 (Finset.mem_univ i)⟩)
            ⟨fun i1 i2 h => hinj (congrArg Subtype.val h),
             fun ⟨j, hj⟩ => by
               rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
               exact ⟨i, rfl⟩⟩
        have hSli : LinearIndependent (ZMod 2) (fun j : S => col j.1) := by
          have : (fun j : S => col j.1) = (fun i => col (f.1 i)) ∘ ef.symm := by
            funext j
            change col j.1 = col (ef (ef.symm j)).1
            rw [ef.apply_symm_apply]
          rw [this]
          exact f.2.comp ef.symm ef.symm.injective
        ⟨⟨S, hScard, hSli⟩, ef⟩
      invFun := fun ⟨S, ef⟩ =>
        ⟨fun i => (ef i).1, S.2.2.comp ef ef.injective⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        rfl
      right_inv := fun ⟨S, ef⟩ => by
        have hSeq : Finset.univ.image (fun i : Fin k => (ef i).1) = S.1 := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (ef i).2
          · intro hj; exact ⟨ef.symm ⟨j, hj⟩, by simp⟩
        refine Sigma.ext (Subtype.ext hSeq) ?_
        have h_heq : ∀ (A B : Finset (Fin n)) (h : A = B) (eA : Fin k ≃ A) (eB : Fin k ≃ B),
            (∀ i, (eA i).1 = (eB i).1) → HEq eA eB := by
          rintro A _ rfl eA eB h
          rw [heq_iff_eq]
          exact Equiv.ext (fun i => Subtype.ext (h i))
        exact h_heq _ _ hSeq _ _ (fun _ => rfl) }
  let e2 : OrdInfo ≃
      Σ v : {v : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) v},
        ∀ i : Fin k, {j : Fin n // col j = v.1 i} :=
    { toFun := fun f => ⟨⟨fun i => col (f.1 i), f.2⟩, fun i => ⟨f.1 i, rfl⟩⟩
      invFun := fun ⟨v, g⟩ =>
        ⟨fun i => (g i).1, by
          have hfun : (fun i => col (g i).1) = v.1 := by funext i; exact (g i).2
          rw [hfun]; exact v.2⟩
      left_inv := fun f => by apply Subtype.ext; funext i; rfl
      right_inv := fun ⟨v, g⟩ => by
        have hv : (fun i => col (g i).1) = v.1 := by funext i; exact (g i).2
        refine Sigma.ext (Subtype.ext hv) ?_
        have h_heq2 : ∀ (v1 v2 : Fin k → (Fin k → ZMod 2)) (h : v1 = v2)
            (g1 : ∀ i, {j : Fin n // col j = v1 i}) (g2 : ∀ i, {j : Fin n // col j = v2 i}),
            (∀ i, (g1 i).1 = (g2 i).1) → HEq g1 g2 := by
          rintro v1 _ rfl g1 g2 h
          rw [heq_iff_eq]
          funext i
          exact Subtype.ext (h i)
        exact h_heq2 _ _ hv _ _ (fun _ => rfl) }
  have hcard1 : Fintype.card OrdInfo = Nat.factorial k * infoSets G := by
    rw [Fintype.card_congr e1, Fintype.card_sigma, hinfo]
    have hterm : ∀ S : UnordInfo, Fintype.card (Fin k ≃ S.1) = Nat.factorial k := by
      intro S
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [S.2.1])).symm, Fintype.card_fin]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcard2 : Fintype.card OrdInfo =
      ∑ v : {v : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) v},
        ∏ i : Fin k, (Finset.univ.filter (fun j : Fin n => col j = v.1 i)).card := by
    rw [Fintype.card_congr e2, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.card_subtype]
  have hnat : Nat.factorial k * infoSets G =
      ∑ v : {v : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) v},
        ∏ i : Fin k, (Finset.univ.filter (fun j : Fin n => col j = v.1 i)).card :=
    hcard1.symm.trans hcard2
  have hreal : ((Nat.factorial k * infoSets G : ℕ) : ℝ) =
      ((∑ v : {v : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) v},
        ∏ i : Fin k, (Finset.univ.filter (fun j : Fin n => col j = v.1 i)).card : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  simpa [col, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod] using hreal

lemma sum_col_counts_le {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (∑ v ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ≠ 0),
      ((Finset.univ.filter (fun j : Fin n => G.transpose j = v)).card : ℝ)) ≤ (n : ℝ) := by
  have hle : (∑ v ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ≠ 0),
      (Finset.univ.filter (fun j : Fin n => G.transpose j = v)).card) ≤
      ∑ v : Fin k → ZMod 2, (Finset.univ.filter (fun j : Fin n => G.transpose j = v)).card :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have htot : (∑ v : Fin k → ZMod 2,
      (Finset.univ.filter (fun j : Fin n => G.transpose j = v)).card) = n := by
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.univ.biUnion (fun v : Fin k → ZMod 2 =>
          Finset.univ.filter (fun j : Fin n => G.transpose j = v))) = Finset.univ := by
        ext j; simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hne (hj1.symm.trans hj2)
  exact_mod_cast le_trans hle (le_of_eq htot)

end OMA.P_mo_234811

theorem OMA.solution : type_of% @OMA.S_mo_234811.main := by
  intro n k hk hkn
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  constructor
  · intro G _
    have h1 := OMA.P_mo_234811.factorial_mul_infoSets G
    let x : (Fin k → ZMod 2) → ℝ := fun v =>
      ((Finset.univ.filter (fun j : Fin n => G.transpose j = v)).card : ℝ)
    have hx : ∀ v : Fin k → ZMod 2, v ≠ 0 → 0 ≤ x v := fun _ _ => Nat.cast_nonneg _
    have h2 : (∑ v : {v : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) v}, ∏ i : Fin k, x (v.1 i)) ≤
        (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i)) *
          ((∑ v ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ≠ 0), x v) / ((2 : ℝ) ^ k - 1)) ^ k := by
      convert OMA.P_mo_234811.ordered_bases_sum_le k hk (Fin k → ZMod 2)
        (Module.finrank_fin_fun (ZMod 2)) x hx using 4
      congr 1; ext v; simp
    have h3 : (∑ v ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ≠ 0), x v) ≤ (n : ℝ) :=
      OMA.P_mo_234811.sum_col_counts_le G
    have h4 : ((∑ v ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ≠ 0), x v) /
        ((2 : ℝ) ^ k - 1)) ^ k ≤ ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
      apply pow_le_pow_left₀
      · apply div_nonneg (Finset.sum_nonneg (fun v hv => hx v (Finset.mem_filter.mp hv).2))
          (le_of_lt hden_pos)
      · exact div_le_div_of_nonneg_right h3 (le_of_lt hden_pos)
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
      apply Finset.prod_nonneg
      intro i hi
      have him : i < k := Finset.mem_range.mp hi
      have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt him)
      linarith
    have h5 : (Nat.factorial k : ℝ) * (infoSets G : ℝ) ≤
        (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i)) * ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k :=
      le_trans (le_of_eq h1) (le_trans h2 (mul_le_mul_of_nonneg_left h4 hprod_nonneg))
    unfold pgBases
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos, mul_comm]
    exact h5
  · rintro ⟨q, hnq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq' : q = 0 := by omega
      rw [hq', mul_zero] at hnq
      omega
    have hcard_nz : Fintype.card {v : Fin k → ZMod 2 // v ≠ 0} = 2 ^ k - 1 := by
      rw [Fintype.card_subtype]
      have h := OMA.P_mo_234811.card_nonzero_vec_space (E := Fin k → ZMod 2)
        (Module.finrank_fin_fun (ZMod 2))
      simpa using h
    let eV : Fin (2 ^ k - 1) ≃ {v : Fin k → ZMod 2 // v ≠ 0} :=
      (Fintype.equivFinOfCardEq hcard_nz).symm
    let eN : Fin n ≃ Fin (2 ^ k - 1) × Fin q :=
      (finCongr hnq).trans finProdFinEquiv.symm
    let G : Matrix (Fin k) (Fin n) (ZMod 2) := fun i j => (eV (eN j).1).1 i
    refine ⟨G, ?_, ?_⟩
    · have hcol : ∀ j : Fin n, G.transpose j = (eV (eN j).1).1 := fun j => rfl
      have hrange : LinearMap.range G.mulVecLin = ⊤ := by
        rw [eq_top_iff]
        intro v _
        by_cases hv : v = 0
        · rw [hv]; exact zero_mem _
        · let r : Fin (2 ^ k - 1) := eV.symm ⟨v, hv⟩
          let j : Fin n := eN.symm (r, ⟨0, hq_pos⟩)
          refine ⟨Pi.single j 1, ?_⟩
          funext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          change G.transpose j i = v i
          rw [hcol j, Equiv.apply_symm_apply]
          simp only [r, Equiv.apply_symm_apply]
      unfold Matrix.rank
      rw [hrange, finrank_top, Module.finrank_fin_fun]
    · have h1 := OMA.P_mo_234811.factorial_mul_infoSets G
      have hcount : ∀ v : Fin k → ZMod 2, v ≠ 0 →
          (Finset.univ.filter (fun j : Fin n => G.transpose j = v)).card = q := by
        intro v hv
        let r : Fin (2 ^ k - 1) := eV.symm ⟨v, hv⟩
        have hbij : {j : Fin n // G.transpose j = v} ≃ Fin q :=
          { toFun := fun j => (eN j.1).2
            invFun := fun s => ⟨eN.symm (r, s), by
              change (eV (eN (eN.symm (r, s))).1).1 = v
              rw [Equiv.apply_symm_apply]
              simp only [r, Equiv.apply_symm_apply]⟩
            left_inv := fun j => by
              apply Subtype.ext
              have hr : (eN j.1).1 = r := by
                apply eV.injective
                apply Subtype.ext
                have hj : (eV (eN j.1).1).1 = v := j.2
                simpa [r] using hj
              calc eN.symm (r, (eN j.1).2) = eN.symm ((eN j.1).1, (eN j.1).2) := by rw [hr]
                _ = j.1 := eN.symm_apply_apply j.1
            right_inv := fun s => by simp }
        rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_fin]
      have hterm : ∀ v : {v : Fin k → (Fin k → ZMod 2) // LinearIndependent (ZMod 2) v},
          (∏ i : Fin k, ((Finset.univ.filter (fun j : Fin n => G.transpose j = v.1 i)).card : ℝ)) =
            (q : ℝ) ^ k := by
        intro v
        have hcongr : ∀ i : Fin k,
            ((Finset.univ.filter (fun j : Fin n => G.transpose j = v.1 i)).card : ℝ) = (q : ℝ) :=
          fun i => by rw [hcount (v.1 i) (v.2.ne_zero i)]
        simp_rw [hcongr]
        simp
      simp_rw [hterm] at h1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      rw [OMA.P_mo_234811.card_ordered_bases k hk (Fin k → ZMod 2) (Module.finrank_fin_fun (ZMod 2))] at h1
      have hq_eq : (q : ℝ) = (n : ℝ) / ((2 : ℝ) ^ k - 1) := by
        have hn_real : (n : ℝ) = ((2 : ℝ) ^ k - 1) * (q : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hnq
          rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))] at this
          simpa using this
        rw [hn_real, mul_div_cancel_left₀ _ (ne_of_gt hden_pos)]
      rw [hq_eq] at h1
      unfold pgBases
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hfac_pos), mul_comm]
      exact h1
