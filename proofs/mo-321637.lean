import OMAStatements.S_mo_321637
import Mathlib

namespace OMA.W3015.M

open OMA.S_mo_321637 Filter Topology

/-- The constraint value. -/
noncomputable def V (n : ℕ) (q d a b c : ℝ) (s : Fin n → ℝ) (x w : Fin n → ℝ) : ℝ :=
  ∑ i, w i * (q / (d + d * Real.exp (a * b - a * s i * x i)) - c)

theorem feasible_iff {n : ℕ} {q d a b c t l : ℝ} {s x w : Fin n → ℝ} :
    Feasible n q d a b c t l s x w ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, w i = 0 ∨ w i = 1) ∧
      t ≤ V n q d a b c s x w ∧ ∑ i, x i ≤ l := Iff.rfl

theorem den_pos {d : ℝ} (hd : 0 < d) (e : ℝ) : 0 < d + d * Real.exp e := by
  have := Real.exp_pos e
  positivity

theorem V_cont {n : ℕ} {q d a b c : ℝ} (hd : 0 < d) (s : Fin n → ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => V n q d a b c s p.1 p.2) := by
  unfold V
  refine continuous_finsetSum _ (fun i _ => ?_)
  refine ((continuous_apply i).comp continuous_snd).mul ?_
  refine Continuous.sub ?_ continuous_const
  refine continuous_const.div ?_ (fun p => (den_pos hd _).ne')
  exact continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.sub (continuous_const.mul ((continuous_apply i).comp continuous_fst)))))

section Opt

variable {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} (Adm : (Fin n → ℝ) → Prop)

/-- An optimal point among admissible selections. -/
def IsOpt (x w : Fin n → ℝ) : Prop :=
  Adm w ∧ Feasible n q d a b c t l s x w ∧
    ∀ x' w', Adm w' → Feasible n q d a b c t l s x' w' → ∑ i, x i ≤ ∑ i, x' i

theorem exists_opt (hd : 0 < d) (hAdm : IsClosed {w | Adm w})
    (hne : ∃ x w, Adm w ∧ Feasible n q d a b c t l s x w) :
    ∃ x w, IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l) (s := s) Adm x w := by
  set S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | Adm p.2 ∧ Feasible n q d a b c t l s p.1 p.2} with hS
  have hclosed : IsClosed S := by
    have e : S = (Prod.snd ⁻¹' {w | Adm w}) ∩
        ((⋂ i, {p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.1 i}) ∩
        ((⋂ i, ({p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 i = 0} ∪
          {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 i = 1})) ∩
          ({p : (Fin n → ℝ) × (Fin n → ℝ) | t ≤ V n q d a b c s p.1 p.2} ∩
            {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ i, p.1 i ≤ l}))) := by
      ext p
      simp only [hS, Set.mem_ofPred_eq, feasible_iff, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_iInter, Set.mem_union]
    rw [e]
    refine (hAdm.preimage continuous_snd).inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        ((continuous_apply i).comp continuous_fst)
    · exact isClosed_iInter fun i =>
        (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).union
          (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)
    · exact isClosed_le continuous_const (V_cont hd s)
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp continuous_fst) continuous_const
  have hbdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max l 1, fun p hp => ?_⟩
    obtain ⟨_, hx0, hw, _, hl⟩ := hp
    rw [Prod.norm_def]
    refine max_le_max ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (le_trans (Finset.sum_nonneg fun i _ => hx0 i) hl)).2
        fun i => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hx0 i)]
      exact le_trans (Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)) hl
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rcases hw i with h | h <;> simp [h]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨x, w, hxw⟩ := hne
  have hne' : S.Nonempty := ⟨(x, w), hxw⟩
  obtain ⟨p, hp, hmin⟩ := hcpt.exists_isMinOn hne'
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst).continuousOn
  refine ⟨p.1, p.2, hp.1, hp.2, fun x' w' ha' hf' => ?_⟩
  exact hmin (show (x', w') ∈ S from ⟨ha', hf'⟩)

variable {Adm}

theorem improve (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
      (s := s) Adm x w) (δ : Fin n → ℝ) (hδ : ∑ i, δ i < 0)
    (hδ0 : ∀ k, x k = 0 → 0 ≤ δ k)
    (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), t ≤ V n q d a b c s (fun k => x k + ε * δ k) w) : False := by
  obtain ⟨hA, ⟨hx0, hw, hV, hl⟩, hmin⟩ := hopt
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ x k + ε * δ k := by
    rw [Filter.eventually_all]
    intro k
    rcases (hx0 k).lt_or_eq with h | h
    · have hc : Continuous fun ε : ℝ => x k + ε * δ k := by fun_prop
      have : ∀ᶠ ε in 𝓝 (0 : ℝ), (fun _ => (0 : ℝ)) ε < x k + ε * δ k :=
        continuousAt_const.eventually_lt hc.continuousAt (by simpa using h)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε hε => hε.le
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← h, zero_add]
      exact mul_nonneg (le_of_lt hε) (hδ0 k h.symm)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε3⟩ := ((hev.and hpos).and self_mem_nhdsWithin).exists
  have hsum : ∑ k, (x k + ε * δ k) = ∑ k, x k + ε * ∑ k, δ k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hlt : ∑ k, (x k + ε * δ k) < ∑ k, x k := by
    rw [hsum]
    have : ε * ∑ k, δ k < 0 := mul_neg_of_pos_of_neg hε3 hδ
    linarith
  have := hmin (fun k => x k + ε * δ k) w hA ⟨hε2, hw, hε1, by linarith⟩
  linarith

theorem opt_sel (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
      (s := s) Adm x w) (i : Fin n) (hi : 0 < x i) : w i = 1 := by
  rcases (feasible_iff.1 hopt.2.1).2.1 i with h | h
  · exfalso
    apply improve hopt (fun k => if k = i then -1 else 0)
    · simp
    · intro k hk
      by_cases hki : k = i
      · subst hki
        linarith
      · simp [hki]
    · refine Eventually.of_forall fun ε => ?_
      convert (feasible_iff.1 hopt.2.1).2.2.1 using 1
      unfold V
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki
        rw [h, zero_mul, zero_mul]
      · simp [hki]
  · exact h

theorem opt_tight (hd : 0 < d) (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c)
      (t := t) (l := l) (s := s) Adm x w) (i : Fin n) (hi : 0 < x i) :
    V n q d a b c s x w = t := by
  rcases (feasible_iff.1 hopt.2.1).2.2.1.lt_or_eq with h | h
  · exfalso
    apply improve hopt (fun k => if k = i then -1 else 0)
    · simp
    · intro k hk
      by_cases hki : k = i
      · subst hki
        linarith
      · simp [hki]
    · have hc : Continuous fun ε : ℝ =>
          V n q d a b c s (fun k => x k + ε * (if k = i then -1 else 0)) w :=
        (V_cont hd s).comp (Continuous.prodMk (continuous_pi fun k => by fun_prop)
          continuous_const)
      have : ∀ᶠ ε in 𝓝 (0 : ℝ), (fun _ => t) ε < V n q d a b c s
          (fun k => x k + ε * (if k = i then -1 else 0)) w :=
        continuousAt_const.eventually_lt hc.continuousAt (by simpa using h)
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε hε => hε.le
  · exact h.symm

end Opt


/-- The derivative of one constraint term. -/
noncomputable def Mk (q d a b : ℝ) (sk z : ℝ) : ℝ :=
  q * (d * Real.exp (a * b - a * sk * z) * (a * sk)) / (d + d * Real.exp (a * b - a * sk * z)) ^ 2

theorem term_hasDerivAt {q d a b c : ℝ} (hd : 0 < d) (sk z : ℝ) :
    HasDerivAt (fun z => q / (d + d * Real.exp (a * b - a * sk * z)) - c) (Mk q d a b sk z) z := by
  have hE : HasDerivAt (fun z => a * b - a * sk * z) (-(a * sk)) z := by
    have := ((hasDerivAt_id z).const_mul (a * sk)).const_sub (a * b)
    simpa using this
  have hden := ((hE.exp).const_mul d).const_add d
  have hF := ((hasDerivAt_const z q).div hden (den_pos hd _).ne').sub_const c
  exact hF.congr_deriv (by unfold Mk; ring)

theorem Mk_pos {q d a b : ℝ} (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) {sk : ℝ} (hs : 0 < sk)
    (z : ℝ) : 0 < Mk q d a b sk z := by
  unfold Mk
  have := Real.exp_pos (a * b - a * sk * z)
  have := den_pos hd (a * b - a * sk * z)
  positivity

section Opt2

variable {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {Adm : (Fin n → ℝ) → Prop}

theorem V_dir_hasDerivAt (hd : 0 < d) (x w δ : Fin n → ℝ) :
    HasDerivAt (fun ε : ℝ => V n q d a b c s (fun k => x k + ε * δ k) w)
      (∑ k, w k * (Mk q d a b (s k) (x k) * δ k)) 0 := by
  unfold V
  apply HasDerivAt.fun_sum
  intro k _
  have hin : HasDerivAt (fun ε : ℝ => x k + ε * δ k) (δ k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ k)).const_add (x k)
  have := ((term_hasDerivAt (q := q) (a := a) (b := b) (c := c) hd (s k) (x k)).comp_of_eq 0 hin
    (by simp)).const_mul (w k)
  exact this

theorem two_point_sum (f : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) (u v : ℝ) :
    ∑ k, f k * (if k = i then u else if k = j then v else 0) = f i * u + f j * v := by
  rw [Finset.sum_eq_add i j hij]
  · simp [hij.symm]
  · intro k _ hk
    simp [hk.1, hk.2]
  · simp
  · simp

theorem two_point_sum' (i j : Fin n) (hij : i ≠ j) (u v : ℝ) :
    ∑ k, (if k = i then u else if k = j then v else (0 : ℝ)) = u + v := by
  have := two_point_sum (fun _ => (1 : ℝ)) i j hij u v
  simpa using this

theorem opt_marg_le (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (hspos : ∀ i, 0 < s i)
    (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
      (s := s) Adm x w) {i j : Fin n} (hij : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
    Mk q d a b (s i) (x i) ≤ Mk q d a b (s j) (x j) := by
  by_contra hlt
  push Not at hlt
  set Mi := Mk q d a b (s i) (x i)
  set Mj := Mk q d a b (s j) (x j)
  have hMj : 0 < Mj := Mk_pos hq hd ha (hspos j) _
  set lam := (Mi / Mj + 1) / 2 with hlam
  have h1 : 1 < lam := by
    rw [hlam]
    have : 1 < Mi / Mj := (one_lt_div hMj).2 hlt
    linarith
  have h2 : lam * Mj < Mi := by
    rw [hlam]
    have : Mi / Mj * Mj = Mi := div_mul_cancel₀ Mi hMj.ne'
    nlinarith
  have hwi := opt_sel hopt i hi
  have hwj := opt_sel hopt j hj
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℝ, δ = fun k => if k = i then 1 else if k = j then -lam else 0 :=
    ⟨_, rfl⟩
  apply improve hopt δ
  · rw [hδ, two_point_sum' i j hij]
    linarith
  · intro k hk
    rw [hδ]
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · subst hkj
        linarith
      · simp [hki, hkj]
  · have hD := V_dir_hasDerivAt (q := q) (a := a) (b := b) (c := c) (s := s) hd x w δ
    have hDv : ∑ k, w k * (Mk q d a b (s k) (x k) * δ k) = 1 * (Mi * 1) + 1 * (Mj * -lam) := by
      rw [hδ]
      have := two_point_sum (fun k => w k * Mk q d a b (s k) (x k)) i j hij 1 (-lam)
      simp only [mul_assoc] at this
      rw [this, hwi, hwj]
    rw [hDv] at hD
    have hDpos : 0 < 1 * (Mi * 1) + 1 * (Mj * -lam) := by nlinarith
    have hsl := hD.tendsto_slope_zero_right
    have hev := hsl.eventually (lt_mem_nhds hDpos)
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε hεpos
    have hV0 := (feasible_iff.1 hopt.2.1).2.2.1
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul] at hε
    have hεpos' : (0 : ℝ) < ε := hεpos
    have : 0 < V n q d a b c s (fun k => x k + ε * δ k) w - V n q d a b c s x w := by
      have h3 := (inv_pos.2 hεpos')
      by_contra hneg
      push Not at hneg
      have := mul_nonpos_of_nonneg_of_nonpos h3.le hneg
      linarith
    linarith

theorem opt_marg_eq (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (hspos : ∀ i, 0 < s i)
    (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
      (s := s) Adm x w) {i j : Fin n} (hi : 0 < x i) (hj : 0 < x j) :
    Mk q d a b (s i) (x i) = Mk q d a b (s j) (x j) := by
  by_cases hij : i = j
  · rw [hij]
  · exact le_antisymm (opt_marg_le hq hd ha hspos hopt hij hi hj)
      (opt_marg_le hq hd ha hspos hopt (Ne.symm hij) hj hi)

end Opt2


theorem midpoint_ineq {q d a b c : ℝ} (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) {sk : ℝ}
    (hs : 0 < sk) (z h : ℝ) (hz : sk * z < b) (hh : h ≠ 0) :
    2 * (q / (d + d * Real.exp (a * b - a * sk * z)) - c) <
      (q / (d + d * Real.exp (a * b - a * sk * (z + h))) - c) +
        (q / (d + d * Real.exp (a * b - a * sk * (z - h))) - c) := by
  set E := Real.exp (a * b - a * sk * z) with hE
  set r := Real.exp (a * sk * h) with hr
  have hE1 : 1 < E := by
    rw [hE]
    apply Real.one_lt_exp_iff.2
    nlinarith
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≠ 1 := by
    rw [hr]
    intro h1
    have := Real.exp_eq_one_iff (a * sk * h) |>.1 h1
    rcases mul_eq_zero.1 this with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    · exact hh h2
  have e1 : Real.exp (a * b - a * sk * (z + h)) = E / r := by
    rw [hE, hr, ← Real.exp_sub]
    ring_nf
  have e2 : Real.exp (a * b - a * sk * (z - h)) = E * r := by
    rw [hE, hr, ← Real.exp_add]
    ring_nf
  rw [e1, e2]
  have hE0 : 0 < E := by linarith
  have key : (q / (d + d * (E / r)) - c) + (q / (d + d * (E * r)) - c) -
      2 * (q / (d + d * E) - c) =
      q * E * (E - 1) * (r - 1) ^ 2 / (d * (r + E) * (1 + E * r) * (1 + E)) := by
    field_simp
    ring
  have hpos : 0 < q * E * (E - 1) * (r - 1) ^ 2 / (d * (r + E) * (1 + E * r) * (1 + E)) := by
    have : 0 < (r - 1) ^ 2 := by
      have : r - 1 ≠ 0 := sub_ne_zero.2 hr1
      positivity
    have : 0 < E - 1 := by linarith
    positivity
  linarith

section Opt3

variable {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {Adm : (Fin n → ℝ) → Prop}

theorem opt_one_lower (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (hspos : ∀ i, 0 < s i)
    (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
      (s := s) Adm x w) {i j : Fin n} (hij : i ≠ j) (hi : 0 < x i) (hj : 0 < x j)
    (hbi : s i * x i < b) (hbj : s j * x j < b) : False := by
  obtain ⟨hA, hF, hmin⟩ := hopt
  obtain ⟨hx0, hw, hV, hl⟩ := feasible_iff.1 hF
  have hwi := opt_sel ⟨hA, hF, hmin⟩ i hi
  have hwj := opt_sel ⟨hA, hF, hmin⟩ j hj
  set e0 := min (x i) (x j) / 2 with he0
  have he0p : 0 < e0 := by positivity
  have he0i : e0 < x i := by
    have := min_le_left (x i) (x j)
    linarith
  have he0j : e0 < x j := by
    have := min_le_right (x i) (x j)
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℝ, δ = fun k => if k = i then 1 else if k = j then -1 else 0 :=
    ⟨_, rfl⟩
  have dI : δ i = 1 := by rw [hδ]; simp
  have dJ : δ j = -1 := by rw [hδ]; simp [Ne.symm hij]
  have dK : ∀ k, k ≠ i → k ≠ j → δ k = 0 := by
    intro k h1 h2
    rw [hδ]
    simp [h1, h2]
  set T : Fin n → ℝ → ℝ := fun k z => q / (d + d * Real.exp (a * b - a * s k * z)) - c with hT
  have hVe : ∀ ε : ℝ, V n q d a b c s (fun k => x k + ε * δ k) w =
      ∑ k, w k * T k (x k + ε * δ k) := fun ε => rfl
  have hsum : V n q d a b c s (fun k => x k + e0 * δ k) w +
      V n q d a b c s (fun k => x k + (-e0) * δ k) w - 2 * V n q d a b c s x w =
      (T i (x i + e0) + T i (x i - e0) - 2 * T i (x i)) +
        (T j (x j - e0) + T j (x j + e0) - 2 * T j (x j)) := by
    rw [hVe, hVe]
    unfold V
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_add i j hij]
    · rw [dI, dJ, hwi, hwj]
      simp only [mul_one, one_mul, mul_neg, neg_neg, ← sub_eq_add_neg]
      ring
    · intro k _ hk
      rw [dK k hk.1 hk.2]
      simp only [mul_zero, add_zero]
      ring
    · simp
    · simp
  have mi := midpoint_ineq (c := c) hq hd ha (hspos i) (x i) e0 hbi he0p.ne'
  have mj := midpoint_ineq (c := c) hq hd ha (hspos j) (x j) (-e0) hbj (neg_ne_zero.2 he0p.ne')
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at mj
  have hgt : 0 < V n q d a b c s (fun k => x k + e0 * δ k) w +
      V n q d a b c s (fun k => x k + (-e0) * δ k) w - 2 * V n q d a b c s x w := by
    rw [hsum]
    simp only [hT]
    linarith
  -- one of the two moved points has slack
  have key : ∀ ε : ℝ, |ε| ≤ e0 → t < V n q d a b c s (fun k => x k + ε * δ k) w → False := by
    intro ε hε hlt
    have habs := abs_le.1 hε
    have hx' : ∀ k, 0 ≤ x k + ε * δ k := by
      intro k
      by_cases hki : k = i
      · rw [hki, dI]
        linarith
      · by_cases hkj : k = j
        · rw [hkj, dJ]
          linarith
        · rw [dK k hki hkj, mul_zero, add_zero]
          exact hx0 k
    have hsum0 : ∑ k, (x k + ε * δ k) = ∑ k, x k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hδ, two_point_sum' i j hij]
      ring
    have hopt' : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
        (s := s) Adm (fun k => x k + ε * δ k) w := by
      refine ⟨hA, ⟨hx', hw, hlt.le, by rw [hsum0]; exact hl⟩, fun x'' w'' ha'' hf'' => ?_⟩
      rw [hsum0]
      exact hmin x'' w'' ha'' hf''
    have hpos_i : 0 < x i + ε * δ i := by
      rw [dI]
      linarith
    have := opt_tight hd hopt' i hpos_i
    linarith
  rcases lt_or_ge t (V n q d a b c s (fun k => x k + e0 * δ k) w) with h1 | h1
  · exact key e0 (by rw [abs_of_pos he0p]) h1
  · have : t < V n q d a b c s (fun k => x k + (-e0) * δ k) w := by linarith
    exact key (-e0) (by rw [abs_neg, abs_of_pos he0p]) this

theorem opt_sorted (hs : StrictAnti s) (hspos : ∀ i, 0 < s i)
    (hAdm : ∀ w (i j : Fin n), Adm w → Adm (fun k => w (Equiv.swap i j k)))
    (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
      (s := s) Adm x w) {i j : Fin n} (hij : i < j) : s j * x j ≤ s i * x i := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hA, hF, hmin⟩ := hopt
  obtain ⟨hx0, hw, hV, hl⟩ := feasible_iff.1 hF
  set τ := Equiv.swap i j with hτ
  set x' : Fin n → ℝ := fun k => s (τ k) * x (τ k) / s k with hx'
  set w' : Fin n → ℝ := fun k => w (τ k) with hw'
  have hsx : ∀ k, s k * x' k = s (τ k) * x (τ k) := by
    intro k
    rw [hx']
    field_simp [(hspos k).ne']
  have hVeq : V n q d a b c s x' w' = V n q d a b c s x w := by
    unfold V
    have : ∀ k, w' k * (q / (d + d * Real.exp (a * b - a * s k * x' k)) - c) =
        (fun m => w m * (q / (d + d * Real.exp (a * b - a * s m * x m)) - c)) (τ k) := by
      intro k
      simp only [hw']
      rw [mul_assoc a (s k) (x' k), hsx k, ← mul_assoc]
    rw [Finset.sum_congr rfl (fun k _ => this k)]
    exact Equiv.sum_comp τ (fun m => w m * (q / (d + d * Real.exp (a * b - a * s m * x m)) - c))
  have hne : i ≠ j := ne_of_lt hij
  have hsi : s j < s i := hs hij
  have hdiff : ∑ k, x' k - ∑ k, x k =
      (s j * x j - s i * x i) * (1 / s i - 1 / s j) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_add i j hne]
    · simp only [hx', hτ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      field_simp [(hspos i).ne', (hspos j).ne']
      ring
    · intro k _ hk
      simp only [hx', hτ, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      field_simp [(hspos k).ne']
      ring
    · simp
    · simp
  have hneg : (s j * x j - s i * x i) * (1 / s i - 1 / s j) < 0 := by
    apply mul_neg_of_pos_of_neg (by linarith)
    rw [sub_neg]
    exact one_div_lt_one_div_of_lt (hspos j) hsi
  have hx'0 : ∀ k, 0 ≤ x' k := fun k => div_nonneg
    (mul_nonneg (hspos _).le (hx0 _)) (hspos k).le
  have := hmin x' w' (hAdm w i j hA) ⟨hx'0, fun k => hw (τ k), by show t ≤ V n q d a b c s x' w'; rw [hVeq]; exact hV,
    by linarith⟩
  linarith

end Opt3


/-- The logistic probability. -/
noncomputable def pk (a b y : ℝ) : ℝ := 1 / (1 + Real.exp (a * b - a * y))

theorem pk_pos (a b y : ℝ) : 0 < pk a b y := by
  unfold pk
  have := Real.exp_pos (a * b - a * y)
  positivity

theorem pk_lt_one (a b y : ℝ) : pk a b y < 1 := by
  unfold pk
  have := Real.exp_pos (a * b - a * y)
  rw [div_lt_one (by positivity)]
  linarith

theorem pk_ge_half {a b y : ℝ} (ha : 0 < a) (hy : b ≤ y) : 1 / 2 ≤ pk a b y := by
  unfold pk
  have h1 : Real.exp (a * b - a * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have := Real.exp_pos (a * b - a * y)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem pk_lt_half {a b y : ℝ} (ha : 0 < a) (hy : y < b) : pk a b y < 1 / 2 := by
  unfold pk
  have h1 : 1 < Real.exp (a * b - a * y) := Real.one_lt_exp_iff.2 (by nlinarith)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem Mk_eq {q d a b : ℝ} (hd : 0 < d) (sk z : ℝ) :
    Mk q d a b sk z = q / d * a * (sk * (pk a b (sk * z) * (1 - pk a b (sk * z)))) := by
  unfold Mk pk
  have hE := Real.exp_pos (a * b - a * sk * z)
  rw [show a * (sk * z) = a * sk * z by ring]
  have h1 : (1 + Real.exp (a * b - a * sk * z)) ≠ 0 := by positivity
  have h2 : (d + d * Real.exp (a * b - a * sk * z)) ≠ 0 := (den_pos hd _).ne'
  field_simp
  ring

theorem invSig_pk {a b : ℝ} (ha : 0 < a) (y : ℝ) : invSig a b (pk a b y) = y := by
  unfold invSig pk
  have hE := Real.exp_pos (a * b - a * y)
  have h1 : (1 + Real.exp (a * b - a * y)) ≠ 0 := by positivity
  have e : 1 - 1 / (1 + Real.exp (a * b - a * y)) =
      Real.exp (a * b - a * y) / (1 + Real.exp (a * b - a * y)) := by
    field_simp
    ring
  rw [e, Real.log_div one_ne_zero h1, Real.log_div hE.ne' h1, Real.log_one, Real.log_exp]
  field_simp
  ring

theorem branch_up {sk p : ℝ} (hs : 0 < sk) (hp : 1 / 2 ≤ p) :
    (1 + Real.sqrt (1 - 4 * (sk * (p * (1 - p))) / sk)) / 2 = p := by
  have e : 1 - 4 * (sk * (p * (1 - p))) / sk = (2 * p - 1) ^ 2 := by
    field_simp
    ring
  rw [e, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  ring

theorem branch_low {sk p : ℝ} (hs : 0 < sk) (hp : p < 1 / 2) :
    (1 - Real.sqrt (1 - 4 * (sk * (p * (1 - p))) / sk)) / 2 = p := by
  have e : 1 - 4 * (sk * (p * (1 - p))) / sk = (2 * p - 1) ^ 2 := by
    field_simp
    ring
  rw [e, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
  ring

theorem four_nu_le {sk p : ℝ} (hs : 0 < sk) : 4 * (sk * (p * (1 - p))) ≤ sk := by
  nlinarith [sq_nonneg (2 * p - 1)]

section Final

variable {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ} {Adm : (Fin n → ℝ) → Prop}

theorem structure_opt (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (hs : StrictAnti s)
    (hspos : ∀ i, 0 < s i)
    (hAdm : ∀ w (i j : Fin n), Adm w → Adm (fun k => w (Equiv.swap i j k)))
    (hopt : IsOpt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t) (l := l)
      (s := s) Adm x w) :
    ∃ (m : ℕ) (e : Bool) (ν : ℝ) (m0 : ℕ), m0 ≤ n ∧ m ≤ m0 ∧ (e = true → m < m0) ∧ 0 < ν ∧
      (∀ i : Fin n, ((i : ℕ) < m ∨ ((i : ℕ) = m ∧ e = true)) → 4 * ν ≤ s i) ∧
      candX n a b s m e ν = x ∧ (∀ i : Fin n, 0 < x i ↔ (i : ℕ) < m0) ∧
      (m0 = 0 → m = 0 ∧ e = false) := by
  classical
  have hx0 := (feasible_iff.1 hopt.2.1).1
  set P : ℕ → Prop := fun k => ∀ i : Fin n, (i : ℕ) < k → 0 < x i with hPdef
  set m0 := Nat.findGreatest P n with hm0def
  have hP : P m0 := Nat.findGreatest_spec (P := P) (Nat.zero_le n)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hm0n : m0 ≤ n := Nat.findGreatest_le n
  have hzero : ∀ i : Fin n, m0 ≤ (i : ℕ) → x i = 0 := by
    intro i hi
    have hm0lt : m0 < n := lt_of_le_of_lt hi i.2
    have hnot := Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m0) hm0lt
    simp only [hPdef, not_forall, not_lt] at hnot
    obtain ⟨j, hj1, hj2⟩ := hnot
    have hjm : (j : ℕ) = m0 := by
      by_contra h
      have := hP j (by omega)
      linarith
    have xj0 : x j = 0 := le_antisymm hj2 (hx0 j)
    rcases eq_or_lt_of_le (show (j : ℕ) ≤ i by omega) with h | h
    · rw [show i = j from Fin.ext h.symm]
      exact xj0
    · have := opt_sorted hs hspos hAdm hopt (show j < i from h)
      rw [xj0, mul_zero] at this
      have h2 : x i ≤ 0 := by
        by_contra h3
        push Not at h3
        have := mul_pos (hspos i) h3
        linarith
      exact le_antisymm h2 (hx0 i)
  have hiff : ∀ i : Fin n, 0 < x i ↔ (i : ℕ) < m0 := by
    intro i
    constructor
    · intro h
      by_contra hc
      push Not at hc
      rw [hzero i hc] at h
      exact lt_irrefl _ h
    · exact fun h => hP i h
  rcases Nat.eq_zero_or_pos m0 with h0 | h0
  · refine ⟨0, false, 1, m0, hm0n, Nat.zero_le _, by simp, one_pos, ?_, ?_, hiff, fun _ => ⟨rfl, rfl⟩⟩
    · intro i hi
      simp at hi
    · funext i
      unfold candX
      simp only [Nat.not_lt_zero, if_false, Bool.false_eq_true, and_false]
      exact (hzero i (by omega)).symm
  · set i0 : Fin n := ⟨0, by omega⟩ with hi0
    set L : Fin n := ⟨m0 - 1, by omega⟩ with hL
    have hxi0 : 0 < x i0 := (hiff i0).2 h0
    have hxL : 0 < x L := (hiff L).2 (by simp [hL]; omega)
    set p : Fin n → ℝ := fun i => pk a b (s i * x i) with hp
    set ν := s i0 * (p i0 * (1 - p i0)) with hν
    have hν_eq : ∀ i, 0 < x i → s i * (p i * (1 - p i)) = ν := by
      intro i hi
      have := opt_marg_eq hq hd ha hspos hopt hi hxi0
      rw [Mk_eq hd, Mk_eq hd] at this
      have hc : q / d * a ≠ 0 := by positivity
      exact mul_left_cancel₀ hc this
    have hνpos : 0 < ν := by
      rw [hν]
      have := pk_pos a b (s i0 * x i0)
      have := pk_lt_one a b (s i0 * x i0)
      have := hspos i0
      simp only [hp]
      nlinarith [mul_pos (pk_pos a b (s i0 * x i0)) (sub_pos.2 (pk_lt_one a b (s i0 * x i0)))]
    have h4 : ∀ i, 0 < x i → 4 * ν ≤ s i := by
      intro i hi
      rw [← hν_eq i hi]
      exact four_nu_le (hspos i)
    have hup : ∀ i, 0 < x i → b ≤ s i * x i →
        invSig a b ((1 + Real.sqrt (1 - 4 * ν / s i)) / 2) / s i = x i := by
      intro i hi hb
      rw [← hν_eq i hi, branch_up (hspos i) (pk_ge_half ha hb), invSig_pk ha]
      field_simp [(hspos i).ne']
    have hlow : ∀ i, 0 < x i → s i * x i < b →
        invSig a b ((1 - Real.sqrt (1 - 4 * ν / s i)) / 2) / s i = x i := by
      intro i hi hb
      rw [← hν_eq i hi, branch_low (hspos i) (pk_lt_half ha hb), invSig_pk ha]
      field_simp [(hspos i).ne']
    by_cases hLb : s L * x L < b
    · refine ⟨m0 - 1, true, ν, m0, hm0n, by omega, fun _ => by omega, hνpos, ?_, ?_, hiff,
        fun h => by omega⟩
      · intro i hi
        apply h4
        rw [hiff]
        rcases hi with hi | hi <;> omega
      · funext i
        unfold candX
        by_cases h1 : (i : ℕ) < m0 - 1
        · rw [if_pos h1]
          have hi : 0 < x i := (hiff i).2 (by omega)
          apply hup i hi
          by_contra hcon
          push Not at hcon
          have hne : i ≠ L := by
            intro h
            rw [h, hL] at h1
            simp at h1
          exact opt_one_lower hq hd ha hspos hopt hne hi hxL hcon hLb
        · rw [if_neg h1]
          by_cases h2 : (i : ℕ) = m0 - 1
          · rw [if_pos ⟨h2, rfl⟩]
            have hiL : i = L := Fin.ext (by simp [hL, h2])
            rw [hiL]
            exact hlow L hxL hLb
          · rw [if_neg (by simp [h2])]
            exact (hzero i (by omega)).symm
    · push Not at hLb
      refine ⟨m0, false, ν, m0, hm0n, le_rfl, by simp, hνpos, ?_, ?_, hiff, fun h => by omega⟩
      · intro i hi
        apply h4
        rw [hiff]
        rcases hi with hi | hi
        · exact hi
        · simp at hi
      · funext i
        unfold candX
        by_cases h1 : (i : ℕ) < m0
        · rw [if_pos h1]
          have hi : 0 < x i := (hiff i).2 h1
          apply hup i hi
          by_contra hcon
          push Not at hcon
          rcases eq_or_lt_of_le (show (i : ℕ) ≤ m0 - 1 by omega) with h | h
          · have hiL : i = L := Fin.ext (by simp [hL, h])
            rw [hiL] at hcon
            linarith
          · have := opt_sorted hs hspos hAdm hopt (show i < L from by
              rw [Fin.lt_def]; simp [hL]; omega)
            linarith
        · rw [if_neg h1, if_neg (by simp)]
          exact (hzero i (by omega)).symm

theorem V_decomp (x w' : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hw' : ∀ i, 0 < x i → w' i = 1) :
    V n q d a b c s x w' =
      ∑ i, (if 0 < x i then (q / (d + d * Real.exp (a * b - a * s i * x i)) - c) -
        (q / (d + d * Real.exp (a * b)) - c) else 0) +
      (q / (d + d * Real.exp (a * b)) - c) * ∑ i, w' i := by
  unfold V
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 < x i
  · rw [if_pos h, hw' i h]
    ring
  · rw [if_neg h]
    have : x i = 0 := le_antisymm (not_lt.1 h) (hx0 i)
    rw [this, mul_zero, sub_zero]
    ring

theorem sum_sel (w : Fin n → ℝ) (hw : ∀ i, w i = 0 ∨ w i = 1) :
    ∑ i, w i = ((Finset.univ.filter (fun i => w i = 1)).card : ℝ) := by
  classical
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hw i with h | h <;> simp [h]

theorem sum_candPi (k : ℕ) (hk : k ≤ n) : ∑ i, candPi n k i = (k : ℝ) := by
  classical
  unfold candPi
  rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hk]

end Final


section Main

variable {n : ℕ} {q d a b c t l : ℝ} {s : Fin n → ℝ}

theorem part_binary (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (hs : StrictAnti s)
    (hspos : ∀ i, 0 < s i) (hfe : ∃ x π, Feasible n q d a b c t l s x π) :
    ∃ (k m : ℕ) (e : Bool) (ν : ℝ), k ≤ n ∧ m ≤ k ∧ (e = true → m < k) ∧
      0 < ν ∧ (∀ i : Fin n, ((i : ℕ) < m ∨ ((i : ℕ) = m ∧ e = true)) → 4 * ν ≤ s i) ∧
      Feasible n q d a b c t l s (candX n a b s m e ν) (candPi n k) ∧
      (∀ x π, Feasible n q d a b c t l s x π → ∑ i, candX n a b s m e ν i ≤ ∑ i, x i) ∧
      ((m = 0 ∧ e = false) ∨
        ∑ i, candPi n k i *
          (q / (d + d * Real.exp (a * b - a * s i * candX n a b s m e ν i)) - c) = t) := by
  classical
  have hAdm : IsClosed {w : Fin n → ℝ | True} := by
    rw [Set.ofPred_true]
    exact isClosed_univ
  obtain ⟨x, w, hopt⟩ := exists_opt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t)
    (l := l) (s := s) (fun _ => True) hd hAdm
    (by obtain ⟨x, π, h⟩ := hfe; exact ⟨x, π, trivial, h⟩)
  obtain ⟨m, e, ν, m0, hm0n, hmm0, hem, hν, h4, hcand, hiff, h00⟩ :=
    structure_opt hq hd ha hs hspos (fun _ _ _ _ => trivial) hopt
  obtain ⟨hx0, hw, hV, hl⟩ := feasible_iff.1 hopt.2.1
  set k := (Finset.univ.filter (fun i => w i = 1)).card with hk
  have hkn : k ≤ n := by
    rw [hk]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hm0k : m0 ≤ k := by
    have hsub : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m0)) ⊆
        Finset.univ.filter (fun i => w i = 1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact opt_sel hopt i ((hiff i).2 hi)
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt, min_eq_right hm0n] at this
    exact this
  have hsel : ∀ i, 0 < x i → candPi n k i = 1 := by
    intro i hi
    unfold candPi
    rw [if_pos (lt_of_lt_of_le ((hiff i).1 hi) hm0k)]
  have hVeq : V n q d a b c s x (candPi n k) = V n q d a b c s x w := by
    rw [V_decomp x _ hx0 hsel, V_decomp x _ hx0 (fun i hi => opt_sel hopt i hi), sum_candPi k hkn,
      sum_sel w hw]
  have hpi01 : ∀ i, candPi n k i = 0 ∨ candPi n k i = 1 := by
    intro i
    unfold candPi
    split_ifs <;> simp
  refine ⟨k, m, e, ν, hkn, le_trans hmm0 hm0k, fun he => lt_of_lt_of_le (hem he) hm0k, hν, h4,
    ?_, ?_, ?_⟩
  · rw [hcand]
    refine ⟨hx0, hpi01, ?_, hl⟩
    show t ≤ V n q d a b c s x (candPi n k)
    rw [hVeq]
    exact hV
  · intro x' π' hf'
    rw [hcand]
    exact hopt.2.2 x' π' trivial hf'
  · rcases Nat.eq_zero_or_pos m0 with h0 | h0
    · exact Or.inl (h00 h0)
    · right
      rw [hcand]
      show V n q d a b c s x (candPi n k) = t
      rw [hVeq]
      have hi0 : 0 < x ⟨0, by omega⟩ := (hiff _).2 h0
      exact opt_tight hd hopt _ hi0

theorem part_nb (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (hs : StrictAnti s)
    (hspos : ∀ i, 0 < s i) (hfe : ∃ x, FeasibleNB n q d a b c t l s x) :
    ∃ (m : ℕ) (e : Bool) (ν : ℝ), m ≤ n ∧ (e = true → m < n) ∧
      0 < ν ∧ (∀ i : Fin n, ((i : ℕ) < m ∨ ((i : ℕ) = m ∧ e = true)) → 4 * ν ≤ s i) ∧
      FeasibleNB n q d a b c t l s (candX n a b s m e ν) ∧
      (∀ x, FeasibleNB n q d a b c t l s x → ∑ i, candX n a b s m e ν i ≤ ∑ i, x i) ∧
      ((m = 0 ∧ e = false) ∨
        ∑ i, (q / (d + d * Real.exp (a * b - a * s i * candX n a b s m e ν i)) - c) = t) := by
  classical
  have hnb : ∀ x, FeasibleNB n q d a b c t l s x ↔ Feasible n q d a b c t l s x (fun _ => 1) := by
    intro x
    unfold FeasibleNB
    rw [feasible_iff]
    unfold V
    simp only [one_mul, or_true, implies_true, true_and]
  have hAdm : IsClosed {w : Fin n → ℝ | w = fun _ => 1} := by
    rw [Set.ofPred_eq_eq_singleton]
    exact isClosed_singleton
  obtain ⟨x, w, hopt⟩ := exists_opt (q := q) (d := d) (a := a) (b := b) (c := c) (t := t)
    (l := l) (s := s) (fun w => w = fun _ => 1) hd hAdm
    (by obtain ⟨x, h⟩ := hfe; exact ⟨x, _, rfl, (hnb x).1 h⟩)
  have hw1 : w = fun _ => 1 := hopt.1
  obtain ⟨m, e, ν, m0, hm0n, hmm0, hem, hν, h4, hcand, hiff, h00⟩ :=
    structure_opt hq hd ha hs hspos (fun w i j hw => by rw [hw]) hopt
  have hF := hopt.2.1
  rw [hw1] at hF
  refine ⟨m, e, ν, le_trans hmm0 hm0n, fun he => lt_of_lt_of_le (hem he) hm0n, hν, h4, ?_, ?_, ?_⟩
  · rw [hcand, hnb]
    exact hF
  · intro x' hf'
    rw [hcand]
    exact hopt.2.2 x' _ rfl ((hnb x').1 hf')
  · rcases Nat.eq_zero_or_pos m0 with h0 | h0
    · exact Or.inl (h00 h0)
    · right
      rw [hcand]
      have hi0 : 0 < x ⟨0, by omega⟩ := (hiff _).2 h0
      have := opt_tight hd hopt _ hi0
      rw [hw1] at this
      unfold V at this
      simpa only [one_mul] using this

end Main

end OMA.W3015.M

open OMA.W3015.M in
theorem OMA.solution : type_of% @OMA.S_mo_321637.main := by
  intro n q d a b c t l s hq hd ha _ _ _ _ hs hspos
  exact ⟨part_binary hq hd ha hs hspos, part_nb hq hd ha hs hspos⟩
