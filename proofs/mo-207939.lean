import OMAStatements.S_mo_207939
import Mathlib

open WeierstrassCurve

private noncomputable def curveOfJ {K : Type*} [Field K] [CharZero K] (j : K) :
    WeierstrassCurve K where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 3 * j * (1728 - j)
  a₆ := 2 * j * (1728 - j) ^ 2

private lemma curveOfJ_c4 {K : Type*} [Field K] [CharZero K] (j : K) :
    (curveOfJ j).c₄ = -144 * j * (1728 - j) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, curveOfJ]
  ring

private lemma curveOfJ_Δ {K : Type*} [Field K] [CharZero K] (j : K) :
    (curveOfJ j).Δ = -2985984 * j ^ 2 * (1728 - j) ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curveOfJ]
  ring

private lemma curveOfJ_isElliptic {K : Type*} [Field K] [CharZero K] (j : K)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) : (curveOfJ j).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, curveOfJ_Δ]
  have h1728 : (1728 - j) ≠ 0 := sub_ne_zero.mpr hj1.symm
  have hc : (-2985984 : K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hj0)) (pow_ne_zero 3 h1728)

private lemma curveOfJ_j {K : Type*} [Field K] [CharZero K] (j : K)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1728) [hE : (curveOfJ j).IsElliptic] : (curveOfJ j).j = j := by
  have h1728 : (1728 - j) ≠ 0 := sub_ne_zero.mpr hj1.symm
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val]
  change (curveOfJ j).Δ⁻¹ * (curveOfJ j).c₄ ^ 3 = j
  rw [curveOfJ_Δ, curveOfJ_c4]
  field_simp [hj0, h1728]
  ring

private lemma padic_continuum_le (p : ℕ) [Fact p.Prime] :
    Cardinal.continuum ≤ Cardinal.mk ℚ_[p] := by
  have hp : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hnorm_p_lt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [hnorm_p]; exact inv_lt_one_of_one_lt₀ hp
  have hterm : ∀ (f : ℕ → Bool),
      Summable (fun n : ℕ => (if f n then (1 : ℚ_[p]) else 0) * (p : ℚ_[p]) ^ n) := by
    intro f
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (a := fun n => ‖(p : ℚ_[p])‖ ^ n) (fun n => ?_) ?_
    · rw [norm_mul, norm_pow]
      have h1 : ‖if f n then (1 : ℚ_[p]) else 0‖ ≤ 1 := by
        cases f n <;> simp
      calc ‖if f n then (1 : ℚ_[p]) else 0‖ * ‖(p : ℚ_[p])‖ ^ n
          ≤ 1 * ‖(p : ℚ_[p])‖ ^ n := by gcongr
        _ = ‖(p : ℚ_[p])‖ ^ n := one_mul _
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm_p_lt
  let g : (ℕ → Bool) → ℚ_[p] := fun f =>
    ∑' n : ℕ, (if f n then (1 : ℚ_[p]) else 0) * (p : ℚ_[p]) ^ n
  have hginj : Function.Injective g := by
    intro f₁ f₂ hfg
    by_contra hne
    have hex : ∃ n : ℕ, f₁ n ≠ f₂ n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let m : ℕ := Nat.find hex
    have hm : f₁ m ≠ f₂ m := Nat.find_spec hex
    have hlt : ∀ n < m, f₁ n = f₂ n := fun n hn => by
      by_contra h; exact Nat.find_min hex hn h
    have hdiff_zero : g f₁ - g f₂ = 0 := sub_eq_zero.mpr hfg
    rw [show g f₁ - g f₂ = ∑' n : ℕ,
        ((if f₁ n then (1 : ℚ_[p]) else 0) - (if f₂ n then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ n
      by
        rw [← (hterm f₁).tsum_sub (hterm f₂)]
        exact tsum_congr fun n => by ring] at hdiff_zero
    have hsum_d : Summable (fun n : ℕ =>
        ((if f₁ n then (1 : ℚ_[p]) else 0) - (if f₂ n then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ n) :=
      ((hterm f₁).sub (hterm f₂)).congr fun n => by ring
    have hsplit := hsum_d.sum_add_tsum_nat_add (m + 1)
    rw [hdiff_zero] at hsplit
    have hhead : ∑ n ∈ Finset.range (m + 1),
        ((if f₁ n then (1 : ℚ_[p]) else 0) - (if f₂ n then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ n =
        ((if f₁ m then (1 : ℚ_[p]) else 0) - (if f₂ m then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ m := by
      rw [Finset.sum_eq_single m]
      · intro n hn hnm
        have hn_lt : n < m := by
          have := Finset.mem_range.mp hn; omega
        rw [hlt n hn_lt, sub_self, zero_mul]
      · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm'
    rw [hhead] at hsplit
    have hhead_eq :
        ((if f₁ m then (1 : ℚ_[p]) else 0) - (if f₂ m then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ m =
        -(∑' k : ℕ, ((if f₁ (k + (m + 1)) then (1 : ℚ_[p]) else 0) -
                     (if f₂ (k + (m + 1)) then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ (k + (m + 1))) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hnorm_lhs :
        ‖((if f₁ m then (1 : ℚ_[p]) else 0) - (if f₂ m then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ m‖ =
        ‖(p : ℚ_[p])‖ ^ m := by
      rw [norm_mul, norm_pow]
      cases h1 : f₁ m <;> cases h2 : f₂ m
      · exact absurd (h1.trans h2.symm) hm
      · simp
      · simp
      · exact absurd (h1.trans h2.symm) hm
    have hnorm_rhs :
        ‖∑' k : ℕ, ((if f₁ (k + (m + 1)) then (1 : ℚ_[p]) else 0) -
                    (if f₂ (k + (m + 1)) then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ (k + (m + 1))‖ ≤
        ‖(p : ℚ_[p])‖ ^ (m + 1) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
      rw [norm_mul, norm_pow]
      have hd1 : ‖(if f₁ (k + (m + 1)) then (1 : ℚ_[p]) else 0) -
                   (if f₂ (k + (m + 1)) then (1 : ℚ_[p]) else 0)‖ ≤ 1 := by
        cases f₁ (k + (m + 1)) <;> cases f₂ (k + (m + 1)) <;> simp
      calc ‖(if f₁ (k + (m + 1)) then (1 : ℚ_[p]) else 0) -
             (if f₂ (k + (m + 1)) then (1 : ℚ_[p]) else 0)‖ * ‖(p : ℚ_[p])‖ ^ (k + (m + 1))
          ≤ 1 * ‖(p : ℚ_[p])‖ ^ (k + (m + 1)) := by gcongr
        _ = ‖(p : ℚ_[p])‖ ^ (k + (m + 1)) := one_mul _
        _ ≤ ‖(p : ℚ_[p])‖ ^ (m + 1) :=
            pow_le_pow_of_le_one (norm_nonneg _) hnorm_p_lt.le (Nat.le_add_left _ _)
    have hle : ‖(p : ℚ_[p])‖ ^ m ≤ ‖(p : ℚ_[p])‖ ^ (m + 1) := by
      calc ‖(p : ℚ_[p])‖ ^ m
          = ‖((if f₁ m then (1 : ℚ_[p]) else 0) - (if f₂ m then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ m‖ :=
              hnorm_lhs.symm
        _ = ‖∑' k : ℕ, ((if f₁ (k + (m + 1)) then (1 : ℚ_[p]) else 0) -
                        (if f₂ (k + (m + 1)) then (1 : ℚ_[p]) else 0)) * (p : ℚ_[p]) ^ (k + (m + 1))‖ := by
              rw [hhead_eq, norm_neg]
        _ ≤ ‖(p : ℚ_[p])‖ ^ (m + 1) := hnorm_rhs
    have hp_m_pos : (0 : ℝ) < ‖(p : ℚ_[p])‖ ^ m := by
      rw [hnorm_p]; positivity
    have hlt' : ‖(p : ℚ_[p])‖ ^ (m + 1) < ‖(p : ℚ_[p])‖ ^ m := by
      rw [pow_succ]; nlinarith
    linarith
  have hcard : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk ℚ_[p] := Cardinal.mk_le_of_injective hginj
  simpa [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0] using hcard

theorem OMA.solution : type_of% @OMA.S_mo_207939.main := by
  intro p _
  have hcont_Q : Countable (WeierstrassCurve ℚ) := by
    let emb : WeierstrassCurve ℚ → ℚ × ℚ × ℚ × ℚ × ℚ :=
      fun E => (E.a₁, E.a₂, E.a₃, E.a₄, E.a₆)
    have hemb : Function.Injective emb := by
      intro E₁ E₂ h
      cases E₁; cases E₂
      simp only [emb, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    exact hemb.countable
  let isoQ := MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ)
  let isoQp := MulAction.orbitRel (VariableChange ℚ_[p]) (WeierstrassCurve ℚ_[p])
  have : Countable (WeierstrassCurve ℚ) := hcont_Q
  have : Countable (Quotient isoQ) := Quotient.countable
  have hquot_Q : Countable { c : Quotient isoQ // ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧ ⟦E⟧ = c } :=
    Subtype.countable
  let S : Set ℚ_[p] := {0, 1728}
  have hSfin : S.Finite := by simp [S]
  have hcard_padic : Cardinal.continuum ≤ Cardinal.mk ℚ_[p] := padic_continuum_le p
  have hcard_compl : Cardinal.continuum ≤ Cardinal.mk { j : ℚ_[p] // j ∉ S } := by
    have hadd : Cardinal.mk S + Cardinal.mk { j : ℚ_[p] // j ∉ S } = Cardinal.mk ℚ_[p] := by
      classical
      simpa [Cardinal.mk_sum] using Cardinal.mk_congr (Equiv.sumCompl (· ∈ S))
    have hS_lt : Cardinal.mk S < Cardinal.continuum :=
      lt_trans (Cardinal.lt_aleph0_of_finite S) Cardinal.aleph0_lt_continuum
    by_contra hlt
    push Not at hlt
    have hsum_lt : Cardinal.mk S + Cardinal.mk { j : ℚ_[p] // j ∉ S } < Cardinal.continuum :=
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hS_lt hlt
    exact not_lt_of_ge hcard_padic (hadd ▸ hsum_lt)
  let Qp := { c : Quotient isoQp // ∃ E : WeierstrassCurve ℚ_[p], E.IsElliptic ∧ ⟦E⟧ = c }
  let φ : { j : ℚ_[p] // j ∉ S } → Qp := fun ⟨j, hj⟩ =>
    ⟨Quotient.mk isoQp (curveOfJ j), curveOfJ j,
      curveOfJ_isElliptic j (fun h0 => hj (by simp [S, h0])) (fun h1 => hj (by simp [S, h1])),
      rfl⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    apply Subtype.ext
    have hrel := Quotient.exact (congrArg Subtype.val h)
    obtain ⟨C, hval⟩ := hrel
    have h10 : j₁ ≠ 0 := fun h0 => hj₁ (by simp [S, h0])
    have h11 : j₁ ≠ 1728 := fun h1 => hj₁ (by simp [S, h1])
    have h20 : j₂ ≠ 0 := fun h0 => hj₂ (by simp [S, h0])
    have h21 : j₂ ≠ 1728 := fun h1 => hj₂ (by simp [S, h1])
    let _ : (curveOfJ j₁).IsElliptic := curveOfJ_isElliptic j₁ h10 h11
    let _ : (curveOfJ j₂).IsElliptic := curveOfJ_isElliptic j₂ h20 h21
    have hval' : C • curveOfJ j₂ = curveOfJ j₁ := hval
    have hj_eq : (curveOfJ j₂).j = (curveOfJ j₁).j := by
      simpa [hval'] using (WeierstrassCurve.variableChange_j (curveOfJ j₂) C).symm
    rw [curveOfJ_j j₁ h10 h11, curveOfJ_j j₂ h20 h21] at hj_eq
    exact hj_eq.symm
  have hcard_Qp : Cardinal.continuum ≤ Cardinal.mk Qp :=
    hcard_compl.trans (Cardinal.mk_le_of_injective hφ_inj)
  have hunc_Qp : ¬ Countable Qp := by
    intro hc
    have hle : Cardinal.mk Qp ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact not_lt_of_ge (hcard_Qp.trans hle) Cardinal.aleph0_lt_continuum
  have hnon_desc : ∃ E : WeierstrassCurve ℚ_[p], E.IsElliptic ∧
      ∀ E₀ : WeierstrassCurve ℚ, E₀.IsElliptic →
        ¬ ∃ C : VariableChange (AlgebraicClosure ℚ_[p]),
          C • (E₀.map (algebraMap ℚ (AlgebraicClosure ℚ_[p]))) =
            E.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])) := by
    have hunc_padic : ¬ Countable ℚ_[p] := fun hc =>
      not_lt_of_ge (hcard_padic.trans Cardinal.mk_le_aleph0) Cardinal.aleph0_lt_continuum
    have hcnt_img : (S ∪ Set.range (algebraMap ℚ ℚ_[p])).Countable :=
      hSfin.countable.union (Set.countable_range _)
    have hex : ∃ j : ℚ_[p], j ∉ S ∪ Set.range (algebraMap ℚ ℚ_[p]) := by
      by_contra hall
      push Not at hall
      have : (Set.univ : Set ℚ_[p]).Countable := hcnt_img.mono fun x _ => hall x
      exact hunc_padic (Set.countable_univ_iff.mp this)
    obtain ⟨j, hj⟩ := hex
    have hj0 : j ≠ 0 := fun h0 => hj (Or.inl (by simp [S, h0]))
    have hj1 : j ≠ 1728 := fun h1 => hj (Or.inl (by simp [S, h1]))
    have hj_not_Q : j ∉ Set.range (algebraMap ℚ ℚ_[p]) := fun h => hj (Or.inr h)
    refine ⟨curveOfJ j, curveOfJ_isElliptic j hj0 hj1, fun E₀ hE₀ ⟨C, hC⟩ => ?_⟩
    let _ : E₀.IsElliptic := hE₀
    let _ : (curveOfJ j).IsElliptic := curveOfJ_isElliptic j hj0 hj1
    let ι : ℚ_[p] →+* AlgebraicClosure ℚ_[p] := algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
    let ιQ : ℚ →+* AlgebraicClosure ℚ_[p] := algebraMap ℚ (AlgebraicClosure ℚ_[p])
    have hC' : C • E₀.map ιQ = (curveOfJ j).map ι := hC
    have hj_eq : (E₀.map ιQ).j = ((curveOfJ j).map ι).j := by
      simpa [hC'] using (WeierstrassCurve.variableChange_j (E₀.map ιQ) C).symm
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, curveOfJ_j j hj0 hj1] at hj_eq
    have hcomp : ιQ = ι.comp (algebraMap ℚ ℚ_[p]) := IsScalarTower.algebraMap_eq ℚ ℚ_[p] _
    rw [hcomp, RingHom.comp_apply] at hj_eq
    exact hj_not_Q ⟨E₀.j, ι.injective hj_eq⟩
  exact ⟨hquot_Q, hunc_Qp, hcard_Qp, hnon_desc⟩
