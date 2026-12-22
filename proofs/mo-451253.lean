import OMAStatements.S_mo_451253

open OMA.S_mo_451253 SmoothDarboux Set Filter Polynomial
open scoped Topology

namespace OMA.P_mo_451253

theorem level_inj {n : ℕ} : Function.Injective (@level n) := by
  intro i j h
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  exact (mul_right_cancel₀ Real.pi_ne_zero h)

theorem plane_deriv {n : ℕ} (i : Fin n) (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => lineEquation i (p + t • planeField p))
      (Real.sin p.2) 0 := by
  change HasDerivAt (fun t : ℝ => p.2 + t * Real.sin p.2 - level i) (Real.sin p.2) 0
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin p.2)).const_add p.2 |>.sub_const (level i)

theorem powers_zero {n : ℕ} (U : Set (ℝ × ℝ)) (a : Fin n → ℝ)
    (hU : IsOpen U) (hne : U.Nonempty)
    (hn : ∀ p ∈ U, ∀ i : Fin n, lineEquation i p ≠ 0)
    (hI : FirstIntegralOn planeField (darbouxProduct lineEquation a) U) : a = 0 := by
  classical
  let P : ℝ[X] := ∑ i : Fin n, C (a i) * ∏ j ∈ Finset.univ.erase i, (X - C (level j))
  have hP (y : ℝ) : P.eval y = ∑ i : Fin n, a i * ∏ j ∈ Finset.univ.erase i, (y - level j) := by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hz (p : ℝ × ℝ) (hp : p ∈ U) : Real.sin p.2 * P.eval p.2 = 0 := by
    have hd (i : Fin n) : HasDerivAt
        (fun t : ℝ => a i * Real.log (lineEquation i (p + t • planeField p)))
        (a i * (Real.sin p.2 / lineEquation i p)) 0 := by
      apply HasDerivAt.const_mul
      simpa using (plane_deriv i p).log (by simpa using hn p hp i)
    have H := (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hd i).exp
    have HH := H.unique (hI p hp).2
    simp only [zero_smul, add_zero] at HH
    have hs : ∑ i : Fin n, a i * (Real.sin p.2 / lineEquation i p) = 0 :=
      (mul_eq_zero.mp HH).resolve_left (Real.exp_ne_zero _)
    let D : ℝ := ∏ i : Fin n, (p.2 - level i)
    have hmul (i : Fin n) : D * (a i * (Real.sin p.2 / lineEquation i p)) =
        Real.sin p.2 * (a i * ∏ j ∈ Finset.univ.erase i, (p.2 - level j)) := by
      have hD : (p.2 - level i) * (∏ j ∈ Finset.univ.erase i, (p.2 - level j)) = D :=
        Finset.mul_prod_erase Finset.univ (fun j : Fin n => p.2 - level j) (Finset.mem_univ i)
      have hi : p.2 - level i ≠ 0 := hn p hp i
      rw [← hD]
      change _ * (a i * (Real.sin p.2 / (p.2 - level i))) = _
      field_simp
      <;> ring
    have h := congrArg (fun s : ℝ => D * s) hs
    simp only [mul_zero, Finset.mul_sum, hmul] at h
    rw [hP, Finset.mul_sum]
    exact h
  obtain ⟨p, hp⟩ := hne
  have hnear : ∀ᶠ y : ℝ in 𝓝 p.2, (p.1, y) ∈ U := by
    have hc : Continuous (fun y : ℝ => (p.1, y)) := by fun_prop
    exact (hU.preimage hc).mem_nhds hp
  have H : AnalyticOnNhd ℝ (fun y : ℝ => Real.sin y * P.eval y) univ :=
    Real.analyticOnNhd_sin.mul (AnalyticOnNhd.eval_polynomial P)
  have He : (fun y : ℝ => Real.sin y * P.eval y) =ᶠ[𝓝 p.2] 0 :=
    hnear.mono fun y hy => hz (p.1, y) hy
  have hall := H.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ p.2) He
  have hsin : ∀ᶠ y : ℝ in 𝓝 (Real.pi / 2), Real.sin y ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne (by simp)
  have hPe : (fun y : ℝ => P.eval y) =ᶠ[𝓝 (Real.pi / 2)] 0 :=
    hsin.mono fun y hy => (mul_eq_zero.mp (hall (mem_univ y))).resolve_left hy
  have hPa := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ (Real.pi / 2)) hPe
  funext i
  have hev := hPa (mem_univ (level i))
  change P.eval (level i) = 0 at hev
  rw [hP, Finset.sum_eq_single i] at hev
  · exact (mul_eq_zero.mp hev).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (level_inj h).symm)
  · intro j hj hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩) (sub_self (level i)), mul_zero]
  · simp

end OMA.P_mo_451253

open OMA.P_mo_451253

theorem OMA.solution : type_of% @OMA.S_mo_451253.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ n F U f k K _ hdim hk hn hind
    let v : Fin n → K := fun i => ⟨k i, (hk i).2.1⟩
    have hli : ¬ LinearIndependent ℝ v := by
      intro h
      have := h.fintype_card_le_finrank
      simp at this
      omega
    obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
    have hne : a ≠ 0 := fun h => hi (congrFun h i)
    have hsum (x : E) : ∑ i, a i * k i x = 0 := by
      have h := congrArg (fun w : K => (w : E → ℝ) x) ha
      simpa [Submodule.coe_sum, Submodule.coe_smul, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    refine ⟨a, hne, ?_, ?_⟩
    · intro x hx
      constructor
      · apply DifferentiableAt.exp
        apply DifferentiableAt.fun_sum
        intro i _
        exact ((hk i).1 x |>.log (hn x hx i)).const_mul (a i)
      · have hd (i : Fin n) : HasDerivAt (fun t : ℝ => a i * Real.log (f i (x + t • F x))) (a i * k i x) 0 := by
          have h := (((hk i).2.2 x hx).log (by simpa using hn x hx i)).const_mul (a i)
          simpa [mul_div_cancel_right₀ _ (hn x hx i)] using h
        have H := (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hd i).exp
        simpa [darbouxProduct, logSum, hsum x] using H
    · obtain ⟨x, hx, y, hy, hxy⟩ := hind a hne
      exact ⟨x, hx, y, hy, fun h => hxy (Real.exp_injective h)⟩
  · unfold planeField
    fun_prop
  · rintro f ⟨c,b,a,rfl⟩
    fun_prop
  · exact ⟨1, 0, 0, by funext p; simp [planeField]⟩
  · exact ⟨0, 0, 1, by funext p; simp [planeField]⟩
  · exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  · refine ⟨(0, -Real.pi / 2), ?_⟩
    change -Real.pi < -Real.pi / 2 ∧ -Real.pi / 2 < 0
    constructor <;> linarith [Real.pi_pos]
  · intro n _
    refine ⟨?_, ?_,  ?_⟩
    · intro i
      refine ⟨⟨-level i, 1, 0, by funext p; simp [lineEquation]; ring⟩, ?_, ?_⟩
      · intro p hp
        have hp' := hp.2
        have hl : 0 ≤ level i := mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le
        exact sub_ne_zero.mpr (ne_of_lt (lt_of_lt_of_le hp' hl))
      · refine ⟨fun t : ℝ => (t, level i), ?_, ?_⟩
        · ext p
          constructor
          · rintro ⟨t, rfl⟩
            simp [lineEquation]
          · intro h
            change p.2 - level i = 0 at h
            exact ⟨p.1, Prod.ext rfl (sub_eq_zero.mp h).symm⟩
        · intro t
          simpa [planeField, level, Real.sin_nat_mul_pi] using (hasDerivAt_id t).prodMk (hasDerivAt_const t (level i))
    · intro i j hij
      apply level_inj
      have h : (0, level i) ∈ {p : ℝ × ℝ | lineEquation i p = 0} := by simp [lineEquation]
      change {p : ℝ × ℝ | lineEquation i p = 0} = {p : ℝ × ℝ | lineEquation j p = 0} at hij
      rw [hij] at h
      exact sub_eq_zero.mp h
    · exact powers_zero
