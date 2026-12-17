import OMAStatements.S_mo_328734
import Mathlib

/-!
The statement is false. Take E = R x R, V the constant field (1, 0), so that D is the partial
derivative in the first variable, and s(x, y) = sum over m of x^m * b(y - m - 1/2), where b is a
smooth bump supported in (-1/4, 1/4) with b 0 = 1. Near every point s agrees with a single term
x^m * b(y - m - 1/2), so s is smooth and D^(m+1) s vanishes there; but D^k s at (0, k + 1/2) is
k! * b 0 = k!, which is not zero.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328734.main) := by
  intro h
  let V : ℝ × ℝ → ℝ × ℝ := fun _ => ((1 : ℝ), (0 : ℝ))
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let T : ℕ → ℝ × ℝ → ℝ := fun m q =>
    (Polynomial.X ^ m : Polynomial ℝ).eval q.1 * b (q.2 - m - 1 / 2)
  let s : ℝ × ℝ → ℝ := fun q => ∑ᶠ m : ℕ, T m q
  have hD : ∀ (β : ℝ → ℝ), Differentiable ℝ β → ∀ P : Polynomial ℝ,
      OMA.S_mo_328734.lieD V (fun q : ℝ × ℝ => P.eval q.1 * β q.2) =
        fun q => (Polynomial.derivative P).eval q.1 * β q.2 := by
    intro β hβ P
    funext q
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => P.eval q.1)
        ((Polynomial.derivative P).eval q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (P.hasDerivAt q.1).comp_hasFDerivAt q hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => β q.2)
        (deriv β q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (hβ q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd
    have h3 : fderiv ℝ (fun q : ℝ × ℝ => P.eval q.1 * β q.2) q = _ := (h1.mul h2).fderiv
    simp only [OMA.S_mo_328734.lieD, h3, V]
    simp
    exact mul_comm _ _
  have hIt : ∀ (β : ℝ → ℝ), Differentiable ℝ β → ∀ n : ℕ, ∀ P : Polynomial ℝ,
      (OMA.S_mo_328734.lieD V)^[n] (fun q : ℝ × ℝ => P.eval q.1 * β q.2) =
        fun q => (Polynomial.derivative^[n] P).eval q.1 * β q.2 := by
    intro β hβ n
    induction n with
    | zero => intro P; rfl
    | succ n ih =>
      intro P
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD β hβ P, ih]
  have hEv : ∀ (p : ℝ × ℝ) (g k : ℝ × ℝ → ℝ), g =ᶠ[nhds p] k → ∀ n : ℕ,
      (OMA.S_mo_328734.lieD V)^[n] g =ᶠ[nhds p] (OMA.S_mo_328734.lieD V)^[n] k := by
    intro p g k hgk n
    induction n with
    | zero => exact hgk
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) ih).mono fun x hx => by
        simp only [OMA.S_mo_328734.lieD, hx]
  have hb0 : ∀ t : ℝ, 1 / 4 ≤ |t| → b t = 0 := fun t ht =>
    b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)
  have hb1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hloc : ∀ (p : ℝ × ℝ) (m : ℕ), (m = 0 ∨ (m : ℝ) ≤ p.2) → p.2 < m + 1 →
      s =ᶠ[nhds p] T m := by
    intro p m hm1 hm2
    have hball : ∀ᶠ q in nhds p, q.2 ∈ Metric.ball p.2 (1 / 4) :=
      (continuous_snd.tendsto p).eventually (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hball] with q hq
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq
    obtain ⟨hq1, hq2⟩ := hq
    show ∑ᶠ j : ℕ, T j q = T m q
    apply finsum_eq_single (fun j => T j q) m
    intro j hj
    show (Polynomial.X ^ j : Polynomial ℝ).eval q.1 * b (q.2 - j - 1 / 2) = 0
    rw [hb0 _ _, mul_zero]
    rcases Nat.lt_or_ge j m with hlt | hge
    · have hm : (m : ℝ) ≤ p.2 := by
        rcases hm1 with h0 | h0
        · exact (by omega : False).elim
        · exact h0
      have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      rw [le_abs]
      left
      linarith
    · have hgt : m + 1 ≤ j := by omega
      have hj' : (m : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      rw [le_abs]
      right
      linarith
  have hfl : ∀ p : ℝ × ℝ, (⌊p.2⌋₊ = 0 ∨ (⌊p.2⌋₊ : ℝ) ≤ p.2) ∧ p.2 < ⌊p.2⌋₊ + 1 := by
    intro p
    refine ⟨?_, Nat.lt_floor_add_one _⟩
    rcases le_or_gt 0 p.2 with h0 | h0
    · exact Or.inr (Nat.floor_le h0)
    · exact Or.inl (Nat.floor_of_nonpos h0.le)
  have hT : ∀ m : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (T m) := by
    intro m
    have h1 : T m = fun q : ℝ × ℝ => q.1 ^ m * b (q.2 - m - 1 / 2) := by
      funext q
      simp [T]
    rw [h1]
    exact (contDiff_fst.pow m).mul
      (b.contDiff.comp ((contDiff_snd.sub contDiff_const).sub contDiff_const))
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact ((hT ⌊p.2⌋₊).contDiffAt).congr_of_eventuallyEq (hloc p _ (hfl p).1 (hfl p).2)
  have hβ : ∀ m : ℕ, Differentiable ℝ (fun y : ℝ => b (y - m - 1 / 2)) := fun m =>
    ((b.contDiff (n := 1)).differentiable one_ne_zero).comp
      ((differentiable_id.sub_const _).sub_const _)
  have hIT : ∀ m n : ℕ, (OMA.S_mo_328734.lieD V)^[n] (T m) = fun q =>
      (Polynomial.derivative^[n] (Polynomial.X ^ m : Polynomial ℝ)).eval q.1 *
        b (q.2 - m - 1 / 2) := fun m n => hIt _ (hβ m) n _
  have hyp : ∀ x : ℝ × ℝ, ∃ n : ℕ, ((OMA.S_mo_328734.lieD V)^[n] s) x = 0 := by
    intro p
    refine ⟨⌊p.2⌋₊ + 1, ?_⟩
    rw [(hEv p _ _ (hloc p _ (hfl p).1 (hfl p).2) _).eq_of_nhds, hIT,
      Polynomial.iterate_derivative_eq_zero (p := (Polynomial.X ^ ⌊p.2⌋₊ : Polynomial ℝ))
        (x := ⌊p.2⌋₊ + 1) (by rw [Polynomial.natDegree_X_pow]; omega)]
    simp
  obtain ⟨k, hk⟩ := h (ℝ × ℝ) V s contDiff_const hs hyp
  have := (hEv _ _ _ (hloc ((0 : ℝ), (k : ℝ) + 1 / 2) k (Or.inr (by norm_num))
    (by norm_num)) k).eq_of_nhds
  rw [hk, hIT, Polynomial.iterate_derivative_X_pow_eq_C_mul] at this
  have hpos : (0 : ℝ) < (k.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_pos k
  simp [hb1] at this
  exact hpos.ne this
