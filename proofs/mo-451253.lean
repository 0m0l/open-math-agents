import OMAStatements.S_mo_451253

open SmoothDarboux
open scoped BigOperators
open Filter
open scoped Topology

namespace SmoothDarbouxProof

noncomputable section

private theorem cofactorCriterion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (F : E → E) (U : Set E) (f k : Fin n → E → ℝ)
    (K : Submodule ℝ (E → ℝ)) [FiniteDimensional ℝ K]
    (hdim : Module.finrank ℝ K < n)
    (hf : ∀ i, Differentiable ℝ (f i) ∧ k i ∈ K ∧ HasCofactor F (f i) (k i) U)
    (hnz : ∀ x ∈ U, ∀ i, f i x ≠ 0)
    (hind : ∀ a : Fin n → ℝ, a ≠ 0 → ∃ x ∈ U, ∃ y ∈ U, logSum f a x ≠ logSum f a y) :
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ FirstIntegralOn F (darbouxProduct f a) U ∧
      ∃ x ∈ U, ∃ y ∈ U, darbouxProduct f a x ≠ darbouxProduct f a y := by
  classical
  let v : Fin n → K := fun i => ⟨k i, (hf i).2.1⟩
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hl
    have hcard := hl.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  have hex : ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∑ i, a i • v i = 0 := by
    by_contra! h
    refine hdep ((Fintype.linearIndependent_iff).2 fun a ha i => ?_)
    by_contra hi
    exact h a (fun ha0 => hi (congrFun ha0 i)) ha
  obtain ⟨a, ha, hsum⟩ := hex
  refine ⟨a, ha, ?_, ?_⟩
  · intro x hx
    have hzero : ∑ i, a i * k i x = 0 := by
      have heval := congrArg (fun w : K => (w : E → ℝ) x) hsum
      simpa [v, Finset.sum_apply, smul_eq_mul] using heval
    have hlog (i : Fin n) :
        HasDerivAt (fun t : ℝ => a i * Real.log (f i (x + t • F x))) (a i * k i x) 0 := by
      have hi := (hf i).2.2 x hx
      have harg : f i (x + (0 : ℝ) • F x) ≠ 0 := by simpa using hnz x hx i
      have hlog := (hi.log harg).const_mul (a i)
      simpa [mul_div_cancel_right₀, hnz x hx i] using hlog
    have hs : HasDerivAt (fun t : ℝ => logSum f a (x + t • F x)) 0 0 := by
      have heq : (fun t : ℝ => logSum f a (x + t • F x)) =
          ∑ i, fun t : ℝ => a i * Real.log (f i (x + t • F x)) := by
        funext t
        simp only [logSum, Finset.sum_apply]
      rw [heq]
      simpa only [hzero] using (HasDerivAt.sum (u := Finset.univ) (fun i _ => hlog i))
    refine ⟨?_, by simpa [darbouxProduct] using hs.exp⟩
    apply DifferentiableAt.exp
    have heq : logSum f a = ∑ i, fun y => a i * Real.log (f i y) := by
      funext y
      simp only [logSum, Finset.sum_apply]
    rw [heq]
    exact DifferentiableAt.sum (u := Finset.univ) (fun i _ =>
      ((Real.differentiableAt_log (hnz x hx i)).comp x ((hf i).1 x)).const_mul (a i))
  · obtain ⟨x, hx, y, hy, hxy⟩ := hind a ha
    exact ⟨x, hx, y, hy, fun h => hxy (Real.exp_injective h)⟩

private theorem level_nonneg {n : ℕ} (i : Fin n) : 0 ≤ level i :=
  mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le

private theorem level_injective {n : ℕ} : Function.Injective (@level n) := by
  intro i j h
  apply Fin.ext
  have hh := (mul_right_cancel₀ Real.pi_ne_zero h :
    (i.val : ℝ) = (j.val : ℝ))
  exact_mod_cast hh

private theorem lineCurve {n : ℕ} (i : Fin n) :
    ∃ γ : ℝ → ℝ × ℝ, Set.range γ = {p | lineEquation i p = 0} ∧
      ∀ t : ℝ, HasDerivAt γ (planeField (γ t)) t := by
  refine ⟨fun t => (t, level i), ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      simp [lineEquation]
    · intro hp
      have hp' : p.2 = level i := sub_eq_zero.mp hp
      exact ⟨p.1, Prod.ext rfl hp'.symm⟩
  · intro t
    simpa [planeField, level, mul_comm Real.pi] using
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (level i))

private theorem noDarbouxProduct {n : ℕ} (U : Set (ℝ × ℝ)) (a : Fin n → ℝ)
    (hU : IsOpen U) (hne : U.Nonempty)
    (hnz : ∀ p ∈ U, ∀ i : Fin n, lineEquation i p ≠ 0)
    (h : FirstIntegralOn planeField (darbouxProduct lineEquation a) U) : a = 0 := by
  classical
  obtain ⟨⟨x, y₀⟩, hy₀⟩ := hne
  let V : Set ℝ := {y | (x, y) ∈ U}
  have hopV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  let W : Set ℝ := {y | (x, y) ∈ U ∧ Real.sin y ≠ 0}
  have hopW : IsOpen W :=
    hopV.inter (isOpen_ne_fun Real.continuous_sin continuous_const)
  have hneW : W.Nonempty := by
    by_contra hW
    have hz : Real.sin =ᶠ[𝓝 y₀] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopV.mem_nhds hy₀] with y hy
      by_contra hsin
      exact hW ⟨y, hy, hsin⟩
    have hs : Real.sin y₀ = 0 := hz.eq_of_nhds
    have hd := (hasDerivAt_const y₀ (0 : ℝ)).congr_of_eventuallyEq hz
    have hc := (Real.hasDerivAt_sin y₀).unique hd
    simpa [hs, hc] using Real.sin_sq_add_cos_sq y₀
  have hinf : W.Infinite := by
    obtain ⟨y, hy⟩ := hneW
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopW y hy
    apply (Set.Ioo_infinite (by linarith : y - ε < y + ε)).mono
    intro z hz
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let L : Fin n → Polynomial ℝ := fun i => Polynomial.X - Polynomial.C (level i)
  let P : Polynomial ℝ := ∑ i, Polynomial.C (a i) * ∏ j ∈ Finset.univ.erase i, L j
  have evalP (y : ℝ) :
      P.eval y = ∑ i, a i * ∏ j ∈ Finset.univ.erase i, (y - level j) := by
    change (Polynomial.evalRingHom y) P = _
    simp only [P, map_sum, map_mul, map_prod, L, map_sub]
    simp
  have hrs (y : ℝ) (hy : y ∈ W) :
      ∑ i, a i / (y - level i) = 0 := by
    have hn (i : Fin n) : y - level i ≠ 0 := hnz (x, y) hy.1 i
    have hd (i : Fin n) :
        HasDerivAt
          (fun t : ℝ => a i * Real.log (lineEquation i ((x, y) + t • planeField (x, y))))
          (Real.sin y * (a i / (y - level i))) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => y + t * Real.sin y - level i) (Real.sin y) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin y)).const_add y).sub_const
          (level i)
      have ha : y + (0 : ℝ) * Real.sin y - level i ≠ 0 := by simpa using hn i
      have hlog := (hlin.log ha).const_mul (a i)
      change HasDerivAt (fun t : ℝ => a i * Real.log (y + t * Real.sin y - level i))
        (Real.sin y * (a i / (y - level i))) 0
      rw [show Real.sin y * (a i / (y - level i)) =
        a i * (Real.sin y / (y - level i)) by simp only [div_eq_mul_inv]; ring]
      simpa using hlog
    have hs : HasDerivAt (fun t : ℝ => logSum lineEquation a ((x, y) + t • planeField (x, y)))
        (Real.sin y * ∑ i, a i / (y - level i)) 0 := by
      have heq : (fun t : ℝ => logSum lineEquation a ((x, y) + t • planeField (x, y))) =
          ∑ i, fun t : ℝ => a i * Real.log (lineEquation i ((x, y) + t • planeField (x, y))) := by
        funext t
        simp only [logSum, Finset.sum_apply]
      rw [heq, Finset.mul_sum]
      exact HasDerivAt.sum (u := Finset.univ) (fun i _ => hd i)
    have hz := (hs.exp).unique (h (x, y) hy.1).2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne')).resolve_left hy.2
  have hp : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hinf.mono
    intro y hy
    change P.eval y = 0
    rw [evalP]
    have heq (i : Fin n) :
        a i / (y - level i) * (∏ j : Fin n, (y - level j)) =
          a i * ∏ j ∈ Finset.univ.erase i, (y - level j) := by
      have hn : y - level i ≠ 0 := hnz (x, y) hy.1 i
      rw [← Finset.mul_prod_erase Finset.univ (fun j => y - level j) (Finset.mem_univ i)]
      rw [← mul_assoc, div_mul_cancel₀ _ hn]
    simp_rw [← heq]
    rw [← Finset.sum_mul, hrs y hy, zero_mul]
  ext i
  have hEval : P.eval (level i) = 0 := by simp [hp]
  rw [evalP, Finset.sum_eq_single i] at hEval
  · exact (mul_eq_zero.mp hEval).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun hij => (Finset.ne_of_mem_erase hj) (level_injective hij).symm)
  · intro j _ hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
      (sub_self (level i)), mul_zero]
  · simp

end

end SmoothDarbouxProof

open SmoothDarbouxProof

theorem OMA.solution : type_of% @OMA.S_mo_451253.main := by
  refine ⟨fun F U f k K => cofactorCriterion F U f k K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold planeField
    fun_prop
  · rintro f ⟨c, b, a, rfl⟩
    fun_prop
  · exact ⟨1, 0, 0, by funext p; simp [planeField]⟩
  · exact ⟨0, 0, 1, by funext p; simp [planeField]⟩
  · exact isOpen_Ioo.preimage continuous_snd
  · refine ⟨(0, -Real.pi / 2), ?_⟩
    change -Real.pi < -Real.pi / 2 ∧ -Real.pi / 2 < 0
    constructor <;> linarith [Real.pi_pos]
  · intro n _
    refine ⟨fun i => ⟨?_, ?_, lineCurve i⟩, ?_, noDarbouxProduct⟩
    · exact ⟨-level i, 1, 0, by funext p; simp [lineEquation]; ring⟩
    · intro p hp
      have hneg : p.2 < 0 := hp.2
      have hlev := level_nonneg i
      show p.2 - level i ≠ 0
      linarith
    · intro i j hij
      apply level_injective
      change {p : ℝ × ℝ | lineEquation i p = 0} =
        {p : ℝ × ℝ | lineEquation j p = 0} at hij
      have hmem : (0, level i) ∈ {p : ℝ × ℝ | lineEquation i p = 0} := by
        simp [lineEquation]
      rw [hij] at hmem
      exact sub_eq_zero.mp hmem
