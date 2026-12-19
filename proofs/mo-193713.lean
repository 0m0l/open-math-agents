import OMAStatements.S_mo_193713

namespace OMAProof

open Real

lemma g_nonneg (h : ℝ) (hh : 0 ≤ h) : 0 ≤ Real.exp h * (h - 2) + h + 2 := by
  have hmono : MonotoneOn (fun h : ℝ => Real.exp h * (h - 2) + h + 2) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x _
      have : deriv (fun h : ℝ => Real.exp h * (h - 2) + h + 2) x = Real.exp x * (x - 1) + 1 := by
        have h1 : HasDerivAt (fun h : ℝ => Real.exp h * (h - 2) + h + 2)
            (Real.exp x * (x - 2) + Real.exp x * 1 + 1) x := by
          have := ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id x).sub_const 2)).add (hasDerivAt_id x)
          simpa using this.add_const 2
        rw [h1.deriv]; ring
      rw [this]
      have h2 := Real.add_one_le_exp (-x)
      have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
  simpa using this

lemma scalar_h (h : ℝ) (hh : 0 ≤ h) : h * (Real.exp h - 1) ≤ h ^ 2 / 2 * (Real.exp h + 1) := by
  have := g_nonneg h hh
  nlinarith

lemma scalar_ineq_aux (θ x y : ℝ) (hθ : 0 ≤ θ) (hxy : y ≤ x) :
    (x - y) * (Real.exp (θ * x) - Real.exp (θ * y)) ≤
      θ / 2 * (x - y) ^ 2 * (Real.exp (θ * x) + Real.exp (θ * y)) := by
  rcases hθ.eq_or_lt with h0 | hpos
  · subst h0; simp
  set h := θ * (x - y) with hdef
  have hh : 0 ≤ h := mul_nonneg hθ (by linarith)
  have hx : Real.exp (θ * x) = Real.exp (θ * y) * Real.exp h := by
    rw [← Real.exp_add]; congr 1; rw [hdef]; ring
  have key := scalar_h h hh
  have ey := Real.exp_pos (θ * y)
  rw [hx]
  have : θ * ((x - y) * (Real.exp (θ * y) * Real.exp h - Real.exp (θ * y))) ≤
      θ * (θ / 2 * (x - y) ^ 2 * (Real.exp (θ * y) * Real.exp h + Real.exp (θ * y))) := by
    have e1 : θ * ((x - y) * (Real.exp (θ * y) * Real.exp h - Real.exp (θ * y))) =
        Real.exp (θ * y) * (h * (Real.exp h - 1)) := by rw [hdef]; ring
    have e2 : θ * (θ / 2 * (x - y) ^ 2 * (Real.exp (θ * y) * Real.exp h + Real.exp (θ * y))) =
        Real.exp (θ * y) * (h ^ 2 / 2 * (Real.exp h + 1)) := by rw [hdef]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left key ey.le
  exact le_of_mul_le_mul_left this hpos

lemma scalar_ineq (θ x y : ℝ) (hθ : 0 ≤ θ) :
    (x - y) * (Real.exp (θ * x) - Real.exp (θ * y)) ≤
      θ / 2 * (x - y) ^ 2 * (Real.exp (θ * x) + Real.exp (θ * y)) := by
  rcases le_total y x with h | h
  · exact scalar_ineq_aux θ x y hθ h
  · have := scalar_ineq_aux θ y x hθ h
    have e1 : (x - y) * (Real.exp (θ * x) - Real.exp (θ * y)) =
      (y - x) * (Real.exp (θ * y) - Real.exp (θ * x)) := by ring
    have e2 : θ / 2 * (x - y) ^ 2 * (Real.exp (θ * x) + Real.exp (θ * y)) =
      θ / 2 * (y - x) ^ 2 * (Real.exp (θ * y) + Real.exp (θ * x)) := by ring
    rw [e1, e2]; exact this


section Abstract
open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (hN : Module.finrank ℝ E = N)

lemma inner_basis_diff {S T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (a : ℝ) (u : E) (hu : S u = a • u)
    (j : Fin N) :
    ⟪hT.eigenvectorBasis hN j, S u - T u⟫ = (a - hT.eigenvalues hN j) * ⟪u, hT.eigenvectorBasis hN j⟫ := by
  rw [inner_sub_right, hu, inner_smul_right, ← hT (hT.eigenvectorBasis hN j) u,
    hT.apply_eigenvectorBasis, inner_smul_left]
  simp [real_inner_comm]; ring

lemma expand_G {S T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (a : ℝ) (u : E) (hu : S u = a • u) :
    ⟪u, S u - T u⟫ = ∑ j, (a - hT.eigenvalues hN j) * ⟪u, hT.eigenvectorBasis hN j⟫ ^ 2 := by
  rw [← (hT.eigenvectorBasis hN).sum_inner_mul_inner u (S u - T u)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_basis_diff hN hT a u hu j]; ring

lemma expand_Q {S T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (a : ℝ) (u : E) (hu : S u = a • u) :
    ‖S u - T u‖ ^ 2 = ∑ j, (a - hT.eigenvalues hN j) ^ 2 * ⟪u, hT.eigenvectorBasis hN j⟫ ^ 2 := by
  rw [← (hT.eigenvectorBasis hN).sum_sq_inner_right (S u - T u)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_basis_diff hN hT a u hu j]; ring

/-- G(S,T) -/
noncomputable def Gf {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) (T : E →ₗ[ℝ] E) (θ : ℝ) : ℝ :=
  ∑ i, Real.exp (θ * hS.eigenvalues hN i) *
    ⟪hS.eigenvectorBasis hN i, S (hS.eigenvectorBasis hN i) - T (hS.eigenvectorBasis hN i)⟫

noncomputable def Qf {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) (T : E →ₗ[ℝ] E) (θ : ℝ) : ℝ :=
  ∑ i, Real.exp (θ * hS.eigenvalues hN i) *
    ‖S (hS.eigenvectorBasis hN i) - T (hS.eigenvectorBasis hN i)‖ ^ 2

lemma pair_ineq {S T : E →ₗ[ℝ] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) (θ : ℝ) (hθ : 0 ≤ θ) :
    Gf hN hS T θ + Gf hN hT S θ ≤ θ / 2 * (Qf hN hS T θ + Qf hN hT S θ) := by
  have hSu : ∀ i, S (hS.eigenvectorBasis hN i) = hS.eigenvalues hN i • hS.eigenvectorBasis hN i := by
    intro i; rw [hS.apply_eigenvectorBasis]; simp
  have hTu : ∀ i, T (hT.eigenvectorBasis hN i) = hT.eigenvalues hN i • hT.eigenvectorBasis hN i := by
    intro i; rw [hT.apply_eigenvectorBasis]; simp
  set a := hS.eigenvalues hN
  set b := hT.eigenvalues hN
  set u := hS.eigenvectorBasis hN
  set v := hT.eigenvectorBasis hN
  have G1 : Gf hN hS T θ = ∑ i, ∑ j, Real.exp (θ * a i) * ((a i - b j) * ⟪u i, v j⟫ ^ 2) := by
    unfold Gf; refine Finset.sum_congr rfl fun i _ => ?_
    rw [expand_G hN hT (a i) (u i) (hSu i), Finset.mul_sum]
  have G2 : Gf hN hT S θ = ∑ i, ∑ j, Real.exp (θ * b j) * ((b j - a i) * ⟪u i, v j⟫ ^ 2) := by
    unfold Gf; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [expand_G hN hS (b j) (v j) (hTu j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
  have Q1 : Qf hN hS T θ = ∑ i, ∑ j, Real.exp (θ * a i) * ((a i - b j) ^ 2 * ⟪u i, v j⟫ ^ 2) := by
    unfold Qf; refine Finset.sum_congr rfl fun i _ => ?_
    rw [expand_Q hN hT (a i) (u i) (hSu i), Finset.mul_sum]
  have Q2 : Qf hN hT S θ = ∑ i, ∑ j, Real.exp (θ * b j) * ((b j - a i) ^ 2 * ⟪u i, v j⟫ ^ 2) := by
    unfold Qf; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [expand_Q hN hS (b j) (v j) (hTu j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
  rw [G1, G2, Q1, Q2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := scalar_ineq θ (a i) (b j) hθ
  have hc := sq_nonneg ⟪u i, v j⟫
  have := mul_le_mul_of_nonneg_right this hc
  nlinarith [this]

end Abstract


section Stein
open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (hN : Module.finrank ℝ E = N)
  {α : Type*} {Mv : Type*} [Fintype Mv] (Ω : Finset α) (T : α → E →ₗ[ℝ] E)
  (hT : ∀ A, (T A).IsSymmetric) (mv : α → Mv → α) (ω : α → Mv → ℝ)

noncomputable def mf (θ : ℝ) : ℝ := ∑ A ∈ Ω, ∑ i, Real.exp (θ * (hT A).eigenvalues hN i)

lemma eig_eq_inner {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) (i : Fin N) :
    hS.eigenvalues hN i = ⟪hS.eigenvectorBasis hN i, S (hS.eigenvectorBasis hN i)⟫ := by
  rw [hS.apply_eigenvectorBasis]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [inner_smul_right, real_inner_self_eq_norm_sq, (hS.eigenvectorBasis hN).orthonormal.1 i]
  simp

lemma mf_hasDeriv (θ : ℝ) : HasDerivAt (mf hN Ω T hT)
    (∑ A ∈ Ω, ∑ i, (hT A).eigenvalues hN i * Real.exp (θ * (hT A).eigenvalues hN i)) θ := by
  unfold mf
  apply HasDerivAt.fun_sum; intro A _
  apply HasDerivAt.fun_sum; intro i _
  have := ((hasDerivAt_id θ).mul_const ((hT A).eigenvalues hN i)).exp
  simpa [mul_comm] using this

lemma deriv_bound (K c : ℝ) (hK : 0 < K) (hc : 0 ≤ c)
    (hω : ∀ A m, 0 ≤ ω A m)
    (hexch : ∀ F : α → α → ℝ, ∑ A ∈ Ω, ∑ m, ω A m * F A (mv A m) =
        ∑ A ∈ Ω, ∑ m, ω A m * F (mv A m) A)
    (hdrift : ∀ A ∈ Ω, ∀ x, ∑ m, ω A m • (T A x - T (mv A m) x) = K • T A x)
    (hvar : ∀ A ∈ Ω, ∀ x, ∑ m, ω A m * ‖T A x - T (mv A m) x‖ ^ 2 ≤ c * ‖x‖ ^ 2)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    K * (∑ A ∈ Ω, ∑ i, (hT A).eigenvalues hN i * Real.exp (θ * (hT A).eigenvalues hN i)) ≤
      θ / 2 * c * mf hN Ω T hT θ := by
  set GA : α → α → ℝ := fun A B => Gf hN (hT A) (T B) θ
  set QA : α → α → ℝ := fun A B => Qf hN (hT A) (T B) θ
  have h1 : K * (∑ A ∈ Ω, ∑ i, (hT A).eigenvalues hN i * Real.exp (θ * (hT A).eigenvalues hN i)) =
      ∑ A ∈ Ω, ∑ m, ω A m * GA A (mv A m) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA => ?_
    simp only [GA, Gf]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (fun y => ⟪(hT A).eigenvectorBasis hN i, y⟫) (hdrift A hA ((hT A).eigenvectorBasis hN i))
    simp only [inner_sum, inner_smul_right] at this
    rw [eig_eq_inner hN (hT A) i]
    calc K * (⟪(hT A).eigenvectorBasis hN i, T A ((hT A).eigenvectorBasis hN i)⟫ *
          Real.exp (θ * ⟪(hT A).eigenvectorBasis hN i, T A ((hT A).eigenvectorBasis hN i)⟫))
        = Real.exp (θ * ⟪(hT A).eigenvectorBasis hN i, T A ((hT A).eigenvectorBasis hN i)⟫) *
          (K * ⟪(hT A).eigenvectorBasis hN i, T A ((hT A).eigenvectorBasis hN i)⟫) := by ring
      _ = _ := by
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← eig_eq_inner hN (hT A) i]; ring
  have h2 : ∑ A ∈ Ω, ∑ m, ω A m * QA A (mv A m) ≤ c * mf hN Ω T hT θ := by
    unfold mf; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun A hA => ?_
    simp only [QA, Qf]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hv := hvar A hA ((hT A).eigenvectorBasis hN i)
    rw [(hT A).eigenvectorBasis hN |>.orthonormal.1 i] at hv
    have he := Real.exp_pos (θ * (hT A).eigenvalues hN i)
    calc ∑ m, ω A m * (Real.exp (θ * (hT A).eigenvalues hN i) *
          ‖T A ((hT A).eigenvectorBasis hN i) - T (mv A m) ((hT A).eigenvectorBasis hN i)‖ ^ 2)
        = Real.exp (θ * (hT A).eigenvalues hN i) * ∑ m, ω A m *
          ‖T A ((hT A).eigenvectorBasis hN i) - T (mv A m) ((hT A).eigenvectorBasis hN i)‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; ring
      _ ≤ Real.exp (θ * (hT A).eigenvalues hN i) * (c * 1 ^ 2) := mul_le_mul_of_nonneg_left hv he.le
      _ = _ := by ring
  have h3 : ∑ A ∈ Ω, ∑ m, ω A m * (GA A (mv A m) + GA (mv A m) A) ≤
      ∑ A ∈ Ω, ∑ m, ω A m * (θ / 2 * (QA A (mv A m) + QA (mv A m) A)) := by
    refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun m _ => ?_
    exact mul_le_mul_of_nonneg_left (pair_ineq hN (hT A) (hT (mv A m)) θ hθ) (hω A m)
  have e1 : ∑ A ∈ Ω, ∑ m, ω A m * (GA A (mv A m) + GA (mv A m) A) =
      2 * ∑ A ∈ Ω, ∑ m, ω A m * GA A (mv A m) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← hexch GA]; ring
  have e2 : ∑ A ∈ Ω, ∑ m, ω A m * (θ / 2 * (QA A (mv A m) + QA (mv A m) A)) =
      θ * ∑ A ∈ Ω, ∑ m, ω A m * QA A (mv A m) := by
    have : ∀ A m, ω A m * (θ / 2 * (QA A (mv A m) + QA (mv A m) A)) =
        θ / 2 * (ω A m * QA A (mv A m)) + θ / 2 * (ω A m * QA (mv A m) A) := by intros; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hexch QA]; ring
  rw [h1]
  rw [e1, e2] at h3
  nlinarith [mul_le_mul_of_nonneg_left h2 hθ]

end Stein


section Stein2
open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} (hN : Module.finrank ℝ E = N)
  {α : Type*} {Mv : Type*} [Fintype Mv] (Ω : Finset α) (T : α → E →ₗ[ℝ] E)
  (hT : ∀ A, (T A).IsSymmetric) (mv : α → Mv → α) (ω : α → Mv → ℝ)

lemma stein_bound (K c : ℝ) (hK : 0 < K) (hc : 0 ≤ c)
    (hω : ∀ A m, 0 ≤ ω A m)
    (hexch : ∀ F : α → α → ℝ, ∑ A ∈ Ω, ∑ m, ω A m * F A (mv A m) =
        ∑ A ∈ Ω, ∑ m, ω A m * F (mv A m) A)
    (hdrift : ∀ A ∈ Ω, ∀ x, ∑ m, ω A m • (T A x - T (mv A m) x) = K • T A x)
    (hvar : ∀ A ∈ Ω, ∀ x, ∑ m, ω A m * ‖T A x - T (mv A m) x‖ ^ 2 ≤ c * ‖x‖ ^ 2)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    mf hN Ω T hT θ ≤ Ω.card * N * Real.exp (θ ^ 2 * (c / (4 * K))) := by
  set g : ℝ → ℝ := fun s => mf hN Ω T hT s * Real.exp (-(s ^ 2 * (c / (4 * K))))
  have hg : ∀ s, HasDerivAt g
      ((∑ A ∈ Ω, ∑ i, (hT A).eigenvalues hN i * Real.exp (s * (hT A).eigenvalues hN i)) *
        Real.exp (-(s ^ 2 * (c / (4 * K)))) + mf hN Ω T hT s *
        (Real.exp (-(s ^ 2 * (c / (4 * K)))) * (-((2 * s) * (c / (4 * K)))))) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2 * (c / (4 * K)))) (-((2 * s) * (c / (4 * K)))) s := by
      have := ((hasDerivAt_pow 2 s).mul_const (c / (4 * K))).fun_neg
      simpa using this
    exact (mf_hasDeriv hN Ω T hT s).mul h2.exp
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s _ => (hg s).continuousAt.continuousWithinAt
    · exact fun s _ => (hg s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hg s).deriv]
      have hd := deriv_bound hN Ω T hT mv ω K c hK hc hω hexch hdrift hvar s (le_of_lt hs)
      have he := Real.exp_pos (-(s ^ 2 * (c / (4 * K))))
      set D := ∑ A ∈ Ω, ∑ i, (hT A).eigenvalues hN i * Real.exp (s * (hT A).eigenvalues hN i)
      have : D ≤ s * c / (2 * K) * mf hN Ω T hT s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      have e : D * Real.exp (-(s ^ 2 * (c / (4 * K)))) + mf hN Ω T hT s *
        (Real.exp (-(s ^ 2 * (c / (4 * K)))) * (-((2 * s) * (c / (4 * K))))) =
        Real.exp (-(s ^ 2 * (c / (4 * K)))) * (D - s * c / (2 * K) * mf hN Ω T hT s) := by
        field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ) hθ
  have h0 : g 0 = Ω.card * N := by
    simp [g, mf]
  rw [h0] at this
  have he := Real.exp_pos (θ ^ 2 * (c / (4 * K)))
  have : mf hN Ω T hT θ = g θ * Real.exp (θ ^ 2 * (c / (4 * K))) := by
    simp only [g]; rw [mul_assoc, ← Real.exp_add]; simp
  rw [this]
  exact mul_le_mul_of_nonneg_right ‹_› he.le

end Stein2


section Comb
open OMA.S_mo_193713

variable {n : ℕ}

abbrev Mv (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def sw (A : Table n) (m : Mv n) : Table n := fun r =>
  if r = m.1 then insert m.2.2.2 ((A m.1).erase m.2.2.1)
  else if r = m.2.1 then insert m.2.2.1 ((A m.2.1).erase m.2.2.2) else A r

def Valid (A : Table n) (m : Mv n) : Prop := m.2.2.1 ∈ A m.1 \ A m.2.1 ∧ m.2.2.2 ∈ A m.2.1 \ A m.1

instance (A : Table n) (m : Mv n) : Decidable (Valid A m) := by unfold Valid; infer_instance

noncomputable def om (A : Table n) (m : Mv n) : ℝ :=
  if Valid A m then 1 / ((A m.1 \ A m.2.1).card : ℝ) else 0

def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

lemma om_nonneg (A : Table n) (m : Mv n) : 0 ≤ om A m := by
  unfold om; split_ifs <;> positivity

lemma sw_entry (A : Table n) (m : Mv n) (hv : Valid A m) (x j : Fin n) :
    ind (j ∈ A x) - ind (j ∈ sw A m x) =
      (ind (x = m.1) - ind (x = m.2.1)) * (ind (j = m.2.2.1) - ind (j = m.2.2.2)) := by
  obtain ⟨i, k, a, b⟩ := m
  simp only [Valid, Finset.mem_sdiff] at hv
  obtain ⟨⟨hai, hak⟩, ⟨hbk, hbi⟩⟩ := hv
  have hik : i ≠ k := by rintro rfl; exact hak hai
  have hab : a ≠ b := by rintro rfl; exact hbi hai
  simp only [sw, ind]
  by_cases hx : x = i
  · subst hx
    simp only [if_true, hik, if_false, Finset.mem_insert, Finset.mem_erase]
    by_cases hja : j = a
    · subst hja; simp [hai, hab]
    · by_cases hjb : j = b
      · subst hjb; simp [hbi, hab, Ne.symm hab]
      · simp [hja, hjb]
  · by_cases hx' : x = k
    · subst hx'
      simp only [hx, if_false, if_true, Finset.mem_insert, Finset.mem_erase]
      by_cases hja : j = a
      · subst hja; simp [hak, hab]
      · by_cases hjb : j = b
        · subst hjb; simp [hbk, hab, Ne.symm hab]
        · simp [hja, hjb]
    · simp [hx, hx']

lemma sum_ind_eq (i : Fin n) : ∑ x : Fin n, ind (x = i) = 1 := by
  simp [ind]

lemma card_filter_eq_sum (p : Fin n → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ x, ind (p x) := by
  rw [Finset.card_filter]; push_cast; simp [ind]

lemma sw_mem {d : ℕ} (A : Table n) (hA : A ∈ tables n d) (m : Mv n) (hv : Valid A m) :
    sw A m ∈ tables n d := by
  simp only [tables, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  obtain ⟨hr, hc⟩ := hA
  have hv' := hv
  obtain ⟨i, k, a, b⟩ := m
  simp only [Valid, Finset.mem_sdiff] at hv
  obtain ⟨⟨hai, hak⟩, ⟨hbk, hbi⟩⟩ := hv
  have hik : i ≠ k := by rintro rfl; exact hak hai
  refine ⟨fun r => ?_, fun j => ?_⟩
  · simp only [sw]
    split_ifs with h1 h2
    · rw [Finset.card_insert_of_notMem (by simp [hbi]), Finset.card_erase_of_mem hai, hr]
      have := Finset.card_pos.mpr ⟨a, hai⟩; rw [hr] at this; omega
    · rw [Finset.card_insert_of_notMem (by simp [hak]), Finset.card_erase_of_mem hbk, hr]
      have := Finset.card_pos.mpr ⟨b, hbk⟩; rw [hr] at this; omega
    · exact hr r
  · have key : ((Finset.univ.filter (fun x => j ∈ sw A (i, k, a, b) x)).card : ℝ) =
        ((Finset.univ.filter (fun x => j ∈ A x)).card : ℝ) := by
      rw [card_filter_eq_sum, card_filter_eq_sum]
      have : ∑ x, (ind (j ∈ A x) - ind (j ∈ sw A (i, k, a, b) x)) = 0 := by
        simp_rw [sw_entry A _ hv' _ j, ← Finset.sum_mul, Finset.sum_sub_distrib]
        simp [sum_ind_eq]
      rw [Finset.sum_sub_distrib] at this; linarith
    rw [← hc j]; exact_mod_cast key

end Comb


section Exch
open OMA.S_mo_193713

variable {n : ℕ}

def swapm (m : Mv n) : Mv n := (m.1, m.2.1, m.2.2.2, m.2.2.1)

lemma sw_rows (A : Table n) (m : Mv n) (hv : Valid A m) :
    sw A m m.1 = insert m.2.2.2 ((A m.1).erase m.2.2.1) ∧
    sw A m m.2.1 = insert m.2.2.1 ((A m.2.1).erase m.2.2.2) := by
  obtain ⟨i, k, a, b⟩ := m
  simp only [Valid, Finset.mem_sdiff] at hv
  have hik : k ≠ i := by rintro rfl; exact hv.1.2 hv.1.1
  simp [sw, hik]

lemma valid_sw (A : Table n) (m : Mv n) (hv : Valid A m) : Valid (sw A m) (swapm m) := by
  obtain ⟨h1, h2⟩ := sw_rows A m hv
  obtain ⟨i, k, a, b⟩ := m
  simp only [Valid, Finset.mem_sdiff, swapm] at hv ⊢
  simp only at h1 h2
  rw [h1, h2]
  have hab : a ≠ b := by rintro rfl; exact hv.2.2 hv.1.1
  simp [hab, Ne.symm hab, hv.1.2, hv.2.2]

lemma sw_sw (A : Table n) (m : Mv n) (hv : Valid A m) : sw (sw A m) (swapm m) = A := by
  obtain ⟨h1, h2⟩ := sw_rows A m hv
  obtain ⟨i, k, a, b⟩ := m
  simp only [Valid, Finset.mem_sdiff] at hv
  simp only at h1 h2
  obtain ⟨⟨hai, hak⟩, ⟨hbk, hbi⟩⟩ := hv
  have hik : k ≠ i := by rintro rfl; exact hak hai
  funext r
  simp only [sw, swapm]
  split_ifs with hr1 hr2
  · subst hr1
    rw [Finset.erase_insert (by simp [hbi]), Finset.insert_erase hai]
  · subst hr2
    rw [Finset.erase_insert (by simp [hak]), Finset.insert_erase hbk]
  · simp [sw, hr1, hr2]

lemma card_sw (A : Table n) (m : Mv n) (hv : Valid A m) :
    ((sw A m m.1) \ (sw A m m.2.1)).card = (A m.1 \ A m.2.1).card := by
  obtain ⟨h1, h2⟩ := sw_rows A m hv
  rw [h1, h2]
  obtain ⟨i, k, a, b⟩ := m
  simp only [Valid, Finset.mem_sdiff] at hv
  obtain ⟨⟨hai, hak⟩, ⟨hbk, hbi⟩⟩ := hv
  have hab : a ≠ b := by rintro rfl; exact hbi hai
  have : insert b ((A i).erase a) \ insert a ((A k).erase b) = insert b ((A i \ A k).erase a) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [hab, Ne.symm hab, hbi]
      · simp [hxa, hxb]
  simp only
  rw [this, Finset.card_insert_of_notMem (by simp [hbi]), Finset.card_erase_of_mem (by simp [hai, hak])]
  have : 0 < (A i \ A k).card := Finset.card_pos.mpr ⟨a, by simp [hai, hak]⟩
  omega

lemma om_sw (A : Table n) (m : Mv n) (hv : Valid A m) : om (sw A m) (swapm m) = om A m := by
  unfold om
  rw [if_pos (valid_sw A m hv), if_pos hv]
  have := card_sw A m hv
  simp only [swapm]
  rw [this]

lemma exch {d : ℕ} (F : Table n → Table n → ℝ) :
    ∑ A ∈ tables n d, ∑ m, om A m * F A (sw A m) =
      ∑ A ∈ tables n d, ∑ m, om A m * F (sw A m) A := by
  rw [← Finset.sum_product' (f := fun A m => om A m * F A (sw A m)),
    ← Finset.sum_product' (f := fun A m => om A m * F (sw A m) A)]
  let φ : Table n × Mv n → Table n × Mv n := fun p =>
    if Valid p.1 p.2 then (sw p.1 p.2, swapm p.2) else p
  have hφφ : ∀ p, φ (φ p) = p := by
    intro p
    by_cases hv : Valid p.1 p.2
    · simp only [φ, if_pos hv]
      rw [if_pos (valid_sw _ _ hv), sw_sw _ _ hv]
      simp [swapm]
    · simp only [φ, if_neg hv]
  refine Finset.sum_nbij' φ φ ?_ ?_ (fun p _ => hφφ p) (fun p _ => hφφ p) ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    by_cases hv : Valid p.1 p.2
    · simp only [φ, if_pos hv]; exact sw_mem _ hp _ hv
    · simp only [φ, if_neg hv]; exact hp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    by_cases hv : Valid p.1 p.2
    · simp only [φ, if_pos hv]; exact sw_mem _ hp _ hv
    · simp only [φ, if_neg hv]; exact hp
  · intro p _
    by_cases hv : Valid p.1 p.2
    · simp only [φ, if_pos hv]
      rw [om_sw _ _ hv, sw_sw _ _ hv]
    · simp only [φ, if_neg hv, om, if_neg hv, zero_mul]

end Exch


section Sums
open OMA.S_mo_193713

variable {n : ℕ}

lemma pairsum (S T : Finset (Fin n)) (h : (S \ T).card = (T \ S).card) (f g : Fin n → ℝ) :
    ∑ a, ∑ b, (if a ∈ S \ T ∧ b ∈ T \ S then 1 / ((S \ T).card : ℝ) else 0) * (f a + g b) =
      ∑ a ∈ S \ T, f a + ∑ b ∈ T \ S, g b := by
  have e : ∀ a b, (if a ∈ S \ T ∧ b ∈ T \ S then 1 / ((S \ T).card : ℝ) else 0) * (f a + g b) =
      if a ∈ S \ T ∧ b ∈ T \ S then 1 / ((S \ T).card : ℝ) * (f a + g b) else 0 := by
    intro a b; split_ifs <;> simp
  simp_rw [e]
  have hU : ∀ (U V : Finset (Fin n)) (H : Fin n → Fin n → ℝ),
      ∑ a, ∑ b, (if a ∈ U ∧ b ∈ V then H a b else 0) = ∑ a ∈ U, ∑ b ∈ V, H a b := by
    intro U V H
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
    congr 1; ext p; simp [Finset.mem_product]
  rw [hU]
  rcases Nat.eq_zero_or_pos (S \ T).card with h0 | hpos
  · have h1 : S \ T = ∅ := Finset.card_eq_zero.mp h0
    have h2 : T \ S = ∅ := Finset.card_eq_zero.mp (h ▸ h0)
    simp [h1, h2]
  · have hh : ∀ a, ∑ b ∈ T \ S, 1 / ((S \ T).card : ℝ) * (f a + g b) =
        1 / ((S \ T).card : ℝ) * ((T \ S).card * f a + ∑ b ∈ T \ S, g b) := by
      intro a; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hh]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← h]
    have : ((S \ T).card : ℝ) ≠ 0 := by positivity
    field_simp

lemma sdiff_card_eq {d : ℕ} (S T : Finset (Fin n)) (hS : S.card = d) (hT : T.card = d) :
    (S \ T).card = (T \ S).card := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2; omega

lemma sum_mv (F : Mv n → ℝ) : ∑ m, F m = ∑ i, ∑ k, ∑ a, ∑ b, F (i, k, a, b) := by
  simp only [Fintype.sum_prod_type]

lemma om_eq (A : Table n) (i k a b : Fin n) :
    om A (i, k, a, b) = if a ∈ A i \ A k ∧ b ∈ A k \ A i then 1 / ((A i \ A k).card : ℝ) else 0 := rfl

lemma ind_sdiff_sub (S T : Finset (Fin n)) (j : Fin n) :
    ∑ a ∈ S \ T, ind (j = a) + ∑ b ∈ T \ S, -ind (j = b) = ind (j ∈ S) - ind (j ∈ T) := by
  simp only [ind, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_sdiff]
  by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;> simp [h1, h2]

/-- the drift entry identity -/
lemma drift_entry {d : ℕ} (A : Table n) (hA : A ∈ tables n d) (x j : Fin n) :
    ∑ m, om A m * ((ind (x = m.1) - ind (x = m.2.1)) * (ind (j = m.2.2.1) - ind (j = m.2.2.2))) =
      2 * n * ind (j ∈ A x) - 2 * d := by
  simp only [tables, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨hr, hc⟩ := hA
  rw [sum_mv]
  have inner : ∀ i k, ∑ a, ∑ b, om A (i, k, a, b) *
      ((ind (x = i) - ind (x = k)) * (ind (j = a) - ind (j = b))) =
      (ind (x = i) - ind (x = k)) * (ind (j ∈ A i) - ind (j ∈ A k)) := by
    intro i k
    have := pairsum (A i) (A k) (sdiff_card_eq (d := d) _ _ (hr i) (hr k))
      (fun a => (ind (x = i) - ind (x = k)) * ind (j = a))
      (fun b => -((ind (x = i) - ind (x = k)) * ind (j = b)))
    simp only [om_eq]
    rw [← ind_sdiff_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    convert this using 3
    · ring
    · simp [Finset.sum_neg_distrib]
  simp_rw [inner]
  have hcol : ∑ i, ind (j ∈ A i) = d := by
    rw [← card_filter_eq_sum, hc j]
  have hsel : ∀ F : Fin n → ℝ, ∑ i, ind (x = i) * F i = F x := by
    intro F; simp [ind]
  have hsel' : ∀ F : Fin n → ℝ, ∑ i, ind (x = i) = 1 := by
    intro F; simp [ind]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun y _ => hsel (fun x1 => ind (j ∈ A y) - ind (j ∈ A x1)))]
  simp_rw [← Finset.mul_sum]
  rw [hsel (fun y => ∑ x1, (ind (j ∈ A y) - ind (j ∈ A x1)))]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hcol]
  ring

end Sums


section Var
open OMA.S_mo_193713

variable {n : ℕ}

lemma sum_sq_diff (y : Fin n → ℝ) :
    ∑ i, ∑ k, (y i - y k) ^ 2 = 2 * n * ∑ i, y i ^ 2 - 2 * (∑ i, y i) ^ 2 := by
  have : ∀ i, ∑ k, (y i - y k) ^ 2 = n * y i ^ 2 - 2 * y i * ∑ k, y k + ∑ k, y k ^ 2 := by
    intro i
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma sum_sdiff_sq {d : ℕ} (A : Table n) (hA : A ∈ tables n d) (z : Fin n → ℝ) :
    ∑ i, ∑ k, ∑ a ∈ A i \ A k, z a ^ 2 = d * (n - d) * ∑ a, z a ^ 2 := by
  simp only [tables, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨hr, hc⟩ := hA
  have e : ∀ i k, ∑ a ∈ A i \ A k, z a ^ 2 = ∑ a, ind (a ∈ A i) * ((1 - ind (a ∈ A k)) * z a ^ 2) := by
    intro i k
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ A i \ A k)]
    have : Finset.univ.filter (fun a => a ∈ A i \ A k) = A i \ A k := by ext; simp
    rw [this]
    have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ A i \ A k),
        ind (a ∈ A i) * ((1 - ind (a ∈ A k)) * z a ^ 2) = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_not] at ha
      by_cases h : a ∈ A i
      · simp [ind, h, ha.2 h]
      · simp [ind, h]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_sdiff] at ha
    simp [ind, ha.1, ha.2]
  simp_rw [e]
  have hcol : ∀ a, ∑ i, ind (a ∈ A i) = d := by
    intro a; rw [← card_filter_eq_sum, hc a]
  calc ∑ i, ∑ k, ∑ a, ind (a ∈ A i) * ((1 - ind (a ∈ A k)) * z a ^ 2)
      = ∑ a, ∑ i, ∑ k, ind (a ∈ A i) * ((1 - ind (a ∈ A k)) * z a ^ 2) := by
        rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]; exact Finset.sum_comm
    _ = ∑ a, (∑ i, ind (a ∈ A i)) * ((∑ k, (1 - ind (a ∈ A k))) * z a ^ 2) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcol a, Finset.sum_sub_distrib, hcol a]
        simp; ring

end Var


section Var2
open OMA.S_mo_193713

variable {n : ℕ}

lemma var_scalar {d : ℕ} (A : Table n) (hA : A ∈ tables n d) (hn : 0 < n) (y z : Fin n → ℝ) :
    ∑ m, om A m * (2 * (z m.2.2.1 - z m.2.2.2) ^ 2 + 2 * (y m.1 - y m.2.1) ^ 2) ≤
      8 * d * (n - d) * (∑ i, y i ^ 2 + ∑ j, z j ^ 2) := by
  have hA' := hA
  simp only [tables, Finset.mem_filter, Finset.mem_univ, true_and] at hA'
  obtain ⟨hr, hc⟩ := hA'
  have hdn : d ≤ n := by
    have := Finset.card_le_univ (A ⟨0, hn⟩); rw [hr] at this; simpa using this
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hdnr : (d : ℝ) ≤ n := by exact_mod_cast hdn
  set c' : ℝ := 4 * d * (n - d) / n
  have step1 : ∑ m, om A m * (2 * (z m.2.2.1 - z m.2.2.2) ^ 2 + 2 * (y m.1 - y m.2.1) ^ 2) ≤
      ∑ m, om A m * ((4 * z m.2.2.1 ^ 2 + 2 * (y m.1 - y m.2.1) ^ 2) + 4 * z m.2.2.2 ^ 2) := by
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (om_nonneg A m)
    nlinarith [sq_nonneg (z m.2.2.1 + z m.2.2.2)]
  have key : ∀ i k, ∑ a, ∑ b, om A (i, k, a, b) * ((4 * z a ^ 2 + 2 * (y i - y k) ^ 2) + 4 * z b ^ 2) ≤
      4 * ∑ a ∈ A i \ A k, z a ^ 2 + 4 * ∑ b ∈ A k \ A i, z b ^ 2 + c' * (y i - y k) ^ 2 := by
    intro i k
    simp only [om_eq]
    rw [pairsum (A i) (A k) (sdiff_card_eq (d := d) _ _ (hr i) (hr k))
      (fun a => 4 * z a ^ 2 + 2 * (y i - y k) ^ 2) (fun b => 4 * z b ^ 2)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (A i \ A k).card ≤ d := (Finset.card_le_card Finset.sdiff_subset).trans (hr i).le
    have h2 : (A i \ A k).card ≤ n - d := by
      have : A i \ A k ⊆ Finset.univ \ A k := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have := Finset.card_le_card this
      rw [Finset.card_univ_diff, hr k, Fintype.card_fin] at this; exact this
    have h1r : ((A i \ A k).card : ℝ) ≤ d := by exact_mod_cast h1
    have h2r : ((A i \ A k).card : ℝ) ≤ n - d := by
      have : (((n - d : ℕ)) : ℝ) = n - d := by push_cast [Nat.cast_sub hdn]; ring
      rw [← this]; exact_mod_cast h2
    have hμ : ((A i \ A k).card : ℝ) * 2 ≤ c' := by
      simp only [c']
      rw [le_div_iff₀ hnr]
      have hμ0 : (0 : ℝ) ≤ (A i \ A k).card := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_right hμ (sq_nonneg (y i - y k))
    nlinarith
  calc _ ≤ _ := step1
    _ = ∑ i, ∑ k, ∑ a, ∑ b, om A (i, k, a, b) * ((4 * z a ^ 2 + 2 * (y i - y k) ^ 2) + 4 * z b ^ 2) :=
        sum_mv _
    _ ≤ ∑ i, ∑ k, (4 * ∑ a ∈ A i \ A k, z a ^ 2 + 4 * ∑ b ∈ A k \ A i, z b ^ 2 + c' * (y i - y k) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => key i k
    _ = 4 * (∑ i, ∑ k, ∑ a ∈ A i \ A k, z a ^ 2) + 4 * (∑ i, ∑ k, ∑ a ∈ A i \ A k, z a ^ 2)
        + c' * ∑ i, ∑ k, (y i - y k) ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i k => ∑ b ∈ A k \ A i, z b ^ 2)]
    _ = 8 * (d * (n - d) * ∑ a, z a ^ 2) + c' * (2 * n * ∑ i, y i ^ 2 - 2 * (∑ i, y i) ^ 2) := by
        rw [sum_sdiff_sq A hA, sum_sq_diff]; ring
    _ ≤ _ := by
        have hc0 : 0 ≤ c' := by simp only [c']; apply div_nonneg _ hnr.le; nlinarith
        have : c' * (2 * n) = 8 * d * (n - d) := by simp only [c']; field_simp; ring
        have e : c' * (2 * n * ∑ i, y i ^ 2 - 2 * (∑ i, y i) ^ 2) =
            8 * d * (n - d) * ∑ i, y i ^ 2 - 2 * c' * (∑ i, y i) ^ 2 := by rw [← this]; ring
        rw [e]
        nlinarith [mul_nonneg hc0 (sq_nonneg (∑ i, y i))]

end Var2


section Mat
open OMA.S_mo_193713

variable {n : ℕ}

noncomputable def dil (d : ℕ) (A : Table n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (centered d A) (Matrix.transpose (centered d A)) 0

noncomputable def TT (d : ℕ) (A : Table n) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  Matrix.toEuclideanLin (dil d A)

lemma TT_symm (d : ℕ) (A : Table n) : (TT d A).IsSymmetric := by
  unfold TT dil
  rw [← Matrix.isHermitian_iff_isSymmetric]
  apply Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero _ Matrix.isHermitian_zero
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

lemma TT_inl (d : ℕ) (A : Table n) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (r : Fin n) :
    TT d A x (Sum.inl r) = ∑ j, centered d A r j * x (Sum.inr j) := by
  simp [TT, dil, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks]

lemma TT_inr (d : ℕ) (A : Table n) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (s : Fin n) :
    TT d A x (Sum.inr s) = ∑ r, centered d A r s * x (Sum.inl r) := by
  simp [TT, dil, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks]

end Mat


section Mat2
open OMA.S_mo_193713

variable {n : ℕ}

lemma centered_sub (d : ℕ) (A B : Table n) (r j : Fin n) :
    centered d A r j - centered d B r j = ind (j ∈ A r) - ind (j ∈ B r) := by
  simp [centered, ind]

lemma sum_ind_diff (F : Fin n → ℝ) (a b : Fin n) :
    ∑ j, (ind (j = a) - ind (j = b)) * F j = F a - F b := by
  simp [ind, sub_mul, Finset.sum_sub_distrib]

lemma diff_inl {d : ℕ} (A : Table n) (m : Mv n) (hv : Valid A m) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (r : Fin n) : (TT d A x - TT d (sw A m) x) (Sum.inl r) =
      (ind (r = m.1) - ind (r = m.2.1)) * (x (Sum.inr m.2.2.1) - x (Sum.inr m.2.2.2)) := by
  rw [PiLp.sub_apply, TT_inl, TT_inl, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, centered_sub, sw_entry A m hv, mul_assoc, ← Finset.mul_sum]
  rw [sum_ind_diff (fun j => x (Sum.inr j))]

lemma diff_inr {d : ℕ} (A : Table n) (m : Mv n) (hv : Valid A m) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (s : Fin n) : (TT d A x - TT d (sw A m) x) (Sum.inr s) =
      (ind (s = m.2.2.1) - ind (s = m.2.2.2)) * (x (Sum.inl m.1) - x (Sum.inl m.2.1)) := by
  rw [PiLp.sub_apply, TT_inr, TT_inr, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, centered_sub, sw_entry A m hv]
  have : ∀ r, (ind (r = m.1) - ind (r = m.2.1)) * (ind (s = m.2.2.1) - ind (s = m.2.2.2)) *
      x (Sum.inl r) = (ind (s = m.2.2.1) - ind (s = m.2.2.2)) *
      ((ind (r = m.1) - ind (r = m.2.1)) * x (Sum.inl r)) := fun r => by ring
  simp_rw [this, ← Finset.mul_sum]
  rw [sum_ind_diff (fun j => x (Sum.inl j))]

lemma sum_ind_sq (i k : Fin n) (h : i ≠ k) : ∑ r, (ind (r = i) - ind (r = k)) ^ 2 = 2 := by
  have : ∀ r, (ind (r = i) - ind (r = k)) ^ 2 = ind (r = i) + ind (r = k) := by
    intro r
    by_cases h1 : r = i
    · subst h1; simp [ind, h]
    · by_cases h2 : r = k
      · subst h2; simp [ind, h1]
      · simp [ind, h1, h2]
  simp_rw [this, Finset.sum_add_distrib, sum_ind_eq]; norm_num

lemma diff_norm {d : ℕ} (A : Table n) (m : Mv n) (hv : Valid A m) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖TT d A x - TT d (sw A m) x‖ ^ 2 =
      2 * (x (Sum.inr m.2.2.1) - x (Sum.inr m.2.2.2)) ^ 2 + 2 * (x (Sum.inl m.1) - x (Sum.inl m.2.1)) ^ 2 := by
  have hv' := hv
  obtain ⟨i, k, a, b⟩ := m
  simp only [Valid, Finset.mem_sdiff] at hv'
  obtain ⟨⟨hai, hak⟩, ⟨hbk, hbi⟩⟩ := hv'
  have hik : i ≠ k := by rintro rfl; exact hak hai
  have hab : a ≠ b := by rintro rfl; exact hbi hai
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [diff_inl A _ hv x, diff_inr A _ hv x, mul_pow, ← Finset.sum_mul]
  rw [sum_ind_sq _ _ hik, sum_ind_sq _ _ hab]

end Mat2


section Mat3
open OMA.S_mo_193713

variable {n : ℕ}

lemma hvar_concrete {d : ℕ} (A : Table n) (hA : A ∈ tables n d) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ∑ m, om A m * ‖TT d A x - TT d (sw A m) x‖ ^ 2 ≤ (8 * d * (n - d)) * ‖x‖ ^ 2 := by
  have e : ∀ m, om A m * ‖TT d A x - TT d (sw A m) x‖ ^ 2 =
      om A m * (2 * (x (Sum.inr m.2.2.1) - x (Sum.inr m.2.2.2)) ^ 2 +
        2 * (x (Sum.inl m.1) - x (Sum.inl m.2.1)) ^ 2) := by
    intro m
    by_cases hv : Valid A m
    · rw [diff_norm A m hv]
    · simp [om, hv]
  simp_rw [e]
  have := var_scalar A hA hn (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j))
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simpa [Real.norm_eq_abs, sq_abs] using this

lemma hdrift_concrete {d : ℕ} (A : Table n) (hA : A ∈ tables n d) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ∑ m, om A m • (TT d A x - TT d (sw A m) x) = ((2 * n : ℝ)) • TT d A x := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine PiLp.ext fun p => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rcases p with r | s
  · have e : ∀ m, om A m * (TT d A x - TT d (sw A m) x) (Sum.inl r) =
        ∑ j, (om A m * ((ind (r = m.1) - ind (r = m.2.1)) * (ind (j = m.2.2.1) - ind (j = m.2.2.2))))
          * x (Sum.inr j) := by
      intro m
      by_cases hv : Valid A m
      · rw [diff_inl A m hv, ← sum_ind_diff (fun j => x (Sum.inr j)), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      · simp [om, hv]
    simp_rw [e]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, drift_entry A hA, TT_inl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [centered]; field_simp; simp [ind]; ring
  · have e : ∀ m, om A m * (TT d A x - TT d (sw A m) x) (Sum.inr s) =
        ∑ r, (om A m * ((ind (r = m.1) - ind (r = m.2.1)) * (ind (s = m.2.2.1) - ind (s = m.2.2.2))))
          * x (Sum.inl r) := by
      intro m
      by_cases hv : Valid A m
      · rw [diff_inr A m hv, ← sum_ind_diff (fun j => x (Sum.inl j)), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      · simp [om, hv]
    simp_rw [e]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, drift_entry A hA, TT_inr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [centered]; field_simp; simp [ind]; ring

end Mat3


section Norm
open OMA.S_mo_193713 RealInnerProductSpace

variable {n : ℕ}

lemma eig_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (hN : Module.finrank ℝ E = N) (hNpos : 0 < N) {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) :
    ∃ i0, ∀ x, ⟪x, S x⟫ ≤ hS.eigenvalues hN i0 * ‖x‖ ^ 2 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (hS.eigenvalues hN)
    ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
  refine ⟨i0, fun x => ?_⟩
  rw [← (hS.eigenvectorBasis hN).sum_inner_mul_inner x (S x),
    ← (hS.eigenvectorBasis hN).sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← hS (hS.eigenvectorBasis hN j) x, hS.apply_eigenvectorBasis]
  simp only [RCLike.ofReal_real_eq_id, id, inner_smul_left]
  simp only [conj_trivial]
  rw [real_inner_comm x]
  nlinarith [hi0 j (Finset.mem_univ _), sq_nonneg ⟪hS.eigenvectorBasis hN j, x⟫]

lemma quad_TT (d : ℕ) (A : Table n) (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    let w := Matrix.toEuclideanLin (centered d A) v
    let X : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 (Sum.elim (fun i => s * w i) (fun j => v j))
    ⟪X, TT d A X⟫ = 2 * s * ‖w‖ ^ 2 ∧ ‖X‖ ^ 2 = s ^ 2 * ‖w‖ ^ 2 + ‖v‖ ^ 2 := by
  intro w X
  constructor
  · rw [PiLp.inner_apply, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
    simp only [TT_inl, TT_inr]
    have hw : ∀ i, w i = ∑ j, centered d A i j * v j := by
      intro i; simp [w, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
    have hX1 : ∀ i, X (Sum.inl i) = s * w i := fun i => rfl
    have hX2 : ∀ j, X (Sum.inr j) = v j := fun j => rfl
    simp only [hX1, hX2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs, sq_abs]
    have h1 : ∀ x, (∑ x_1, centered d A x x_1 * v x_1) * (s * w x) = s * w x ^ 2 := by
      intro x; rw [hw x]; ring
    have h2 : ∑ x, (∑ x_1, centered d A x_1 x * (s * w x_1)) * v x = s * ∑ x, w x ^ 2 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ∑ x, centered d A y x * (s * w y) * v x = s * w y * ∑ x, centered d A y x * v x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
      rw [this, ← hw y]; ring
    simp only [h1, h2, ← Finset.mul_sum]; ring
  · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp [X, Real.norm_eq_abs, sq_abs, mul_pow]

end Norm


section Norm2
open OMA.S_mo_193713 RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

lemma hN2 (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 2 * n := by
  rw [finrank_euclideanSpace]; simp; ring

lemma scal_aux (a b l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h : ∀ s : ℝ, 2 * s * a ^ 2 ≤ l * (s ^ 2 * a ^ 2 + b ^ 2)) (hab : b = 0 → a = 0) : a ≤ l * b := by
  rcases ha.eq_or_lt with h0 | hapos
  · rw [← h0]; positivity
  rcases hb.eq_or_lt with h0 | hbpos
  · exact absurd (hab h0.symm) hapos.ne'
  have := h (b / a)
  have e1 : 2 * (b / a) * a ^ 2 = 2 * b * a := by field_simp
  have e2 : l * ((b / a) ^ 2 * a ^ 2 + b ^ 2) = 2 * l * b ^ 2 := by field_simp; ring
  rw [e1, e2] at this
  nlinarith

lemma norm_le_eig (d : ℕ) (A : Table n) (hn : 0 < n) :
    ∃ i0, ‖centered d A‖ ≤ (TT_symm d A).eigenvalues (hN2 n) i0 := by
  obtain ⟨i0, hq⟩ := eig_max (hN2 n) (by omega) (TT_symm d A)
  refine ⟨i0, ?_⟩
  set l := (TT_symm d A).eigenvalues (hN2 n) i0
  have key : ∀ v : EuclideanSpace ℝ (Fin n), ∀ s : ℝ,
      2 * s * ‖Matrix.toEuclideanLin (centered d A) v‖ ^ 2 ≤
        l * (s ^ 2 * ‖Matrix.toEuclideanLin (centered d A) v‖ ^ 2 + ‖v‖ ^ 2) := by
    intro v s
    obtain ⟨h1, h2⟩ := quad_TT d A v s
    have := hq (WithLp.toLp 2 (Sum.elim (fun i => s * Matrix.toEuclideanLin (centered d A) v i)
      (fun j => v j)))
    rw [h1, h2] at this; exact this
  have hl : 0 ≤ l := by
    have := key (EuclideanSpace.single ⟨0, hn⟩ 1) 0
    simp at this; exact this
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hl
  intro v
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  refine scal_aux _ _ l (norm_nonneg _) (norm_nonneg _) hl (key v) ?_
  intro hv
  rw [norm_eq_zero] at hv ⊢
  rw [hv, map_zero]

end Norm2

end OMAProof

open OMA.S_mo_193713 in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_193713.main := by
  intro n d hn hdn t θ ht hθ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hdnr : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have SB := OMAProof.stein_bound (OMAProof.hN2 n) (tables n d) (OMAProof.TT d) (OMAProof.TT_symm d)
    OMAProof.sw OMAProof.om (2 * n) (8 * d * (n - d)) (by positivity) (by nlinarith)
    OMAProof.om_nonneg (fun F => OMAProof.exch F)
    (fun A hA x => OMAProof.hdrift_concrete A hA hn x)
    (fun A hA x => OMAProof.hvar_concrete A hA hn x) θ hθ.le
  have hexp : (8 * d * (n - d) / (4 * (2 * n)) : ℝ) = d * (1 - d / n) := by
    field_simp; ring
  rw [hexp] at SB
  push_cast at SB
  have tail : tailCount n d t * Real.exp (θ * t) ≤ OMAProof.mf (OMAProof.hN2 n) (tables n d)
      (OMAProof.TT d) (OMAProof.TT_symm d) θ := by
    unfold tailCount OMAProof.mf
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    calc _ ≤ ∑ A ∈ (tables n d).filter (fun A => t ≤ ‖centered d A‖),
          ∑ i, Real.exp (θ * (OMAProof.TT_symm d A).eigenvalues (OMAProof.hN2 n) i) := by
          refine Finset.sum_le_sum fun A hA => ?_
          simp only [Finset.mem_filter] at hA
          obtain ⟨i0, hi0⟩ := OMAProof.norm_le_eig d A hn
          simp only [Nat.cast_one, one_mul]
          calc Real.exp (θ * t) ≤ Real.exp (θ * (OMAProof.TT_symm d A).eigenvalues (OMAProof.hN2 n) i0) := by
                apply Real.exp_le_exp.mpr
                exact mul_le_mul_of_nonneg_left (hA.2.trans hi0) hθ.le
            _ ≤ _ := Finset.single_le_sum (f := fun i =>
                Real.exp (θ * (OMAProof.TT_symm d A).eigenvalues (OMAProof.hN2 n) i))
                (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun A _ _ => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
  have he := Real.exp_pos (θ * t)
  have : Real.exp (θ ^ 2 * (d * (1 - (d : ℝ) / n)) - θ * t) =
      Real.exp (θ ^ 2 * (d * (1 - (d : ℝ) / n))) / Real.exp (θ * t) := Real.exp_sub _ _
  rw [this, ← mul_div_assoc, le_div_iff₀ he]
  linarith
