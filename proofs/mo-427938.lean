import OMAStatements.S_mo_427938
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_427938
open scoped Topology

namespace MO427938Disproof

/-- Standard basis vector `e_i` in `Fin 3 → ℝ`. -/
def eVec (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- One-variable coordinate-line derivative bridge for `partialDeriv`. -/
lemma partialDeriv_eq_of_hasDerivAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {i : Fin 3} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • eVec i)) d 0) :
    partialDeriv i f x = d := by
  have hline : HasDerivAt (fun t : ℝ => x + t • eVec i) (eVec i) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const (eVec i)).const_add x
    simpa using h1
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • eVec i) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • eVec i)) (fderiv ℝ f x (eVec i)) 0 :=
    hfd.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.unique hd

lemma hasDerivAt_coord (x : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => (x + t • eVec i) j) (if j = i then 1 else 0) 0 := by
  by_cases hji : j = i
  · subst hji
    have heq : (fun t : ℝ => (x + t • eVec j) j) = fun t => x j + t := by
      ext t; simp [eVec]
    rw [heq, if_pos rfl]
    exact (hasDerivAt_id' (0 : ℝ)).const_add (x j)
  · have heq : (fun t : ℝ => (x + t • eVec i) j) = fun _ => x j := by
      ext t; simp [eVec, Pi.single_eq_of_ne hji]
    rw [heq, if_neg hji]
    exact hasDerivAt_const (0 : ℝ) (x j)

lemma hasDerivAt_coord_sq (x : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => ((x + t • eVec i) j) ^ 2)
      (if j = i then 2 * x j else 0) 0 := by
  have h := (hasDerivAt_coord x i j).pow 2
  have h0 : (x + (0 : ℝ) • eVec i) j = x j := by simp
  rw [h0] at h
  refine h.congr_deriv ?_
  by_cases hji : j = i <;> simp [hji]

/-- Defining function for the one-sheeted hyperboloid domain `Ω₀ = {x₀² + x₁² - x₂² < 1/2}`. -/
noncomputable def ρ₀ (x : Fin 3 → ℝ) : ℝ := (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - 1 / 2

def Ω₀ : Set (Fin 3 → ℝ) := {x | ρ₀ x < 0}

def U₀ : Set (Fin 3 → ℝ) := {x | (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 < 3 / 4}

noncomputable def ν₀ (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (sqNorm (grad ρ₀ x)))⁻¹ • grad ρ₀ x

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => x i) :=
  contDiff_apply ℝ ℝ i

lemma contDiff_ρ₀ : ContDiff ℝ ⊤ ρ₀ := by
  unfold ρ₀
  exact ((((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).sub
    ((contDiff_coord 2).pow 2)).sub contDiff_const

lemma isOpen_Ω₀ : IsOpen Ω₀ :=
  isOpen_lt contDiff_ρ₀.continuous continuous_const

lemma isOpen_U₀ : IsOpen U₀ := by
  have hc : Continuous (fun x : Fin 3 → ℝ => (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2) :=
    (((continuous_apply (0 : Fin 3)).pow 2).add ((continuous_apply (1 : Fin 3)).pow 2)).sub
      ((continuous_apply (2 : Fin 3)).pow 2)
  exact isOpen_lt hc continuous_const

lemma zero_mem_Ω₀ : (0 : Fin 3 → ℝ) ∈ Ω₀ := by
  show ρ₀ 0 < 0
  simp [ρ₀]

lemma closure_Ω₀ : closure Ω₀ = {x | ρ₀ x ≤ 0} := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun x hx => le_of_lt (show ρ₀ x < 0 from hx))
      (isClosed_le contDiff_ρ₀.continuous continuous_const)
  · intro x hx
    have hx' : ρ₀ x ≤ 0 := hx
    by_cases hlt : ρ₀ x < 0
    · exact subset_closure hlt
    · have heq : ρ₀ x = 0 := le_antisymm hx' (not_lt.mp hlt)
      have hsum : (x 0) ^ 2 + (x 1) ^ 2 = (x 2) ^ 2 + 1 / 2 := by
        unfold ρ₀ at heq; linarith
      let seq : ℕ → Fin 3 → ℝ := fun n i =>
        if i = 2 then x 2 else (1 - (n + 2 : ℝ)⁻¹) * x i
      have hmem : ∀ n : ℕ, seq n ∈ Ω₀ := by
        intro n
        have hpos : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
        have hlt1 : 1 - (n + 2 : ℝ)⁻¹ < 1 := by linarith
        have hnn : 0 ≤ 1 - (n + 2 : ℝ)⁻¹ := by
          have : (n + 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith
        have hsq_lt : (1 - (n + 2 : ℝ)⁻¹) ^ 2 < 1 := by nlinarith
        have hpos_r2 : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by nlinarith
        show ρ₀ (seq n) < 0
        unfold ρ₀
        simp only [seq, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          ↓reduceIte]
        nlinarith
      have htend : Tendsto seq atTop (𝓝 x) := by
        rw [tendsto_pi_nhds]
        intro i
        by_cases hi : i = 2
        · subst hi; simp [seq]
        · simp only [seq, hi, ↓reduceIte]
          have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) * x i) atTop (𝓝 ((1 - 0) * x i)) :=
            (tendsto_const_nhds.sub hinv).mul_const (x i)
          simpa using h1
      exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

lemma frontier_Ω₀ : frontier Ω₀ = {x | ρ₀ x = 0} := by
  rw [frontier, closure_Ω₀, isOpen_Ω₀.interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Ω₀, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

lemma closure_Ω₀_subset_U₀ : closure Ω₀ ⊆ U₀ := by
  rw [closure_Ω₀]
  intro x hx
  have hx' : ρ₀ x ≤ 0 := hx
  show (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 < 3 / 4
  unfold ρ₀ at hx'
  linarith

lemma Ω₀_subset_U₀ : Ω₀ ⊆ U₀ :=
  subset_closure.trans closure_Ω₀_subset_U₀

lemma isConnected_Ω₀ : IsConnected Ω₀ := by
  refine IsPathConnected.isConnected ⟨0, zero_mem_Ω₀, fun x hx => ?_⟩
  let zpt : Fin 3 → ℝ := fun i => if i = 2 then x 2 else 0
  have h1 : JoinedIn Ω₀ 0 zpt := by
    refine ⟨⟨⟨fun t => (t : ℝ) • zpt, continuous_subtype_val.smul continuous_const⟩,
      by ext i; simp, by ext i; simp⟩, fun t => ?_⟩
    show ρ₀ ((t : ℝ) • zpt) < 0
    unfold ρ₀
    simp only [Pi.smul_apply, smul_eq_mul, zpt, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, mul_zero, zero_pow two_ne_zero]
    nlinarith
  have h2 : JoinedIn Ω₀ zpt x := by
    refine ⟨⟨⟨fun t i => if i = 2 then x 2 else (t : ℝ) * x i,
      continuous_pi fun i => by
        by_cases hi : i = 2
        · subst hi; simp [continuous_const]
        · simp only [hi, ↓reduceIte]; exact continuous_subtype_val.mul continuous_const⟩,
      by ext i; by_cases hi : i = 2 <;> simp [zpt, hi],
      by ext i; by_cases hi : i = 2 <;> simp [hi]⟩, fun t => ?_⟩
    show ρ₀ (fun i => if i = 2 then x 2 else (t : ℝ) * x i) < 0
    unfold ρ₀
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have htsq : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
    have hx' : (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 - 1 / 2 < 0 := hx
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact h1.trans h2

lemma partialDeriv_ρ₀_0 (x : Fin 3 → ℝ) : partialDeriv 0 ρ₀ x = 2 * x 0 := by
  refine partialDeriv_eq_of_hasDerivAt (contDiff_ρ₀.differentiable (by simp) x) ?_
  have h := (((hasDerivAt_coord_sq x 0 0).add (hasDerivAt_coord_sq x 0 1)).sub
    (hasDerivAt_coord_sq x 0 2)).sub (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
  exact h.congr_deriv (by simp)

lemma partialDeriv_ρ₀_1 (x : Fin 3 → ℝ) : partialDeriv 1 ρ₀ x = 2 * x 1 := by
  refine partialDeriv_eq_of_hasDerivAt (contDiff_ρ₀.differentiable (by simp) x) ?_
  have h := (((hasDerivAt_coord_sq x 1 0).add (hasDerivAt_coord_sq x 1 1)).sub
    (hasDerivAt_coord_sq x 1 2)).sub (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
  exact h.congr_deriv (by simp)

lemma partialDeriv_ρ₀_2 (x : Fin 3 → ℝ) : partialDeriv 2 ρ₀ x = -2 * x 2 := by
  refine partialDeriv_eq_of_hasDerivAt (contDiff_ρ₀.differentiable (by simp) x) ?_
  have h := (((hasDerivAt_coord_sq x 2 0).add (hasDerivAt_coord_sq x 2 1)).sub
    (hasDerivAt_coord_sq x 2 2)).sub (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
  exact h.congr_deriv (by simp)

lemma isC1Domain_Ω₀ : IsC1Domain Ω₀ ν₀ := by
  refine ⟨isOpen_Ω₀, isConnected_Ω₀, fun p hp => ?_⟩
  refine ⟨Set.univ, ρ₀, isOpen_univ, trivial,
    (contDiff_ρ₀.of_le (by simp)).contDiffOn, ?_, ?_, ?_, rfl⟩
  · ext x; simp [Ω₀]
  · ext x; simp [frontier_Ω₀]
  · intro hgrad
    have h0 : partialDeriv 0 ρ₀ p = 0 := congrFun hgrad 0
    have h1 : partialDeriv 1 ρ₀ p = 0 := congrFun hgrad 1
    rw [partialDeriv_ρ₀_0] at h0
    rw [partialDeriv_ρ₀_1] at h1
    rw [frontier_Ω₀] at hp
    have hp' : (p 0) ^ 2 + (p 1) ^ 2 - (p 2) ^ 2 - 1 / 2 = 0 := hp
    nlinarith

/-! ### Explicit oblate spheroidal harmonic function `φ₀` on `U₀` -/

def A (x : Fin 3 → ℝ) : ℝ := (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 1
def D (x : Fin 3 → ℝ) : ℝ := (A x) ^ 2 + 4 * (x 2) ^ 2
noncomputable def q (x : Fin 3 → ℝ) : ℝ := Real.sqrt (D x)
noncomputable def W (x : Fin 3 → ℝ) : ℝ := q x - A x
noncomputable def w (x : Fin 3 → ℝ) : ℝ := Real.sqrt (W x)
noncomputable def s (x : Fin 3 → ℝ) : ℝ := Real.sqrt 2 * x 2 / w x
noncomputable def φ₀ (x : Fin 3 → ℝ) : ℝ := Real.arctan (s x)

lemma D_pos {x : Fin 3 → ℝ} (hx : x ∈ U₀) : 0 < D x := by
  have hx' : (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 < 3 / 4 := hx
  by_cases hz : x 2 = 0
  · have hA : A x < -1 / 4 := by unfold A; rw [hz] at hx' ⊢; linarith
    unfold D; nlinarith
  · have hz2 : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero hz
    unfold D; nlinarith [sq_nonneg (A x)]

lemma q_pos {x : Fin 3 → ℝ} (hx : x ∈ U₀) : 0 < q x :=
  Real.sqrt_pos.mpr (D_pos hx)

lemma q_sq {x : Fin 3 → ℝ} (hx : x ∈ U₀) : (q x) ^ 2 = D x :=
  Real.sq_sqrt (le_of_lt (D_pos hx))

lemma W_pos {x : Fin 3 → ℝ} (hx : x ∈ U₀) : 0 < W x := by
  have hx' : (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 < 3 / 4 := hx
  have hq : 0 < q x := q_pos hx
  have hq2 : (q x) ^ 2 = (A x) ^ 2 + 4 * (x 2) ^ 2 := q_sq hx
  unfold W
  by_cases hz : x 2 = 0
  · have hA : A x < 0 := by unfold A; rw [hz] at hx' ⊢; linarith
    linarith
  · have hz2 : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero hz
    nlinarith

lemma w_pos {x : Fin 3 → ℝ} (hx : x ∈ U₀) : 0 < w x :=
  Real.sqrt_pos.mpr (W_pos hx)

lemma w_sq {x : Fin 3 → ℝ} (hx : x ∈ U₀) : (w x) ^ 2 = W x :=
  Real.sq_sqrt (le_of_lt (W_pos hx))

lemma W_mul_q_add_A {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    W x * (q x + A x) = 4 * (x 2) ^ 2 := by
  have hq2 : (q x) ^ 2 = (A x) ^ 2 + 4 * (x 2) ^ 2 := q_sq hx
  unfold W; linarith

lemma two_mul_s_sq {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    2 * (s x) ^ 2 = q x + A x := by
  have hWpos : 0 < W x := W_pos hx
  have hW : W x ≠ 0 := ne_of_gt hWpos
  have hw2 : (w x) ^ 2 = W x := w_sq hx
  have hprod := W_mul_q_add_A hx
  have hs2 : 2 * (s x) ^ 2 * W x = 4 * (x 2) ^ 2 := by
    unfold s
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hw2, mul_pow, hsq2]
    field_simp [hW]
    ring
  nlinarith

lemma A_eq {x : Fin 3 → ℝ} (hx : x ∈ U₀) : A x = 2 * (s x) ^ 2 - q x := by
  linarith [two_mul_s_sq hx]

lemma W_eq {x : Fin 3 → ℝ} (hx : x ∈ U₀) : W x = 2 * (q x - (s x) ^ 2) := by
  unfold W; linarith [two_mul_s_sq hx]

lemma z_eq {x : Fin 3 → ℝ} (hx : x ∈ U₀) : Real.sqrt 2 * x 2 = w x * s x := by
  have hwn : w x ≠ 0 := ne_of_gt (w_pos hx)
  unfold s; field_simp [hwn]

lemma z_sq_eq {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    (x 2) ^ 2 = (s x) ^ 2 * (q x - (s x) ^ 2) := by
  have h1 := congrArg (fun t : ℝ => t ^ 2) (z_eq hx)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, hsq2, mul_pow, w_sq hx, W_eq hx] at h1
  linarith

lemma r_sq_eq {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    (x 0) ^ 2 + (x 1) ^ 2 = (1 + (s x) ^ 2) * (1 + (s x) ^ 2 - q x) := by
  have hA : (x 0) ^ 2 + (x 1) ^ 2 = A x + 1 - (x 2) ^ 2 := by unfold A; ring
  rw [hA, A_eq hx, z_sq_eq hx]
  ring

/-! ### Smoothness of `A, D, q, W, w, s, φ₀` on `U₀` -/

lemma contDiff_A : ContDiff ℝ ⊤ A := by
  unfold A
  exact ((((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add
    ((contDiff_coord 2).pow 2)).sub contDiff_const

lemma contDiff_D : ContDiff ℝ ⊤ D := by
  unfold D
  exact (contDiff_A.pow 2).add (contDiff_const.mul ((contDiff_coord 2).pow 2))

lemma contDiffOn_q : ContDiffOn ℝ ⊤ q U₀ :=
  contDiff_D.contDiffOn.sqrt fun _ hx => ne_of_gt (D_pos hx)

lemma contDiffOn_W : ContDiffOn ℝ ⊤ W U₀ :=
  contDiffOn_q.sub contDiff_A.contDiffOn

lemma contDiffOn_w : ContDiffOn ℝ ⊤ w U₀ :=
  contDiffOn_W.sqrt fun _ hx => ne_of_gt (W_pos hx)

lemma contDiffOn_s : ContDiffOn ℝ ⊤ s U₀ :=
  (contDiffOn_const.mul (contDiff_coord 2).contDiffOn).div contDiffOn_w
    fun _ hx => ne_of_gt (w_pos hx)

lemma contDiffOn_φ₀ : ContDiffOn ℝ ⊤ φ₀ U₀ :=
  Real.contDiff_arctan.comp_contDiffOn contDiffOn_s

/-! ### Coordinate-line derivatives of `A, D, q, W, w, s, φ₀` at `x ∈ U₀` -/

lemma hasDerivAt_A (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => A (x + t • eVec i)) (2 * x i) 0 := by
  have h := (((hasDerivAt_coord_sq x i 0).add (hasDerivAt_coord_sq x i 1)).add
    (hasDerivAt_coord_sq x i 2)).sub (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  refine h.congr_deriv ?_
  fin_cases i <;> simp

lemma hasDerivAt_D_01 {x : Fin 3 → ℝ} {i : Fin 3} (hi : i ≠ 2) :
    HasDerivAt (fun t : ℝ => D (x + t • eVec i)) (4 * A x * x i) 0 := by
  have hA := (hasDerivAt_A x i).pow 2
  have hA0 : A (x + (0 : ℝ) • eVec i) = A x := by simp
  rw [hA0] at hA
  have hz := (hasDerivAt_coord_sq x i 2).const_mul (4 : ℝ)
  have h := hA.add hz
  rw [if_neg hi.symm] at h
  exact h.congr_deriv (by ring)

lemma hasDerivAt_D_2 (x : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => D (x + t • eVec 2)) (4 * (A x + 2) * x 2) 0 := by
  have hA := (hasDerivAt_A x 2).pow 2
  have hA0 : A (x + (0 : ℝ) • eVec 2) = A x := by simp
  rw [hA0] at hA
  have hz := (hasDerivAt_coord_sq x 2 2).const_mul (4 : ℝ)
  have h := hA.add hz
  rw [if_pos rfl] at h
  exact h.congr_deriv (by ring)

lemma hasDerivAt_q_01 {x : Fin 3 → ℝ} (hx : x ∈ U₀) {i : Fin 3} (hi : i ≠ 2) :
    HasDerivAt (fun t : ℝ => q (x + t • eVec i)) (2 * A x * x i / q x) 0 := by
  have hD := hasDerivAt_D_01 (x := x) hi
  have hD0 : D (x + (0 : ℝ) • eVec i) = D x := by simp
  have hq := hD.sqrt (by rw [hD0]; exact ne_of_gt (D_pos hx))
  rw [hD0] at hq
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  refine hq.congr_deriv ?_
  change (4 * A x * x i) / (2 * q x) = 2 * A x * x i / q x
  field_simp [hqn]; ring

lemma hasDerivAt_q_2 {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    HasDerivAt (fun t : ℝ => q (x + t • eVec 2)) (2 * (A x + 2) * x 2 / q x) 0 := by
  have hD := hasDerivAt_D_2 x
  have hD0 : D (x + (0 : ℝ) • eVec 2) = D x := by simp
  have hq := hD.sqrt (by rw [hD0]; exact ne_of_gt (D_pos hx))
  rw [hD0] at hq
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  refine hq.congr_deriv ?_
  change (4 * (A x + 2) * x 2) / (2 * q x) = 2 * (A x + 2) * x 2 / q x
  field_simp [hqn]; ring

lemma hasDerivAt_W_01 {x : Fin 3 → ℝ} (hx : x ∈ U₀) {i : Fin 3} (hi : i ≠ 2) :
    HasDerivAt (fun t : ℝ => W (x + t • eVec i)) (-2 * x i * W x / q x) 0 := by
  have h := (hasDerivAt_q_01 hx hi).sub (hasDerivAt_A x i)
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  refine h.congr_deriv ?_
  unfold W; field_simp [hqn]; ring

lemma hasDerivAt_W_2 {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    HasDerivAt (fun t : ℝ => W (x + t • eVec 2)) (2 * x 2 * (2 - W x) / q x) 0 := by
  have h := (hasDerivAt_q_2 hx).sub (hasDerivAt_A x 2)
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  refine h.congr_deriv ?_
  unfold W; field_simp [hqn]; ring

lemma hasDerivAt_w_01 {x : Fin 3 → ℝ} (hx : x ∈ U₀) {i : Fin 3} (hi : i ≠ 2) :
    HasDerivAt (fun t : ℝ => w (x + t • eVec i)) (-x i * w x / q x) 0 := by
  have hW := hasDerivAt_W_01 hx hi
  have hW0 : W (x + (0 : ℝ) • eVec i) = W x := by simp
  have hw := hW.sqrt (by rw [hW0]; exact ne_of_gt (W_pos hx))
  rw [hW0] at hw
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hwn : w x ≠ 0 := ne_of_gt (w_pos hx)
  have hw2 : (w x) ^ 2 = W x := w_sq hx
  refine hw.congr_deriv ?_
  change (-2 * x i * W x / q x) / (2 * w x) = -x i * w x / q x
  rw [← hw2]; field_simp [hqn, hwn]

lemma hasDerivAt_w_2 {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    HasDerivAt (fun t : ℝ => w (x + t • eVec 2))
      (s x * (2 - W x) / (Real.sqrt 2 * q x)) 0 := by
  have hW := hasDerivAt_W_2 hx
  have hW0 : W (x + (0 : ℝ) • eVec 2) = W x := by simp
  have hw := hW.sqrt (by rw [hW0]; exact ne_of_gt (W_pos hx))
  rw [hW0] at hw
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hwn : w x ≠ 0 := ne_of_gt (w_pos hx)
  have hsq2n : Real.sqrt 2 ≠ 0 := by positivity
  have hz := z_eq hx
  refine hw.congr_deriv ?_
  change (2 * x 2 * (2 - W x) / q x) / (2 * w x) = s x * (2 - W x) / (Real.sqrt 2 * q x)
  field_simp [hqn, hwn, hsq2n]
  linear_combination (2 - W x) * hz

lemma hasDerivAt_s_01 {x : Fin 3 → ℝ} (hx : x ∈ U₀) {i : Fin 3} (hi : i ≠ 2) :
    HasDerivAt (fun t : ℝ => s (x + t • eVec i)) (x i * s x / q x) 0 := by
  have hnum := (hasDerivAt_coord x i 2).const_mul (Real.sqrt 2)
  rw [if_neg hi.symm, mul_zero] at hnum
  have hden := hasDerivAt_w_01 hx hi
  have hw0 : w (x + (0 : ℝ) • eVec i) = w x := by simp
  have hz0 : (x + (0 : ℝ) • eVec i) 2 = x 2 := by simp
  have h := hnum.div hden (by rw [hw0]; exact ne_of_gt (w_pos hx))
  rw [hw0, hz0] at h
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hwn : w x ≠ 0 := ne_of_gt (w_pos hx)
  refine h.congr_deriv ?_
  unfold s; field_simp [hqn, hwn]; ring

lemma hasDerivAt_s_2 {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    HasDerivAt (fun t : ℝ => s (x + t • eVec 2))
      (w x * (1 + (s x) ^ 2) / (Real.sqrt 2 * q x)) 0 := by
  have hnum := (hasDerivAt_coord x 2 2).const_mul (Real.sqrt 2)
  rw [if_pos rfl, mul_one] at hnum
  have hden := hasDerivAt_w_2 hx
  have hw0 : w (x + (0 : ℝ) • eVec 2) = w x := by simp
  have hz0 : (x + (0 : ℝ) • eVec 2) 2 = x 2 := by simp
  have h := hnum.div hden (by rw [hw0]; exact ne_of_gt (w_pos hx))
  rw [hw0, hz0] at h
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hwn : w x ≠ 0 := ne_of_gt (w_pos hx)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2n : Real.sqrt 2 ≠ 0 := by positivity
  have hz := z_eq hx
  have hw2 := w_sq hx
  have hWeq := W_eq hx
  refine h.congr_deriv ?_
  field_simp [hqn, hwn, hsq2n]
  have hlhs : Real.sqrt 2 * (Real.sqrt 2 * w x * q x - x 2 * s x * (2 - W x)) =
      (Real.sqrt 2) ^ 2 * w x * q x - (Real.sqrt 2 * x 2) * s x * (2 - W x) := by ring
  have hrhs : w x ^ 3 * (1 + s x ^ 2) = w x * (w x) ^ 2 * (1 + s x ^ 2) := by ring
  rw [hlhs, hrhs, hsq2, hz, hw2, hWeq]
  ring

lemma partialDeriv_φ₀_01 {x : Fin 3 → ℝ} (hx : x ∈ U₀) {i : Fin 3} (hi : i ≠ 2) :
    partialDeriv i φ₀ x = x i * s x / (q x * (1 + (s x) ^ 2)) := by
  have hdiff : DifferentiableAt ℝ φ₀ x :=
    (contDiffOn_φ₀.differentiableOn (by simp)).differentiableAt (isOpen_U₀.mem_nhds hx)
  refine partialDeriv_eq_of_hasDerivAt hdiff ?_
  have hs := hasDerivAt_s_01 hx hi
  have hs0 : s (x + (0 : ℝ) • eVec i) = s x := by simp
  have h := hs.arctan
  rw [hs0] at h
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hsn : 1 + (s x) ^ 2 ≠ 0 := by positivity
  refine h.congr_deriv ?_
  field_simp [hqn, hsn]

lemma partialDeriv_φ₀_2 {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    partialDeriv 2 φ₀ x = w x / (Real.sqrt 2 * q x) := by
  have hdiff : DifferentiableAt ℝ φ₀ x :=
    (contDiffOn_φ₀.differentiableOn (by simp)).differentiableAt (isOpen_U₀.mem_nhds hx)
  refine partialDeriv_eq_of_hasDerivAt hdiff ?_
  have hs := hasDerivAt_s_2 hx
  have hs0 : s (x + (0 : ℝ) • eVec 2) = s x := by simp
  have h := hs.arctan
  rw [hs0] at h
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hsn : 1 + (s x) ^ 2 ≠ 0 := by positivity
  have hsq2n : Real.sqrt 2 ≠ 0 := by positivity
  refine h.congr_deriv ?_
  field_simp [hqn, hsn, hsq2n]

/-! ### Second derivatives and exact harmonicity `Δφ₀ = 0` on `Ω₀` -/

lemma partialDeriv_partialDeriv_φ₀_01 {x : Fin 3 → ℝ} (hx : x ∈ U₀) {i : Fin 3} (hi : i ≠ 2) :
    partialDeriv i (partialDeriv i φ₀) x =
      s x / (q x * (1 + (s x) ^ 2)) +
      (x i) ^ 2 * (s x * (1 - (s x) ^ 2) / ((q x) ^ 2 * (1 + (s x) ^ 2) ^ 2) -
        2 * A x * s x / ((q x) ^ 3 * (1 + (s x) ^ 2))) := by
  let g : (Fin 3 → ℝ) → ℝ := fun y => y i * s y / (q y * (1 + (s y) ^ 2))
  have heq : partialDeriv i φ₀ =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_U₀.mem_nhds hx] with y hy
    exact partialDeriv_φ₀_01 hy hi
  have hcd_g : ContDiffOn ℝ ⊤ g U₀ :=
    ((contDiff_coord i).contDiffOn.mul contDiffOn_s).div
      (contDiffOn_q.mul (contDiffOn_const.add (contDiffOn_s.pow 2)))
      fun _ hy => mul_ne_zero (ne_of_gt (q_pos hy)) (by positivity)
  have hdiff_g : DifferentiableAt ℝ g x :=
    (hcd_g.differentiableOn (by simp)).differentiableAt (isOpen_U₀.mem_nhds hx)
  have hfd_eq : partialDeriv i (partialDeriv i φ₀) x = partialDeriv i g x := by
    change fderiv ℝ (partialDeriv i φ₀) x (Pi.single i 1) = fderiv ℝ g x (Pi.single i 1)
    rw [heq.fderiv_eq]
  rw [hfd_eq]
  refine partialDeriv_eq_of_hasDerivAt hdiff_g ?_
  have hxi := hasDerivAt_coord x i i
  rw [if_pos rfl] at hxi
  have hs := hasDerivAt_s_01 hx hi
  have hq := hasDerivAt_q_01 hx hi
  have hx0 : (x + (0 : ℝ) • eVec i) i = x i := by simp
  have hs0 : s (x + (0 : ℝ) • eVec i) = s x := by simp
  have hq0 : q (x + (0 : ℝ) • eVec i) = q x := by simp
  have hs2 : HasDerivAt (fun t : ℝ => (s (x + t • eVec i)) ^ 2)
      (2 * s x * (x i * s x / q x)) 0 :=
    ((hs.fun_mul hs).congr_of_eventuallyEq (Eventually.of_forall fun t => sq _)).congr_deriv
      (by rw [hs0]; ring)
  have hnum := hxi.fun_mul hs
  have hden := hq.fun_mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hs2)
  have hdiv := hnum.fun_div hden
    (by rw [hq0, hs0]; exact mul_ne_zero (ne_of_gt (q_pos hx)) (by positivity))
  rw [hx0, hs0, hq0] at hdiv
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hsn : 1 + (s x) ^ 2 ≠ 0 := by positivity
  refine hdiv.congr_deriv ?_
  field_simp [hqn, hsn]; ring

lemma partialDeriv_partialDeriv_φ₀_2 {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    partialDeriv 2 (partialDeriv 2 φ₀) x =
      s x * (2 - W x) / (2 * (q x) ^ 2) - s x * W x * (A x + 2) / (q x) ^ 3 := by
  let g : (Fin 3 → ℝ) → ℝ := fun y => w y / (Real.sqrt 2 * q y)
  have heq : partialDeriv 2 φ₀ =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_U₀.mem_nhds hx] with y hy
    exact partialDeriv_φ₀_2 hy
  have hcd_g : ContDiffOn ℝ ⊤ g U₀ :=
    contDiffOn_w.div (contDiffOn_const.mul contDiffOn_q)
      fun _ hy => mul_ne_zero (by positivity) (ne_of_gt (q_pos hy))
  have hdiff_g : DifferentiableAt ℝ g x :=
    (hcd_g.differentiableOn (by simp)).differentiableAt (isOpen_U₀.mem_nhds hx)
  have hfd_eq : partialDeriv 2 (partialDeriv 2 φ₀) x = partialDeriv 2 g x := by
    change fderiv ℝ (partialDeriv 2 φ₀) x (Pi.single 2 1) = fderiv ℝ g x (Pi.single 2 1)
    rw [heq.fderiv_eq]
  rw [hfd_eq]
  refine partialDeriv_eq_of_hasDerivAt hdiff_g ?_
  have hw := hasDerivAt_w_2 hx
  have hq := (hasDerivAt_q_2 hx).const_mul (Real.sqrt 2)
  have hw0 : w (x + (0 : ℝ) • eVec 2) = w x := by simp
  have hq0 : q (x + (0 : ℝ) • eVec 2) = q x := by simp
  have hdiv := hw.div hq (by rw [hq0]; exact mul_ne_zero (by positivity) (ne_of_gt (q_pos hx)))
  rw [hw0, hq0] at hdiv
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2n : Real.sqrt 2 ≠ 0 := by positivity
  have hz := z_eq hx
  have hw2 := w_sq hx
  refine hdiv.congr_deriv ?_
  field_simp [hqn, hsq2n]
  rw [hsq2]
  have h1 : 2 * Real.sqrt 2 * w x * (A x + 2) * x 2 = 2 * (A x + 2) * (w x * (Real.sqrt 2 * x 2)) := by ring
  have h2 : w x * (w x * s x) = (w x) ^ 2 * s x := by ring
  rw [h1, hz, h2, hw2]
  ring

lemma laplacian_φ₀ {x : Fin 3 → ℝ} (hx : x ∈ U₀) : laplacian φ₀ x = 0 := by
  rw [laplacian, Fin.sum_univ_three]
  rw [partialDeriv_partialDeriv_φ₀_01 hx (by decide : (0 : Fin 3) ≠ 2),
      partialDeriv_partialDeriv_φ₀_01 hx (by decide : (1 : Fin 3) ≠ 2),
      partialDeriv_partialDeriv_φ₀_2 hx]
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hsn : 1 + (s x) ^ 2 ≠ 0 := by positivity
  have hr2 := r_sq_eq hx
  have hA := A_eq hx
  have hW := W_eq hx
  have hcollect :
      s x / (q x * (1 + (s x) ^ 2)) +
      (x 0) ^ 2 * (s x * (1 - (s x) ^ 2) / ((q x) ^ 2 * (1 + (s x) ^ 2) ^ 2) -
        2 * A x * s x / ((q x) ^ 3 * (1 + (s x) ^ 2))) +
      (s x / (q x * (1 + (s x) ^ 2)) +
      (x 1) ^ 2 * (s x * (1 - (s x) ^ 2) / ((q x) ^ 2 * (1 + (s x) ^ 2) ^ 2) -
        2 * A x * s x / ((q x) ^ 3 * (1 + (s x) ^ 2)))) +
      (s x * (2 - W x) / (2 * (q x) ^ 2) - s x * W x * (A x + 2) / (q x) ^ 3) =
      2 * s x / (q x * (1 + (s x) ^ 2)) +
      ((x 0) ^ 2 + (x 1) ^ 2) * (s x * (1 - (s x) ^ 2) / ((q x) ^ 2 * (1 + (s x) ^ 2) ^ 2) -
        2 * A x * s x / ((q x) ^ 3 * (1 + (s x) ^ 2))) +
      s x * (2 - W x) / (2 * (q x) ^ 2) - s x * W x * (A x + 2) / (q x) ^ 3 := by ring
  rw [hcollect, hr2, hA, hW]
  field_simp [hqn, hsn]
  ring

/-! ### `∇φ₀ ∈ L²(Ω₀)` via exact identity `|∇φ₀|² = 1 / (q (1 + s²)) ≤ 6 / (1 + ‖x‖²)²` -/

lemma sqNorm_grad_φ₀ {x : Fin 3 → ℝ} (hx : x ∈ U₀) :
    sqNorm (grad φ₀ x) = 1 / (q x * (1 + (s x) ^ 2)) := by
  rw [sqNorm, Fin.sum_univ_three]
  simp only [grad]
  rw [partialDeriv_φ₀_01 hx (by decide : (0 : Fin 3) ≠ 2),
      partialDeriv_φ₀_01 hx (by decide : (1 : Fin 3) ≠ 2),
      partialDeriv_φ₀_2 hx]
  have hqn : q x ≠ 0 := ne_of_gt (q_pos hx)
  have hsn : 1 + (s x) ^ 2 ≠ 0 := by positivity
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2n : Real.sqrt 2 ≠ 0 := by positivity
  have hw2 := w_sq hx
  have hr2 := r_sq_eq hx
  have hW := W_eq hx
  field_simp [hqn, hsn, hsq2n]
  rw [hw2, hsq2]
  have hgroup : (x 0 * s x) ^ 2 * 2 + (x 1 * s x) ^ 2 * 2 =
      2 * ((x 0) ^ 2 + (x 1) ^ 2) * (s x) ^ 2 := by ring
  calc (s x ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * 2 + (1 + s x ^ 2) ^ 2 * W x)
      = 2 * ((1 + (s x) ^ 2) * (1 + (s x) ^ 2 - q x)) * (s x) ^ 2 +
        (1 + (s x) ^ 2) ^ 2 * (2 * (q x - (s x) ^ 2)) := by rw [hr2, hW]; ring
    _ = q x * (1 + (s x) ^ 2) * 2 := by ring

lemma sqNorm_grad_φ₀_le {x : Fin 3 → ℝ} (hx : x ∈ Ω₀) :
    sqNorm (grad φ₀ x) ≤ 6 * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
  have hxU : x ∈ U₀ := Ω₀_subset_U₀ hx
  rw [sqNorm_grad_φ₀ hxU]
  set t := (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
  have ht0 : 0 ≤ t := by positivity
  have hx' : (x 0) ^ 2 + (x 1) ^ 2 - (x 2) ^ 2 < 1 / 2 := by
    have : ρ₀ x < 0 := hx; unfold ρ₀ at this; linarith
  have hD_lb : (1 + t) ^ 2 ≤ 9 * D x := by
    have hD_def : D x = (t - 1) ^ 2 + 4 * (x 2) ^ 2 := by rfl
    rw [hD_def]
    by_cases hth : t ≤ 1 / 2
    · nlinarith [sq_nonneg (x 2)]
    · have h4z : 2 * t - 1 ≤ 4 * (x 2) ^ 2 := by linarith
      nlinarith
  have hq_lb : (1 + t) / 3 ≤ q x := by
    have hq2 : (q x) ^ 2 = D x := q_sq hxU
    have hq0 : 0 ≤ q x := le_of_lt (q_pos hxU)
    nlinarith
  have hs_lb : (1 + t) / 2 ≤ 1 + (s x) ^ 2 := by
    have h2s := two_mul_s_sq hxU
    have hq0 : 0 ≤ q x := le_of_lt (q_pos hxU)
    have hA : A x = t - 1 := rfl
    linarith
  have hprod : (1 + t) ^ 2 / 6 ≤ q x * (1 + (s x) ^ 2) := by
    have h1 : 0 < (1 + t) / 3 := by positivity
    have h2 : 0 < (1 + t) / 2 := by positivity
    nlinarith
  have hnorm_sq : ‖x‖ ^ 2 ≤ t := by
    have hle : ‖x‖ ≤ Real.sqrt t := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg t)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      fin_cases i <;> dsimp [t] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 := pow_le_pow_left₀ (norm_nonneg x) hle 2
    rwa [Real.sq_sqrt ht0] at h1
  have hpow : (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2) = 1 / (1 + ‖x‖ ^ 2) ^ 2 := by
    rw [show -(4 : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
      one_div, ← sq]
  rw [hpow]
  have hden1 : 0 < (1 + ‖x‖ ^ 2) ^ 2 := by positivity
  have hden2 : 0 < q x * (1 + (s x) ^ 2) := mul_pos (q_pos hxU) (by positivity)
  have hden3 : (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  rw [mul_one_div, div_le_div_iff₀ hden2 hden1]
  nlinarith

lemma integrableOn_sqNorm_grad_φ₀ :
    IntegrableOn (fun x => sqNorm (grad φ₀ x)) Ω₀ volume := by
  have hint_dom : IntegrableOn (fun x : Fin 3 → ℝ => 6 * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2))
      Ω₀ volume := by
    have hfin : (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < 4 := by
      simp; norm_num
    exact ((integrable_rpow_neg_one_add_norm_sq (E := Fin 3 → ℝ) (μ := volume) hfin).const_mul 6).integrableOn
  have hcont_on : ContinuousOn (fun x => sqNorm (grad φ₀ x)) Ω₀ := by
    have hcongr : Set.EqOn (fun x => sqNorm (grad φ₀ x))
        (fun x => 1 / (q x * (1 + (s x) ^ 2))) Ω₀ :=
      fun x hx => sqNorm_grad_φ₀ (Ω₀_subset_U₀ hx)
    refine ContinuousOn.congr ?_ hcongr
    exact continuousOn_const.div
      ((contDiffOn_q.continuousOn.mono Ω₀_subset_U₀).mul
        (continuousOn_const.add ((contDiffOn_s.continuousOn.mono Ω₀_subset_U₀).pow 2)))
      fun x hx => mul_ne_zero (ne_of_gt (q_pos (Ω₀_subset_U₀ hx))) (by positivity)
  refine hint_dom.mono' (hcont_on.aestronglyMeasurable isOpen_Ω₀.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_Ω₀.measurableSet] with x hx
  have hnn : 0 ≤ sqNorm (grad φ₀ x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  exact sqNorm_grad_φ₀_le hx

/-! ### Homogeneous Neumann boundary condition `∇φ₀ · ν₀ = 0` on `∂Ω₀` -/

lemma neumann_φ₀ {x : Fin 3 → ℝ} (hx : x ∈ frontier Ω₀) : dot (grad φ₀ x) (ν₀ x) = 0 := by
  have hxU : x ∈ U₀ := closure_Ω₀_subset_U₀ (frontier_subset_closure hx)
  rw [frontier_Ω₀] at hx
  have hx' : ρ₀ x = 0 := hx
  have hr2 : (x 0) ^ 2 + (x 1) ^ 2 = (x 2) ^ 2 + 1 / 2 := by
    unfold ρ₀ at hx'; linarith
  have hA : A x = 2 * (x 2) ^ 2 - 1 / 2 := by unfold A; linarith
  have hD : D x = (2 * (x 2) ^ 2 + 1 / 2) ^ 2 := by
    unfold D; rw [hA]; ring
  have hq : q x = 2 * (x 2) ^ 2 + 1 / 2 := by
    unfold q; rw [hD, Real.sqrt_sq (by positivity)]
  have hW : W x = 1 := by unfold W; linarith
  have hw : w x = 1 := by unfold w; rw [hW, Real.sqrt_one]
  have hdot_ρ : dot (grad φ₀ x) (grad ρ₀ x) = 0 := by
    rw [dot, Fin.sum_univ_three]
    simp only [grad]
    rw [partialDeriv_φ₀_01 hxU (by decide : (0 : Fin 3) ≠ 2),
        partialDeriv_φ₀_01 hxU (by decide : (1 : Fin 3) ≠ 2),
        partialDeriv_φ₀_2 hxU,
        partialDeriv_ρ₀_0, partialDeriv_ρ₀_1, partialDeriv_ρ₀_2]
    have hqn : q x ≠ 0 := ne_of_gt (q_pos hxU)
    have hsn : 1 + (s x) ^ 2 ≠ 0 := by positivity
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2n : Real.sqrt 2 ≠ 0 := by positivity
    have hz : s x = Real.sqrt 2 * x 2 := by
      have h := z_eq hxU; rw [hw, one_mul] at h; exact h.symm
    rw [hw]
    field_simp [hqn, hsn, hsq2n]
    rw [hr2, hz]
    ring_nf
    rw [hsq2]
    ring
  show dot (grad φ₀ x) ((Real.sqrt (sqNorm (grad ρ₀ x)))⁻¹ • grad ρ₀ x) = 0
  have hscale : dot (grad φ₀ x) ((Real.sqrt (sqNorm (grad ρ₀ x)))⁻¹ • grad ρ₀ x) =
      (Real.sqrt (sqNorm (grad ρ₀ x)))⁻¹ * dot (grad φ₀ x) (grad ρ₀ x) := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hscale, hdot_ρ, mul_zero]

lemma isNeumannSolution_φ₀ : IsNeumannSolution Ω₀ ν₀ 0 φ₀ := by
  refine ⟨contDiffOn_φ₀.mono Ω₀_subset_U₀,
    ⟨U₀, isOpen_U₀, closure_Ω₀_subset_U₀, contDiffOn_φ₀.of_le (by simp)⟩,
    integrableOn_sqNorm_grad_φ₀,
    fun x hx => laplacian_φ₀ (Ω₀_subset_U₀ hx),
    fun x hx => neumann_φ₀ hx⟩

lemma partialDeriv_zero (i : Fin 3) (x : Fin 3 → ℝ) : partialDeriv i (0 : (Fin 3 → ℝ) → ℝ) x = 0 := by
  unfold partialDeriv
  change fderiv ℝ (fun _ : Fin 3 → ℝ => (0 : ℝ)) x (Pi.single i 1) = 0
  simp

lemma isNeumannSolution_zero : IsNeumannSolution Ω₀ ν₀ 0 0 := by
  refine ⟨contDiffOn_const,
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩, ?_, ?_, ?_⟩
  · have h0 : (fun x => sqNorm (grad (0 : (Fin 3 → ℝ) → ℝ) x)) = fun _ => 0 := by
      ext x; simp [sqNorm, grad, partialDeriv_zero]
    rw [h0]
    exact integrableOn_zero
  · intro x _
    simp only [laplacian]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (partialDeriv i (0 : (Fin 3 → ℝ) → ℝ)) = 0 := by ext y; exact partialDeriv_zero i y
    rw [this]; exact partialDeriv_zero i x
  · intro x _
    simp [dot, grad, partialDeriv_zero]

lemma partialDeriv_φ₀_2_at_zero : partialDeriv 2 φ₀ 0 = 1 := by
  have h0U : (0 : Fin 3 → ℝ) ∈ U₀ := Ω₀_subset_U₀ zero_mem_Ω₀
  rw [partialDeriv_φ₀_2 h0U]
  have hA : A 0 = -1 := by simp [A]
  have hD : D 0 = 1 := by simp [D, hA]
  have hq : q 0 = 1 := by simp [q, hD]
  have hW : W 0 = 2 := by unfold W; rw [hq, hA]; norm_num
  have hw : w 0 = Real.sqrt 2 := by unfold w; rw [hW]
  rw [hw, hq, mul_one, div_self (by positivity)]

end MO427938Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427938.main) := by
  intro hmain
  have heq := hmain
    MO427938Disproof.Ω₀ MO427938Disproof.ν₀ 0 MO427938Disproof.φ₀ 0
    MO427938Disproof.isC1Domain_Ω₀
    MO427938Disproof.isNeumannSolution_φ₀
    MO427938Disproof.isNeumannSolution_zero
    0 MO427938Disproof.zero_mem_Ω₀
  have h2 : partialDeriv 2 MO427938Disproof.φ₀ 0 = partialDeriv 2 (0 : (Fin 3 → ℝ) → ℝ) 0 :=
    congrFun heq 2
  rw [MO427938Disproof.partialDeriv_φ₀_2_at_zero, MO427938Disproof.partialDeriv_zero] at h2
  norm_num at h2
