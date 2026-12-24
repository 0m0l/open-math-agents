import Mathlib

/-!
# Hochschild and cyclic homology of trace-class operators

Source: https://mathoverflow.net/questions/490841

Let `H` be a separable infinite-dimensional complex Hilbert space (witnessed by a
countable orthonormal Hilbert basis `HilbertBasis ℕ ℂ H`), and let `TraceClass H`
be the complex non-unital associative algebra of trace-class operators on `H`,
characterized by their nuclear series representation
`T x = ∑' n, (a n * ⟨u n, x⟩) • v n` with `∑' n, ‖a n‖ < ∞` and `‖u n‖, ‖v n‖ ≤ 1`.

For any non-unital complex algebra `A`, both the naive degree-0 algebraic Hochschild
homology `A ⧸ [A, A]` and the unitized algebraic Hochschild homology
`ker (HH₀(A₊) → HH₀(ℂ))` coincide canonically with `A ⧸ [A, A]`, where
`[A, A] = span_ℂ { A * B - B * A | A, B ∈ TraceClass H }`.

The source asks about the algebraic Hochschild and cyclic homology of `TraceClass H`,
guessing in particular that `HH₀(TraceClass H) ≅ ℂ` (and `HH_n(TraceClass H) = 0`
for `n ≥ 1`). Here we state the single degree-0 claim `HH₀(TraceClass H) ≅ ℂ`.
-/

namespace OMA.S_mo_490841

/-- A bounded linear operator `T` on a complex Hilbert space `H` is trace-class
(nuclear) if it has a series representation
`T x = ∑' n, (a n * ⟨u n, x⟩) • v n` with `∑' n, ‖a n‖ < ∞` and `‖u n‖, ‖v n‖ ≤ 1`. -/
def IsTraceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ (a : ℕ → ℂ) (u v : ℕ → H),
    Summable (fun n => ‖a n‖) ∧
    (∀ n, ‖u n‖ ≤ 1) ∧
    (∀ n, ‖v n‖ ≤ 1) ∧
    ∀ x : H, T x = ∑' n, (a n * @inner ℂ H _ (u n) x) • v n

/-- The complex non-unital subalgebra of trace-class operators on `H`. -/
def traceClassSubalgebra (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : NonUnitalSubalgebra ℂ (H →L[ℂ] H) :=
  let hterm : ∀ {a : ℕ → ℂ} {u v : ℕ → H},
      Summable (fun n => ‖a n‖) → (∀ n, ‖u n‖ ≤ 1) → (∀ n, ‖v n‖ ≤ 1) → ∀ x : H,
      Summable (fun n => (a n * @inner ℂ H _ (u n) x) • v n) := fun {a u v} ha hu hv x => by
    refine Summable.of_norm ((ha.mul_right ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    have h1 : ‖@inner ℂ H _ (u n) x‖ ≤ ‖u n‖ * ‖x‖ := norm_inner_le_norm (u n) x
    have h2 : ‖u n‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hu n) (norm_nonneg x)
    have h3 : ‖@inner ℂ H _ (u n) x‖ ≤ ‖x‖ := h1.trans (by simpa only [one_mul] using h2)
    have h4 : ‖a n * @inner ℂ H _ (u n) x‖ ≤ ‖a n‖ * ‖x‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    calc ‖(a n * @inner ℂ H _ (u n) x) • v n‖
        = ‖a n * @inner ℂ H _ (u n) x‖ * ‖v n‖ := norm_smul _ _
      _ ≤ ‖a n * @inner ℂ H _ (u n) x‖ * 1 := mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _)
      _ = ‖a n * @inner ℂ H _ (u n) x‖ := mul_one _
      _ ≤ ‖a n‖ * ‖x‖ := h4
  { carrier := { T : H →L[ℂ] H | IsTraceClass T }
    zero_mem' :=
      ⟨fun _ => 0, fun _ => 0, fun _ => 0,
        by simp only [norm_zero, summable_zero],
        fun _ => by simp only [norm_zero, zero_le_one],
        fun _ => by simp only [norm_zero, zero_le_one],
        fun _ => by change (0 : H) = _; simp only [zero_mul, zero_smul, tsum_zero]⟩
    add_mem' := by
      rintro T₁ T₂ ⟨a₁, u₁, v₁, ha₁, hu₁, hv₁, hrep₁⟩ ⟨a₂, u₂, v₂, ha₂, hu₂, hv₂, hrep₂⟩
      let a : ℕ → ℂ := fun n => if n % 2 = 0 then a₁ (n / 2) else a₂ (n / 2)
      let u : ℕ → H := fun n => if n % 2 = 0 then u₁ (n / 2) else u₂ (n / 2)
      let v : ℕ → H := fun n => if n % 2 = 0 then v₁ (n / 2) else v₂ (n / 2)
      have hev : ∀ k : ℕ, a (2 * k) = a₁ k ∧ u (2 * k) = u₁ k ∧ v (2 * k) = v₁ k := fun k => by
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : (2 * k) / 2 = k := by omega
        exact ⟨by simp only [a, h1, h2, ↓reduceIte], by simp only [u, h1, h2, ↓reduceIte],
          by simp only [v, h1, h2, ↓reduceIte]⟩
      have hodd : ∀ k : ℕ, a (2 * k + 1) = a₂ k ∧ u (2 * k + 1) = u₂ k ∧ v (2 * k + 1) = v₂ k :=
        fun k => by
          have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          exact ⟨by simp only [a, h1, h2, ↓reduceIte], by simp only [u, h1, h2, ↓reduceIte],
            by simp only [v, h1, h2, ↓reduceIte]⟩
      have ha : Summable (fun n => ‖a n‖) := by
        refine Summable.even_add_odd (f := fun n => ‖a n‖) ?_ ?_
        · have : (fun k => ‖a (2 * k)‖) = fun k => ‖a₁ k‖ := funext fun k => by rw [(hev k).1]
          rw [this]; exact ha₁
        · have : (fun k => ‖a (2 * k + 1)‖) = fun k => ‖a₂ k‖ := funext fun k => by rw [(hodd k).1]
          rw [this]; exact ha₂
      have hu : ∀ n, ‖u n‖ ≤ 1 := fun n => by
        dsimp only [u]; split_ifs
        · exact hu₁ _
        · exact hu₂ _
      have hv : ∀ n, ‖v n‖ ≤ 1 := fun n => by
        dsimp only [v]; split_ifs
        · exact hv₁ _
        · exact hv₂ _
      refine ⟨a, u, v, ha, hu, hv, fun x => ?_⟩
      let f : ℕ → H := fun n => (a n * @inner ℂ H _ (u n) x) • v n
      have hfe : (fun k => f (2 * k)) = fun k => (a₁ k * @inner ℂ H _ (u₁ k) x) • v₁ k :=
        funext fun k => by dsimp only [f]; rw [(hev k).1, (hev k).2.1, (hev k).2.2]
      have hfo : (fun k => f (2 * k + 1)) = fun k => (a₂ k * @inner ℂ H _ (u₂ k) x) • v₂ k :=
        funext fun k => by dsimp only [f]; rw [(hodd k).1, (hodd k).2.1, (hodd k).2.2]
      have hs₁ : Summable (fun k => f (2 * k)) := by rw [hfe]; exact hterm ha₁ hu₁ hv₁ x
      have hs₂ : Summable (fun k => f (2 * k + 1)) := by rw [hfo]; exact hterm ha₂ hu₂ hv₂ x
      change T₁ x + T₂ x = ∑' n, f n
      rw [hrep₁ x, hrep₂ x, ← hfe, ← hfo, tsum_even_add_odd hs₁ hs₂]
    smul_mem' := by
      rintro c T ⟨a, u, v, ha, hu, hv, hrep⟩
      have ha' : Summable (fun n => ‖c * a n‖) := by
        have : (fun n => ‖c * a n‖) = fun n => ‖c‖ * ‖a n‖ := funext fun n => norm_mul c (a n)
        rw [this]; exact ha.mul_left ‖c‖
      refine ⟨fun n => c * a n, u, v, ha', hu, hv, fun x => ?_⟩
      change c • T x = _
      rw [hrep x]
      have hs := hterm ha hu hv x
      have hmap := (c • ContinuousLinearMap.id ℂ H).map_tsum hs
      change (c • ContinuousLinearMap.id ℂ H) (∑' n, (a n * @inner ℂ H _ (u n) x) • v n) = _
      rw [hmap]
      congr 1; ext n
      change c • ((a n * @inner ℂ H _ (u n) x) • v n) = (c * a n * @inner ℂ H _ (u n) x) • v n
      rw [smul_smul, mul_assoc]
    mul_mem' := by
      rintro S T _ ⟨a, u, v, ha, hu, hv, hrep⟩
      let c : ℝ := ‖S‖ + 1
      have hc : 0 < c := by positivity
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      let a' : ℕ → ℂ := fun n => (c : ℂ) * a n
      let v' : ℕ → H := fun n => ((c : ℂ)⁻¹) • S (v n)
      have ha' : Summable (fun n => ‖a' n‖) := by
        have : (fun n => ‖a' n‖) = fun n => c * ‖a n‖ := funext fun n => by
          simp only [a', norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        rw [this]; exact ha.mul_left c
      have hv' : ∀ n, ‖v' n‖ ≤ 1 := fun n => by
        have hSv : ‖S (v n)‖ ≤ c := by
          calc ‖S (v n)‖ ≤ ‖S‖ * ‖v n‖ := S.le_opNorm (v n)
            _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left (hv n) (norm_nonneg S)
            _ = ‖S‖ := mul_one _
            _ ≤ c := by dsimp only [c]; linarith
        calc ‖v' n‖ = ‖(c : ℂ)⁻¹‖ * ‖S (v n)‖ := norm_smul _ _
          _ = c⁻¹ * ‖S (v n)‖ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
          _ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hSv (inv_nonneg.mpr hc.le)
          _ = 1 := inv_mul_cancel₀ hc.ne'
      refine ⟨a', u, v', ha', hu, hv', fun x => ?_⟩
      change S (T x) = _
      rw [hrep x, S.map_tsum (hterm ha hu hv x)]
      congr 1; ext n
      simp only [map_smul, a', v', smul_smul]
      congr 1
      calc a n * @inner ℂ H _ (u n) x
          = a n * @inner ℂ H _ (u n) x * ((c : ℂ) * (c : ℂ)⁻¹) := by
            rw [mul_inv_cancel₀ hcC, mul_one]
        _ = (c : ℂ) * a n * @inner ℂ H _ (u n) x * (c : ℂ)⁻¹ := by ring }

/-- The complex non-unital algebra `L₁(H)` of trace-class operators on `H`. -/
abbrev TraceClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _ :=
  traceClassSubalgebra H

/-- The algebraic commutator subspace `[L₁(H), L₁(H)]` spanned over `ℂ` by
all commutators `A * B - B * A` of trace-class operators. -/
def commSubspace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℂ (TraceClass H) :=
  Submodule.span ℂ { C : TraceClass H | ∃ A B : TraceClass H, C = A * B - B * A }

/-- Degree-0 algebraic Hochschild homology `HH₀(L₁(H)) = L₁(H) / [L₁(H), L₁(H)]`. -/
abbrev HH0 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _ :=
  TraceClass H ⧸ commSubspace H

/-- The conjectured degree-0 algebraic Hochschild homology `HH₀(L₁(H)) ≅ ℂ`
for the algebra of trace-class operators on a separable infinite-dimensional
complex Hilbert space `H`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (_ : HilbertBasis ℕ ℂ H),
      Nonempty (HH0 H ≃ₗ[ℂ] ℂ) := by
  sorry

end OMA.S_mo_490841
