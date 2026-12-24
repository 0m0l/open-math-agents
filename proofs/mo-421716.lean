import OMAStatements.S_mo_421716
import Mathlib

open Filter Topology
namespace Riccati

set_option maxHeartbeats 1000000 in
lemma expansion (f g : ℝ → ℝ) (a : ℝ) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (a * f x) x) (h0 : f 0 = 0) (hb : g 0 ≠ 0) :
    Tendsto (fun x => (g x / f x - (x⁻¹ + a / 3 * x)) / x ^ 3)
      (𝓝[≠] 0) (𝓝 (-(a ^ 2 / 45))) := by
  have H : Tendsto (fun x => f x / x) (𝓝[≠] 0) (𝓝 (g 0)) := by
    simpa [h0, smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hf 0))
  have D (x : ℝ) : HasDerivAt (fun t => f t - t * g t) (-a * x * f x) x := by
    convert (hf x).sub ((hasDerivAt_id' x).mul (hg x)) using 1 <;> first | rfl | ring
  have L : Tendsto (fun x => (f x - x * g x) / x ^ 3) (𝓝[≠] 0)
      (𝓝 (-a / 3 * g 0)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => -a * x * f x)
      (g' := fun x => 3 * x ^ 2) (Eventually.of_forall D) ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => by simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 3
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      positivity
    · simpa [h0] using (D 0).continuousAt.continuousWithinAt (s := {(0 : ℝ)}ᶜ) |>.tendsto
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := {(0 : ℝ)}ᶜ) (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 3
    · apply (H.const_mul (-a / 3)).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      field_simp
  let p := fun x => x * g x - f x - a / 3 * x ^ 2 * f x
  have E (x : ℝ) : HasDerivAt p (a / 3 * x * (f x - x * g x)) x := by
    convert (((hasDerivAt_id' x).mul (hg x)).sub (hf x)).sub
      ((((hasDerivAt_id' x).pow 2).const_mul (a / 3)).mul (hf x)) using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)
  have T : Tendsto (fun x => p x / x ^ 5) (𝓝[≠] 0)
      (𝓝 (a / 15 * (-a / 3 * g 0))) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => a / 3 * x * (f x - x * g x))
      (g' := fun x => 5 * x ^ 4) (Eventually.of_forall E) ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => by simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 5
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      positivity
    · simpa [p, h0] using (E 0).continuousAt.continuousWithinAt (s := {(0 : ℝ)}ᶜ) |>.tendsto
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := {(0 : ℝ)}ᶜ) (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 5
    · apply (L.const_mul (a / 15)).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x ≠ 0 at hx
      field_simp
      ring
  convert (T.div H hb).congr' ?_ using 2
  · field_simp
    ring
  filter_upwards [self_mem_nhdsWithin, H.eventually_ne hb] with x hx hn
  change x ≠ 0 at hx
  have hn' : f x ≠ 0 := left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hn : f x * x⁻¹ ≠ 0)
  dsimp [p]
  field_simp
  ring

noncomputable def coeffSeq {m : ℕ} (c : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 0
  | k + 1 => -(((k + 3 : ℕ) : ℝ)⁻¹) •
      ((∑ j ∈ Finset.range (k + 1), if _h : j < k + 1 then
        coeffSeq c j * coeffSeq c (k - j) else 0) + c k)
termination_by n => n
decreasing_by all_goals omega

lemma ode {f g : ℝ → ℝ} {a x : ℝ} (hf : HasDerivAt f (g x) x)
    (hg : HasDerivAt g (a * f x) x) (h : f x ≠ 0) :
    HasDerivAt (fun t => g t / f t) (-((g x / f x) ^ 2) + a) x := by
  convert hg.div hf h using 1 <;> first | rfl | (field_simp; ring)

end Riccati
open Riccati

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_421716.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m R S T U A B C D E
    constructor
    · rintro ⟨a,b,c,d,e⟩
      have ha : A = 0 := (smul_eq_zero.mp a).resolve_left (by norm_num)
      subst A
      simp only [zero_mul, mul_zero, zero_add, add_zero] at *
      have hb : B = -(1/3 : ℝ) • R := by
        linear_combination (norm := module) (1/3 : ℝ) • b
      subst B
      have hc : C = -(1/4 : ℝ) • S := by
        linear_combination (norm := module) (1/4 : ℝ) • c
      subst C
      simp only [smul_mul_assoc, mul_smul_comm] at d e
      refine ⟨trivial, rfl, rfl, ?_, ?_⟩
      · linear_combination (norm := module) (1/5 : ℝ) • d
      · linear_combination (norm := module) (1/6 : ℝ) • e
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
      simp only [zero_mul, mul_zero, smul_zero, zero_add, add_zero, smul_mul_assoc,
        mul_smul_comm, true_and]
      repeat' constructor
      all_goals module
  · intro m R S T f g u r hr
    constructor
    · intro i j
      dsimp only [f,g, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      convert (((((hasDerivAt_id' r).inv hr).mul_const ((1 : Matrix (Fin m) (Fin m) ℝ) i j)).sub
        (((hasDerivAt_id' r).mul_const (R i j)).const_mul (1/3))).sub
        ((((hasDerivAt_id' r).pow 2).mul_const (S i j)).const_mul (1/4))).sub
        (((hasDerivAt_id' r).pow 3).mul_const
          (((1/10 : ℝ) • T + (1/45 : ℝ) • (R * R)) i j)) using 1 <;> first | rfl | ring
    · dsimp only [f,g,u]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        mul_add, add_mul]
      match_scalars <;> field_simp <;> ring
  · intro m c
    have H (k : ℕ) : ((k + 3 : ℕ) : ℝ) • coeffSeq c (k + 1) +
        (∑ j ∈ Finset.range (k + 1), coeffSeq c j * coeffSeq c (k - j)) + c k = 0 := by
      rw [coeffSeq]
      have he : (∑ j ∈ Finset.range (k + 1), if _ : j < k + 1 then
          coeffSeq c j * coeffSeq c (k - j) else 0) =
          ∑ j ∈ Finset.range (k + 1), coeffSeq c j * coeffSeq c (k - j) :=
        Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
      rw [he, smul_smul, mul_neg, mul_inv_cancel₀ (by positivity), neg_smul, one_smul]
      abel
    refine ⟨coeffSeq c, ⟨by rw [coeffSeq], H⟩, ?_⟩
    rintro B ⟨b,h⟩
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [b, coeffSeq]
      | succ k =>
        have e := h k
        have eq : (∑ j ∈ Finset.range (k + 1), B j * B (k - j)) =
            ∑ j ∈ Finset.range (k + 1), coeffSeq c j * coeffSeq c (k - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [ih j (Finset.mem_range.mp hj), ih (k-j) (by omega)]
        rw [eq] at e
        exact smul_right_injective _ (by positivity : ((k + 3 : ℕ) : ℝ) ≠ 0)
          (add_right_cancel (add_right_cancel (e.trans (H k).symm)))
  · intro l hl P N
    let f := fun x : ℝ => Real.sin (l*x)
    let g := fun x : ℝ => l * Real.cos (l*x)
    let u := fun x : ℝ => Real.exp (l*x) - Real.exp (-(l*x))
    let v := fun x : ℝ => l * (Real.exp (l*x) + Real.exp (-(l*x)))
    have d (x : ℝ) : HasDerivAt (fun t => l*t) l x := by
      simpa using (hasDerivAt_id' x).const_mul l
    have F (x) : HasDerivAt f (g x) x := by
      convert (d x).sin using 1 <;> first | rfl | (dsimp [g]; ring)
    have G (x) : HasDerivAt g (-l^2 * f x) x := by
      convert (d x).cos.const_mul l using 1 <;> first | rfl | (dsimp [f]; ring)
    have U (x) : HasDerivAt u (v x) x := by
      convert (d x).exp.sub (d x).neg.exp using 1 <;> first | rfl | (dsimp [v]; ring)
    have V (x) : HasDerivAt v (l^2 * u x) x := by
      convert ((d x).exp.add (d x).neg.exp).const_mul l using 1 <;> first | rfl | (dsimp [u]; ring)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [sub_eq_add_neg]
      exact ode (F x) (G x) hx
    · simpa only [neg_div, neg_mul, ← sub_eq_add_neg, neg_sq, ← pow_mul, P, f, g] using
        expansion f g (-l^2) F G (by simp [f]) (by simp [g, hl.ne'])
    · intro x hx
      apply ode (U x) (V x)
      dsimp [u]
      rw [sub_eq_zero, Real.exp_injective.eq_iff]
      intro he
      exact mul_ne_zero hl.ne' hx (by linarith)
    · simpa only [← pow_mul, N, u, v] using
        expansion u v (l^2) U V (by simp [u]) (by simp [v, hl.ne'] <;> positivity)
