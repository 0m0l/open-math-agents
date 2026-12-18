import OMAStatements.S_mo_322183
import Mathlib
open OMA.S_mo_322183
private lemma scale (k : ℤ) (x : ℝ) : Real.sqrt (4 ^ k * x) = 2 ^ k * Real.sqrt x := by
  rw [Real.sqrt_mul (by positivity)]
  congr 1
  have e : (4 : ℝ)^k = ((2:ℝ)^k)^2 := by rw [pow_two, ← mul_zpow]; norm_num
  rw [e, Real.sqrt_sq (by positivity)]
private def point (i : Fin 2) : Fin 1 →o Fin 2 := ⟨fun _ => i, fun _ _ _ => le_rfl⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322183.main) := by
  intro h
  let F : Family := fun _ p => (p.1,Real.sqrt p.2)
  have hs : Simplicial F := by intro m n u p; exact Prod.ext rfl (scale _ _)
  have hr : Regular F Continuous := fun _ _ => ⟨fun _ => rfl, Real.continuous_sqrt⟩
  obtain ⟨G,hG,hR,he,hx⟩ := h F hs hr (1/4) (by norm_num)
  let g := fun x : ℝ => (G 0 (base,x)).2
  have labels (x : ℝ) : (G 1 (edge,x)).1 = edge := (hR 1 edge).1 x |>.trans he
  have vertex (a : Label 0) : a = base := by apply Subtype.ext; funext i; fin_cases i; exact a.property
  have face (i : Fin 2) (x : ℝ) : g (4 ^ (edge.val i) * x) = 2 ^ (edge.val i) * (G 1 (edge,x)).2 := by
    have H := congrArg Prod.snd (hG (point i) (edge,x))
    change (G 0 (_,4 ^ (edge.val i) * x)).2 = 2 ^ ((G 1 (edge,x)).1.val i) * _ at H
    simp only [vertex, labels] at H
    exact H
  have eqn (x : ℝ) : g (4*x) = 2*g x := by
    have A := face 0 x
    have B := face 1 x
    norm_num [edge] at A B
    linarith
  have z : g 0 = 0 := by have := eqn 0; simp at this; linarith
  have d : DifferentiableAt ℝ g 0 := (hR 0 base).2.differentiable (by decide) 0
  have t : Filter.Tendsto (fun n : ℕ => (1/4:ℝ)^n) Filter.atTop (nhdsWithin 0 {0}ᶜ) := tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), Filter.Eventually.of_forall (fun n => by change (1/4:ℝ)^n ≠ 0; positivity)⟩
  have v := d.hasDerivAt.tendsto_slope_zero.comp t
  have w := v.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1))
  have recu (n : ℕ) : g ((1/4)^n) = (1/2)^n * g 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have H := eqn ((1/4)^(n+1))
      rw [pow_succ] at H ⊢
      ring_nf at H ⊢
      linarith
  have W : Filter.Tendsto (fun _ : ℕ => g 1) Filter.atTop (nhds 0) := by
    convert w using 1
    · funext n
      simp only [Function.comp_apply, zero_add, z, sub_zero, smul_eq_mul, recu]
      field_simp
      ring_nf
      rw [Nat.mul_comm n 2, pow_mul]
      norm_num
    · simp
  have E := tendsto_nhds_unique W (tendsto_const_nhds (x := g 1))
  have H := hx 1 (by simp)
  change |g 1 - Real.sqrt 1| < 1/4 at H
  rw [← E] at H
  norm_num at H
