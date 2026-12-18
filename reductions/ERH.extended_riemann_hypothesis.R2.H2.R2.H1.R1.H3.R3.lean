import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1
import Mathlib

/-!
# A collision estimate with a variable lower modulus

Group the linearly smoothed Möbius sums by reduced residue class. Compare
the sum of squares to the correlation obtained by translating the classes
by units congruent to one modulo a proper divisor. Only an upper bound on
the aggregate difference is needed. The divisor can change at every scale.

Each summand in the aggregate is half a squared translation difference.
Primitivity supplies a translation that acts nontrivially on the character,
even for the divisor selected at that scale. A finite sum of inverse gaps
gives uniform control without fixing this translation. The resulting bound
continues a Mellin identity from absolute convergence.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3

open DirichletCharacter Finset Filter Asymptotics MeasureTheory Topology
open scoped Classical

/-- Same-class correlation minus the correlation at a coarser modulus,
with the first term repeated once for each element of the kernel. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    let M := fun (x : ℝ) (a : (ZMod q)ˣ) =>
      ∑ n ∈ Icc 1 ⌊x⌋₊, if (n : ZMod q) = a.val then
        (ArithmeticFunction.moebius n : ℝ) * max 0 (x - n) else 0
    ∀ b : ℝ, 1/2 < b → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ∃ (d : ℕ) (hd : d ∣ q), d < q ∧
        (∑ u ∈ univ.filter (fun u => ZMod.unitsMap hd u = 1),
          ((∑ a, M x a ^ 2) - ∑ a, M x a * M x (u * a))) ≤ C * (x ^ (b+1)) ^ 2

/-- Mellin evaluation restricted to absolute convergence. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    let M := fun (x : ℝ) (a : (ZMod q)ˣ) =>
      ∑ n ∈ Icc 1 ⌊x⌋₊, if (n : ZMod q) = a.val then
        (ArithmeticFunction.moebius n : ℝ) * max 0 (x - n) else 0
    let B := fun x => ∑ a : (ZMod q)ˣ, χ a.val * (M x a : ℂ)
    ∀ s : ℂ, 1 < s.re → χ.LFunction s * (s * (s+1) * mellin B (-s-1)) = 1

variable {q : ℕ} [NeZero q]

lemma detect (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {d : ℕ} (hd : d ∣ q) (hlt : d < q) :
    ∃ u : (ZMod q)ˣ, ZMod.unitsMap hd u = 1 ∧ χ u.val ≠ 1 := by
  by_contra! h
  have hf : χ.FactorsThrough d := by
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact h u (MonoidHom.mem_ker.mp hu)
  have hle : χ.conductor ≤ d := Nat.sInf_le (s := χ.conductorSet) hf
  rw [isPrimitive_def] at hχ
  rw [hχ] at hle
  exact hlt.not_ge hle

lemma distance_eq (f : (ZMod q)ˣ → ℝ) (u : (ZMod q)ˣ) :
    ∑ a, (f (u * a) - f a)^2 =
      2 * ((∑ a, f a ^ 2) - ∑ a, f a * f (u * a)) := by
  have h : ∑ a, f (u * a)^2 = ∑ a, f a^2 :=
    Equiv.sum_comp (Equiv.mulLeft u) (fun a => f a ^ 2)
  calc
    _ = ∑ a, (f (u*a)^2 + f a^2 - 2 * (f a * f (u*a))) := by
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, h, ← mul_sum]; ring

lemma translate_bound (χ : DirichletCharacter ℂ q)
    (f : (ZMod q)ˣ → ℝ) (u : (ZMod q)ˣ) (R : ℝ) (hr : 0 ≤ R)
    (h : ∑ a, (f (u * a) - f a)^2 ≤ R^2) :
    ‖(1 - χ u.val) * (∑ a : (ZMod q)ˣ, χ a.val * (f a : ℂ))‖ ≤
      Fintype.card (ZMod q)ˣ * R := by
  have he : ∑ a : (ZMod q)ˣ, χ (u * a).val * (f (u * a) : ℂ) =
      ∑ a : (ZMod q)ˣ, χ a.val * (f a : ℂ) :=
    Equiv.sum_comp (Equiv.mulLeft u) (fun a => χ a.val * (f a : ℂ))
  rw [sub_mul, one_mul]
  have he' : (∑ a : (ZMod q)ˣ, χ a.val * (f a : ℂ)) -
      χ u.val * (∑ a : (ZMod q)ˣ, χ a.val * (f a : ℂ)) =
      ∑ a : (ZMod q)ˣ, χ (u * a).val * ((f (u * a) - f a : ℝ) : ℂ) := by
    rw [mul_sum]
    conv_lhs => lhs; rw [← he]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [Units.val_mul, map_mul, Complex.ofReal_sub]
    ring
  rw [he']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : (ZMod q)ˣ, R := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul, unit_norm_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
      apply le_of_sq_le_sq _ hr
      rw [sq_abs]
      exact (single_le_sum (f := fun a => (f (u * a) - f a)^2)
        (fun _ _ => sq_nonneg _) ha).trans h
    _ = _ := by simp

lemma growth (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (M : ℝ → (ZMod q)ˣ → ℝ) (b C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x : ℝ, 1 ≤ x → ∃ (d : ℕ) (hd : d ∣ q), d < q ∧
      (∑ u ∈ univ.filter (fun u => ZMod.unitsMap hd u = 1),
        ((∑ a, M x a ^ 2) - ∑ a, M x a * M x (u * a))) ≤ C * (x ^ (b+1)) ^ 2) :
    (fun x => ∑ a : (ZMod q)ˣ, χ a.val * (M x a : ℂ)) =O[atTop]
      fun x : ℝ => x ^ (b+1) := by
  let D := ∑ u : (ZMod q)ˣ, ‖1 - χ u.val‖⁻¹
  refine IsBigO.of_bound (D * (Fintype.card (ZMod q)ˣ * Real.sqrt (2*C))) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  obtain ⟨d, hd, hlt, h⟩ := hb x hx
  obtain ⟨u, hu, hne⟩ := detect χ hχ hd hlt
  have hpos : 0 < ‖1 - χ u.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let E := fun v : (ZMod q)ˣ => (∑ a, M x a ^ 2) - ∑ a, M x a * M x (v * a)
  have hE (v) : 0 ≤ E v := by
    have hn : 0 ≤ ∑ a, (M x (v * a) - M x a)^2 := by positivity
    rw [distance_eq] at hn
    exact nonneg_of_mul_nonneg_right hn (by norm_num : (0 : ℝ) < 2)
  have heu : E u ≤ C * (x ^ (b+1)) ^ 2 :=
    (single_le_sum (f := E) (fun v _ => hE v)
      (mem_filter.mpr ⟨mem_univ u, hu⟩)).trans h
  have hsq : ∑ a, (M x (u * a) - M x a)^2 ≤ (Real.sqrt (2*C) * x ^ (b+1))^2 := by
    rw [distance_eq, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left heu (by norm_num)
  have htr := translate_bound χ (M x) u _ (by positivity) hsq
  rw [norm_mul] at htr
  have hinv : ‖1 - χ u.val‖⁻¹ ≤ D :=
    single_le_sum (f := fun v : (ZMod q)ˣ => ‖1 - χ v.val‖⁻¹)
      (fun _ _ => by positivity) (mem_univ u)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ x ^ (b+1))]
  calc
    _ ≤ ‖1 - χ u.val‖⁻¹ * (Fintype.card (ZMod q)ˣ * (Real.sqrt (2*C) * x ^ (b+1))) :=
      (le_inv_mul_iff₀ hpos).mpr htr
    _ ≤ D * (Fintype.card (ZMod q)ˣ * (Real.sqrt (2*C) * x ^ (b+1))) :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = _ := by ring

lemma smooth_continuous (w : ℕ → ℝ) :
    Continuous (fun x : ℝ => ∑ n ∈ Icc 1 ⌊x⌋₊, w n * max 0 (x - n)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous (fun y : ℝ => ∑ n ∈ Icc 1 ⌊x+1⌋₊, w n * max 0 (y - n)) := by
    fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show x < x+1 by linarith)] with y hy
  apply sum_subset (Icc_subset_Icc le_rfl (Nat.floor_mono hy.le))
  intro n hn hne
  have hn' : ⌊y⌋₊ < n := lt_of_not_ge (fun h => hne (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, h⟩))
  have hy' : y ≤ (n : ℝ) := (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hn')
  simp [max_eq_left (sub_nonpos.mpr hy')]

lemma transform_diff (B : ℝ → ℂ) (hc : Continuous B)
    (hz : ∀ x : ℝ, 0 < x → x < 1 → B x = 0)
    (hg : ∀ b : ℝ, 1/2 < b → B =O[atTop] fun x : ℝ => x ^ (b+1))
    (s : ℂ) (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin B (-z-1)) s := by
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  have ht : B =O[atTop] (fun x : ℝ => x ^ (- (-(b+1)))) := by
    simpa only [neg_neg] using hg b hb
  have h0 : B =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-s.re-2))) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [hz x hx.1 hx.2]
  have hm : DifferentiableAt ℂ (mellin B) (-s-1) :=
    mellin_differentiableAt_of_isBigO_rpow (hc.locallyIntegrable.locallyIntegrableOn _) ht
      (by simp; linarith) h0 (by simp)
  have chain (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f (-s-1)) :
      DifferentiableAt ℂ (fun z : ℂ => f (-z-1)) s :=
    hf.comp s (show DifferentiableAt ℂ (fun z : ℂ => -z-1) s by fun_prop)
  exact chain _ hm

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H3 := by
  intro h1 h2 q _ hq χ hχ s hs _ hz
  let M := fun (x : ℝ) (a : (ZMod q)ˣ) =>
    ∑ n ∈ Icc 1 ⌊x⌋₊, if (n : ZMod q) = a.val then
      (ArithmeticFunction.moebius n : ℝ) * max 0 (x - n) else 0
  let B := fun x => ∑ a : (ZMod q)ˣ, χ a.val * (M x a : ℂ)
  have hc : Continuous B := by
    apply continuous_finsetSum
    intro a _
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    simpa only [Function.comp_def, M, ite_mul, zero_mul] using
      smooth_continuous (fun n => if (n : ZMod q) = a.val then
        (ArithmeticFunction.moebius n : ℝ) else 0)
  have hzero (x : ℝ) (hx : 0 < x) (hx' : x < 1) : B x = 0 := by
    have ht : ⌊x⌋₊ < 1 := (Nat.floor_lt hx.le).mpr (by simpa)
    simp [B, M, Icc_eq_empty_of_lt ht]
  have hg (b : ℝ) (hb : 1/2 < b) : B =O[atTop] fun x : ℝ => x ^ (b+1) := by
    obtain ⟨C, hC, h⟩ := h1 q hq b hb
    exact growth χ hχ M b C hC h
  have hn : χ ≠ 1 := by
    intro he
    rw [isPrimitive_def, he, conductor_one] at hχ
    omega
  let U := {z : ℂ | 1/2 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hv : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear _
  let F := fun z : ℂ => χ.LFunction z * (z * (z+1) * mellin B (-z-1))
  have hf : DifferentiableOn ℂ F U := by
    intro z hz'
    exact ((differentiable_LFunction hn z).mul
      ((show DifferentiableAt ℂ (fun w : ℂ => w * (w+1)) z by fun_prop).mul
        (transform_diff B hc hzero hg z hz'))).differentiableWithinAt
  have he : F =ᶠ[𝓝 (2 : ℂ)] (fun _ => (1 : ℂ)) := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re :
      IsOpen {z : ℂ | 1 < z.re}).mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by
        norm_num))] with z hz'
    exact h2 q hq χ hχ z hz'
  have eq : F s = 1 := (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hv.isPreconnected (show (2 : ℂ) ∈ U by norm_num [U]) he
      (show s ∈ U from hs)
  simp [F, hz] at eq

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3
