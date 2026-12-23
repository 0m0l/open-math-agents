import OMAStatements.S_mo_173600
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open OMA.S_mo_173600
open scoped BigOperators
open Filter

namespace OMA.P_mo_173600

def weightedSum {k : Type} [Field k] {s : ℕ} (a : Fin s → k) : (Fin s → k) →ₗ[k] k where
  toFun x := ∑ i, x i * a i
  map_add' x y := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [smul_eq_mul, Finset.mul_sum, mul_assoc]

def syzygyLinear {k : Type} [Field k] {s : ℕ}
    (a b c : Fin s → k) : (Fin s → k × k) →ₗ[k] (Fin 4 → k) where
  toFun := syzygyMap a b c
  map_add' x y := by
    funext j
    fin_cases j <;>
      simp [syzygyMap, add_mul, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' r x := by
    funext j
    fin_cases j <;>
      simp [syzygyMap, smul_eq_mul, Finset.mul_sum, mul_add, mul_assoc]

lemma growth (C d : ℕ) : ∃ n : ℕ, C * (n + 1) ^ d < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)
  have lim : Tendsto (fun m : ℕ => (2 * (C : ℝ)) * ((m : ℝ) ^ d / 2 ^ m)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 * (C : ℝ))) (f := atTop)).mul h
  have ev : ∀ᶠ m : ℕ in atTop, (2 * (C : ℝ)) * ((m : ℝ) ^ d / 2 ^ m) < 1 := by
    exact lim.eventually (p := fun y : ℝ => y < 1) (gt_mem_nhds (by norm_num))
  obtain ⟨n, hn⟩ := eventually_atTop.mp ev
  have hlt := hn (n + 1) (Nat.le_succ n)
  have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul, pow_succ] at hlt
  push_cast at hlt
  have hn' : (C : ℝ) * ((n : ℝ) + 1) ^ d < (2 : ℝ) ^ n := by linarith
  exact ⟨n, by exact_mod_cast hn'⟩

end OMA.P_mo_173600

open OMA.P_mo_173600

theorem OMA.solution : type_of% @OMA.S_mo_173600.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, growth, ?_⟩
  · intro k _ a b
    apply Prod.ext
    · change Polynomial.X ^ 2 * (a.1 * b.2 + b.1 * a.2) =
        Polynomial.X ^ 2 * a.2 * b.1 + a.1 * (Polynomial.X ^ 2 * b.2)
      ring
    · rfl
  · intro k _ q h
    change Polynomial.X ^ 2 * q = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  · intro k _ p
    change (∃ q, (Polynomial.X : Polynomial k) ^ 2 * q = p) ↔ _
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hd : (∃ q, (Polynomial.X : Polynomial k) ^ 2 * q = p) ↔
        (Polynomial.X : Polynomial k) ^ 2 ∣ p :=
      ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩
    rw [hd, Polynomial.X_pow_dvd_iff]
    constructor
    · exact fun h => ⟨h 0 (by decide), h 1 (by decide)⟩
    · intro h i hi
      interval_cases i
      · exact h.1
      · exact h.2
  · intro k _ s hs a b c
    classical
    let L := (weightedSum a).prod ((weightedSum b).prod (weightedSum c))
    have hn : ¬ Function.Surjective L := by
      intro h
      have hr := LinearMap.finrank_le_finrank_of_surjective h
      change Module.finrank k (k × (k × k)) ≤ Module.finrank k (Fin s → k) at hr
      simp [Module.finrank_prod, Module.finrank_fin_fun] at hr
      omega
    unfold Function.Surjective at hn
    push_neg at hn
    obtain ⟨⟨x, y, z⟩, hx⟩ := hn
    exact ⟨x, y, z, fun lam h => hx lam (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))⟩
  · intro k _ s hs a b c
    classical
    let L := syzygyLinear a b c
    by_contra! h
    have hinj : Function.Injective L := by
      intro x y hxy
      apply sub_eq_zero.mp
      by_contra hne
      apply h (x - y) hne
      change L (x - y) = 0
      rw [L.map_sub, hxy, sub_self]
    have hr := LinearMap.finrank_le_finrank_of_injective hinj
    change Module.finrank k (Fin s → k × k) ≤ Module.finrank k (Fin 4 → k) at hr
    simp [Module.finrank_pi, Module.finrank_pi_fintype, Module.finrank_prod] at hr
    omega
  · intro R _ f g h
    constructor
    · intro z hz
      apply h.1 z
      exact congrArg Prod.snd hz
    · rintro ⟨x, y⟩
      constructor
      · intro he
        change f * x + g * y = 0 at he
        have hh : f * (-x) = g * y := by
          rw [mul_neg]
          exact (eq_neg_of_add_eq_zero_right he).symm
        obtain ⟨z, hx, hy⟩ := h.2 (-x) y hh
        refine ⟨z, Prod.ext ?_ hy.symm⟩
        change -g * z = x
        rw [neg_mul, ← hx, neg_neg]
      · rintro ⟨z, hz⟩
        rw [← hz]
        dsimp [koszulD1, koszulD2]
        ring
