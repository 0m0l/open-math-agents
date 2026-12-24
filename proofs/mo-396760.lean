import OMAStatements.S_mo_396760
import Mathlib

open OMA.S_mo_396760

theorem OMA.solution : type_of% @OMA.S_mo_396760.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ _ _ r u v
    constructor
    · have hsm : Algebra.lmul R S (algebraMap R S r) = r • (LinearMap.id : S →ₗ[R] S) := by
        ext s; simp [Algebra.smul_def]
      rw [hsm, LinearMap.det_smul, LinearMap.det_id, mul_one]
    · exact map_mul (Algebra.norm R) u v
  · intro m gX gY Rpi degL degPiL degPiO _ hrh hrr hrr0
    refine ⟨by linarith, by linarith, by constructor <;> intro h <;> linarith⟩
  · intro gX k hgX
    exact ⟨by omega, by omega⟩
  · intro K _ E0 E1 E2 E3 _ _ _ _ _ _ _ _ _ _ _ _ f0 f1 f2 hinj hsurj hex1 hex2
    have hr0 : Module.finrank K (LinearMap.range f0) = Module.finrank K E0 :=
      LinearMap.finrank_range_of_inj hinj
    have hrn1 := LinearMap.finrank_range_add_finrank_ker f1
    have hrn2 := LinearMap.finrank_range_add_finrank_ker f2
    have hr2 : Module.finrank K (LinearMap.range f2) = Module.finrank K E3 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    have hk1 : Module.finrank K (LinearMap.ker f1) = Module.finrank K E0 := by
      rw [← hex1, hr0]
    have hk2 : Module.finrank K (LinearMap.ker f2) = Module.finrank K (LinearMap.range f1) := by
      rw [← hex2]
    exact ⟨by omega, fun h0 => by omega⟩
  · intro K _ k c
    have hsurj : Function.Surjective (evalZero K k) := fun y =>
      ⟨⟨Polynomial.C y, Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos k))⟩,
        by simp [evalZero]⟩
    have hdim_dom : Module.finrank K (Polynomial.degreeLT K (k + 1)) = k + 1 := by
      let e : (Fin (k + 1) → K) ≃ₗ[K] Polynomial.degreeLT K (k + 1) :=
        { toFun := fun v => ⟨∑ i : Fin (k + 1), Polynomial.monomial i.val (v i), by
            rw [Polynomial.mem_degreeLT]
            refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
            rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
            intro i _
            exact lt_of_le_of_lt (Polynomial.degree_monomial_le i.val (v i)) (by exact_mod_cast i.isLt)⟩
          map_add' := fun u v => Subtype.ext (by
            simp only [Submodule.coe_add, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => map_add _ _ _)
          map_smul' := fun s v => Subtype.ext (by
            change ∑ i : Fin (k + 1), Polynomial.monomial i.val (s * v i) =
              s • ∑ i : Fin (k + 1), Polynomial.monomial i.val (v i)
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.smul_monomial, smul_eq_mul])
          invFun := fun f i => f.1.coeff i.val
          left_inv := fun v => funext fun i => by
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; rw [if_neg]; intro heq; exact hji (Fin.ext heq)
            · intro h; exact absurd (Finset.mem_univ i) h
          right_inv := fun f => Subtype.ext (by
            ext n
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
            by_cases hn : n < k + 1
            · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (k + 1))]
              · simp
              · intro j _ hji; rw [if_neg]; intro heq; exact hji (Fin.ext heq)
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero]
              · symm; apply Polynomial.coeff_eq_zero_of_degree_lt
                exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.2) (by exact_mod_cast Nat.le_of_not_lt hn)
              · intro j _; rw [if_neg]; omega) }
      rw [← e.finrank_eq, Module.finrank_fin_fun]
    have hrn := LinearMap.finrank_range_add_finrank_ker (evalZero K k)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim_dom] at hrn
    have hp : (p1H0 k : ℤ) = (k : ℤ) + 1 := by simp [p1H0]
    refine ⟨hsurj, by omega, by rw [hp]; ring, fun hk hc h => ?_⟩
    rw [hp] at h
    have : (k : ℤ) * c = 0 := by linarith
    exact hc (by
      have hk0 : (k : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp this).resolve_left hk0)
  · refine ⟨by decide, by decide, fun c hc => by simp [p1H0]; exact hc.symm⟩
