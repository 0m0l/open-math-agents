import OMAStatements.S_mo_190705
import Mathlib

open OMA.S_mo_190705

theorem OMA.solution : type_of% @OMA.S_mo_190705.main := by
  intro d F _ _ φ
  let H : ℕ → Subgroup (SemidirectProduct (Torus d) F φ) := fun n =>
    { carrier := {g | g.left ^ (2 ^ n) = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change (a.left * φ a.right b.left) ^ (2 ^ n) = 1
        rw [mul_pow, ha, one_mul, ← map_pow, hb, map_one]
      inv_mem' := fun {a} ha => by
        change (φ a.right⁻¹ a.left⁻¹) ^ (2 ^ n) = 1
        rw [← map_pow, inv_pow, ha, inv_one, map_one] }
  refine ⟨H, fun m n h g hg => ?_, fun n => ?_, fun ε hε => ?_⟩
  · change g.left ^ (2 ^ n) = 1
    rw [← Nat.add_sub_cancel' h, pow_add, pow_mul, show g.left ^ 2 ^ m = 1 from hg, one_pow]
  · have hT : Finite {t : AddCircle (1 : ℝ) | (2 ^ n) • t = 0} := by
      refine ((Set.finite_range fun k : Fin (2 ^ n) =>
        ((k.1 : ℝ) / (2 ^ n : ℝ) : AddCircle (1 : ℝ))).subset fun t ht => ?_).to_subtype
      induction t using QuotientAddGroup.induction_on with | H x =>
      have hK : (0 : ℤ) < (2 ^ n : ℕ) := by positivity
      have hmk : (((2 ^ n : ℕ) • x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        simpa [← QuotientAddGroup.mk_nsmul] using ht
      rw [AddCircle.coe_eq_zero_iff] at hmk
      obtain ⟨m, hm⟩ := hmk
      refine ⟨⟨(m % (2 ^ n : ℕ)).toNat, by have := Int.emod_lt_of_pos m hK; omega⟩, ?_⟩
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨-(m / (2 ^ n : ℕ)), ?_⟩
      have hdiv : ((2 ^ n : ℕ) : ℝ) * ((m / (2 ^ n : ℕ) : ℤ) : ℝ) +
          ((m % (2 ^ n : ℕ)).toNat : ℝ) = (m : ℝ) := by
        have hnn : 0 ≤ m % (2 ^ n : ℕ) := Int.emod_nonneg m hK.ne'
        exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact Int.mul_ediv_add_emod m (2 ^ n : ℕ))
      simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Int.cast_neg] at hm ⊢
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      field_simp [hpos.ne']; push_cast at hm hdiv ⊢; linarith
    refine Finite.of_injective (fun h : H n =>
      (fun i => (⟨Multiplicative.toAdd h.1.left i, by
        simpa [toAdd_pow] using congr_fun (congr_arg Multiplicative.toAdd h.2) i⟩ :
        {t : AddCircle (1 : ℝ) | (2 ^ n) • t = 0}), h.1.right)) fun a b h => ?_
    exact Subtype.ext (SemidirectProduct.ext
      (Multiplicative.toAdd.injective (funext fun i => congr_arg Subtype.val (congr_fun (congr_arg Prod.fst h) i)))
      (congr_arg Prod.snd h))
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn g => ?_⟩
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    let r : Fin d → ℝ := fun i => Quotient.out (Multiplicative.toAdd g.left i)
    let a : Fin d → AddCircle (1 : ℝ) := fun i => ((⌊(2 ^ n : ℝ) * r i⌋ : ℝ) / (2 ^ n : ℝ) : AddCircle (1 : ℝ))
    refine ⟨⟨SemidirectProduct.mk (Multiplicative.ofAdd a) g.right, ?_⟩, rfl, ?_⟩
    · change (Multiplicative.ofAdd a) ^ (2 ^ n) = 1
      apply Multiplicative.toAdd.injective; ext i
      simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, Pi.smul_apply, Pi.zero_apply, a,
        ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_div_cancel₀ _ hpos.ne', AddCircle.coe_eq_zero_iff]
      exact ⟨⌊(2 ^ n : ℝ) * r i⌋, by simp⟩
    · rw [dist_pi_lt_iff hε]; intro i
      change dist (a i) (Multiplicative.toAdd g.left i) < ε
      rw [← Quotient.out_eq (Multiplicative.toAdd g.left i)]
      have h1 := Int.floor_le ((2 ^ n : ℝ) * r i)
      have h2 := Int.lt_floor_add_one ((2 ^ n : ℝ) * r i)
      have hle : ((N : ℝ) + 1) ≤ (2 ^ n : ℝ) := by
        exact_mod_cast le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hn)
      calc dist (a i) (r i : AddCircle (1 : ℝ))
          ≤ |(⌊(2 ^ n : ℝ) * r i⌋ : ℝ) / (2 ^ n : ℝ) - r i| := by
            rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, ← Real.norm_eq_abs]
            exact QuotientAddGroup.norm_mk_le_norm
        _ < 1 / (2 ^ n : ℝ) := by
            rw [abs_lt]
            constructor
            · rw [neg_lt, lt_div_iff₀ hpos]; field_simp [hpos.ne']; linarith
            · rw [lt_div_iff₀ hpos]; field_simp [hpos.ne']; linarith
        _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
        _ < ε := hN
