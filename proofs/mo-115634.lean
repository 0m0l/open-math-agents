import OMAStatements.S_mo_115634
import Mathlib

namespace OMA.P_mo_115634

open OMA.S_mo_115634

private lemma addCircle_two_torsion :
    Nat.card {x : AddCircle (1 : ℝ) // -x = x} = 2 := by
  let f : Bool → {x : AddCircle (1 : ℝ) // -x = x} := fun b =>
    if b then ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), by
      have h : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← QuotientAddGroup.mk_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        exact AddCircle.coe_period (1 : ℝ)
      exact neg_eq_iff_add_eq_zero.mpr h⟩
    else ⟨0, neg_zero⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      cases a <;> cases b
      · rfl
      · exfalso
        have hv : (0 : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
          congrArg Subtype.val h
        rw [eq_comm, QuotientAddGroup.eq_zero_iff] at hv
        rcases hv with ⟨k, hk⟩
        have hk' : (k : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
        have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
        omega
      · exfalso
        have hv : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := congrArg Subtype.val h
        rw [QuotientAddGroup.eq_zero_iff] at hv
        rcases hv with ⟨k, hk⟩
        have hk' : (k : ℝ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
        have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
        omega
      · rfl
    · rintro ⟨x, hx⟩
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h2r : (((2 * r : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
        have hsum : (r : AddCircle (1 : ℝ)) + (r : AddCircle (1 : ℝ)) = 0 :=
          neg_eq_iff_add_eq_zero.mp hx
        rw [← QuotientAddGroup.mk_add] at hsum
        simpa [two_mul] using hsum
      rw [QuotientAddGroup.eq_zero_iff] at h2r
      rcases h2r with ⟨m, hm⟩
      have hm' : (m : ℝ) = 2 * r := by simpa [zsmul_eq_mul] using hm
      by_cases hev : Even m
      · rcases hev with ⟨k, hk⟩
        refine ⟨false, Subtype.ext ?_⟩
        symm
        change (r : AddCircle (1 : ℝ)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨k, ?_⟩
        have hrk : r = (k : ℝ) := by
          have : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : m = 2 * k)
          linarith
        simpa [zsmul_eq_mul] using hrk.symm
      · have hodd : m % 2 = 1 := by
          rcases Int.even_or_odd m with h1 | ⟨k, hk⟩
          · exact absurd h1 hev
          · omega
        refine ⟨true, Subtype.ext ?_⟩
        change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
        rw [eq_comm, QuotientAddGroup.eq]
        refine ⟨-((m - 1) / 2), ?_⟩
        have hk : 2 * ((m - 1) / 2) = m - 1 := by omega
        have hkr : (((m - 1) / 2 : ℤ) : ℝ) = r - 1 / 2 := by
          have hreal : 2 * (((m - 1) / 2 : ℤ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast hk
          linarith
        simp only [zsmul_eq_mul]; push_cast; linarith
  have := Nat.card_congr (Equiv.ofBijective f hbij)
  simpa using this.symm

end OMA.P_mo_115634

open OMA.P_mo_115634 OMA.S_mo_115634 in
theorem OMA.solution : type_of% @OMA.S_mo_115634.main := by
  refine ⟨by decide, ?_, ?_, by decide, ⟨by decide, by decide⟩, ?_, by norm_num⟩
  · intro S
    constructor
    · intro h
      by_contra hodd
      rcases Nat.even_or_odd S.card with he | ⟨k, hk⟩
      · exact hodd he
      · rw [hk, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow] at h
        norm_num at h
    · rintro ⟨k, hk⟩
      rw [hk, ← two_mul, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]
  · let e : {x : Fin 4 → AddCircle (1 : ℝ) // -x = x} ≃
        (Fin 4 → {y : AddCircle (1 : ℝ) // -y = y}) :=
      { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
        invFun := fun g => ⟨fun i => (g i).1, funext fun i => (g i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_fin, addCircle_two_torsion]
    norm_num
  · intro x
    have hf4 : ∀ f : Fin 4 → ℝ, ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 :=
      fun f => Fin.sum_univ_four f
    have hcZ : ∀ i j : Fin 4, h11Gram i j =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -2
        else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    have hc : ∀ i j : Fin 4, (h11Gram i j : ℝ) =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -2
        else 0 := by
      intro i j; rw [hcZ i j]; split_ifs <;> norm_num
    simp_rw [hf4, hc]
    simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, and_true, and_false,
      true_or, false_or, or_true, or_false, ite_true, ite_false]
    ring
