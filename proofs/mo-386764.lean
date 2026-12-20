import OMAStatements.S_mo_386764

open OMA.S_mo_386764
open scoped BigOperators commutatorElement
open Polynomial

namespace OMA.P_mo_386764

variable {k L G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Group G]

lemma scaled (t : k) (x y : L) (w : LieWord) :
    w.eval (t • x) (t • y) = t ^ w.degree • w.eval x y := by
  induction w with
  | atom b => cases b <;> simp [LieWord.eval, LieWord.degree]
  | bracket b w ih =>
    cases b <;> simp [LieWord.eval, LieWord.degree, ih, smul_lie, lie_smul, smul_smul, pow_succ, mul_comm]

lemma vanish (x y : L) (h : ⁅x,y⁆ = 0) (w : LieWord) (hw : 2 ≤ w.degree) :
    w.eval x y = 0 := by
  have h' : ⁅y,x⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  induction w with
  | atom b => simp [LieWord.degree] at hw
  | bracket b w ih =>
    cases w with
    | atom c => cases b <;> cases c <;> simp [LieWord.eval, h, h']
    | bracket c w =>
      have hh : 1 ≤ w.degree := by cases w <;> simp [LieWord.degree]
      change ⁅(if b then y else x), (LieWord.bracket c w).eval x y⁆ = 0
      rw [ih (by simp [LieWord.degree]; omega), lie_zero]

lemma extract {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}
    (d : Fin n → ℕ) (hd : ∀ i, 3 ≤ d i) (v : M) (u : Fin n → M)
    (h : ∀ m : ℕ, (m : k)^2 • v + ∑ i, (m : k)^(d i) • u i = 0) : v = 0 := by
  classical
  by_contra hv
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hv
  let p : k[X] := monomial 2 (f v) + ∑ i, monomial (d i) (f (u i))
  have hp : p = 0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
    rintro t ⟨m, rfl⟩
    have hm := congrArg f (h m)
    simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul] at hm
    simpa [p, eval_finsetSum, eval_monomial, mul_comm] using hm
  have hc := congrArg (fun q : k[X] => q.coeff 2) hp
  have hne : ∀ i, d i ≠ 2 := fun i => by have := hd i; omega
  exact hf (by simpa [p, finsetSum_coeff, coeff_monomial, hne] using hc)

end OMA.P_mo_386764

open OMA.P_mo_386764

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_386764.main := by
  classical
  intro k L G _ _ _ _ _ e hz hi n word coeff hd he
  dsimp only
  have emul (x y : L) : e (bchMul e x y) = e x * e y := e.apply_symm_apply _
  have ec (x y : L) : e (bchComm e x y) = ⁅e x,e y⁆ := e.apply_symm_apply _
  have add_of (x y : L) (h : ⁅x,y⁆ = 0) : bchMul e x y = x + y := by
    rw [he, h]
    have hv (i : Fin n) : (word i).eval x y = 0 := vanish x y h _ (by have := hd i; omega)
    simp [hv]
  have epow (x : L) (m : ℕ) : e (m • x) = e x ^ m := by
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [succ_nsmul, ← add_of (m • x) x (by simp [nsmul_lie]), emul, ih, pow_succ]
  have diff (t : k) (x y : L) :
      bchMul e (t • x) (t • y) - bchMul e (t • y) (t • x) =
        t^2 • ⁅x,y⁆ + ∑ i, t^(word i).degree • (coeff i • ((word i).eval x y - (word i).eval y x)) := by
    rw [he, he]
    simp only [scaled, smul_lie, lie_smul, ← lie_skew y x, smul_neg, smul_smul, pow_two]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    simp_rw [show ∀ i, coeff i * (t ^ (word i).degree) = t ^ (word i).degree * coeff i from fun i => mul_comm _ _] 
    module
  have lie_of_comm (x y : L) (hc : Commute (e x) (e y)) : ⁅x,y⁆ = 0 := by
    apply extract (k := k) (fun i => (word i).degree) hd ⁅x,y⁆
      (fun i => coeff i • ((word i).eval x y - (word i).eval y x))
    intro m
    rw [← diff, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    apply sub_eq_zero.mpr
    apply e.injective
    rw [emul, emul, epow, epow]
    exact (hc.pow_pow m m).eq
  have prod_eq (x y : L) : e x * e y = e (bchComm e x y) * e (bchMul e y x) := by
    rw [ec, emul, commutatorElement_def]
    group
  have c_diff (x y : L) (hc : ⁅bchComm e x y, bchMul e y x⁆ = 0) :
      bchMul e x y - bchMul e y x = bchComm e x y := by
    have hh : bchMul e x y = bchComm e x y + bchMul e y x := by
      apply e.injective
      rw [emul, ← add_of _ _ hc, emul, ← prod_eq]
    rw [hh]
    abel
  refine ⟨?_, ?_, ?_⟩
  · intro ha x y
    have hh (a b : L) : bchMul e a b = a + b + (2 : k)⁻¹ • ⁅a,b⁆ := by
      rw [he]
      have hv (i : Fin n) : (word i).eval a b = 0 := by
        have h := hd i
        generalize word i = w at *
        cases w with
        | atom c => simp [LieWord.degree] at h
        | bracket c w =>
          cases w with
          | atom d => simp [LieWord.degree] at h
          | bracket d w => simp [LieWord.eval, ha]
      simp [hv]
    have hc : ⁅⁅x,y⁆, bchMul e y x⁆ = 0 := by rw [← lie_skew, ha, neg_zero]
    apply e.injective
    rw [ec]
    have hprod : e x * e y = e ⁅x,y⁆ * (e y * e x) := by
      rw [← emul y x, ← emul ⁅x,y⁆ (bchMul e y x), add_of _ _ hc, ← emul x y]
      congr 1
      rw [hh, hh, ← lie_skew y x]
      module
    rw [commutatorElement_def]
    rw [hprod]
    group
  · intro hb
    have hmap (x y : L) : e ⁅x,y⁆ = ⁅e x,e y⁆ := by rw [hb, ec]
    have hsq (x y : L) : ⁅x, ⁅y,x⁆⁆ = 0 := by
      have hneg : ⁅(e x)⁻¹,e y⁆ = ⁅e y,e x⁆ := by
        rw [← hi, ← hmap, neg_lie, ← lie_skew, neg_neg, hmap]
      rw [commutatorElement_inv_left] at hneg
      have hc : Commute (e x) (e ⁅y,x⁆) := by
        rw [hmap]
        show e x * ⁅e y,e x⁆ = ⁅e y,e x⁆ * e x
        calc
          _ = e x * ((e x)⁻¹ * ⁅e y,e x⁆ * e x) := by rw [hneg]
          _ = _ := by group
      apply e.injective
      rw [hmap, hz, hc.commutator_eq]
    have hsq' (x y : L) : ⁅x, ⁅x,y⁆⁆ = 0 := by rw [← lie_skew x y, lie_neg, hsq, neg_zero]
    have halt (x y z : L) : ⁅x, ⁅y,z⁆⁆ + ⁅y, ⁅x,z⁆⁆ = 0 := by
      have h := hsq' (x+y) z
      simpa [add_lie, lie_add, hsq', add_comm] using h
    intro x y z
    rw [← hb, ← hb]
    have h1 : ⁅y, ⁅z,x⁆⁆ = ⁅x, ⁅y,z⁆⁆ := by
      rw [← lie_skew z x, lie_neg, neg_eq_iff_add_eq_zero]
      exact halt y x z
    have h2 : ⁅z, ⁅x,y⁆⁆ = ⁅y, ⁅z,x⁆⁆ := by
      rw [← lie_skew x y, lie_neg, neg_eq_iff_add_eq_zero]
      exact halt z y x
    have hj := lie_lie x y z
    rw [← lie_skew ⁅x,y⁆ z, ← lie_skew x z, lie_neg, h2, h1] at hj
    have h3 : (3 : k) • ⁅x, ⁅y,z⁆⁆ = 0 := by
      rw [show (3 : k) = (3 : ℕ) by norm_num, Nat.cast_smul_eq_nsmul]
      calc
        (3 : ℕ) • ⁅x, ⁅y,z⁆⁆ = (⁅x, ⁅y,z⁆⁆ - -⁅x, ⁅y,z⁆⁆) + ⁅x, ⁅y,z⁆⁆ := by abel
        _ = -⁅x, ⁅y,z⁆⁆ + ⁅x, ⁅y,z⁆⁆ := by rw [← hj]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  · intro hc x y z
    have central (a b c : L) : ⁅c, bchComm e a b⁆ = 0 := by
      apply lie_of_comm
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← ec, hc, hz]
    apply extract (k := k) (fun i => (word i).degree) hd ⁅x, ⁅y,z⁆⁆
      (fun i => ⁅x, coeff i • ((word i).eval y z - (word i).eval z y)⁆)
    intro m
    have hh := congrArg (fun a : L => ⁅x,a⁆) (diff (m : k) y z)
    simp only [lie_add, lie_smul, lie_sum] at hh
    rw [c_diff _ _ (by rw [← lie_skew, central, neg_zero]), central] at hh
    simpa only [lie_smul] using hh.symm
