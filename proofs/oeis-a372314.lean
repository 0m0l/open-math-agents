import OMAStatements.S_oeis_a372314
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

namespace OMA.P_oeis_a372314
open OMA.S_oeis_a372314

private lemma sol (n : ℕ) (hn : 1 ≤ n) (hdet : (sunJacobiMatrix (2 * n)).det ≠ 0) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = 4 * n + 1 := by
  by_contra hnsq
  set m := 4 * n + 1
  have hnsq' : ¬ ∃ x y : ℕ, m = x ^ 2 + y ^ 2 := fun ⟨x, y, h⟩ => hnsq ⟨x, y, h.symm⟩
  rw [Nat.eq_sq_add_sq_iff] at hnsq'; push Not at hnsq'
  obtain ⟨p, hp_mem, hp4, hne⟩ := hnsq'
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have he_odd : Odd (padicValNat p m) := Nat.not_even_iff_odd.mp hne
  set e := padicValNat p m
  have he1 : 1 ≤ e := by obtain ⟨_, hk⟩ := he_odd; omega
  obtain ⟨r, hr⟩ : p ^ e ∣ m := by rw [show e = m.factorization p from (Nat.factorization_def m hp).symm]; exact Nat.ordProj_dvd m p
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hnotp_r : ¬ p ∣ r := fun ⟨t, ht⟩ => by
    have hpd : p ^ (e + 1) ∣ m := ⟨t, by rw [hr, ht, pow_succ]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp hpd
    rw [Nat.factorization_def m hp] at this; omega
  have hr4 : r % 4 = 3 := by
    have hpe4 : p ^ e % 4 = 3 := by
      obtain ⟨k, hk⟩ := he_odd
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show p ^ 2 % 4 = 1 by rw [sq, Nat.mul_mod, hp4], one_pow, hp4]; decide
    have hm4 : m % 4 = 1 := by omega
    rw [hr, Nat.mul_mod, hpe4] at hm4; omega
  have hpr_le : p * r ≤ m := by rw [hr]; exact Nat.mul_le_mul_right r (Nat.le_self_pow (by omega) p)
  let N := 2 * (2 * n) - 2
  let v : Fin N → ℤ := fun j => if r ∣ (j.val + 2) ∧ (j.val + 2) / r < p then legendreSym p (((j.val + 2) / r : ℕ) : ℤ) else 0
  let Q (x y : ℤ) : ℤ := x ^ 2 + 3 * x * y + 2 * y ^ 2
  let χ := quadraticChar (ZMod p)
  have hmul : (sunJacobiMatrix (2 * n)).mulVec v = 0 := by
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hsum0 : ∑ x : ZMod p, χ x = 0 := quadraticChar_sum_zero hchar
    have hcub : ∑ t : ZMod p, χ ((1 + 3 * t + 2 * t ^ 2) * t) = 0 := by
      have h1 : ∑ t : ZMod p, χ ((1 + 3 * t + 2 * t ^ 2) * t) = ∑ u : ZMod p, χ (u ^ 3 + 3 * u ^ 2 + 2 * u) := by
        rw [← Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun u => χ ((1 + 3 * u⁻¹ + 2 * (u⁻¹) ^ 2) * u⁻¹)) _ fun _ => rfl]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u = 0
        · subst hu; simp
        · rw [show (1 + 3 * u⁻¹ + 2 * (u⁻¹) ^ 2) * u⁻¹ = (u ^ 2)⁻¹ ^ 2 * (u ^ 3 + 3 * u ^ 2 + 2 * u) by field_simp [hu],
            map_mul, map_pow, quadraticChar_sq_one (inv_ne_zero (pow_ne_zero 2 hu)), one_mul]
      have h2 : ∑ u : ZMod p, χ (u ^ 3 + 3 * u ^ 2 + 2 * u) = ∑ w : ZMod p, χ (w ^ 3 - w) :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun u => by congr 1; change u ^ 3 + 3 * u ^ 2 + 2 * u = (u + 1) ^ 3 - (u + 1); ring
      have hneg1 : χ (-1) = -1 := by
        rw [quadraticChar_neg_one hchar, ZMod.card p, show (p : ZMod 4) = 3 by rw [← ZMod.natCast_mod, hp4]; rfl]; decide
      have hodd : ∑ w : ZMod p, χ (w ^ 3 - w) = -∑ w : ZMod p, χ (w ^ 3 - w) := by
        rw [← Finset.sum_neg_distrib]
        exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun w => by
          simp only [Equiv.neg_apply]; rw [show (-w) ^ 3 - -w = (-1) * (w ^ 3 - w) by ring, map_mul χ (-1), hneg1]; ring
      rw [h1, h2]; linarith
    ext i
    simp only [Matrix.mulVec, dotProduct, sunJacobiMatrix, Matrix.of_apply, Pi.zero_apply, v]
    set I : ℕ := i.val + 2
    have hfilt : ∑ j : Fin N, jacobiSym (Q I (j.val + 2 : ℕ)) (2 * (2 * n) + 1) *
        (if r ∣ (j.val + 2) ∧ (j.val + 2) / r < p then legendreSym p (((j.val + 2) / r : ℕ) : ℤ) else 0) =
        ∑ k ∈ Finset.Icc 1 (p - 1), jacobiSym (Q I (k * r : ℕ)) m * legendreSym p (k : ℤ) := by
      rw [show (∑ j : Fin N, _) = ∑ j ∈ Finset.univ.filter (fun j : Fin N => r ∣ (j.val + 2) ∧ (j.val + 2) / r < p),
          jacobiSym (Q I (j.val + 2 : ℕ)) m * legendreSym p (((j.val + 2) / r : ℕ) : ℤ) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by rw [show 2 * (2 * n) + 1 = m by omega]; split_ifs <;> simp [Q]]
      refine Finset.sum_bij (fun j _ => (j.val + 2) / r)
        (fun j hj => by
          obtain ⟨⟨k, hk⟩, _⟩ := (Finset.mem_filter.mp hj).2
          have := (j.val + 2) / r; have hd : (j.val + 2) / r = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
          have : 1 ≤ k := by rcases k with _ | k; simp at hk; omega
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ h1 _ h2 heq => Fin.ext (by
          have e1 := Nat.div_mul_cancel (Finset.mem_filter.mp h1).2.1
          have e2 := Nat.div_mul_cancel (Finset.mem_filter.mp h2).2.1; rw [heq] at e1; omega))
        (fun k hk => by
          obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
          have hr3 : 3 ≤ r := by omega
          have hkr : 2 ≤ k * r := by nlinarith
          have hp1r : (p - 1) * r + r = p * r := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          have hle : k * r ≤ (p - 1) * r := Nat.mul_le_mul_right r hkp
          refine ⟨⟨k * r - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [show k * r - 2 + 2 = k * r by omega]; exact ⟨dvd_mul_left r k, by rw [Nat.mul_div_cancel k (by omega)]; omega⟩
          · rw [show k * r - 2 + 2 = k * r by omega, Nat.mul_div_cancel k (by omega)])
        (fun j hj => by rw [Nat.div_mul_cancel (Finset.mem_filter.mp hj).2.1])
    rw [hfilt]
    have hfac : ∑ k ∈ Finset.Icc 1 (p - 1), jacobiSym (Q I (k * r : ℕ)) m * legendreSym p (k : ℤ) =
        jacobiSym ((I : ℤ) ^ 2) r * ∑ k ∈ Finset.Icc 1 (p - 1), legendreSym p (Q I (k * r : ℕ)) * legendreSym p (k : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hl : ∀ z : ℤ, legendreSym p z ^ e = legendreSym p z := fun z => by
        obtain ⟨t, ht⟩ := he_odd; rw [ht]
        change χ (z : ZMod p) ^ (2 * t + 1) = χ (z : ZMod p)
        by_cases hz : (z : ZMod p) = 0
        · rw [hz, MulChar.map_zero, zero_pow (by omega)]
        · rw [pow_succ, pow_mul, quadraticChar_sq_one hz, one_pow, one_mul]
      rw [hr, jacobiSym.mul_right' _ (pow_ne_zero e hp.ne_zero) hr0, jacobiSym.pow_right,
        ← jacobiSym.legendreSym.to_jacobiSym, hl,
        jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨-(3 * (I : ℤ) * k + 2 * (k : ℤ) ^ 2 * r), by dsimp [Q]; push_cast; ring⟩ :
          Q I (k * r : ℕ) ≡ (I : ℤ) ^ 2 [ZMOD (r : ℤ)])]; ring
    rw [hfac]
    have hiz : ∑ k ∈ Finset.Icc 1 (p - 1), legendreSym p (Q I (k * r : ℕ)) * legendreSym p (k : ℤ) =
        ∑ y : ZMod p, χ ((I : ZMod p) ^ 2 + 3 * I * (r * y) + 2 * (r * y) ^ 2) * χ y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), MulChar.map_zero, mul_zero, zero_add]
      refine Finset.sum_bij (fun k _ => (k : ZMod p))
        (fun k hk => Finset.mem_erase.mpr ⟨fun h0 => by
          have := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hk).1; omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
          have := (Finset.mem_Icc.mp hk).2; omega, Finset.mem_univ _⟩)
        (fun _ h1 _ h2 heq => by
          have h := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp h1).2; omega),
            ZMod.val_natCast_of_lt (by have := (Finset.mem_Icc.mp h2).2; omega)] at h; exact h)
        (fun y hy => ⟨y.val, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hy).1 (by rw [← ZMod.natCast_zmod_val y, h]; simp),
          by have := ZMod.val_lt y; omega⟩, ZMod.natCast_zmod_val y⟩)
        fun k _ => by
          change χ ((Q I (k * r : ℕ) : ℤ) : ZMod p) * χ ((k : ℤ) : ZMod p) = _
          dsimp [Q]; push_cast; congr 2; ring
    rw [hiz]; set a : ZMod p := (I : ZMod p); set b : ZMod p := (r : ZMod p)
    have hb : b ≠ 0 := fun h0 => hnotp_r ((ZMod.natCast_eq_zero_iff r p).mp h0)
    by_cases ha : a = 0
    · rw [ha, show ∑ y : ZMod p, χ (0 ^ 2 + 3 * 0 * (b * y) + 2 * (b * y) ^ 2) * χ y = χ 2 * ∑ y : ZMod p, χ y by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y = 0
        · subst hy; dsimp [χ]; simp
        · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
          rw [map_mul, map_pow, quadraticChar_sq_one (mul_ne_zero hb hy), mul_one], hsum0, mul_zero, mul_zero]
    · set c : ZMod p := a * b⁻¹
      have hc : c ≠ 0 := mul_ne_zero ha (inv_ne_zero hb)
      rw [← Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ => rfl,
        show ∑ t : ZMod p, χ (a ^ 2 + 3 * a * (b * (Equiv.mulLeft₀ c hc) t) + 2 * (b * (Equiv.mulLeft₀ c hc) t) ^ 2) *
            χ ((Equiv.mulLeft₀ c hc) t) = χ c * ∑ t : ZMod p, χ ((1 + 3 * t + 2 * t ^ 2) * t) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Equiv.mulLeft₀_apply]
        rw [show b * (c * t) = a * t by dsimp [c]; field_simp [hb],
          show a ^ 2 + 3 * a * (a * t) + 2 * (a * t) ^ 2 = a ^ 2 * (1 + 3 * t + 2 * t ^ 2) by ring,
          map_mul χ (a ^ 2), map_pow, quadraticChar_sq_one ha, one_mul,
          map_mul χ c, map_mul χ (1 + 3 * t + 2 * t ^ 2)]; ring, hcub, mul_zero, mul_zero]
  have hdetq : ((sunJacobiMatrix (2 * n)).map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (sunJacobiMatrix (2 * n))).det ≠ 0
    rw [← RingHom.map_det]; simp only [Int.coe_castRingHom]; exact_mod_cast hdet
  have hq : ((sunJacobiMatrix (2 * n)).map (Int.castRingHom ℚ)).mulVec (fun j => (v j : ℚ)) = 0 := by
    ext i; have hi := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply] at hi ⊢; exact_mod_cast hi
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetq hq) ⟨r - 2, by have : 3 * r ≤ p * r := Nat.mul_le_mul_right r (by omega); omega⟩
  simp only [v, Pi.zero_apply, show r - 2 + 2 = r by omega, Nat.div_self (by omega : 0 < r),
    if_pos (⟨dvd_refl r, by omega⟩ : r ∣ r ∧ 1 < p), Nat.cast_one, legendreSym.at_one, Int.cast_one] at h0
  exact one_ne_zero h0

end OMA.P_oeis_a372314

theorem OMA.solution : type_of% @OMA.S_oeis_a372314.main := OMA.P_oeis_a372314.sol
