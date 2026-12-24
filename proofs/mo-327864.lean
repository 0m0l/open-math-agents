import OMAStatements.S_mo_327864

open OMA.S_mo_327864
open Finset

namespace OMA.P_mo_327864

lemma good (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a : ZMod p, a ≠ 0 ∧
      (∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2)) = (Real.sqrt p : ℂ) := by
  classical
  have pp := (Fact.out : p.Prime).two_le
  let e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let G (a : ZMod p) : ℂ := ∑ x : ZMod p, e (a * x ^ 2)
  have hs (t : ZMod p) : ∑ x : ZMod p, e (t * x) = if t = 0 then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h, e, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  obtain ⟨k, hk⟩ := (FiniteField.isSquare_neg_one_iff (F := ZMod p)).mpr (by simpa [ZMod.card, hp])
  have hk2 : k ^ 2 = -1 := by rw [pow_two, ← hk]
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk2
  let L : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) :=
    { toFun := fun z => (z.1 + k * z.2, z.1 - k * z.2)
      invFun := fun z => ((z.1 + z.2) / 2, (z.1 - z.2) / (2 * k))
      left_inv := by
        intro z
        ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        intro z
        ext <;> dsimp <;> field_simp <;> ring }
  have hg (a : ZMod p) (ha : a ≠ 0) : G a ^ 2 = (p : ℂ) := by
    dsimp only [G]
    rw [pow_two, Finset.sum_mul_sum]
    simp_rw [← e.map_add_eq_mul]
    rw [← Fintype.sum_prod_type (fun z : ZMod p × ZMod p => e (a * z.1 ^ 2 + a * z.2 ^ 2))]
    calc
      _ = ∑ z : ZMod p × ZMod p, e ((a * z.1) * z.2) := by
        apply Fintype.sum_equiv L
        intro z
        dsimp [L]
        congr 1
        linear_combination a * z.2 ^ 2 * hk2
      _ = p := by
        rw [Fintype.sum_prod_type]
        simp_rw [hs, mul_eq_zero, ha, false_or]
        simp
  have hg0 : G 0 = (p : ℂ) := by simp [G, ZMod.card]
  have htotal : ∑ a : ZMod p, G a = (p : ℂ) := by
    simp only [G]
    rw [Finset.sum_comm]
    simp_rw [mul_comm _ (_ ^ 2), hs, pow_eq_zero_iff (by decide : 2 ≠ 0)]
    simp
  have hr : (Real.sqrt p : ℂ) ^ 2 = p := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  have hr0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < p by omega))).ne'
  by_contra! h
  have hneg (a : ZMod p) (ha : a ≠ 0) : G a = -(Real.sqrt p : ℂ) := by
    have he := hg a ha
    rw [← hr, sq_eq_sq_iff_eq_or_eq_neg] at he
    exact he.resolve_left (h a ha)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), hg0, add_eq_right] at htotal
  have hh : ∑ a ∈ Finset.univ.erase (0 : ZMod p), G a =
      ∑ _a ∈ Finset.univ.erase (0 : ZMod p), -(Real.sqrt p : ℂ) := by
    apply Finset.sum_congr rfl
    intro a ha
    exact hneg a (Finset.ne_of_mem_erase ha)
  rw [hh, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at htotal
  rcases htotal with hh | hh
  · have hc : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by simp [Finset.card_erase_of_mem, ZMod.card]
    rw [hc] at hh
    exact (by exact_mod_cast (show p - 1 ≠ 0 by omega) : ((p - 1 : ℕ) : ℂ) ≠ 0) hh
  · exact hr0 (neg_eq_zero.mp hh)

end OMA.P_mo_327864

open OMA.P_mo_327864

theorem OMA.solution : type_of% @OMA.S_mo_327864.main := by
  classical
  intro p hp hm n hn
  letI : Fact p.Prime := ⟨hp⟩
  let e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  obtain ⟨a, ha, hG⟩ := good p hm
  let f : Fin p ≃ ZMod p :=
    { toFun := fun i => (i.val : ZMod p)
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := by intro i; ext; exact ZMod.val_natCast_of_lt i.isLt
      right_inv := by intro x; exact ZMod.natCast_zmod_val x }
  have hpow (x : ZMod p) : e x ^ p = 1 := by
    rw [← e.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, e.map_zero_eq_one]
  have he : e 1 = Complex.exp (2 * Real.pi * Complex.I / p) := by
    simpa [e] using (ZMod.stdAddChar_coe (N := p) 1)
  have hf (i j : Fin p) : (Complex.exp (2 * Real.pi * Complex.I / p)) ^ (i.val * j.val) = e (f i * f j) := by
    rw [← he, ← e.map_nsmul_eq_pow, nsmul_eq_mul]
    push_cast
    simp [f]
  let A (i : Fin p) : Matrix (Fin n) (Fin n) ℂ := e (a * (f i) ^ 2) • 1
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i
    have hs (x : ZMod p) : star (e x) * e x = 1 := by
      change star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1
      rw [ZMod.stdAddChar_apply]
      change (starRingEnd ℂ) (ZMod.toCircle x : ℂ) * (ZMod.toCircle x : ℂ) = 1
      rw [← Complex.normSq_eq_conj_mul_self]
      simp
    have hs' (x : ZMod p) : e x * star (e x) = 1 := by rw [mul_comm, hs]
    simpa [A, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul] using
      (show (e (a * f i ^ 2) * star (e (a * f i ^ 2))) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 by rw [hs', one_smul])
  · intro i
    simp [A, smul_pow, hpow]
  · intro j
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
      have := Nat.le_of_dvd (by decide : 0 < 2) this
      have := hp.two_le
      omega
    let b := f j / (2 * a)
    have hcomplete (x : ZMod p) : x * f j + a * x ^ 2 = a * (x + b) ^ 2 + -(a * b ^ 2) := by
      dsimp [b]
      field_simp
      ring
    have hsum : ∑ i : Fin p, e (f i * f j + a * (f i) ^ 2) =
        (Real.sqrt p : ℂ) * e (-(a * b ^ 2)) := by
      rw [Fintype.sum_equiv f _ (fun x => e (x * f j + a * x ^ 2)) (by intro i; rfl)]
      simp_rw [hcomplete, e.map_add_eq_mul]
      rw [← Finset.sum_mul]
      congr 1
      exact (Fintype.sum_equiv (Equiv.addRight b) _ (fun x => e (a * x ^ 2)) (by intro x; rfl)).trans hG
    simp_rw [hf, A, smul_smul, ← e.map_add_eq_mul, ← Finset.sum_smul, hsum]
    have hr : (Real.sqrt p : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
    rw [← Complex.coe_smul, smul_smul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul, smul_pow, one_pow, hpow, one_smul]
