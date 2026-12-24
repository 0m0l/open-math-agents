import OMAStatements.S_mo_319539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319539.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Snake lemma: unique n-divisibility of ker(π)
    intro P Q _ _ π n hdiv hinj hsurj
    constructor
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      have hsub : n • (x₁ - x₂) = 0 := by
        rw [smul_sub, show n • x₁ = n • x₂ from congrArg Subtype.val heq, sub_self]
      have hpi : π (x₁ - x₂) = 0 := by
        rw [map_sub, hx₁, hx₂, sub_self]
      exact Subtype.ext (sub_eq_zero.mp (hinj (x₁ - x₂) hsub hpi))
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hdiv x
      have hnq : n • π y = 0 := by rw [← map_nsmul, hy, hx]
      obtain ⟨z, hnz, hpi_z⟩ := hsurj (π y) hnq
      refine ⟨⟨y - z, ?_⟩, Subtype.ext ?_⟩
      · simp only [AddMonoidHom.mem_ker, map_sub, hpi_z, sub_self]
      · simp only [smul_sub, hy, hnz, sub_zero]
  · -- 2. Derivative of X^n - 1 at 1 in char p
    intro k _ p n _
    have hderiv : (Polynomial.X ^ n - 1 : Polynomial k).derivative.eval 1 = (n : k) := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    rw [hderiv]
    exact ⟨fun hd ↦ (CharP.cast_eq_zero_iff k p n).mpr hd,
      fun hnd h0 ↦ hnd ((CharP.cast_eq_zero_iff k p n).mp h0)⟩
  · -- 3. Coprime n bijective vs p not injective on nonzero p-torsion
    intro G _ p hpt
    refine ⟨fun n hcop ↦ ?_, fun ⟨x, hx⟩ hinj ↦ ?_⟩
    · have hbez := Nat.gcd_eq_gcd_ab p n
      rw [hcop.gcd_eq_one] at hbez
      let u := Nat.gcdA p n
      let v := Nat.gcdB p n
      have hinv : ∀ x : G, n • (v • x) = x ∧ v • (n • x) = x := fun x ↦ by
        have h1 : (p : ℤ) • x = 0 := by simpa [natCast_zsmul] using hpt x
        have hcalc : (v * (n : ℤ)) • x = x := by
          have hlin : (v * (n : ℤ)) • x = (1 - u * (p : ℤ)) • x := by
            congr 1; simp only [Nat.cast_one] at hbez; dsimp only [u, v]; linarith
          rw [hlin, sub_zsmul, one_zsmul, mul_zsmul, h1, zsmul_zero]; simp
        exact ⟨by rw [← natCast_zsmul, ← mul_zsmul, mul_comm]; exact hcalc,
               by rw [← natCast_zsmul, ← mul_zsmul]; exact hcalc⟩
      exact ⟨fun x y hxy ↦ by
          have := congrArg (v • ·) hxy
          simpa [(hinv x).2, (hinv y).2] using this,
        fun y ↦ ⟨v • y, (hinv y).1⟩⟩
    · have h0 : p • x = p • (0 : G) := by rw [hpt x, smul_zero]
      exact hx (hinj h0)
  · -- 4. Bijective multiplication by n implies trivial K[n] and K / nK = 0
    intro K _ n ⟨hinj, hsurj⟩
    refine ⟨fun x hx ↦ hinj (by simpa using hx), ⟨fun q₁ q₂ ↦ ?_⟩⟩
    have hz : ∀ q : K ⧸ (n • AddMonoidHom.id K).range, q = 0 := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      obtain ⟨y, hy⟩ := hsurj x
      exact (QuotientAddGroup.eq_zero_iff x).mpr ⟨y, by simpa using hy⟩
    rw [hz q₁, hz q₂]
