import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3
import Mathlib

/-! Rational level-five moduli from a Galois-stable subgroup of order five.

The polynomial elimination and two symmetric-polynomial identities come from
*Fermat's Last Theorem in Lean 4*, Copyright 2026 Anthropic, PBC, under the
Apache License, Version 2.0. The source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` are
`P2M/Sol/S_ModularCurve_exists_hauptmodulFive_of_kernelQuadratic.lean` and
`P2M/Sol/S_WeierstrassCurve_exists_hauptmodulFive_of_not_modRepIsIrreducible.lean`.
This adaptation by @minimumnz derives the kernel quadratic directly from the
registered Galois-stable subgroup and the affine doubling law.

Upstream notice: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/NOTICE
Upstream license: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/LICENSE
-/

namespace OMA.LevelFiveKernel

theorem fiveKernel_clearedMembership (A B p q : ℚ)
    (hg3 : 2*A*p - 4*B - p^3 + 6*p*q = 0)
    (hg4 : A^2 - 2*A*q + 4*B*p - p^2*q + 5*q^2 = 0) :
    ((8*B - 5*p^3 + 28*p*q)^2
        + 10*(8*B - 5*p^3 + 28*p*q)*(p^3 - 4*p*q)
        + 5*(p^3 - 4*p*q)^2)^3 * (-16*(4*A^3 + 27*B^2))
      = (-48*A)^3 * (8*B - 5*p^3 + 28*p*q) * (p^3 - 4*p*q)^5 := by
  linear_combination
    (20480*p^19*q - 20480*A^2*p^17 + 81920*A*p^17*q - 81920*B*p^18 - 872448*p^17*q^2 +
      933888*A^2*p^15*q - 163840*A*B*p^16 - 3039232*A*p^15*q^2 + 2310144*B*p^16*q +
      14974976*p^15*q^3 + 442368*A^2*B*p^14 - 16220160*A^2*p^13*q^2 + 1933312*A*B*p^14*q +
      43204608*A*p^13*q^3 - 375808*B^2*p^15 - 25640960*B*p^14*q^2 - 136101888*p^13*q^4 -
      13762560*A^2*B*p^12*q + 136314880*A^2*p^11*q^3 - 96256*A*B^2*p^13 +
      5570560*A*B*p^12*q^2 - 307429376*A*p^11*q^4 + 5752832*B^2*p^13*q +
      136445952*B*p^12*q^3 + 712376320*p^11*q^5 - 2457600*A^2*B^2*p^11 +
      149422080*A^2*B*p^10*q^2 - 589824000*A^2*p^9*q^4 + 4186112*A*B^2*p^11*q -
      178454528*A*B*p^10*q^3 + 1165885440*A*p^9*q^5 - 479232*B^3*p^12 -
      28401664*B^2*p^11*q^2 - 310575104*B*p^10*q^4 - 2155479040*p^9*q^6 +
      39321600*A^2*B^2*p^9*q - 723517440*A^2*B*p^8*q^3 + 1258291200*A^2*p^7*q^5 -
      573440*A*B^3*p^10 - 35258368*A*B^2*p^9*q^2 + 973602816*A*B*p^8*q^4 -
      2246574080*A*p^7*q^6 + 11730944*B^3*p^10*q + 14811136*B^2*p^9*q^3 - 47972352*B*p^8*q^5 +
      3499622400*p^7*q^7 - 188743680*A^2*B^2*p^7*q^2 + 1572864000*A^2*B*p^6*q^4 -
      1048576000*A^2*p^5*q^6 + 20643840*A*B^3*p^8*q + 44826624*A*B^2*p^7*q^3 -
      2132803584*A*B*p^6*q^5 + 1730150400*A*p^5*q^7 + 360448*B^4*p^9 - 94437376*B^3*p^8*q^2 +
      386138112*B^2*p^7*q^4 + 1347420160*B*p^6*q^6 - 2359296000*p^5*q^8 +
      31457280*A^2*B^3*p^6*q + 251658240*A^2*B^2*p^5*q^3 - 1258291200*A^2*B*p^4*q^5 +
      3014656*A*B^4*p^7 - 218890240*A*B^3*p^6*q^2 + 346030080*A*B^2*p^5*q^4 +
      1677721600*A*B*p^4*q^6 + 12386304*B^4*p^7*q + 416022528*B^3*p^6*q^3 -
      1576009728*B^2*p^5*q^5 - 1572864000*B*p^4*q^7 + 7864320*A^2*B^4*p^5 -
      251658240*A^2*B^3*p^4*q^2 - 43384832*A*B^4*p^5*q + 854589440*A*B^3*p^4*q^3 -
      723517440*A*B^2*p^3*q^5 + 5898240*B^5*p^6 - 123600896*B^4*p^5*q^2 -
      1211105280*B^3*p^4*q^4 + 1939865600*B^2*p^3*q^6 - 62914560*A^2*B^4*p^3*q +
      335544320*A^2*B^3*p^2*q^3 - 262144*A*B^5*p^4 + 163053568*A*B^4*p^3*q^2 -
      964689920*A*B^3*p^2*q^4 - 60817408*B^5*p^4*q + 236453888*B^4*p^3*q^3 +
      1363148800*B^3*p^2*q^5 - 13631488*A*B^5*p^2*q - 56623104*A*B^4*p*q^3 - 1835008*B^6*p^3 +
      140509184*B^5*p^2*q^2 - 304087040*B^4*p*q^4 - 50331648*A^2*B^5*q - 2621440*A*B^6*p +
      96468992*A*B^5*q^2 - 22544384*B^6*p*q - 293601280*B^5*q^3 + 28311552*B^7) * hg3 +
    (-20480*p^20 + 892928*p^18*q + 688128*B*p^17 - 15745024*p^16*q^2 - 16547840*B*p^15*q +
      147226624*p^14*q^3 - 495616*B^2*p^14 + 155975680*B*p^13*q^2 - 792854528*p^12*q^4 -
      9355264*B^2*p^12*q - 717881344*B*p^11*q^3 + 2465464320*p^10*q^5 - 8683520*B^3*p^11 +
      243531776*B^2*p^10*q^2 + 1607467008*B*p^9*q^4 - 4105175040*p^8*q^6 +
      147456000*B^3*p^9*q - 1599602688*B^2*p^8*q^3 - 1396703232*B*p^7*q^5 +
      2831155200*p^6*q^7 + 1835008*B^4*p^8 - 757596160*B^3*p^7*q^2 + 4089446400*B^2*p^6*q^4 +
      102498304*B^4*p^6*q + 1142947840*B^3*p^5*q^3 - 3586129920*B^2*p^4*q^5 +
      31981568*B^5*p^5 - 955252736*B^4*p^4*q^2 - 83886080*B^3*p^3*q^4 - 274726912*B^5*p^3*q +
      1455423488*B^4*p^2*q^3 + 5242880*B^6*p^2 + 109051904*B^5*p*q^2 - 16777216*A*B^6 -
      234881024*B^6*q) * hg4

theorem hauptmodulFive_of_clearedMembership {N D W C u : ℚ} (hD : D ≠ 0) (hN : N = u * D)
    (key : (N^2 + 10*N*D + 5*D^2)^3 * W = C * N * D^5) :
    (u^2 + 10*u + 5)^3 * W = C * u := by
  apply mul_left_cancel₀ (pow_ne_zero 6 hD)
  calc D^6 * ((u^2 + 10*u + 5)^3 * W)
      = ((u * D)^2 + 10*(u * D)*D + 5*D^2)^3 * W := by ring
    _ = (N^2 + 10*N*D + 5*D^2)^3 * W := by rw [← hN]
    _ = C * N * D^5 := key
    _ = C * (u * D) * D^5 := by rw [hN]
    _ = D^6 * (C * u) := by ring

theorem eq_zero_and_eq_zero_of_sq_add_sq_eq_zero {a b : ℚ} (h : a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  by_contra hcon
  rw [not_and_or] at hcon
  have hpos : (0 : ℚ) < a ^ 2 + b ^ 2 := by
    rcases hcon with ha | hb
    · exact add_pos_of_pos_of_nonneg
        (lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a)
        (lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb)))
  exact absurd h (ne_of_gt hpos)

theorem p_ne_zero_of_duplicationClosed {A B p q : ℚ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hg3 : 2 * A * p - 4 * B - p ^ 3 + 6 * p * q = 0)
    (hg4 : A ^ 2 - 2 * A * q + 4 * B * p - p ^ 2 * q + 5 * q ^ 2 = 0) :
    p ≠ 0 := by
  intro hp0
  apply hΔ
  subst hp0
  have hB : B = 0 := by linear_combination (-1 / 4 : ℚ) * hg3
  subst hB
  have hsq : (A - q) ^ 2 + (2 * q) ^ 2 = 0 := by linear_combination hg4
  obtain ⟨hAq, hq⟩ := eq_zero_and_eq_zero_of_sq_add_sq_eq_zero hsq
  have hq0 : q = 0 := by linear_combination (1 / 2 : ℚ) * hq
  have hA0 : A = 0 := by linear_combination hAq + hq0
  rw [hA0]
  ring

theorem exists_hauptmodulFive_of_kernelQuadratic (A B p q : ℚ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hsep : p ^ 2 - 4 * q ≠ 0)
    (hg3 : 2 * A * p - 4 * B - p ^ 3 + 6 * p * q = 0)
    (hg4 : A ^ 2 - 2 * A * q + 4 * B * p - p ^ 2 * q + 5 * q ^ 2 = 0) :
    ∃ v : ℚ, v ≠ 0 ∧
      (v ^ 2 + 10 * v + 5) ^ 3 * (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = (-48 * A) ^ 3 * v := by
  have hp : p ≠ 0 := p_ne_zero_of_duplicationClosed hΔ hg3 hg4

  have hD : p^3 - 4*p*q ≠ 0 := by
    have hfac : p^3 - 4*p*q = p * (p^2 - 4*q) := by ring
    rw [hfac]
    exact mul_ne_zero hp hsep

  have mem :
      (((8*B - 5*p^3 + 28*p*q) / (p^3 - 4*p*q))^2
          + 10*((8*B - 5*p^3 + 28*p*q) / (p^3 - 4*p*q)) + 5)^3 * (-16*(4*A^3 + 27*B^2))
        = (-48*A)^3 * ((8*B - 5*p^3 + 28*p*q) / (p^3 - 4*p*q)) :=
    hauptmodulFive_of_clearedMembership hD
      (div_mul_cancel₀ (8*B - 5*p^3 + 28*p*q) hD).symm
      (fiveKernel_clearedMembership A B p q hg3 hg4)

  refine ⟨(8*B - 5*p^3 + 28*p*q) / (p^3 - 4*p*q), ?_, mem⟩
  intro hu0
  apply hΔ
  have h0 : ((0:ℚ)^2 + 10*0 + 5)^3 * (-16*(4*A^3 + 27*B^2)) = (-48*A)^3 * 0 := by
    rw [← hu0]; exact mem
  linear_combination (-1/2000 : ℚ) * h0


theorem map_add_eq_and_map_mul_eq_of_mem_pair {K : Type*} [CommRing K] (f : K →+* K)
    (hinj : Function.Injective f) {a b : K} (hab : a ≠ b)
    (ha : f a = a ∨ f a = b) (hb : f b = a ∨ f b = b) :
    f (a + b) = a + b ∧ f (a * b) = a * b := by
  have hfab : f a ≠ f b := fun h => hab (hinj h)
  rcases ha with ha | ha
  · have hb' : f b = b := by
      rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hfab
      · exact hb
    rw [map_add, map_mul, ha, hb']
    exact ⟨rfl, rfl⟩
  · have hb' : f b = a := by
      rcases hb with hb | hb
      · exact hb
      · exact absurd (ha.trans hb.symm) hfab
    rw [map_add, map_mul, ha, hb']
    exact ⟨add_comm b a, mul_comm b a⟩

theorem duplicationClosed_of_swapped {F : Type*} [Field F] (A B X₁ X₂ : F) (hne : X₁ ≠ X₂)
    (hD₁ : X₂ * (4 * X₁ ^ 3 + 4 * A * X₁ + 4 * B) = X₁ ^ 4 - 2 * A * X₁ ^ 2 - 8 * B * X₁ + A ^ 2)
    (hD₂ : X₁ * (4 * X₂ ^ 3 + 4 * A * X₂ + 4 * B) = X₂ ^ 4 - 2 * A * X₂ ^ 2 - 8 * B * X₂ + A ^ 2) :
    (2 * A * (-(X₁ + X₂)) - 4 * B - (-(X₁ + X₂)) ^ 3
        + 6 * (-(X₁ + X₂)) * (X₁ * X₂) = 0) ∧
    (A ^ 2 - 2 * A * (X₁ * X₂) + 4 * B * (-(X₁ + X₂))
        - (-(X₁ + X₂)) ^ 2 * (X₁ * X₂) + 5 * (X₁ * X₂) ^ 2 = 0) := by

  have e₁ : (2 * A * (-(X₁ + X₂)) - 4 * B - (-(X₁ + X₂)) ^ 3
        + 6 * (-(X₁ + X₂)) * (X₁ * X₂)) * X₁
      + (A ^ 2 - 2 * A * (X₁ * X₂) + 4 * B * (-(X₁ + X₂))
          - (-(X₁ + X₂)) ^ 2 * (X₁ * X₂) + 5 * (X₁ * X₂) ^ 2) = 0 := by
    linear_combination (-1 : F) * hD₁
  have e₂ : (2 * A * (-(X₁ + X₂)) - 4 * B - (-(X₁ + X₂)) ^ 3
        + 6 * (-(X₁ + X₂)) * (X₁ * X₂)) * X₂
      + (A ^ 2 - 2 * A * (X₁ * X₂) + 4 * B * (-(X₁ + X₂))
          - (-(X₁ + X₂)) ^ 2 * (X₁ * X₂) + 5 * (X₁ * X₂) ^ 2) = 0 := by
    linear_combination (-1 : F) * hD₂
  have h₃ : (2 * A * (-(X₁ + X₂)) - 4 * B - (-(X₁ + X₂)) ^ 3
      + 6 * (-(X₁ + X₂)) * (X₁ * X₂)) * (X₁ - X₂) = 0 := by
    linear_combination e₁ - e₂
  have hg₃ : 2 * A * (-(X₁ + X₂)) - 4 * B - (-(X₁ + X₂)) ^ 3
      + 6 * (-(X₁ + X₂)) * (X₁ * X₂) = 0 := by
    rcases mul_eq_zero.mp h₃ with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hne
  refine ⟨hg₃, ?_⟩
  linear_combination e₁ - X₁ * hg₃

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev shortCurve (a b : ℚ) : Affine ℚ := ⟨0, 0, 0, a, b⟩

/-- Clear denominators in the ordinary tangent formula at a point whose double is finite. -/
private theorem double_abscissa {K : Type*} [Field K] [DecidableEq K]
    (W : Affine K) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    {x y u v : K} {h : W.Nonsingular x y} {k : W.Nonsingular u v}
    (hD : (2 : ℕ) • (Point.some x y h) = Point.some u v k) :
    u * (4*x^3 + 4*W.a₄*x + 4*W.a₆) = x^4 - 2*W.a₄*x^2 - 8*W.a₆*x + W.a₄^2 := by
  have hn : y ≠ W.negY x y := by
    intro hy
    apply Point.some_ne_zero k
    rw [← hD, two_nsmul, Point.add_self_of_Y_eq hy]
  have den : 2*y ≠ 0 := by
    intro e
    apply hn
    simp only [Affine.negY, h1, h3, zero_mul, sub_zero]
    linear_combination e
  have eq : y^2 = x^3 + W.a₄*x + W.a₆ := by
    simpa [Affine.equation_iff, h1, h2, h3] using h.1
  rw [two_nsmul, Point.add_self_of_Y_ne hn, Point.some.injEq] at hD
  have hx : ((3*x^2 + W.a₄)/(2*y))^2 - x - x = u := by
    simpa [Affine.addX, Affine.slope_of_Y_ne rfl hn, h1, h2, h3, Affine.negY, two_mul] using hD.1
  calc
    u * (4*x^3 + 4*W.a₄*x + 4*W.a₆) = u * (2*y)^2 := by linear_combination -4*u*eq
    _ = (3*x^2 + W.a₄)^2 - 2*x*(2*y)^2 := by
      rw [←hx, sub_mul, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 den)]
      ring
    _ = _ := by linear_combination -8*x*eq

private theorem kernel_quadratic (A B : ℚ) [(shortCurve A B).IsElliptic]
    (H : AddSubgroup (shortCurve A B).galoisRepresentation.V) (size : Nat.card H = 5)
    (stable : ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H,
      (shortCurve A B).galoisRepresentation.ρ σ x ∈ H) :
    ∃ p q : ℚ, p^2 - 4*q ≠ 0 ∧ 2*A*p - 4*B - p^3 + 6*p*q = 0 ∧
      A^2 - 2*A*q + 4*B*p - p^2*q + 5*q^2 = 0 := by
  classical
  let W := shortCurve A B
  let K := AlgebraicClosure ℚ
  have : IsAlgClosure ℚ K := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ K := IsAlgClosure.normal ℚ K
  let _ : Algebra.IsSeparable ℚ K := inferInstanceAs (@Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ))
  let _ : IsGalois ℚ K := ⟨⟩
  let V : Affine K := W⁄K
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have cyclic : IsAddCyclic H := isAddCyclic_of_prime_card size
  let g : ZMod 5 ≃+ H := zmodAddEquivOfGenerator cyclic.exists_generator.choose_spec size
  let f : ZMod 5 →+ V.Point := H.subtype.comp g.toAddMonoidHom
  have inj : Function.Injective f := Subtype.val_injective.comp g.injective
  have orb (σ : Field.absoluteGaloisGroup ℚ) (i : ZMod 5) :
      ∃ k : ZMod 5, Point.map (W' := W) σ.toAlgHom (f i) = f k := by
    obtain ⟨k, hk⟩ := g.surjective ⟨_, stable σ (f i) (g i).2⟩
    exact ⟨k, (congrArg Subtype.val hk).symm⟩
  rcases hP : f 1 with _ | ⟨x,y,hx⟩
  · exact (one_ne_zero (inj (hP.trans f.map_zero.symm))).elim
  rcases hQ : f 2 with _ | ⟨z,w,hz⟩
  · exact (show (2 : ZMod 5) ≠ 0 by decide) (inj (hQ.trans f.map_zero.symm)) |>.elim
  have dup1 : (2 : ℕ) • Point.some x y hx = Point.some z w hz := by
    rw [← hP, ← hQ, ← map_nsmul]; rfl
  have dup2 : (2 : ℕ) • Point.some z w hz = -Point.some x y hx := by
    rw [← hP, ← hQ, ← map_nsmul, ← map_neg]; rfl
  have diff : x ≠ z := by
    intro he
    rcases Point.X_eq_iff.mp he with a | a
    · rw [←hP, ←hQ] at a
      exact (show (1 : ZMod 5) ≠ 2 by decide) (inj a)
    · rw [←hP, ←hQ, ←map_neg] at a
      exact (show (1 : ZMod 5) ≠ -2 by decide) (inj a)
  have xs {u v : K} {h : V.Nonsingular u v} (hu : ∃ i, Point.some u v h = f i) :
      u = x ∨ u = z := by
    obtain ⟨i, hi⟩ := hu
    have cases5 : ∀ c : ZMod 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = -1 ∨ c = -2 := by decide
    rcases cases5 i with rfl | rfl | rfl | rfl | rfl
    · exact (Point.some_ne_zero _ (hi.trans f.map_zero)).elim
    · rw [hP] at hi; exact Or.inl (Point.some.inj hi).1
    · rw [hQ] at hi; exact Or.inr (Point.some.inj hi).1
    · rw [map_neg, hP, Point.neg_some] at hi; exact Or.inl (Point.some.inj hi).1
    · rw [map_neg, hQ, Point.neg_some] at hi; exact Or.inr (Point.some.inj hi).1
  have fix (σ : K ≃ₐ[ℚ] K) : σ (x+z) = x+z ∧ σ (x*z) = x*z := by
    have o1 := orb σ 1
    have o2 := orb σ 2
    rw [hP, Point.map_some] at o1
    rw [hQ, Point.map_some] at o2
    exact map_add_eq_and_map_mul_eq_of_mem_pair (σ : K →+* K) σ.injective diff (xs o1) (xs o2)
  obtain ⟨s, hs⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x+z)).mpr fun σ ↦ (fix σ).1
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x*z)).mpr fun σ ↦ (fix σ).2
  have hv1 : V.a₁ = 0 := by simp [V, W, shortCurve, WeierstrassCurve.baseChange]
  have hv2 : V.a₂ = 0 := by simp [V, W, shortCurve, WeierstrassCurve.baseChange]
  have hv3 : V.a₃ = 0 := by simp [V, W, shortCurve, WeierstrassCurve.baseChange]
  have hv4 : V.a₄ = algebraMap ℚ K A := by rfl
  have hv6 : V.a₆ = algebraMap ℚ K B := by rfl
  have d1 := double_abscissa V hv1 hv2 hv3 dup1
  rw [Point.neg_some] at dup2
  have d2 := double_abscissa V hv1 hv2 hv3 dup2
  obtain ⟨eq1, eq2⟩ := duplicationClosed_of_swapped V.a₄ V.a₆ x z diff d1 d2
  have dsep : (-(x+z))^2 - 4*(x*z) ≠ 0 := by
    convert pow_ne_zero 2 (sub_ne_zero.mpr diff) using 1
    ring
  refine ⟨-s, q, ?_, ?_, ?_⟩
  · intro bad
    apply dsep
    simpa only [map_sub, map_mul, map_neg, map_pow, map_ofNat, map_zero, hs, hq] using congrArg (algebraMap ℚ K) bad
  · apply (algebraMap ℚ K).injective
    simpa only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_zero, hs, hq, hv4, hv6] using eq1
  · apply (algebraMap ℚ K).injective
    simpa only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, map_zero, hs, hq, hv4, hv6] using eq2

end OMA.LevelFiveKernel

open WeierstrassCurve WeierstrassCurve.Affine OMA.LevelFiveKernel

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H3 := by
  intro A B W _ h
  obtain ⟨H, hc, hs⟩ := h
  obtain ⟨p, q, hsep, e1, e2⟩ := kernel_quadratic (A : ℚ) (B : ℚ) H hc hs
  have hdisc : W.Δ = -16*(4*(A : ℚ)^3+27*(B : ℚ)^2) := by
    change (shortCurve A B).Δ = _
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hc4 : W.c₄ = -48*(A : ℚ) := by
    change (shortCurve A B).c₄ = _
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hn : 4*(A : ℚ)^3+27*(B : ℚ)^2 ≠ 0 := by
    intro bad
    exact W.isUnit_Δ.ne_zero (by rw [hdisc, bad, mul_zero])
  obtain ⟨v, hv, eq⟩ := exists_hauptmodulFive_of_kernelQuadratic _ _ p q hn hsep e1 e2
  refine ⟨v, hv, ?_⟩
  rw [← hdisc, ← hc4] at eq
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  field_simp [hv, W.isUnit_Δ.ne_zero]
  linear_combination eq
