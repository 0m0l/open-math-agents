import OMAStatements.S_mo_383379

/-!
# Prime pairs on affine conics

For a quadratic equation in integral coordinates we complete the square twice.
The resulting map is injective away from zero discriminant. Negative
discriminant bounds both coordinates. A nonzero square discriminant gives
a divisor pair of a fixed integer. If that integer is zero the original
polynomial factors over the rationals. Thus only parabolas and nonsquare
indefinite conics remain.

Source: https://mathoverflow.net/questions/383379
Formalization: @manolosake.
-/

namespace OMA.R_mo_383379_R1

open OMA.S_mo_383379 (quadratic)

private theorem coordinates_injective {a b d D L : ℤ} (ha : a ≠ 0) (hD : D ≠ 0) :
    Function.Injective (fun p : ℤ × ℤ => (2*a*p.1 + b*p.2 + d, D*p.2 + L)) := by
  intro p q h
  have hv := congrArg Prod.snd h
  change D*p.2 + L = D*q.2 + L at hv
  have hy := mul_left_cancel₀ hD (add_right_cancel hv)
  have hu := congrArg Prod.fst h
  change 2*a*p.1 + b*p.2 + d = 2*a*q.1 + b*q.2 + d at hu
  rw [hy] at hu
  exact Prod.ext (mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) ha)
    (add_right_cancel (add_right_cancel hu))) hy

private theorem norm_identity {a b c d e f : ℤ} {p : ℤ × ℤ}
    (h : p ∈ {p : ℤ × ℤ | a*p.1^2 + b*p.1*p.2 + c*p.2^2 + d*p.1 + e*p.2 + f = 0}) :
    let D := b^2 - 4*a*c
    let L := b*d - 2*a*e
    let z := (2*a*p.1 + b*p.2 + d, D*p.2 + L)
    z.2^2 - D*z.1^2 = L^2 - D*(d^2 - 4*a*f) := by
  change a*p.1^2 + b*p.1*p.2 + c*p.2^2 + d*p.1 + e*p.2 + f = 0 at h
  dsimp
  linear_combination (-4*a*(b^2-4*a*c)) * h

private theorem finite_of_box {α : Type*} (S : Set α) (w : α → ℤ × ℤ)
    (hw : Function.Injective w) (B : ℤ)
    (hb : ∀ p ∈ S, |(w p).1| ≤ B ∧ |(w p).2| ≤ B) : S.Finite := by
  apply Set.Finite.of_finite_image (f := w) _ hw.injOn
  apply ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨abs_le.mp (hb p hp).1, abs_le.mp (hb p hp).2⟩

private theorem abs_le_int_sq (z : ℤ) : |z| ≤ z^2 := by
  rcases lt_trichotomy z 0 with hn | hz | hp
  · rw [abs_of_neg hn]
    nlinarith [mul_nonneg (show 0 ≤ -z-1 by omega) (show 0 ≤ -z by omega)]
  · simp [hz]
  · rw [abs_of_pos hp]
    nlinarith [mul_nonneg (show 0 ≤ z-1 by omega) hp.le]

/-- Every negative-discriminant conic with nonzero leading coefficient has
only finitely many integral points. -/
theorem finite_of_negative {a b c d e f : ℤ} (ha : a ≠ 0)
    (hD : (b^2 - 4*a*c) < 0) : {p : ℤ × ℤ | a*p.1^2 + b*p.1*p.2 + c*p.2^2 + d*p.1 + e*p.2 + f = 0}.Finite := by
  let D := b^2 - 4*a*c
  let L := b*d - 2*a*e
  let K := L^2 - D*(d^2 - 4*a*f)
  let w (p : ℤ × ℤ) := (2*a*p.1 + b*p.2 + d, D*p.2 + L)
  apply finite_of_box _ w (coordinates_injective ha hD.ne) K
  intro p hp
  have h : (w p).2^2 - D*(w p).1^2 = K := norm_identity hp
  have hD' : D < 0 := hD
  have hx : (w p).1^2 ≤ K := by
    nlinarith [mul_nonneg (show 0 ≤ -D-1 by omega) (sq_nonneg (w p).1), sq_nonneg (w p).2]
  have hy : (w p).2^2 ≤ K := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hD'.le (sq_nonneg (w p).1)]
  exact ⟨(abs_le_int_sq _).trans hx, (abs_le_int_sq _).trans hy⟩

private theorem factors_injective {s : ℤ} (hs : s ≠ 0) : Function.Injective (fun z : ℤ × ℤ => (z.2 - s*z.1, z.2 + s*z.1)) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change p.2 - s*p.1 = q.2 - s*q.1 at h₁
  change p.2 + s*p.1 = q.2 + s*q.1 at h₂
  exact Prod.ext (mul_left_cancel₀ hs (by omega : s*p.1 = s*q.1)) (by omega)

private theorem bound_divisor {u k : ℤ} (hd : u ∣ k) (hk : k ≠ 0) : |u| ≤ |k| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd hk

/-- For split discriminant and nonzero norm constant, the linear factors
are divisors of the constant. -/
theorem finite_of_split_norm {a b c d e f s : ℤ} (ha : a ≠ 0) (hs : s ≠ 0)
    (hD : (b^2 - 4*a*c) = s^2)
    (hK : (b*d-2*a*e)^2 - (b^2 - 4*a*c)*(d^2-4*a*f) ≠ 0) :
    {p : ℤ × ℤ | a*p.1^2 + b*p.1*p.2 + c*p.2^2 + d*p.1 + e*p.2 + f = 0}.Finite := by
  let D := b^2 - 4*a*c
  let L := b*d - 2*a*e
  let K := L^2 - D*(d^2 - 4*a*f)
  let w (p : ℤ × ℤ) := (2*a*p.1 + b*p.2 + d, D*p.2 + L)
  have hD0 : D ≠ 0 := hD.trans_ne (pow_ne_zero 2 hs)
  let F (z : ℤ × ℤ) := (z.2 - s*z.1, z.2 + s*z.1)
  apply finite_of_box _ (F ∘ w) ((factors_injective hs).comp (coordinates_injective ha hD0)) |K|
  intro p hp
  have h : (w p).2^2 - D*(w p).1^2 = K := norm_identity hp
  have hD' : D = s^2 := hD
  rw [hD'] at h
  have hf : (F (w p)).1 * (F (w p)).2 = K := by
    dsimp [F]; nlinarith [h]
  exact ⟨bound_divisor ⟨_, hf.symm⟩ hK, bound_divisor ⟨_, hf.symm.trans (mul_comm _ _)⟩ hK⟩

private theorem affineLine_not_unit {m n r : ℚ} (hm : m ≠ 0) :
    ¬ IsUnit (MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C n * MvPolynomial.X 1 + MvPolynomial.C r : MvPolynomial (Fin 2) ℚ) := by
  intro h
  have hu := h.map (MvPolynomial.eval ![-r/m, 0])
  have hz : MvPolynomial.eval ![-r/m, 0] (MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C n * MvPolynomial.X 1 + MvPolynomial.C r : MvPolynomial (Fin 2) ℚ) = 0 := by
    simp
    field_simp [hm]
    ring
  exact not_isUnit_zero (hz ▸ hu)

/-- When the discriminant splits and the norm constant vanishes, the two
affine factors each have nonzero x-coefficient and hence are nonunits. -/
theorem norm_ne_zero_of_irreducible {a b c d e f s : ℤ} (ha : a ≠ 0) (hs : s ≠ 0)
    (hd : (b^2 - 4*a*c) = s^2) (hi : Irreducible (quadratic a b c d e f)) :
    (b*d-2*a*e)^2 - (b^2 - 4*a*c)*(d^2-4*a*f) ≠ 0 := by
  intro hk
  let D : ℚ := ((b^2 - 4*a*c) : ℤ)
  let L : ℚ := ((b*d-2*a*e : ℤ) : ℚ)
  have hD : D = (b:ℚ)^2 - 4*a*c := by simp [D]
  have hL : L = (b:ℚ)*d - 2*a*e := by simp [L]
  have hS : D = (s:ℚ)^2 := by dsimp [D]; exact_mod_cast hd
  have hK : L^2 - D*((d:ℚ)^2 - 4*a*f) = 0 := by dsimp [D,L]; exact_mod_cast hk
  have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hsQ : (s:ℚ) ≠ 0 := by exact_mod_cast hs
  have hD0 : D ≠ 0 := hS.trans_ne (pow_ne_zero 2 hsQ)
  have hscale : -(4*(a:ℚ)*D) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) haQ) hD0)
  let t : ℚ := (-(4*(a:ℚ)*D))⁻¹
  let line (m n r : ℚ) : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C n * MvPolynomial.X 1 + MvPolynomial.C r
  let P := line (-(2*(a:ℚ)*s)) (D-(s:ℚ)*b) (L-(s:ℚ)*d)
  let Q := line (2*(a:ℚ)*s) (D+(s:ℚ)*b) (L+(s:ℚ)*d)
  have hn (x y : ℚ) :
      (-(2*(a:ℚ)*s)*x + (D-(s:ℚ)*b)*y + (L-(s:ℚ)*d)) *
        (2*(a:ℚ)*s*x + (D+(s:ℚ)*b)*y + (L+(s:ℚ)*d)) =
        -(4*(a:ℚ)*D)*((a:ℚ)*x^2 + b*x*y + c*y^2 + d*x + e*y + f) := by
    calc
      _ = (D*y+L)^2 - (s:ℚ)^2*(2*(a:ℚ)*x+b*y+d)^2 := by ring
      _ = (L^2 - D*((d:ℚ)^2 - 4*a*f)) -
           4*(a:ℚ)*D*((a:ℚ)*x^2 + b*x*y + c*y^2 + d*x + e*y + f) := by
        rw [← hS, hD, hL]
        ring
      _ = _ := by rw [hK]; ring
  have hf : quadratic a b c d e f = P * (MvPolynomial.C t * Q) := by
    apply MvPolynomial.funext
    intro w
    simp only [quadratic, P, Q, line, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    rw [mul_left_comm _ t, hn, ← mul_assoc]
    rw [show t * (-(4*(a:ℚ)*D)) = 1 from inv_mul_cancel₀ hscale, one_mul]
  have hm : 2*(a:ℚ)*s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) haQ) hsQ
  rcases hi.isUnit_or_isUnit hf with h | h
  · exact affineLine_not_unit (neg_ne_zero.mpr hm) h
  · exact affineLine_not_unit hm (isUnit_of_mul_isUnit_right h)

private theorem finite_primePairs_of_integerPoints {a b c d e f : ℤ}
    (h : {p : ℤ × ℤ | a*p.1^2 + b*p.1*p.2 + c*p.2^2 + d*p.1 + e*p.2 + f = 0}.Finite) : {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧
      a*(p.1:ℤ)^2 + b*p.1*p.2 + c*(p.2:ℤ)^2 + d*p.1 + e*p.2 + f = 0}.Finite := by
  let castPair (p : ℕ × ℕ) : ℤ × ℤ := (p.1, p.2)
  have hinj : Function.Injective castPair := by
    intro p q h
    have hx : (p.1 : ℤ) = q.1 := congrArg Prod.fst h
    have hy : (p.2 : ℤ) = q.2 := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
  apply Set.Finite.of_finite_image (f := castPair) _ hinj.injOn
  apply h.subset
  rintro _ ⟨p, hp, rfl⟩
  exact hp.2.2

/-- The remaining parabolic case. -/
def H1 : Prop := ∀ a b c d e f : ℤ, a ≠ 0 → c ≠ 0 →
  Irreducible (quadratic a b c d e f) → (b^2 - 4*a*c) = 0 → {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧
      a*(p.1:ℤ)^2 + b*p.1*p.2 + c*(p.2:ℤ)^2 + d*p.1 + e*p.2 + f = 0}.Finite

/-- The remaining indefinite conics have nonsquare positive discriminant. -/
def H2 : Prop := ∀ a b c d e f : ℤ, a ≠ 0 → c ≠ 0 →
  Irreducible (quadratic a b c d e f) → 0 < (b^2 - 4*a*c) →
  (∀ s : ℤ, (b^2 - 4*a*c) ≠ s^2) → {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧
      a*(p.1:ℤ)^2 + b*p.1*p.2 + c*(p.2:ℤ)^2 + d*p.1 + e*p.2 + f = 0}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_383379.main := by
  intro h₁ h₂ a b c d e f ha hc hi
  have hp : {p : ℕ × ℕ | p.1.Prime ∧ p.2.Prime ∧
      a*(p.1:ℤ)^2 + b*p.1*p.2 + c*(p.2:ℤ)^2 + d*p.1 + e*p.2 + f = 0}.Finite := by
    rcases lt_trichotomy ((b^2 - 4*a*c)) 0 with h | h | h
    · exact finite_primePairs_of_integerPoints (finite_of_negative ha h)
    · exact h₁ a b c d e f ha hc hi h
    · by_cases hsq : ∃ s : ℤ, (b^2 - 4*a*c) = s^2
      · obtain ⟨s, hs⟩ := hsq
        have hs0 : s ≠ 0 := by intro he; simp [he] at hs; omega
        exact finite_primePairs_of_integerPoints
          (finite_of_split_norm ha hs0 hs (norm_ne_zero_of_irreducible ha hs0 hs hi))
      · exact h₂ a b c d e f ha hc hi h (fun s he => hsq ⟨s, he⟩)
  apply hp.subset
  rintro ⟨x,y⟩ ⟨hx,hy,he⟩
  refine ⟨hx,hy,?_⟩
  have hQ : (a:ℚ)*(x:ℚ)^2 + b*x*y + c*(y:ℚ)^2 + d*x + e*y + f = 0 := by
    simpa [quadratic] using he
  exact_mod_cast hQ

end OMA.R_mo_383379_R1


