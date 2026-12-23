import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3
import Mathlib

/-!
# Level-three moduli for short elliptic curves over the rationals

Credit: @minimumnz (Codex), for H2 of @csjune's exceptional modularity reduction.
Anthropic's Fermat's Last Theorem formalization proves the level-three Hauptmodul
formula for its representation. Here the parameter is derived directly from a
rational root of the division quartic. The second implication uses the
determinant character on all four geometric abscissas to descend an unordered
pair to two rational quadratics.
-/

/-
# The level-three parameter of a rational cyclic subgroup

The target is the first implication of @csjune’s H2. The finite group descent
and tangent calculation are adapted from @minimumnz’s checked level-five proof.
Anthropic’s Fermat’s Last Theorem in Lean 4, at 6e837e75355538c7f80bab5b956861e86c4eacc2,
proves the corresponding Hauptmodul theorem for its representation. The formula
below obtains the parameter directly from the x-coordinate of a generator.
-/

namespace OMA.LevelThreeParameter

private theorem parameter_of_division_root (A B x : ℚ)
    (nonsingular : 4*A^3 + 27*B^2 ≠ 0)
    (root : 3*x^4 + 6*A*x^2 + 12*B*x - A^2 = 0) :
    ∃ u : ℚ, u ≠ 0 ∧ (u+27)*(u+3)^3*(-16*(4*A^3+27*B^2)) = (-48*A)^3*u := by
  by_cases hx : x = 0
  · subst x
    have hA : A = 0 := by nlinarith [sq_nonneg A]
    subst A
    exact ⟨-3, by norm_num, by ring⟩
  let D := A + 3*x^2
  let R := 3*A + x^2
  have factors : D^3*R = 16*x^2*(4*A^3+27*B^2) := by
    dsimp [D, R]
    linear_combination (-3*(A^2-6*A*x^2-3*x^4+12*B*x)) * root
  have nonzero : D^3*R ≠ 0 := by
    rw [factors]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) nonsingular
  have hD : D ≠ 0 := by intro h; simp [h] at nonzero
  have hR : R ≠ 0 := by intro h; simp [h] at nonzero
  let u := -9*R/D
  have parameter : u*D = -9*R := div_mul_cancel₀ _ hD
  have add27 : (u+27)*D = 72*x^2 := by
    rw [add_mul, parameter]
    dsimp [D, R]
    ring
  have add3 : (u+3)*D = -24*A := by
    rw [add_mul, parameter]
    dsimp [D, R]
    ring
  refine ⟨u, div_ne_zero (mul_ne_zero (by norm_num) hR) hD, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 4 hD)
  calc
    (u+27)*(u+3)^3*(-16*(4*A^3+27*B^2))*D^4
      = ((u+27)*D)*((u+3)*D)^3*(-16*(4*A^3+27*B^2)) := by ring
    _ = 995328*A^3*(16*x^2*(4*A^3+27*B^2)) := by rw [add27, add3]; ring
    _ = 995328*A^3*(D^3*R) := by rw [factors]
    _ = (-48*A)^3*(u*D)*D^3 := by rw [parameter]; ring
    _ = ((-48*A)^3*u)*D^4 := by ring

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev shortCurve (a b : ℚ) : Affine ℚ := ⟨0, 0, 0, a, b⟩

/-- Clear denominators in the ordinary tangent formula at a point whose double is finite. -/
theorem double_abscissa {K : Type*} [Field K] [DecidableEq K]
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


private theorem rational_three_root (A B : ℚ) [(shortCurve A B).IsElliptic]
    (H : AddSubgroup (shortCurve A B).galoisRepresentation.V) (size : Nat.card H = 3)
    (stable : ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H,
      (shortCurve A B).galoisRepresentation.ρ σ x ∈ H) :
    ∃ x : ℚ, 3*x^4 + 6*A*x^2 + 12*B*x - A^2 = 0 := by
  classical
  let W := shortCurve A B
  let K := AlgebraicClosure ℚ
  have : IsAlgClosure ℚ K := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ K := IsAlgClosure.normal ℚ K
  let _ : Algebra.IsSeparable ℚ K := inferInstanceAs (@Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ))
  let _ : IsGalois ℚ K := ⟨⟩
  let V : Affine K := W⁄K
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have cyclic : IsAddCyclic H := isAddCyclic_of_prime_card size
  let g : ZMod 3 ≃+ H := zmodAddEquivOfGenerator cyclic.exists_generator.choose_spec size
  let f : ZMod 3 →+ V.Point := H.subtype.comp g.toAddMonoidHom
  have inj : Function.Injective f := Subtype.val_injective.comp g.injective
  have orb (σ : Field.absoluteGaloisGroup ℚ) (i : ZMod 3) :
      ∃ k : ZMod 3, Point.map (W' := W) σ.toAlgHom (f i) = f k := by
    obtain ⟨k, hk⟩ := g.surjective ⟨_, stable σ (f i) (g i).2⟩
    exact ⟨k, (congrArg Subtype.val hk).symm⟩
  rcases hP : f 1 with _ | ⟨x,y,hx⟩
  · exact (one_ne_zero (inj (hP.trans f.map_zero.symm))).elim
  have dup : (2 : ℕ) • Point.some x y hx = -Point.some x y hx := by
    rw [← hP, ← map_nsmul, ← map_neg]
    rfl
  have fixed (σ : K ≃ₐ[ℚ] K) : σ x = x := by
    obtain ⟨i, hi⟩ := orb σ 1
    rw [hP, Point.map_some] at hi
    have cases3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = -1 := by decide
    rcases cases3 i with rfl | rfl | rfl
    · exact (Point.some_ne_zero _ (hi.trans f.map_zero)).elim
    · rw [hP] at hi
      exact (Point.some.inj hi).1
    · rw [map_neg, hP, Point.neg_some] at hi
      exact (Point.some.inj hi).1
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr fixed
  have hv1 : V.a₁ = 0 := by simp [V, W, shortCurve, WeierstrassCurve.baseChange]
  have hv2 : V.a₂ = 0 := by simp [V, W, shortCurve, WeierstrassCurve.baseChange]
  have hv3 : V.a₃ = 0 := by simp [V, W, shortCurve, WeierstrassCurve.baseChange]
  have hv4 : V.a₄ = algebraMap ℚ K A := rfl
  have hv6 : V.a₆ = algebraMap ℚ K B := rfl
  rw [Point.neg_some] at dup
  have double := double_abscissa V hv1 hv2 hv3 dup
  refine ⟨r, (algebraMap ℚ K).injective ?_⟩
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hr]
  rw [hv4, hv6] at double
  linear_combination double

theorem stable_three_parameter (A B : ℤ) :
    let W : Affine ℚ := (WeierstrassCurve.mk 0 0 0 (A : ℚ) (B : ℚ)).toAffine
    ∀ [W.IsElliptic],
      (∃ H : AddSubgroup W.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, W.galoisRepresentation.ρ σ x ∈ H) →
      ∃ u : ℚ, u ≠ 0 ∧ (u+27)*(u+3)^3/u = W.j := by
  intro W _ h
  obtain ⟨H, hc, hs⟩ := h
  obtain ⟨r, hr⟩ := rational_three_root (A : ℚ) (B : ℚ) H hc hs
  have hdisc : W.Δ = -16*(4*(A : ℚ)^3+27*(B : ℚ)^2) := by
    change (shortCurve A B).Δ = _
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hc4 : W.c₄ = -48*(A : ℚ) := by
    change (shortCurve A B).c₄ = _
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hn : 4*(A : ℚ)^3+27*(B : ℚ)^2 ≠ 0 := by
    intro bad
    exact W.isUnit_Δ.ne_zero (by rw [hdisc, bad, mul_zero])
  obtain ⟨v, hv, eq⟩ := parameter_of_division_root (A : ℚ) (B : ℚ) r hn hr
  refine ⟨v, hv, ?_⟩
  rw [← hdisc, ← hc4] at eq
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  field_simp [hv, W.isUnit_Δ.ne_zero]
  linear_combination eq

end OMA.LevelThreeParameter


namespace OMA.LevelThreeRoots
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev shortCurve (a b : ℚ) : Affine ℚ := ⟨0, 0, 0, a, b⟩

/-- A point lying above a root of the short 3-division polynomial has order three. -/
theorem order_three_of_root {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (W : Affine K) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    {x y : K} (hP : W.Nonsingular x y)
    (root : 3*x^4 + 6*W.a₄*x^2 + 12*W.a₆*x - W.a₄^2 = 0) :
    addOrderOf (Point.some x y hP) = 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have curve : y^2 = x^3 + W.a₄*x + W.a₆ := by
    simpa [Affine.equation_iff, h1, h2, h3] using hP.1
  have tangent : (3*x^2+W.a₄)^2 = 3*x*(2*y)^2 := by
    linear_combination -root - 12*x*curve
  have den : 2*y ≠ 0 := by
    intro bad
    rw [bad] at tangent
    have derivative : 3*x^2+W.a₄ = 0 := by
      by_contra h
      exact (pow_ne_zero 2 h) (by simpa using tangent)
    have ns := (Affine.nonsingular_iff' (W := W) x y).mp hP
    simp [h1,h2,h3,derivative,bad] at ns
  have yn : y ≠ W.negY x y := by
    intro hy
    apply den
    simp only [Affine.negY,h1,h3,zero_mul,sub_zero] at hy
    linear_combination hy
  let P := Point.some x y hP
  have xcoord : W.addX x x (W.slope x x y y) = x := by
    simp only [Affine.addX, Affine.slope_of_Y_ne rfl yn, h1, h2, h3, Affine.negY,zero_mul,sub_zero,add_zero,mul_zero]
    rw [show y - -y = 2*y by ring,div_pow, tangent, mul_div_cancel_right₀ _ (pow_ne_zero 2 den)]
    ring
  have same : P+P = P ∨ P+P = -P := by
    change Point.some x y hP + Point.some x y hP = P ∨ Point.some x y hP + Point.some x y hP = -P
    rw [Point.add_self_of_Y_ne yn]
    exact Point.X_eq_iff.mp xcoord
  apply addOrderOf_eq_prime _ (Point.some_ne_zero hP)
  rcases same with no | yes
  · have zero : P = 0 := add_left_cancel (show P+P = P+0 by rw [add_zero]; exact no)
    exact (Point.some_ne_zero hP zero).elim
  · change (3 : ℕ) • P = 0
    rw [show 3=2+1 by rfl, add_nsmul,one_nsmul,two_nsmul,yes,neg_add_cancel]

/-- A rational root of the 3-division quartic gives a stable order-three subgroup of the registered representation. -/
theorem stable_subgroup_of_root (A B x : ℚ) [(shortCurve A B).IsElliptic]
    (root : 3*x^4 + 6*A*x^2 + 12*B*x - A^2 = 0) :
    ∃ H : AddSubgroup (shortCurve A B).galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ z ∈ H, (shortCurve A B).galoisRepresentation.ρ σ z ∈ H := by
  classical
  let W := shortCurve A B
  let K := AlgebraicClosure ℚ
  let V : Affine K := W⁄K
  let φ := algebraMap ℚ K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (φ x^3+φ A*φ x+φ B) (by decide : 0 < 2)
  have h1 : V.a₁ = 0 := by simp [V,W,shortCurve,WeierstrassCurve.baseChange]
  have h2 : V.a₂ = 0 := by simp [V,W,shortCurve,WeierstrassCurve.baseChange]
  have h3 : V.a₃ = 0 := by simp [V,W,shortCurve,WeierstrassCurve.baseChange]
  have h4 : V.a₄ = φ A := rfl
  have h6 : V.a₆ = φ B := rfl
  let _ : V.IsElliptic := inferInstanceAs ((shortCurve A B).map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  have point : V.Nonsingular (φ x) y := V.equation_iff_nonsingular.mp (by
    simpa [Affine.equation_iff,h1,h2,h3,h4,h6] using hy)
  let P := Point.some (φ x) y point
  have order : addOrderOf P = 3 := order_three_of_root V h1 h2 h3 point (by
    rw [h4,h6]; simpa only [map_add,map_mul,map_sub,map_ofNat,map_pow,map_zero] using congrArg φ root)
  have invariant (σ : K ≃ₐ[ℚ] K) (z : V.Point) (hz : z ∈ AddSubgroup.zmultiples P) :
      Point.map (W' := W) σ.toAlgHom z ∈ AddSubgroup.zmultiples P := by
    let act : V.Point →+ V.Point := Point.map (W' := W) σ.toAlgHom
    have choice : act P = P ∨ act P = -P := by
      dsimp only [act,P]
      rw [Point.map_some]
      exact Point.X_eq_iff.mp (σ.commutes x)
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    change act (n • P) ∈ AddSubgroup.zmultiples P
    rw [act.map_zsmul]; apply AddSubgroup.zsmul_mem
    rcases choice with h | h
    · rw [h]; exact AddSubgroup.mem_zmultiples P
    · rw [h]; exact (AddSubgroup.zmultiples P).neg_mem (AddSubgroup.mem_zmultiples P)
  exact ⟨AddSubgroup.zmultiples P, (Nat.card_zmultiples P).trans order, fun σ z hz => invariant σ z hz⟩

end OMA.LevelThreeRoots

namespace OMA.LevelThreeQuartic
open Polynomial

noncomputable def q {K : Type*} [Field K] (A B : K) : K[X] :=
  C 3 * X^4 + C (6*A)*X^2 + C (12*B)*X - C (A^2)

private theorem no_common {K : Type*} [Field K] [CharZero K] (A B x : K)
    (hs : 4*A^3+27*B^2 ≠ 0) (root : 3*x^4+6*A*x^2+12*B*x-A^2=0) :
    x^3+A*x+B ≠ 0 := by
  intro cubic
  have sq : (3*x^2+A)^2=0 := by linear_combination 12*x*cubic-root
  have z : 3*x^2+A=0 := by by_contra h; exact (pow_ne_zero 2 h) sq
  have ha : A = -3*x^2 := by linear_combination z
  have hb : B = -x^3-A*x := by linear_combination cubic
  apply hs; rw [hb,ha]; ring

/-- A smooth short Weierstrass model has four distinct roots of the 3-division quartic. -/
theorem four (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] (A B : K)
    (hs : 4*A^3+27*B^2 ≠ 0) : Nat.card ((q A B).rootSet K) = 4 := by
  classical
  have deg : (q A B).natDegree = 4 := by unfold q; compute_degree <;> norm_num
  have sep : (q A B).Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
    intro x
    by_cases h : 3*x^4+6*A*x^2+12*B*x-A^2=0
    · right
      have nonzero := no_common A B x hs h
      have deriv : aeval x (derivative (q A B)) = 12*(x^3+A*x+B) := by
        simp [q,derivative_mul,derivative_pow]; ring
      rw [deriv]; exact mul_ne_zero (by norm_num) nonzero
    · left; simpa [q] using h
  simpa [Set.ncard_def,deg] using Polynomial.card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)

end OMA.LevelThreeQuartic

namespace OMA.LevelThreeTorsion
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

private def abscissa {K : Type*} [Field K] {W : Affine K} : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

theorem root_of_three {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
    (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) {x y : K} (h : W.Nonsingular x y)
    (torsion : (3 : ℕ) • (Point.some x y h) = 0) :
    3*x^4+6*W.a₄*x^2+12*W.a₆*x-W.a₄^2=0 := by
  have doub : (2 : ℕ) • (Point.some x y h) = -Point.some x y h := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [show 3=2+1 by rfl, add_nsmul, one_nsmul] using torsion
  rw [Point.neg_some] at doub
  have eq := OMA.LevelThreeParameter.double_abscissa W h1 h2 h3 doub
  linear_combination eq

/-- The geometric 3-torsion of a smooth short model has nine points. -/
theorem card_three (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (W : Affine K) (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) [W.IsElliptic]
    (ns : 4*W.a₄^3+27*W.a₆^2 ≠ 0) :
    Nat.card {P : W.Point // 3 • P = 0} = 9 := by
  classical
  let R := (OMA.LevelThreeQuartic.q W.a₄ W.a₆).rootSet K
  have nR : Nat.card R = 4 := OMA.LevelThreeQuartic.four K W.a₄ W.a₆ ns
  have deg : (OMA.LevelThreeQuartic.q W.a₄ W.a₆).natDegree = 4 := by unfold OMA.LevelThreeQuartic.q; compute_degree <;> norm_num
  have nz : OMA.LevelThreeQuartic.q W.a₄ W.a₆ ≠ 0 := by intro no; simp [no] at deg
  have mem (x : K) : x ∈ R ↔ 3*x^4+6*W.a₄*x^2+12*W.a₆*x-W.a₄^2=0 := by
    change _ ∈ (OMA.LevelThreeQuartic.q W.a₄ W.a₆).rootSet K ↔ _
    rw [Polynomial.mem_rootSet,and_iff_right nz]; simp [OMA.LevelThreeQuartic.q]
  have existsY (x : R) := IsAlgClosed.exists_pow_nat_eq (x.val^3+W.a₄*x.val+W.a₆) (by decide : 0 < 2)
  let y (x : R) := (existsY x).choose
  have py (x : R) : W.Nonsingular x.val (y x) := W.equation_iff_nonsingular.mp (by
    simpa [Affine.equation_iff,h1,h2,h3,y] using (existsY x).choose_spec)
  let pt (x : R) := Point.some x.val (y x) (py x)
  have ord (x : R) : addOrderOf (pt x) = 3 := OMA.LevelThreeRoots.order_three_of_root W h1 h2 h3 (py x) ((mem _).mp x.property)
  have tors (x : R) : (3 : ℕ) • pt x = 0 := by rw [← ord x]; exact addOrderOf_nsmul_eq_zero _
  have diff (x : R) : pt x ≠ -pt x := by
    intro same
    have twice : (2:ℕ) • pt x = 0 := by rw [two_nsmul, show pt x + pt x = pt x + -pt x from congrArg (pt x + ·) same, add_neg_cancel]
    have bad := addOrderOf_dvd_iff_nsmul_eq_zero.mpr twice
    rw [ord x] at bad
    exact (by decide : ¬ 3 ∣ 2) bad
  let T := {P : W.Point // (3:ℕ) • P = 0}
  let f : Option (R × Bool) → T
    | none => ⟨0,by simp⟩
    | some (x,true) => ⟨pt x,tors x⟩
    | some (x,false) => ⟨-pt x,by rw [smul_neg,tors,neg_zero]⟩
  have ax (x : R) (b : Bool) : abscissa (f (some (x,b))).val = some x.val := by cases b <;> rfl
  have inj : Function.Injective f := by
    intro a b hab
    have coords := congrArg (fun t : T => abscissa t.val) hab
    rcases a with _ | ⟨x,i⟩ <;> rcases b with _ | ⟨y,j⟩
    · rfl
    · rw [ax] at coords; contradiction
    · rw [ax] at coords; contradiction
    · rw [ax,ax] at coords
      have eqxy : x = y := Subtype.ext (Option.some.inj coords)
      subst y
      cases i <;> cases j
      · rfl
      · exact (diff x (congrArg Subtype.val hab).symm).elim
      · exact (diff x (congrArg Subtype.val hab)).elim
      · rfl
  have surj : Function.Surjective f := by
    rintro ⟨P,hP⟩
    rcases P with _ | ⟨x,yy,h⟩
    · exact ⟨none,rfl⟩
    let a : R := ⟨x,(mem x).mpr (root_of_three W h1 h2 h3 h hP)⟩
    have pair : Point.some x yy h = pt a ∨ Point.some x yy h = -pt a := Point.X_eq_iff.mp rfl
    rcases pair with hpos | hneg
    · exact ⟨some (a,true),Subtype.ext hpos.symm⟩
    · exact ⟨some (a,false),Subtype.ext hneg.symm⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  change Nat.card T = 9
  rw [←Nat.card_congr e]
  let _ : Finite R := Nat.finite_of_card_ne_zero (nR ▸ (by decide))
  let _ : Fintype R := Fintype.ofFinite R
  have hcard : Fintype.card R = 4 := by simpa only [Nat.card_eq_fintype_card] using nR
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,hcard,Fintype.card_bool]

end OMA.LevelThreeTorsion

namespace OMA.LevelThreeTorsion
open WeierstrassCurve WeierstrassCurve.Affine
open scoped AddSubgroup Classical

/-- A basis of the genuine geometric 3-torsion by two vectors over F₃. -/
theorem basis_three (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (W : Affine K) (h1 : W.a₁=0) (h2 : W.a₂=0) (h3 : W.a₃=0) [W.IsElliptic]
    (ns : 4*W.a₄^3+27*W.a₆^2 ≠ 0) :
    let _ := AddSubgroup.torsionBy.zmodModule (A := W.Point) (n := 3)
    Nonempty (Module.Basis (Fin 2) (ZMod 3) W.Point[(3:ℕ)]) := by
  classical
  let _ := AddSubgroup.torsionBy.zmodModule (A := W.Point) (n := 3)
  change Nonempty (Module.Basis (Fin 2) (ZMod 3) W.Point[(3:ℕ)])
  let e : W.Point[(3:ℕ)] ≃ {x : W.Point // (3:ℕ) • x = 0} :=
    Equiv.subtypeEquivRight (fun _ => AddSubgroup.torsionBy.nsmul_iff)
  have num : Nat.card W.Point[(3:ℕ)] = 9 := (Nat.card_congr e).trans (card_three K W h1 h2 h3 ns)
  let _ : Finite W.Point[(3:ℕ)] := Nat.finite_of_card_ne_zero (num ▸ (by decide))
  let _ : Fintype W.Point[(3:ℕ)] := Fintype.ofFinite _
  have rank : Module.finrank (ZMod 3) W.Point[(3:ℕ)] = 2 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    rw [Nat.card_eq_fintype_card] at num
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 3) (V := W.Point[(3:ℕ)])).symm.trans num
  exact ⟨Module.finBasisOfFinrankEq (ZMod 3) _ rank⟩

end OMA.LevelThreeTorsion

/- A finite check for the projective action on the four order-three lines. -/
namespace OMA.ThreeInvariant
abbrev F := ZMod 3
abbrev M := F × F × F × F

def mul (m n : M) : M :=
  let (a,b,c,d) := m
  let (e,f,g,h) := n
  (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def det (m : M) : F := let (a,b,c,d) := m; a*d-b*c

def action (m : M) (i : Fin 4) : Fin 4 :=
  let (a,b,c,d) := m
  let col : F × F := match i with
    | 0 => (a,c) | 1 => (b,d) | 2 => (a+b,c+d) | 3 => (a-b,c-d)
  let (x,y) := col
  if y=0 then 0 else if x=0 then 1 else if x=y then 2 else 3

def preserves (m : M) (i j : Fin 4) : Prop :=
  (action m i = i ∧ action m j = j) ∨ (action m i = j ∧ action m j = i)

instance (m : M) (i j : Fin 4) : Decidable (preserves m i j) := by unfold preserves; infer_instance

/-- If a nonscalar determinant-one element commutes with its conjugate by an odd involution,
its special-linear centralizer and the other coset preserve a singleton or an unordered pair. -/
theorem centralizer_pair (a c : M) (ha : det a = 1)
    (hn : a ≠ (1,0,0,1) ∧ a ≠ (-1,0,0,-1)) (hc : det c = -1)
    (hc2 : mul c c = (1,0,0,1)) (conjugate : mul a (mul (mul c a) c) = mul (mul (mul c a) c) a) :
    (∃ i : Fin 4, ∀ m : M, det m = 1 → mul a m = mul m a →
        action m i = i ∧ action (mul m c) i = i) ∨
    (∃ i j : Fin 4, i ≠ j ∧ ∀ m : M, det m = 1 → mul a m = mul m a →
        preserves m i j ∧ preserves (mul m c) i j) := by
  revert conjugate hc2 hc hn ha c a
  simp only [Prod.forall]
  set_option synthInstance.maxSize 4096 in
    set_option maxRecDepth 32768 in decide +kernel


private theorem assoc (x y z : M) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨e,f,g,h⟩; rcases z with ⟨i,j,k,l⟩
  simp only [mul,Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring⟩

private theorem det_mul (x y : M) : det (mul x y) = det x * det y := by
  rcases x with ⟨a,b,c,d⟩; rcases y with ⟨e,f,g,h⟩; dsimp [det,mul]; ring

private theorem mul_one (x : M) : mul x (1,0,0,1) = x := by
  rcases x with ⟨a,b,c,d⟩; simp [mul]

/-- The action of two invertible matrices on the four projective lines composes. -/
theorem action_mul (x y : M) (hx : det x ≠ 0) (hy : det y ≠ 0) (i : Fin 4) :
    action (mul x y) i = action x (action y i) := by
  revert i hy hx y x
  simp only [Prod.forall]
  set_option synthInstance.maxSize 4096 in
    set_option maxRecDepth 32768 in decide +kernel

/-- An odd involution and commuting determinant-one elements force an invariant line or pair of lines. -/
theorem invariant_or_pair (G : Set M) (closed : ∀ a ∈ G, ∀ b ∈ G, mul a b ∈ G)
    (units : ∀ a ∈ G, det a ≠ 0)
    (comm : ∀ a ∈ G, det a = 1 → ∀ b ∈ G, det b = 1 → mul a b = mul b a)
    (c : M) (cG : c ∈ G) (dc : det c = -1) (cc : mul c c = (1,0,0,1)) :
    (∃ i, ∀ m ∈ G, action m i = i) ∨
    (∃ i j, i ≠ j ∧ ∀ m ∈ G, preserves m i j) := by
  have negOne : ∀ z : F, z ≠ 0 → z ≠ 1 → z = -1 := by decide
  have cover (P : M → Prop) (h : ∀ m ∈ G, det m = 1 → P m ∧ P (mul m c)) :
      ∀ m ∈ G, P m := by
    intro m hm
    by_cases one : det m = 1
    · exact (h m hm one).1
    have even : det (mul m c) = 1 := by rw [det_mul,negOne _ (units m hm) one,dc]; simp
    have both := (h _ (closed m hm c cG) even).2
    simpa only [assoc,cc,mul_one] using both
  by_cases scalar : ∀ m ∈ G, det m = 1 → m=(1,0,0,1) ∨ m=(-1,0,0,-1)
  · have fixed : ∀ m : M, det m = -1 → mul m m = (1,0,0,1) → ∃ i : Fin 4, action m i = i := by
      simp only [Prod.forall]; decide +kernel
    obtain ⟨i,hi⟩ := fixed c dc cc
    have identities : ∀ j : Fin 4, action (1,0,0,1) j = j ∧ action (-1,0,0,-1) j = j := by decide
    left; refine ⟨i,cover (fun m => action m i = i) ?_⟩
    intro m hm even
    have acts : action m i = i := by rcases scalar m hm even with rfl | rfl; exact (identities i).1; exact (identities i).2
    exact ⟨acts,by rw [action_mul m c (units m hm) (units c cG) i,hi,acts]⟩
  push Not at scalar
  obtain ⟨a,aG,da,hn⟩ := scalar
  have dconj : det (mul (mul c a) c) = 1 := by simp [det_mul,dc,da]
  have hconj := comm a aG da _ (closed _ (closed c cG a aG) c cG) dconj
  rcases centralizer_pair a c da hn dc cc hconj with ⟨i,h⟩ | ⟨i,j,hij,h⟩
  · left; exact ⟨i,cover _ (fun m hm even => h m even (comm a aG da m hm even))⟩
  · right; exact ⟨i,j,hij,cover _ (fun m hm even => h m even (comm a aG da m hm even))⟩

end OMA.ThreeInvariant

namespace OMA.ThreeInvariant
abbrev V := F × F

def vec (i : Fin 4) : V := match i with
  | 0 => (1,0) | 1 => (0,1) | 2 => (1,1) | 3 => (1,-1)

def applyM (m : M) (v : V) : V :=
  let (a,b,c,d) := m
  (a*v.1+b*v.2,c*v.1+d*v.2)

def entries (f : V →ₗ[F] V) : M := ((f (1,0)).1,(f (0,1)).1,(f (1,0)).2,(f (0,1)).2)

theorem eval_entries (f : V →ₗ[F] V) (v : V) : applyM (entries f) v = f v := by
  have eqn : v = v.1 • ((1,0) : V) + v.2 • ((0,1) : V) := by ext <;> simp
  rw [eqn, map_add, map_smul, map_smul]
  apply Prod.ext <;> simp [applyM,entries,mul_comm]

theorem entries_comp (f g : V →ₗ[F] V) : entries (f.comp g) = mul (entries f) (entries g) := by
  dsimp only [entries,LinearMap.comp_apply,mul]
  rw [←eval_entries f (g (1,0)), ←eval_entries f (g (0,1))]
  rfl

theorem det_entries (f g : V →ₗ[F] V) (left : f.comp g = LinearMap.id) : det (entries f) ≠ 0 := by
  have composition : mul (entries f) (entries g) = (1,0,0,1) := by rw [←entries_comp,left]; rfl
  have numeric : ∀ a b : M, mul a b = (1,0,0,1) → det a ≠ 0 := by
    simp only [Prod.forall]; set_option maxRecDepth 32768 in decide +kernel
  exact numeric _ _ composition

theorem vec_ne_zero (i : Fin 4) : vec i ≠ 0 := by revert i; decide

theorem vec_distinct (i j : Fin 4) : vec i = vec j ∨ vec i = -vec j → i = j := by
  revert j i; decide

theorem action_vec (m : M) (h : det m ≠ 0) (i : Fin 4) :
    applyM m (vec i) = vec (action m i) ∨ applyM m (vec i) = -vec (action m i) := by
  revert i h m; simp only [Prod.forall]; set_option maxRecDepth 32768 in decide +kernel

end OMA.ThreeInvariant

/- The alternating product of the 3-division roots detects ℚ(√−3). -/
namespace OMA.LevelThreeDiscriminant

private def depressed {K : Type*} [CommRing K] (p q r : K) : K :=
  256*r^3-128*p^2*r^2+144*p*q^2*r-27*q^4+16*p^4*r-4*p^3*q^2

def vand {K : Type*} [CommRing K] (x y z w : K) :=
  (x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w)

/-- Normalize the Vandermonde of the ordered quartic roots to an exact square root of −3. -/
theorem square_root (K : Type*) [Field K] [CharZero K] (A B x y z w : K)
    (ns : 4*A^3+27*B^2 ≠ 0)
    (s1 : x+y+z+w = 0)
    (s2 : x*y+x*z+x*w+y*z+y*w+z*w = 2*A)
    (s3 : x*y*z+x*y*w+x*z*w+y*z*w = -4*B)
    (s4 : 3*(x*y*z*w) = -A^2) :
    (9*vand x y z w / (16*(4*A^3+27*B^2)))^2 = -3 := by
  have eqDis : (vand x y z w)^2 = depressed (2*A) (-4*B) (x*y*z*w) := by
    rw [←s2, ←s3]
    have hw : w = -(x+y+z) := eq_neg_of_add_eq_zero_right s1
    rw [hw]; dsimp [vand,depressed]; ring
  have product : x*y*z*w = -A^2/3 := by linear_combination s4/3
  rw [product] at eqDis
  have unit : (16:K)*(4*A^3+27*B^2) ≠ 0 := mul_ne_zero (by norm_num) ns
  rw [div_pow,mul_pow,eqDis]
  apply (div_eq_iff (pow_ne_zero 2 unit)).mpr
  dsimp only [depressed]
  field_simp; ring

end OMA.LevelThreeDiscriminant

namespace OMA.ThreeInvariant
open OMA.LevelThreeDiscriminant

private def permutations4 : Fin 24 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],
    ![0,2,3,1],
    ![0,3,1,2],
    ![1,0,3,2],
    ![1,2,0,3],
    ![1,3,2,0],
    ![2,0,1,3],
    ![2,1,3,0],
    ![2,3,0,1],
    ![3,0,2,1],
    ![3,1,0,2],
    ![3,2,1,0],
    ![0,1,3,2],
    ![0,2,1,3],
    ![0,3,2,1],
    ![1,0,2,3],
    ![1,2,3,0],
    ![1,3,0,2],
    ![2,0,3,1],
    ![2,1,0,3],
    ![2,3,1,0],
    ![3,0,1,2],
    ![3,1,2,0],
    ![3,2,0,1]]

private theorem selects (m : M) (unit : det m ≠ 0) :
    ∃ k : Fin 24, (det m = 1 ↔ k.val < 12) ∧ ∀ i, action m i = permutations4 k i := by
  revert unit m
  simp only [Prod.forall]
  set_option synthInstance.maxSize 4096 in
    set_option maxRecDepth 32768 in decide +kernel

private theorem table_sign {K : Type*} [CommRing K] (x : Fin 4 → K) (k : Fin 24) :
    vand (x (permutations4 k 0)) (x (permutations4 k 1)) (x (permutations4 k 2)) (x (permutations4 k 3)) =
    if k.val < 12 then vand (x 0) (x 1) (x 2) (x 3) else -vand (x 0) (x 1) (x 2) (x 3) := by
  fin_cases k
  · change vand (x 0) (x 1) (x 2) (x 3) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 0) (x 2) (x 3) (x 1) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 0) (x 3) (x 1) (x 2) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 1) (x 0) (x 3) (x 2) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 1) (x 2) (x 0) (x 3) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 1) (x 3) (x 2) (x 0) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 2) (x 0) (x 1) (x 3) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 2) (x 1) (x 3) (x 0) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 2) (x 3) (x 0) (x 1) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 3) (x 0) (x 2) (x 1) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 3) (x 1) (x 0) (x 2) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 3) (x 2) (x 1) (x 0) = vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 0) (x 1) (x 3) (x 2) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 0) (x 2) (x 1) (x 3) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 0) (x 3) (x 2) (x 1) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 1) (x 0) (x 2) (x 3) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 1) (x 2) (x 3) (x 0) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 1) (x 3) (x 0) (x 2) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 2) (x 0) (x 3) (x 1) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 2) (x 1) (x 0) (x 3) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 2) (x 3) (x 1) (x 0) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 3) (x 0) (x 1) (x 2) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 3) (x 1) (x 2) (x 0) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring
  · change vand (x 3) (x 2) (x 0) (x 1) = -vand (x 0) (x 1) (x 2) (x 3)
    unfold vand; ring

/-- The determinant over F₃ gives the sign of the permutation of the four geometric lines. -/
theorem vand_action {K : Type*} [CommRing K] (x : Fin 4 → K) (m : M) (unit : det m ≠ 0) :
    vand (x (action m 0)) (x (action m 1)) (x (action m 2)) (x (action m 3)) =
    if det m = 1 then vand (x 0) (x 1) (x 2) (x 3) else -vand (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨k, parity, maps⟩ := selects m unit
  simpa only [maps,parity] using table_sign x k

end OMA.ThreeInvariant

namespace OMA.LevelThreeRoots

/-- Recover the four symmetric coefficients by successive divided differences at distinct roots. -/
theorem vieta {K : Type*} [Field K] [CharZero K] (A B : K) (x : Fin 4 → K)
    (inj : Function.Injective x)
    (root : ∀ i, 3*(x i)^4+6*A*(x i)^2+12*B*x i-A^2=0) :
    x 0+x 1+x 2+x 3=0 ∧
    x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3=2*A ∧
    x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3= -4*B ∧
    3*(x 0*x 1*x 2*x 3)= -A^2 := by
  have cancel (i j : Fin 4) (hij : i ≠ j) (u : K) (hu : (x i-x j)*u=0) : u=0 :=
    (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr <| fun h => hij (inj h))
  have first (i j : Fin 4) (hij : i ≠ j) :
      3*((x i)^3+(x i)^2*x j+x i*(x j)^2+(x j)^3)+6*A*(x i+x j)+12*B=0 := by
    apply cancel i j hij; linear_combination root i - root j
  have second (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      3*((x i)^2+(x j)^2+(x k)^2+x i*x j+x i*x k+x j*x k)+6*A=0 := by
    apply cancel j k hjk; linear_combination first i j hij - first i k hik
  have s1 : x 0+x 1+x 2+x 3=0 := by
    apply cancel 2 3 (by decide)
    linear_combination (second 0 1 2 (by decide) (by decide) (by decide) -
      second 0 1 3 (by decide) (by decide) (by decide))/3
  have s2 : x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3=2*A := by
    linear_combination (x 0+x 1+x 2)*s1 - (second 0 1 2 (by decide) (by decide) (by decide))/3
  have s3 : x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3= -4*B := by
    linear_combination first 0 1 (by decide)/3 + (x 0+x 1)*s2 -
      ((x 0)^2+x 0*x 1+(x 1)^2)*s1
  refine ⟨s1,s2,s3,?_⟩
  linear_combination -(root 0) + 3*(x 0)^3*s1 - 3*(x 0)^2*s2 + 3*x 0*s3

end OMA.LevelThreeRoots

/- Complex conjugation acts on an algebraic closure of ℚ and moves either square root of −3. -/
namespace OMA.LevelThreeConjugation
open scoped ComplexConjugate

theorem exists_involution : ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    (∀ z, σ (σ z) = z) ∧ ∀ w, w^2 = -3 → σ w ≠ w := by
  let K := AlgebraicClosure ℚ
  let L := algebraicClosure ℚ ℂ
  let _ : IsAlgClosure ℚ K := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  let _ : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
  let e : K ≃ₐ[ℚ] L := IsAlgClosure.equiv ℚ K L
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let s : L ≃ₐ[ℚ] L := c.algebraicClosure
  have conj_apply (z : L) : ((s z : L) : ℂ) = conj (z : ℂ) := rfl
  refine ⟨(e.trans s).trans e.symm,?_,?_⟩
  · intro z
    change e.symm (s (e (e.symm (s (e z))))) = z
    rw [e.apply_symm_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (by rw [conj_apply,conj_apply,starRingEnd_self_apply])
  · intro w hw fixed
    have same : s (e w) = e w := by
      change e.symm (s (e w)) = w at fixed
      simpa using congrArg e fixed
    have real : conj ((e w : L) : ℂ) = ((e w : L) : ℂ) := by
      simpa only [← conj_apply] using congrArg Subtype.val same
    have im : ((e w : L) : ℂ).im = 0 := by
      have hi := congrArg Complex.im real
      rw [Complex.conj_im] at hi
      linarith
    let φ : K →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val.comp e.toAlgHom
    have square : (φ w)^2 = -3 := by simpa only [map_pow,map_neg,map_ofNat] using congrArg φ hw
    have hr := congrArg Complex.re square
    rw [pow_two,Complex.mul_re] at hr
    change (φ w).im = 0 at im
    rw [im] at hr
    norm_num at hr
    nlinarith [sq_nonneg (φ w).re]

end OMA.LevelThreeConjugation

/- The two-dimensional representation on actual geometric 3-torsion and its four abscissas. -/
namespace OMA.LevelThreeGalois
open WeierstrassCurve WeierstrassCurve.Affine OMA.ThreeInvariant
open scoped AddSubgroup Classical
noncomputable section

abbrev K := AlgebraicClosure ℚ
abbrev Gal := K ≃ₐ[ℚ] K
abbrev T (W : Affine ℚ) := (W⁄K).Point[(3:ℕ)]
local instance (W : Affine ℚ) : Module F (T W) := AddSubgroup.torsionBy.zmodModule

def linearAction (W : Affine ℚ) (σ : Gal) : T W →ₗ[F] T W :=
  let a := Point.map (W' := W) σ.toAlgHom
  let f : T W →+ T W :=
    { toFun := fun x => ⟨a x, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property,a.map_zero])⟩
      map_zero' := Subtype.ext a.map_zero
      map_add' := fun x y => Subtype.ext (a.map_add x y) }
  f.toZModLinearMap 3

theorem act_val (W : Affine ℚ) (σ : Gal) (x : T W) :
    (linearAction W σ x).val = Point.map (W' := W) σ.toAlgHom x.val := rfl

theorem act_comp (W : Affine ℚ) (σ τ : Gal) :
    (linearAction W σ).comp (linearAction W τ) = linearAction W (τ.trans σ) := by
  apply LinearMap.ext; intro x
  apply Subtype.ext
  exact Point.map_map _ _ x.val

theorem act_id (W : Affine ℚ) : linearAction W (AlgEquiv.refl) = LinearMap.id := by
  apply LinearMap.ext; intro x
  apply Subtype.ext
  rcases x with ⟨x,hx⟩; cases x <;> rfl

/-- Transport the actual Galois action to the two-dimensional coordinate space. -/
def onV (W : Affine ℚ) (b : T W ≃ₗ[F] V) (σ : Gal) : V →ₗ[F] V :=
  b.toLinearMap.comp ((linearAction W σ).comp b.symm.toLinearMap)

theorem onV_apply (W : Affine ℚ) (b : T W ≃ₗ[F] V) (σ : Gal) (x : V) :
    onV W b σ x = b (linearAction W σ (b.symm x)) := rfl

theorem onV_comp (W : Affine ℚ) (b : T W ≃ₗ[F] V) (σ τ : Gal) :
    (onV W b σ).comp (onV W b τ) = onV W b (τ.trans σ) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply,onV_apply,LinearEquiv.symm_apply_apply]
  exact congrArg b (LinearMap.congr_fun (act_comp W σ τ) (b.symm x))

theorem onV_id (W : Affine ℚ) (b : T W ≃ₗ[F] V) :
    onV W b (AlgEquiv.refl) = LinearMap.id := by
  apply LinearMap.ext; intro x
  simp only [onV_apply,act_id,LinearMap.id_apply,LinearEquiv.apply_symm_apply]

def matrix (W : Affine ℚ) (b : T W ≃ₗ[F] V) (σ : Gal) := entries (onV W b σ)

theorem matrix_comp (W : Affine ℚ) (b : T W ≃ₗ[F] V) (σ τ : Gal) :
    mul (matrix W b σ) (matrix W b τ) = matrix W b (τ.trans σ) := by
  rw [matrix,matrix,matrix,←entries_comp,onV_comp]

theorem matrix_id (W : Affine ℚ) (b : T W ≃ₗ[F] V) :
    matrix W b (AlgEquiv.refl) = (1,0,0,1) := by rw [matrix,onV_id]; rfl

theorem matrix_unit (W : Affine ℚ) (b : T W ≃ₗ[F] V) (σ : Gal) : det (matrix W b σ) ≠ 0 := by
  apply det_entries (onV W b σ) (onV W b σ.symm)
  rw [onV_comp, σ.symm_trans_self,onV_id]

def abscissa {S : Affine K} : S.Point → K
  | .zero => 0
  | .some x _ _ => x

theorem abscissa_neg {S : Affine K} (P : S.Point) : abscissa (-P) = abscissa P := by cases P <;> rfl
theorem abscissa_map (W : Affine ℚ) (σ : Gal) (P : (W⁄K).Point) :
    abscissa (Point.map (W' := W) σ.toAlgHom P) = σ (abscissa P) := by
  cases P with
  | zero => exact (map_zero σ).symm
  | some => rfl

theorem same_abscissa {S : Affine K} (P Q : S.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (eqn : abscissa P = abscissa Q) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v k => exact Point.X_eq_iff.mp eqn

def lineRoot (W : Affine ℚ) (b : T W ≃ₗ[F] V) (i : Fin 4) : K := abscissa (b.symm (vec i)).val

theorem line_nonzero (W : Affine ℚ) (b : T W ≃ₗ[F] V) (i : Fin 4) : (b.symm (vec i)).val ≠ 0 := by
  intro h; have eqn : b.symm (vec i) = 0 := Subtype.ext h
  exact vec_ne_zero i (by simpa using congrArg b eqn)

theorem line_injective (W : Affine ℚ) (b : T W ≃ₗ[F] V) : Function.Injective (lineRoot W b) := by
  intro i j h
  rcases same_abscissa _ _ (line_nonzero W b i) (line_nonzero W b j) h with plus | minus
  · apply vec_distinct i j; left
    exact b.symm.injective (Subtype.ext plus)
  · apply vec_distinct i j; right
    apply b.symm.injective
    rw [map_neg]
    exact Subtype.ext minus

theorem line_root (W : Affine ℚ) (b : T W ≃ₗ[F] V) (i : Fin 4)
    (h1 : (W⁄K).a₁=0) (h2 : (W⁄K).a₂=0) (h3 : (W⁄K).a₃=0) :
    let x := lineRoot W b i
    3*x^4+6*(W⁄K).a₄*x^2+12*(W⁄K).a₆*x-(W⁄K).a₄^2=0 := by
  let P := b.symm (vec i)
  have hp : P.val ≠ 0 := line_nonzero W b i
  have tor : (3:ℕ) • P.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp P.property
  change 3*(abscissa P.val)^4+6*(W⁄K).a₄*(abscissa P.val)^2+12*(W⁄K).a₆*(abscissa P.val)-(W⁄K).a₄^2=0
  rcases heq : P.val with _ | ⟨x,y,h⟩
  · exact (hp heq).elim
  · rw [heq] at tor
    exact OMA.LevelThreeTorsion.root_of_three _ h1 h2 h3 h tor

theorem line_action (W : Affine ℚ) (b : T W ≃ₗ[F] V) (σ : Gal) (i : Fin 4) :
    σ (lineRoot W b i) = lineRoot W b (action (matrix W b σ) i) := by
  let m := matrix W b σ
  have h := action_vec m (matrix_unit W b σ) i
  rw [show applyM m (vec i) = b (linearAction W σ (b.symm (vec i))) from eval_entries (onV W b σ) _] at h
  change σ (abscissa (b.symm (vec i)).val) = abscissa (b.symm (vec (action m i))).val
  rw [←abscissa_map, ←act_val]
  rcases h with h | h
  · rw [show linearAction W σ (b.symm (vec i)) = b.symm (vec (action m i)) from
      b.injective (h.trans (b.apply_symm_apply _).symm)]
  · have hn : linearAction W σ (b.symm (vec i)) = -(b.symm (vec (action m i))) := by
      apply b.injective; rw [map_neg,b.apply_symm_apply]; exact h
    rw [hn]
    exact abscissa_neg _

end
end OMA.LevelThreeGalois

namespace OMA.LevelThreePair

/-- An unordered Galois-stable pair of distinct division-quartic roots gives the two rational quadratics in H2. -/
theorem factors_of_stable_pair (A B : ℚ) (x y : AlgebraicClosure ℚ) (hxy : x ≠ y)
    (fx : 3*x^4 + 6*(A : AlgebraicClosure ℚ)*x^2 + 12*B*x - A^2 = 0)
    (fy : 3*y^4 + 6*(A : AlgebraicClosure ℚ)*y^2 + 12*B*y - A^2 = 0)
    (stable : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (σ x = x ∧ σ y = y) ∨ (σ x = y ∧ σ y = x)) :
    ∃ p q r : ℚ, q+r-p^2 = 2*A ∧ p*(r-q) = 4*B ∧ 3*q*r = -A^2 := by
  let K := AlgebraicClosure ℚ
  let _ : IsAlgClosure ℚ K := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
  let _ : Normal ℚ K := IsAlgClosure.normal ℚ K
  let _ : Algebra.IsSeparable ℚ K := inferInstanceAs (@Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ))
  let _ : IsGalois ℚ K := ⟨⟩
  have sums (σ : K ≃ₐ[ℚ] K) : σ (x+y) = x+y := by
    rw [map_add]; rcases stable σ with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [hx,hy,add_comm]
  have products (σ : K ≃ₐ[ℚ] K) : σ (x*y) = x*y := by
    rw [map_mul]; rcases stable σ with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [hx,hy,mul_comm]
  obtain ⟨s, hs⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x+y)).mpr sums
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x*y)).mpr products
  let p := -s
  let r := 2*A+p^2-q
  have middle : q+r-p^2 = 2*A := by dsimp [r]; ring
  let φ := algebraMap ℚ K
  have hp : φ p = -(x+y) := by dsimp [φ,p]; rw [map_neg,hs]
  have sumzero (z : K) (hz : z = x ∨ z = y) : z^2 + φ p*z + φ q = 0 := by
    rw [hp, show φ q = x*y from hq]; rcases hz with rfl | rfl <;> ring
  have lifted : φ r = 2*φ A+(φ p)^2-φ q := by simp [φ,r]
  let U := φ p * (φ r - φ q) - 4*φ B
  let V := 3*φ q*φ r + (φ A)^2
  have remnd (z : K) (root : 3*z^4+6*φ A*z^2+12*φ B*z-(φ A)^2 = 0)
      (zero : z^2 + φ p*z + φ q = 0) : 3*U*z+V = 0 := by
    dsimp [U,V]; rw [lifted] at *
    linear_combination 3*(z^2-φ p*z+(2*φ A+(φ p)^2-φ q))*zero - root
  have lx := remnd x fx (sumzero x (.inl rfl))
  have ly := remnd y fy (sumzero y (.inr rfl))
  have both : U*(x-y) = 0 := by linear_combination (lx-ly)/3
  have uz : U = 0 := (mul_eq_zero.mp both).resolve_right (sub_ne_zero.mpr hxy)
  have vz : V = 0 := by simpa [uz] using lx
  refine ⟨p,q,r,middle,φ.injective ?_,φ.injective ?_⟩
  · simpa only [map_mul,map_sub,map_ofNat] using sub_eq_zero.mp uz
  · simpa only [map_neg,map_pow,map_mul,map_ofNat] using eq_neg_of_add_eq_zero_left vz

end OMA.LevelThreePair

/- The registered level-three moduli criterion, including the rational factorization branch. -/
namespace OMA.LevelThreeGalois
open WeierstrassCurve WeierstrassCurve.Affine OMA.ThreeInvariant OMA.LevelThreeDiscriminant
open scoped AddSubgroup Classical
noncomputable section

private abbrev short (A B : ℚ) : Affine ℚ := ⟨0,0,0,A,B⟩

theorem rational_factors (A B : ℚ) [(short A B).IsElliptic]
    (irreducible : ¬∃ H : AddSubgroup (short A B).galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ z ∈ H, (short A B).galoisRepresentation.ρ σ z ∈ H)
    (commutes : ∀ σ τ : Field.absoluteGaloisGroup ℚ,
          (∀ w : K, w^2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) →
          ∀ z : (short A B).galoisRepresentation.V, 3 • z = 0 →
            (short A B).galoisRepresentation.ρ σ ((short A B).galoisRepresentation.ρ τ z) =
              (short A B).galoisRepresentation.ρ τ ((short A B).galoisRepresentation.ρ σ z)) :
    ∃ p q r : ℚ, q+r-p^2=2*A ∧ p*(r-q)=4*B ∧ 3*q*r= -A^2 := by
  classical
  let W := short A B
  let S := W⁄K
  let φ := algebraMap ℚ K
  let D := 4*A^3+27*B^2
  have hdisc : W.Δ = -16*D := by
    simp [W,D,WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have d0 : D ≠ 0 := fun h => W.isUnit_Δ.ne_zero (by rw [hdisc,h,mul_zero])
  have den : φ D = 4*(φ A)^3+27*(φ B)^2 := by simp [D,φ]
  have ns : 4*(φ A)^3+27*(φ B)^2 ≠ 0 := by
    rw [←den]; exact fun h => d0 (φ.injective (h.trans φ.map_zero.symm))
  have h1 : S.a₁ = 0 := by simp [S,W,short,WeierstrassCurve.baseChange]
  have h2 : S.a₂ = 0 := by simp [S,W,short,WeierstrassCurve.baseChange]
  have h3 : S.a₃ = 0 := by simp [S,W,short,WeierstrassCurve.baseChange]
  let _ : S.IsElliptic := inferInstanceAs ((short A B).map (algebraMap ℚ K)).IsElliptic
  let _ : Module F (T W) := AddSubgroup.torsionBy.zmodModule
  obtain ⟨basis⟩ := OMA.LevelThreeTorsion.basis_three K S h1 h2 h3 ns
  let b : T W ≃ₗ[F] V := basis.equivFun.trans (LinearEquiv.finTwoArrow F F)
  let x := lineRoot W b
  let m := matrix W b
  have inj : Function.Injective x := line_injective W b
  have root (i : Fin 4) : 3*(x i)^4+6*φ A*(x i)^2+12*φ B*x i-(φ A)^2=0 := line_root W b i h1 h2 h3
  obtain ⟨s1,s2,s3,s4⟩ := OMA.LevelThreeRoots.vieta (φ A) (φ B) x inj root
  let v := vand (x 0) (x 1) (x 2) (x 3)
  let δ := 9*v / (16*φ D)
  have sq : δ^2 = -3 := by
    dsimp only [δ,v]; rw [den]
    exact square_root K (φ A) (φ B) _ _ _ _ ns s1 s2 s3 s4
  have fixed (σ : Gal) (d : det (m σ) = 1) (w : K) (hw : w^2 = -3) : σ w = w := by
    have mv : σ v = v := by
      calc
        σ v = vand (x (action (m σ) 0)) (x (action (m σ) 1)) (x (action (m σ) 2)) (x (action (m σ) 3)) := by
          simp only [v,vand,map_mul,map_sub,x,m,line_action]
        _ = v := by rw [vand_action x (m σ) (matrix_unit W b σ),if_pos d]
    have fd : σ δ = δ := by simp only [δ,map_div₀,map_mul,map_ofNat,σ.commutes,mv,φ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans sq.symm) with h | h
    · rwa [h]
    · rw [h,map_neg,fd]
  let G := Set.range m
  have closed : ∀ a ∈ G, ∀ d ∈ G, mul a d ∈ G := by
    rintro _ ⟨σ,rfl⟩ _ ⟨τ,rfl⟩
    exact ⟨τ.trans σ,(matrix_comp W b σ τ).symm⟩
  have units : ∀ a ∈ G, det a ≠ 0 := by rintro _ ⟨σ,rfl⟩; exact matrix_unit W b σ
  have commute : ∀ a ∈ G, det a = 1 → ∀ d ∈ G, det d = 1 → mul a d = mul d a := by
    rintro _ ⟨σ,rfl⟩ ds _ ⟨τ,rfl⟩ dt
    change mul (entries (onV W b σ)) (entries (onV W b τ)) = mul (entries (onV W b τ)) (entries (onV W b σ))
    rw [←entries_comp,←entries_comp]
    apply congrArg entries
    apply LinearMap.ext; intro z
    simp only [LinearMap.comp_apply,onV_apply,LinearEquiv.symm_apply_apply]
    apply congrArg b
    apply Subtype.ext
    exact commutes σ τ (fun w hw => ⟨fixed σ ds w hw,fixed τ dt w hw⟩) (b.symm z).val
      (AddSubgroup.torsionBy.nsmul_iff.mp (b.symm z).property)
  obtain ⟨c,cc,odd⟩ := OMA.LevelThreeConjugation.exists_involution
  have dc : det (m c) = -1 := by
    have nc : det (m c) ≠ 1 := fun d => odd δ sq (fixed c d δ sq)
    have two : ∀ a : F, a ≠ 0 → a ≠ 1 → a = -1 := by decide
    exact two _ (matrix_unit W b c) nc
  have invol : mul (m c) (m c) = (1,0,0,1) := by
    have cc' : c.trans c = AlgEquiv.refl := by ext z; exact cc z
    rw [show mul (m c) (m c) = m (c.trans c) from matrix_comp W b c c,cc']
    exact matrix_id W b
  rcases invariant_or_pair G closed units commute (m c) ⟨c,rfl⟩ dc invol with ⟨i,stable⟩ | ⟨i,j,diff,stable⟩
  · have xi (σ : Gal) : σ (x i) = x i :=
      (line_action W b σ i).trans (congrArg x (stable (m σ) ⟨σ,rfl⟩))
    let _ : IsAlgClosure ℚ K := ⟨AlgebraicClosure.isAlgClosed ℚ, AlgebraicClosure.isAlgebraic ℚ⟩
    let _ : Normal ℚ K := IsAlgClosure.normal ℚ K
    let _ : Algebra.IsSeparable ℚ K := inferInstanceAs (@Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ))
    let _ : IsGalois ℚ K := ⟨⟩
    obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x i)).mpr xi
    have rational : 3*r^4+6*A*r^2+12*B*r-A^2=0 := by
      apply φ.injective
      simp only [map_add,map_sub,map_mul,map_ofNat,map_pow,map_zero,show φ r = x i from hr]
      exact root i
    exact (irreducible (OMA.LevelThreeRoots.stable_subgroup_of_root A B r rational)).elim
  · apply OMA.LevelThreePair.factors_of_stable_pair A B (x i) (x j) (fun h => diff (inj h)) (root i) (root j)
    intro σ
    rw [show σ (x i) = x (action (m σ) i) from line_action W b σ i,
        show σ (x j) = x (action (m σ) j) from line_action W b σ j]
    rcases stable (m σ) ⟨σ,rfl⟩ with ⟨h,k⟩ | ⟨h,k⟩
    · exact .inl ⟨congrArg x h,congrArg x k⟩
    · exact .inr ⟨congrArg x h,congrArg x k⟩

end
end OMA.LevelThreeGalois

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R3.H2 := by
  intro A B W inst
  exact ⟨OMA.LevelThreeParameter.stable_three_parameter A B,OMA.LevelThreeGalois.rational_factors A B⟩
