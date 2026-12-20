import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R3.H2
-- Credit: @mythintios

/-
A one-sided dilation test through liftable first descent classes.

Compare the norm ratio at distances 2h and h to a positive integer
selected only modulo three by a finite count of liftable classes.
The integer need not equal the count. A pole gives a limiting ratio
at most one half and a zero germ gives ratio zero. Thus the same
quarter-unit tolerance rules out both and detects the parity of
the central order. No left sample or assumed finite limit is used.

The Kummer infrastructure below is reused from the merged reduction
WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2,
lines 8 through 485. It credits the cochain argument of PR #150868.
See Wiki declarations 2166619 through 2166638. The filtered formula
and the sampled comparison are separate from those helpers.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H2_R1

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve WeierstrassCurve.Affine
open Filter
open scoped Topology Classical
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3 (stable_intersection deep_multiplier)

/-- Existence alone, without a specified central order or functional equation. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation W L

/-- The comparison is required only along an unbounded set of depths.
The two arguments lie to the right of 1. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let C := homogeneousCochains W.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let Y := fun n : ℕ ↦
      let V := (W.tateShafarevich.comap f).map (nsmulAddMonoidHom (2^n)) ⊓
        (nsmulAddMonoidHom 2).ker
      Nat.card (V ⧸ ((nsmulAddMonoidHom 2).ker.map d).comap V.subtype)
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation W L →
      ∀ m : ℕ, ∃ n r : ℕ, m ≤ n ∧ 0 < Y n ∧ 0 < r ∧ Y n % 3 = r % 3 ∧
        let h := 1 / ((n : ℂ)+1)
        |‖L (1+2*h) / L (1+h)‖ - (r:ℝ)| < 1/4

section
section

variable {B Z H : Type*} [AddCommGroup B] [AddCommGroup Z] [AddCommGroup H]

variable (d : B →+ Z) (f : Z →+ H) (L : AddSubgroup H) (m : ℕ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L15-L101 (via LTS Wiki)
/-- Kummer exactness for the torsion subcomplex of an exact pair of differentials. -/
theorem kummer_count
    (hz : ∀ b, f (d b) = 0) (hex : ∀ z, f z = 0 → ∃ b, d b = z)
    (hf : Function.Surjective f) (hm : ∀ x : B, ∃ y, m • y = x) :
    let C := L.comap f ⊓ (nsmulAddMonoidHom m).ker
    let N := ((nsmulAddMonoidHom m).ker.map d).comap C.subtype
    Nat.card (C ⧸ N) = Nat.card (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range) *
      Nat.card (nsmulAddMonoidHom (α := L) m).ker := by
  let C := (L.comap f ⊓ (nsmulAddMonoidHom m).ker : AddSubgroup Z)
  let N := (((nsmulAddMonoidHom m).ker.map d).comap ((L.comap f ⊓ (nsmulAddMonoidHom m).ker : AddSubgroup Z)).subtype)
  let q : C →+ C ⧸ N := QuotientAddGroup.mk' N
  let p : C →+ (nsmulAddMonoidHom (α := L) m).ker :=
    { toFun := fun z => ⟨⟨f z.val, z.2.1⟩, Subtype.ext (by
        change m • f z.val = 0
        rw [← map_nsmul, show m • z.val = 0 from z.2.2, map_zero])⟩
      map_zero' := Subtype.ext (Subtype.ext f.map_zero)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (f.map_add _ _)) }
  let π : C ⧸ N →+ (nsmulAddMonoidHom (α := L) m).ker := QuotientAddGroup.lift N p (by
    rintro x ⟨t,ht,hx⟩
    apply Subtype.ext
    apply Subtype.ext
    change f x.val = 0
    rw [← (show d t = x.val from hx), hz])
  have onto : Function.Surjective π := by
    intro x
    obtain ⟨z,hz'⟩ := hf x.1.1
    have h0 : f (m • z) = 0 := by rw [map_nsmul,hz']; exact congrArg Subtype.val x.2
    obtain ⟨b,hb⟩ := hex _ h0
    obtain ⟨t,ht⟩ := hm b
    have hlocal : f (z - d t) = x.1.1 := by rw [map_sub,hz,sub_zero,hz']
    have htors : m • (z - d t) = 0 := by rw [nsmul_sub, ← map_nsmul, ht, hb, sub_self]
    exact ⟨q ⟨z-d t, (show f (z - d t) ∈ L from hlocal.symm ▸ x.1.2), htors⟩, Subtype.ext (Subtype.ext hlocal)⟩
  let D := ((nsmulAddMonoidHom (α := Z) m).ker).comap d
  let c : D →+ C := (d.comp D.subtype).codRestrict C (fun b => by
    exact ⟨show f (d b.val) ∈ L from (hz b.val).symm ▸ L.zero_mem, b.2⟩)
  let s : D →+ π.ker := (q.comp c).codRestrict π.ker (fun b => by
    apply Subtype.ext
    apply Subtype.ext
    exact hz b.val)
  let mult : D →+ d.ker :=
    ((nsmulAddMonoidHom (α := B) m).comp D.subtype).codRestrict _ (fun b => by
      change d (m • b.val) = 0
      rw [map_nsmul]
      exact b.2)
  let t : D →+ (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range) :=
    (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := d.ker) m).range).comp mult
  have hs : Function.Surjective s := by
    rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective N u
    have h0 : f z.val = 0 := congrArg (fun a : (nsmulAddMonoidHom (α := L) m).ker => a.1.1) hu
    obtain ⟨b,hb⟩ := hex _ h0
    exact ⟨⟨b, show d b ∈ (nsmulAddMonoidHom (α := Z) m).ker from hb.symm ▸ z.2.2⟩,
      Subtype.ext (congrArg q (Subtype.ext hb))⟩
  have ht : Function.Surjective t := by
    intro u
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    obtain ⟨b,hb⟩ := hm v.val
    have h0 : m • d b = 0 := by rw [← map_nsmul,hb]; exact v.2
    refine ⟨⟨b,h0⟩,?_⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hb)
  have keq : s.ker = t.ker := by
    ext b
    change s b = 0 ↔ t b = 0
    constructor
    · intro h
      have hq : q (c b) = 0 := congrArg Subtype.val h
      obtain ⟨v,hv,he⟩ := (QuotientAddGroup.eq_zero_iff ..).mp hq
      have hd : d (b.val - v) = 0 := by rw [map_sub, show d v = d b.val from he, sub_self]
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      exact ⟨⟨b.val-v,hd⟩, Subtype.ext (by
        change m • (b.val-v) = m • b.val
        rw [nsmul_sub, show m • v = 0 from hv, sub_zero])⟩
    · intro h
      obtain ⟨v,hv⟩ := (QuotientAddGroup.eq_zero_iff ..).mp h
      apply Subtype.ext
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      refine ⟨b.val-v.val, ?_, ?_⟩
      · change m • (b.val-v.val) = 0
        rw [nsmul_sub, show m • v.val = m • b.val from congrArg Subtype.val hv, sub_self]
      · change d (b.val-v.val) = d b.val
        rw [map_sub, show d v.val = 0 from v.2, sub_zero]
  have hcard : Nat.card π.ker = Nat.card ((d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range)) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective s hs).toEquiv,
        ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective t ht).toEquiv, keq]
  have h := π.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, hcard] at h
  exact h.symm

end

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
universe u v w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L109-L112 (via LTS Wiki)
theorem div2_four_ne_zero {Ω : Type*} [Field Ω] (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L114-L125 (via LTS Wiki)
theorem div2_equation_iff {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h
    apply mul_left_cancel₀ (div2_four_ne_zero h2)
    linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L127-L133 (via LTS Wiki)
theorem div2_Δ_eq {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, hb2, hb4, hb6] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L135-L200 (via LTS Wiki)
theorem div2_exists_half {Ω : Type*} [Field Ω] {W : Affine Ω} [W.IsElliptic] {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : Ω} (h : W.Nonsingular x y)
    {s₁ s₂ s₃ : Ω} (hs₁ : s₁ ^ 2 = x - e₁) (hs₂ : s₂ ^ 2 = x - e₂) (hs₃ : s₃ ^ 2 = x - e₃)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 2 * (s₁ * s₂ * s₃)) :
    ∃ hQ : W.Nonsingular (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃)
      ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃) + W.a₃) / 2),
      2 • Affine.Point.some _ _ hQ = Affine.Point.some x y h := by
  have heqiff := div2_equation_iff hb2 hb4 hb6 h2
  obtain rfl : e₁ = x - s₁ ^ 2 := by rw [hs₁]; ring
  obtain rfl : e₂ = x - s₂ ^ 2 := by rw [hs₂]; ring
  obtain rfl : e₃ = x - s₃ ^ 2 := by rw [hs₃]; ring
  have h4 := div2_four_ne_zero h2
  obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp⟩
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2 hb4
  rw [hα] at hb2
  rw [hα, hβ] at hb4
  have ha2 : W.a₂ = -(x - s₁ ^ 2 + (x - s₂ ^ 2) + (x - s₃ ^ 2)) - α ^ 2 :=
    mul_left_cancel₀ h4 (by linear_combination hb2)
  have ha4 : W.a₄ = (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₁ ^ 2) * (x - s₃ ^ 2) +
      (x - s₂ ^ 2) * (x - s₃ ^ 2) - 2 * α * β :=
    mul_left_cancel₀ h2 (by linear_combination hb4)
  have hyv : y = s₁ * s₂ * s₃ - α * x - β := by
    rw [hα, hβ] at hy
    exact mul_left_cancel₀ h2 (by linear_combination hy)
  set xQ := x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃ with hxQ
  have hYQ : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 =
      (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - α * xQ - β := by
    rw [hα, hβ]
    field_simp
    ring
  set yQ := (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 with hyQ
  have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := by
    intro a b hab h0
    apply hab
    rw [eq_neg_of_add_eq_zero_left h0]
    ring
  have hP : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
      (hsum fun hh ↦ h23 ?_) <;> rw [hh]
  have hEq : W.Equation xQ yQ := by
    rw [heqiff, hYQ, hα, hβ, hxQ]
    ring
  have hQ : W.Nonsingular xQ yQ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
  have hD : yQ - W.negY xQ yQ = 2 * ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃)) := by
    rw [Affine.negY, hYQ, hα, hβ]
    ring
  have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ by
    have h0 : yQ - W.negY xQ yQ = 0 := sub_eq_zero.mpr hh
    rw [hD] at h0
    exact mul_ne_zero h2 hP h0
  have hL : W.slope xQ xQ yQ yQ = s₁ + s₂ + s₃ - α := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
      hxQ]
    ring
  refine ⟨hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
  constructor
  · rw [ha2, hα, hxQ]
    ring
  · rw [ha2, hYQ, hyv, hα, hβ, hxQ]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L202-L217 (via LTS Wiki)
theorem div2_exists_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L219-L260 (via LTS Wiki)
theorem div2_two_nsmul_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : Affine Ω} [W.IsElliptic]
    (h2 : (2 : Ω) ≠ 0) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := div2_exists_vieta (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)
  have h4 := div2_four_ne_zero h2
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  have hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃) := by linear_combination h₂
  have hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by linear_combination h₁
  have hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃) := by linear_combination h₀
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  have h13 : e₁ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  have h23 : e₂ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [div2_Δ_eq hb2 hb4 hb6]
    ring
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (div2_equation_iff hb2 hb4 hb6 h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
    · obtain ⟨hQ, hQ2⟩ := div2_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁ hs₂ hs₃ hy
      exact ⟨_, hQ2⟩
    · have hs₁' : (-s₁) ^ 2 = x - e₁ := by rw [neg_sq, hs₁]
      obtain ⟨hQ, hQ2⟩ :=
        div2_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁' hs₂ hs₃ (by rw [hy]; ring)
      exact ⟨_, hQ2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L262-L288 (via LTS Wiki)
theorem iota_descent {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve.Affine F) (K : Type*) [Field K] [Algebra F K]
    [DecidableEq K] [IsGalois F K] :
    ∃ ι : E.Point →+ Affine.Point (E⁄K),
      Function.Injective ι ∧
      (∀ (σ : K ≃ₐ[F] K) (P : E.Point), Affine.Point.map (W' := E) σ.toAlgHom (ι P) = ι P) ∧
      (∀ X : Affine.Point (E⁄K),
        (∀ σ : K ≃ₐ[F] K, Affine.Point.map (W' := E) σ.toAlgHom X = X) →
          ∃ R : E.Point, ι R = X) := by
  refine ⟨Affine.Point.map (W' := E) (F := F) (Algebra.ofId F K),
    Affine.Point.map_injective _, fun σ P => ?_, fun X hX => ?_⟩
  · refine (Affine.Point.map_map (W' := E) (f := Algebra.ofId F K) (g := σ.toAlgHom)
      (P : (E⁄F).Point)).trans ?_
    rw [Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId F K)) (Algebra.ofId F K)]
    rfl
  · rcases X with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hxy : ∀ σ : K ≃ₐ[F] K, σ x = x ∧ σ y = y := fun σ => by
        have hσ := hX σ
        rw [Affine.Point.map_some, Affine.Point.some.injEq] at hσ
        exact hσ
      obtain ⟨a, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => (hxy σ).1
      obtain ⟨b, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ => (hxy σ).2
      have h' : (E⁄F).Nonsingular a b :=
        (E.baseChange_nonsingular (Algebra.ofId F K).injective a b).mp h
      exact ⟨Affine.Point.some a b h', rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L290-L300 (via LTS Wiki)
theorem ocl_coordinate_locallyConstant {K : Type*} [Field K] (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) :=
    continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L302-L314 (via LTS Wiki)
theorem ocl_orbit_locallyConstant {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
    (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) σ.toAlgHom Q) := by
  cases Q with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(ocl_coordinate_locallyConstant x).eventually_eq σ,
      (ocl_coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L321-L334 (via LTS Wiki)
theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L342-L351 (via LTS Wiki)
include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L353-L360 (via LTS Wiki)
include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L364-L368 (via LTS Wiki)
private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) ((IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp)) (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))))).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L370-L371 (via LTS Wiki)
theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L373-L375 (via LTS Wiki)
theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L383-L409 (via LTS Wiki)
omit [NumberField K] in
/-- A homogeneous zero-cochain is its equivariant orbit, determined by its value at 1. -/
theorem orbit_equiv : Nonempty (((homogeneousCochains E.galoisRepresentation).X 0) ≃+ E.galoisRepresentation) := by
  let X := E.galoisRepresentation
  let eval : (homogeneousCochains E.galoisRepresentation).X 0 →+ X :=
    { toFun := fun b => b.1 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have orb (b : (homogeneousCochains E.galoisRepresentation).X 0) (g : Field.absoluteGaloisGroup K) : X.ρ g (b.1 1) = b.1 g := by
    have h : X.ρ g (b.1 (g⁻¹ * g)) = b.1 g := DFunLike.congr_fun (b.2 g) g
    simpa using h
  refine ⟨AddEquiv.ofBijective eval ⟨?_,?_⟩⟩
  · intro b c h
    apply Subtype.ext
    ext g
    exact (orb b g).symm.trans ((congrArg (X.ρ g) h).trans (orb c g))
  · intro P
    have h : IsLocallyConstant (fun g : Field.absoluteGaloisGroup K => (X.ρ g P : X)) :=
      ocl_orbit_locallyConstant E P
    let u : C(Field.absoluteGaloisGroup K, X) := ⟨fun g => X.ρ g P,h.continuous⟩
    have hu : u ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
      intro g
      ext s
      change X.ρ g (X.ρ (g⁻¹ * s) P) = X.ρ s P
      rw [← show X.ρ (g * (g⁻¹ * s)) P = X.ρ g (X.ρ (g⁻¹ * s) P) by rw [map_mul]; rfl,
        mul_inv_cancel_left]
    exact ⟨⟨u,hu⟩, show X.ρ 1 P = P by rw [map_one]; rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L411-L425 (via LTS Wiki)
theorem divide_cochain [E.IsElliptic] (n : ℕ) (x : (homogeneousCochains E.galoisRepresentation).X 0) :
    ∃ y, (2^n : ℕ) • y = x := by
  obtain ⟨e⟩ := orbit_equiv E
  have : (E⁄(AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  induction n generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := div2_two_nsmul_eq (W := E⁄(AlgebraicClosure K)) two_ne_zero (e x)
    let v' : E.galoisRepresentation := v
    have hv' : (2 : ℕ) • v' = e x := hv
    obtain ⟨u,hu⟩ := ih (e.symm v')
    refine ⟨u, e.injective ?_⟩
    rw [pow_succ',mul_smul,hu,map_nsmul,e.apply_symm_apply]
    exact hv'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L428-L471 (via LTS Wiki)
/-- Constant equivariant zero-cochains are exactly the points over the ground field. -/
theorem points_equiv_kernel [DecidableEq K] :
    Nonempty (E.Point ≃+ (((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom)).ker) := by
  let C := (homogeneousCochains E.galoisRepresentation)
  let X := E.galoisRepresentation
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  obtain ⟨ι, hi, hfix, hdesc⟩ := iota_descent E (AlgebraicClosure K)
  let c (P : E.Point) : C.X 0 := ⟨ContinuousMap.const _ (ι P), fun g => by
    ext s
    exact hfix g P⟩
  have hd (b : C.X 0) (s t : Field.absoluteGaloisGroup K) :
      ((C.d 0 1).hom b).1 s t = b.1 t - b.1 s := by
    rw [homogeneousCochains.d_apply]
    rfl
  have hc (P : E.Point) : ((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom) (c P) = 0 := by
    apply iCycles_injective C 1
    rw [map_zero]
    change C.iCycles 1 (C.toCycles 0 1 (c P)) = 0
    rw [show C.iCycles 1 (C.toCycles 0 1 (c P)) = C.d 0 1 (c P) from
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) (c P)]
    apply Subtype.ext
    ext s t
    exact (hd _ s t).trans (sub_self _)
  let j : E.Point →+ (((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom)).ker :=
    { toFun := fun P => ⟨c P,hc P⟩
      map_zero' := by apply Subtype.ext; apply Subtype.ext; ext g; exact ι.map_zero
      map_add' := by intro p q; apply Subtype.ext; apply Subtype.ext; ext g; exact ι.map_add p q }
  refine ⟨AddEquiv.ofBijective j ⟨?_,?_⟩⟩
  · intro p q h
    exact hi (congrArg (fun b : (((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom)).ker => b.val.1 1) h)
  · rintro ⟨b,hb⟩
    have hdb : C.d 0 1 b = 0 := by
      rw [← show C.iCycles 1 (C.toCycles 0 1 b) = C.d 0 1 b from
        ConcreteCategory.congr_hom (C.toCycles_i 0 1) b, show C.toCycles 0 1 b = 0 from hb,map_zero]
    have hconst (g : Field.absoluteGaloisGroup K) : b.1 g = b.1 1 := by
      apply sub_eq_zero.mp
      rw [← hd b 1 g]
      exact congrArg (fun u : C.X 1 => u.1 1 g) hdb
    have hfixed (g : Field.absoluteGaloisGroup K) : X.ρ g (b.1 1) = b.1 1 := by
      have hg : X.ρ g (b.1 (g⁻¹ * g)) = b.1 g := DFunLike.congr_fun (b.2 g) g
      simpa using hg.trans (hconst g)
    obtain ⟨P,hP⟩ := hdesc (b.1 1) hfixed
    refine ⟨P, Subtype.ext (Subtype.ext ?_)⟩
    ext g
    exact hP.trans (hconst g).symm

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R2.lean#L475-L485 (via LTS Wiki)
theorem quotient_card_of_equiv (e : U ≃+ V) (m : ℕ) :
    Nat.card ((U ⧸ (nsmulAddMonoidHom (α := U) m).range)) = Nat.card ((V ⧸ (nsmulAddMonoidHom (α := V) m).range)) := by
  apply Nat.card_congr
  refine (QuotientAddGroup.congr _ _ e ?_).toEquiv
  ext v
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x, (map_nsmul e m x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨m • e.symm x, ⟨e.symm x,rfl⟩, ?_⟩
    exact (map_nsmul e m _).trans (congrArg (m • ·) (e.apply_symm_apply x))

end

/-- Liftability of a torsion cocycle is tested on its image in cohomology.
One correction by a divided coboundary makes a lift exact. -/
lemma liftable_comap {B Z H : Type*} [AddCommGroup B] [AddCommGroup Z] [AddCommGroup H]
    (d : B →+ Z) (f : Z →+ H) (L : AddSubgroup H) (m : ℕ)
    (hz : ∀ b, f (d b) = 0) (hex : ∀ z, f z = 0 → ∃ b, d b = z)
    (hf : Function.Surjective f) (hm : ∀ x : B, ∃ y, m • y = x) :
    (L.comap f).map (nsmulAddMonoidHom m) =
      (L.map (nsmulAddMonoidHom m)).comap f := by
  ext z
  change (∃ u, f u ∈ L ∧ m • u = z) ↔ ∃ y ∈ L, m • y = f z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨f u,hu,(map_nsmul f m u).symm⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨u,rfl⟩ := hf y
    obtain ⟨v,hv⟩ := hex (z - m • u) (by rw [map_sub,map_nsmul,h,sub_self])
    obtain ⟨w,hw⟩ := hm v
    exact ⟨u + d w,by rw [map_add,hz,add_zero]; exact hy,
      by rw [smul_add,← map_nsmul,hw,hv,add_sub_cancel]⟩

lemma torsion_image_size {H : Type*} [AddCommGroup H] (L : AddSubgroup H) (m : ℕ) :
    let D := L.map (nsmulAddMonoidHom m)
    Nat.card (nsmulAddMonoidHom (α := D) 2).ker =
      Nat.card ((nsmulAddMonoidHom (α := L) 2).ker ⊓
        (nsmulAddMonoidHom (α := L) m).range : AddSubgroup L) := by
  intro D
  have le : D ≤ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact L.nsmul_mem hx _
  let U := (nsmulAddMonoidHom (α := D) 2).ker
  let V := (nsmulAddMonoidHom (α := L) 2).ker ⊓
      (nsmulAddMonoidHom (α := L) m).range
  let g : U → V := fun x ↦ ⟨⟨x.val.val, le x.val.property⟩,
    Subtype.ext (congrArg D.subtype (AddMonoidHom.mem_ker.mp x.property)), by
      obtain ⟨y,hy,h⟩ := x.val.property
      exact ⟨⟨y,hy⟩,Subtype.ext h⟩⟩
  have gi : Function.Injective g := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : V ↦ z.val.val) h))
  have gs : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := y.property.2
    have h : y.val.val ∈ D := ⟨x.val,x.property,congrArg L.subtype hx⟩
    exact ⟨⟨⟨y.val.val,h⟩,Subtype.ext (congrArg L.subtype
      (AddMonoidHom.mem_ker.mp y.property.1))⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨gi,gs⟩)

/-- Count the classes at level two which lift through level 2^(n+1).
The same two-torsion boundaries are factored out at every depth. -/
lemma liftable_count {B Z H : Type*} [AddCommGroup B] [AddCommGroup Z] [AddCommGroup H]
    (d : B →+ Z) (f : Z →+ H) (L : AddSubgroup H) (n : ℕ)
    (hz : ∀ b, f (d b) = 0) (hex : ∀ z, f z = 0 → ∃ b, d b = z)
    (hf : Function.Surjective f) (hm : ∀ i : ℕ, ∀ x : B, ∃ y, (2^i : ℕ) • y = x) :
    let V := (L.comap f).map (nsmulAddMonoidHom (2^n)) ⊓ (nsmulAddMonoidHom 2).ker
    let N := ((nsmulAddMonoidHom 2).ker.map d).comap V.subtype
    Nat.card (V ⧸ N) =
      Nat.card (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) 2).range) *
      Nat.card ((nsmulAddMonoidHom (α := L) 2).ker ⊓
        (nsmulAddMonoidHom (α := L) (2^n)).range : AddSubgroup L) := by
  rw [liftable_comap d f L _ hz hex hf (hm n), ← torsion_image_size]
  exact kummer_count _ _ _ _ hz hex hf (by simpa only [pow_one] using hm 1)

/-- A filtered Kummer formula. We count liftable classes at depth one,
not all classes at the higher level. -/
lemma curve_layer {F : Type*} [Field F] [NumberField F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℕ) :
    let C := homogeneousCochains W.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let V := (W.tateShafarevich.comap f).map (nsmulAddMonoidHom (2^n)) ⊓
        (nsmulAddMonoidHom 2).ker
    let N := ((nsmulAddMonoidHom 2).ker.map d).comap V.subtype
    Nat.card (V ⧸ N) =
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) *
      Nat.card ((nsmulAddMonoidHom (α := W.tateShafarevich) 2).ker ⊓
        (nsmulAddMonoidHom (α := W.tateShafarevich) (2^n)).range :
          AddSubgroup W.tateShafarevich) := by
  dsimp only
  obtain ⟨e⟩ := points_equiv_kernel W
  rw [quotient_card_of_equiv e]
  exact liftable_count _ _ _ _
    (fun b ↦ ConcreteCategory.congr_hom
      ((homogeneousCochains W.galoisRepresentation).toCycles_comp_homologyπ 0 1) b)
    (exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains W.galoisRepresentation) 0)
    (homologyπ_surjective (homogeneousCochains W.galoisRepresentation) 0) (divide_cochain W)

lemma short_elliptic (A B : ℤ) (hd : 4*A^3+27*B^2 ≠ 0) :
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    W.IsElliptic := by
  intro W
  have hd' : 4 * (A : ℚ)^3 + 27 * (B : ℚ)^2 ≠ 0 := by exact_mod_cast hd
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have eq : W.Δ = -16 * (4 * (A : ℚ)^3 + 27 * (B : ℚ)^2) := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [eq]
  exact mul_ne_zero (by norm_num) hd'

/-- Both probes approach from the right, at distances in ratio two. -/
lemma probes :
    let h := fun n : ℕ ↦ 1 / ((n : ℂ) + 1)
    Tendsto (fun n ↦ 1 + 2 * h n) atTop (𝓝[≠] (1 : ℂ)) ∧
    Tendsto (fun n ↦ 1 + h n) atTop (𝓝[≠] (1 : ℂ)) := by
  intro h
  have hz : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : h n ≠ 0 := one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_const_nhds (x := (1:ℂ))).add (hz.const_mul 2),?_⟩
    exact Eventually.of_forall fun n ↦ show 1 + 2 * h n ≠ 1 from fun hn ↦
      mul_ne_zero (by norm_num) (hp n) (add_eq_left.mp hn)
  · refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := (1:ℂ))).add hz,?_⟩
    exact Eventually.of_forall fun n ↦ show 1 + h n ≠ 1 from fun hn ↦
      hp n (add_eq_left.mp hn)

/-- A pole is allowed here. Its limiting ratio is at most one half. -/
lemma scale_limit {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    (z : ℤ) (ho : meromorphicOrderAt L 1 = z) :
    let h := fun n : ℕ ↦ 1 / ((n : ℂ) + 1)
    Tendsto (fun n ↦ ‖L (1 + 2*h n) / L (1 + h n)‖) atTop (𝓝 ((2 : ℝ)^z)) := by
  intro h
  obtain ⟨g,hg,hne,he⟩ := (meromorphicOrderAt_eq_int_iff hL).mp ho
  obtain ⟨far,near⟩ := probes
  have a := hg.continuousAt.tendsto.comp (far.mono_right nhdsWithin_le_nhds)
  have b := hg.continuousAt.tendsto.comp (near.mono_right nhdsWithin_le_nhds)
  have r := (a.div b hne).const_mul ((2 : ℂ)^z)
  rw [div_self hne,mul_one] at r
  have t : Tendsto (fun n ↦ L (1 + 2*h n) / L (1 + h n)) atTop (𝓝 ((2 : ℂ)^z)) := by
    apply r.congr'
    filter_upwards [far.eventually he,near.eventually he] with n hn hp
    change (2 : ℂ)^z * (g (1+2*h n) / g (1+h n)) = L (1+2*h n) / L (1+h n)
    change L (1+2*h n) = (1+2*h n-1)^z • g (1+2*h n) at hn
    change L (1+h n) = (1+h n-1)^z • g (1+h n) at hp
    rw [hn,hp]
    have hh : h n ≠ 0 := one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
    simp only [smul_eq_mul,add_sub_cancel_left,mul_zpow]
    rw [mul_assoc,mul_div_assoc,mul_div_mul_left _ _ (zpow_ne_zero z hh)]
  simpa [norm_zpow] using t.norm

lemma pow_residue (n : ℕ) : (2:ℕ)^n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split_ifs <;> first | decide | omega

/-- The count need only select a residue class, not an integer of prescribed size.
The same open window excludes poles, the zero germ and a wrong parity. -/
lemma cofinal_iff {L : ℂ → ℂ} (hL : MeromorphicAt L 1) (Y : ℕ → ℕ)
    (e : ℕ) (he : ∀ᶠ n in atTop, Y n = 2^e) :
    let h := fun n : ℕ ↦ 1 / ((n : ℂ)+1)
    let x := fun n ↦ ‖L (1+2*h n) / L (1+h n)‖
    (∀ m : ℕ, ∃ n r : ℕ, m ≤ n ∧ 0 < Y n ∧ 0 < r ∧
       Y n % 3 = r % 3 ∧ |x n - (r:ℝ)| < 1/4) ↔
    ∃ d : ℕ, meromorphicOrderAt L 1 = d ∧ e % 2 = d % 2 := by
  intro h x
  constructor
  · intro tests
    have ht : meromorphicOrderAt L 1 ≠ ⊤ := by
      intro htop
      obtain ⟨m,hm⟩ := eventually_atTop.1 (probes.1.eventually
        (meromorphicOrderAt_eq_top_iff.mp htop))
      obtain ⟨n,r,hge,_,hr,_,hx⟩ := tests m
      have hx0 : x n = 0 := by
        unfold x h
        rw [hm n hge,zero_div,norm_zero]
      have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
      linarith [(abs_lt.mp hx).1]
    obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp ht
    have t : Tendsto x atTop (𝓝 ((2:ℝ)^z)) := scale_limit hL z hz.symm
    obtain ⟨m,hm⟩ := eventually_atTop.1 (he.and
      (Metric.tendsto_nhds.mp t (1/4) (by norm_num)))
    obtain ⟨n,r,hge,_,hr,hc,hx⟩ := tests m
    obtain ⟨hy,hd⟩ := hm n hge
    rw [Real.dist_eq] at hd
    obtain ⟨ha,hb⟩ := abs_lt.mp hd
    obtain ⟨hc',hd'⟩ := abs_lt.mp hx
    have hn : 0 ≤ z := by
      by_contra! neg
      have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
      have h2 : (2:ℝ)^z ≤ (2:ℝ)^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h2
      linarith
    lift z to ℕ using hn
    rw [zpow_natCast] at ha hb
    have eq : (2:ℕ)^z = r := by
      rcases lt_trichotomy ((2:ℕ)^z) r with hlt|hrr|hgt
      · have hl : (2:ℝ)^z + 1 ≤ r := by exact_mod_cast hlt
        linarith
      · exact hrr
      · have hl : (r:ℝ) + 1 ≤ 2^z := by exact_mod_cast hgt
        linarith
    refine ⟨z,hz.symm,?_⟩
    rw [hy,← eq,pow_residue,pow_residue] at hc
    split_ifs at hc <;> omega
  · rintro ⟨d,hd,hp⟩ m
    have t : Tendsto x atTop (𝓝 ((2:ℝ)^d)) := by
      simpa only [zpow_natCast] using scale_limit hL (d:ℤ) hd
    obtain ⟨n,hge,hy,hx⟩ := ((eventually_ge_atTop m).and (he.and
        (Metric.tendsto_nhds.mp t (1/4) (by norm_num)))).exists
    refine ⟨n,2^d,hge,by rw [hy]; positivity,by positivity,?_,?_⟩
    · rw [hy,pow_residue,pow_residue,hp]
    · simpa only [Real.dist_eq,Nat.cast_pow,Nat.cast_ofNat] using hx

/-- Even a single positive liftable count suffices to recover the
eventual exponent. No finiteness of all of Sha is needed. -/
lemma stable_count {G S : Type*} [AddCommGroup G] [AddCommGroup S] (Y : ℕ → ℕ) :
    let q := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
        (nsmulAddMonoidHom (α := S) (2^n)).range
    (∀ n, Y n = q * Nat.card (T n)) → (∃ k, 0 < Y k) →
      ∃ e : ℕ, q * Nat.card (⨅ n, T n : AddSubgroup S) = 2^e ∧
        ∀ᶠ n in atTop, Y n = 2^e := by
  rintro q T hY ⟨k,hk⟩
  rw [hY] at hk
  have hq := Nat.finite_of_card_ne_zero (left_ne_zero_of_mul hk.ne')
  have hfin := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul hk.ne')
  have anti : Antitone T := antitone_nat_of_succ_le fun i ↦
    inf_le_inf_left _ (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le 2 i)
  let D := ⨅ n, T n
  have le : D ≤ (nsmulAddMonoidHom (α := S) 2).ker :=
    (iInf_le T k).trans inf_le_left
  have fd : Finite D := @Finite.of_injective _ _ hfin _ (AddSubgroup.inclusion_injective (iInf_le T k))
  obtain ⟨e,he⟩ := deep_multiplier hq D le fd
  refine ⟨e,he,?_⟩
  let V := fun n ↦ T (k+n)
  have dec : Antitone V := fun _ _ h ↦ anti (Nat.add_le_add_left h k)
  obtain ⟨N,hs⟩ := stable_intersection V dec hfin
  have eq : (⨅ n, V n) = D := by
    refine le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun i ↦ iInf_le T (k+i))
    exact (iInf_le V i).trans (anti (Nat.le_add_left i k))
  filter_upwards [eventually_ge_atTop (k+N)] with n hn
  have ht : T n = D := by
    rw [← eq,← hs (n-k) (by omega)]
    unfold V
    rw [Nat.add_sub_of_le (by omega : k ≤ n)]
  rw [hY,ht]
  exact he

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3.H2 := by
  intro analytic tests A B hd hp hr W S q T
  have : W.IsElliptic := short_elliptic A B hd
  obtain ⟨L,hL⟩ := analytic A B hd hp hr
  have runs := tests A B hd hp hr L hL
  let C := homogeneousCochains W.galoisRepresentation
  let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
  let Y := fun n : ℕ ↦
    let V := (W.tateShafarevich.comap f).map (nsmulAddMonoidHom (2^n)) ⊓
      (nsmulAddMonoidHom 2).ker
    Nat.card (V ⧸ ((nsmulAddMonoidHom 2).ker.map d).comap V.subtype)
  obtain ⟨k,_,_,hk,_⟩ := runs 0
  obtain ⟨e,he,hev⟩ := stable_count (G := W.Point) (S := S) Y
    (curve_layer W) ⟨k,hk⟩
  obtain ⟨a,ha,hp'⟩ := (cofinal_iff (hL.1 1) Y e hev).mp runs
  refine ⟨L,a,hL,ha,?_⟩
  change q * Nat.card (⨅ n, T n : AddSubgroup S) = 2^e at he
  rw [he,Nat.log_pow (by decide : 1 < 2)]
  exact hp'

/-- Under the exact first-layer result already credited in #156250,
the two inputs are necessary as well as sufficient. Uniqueness of
meromorphic continuation is used only on a punctured neighborhood. -/
lemma exact_test (first : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3.H1) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h ↦ ⟨?_,?_⟩,fun p ↦ main p.1 p.2⟩
  · intro A B hd hp hr W
    obtain ⟨L,_,hL,_⟩ := h A B hd hp hr
    exact ⟨L,hL⟩
  · intro A B hd hp hr W C d f Y L hL
    have : W.IsElliptic := short_elliptic A B hd
    obtain ⟨L',a,hL',ha,hp'⟩ := h A B hd hp hr
    have ha' : meromorphicOrderAt L 1 = a :=
      (meromorphicOrderAt_congr (hL.unique hL' 1)).trans ha
    obtain ⟨hq,hs⟩ := first A B hd hp hr
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
        (nsmulAddMonoidHom (α := S) (2^n)).range
    have ft : Finite (T 0) := @Finite.of_injective _ _ hs _
      (AddSubgroup.inclusion_injective
        (show T 0 ≤ (nsmulAddMonoidHom (α := S) 2).ker from inf_le_left))
    have eq (n) : Y n = q * Nat.card (T n) := curve_layer W n
    have hy : 0 < Y 0 := by
      rw [eq]
      exact Nat.mul_pos Nat.card_pos Nat.card_pos
    obtain ⟨e,he,hev⟩ := stable_count (G := W.Point) (S := S) Y eq ⟨0,hy⟩
    change Nat.log 2 (q * Nat.card (⨅ n, T n : AddSubgroup S)) % 2 = a % 2 at hp'
    change q * Nat.card (⨅ n, T n : AddSubgroup S) = 2^e at he
    rw [he,Nat.log_pow (by decide : 1 < 2)] at hp'
    exact (cofinal_iff (hL.1 1) Y e hev).mpr ⟨a,ha',hp'⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3_H2_R1
