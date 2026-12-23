import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-! The Kummer identity below uses the cochain argument from PR #150868. The rational point index formula comes from carterleffen’s rational weakBSD.R1. The finite certificate bounds the persistent dyadic dimension even when that dimension is positive. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R2

section

variable {B Z H : Type*} [AddCommGroup B] [AddCommGroup Z] [AddCommGroup H]

variable (d : B →+ Z) (f : Z →+ H) (L : AddSubgroup H) (m : ℕ)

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

theorem div2_four_ne_zero {Ω : Type*} [Field Ω] (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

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

theorem div2_Δ_eq {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, hb2, hb4, hb6] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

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

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) ((IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp)) (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))))).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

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

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] (W : Affine F)

/-- Exact cardinal identity for the local conditions in the registered problem. -/
theorem curve_count [W.IsElliptic] (n : ℕ) :
    let C := homogeneousCochains W.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π W.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let S (m : ℕ) :=
      let Z := W.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom m).ker
      Z ⧸ ((nsmulAddMonoidHom m).ker.map d).comap Z.subtype
    Nat.card (S (2^n)) =
      Nat.card ((W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2^n)).range)) * Nat.card ((nsmulAddMonoidHom (α := W.tateShafarevich) (2^n)).ker) := by
  dsimp only
  obtain ⟨e⟩ := points_equiv_kernel W
  rw [quotient_card_of_equiv e]
  exact kummer_count _ _ _ _
    (fun b => ConcreteCategory.congr_hom ((homogeneousCochains W.galoisRepresentation).toCycles_comp_homologyπ 0 1) b)
    (exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains W.galoisRepresentation) 0)
    (homologyπ_surjective (homogeneousCochains W.galoisRepresentation) 0) (divide_cochain W n)



open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

/-- At each height the rational-point quotient grows by at least two to the rank. -/
theorem point_lower {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] (j : ℕ) :
    2^Module.finrank ℤ G * (nsmulAddMonoidHom (α := G) (2^j)).range.index ≤
      (nsmulAddMonoidHom (α := G) (2^(j+1))).range.index := by
  let τ (i : ℕ) := (nsmulAddMonoidHom (α := G) (2^i)).range.relIndex
    (Submodule.torsion ℤ G).toAddSubgroup
  have inc : τ j ≤ τ (j+1) := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)
    (AddSubgroup.relIndex_dvd_of_le_left _ (range_nsmul_pow_succ_le 2 j))
  rw [index_range_nsmul_eq,index_range_nsmul_eq]
  change 2^_*(τ j*(2^j)^_) ≤ τ (j+1)*(2^(j+1))^_
  calc _ = τ j*(2^(j+1))^Module.finrank ℤ G := by rw [pow_succ,mul_pow]; ring
       _ ≤ _ := Nat.mul_le_mul_right _ inc

/-- Every persistent class occurs in the image of multiplication by 2^j on the next torsion layer. -/
theorem persistent_growth_lower {A : Type*} [AddCommGroup A] (j : ℕ)
    (hpos : 0 < Nat.card (nsmulAddMonoidHom (α := A) (2^(j+1))).ker) :
    let T (i : ℕ) := (nsmulAddMonoidHom (α := A) (2^i)).ker
    let V := {x : A // (2 : ℕ) • x=0 ∧ ∀ i : ℕ, ∃ y : A, (2^i : ℕ) • y=x}
    0 < Nat.card V ∧ Nat.card (T j)*Nat.card V ≤ Nat.card (T (j+1)) := by
  intro T V
  let f : T (j+1) →+ A := (nsmulAddMonoidHom (α := A) (2^j)).comp (T (j+1)).subtype
  let e : f.ker ≃ T j :=
    { toFun := fun x => ⟨x.1.1,x.2⟩
      invFun := fun x => ⟨⟨x.val, by
        change (2^(j+1) : ℕ) • x.val = 0
        rw [pow_succ',mul_smul,show (2^j : ℕ) • x.val = 0 from x.2,smul_zero]⟩,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count : Nat.card (T (j+1)) = Nat.card (T j)*Nat.card f.range := by
    rw [← Nat.card_congr e, ← AddSubgroup.index_ker f]
    exact f.ker.card_mul_index.symm
  change 0 < Nat.card (T (j+1)) at hpos
  rw [count] at hpos
  have hr : 0 < Nat.card f.range := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.mul_zero] at hpos; exact (Nat.lt_irrefl 0) hpos)
  letI : Finite f.range := (Nat.card_pos_iff.mp hr).2
  let inc (x : V) : f.range := ⟨x.val,by
    obtain ⟨y,hy⟩ := x.2.2 j
    exact ⟨⟨y,by change (2^(j+1) : ℕ) • y = 0; rw [pow_succ',mul_smul,hy]; exact x.2.1⟩,hy⟩⟩
  have hi : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun z : f.range => z.val) h)
  letI : Finite V := Finite.of_injective _ hi
  letI : Nonempty V := ⟨⟨0,by simp,fun _ => ⟨0,by simp⟩⟩⟩
  exact ⟨Nat.card_pos,count ▸ Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ hi)⟩

/-- A positive finite upper-layer order and a strict growth bound certify the corrected rank. -/
theorem rank_certificate {G A : Type*} [AddCommGroup G] [Module.Finite ℤ G] [AddCommGroup A]
    (a j : ℕ) :
    let D (i : ℕ) := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (2^i)).range)
    let T (i : ℕ) := Nat.card (nsmulAddMonoidHom (α := A) (2^i)).ker
    let V := {x : A // (2 : ℕ) • x=0 ∧ ∀ i : ℕ, ∃ y : A, (2^i : ℕ) • y=x}
    0 < D (j+1)*T (j+1) → D (j+1)*T (j+1) < 2^(a+2)*(D j*T j) →
      Module.finrank ℤ G + Nat.log 2 (Nat.card V) ≤ a+1 := by
  intro D T V hpos h
  let r := Module.finrank ℤ G
  have tp : 0 < T (j+1) := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.mul_zero] at hpos; exact (Nat.lt_irrefl 0) hpos)
  obtain ⟨hv,ht⟩ := persistent_growth_lower (A := A) j tp
  change 0 < Nat.card V at hv
  have hd : 2^r*D j ≤ D (j+1) := point_lower j
  have lower : (2^r*Nat.card V)*(D j*T j) ≤ D (j+1)*T (j+1) := by
    calc _ = (2^r*D j)*(T j*Nat.card V) := by ring
         _ ≤ _ := Nat.mul_le_mul hd ht
  have bound := Nat.lt_of_mul_lt_mul_right (lower.trans_lt h)
  have pw := (Nat.mul_le_mul_left (2^r) (Nat.pow_log_le_self 2 hv.ne')).trans_lt bound
  rw [← pow_add] at pw
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp pw
  change r + Nat.log 2 (Nat.card V) ≤ a+1
  omega

/-- A continuation with a finite, nonnegative central order. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = a

/-- Finite generation of the rational Mordell-Weil group. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- A single finite higher descent with growth strictly below the threshold
attached to the analytic order. Both groups use the registered local conditions. -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    let C := homogeneousCochains E.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π E.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let S (m : ℕ) :=
      let Z := E.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom m).ker
      Z ⧸ ((nsmulAddMonoidHom m).ker.map d).comap Z.subtype
    ∃ j : ℕ, 0 < Nat.card (S (2^(j+1))) ∧
      Nat.card (S (2^(j+1))) < 2^(a+2) * Nat.card (S (2^j))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro cont mw descent E hE high
  obtain ⟨L,a,hL,ha⟩ := cont E
  have two : 2 ≤ a := by
    by_contra! small
    have cases : a=0 ∨ a=1 := by omega
    exact high ⟨L,hL,cases.imp (fun h => by simpa [h] using ha) (fun h => by simpa [h] using ha)⟩
  letI := mw E
  obtain ⟨j,hpos,hlt⟩ := descent E L a hL ha two
  have c0 := curve_count E j
  have c1 := curve_count E (j+1)
  dsimp only at c0 c1
  rw [c1] at hpos hlt
  rw [c0] at hlt
  exact ⟨L,a,hL,ha,rank_certificate (G := E.Point) (A := E.tateShafarevich) a j hpos hlt⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R2
