/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), statement commit 3a307ff0b090d6da27173ef25041fea231881b3d, based on the MathOverflow question by N. Kumar (https://mathoverflow.net/questions/229101).
Proof adapted from Evan Smith (@evnsnclr), incorporating Apache-2.0 Mathlib work by Seewoo Lee, lefttosolve2/open-math-agents PR #227132.
Source: https://github.com/evnsnclr/open-math-agents/blob/90c73319528bddff4d899e81dee9863fcc96f88e/proofs/mo-229101.lean
Source commit: 90c73319528bddff4d899e81dee9863fcc96f88e
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_229101

/- Crux. Let Δ be the weight 12 cusp form CuspForm.discriminant, and let
   τ(n) = (UpperHalfPlane.qExpansion 1 (Δ : ℍ → ℂ)).coeff n for every n : ℕ.
   For every p : ℕ, if p.Prime and p ≠ 2, there exists b : ℤ such that
   τ(p) = (b : ℂ) and (b : ZMod 4) = (p : ZMod 4) + 1. -/

open OMA.S_mo_229101
open Finset.HasAntidiagonal

open WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical

private def cubic {K : Type*} [CommRing K] (W : WeierstrassCurve K) (x : K) : K :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

private def cubicDeriv {K : Type*} [CommRing K] (W : WeierstrassCurve K) (x : K) : K :=
  12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄

private lemma coordinate_equation {K : Type*} [Field K] (W : WeierstrassCurve K)
    (x y : K) (h₂ : (2 : K) ≠ 0) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = cubic W x := by
  rw [Affine.equation_iff]
  simp only [cubic, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · apply (mul_left_cancel₀ (pow_ne_zero 2 h₂ : (2 : K) ^ 2 ≠ 0))
    linear_combination h

private lemma two_torsion_point {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : (2 : K) ≠ 0) {r : K} (hr : cubic W r = 0) :
    ∃ (y : K) (_h : W.toAffine.Nonsingular r y),
      y = W.toAffine.negY r y := by
  classical
  let y := -(W.a₁ * r + W.a₃) / 2
  have hy : 2 * y + W.a₁ * r + W.a₃ = 0 := by dsimp [y]; field_simp; ring
  have hp : W.toAffine.Nonsingular r y := by
    apply Affine.equation_iff_nonsingular.mp
    rw [coordinate_equation W _ _ h₂, hy, hr, zero_pow (by decide)]
  refine ⟨y, hp, ?_⟩
  change y = -y - W.a₁ * r - W.a₃
  linear_combination hy

private lemma order_two_of_nsmul {G : Type*} [AddMonoid G] {x : G}
    (h₀ : x ≠ 0) (h₂ : (2 : ℕ) • x = 0) : addOrderOf x = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact addOrderOf_eq_prime_pow (p := 2) (n := 0) (by simpa) h₂

private lemma four_dvd_of_two_torsion {G : Type*} [AddCommGroup G] [Finite G] {x y : G}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hx2 : (2 : ℕ) • x = 0) (hy2 : (2 : ℕ) • y = 0) : 4 ∣ Nat.card G := by
  let H := AddSubgroup.zmultiples x
  have hH : Nat.card H = 2 := (Nat.card_zmultiples x).trans (order_two_of_nsmul hx hx2)
  let z : G ⧸ H := QuotientAddGroup.mk' H y
  have hz : z ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff y).mp hz)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, k = a * 2 + k % 2 := ⟨k / 2, by omega⟩
    nth_rw 1 [ha] at hk
    have hx2' : (2 : ℤ) • x = 0 := (natCast_zsmul x 2).trans hx2
    rw [add_zsmul, mul_zsmul, hx2', zsmul_zero, zero_add] at hk
    have hk' : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk' with hi | hi
    · exact hy (by simpa [hi] using hk.symm)
    · exact hxy (by simpa [hi] using hk)
  have hz2 : (2 : ℕ) • z = 0 := by
    rw [show z = QuotientAddGroup.mk' H y from rfl, ← map_nsmul, hy2, map_zero]
  let := Fintype.ofFinite (G ⧸ H)
  have hd : 2 ∣ H.index := by
    change 2 ∣ Nat.card (G ⧸ H)
    rw [Nat.card_eq_fintype_card, ← order_two_of_nsmul hz hz2]
    exact addOrderOf_dvd_card
  rw [← H.card_mul_index, hH]
  exact Nat.mul_dvd_mul_left 2 hd

private instance finitePoints {K : Type*} [Field K] [Finite K] (W : WeierstrassCurve K) :
    Finite W.toAffine.Point := by
  apply Finite.of_injective (fun P : W.toAffine.Point => match P with
    | .zero => (none : Option (K × K))
    | .some x y _ => some (x, y))
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) he
  · rfl
  · cases he
  · cases he
  · cases he
    rfl

private lemma four_dvd_of_half {K : Type*} [Field K] [Finite K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : (2 : K) ≠ 0) {r c d : K}
    (hr : cubic W r = 0) (hc : cubicDeriv W r = 4 * c ^ 2)
    (hc₀ : c ≠ 0) (hd₀ : d ≠ 0) (hd : d ^ 2 = 12 * r + W.b₂ + 8 * c) :
    4 ∣ Nat.card W.toAffine.Point := by
  classical
  let x := r + c
  let y := (c * d - W.a₁ * x - W.a₃) / 2
  let L := (d - W.a₁) / 2
  have hy : 2 * y + W.a₁ * x + W.a₃ = c * d := by dsimp [y]; field_simp; ring
  have hcx : cubic W x = c ^ 2 * d ^ 2 := by
    dsimp [x]; unfold cubic at hr ⊢; unfold cubicDeriv at hc
    linear_combination hr + c * hc - c ^ 2 * hd
  have hn : W.toAffine.Nonsingular x y := by
    apply Affine.equation_iff_nonsingular.mp
    rw [coordinate_equation W _ _ h₂, hy, hcx, mul_pow]
  have hne : y ≠ W.toAffine.negY x y := by
    intro h
    unfold Affine.negY at h
    have hcd : c * d = 0 := by linear_combination -hy + h
    exact (mul_ne_zero hc₀ hd₀) hcd
  have hslope : W.toAffine.slope x x y y = L := by
    rw [Affine.slope_of_Y_ne rfl hne]
    have hh : y - W.toAffine.negY x y = c * d := by
      unfold Affine.negY; linear_combination hy
    rw [hh]
    apply (div_eq_iff (mul_ne_zero hc₀ hd₀)).2
    apply (mul_left_cancel₀ (show (2 : K) ≠ 0 from h₂))
    dsimp [L]
    rw [show (2 : K) * ((d - W.a₁) / 2 * (c * d)) = (d - W.a₁) * (c * d) by field_simp]
    dsimp [x] at hy ⊢
    unfold cubicDeriv at hc
    simp only [b₂, b₄] at hc hd
    change (2 : K) * (3 * (r + c) ^ 2 + 2 * W.a₂ * (r + c) + W.a₄ - W.a₁ * y) = _
    linear_combination (norm := skip) (1 / 2 : K) * hc - c * hd - W.a₁ * hy
    field_simp [h₂]
    ring
  have haddX : W.toAffine.addX x x L = r := by
    unfold Affine.addX
    dsimp [L, x]
    unfold b₂ at hd
    apply (mul_left_cancel₀ (pow_ne_zero 2 h₂ : (2 : K) ^ 2 ≠ 0))
    change (2 : K) ^ 2 * (((d - W.a₁) / 2) ^ 2 + W.a₁ * ((d - W.a₁) / 2) - W.a₂ - (r + c) - (r + c)) = _
    linear_combination (norm := skip) hd
    field_simp [h₂]
    ring
  let P : W.toAffine.Point := Affine.Point.some x y hn
  have hp2 : (2 : ℕ) • P ≠ 0 := by
    rw [two_nsmul, show P = Affine.Point.some x y hn from rfl, Affine.Point.add_of_Y_ne hne]
    exact Affine.Point.some_ne_zero _
  have hp4 : (4 : ℕ) • P = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, mul_nsmul, two_nsmul P,
      show P = Affine.Point.some x y hn from rfl, Affine.Point.add_of_Y_ne hne]
    rw [two_nsmul]
    apply Affine.Point.add_of_Y_eq rfl
    let y' := W.toAffine.addY x x y (W.toAffine.slope x x y y)
    let x' := W.toAffine.addX x x (W.toAffine.slope x x y y)
    have hx' : x' = r := by simpa only [x', hslope] using haddX
    have he : W.toAffine.Equation x' y' := (Affine.nonsingular_add hn hn
      (fun h => hne h.2)).1
    rw [coordinate_equation W _ _ h₂, hx', hr, pow_eq_zero_iff (by decide)] at he
    change y' = W.toAffine.negY x' y'
    unfold Affine.negY
    rw [hx']
    linear_combination he
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : addOrderOf P = 4 := addOrderOf_eq_prime_pow (p := 2) (n := 1) hp2 hp4
  let := Fintype.ofFinite W.toAffine.Point
  rw [Nat.card_eq_fintype_card, ← ho]
  exact addOrderOf_dvd_card

private lemma deriv_ne_zero_of_torsion {K : Type*} [Field K] (W : WeierstrassCurve K)
    (h₂ : (2 : K) ≠ 0) {r y : K} (hy : W.toAffine.Nonsingular r y)
    (hy' : y = W.toAffine.negY r y) : cubicDeriv W r ≠ 0 := by
  intro hc
  rw [Affine.nonsingular_iff'] at hy
  have hy0 : 2 * y + W.a₁ * r + W.a₃ = 0 := by
    change y = -y - W.a₁ * r - W.a₃ at hy'
    linear_combination hy'
  apply (hy.2.resolve_right (not_not_intro hy0))
  change W.a₁ * y - (3 * r ^ 2 + 2 * W.a₂ * r + W.a₄) = 0
  apply (mul_left_cancel₀ (pow_ne_zero 2 h₂ : (2 : K) ^ 2 ≠ 0))
  unfold cubicDeriv b₂ b₄ at hc
  linear_combination -hc + 2 * W.a₁ * hy0

private lemma four_dvd_of_root_and_square {K : Type*} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h₂ : (2 : K) ≠ 0) {r c : K}
    (hr : cubic W r = 0) (hc : cubicDeriv W r = 4 * c ^ 2) :
    4 ∣ Nat.card W.toAffine.Point := by
  classical
  obtain ⟨y, hy, hy2⟩ := two_torsion_point W h₂ hr
  have hc₀ : c ≠ 0 := by
    intro hc₀
    apply deriv_ne_zero_of_torsion W h₂ hy hy2
    simpa [hc₀] using hc
  let A := 12 * r + W.b₂
  have hnonzero (z : K) (hz : z ^ 2 = c ^ 2) : A + 8 * z ≠ 0 := by
    intro h
    have ht : cubic W (r + z) = 0 := by
      unfold A at h; unfold cubic at hr ⊢; unfold cubicDeriv at hc
      linear_combination hr + z * hc + z ^ 2 * h - 4 * z * hz
    obtain ⟨v, hv, hv2⟩ := two_torsion_point W h₂ ht
    apply deriv_ne_zero_of_torsion W h₂ hv hv2
    unfold A at h; unfold cubicDeriv at hc ⊢
    linear_combination hc + 2 * z * h - 4 * hz
  by_cases hs : IsSquare (A + 8 * c)
  · obtain ⟨d, hd⟩ := hs
    have hd' : d ^ 2 = 12 * r + W.b₂ + 8 * c := by simpa [pow_two, A] using hd.symm
    have hd₀ : d ≠ 0 := by
      intro h
      exact hnonzero c rfl (by simpa [h] using hd)
    exact four_dvd_of_half W h₂ hr hc hc₀ hd₀ hd'
  by_cases hs' : IsSquare (A + 8 * -c)
  · obtain ⟨d, hd⟩ := hs'
    have hd' : d ^ 2 = 12 * r + W.b₂ + 8 * -c := by simpa [pow_two, A] using hd.symm
    have hd₀ : d ≠ 0 := by
      intro h
      exact hnonzero (-c) (by ring) (by simpa [h] using hd)
    exact four_dvd_of_half W h₂ hr (by simpa using hc) (neg_ne_zero.mpr hc₀) hd₀ hd'
  have hprod : IsSquare ((A + 8 * c) * (A + 8 * -c)) := by
    apply (quadraticChar_one_iff_isSquare
      (mul_ne_zero (hnonzero c rfl) (hnonzero (-c) (by ring)))).mp
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hs,
      quadraticChar_neg_one_iff_not_isSquare.mpr hs']
    norm_num
  obtain ⟨d, hd⟩ := hprod
  let z := (d - A) / 8
  have h₈ : (8 : K) ≠ 0 := by
    rw [show (8 : K) = (2 : K) ^ 3 by ring]
    exact pow_ne_zero 3 h₂
  have hz' : 4 * z ^ 2 + A * z + 4 * c ^ 2 = 0 := by
    dsimp [z]
    apply (mul_left_cancel₀ (pow_ne_zero 2 h₈ : (8 : K) ^ 2 ≠ 0))
    linear_combination (norm := skip) -4 * hd
    field_simp [h₈]
    ring
  have hz : z ≠ 0 := by
    intro hz
    have h₄ : (4 : K) ≠ 0 := by
      rw [show (4 : K) = (2 : K) ^ 2 by ring]
      exact pow_ne_zero 2 h₂
    exact hc₀ (by simpa [hz, h₄] using hz')
  have hr' : cubic W (r + z) = 0 := by
    unfold A at hz'; unfold cubic at hr ⊢; unfold cubicDeriv at hc
    linear_combination hr + z * hc + z * hz'
  obtain ⟨y', hy', hy'2⟩ := two_torsion_point W h₂ hr'
  have hneq : (Affine.Point.some r y hy : W.toAffine.Point) ≠ Affine.Point.some (r + z) y' hy' := by
    intro he
    have hcoords : r = r + z := by injection he
    exact hz (by linear_combination -hcoords)
  exact four_dvd_of_two_torsion (Affine.Point.some_ne_zero hy) (Affine.Point.some_ne_zero hy')
    hneq (by rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq hy2)
    (by rw [two_nsmul]; exact Affine.Point.add_self_of_Y_eq hy'2)

private lemma map_cubic {K L : Type*} [CommRing K] [CommRing L]
    (W : WeierstrassCurve K) (φ : K →+* L) (x : K) :
    cubic (W.map φ) (φ x) = φ (cubic W x) := by
  simp [cubic, map_b₂, map_b₄, map_b₆, map_ofNat]

private lemma map_cubicDeriv {K L : Type*} [CommRing K] [CommRing L]
    (W : WeierstrassCurve K) (φ : K →+* L) (x : K) :
    cubicDeriv (W.map φ) (φ x) = φ (cubicDeriv W x) := by
  simp [cubicDeriv, map_b₂, map_b₄, map_ofNat]

private lemma order_four_coordinate {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {x y : K} (h : W.toAffine.Nonsingular x y)
    (ho : addOrderOf (Affine.Point.some x y h : W.toAffine.Point) = 4) :
    let r := ((cubicDeriv W x) ^ 2 / (4 * cubic W x) - W.b₂) / 4 - 2 * x
    cubic W r = 0 ∧ cubicDeriv W r = 4 * (x - r) ^ 2 := by
  classical
  let P : W.toAffine.Point := Affine.Point.some x y h
  have hP2 : (2 : ℕ) • P ≠ 0 := by
    intro h2
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
    rw [show addOrderOf P = 4 from ho] at hdiv
    omega
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    apply hP2
    rw [two_nsmul]
    exact Affine.Point.add_of_Y_eq rfl hy
  let l := W.toAffine.slope x x y y
  let R := W.toAffine.addX x x l
  let Y := W.toAffine.addY x x y l
  have hR : W.toAffine.Nonsingular R Y := Affine.nonsingular_add h h (fun hh => hy hh.2)
  have h2P : (2 : ℕ) • P = Affine.Point.some R Y hR := by
    rw [two_nsmul]
    exact Affine.Point.add_of_Y_ne hy
  have hyR : Y = W.toAffine.negY R Y := by
    by_contra hne
    have h4P : (4 : ℕ) • P = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, show addOrderOf P = 4 from ho]
    rw [show (4 : ℕ) = 2 * 2 by decide, mul_nsmul, h2P, two_nsmul,
      Affine.Point.add_of_Y_ne hne] at h4P
    exact Affine.Point.some_ne_zero _ h4P
  have hyR' : 2 * Y + W.a₁ * R + W.a₃ = 0 := by
    unfold Affine.negY at hyR
    linear_combination hyR
  have hcR : cubic W R = 0 := by
    simpa only [hyR', zero_pow (show (2 : ℕ) ≠ 0 by decide)] using
      ((coordinate_equation W R Y (by norm_num)).mp hR.1).symm
  let u := 2 * y + W.a₁ * x + W.a₃
  let t := 2 * l + W.a₁
  have hu : u ≠ 0 := by
    intro hu
    apply hy
    unfold Affine.negY
    dsimp [u] at hu
    linear_combination hu
  have hu2 : u ^ 2 = cubic W x := (coordinate_equation W x y (by norm_num)).mp h.1
  have ht : 2 * u * t = cubicDeriv W x := by
    have hd : y - W.toAffine.negY x y = u := by unfold Affine.negY; dsimp [u]; ring
    have hl : l * u = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      dsimp [l]
      rw [Affine.slope_of_Y_ne rfl hy, hd, div_mul_cancel₀ _ hu]
    simp only [t, cubicDeriv, b₂, b₄]
    dsimp [u] at hl ⊢
    linear_combination 4 * hl
  have htR : t ^ 2 = W.b₂ + 4 * R + 8 * x := by
    dsimp [t, R, b₂, Affine.addX]
    ring
  have hyR'' : u = (x - R) * t := by
    dsimp [Y] at hyR'
    simp only [Affine.addY, Affine.negY, Affine.negAddY] at hyR'
    dsimp [u, t]
    linear_combination -hyR'
  have hder : cubicDeriv W R = 4 * (x - R) ^ 2 := by
    have hm : cubicDeriv W x = 2 * (x - R) * t ^ 2 := by rw [← ht, hyR'']; ring
    rw [htR] at hm
    unfold cubicDeriv at hm ⊢
    linear_combination hm
  have hr : ((cubicDeriv W x) ^ 2 / (4 * cubic W x) - W.b₂) / 4 - 2 * x = R := by
    rw [← ht, ← hu2]
    rw [show (2 * u * t) ^ 2 / (4 * u ^ 2) = t ^ 2 by field_simp; ring]
    linear_combination (norm := skip) (1 / 4 : K) * htR
    field_simp
    ring
  dsimp only
  rw [hr]
  exact ⟨hcR, hder⟩

private lemma rational_root_and_square (W : WeierstrassCurve ℚ)
    (h : OMA.S_mo_229101.HasRationalCyclicFourIsogeny W) :
    ∃ r c : ℚ, cubic W r = 0 ∧ cubicDeriv W r = 4 * c ^ 2 := by
  obtain ⟨x, y, hy, ho⟩ := h
  let φ : ℚ →+* AlgebraicClosure ℚ := algebraMap _ _
  let r := ((cubicDeriv W x) ^ 2 / (4 * cubic W x) - W.b₂) / 4 - 2 * x
  have hmap : W.map φ = W.baseChange (AlgebraicClosure ℚ) := rfl
  have hh := order_four_coordinate (W.map φ) (x := φ x) (y := y) (hmap ▸ hy) ho
  have hrmap : ((cubicDeriv (W.map φ) (φ x)) ^ 2 / (4 * cubic (W.map φ) (φ x)) -
      (W.map φ).b₂) / 4 - 2 * φ x = φ r := by
    rw [map_cubic, map_cubicDeriv, map_b₂]
    simp only [r, map_sub, map_div₀, map_mul, map_pow, map_ofNat]
  dsimp only at hh
  rw [hrmap, map_cubic, map_cubicDeriv, ← map_zero φ] at hh
  refine ⟨r, x - r, φ.injective hh.1, φ.injective ?_⟩
  simpa only [map_mul, map_pow, map_sub, map_ofNat] using hh.2

open Polynomial

private lemma padic_residue_two_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    (2 : IsLocalRing.ResidueField ℤ_[p]) ≠ 0 := by
  intro h
  apply hp₂
  have hm := congrArg (PadicInt.residueField (p := p)) h
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
    exact_mod_cast (show (2 : ZMod p) = 0 from by simpa only [map_ofNat, map_zero] using hm))
  exact ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.out.ne_one

private lemma four_dvd_of_good_reduction (E : WeierstrassCurve ℚ)
    (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2)
    (hE : OMA.S_mo_229101.HasRationalCyclicFourIsogeny E)
    (hg : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) :
    4 ∣ Nat.card (((E.baseChange ℚ_[p]).minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point := by
  classical
  let W := E.baseChange ℚ_[p]
  let U := W.minimal ℤ_[p]
  let V := U.integralModel ℤ_[p]
  let C := (W.exists_isMinimal ℤ_[p]).choose
  let φ : ℚ →+* ℚ_[p] := algebraMap _ _
  let ψ : ℤ_[p] →+* ℚ_[p] := algebraMap _ _
  let ρ := IsLocalRing.residue ℤ_[p]
  have hU : C • W = U := rfl
  have hV : V.map ψ = U := baseChange_integralModel_eq ℤ_[p] U
  obtain ⟨r₀, c₀, hr₀, hc₀⟩ := rational_root_and_square E hE
  have hrW : cubic W (φ r₀) = 0 := by
    change cubic (E.map φ) (φ r₀) = 0
    rw [map_cubic, hr₀, map_zero]
  have hcW : cubicDeriv W (φ r₀) = 4 * (φ c₀) ^ 2 := by
    change cubicDeriv (E.map φ) (φ r₀) = _
    rw [map_cubicDeriv, hc₀]
    simp
  let v : ℚ_[p] := ↑(C.u⁻¹)
  let r := v ^ 2 * (φ r₀ - C.r)
  let c := v ^ 2 * φ c₀
  have hrU : cubic U r = 0 := by
    calc
      cubic U r = v ^ 6 * cubic W (φ r₀) := by
        rw [← hU]
        simp only [cubic, r, variableChange_b₂, variableChange_b₄, variableChange_b₆, v]
        ring
      _ = 0 := by rw [hrW, mul_zero]
  have hcU : cubicDeriv U r = 4 * c ^ 2 := by
    calc
      cubicDeriv U r = v ^ 4 * cubicDeriv W (φ r₀) := by
        rw [← hU]
        simp only [cubicDeriv, r, variableChange_b₂, variableChange_b₄, v]
        ring
      _ = _ := by rw [hcW]; dsimp [c]; ring
  have h₂ : (2 : IsLocalRing.ResidueField ℤ_[p]) ≠ 0 := padic_residue_two_ne_zero p hp₂
  have hunit : IsUnit (2 : ℤ_[p]) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [map_ofNat]; exact h₂)
  obtain ⟨u, hu⟩ := hunit
  let a : ℤ_[p] := ↑u⁻¹
  have ha : ψ a * 2 = 1 := by
    rw [← map_ofNat ψ 2, ← map_mul, ← hu]
    change ψ (↑u⁻¹ * ↑u) = 1
    rw [Units.inv_mul, map_one]
  have ha' : ψ a = 1 / 2 := (eq_div_iff (by norm_num)).2 ha
  have hb₂ : ψ V.b₂ = U.b₂ := by rw [← map_b₂, hV]
  have hb₄ : ψ V.b₄ = U.b₄ := by rw [← map_b₄, hV]
  have hb₆ : ψ V.b₆ = U.b₆ := by rw [← map_b₆, hV]
  obtain ⟨r', hr'⟩ : ∃ r' : ℤ_[p], ψ r' = r := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine ⟨X ^ 3 + (Polynomial.C (a ^ 2 * V.b₂) * X ^ 2 + Polynomial.C (a * V.b₄) * X +
      Polynomial.C (a ^ 2 * V.b₆)), monic_X_pow_add ?_, ?_⟩
    · apply lt_of_le_of_lt (degree_add_le_of_degree_le
        (degree_add_le_of_degree_le (degree_C_mul_X_pow_le 2 _)
          ((degree_C_mul_X_le _).trans (by norm_num)))
        (degree_C_le.trans (by norm_num)))
      norm_num
    · simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      change r ^ 3 + (ψ a ^ 2 * ψ V.b₂ * r ^ 2 + ψ a * ψ V.b₄ * r +
        ψ a ^ 2 * ψ V.b₆) = 0
      rw [ha', hb₂, hb₄, hb₆]
      unfold cubic at hrU
      linear_combination (1 / 4 : ℚ_[p]) * hrU
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ_[p], ψ c' = c := by
    apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (n := 2) (by decide)
    apply IsIntegrallyClosed.isIntegral_iff.mpr
    refine ⟨a ^ 2 * cubicDeriv V r', ?_⟩
    rw [map_mul, map_pow, ha', ← map_cubicDeriv, hV, hr', hcU]
    ring
  have hrV : cubic V r' = 0 := by
    apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
    change ψ (cubic V r') = ψ 0
    rw [← map_cubic, hV, hr', hrU, map_zero]
  have hcV : cubicDeriv V r' = 4 * c' ^ 2 := by
    apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
    change ψ (cubicDeriv V r') = ψ (4 * c' ^ 2)
    rw [← map_cubicDeriv, hV, hr', hcU]
    simp only [map_mul, map_pow, map_ofNat, hc']
  let : Fintype (IsLocalRing.ResidueField ℤ_[p]) :=
    Fintype.ofEquiv (ZMod p) PadicInt.residueField.symm.toEquiv
  let : (V.map ρ).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction ℤ_[p]).mp hg
  change 4 ∣ Nat.card (V.map ρ).toAffine.Point
  apply four_dvd_of_root_and_square (V.map ρ) h₂ (r := ρ r') (c := ρ c')
  · rw [map_cubic, hrV, map_zero]
  · rw [map_cubicDeriv, hcV, map_mul, map_pow, map_ofNat]

private lemma local_poly_inverse (a b : ℤ) :
    let P : ℤ[X] := 1 - C a * X + C b * X ^ 2
    let F := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
    F.coeff 1 = a ∧ F.coeff 2 = a ^ 2 - b := by
  dsimp only
  let P : ℤ[X] := 1 - C a * X + C b * X ^ 2
  let F := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  have hP₁ : P.coeff 1 = -a := by
    simp only [P, coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
    norm_num
  have hP₂ : P.coeff 2 = b := by
    simp only [P, coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
    norm_num
  have hF₀ : F.coeff 0 = 1 := by
    simp [F, PowerSeries.coeff_zero_eq_constantCoeff]
  have hF₁ : F.coeff 1 = a := by
    change (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff 1 = a
    rw [PowerSeries.coeff_invOfUnit]
    simp only [Polynomial.coeff_coe]
    change (if (1 : ℕ) = 0 then _ else -_ *
      ∑ x ∈ antidiagonal 1, if x.2 < 1 then P.coeff x.1 * F.coeff x.2 else 0) = a
    rw [show antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    norm_num [Finset.sum_insert, hP₁, hF₀]
  refine ⟨hF₁, ?_⟩
  change (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff 2 = _
  rw [PowerSeries.coeff_invOfUnit]
  simp only [Polynomial.coeff_coe]
  change (if (2 : ℕ) = 0 then _ else -_ *
    ∑ x ∈ antidiagonal 2, if x.2 < 2 then P.coeff x.1 * F.coeff x.2 else 0) = _
  rw [show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  norm_num [Finset.sum_insert, hP₁, hP₂, hF₀, hF₁]
  ring

private lemma local_euler_coefficients (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    let a := (localEulerSeries E p).coeff 1
    let U := (E.baseChange ℚ_[p]).minimal ℤ_[p]
    if U.HasGoodReduction ℤ_[p] then
      a = (p : ℤ) + 1 - (Nat.card (U.reduction ℤ_[p]).toAffine.Point : ℤ) ∧
        (localEulerSeries E p).coeff 2 = a ^ 2 - (p : ℤ)
    else (localEulerSeries E p).coeff 2 = a ^ 2 := by
  classical
  dsimp only
  let W := E.baseChange ℚ_[p]
  let U := W.minimal ℤ_[p]
  have hq : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
    rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]
  let P : ℤ[X] := if U.HasGoodReduction ℤ_[p] then
      1 - C ((Nat.card (IsLocalRing.ResidueField ℤ_[p]) : ℤ) + 1 -
        (Nat.card (U.reduction ℤ_[p]).toAffine.Point : ℤ)) * X +
      C (Nat.card (IsLocalRing.ResidueField ℤ_[p]) : ℤ) * X ^ 2
    else if U.HasSplitMultiplicativeReduction ℤ_[p] then 1 - X
    else if U.HasMultiplicativeReduction ℤ_[p] then 1 + X
    else 1
  let F := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  change if U.HasGoodReduction ℤ_[p] then
    F.coeff 1 = (p : ℤ) + 1 - (Nat.card (U.reduction ℤ_[p]).toAffine.Point : ℤ) ∧
      F.coeff 2 = (F.coeff 1) ^ 2 - (p : ℤ)
    else F.coeff 2 = (F.coeff 1) ^ 2
  dsimp only [F, P]
  by_cases hg : U.HasGoodReduction ℤ_[p]
  · simp only [if_pos hg, hq]
    have h := local_poly_inverse ((p : ℤ) + 1 - (Nat.card (U.reduction ℤ_[p]).toAffine.Point : ℤ)) p
    refine ⟨h.1, ?_⟩
    rw [h.1]
    exact h.2
  simp only [if_neg hg]
  by_cases hs : U.HasSplitMultiplicativeReduction ℤ_[p]
  · simp only [if_pos hs]
    have h := local_poly_inverse 1 0
    norm_num only [map_zero, zero_mul, add_zero, C_1, one_mul, sub_zero] at h
    rw [h.1]
    exact h.2
  simp only [if_neg hs]
  by_cases hm : U.HasMultiplicativeReduction ℤ_[p]
  · simp only [if_pos hm]
    have h := local_poly_inverse (-1) 0
    norm_num only [C_neg, map_zero, zero_mul, add_zero, C_1, neg_one_mul, sub_neg_eq_add,
      sub_zero] at h
    rw [h.1]
    exact h.2
  simp only [if_neg hm]
  have h := local_poly_inverse 0 0
  simp only [map_zero, zero_mul, sub_zero, add_zero] at h
  rw [h.1]
  exact h.2

private lemma attached_prime_coeff (E : WeierstrassCurve ℚ) {N : ℕ}
    (f : LevelCuspForm N 2) (hE : HasRationalCyclicFourIsogeny E)
    (hf : IsAttachedEigenform E f) (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (hpN : ¬ p ∣ N) :
    ∃ a : ℤ, fourierCoefficient f p = (a : ℂ) ∧ (a : ZMod 4) = (p : ZMod 4) + 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let a := (localEulerSeries E p).coeff 1
  let b := (localEulerSeries E p).coeff 2
  let U := (E.baseChange ℚ_[p]).minimal ℤ_[p]
  have ha : fourierCoefficient f p = (a : ℂ) := by simpa [a] using hf.2.2.1 p 1
  have hb : fourierCoefficient f (p * p) = (b : ℂ) := by simpa [b, pow_two] using hf.2.2.1 p 2
  have hrec := hf.2.1.2 p hp p hp.pos
  simp only [if_pos (show p ∣ p ∧ ¬ p ∣ N from ⟨dvd_rfl, hpN⟩), Nat.div_self hp.pos, hf.2.1.1, mul_one,
    show (2 : ℤ) - 1 = 1 by decide, zpow_one] at hrec
  rw [ha, hb] at hrec
  have hl := local_euler_coefficients E p
  change (if U.HasGoodReduction ℤ_[p] then
    a = (p : ℤ) + 1 - (Nat.card (U.reduction ℤ_[p]).toAffine.Point : ℤ) ∧ b = a ^ 2 - (p : ℤ)
    else b = a ^ 2) at hl
  have hg : U.HasGoodReduction ℤ_[p] := by
    by_contra h
    rw [if_neg h] at hl
    have hzero : (p : ℂ) = 0 := by
      rw [hl] at hrec
      push_cast at hrec
      linear_combination hrec
    exact hp.ne_zero (Nat.cast_eq_zero.mp hzero)
  rw [if_pos hg] at hl
  obtain ⟨t, ht⟩ := four_dvd_of_good_reduction E p hp₂ hE hg
  refine ⟨a, ha, ?_⟩
  rw [hl.1, ht]
  push_cast
  rw [show (4 : ZMod 4) = 0 by decide, zero_mul, sub_zero]

private lemma gamma0_one :
    (↑(CongruenceSubgroup.Gamma0 1) : Subgroup (GL (Fin 2) ℝ)) =
      (↑(CongruenceSubgroup.Gamma 1) : Subgroup (GL (Fin 2) ℝ)) := by
  congr 1
  rw [CongruenceSubgroup.Gamma_one_top]
  ext γ
  simp [Subsingleton.elim (α := ZMod 1) _ (0 : ZMod 1)]

private noncomputable def levelOneDelta : LevelCuspForm 1 (2 * (6 : ℤ)) :=
  CuspForm.discriminant.mcast (by norm_num) (gamma0_one.trans CongruenceSubgroup.Gamma_one_coe_eq_SL)

private lemma delta_coeff_one : fourierCoefficient levelOneDelta 1 = 1 :=
  ModularForm.discriminant_qExpansion_coeff_one

section

open UpperHalfPlane Matrix ModularForm Filter SlashInvariantForm
open scoped MatrixGroups Classical Topology Manifold

private noncomputable def heckeA (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by
    simpa [det_fin_two] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℝ) ≠ 0))

private noncomputable def heckeB (p : ℕ) (hp : 0 < p) (j : ℤ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by
    simpa [det_fin_two] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℝ) ≠ 0))

private def shiftSL (j : ℤ) : SL(2, ℤ) :=
  ⟨!![1, j; 0, 1], by simp [det_fin_two]⟩

private lemma sl_cast_matrix (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := rfl

private lemma heckeA_matrix (p : ℕ) (hp : 0 < p) :
    (heckeA p hp : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := rfl

private lemma heckeB_matrix (p : ℕ) (hp : 0 < p) (j : ℤ) :
    (heckeB p hp j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := rfl

private lemma heckeA_T_matrix (p : ℕ) (hp : 0 < p) :
    heckeA p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
      (shiftSL p : GL (Fin 2) ℝ) * heckeA p hp := by
  apply Units.ext
  simp only [Units.val_mul, sl_cast_matrix, heckeA_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    <;> simp [Matrix.map_apply, shiftSL, ModularGroup.T]

private lemma heckeB_T_matrix (p : ℕ) (hp : 0 < p) (j j' q : ℤ)
    (h : j + 1 = j' + q * (p : ℤ)) :
    heckeB p hp j * (ModularGroup.T : GL (Fin 2) ℝ) =
      (shiftSL q : GL (Fin 2) ℝ) * heckeB p hp j' := by
  apply Units.ext
  have hr : (j : ℝ) + 1 = (j' : ℝ) + (q : ℝ) * (p : ℝ) := by exact_mod_cast h
  simp only [Units.val_mul, sl_cast_matrix, heckeB_matrix]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    <;> simp [Matrix.map_apply, shiftSL, ModularGroup.T]
  linarith

private lemma heckeA_S_matrix (p : ℕ) (hp : 0 < p) :
    heckeA p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * heckeB p hp 0 := by
  apply Units.ext
  simp only [Units.val_mul, sl_cast_matrix, heckeA_matrix, heckeB_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    <;> simp [Matrix.map_apply, ModularGroup.S]

private lemma heckeB_zero_S_matrix (p : ℕ) (hp : 0 < p) :
    heckeB p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * heckeA p hp := by
  apply Units.ext
  simp only [Units.val_mul, sl_cast_matrix, heckeA_matrix, heckeB_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    <;> simp [Matrix.map_apply, ModularGroup.S]

private def swapSL (p : ℤ) (j j' q : ℤ) (h : j * j' + 1 = p * q) : SL(2, ℤ) :=
  ⟨!![j, -q; p, -j'], by simp [det_fin_two]; linarith⟩

private lemma heckeB_S_matrix (p : ℕ) (hp : 0 < p) (j j' q : ℤ)
    (h : j * j' + 1 = (p : ℤ) * q) :
    heckeB p hp j * (ModularGroup.S : GL (Fin 2) ℝ) =
      (swapSL p j j' q h : GL (Fin 2) ℝ) * heckeB p hp j' := by
  apply Units.ext
  have hr : (j : ℝ) * (j' : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by exact_mod_cast h
  simp only [Units.val_mul, sl_cast_matrix, heckeB_matrix]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    <;> simp [Matrix.map_apply, swapSL, ModularGroup.S] <;> linarith

private lemma slash_delta_cancel (γ : SL(2, ℤ)) (A : GL (Fin 2) ℝ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] ((γ : GL (Fin 2) ℝ) * A)) =
      ModularForm.discriminant ∣[(12 : ℤ)] A := by
  rw [SlashAction.slash_mul, ← SL_slash]
  rw [slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant]

private noncomputable def heckeDeltaFun (p : ℕ) (hp : p.Prime) : ℍ → ℂ :=
  let : Fact p.Prime := ⟨hp⟩
  (ModularForm.discriminant ∣[(12 : ℤ)] heckeA p hp.pos) +
    ∑ j : ZMod p, (ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos (j.val : ℤ))

private lemma heckeDelta_T (p : ℕ) (hp : p.Prime) :
    (heckeDeltaFun p hp ∣[(12 : ℤ)] ModularGroup.T) = heckeDeltaFun p hp := by
  let : Fact p.Prime := ⟨hp⟩
  let F (j : ZMod p) := ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos (j.val : ℤ)
  have hj (j : ZMod p) : (F j ∣[(12 : ℤ)] ModularGroup.T) = F (j + 1) := by
    have hd : (p : ℤ) ∣ (j.val : ℤ) + 1 - ((j + 1 : ZMod p).val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      simp
    obtain ⟨q, hq⟩ := hd
    have h : (j.val : ℤ) + 1 = ((j + 1 : ZMod p).val : ℤ) + q * p := by
      rw [mul_comm q]
      linear_combination hq
    dsimp [F]
    rw [SL_slash, ← SlashAction.slash_mul, heckeB_T_matrix p hp.pos _ _ q h, slash_delta_cancel]
  have hsum : (∑ j : ZMod p, F (j + 1)) = ∑ j : ZMod p, F j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) F
  change ((_ + ∑ j : ZMod p, F j) ∣[(12 : ℤ)] ModularGroup.T) = _ + ∑ j : ZMod p, F j
  rw [SL_slash, SlashAction.add_slash, SlashAction.sum_slash, ← SlashAction.slash_mul,
    heckeA_T_matrix p hp.pos, slash_delta_cancel]
  simp only [← SL_slash, hj, hsum]

private lemma heckeDelta_S (p : ℕ) (hp : p.Prime) :
    (heckeDeltaFun p hp ∣[(12 : ℤ)] ModularGroup.S) = heckeDeltaFun p hp := by
  let : Fact p.Prime := ⟨hp⟩
  let A := ModularForm.discriminant ∣[(12 : ℤ)] heckeA p hp.pos
  let F (j : ZMod p) := ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos (j.val : ℤ)
  let G (j : ZMod p) := if j = 0 then A else F j
  let e : ZMod p ≃ ZMod p :=
    ⟨fun j => -j⁻¹, fun j => -j⁻¹, fun j => by simp, fun j => by simp⟩
  have hj (j : ZMod p) : (F j ∣[(12 : ℤ)] ModularGroup.S) = G (e j) := by
    by_cases hj₀ : j = 0
    · subst j
      simp only [F, SL_slash, ← SlashAction.slash_mul, ZMod.val_zero, Nat.cast_zero,
        heckeB_zero_S_matrix p hp.pos, slash_delta_cancel, G, e, Equiv.coe_fn_mk,
        _root_.inv_zero, neg_zero, if_pos rfl, A]
    have he : e j ≠ 0 := by simp [e, hj₀]
    have hd : (p : ℤ) ∣ (j.val : ℤ) * ((e j).val : ℤ) + 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      simp [e, hj₀]
    obtain ⟨q, hq⟩ := hd
    simp only [F, G, if_neg he, SL_slash, ← SlashAction.slash_mul]
    rw [heckeB_S_matrix p hp.pos _ _ q hq, slash_delta_cancel]
  have hsum : (∑ j : ZMod p, G (e j)) = ∑ j : ZMod p, G j := Equiv.sum_comp e G
  have ht (j : ZMod p) (hj : j ∈ (Finset.univ : Finset (ZMod p)).erase 0) :
      G j = F j := if_neg (Finset.ne_of_mem_erase hj)
  have hG : (∑ j : ZMod p, G j) =
      (∑ j ∈ (Finset.univ : Finset (ZMod p)).erase 0, F j) + A := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
      Finset.sum_congr rfl ht]
    simp [G]
  change ((A + ∑ j : ZMod p, F j) ∣[(12 : ℤ)] ModularGroup.S) = A + ∑ j : ZMod p, F j
  rw [SL_slash, SlashAction.add_slash, SlashAction.sum_slash]
  conv_lhs =>
    arg 1
    dsimp [A]
    rw [← SlashAction.slash_mul, heckeA_S_matrix p hp.pos, slash_delta_cancel]
  rw [show (ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos 0) = F 0 by simp [F]]
  simp only [← SL_slash, hj, hsum, hG]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  abel

private noncomputable def heckeDelta (p : ℕ) (hp : p.Prime) : CuspForm 𝒮ℒ 12 where
  toFun := heckeDeltaFun p hp
  slash_action_eq' γ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    exact slash_action_generators_SL2Z (heckeDelta_S p hp) (heckeDelta_T p hp) γ
  holo' := by
    let : Fact p.Prime := ⟨hp⟩
    change MDiff (heckeDeltaFun p hp)
    unfold heckeDeltaFun
    exact (CuspForm.discriminant.holo'.slash 12 _).add
      (MDifferentiable.sum fun j _ => CuspForm.discriminant.holo'.slash 12 _)
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (heckeDelta_S p hp) (heckeDelta_T p hp)]
    let : Fact p.Prime := ⟨hp⟩
    unfold heckeDeltaFun
    have hA := IsZeroAtImInfty.slash 12 (g := heckeA p hp.pos) (by rfl) ModularForm.discriminant_isZeroAtImInfty
    have hB (j : ZMod p) := IsZeroAtImInfty.slash 12 (g := heckeB p hp.pos (j.val : ℤ))
      (by rfl) ModularForm.discriminant_isZeroAtImInfty
    change Tendsto _ atImInfty (𝓝 (0 : ℂ)) at hA
    have hB' (j : ZMod p) : Tendsto
        (ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos (j.val : ℤ))
        atImInfty (𝓝 (0 : ℂ)) := hB j
    have he : ((ModularForm.discriminant ∣[(12 : ℤ)] heckeA p hp.pos) +
        ∑ j : ZMod p, (ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos (j.val : ℤ))) =
        (fun z => (ModularForm.discriminant ∣[(12 : ℤ)] heckeA p hp.pos) z +
          ∑ j : ZMod p, (ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos (j.val : ℤ)) z) := by
      funext z
      simp only [Pi.add_apply, Finset.sum_apply]
    rw [he]
    change Tendsto _ atImInfty (𝓝 (0 : ℂ))
    simpa using hA.add (tendsto_finsetSum Finset.univ fun j _ => hB' j)

private lemma heckeA_det (p : ℕ) (hp : 0 < p) : (heckeA p hp).det.val = p := by
  simp [heckeA, GeneralLinearGroup.val_det_apply, det_fin_two]

private lemma heckeB_det (p : ℕ) (hp : 0 < p) (j : ℤ) : (heckeB p hp j).det.val = p := by
  simp [heckeB, GeneralLinearGroup.val_det_apply, det_fin_two]

private lemma heckeA_slash (p : ℕ) (hp : 0 < p) (z : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] heckeA p hp) z =
      (p : ℂ)^11 * ModularForm.discriminant (heckeA p hp • z) := by
  have hd : (0 : ℝ) < (heckeA p hp).det.val := by rw [heckeA_det]; exact_mod_cast hp
  simp [slash_apply, σ, show (0 : ℝ) < p by exact_mod_cast hp,
    denom, heckeA, mul_comm]

private lemma heckeB_slash (p : ℕ) (hp : 0 < p) (j : ℤ) (z : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp j) z =
      (p : ℂ)⁻¹ * ModularForm.discriminant (heckeB p hp j • z) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd : (0 : ℝ) < (heckeB p hp j).det.val := by rwa [heckeB_det]
  simp [slash_apply, σ, hpR, denom, heckeB,
    _root_.zpow_neg, mul_assoc]
  try field_simp

private lemma heckeA_q (p : ℕ) (hp : 0 < p) (z : ℍ) :
    Function.Periodic.qParam 1 ((heckeA p hp • z : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) ^ p := by
  have hd : (0 : ℝ) < (heckeA p hp).det.val := by rw [heckeA_det]; exact_mod_cast hp
  rw [coe_smul_of_det_pos hd]
  simp [Function.Periodic.qParam, num, denom, heckeA, ← Complex.exp_nat_mul]
  ring_nf

private lemma heckeB_q_pow (p : ℕ) (hp : 0 < p) (j m : ℕ) (z : ℍ) :
    Function.Periodic.qParam 1 ((heckeB p hp (j : ℤ) • z : ℍ) : ℂ) ^ m =
      Function.Periodic.qParam (p : ℝ) (z : ℂ) ^ m *
        (Complex.exp (2 * Real.pi * Complex.I / p) ^ m) ^ j := by
  have hd : (0 : ℝ) < (heckeB p hp (j : ℤ)).det.val := by rw [heckeB_det]; exact_mod_cast hp
  rw [coe_smul_of_det_pos hd]
  simp [Function.Periodic.qParam, num, denom, heckeB, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

private lemma hecke_root_sum (p m : ℕ) [NeZero p] (hp : p.Prime) :
    (∑ j : ZMod p, (Complex.exp (2 * Real.pi * Complex.I / p) ^ m) ^ j.val) =
      if p ∣ m then (p : ℂ) else 0 := by
  let x := Complex.exp (2 * Real.pi * Complex.I / p) ^ m
  have hprim := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hval (i : Fin p) : (ZMod.finEquiv p i).val = i.val := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ p => rfl
  change (∑ j : ZMod p, x ^ j.val) = _
  rw [← Equiv.sum_comp (ZMod.finEquiv p).toEquiv (fun j => x ^ j.val)]
  change (∑ i : Fin p, x ^ (ZMod.finEquiv p i).val) = _
  simp only [hval]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : p ∣ m
  · simp [h, (hprim.pow_eq_one_iff_dvd m).2 h, x]
  · have hx : x ≠ 1 := fun hx => h ((hprim.pow_eq_one_iff_dvd m).1 hx)
    have hxp : x ^ p = 1 := by
      dsimp [x]
      rw [← pow_mul, mul_comm m p, pow_mul, hprim.pow_eq_one, one_pow]
    simp [h, geom_sum_eq hx, hxp]

private noncomputable def tau (n : ℕ) : ℂ :=
  (qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).coeff n

private lemma heckeDelta_hasSum (p : ℕ) (hp : p.Prime) (z : ℍ) :
    HasSum (fun n => (tau (p*n) + (if p ∣ n then (p : ℂ)^11 * tau (n/p) else 0)) *
      Function.Periodic.qParam 1 (z : ℂ) ^ n) (heckeDelta p hp z) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q := Function.Periodic.qParam 1 (z : ℂ)
  let R := Function.Periodic.qParam (p : ℝ) (z : ℂ)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hrp : R ^ p = Q := by
    dsimp only [R, Q, Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul, Complex.ofReal_natCast, Complex.ofReal_one, div_one]
    congr 1
    field_simp
  let mulP (n : ℕ) := p * n
  have hinj : Function.Injective mulP := fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have hnot (n : ℕ) (hn : n ∉ Set.range mulP) : ¬ p ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
  have hA : HasSum (fun n => (if p ∣ n then (p : ℂ)^11 * tau (n/p) else 0) * Q ^ n)
      ((ModularForm.discriminant ∣[(12 : ℤ)] heckeA p hp.pos) z) := by
    rw [← hinj.hasSum_iff (fun n hn => by simp [hnot n hn])]
    rw [heckeA_slash]
    have hs := (ModularForm.hasSum_qExpansion one_pos (f := CuspForm.discriminant)
      one_mem_strictPeriods_SL (heckeA p hp.pos • z)).mul_left ((p : ℂ)^11)
    simpa [Function.comp_def, tau, mulP, Q, heckeA_q, ← pow_mul, mul_assoc, Nat.mul_div_cancel_left _ hp.pos,
      dvd_mul_right] using hs
  have hB (j : ZMod p) : HasSum
      (fun n => (p : ℂ)⁻¹ * (tau n * (R ^ n *
        (Complex.exp (2 * Real.pi * Complex.I / p) ^ n) ^ j.val)))
      ((ModularForm.discriminant ∣[(12 : ℤ)] heckeB p hp.pos (j.val : ℤ)) z) := by
    rw [heckeB_slash]
    have hs := (ModularForm.hasSum_qExpansion one_pos
      (f := CuspForm.discriminant) one_mem_strictPeriods_SL
      (heckeB p hp.pos (j.val : ℤ) • z)).mul_left (p : ℂ)⁻¹
    dsimp only [R]
    simp_rw [← heckeB_q_pow p hp.pos j.val _ z]
    exact hs
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hB j)
  have hsum' : HasSum (fun n => if p ∣ n then tau n * R ^ n else 0)
      (∑ j : ZMod p, (ModularForm.discriminant ∣[(12 : ℤ)]
        heckeB p hp.pos (j.val : ℤ)) z) := by
    convert hsum using 1
    funext n
    simp only [← mul_assoc, ← Finset.mul_sum, hecke_root_sum p n hp]
    split_ifs with hn
    · field_simp
    · simp
  have hout : HasSum (fun n => tau (p*n) * Q ^ n)
      (∑ j : ZMod p, (ModularForm.discriminant ∣[(12 : ℤ)]
        heckeB p hp.pos (j.val : ℤ)) z) := by
    have hh := (hinj.hasSum_iff (fun n hn => by simp [hnot n hn])).2 hsum'
    simpa [Function.comp_def, mulP, pow_mul, hrp, dvd_mul_right] using hh
  change HasSum _ (heckeDeltaFun p hp z)
  simpa [heckeDeltaFun, Pi.add_apply, Finset.sum_apply, add_mul, add_comm] using hout.add hA

private lemma tau_hecke (p : ℕ) (hp : p.Prime) (n : ℕ) :
    tau (p*n) + (if p ∣ n then (p : ℂ)^11 * tau (n/p) else 0) = tau p * tau n := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeDelta p hp)
  have hcoeff (m : ℕ) := ModularFormClass.qExpansion_coeff_unique (f := heckeDelta p hp)
    one_pos one_mem_strictPeriods_SL (fun z => by
      simpa [smul_eq_mul] using heckeDelta_hasSum p hp z) m
  simp only [← hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
  change ∀ m : ℕ, _ = c * tau m at hcoeff
  have h1 : tau 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  have hn : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have he : tau p = c := by simpa [h1, hn] using hcoeff 1
  rw [he]
  exact hcoeff n

end

private lemma levelOneDelta_eigen : IsNormalizedEigenform levelOneDelta := by
  refine ⟨delta_coeff_one, ?_⟩
  intro p hp n _
  have h : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  change tau (p * n) + (if p ∣ n ∧ ¬ p ∣ 1 then
    (p : ℂ) ^ ((2 * (6 : ℤ)) - 1) * tau (n / p) else 0) = tau p * tau n
  have hw : 2 * (6 : ℤ) - 1 = ((11 : ℕ) : ℤ) := by norm_num
  simpa [h, hw, zpow_natCast] using tau_hecke p hp n

/- Adapted from Mathlib's Derivative and RamanujanFormula files by Seewoo Lee. -/
section

open UpperHalfPlane hiding I
open Real Complex Filter EisensteinSeries ModularForm
open scoped Manifold MatrixGroups Topology ModularForm

namespace Derivative
noncomputable section

/-- A Cauchy estimate for the normalized derivative: if `F` is holomorphic on `ℍ` and bounded by
`M` at every point with imaginary part at least `z.im / 2`, then `‖D F z‖ ≤ M / (π * z.im)`. -/
private lemma norm_normalizedDerivOfComplex_le {F : ℍ → ℂ} (hF : MDiff F) {z : ℍ} {M : ℝ}
    (hM : ∀ w : ℍ, z.im / 2 ≤ w.im → ‖F w‖ ≤ M) : ‖D F z‖ ≤ M / (π * z.im) := by
  have h2 : 0 < z.im / 2 := half_pos z.im_pos
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) (z.im / 2), z.im / 2 ≤ w.im := fun w hw ↦ by
    have h := (abs_im_le_norm (w - (z : ℂ))).trans (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at h
    linarith [h.1]
  have hbd (w) (hw : w ∈ Metric.sphere (↑z) (z.im / 2)) : ‖(F ∘ ofComplex) w‖ ≤ M := by
    have hwim := him w (Metric.sphere_subset_closedBall hw)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos (h2.trans_le hwim)]
    exact hM _ hwim
  have hd : ‖deriv (F ∘ ofComplex) (z : ℂ)‖ ≤ M / (z.im / 2) :=
    norm_deriv_le_of_forall_mem_sphere_norm_le h2
      ((UpperHalfPlane.mdifferentiable_iff.mp hF).diffContOnCl_ball
        fun w hw ↦ h2.trans_le (him w hw)) hbd
  calc ‖D F z‖ = (2 * π)⁻¹ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ := by
        simp [normalizedDerivOfComplex, Real.pi_pos.le]
    _ ≤ (2 * π)⁻¹ * (M / (z.im / 2)) := by gcongr
    _ = M / (π * z.im) := by ring

/-- The normalized derivative `D F` of a holomorphic function `F` that is bounded at infinity
tends to `0` at infinity. Uses Cauchy estimate. -/
private theorem isZeroAtImInfty_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsZeroAtImInfty (D F) := by
  rw [isBoundedAtImInfty_iff] at hb
  obtain ⟨M, A, hMA⟩ := hb
  rw [isZeroAtImInfty_iff]
  intro ε hε
  refine ⟨max (2 * A) (M / (π * ε)), fun z hz ↦ ?_⟩
  obtain ⟨hzA, hzε⟩ := max_le_iff.mp hz
  have hM : 0 ≤ M := (norm_nonneg _).trans (hMA z (by linarith [z.im_pos]))
  refine (norm_normalizedDerivOfComplex_le hF fun w hw ↦ hMA w (by linarith)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(div_le_iff₀ (show (0 : ℝ) < π * ε by positivity)).mp hzε]

/-- The normalized derivative `D F` of a holomorphic function `F` that is bounded at infinity is
again bounded at infinity. -/
private theorem isBoundedAtImInfty_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsBoundedAtImInfty (D F) :=
  (isZeroAtImInfty_normalizedDerivOfComplex hF hb).isBoundedAtImInfty

/-- The Serre derivative of a holomorphic function that is bounded at infinity is again bounded at
infinity. -/
private theorem isBoundedAtImInfty_serreDerivative {F : ℍ → ℂ} (k : ℂ) (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsBoundedAtImInfty (serreDerivative k F) :=
  Asymptotics.IsBigO.sub (isBoundedAtImInfty_normalizedDerivOfComplex hF hb) <|
    ((Filter.const_boundedAtFilter atImInfty (k * 12⁻¹)).mul
      EisensteinSeries.isBoundedAtImInfty_E2).mul hb

/--
The Serre derivative preserves modularity: if `f` is a modular form of weight `k` for a subgroup
`Γ` of `SL(2, ℤ)`, then `∂ₖ f` is a modular form of weight `k + 2` for `Γ`.
-/
private def serreDerivativeMF {Γ : Subgroup (GL (Fin 2) ℝ)} (k : ℤ)
    (f : ModularForm Γ k) (hΓ : Γ ≤ 𝒮ℒ := by rfl) : ModularForm Γ (k + 2) where
  toFun := serreDerivative k f
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := hΓ hg
    exact serreDerivative_slash_invariant f.holo' (f.slash_action_eq' _ hg)
  holo' := serreDerivative_mdifferentiable k f.holo'
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)]
    intro γ hγ
    rw [serreDerivative_slash_equivariant (F := (f : ℍ → ℂ)) f.holo']
    exact isBoundedAtImInfty_serreDerivative k (f.holo'.slash k γ)
      ((OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)).mp (f.bdd_at_cusps' hc) γ hγ)

private lemma tendsto_from_cusp {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) 1) (hhol : MDiff f)
    (hbdd : IsBoundedAtImInfty f) :
    Tendsto f atImInfty (𝓝 ((qExpansion 1 f).coeff 0)) := by
  have ha := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hhol hbdd
  have he (z : ℍ) : cuspFunction 1 f (Function.Periodic.qParam 1 (z : ℂ)) = f z :=
    UpperHalfPlane.eq_cuspFunction z one_ne_zero hper
  simpa [Function.comp_def, he, UpperHalfPlane.qExpansion_coeff] using
    ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)

private lemma tendsto_E_atImInfty {k : ℕ} {hk : 3 ≤ k} {hk₂ : Even k} :
    Tendsto (E hk) atImInfty (𝓝 1) := by
  rw [← E_qExpansion_coeff_zero hk hk₂]
  exact tendsto_from_cusp (SlashInvariantFormClass.periodic_comp_ofComplex (E hk)
    one_mem_strictPeriods_SL) (E hk).holo' (ModularFormClass.bdd_at_infty (E hk))

private lemma E2_periodic : Function.Periodic (E2 ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · change E2 (ofComplex (w + (1 : ℂ))) = E2 (ofComplex w)
    have hw' : 0 < (w + (1 : ℂ)).im := by simpa using hw
    have hcongr : Complex.exp (2 * π * I * (w + 1)) = Complex.exp (2 * π * I * w) := by
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw, E2_eq_tsum_cexp, E2_eq_tsum_cexp]
    simp only [hcongr]
  · have hw' : ¬ 0 < (w + ((1 : ℝ) : ℂ)).im := by simpa using hw
    exact congrArg E2 (ofComplex_apply_eq_of_im_nonpos (le_of_not_gt hw')
      (le_of_not_gt hw))

set_option maxHeartbeats 1200000 in
private lemma tendsto_E2_atImInfty : Tendsto E2 atImInfty (𝓝 1) := by
  have ha := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos E2_periodic
    E2_mdifferentiable isBoundedAtImInfty_E2
  let c (m : ℕ) : ℂ := if m = 0 then 1 else -24 * ArithmeticFunction.sigma 1 m
  have hs (z : ℍ) : HasSum (fun m ↦ c m • Function.Periodic.qParam 1 (z : ℂ) ^ m) (E2 z) := by
    simpa only [c, Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      hasSum_qExpansion_E2 (z := z)
  have hp := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos ha hs
  have hc := hp.coeff_zero (0 : Fin 0 → ℂ)
  have he : cuspFunction 1 E2 0 = 1 := by
    simpa [FormalMultilinearSeries.ofScalars, c] using hc.symm
  have h := tendsto_from_cusp E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2
  simpa [UpperHalfPlane.qExpansion_coeff, he] using h

/-- The dimension argument: let `F` be a weight-`k'` modular form whose underlying function is
the Serre derivative `∂_κ f` of a holomorphic `f` with limit `l` at `i∞`. If the space of
weight-`k'` forms has rank one with a generator `g` tending to `1` at `i∞`, then
`∂_κ f = -(κ / 12) l • g`. -/
private lemma serreDerivative_eq_smul {k' : ℤ} {k l L : ℂ} {g F : ModularForm 𝒮ℒ k'}
    {f : ℍ → ℂ} (hF : F = serreDerivative k f)
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k') = 1) (hf : MDiff f)
    (hl : Tendsto f atImInfty (𝓝 l)) (hg1 : Tendsto g atImInfty (𝓝 1))
    (hL : L = -(k * 12⁻¹ * l)) :
    serreDerivative k f = L • g := by
  have hg : g ≠ 0 := fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ hg1) tendsto_const_nhds)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' g hg).mp (Module.rank_eq_one_iff_finrank_eq_one.mp hrank) F
  have hfg : serreDerivative k f = c • g := hF ▸ congrArg DFunLike.coe hc.symm
  have hlim : Tendsto (c • ⇑g) atImInfty (𝓝 (-(k * 12⁻¹ * l))) := hfg ▸ by
    simpa using (isZeroAtImInfty_normalizedDerivOfComplex hf (hl.isBigO_one ℝ)).sub
      ((tendsto_E2_atImInfty.const_mul (k * 12⁻¹)).mul hl)
  rw [hfg, hL, ← tendsto_nhds_unique (hg1.const_mul c) hlim, mul_one]

/-- **Ramanujan's formula for `E₄`**: `∂₄ E₄ = -E₆ / 3`. -/
private theorem serreDerivative_E₄ : serreDerivative 4 E₄ = (-3⁻¹ : ℂ) • E₆ :=
  serreDerivative_eq_smul (F := serreDerivativeMF 4 E₄) rfl levelOne_weight_six_rank_one
    E₄.holo' (tendsto_E_atImInfty (hk₂ := by decide)) (tendsto_E_atImInfty (hk₂ := by decide)) (by norm_num)

/-- **Ramanujan's formula for `E₆`**: `∂₆ E₆ = -E₄² / 2`. -/
private theorem serreDerivative_E₆ : serreDerivative 6 E₆ = (-2⁻¹ : ℂ) • E₄ ^ 2 :=
  have hlim : Tendsto (fun z ↦ E₄ z ^ 2) atImInfty (𝓝 1) := by
    simpa using (tendsto_E_atImInfty (hk := (show 3 ≤ 4 by decide)) (hk₂ := by decide)).pow 2
  coe_pow E₄ 2 ▸ serreDerivative_eq_smul (F := serreDerivativeMF 6 E₆) (g := E₄.pow 2) rfl
    (by simpa [Nat.ModEq] using dimension_level_one 8 ⟨4, rfl⟩) E₆.holo'
    (tendsto_E_atImInfty (hk₂ := by decide)) hlim (by norm_num)

/-- The normalized derivative of the modular defect `D2 γ` is `-(γ₁₀)² / denom γ ²`. -/
private lemma normalizedDerivOfComplex_D2 (γ : SL(2, ℤ)) :
    D (D2 γ) = fun z : ℍ ↦ -(γ 1 0 : ℂ) ^ 2 / denom γ z ^ 2 := by
  ext z
  have hcomp : (D2 γ ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ 2 * π * I * (γ 1 0 : ℂ) * denom γ w ^ (-1 : ℤ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [EisensteinSeries.D2, ofComplex_apply_of_im_pos hw, div_eq_mul_inv]
  simp only [normalizedDerivOfComplex, (((hasDerivAt_denom_zpow γ (-1) z).const_mul
    (2 * π * I * (γ 1 0 : ℂ))).congr_of_eventuallyEq hcomp).deriv]
  push_cast [show ((γ : GL (Fin 2) ℝ) 1 0 : ℝ) = (γ 1 0 : ℝ) by norm_cast]
  field_simp

/-- Although `E₂` is only quasi-modular, its weight-1 Serre derivative `∂₁ E₂ = D E₂ - E₂² / 12`
is invariant under the weight-4 slash action of `SL(2, ℤ)`. -/
private lemma serreDerivativeOne_E2_slash (γ : SL(2, ℤ)) :
    serreDerivative 1 E2 ∣[(4 : ℤ)] γ = serreDerivative 1 E2 := by
  have hD2 : MDiff (D2 γ) := mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)
  have hD := normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := γ)
  rw [E2_slash_action,
    normalizedDerivOfComplex_sub _ _ E2_mdifferentiable (hD2.const_smul _),
    normalizedDerivOfComplex_smul _ _ hD2] at hD
  have heq : serreDerivative 1 E2 = D E2 - (12⁻¹ : ℂ) • E2 ^ 2 := by
    ext z
    simp [pow_two, mul_assoc]
  rw [heq, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, SL_smul_slash, show (4 : ℤ) = 2 + 2 from rfl,
    pow_two, mul_slash_SL2 2 2 γ E2 E2, E2_slash_action]
  ext z
  have hz := congrFun hD z
  simp [normalizedDerivOfComplex_D2, EisensteinSeries.D2, riemannZeta_two] at hz ⊢
  field_simp at hz ⊢
  linear_combination -6 * hz + 36 * (γ 1 0 : ℂ) ^ 2 * I_sq

/-- The weight-1 Serre derivative of `E₂`, packaged as a modular form of weight `4`. -/
private def serreDerivativeOneE2 : ModularForm 𝒮ℒ 4 where
  toFun := serreDerivative 1 E2
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ serreDerivativeOne_E2_slash γ
  holo' := serreDerivative_mdifferentiable 1 E2_mdifferentiable
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
    (serreDerivativeOne_E2_slash γ).symm ▸
      isBoundedAtImInfty_serreDerivative 1 E2_mdifferentiable isBoundedAtImInfty_E2

/-- **Ramanujan's formula for `E₂`**: `∂₁ E₂ = -E₄ / 12`. -/
private theorem serreDerivative_E₂ : serreDerivative 1 E2 = (-12⁻¹ : ℂ) • E₄ :=
  serreDerivative_eq_smul (F := serreDerivativeOneE2) rfl levelOne_weight_four_rank_one
    E2_mdifferentiable tendsto_E2_atImInfty (tendsto_E_atImInfty (hk₂ := by decide)) (by norm_num)

/-! ### Ramanujan's formulas in terms of `D` -/

/-- **Ramanujan's formula for `E₂`**: `D E₂ = (E₂² - E₄) / 12`. -/
private theorem normalizedDerivOfComplex_E₂ : D E2 = (12⁻¹ : ℂ) • (E2 ^ 2 - E₄) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₂

/-- **Ramanujan's formula for `E₄`**: `D E₄ = (E₂ E₄ - E₆) / 3`. -/
private theorem normalizedDerivOfComplex_E₄ : D E₄ = (3⁻¹ : ℂ) • (E2 * E₄ - E₆) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₄

/-- **Ramanujan's formula for `E₆`**: `D E₆ = (E₂ E₆ - E₄²) / 2`. -/
private theorem normalizedDerivOfComplex_E₆ : D E₆ = (2⁻¹ : ℂ) • (E2 * E₆ - E₄ ^ 2) := by
  linear_combination (norm := (funext z; simp; ring1)) serreDerivative_E₆

end
end Derivative

namespace Derivative
noncomputable section

private def divisorSeries : ℍ → ℂ := (24⁻¹ : ℂ) • ((fun _ => (1 : ℂ)) - E2)

private lemma discr_deriv_identity :
    ModularForm.discriminant =
      (D^[4]) divisorSeries - (24 : ℂ) •
        (((D^[4]) divisorSeries) * divisorSeries -
          (16 : ℂ) • (((D^[3]) divisorSeries) * D divisorSeries) +
          (18 : ℂ) • (((D^[2]) divisorSeries) ^ 2)) := by
  let a : ℍ → ℂ := E2
  let b : ℍ → ℂ := E₄
  let c : ℍ → ℂ := E₆
  have ha : MDiff a := E2_mdifferentiable
  have hb : MDiff b := E₄.holo'
  have hc : MDiff c := E₆.holo'
  have da : D a = (12⁻¹ : ℂ) • (a ^ 2 - b) := normalizedDerivOfComplex_E₂
  have db : D b = (3⁻¹ : ℂ) • (a * b - c) := normalizedDerivOfComplex_E₄
  have dc : D c = (2⁻¹ : ℂ) • (a * c - b ^ 2) := normalizedDerivOfComplex_E₆
  have d1 : D divisorSeries = (-288⁻¹ : ℂ) • (a ^ 2 - b) := by
    unfold divisorSeries
    rw [normalizedDerivOfComplex_smul _ _ (mdifferentiable_const.sub ha),
      normalizedDerivOfComplex_sub _ _ mdifferentiable_const ha, normalizedDerivOfComplex_const, da]
    funext z
    simp
    ring
  have d2 : (D^[2]) divisorSeries = (-1728⁻¹ : ℂ) •
      (a ^ 3 - (3 : ℂ) • (a * b) + (2 : ℂ) • c) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, d1]
    rw [normalizedDerivOfComplex_smul _ _ ((ha.pow _).sub hb),
      normalizedDerivOfComplex_sub _ _ (ha.pow _) hb, normalizedDerivOfComplex_pow _ _ ha, da, db]
    funext z
    simp
    ring
  have d3 : (D^[3]) divisorSeries = (-6912⁻¹ : ℂ) •
      (a ^ 4 - (6 : ℂ) • (a ^ 2 * b) + (8 : ℂ) • (a * c) - (3 : ℂ) • (b ^ 2)) := by
    rw [Function.iterate_succ_apply', d2]
    simp (disch := solve | apply_rules [ha, hb, hc, mdifferentiable_const, MDifferentiable.pow, MDifferentiable.add,
        MDifferentiable.sub, MDifferentiable.mul, MDifferentiable.const_smul]) only
      [normalizedDerivOfComplex_smul,
      normalizedDerivOfComplex_sub, normalizedDerivOfComplex_add, normalizedDerivOfComplex_pow,
      normalizedDerivOfComplex_mul, da, db, dc]
    funext z
    simp
    ring
  have d4 : (D^[4]) divisorSeries = (-20736⁻¹ : ℂ) •
      (a ^ 5 - (10 : ℂ) • (a ^ 3 * b) + (20 : ℂ) • (a ^ 2 * c) -
        (15 : ℂ) • (a * b ^ 2) + (4 : ℂ) • (b * c)) := by
    rw [Function.iterate_succ_apply', d3]
    simp (disch := solve | apply_rules [ha, hb, hc, mdifferentiable_const, MDifferentiable.pow, MDifferentiable.add,
        MDifferentiable.sub, MDifferentiable.mul, MDifferentiable.const_smul]) only
      [normalizedDerivOfComplex_smul,
      normalizedDerivOfComplex_sub, normalizedDerivOfComplex_add, normalizedDerivOfComplex_pow,
      normalizedDerivOfComplex_mul, da, db, dc]
    funext z
    simp
    ring
  rw [d4, d3, d2, d1]
  funext z
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  change (b z ^ 3 - c z ^ 2) / 1728 = _
  simp [divisorSeries, ← show a = E2 from rfl]
  ring

open scoped ArithmeticFunction.sigma

private def divisorCoeff (r n : ℕ) : ℂ := (n : ℂ) ^ r * (σ 1 n : ℂ)

private def fourierParam (w : ℂ) : ℂ := Complex.exp (2 * π * I * w)

private lemma fourierParam_eq (w : ℂ) : fourierParam w = Function.Periodic.qParam 1 w := by
  simp [fourierParam, Function.Periodic.qParam]

private lemma norm_fourierParam (w : ℂ) : ‖fourierParam w‖ = Real.exp (-2 * π * w.im) := by
  rw [fourierParam_eq, Function.Periodic.norm_qParam, div_one]

private lemma divisorCoeff_bound (r n : ℕ) : ‖divisorCoeff r n‖ ≤ (n : ℝ) ^ (r + 2) := by
  rw [divisorCoeff, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add]
  gcongr
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n

private lemma divisorSeries_hasSum (z : ℍ) :
    HasSum (fun n => divisorCoeff 0 n * fourierParam z ^ n) (divisorSeries z) := by
  have h := ((hasSum_ite_eq 0 (1 : ℂ)).sub (hasSum_qExpansion_E2 z)).mul_left (24⁻¹ : ℂ)
  change HasSum _ (24⁻¹ * (1 - E2 z))
  refine h.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [divisorCoeff]
  · simp [divisorCoeff, fourierParam, hn, smul_eq_mul]
    ring

private lemma term_derivative (c : ℂ) (w : ℂ) (n : ℕ) :
    HasDerivAt (fun z => c * fourierParam z ^ n)
      ((2 * π * I) * ((n : ℂ) * c) * fourierParam w ^ n) w := by
  let A : ℂ := 2 * π * I
  have h : HasDerivAt (fun z : ℂ => (n : ℂ) * A * z) ((n : ℂ) * A) w := by
    simpa using (hasDerivAt_id w).const_mul ((n : ℂ) * A)
  have he (z : ℂ) : fourierParam z ^ n = Complex.exp ((n : ℂ) * A * z) := by
    rw [fourierParam, ← Complex.exp_nat_mul]
    congr 1
    simp [A, mul_assoc]
  simp_rw [he]
  have hval : (2 * π * I) * ((n : ℂ) * c) * Complex.exp ((n : ℂ) * A * w) =
      c * (Complex.exp ((n : ℂ) * A * w) * ((n : ℂ) * A)) := by
    dsimp [A]
    ring
  rw [hval]
  exact h.cexp.const_mul c

private lemma divisorDeriv_hasSum (r : ℕ) (z : ℍ) :
    HasSum (fun n => divisorCoeff r n * fourierParam z ^ n) (((D^[r]) divisorSeries) z) := by
  induction r generalizing z with
  | zero => exact divisorSeries_hasSum z
  | succ r ih =>
    let A : ℂ := 2 * π * I
    let U : Set ℂ := {w | z.im / 2 < w.im}
    let R : ℝ := Real.exp (-2 * π * (z.im / 2))
    let F (n : ℕ) (w : ℂ) := divisorCoeff r n * fourierParam w ^ n
    have hA : A ≠ 0 := by
      dsimp [A]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hR₀ : 0 ≤ R := (Real.exp_pos _).le
    have hR₁ : R < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hzU : (z : ℂ) ∈ U := half_lt_self z.im_pos
    have hM : Summable fun n : ℕ => (n : ℝ) ^ (r + 2) * R ^ n := by
      simpa [norm_mul, norm_pow, Real.norm_of_nonneg hR₀] using
        (summable_norm_pow_mul_geometric_of_norm_lt_one (r + 2) (by
          rwa [Real.norm_of_nonneg hR₀] : ‖R‖ < 1))
    have ht := Complex.hasSum_deriv_of_summable_norm (F := F)
      hM
      (fun n _ _ => (term_derivative (divisorCoeff r n) _ n).differentiableAt.differentiableWithinAt)
      hU
      (fun n w hw => by
        rw [show ‖F n w‖ = ‖divisorCoeff r n‖ * ‖fourierParam w‖ ^ n by simp [F, norm_pow]]
        gcongr
        · exact divisorCoeff_bound r n
        · rw [norm_fourierParam, Real.exp_le_exp]
          exact mul_le_mul_of_nonpos_left (le_of_lt hw) (by linarith [Real.pi_pos]))
      hzU
    have he : (fun w : ℂ => ∑' n, F n w) =ᶠ[𝓝 (z : ℂ)]
        ((D^[r]) divisorSeries) ∘ ofComplex := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
      exact (ih ⟨w, hw⟩).tsum_eq
    rw [he.deriv_eq] at ht
    rw [Function.iterate_succ_apply', normalizedDerivOfComplex]
    refine (ht.mul_left A⁻¹).congr_fun fun n => ?_
    rw [(term_derivative (divisorCoeff r n) (z : ℂ) n).deriv]
    change divisorCoeff (r + 1) n * fourierParam z ^ n =
      A⁻¹ * (A * ((n : ℂ) * divisorCoeff r n) * fourierParam z ^ n)
    rw [mul_assoc A, ← mul_assoc A⁻¹, inv_mul_cancel₀ hA, one_mul]
    simp only [divisorCoeff, pow_succ]
    ring


private def integralQTerm (s : PowerSeries ℤ) (z : ℍ) (n : ℕ) : ℂ :=
  (s.coeff n : ℂ) * fourierParam z ^ n

private def RepresentsQExpansion (s : PowerSeries ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, Summable (fun n => ‖integralQTerm s z n‖) ∧ HasSum (integralQTerm s z) (f z)

private lemma RepresentsQExpansion.mul {s t : PowerSeries ℤ} {f g : ℍ → ℂ}
    (hs : RepresentsQExpansion s f) (ht : RepresentsQExpansion t g) :
    RepresentsQExpansion (s * t) (f * g) := by
  intro z
  have hterm (n : ℕ) : integralQTerm (s * t) z n =
      ∑ ij ∈ antidiagonal n, integralQTerm s z ij.1 * integralQTerm t z ij.2 := by
    simp only [integralQTerm, PowerSeries.coeff_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [show n = ij.1 + ij.2 from (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm, pow_add]
    ring
  have hsummable := summable_norm_sum_mul_antidiagonal_of_summable_norm (hs z).1 (ht z).1
  refine ⟨by simpa only [hterm] using hsummable, ?_⟩
  rw [Pi.mul_apply, ← (hs z).2.tsum_eq, ← (ht z).2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hs z).1 (ht z).1]
  exact hsummable.of_norm.hasSum.congr_fun hterm

private lemma RepresentsQExpansion.add {s t : PowerSeries ℤ} {f g : ℍ → ℂ}
    (hs : RepresentsQExpansion s f) (ht : RepresentsQExpansion t g) :
    RepresentsQExpansion (s + t) (f + g) := by
  intro z
  have he (n : ℕ) : integralQTerm (s + t) z n = integralQTerm s z n + integralQTerm t z n := by
    simp [integralQTerm, add_mul]
  refine ⟨((hs z).1.add (ht z).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_, ?_⟩
  · rw [he]
    exact norm_add_le _ _
  · exact ((hs z).2.add (ht z).2).congr_fun he

private lemma RepresentsQExpansion.sub {s t : PowerSeries ℤ} {f g : ℍ → ℂ}
    (hs : RepresentsQExpansion s f) (ht : RepresentsQExpansion t g) :
    RepresentsQExpansion (s - t) (f - g) := by
  intro z
  have he (n : ℕ) : integralQTerm (s - t) z n = integralQTerm s z n - integralQTerm t z n := by
    simp [integralQTerm, sub_mul]
  refine ⟨((hs z).1.add (ht z).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_, ?_⟩
  · rw [he]
    exact norm_sub_le _ _
  · exact ((hs z).2.sub (ht z).2).congr_fun he

private lemma RepresentsQExpansion.smul {s : PowerSeries ℤ} {f : ℍ → ℂ}
    (hs : RepresentsQExpansion s f) (c : ℤ) :
    RepresentsQExpansion (PowerSeries.C c * s) ((c : ℂ) • f) := by
  intro z
  have he (n : ℕ) : integralQTerm (PowerSeries.C c * s) z n = (c : ℂ) * integralQTerm s z n := by
    simp only [integralQTerm, PowerSeries.coeff_C_mul, Int.cast_mul, mul_assoc]
  exact ⟨by simpa only [he, norm_mul] using (hs z).1.mul_left ‖(c : ℂ)‖,
    ((hs z).2.mul_left (c : ℂ)).congr_fun he⟩

private def divisorPowerSeries (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (n : ℤ) ^ r * (σ 1 n : ℤ)

private lemma divisorPowerSeries_represents (r : ℕ) :
    RepresentsQExpansion (divisorPowerSeries r) ((D^[r]) divisorSeries) := by
  intro z
  have he (n : ℕ) : integralQTerm (divisorPowerSeries r) z n =
      divisorCoeff r n * fourierParam z ^ n := by
    simp [integralQTerm, divisorPowerSeries, divisorCoeff]
  refine ⟨?_, (divisorDeriv_hasSum r z).congr_fun he⟩
  have hq : ‖fourierParam z‖ < 1 := by
    rw [fourierParam_eq]
    exact Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have h := summable_norm_pow_mul_geometric_of_norm_lt_one (r + 2) hq
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  simp only [he, norm_mul, norm_pow, Complex.norm_natCast]
  gcongr
  exact divisorCoeff_bound r n

private def discrPowerSeries : PowerSeries ℤ :=
  divisorPowerSeries 4 - PowerSeries.C 24 *
    (divisorPowerSeries 4 * divisorPowerSeries 0 -
      PowerSeries.C 16 * (divisorPowerSeries 3 * divisorPowerSeries 1) +
      PowerSeries.C 18 * (divisorPowerSeries 2 * divisorPowerSeries 2))

private lemma discrPowerSeries_represents : RepresentsQExpansion discrPowerSeries ModularForm.discriminant := by
  rw [discr_deriv_identity]
  simpa only [discrPowerSeries, Function.iterate_zero, id_eq, Function.iterate_one, pow_two,
    Int.cast_ofNat] using (divisorPowerSeries_represents 4).sub
      ((((divisorPowerSeries_represents 4).mul (divisorPowerSeries_represents 0)).sub
        (((divisorPowerSeries_represents 3).mul (divisorPowerSeries_represents 1)).smul 16)).add
        (((divisorPowerSeries_represents 2).mul (divisorPowerSeries_represents 2)).smul 18) |>.smul 24)

private lemma discrPowerSeries_coeff (n : ℕ) :
    ((discrPowerSeries.coeff n : ℤ) : ℂ) = (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff n := by
  have h (z : ℍ) : HasSum
      (fun m : ℕ => ((discrPowerSeries.coeff m : ℤ) : ℂ) •
        Function.Periodic.qParam 1 (z : ℂ) ^ m) (CuspForm.discriminant z) := by
    simp only [smul_eq_mul, ← fourierParam_eq]
    change HasSum (integralQTerm discrPowerSeries z) (ModularForm.discriminant z)
    exact (discrPowerSeries_represents z).2
  exact ModularFormClass.qExpansion_coeff_unique (f := CuspForm.discriminant)
    one_pos one_mem_strictPeriods_SL h n

private lemma odd_sq_zmod_four (p : ℕ) (hp : Odd p) : (p : ZMod 4) ^ 2 = 1 := by
  obtain ⟨m, hm⟩ := hp
  rw [hm]
  push_cast
  have h₄ : (4 : ZMod 4) = 0 := by decide
  calc
    _ = 4 * ((m : ZMod 4) ^ 2 + (m : ZMod 4)) + 1 := by ring
    _ = _ := by rw [h₄, zero_mul, zero_add]

private lemma discrPowerSeries_mod_four (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    (discrPowerSeries.coeff p : ZMod 4) = (p : ZMod 4) + 1 := by
  have hs : σ 1 p = p + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)
  have h₄ : (p : ZMod 4) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, odd_sq_zmod_four p (hp.odd_of_ne_two hp₂), one_pow]
  have h₂₄ : ((24 : ℤ) : ZMod 4) = 0 := by decide
  simp only [discrPowerSeries, map_sub, Int.cast_sub, PowerSeries.coeff_C_mul, Int.cast_mul,
    h₂₄, zero_mul, sub_zero, divisorPowerSeries, PowerSeries.coeff_mk, Int.cast_pow,
    Int.cast_add, Int.cast_one, Int.cast_natCast, h₄, one_mul, hs, Nat.cast_add, Nat.cast_one]

end
end Derivative

end

private lemma levelOneDelta_prime (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∃ b : ℤ, fourierCoefficient levelOneDelta p = (b : ℂ) ∧
      (b : ZMod 4) = (p : ZMod 4) + 1 := by
  exact ⟨Derivative.discrPowerSeries.coeff p,
    (Derivative.discrPowerSeries_coeff p).symm, Derivative.discrPowerSeries_mod_four p hp hp₂⟩

private lemma odd_prime_power_mod_four (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    (p : ZMod 4) ^ 11 = (p : ZMod 4) := by
  have hs := Derivative.odd_sq_zmod_four p (hp.odd_of_ne_two hp₂)
  calc
    (p : ZMod 4) ^ 11 = ((p : ZMod 4) ^ 2) ^ 5 * (p : ZMod 4) := by ring
    _ = _ := by simp [hs]

private lemma transfer_from_primes {N : ℕ} (f : LevelCuspForm N 2)
    (g : LevelCuspForm 1 (2 * (6 : ℤ)))
    (hf : IsNormalizedEigenform f) (hg : IsNormalizedEigenform g)
    (hprime : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * N →
      ∃ a b : ℤ, fourierCoefficient f p = (a : ℂ) ∧ fourierCoefficient g p = (b : ℂ) ∧
        (a : ZMod 4) = (b : ZMod 4)) :
    ∀ n : ℕ, 0 < n → n.Coprime (2 * N) →
      ∃ a b : ℤ, fourierCoefficient f n = (a : ℂ) ∧ fourierCoefficient g n = (b : ℂ) ∧
        (a : ZMod 4) = (b : ZMod 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hcop
    by_cases h1 : n = 1
    · subst n
      exact ⟨1, 1, by simpa using hf.1, by simpa using hg.1, rfl⟩
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ : p ∣ n := n.minFac_dvd
    have hm₀ : 0 < m := by
      by_contra! hm₀
      have : m = 0 := by omega
      simp [this] at hm
      omega
    have hm_lt : m < n := by
      rw [hm]
      exact (Nat.lt_mul_iff_one_lt_left hm₀).2 hp.one_lt
    have hp_dvd : p ∣ n := ⟨m, hm⟩
    have hp_bad : ¬ p ∣ 2 * N := by
      intro hb
      exact hp.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hp_dvd hb))
    have hpN : ¬ p ∣ N := fun h => hp_bad (dvd_mul_of_dvd_right h _)
    have hp₂ : p ≠ 2 := by
      intro h
      apply hp_bad
      rw [h]
      exact dvd_mul_right _ _
    have hp1 : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
    obtain ⟨ap, bp, hap, hbp, hcp⟩ := hprime p hp hp_bad
    obtain ⟨am, bm, ham, hbm, hcm⟩ := ih m hm_lt hm₀
      (hcop.coprime_dvd_left ⟨p, by rw [hm, mul_comm]⟩)
    have hrf := hf.2 p hp m hm₀
    have hrg := hg.2 p hp m hm₀
    rw [← hm, hap, ham] at hrf
    rw [← hm, hbp, hbm] at hrg
    by_cases hpm : p ∣ m
    · have hmp₀ : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm₀ hpm) hp.pos
      have hmp_lt : m / p < n := (Nat.div_le_self _ _).trans_lt hm_lt
      have hmp_dvd : m / p ∣ n :=
        (Nat.div_dvd_of_dvd hpm).trans ⟨p, by rw [hm, mul_comm]⟩
      obtain ⟨ac, bc, hac, hbc, hcc⟩ := ih (m / p) hmp_lt hmp₀
        (hcop.coprime_dvd_left hmp_dvd)
      simp [hpm, hpN, hac] at hrf
      simp [hpm, hp1, hbc] at hrg
      refine ⟨ap * am - (p : ℤ) * ac, bp * bm - (p : ℤ) ^ 11 * bc, ?_, ?_, ?_⟩
      · push_cast
        linear_combination hrf
      · push_cast
        linear_combination hrg
      · push_cast
        rw [odd_prime_power_mod_four p hp hp₂, hcp, hcm, hcc]
    · simp [hpm] at hrf hrg
      exact ⟨ap * am, bp * bm, by push_cast; exact hrf, by push_cast; exact hrg,
        by push_cast; rw [hcp, hcm]⟩

private lemma integral_delta_difference {N : ℕ} (f : LevelCuspForm N 2)
    (hf : IsNormalizedEigenform f)
    (hprime : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * N →
      ∃ a : ℤ, fourierCoefficient f p = (a : ℂ) ∧ (a : ZMod 4) = (p : ZMod 4) + 1)
    (n : ℕ) (hn : n.Coprime (2 * N * 1)) :
    _root_.IsIntegral ℤ ((fourierCoefficient levelOneDelta n - fourierCoefficient f n) / 4) := by
  have hcop : n.Coprime (2 * N) := by simpa using hn
  have hn₀ : 0 < n := by
    by_contra! hn₀
    have : n = 0 := by omega
    simp [this, Nat.Coprime] at hcop
  obtain ⟨a, b, ha, hb, hc⟩ := transfer_from_primes f levelOneDelta hf levelOneDelta_eigen
    (fun p hp hp_bad => by
      have hp₂ : p ≠ 2 := by
        intro h
        apply hp_bad
        rw [h]
        exact dvd_mul_right _ _
      obtain ⟨a, ha, hac⟩ := hprime p hp hp_bad
      obtain ⟨b, hb, hbc⟩ := levelOneDelta_prime p hp hp₂
      exact ⟨a, b, ha, hb, hac.trans hbc.symm⟩) n hn₀ hcop
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 4).mp hc
  have heq : ((b : ℂ) - (a : ℂ)) / 4 = (c : ℂ) := by
    apply (div_eq_iff (by norm_num)).2
    have hc' : (b : ℂ) - (a : ℂ) = 4 * (c : ℂ) := by exact_mod_cast hc
    rw [hc', mul_comm]
  rw [ha, hb, heq]
  exact isIntegral_intCast c

theorem OMA.solution : type_of% @OMA.S_mo_229101.main := by
  intro E _ N f _ hE hf
  refine ⟨6, 1, levelOneDelta, by decide, by decide, levelOneDelta_eigen, ?_⟩
  exact integral_delta_difference f hf.2.1 (fun p hp hp_bad => by
    have hp₂ : p ≠ 2 := by
      intro h
      apply hp_bad
      rw [h]
      exact dvd_mul_right _ _
    exact attached_prime_coeff E f hE hf p hp hp₂
      (fun h => hp_bad (dvd_mul_of_dvd_right h _)))
