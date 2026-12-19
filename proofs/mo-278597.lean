/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), statement commit 792f2558996878fd675e7a9bcdb67000ca88a5b8, based on the MathOverflow question by Golden Wave (https://mathoverflow.net/questions/278597).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #228929.
Source: https://github.com/evnsnclr/open-math-agents/blob/ed192e365e996ed2ce660e86b01dc44ec66397cf/proofs/mo-278597.lean
Source commit: ed192e365e996ed2ce660e86b01dc44ec66397cf
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_278597

/- The crux is to show that the upper triangular determinant-one subgroup
of GL₂(ℂ) is a Borel in the determinant-one subgroup. Explicitly, for
G = {g : GL₂(ℂ) | det(g) = 1} and P = {g ∈ G | g₁₀ = 0}, prove
P ≤ G, DefinedOver ℂ P, ZariskiConnected P, and Group.IsSolvable P,
and prove that for every V : Subgroup (GL₂(ℂ)), if P ≤ V, V ≤ G,
DefinedOver ℂ V, ZariskiConnected V, and Group.IsSolvable V, then V ≤ P.
For maximality, a single V element with nonzero lower-left entry gives
the Weyl matrix via Bruhat factorization and hence all of G, whose
elementary matrices are commutators. -/

open Matrix Set Pointwise
open scoped Matrix.Norms.Elementwise Topology

namespace OMA.Mo278597

noncomputable section

open OMA.S_mo_278597

variable {R : Type*} [CommRing R]

private def mat (a b c d : R) : Mat 2 R := !![a, b; c, d]

private theorem det_mat (a b c d : R) : (mat a b c d).det = a*d-b*c :=
  Matrix.det_fin_two_of ..

private def gl (a b c d : R) (h : a*d-b*c = 1) : LinGroup 2 R :=
  Matrix.SpecialLinearGroup.toGL ⟨mat a b c d, (det_mat ..).trans h⟩

private abbrev a (g : LinGroup 2 R) := g.val 0 0
private abbrev b (g : LinGroup 2 R) := g.val 0 1
private abbrev c (g : LinGroup 2 R) := g.val 1 0
private abbrev d (g : LinGroup 2 R) := g.val 1 1

@[simp] private theorem a_gl (x y z w : R) (h) : a (gl x y z w h) = x := rfl
@[simp] private theorem b_gl (x y z w : R) (h) : b (gl x y z w h) = y := rfl
@[simp] private theorem c_gl (x y z w : R) (h) : c (gl x y z w h) = z := rfl
@[simp] private theorem d_gl (x y z w : R) (h) : d (gl x y z w h) = w := rfl

private theorem ext₂ {g h : LinGroup 2 R}
    (ha : a g = a h) (hb : b g = b h) (hc : c g = c h) (hd : d g = d h) :
    g = h := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem mul_a (g h : LinGroup 2 R) : a (g*h) = a g*a h + b g*c h := by
  simp [a, b, c, Matrix.mul_apply, Fin.sum_univ_two]
private theorem mul_b (g h : LinGroup 2 R) : b (g*h) = a g*b h + b g*d h := by
  simp [a, b, d, Matrix.mul_apply, Fin.sum_univ_two]
private theorem mul_c (g h : LinGroup 2 R) : c (g*h) = c g*a h + d g*c h := by
  simp [a, c, d, Matrix.mul_apply, Fin.sum_univ_two]
private theorem mul_d (g h : LinGroup 2 R) : d (g*h) = c g*b h + d g*d h := by
  simp [b, c, d, Matrix.mul_apply, Fin.sum_univ_two]

private theorem det_gl (x y z w : R) (h) : (gl x y z w h).val.det = 1 :=
  (det_mat ..).trans h

private theorem det_eq (g : LinGroup 2 R) : g.val.det = a g*d g-b g*c g :=
  Matrix.det_fin_two _

private theorem inv_eq (g : LinGroup 2 R) (h : g.val.det = 1) :
    g⁻¹ = gl (d g) (-b g) (-c g) (a g) (by rw [← h, det_eq]; ring) := by
  apply inv_eq_of_mul_eq_one_right
  have he := (det_eq g).symm.trans h
  apply ext₂ <;> simp [mul_a, mul_b, mul_c, mul_d, a, b, c, d]
  · linear_combination he
  · ring
  · ring
  · linear_combination he

private def upper (x : R) : LinGroup 2 R := gl 1 x 0 1 (by simp)
private def lower (x : R) : LinGroup 2 R := gl 1 0 x 1 (by simp)
private def diag (x : Rˣ) : LinGroup 2 R :=
  gl x 0 0 (↑x⁻¹) (by simp)
private def weyl : LinGroup 2 R := gl 0 (-1) 1 0 (by simp)

private theorem ext_map {S : Type*} [CommRing S] (f : R →+* S) (g : LinGroup 2 R) :
    a (Matrix.GeneralLinearGroup.map f g) = f (a g) ∧
    b (Matrix.GeneralLinearGroup.map f g) = f (b g) ∧
    c (Matrix.GeneralLinearGroup.map f g) = f (c g) ∧
    d (Matrix.GeneralLinearGroup.map f g) = f (d g) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem map_upper {S : Type*} [CommRing S] (f : R →+* S) (x : R) :
    Matrix.GeneralLinearGroup.map f (upper x) = upper (f x) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ext_map f (upper x)
  apply ext₂ <;> simp_all [upper]

private def sl : Subgroup (LinGroup 2 R) where
  carrier := {g | g.val.det = 1}
  one_mem' := Matrix.det_one
  mul_mem' {g h} hg hh := by
    change (g.val * h.val).det = 1
    rw [Matrix.det_mul, hg, hh, mul_one]
  inv_mem' {g} hg := by
    change g.val.det = 1 at hg
    change (g⁻¹ : LinGroup 2 R).val.det = 1
    rw [inv_eq g hg, det_gl]

private def tri : Subgroup (LinGroup 2 R) where
  carrier := {g | g ∈ (sl : Subgroup (LinGroup 2 R)) ∧ c g = 0}
  one_mem' := ⟨sl.one_mem, by simp [c]⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨hg, hg'⟩ := hg
    obtain ⟨hh, hh'⟩ := hh
    exact ⟨sl.mul_mem hg hh, by simp [mul_c, hg', hh']⟩
  inv_mem' {g} hg := by
    obtain ⟨hg, hg'⟩ := hg
    exact ⟨sl.inv_mem hg, by rw [inv_eq g hg, c_gl, hg', neg_zero]⟩

private def diagonal : Subgroup (LinGroup 2 R) where
  carrier := {g | g ∈ (tri : Subgroup (LinGroup 2 R)) ∧ b g = 0}
  one_mem' := ⟨tri.one_mem, by simp [b]⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨hg, hg'⟩ := hg
    obtain ⟨hh, hh'⟩ := hh
    exact ⟨tri.mul_mem hg hh, by simp [mul_b, hg', hh']⟩
  inv_mem' {g} hg := by
    obtain ⟨hg, hg'⟩ := hg
    have hdet : g.val.det = 1 := hg.1
    exact ⟨tri.inv_mem hg, by rw [inv_eq g hdet, b_gl, hg', neg_zero]⟩

private def ugrp : Subgroup (LinGroup 2 R) where
  carrier := {g | g ∈ (tri : Subgroup (LinGroup 2 R)) ∧ a g = 1 ∧ d g = 1}
  one_mem' := ⟨tri.one_mem, by simp [a, d]⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨hg, hga, hgd⟩ := hg
    obtain ⟨hh, hha, hhd⟩ := hh
    have hgc : c g = 0 := hg.2
    have hhc : c h = 0 := hh.2
    exact ⟨tri.mul_mem hg hh, by simp [mul_a, hga, hha, hhc],
      by simp [mul_d, hgc, hgd, hhd]⟩
  inv_mem' {g} hg := by
    obtain ⟨hg, hga, hgd⟩ := hg
    have hdet : g.val.det = 1 := hg.1
    exact ⟨tri.inv_mem hg, by rw [inv_eq g hdet, a_gl, hgd],
      by rw [inv_eq g hdet, d_gl, hga]⟩

private theorem upper_in (x : R) : upper x ∈ ugrp := by
  exact ⟨⟨det_gl .., c_gl ..⟩, a_gl .., d_gl ..⟩

private theorem diag_in (x : Rˣ) : diag x ∈ diagonal := by
  exact ⟨⟨det_gl .., c_gl ..⟩, b_gl ..⟩

private theorem lower_in (x : R) : lower x ∈ sl := det_gl ..

private theorem weyl_in : (weyl : LinGroup 2 R) ∈ sl := det_gl ..

private theorem tri_eq (g : LinGroup 2 R) (hg : g ∈ tri) :
    ∃ x : Rˣ, g = diag x * upper (↑x⁻¹ * b g) := by
  have hc : c g = 0 := hg.2
  have hd : a g * d g = 1 := by
    have he : g.val.det = 1 := hg.1
    simpa [det_eq, hc] using he
  let x : Rˣ := ⟨a g, d g, hd, (mul_comm _ _).trans hd⟩
  refine ⟨x, ?_⟩
  apply ext₂ <;> simp [mul_a, mul_b, mul_c, mul_d, diag, upper, x, hc, ← mul_assoc, hd]

private theorem diag_eq (g : LinGroup 2 R) (hg : g ∈ diagonal) :
    ∃ x : Rˣ, g = diag x := by
  obtain ⟨x, hx⟩ := tri_eq g hg.1
  have hb : b g = 0 := hg.2
  refine ⟨x, ?_⟩
  have h0 : upper (0 : R) = 1 := by
    apply ext₂ <;> simp only [upper, a_gl, b_gl, c_gl, d_gl] <;> simp [a, b, c, d]
  simpa [hb, h0] using hx

private theorem ugrp_eq (g : LinGroup 2 R) (hg : g ∈ ugrp) :
    g = upper (b g) := by
  obtain ⟨⟨_, hc⟩, ha, hd⟩ := hg
  apply ext₂ <;> simp [upper, ha, hc, hd]

private theorem bruhat {F : Type*} [Field F] (g : LinGroup 2 F)
    (hg : g ∈ sl) (hc : c g ≠ 0) :
    g = upper (a g / c g) * diag ((Units.mk0 _ hc)⁻¹) * weyl * upper (d g / c g) := by
  have he : a g * d g - b g * c g = 1 := (det_eq g).symm.trans hg
  apply ext₂ <;> simp [mul_a, mul_b, mul_c, mul_d, upper, diag, weyl, Units.val_inv_eq_inv_val]
  · exact (div_mul_cancel₀ _ hc).symm
  · field_simp
    linear_combination -he
  · rw [mul_comm, div_mul_cancel₀ _ hc]


private theorem upper_zero : upper (0 : R) = 1 := by
  apply ext₂ <;> simp only [upper, a_gl, b_gl, c_gl, d_gl] <;> simp [a, b, c, d]

private theorem upper_add (x y : R) : upper (x + y) = upper x * upper y := by
  apply ext₂ <;> simp [upper, mul_a, mul_b, mul_c, mul_d, add_comm]

private theorem diag_inv (x : Rˣ) : (diag x)⁻¹ = diag x⁻¹ := by
  rw [inv_eq _ (diag_in x).1.1]
  apply ext₂ <;> simp [diag]

private theorem upper_inv (x : R) : (upper x)⁻¹ = upper (-x) := by
  rw [inv_eq _ (upper_in x).1.1]
  apply ext₂ <;> simp [upper]

private theorem lower_inv (x : R) : (lower x)⁻¹ = lower (-x) := by
  rw [inv_eq _ (lower_in x)]
  apply ext₂ <;> simp [lower]

private theorem upper_in_tri (x : R) : upper x ∈ tri := (upper_in x).1

private theorem diag_in_tri (x : Rˣ) : diag x ∈ tri := (diag_in x).1

private theorem weyl_decomp : (weyl : LinGroup 2 R) = upper (-1) * lower 1 * upper (-1) := by
  apply ext₂ <;> simp [mul_a, mul_b, mul_c, mul_d, upper, lower, weyl]

private theorem diag_decomp (x : Rˣ) :
    diag x * weyl = upper (-(x : R)) * lower (↑x⁻¹ : R) * upper (-(x : R)) := by
  apply ext₂ <;> simp [mul_a, mul_b, mul_c, mul_d, upper, lower, diag, weyl, Units.inv_mul]

private theorem sl_generated {F : Type*} [Field F] (W : Subgroup (LinGroup 2 F))
    (hu : ∀ x, upper x ∈ W) (hl : ∀ x, lower x ∈ W) : sl ≤ W := by
  have hw : weyl ∈ W := by
    rw [weyl_decomp]
    exact W.mul_mem (W.mul_mem (hu _) (hl _)) (hu _)
  have hd (x : Fˣ) : diag x ∈ W := by
    have hm : diag x * weyl ∈ W := by
      rw [diag_decomp]
      exact W.mul_mem (W.mul_mem (hu _) (hl _)) (hu _)
    simpa using W.mul_mem hm (W.inv_mem hw)
  intro g hg
  by_cases hc : c g = 0
  · obtain ⟨x, hx⟩ := tri_eq g ⟨hg, hc⟩
    rw [hx]
    exact W.mul_mem (hd _) (hu _)
  · rw [bruhat g hg hc]
    exact W.mul_mem (W.mul_mem (W.mul_mem (hu _) (hd _)) hw) (hu _)

open scoped commutatorElement

private def two : ℂˣ := Units.mk0 2 (by norm_num)

private theorem upper_comm (x : ℂ) :
    ⁅diag two, upper (x / 3)⁆ = upper x := by
  rw [commutatorElement_def, diag_inv, upper_inv]
  apply ext₂ <;>
    norm_num [mul_a, mul_b, mul_c, mul_d, upper, diag, two, Units.val_inv_eq_inv_val]
  ring

private theorem lower_comm (x : ℂ) :
    ⁅diag two, lower (-(4 * x) / 3)⁆ = lower x := by
  rw [commutatorElement_def, diag_inv, lower_inv]
  apply ext₂ <;>
    norm_num [mul_a, mul_b, mul_c, mul_d, lower, diag, two, Units.val_inv_eq_inv_val]
  ring

private theorem sl_not_solvable : ¬ Group.IsSolvable (sl : Subgroup (LinGroup 2 ℂ)) := by
  intro h
  let G : Subgroup (LinGroup 2 ℂ) := sl
  have hcomm : ⁅G, G⁆ = G := by
    apply le_antisymm (Subgroup.commutator_le_self G)
    apply sl_generated
    · intro x
      rw [← upper_comm x]
      exact Subgroup.commutator_mem_commutator (diag_in two).1.1 (upper_in _).1.1
    · intro x
      rw [← lower_comm x]
      exact Subgroup.commutator_mem_commutator (diag_in two).1.1 (lower_in _)
  have hmap (n : ℕ) : (derivedSeries G n).map G.subtype = G := by
    induction n with
    | zero => simp [← MonoidHom.range_eq_map]
    | succ n ih => rw [derivedSeries_succ, Subgroup.map_commutator, ih, hcomm]
  obtain ⟨n, hn⟩ := h.solvable
  have he := hmap n
  change derivedSeries G n = ⊥ at hn
  rw [hn, Subgroup.map_bot] at he
  have hu : upper (1 : ℂ) ∈ G := (upper_in _).1.1
  rw [← he, Subgroup.mem_bot] at hu
  have hh := congrArg b hu
  simp only [upper, b_gl, show b (1 : LinGroup 2 ℂ) = 0 by simp [b], one_ne_zero] at hh

private theorem tri_max (V : Subgroup (LinGroup 2 ℂ)) (hPV : tri ≤ V)
    (hVG : V ≤ sl) (hs : Group.IsSolvable V) : V ≤ tri := by
  intro g hg
  refine ⟨hVG hg, ?_⟩
  by_contra hc
  let x := upper (a g / c g) * diag ((Units.mk0 _ hc)⁻¹)
  let y := upper (d g / c g)
  have hx : x ∈ V := V.mul_mem (hPV (upper_in_tri _)) (hPV (diag_in_tri _))
  have hy : y ∈ V := hPV (upper_in_tri _)
  have hgw : g = x * weyl * y := bruhat _ (hVG hg) hc
  have hw : weyl ∈ V := by
    have hz := V.mul_mem (V.mul_mem (V.inv_mem hx) hg) (V.inv_mem hy)
    simpa [hgw, mul_assoc] using hz
  have hGV : sl ≤ V := by
    intro f hf
    by_cases hcf : c f = 0
    · exact hPV ⟨hf, hcf⟩
    · rw [bruhat f hf hcf]
      exact V.mul_mem
        (V.mul_mem (V.mul_mem (hPV (upper_in_tri _)) (hPV (diag_in_tri _))) hw)
        (hPV (upper_in_tri _))
  exact sl_not_solvable (Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hGV) (Subgroup.inclusion_injective hGV))

private def triChar (g : (tri : Subgroup (LinGroup 2 R))) : Rˣ :=
  ⟨a g.val, d g.val, by
    have H : g.val.val.det = 1 := g.property.1
    have hc : c g.val = 0 := g.property.2
    simpa [det_eq, hc] using H,
    by
      have H : g.val.val.det = 1 := g.property.1
      have hc : c g.val = 0 := g.property.2
      simpa [det_eq, hc, mul_comm] using H⟩

private def triCharacter : (tri : Subgroup (LinGroup 2 R)) →* Rˣ where
  toFun := triChar
  map_one' := Units.ext (by simp [triChar, a])
  map_mul' g h := Units.ext (by
    change a (g.val * h.val) = a g.val * a h.val
    have hc : c h.val = 0 := h.property.2
    simp [mul_a, hc])

private def upperHom : Multiplicative R →* (tri : Subgroup (LinGroup 2 R)) where
  toFun x := ⟨upper x.toAdd, upper_in_tri _⟩
  map_one' := Subtype.ext upper_zero
  map_mul' x y := Subtype.ext (upper_add x.toAdd y.toAdd)

private theorem tri_solvable : Group.IsSolvable (tri : Subgroup (LinGroup 2 R)) := by
  refine Group.isSolvable_of_ker_le_range (upperHom (R := R)) triCharacter ?_
  intro g hg
  have ha : a g.val = 1 := congrArg Units.val (triCharacter.mem_ker.mp hg)
  have hd : d g.val = 1 := by
    have he := (triChar g).val_inv
    change a g.val * d g.val = 1 at he
    simpa [ha] using he
  exact ⟨Multiplicative.ofAdd (b g.val),
    Subtype.ext (ugrp_eq g.val ⟨g.property, ha, hd⟩).symm⟩


private theorem cont_mat {X : Type*} [TopologicalSpace X] {F : Type*}
    [CommRing F] [TopologicalSpace F] {f g h k : X → F} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    Continuous (fun x => mat (f x) (g x) (h x) (k x)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact hf
  · exact hg
  · exact hh
  · exact hk

private theorem cont_upper : Continuous (upper : ℂ → LinGroup 2 ℂ) := by
  rw [Units.continuous_iff]
  constructor
  · exact cont_mat continuous_const continuous_id continuous_const continuous_const
  · simp only [upper_inv]
    exact cont_mat continuous_const continuous_neg continuous_const continuous_const

private theorem cont_lower : Continuous (lower : ℂ → LinGroup 2 ℂ) := by
  rw [Units.continuous_iff]
  constructor
  · exact cont_mat continuous_const continuous_const continuous_id continuous_const
  · simp only [lower_inv]
    exact cont_mat continuous_const continuous_const continuous_neg continuous_const

private theorem cont_diag {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] : Continuous (diag : Fˣ → LinGroup 2 F) := by
  rw [Units.continuous_iff]
  constructor
  · exact cont_mat Units.continuous_val continuous_const continuous_const
      (Units.continuous_val.comp continuous_inv)
  · simp only [diag_inv]
    exact cont_mat (Units.continuous_val.comp continuous_inv) continuous_const
      continuous_const (by simpa only [inv_inv] using
        (Units.continuous_val : Continuous (Units.val : Fˣ → F)))

private theorem defined_closed (A : Set (LinGroup 2 ℂ)) (hA : DefinedOver ℂ A) :
    IsClosed A := by
  obtain ⟨fs, rfl⟩ := hA
  have hcoord : Continuous (coordinates (n := 2)) := by
    apply continuous_pi
    intro i
    cases i with
    | none =>
        exact continuous_id.matrix_det.comp (Units.continuous_val.comp continuous_inv)
    | some p =>
        exact (continuous_id.matrix_elem p.1 p.2).comp
          (Units.continuous_val : Continuous (Units.val : LinGroup 2 ℂ → Mat 2 ℂ))
  have hpoly (f : Equation 2 ℂ) :
      IsClosed {g : LinGroup 2 ℂ | f.eval₂ (algebraMap ℂ ℂ) (coordinates g) = 0} := by
    simp only [Algebra.algebraMap_self, MvPolynomial.eval₂_id]
    exact isClosed_eq (f.continuous_eval.comp hcoord) continuous_const
  simpa only [Set.ofPred_forall] using isClosed_iInter (fun f =>
    isClosed_iInter (fun _ : f ∈ fs => hpoly f))

private theorem zariski_of_connected (A : Set (LinGroup 2 ℂ)) (hA : IsPreconnected A) :
    ZariskiConnected A := by
  intro B C hB hC hcov hd
  apply isPreconnected_iff_subset_of_disjoint_closed.mp hA B C
    (defined_closed B hB) (defined_closed C hC) hcov
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact Set.disjoint_left.mp hd ⟨hx.1, hx.2.1⟩ ⟨hx.1, hx.2.2⟩

private theorem sl_connected : IsConnected ((sl : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  let G : Subgroup (LinGroup 2 ℂ) := sl
  let W : Subgroup G := Subgroup.connectedComponentOfOne G
  have hW : G ≤ W.map G.subtype := by
    apply sl_generated
    · intro x
      let f : ℂ → G := fun t => ⟨upper t, (upper_in t).1.1⟩
      have hf : Continuous f := cont_upper.subtype_mk _
      have h₁ : (1 : G) ∈ Set.range f := ⟨0, Subtype.ext upper_zero⟩
      exact ⟨f x, (isConnected_range hf).isPreconnected.subset_connectedComponent h₁
        (Set.mem_range_self x), rfl⟩
    · intro x
      let f : ℂ → G := fun t => ⟨lower t, lower_in t⟩
      have hf : Continuous f := cont_lower.subtype_mk _
      have h₀ : lower (0 : ℂ) = 1 := by
        apply ext₂ <;> simp only [lower, a_gl, b_gl, c_gl, d_gl] <;> simp [a,b,c,d]
      have h₁ : (1 : G) ∈ Set.range f := ⟨0, Subtype.ext h₀⟩
      exact ⟨f x, (isConnected_range hf).isPreconnected.subset_connectedComponent h₁
        (Set.mem_range_self x), rfl⟩
  have hEq : (G : Set (LinGroup 2 ℂ)) = (G.subtype : G → LinGroup 2 ℂ) ''
      connectedComponent (1 : G) := by
    ext x
    constructor
    · exact fun hx => hW hx
    · rintro ⟨y, _, rfl⟩
      exact y.property
  change IsConnected (G : Set (LinGroup 2 ℂ))
  rw [hEq]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

private theorem complex_units_connected : ConnectedSpace ℂˣ := by
  let s := ({(0 : ℂ)} : Set ℂ)ᶜ
  have hs : IsConnected s :=
    isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _
  let : ConnectedSpace s := isConnected_iff_connectedSpace.mp hs
  let f : s → ℂˣ := fun x => Units.mk0 x.val x.property
  have hf : Continuous f := by
    rw [Units.continuous_iff]
    exact ⟨continuous_subtype_val, continuous_subtype_val.inv₀ (fun x => x.property)⟩
  refine Function.Surjective.connectedSpace ?_ hf
  intro u
  exact ⟨⟨u.val, Units.ne_zero u⟩, Units.ext rfl⟩

private theorem tri_connected : IsConnected ((tri : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  let : ConnectedSpace ℂˣ := complex_units_connected
  let f : ℂˣ × ℂ → LinGroup 2 ℂ := fun p => diag p.1 * upper p.2
  have hf : Continuous f := (cont_diag.comp continuous_fst).mul (cont_upper.comp continuous_snd)
  have he : ((tri : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) = Set.range f := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := tri_eq x hx
      exact ⟨(u, (↑u⁻¹ : ℂ) * b x), hu.symm⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact tri.mul_mem (diag_in_tri u) (upper_in_tri v)
  rw [he]
  exact isConnected_range hf

private theorem ugrp_connected : IsConnected ((ugrp : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  convert isConnected_range cont_upper using 1
  ext g
  exact ⟨fun h => ⟨b g, (ugrp_eq g h).symm⟩, by rintro ⟨x, rfl⟩; exact upper_in x⟩

private theorem diag_connected : IsConnected ((diagonal : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  let : ConnectedSpace ℂˣ := complex_units_connected
  convert isConnected_range (cont_diag (F := ℂ)) using 1
  ext g
  exact ⟨fun h => by obtain ⟨x, hx⟩ := diag_eq g h; exact ⟨x, hx.symm⟩,
    by rintro ⟨x, rfl⟩; exact diag_in x⟩


private theorem defined_zero (F : Type*) [Field F] [Algebra F ℂ]
    (f : Equation 2 F) :
    DefinedOver F {g | f.eval₂ (algebraMap F ℂ) (coordinates g) = 0} := by
  exact ⟨{f}, by simp⟩

private theorem defined_inter {F : Type*} [Field F] [Algebra F ℂ]
    {A B : Set (LinGroup 2 ℂ)} (hA : DefinedOver F A) (hB : DefinedOver F B) :
    DefinedOver F (A ∩ B) := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  refine ⟨u ∪ v, ?_⟩
  ext g
  constructor
  · rintro ⟨hu, hv⟩ f (hf | hf)
    · exact hu f hf
    · exact hv f hf
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩

private def entryPoly {F : Type*} [Field F] (i j : Fin 2) : Equation 2 F :=
  MvPolynomial.X (some (i,j))

@[simp] private theorem eval_entry {F : Type*} [Field F] [Algebra F ℂ]
    (g : LinGroup 2 ℂ) (i j : Fin 2) :
    (entryPoly i j : Equation 2 F).eval₂ (algebraMap F ℂ) (coordinates g) = g.val i j := by
  simp [entryPoly, coordinates]

private theorem sl_defined (F : Type*) [Field F] [Algebra F ℂ] :
    DefinedOver F ((sl : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  convert defined_zero F
    (entryPoly 0 0 * entryPoly 1 1 - entryPoly 0 1 * entryPoly 1 0 - 1) using 1
  ext g
  change g.val.det = 1 ↔ _ 
  simp [det_eq, a, b, c, d, sub_eq_zero]

private theorem tri_defined (F : Type*) [Field F] [Algebra F ℂ] :
    DefinedOver F ((tri : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  convert defined_inter (sl_defined F) (defined_zero F (entryPoly 1 0)) using 1
  ext g
  change (g ∈ sl ∧ c g = 0) ↔ _
  simp [c]

private theorem diag_defined (F : Type*) [Field F] [Algebra F ℂ] :
    DefinedOver F ((diagonal : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  convert defined_inter (tri_defined F) (defined_zero F (entryPoly 0 1)) using 1
  ext g
  change (g ∈ tri ∧ b g = 0) ↔ _
  simp [b]

private theorem ugrp_defined :
    DefinedOver ℂ ((ugrp : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  convert defined_inter (tri_defined ℂ) (defined_inter
    (defined_zero ℂ (entryPoly 0 0 - 1)) (defined_zero ℂ (entryPoly 1 1 - 1))) using 1
  ext g
  change (g ∈ tri ∧ a g = 1 ∧ d g = 1) ↔ _
  simp [entryPoly, coordinates, a, d, sub_eq_zero]

private theorem bot_defined :
    DefinedOver ℂ ((⊥ : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  convert defined_inter (ugrp_defined) (defined_zero ℂ (entryPoly 0 1)) using 1
  ext g
  simp only [Subgroup.mem_bot, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, eval_entry]
  constructor
  · rintro rfl
    exact ⟨ugrp.one_mem, by simp⟩
  · rintro ⟨hg, hb⟩
    rw [ugrp_eq g hg, show b g = 0 from hb, upper_zero]

private theorem tri_borel : IsBorel tri (sl : Subgroup (LinGroup 2 ℂ)) := by
  refine ⟨⟨fun _ h => h.1, tri_defined ℂ, zariski_of_connected _ tri_connected.isPreconnected,
    tri_solvable⟩, ?_⟩
  intro V hV hPV
  exact tri_max V hPV hV.1 hV.2.2.2

private theorem tri_parabolic : IsMinimalParabolic tri (sl : Subgroup (LinGroup 2 ℂ)) := by
  refine ⟨⟨fun _ h => h.1, tri_defined ℚ, tri, le_rfl, tri_borel⟩, ?_⟩
  rintro Q ⟨_, _, B, hBQ, hB⟩ hQP
  exact (hB.2 tri_borel.1 (hBQ.trans hQP)).trans hBQ

private theorem unip_entries (g : LinGroup 2 ℂ) (h : IsUnipotent g) :
    (a g - 1)^2 + b g*c g = 0 ∧
      (a g - 1)*b g + b g*(d g - 1) = 0 ∧
      c g*(a g - 1) + (d g - 1)*c g = 0 ∧
      c g*b g + (d g - 1)^2 = 0 := by
  change (g.val - 1)^2 = 0 at h
  have hentry (i j : Fin 2) := congrArg (fun m : Mat 2 ℂ => m i j) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, a, b, c] using hentry 0 0
  · simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, a, b, d] using hentry 0 1
  · simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, a, c, d] using hentry 1 0
  · simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, b, c, d] using hentry 1 1

private theorem unip_tri (g : LinGroup 2 ℂ) (hu : IsUnipotent g) (hg : g ∈ tri) :
    g ∈ ugrp := by
  have hc : c g = 0 := hg.2
  obtain ⟨h₁, _, _, h₂⟩ := unip_entries g hu
  have h₁' : (a g - 1)^2 = 0 := by simpa [hc] using h₁
  have h₂' : (d g - 1)^2 = 0 := by simpa [hc] using h₂
  exact ⟨hg, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₁'), sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₂')⟩

private theorem ugrp_unip (g : LinGroup 2 ℂ) (hg : g ∈ ugrp) : IsUnipotent g := by
  rw [ugrp_eq g hg]
  change (((upper (b g)).val - 1) ^ 2 : Mat 2 ℂ) = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.one_apply]
  · change (a (upper (b g)) - _) * _ + (b (upper (b g)) - _) * _ = 0
    simp [upper]
  · change (a (upper (b g)) - _) * _ + (b (upper (b g)) - _) * _ = 0
    simp [upper]
  · change (c (upper (b g)) - _) * _ + (d (upper (b g)) - _) * _ = 0
    simp [upper]
  · change (c (upper (b g)) - _) * _ + (d (upper (b g)) - _) * _ = 0
    simp [upper]

private theorem ugrp_normal : IsNormalIn ugrp (tri : Subgroup (LinGroup 2 ℂ)) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro g hg u hu
  have hg' := tri.inv_mem hg
  have h₁ : c g = 0 := hg.2
  have h₂ : c u = 0 := hu.1.2
  have h₃ : c g⁻¹ = 0 := hg'.2
  have hdet : g.val.det = 1 := hg.1
  have had : a g * d g = 1 := by simpa [det_eq, h₁] using hdet
  refine ⟨tri.mul_mem (tri.mul_mem hg hu.1) hg', ?_, ?_⟩
  · rw [mul_a, mul_a, hu.2.1, h₂, h₃, inv_eq g hdet, a_gl]
    simpa using had
  · rw [mul_d, mul_d, mul_c, h₁, h₂, hu.2.2, inv_eq g hdet, d_gl]
    simpa [mul_comm] using had

private theorem tri_radical : IsUnipotentRadical ugrp (tri : Subgroup (LinGroup 2 ℂ)) := by
  refine ⟨⟨ugrp_defined, zariski_of_connected _ ugrp_connected.isPreconnected, ugrp_normal, ugrp_unip⟩, ?_⟩
  intro V hV g hg
  exact unip_tri g (hV.2.2.2 g hg) (hV.2.2.1.1 hg)

private theorem bot_radical {G : Subgroup (LinGroup 2 ℂ)}
    (h : ∀ V, IsNormalIn V G → (∀ v ∈ V, IsUnipotent v) → V ≤ ⊥) :
    IsUnipotentRadical ⊥ G := by
  refine ⟨⟨bot_defined, ?_, ?_, ?_⟩, ?_⟩
  · apply zariski_of_connected
    rw [Subgroup.coe_bot]
    exact isPreconnected_singleton
  · refine ⟨bot_le, ?_⟩
    intro g hg u hu
    rw [Subgroup.mem_bot.mp hu]
    simp
  · intro v hv
    rw [Subgroup.mem_bot.mp hv]
    simp [IsUnipotent]
  · intro V hV
    exact h V hV.2.2.1 hV.2.2.2

private theorem unip_trace (g : LinGroup 2 ℂ) (h : IsUnipotent g) : a g + d g = 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := unip_entries g h
  by_contra ht
  have hne : a g + d g - 2 ≠ 0 := sub_ne_zero.mpr ht
  have hb : b g = 0 := (mul_eq_zero.mp (show b g * (a g + d g - 2) = 0 by
    linear_combination h₂)).resolve_right hne
  have hc : c g = 0 := (mul_eq_zero.mp (show c g * (a g + d g - 2) = 0 by
    linear_combination h₃)).resolve_right hne
  have ha : a g = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by simpa [hb] using h₁ :
    (a g - 1)^2 = 0))
  have hd : d g = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by simpa [hc] using h₄ :
    (d g - 1)^2 = 0))
  exact ht (by rw [ha, hd]; norm_num)

private theorem sl_radical : IsUnipotentRadical ⊥ (sl : Subgroup (LinGroup 2 ℂ)) := by
  apply bot_radical
  intro V hN hU g hg
  have hdet : g.val.det = 1 := hN.1 hg
  have he := (det_eq g).symm.trans hdet
  have hcomm (x : LinGroup 2 ℂ) (hx : x ∈ sl) : ⁅x, g⁆ ∈ V := by
    exact V.mul_mem (hN.2 x hx g hg) (V.inv_mem hg)
  have hu := unip_trace _ (hU _ (hcomm (upper 1) (upper_in _).1.1))
  have hl := unip_trace _ (hU _ (hcomm (lower 1) (lower_in _)))
  have hc : c g = 0 := by
    rw [commutatorElement_def, upper_inv, inv_eq g hdet] at hu
    simp only [mul_a, mul_b, mul_c, mul_d, upper, a_gl, b_gl, c_gl, d_gl] at hu
    have hz : (c g)^2 = 0 := by linear_combination hu - 2 * he
    exact eq_zero_of_pow_eq_zero hz
  have hb : b g = 0 := by
    rw [commutatorElement_def, lower_inv, inv_eq g hdet] at hl
    simp only [mul_a, mul_b, mul_c, mul_d, lower, a_gl, b_gl, c_gl, d_gl] at hl
    have hz : (b g)^2 = 0 := by linear_combination hl - 2 * he
    exact eq_zero_of_pow_eq_zero hz
  have hg' : g ∈ ugrp := unip_tri g (hU _ hg) ⟨hdet, hc⟩
  rw [Subgroup.mem_bot, ugrp_eq g hg', hb, upper_zero]

private theorem sl_reductive : IsReductive (sl : Subgroup (LinGroup 2 ℂ)) :=
  ⟨sl_defined ℚ, zariski_of_connected _ sl_connected.isPreconnected, sl_radical⟩


private theorem map_det {S : Type*} [CommRing S] (f : R →+* S) (g : LinGroup 2 R) :
    (Matrix.GeneralLinearGroup.map f g).val.det = f g.val.det := by
  obtain ⟨ha,hb,hc,hd⟩ := ext_map f g
  rw [det_eq, ha, hb, hc, hd, det_eq, map_sub, map_mul, map_mul]

private theorem map_diag {S : Type*} [CommRing S] (f : R →+* S) (x : Rˣ) :
    Matrix.GeneralLinearGroup.map f (diag x) = diag (Units.map f.toMonoidHom x) := by
  obtain ⟨ha,hb,hc,hd⟩ := ext_map f (diag x)
  apply ext₂ <;> simp_all [diag]

private theorem map_sl_iff {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : LinGroup 2 R) :
    Matrix.GeneralLinearGroup.map f g ∈ sl ↔ g ∈ sl := by
  change (Matrix.GeneralLinearGroup.map f g).val.det = 1 ↔ g.val.det = 1
  rw [map_det, ← map_one f, hf.eq_iff]

private theorem points_sl (F : Type*) [Field F] [Algebra F ℂ] :
    points F (sl : Subgroup (LinGroup 2 ℂ)) = sl := by
  ext g
  exact map_sl_iff _ (algebraMap F ℂ).injective g

private theorem points_diag (F : Type*) [Field F] [Algebra F ℂ] :
    points F (diagonal : Subgroup (LinGroup 2 ℂ)) = diagonal := by
  ext g
  let f := algebraMap F ℂ
  obtain ⟨_, hb, hc, _⟩ := ext_map f g
  change ((Matrix.GeneralLinearGroup.map f g ∈ sl ∧ c (Matrix.GeneralLinearGroup.map f g) = 0)
      ∧ b (Matrix.GeneralLinearGroup.map f g) = 0) ↔ _
  rw [map_sl_iff f f.injective, hc, hb, map_eq_zero_iff f f.injective,
    map_eq_zero_iff f f.injective]
  rfl

private theorem points_u (F : Type*) [Field F] [Algebra F ℂ] :
    points F (ugrp : Subgroup (LinGroup 2 ℂ)) = ugrp := by
  ext g
  let f := algebraMap F ℂ
  let m := Matrix.GeneralLinearGroup.map f g
  obtain ⟨ha, _, hc, hd⟩ := ext_map f g
  change ((m ∈ sl ∧ c m = 0) ∧ a m = 1 ∧ d m = 1) ↔ _
  rw [map_sl_iff f f.injective, hc, ha, hd, map_eq_zero_iff f f.injective,
    ← map_one f, f.injective.eq_iff, f.injective.eq_iff]
  rfl

private def tilted : Subgroup (LinGroup 2 R) :=
  diagonal.map (MulAut.conj (upper (1 : R))).toMonoidHom

private def td (x : Rˣ) : LinGroup 2 R :=
  gl x (↑x⁻¹ - ↑x) 0 (↑x⁻¹) (by simp)

private theorem conj_diag (x : Rˣ) : MulAut.conj (upper (1 : R)) (diag x) = td x := by
  change upper 1 * diag x * (upper 1)⁻¹ = td x
  rw [upper_inv]
  apply ext₂ <;> simp [mul_a, mul_b, mul_c, mul_d, upper, diag, td]
  ring

private theorem td_mem (x : Rˣ) : td x ∈ tilted :=
  ⟨diag x, diag_in x, conj_diag x⟩

private theorem tilt_eq (g : LinGroup 2 R) (hg : g ∈ tilted) :
    ∃ x : Rˣ, g = td x := by
  obtain ⟨q,hq,rfl⟩ := hg
  obtain ⟨x,rfl⟩ := diag_eq q hq
  exact ⟨x, conj_diag x⟩

private theorem tilt_le_tri : (tilted : Subgroup (LinGroup 2 R)) ≤ tri := by
  intro g hg
  obtain ⟨x,rfl⟩ := tilt_eq g hg
  exact ⟨det_gl .., c_gl ..⟩

private theorem tilt_mem_iff (g : LinGroup 2 R) :
    g ∈ tilted ↔ g ∈ tri ∧ b g = d g - a g := by
  constructor
  · intro hg
    obtain ⟨x,rfl⟩ := tilt_eq g hg
    exact ⟨tilt_le_tri (td_mem x), rfl⟩
  · rintro ⟨hg, hb⟩
    have hc : c g = 0 := hg.2
    have hdet : g.val.det = 1 := hg.1
    have hd : a g*d g = 1 := by simpa [det_eq, hc] using hdet
    let x : Rˣ := ⟨a g, d g, hd, (mul_comm _ _).trans hd⟩
    have he : g = td x := by
      apply ext₂ <;> simp [td, x, hb, hc]
    exact he ▸ td_mem x

private theorem tilt_defined (F : Type*) [Field F] [Algebra F ℂ] :
    DefinedOver F ((tilted : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℂ)) := by
  convert defined_inter (tri_defined F)
    (defined_zero F (entryPoly 0 1 - (entryPoly 1 1 - entryPoly 0 0))) using 1
  ext g
  rw [SetLike.mem_coe, tilt_mem_iff]
  simp [a, b, d, sub_eq_zero]

private theorem cont_td : Continuous (td : ℂˣ → LinGroup 2 ℂ) := by
  change Continuous (fun x : ℂˣ => td x)
  simp_rw [← conj_diag]
  exact (continuous_const.mul cont_diag).mul continuous_const

private theorem tilt_connected : IsConnected ((tilted : Subgroup (LinGroup 2 ℂ)) : Set
    (LinGroup 2 ℂ)) := by
  let : ConnectedSpace ℂˣ := complex_units_connected
  convert isConnected_range cont_td using 1
  ext g
  exact ⟨fun h => by obtain ⟨x,hx⟩ := tilt_eq g h; exact ⟨x,hx.symm⟩,
    by rintro ⟨x,rfl⟩; exact td_mem x⟩

private theorem tilt_solvable : Group.IsSolvable (tilted : Subgroup (LinGroup 2 ℂ)) := by
  apply Group.isSolvable_of_comm
  rintro ⟨g,hg⟩ ⟨h,hh⟩
  apply Subtype.ext
  change g*h = h*g
  obtain ⟨x,rfl⟩ := tilt_eq g hg
  obtain ⟨y,rfl⟩ := tilt_eq h hh
  simp only [← conj_diag, ← map_mul]
  congr 1
  apply ext₂ <;> simp [diag, mul_a, mul_b, mul_c, mul_d, mul_comm]

private theorem tilt_radical : IsUnipotentRadical ⊥ (tilted : Subgroup (LinGroup 2 ℂ)) := by
  apply bot_radical
  intro V hN hU g hg
  have hgt := hN.1 hg
  obtain ⟨htri, hb⟩ := (tilt_mem_iff g).mp hgt
  have hu := unip_tri g (hU _ hg) htri
  rw [hu.2.1, hu.2.2, sub_self] at hb
  rw [Subgroup.mem_bot, ugrp_eq g hu, hb, upper_zero]

private theorem tilt_reductive : IsReductive (tilted : Subgroup (LinGroup 2 ℂ)) :=
  ⟨tilt_defined ℚ, zariski_of_connected _ tilt_connected.isPreconnected, tilt_radical⟩

private theorem tilt_split : IsRationalSplitTorus (tilted : Subgroup (LinGroup 2 ℂ)) := by
  refine ⟨tilt_defined ℚ, zariski_of_connected _ tilt_connected.isPreconnected, upper 1, ?_⟩
  intro g hg i j hij
  obtain ⟨x,rfl⟩ := tilt_eq g hg
  rw [map_upper, map_one, ← conj_diag]
  change ((upper 1)⁻¹ * (upper 1 * diag x * (upper 1)⁻¹) * upper 1).val i j = 0
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  exact by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact b_gl ..
    · exact c_gl ..
    · exact (hij rfl).elim

private theorem tilt_parabolic_unique (P : Subgroup (LinGroup 2 ℂ))
    (hP : IsMinimalParabolic P tilted) : P = tilted := by
  obtain ⟨hPH, _, B, hBP, hB⟩ := hP.1
  refine le_antisymm hPH ((hB.2 ⟨le_rfl, tilt_defined ℂ,
    zariski_of_connected _ tilt_connected.isPreconnected, tilt_solvable⟩ (hBP.trans hPH)).trans hBP)

private theorem self_split_unique (P S : Subgroup (LinGroup 2 ℂ))
    (hP : IsRationalSplitTorus P) (hS : IsSplitTorusOfTriple S P) : S = P := by
  obtain ⟨T, hT, p, hp, hs⟩ := hS
  have hTP : T = P := le_antisymm hT.1.1 (hT.2 ⟨le_rfl, hP⟩ hT.1.1)
  subst T
  let g := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) p
  change g ∈ P at hp
  change (S : Set (LinGroup 2 ℂ)) = (fun a => g * a * g⁻¹) '' (P : Set (LinGroup 2 ℂ)) at hs
  ext x
  change x ∈ (S : Set (LinGroup 2 ℂ)) ↔ x ∈ (P : Set (LinGroup 2 ℂ))
  rw [hs]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact P.mul_mem (P.mul_mem hp hy) (P.inv_mem hp)
  · intro hx
    exact ⟨g⁻¹*x*g, P.mul_mem (P.mul_mem (P.inv_mem hp) hx) hp, by simp [mul_assoc]⟩

private theorem identity_component_subset {A : Set (LinGroup 2 ℝ)} :
    realIdentityComponent A ⊆ A := by
  intro g hg
  obtain ⟨f,hf,hv⟩ := connectedComponentIn_subset (matrices A) 1 hg
  exact (Units.ext hv : f = g) ▸ hf

private theorem gl_map_injective {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) f) := by
  intro g h he
  obtain ⟨ga,gb,gc,gd⟩ := ext_map f g
  obtain ⟨ha,hb,hc,hd⟩ := ext_map f h
  rw [he, ha] at ga
  rw [he, hb] at gb
  rw [he, hc] at gc
  rw [he, hd] at gd
  exact ext₂ (hf ga.symm) (hf gb.symm) (hf gc.symm) (hf gd.symm)

private theorem real_points_bot : points ℝ (⊥ : Subgroup (LinGroup 2 ℂ)) = ⊥ := by
  ext g
  change Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) g = 1 ↔ g = 1
  rw [← map_one (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ))]
  apply (gl_map_injective _ (algebraMap ℝ ℂ).injective).eq_iff

private theorem weights_bot (S : Subgroup (LinGroup 2 ℂ)) : positiveWeights S ⊥ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro χ hχ
  obtain ⟨_, X, ⟨f, _, hf, hnear⟩, hne, _⟩ := hχ
  have he : f =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : Mat 2 ℝ) := by
    filter_upwards [hnear] with t ht
    obtain ⟨g,hg,hval⟩ := ht
    rw [real_points_bot, SetLike.mem_coe, Subgroup.mem_bot] at hg
    simpa [hg] using hval.symm
  have h0 : HasDerivAt f 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : Mat 2 ℝ)).congr_of_eventuallyEq he
  exact hne (hf.unique h0)

private theorem realUnits_cont :
    Continuous (fun x : Set.Ioi (0 : ℝ) => Units.mk0 x.val (ne_of_gt x.property)) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_subtype_val, continuous_subtype_val.inv₀ (fun x => ne_of_gt x.property)⟩

private def realUnits (x : ℝ) (hx : 0 < x) : ℝˣ := Units.mk0 x (ne_of_gt hx)

private theorem real_param_component (A : Set (LinGroup 2 ℝ))
    (f : Set.Ioi (0 : ℝ) → LinGroup 2 ℝ) (hf : Continuous f)
    (hA : ∀ x, f x ∈ A) (h1 : f ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩ = 1) (x : Set.Ioi (0 : ℝ)) :
    f x ∈ realIdentityComponent A := by
  let : ConnectedSpace (Set.Ioi (0 : ℝ)) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ)))
  let F := (Units.val : LinGroup 2 ℝ → Mat 2 ℝ) ∘ f
  have hF : Continuous F := Units.continuous_val.comp hf
  have h1' : (1 : Mat 2 ℝ) ∈ Set.range F := by
    exact ⟨⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩, congrArg Units.val h1⟩
  have hsub : Set.range F ⊆ matrices A := by
    rintro _ ⟨y,rfl⟩
    exact ⟨f y, hA y, rfl⟩
  exact (isConnected_range hF).isPreconnected.subset_connectedComponentIn
    h1' hsub (Set.mem_range_self x)

private theorem td_one : td (1 : ℝˣ) = 1 := by
  apply ext₂ <;> simp only [td, a_gl, b_gl, c_gl, d_gl, inv_one, Units.val_one, sub_self] <;>
    simp [a,b,c,d]

private theorem td_in_component (x : ℝ) (hx : 0 < x) :
    td (realUnits x hx) ∈ realIdentityComponent
      (points ℝ (tilted : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℝ)) := by
  let f : Set.Ioi (0 : ℝ) → LinGroup 2 ℝ := fun t => td (realUnits t.val t.property)
  have hf : Continuous f := by
    simp_rw [f, ← conj_diag]
    exact (continuous_const.mul (cont_diag.comp realUnits_cont)).mul continuous_const
  have hA (t : Set.Ioi (0 : ℝ)) :
      f t ∈ points ℝ (tilted : Subgroup (LinGroup 2 ℂ)) := by
    change Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) (f t) ∈ tilted
    simp only [f, ← conj_diag, MulAut.conj_apply, map_mul, map_inv, map_upper, map_one, map_diag]
    rw [← MulAut.conj_apply, conj_diag]
    exact td_mem _
  have h1 : f ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩ = 1 := by
    change td (realUnits 1 zero_lt_one) = 1
    rw [show realUnits 1 zero_lt_one = 1 by exact Units.ext rfl, td_one]
  exact real_param_component _ f hf hA h1 ⟨x,hx⟩

private theorem tilt_aniso (m : LinGroup 2 ℝ)
    (hm : m ∈ anisotropicFactor tilted tilted) : m = 1 := by
  obtain ⟨p, hp, _, hχ⟩ := hm
  let χ : (tilted : Subgroup (LinGroup 2 ℂ)) →* ℂˣ :=
    triCharacter.comp (Subgroup.inclusion tilt_le_tri)
  have hrat : IsRationalCharacter χ := by
    refine ⟨entryPoly 0 0, fun q => ?_⟩
    rw [eval_entry]
    rfl
  have ha : a p.val = 1 := congrArg Units.val (hχ χ hrat)
  obtain ⟨u, hu⟩ := tilt_eq p.val p.property
  have hu1 : u = 1 := Units.ext (by simpa [hu, td] using ha)
  have hp1 : p.val = 1 := by
    rw [hu, hu1]
    apply ext₂ <;> simp only [td, a_gl, b_gl, c_gl, d_gl, inv_one, Units.val_one, sub_self] <;>
      simp [a,b,c,d]
  have hm1 : Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) m = 1 := hp.symm.trans hp1
  apply gl_map_injective _ (algebraMap ℝ ℂ).injective
  simpa using hm1

private theorem every_tilt_siegel_contains (s : Set (LinGroup 2 ℝ))
    (hs : IsSiegelSet tilted s) (x : ℝ) (hx : 0 < x) : td (realUnits x hx) ∈ s := by
  obtain ⟨P,S,U,J,K,Ω,t,hP,hS,hU,hJ,ht,⟨ω,hω⟩,hcomp,hΩ,rfl⟩ := hs
  have hPH := tilt_parabolic_unique P hP
  subst P
  have hSH := self_split_unique _ _ tilt_split hS
  subst S
  have hU0 : U = ⊥ := hU.unique tilt_radical
  subst U
  obtain ⟨y,hy,z,hz,hyz⟩ := Set.mem_mul.mp (hΩ hω)
  have hy1 : y = 1 := by rwa [real_points_bot, SetLike.mem_coe, Subgroup.mem_bot] at hy
  have hz1 : z = 1 := tilt_aniso z (identity_component_subset hz)
  have hω1 : (1 : LinGroup 2 ℝ) ∈ Ω := by
    simpa [hy1, hz1, ← hyz] using hω
  have htd := td_in_component x hx
  have hC : td (realUnits x hx) ∈ chamber tilted ⊥ t := by
    refine ⟨⟨_, identity_component_subset htd⟩, rfl, htd, ?_⟩
    intro χ hχ
    have hp := hχ.1
    rw [weights_bot] at hp
    exact hp.elim
  exact Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨1,hω1,_,hC,one_mul _⟩,
    1,K.one_mem,mul_one _⟩


private theorem diag_split : IsRationalSplitTorus (diagonal : Subgroup (LinGroup 2 ℂ)) := by
  refine ⟨diag_defined ℚ, zariski_of_connected _ diag_connected.isPreconnected, 1, ?_⟩
  intro g hg i j h
  simp only [map_one, inv_one, one_mul, mul_one]
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact hg.2
  · exact hg.1.2
  · exact (h rfl).elim

private theorem commute_of_diagonal {g h : LinGroup 2 ℂ}
    (gb : b g = 0) (gc : c g = 0) (hb : b h = 0) (hc : c h = 0) :
    g*h = h*g := by
  apply ext₂ <;> simp [mul_a, mul_b, mul_c, mul_d, gb, gc, hb, hc, mul_comm]

private theorem split_comm (V : Subgroup (LinGroup 2 ℂ)) (hV : IsRationalSplitTorus V)
    (g h : LinGroup 2 ℂ) (hg : g ∈ V) (hh : h ∈ V) : g*h = h*g := by
  obtain ⟨_, _, q, hq⟩ := hV
  let f := MulAut.conj (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℂ) q)⁻¹
  apply f.injective
  rw [map_mul, map_mul]
  apply commute_of_diagonal
  · simpa only [f, MulAut.conj_apply, inv_inv] using hq g hg 0 1 (by decide)
  · simpa only [f, MulAut.conj_apply, inv_inv] using hq g hg 1 0 (by decide)
  · simpa only [f, MulAut.conj_apply, inv_inv] using hq h hh 0 1 (by decide)
  · simpa only [f, MulAut.conj_apply, inv_inv] using hq h hh 1 0 (by decide)

private theorem diag_triple : IsSplitTorusOfTriple diagonal
    (tri : Subgroup (LinGroup 2 ℂ)) := by
  refine ⟨diagonal, ⟨⟨fun _ h => h.1, diag_split⟩, ?_⟩, 1, Subgroup.one_mem _, ?_⟩
  · intro V hV hDV g hg
    refine ⟨hV.1 hg, ?_⟩
    have he := congrArg b (split_comm V hV.2 (diag two) g (hDV (diag_in two)) hg)
    simp only [mul_b, diag, a_gl, b_gl, d_gl, mul_zero, zero_mul, add_zero, zero_add] at he
    norm_num [two, Units.val_inv_eq_inv_val] at he
    linear_combination (2 / 3 : ℂ) * he
  · simp

private def arithmetic : Subgroup (LinGroup 2 ℚ) :=
  points ℚ sl ⊓ (⊤ : Subgroup (LinGroup 2 ℤ)).map
    (Matrix.GeneralLinearGroup.map (algebraMap ℤ ℚ))

private theorem arithmetic_ok : IsArithmetic (sl : Subgroup (LinGroup 2 ℂ)) arithmetic :=
  ⟨inf_le_left, Subgroup.Commensurable.refl _⟩

private def translation (k : ℕ) : arithmetic :=
  ⟨upper (((k : ℚ) + 1)^2 - 1), by
    constructor
    · rw [points_sl]
      exact (upper_in _).1.1
    · refine ⟨upper (((k : ℤ) + 1)^2 - 1), Subgroup.mem_top _, ?_⟩
      rw [map_upper]
      push_cast
      rfl⟩

private theorem translation_injective : Function.Injective translation := by
  intro j k h
  have he := congrArg (fun v : arithmetic => b v.val) h
  change ((j : ℚ) + 1)^2 - 1 = ((k : ℚ) + 1)^2 - 1 at he
  have hsum : (j : ℚ) + k + 2 ≠ 0 := by positivity
  have hprod : ((j : ℚ) - k) * ((j : ℚ) + k + 2) = 0 := by
    linear_combination he
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum)

private theorem translation_product (k : ℕ) (hx : 0 < (k : ℝ) + 1) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (translation k).val *
      td (realUnits ((k : ℝ)+1) hx) = diag (realUnits ((k : ℝ)+1) hx) := by
  let x := realUnits ((k : ℝ) + 1) hx
  have he : (x : ℝ) * (↑x⁻¹ : ℝ) = 1 := x.val_inv
  have hv : (x : ℝ) = (k : ℝ) + 1 := rfl
  change Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
    (upper (((k : ℚ)+1)^2-1)) * td x = diag x
  rw [map_upper, map_sub, map_pow, map_add, map_natCast, map_one, ← hv]
  apply ext₂ <;> simp only [mul_a, mul_b, mul_c, mul_d, upper, td, diag,
    a_gl, b_gl, c_gl, d_gl, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  linear_combination (x : ℝ) * he

private theorem translate_infinite (sG : Set (LinGroup 2 ℝ))
    (hG : ∀ (x : ℝ) (hx : 1 ≤ x), diag (realUnits x (zero_lt_one.trans_le hx)) ∈ sG)
    (sH : Set (LinGroup 2 ℝ)) (hH : IsSiegelSet tilted sH) :
    ¬ {γ : arithmetic | ∃ h ∈ sH,
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ.val * h ∈ sG}.Finite := by
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective translation_injective)
  rintro _ ⟨k, rfl⟩
  have hx : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  refine ⟨td (realUnits ((k : ℝ) + 1) (zero_lt_one.trans_le hx)),
    every_tilt_siegel_contains _ hH _ _, ?_⟩
  rw [translation_product]
  exact hG _ hx


private def rot : Subgroup (LinGroup 2 ℝ) where
  carrier := {g | g ∈ sl ∧ a g = d g ∧ b g = -c g}
  one_mem' := ⟨sl.one_mem, by simp [a,d], by simp [b,c]⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨hg, hga, hgb⟩ := hg
    obtain ⟨hh, hha, hhb⟩ := hh
    refine ⟨sl.mul_mem hg hh, ?_, ?_⟩
    · rw [mul_a, mul_d, hga, hha, hgb, hhb]
      ring
    · rw [mul_b, mul_c, hga, hha, hgb, hhb]
      ring
  inv_mem' {g} hg := by
    obtain ⟨hg,hga,hgb⟩ := hg
    refine ⟨sl.inv_mem hg, ?_, ?_⟩
    · rw [inv_eq g hg, a_gl, d_gl, hga]
    · rw [inv_eq g hg, b_gl, c_gl, hgb]

private theorem rot_fixed (g : LinGroup 2 ℝ) :
    g ∈ rot ↔ g ∈ sl ∧ (g⁻¹ : LinGroup 2 ℝ).val.transpose = g.val := by
  change (g ∈ sl ∧ a g = d g ∧ b g = -c g) ↔ _
  constructor
  · rintro ⟨hg,he₁,he₂⟩
    refine ⟨hg, ?_⟩
    rw [inv_eq g hg]
    ext i j
    fin_cases i <;> fin_cases j
    · exact he₁.symm
    · exact he₂.symm
    · exact neg_eq_iff_eq_neg.mpr he₂
    · exact he₁
  · rintro ⟨hg,he⟩
    rw [inv_eq g hg] at he
    exact ⟨hg, (congrArg (fun m : Mat 2 ℝ => m 0 0) he).symm,
      (congrArg (fun m : Mat 2 ℝ => m 0 1) he).symm⟩

private theorem rot_compact : IsCompactSubgroup rot := by
  let C : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 = 1}
  let f : ℝ × ℝ → Mat 2 ℝ := fun p => mat p.1 (-p.2) p.2 p.1
  have hf : Continuous f :=
    cont_mat continuous_fst continuous_snd.neg continuous_snd continuous_fst
  have hC : IsCompact C := by
    refine (isCompact_Icc (a := ((-1 : ℝ),(-1 : ℝ))) (b := ((1 : ℝ),(1 : ℝ)))).of_isClosed_subset
      (isClosed_eq (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)) continuous_const) ?_
    rintro ⟨x,y⟩ (h : x^2 + y^2 = 1)
    change ((-1 : ℝ) ≤ x ∧ (-1 : ℝ) ≤ y) ∧ (x ≤ 1 ∧ y ≤ 1)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith [sq_nonneg x, sq_nonneg y]
  have he : matrices (rot : Set (LinGroup 2 ℝ)) = f '' C := by
    ext m
    constructor
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨hdet, ha, hb⟩ := hg
      have h : a g * d g - b g * c g = 1 := (det_eq g).symm.trans hdet
      rw [← ha, hb] at h
      refine ⟨(a g,c g), by change (a g)^2 + (c g)^2 = 1; linear_combination h, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hb.symm
      · rfl
      · exact ha
    · rintro ⟨⟨x,y⟩,(hp : x^2+y^2=1),rfl⟩
      let g := gl x (-y) y x (by linear_combination hp)
      exact ⟨g, ⟨det_gl .., rfl, rfl⟩, rfl⟩
  change IsCompact (matrices (rot : Set (LinGroup 2 ℝ)))
  rw [he]
  exact hC.image hf

private def tr (g : LinGroup 2 ℝ) (hg : g ∈ sl) : LinGroup 2 ℝ :=
  gl (a g) (c g) (b g) (d g) (by
    have he := (det_eq g).symm.trans hg
    simpa [mul_comm] using he)

private theorem tr_val (g : LinGroup 2 ℝ) (hg : g ∈ sl) :
    (tr g hg).val = g.val.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem tr_conj (g : LinGroup 2 ℝ) (hg : g ∈ sl) :
    tr g hg = weyl * g⁻¹ * weyl⁻¹ := by
  have hw : (weyl : LinGroup 2 ℝ) ∈ sl := weyl_in
  rw [inv_eq weyl hw, inv_eq g hg]
  apply ext₂ <;> simp [tr, weyl, mul_a, mul_b, mul_c, mul_d]

private theorem symm_square_ge (q : LinGroup 2 ℝ) (hq : q.val.IsSymm) (i : Fin 2) :
    (q.val i i)^2 ≤ (q^2).val i i := by
  have he : c q = b q := hq.apply 0 1
  fin_cases i
  · change (a q)^2 ≤ a (q^2)
    simp only [pow_two, mul_a, he]
    nlinarith [sq_nonneg (b q)]
  · change (d q)^2 ≤ d (q^2)
    simp only [pow_two, mul_d, he]
    nlinarith [sq_nonneg (b q)]

private theorem compact_symm_diag_le (W : Subgroup (LinGroup 2 ℝ))
    (hW : IsCompactSubgroup W) (q : LinGroup 2 ℝ) (hq : q ∈ W) (hs : q.val.IsSymm)
    (i : Fin 2) : q.val i i ≤ 1 := by
  by_contra! h
  let u := q.val i i
  have hu : 1 < u := h
  have hpow (n : ℕ) : u^(2^n) ≤ (q^(2^n)).val i i := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
        have hpos : 0 ≤ u^(2^n) := pow_nonneg (zero_le_one.trans hu.le) _
        have hsymm : (q^(2^n)).val.IsSymm := by
          rw [Units.val_pow_eq_pow_val]
          exact hs.pow _
        rw [pow_succ 2 n, pow_mul u, pow_mul q]
        exact (pow_le_pow_left₀ hpos ih 2).trans (symm_square_ge _ hsymm i)
  have heval := continuous_id.matrix_elem (R := ℝ) i i
  obtain ⟨M,hM⟩ := hW.bddAbove_image heval.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hu
  have hm : (q^(2^n)).val i i ≤ M :=
    hM ⟨(q^(2^n)).val, ⟨_, W.pow_mem hq _, rfl⟩, rfl⟩
  have hle (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ n ih =>
        have hp : 0 < (2 : ℕ)^n := by positivity
        rw [pow_succ]
        omega
  exact (not_lt_of_ge ((pow_right_mono₀ hu.le (hle n)).trans ((hpow n).trans hm))) hn

private theorem rot_max : Maximal (fun W : Subgroup (LinGroup 2 ℝ) =>
    W ≤ points ℝ (sl : Subgroup (LinGroup 2 ℂ)) ∧ IsCompactSubgroup W) rot := by
  rw [points_sl]
  refine ⟨⟨fun _ hg => hg.1, rot_compact⟩, ?_⟩
  intro W hW hRW g hg
  have hg' : g ∈ sl := hW.1 hg
  let q := tr g hg' * g
  have hw : (weyl : LinGroup 2 ℝ) ∈ W := hRW ⟨weyl_in, rfl, rfl⟩
  have ht : tr g hg' ∈ W := by
    rw [tr_conj]
    exact W.mul_mem (W.mul_mem hw (W.inv_mem hg)) (W.inv_mem hw)
  have hq : q ∈ W := W.mul_mem ht hg
  have hsymm : q.val.IsSymm := by
    change ((tr g hg').val * g.val).transpose = (tr g hg').val * g.val
    rw [tr_val, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ha : a q ≤ 1 := compact_symm_diag_le W hW.2 q hq hsymm 0
  have hd : d q ≤ 1 := compact_symm_diag_le W hW.2 q hq hsymm 1
  have ha₀ : 0 ≤ a q := by
    simpa [q, tr, mul_a] using add_nonneg (mul_self_nonneg (a g)) (mul_self_nonneg (c g))
  have hd₀ : 0 ≤ d q := by
    simpa [q, tr, mul_d] using add_nonneg (mul_self_nonneg (b g)) (mul_self_nonneg (d g))
  have hc : c q = b q := hsymm.apply 0 1
  have hdet : a q * d q - b q * b q = 1 := by
    have hdet' : q.val.det = 1 := hW.1 hq
    simpa [det_eq, hc] using hdet' 
  have ha' : a q = 1 := by
    apply le_antisymm ha
    nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hd), sq_nonneg (b q)]
  have hd' : d q = 1 := by
    apply le_antisymm hd
    nlinarith [mul_nonneg hd₀ (sub_nonneg.mpr ha), sq_nonneg (b q)]
  have hb : b q = 0 := by
    rw [ha', hd'] at hdet
    nlinarith
  have hq1 : q = 1 := by
    apply ext₂ <;> simp [ha', hd', hb, hc, show a (1 : LinGroup 2 ℝ) = 1 by simp [a],
      show b (1 : LinGroup 2 ℝ) = 0 by simp [b], show c (1 : LinGroup 2 ℝ) = 0 by simp [c],
      show d (1 : LinGroup 2 ℝ) = 1 by simp [d]]
  have he : tr g hg' = g⁻¹ := eq_inv_of_mul_eq_one_left hq1
  refine (rot_fixed g).mpr ⟨hg', ?_⟩
  rw [← he, tr_val, Matrix.transpose_transpose]

private theorem d_inv_adj (g : LinGroup 2 ℝ) :
    inverseAdjoint (1 : LinGroup 2 ℝ) g = (g⁻¹ : LinGroup 2 ℝ).val.transpose := by
  simp [inverseAdjoint]

private theorem sl_cartan : IsCartanData (1 : LinGroup 2 ℝ) rot sl diagonal := by
  refine ⟨Matrix.PosDef.one, rot_max, ?_, ?_, ?_⟩
  · intro g
    rw [d_inv_adj, points_sl]
    exact rot_fixed g
  · intro g hg
    rw [points_sl] at hg ⊢
    rw [d_inv_adj]
    exact ⟨tr g⁻¹ (sl.inv_mem hg), det_gl .., tr_val _ _⟩
  · intro g hg
    rw [points_diag] at hg ⊢
    obtain ⟨x,rfl⟩ := diag_eq g hg
    rw [d_inv_adj, diag_inv]
    refine ⟨diag x⁻¹, diag_in _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> rfl


private theorem lie_lower_zero (X : Mat 2 ℝ) (hX : X ∈ lieRadical ugrp) : X 1 0 = 0 := by
  obtain ⟨f, _, hf, hnear⟩ := hX
  let L : Mat 2 ℝ →L[ℝ] ℝ :=
    { toFun := fun (m : Mat 2 ℝ) => m 1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_id.matrix_elem 1 0 }
  have hder := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  change HasDerivAt (fun t => f t 1 0) (X 1 0) 0 at hder
  have he : (fun t => f t 1 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hnear] with t ht
    obtain ⟨g,hg,hgf⟩ := ht
    rw [SetLike.mem_coe, points_u] at hg
    change g.val = f t at hgf
    rw [← hgf]
    exact hg.1.2
  exact hder.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)

private theorem diag_one : diag (1 : ℝˣ) = 1 := by
  apply ext₂ <;>
    simp only [diag, a_gl, b_gl, c_gl, d_gl, inv_one, Units.val_one] <;> simp [a,b,c,d]

private theorem diag_in_component (x : ℝ) (hx : 0 < x) :
    diag (realUnits x hx) ∈ realIdentityComponent
      (points ℝ (diagonal : Subgroup (LinGroup 2 ℂ)) : Set (LinGroup 2 ℝ)) := by
  let f : Set.Ioi (0 : ℝ) → LinGroup 2 ℝ := fun t => diag (realUnits t.val t.property)
  have hf : Continuous f := cont_diag.comp realUnits_cont
  have hA (t : Set.Ioi (0 : ℝ)) :
      f t ∈ points ℝ (diagonal : Subgroup (LinGroup 2 ℂ)) := by
    rw [points_diag]
    exact diag_in _
  have h1 : f ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩ = 1 := by
    change diag (realUnits 1 zero_lt_one) = 1
    rw [show realUnits 1 zero_lt_one = 1 by exact Units.ext rfl, diag_one]
  exact real_param_component _ f hf hA h1 ⟨x,hx⟩

private theorem mat_zero_zero (a b c d : ℝ) : mat a b c d 0 0 = a := rfl
private theorem mat_zero_one (a b c d : ℝ) : mat a b c d 0 1 = b := rfl
private theorem mat_one_zero (a b c d : ℝ) : mat a b c d 1 0 = c := rfl
private theorem mat_one_one (a b c d : ℝ) : mat a b c d 1 1 = d := rfl

private theorem diag_conj_entries (x : ℝˣ) (X : Mat 2 ℝ) :
    let Y := (diag x).val * X * ((diag x)⁻¹).val
    Y 0 0 = X 0 0 ∧ Y 0 1 = (x : ℝ)^2 * X 0 1 ∧ Y 1 1 = X 1 1 := by
  rw [diag_inv]
  change
    let Y := mat (x : ℝ) 0 0 (↑x⁻¹) * X * mat (↑x⁻¹) 0 0 (x : ℝ)
    Y 0 0 = X 0 0 ∧ Y 0 1 = (x : ℝ)^2 * X 0 1 ∧ Y 1 1 = X 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mat_zero_zero, mat_zero_one,
    mat_one_zero, mat_one_one, zero_mul, mul_zero, add_zero, zero_add]
  constructor
  · have hx : (x : ℝ) * (↑x⁻¹ : ℝ) = 1 := x.val_inv
    calc
      (↑x * X 0 0) * ↑x⁻¹ = X 0 0 * (↑x * ↑x⁻¹) := by ring
      _ = X 0 0 := by rw [hx, mul_one]
  constructor
  · ring
  · have hx : (↑x⁻¹ : ℝ) * (x : ℝ) = 1 := x.inv_mul
    calc
      (↑x⁻¹ * X 1 1) * ↑x = X 1 1 * (↑x⁻¹ * ↑x) := by ring
      _ = X 1 1 := by rw [hx, mul_one]

private theorem diag_in_chamber (x : ℝ) (hx : 1 ≤ x) :
    diag (realUnits x (zero_lt_one.trans_le hx)) ∈ chamber diagonal ugrp 1 := by
  let u := realUnits x (zero_lt_one.trans_le hx)
  have hA := diag_in_component x (zero_lt_one.trans_le hx)
  let s : points ℝ (diagonal : Subgroup (LinGroup 2 ℂ)) := ⟨diag u, identity_component_subset hA⟩
  refine ⟨s, rfl, hA, ?_⟩
  intro χ hχ
  obtain ⟨_,X,hX,hne,hweight⟩ := hχ.1
  have hlow := lie_lower_zero X hX
  have he : (diag u).val * X * ((diag u)⁻¹).val = (χ s).val • X := hweight s
  obtain ⟨h00,h01,h11⟩ := diag_conj_entries u X
  rw [he] at h00 h01 h11
  change (χ s).val * X 0 0 = X 0 0 at h00
  change (χ s).val * X 0 1 = x^2 * X 0 1 at h01
  change (χ s).val * X 1 1 = X 1 1 at h11
  by_cases h : X 0 1 = 0
  · have hn : X 0 0 ≠ 0 ∨ X 1 1 ≠ 0 := by
      by_contra! hn
      apply hne
      ext i j
      fin_cases i <;> fin_cases j
      · exact hn.1
      · exact h
      · exact hlow
      · exact hn.2
    obtain h | h := hn
    · have e : (χ s).val = 1 := mul_right_cancel₀ h (by simpa using h00)
      rw [e]
    · have e : (χ s).val = 1 := mul_right_cancel₀ h (by simpa using h11)
      rw [e]
  · have e : (χ s).val = x^2 := mul_right_cancel₀ h h01
    rw [e]
    nlinarith

private theorem one_anisotropic : (1 : LinGroup 2 ℝ) ∈
    realIdentityComponent (anisotropicFactor tri diagonal) := by
  apply mem_connectedComponentIn
  refine ⟨1, ?_, rfl⟩
  exact ⟨1, by simp, fun s _ => by simp [Commute, SemiconjBy], fun χ _ => map_one χ⟩

private theorem ambient_exists :
    ∃ sG : Set (LinGroup 2 ℝ), IsSiegelSet sl sG ∧
      ∀ (x : ℝ) (hx : 1 ≤ x), diag (realUnits x (zero_lt_one.trans_le hx)) ∈ sG := by
  let Ω : Set (LinGroup 2 ℝ) := {1}
  let sG := Ω * chamber diagonal ugrp 1 * (rot : Set (LinGroup 2 ℝ))
  refine ⟨sG, ?_, ?_⟩
  · refine ⟨tri, diagonal, ugrp, 1, rot, Ω, 1,
      tri_parabolic, diag_triple, tri_radical, sl_cartan, zero_lt_one,
      ⟨1, rfl⟩, ?_, ?_, rfl⟩
    · simp [Ω, matrices]
    · intro z hz
      have h : z = 1 := hz
      rw [h]
      exact Set.mem_mul.mpr ⟨1, Subgroup.one_mem _, 1, one_anisotropic, one_mul _⟩
  · intro x hx
    exact Set.mem_mul.mpr ⟨_, Set.mem_mul.mpr ⟨1,rfl,_,diag_in_chamber x hx,one_mul _⟩,
      1,rot.one_mem,mul_one _⟩

end
end OMA.Mo278597

open OMA.Mo278597 OMA.S_mo_278597

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278597.main) := by
  intro h
  obtain ⟨sG, hG, hdiag⟩ := ambient_exists
  obtain ⟨sH, hH, hf⟩ := h 2 sl sl_reductive arithmetic arithmetic_ok sG hG
    tilted (fun _ hg => (tilt_le_tri hg).1) tilt_reductive
  exact translate_infinite sG hdiag sH hH hf
