/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement: @petepp2 (35a67938cd4202e71db4be560178937510e1dfd8).
Original problem: C. Simon, https://mathoverflow.net/questions/304012.
Proof adapted from @sunidhiashtekar, lefttosolve2/open-math-agents PR #227575.
PR commit credit: @sunidhiashtekar.
Source: https://github.com/sunidhiashtekar/open-math-agents/blob/33387a6e3834c8bfb608d082c12f7b1ac602251d/proofs/mo-304012.lean
Source commit: 33387a6e3834c8bfb608d082c12f7b1ac602251d
Changes: added attribution, normalized line endings, and cleared Lean style warnings.
-/

import OMAStatements.S_mo_304012

/-!
Counterexample to MathOverflow 304012, by @sunidhiashtekar.
In AGL(2,4), induce the sign given by the field trace of the shear
parameter plus the vertical translation from the order-64 Sylow subgroup.
Its 45 signed cosets have character inner product one. Character
orthogonality establishes maximality. Two involutions fail to commute.
-/

namespace AffineSylow
inductive K | z | o | a | b deriving DecidableEq
instance : Fintype K where
  elems := {.z, .o, .a, .b}
  complete x := by cases x <;> decide
namespace K
def plus : K → K → K
  | z, y => y
  | x, z => x
  | o, o | a, a | b, b => z
  | o, a | a, o => b
  | o, b | b, o => a
  | a, b | b, a => o
def times : K → K → K
  | z, _ | _, z => z
  | o, y => y
  | x, o => x
  | a, a => b
  | b, b => a
  | a, b | b, a => o
def recip : K → K | z => z | o => o | a => b | b => a
instance : Add K := ⟨plus⟩
instance : Mul K := ⟨times⟩
instance : Neg K := ⟨id⟩
instance : Inv K := ⟨recip⟩
instance : Zero K := ⟨z⟩
instance : One K := ⟨o⟩
instance : Field K := Field.ofMinimalAxioms K (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
end K

structure Mat where
  a : K
  b : K
  c : K
  d : K
  deriving DecidableEq, Fintype
structure Vec where
  x : K
  y : K
  deriving DecidableEq, Fintype
def Mat.det (m : Mat) := m.a * m.d - m.b * m.c
def Mat.times (m n : Mat) : Mat :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d, m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩
def Mat.act (m : Mat) (v : Vec) : Vec := ⟨m.a*v.x + m.b*v.y, m.c*v.x + m.d*v.y⟩
def Mat.adj (m : Mat) : Mat :=
  ⟨m.d / m.det, -m.b / m.det, -m.c / m.det, m.a / m.det⟩
def Vec.plus (v w : Vec) : Vec := ⟨v.x+w.x, v.y+w.y⟩
def Vec.neg (v : Vec) : Vec := ⟨-v.x,-v.y⟩
def ident : Mat := ⟨1,0,0,1⟩
def zeroVec : Vec := ⟨0,0⟩

abbrev LinPart := {m : Mat // m.det ≠ 0}
abbrev G := LinPart × Vec

theorem det_times (m n : Mat) : (m.times n).det = m.det * n.det := by
  dsimp [Mat.det, Mat.times]; ring

def comp (g h : G) : G :=
  (⟨g.1.1.times h.1.1, by rw [det_times]; exact mul_ne_zero g.1.2 h.1.2⟩,
   (g.1.1.act h.2).plus g.2)
def gid : G := (⟨ident, by decide⟩, zeroVec)
theorem adj_ne (m : Mat) (h : m.det ≠ 0) : m.adj.det ≠ 0 := by
  revert m; decide +kernel
def ginv (g : G) : G :=
  (⟨g.1.1.adj, adj_ne _ g.1.2⟩, (g.1.1.adj.act g.2).neg)

theorem vec_ext (v w : Vec) (hx : v.x = w.x) (hy : v.y = w.y) : v = w := by
  cases v; cases w; simp_all
theorem mat_ext (m n : Mat) (ha : m.a = n.a) (hb : m.b = n.b)
    (hc : m.c = n.c) (hd : m.d = n.d) : m = n := by cases m; cases n; simp_all

instance : Group G where
  mul := comp
  one := gid
  inv := ginv
  mul_assoc g h k := by
    change comp (comp g h) k = comp g (comp h k)
    apply Prod.ext
    · apply Subtype.ext; apply mat_ext <;> dsimp [comp, Mat.times] <;> ring
    · apply vec_ext <;> dsimp [comp, Mat.times, Mat.act, Vec.plus] <;> ring
  one_mul g := by
    change comp gid g = g
    apply Prod.ext
    · apply Subtype.ext; apply mat_ext <;> simp [comp, gid, ident, Mat.times]
    · apply vec_ext <;> simp [comp, gid, ident, Mat.act, Vec.plus, zeroVec]
  mul_one g := by
    change comp g gid = g
    apply Prod.ext
    · apply Subtype.ext; apply mat_ext <;> simp [comp, gid, ident, Mat.times]
    · apply vec_ext <;> simp [comp, gid, ident, Mat.act, Vec.plus, zeroVec]
  inv_mul_cancel g := by
    change comp (ginv g) g = gid
    have hm := g.1.2
    apply Prod.ext
    · apply Subtype.ext; apply mat_ext <;>
        dsimp [ginv, comp, gid, ident, Mat.times, Mat.adj] <;>
        field_simp [hm] <;> unfold Mat.det <;> ring
    · apply vec_ext <;> simp [comp, ginv, gid, Mat.act, Vec.plus, Vec.neg, zeroVec]

theorem cardGL : Fintype.card LinPart = 180 := by decide +kernel
theorem cardG : Fintype.card G = 2880 := by
  rw [Fintype.card_prod, cardGL]; decide

def shear : G := (⟨⟨1,1,0,1⟩, by decide⟩, zeroVec)
def shift : G := (⟨ident, by decide⟩, ⟨0,1⟩)

theorem noNormalAbelian :
    ¬ ∃ P : Sylow 2 G, (P : Subgroup G).Normal ∧
      ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := by
  rintro ⟨P, hP, hc⟩
  let := Sylow.unique_of_normal P hP
  have mem (x : G) (hx : x ^ 2 = 1) : x ∈ (P : Subgroup G) := by
    have hg : IsPGroup 2 (Subgroup.zpowers x) := by
      apply isPGroup_iff_orderOf_dvd_pow.mpr
      intro y
      refine ⟨1, ?_⟩
      rw [pow_one, ← Subgroup.orderOf_coe]
      exact (orderOf_dvd_of_mem_zpowers y.property).trans (orderOf_dvd_of_pow_eq_one hx)
    obtain ⟨Q,hQ⟩ := hg.exists_le_sylow
    rw [Subsingleton.elim Q P] at hQ
    exact hQ (Subgroup.mem_zpowers x)
  have heq := hc shear (mem shear (by decide)) shift (mem shift (by decide))
  exact (by decide : shear * shift ≠ shift * shear) heq

end AffineSylow

namespace AffineSylow
def upper (g : G) : Prop := g.1.1.a = 1 ∧ g.1.1.c = 0 ∧ g.1.1.d = 1
instance (g : G) : Decidable (upper g) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def canonical (m : LinPart) : Prop := if m.1.a = 0 then m.1.d = 0 else m.1.b = 0
instance (m : LinPart) : Decidable (canonical m) := by unfold canonical; split <;> infer_instance
abbrev Index := {m : LinPart // canonical m}
theorem cardIndex : Fintype.card Index = 45 := by decide +kernel

def normalize (m : LinPart) : Mat :=
  if m.1.a = 0 then ⟨m.1.a, -m.1.det / m.1.c, m.1.c, 0⟩
  else ⟨m.1.a, 0, m.1.c, m.1.det / m.1.a⟩
theorem normalize_det : ∀ m : LinPart, (normalize m).det ≠ 0 := by decide +kernel
def normLin (m : LinPart) : LinPart := ⟨normalize m, normalize_det m⟩
theorem normalize_can : ∀ m : LinPart, canonical (normLin m) := by decide +kernel
def idx (g : G) : Index := ⟨normLin g.1, normalize_can g.1⟩
def rep (j : Index) : G := (j.1, zeroVec)
theorem idx_rep : ∀ j, idx (rep j) = j := by decide +kernel
def remPart (g : G) : G := (rep (idx g))⁻¹ * g
theorem rem_upper (g : G) : upper (remPart g) := by
  obtain ⟨m,v⟩ := g
  change upper (remPart (m,zeroVec))
  revert m; decide +kernel
def unipotent (entry : K) : LinPart := ⟨⟨1,entry,0,1⟩, by simp [Mat.det]⟩
theorem idx_right {p : G} (hp : upper p) (g : G) : idx (g*p) = idx g := by
  obtain ⟨⟨⟨p11,p12,c,d⟩,hd⟩,v⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := hp
  obtain ⟨m,u⟩ := g
  change idx ((m,zeroVec) * (unipotent p12,zeroVec)) = idx (m,zeroVec)
  revert m p12; decide +kernel
theorem rep_mul_rem (g : G) : rep (idx g) * remPart g = g := by
  simp [remPart]

def sign (g : G) : ℤ := if g.2.y + g.1.1.b = K.a ∨ g.2.y + g.1.1.b = K.b then -1 else 1
theorem sign_one : sign 1 = 1 := by decide
theorem sign_mul {p q : G} (hp : upper p) (hq : upper q) : sign (p*q) = sign p * sign q := by
  obtain ⟨⟨⟨p11,p12,c,d⟩,hd⟩,⟨x,y⟩⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := hp
  obtain ⟨⟨⟨e,f,k,l⟩,hl⟩,⟨u,v⟩⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := hq
  change (if (0*u + 1*v + y) + (1*f + p12*1) = K.a ∨ (0*u + 1*v + y) + (1*f + p12*1) = K.b
    then (-1 : ℤ) else 1) = _ * _
  simp only [zero_mul, one_mul, zero_add, mul_one]
  change _ = (if y+p12 = K.a ∨ y+p12 = K.b then (-1 : ℤ) else 1) *
    (if v+f = K.a ∨ v+f = K.b then (-1 : ℤ) else 1)
  revert v f y p12; decide +kernel

def moved (g : G) (i : Index) : Index := idx (g * rep i)
def residual (g : G) (i : Index) : G := remPart (g * rep i)
theorem moved_mul (g h : G) (i : Index) : moved (g*h) i = moved g (moved h i) := by
  change idx ((g*h)*rep i) = idx (g * rep (idx (h*rep i)))
  rw [mul_assoc, ← rep_mul_rem (h * rep i)]
  simp only [rep_mul_rem]
  exact (by
    calc idx (g * (h * rep i)) = idx ((g * rep (idx (h*rep i))) * remPart (h*rep i)) := by
           rw [mul_assoc, rep_mul_rem]
         _ = _ := idx_right (rem_upper _) _)
theorem residual_mul (g h : G) (i : Index) :
    residual (g*h) i = residual g (moved h i) * residual h i := by
  change (rep (moved (g*h) i))⁻¹ * ((g*h)*rep i) =
    ((rep (moved g (moved h i)))⁻¹ * (g * rep (idx (h*rep i)))) * remPart (h*rep i)
  rw [moved_mul]; simp only [mul_assoc, rep_mul_rem]
theorem moved_one (i : Index) : moved 1 i = i := by simp [moved, idx_rep]
theorem residual_one (i : Index) : residual 1 i = 1 := by simp [residual, remPart, idx_rep]

end AffineSylow

namespace AffineSylow
open CategoryTheory Module

def traceSum (g : G) : ℤ := ∑ i : Index, if moved g i = i then sign (residual g i) else 0

noncomputable def action (g : G) : (Index → ℂ) →ₗ[ℂ] (Index → ℂ) where
  toFun f i := (sign (residual g⁻¹ i) : ℂ) * f (moved g⁻¹ i)
  map_add' f h := by ext i; simp only [Pi.add_apply, mul_add]
  map_smul' c f := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def rho : Representation ℂ G (Index → ℂ) where
  toFun := action
  map_one' := by ext f i; simp [action, moved_one, residual_one, sign_one]
  map_mul' g h := by
    apply LinearMap.ext; intro f; funext i
    change (sign (residual (g*h)⁻¹ i) : ℂ) * f (moved (g*h)⁻¹ i) = _
    rw [mul_inv_rev, residual_mul, moved_mul, sign_mul (p := residual h⁻¹ (moved g⁻¹ i)) (q := residual g⁻¹ i) (rem_upper _) (rem_upper _), Int.cast_mul]
    change _ = (sign (residual g⁻¹ i) : ℂ) * ((sign (residual h⁻¹ (moved g⁻¹ i)) : ℂ) * f (moved h⁻¹ (moved g⁻¹ i)))
    ring

noncomputable def irrep := FDRep.of rho

theorem degree : finrank ℂ irrep = 45 := by
  change finrank ℂ (Index → ℂ) = 45
  simpa using cardIndex

theorem character_formula (g : G) : irrep.character g = (traceSum g⁻¹ : ℂ) := by
  change LinearMap.trace ℂ (Index → ℂ) (action g) = _
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ Index)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, traceSum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (sign (residual g⁻¹ i) : ℂ) * (Pi.basisFun ℂ Index i) (moved g⁻¹ i) = _
  by_cases he : moved g⁻¹ i = i
  · simp [he, Pi.basisFun_apply]
  · simp [he, Pi.basisFun_apply]

theorem simple_of_sum (hc : ∑ g : G, traceSum g⁻¹ * traceSum g = 2880) :
    Simple irrep := by
  apply (FDRep.simple_iff_char_is_norm_one irrep).2
  simp only [character_formula, inv_inv, Nat.card_eq_fintype_card, cardG, ← Int.cast_mul,
    ← Int.cast_sum]
  exact_mod_cast hc

end AffineSylow

namespace AffineSylow
open CategoryTheory Matrix Module
open scoped ComplexOrder Matrix

theorem matrix_trace_inverse {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (M : G →* Matrix ι ι ℂ) (g : G) :
    (M g⁻¹).trace = star (M g).trace := by
  classical
  let B := ∑ h : G, (M h)ᴴ * M h
  have hB : B.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro h _
    exact Matrix.PosDef.conjTranspose_mul_self _ <| Matrix.mulVec_injective_iff_isUnit.mpr
      ((Group.isUnit h).map M)
  have eq : (M g)ᴴ * B * M g = B := by
    dsimp [B]
    rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ h : G, ((M g)ᴴ * ((M h)ᴴ * M h)) * M g =
        ∑ h : G, (M (h*g))ᴴ * M (h*g) := by
          apply Finset.sum_congr rfl
          intro h _
          simp [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulRight g) (fun h => (M h)ᴴ * M h)
  have hh : M g * M g⁻¹ = 1 := by rw [← map_mul]; simp
  have commute : (M g)ᴴ * B = B * M g⁻¹ := by
    calc (M g)ᴴ * B = ((M g)ᴴ * B * M g) * M g⁻¹ := by rw [Matrix.mul_assoc _ (M g), hh, mul_one]
         _ = _ := by rw [eq]
  obtain ⟨u, hu⟩ := hB.isUnit
  have conjugate : (M g)ᴴ = (u : Matrix ι ι ℂ) * M g⁻¹ * (↑(u⁻¹) : Matrix ι ι ℂ) := by
    rw [← hu] at commute
    rw [← commute, Matrix.mul_assoc, Units.mul_inv, mul_one]
  rw [← Matrix.trace_conjTranspose, conjugate, Matrix.trace_units_conj]

theorem character_inverse {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) (g : G) :
    V.character g⁻¹ = star (V.character g) := by
  classical
  let b := Module.finBasis ℂ V
  let M := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ
  change LinearMap.trace ℂ V (V.ρ g⁻¹) = star (LinearMap.trace ℂ V (V.ρ g))
  rw [LinearMap.trace_eq_matrix_trace _ b, LinearMap.trace_eq_matrix_trace _ b]
  exact matrix_trace_inverse M g

theorem two_degrees {G : Type} [Group G] [Fintype G]
    (V W : FDRep ℂ G) [Simple V] [Simple W] (hne : ¬ Nonempty (V ≅ W)) :
    finrank ℂ V ^ 2 + finrank ℂ W ^ 2 ≤ Fintype.card G := by
  classical
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne' : (Nat.card G : ℂ) ≠ 0)
  have zeroPair (X Y : FDRep ℂ G) [Simple X] [Simple Y] (hn : ¬ Nonempty (X ≅ Y)) :
      ∑ g : G, X.character g * Y.character g⁻¹ = 0 := by
    have h := FDRep.char_orthonormal X Y
    simp only [if_neg hn] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (NeZero.ne _))
  have hv := (FDRep.simple_iff_char_is_norm_one V).mp inferInstance
  have hw := (FDRep.simple_iff_char_is_norm_one W).mp inferInstance
  have hvw := zeroPair V W hne
  have hwv := zeroPair W V (fun ⟨e⟩ => hne ⟨e.symm⟩)
  let a : ℂ := finrank ℂ V
  let b : ℂ := finrank ℂ W
  let f (g : G) := a * V.character g + b * W.character g
  have hsum : ∑ g : G, f g * f g⁻¹ = (a^2+b^2) * Nat.card G := by
    calc _ = ∑ g : G, (a^2 * (V.character g * V.character g⁻¹) +
             a*b * (V.character g * W.character g⁻¹) +
             a*b * (W.character g * V.character g⁻¹) +
             b^2 * (W.character g * W.character g⁻¹)) := by
               apply Finset.sum_congr rfl; intro g _; dsimp [f]; ring
         _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hv, hw, hvw, hwv]; ring
  have hn (g : G) : 0 ≤ (f g * f g⁻¹).re := by
    have hc : f g⁻¹ = star (f g) := by simp [f, a, b, character_inverse]
    rw [hc, show star (f g) = (starRingEnd ℂ) (f g) from rfl, Complex.mul_conj]
    exact Complex.normSq_nonneg _
  have hbound := Finset.single_le_sum (f := fun g => (f g * f g⁻¹).re)
    (fun g _ => hn g) (Finset.mem_univ (1 : G))
  have hs := congrArg Complex.re hsum
  simp only [Complex.re_sum] at hs
  rw [hs] at hbound
  simp [f, a, b, FDRep.char_one, Nat.card_eq_fintype_card, Complex.add_re,
    Complex.mul_re, pow_two] at hbound
  by_contra! h
  have h' : (Fintype.card G : ℝ) < (finrank ℂ V : ℝ)^2 + (finrank ℂ W : ℝ)^2 := by exact_mod_cast h
  have hpos : 0 < (finrank ℂ V : ℝ)^2 + (finrank ℂ W : ℝ)^2 := lt_of_le_of_lt (by positivity) h'
  nlinarith [mul_pos (sub_pos.mpr h') hpos]

theorem dominant_degree {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) [Simple V]
    (h : Fintype.card G < 2 * finrank ℂ V ^ 2) (W : FDRep ℂ G) [Simple W] :
    finrank ℂ W ≤ finrank ℂ V := by
  classical
  by_cases he : Nonempty (V ≅ W)
  · exact le_of_eq (FDRep.isoToLinearEquiv he.some).finrank_eq.symm
  · have hr := two_degrees V W he
    by_contra! bad
    have hh := Nat.pow_le_pow_left (Nat.le_of_lt bad) 2
    omega

end AffineSylow
namespace AffineSylow

def fixedIndices (m : LinPart) : Finset Index := Finset.univ.filter (fun i => moved (m,zeroVec) i = i)
def fastTrace (m : LinPart) (v : Vec) : ℤ := ∑ i ∈ fixedIndices m,
    sign ((rep i)⁻¹ * ((m,v) * rep i))

theorem trace_fast (m : LinPart) (v : Vec) : traceSum (m,v) = fastTrace m v := by
  unfold traceSum fastTrace fixedIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have he : moved (m,v) i = moved (m,zeroVec) i := rfl
  rw [he]
  by_cases h : moved (m,zeroVec) i = i
  · simp only [if_pos h]
    change sign ((rep (moved (m,v) i))⁻¹ * _) = _
    rw [he,h]
  · simp only [if_neg h]

theorem trace_inverse (g : G) : traceSum g⁻¹ = traceSum g := by
  have h := character_inverse irrep g
  simp only [character_formula,inv_inv,star_intCast] at h
  exact_mod_cast h.symm

def rowSum (m : LinPart) : ℤ := ∑ v : Vec, fastTrace m v ^ 2
theorem full_of_rows (h : ∑ m : LinPart, rowSum m = 2880) :
    ∑ g : G, traceSum g⁻¹ * traceSum g = 2880 := by
  simp only [trace_inverse, ← pow_two]
  rw [Fintype.sum_prod_type]
  simpa only [trace_fast, rowSum] using h

end AffineSylow
namespace AffineSylow
def checkedRow (m : LinPart) : ℤ := if (fixedIndices m).Nonempty then rowSum m else 0
theorem row_checked (m : LinPart) : rowSum m = checkedRow m := by
  unfold checkedRow
  split
  · rfl
  · rename_i h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [rowSum, fastTrace, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fastFull : ∑ g : G, traceSum g⁻¹ * traceSum g = 2880 := by
  apply full_of_rows
  simp only [row_checked]
  decide +kernel
end AffineSylow
open AffineSylow in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304012.main) := by
  intro h
  have hs : CategoryTheory.Simple irrep := simple_of_sum fastFull
  let : CategoryTheory.Simple irrep := hs
  have hbig : Fintype.card G < 2 * Module.finrank ℂ irrep ^ 2 := by rw [cardG, degree]; decide
  apply noNormalAbelian
  exact h G 6 45 (by decide) (by decide) (by rw [cardG]; decide) ⟨irrep,hs,degree⟩
    (fun W hW => by
      let : CategoryTheory.Simple W := hW
      simpa only [degree] using dominant_degree irrep hbig W)
    (by rw [cardG]; decide)
