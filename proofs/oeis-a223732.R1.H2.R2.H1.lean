import OMAReductions.R_oeis_a223732_R1_H2_R2
import Mathlib

/-!
For a primitive representation of a multiple of three, every coordinate is a unit
modulo three. When nine does not divide the norm, diagonal reflection forces a
short perpendicular vector under the uniqueness hypothesis. Quaternion rotations
at split primes then give binary norm equations with bounded coefficients.
-/

/- The diagonal fourth-moment identity is from oeis-a223732.R1.H2.R2.
The quaternion lifts and determinant estimate are from oeis-a004432. -/
namespace A004432ShortVectors

open MeasureTheory Module
open scoped ENNReal

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
abbrev exists_short_vector (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2) :
    ∃ v : L, v ≠ 0 ∧ ‖(v : Coordinates)‖ ^ 2 < 2 * (p : ℝ) := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund := ZLattice.isAddFundamentalDomain b (volume : Measure Coordinates)
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite : volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF : volume F = ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [← hc, ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def, ENNReal.ofReal_toReal hFfinite]
  let r := Real.sqrt (2 * (p : ℝ))
  let B := Metric.ball (0 : Coordinates) r
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hvol : volume F * 2 ^ finrank ℝ Coordinates < volume B := by
    have hf : finrank ℝ Coordinates = 4 := by simp [Coordinates]
    have hball := InnerProductSpace.volume_ball_of_dim_even (k := 2) (by omega :
      finrank ℝ Coordinates = 2 * 2) (0 : Coordinates) r
    change volume B = _ at hball
    rw [hF, hball, hf, ← ENNReal.ofReal_pow hr]
    have h16 : (2 : ℝ≥0∞) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi : 8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hnum := mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hrsq]
    norm_num
    nlinarith
  have hsymm : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa [B, Metric.mem_ball, dist_zero_right] using hx
  have : Countable ↥L.toAddSubgroup := by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v, hv, hnorm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v : Coordinates)‖ < r := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hnorm
  refine ⟨v, hv, ?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)

/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
abbrev exists_vector_of_squared_norm (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2)
    (hdiv : ∀ v : L, ∃ k : ℤ, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) * (k : ℝ)) :
    ∃ v : L, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) := by
  obtain ⟨v, hv, hlt⟩ := exists_short_vector p hp L hc
  obtain ⟨k, hk⟩ := hdiv v
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv' : (v : Coordinates) ≠ 0 := fun h => hv (Subtype.ext h)
  have hpos : 0 < ‖(v : Coordinates)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_right hpos hp'.le
  have hklt : (k : ℝ) < 2 := by
    rw [mul_comm (2 : ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hk2 : k < (2 : ℤ) := by exact_mod_cast hklt
  have hki : k = 1 := by omega
  exact ⟨v, by simpa [hki] using hk⟩

end A004432ShortVectors

open Module Matrix MeasureTheory

namespace A004432Congruence

/-- Rows generate all integer vectors with first two coordinates congruent
to A s + B t and B s - A t for the last two coordinates s,t. -/
private def generators (p A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p,0,0,0; 0,p,0,0; A,B,1,0; B,-A,0,1]

private abbrev det_generators (p A B : ℝ) :
    (generators p A B).det = p ^ 2 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, generators, pow_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hij)

/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
abbrev exists_norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0) :
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
  classical
  let M := generators (p : ℝ) (A : ℝ) (B : ℝ)
  have hd : M.det = (p : ℝ)^2 := det_generators _ _ _
  have hne : M.det ≠ 0 := by rw [hd]; positivity
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b = M.row := coe_basisOfPiSpaceOfLinearIndependent _
  let L := Submodule.span ℤ (Set.range b)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let LE := ZLattice.comap ℝ L e.toLinearMap
  have hcov : ZLattice.covolume LE = (p : ℝ)^2 := by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e := e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain, hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v : LE) : ∃ r s t u : ℤ,
      (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
    have hmem : e v.val ∈ Submodule.span ℤ (Set.range b) := v.property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i : Fin 4) := congrFun hc i
    refine ⟨p*c 0 + A*c 2 + B*c 3, c 2, c 3, p*c 1 + B*c 2 - A*c 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hcoords 0
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 1
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 2
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · have h := hcoords 3
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · simp
    · simp
  have normCoords (v : LE) (r s t u : ℤ)
      (hr : (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ))
      (hu : (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ))
      (hs : (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ))
      (ht : (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ)) :
      ‖(v : A004432ShortVectors.Coordinates)‖^2 =
        ((r^2+s^2+t^2+u^2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hr, hu, hs, ht]
    push_cast
    ring
  have hdiv (v : LE) : ∃ k : ℤ, ‖(v : A004432ShortVectors.Coordinates)‖^2 =
      (p : ℝ) * (k : ℝ) := by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
    have hz : ((r^2+s^2+t^2+u^2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h₁, h₂]
      linear_combination ((s : ZMod p)^2+(t : ZMod p)^2)*hab
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k, (normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩ := A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
  refine ⟨r,s,t,u, ?_, h₁, h₂⟩
  rw [normCoords v r s t u hr hu hs ht] at hv
  exact_mod_cast hv

end A004432Congruence

namespace A223732MultipleThree

open OMA.S_oeis_a223732

section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
/-- For a nonzero norm-zero quaternion in odd characteristic, its
conjugation action on pure quaternions is nonzero. In fact, at least one
of the three diagonal coefficients is nonzero. -/
abbrev isotropic_rotation_nonzero (r s t u : K) (h2 : (2 : K) ≠ 0)
    (hn : r^2+s^2+t^2+u^2 = 0)
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) :
    r^2+s^2-t^2-u^2 ≠ 0 ∨ r^2-s^2+t^2-u^2 ≠ 0 ∨
      r^2-s^2-t^2+u^2 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1,h2',h3⟩ := h
  have hr2 : r^2 = 0 := by
    have he : ((2 : K)*2)*r^2 = 0 := by linear_combination hn+h1+h2'+h3
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 h2)
  have hs2 : s^2 = 0 := by
    have he : (2 : K)*s^2 = 0 := by linear_combination hn+h1-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have ht2 : t^2 = 0 := by
    have he : (2 : K)*t^2 = 0 := by linear_combination hn+h2'-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have hu2 : u^2 = 0 := by
    have he : (2 : K)*u^2 = 0 := by linear_combination hn+h3-2*hr2
    exact (mul_eq_zero.mp he).resolve_left h2
  have hr : r=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hr2))
  have hs : s=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hs2))
  have ht : t=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using ht2))
  have hu : u=0 := (mul_self_eq_zero.mp (by simpa [pow_two] using hu2))
  exact hne.elim (fun h => h hr) (fun h => h.elim (fun h => h hs)
    (fun h => h.elim (fun h => h ht) (fun h => h hu)))

end

structure Vec (R : Type*) where
  x : R
  y : R
  z : R

private abbrev Vec.extensional {R : Type*} {v w : Vec R}
    (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
  cases v
  cases w
  simp_all

set_option maxHeartbeats 4000000 in
instance {R : Type*} [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩

@[simp] private theorem zero_x {R} [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] private theorem zero_y {R} [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] private theorem zero_z {R} [Zero R] : (0 : Vec R).z = 0 := rfl

set_option maxHeartbeats 4000000 in
private def scale {R} [Mul R] (a : R) (v : Vec R) : Vec R :=
  ⟨a*v.x, a*v.y, a*v.z⟩

set_option maxHeartbeats 4000000 in
private def diff {R} [Sub R] (v w : Vec R) : Vec R :=
  ⟨v.x-w.x, v.y-w.y, v.z-w.z⟩

set_option maxHeartbeats 4000000 in
def dot {R} [CommRing R] (v w : Vec R) : R :=
  v.x*w.x + v.y*w.y + v.z*w.z

set_option maxHeartbeats 4000000 in
def lenSq {R} [CommRing R] (v : Vec R) : R := v.x^2 + v.y^2 + v.z^2

set_option maxHeartbeats 4000000 in
private def cross {R} [CommRing R] (v w : Vec R) : Vec R :=
  ⟨v.y*w.z-v.z*w.y, v.z*w.x-v.x*w.z, v.x*w.y-v.y*w.x⟩

set_option maxHeartbeats 4000000 in
private def cycle {R} (v : Vec R) : Vec R := ⟨v.y,v.z,v.x⟩

set_option maxHeartbeats 4000000 in
def red (p : ℕ) (v : Vec ℤ) : Vec (ZMod p) := ⟨v.x, v.y, v.z⟩

set_option maxHeartbeats 4000000 in
private abbrev vec_zero_iff {R} [Zero R] (v : Vec R) :
    v = 0 ↔ v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨a,b,c⟩
    exact Vec.extensional a b c

@[simp] private theorem scale_zero_left {R} [CommRing R] (v : Vec R) : scale 0 v = 0 := by
  apply Vec.extensional <;> simp [scale]

@[simp] private theorem scale_one_left {R} [CommRing R] (v : Vec R) : scale 1 v = v := by
  apply Vec.extensional <;> simp [scale]

set_option maxHeartbeats 4000000 in
private abbrev scale_eq_zero {R} [CommRing R] [IsDomain R] {a : R} {v : Vec R}
    (ha : a ≠ 0) : scale a v = 0 ↔ v = 0 := by
  simp only [vec_zero_iff, scale, mul_eq_zero, ha, false_or]

set_option maxHeartbeats 4000000 in
private abbrev diff_zero {R} [CommRing R] {v w : Vec R} :
    diff v w = 0 ↔ v = w := by
  rw [vec_zero_iff]
  simp only [diff, sub_eq_zero]
  constructor
  · rintro ⟨h,k,j⟩
    exact Vec.extensional h k j
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
private abbrev dot_comm {R} [CommRing R] (v w : Vec R) : dot v w = dot w v := by
  unfold dot
  ring

set_option maxHeartbeats 4000000 in
private abbrev dot_self {R} [CommRing R] (v : Vec R) : dot v v = lenSq v := by
  simp [dot, lenSq, pow_two]

set_option maxHeartbeats 4000000 in
private abbrev len_scale {R} [CommRing R] (a : R) (v : Vec R) :
    lenSq (scale a v) = a^2 * lenSq v := by
  unfold lenSq scale
  ring

set_option maxHeartbeats 4000000 in
private abbrev dot_scale {R} [CommRing R] (a : R) (v w : Vec R) :
    dot (scale a v) w = a * dot v w := by
  unfold dot scale
  ring

set_option maxHeartbeats 4000000 in
private abbrev cross_zero_right {R} [CommRing R] (v : Vec R) : cross v 0 = 0 := by
  apply Vec.extensional <;> change _ * 0 - _ * 0 = 0 <;> ring

set_option maxHeartbeats 4000000 in
private abbrev cross_cross {R} [CommRing R] (b v w : Vec R) :
    cross b (cross v w) = diff (scale (dot b w) v) (scale (dot b v) w) := by
  apply Vec.extensional <;> dsimp [cross, diff, scale, dot] <;> ring

set_option maxHeartbeats 4000000 in
private abbrev len_cross {R} [CommRing R] (u w : Vec R) :
    lenSq (cross u w) = lenSq u * lenSq w - (dot u w)^2 := by
  dsimp [lenSq, cross, dot]
  ring

@[simp] private theorem red_zero (p : ℕ) : red p 0 = 0 := by
  apply Vec.extensional <;> simp [red]

set_option maxHeartbeats 4000000 in
private abbrev red_scale (p : ℕ) (a : ℤ) (v : Vec ℤ) :
    red p (scale a v) = scale (a : ZMod p) (red p v) := by
  apply Vec.extensional <;> simp [red,scale]

set_option maxHeartbeats 4000000 in
private abbrev red_len (p : ℕ) (v : Vec ℤ) :
    ((lenSq v : ℤ) : ZMod p) = lenSq (red p v) := by simp [red,lenSq]

set_option maxHeartbeats 4000000 in
private abbrev red_dot (p : ℕ) (v w : Vec ℤ) :
    ((dot v w : ℤ) : ZMod p) = dot (red p v) (red p w) := by simp [red,dot]

set_option maxHeartbeats 4000000 in
/-- A primitive integral vector is nonzero modulo every prime. -/
def Primitive (v : Vec ℤ) : Prop := ∀ p : ℕ, p.Prime → red p v ≠ 0

set_option maxHeartbeats 4000000 in
private abbrev bezout_of_primitive (v : Vec ℤ) (h : Primitive v) :
    ∃ b : Vec ℤ, dot b v = 1 := by
  let g := Int.gcd v.y v.z
  let d := Int.gcd v.x (g : ℤ)
  have hd : d = 1 := by
    by_contra hne
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpd' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
    have hx : (p : ℤ) ∣ v.x := hpd'.trans (Int.gcd_dvd_left _ _)
    have hg : (p : ℤ) ∣ (g : ℤ) := hpd'.trans (Int.gcd_dvd_right _ _)
    have hy : (p : ℤ) ∣ v.y := hg.trans (Int.gcd_dvd_left _ _)
    have hz : (p : ℤ) ∣ v.z := hg.trans (Int.gcd_dvd_right _ _)
    apply h p hp
    exact (vec_zero_iff _).mpr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz⟩
  let a := Int.gcdA v.x g
  let b := Int.gcdB v.x g
  refine ⟨⟨a, b * Int.gcdA v.y v.z, b * Int.gcdB v.y v.z⟩, ?_⟩
  have h₁ : (d : ℤ) = v.x*a + (g : ℤ)*b := Int.gcd_eq_gcd_ab _ _
  have h₂ : (g : ℤ) = v.y * Int.gcdA v.y v.z + v.z * Int.gcdB v.y v.z :=
    Int.gcd_eq_gcd_ab _ _
  rw [hd] at h₁
  dsimp only [dot]
  linear_combination -h₁ - b*h₂

set_option maxHeartbeats 4000000 in
private abbrev zmod_two_ne {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

set_option maxHeartbeats 4000000 in
/-- The transpose of the integral quaternion conjugation matrix. -/
private def turn {R} [CommRing R] (r s t u : R) (v : Vec R) : Vec R :=
  ⟨(r^2+s^2-t^2-u^2)*v.x + 2*(s*t+r*u)*v.y + 2*(s*u-r*t)*v.z,
   2*(s*t-r*u)*v.x + (r^2-s^2+t^2-u^2)*v.y + 2*(t*u+r*s)*v.z,
   2*(s*u+r*t)*v.x + 2*(t*u-r*s)*v.y + (r^2-s^2-t^2+u^2)*v.z⟩

set_option maxHeartbeats 4000000 in
private abbrev turn_dot {R} [CommRing R] (r s t u : R) (v w : Vec R) :
    dot (turn r s t u v) (turn r s t u w) = (r^2+s^2+t^2+u^2)^2 * dot v w := by
  dsimp [dot,turn]
  ring

set_option maxHeartbeats 4000000 in
private abbrev unturn {R} [CommRing R] (r s t u : R) (v : Vec R) :
    turn r (-s) (-t) (-u) (turn r s t u v) = scale ((r^2+s^2+t^2+u^2)^2) v := by
  apply Vec.extensional <;> dsimp [turn,scale] <;> ring

@[simp] private theorem turn_zero {R} [CommRing R] (r s t u : R) :
    turn r s t u 0 = 0 := by apply Vec.extensional <;> simp [turn]

set_option maxHeartbeats 4000000 in
private abbrev red_turn (p : ℕ) (r s t u : ℤ) (v : Vec ℤ) :
    red p (turn r s t u v) = turn (r : ZMod p) s t u (red p v) := by
  apply Vec.extensional <;> simp [red,turn]

set_option maxHeartbeats 4000000 in
private def lineCoeff {F} [Field F] (A B s t : F) : Vec F :=
  ⟨2*(B*(s^2-t^2)-2*A*s*t), 2*(A*(s^2-t^2)+2*B*s*t), -2*(s^2+t^2)⟩

set_option maxHeartbeats 4000000 in
/-- Modulo the prime, the rotation is the product of a column and a row. -/
private abbrev turn_factor {F} [Field F] (A B r s t u : F) (v : Vec F)
    (hab : A^2+B^2+1 = 0) (hr : r = A*s+B*t) (hu : u = B*s-A*t) :
    turn r s t u v = scale (dot ⟨-B,A,1⟩ v) (lineCoeff A B s t) := by
  rw [hr,hu]
  apply Vec.extensional <;> dsimp [turn,scale,dot,lineCoeff]
  · linear_combination ((s^2-t^2)*v.x+2*s*t*v.y)*hab
  · linear_combination (2*s*t*v.x-(s^2-t^2)*v.y)*hab
  · linear_combination ((s^2+t^2)*v.z)*hab

set_option maxHeartbeats 4000000 in
private abbrev nonzero_quaternion {p : ℕ} (hp : p.Prime) (r s t u : ℤ)
    (hn : r^2+s^2+t^2+u^2 = (p:ℤ)) :
    (r : ZMod p) ≠ 0 ∨ (s : ZMod p) ≠ 0 ∨ (t : ZMod p) ≠ 0 ∨ (u : ZMod p) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨a,ra⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  obtain ⟨b,sb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨c,tc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  obtain ⟨d,ud⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4
  rw [ra,sb,tc,ud] at hn
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmul : (p:ℤ) * (p*(a^2+b^2+c^2+d^2)-1) = 0 := by linear_combination hn
  have he := (mul_eq_zero.mp hmul).resolve_left hp0
  have hd : (p:ℤ) ∣ 1 := ⟨a^2+b^2+c^2+d^2, by linarith⟩
  have hd' : p ∣ (1:ℕ) := by exact_mod_cast hd
  exact hp.not_dvd_one hd'

/-- The map has integral coefficients, multiplies inner products by p², is
invertible modulo each other prime, and has kernel l-perp modulo p. -/
private structure Rotation (p : ℕ) (l : Vec (ZMod p)) where
  act : Vec ℤ → Vec ℤ
  inner_eq : ∀ v w, dot (act v) (act w) = (p:ℤ)^2 * dot v w
  kernel_at : ∀ v, red p (act v) = 0 ↔ dot l (red p v) = 0
  away : ∀ q : ℕ, q.Prime → q ≠ p → ∀ v, red q (act v) = 0 → red q v = 0
  formula : ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
    ∀ v, act v = turn r s t u v

set_option maxHeartbeats 4000000 in
private abbrev len_act {p l} (R : Rotation p l) (v : Vec ℤ) :
    lenSq (R.act v) = (p:ℤ)^2 * lenSq v := by
  simpa only [dot_self] using R.inner_eq v v

set_option maxHeartbeats 4000000 in
private abbrev rotation_chart {p : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : 2 < p)
    (A B : ZMod p) (hab : A^2+B^2+1 = 0) : Nonempty (Rotation p ⟨-B,A,1⟩) := by
  obtain ⟨az,ha⟩ := ZMod.intCast_surjective (n := p) A
  obtain ⟨bz,hb⟩ := ZMod.intCast_surjective (n := p) B
  obtain ⟨r,s,t,u,hn,hr,hu⟩ := A004432Congruence.exists_norm_lift p hp.pos az bz
    (by simpa only [ha,hb] using hab)
  rw [ha,hb] at hr hu
  have modnorm (q : ℕ) :
      (r : ZMod q)^2 + (s : ZMod q)^2 + (t : ZMod q)^2 + (u : ZMod q)^2 = (p : ZMod q) := by
    simpa using congrArg (fun i : ℤ => (i : ZMod q)) hn
  let C := lineCoeff A B (s : ZMod p) (t : ZMod p)
  have hC : C ≠ 0 := by
    intro h
    have hz (v : Vec (ZMod p)) : turn (r : ZMod p) s t u v = 0 := by
      rw [turn_factor A B _ _ _ _ v hab hr hu]
      change scale _ C = 0
      rw [h]
      apply Vec.extensional <;> simp [scale]
    have d₁ := congrArg Vec.x (hz ⟨1,0,0⟩)
    have d₂ := congrArg Vec.y (hz ⟨0,1,0⟩)
    have d₃ := congrArg Vec.z (hz ⟨0,0,1⟩)
    simp [turn] at d₁ d₂ d₃
    rcases isotropic_rotation_nonzero (r : ZMod p) s t u (zmod_two_ne ho)
      (by simpa using modnorm p) (nonzero_quaternion hp _ _ _ _ hn) with h₁|h₂|h₃
    · exact h₁ d₁
    · exact h₂ d₂
    · exact h₃ d₃
  refine ⟨⟨turn r s t u, ?_, ?_, ?_, ⟨r,s,t,u,hn,fun _ => rfl⟩⟩⟩
  · intro v w
    rw [turn_dot, hn]
  · intro v
    rw [red_turn, turn_factor A B _ _ _ _ _ hab hr hu]
    constructor
    · intro h
      by_contra hne
      exact hC ((scale_eq_zero hne).mp h)
    · intro h
      rw [h, scale_zero_left]
  · intro q hq hqp v hv
    letI : Fact q.Prime := ⟨hq⟩
    have hpn : (p : ZMod q) ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h) with h|h
      · exact hq.ne_one h
      · exact hqp h
    rw [red_turn] at hv
    have hu' := unturn (r : ZMod q) (s : ZMod q) (t : ZMod q) (u : ZMod q) (red q v)
    rw [hv, turn_zero, modnorm q] at hu'
    exact (scale_eq_zero (pow_ne_zero 2 hpn)).mp hu'.symm

set_option maxHeartbeats 4000000 in
private abbrev cycle_dot {F} [CommRing F] (l v : Vec F) :
    dot (cycle l) (cycle v) = dot l v := by dsimp [dot,cycle]; ring

private theorem cycle_zero_iff {R : Type*} [Zero R] (v : Vec R) :
    cycle v = 0 ↔ v = 0 := by
  simp only [vec_zero_iff, cycle]
  tauto

private theorem turn_cycle (r s t u : ℤ) (v : Vec ℤ) :
    turn r s t u (cycle v) = cycle (turn r u s t v) := by
  apply Vec.extensional <;> dsimp [turn,cycle] <;> ring

private theorem rotation_uncycle {p l} (R : Rotation p (cycle l)) :
    Nonempty (Rotation p l) := by
  refine ⟨⟨fun v => cycle (cycle (R.act (cycle v))), ?_, ?_, ?_, ?_⟩⟩
  · intro v w
    rw [cycle_dot,cycle_dot,R.inner_eq,cycle_dot]
  · intro v
    change cycle (cycle (red p (R.act (cycle v)))) = 0 ↔ _
    rw [cycle_zero_iff,cycle_zero_iff,R.kernel_at]
    change dot (cycle l) (cycle (red p v)) = 0 ↔ _
    rw [cycle_dot]
  · intro q hq hqp v h
    change cycle (cycle (red q (R.act (cycle v)))) = 0 at h
    rw [cycle_zero_iff,cycle_zero_iff] at h
    have he := R.away q hq hqp (cycle v) h
    exact (cycle_zero_iff _).mp he
  · obtain ⟨r,s,t,u,hn,h⟩ := R.formula
    refine ⟨r,u,s,t,by linarith,?_⟩
    intro v
    rw [h,turn_cycle]
    rfl

set_option maxHeartbeats 4000000 in
private abbrev rotation_of_isotropic {p : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : 2 < p)
    (l : Vec (ZMod p)) (hi : lenSq l = 0) (hne : l ≠ 0) : Nonempty (Rotation p l) := by
  have chart (k : Vec (ZMod p)) (h : lenSq k = 0) (hz : k.z ≠ 0) :
      Nonempty (Rotation p k) := by
    let A := k.y/k.z
    let B := -k.x/k.z
    have hab : A^2+B^2+1 = 0 := by
      dsimp [A,B]
      dsimp [lenSq] at h
      field_simp [hz] <;> linear_combination h
    obtain ⟨R⟩ := rotation_chart hp ho A B hab
    have he (v : Vec (ZMod p)) : k.z * dot ⟨-B,A,1⟩ v = dot k v := by
      dsimp [dot,A,B]
      field_simp [hz] <;> ring
    refine ⟨⟨R.act,R.inner_eq,?_,R.away,R.formula⟩⟩
    intro v
    rw [R.kernel_at, ← he, mul_eq_zero, or_iff_right hz]
  have cy (v : Vec (ZMod p)) : lenSq (cycle v) = lenSq v := by dsimp [lenSq,cycle]; ring
  by_cases hz : l.z ≠ 0
  · exact chart l hi hz
  by_cases hx : l.x ≠ 0
  · obtain ⟨R⟩ := chart (cycle l) ((cy l).trans hi) hx
    exact rotation_uncycle R
  · have hy : l.y ≠ 0 := fun hy => hne ((vec_zero_iff _).mpr ⟨not_ne_iff.mp hx,hy,not_ne_iff.mp hz⟩)
    obtain ⟨R⟩ := chart (cycle (cycle l)) ((cy _).trans ((cy l).trans hi)) hy
    obtain ⟨R'⟩ := rotation_uncycle R
    exact rotation_uncycle R'

set_option maxHeartbeats 4000000 in
private abbrev integral_factor {p : ℕ} {v : Vec ℤ} (h : red p v = 0) :
    ∃ b : Vec ℤ, v = scale (p : ℤ) b := by
  obtain ⟨h1,h2,h3⟩ := (vec_zero_iff _).mp h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  exact ⟨⟨a,b,c⟩, Vec.extensional ha hb hc⟩

set_option maxHeartbeats 4000000 in
private def tangent {F} [Field F] (v w : Vec F) (t : F) : Vec F :=
  let c := cross v w
  ⟨c.x+t*w.x,c.y+t*w.y,c.z+t*w.z⟩

set_option maxHeartbeats 4000000 in
private abbrev tangent_len {F} [Field F] (v w : Vec F) (t : F) :
    lenSq (tangent v w t) = (lenSq v + t^2)*lenSq w - (dot v w)^2 := by
  dsimp [lenSq,tangent,cross,dot]
  ring

set_option maxHeartbeats 4000000 in
private abbrev tangent_v {F} [Field F] (v w : Vec F) (t : F) :
    dot (tangent v w t) v = t * dot v w := by
  dsimp [dot,tangent,cross]
  ring

set_option maxHeartbeats 4000000 in
private abbrev tangent_w {F} [Field F] (v w : Vec F) (t : F) :
    dot (tangent v w t) w = t * lenSq w := by
  dsimp [lenSq,dot,tangent,cross]
  ring


end A223732MultipleThree

namespace A223732MultipleThree

open OMA.S_oeis_a223732

private def sum (v : Vec ℤ) := v.x + v.y + v.z

set_option maxHeartbeats 4000000 in
private theorem abs_perm {n a b c : ℕ} (ht : IsTerm n) (src : (a,b,c) ∈ reps n)
    (v : Vec ℤ) (hv : Primitive v) (hn : lenSq v = (n : ℤ))
    (nz : v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0) :
    (v.x.natAbs = a ∧ v.y.natAbs = b ∧ v.z.natAbs = c) ∨
    (v.x.natAbs = a ∧ v.y.natAbs = c ∧ v.z.natAbs = b) ∨
    (v.x.natAbs = b ∧ v.y.natAbs = a ∧ v.z.natAbs = c) ∨
    (v.x.natAbs = b ∧ v.y.natAbs = c ∧ v.z.natAbs = a) ∨
    (v.x.natAbs = c ∧ v.y.natAbs = a ∧ v.z.natAbs = b) ∨
    (v.x.natAbs = c ∧ v.y.natAbs = b ∧ v.z.natAbs = a) := by
  let x := v.x.natAbs
  let y := v.y.natAbs
  let z := v.z.natAbs
  have P (p : ℕ) (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y) (hz : p ∣ z) : False :=
    hv p hp ((vec_zero_iff _).mpr
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hx),
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hy),
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hz)⟩)
  have he : x^2 + y^2 + z^2 = n := by
    exact_mod_cast (show (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = n by
      simpa [x,y,z,Int.natCast_natAbs,sq_abs,lenSq] using hn)
  have px : 0 < x := Int.natAbs_pos.mpr nz.1
  have py : 0 < y := Int.natAbs_pos.mpr nz.2.1
  have pz : 0 < z := Int.natAbs_pos.mpr nz.2.2
  have un := Set.encard_le_one_iff_subsingleton.mp ht.2.le
  have sorted (i j k : ℕ) (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k) (h : i^2+j^2+k^2=n)
      (hp : ∀ p : ℕ, p.Prime → p ∣ i → p ∣ j → p ∣ k → False) :
      i = a ∧ j = b ∧ k = c := by
    have hg : i.gcd (j.gcd k) = 1 := by
      by_contra he
      obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd he
      obtain ⟨di,dj,dk⟩ := Nat.dvd_gcd_iff.mp hd |>.imp_right Nat.dvd_gcd_iff.mp
      exact hp p hp' di dj dk
    have hm : (i,j,k) ∈ reps n := ⟨hi,hij,hjk,h,hg⟩
    simpa using un hm src
  change (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
    (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
    (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)
  have order : (x≤y ∧ y≤z) ∨ (x≤z ∧ z≤y) ∨ (y≤x ∧ x≤z) ∨ (y≤z ∧ z≤x) ∨
      (z≤x ∧ x≤y) ∨ (z≤y ∧ y≤x) := by omega
  rcases order with h|h|h|h|h|h
  · have hs := sorted x y z px h.1 h.2 he P
    tauto
  · have hs := sorted x z y px h.1 h.2 (by omega) (fun p hp hx hz hy => P p hp hx hy hz)
    tauto
  · have hs := sorted y x z py h.1 h.2 (by omega) (fun p hp hy hx hz => P p hp hx hy hz)
    tauto
  · have hs := sorted y z x py h.1 h.2 (by omega) (fun p hp hy hz hx => P p hp hx hy hz)
    tauto
  · have hs := sorted z x y pz h.1 h.2 (by omega) (fun p hp hz hx hy => P p hp hx hy hz)
    tauto
  · have hs := sorted z y x pz h.1 h.2 (by omega) (fun p hp hz hy hx => P p hp hx hy hz)
    tauto

private theorem original {n a b c : ℕ} (src : (a,b,c) ∈ reps n) :
    Primitive (⟨a,b,c⟩ : Vec ℤ) ∧ lenSq (⟨a,b,c⟩ : Vec ℤ) = (n : ℤ) := by
  constructor
  · intro p hp hzero
    obtain ⟨A,B,C⟩ := (vec_zero_iff _).mp hzero
    have da := (ZMod.natCast_eq_zero_iff a p).mp (by simpa [red] using A)
    have db := (ZMod.natCast_eq_zero_iff b p).mp (by simpa [red] using B)
    have dc := (ZMod.natCast_eq_zero_iff c p).mp (by simpa [red] using C)
    have h := Nat.dvd_gcd da (Nat.dvd_gcd db dc)
    rw [show a.gcd (b.gcd c) = 1 from src.2.2.2.2] at h
    exact hp.not_dvd_one h
  · change (a : ℤ)^2+(b : ℤ)^2+(c : ℤ)^2 = n
    exact_mod_cast (show a^2+b^2+c^2=n from src.2.2.2.1)

private theorem residues_three {n : ℕ} (h3 : n % 3 = 0) (v : Vec ℤ)
    (hv : Primitive v) (hn : lenSq v = (n : ℤ)) :
    ¬ (3 : ℤ) ∣ v.x ∧ ¬ (3 : ℤ) ∣ v.y ∧ ¬ (3 : ℤ) ∣ v.z := by
  have tab : ∀ x y z : ZMod 3, x^2+y^2+z^2=0 →
      (x=0 ∧ y=0 ∧ z=0) ∨ (x≠0 ∧ y≠0 ∧ z≠0) := by decide +kernel
  have he : lenSq (red 3 v) = 0 := by
    rw [← red_len, hn, Int.cast_natCast, (ZMod.natCast_eq_zero_iff n 3).mpr
      (Nat.dvd_of_mod_eq_zero h3)]
  have h := (tab _ _ _ he).resolve_left (fun h => hv 3 (by decide) ((vec_zero_iff _).mpr h))
  exact ⟨fun hx => h.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx),
    fun hy => h.2.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy),
    fun hz => h.2.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz)⟩

private theorem nonzero_three {n : ℕ} (h3 : n % 3 = 0) (v : Vec ℤ)
    (hv : Primitive v) (hn : lenSq v = (n : ℤ)) : v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 := by
  have h := residues_three h3 v hv hn
  exact ⟨fun e => h.1 (e ▸ dvd_zero _), fun e => h.2.1 (e ▸ dvd_zero _),
    fun e => h.2.2 (e ▸ dvd_zero _)⟩

private theorem abs_pow_four (x : ℤ) : (x.natAbs : ℤ)^4 = x^4 := by
  rw [Int.natCast_natAbs, show 4 = 2*2 by decide, pow_mul, pow_mul, sq_abs]

private theorem moment {n a b c : ℕ} (ht : IsTerm n) (src : (a,b,c) ∈ reps n)
    (h3 : n % 3 = 0) (v : Vec ℤ) (hpr : Primitive v) (hn : lenSq v = (n : ℤ)) :
    v.x^4+v.y^4+v.z^4 = (a : ℤ)^4+(b : ℤ)^4+(c : ℤ)^4 := by
  have hs := abs_perm ht src v hpr hn (nonzero_three h3 v hpr hn)
  rw [← abs_pow_four v.x, ← abs_pow_four v.y, ← abs_pow_four v.z]
  rcases hs with h|h|h|h|h|h <;> rw [h.1,h.2.1,h.2.2] <;> ring

private def orient (x : ℤ) : ℤ := if x % 3 = 1 then x else -x
private def sign (x : ℤ) : ℤ := if x % 3 = 1 then 1 else -1

private theorem orient_eq (x : ℤ) : orient x = sign x * x := by
  unfold orient sign
  split_ifs <;> simp

private theorem mod_orient (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) : orient x % 3 = 1 := by
  unfold orient
  split_ifs <;> omega

private theorem orient_neg (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) : orient (-x) = orient x := by
  unfold orient
  split_ifs <;> omega

private theorem orient_natAbs (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    orient (x.natAbs : ℤ) = orient x := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, orient_neg x hx]

private def oriented (v : Vec ℤ) : Vec ℤ := ⟨orient v.x, orient v.y, orient v.z⟩

private theorem oriented_sum_unique {n a b c : ℕ} (ht : IsTerm n) (src : (a,b,c) ∈ reps n)
    (h3 : n % 3 = 0) (v : Vec ℤ) (hpr : Primitive v) (hn : lenSq v = (n : ℤ)) :
    sum (oriented v) = orient a + orient b + orient c := by
  have u := residues_three h3 v hpr hn
  have hs := abs_perm ht src v hpr hn (nonzero_three h3 v hpr hn)
  change orient v.x + orient v.y + orient v.z = _
  rw [← orient_natAbs v.x u.1, ← orient_natAbs v.y u.2.1, ← orient_natAbs v.z u.2.2]
  rcases hs with h|h|h|h|h|h <;> rw [h.1,h.2.1,h.2.2] <;> ring

private theorem oriented_primitive (v : Vec ℤ) (h : Primitive v) : Primitive (oriented v) := by
  intro p hp hz
  obtain ⟨hx,hy,hz⟩ := (vec_zero_iff _).mp hz
  apply h p hp
  have keep (v : ℤ) (hh : (orient v : ZMod p) = 0) : (v : ZMod p) = 0 := by
    unfold orient at hh
    split_ifs at hh <;> simpa using hh
  exact (vec_zero_iff _).mpr ⟨keep _ hx,keep _ hy,keep _ hz⟩

private theorem oriented_len (v : Vec ℤ) : lenSq (oriented v) = lenSq v := by
  have hp (x : ℤ) : orient x ^ 2 = x^2 := by
    unfold orient
    split_ifs <;> ring
  simp [lenSq, oriented, hp]

private def reflectionNumerator (v : Vec ℤ) : Vec ℤ :=
  ⟨2*sum v - 3*v.x, 2*sum v - 3*v.y, 2*sum v - 3*v.z⟩

private theorem reflection_length (v : Vec ℤ) : lenSq (reflectionNumerator v) = 9*lenSq v := by
  unfold reflectionNumerator sum lenSq
  ring

private theorem reflection_square (v : Vec ℤ) :
    reflectionNumerator (reflectionNumerator v) = scale 9 v := by
  apply Vec.extensional <;> dsimp [reflectionNumerator,sum,scale] <;> ring

private theorem reflection_sum (v : Vec ℤ) : sum (reflectionNumerator v) = 3*sum v := by
  unfold reflectionNumerator sum
  ring

private theorem reflection_away {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3)
    {v : Vec ℤ} (h : red p (reflectionNumerator v) = 0) : red p v = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h9 : (9 : ZMod p) ≠ 0 := by
    have h3' : (3 : ZMod p) ≠ 0 := by
      intro hzero
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hzero)
      exact h3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left hp.ne_one)
    rw [show (9 : ZMod p) = (3 : ZMod p)^2 by ring]
    exact pow_ne_zero 2 h3'
  have red_reflection (u : Vec ℤ) : red p u = 0 → red p (reflectionNumerator u) = 0 := by
    intro hz
    obtain ⟨hx,hy,hz⟩ := (vec_zero_iff _).mp hz
    change (u.x : ZMod p) = 0 at hx
    change (u.y : ZMod p) = 0 at hy
    change (u.z : ZMod p) = 0 at hz
    apply (vec_zero_iff _).mpr
    simp [red, reflectionNumerator, sum, hx, hy, hz]
  have h' := red_reflection _ h
  rw [reflection_square, red_scale] at h'
  apply (scale_eq_zero h9).mp
  exact_mod_cast h'

private theorem reflection_div {k : ℕ} {v u : Vec ℤ}
    (h : reflectionNumerator v = scale (k : ℤ) u) :
    (k : ℤ)^2 * lenSq u = 9 * lenSq v := by
  rw [← len_scale, ← h, reflection_length]

private theorem reflection_primitive {v u : Vec ℤ} (hpr : Primitive v)
    (h : reflectionNumerator v = scale 3 u) (hu : red 3 u ≠ 0) : Primitive u := by
  intro p hp hz
  by_cases e : p = 3
  · exact hu (e ▸ hz)
  · apply hpr p hp
    apply reflection_away hp e
    rw [h,red_scale,hz]
    apply Vec.extensional <;> simp [scale]

set_option maxHeartbeats 4000000 in
private theorem short_perp {n a b c : ℕ} (ht : IsTerm n) (src : (a,b,c) ∈ reps n)
    (h3 : n % 3 = 0) (h9 : n % 9 ≠ 0) :
    ∃ w : Vec ℤ, dot (⟨a,b,c⟩ : Vec ℤ) w = 0 ∧ (lenSq w = 3 ∨ lenSq w = 6) := by
  let v : Vec ℤ := ⟨a,b,c⟩
  obtain ⟨hp,hn⟩ := original src
  change Primitive v at hp
  change lenSq v = _ at hn
  let u := oriented v
  have hlen : lenSq u = (n : ℤ) := (oriented_len v).trans hn
  have hpr : Primitive u := oriented_primitive v hp
  obtain ⟨r₁,r₂,r₃⟩ := residues_three h3 v hp hn
  have hm₁ := mod_orient _ r₁
  have hm₂ := mod_orient _ r₂
  have hm₃ := mod_orient _ r₃
  change u.x % 3 = 1 at hm₁
  change u.y % 3 = 1 at hm₂
  change u.z % 3 = 1 at hm₃
  obtain ⟨m,hm⟩ : (3 : ℤ) ∣ sum u := by unfold sum; omega
  let W : Vec ℤ := ⟨2*m-u.x, 2*m-u.y, 2*m-u.z⟩
  have hW : reflectionNumerator u = scale 3 W := by
    apply Vec.extensional <;> dsimp [reflectionNumerator,scale,W] <;> omega
  have normW : lenSq W = (n : ℤ) := by
    have H := reflection_div (k := 3) hW
    rw [hlen] at H
    norm_num at H
    omega
  have redW : red 3 W ≠ 0 := by
    intro he
    obtain ⟨hx,hy,hz⟩ := (vec_zero_iff _).mp he
    obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have he : (9 : ℤ) ∣ (n : ℤ) := ⟨i^2+j^2+k^2, by rw [← normW]; simp [lenSq,hi,hj,hk]; ring⟩
    exact h9 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast he))
  have eq := (moment ht src h3 W (reflection_primitive hpr hW redW) normW).trans
    (moment ht src h3 u hpr hlen).symm
  have ident : W.x^4+W.y^4+W.z^4-(u.x^4+u.y^4+u.z^4) =
      -24*m*(u.x-m)*(u.y-m)*(u.z-m) := by
    have hz : u.z = 3*m-u.x-u.y := by unfold sum at hm; omega
    dsimp [W]
    rw [hz]
    ring
  rw [eq,sub_self] at ident
  have factors := ident.symm
  simp only [mul_eq_zero] at factors
  have cases : sum u = 0 ∨ 2*u.x = u.y+u.z ∨ 2*u.y = u.x+u.z ∨ 2*u.z = u.x+u.y := by
    unfold sum at *
    omega
  have lift (r s t : ℤ) (h : dot u (⟨r,s,t⟩ : Vec ℤ) = 0)
      (hL : (lenSq (⟨r,s,t⟩ : Vec ℤ) = 3 ∨ lenSq (⟨r,s,t⟩ : Vec ℤ) = 6)) :
      ∃ w : Vec ℤ, dot v w = 0 ∧ (lenSq w = 3 ∨ lenSq w = 6) := by
    refine ⟨⟨sign v.x*r, sign v.y*s, sign v.z*t⟩, ?_, ?_⟩
    · change orient v.x*r+orient v.y*s+orient v.z*t=0 at h
      rw [orient_eq,orient_eq,orient_eq] at h
      dsimp [dot]
      linear_combination h
    · have hsq (x : ℤ) : sign x ^ 2 = 1 := by
        unfold sign
        split_ifs <;> norm_num
      simpa [lenSq,mul_pow,hsq] using hL
  change ∃ w : Vec ℤ, dot v w = 0 ∧ _
  rcases cases with h|h|h|h
  · exact lift 1 1 1 (by simpa [sum,dot] using h) (by decide)
  · exact lift 2 (-1) (-1) (by dsimp [dot]; omega) (by decide)
  · exact lift (-1) 2 (-1) (by dsimp [dot]; omega) (by decide)
  · exact lift (-1) (-1) 2 (by dsimp [dot]; omega) (by decide)

end A223732MultipleThree

namespace A223732MultipleThree

open OMA.S_oeis_a223732 Quaternion

private def pure (v : Vec ℤ) : ℍ[ℤ] := ⟨0,v.x,v.y,v.z⟩

private theorem pure_len (v : Vec ℤ) : normSq (pure v) = lenSq v := by
  rw [normSq_def']
  simp [pure, lenSq]

private def quat (r s t u : ℤ) : ℍ[ℤ] := ⟨r,s,t,u⟩

private def qmul (q r : ℍ[ℤ]) : ℍ[ℤ] :=
  quat (q.re*r.re-q.imI*r.imI-q.imJ*r.imJ-q.imK*r.imK)
    (q.re*r.imI+q.imI*r.re+q.imJ*r.imK-q.imK*r.imJ)
    (q.re*r.imJ-q.imI*r.imK+q.imJ*r.re+q.imK*r.imI)
    (q.re*r.imK+q.imI*r.imJ-q.imJ*r.imI+q.imK*r.re)

private theorem qmul_eq (q r : ℍ[ℤ]) : q*r = qmul q r :=
  Quaternion.ext _ _ (Quaternion.re_mul q r) (Quaternion.imI_mul q r)
    (Quaternion.imJ_mul q r) (Quaternion.imK_mul q r)

private theorem qstar_eq (q : ℍ[ℤ]) : star q = quat q.re (-q.imI) (-q.imJ) (-q.imK) :=
  Quaternion.ext _ _ (Quaternion.re_star q) (Quaternion.imI_star q)
    (Quaternion.imJ_star q) (Quaternion.imK_star q)

private theorem pure_scale (a : ℤ) (v : Vec ℤ) :
    pure (scale a v) = (a : ℍ[ℤ]) * pure v := by
  change pure (scale a v) = quat a 0 0 0 * pure v
  rw [qmul_eq]
  apply Quaternion.ext <;> dsimp [qmul,quat,pure,scale] <;> ring

private theorem pure_turn (r s t u : ℤ) (v : Vec ℤ) :
    pure (turn r s t u v) = star (quat r s t u) * pure v * quat r s t u := by
  rw [qmul_eq, qmul_eq, qstar_eq]
  apply Quaternion.ext <;> dsimp [qmul,quat,pure,turn] <;> ring

private def Rotates (q : ℍ[ℤ]) (v u : Vec ℤ) : Prop := pure v * q = q * pure u

private theorem rotates_mul {q k : ℍ[ℤ]} {v u w : Vec ℤ}
    (h : Rotates q v u) (h' : Rotates k u w) : Rotates (q*k) v w := by
  unfold Rotates at *
  rw [← mul_assoc, h, mul_assoc, h', ← mul_assoc]

private theorem rotates_neg {q : ℍ[ℤ]} {v u : Vec ℤ} (h : Rotates q v u) :
    Rotates q (scale (-1) v) (scale (-1) u) := by
  unfold Rotates at *
  simpa [pure_scale, neg_mul, mul_neg] using congrArg Neg.neg h

private theorem flips {u v : Vec ℤ}
    (hx : u.x.natAbs = v.x.natAbs) (hy : u.y.natAbs = v.y.natAbs)
    (hz : u.z.natAbs = v.z.natAbs) :
    ∃ k : ℍ[ℤ], normSq k = 1 ∧ (Rotates k u v ∨ Rotates k u (scale (-1) v)) := by
  have signed (a b : ℤ) (h : a.natAbs = b.natAbs) : a = b ∨ a = -b := by
    apply abs_eq_abs.mp
    simpa only [Int.natCast_natAbs] using congrArg (fun n : ℕ => (n : ℤ)) h
  obtain ⟨x,y,z⟩ := v
  obtain ⟨a,b,c⟩ := u
  change a.natAbs = x.natAbs at hx
  change b.natAbs = y.natAbs at hy
  change c.natAbs = z.natAbs at hz
  rcases signed a x hx with rfl|rfl <;> rcases signed b y hy with rfl|rfl <;>
    rcases signed c z hz with rfl|rfl
  · refine ⟨1,by simp,Or.inl ?_⟩
    simp [Rotates]
  · refine ⟨(quat 0 0 0 1),by decide,Or.inr ?_⟩
    unfold Rotates
    rw [qmul_eq, qmul_eq]
    apply Quaternion.ext <;> dsimp [qmul,quat,pure,scale] <;> ring
  · refine ⟨(quat 0 0 1 0),by decide,Or.inr ?_⟩
    unfold Rotates
    rw [qmul_eq, qmul_eq]
    apply Quaternion.ext <;> dsimp [qmul,quat,pure,scale] <;> ring
  · refine ⟨(quat 0 1 0 0),by decide,Or.inl ?_⟩
    unfold Rotates
    rw [qmul_eq, qmul_eq]
    apply Quaternion.ext <;> dsimp [qmul,quat,pure,scale] <;> ring
  · refine ⟨(quat 0 1 0 0),by decide,Or.inr ?_⟩
    unfold Rotates
    rw [qmul_eq, qmul_eq]
    apply Quaternion.ext <;> dsimp [qmul,quat,pure,scale] <;> ring
  · refine ⟨(quat 0 0 1 0),by decide,Or.inl ?_⟩
    unfold Rotates
    rw [qmul_eq, qmul_eq]
    apply Quaternion.ext <;> dsimp [qmul,quat,pure,scale] <;> ring
  · refine ⟨(quat 0 0 0 1),by decide,Or.inl ?_⟩
    unfold Rotates
    rw [qmul_eq, qmul_eq]
    apply Quaternion.ext <;> dsimp [qmul,quat,pure,scale] <;> ring
  · refine ⟨1,by simp,Or.inr ?_⟩
    unfold Rotates
    rw [mul_one,one_mul]
    apply Quaternion.ext <;> simp [pure,scale]

private theorem align {n a b c : ℕ} (ht : IsTerm n) (src : (a,b,c)∈reps n) (h3 : n%3=0)
    (u : Vec ℤ) (hpr : Primitive u) (hn : lenSq u = (n : ℤ)) :
    ∃ k : ℍ[ℤ], (normSq k = 1 ∨ normSq k = 2 ∨ normSq k = 4) ∧
      (Rotates k u (⟨a,b,c⟩ : Vec ℤ) ∨ Rotates k u (⟨-(a:ℤ),-(b:ℤ),-(c:ℤ)⟩ : Vec ℤ)) := by
  let v : Vec ℤ := ⟨a,b,c⟩
  have compose (w : Vec ℤ) (k : ℍ[ℤ]) (hk : normSq k = 1 ∨ normSq k = 2 ∨ normSq k = 4)
      (act : Rotates k w v) (hx : u.x.natAbs = w.x.natAbs)
      (hy : u.y.natAbs = w.y.natAbs) (hz : u.z.natAbs = w.z.natAbs) :
      ∃ j : ℍ[ℤ], (normSq j = 1 ∨ normSq j = 2 ∨ normSq j = 4) ∧
        (Rotates j u v ∨ Rotates j u (scale (-1) v)) := by
    obtain ⟨j,hj,h⟩ := flips hx hy hz
    refine ⟨j*k, by rwa [map_mul,hj,one_mul], h.imp
      (fun h => rotates_mul h act) (fun h => rotates_mul h (rotates_neg act))⟩
  have H := abs_perm ht src u hpr hn (nonzero_three h3 u hpr hn)
  have hand (w : Vec ℤ) (k : ℍ[ℤ]) (hk : normSq k = 1 ∨ normSq k = 2 ∨ normSq k = 4)
      (act : Rotates k w v) (hx : u.x.natAbs = w.x.natAbs)
      (hy : u.y.natAbs = w.y.natAbs) (hz : u.z.natAbs = w.z.natAbs) :
      ∃ j : ℍ[ℤ], (normSq j = 1 ∨ normSq j = 2 ∨ normSq j = 4) ∧
        (Rotates j u v ∨ Rotates j u (⟨-(a:ℤ),-(b:ℤ),-(c:ℤ)⟩ : Vec ℤ)) := by
    simpa [v,scale] using compose w k hk act hx hy hz
  rcases H with h|h|h|h|h|h
  · apply hand ⟨a,b,c⟩ 1 (by decide)
    · simp [Rotates,v]
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2
  · apply hand ⟨-(a:ℤ),c,b⟩ (quat 0 0 1 1) (by decide)
    · unfold Rotates
      rw [qmul_eq, qmul_eq]
      apply Quaternion.ext <;> dsimp [qmul,quat,pure,v] <;> ring
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2
  · apply hand ⟨b,a,-(c:ℤ)⟩ (quat 0 1 1 0) (by decide)
    · unfold Rotates
      rw [qmul_eq, qmul_eq]
      apply Quaternion.ext <;> dsimp [qmul,quat,pure,v] <;> ring
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2
  · apply hand ⟨b,c,a⟩ (quat 1 (-1) (-1) (-1)) (by decide)
    · unfold Rotates
      rw [qmul_eq, qmul_eq]
      apply Quaternion.ext <;> dsimp [qmul,quat,pure,v] <;> ring
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2
  · apply hand ⟨c,a,b⟩ (quat 1 1 1 1) (by decide)
    · unfold Rotates
      rw [qmul_eq, qmul_eq]
      apply Quaternion.ext <;> dsimp [qmul,quat,pure,v] <;> ring
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2
  · apply hand ⟨c,-(b:ℤ),a⟩ (quat 0 1 0 1) (by decide)
    · unfold Rotates
      rw [qmul_eq, qmul_eq]
      apply Quaternion.ext <;> dsimp [qmul,quat,pure,v] <;> ring
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2

private theorem rotates_wall {v w : Vec ℤ} (h : dot v w = 0) :
    Rotates (pure w) (scale (-1) v) v := by
  unfold Rotates
  rw [qmul_eq, qmul_eq]
  apply Quaternion.ext
  · dsimp [qmul,quat,pure,scale]
    unfold dot at h
    linear_combination 2*h
  all_goals dsimp [qmul,quat,pure,scale] <;> ring

private theorem central_norm {v : Vec ℤ} (hv : Primitive v) (q : ℍ[ℤ]) (h : Rotates q v v) :
    ∃ k : ℤ, normSq q = q.re^2 + k^2*lenSq v := by
  let u : Vec ℤ := ⟨q.imI,q.imJ,q.imK⟩
  have hcross : cross v u = 0 := by
    unfold Rotates at h
    apply Vec.extensional
    · have e := congrArg (fun q : ℍ[ℤ] => q.imI) h
      simp only [Quaternion.imI_mul] at e
      dsimp [pure] at e
      change v.y*q.imK-v.z*q.imJ=0
      linarith
    · have e := congrArg (fun q : ℍ[ℤ] => q.imJ) h
      simp only [Quaternion.imJ_mul] at e
      dsimp [pure] at e
      change v.z*q.imI-v.x*q.imK=0
      linarith
    · have e := congrArg (fun q : ℍ[ℤ] => q.imK) h
      simp only [Quaternion.imK_mul] at e
      dsimp [pure] at e
      change v.x*q.imJ-v.y*q.imI=0
      linarith
  obtain ⟨b,hb⟩ := bezout_of_primitive v hv
  have E := cross_cross b v u
  rw [hcross,cross_zero_right,hb,scale_one_left] at E
  have hu := (diff_zero.mp E.symm).symm
  refine ⟨dot b u,?_⟩
  rw [normSq_def']
  change q.re^2 + u.x^2 + u.y^2 + u.z^2 = _
  have hs := len_scale (dot b u) v
  rw [← hu] at hs
  unfold lenSq at hs ⊢
  linarith

set_option maxHeartbeats 4000000 in
private theorem split_image {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (t : ZMod p)
    (ht : t ≠ 0) (htn : t^2 + (n : ZMod p) = 0)
    (v w : Vec ℤ) (hpr : Primitive v) (hn : lenSq v = (n : ℤ))
    (hw : dot v w = 0) (hwlen : lenSq w = 3 ∨ lenSq w = 6) :
    ∃ q : ℍ[ℤ], ∃ u : Vec ℤ, normSq q = (p : ℤ) ∧
      Rotates q v u ∧ Primitive u ∧ lenSq u = (n : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hnv : lenSq (red p v) = (n : ZMod p) := by rw [← red_len, hn]; simp
  have hpv : dot (red p v) (red p w) = 0 := by rw [← red_dot, hw]; simp
  have hwn : lenSq (red p w) ≠ 0 := by
    rw [← red_len]
    have hp3 : ¬ p ∣ 3 := fun h =>
      (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) h)
    have h3 : (3 : ZMod p) ≠ 0 := fun h =>
      hp3 ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
    rcases hwlen with h|h
    · simpa [h] using h3
    · simpa [h,show (6 : ZMod p) = 2*3 by ring] using mul_ne_zero (zmod_two_ne (by omega : 2<p)) h3
  let l := tangent (red p v) (red p w) t
  have hli : lenSq l = 0 := by
    change lenSq (tangent (red p v) (red p w) t) = 0
    rw [tangent_len,hpv,hnv,add_comm (n : ZMod p) (t^2),htn] <;> simp
  have hlv : dot l (red p v) = 0 := by
    change dot (tangent (red p v) (red p w) t) (red p v) = 0
    rw [tangent_v,hpv,mul_zero]
  have hlw : dot l (red p w) ≠ 0 := by
    change dot (tangent _ _ _) _ ≠ 0
    rw [tangent_w]
    exact mul_ne_zero ht hwn
  have hlne : l ≠ 0 := fun h => hlw (by rw [h]; simp [dot])
  obtain ⟨R⟩ := rotation_of_isotropic hp (by omega) l hli hlne
  obtain ⟨u,he⟩ := integral_factor ((R.kernel_at v).mpr hlv)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hlen : lenSq u = lenSq v := by
    have h := len_act R v
    rw [he,len_scale] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h
  have hpu : Primitive u := by
    intro q hq hu
    by_cases eqp : q = p
    · subst q
      have h : (n : ZMod p) = 0 := by
        rw [← hnv, ← red_len, ← hlen, red_len, hu]
        simp [lenSq]
      exact (pow_ne_zero 2 ht) (by simpa [h] using htn)
    · apply hpr q hq
      apply R.away q hq eqp v
      rw [he, red_scale, hu]
      apply Vec.extensional <;> simp [scale]
  obtain ⟨r,s,t',u',hq,hact⟩ := R.formula
  let q := quat r s t' u'
  have hqnorm : normSq q = (p : ℤ) := by
    rw [normSq_def']
    exact hq
  refine ⟨q,u,hqnorm,?_,hpu,hlen.trans hn⟩
  have hConj : star q * pure v * q = ((p : ℤ) : ℍ[ℤ]) * pure u := by
    change star (quat r s t' u') * pure v * quat r s t' u' = _
    rw [← pure_turn r s t' u' v, ← hact, he, pure_scale]
  have hq0 : ((p : ℤ) : ℍ[ℤ]) ≠ 0 := by
    rw [← Quaternion.coe_zero]
    exact fun h => hp0 (Quaternion.coe_injective h)
  unfold Rotates
  apply mul_left_cancel₀ hq0
  calc
    _ = (q * star q) * (pure v * q) := by rw [self_mul_star, hqnorm] <;> rfl
    _ = q * (star q * pure v * q) := by simp only [mul_assoc]
    _ = _ := by
      rw [hConj]
      calc
        q * (((p : ℤ) : ℍ[ℤ]) * pure u) =
            (q * ((p : ℤ) : ℍ[ℤ])) * pure u := (mul_assoc _ _ _).symm
        _ = (((p : ℤ) : ℍ[ℤ]) * q) * pure u :=
          congrArg (· * pure u) (Quaternion.coe_commutes (p : ℤ) q).symm
        _ = _ := mul_assoc _ _ _

set_option maxHeartbeats 4000000 in
private theorem split_norm {n a b c p : ℕ} (ht : IsTerm n) (src : (a,b,c) ∈ reps n)
    (h3 : n%3=0) (h9 : n%9≠0) (hp : p.Prime) (hp2 : 2 < p)
    (t : ZMod p) (ht0 : t ≠ 0) (htn : t^2+(n : ZMod p)=0) :
    ∃ d k s : ℕ, 0 < d ∧ d ∣ 24 ∧ 0 < k ∧ s^2+n*k^2=d*p := by
  have hp5 : 5 ≤ p := by
    by_contra! h
    have H : p=3 ∨ p=4 := by omega
    rcases H with rfl|rfl
    · rw [(ZMod.natCast_eq_zero_iff n 3).mpr (Nat.dvd_of_mod_eq_zero h3),add_zero] at htn
      exact pow_ne_zero 2 ht0 htn
    · exact (by decide : ¬ Nat.Prime 4) hp
  let v : Vec ℤ := ⟨a,b,c⟩
  obtain ⟨hpr,hn⟩ := original src
  obtain ⟨w,hw,hwlen⟩ := short_perp ht src h3 h9
  obtain ⟨q,u,hq,hrot,hu,hlen⟩ := split_image hp hp5 t ht0 htn v w hpr hn hw hwlen
  obtain ⟨j,hj,hjrot⟩ := align ht src h3 u hu hlen
  have hex : ∃ Q : ℍ[ℤ], ∃ d : ℕ, 0 < d ∧ d ∣ 24 ∧ normSq Q = (d : ℤ)*p ∧
      Rotates Q v v := by
    have hd : ∃ d : ℕ, (d=1 ∨ d=2 ∨ d=4) ∧ normSq j = (d : ℤ) := by
      rcases hj with h|h|h
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,h⟩
      · exact ⟨4,by decide,h⟩
    obtain ⟨d,hd,hj'⟩ := hd
    have hd4 : d ∣ 4 := by rcases hd with rfl|rfl|rfl <;> decide
    have hd0 : 0 < d := by omega
    rcases hjrot with h|h
    · refine ⟨q*j,d,hd0,hd4.trans (by decide),?_,rotates_mul hrot h⟩
      rw [map_mul,hq,hj',mul_comm]
    · obtain ⟨e,he,hew⟩ : ∃ e : ℕ, (e=3 ∨ e=6) ∧ lenSq w = (e : ℤ) := by
        rcases hwlen with h|h
        · exact ⟨3,by decide,h⟩
        · exact ⟨6,by decide,h⟩
      have he6 : e ∣ 6 := by rcases he with rfl|rfl <;> decide
      have he0 : 0 < e := by omega
      have hm : Rotates (pure w) (⟨-(a:ℤ),-(b:ℤ),-(c:ℤ)⟩ : Vec ℤ) v := by
        simpa [v,scale] using rotates_wall hw
      refine ⟨(q*j)*pure w,d*e,Nat.mul_pos hd0 he0,mul_dvd_mul hd4 he6,?_,
        rotates_mul (rotates_mul hrot h) hm⟩
      rw [map_mul,map_mul,hq,hj',pure_len,hew,Nat.cast_mul]
      ring
  obtain ⟨Q,d,hd0,hd,hQ,hcomm⟩ := hex
  obtain ⟨k,hk⟩ := central_norm hpr Q hcomm
  change lenSq v = (n : ℤ) at hn
  rw [hQ,hn] at hk
  have hk0 : k ≠ 0 := by
    intro hz
    have hs : Q.re.natAbs^2=d*p := by
      exact_mod_cast (show (Q.re.natAbs : ℤ)^2=(d : ℤ)*(p : ℤ) by
        simpa [hz,Int.natCast_natAbs,sq_abs] using hk.symm)
    have hpQ : p ∣ Q.re.natAbs := hp.dvd_of_dvd_pow (hs.symm ▸ dvd_mul_left p d)
    obtain ⟨j,hj⟩ := hpQ
    have e : p*(p*j^2)=p*d := by rw [hj] at hs; linear_combination hs
    have hpd : p ∣ d := ⟨j^2,(Nat.eq_of_mul_eq_mul_left hp.pos e).symm⟩
    have h24 := hpd.trans hd
    have hle := Nat.le_of_dvd (by decide : 0 < 24) h24
    exact (by decide +kernel : ∀ i : Fin 25, 5 ≤ i.val → i.val.Prime → ¬ i.val ∣ 24)
      ⟨p,by omega⟩ hp5 hp h24
  refine ⟨d,k.natAbs,Q.re.natAbs,hd0,hd,Int.natAbs_pos.mpr hk0,?_⟩
  exact_mod_cast (show (Q.re.natAbs : ℤ)^2+(n : ℤ)*(k.natAbs : ℤ)^2=(d : ℤ)*(p : ℤ) by
    simpa [Int.natCast_natAbs,sq_abs,mul_comm] using hk.symm)

end A223732MultipleThree

namespace A223732MultipleThree

open OMA.S_oeis_a223732

private theorem abs_transfer {v u : Vec ℤ} (hx : v.x.natAbs = u.x.natAbs)
    (hy : v.y.natAbs = u.y.natAbs) (hz : v.z.natAbs = u.z.natAbs) (hpr : Primitive v) :
    Primitive u ∧ lenSq u = lenSq v := by
  constructor
  · intro p hp hzero
    obtain ⟨X,Y,Z⟩ := (vec_zero_iff _).mp hzero
    have transfer (x y : ℤ) (h : x.natAbs = y.natAbs) (hy : (y : ZMod p) = 0) : (x : ZMod p) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      apply Int.natCast_dvd.mpr
      rw [h]
      exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy)
    exact hpr p hp ((vec_zero_iff _).mpr ⟨transfer _ _ hx X,transfer _ _ hy Y,transfer _ _ hz Z⟩)
  · have eq (x y : ℤ) (h : x.natAbs = y.natAbs) : x^2=y^2 := by
      have e := congrArg (fun k : ℕ => (k : ℤ)^2) h
      simpa [Int.natCast_natAbs,sq_abs] using e
    unfold lenSq
    rw [eq _ _ hx,eq _ _ hy,eq _ _ hz]

private theorem primitive_line {k : ℤ} {v : Vec ℤ} (h : Primitive (scale k v)) :
    lenSq (scale k v) = lenSq v := by
  have E : k.natAbs = 1 := by
    by_contra he
    obtain ⟨p,hp,hpK⟩ := Nat.exists_prime_and_dvd he
    have hk : (k : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hpK)
    exact h p hp (by rw [red_scale,hk,scale_zero_left])
  have hk : k^2=1 := by
    have e := congrArg (fun k : ℕ => (k : ℤ)^2) E
    simpa [Int.natCast_natAbs,sq_abs] using e
  rw [len_scale,hk,one_mul]

set_option maxHeartbeats 4000000 in
private theorem reflect_two {x y : ℤ} (hdiv : (3 : ℤ) ∣ x+y) (hx3 : ¬ (3 : ℤ) ∣ x)
    (hpr : Primitive (⟨x,y,0⟩ : Vec ℤ)) (hl : 5 < x^2+y^2) :
    ∃ u : Vec ℤ, Primitive u ∧ lenSq u = x^2+y^2 ∧ u.x ≠ 0 ∧ u.y ≠ 0 ∧ u.z ≠ 0 := by
  let v : Vec ℤ := ⟨x,y,0⟩
  obtain ⟨m,hm⟩ := hdiv
  let u : Vec ℤ := ⟨2*m-x,2*m-y,2*m⟩
  have he : reflectionNumerator v = scale 3 u := by
    apply Vec.extensional <;> dsimp [reflectionNumerator,sum,scale,v,u] <;> omega
  have hlen : lenSq u = x^2+y^2 := by
    have H := reflection_div (k := 3) he
    simp [v,lenSq] at H
    change (2*m-x)^2+(2*m-y)^2+(2*m)^2 = _
    linarith
  have redU : red 3 u ≠ 0 := by
    intro hz
    obtain ⟨H,_,J⟩ := (vec_zero_iff _).mp hz
    have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
    have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp J
    change (3 : ℤ) ∣ 2*m-x at h₁
    change (3 : ℤ) ∣ 2*m at h₂
    exact hx3 (by omega)
  refine ⟨u,reflection_primitive hpr he redU,hlen,?_⟩
  have small (k a b : ℤ) (h₁ : x=k*a) (h₂ : y=k*b) (hh : a^2+b^2 ≤ 5) : False := by
    have H : v = scale k (⟨a,b,0⟩ : Vec ℤ) := by
      apply Vec.extensional <;> simp [v,scale,h₁,h₂]
    change Primitive v at hpr
    rw [H] at hpr
    have e := primitive_line hpr
    rw [← H] at e
    simp [v,lenSq] at e
    omega
  refine ⟨?_,?_,?_⟩
  · intro h
    change 2*m-x=0 at h
    exact small m 2 1 (by omega) (by omega) (by decide)
  · intro h
    change 2*m-y=0 at h
    exact small m 1 2 (by omega) (by omega) (by decide)
  · intro h
    change 2*m=0 at h
    exact small x 1 (-1) (by ring) (by omega) (by decide)

private theorem child {n : ℕ} (h3 : n%3=0) (v : Vec ℤ) (hpr : Primitive v)
    (hn : 9*lenSq v = (n : ℤ)) (hs : ¬ (3 : ℤ) ∣ sum v) {a b c : ℕ}
    (ht : IsTerm n) (src : (a,b,c)∈reps n) :
    (orient a + orient b + orient c)^2 = 9*(sum v)^2 := by
  let u := reflectionNumerator v
  have hn' : lenSq u = (n : ℤ) := (reflection_length v).trans hn
  have modx : u.x%3 = (2*sum v)%3 := by dsimp [u,reflectionNumerator]; omega
  have mody : u.y%3 = (2*sum v)%3 := by dsimp [u,reflectionNumerator]; omega
  have modz : u.z%3 = (2*sum v)%3 := by dsimp [u,reflectionNumerator]; omega
  have hpu : Primitive u := by
    intro p hp h
    by_cases E : p=3
    · subst p
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Vec.x h)
      change (3 : ℤ) ∣ u.x at hz
      omega
    · exact hpr p hp (reflection_away hp E h)
  rw [← oriented_sum_unique ht src h3 u hpu hn']
  by_cases hx : (2*sum v)%3 = 1
  · have H : sum (oriented u) = sum u := by
      change orient u.x + orient u.y + orient u.z = sum u
      simp only [orient,modx,mody,modz,hx,if_true]
      rfl
    rw [H,show sum u=3*sum v from reflection_sum v]
    ring
  · have H : sum (oriented u) = -sum u := by
      change orient u.x + orient u.y + orient u.z = -sum u
      simp only [orient,modx,mody,modz,hx,if_false]
      unfold sum
      ring
    rw [H,show sum u=3*sum v from reflection_sum v]
    ring

set_option maxHeartbeats 4000000 in
private theorem two_signs {n : ℕ} (large : 3000 < n) (h3 : n%3=0)
    (ht : IsTerm n) {a b c : ℕ} (src : (a,b,c)∈reps n)
    (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hpr : Primitive (⟨x,y,z⟩ : Vec ℤ)) (hn : 9*(x^2+y^2+z^2)=(n:ℤ)) : False := by
  let v : Vec ℤ := ⟨x,y,z⟩
  let vx : Vec ℤ := ⟨-x,y,z⟩
  let vy : Vec ℤ := ⟨x,-y,z⟩
  let vz : Vec ℤ := ⟨x,y,-z⟩
  let T := orient (a:ℤ)+orient (b:ℤ)+orient (c:ℤ)
  have C (u : Vec ℤ) (hx : v.x.natAbs=u.x.natAbs) (hy : v.y.natAbs=u.y.natAbs)
      (hz : v.z.natAbs=u.z.natAbs) (S : ¬ (3 : ℤ) ∣ sum u) : T^2 = 9*(sum u)^2 := by
    obtain ⟨hp,he⟩ := abs_transfer hx hy hz hpr
    exact child h3 u hp (by rw [he]; exact hn) S ht src
  have X (H : ¬ (3 : ℤ) ∣ -x+y+z) : T^2 = 9*(-x+y+z)^2 :=
    C vx (by simp [v,vx]) rfl rfl H
  have Y (H : ¬ (3 : ℤ) ∣ x-y+z) : T^2 = 9*(x-y+z)^2 := by
    simpa [sum,vy,sub_eq_add_neg] using C vy rfl (by simp [v,vy]) rfl
      (by simpa [sum,vy,sub_eq_add_neg] using H)
  have Z (H : ¬ (3 : ℤ) ∣ x+y-z) : T^2 = 9*(x+y-z)^2 := by
    simpa [sum,vz,sub_eq_add_neg] using C vz rfl rfl (by simp [v,vz])
      (by simpa [sum,vz,sub_eq_add_neg] using H)
  have different (u w : ℤ) (h : u ≠ w) (h' : u ≠ -w)
      (U : T^2=9*u^2) (W : T^2=9*w^2) : False := by
    have E : u^2=w^2 := by linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp E).elim h h'
  by_cases S : (3 : ℤ) ∣ x+y+z
  · have hnot : ¬ (x%3=0 ∧ y%3=0 ∧ z%3=0) := by
      intro h
      apply hpr 3 (by decide)
      apply (vec_zero_iff _).mpr
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mpr (by omega),
        (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mpr (by omega),
        (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mpr (by omega)⟩
    have ne : ¬ (x=y ∧ y=z) := by
      rintro ⟨rfl,rfl⟩
      have H : (⟨x,x,x⟩ : Vec ℤ) = scale x (⟨1,1,1⟩ : Vec ℤ) := by
        apply Vec.extensional <;> simp [scale]
      rw [H] at hpr
      have e := primitive_line hpr
      rw [← H] at e
      simp [lenSq] at e
      omega
    have P : (x%3≠0 ∧ y%3≠0 ∧ x≠y) ∨ (x%3≠0 ∧ z%3≠0 ∧ x≠z) ∨
        (y%3≠0 ∧ z%3≠0 ∧ y≠z) := by omega
    rcases P with A|A|A
    · exact different _ _ (by omega) (by omega) (X (by omega)) (Y (by omega))
    · exact different _ _ (by omega) (by omega) (X (by omega)) (Z (by omega))
    · exact different _ _ (by omega) (by omega) (Y (by omega)) (Z (by omega))
  · have O : T^2 = 9*(x+y+z)^2 := C v rfl rfl rfl S
    have P : (¬ (3 : ℤ) ∣ -x+y+z) ∨ (¬ (3 : ℤ) ∣ x-y+z) ∨ (¬ (3 : ℤ) ∣ x+y-z) := by omega
    rcases P with A|A|A
    · exact different _ _ (by omega) (by omega) O (X A)
    · exact different _ _ (by omega) (by omega) O (Y A)
    · exact different _ _ (by omega) (by omega) O (Z A)

private theorem normalize_abs (v : Vec ℤ) (hp : Primitive v) :
    let u : Vec ℤ := ⟨|v.x|,|v.y|,|v.z|⟩
    Primitive u ∧ lenSq u = lenSq v := by
  have E (x : ℤ) : x.natAbs = |x|.natAbs := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.natAbs_neg]
  exact abs_transfer (E _) (E _) (E _) hp

set_option maxHeartbeats 4000000 in
private theorem children {n a b c : ℕ} (large : 3000<n) (h3 : n%3=0)
    (ht : IsTerm n) (src : (a,b,c)∈reps n) (w : Vec ℤ) (hpr : Primitive w)
    (hn : 9*lenSq w = (n:ℤ)) : False := by
  have positive (v : Vec ℤ) (hp : Primitive v) (he : 9*lenSq v = (n:ℤ))
      (hx : v.x≠0) (hy : v.y≠0) (hz : v.z≠0) : False := by
    obtain ⟨hp',he'⟩ := normalize_abs v hp
    apply two_signs large h3 ht src |v.x| |v.y| |v.z|
      (abs_pos.mpr hx) (abs_pos.mpr hy) (abs_pos.mpr hz) hp'
    change 9*lenSq (⟨|v.x|,|v.y|,|v.z|⟩ : Vec ℤ) = _
    rwa [he']
  have zeroLast (x y : ℤ) (hp : Primitive (⟨x,y,0⟩ : Vec ℤ))
      (he : 9*(x^2+y^2)=(n:ℤ)) : False := by
    have nonzero (k i j : ℤ) (hx : x=k*i) (hy : y=k*j) (hq : i^2+j^2 ≤ 1) : False := by
      have H : (⟨x,y,0⟩ : Vec ℤ) = scale k (⟨i,j,0⟩ : Vec ℤ) := by
        apply Vec.extensional <;> simp [scale,hx,hy]
      rw [H] at hp
      have e := primitive_line hp
      rw [← H] at e
      simp [lenSq] at e
      omega
    by_cases hx : x=0
    · exact nonzero y 0 1 (by simp [hx]) (by ring) (by decide)
    by_cases hy : y=0
    · exact nonzero x 1 0 (by ring) (by simp [hy]) (by decide)
    have hnot : ¬ ((3:ℤ) ∣ x ∧ (3:ℤ) ∣ y) := by
      rintro ⟨h₁,h₂⟩
      apply hp 3 (by decide)
      exact (vec_zero_iff _).mpr
        ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₂,by rfl⟩
    by_cases hx3 : (3 : ℤ) ∣ x
    · have hy3 : ¬ (3 : ℤ) ∣ y := fun h => hnot ⟨hx3,h⟩
      obtain ⟨hp',he'⟩ := abs_transfer (v := ⟨x,y,0⟩) (u := ⟨-x,y,0⟩) (by simp) rfl rfl hp
      have U := child h3 (⟨x,y,0⟩ : Vec ℤ) hp (by simpa [lenSq] using he)
        (by simp only [sum,add_zero]; omega) ht src
      have V := child h3 (⟨-x,y,0⟩ : Vec ℤ) hp' (by rw [he']; simpa [lenSq] using he)
        (by simp only [sum,add_zero]; omega) ht src
      simp [sum] at U V
      have h : (x+y)^2=(-x+y)^2 := by linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim (by omega) (by omega)
    by_cases hy3 : (3 : ℤ) ∣ y
    · obtain ⟨hp',he'⟩ := abs_transfer (v := ⟨x,y,0⟩) (u := ⟨-x,y,0⟩) (by simp) rfl rfl hp
      have U := child h3 (⟨x,y,0⟩ : Vec ℤ) hp (by simpa [lenSq] using he)
        (by simp only [sum,add_zero]; omega) ht src
      have V := child h3 (⟨-x,y,0⟩ : Vec ℤ) hp' (by rw [he']; simpa [lenSq] using he)
        (by simp only [sum,add_zero]; omega) ht src
      simp [sum] at U V
      have h : (x+y)^2=(-x+y)^2 := by linarith
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim (by omega) (by omega)
    have hs : (3 : ℤ) ∣ x+y ∨ (3 : ℤ) ∣ x+(-y) := by
      rcases (show x%3=1 ∨ x%3=2 by omega) with H|H <;>
        rcases (show y%3=1 ∨ y%3=2 by omega) with J|J <;> omega
    have HL : 5 < x^2+y^2 := by omega
    have finish (X Y : ℤ) (hd : (3 : ℤ) ∣ X+Y)
        (hX : ¬ (3 : ℤ) ∣ X) (hp : Primitive (⟨X,Y,0⟩ : Vec ℤ))
        (e : X^2+Y^2=x^2+y^2) : False := by
      obtain ⟨u,hu,hlen,hx,hy,hz⟩ := reflect_two hd hX hp (by rwa [e])
      exact positive u hu (by rw [hlen,e]; exact he) hx hy hz
    rcases hs with H|H
    · exact finish x y H hx3 hp rfl
    · have hp' := (abs_transfer (v := ⟨x,y,0⟩) (u := ⟨x,-y,0⟩) rfl (by simp) rfl hp).1
      exact finish x (-y) H hx3 hp' (by ring)
  have cyc (v : Vec ℤ) (hp : Primitive v) : Primitive (cycle v) := by
    intro p hp' h
    exact hp p hp' ((cycle_zero_iff _).mp h)
  have lenC (v : Vec ℤ) : lenSq (cycle v) = lenSq v := by unfold cycle lenSq; ring
  obtain ⟨x,y,z⟩ := w
  by_cases hx : x=0
  · subst x
    exact zeroLast y z (cyc _ hpr) (by simpa [lenSq,cycle] using hn)
  by_cases hy : y=0
  · subst y
    exact zeroLast z x (cyc _ (cyc _ hpr)) (by simp [lenSq] at hn ⊢; linarith)
  by_cases hz : z=0
  · subst z
    exact zeroLast x y hpr (by simpa [lenSq] using hn)
  exact positive _ hpr hn hx hy hz

set_option maxHeartbeats 4000000 in
private theorem nine_impossible {n a b c : ℕ} (large : 3000<n) (h3 : n%3=0)
    (ht : IsTerm n) (src : (a,b,c)∈reps n) (h9 : n%9=0) : False := by
  let v : Vec ℤ := ⟨a,b,c⟩
  obtain ⟨hpr,hn⟩ := original src
  change Primitive v at hpr
  change lenSq v = (n:ℤ) at hn
  let u := oriented v
  have hp := oriented_primitive v hpr
  have hl : lenSq u=(n:ℤ) := (oriented_len v).trans hn
  obtain ⟨X,Y,Z⟩ := residues_three h3 v hpr hn
  have rx : u.x%3=1 := mod_orient _ X
  have ry : u.y%3=1 := mod_orient _ Y
  have rz : u.z%3=1 := mod_orient _ Z
  obtain ⟨i,hi⟩ : (3:ℤ) ∣ u.x-1 := by omega
  obtain ⟨j,hj⟩ : (3:ℤ) ∣ u.y-1 := by omega
  obtain ⟨k,hk⟩ : (3:ℤ) ∣ u.z-1 := by omega
  let m := 1+i+j+k
  have hm : sum u=3*m := by unfold sum; dsimp [m]; omega
  have E : (n:ℤ) = 9*(i^2+j^2+k^2)+6*m-3 := by
    rw [← hl]
    have hx : u.x=1+3*i := by omega
    have hy : u.y=1+3*j := by omega
    have hz : u.z=1+3*k := by omega
    unfold lenSq
    rw [hx,hy,hz]
    dsimp [m]
    ring
  have md : (3:ℤ) ∣ 2*m-1 := by omega
  let T : Vec ℤ := ⟨2*m-u.x,2*m-u.y,2*m-u.z⟩
  have hT : reflectionNumerator u = scale 3 T := by
    apply Vec.extensional <;> dsimp [reflectionNumerator,T,scale] <;> omega
  have rt : red 3 T = 0 := by
    apply (vec_zero_iff _).mpr
    have hx : (3 : ℤ) ∣ 2*m-u.x := by omega
    have hy : (3 : ℤ) ∣ 2*m-u.y := by omega
    have hz : (3 : ℤ) ∣ 2*m-u.z := by omega
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz⟩
  obtain ⟨w,hw⟩ := integral_factor rt
  have ha : reflectionNumerator u = scale 9 w := by
    rw [hT,hw]
    apply Vec.extensional <;> dsimp [scale] <;> ring
  have reflect_scale (k : ℤ) (v : Vec ℤ) :
      reflectionNumerator (scale k v) = scale k (reflectionNumerator v) := by
    apply Vec.extensional <;> dsimp [reflectionNumerator,sum,scale] <;> ring
  have hb : reflectionNumerator w = u := by
    have H := congrArg reflectionNumerator ha
    rw [reflection_square,reflect_scale] at H
    apply Vec.extensional
    · have h := congrArg Vec.x H
      dsimp [scale] at h
      omega
    · have h := congrArg Vec.y H
      dsimp [scale] at h
      omega
    · have h := congrArg Vec.z H
      dsimp [scale] at h
      omega
  have hwp : Primitive w := by
    intro p hp' hzero
    apply hp p hp'
    change red p u = 0
    rw [← hb]
    obtain ⟨b,hb⟩ := integral_factor hzero
    rw [hb,reflect_scale,red_scale,Int.cast_natCast,ZMod.natCast_self,scale_zero_left]
  have hwn : 9*lenSq w = (n:ℤ) := by
    have e := reflection_div (k := 9) ha
    rw [hl] at e
    norm_num at e
    omega
  exact children large h3 ht src w hwp hwn

end A223732MultipleThree

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

end A004432PrimeMass

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

end A004432Spacing

namespace A004432DetComparison

open Real
/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

end A004432DetComparison

namespace A223732MultipleThree

open Finset Real A004432PrimeMass

private def NormConditions (n : ℕ) : Prop :=
  ∀ p : ℕ, Split n p → ∃ d k s : ℕ, 0 < d ∧ d ∣ 24 ∧ 0 < k ∧ s^2+n*k^2=d*p

private theorem split_lower {n : ℕ} (H : NormConditions n) {p : ℕ} (hp : Split n p) :
    n ≤ 24*p := by
  obtain ⟨d,k,s,_,hd,hk,he⟩ := H p hp
  have E := Nat.pow_le_pow_left (show 1 ≤ k by omega) 2
  have B := Nat.mul_le_mul_left n E
  have C := Nat.mul_le_mul_right p (Nat.le_of_dvd (by decide : 0 < 24) hd)
  norm_num at B
  omega

private def coefficients : Finset ℕ := {1,2,3,4,6,8,12,24}

private theorem coefficients_mem (d : ℕ) (hd0 : 0 < d) (hd : d ∣ 24) :
    d ∈ coefficients := by
  have E : ∀ i : Fin 25, (0 < i.val) → (i.val ∣ 24) → i.val ∈ coefficients := by
    decide +kernel
  exact E ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd0 hd

set_option maxHeartbeats 4000000 in
open Classical in
/-- Count each splitting prime by an integral point of a bounded rectangle. -/
private theorem count_split {n : ℕ} (hn : 0 < n) (H : NormConditions n) (X : ℕ) :
    let P := (Icc 0 X).filter (Split n)
    (P.card : ℝ) ≤ (120/Real.sqrt n)*X := by
  classical
  intro P
  by_cases hX : X = 0
  · have hP : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have ⟨hm,hp⟩ := Finset.mem_filter.mp hp
      have := (Finset.mem_Icc.mp hm).2
      have := hp.2.1
      omega
    simp [hP,hX]
  have hX0 : 0 < X := Nat.pos_of_ne_zero hX
  have data (i : ↥P) := H i.val (Finset.mem_filter.mp i.property).2
  choose d k s hd0 hdD hk0 he using data
  let K (e : ℕ) := Nat.sqrt (e*X/n)
  let S (e : ℕ) := Nat.sqrt (e*X) + 1
  have rect (i : ↥P) : k i ≤ K (d i) ∧ s i < S (d i) := by
    have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1).2
    have h := Nat.mul_le_mul_left (d i) hi
    have h₁ : k i ^ 2 * n ≤ d i*X := by
      rw [mul_comm]
      have := he i
      omega
    have h₂ : s i ^ 2 ≤ d i*X := by
      have := he i
      omega
    exact ⟨Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hn).mpr h₁),
      Nat.lt_succ_of_le (Nat.le_sqrt'.mpr h₂)⟩
  let T (e : ↥coefficients) := Fin (K e.val) × Fin (S e.val)
  let f (i : ↥P) : Σ e : ↥coefficients, T e :=
    ⟨⟨d i, coefficients_mem _ (hd0 i) (hdD i)⟩,
      ⟨⟨k i-1, by
          change k i-1 < K (d i)
          have := hk0 i
          have := (rect i).1
          omega⟩, ⟨s i,(rect i).2⟩⟩⟩
  have hfin : Function.Injective f := by
    intro i j h
    have Hd := congrArg (fun t : Σ e : ↥coefficients, T e => t.1.val) h
    have Hk := congrArg (fun t : Σ e : ↥coefficients, T e => t.2.1.val) h
    have Hs := congrArg (fun t : Σ e : ↥coefficients, T e => t.2.2.val) h
    dsimp [f] at Hd Hk Hs
    have kE : k i=k j := by have := hk0 i; have := hk0 j; omega
    have eq := he i
    rw [Hd,kE,Hs,he j] at eq
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (hd0 j) eq.symm)
  have hc := Fintype.card_le_of_injective f hfin
  rw [Fintype.card_coe,Fintype.card_sigma] at hc
  simp only [T,Fintype.card_prod,Fintype.card_fin] at hc
  have hcr : (P.card : ℝ) ≤ ∑ j : ↥coefficients, (K j.val:ℝ)*(S j.val:ℝ) := by
    exact_mod_cast hc
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsN := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have rectBound (j : ↥coefficients) :
      (K j.val:ℝ)*(S j.val:ℝ) ≤ 2*(j.val:ℝ)*X/Real.sqrt n := by
    have hj0 : 0 < j.val := by
      have := j.property
      simp [coefficients] at this
      omega
    have hsD := Real.sq_sqrt (show (0:ℝ) ≤ (j.val:ℝ)*X by positivity)
    have hK0 : (K j.val)^2*n ≤ j.val*X :=
      (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le' _)
    have hKR : (K j.val:ℝ)^2*(n:ℝ) ≤ (j.val:ℝ)*X := by exact_mod_cast hK0
    have hK : (K j.val:ℝ) ≤ Real.sqrt ((j.val:ℝ)*X)/Real.sqrt n := by
      rw [le_div_iff₀ hs0]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rwa [mul_pow,hsN,hsD]
    have hS0 : ((Nat.sqrt (j.val*X) : ℕ) : ℝ)^2 ≤ (j.val:ℝ)*X := by
      exact_mod_cast (Nat.sqrt_le' (j.val*X))
    have hS : (S j.val:ℝ) ≤ Real.sqrt ((j.val:ℝ)*X)+1 := by
      have e : ((Nat.sqrt (j.val*X) : ℕ) : ℝ) ≤ Real.sqrt ((j.val:ℝ)*X) :=
        Real.le_sqrt_of_sq_le hS0
      simpa only [S,Nat.cast_add,Nat.cast_one,add_comm] using add_le_add_right e 1
    have hD1 : (1:ℝ) ≤ (j.val:ℝ)*X := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos hj0 hX0))
    have hD := (Real.sqrt_le_self_iff).mpr (Or.inr hD1)
    calc
      _ ≤ (Real.sqrt ((j.val:ℝ)*X)/Real.sqrt n)*(Real.sqrt ((j.val:ℝ)*X)+1) :=
        mul_le_mul hK hS (by positivity) (by positivity)
      _ = (Real.sqrt ((j.val:ℝ)*X)^2+Real.sqrt ((j.val:ℝ)*X))/Real.sqrt n := by ring
      _ = ((j.val:ℝ)*X+Real.sqrt ((j.val:ℝ)*X))/Real.sqrt n := by rw [hsD]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hs0.le
  have csumNat : (∑ j : ↥coefficients, j.val) = 60 := by decide +kernel
  have csum : (∑ j : ↥coefficients, (j.val:ℝ)) = 60 := by exact_mod_cast csumNat
  calc
    _ ≤ ∑ j : ↥coefficients, (K j.val:ℝ)*(S j.val:ℝ) := hcr
    _ ≤ ∑ j : ↥coefficients, 2*(j.val:ℝ)*X/Real.sqrt n := sum_le_sum fun j _ => rectBound j
    _ = _ := by
      rw [← Finset.sum_div,← Finset.sum_mul,← Finset.mul_sum,csum]
      ring

set_option maxHeartbeats 4000000 in
private theorem split_weight_le {n : ℕ} (hn : 0<n) (H : NormConditions n)
    {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b) :
    splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ (120/Real.sqrt n)*(log a+(log b^2-log a^2)/2) := by
  classical
  have ha0 := (exp_pos 1).trans_le ha
  have hnonneg : ∀ p, 0 ≤ splitIndicator n p := by
    intro p
    unfold splitIndicator
    split_ifs <;> norm_num
  have count (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∑ k ∈ Icc 0 ⌊t⌋₊, splitIndicator n k ≤ 0 + (120/Real.sqrt n)*t := by
    have M := count_split hn H ⌊t⌋₊
    have hle := Nat.floor_le (ha0.trans_le ht.1).le
    rw [zero_add]
    calc
      _ = (((Icc 0 ⌊t⌋₊).filter (Split n)).card : ℝ) := by
        simp [splitIndicator,Finset.sum_boole]
      _ ≤ (120/Real.sqrt n)*(⌊t⌋₊:ℕ) := M
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have E := A004432Spacing.affine_weight_bound _ hnonneg ha hab count
  simpa only [zero_mul,zero_add,splitInterval,weight] using E

set_option maxHeartbeats 4000000 in
private theorem large_impossible {n : ℕ} (hn : 2^30 ≤ n) (H : NormConditions n) : False := by
  let q := 4*n
  let t := log (q:ℝ)
  let μ := 120/Real.sqrt n
  have hn0 : 0<n := by omega
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq0 : 0<q := hn0.trans_le hnq
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right hq0 (by decide)
  have h2q : 2 ≤ q^4 := by omega
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have ht : 22 ≤ t := by
    have hq' : (2:ℝ)^32 ≤ q := by exact_mod_cast (show 2^32 ≤ q by dsimp [q]; omega)
    have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^32) hq'
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    dsimp [t]
    linarith [Real.log_two_gt_d9]
  let s := Real.sqrt (n:ℝ)
  have hs : (32768:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 32768^2 ≤ n by omega))
  have hs0 : 0 < s := by linarith
  let u := s/32768
  have hu : 0 < u := by dsimp [u]; positivity
  have hSsq : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hu0 : 1 ≤ u := by dsimp [u]; linarith
  have hqreal : (q:ℝ) = (2:ℝ)^32*u^2 := by
    dsimp [q,u]
    push_cast
    rw [← hSsq]
    ring
  have htE : t = 32*log 2 + 2*log u := by
    unfold t
    rw [hqreal,Real.log_mul (by positivity) (pow_ne_zero _ hu.ne'),Real.log_pow,Real.log_pow]
    norm_num
  have htU : t ≤ 23*u := by
    linarith [Real.log_le_sub_one_of_pos hu,Real.log_two_lt_d9]
  have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
  have hμt : μ*t ≤ 3/32 := by
    change (120/s)*t ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hs0]
    have h := mul_le_mul_of_nonneg_left htU (by norm_num : (0:ℝ) ≤ 120)
    dsimp [u] at h
    linarith
  have hμ : μ ≤ 1/100 := by
    change 120/s ≤ _
    rw [div_le_iff₀ hs0]
    linarith
  have heR : exp 1 ≤ ((q^4:ℕ):ℝ) := by
    have hl : (3:ℝ) ≤ (q^4:ℕ) := by exact_mod_cast (show 3 ≤ q^4 by omega)
    exact Real.exp_one_lt_three.le.trans hl
  have heQ : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS0 := split_weight_le hn0 H heR heQ
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS0
  norm_num only [Nat.cast_ofNat] at hS0
  have hS : splitInterval n (q^4) (q^5) ≤ (3/32)*(4+(9/2)*t) := by
    have H₀ := mul_le_mul_of_nonneg_right hμt (show 0 ≤ 4+(9/2)*t by linarith)
    refine hS0.trans ?_
    change μ*(4*t+((5*t)^2-(4*t)^2)/2) ≤ _
    calc
      _ = (μ*t)*(4+(9/2)*t) := by ring
      _ ≤ _ := H₀
  have hA := (A004432Det.Primes.lemmaTwoA (q^5) (h2q.trans hq45)).1
  have hB := (A004432Det.Primes.lemmaTwoA (q^4) h2q).2
  change log ((q^5:ℕ):ℝ)-7/3 < total (q^5) at hA
  change total (q^4) < log ((q^4:ℕ):ℝ)+3/2 at hB
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra hb
    have he := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q hb
    rw [interval_total_eq hq45] at he
    linarith
  let y := log (R:ℝ)
  let I := inertMass n R
  let S := splitInterval n 3 R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hy : 4*t ≤ y := by
    have hl : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
    have he := Real.log_le_log (by positivity : (0:ℝ)<(q^4:ℕ)) hl
    rw [hlogpow] at he
    exact_mod_cast he
  have hyU : y ≤ 5*t := by
    have he := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by exact_mod_cast hRhi)
    rw [hlogpow] at he
    exact_mod_cast he
  have hR3 : (3:ℝ) ≤ R := by exact_mod_cast (show 3 ≤ R by omega)
  have hSw := split_weight_le hn0 H Real.exp_one_lt_three.le hR3
  rw [Nat.floor_natCast,show ⌊(3:ℝ)⌋₊=3 by norm_num] at hSw
  change S ≤ μ*(log 3+(y^2-log 3^2)/2) at hSw
  have hQuad : y^2 ≤ t*(9*y-20*t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hyU)]
  have hSB : μ*y^2 ≤ (3/32)*(9*y-20*t) := by
    calc
      _ ≤ μ*(t*(9*y-20*t)) := mul_le_mul_of_nonneg_left hQuad hμ0
      _ = (μ*t)*(9*y-20*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hμt (by linarith)
  have h3b := mul_le_mul hμ (show log 3 ≤ 2 by linarith [Real.log_three_lt_d9])
    (Real.log_nonneg (by norm_num)) (by norm_num : (0:ℝ) ≤ 1/100)
  have hS' : S ≤ 1+(3/64)*(9*y-20*t) := by
    nlinarith only [hSw,hSB,h3b,mul_nonneg hμ0 (sq_nonneg (log 3))]
  have hcoverage : total R ≤ I+S+(log n/4+1) :=
    total_le hn0 (fun p hp => by have := split_lower H hp; omega)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log (by positivity) (by exact_mod_cast hnq)
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  change y-7/3 < total R ∧ total R < y+3/2 at hpR
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := A004432DetComparison.determinant_errors
    (show (1024:ℝ) ≤ R by exact_mod_cast hRlow) hwidth
    ((inert_le_total n R).trans hpR.2.le)
  have hd := A004432Det.inert_weight_bound (by omega : 8192 ≤ n) hRp hRi hRlo hRhi
  have hmass : A004432Det.Iinert (4*n) R = I := by
    change inertMass ((4*n)/4) R = inertMass n R
    rw [show (4*n)/4=n by omega]
  rw [hmass] at hd
  change I-I/(2*((R/12:ℕ):ℝ))-79/18 ≤
      9/16*y+25/96*t+25/24*Real.log 2+6*y/R at hd
  linarith [hpR.1,Real.log_two_lt_d9]

end A223732MultipleThree

namespace A223732Sieve

/- The periodic residue masks and block argument are from oeis-a004432. -/
def HasSmallSplit (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 24*p < n ∧
    ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

set_option maxHeartbeats 4000000 in
/-- Bit r is clear precisely on the negatives of nonzero squares modulo p. -/
private def rows : List SieveRow :=
  [⟨3,16,3⟩, ⟨5,15,13⟩, ⟨7,15,23⟩,
   ⟨11,14,571⟩, ⟨13,14,2533⟩, ⟨17,13,23785⟩,
   ⟨19,13,199411⟩, ⟨23,13,340831⟩, ⟨29,13,204397837⟩,
   ⟨31,13,303908791⟩, ⟨37,12,41370444133⟩, ⟨41,12,328519579849⟩,
   ⟨43,12,3678700564051⟩, ⟨47,12,4626135339999⟩, ⟨53,12,3697175711994157⟩,
   ⟨59,12,156326468341437115⟩, ⟨61,12,642916798280633797⟩, ⟨67,11,61808106872519771731⟩,
   ⟨71,11,20052041432995567487⟩, ⟨73,11,384875580742593342625⟩, ⟨79,11,89932533647391829339959⟩,
   ⟨83,11,2911111237809585785085595⟩, ⟨89,11,92163013807473543562719433⟩, ⟨97,11,6380052750319376475725948065⟩,
   ⟨101,11,984868415575749434490170416525⟩, ⟨103,11,1760368345969468176824550810519⟩, ⟨107,11,50079290986288516948354744811035⟩,
   ⟨109,11,176014145500707040523653282164037⟩, ⟨113,11,1797644397492755318821822240789609⟩, ⟨127,11,30790515292689894969866990722818747159⟩,
   ⟨131,10,736595995152387833549853625256200223419⟩, ⟨137,10,30179077125861480759279369339831925617769⟩, ⟨139,10,264983527547230301571683161851591864167155⟩,
   ⟨149,10,271771707175801987860979625893642796133580045⟩]

set_option maxHeartbeats 4000000 in
private def Valid (d : SieveRow) : Prop :=
  d.p.Prime ∧ 2 < d.p ∧ 24*d.p < 4096 ∧ 131072 + d.p ≤ d.p*2^d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val^2 + r.val) % d.p = 0

set_option maxHeartbeats 4000000 in
private instance (d : SieveRow) : Decidable (Valid d) := by unfold Valid; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 4000000 in
private abbrev rows_cert : rows.all (fun d => decide (Valid d)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private abbrev row_valid (d : SieveRow) (hd : d ∈ rows) : Valid d :=
  of_decide_eq_true ((List.all_eq_true.mp rows_cert) d hd)

set_option maxHeartbeats 4000000 in
private abbrev split_of_bit {n : ℕ} {d : SieveRow} (h : Valid d)
    (hlt : 24*d.p < n) (hbit : d.mask.testBit (n % d.p) = false) : HasSmallSplit n := by
  obtain ⟨hp,ho,_,_,hr⟩ := h
  obtain ⟨t,ht,he⟩ := hr ⟨n % d.p,Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨d.p,hp,ho,hlt,(t.val : ZMod d.p),?_,?_⟩
  · intro hz
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  · have hz : ((t.val^2 + n % d.p : ℕ) : ZMod d.p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa using hz
set_option maxHeartbeats 4000000 in
private def hit (n : ℕ) (d : SieveRow) : Bool :=
  decide (24*d.p < n) && !(d.mask.testBit (n % d.p))


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem low_cert (b : Fin 16) :
    ∀ k : Fin 70, rows.any (hit (3001 + b.val*70 + k.val)) = true := by
  fin_cases b <;> decide +kernel

private theorem low_coverage {n : ℕ} (hl : 3000<n) (hu : n < 4096) : HasSmallSplit n := by
  let j := n-3001
  have E : 3001 + j/70*70 + j%70 = n := by dsimp [j]; omega
  have b := low_cert ⟨j/70,by dsimp [j]; omega⟩ ⟨j%70, by omega⟩
  change rows.any (hit (3001+j/70*70+j%70)) = true at b
  rw [E] at b
  obtain ⟨d,hd,hb⟩ := List.any_eq_true.mp b
  have h : 24*d.p<n ∧ d.mask.testBit (n%d.p) = false := by simpa [hit] using hb
  exact split_of_bit (row_valid d hd) h.1 h.2


set_option maxHeartbeats 4000000 in
/-- Repeat a p-bit pattern by doubling. Retaining a bit is sufficient for
the sieve soundness argument. -/
private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let old := tile p mask k
    old ||| (old <<< (p*2^k))

set_option maxHeartbeats 4000000 in
private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p*2^k)
    (hbit : mask.testBit (i%p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile,Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p*2^k
    have he : p*2^(k+1) = t+t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i-t)%p = i%p := by
        calc
          _ = ((i-t)+p*2^k)%p := by simp [Nat.add_mod]
          _ = i%p := congrArg (fun a => a%p) (Nat.sub_add_cancel hle)
      have hx := ih (i-t) (by change i-t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

set_option maxHeartbeats 4000000 in
private def filterBlock (base : ℕ) : List SieveRow → ℕ → ℕ
  | [], bits => bits
  | d::tail, bits =>
    if bits = 0 then 0 else
      filterBlock base tail (bits &&& (tile d.p d.mask d.depth >>> (base%d.p)))

set_option maxHeartbeats 4000000 in
private abbrev block_keeps (base k : ℕ) (hb : 4096 ≤ base) (hk : k < 131072)
    (hn : ¬HasSmallSplit (base+k)) :
    ∀ ds : List SieveRow, (∀ d ∈ ds, Valid d) → ∀ bits : ℕ, bits.testBit k = true →
      (filterBlock base ds bits).testBit k = true := by
  intro ds
  induction ds with
  | nil => intro _ bits h; exact h
  | cons d ds ih =>
    intro hv bits hbits
    have hd := hv d (by simp)
    have hsize := hd.2.2.1
    have hwidth := hd.2.2.2.1
    have hmask : d.mask.testBit ((base+k)%d.p) = true := by
      cases he : d.mask.testBit ((base+k)%d.p) with
      | false => exact (hn (split_of_bit hd (by omega) he)).elim
      | true => rfl
    have hmod : (base%d.p+k)%d.p = (base+k)%d.p := by simp [Nat.add_mod]
    have hlt := Nat.mod_lt base hd.1.pos
    have htile := tile_keeps d.p d.mask d.depth (base%d.p + k) (by omega) (by simpa only [hmod] using hmask)
    have hne : bits ≠ 0 := by rintro rfl; simpa using hbits
    rw [filterBlock, if_neg hne]
    apply ih (fun r hr => hv r (by simp [hr]))
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, hbits, htile, Bool.true_and]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem high_cert (b : Fin 128) :
    ∀ k : Fin 64,
      filterBlock (4096 + (b.val*64+k.val)*131072) rows (2^131072-1) = 0 := by
  fin_cases b <;> decide +kernel

private theorem high_coverage {n : ℕ} (hl : 4096 ≤ n) (hu : n < 2^30) : HasSmallSplit n := by
  by_contra hn
  let j := (n-4096)/131072
  let k := (n-4096)%131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hn' : 4096 + j*131072 + k = n := by dsimp [j,k]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  have he := high_cert ⟨j/64,by omega⟩ ⟨j%64,Nat.mod_lt _ (by decide)⟩
  change filterBlock (4096+(j/64*64+j%64)*131072) rows (2^131072-1) = 0 at he
  rw [show j/64*64+j%64=j by omega] at he
  have hb := block_keeps (4096+j*131072) k (by omega) hk (by rwa [hn']) rows row_valid
    (2^131072-1) (by simp [hk])
  simp [he] at hb

theorem coverage {n : ℕ} (hl : 3000<n) (hu : n < 2^30) : HasSmallSplit n := by
  by_cases h : n < 4096
  · exact low_coverage hl h
  · exact high_coverage (by omega) hu

end A223732Sieve

/-- The excluded range for multiples of three. -/
theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R2.H1 := by
  intro n hn h3 _ ht
  obtain ⟨⟨a,b,c⟩,h⟩ := Set.encard_eq_one.mp ht.2
  have src : (a,b,c)∈OMA.S_oeis_a223732.reps n := by rw [h]; exact Set.mem_singleton _
  by_cases h9 : n%9=0
  · exact A223732MultipleThree.nine_impossible hn h3 ht src h9
  have H : A223732MultipleThree.NormConditions n := by
    rintro p ⟨hp,hp2,t,ht0,htn⟩
    exact A223732MultipleThree.split_norm ht src h3 h9 hp hp2 t ht0 htn
  by_cases hlarge : 2^30 ≤ n
  · exact A223732MultipleThree.large_impossible hlarge H
  · obtain ⟨p,hp,hp2,hlt,t,ht0,htn⟩ :=
      A223732Sieve.coverage hn (lt_of_not_ge hlarge)
    exact (not_le_of_gt hlt) (A223732MultipleThree.split_lower H ⟨hp,hp2,t,ht0,htn⟩)
