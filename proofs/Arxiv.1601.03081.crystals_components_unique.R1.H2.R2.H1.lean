import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2
import Mathlib

/-!
For the unique crystal components conjecture in Abrate, Barbero, Cerruti and Murru,
arXiv:1601.03081. The squarefree part of the shifted product determines the sorted
components. For any fixed n we bound their multiplicity and recover the parameter
from a divisor of n+1. We also classify crystals with three prime factors in their
half-successor and certify two specific decompositions beyond 10^32.
-/
-- Credit: @Cameron-Lyons

/- Integral parameter bounds for sorted crystal components. -/

namespace CrystalClasses

open Arxiv.«1601.03081»

-- uses note #1071933
/-- Guria's partner-divisor identity, obtained by subtracting a multiple of b+1. -/
private lemma partner_dvd {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    b+1 ∣ (a-1)^2 := by
  obtain ⟨_,ha,_,_,q,hq⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have he : ((a:ℤ)+b)^2 = ((a+1)*(b+1))*q := by exact_mod_cast hq
  apply Int.natCast_dvd_natCast.mp
  push_cast [Nat.cast_sub (show 1 ≤ a by omega)]
  refine ⟨((a:ℤ)+1)*q - 2*(a+b) + b+1, ?_⟩
  linear_combination he

theorem parameter_bounds {n a b : ℕ} (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    let w := (a+b)^2 / ((a+1)*(b+1))
    0 < w ∧ w ≤ a ∧ w^2 ≤ n := by
  let w := (a+b)^2 / ((a+1)*(b+1))
  change 0 < w ∧ w ≤ a ∧ w^2 ≤ n
  obtain ⟨_,ha,_,hn,hd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hq : w * ((a+1)*(b+1)) = (a+b)^2 := Nat.div_mul_cancel hd
  have hpos : 0 < w := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hsum : 0 < (a+b)^2 := by positivity
    rw [hz, zero_mul] at hq
    exact hsum.ne' hq.symm
  have hb₁ := Nat.le_of_dvd (pow_pos (by omega : 0 < a-1) 2) (partner_dvd h)
  have hb₂ := Nat.pow_le_pow_left (show a-1 ≤ a by omega) 2
  have hb : b ≤ a^2 := by omega
  have hstrict : (a+b)^2 < (a+1) * ((a+1)*(b+1)) := by
    nlinarith [Nat.mul_le_mul_left b hb]
  have hwa : w ≤ a := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 hstrict)
  exact ⟨hpos, hwa, by rw [pow_two, hn]; exact Nat.mul_le_mul hwa (hwa.trans hab)⟩

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

end CrystalClasses

namespace CrystalClasses

theorem squarefree_factor_of_square {d u x m : ℕ} (hd : Squarefree d)
    (hu : 0 < u) (hs : x ^ 2 = (d * u ^ 2) * m) : ∃ R : ℕ, m = d * R ^ 2 := by
  have hu2 : u ^ 2 ∣ x ^ 2 := ⟨d*m, by rw [hs]; ring⟩
  obtain ⟨y, rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hu2
  have hy : y ^ 2 = d * m := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) (by
    calc
      u ^ 2 * y ^ 2 = (u * y) ^ 2 := (mul_pow _ _ _).symm
      _ = (d * u ^ 2) * m := hs
      _ = u ^ 2 * (d * m) := by ring)
  obtain ⟨R, rfl⟩ := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (show d ∣ y ^ 2 from ⟨m,hy⟩)
  refine ⟨R, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) ?_⟩
  calc
    d*m = (d*R)^2 := hy.symm
    _ = d*(d*R^2) := by ring

end CrystalClasses

namespace CrystalClasses

/-- The interval from 4(n+1) through 4(n+1)+sqrt(n) contains at most
one square times a fixed positive d. Zero is a permissible offset. -/
theorem square_spacing {n d w v r s : ℕ} (hd : 0 < d)
    (hw : w ^ 2 ≤ n) (hv : v ^ 2 ≤ n)
    (hr : w + 4*(n+1) = d*r^2) (hs : v + 4*(n+1) = d*s^2) : w = v := by
  have go {w v r s : ℕ} (hw : w^2 ≤ n) (hr : w+4*(n+1) = d*r^2)
      (hs : v+4*(n+1) = d*s^2) (h : v < w) : False := by
    have hsr : s < r := by
      by_contra! hh
      have hpow := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hh 2)
      omega
    have hlarge : w < d*s := by
      by_contra! hh
      have sq := Nat.pow_le_pow_left hh 2
      have aux : d*s^2 ≤ (d*s)^2 := calc
        _ ≤ d*(d*s^2) := Nat.le_mul_of_pos_left _ hd
        _ = _ := by ring
      omega
    have gap := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show s+1 ≤ r by omega) 2)
    have he : d*(s+1)^2 = d*s^2 + 2*(d*s) + d := by ring
    omega
  rcases lt_trichotomy w v with h | h | h
  · exact (go hv hs hr h).elim
  · exact h
  · exact (go hw hr hs h).elim

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

theorem parameter_decomposition {w : ℕ} (hw : 0 < w) :
    ∃ d u : ℕ, Squarefree d ∧ 0 < u ∧ w = d*u^2 := by
  obtain ⟨d, u, _, hu, he, hd⟩ := Nat.sq_mul_squarefree_of_pos hw
  exact ⟨d, u, hd, hu, by rw [← he, mul_comm]⟩

theorem parameter_class_data {n a b w d u : ℕ} (h : IsCrystalWithComponents n a b)
    (hab : a ≤ b) (hw : w = (a+b)^2 / ((a+1)*(b+1))) (hd : Squarefree d)
    (hwdu : w = d*u^2) : (∃ r : ℕ, w+4*(n+1) = d*r^2) ∧ d ∣ 4*(n+1) := by
  obtain ⟨hwp, hwa, _⟩ := parameter_bounds h hab
  rw [← hw] at hwp hwa
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp [hwdu] at hwp)
  obtain ⟨_,_,_,hn,hdiv⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hq : w * ((a+1)*(b+1)) = (a+b)^2 := hw.symm ▸ Nat.div_mul_cancel hdiv
  have hs : w ≤ 2*(a+b) := by omega
  have he : (2*(a+b)-w)^2 = w * (w+4*(n+1)) := by
    zify [hs] at hq hn ⊢
    rw [hn]
    linear_combination -4*hq
  have hm := squarefree_factor_of_square hd hu (he.trans (by rw [← hwdu]))
  obtain ⟨r, hr⟩ := hm
  exact ⟨⟨r, hr⟩, (Nat.dvd_add_right (show d ∣ w from ⟨u^2, hwdu⟩)).mp ⟨r^2, hr⟩⟩

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

/-- For fixed n the squarefree part of the crystal parameter determines even
the sorted components themselves. -/
theorem same_class_components {n a b c e d u v : ℕ}
    (h : IsCrystalWithComponents n a b) (h' : IsCrystalWithComponents n c e)
    (hab : a ≤ b) (hce : c ≤ e) (hd : Squarefree d)
    (hu : (a+b)^2 / ((a+1)*(b+1)) = d*u^2)
    (hv : (c+e)^2 / ((c+1)*(e+1)) = d*v^2) : a=c ∧ b=e := by
  let w := (a+b)^2 / ((a+1)*(b+1))
  let z := (c+e)^2 / ((c+1)*(e+1))
  obtain ⟨r, hr⟩ := (parameter_class_data h hab rfl hd hu).1
  obtain ⟨s, hs⟩ := (parameter_class_data h' hce rfl hd hv).1
  have same : w = z := square_spacing (Nat.pos_of_ne_zero hd.ne_zero)
    (parameter_bounds h hab).2.2 (parameter_bounds h' hce).2.2 hr hs
  obtain ⟨_, _, _, hn, hdiv⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  obtain ⟨_, _, _, hn', hdiv'⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h'
  have hw : (a+b)^2 = w*((a+1)*(b+1)) := (Nat.div_mul_cancel hdiv).symm
  have hz : (c+e)^2 = z*((c+1)*(e+1)) := (Nat.div_mul_cancel hdiv').symm
  have pairs := OMA.R_Arxiv_1601_03081_crystals_components_unique_R1.crystal_same_parameter
    hn hn' hw (same.symm ▸ hz)
  have ac : a=c ∨ a=e := by
    have hmem : a ∈ ({c,e} : Finset ℕ) := pairs ▸ Finset.mem_insert_self _ _
    simpa using hmem
  have ca : c=a ∨ c=b := by
    have hmem : c ∈ ({a,b} : Finset ℕ) := pairs.symm ▸ Finset.mem_insert_self _ _
    simpa using hmem
  have eq : a=c := by omega
  subst c
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0<a) (hn.symm.trans hn')⟩

/-- The square of a single integer detects equality of two component pairs
without separately finding their parameters or squarefree parts. -/
theorem recover_shifted {n a b c e t : ℕ}
    (h : IsCrystalWithComponents n a b) (h' : IsCrystalWithComponents n c e)
    (hab : a ≤ b) (hce : c ≤ e)
    (ht : ((a+1)*(b+1))*((c+1)*(e+1)) = t^2) : a=c ∧ b=e := by
  obtain ⟨d,u,hd,hu,hD⟩ := parameter_decomposition
    (show 0 < (a+1)*(b+1) by positivity)
  obtain ⟨v,hE⟩ := squarefree_factor_of_square hd hu (ht.symm.trans (by rw [hD]))
  have hv : 0 < v := by by_contra! h0; simp [show v=0 by omega] at hE
  have lift {x y m : ℕ} (q : IsCrystalWithComponents n x y)
      (hm : 0 < m) (he : (x+1)*(y+1)=d*m^2) :
      ∃ j, (x+y)^2 / ((x+1)*(y+1))=d*j^2 := by
    have dv := ((isCrystalWithComponents_iff_sum_sq_dvd ..).mp q).2.2.2.2
    apply squarefree_factor_of_square hd hm (x := x+y)
    rw [← he, Nat.mul_div_cancel' dv]
  obtain ⟨j,hj⟩ := lift h hu hD
  obtain ⟨l,hl⟩ := lift h' hv hE
  exact same_class_components h h' hab hce hd hj hl

end CrystalClasses

namespace CrystalClasses

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081» ArithmeticFunction
open scoped ArithmeticFunction.Omega

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081» ArithmeticFunction
open scoped ArithmeticFunction.Omega

end CrystalClasses
namespace CrystalClasses

end CrystalClasses
namespace CrystalClasses

open Arxiv.«1601.03081» ArithmeticFunction
open scoped ArithmeticFunction.Omega

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

end CrystalClasses

namespace CrystalClasses

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

end CrystalClasses

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2.H1 := by
  rintro n a b c e h h' hab hce ⟨t,ht⟩
  exact CrystalClasses.recover_shifted h h' hab hce ht
