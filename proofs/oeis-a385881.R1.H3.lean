import OMAReductions.R_oeis_a385881_R1

import Mathlib

/-!
# Rational rank lower bounds for all published terms from 43 to 99

Every nonzero lower bound below has rational coordinates on y²=x³−nx−n.
A prime where the monic quartic for halving a point has no root proves that
point is nonzero modulo doubling. For a pair we check both points and their
sum. The absence of rational 2-torsion promotes independence modulo doubling
to integral linear independence.

The abstract rank-one and rank-two descent arguments and the monic quartic
test are adapted from @brennanmceachran's Apache-2.0 reduction for the
different plus family, reductions/oeis-a386928.R1.lean (upstream 2f2c4a55).
All coordinates, obstructions, and the no-rational-2-torsion proof below
are for the minus family.
-/

namespace OMA.A385881Rank
open OMA.S_oeis_a385881
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

private theorem noRatRoot (n : ℕ) (hn : 9 ≤ n) (x : ℚ) :
    x^3 - (n : ℚ)*x - n ≠ 0 := by
  intro hx
  let f : ℤ[X] := X^3 - C (n : ℤ)*X - C (n : ℤ)
  have hm : f.Monic := by unfold f; monicity!
  have he : aeval x f = 0 := by simpa [f] using hx
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic hm he
  subst x
  have hroot : z^3 - (n : ℤ)*z - n = 0 := by
    change (z : ℚ)^3 - (n : ℚ)*(z : ℚ) - (n : ℚ) = 0 at hx
    exact_mod_cast hx
  have unit : (z+1)*(z^2-z+1-(n : ℤ)) = 1 := by linear_combination hroot
  rcases Int.eq_one_or_neg_one_of_mul_eq_one unit with h | h
  · have : z = 0 := by omega
    subst z
    simp at hroot
    omega
  · have : z = -2 := by omega
    subst z
    have hn' : (9 : ℤ) ≤ n := by exact_mod_cast hn
    linarith

private theorem double_eq_zero (n : ℕ) (hn : 9 ≤ n) (P : (curve n).Point)
    (h : P+P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hp =>
    by_cases hy : y = (curve n).negY x y
    · change y = -y-0*x-0 at hy
      have he := ((curve n).equation_iff x y).mp hp.1
      change y^2+0*x*y+0*y=x^3+0*x^2+(-(n:ℚ))*x+(-(n:ℚ)) at he
      have hzero : y = 0 := by linarith
      rw [hzero] at he
      exact (noRatRoot n hn x (by linarith only [he])).elim
    · rw [add_self_of_Y_ne hy] at h
      contradiction

theorem noRatQuartic (a b c e : ℤ) (p : ℕ)
    (cert : ∀ u : ZMod p, u^4 + (a : ZMod p)*u^3 + (b : ZMod p)*u^2 + (c : ZMod p)*u + (e : ZMod p) ≠ 0) (x : ℚ) :
    x^4 + (a : ℚ)*x^3 + (b : ℚ)*x^2 + (c : ℚ)*x + (e : ℚ) ≠ 0 := by
  intro h
  let f : ℤ[X] := X^4 + C a*X^3 + C b*X^2 + C c*X + C e
  have hm : f.Monic := by unfold f; monicity!
  have he : aeval x f = 0 := by simpa [f] using h
  obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hm he
  subst x
  change (z : ℚ)^4 + (a : ℚ)*(z : ℚ)^3 + (b : ℚ)*(z : ℚ)^2 + (c : ℚ)*(z : ℚ) + (e : ℚ) = 0 at h
  have hi : z^4 + a*z^3 + b*z^2 + c*z + e = 0 := by
    exact_mod_cast h
  exact cert z (by simpa using congrArg (fun k : ℤ => (k : ZMod p)) hi)

private theorem noHalf (n : ℕ) (a d : ℤ) (p : ℕ) (t v : ℚ)
    (ht : (d : ℚ)*t=a) (hv : (curve n).Nonsingular t v)
    (cert : ∀ u : ZMod p,
      u^4 - 4*(a : ZMod p)*u^3 + 2*(n : ZMod p)*(d : ZMod p)^2*u^2
        + (8*(n : ZMod p)*(d : ZMod p)^3+4*(a : ZMod p)*n*(d : ZMod p)^2)*u
        + ((n : ZMod p)^2*(d : ZMod p)^4 + 4*(a : ZMod p)*n*(d : ZMod p)^3) ≠ 0)
    (R : (curve n).Point) : R+R ≠ .some t v hv := by
  intro h
  cases R with
  | zero => contradiction
  | some x y hR =>
    let W := curve n
    by_cases hy : y = W.negY x y
    · rw [add_self_of_Y_eq hy] at h
      contradiction
    rw [add_self_of_Y_ne hy] at h
    have hx := (WeierstrassCurve.Affine.Point.some.inj h).1
    let s := W.slope x x y y
    have he := (W.equation_iff x y).mp hR.1
    change y^2+0*x*y+0*y=x^3+0*x^2+(-(n:ℚ))*x+(-(n:ℚ)) at he
    have hd : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hy
    have hs := div_mul_cancel₀ (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y) hd
    rw [← slope_of_Y_ne (W := W) (x₁ := x) rfl hy] at hs
    change s*(y-(-y-0*x-0)) = 3*x^2+2*0*x+(-(n:ℚ))-0*y at hs
    have hx' : t = s^2-2*x := by
      rw [← hx]
      change s^2+0*s-0-x-x = s^2-2*x
      ring
    have q : x^4+2*n*x^2+8*n*x+n^2-4*t*(x^3-n*x-n) = (0:ℚ) := by
      rw [hx']
      linear_combination -(2*y*s+(3*x^2-n))*hs + 4*s^2*he
    have scaled : ((d:ℚ)*x)^4 + (-4*(a:ℚ))*((d:ℚ)*x)^3
        + (2*(n:ℚ)*(d:ℚ)^2)*((d:ℚ)*x)^2
        + (8*(n:ℚ)*(d:ℚ)^3+4*(a:ℚ)*n*(d:ℚ)^2)*((d:ℚ)*x)
        + ((n:ℚ)^2*(d:ℚ)^4+4*(a:ℚ)*n*(d:ℚ)^3) = 0 := by
      linear_combination (d:ℚ)^4*q + 4*(d:ℚ)^3*(x^3-n*x-n)*ht
    have bound := noRatQuartic (-4*a) (2*(n:ℤ)*d^2) (8*(n:ℤ)*d^3+4*a*n*d^2)
      ((n:ℤ)^2*d^4+4*a*n*d^3) p (by simpa [sub_eq_add_neg] using cert) ((d:ℚ)*x)
    exact bound (by push_cast; exact scaled)

namespace RankDescent
variable {G : Type*} [AddCommGroup G]

theorem relation (P Q : G) (cancel : ∀ z : G, z+z=0 → z=0)
    (hp : ∀ z : G, z+z ≠ P) (hq : ∀ z : G, z+z ≠ Q)
    (hpq : ∀ z : G, z+z ≠ P+Q) :
    ∀ a b : ℤ, a • P + b • Q = 0 → a=0 ∧ b=0 := by
  intro a b h
  by_cases hzero : a=0 ∧ b=0
  · exact hzero
  let z : G := (a/2) • P + (b/2) • Q
  let r : G := (a%2) • P + (b%2) • Q
  have split : (2:ℤ) • z + r = 0 := by
    dsimp [z,r]
    rw [smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
    simpa only [show 2*(a/2)+a%2=a by omega, show 2*(b/2)+b%2=b by omega] using h
  rw [two_zsmul] at split
  have hr : -z + -z = r := by
    calc -z + -z = -(z+z) + ((z+z)+r) := by rw [split]; abel
         _ = r := by abel
  have evenAB : a%2=0 ∧ b%2=0 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact ⟨ha,hb⟩
    · exact False.elim (hq (-z) (by simpa [r,ha,hb] using hr))
    · exact False.elim (hp (-z) (by simpa [r,ha,hb] using hr))
    · exact False.elim (hpq (-z) (by simpa [r,ha,hb] using hr))
  have hz : z+z=0 := by simpa [r,evenAB.1,evenAB.2] using split
  obtain ⟨ha,hb⟩ := relation P Q cancel hp hq hpq (a/2) (b/2) (cancel z hz)
  omega
termination_by a b => a.natAbs + b.natAbs
decreasing_by
  have ha := congrArg Int.natAbs (show a=2*(a/2) by omega)
  have hb := congrArg Int.natAbs (show b=2*(b/2) by omega)
  simp only [Int.natAbs_mul] at ha hb
  change a.natAbs = 2*(a/2).natAbs at ha
  change b.natAbs = 2*(b/2).natAbs at hb
  have hn : a.natAbs ≠ 0 ∨ b.natAbs ≠ 0 := by simpa only [ne_eq,Int.natAbs_eq_zero,not_and_or] using hzero
  omega


theorem singleRelation (P : G) (cancel : ∀ z : G, z+z=0 → z=0)
    (hp : ∀ z : G, z+z ≠ P) (a : ℤ) (h : a • P = 0) : a=0 := by
  by_cases hzero : a=0
  · exact hzero
  let z := (a/2) • P
  have split : z+z+(a%2) • P = 0 := by
    dsimp [z]
    rw [← add_smul, ← add_smul, show a/2+a/2+a%2=a by omega]
    exact h
  have he : a%2=0 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha
    · exact ha
    · have hz : z+z+P=0 := by simpa [ha] using split
      exact False.elim (hp (-z) (by
        calc -z + -z = -(z+z) + (z+z+P) := by rw [hz]; abel
             _ = P := by abel))
  have hh : z+z=0 := by simpa [he] using split
  have ih := singleRelation P cancel hp (a/2) (cancel z hh)
  omega
termination_by a.natAbs
decreasing_by
  have ha := congrArg Int.natAbs (show a=2*(a/2) by omega)
  simp only [Int.natAbs_mul] at ha
  change a.natAbs=2*(a/2).natAbs at ha
  omega

theorem rankOne {G : Type} [AddCommGroup G] (P : G)
    (cancel : ∀ z : G, z+z=0 → z=0) (hp : ∀ z : G, z+z ≠ P) :
    1 ≤ Module.rank ℤ G := by
  have hi : LinearIndependent ℤ (fun _ : Fin 1 => P) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    exact singleRelation P cancel hp _ (by simpa using hg)
  simpa using hi.cardinal_le_rank

theorem rankTwo {G : Type} [AddCommGroup G] (P Q : G)
    (cancel : ∀ z : G, z+z=0 → z=0) (hp : ∀ z : G, z+z ≠ P)
    (hq : ∀ z : G, z+z ≠ Q) (hpq : ∀ z : G, z+z ≠ P+Q) :
    2 ≤ Module.rank ℤ G := by
  have hi : LinearIndependent ℤ (![P,Q] : Fin 2 → G) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hr : g 0 • P + g 1 • Q = 0 := by simpa [Fin.sum_univ_two] using hg
    obtain ⟨h0,h1⟩ := relation P Q cancel hp hq hpq _ _ hr
    fin_cases i <;> assumption
  simpa using hi.cardinal_le_rank


end RankDescent

namespace At44
private theorem on0 : (curve 44).Nonsingular (-6 : ℚ) (2 : ℚ) := by
  rw [nonsingular_iff', (curve 44).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 44).Point) : R+R ≠ (show (curve 44).Point from .some (-6 : ℚ) (2 : ℚ) on0) := by
  exact noHalf 44 (-6) 1 3 (-6 : ℚ) (2 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 44).Nonsingular (-2 : ℚ) (6 : ℚ) := by
  rw [nonsingular_iff', (curve 44).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 44).Point) : R+R ≠ (show (curve 44).Point from .some (-2 : ℚ) (6 : ℚ) on1) := by
  exact noHalf 44 (-2) 1 13 (-2 : ℚ) (6 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 44).Nonsingular (9 : ℚ) (-17 : ℚ) := by
  rw [nonsingular_iff', (curve 44).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 44).Point) : R+R ≠ (show (curve 44).Point from .some (9 : ℚ) (-17 : ℚ) on2) := by
  exact noHalf 44 (9) 1 3 (9 : ℚ) (-17 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 44).Point from .some (-6 : ℚ) (2 : ℚ) on0) + (show (curve 44).Point from .some (-2 : ℚ) (6 : ℚ) on1) = (show (curve 44).Point from .some (9 : ℚ) (-17 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-6 : ℚ) ≠ (-2 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-6 : ℚ) ≠ (-2 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 44).Point := by
  exact RankDescent.rankTwo (show (curve 44).Point from .some (-6 : ℚ) (2 : ℚ) on0) (show (curve 44).Point from .some (-2 : ℚ) (6 : ℚ) on1) (double_eq_zero 44 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At44

namespace At45
private theorem on0 : (curve 45).Nonsingular (-6 : ℚ) (3 : ℚ) := by
  rw [nonsingular_iff', (curve 45).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 45).Point) : R+R ≠ (show (curve 45).Point from .some (-6 : ℚ) (3 : ℚ) on0) := by
  exact noHalf 45 (-6) 1 11 (-6 : ℚ) (3 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 45).Point := by
  exact RankDescent.rankOne (show (curve 45).Point from .some (-6 : ℚ) (3 : ℚ) on0) (double_eq_zero 45 (by decide)) nonhalf0
end At45

namespace At46
private theorem on0 : (curve 46).Nonsingular (25465/324 : ℚ) (4048291/5832 : ℚ) := by
  rw [nonsingular_iff', (curve 46).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 46).Point) : R+R ≠ (show (curve 46).Point from .some (25465/324 : ℚ) (4048291/5832 : ℚ) on0) := by
  exact noHalf 46 (25465) 324 5 (25465/324 : ℚ) (4048291/5832 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 46).Point := by
  exact RankDescent.rankOne (show (curve 46).Point from .some (25465/324 : ℚ) (4048291/5832 : ℚ) on0) (double_eq_zero 46 (by decide)) nonhalf0
end At46

namespace At52
private theorem on0 : (curve 52).Nonsingular (21241/9 : ℚ) (3095711/27 : ℚ) := by
  rw [nonsingular_iff', (curve 52).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 52).Point) : R+R ≠ (show (curve 52).Point from .some (21241/9 : ℚ) (3095711/27 : ℚ) on0) := by
  exact noHalf 52 (21241) 9 11 (21241/9 : ℚ) (3095711/27 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 52).Point := by
  exact RankDescent.rankOne (show (curve 52).Point from .some (21241/9 : ℚ) (3095711/27 : ℚ) on0) (double_eq_zero 52 (by decide)) nonhalf0
end At52

namespace At53
private theorem on0 : (curve 53).Nonsingular (-6 : ℚ) (7 : ℚ) := by
  rw [nonsingular_iff', (curve 53).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 53).Point) : R+R ≠ (show (curve 53).Point from .some (-6 : ℚ) (7 : ℚ) on0) := by
  exact noHalf 53 (-6) 1 3 (-6 : ℚ) (7 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 53).Nonsingular (201/4 : ℚ) (2819/8 : ℚ) := by
  rw [nonsingular_iff', (curve 53).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 53).Point) : R+R ≠ (show (curve 53).Point from .some (201/4 : ℚ) (2819/8 : ℚ) on1) := by
  exact noHalf 53 (201) 4 3 (201/4 : ℚ) (2819/8 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 53).Nonsingular (-4094/625 : ℚ) (-56571/15625 : ℚ) := by
  rw [nonsingular_iff', (curve 53).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 53).Point) : R+R ≠ (show (curve 53).Point from .some (-4094/625 : ℚ) (-56571/15625 : ℚ) on2) := by
  exact noHalf 53 (-4094) 625 7 (-4094/625 : ℚ) (-56571/15625 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 53).Point from .some (-6 : ℚ) (7 : ℚ) on0) + (show (curve 53).Point from .some (201/4 : ℚ) (2819/8 : ℚ) on1) = (show (curve 53).Point from .some (-4094/625 : ℚ) (-56571/15625 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-6 : ℚ) ≠ (201/4 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-6 : ℚ) ≠ (201/4 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 53).Point := by
  exact RankDescent.rankTwo (show (curve 53).Point from .some (-6 : ℚ) (7 : ℚ) on0) (show (curve 53).Point from .some (201/4 : ℚ) (2819/8 : ℚ) on1) (double_eq_zero 53 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At53

namespace At54
private theorem on0 : (curve 54).Nonsingular (-3 : ℚ) (9 : ℚ) := by
  rw [nonsingular_iff', (curve 54).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 54).Point) : R+R ≠ (show (curve 54).Point from .some (-3 : ℚ) (9 : ℚ) on0) := by
  exact noHalf 54 (-3) 1 11 (-3 : ℚ) (9 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 54).Point := by
  exact RankDescent.rankOne (show (curve 54).Point from .some (-3 : ℚ) (9 : ℚ) on0) (double_eq_zero 54 (by decide)) nonhalf0
end At54

namespace At55
private theorem on0 : (curve 55).Nonsingular (6450976/91809 : ℚ) (16291862749/27818127 : ℚ) := by
  rw [nonsingular_iff', (curve 55).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 55).Point) : R+R ≠ (show (curve 55).Point from .some (6450976/91809 : ℚ) (16291862749/27818127 : ℚ) on0) := by
  exact noHalf 55 (6450976) 91809 13 (6450976/91809 : ℚ) (16291862749/27818127 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 55).Point := by
  exact RankDescent.rankOne (show (curve 55).Point from .some (6450976/91809 : ℚ) (16291862749/27818127 : ℚ) on0) (double_eq_zero 55 (by decide)) nonhalf0
end At55

namespace At56
private theorem on0 : (curve 56).Nonsingular (-6 : ℚ) (8 : ℚ) := by
  rw [nonsingular_iff', (curve 56).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 56).Point) : R+R ≠ (show (curve 56).Point from .some (-6 : ℚ) (8 : ℚ) on0) := by
  exact noHalf 56 (-6) 1 3 (-6 : ℚ) (8 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 56).Nonsingular (9 : ℚ) (13 : ℚ) := by
  rw [nonsingular_iff', (curve 56).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 56).Point) : R+R ≠ (show (curve 56).Point from .some (9 : ℚ) (13 : ℚ) on1) := by
  exact noHalf 56 (9) 1 3 (9 : ℚ) (13 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 56).Nonsingular (-26/9 : ℚ) (-244/27 : ℚ) := by
  rw [nonsingular_iff', (curve 56).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 56).Point) : R+R ≠ (show (curve 56).Point from .some (-26/9 : ℚ) (-244/27 : ℚ) on2) := by
  exact noHalf 56 (-26) 9 11 (-26/9 : ℚ) (-244/27 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 56).Point from .some (-6 : ℚ) (8 : ℚ) on0) + (show (curve 56).Point from .some (9 : ℚ) (13 : ℚ) on1) = (show (curve 56).Point from .some (-26/9 : ℚ) (-244/27 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-6 : ℚ) ≠ (9 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-6 : ℚ) ≠ (9 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 56).Point := by
  exact RankDescent.rankTwo (show (curve 56).Point from .some (-6 : ℚ) (8 : ℚ) on0) (show (curve 56).Point from .some (9 : ℚ) (13 : ℚ) on1) (double_eq_zero 56 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At56

namespace At57
private theorem on0 : (curve 57).Nonsingular (-2 : ℚ) (7 : ℚ) := by
  rw [nonsingular_iff', (curve 57).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 57).Point) : R+R ≠ (show (curve 57).Point from .some (-2 : ℚ) (7 : ℚ) on0) := by
  exact noHalf 57 (-2) 1 13 (-2 : ℚ) (7 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 57).Nonsingular (-20066/3025 : ℚ) (899377/166375 : ℚ) := by
  rw [nonsingular_iff', (curve 57).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 57).Point) : R+R ≠ (show (curve 57).Point from .some (-20066/3025 : ℚ) (899377/166375 : ℚ) on1) := by
  exact noHalf 57 (-20066) 3025 7 (-20066/3025 : ℚ) (899377/166375 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 57).Nonsingular (186553/21316 : ℚ) (-33298373/3112136 : ℚ) := by
  rw [nonsingular_iff', (curve 57).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 57).Point) : R+R ≠ (show (curve 57).Point from .some (186553/21316 : ℚ) (-33298373/3112136 : ℚ) on2) := by
  exact noHalf 57 (186553) 21316 7 (186553/21316 : ℚ) (-33298373/3112136 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 57).Point from .some (-2 : ℚ) (7 : ℚ) on0) + (show (curve 57).Point from .some (-20066/3025 : ℚ) (899377/166375 : ℚ) on1) = (show (curve 57).Point from .some (186553/21316 : ℚ) (-33298373/3112136 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-2 : ℚ) ≠ (-20066/3025 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-2 : ℚ) ≠ (-20066/3025 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 57).Point := by
  exact RankDescent.rankTwo (show (curve 57).Point from .some (-2 : ℚ) (7 : ℚ) on0) (show (curve 57).Point from .some (-20066/3025 : ℚ) (899377/166375 : ℚ) on1) (double_eq_zero 57 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At57

namespace At59
private theorem on0 : (curve 59).Nonsingular (12 : ℚ) (31 : ℚ) := by
  rw [nonsingular_iff', (curve 59).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 59).Point) : R+R ≠ (show (curve 59).Point from .some (12 : ℚ) (31 : ℚ) on0) := by
  exact noHalf 59 (12) 1 3 (12 : ℚ) (31 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 59).Nonsingular (76/9 : ℚ) (181/27 : ℚ) := by
  rw [nonsingular_iff', (curve 59).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 59).Point) : R+R ≠ (show (curve 59).Point from .some (76/9 : ℚ) (181/27 : ℚ) on1) := by
  exact noHalf 59 (76) 9 7 (76/9 : ℚ) (181/27 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 59).Nonsingular (105/4 : ℚ) (-1027/8 : ℚ) := by
  rw [nonsingular_iff', (curve 59).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 59).Point) : R+R ≠ (show (curve 59).Point from .some (105/4 : ℚ) (-1027/8 : ℚ) on2) := by
  exact noHalf 59 (105) 4 3 (105/4 : ℚ) (-1027/8 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 59).Point from .some (12 : ℚ) (31 : ℚ) on0) + (show (curve 59).Point from .some (76/9 : ℚ) (181/27 : ℚ) on1) = (show (curve 59).Point from .some (105/4 : ℚ) (-1027/8 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (12 : ℚ) ≠ (76/9 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (12 : ℚ) ≠ (76/9 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 59).Point := by
  exact RankDescent.rankTwo (show (curve 59).Point from .some (12 : ℚ) (31 : ℚ) on0) (show (curve 59).Point from .some (76/9 : ℚ) (181/27 : ℚ) on1) (double_eq_zero 59 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At59

namespace At63
private theorem on0 : (curve 63).Nonsingular (16 : ℚ) (55 : ℚ) := by
  rw [nonsingular_iff', (curve 63).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 63).Point) : R+R ≠ (show (curve 63).Point from .some (16 : ℚ) (55 : ℚ) on0) := by
  exact noHalf 63 (16) 1 23 (16 : ℚ) (55 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 63).Point := by
  exact RankDescent.rankOne (show (curve 63).Point from .some (16 : ℚ) (55 : ℚ) on0) (double_eq_zero 63 (by decide)) nonhalf0
end At63

namespace At65
private theorem on0 : (curve 65).Nonsingular (-594/169 : ℚ) (24071/2197 : ℚ) := by
  rw [nonsingular_iff', (curve 65).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 65).Point) : R+R ≠ (show (curve 65).Point from .some (-594/169 : ℚ) (24071/2197 : ℚ) on0) := by
  exact noHalf 65 (-594) 169 3 (-594/169 : ℚ) (24071/2197 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 65).Point := by
  exact RankDescent.rankOne (show (curve 65).Point from .some (-594/169 : ℚ) (24071/2197 : ℚ) on0) (double_eq_zero 65 (by decide)) nonhalf0
end At65

namespace At67
private theorem on0 : (curve 67).Nonsingular (6144873916/637310025 : ℚ) (217861641072161/16088891581125 : ℚ) := by
  rw [nonsingular_iff', (curve 67).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 67).Point) : R+R ≠ (show (curve 67).Point from .some (6144873916/637310025 : ℚ) (217861641072161/16088891581125 : ℚ) on0) := by
  exact noHalf 67 (6144873916) 637310025 19 (6144873916/637310025 : ℚ) (217861641072161/16088891581125 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 67).Point := by
  exact RankDescent.rankOne (show (curve 67).Point from .some (6144873916/637310025 : ℚ) (217861641072161/16088891581125 : ℚ) on0) (double_eq_zero 67 (by decide)) nonhalf0
end At67

namespace At68
private theorem on0 : (curve 68).Nonsingular (9 : ℚ) (7 : ℚ) := by
  rw [nonsingular_iff', (curve 68).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 68).Point) : R+R ≠ (show (curve 68).Point from .some (9 : ℚ) (7 : ℚ) on0) := by
  exact noHalf 68 (9) 1 3 (9 : ℚ) (7 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 68).Point := by
  exact RankDescent.rankOne (show (curve 68).Point from .some (9 : ℚ) (7 : ℚ) on0) (double_eq_zero 68 (by decide)) nonhalf0
end At68

namespace At71
private theorem on0 : (curve 71).Nonsingular (321/4 : ℚ) (5719/8 : ℚ) := by
  rw [nonsingular_iff', (curve 71).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 71).Point) : R+R ≠ (show (curve 71).Point from .some (321/4 : ℚ) (5719/8 : ℚ) on0) := by
  exact noHalf 71 (321) 4 3 (321/4 : ℚ) (5719/8 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 71).Point := by
  exact RankDescent.rankOne (show (curve 71).Point from .some (321/4 : ℚ) (5719/8 : ℚ) on0) (double_eq_zero 71 (by decide)) nonhalf0
end At71

namespace At72
private theorem on0 : (curve 72).Nonsingular (-6 : ℚ) (12 : ℚ) := by
  rw [nonsingular_iff', (curve 72).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 72).Point) : R+R ≠ (show (curve 72).Point from .some (-6 : ℚ) (12 : ℚ) on0) := by
  exact noHalf 72 (-6) 1 13 (-6 : ℚ) (12 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 72).Nonsingular (-2 : ℚ) (8 : ℚ) := by
  rw [nonsingular_iff', (curve 72).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 72).Point) : R+R ≠ (show (curve 72).Point from .some (-2 : ℚ) (8 : ℚ) on1) := by
  exact noHalf 72 (-2) 1 11 (-2 : ℚ) (8 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 72).Nonsingular (9 : ℚ) (3 : ℚ) := by
  rw [nonsingular_iff', (curve 72).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 72).Point) : R+R ≠ (show (curve 72).Point from .some (9 : ℚ) (3 : ℚ) on2) := by
  exact noHalf 72 (9) 1 11 (9 : ℚ) (3 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 72).Point from .some (-6 : ℚ) (12 : ℚ) on0) + (show (curve 72).Point from .some (-2 : ℚ) (8 : ℚ) on1) = (show (curve 72).Point from .some (9 : ℚ) (3 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-6 : ℚ) ≠ (-2 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-6 : ℚ) ≠ (-2 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 72).Point := by
  exact RankDescent.rankTwo (show (curve 72).Point from .some (-6 : ℚ) (12 : ℚ) on0) (show (curve 72).Point from .some (-2 : ℚ) (8 : ℚ) on1) (double_eq_zero 72 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At72

namespace At74
private theorem on0 : (curve 74).Nonsingular (-3 : ℚ) (11 : ℚ) := by
  rw [nonsingular_iff', (curve 74).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 74).Point) : R+R ≠ (show (curve 74).Point from .some (-3 : ℚ) (11 : ℚ) on0) := by
  exact noHalf 74 (-3) 1 3 (-3 : ℚ) (11 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 74).Point := by
  exact RankDescent.rankOne (show (curve 74).Point from .some (-3 : ℚ) (11 : ℚ) on0) (double_eq_zero 74 (by decide)) nonhalf0
end At74

namespace At77
private theorem on0 : (curve 77).Nonsingular (-6 : ℚ) (13 : ℚ) := by
  rw [nonsingular_iff', (curve 77).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 77).Point) : R+R ≠ (show (curve 77).Point from .some (-6 : ℚ) (13 : ℚ) on0) := by
  exact noHalf 77 (-6) 1 3 (-6 : ℚ) (13 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 77).Point := by
  exact RankDescent.rankOne (show (curve 77).Point from .some (-6 : ℚ) (13 : ℚ) on0) (double_eq_zero 77 (by decide)) nonhalf0
end At77

namespace At78
private theorem on0 : (curve 78).Nonsingular (-1283/361 : ℚ) (85207/6859 : ℚ) := by
  rw [nonsingular_iff', (curve 78).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 78).Point) : R+R ≠ (show (curve 78).Point from .some (-1283/361 : ℚ) (85207/6859 : ℚ) on0) := by
  exact noHalf 78 (-1283) 361 7 (-1283/361 : ℚ) (85207/6859 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 78).Point := by
  exact RankDescent.rankOne (show (curve 78).Point from .some (-1283/361 : ℚ) (85207/6859 : ℚ) on0) (double_eq_zero 78 (by decide)) nonhalf0
end At78

namespace At79
private theorem on0 : (curve 79).Nonsingular (337/36 : ℚ) (289/216 : ℚ) := by
  rw [nonsingular_iff', (curve 79).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 79).Point) : R+R ≠ (show (curve 79).Point from .some (337/36 : ℚ) (289/216 : ℚ) on0) := by
  exact noHalf 79 (337) 36 41 (337/36 : ℚ) (289/216 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 79).Point := by
  exact RankDescent.rankOne (show (curve 79).Point from .some (337/36 : ℚ) (289/216 : ℚ) on0) (double_eq_zero 79 (by decide)) nonhalf0
end At79

namespace At85
private theorem on0 : (curve 85).Nonsingular (106857936291601/7830035168400 : ℚ) (788984288683996566151/21910161008920248000 : ℚ) := by
  rw [nonsingular_iff', (curve 85).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 85).Point) : R+R ≠ (show (curve 85).Point from .some (106857936291601/7830035168400 : ℚ) (788984288683996566151/21910161008920248000 : ℚ) on0) := by
  exact noHalf 85 (106857936291601) 7830035168400 7 (106857936291601/7830035168400 : ℚ) (788984288683996566151/21910161008920248000 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 85).Point := by
  exact RankDescent.rankOne (show (curve 85).Point from .some (106857936291601/7830035168400 : ℚ) (788984288683996566151/21910161008920248000 : ℚ) on0) (double_eq_zero 85 (by decide)) nonhalf0
end At85

namespace At86
private theorem on0 : (curve 86).Nonsingular (-6179/729 : ℚ) (114769/19683 : ℚ) := by
  rw [nonsingular_iff', (curve 86).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 86).Point) : R+R ≠ (show (curve 86).Point from .some (-6179/729 : ℚ) (114769/19683 : ℚ) on0) := by
  exact noHalf 86 (-6179) 729 5 (-6179/729 : ℚ) (114769/19683 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 86).Point := by
  exact RankDescent.rankOne (show (curve 86).Point from .some (-6179/729 : ℚ) (114769/19683 : ℚ) on0) (double_eq_zero 86 (by decide)) nonhalf0
end At86

namespace At89
private theorem on0 : (curve 89).Nonsingular (-2 : ℚ) (9 : ℚ) := by
  rw [nonsingular_iff', (curve 89).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 89).Point) : R+R ≠ (show (curve 89).Point from .some (-2 : ℚ) (9 : ℚ) on0) := by
  exact noHalf 89 (-2) 1 17 (-2 : ℚ) (9 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 89).Nonsingular (-50/9 : ℚ) (413/27 : ℚ) := by
  rw [nonsingular_iff', (curve 89).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 89).Point) : R+R ≠ (show (curve 89).Point from .some (-50/9 : ℚ) (413/27 : ℚ) on1) := by
  exact noHalf 89 (-50) 9 11 (-50/9 : ℚ) (413/27 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 89).Nonsingular (2737/256 : ℚ) (55191/4096 : ℚ) := by
  rw [nonsingular_iff', (curve 89).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 89).Point) : R+R ≠ (show (curve 89).Point from .some (2737/256 : ℚ) (55191/4096 : ℚ) on2) := by
  exact noHalf 89 (2737) 256 11 (2737/256 : ℚ) (55191/4096 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 89).Point from .some (-2 : ℚ) (9 : ℚ) on0) + (show (curve 89).Point from .some (-50/9 : ℚ) (413/27 : ℚ) on1) = (show (curve 89).Point from .some (2737/256 : ℚ) (55191/4096 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-2 : ℚ) ≠ (-50/9 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-2 : ℚ) ≠ (-50/9 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 89).Point := by
  exact RankDescent.rankTwo (show (curve 89).Point from .some (-2 : ℚ) (9 : ℚ) on0) (show (curve 89).Point from .some (-50/9 : ℚ) (413/27 : ℚ) on1) (double_eq_zero 89 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At89

namespace At91
private theorem on0 : (curve 91).Nonsingular (622756/62001 : ℚ) (44518573/15438249 : ℚ) := by
  rw [nonsingular_iff', (curve 91).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 91).Point) : R+R ≠ (show (curve 91).Point from .some (622756/62001 : ℚ) (44518573/15438249 : ℚ) on0) := by
  exact noHalf 91 (622756) 62001 29 (622756/62001 : ℚ) (44518573/15438249 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 91).Point := by
  exact RankDescent.rankOne (show (curve 91).Point from .some (622756/62001 : ℚ) (44518573/15438249 : ℚ) on0) (double_eq_zero 91 (by decide)) nonhalf0
end At91

namespace At93
private theorem on0 : (curve 93).Nonsingular (-2006/1521 : ℚ) (310283/59319 : ℚ) := by
  rw [nonsingular_iff', (curve 93).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 93).Point) : R+R ≠ (show (curve 93).Point from .some (-2006/1521 : ℚ) (310283/59319 : ℚ) on0) := by
  exact noHalf 93 (-2006) 1521 19 (-2006/1521 : ℚ) (310283/59319 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 93).Point := by
  exact RankDescent.rankOne (show (curve 93).Point from .some (-2006/1521 : ℚ) (310283/59319 : ℚ) on0) (double_eq_zero 93 (by decide)) nonhalf0
end At93

namespace At94
private theorem on0 : (curve 94).Nonsingular (-731/81 : ℚ) (3203/729 : ℚ) := by
  rw [nonsingular_iff', (curve 94).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 94).Point) : R+R ≠ (show (curve 94).Point from .some (-731/81 : ℚ) (3203/729 : ℚ) on0) := by
  exact noHalf 94 (-731) 81 11 (-731/81 : ℚ) (3203/729 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 94).Point := by
  exact RankDescent.rankOne (show (curve 94).Point from .some (-731/81 : ℚ) (3203/729 : ℚ) on0) (double_eq_zero 94 (by decide)) nonhalf0
end At94

namespace At95
private theorem on0 : (curve 95).Nonsingular (24 : ℚ) (107 : ℚ) := by
  rw [nonsingular_iff', (curve 95).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 95).Point) : R+R ≠ (show (curve 95).Point from .some (24 : ℚ) (107 : ℚ) on0) := by
  exact noHalf 95 (24) 1 3 (24 : ℚ) (107 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 95).Point := by
  exact RankDescent.rankOne (show (curve 95).Point from .some (24 : ℚ) (107 : ℚ) on0) (double_eq_zero 95 (by decide)) nonhalf0
end At95

namespace At97
private theorem on0 : (curve 97).Nonsingular (-24218/3249 : ℚ) (2695681/185193 : ℚ) := by
  rw [nonsingular_iff', (curve 97).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 97).Point) : R+R ≠ (show (curve 97).Point from .some (-24218/3249 : ℚ) (2695681/185193 : ℚ) on0) := by
  exact noHalf 97 (-24218) 3249 47 (-24218/3249 : ℚ) (2695681/185193 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 97).Point := by
  exact RankDescent.rankOne (show (curve 97).Point from .some (-24218/3249 : ℚ) (2695681/185193 : ℚ) on0) (double_eq_zero 97 (by decide)) nonhalf0
end At97

namespace At98
private theorem on0 : (curve 98).Nonsingular (-3 : ℚ) (13 : ℚ) := by
  rw [nonsingular_iff', (curve 98).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 98).Point) : R+R ≠ (show (curve 98).Point from .some (-3 : ℚ) (13 : ℚ) on0) := by
  exact noHalf 98 (-3) 1 3 (-3 : ℚ) (13 : ℚ) (by norm_num) on0 (by decide) R
private theorem on1 : (curve 98).Nonsingular (81/4 : ℚ) (631/8 : ℚ) := by
  rw [nonsingular_iff', (curve 98).equation_iff]
  norm_num [curve]
private theorem nonhalf1 (R : (curve 98).Point) : R+R ≠ (show (curve 98).Point from .some (81/4 : ℚ) (631/8 : ℚ) on1) := by
  exact noHalf 98 (81) 4 3 (81/4 : ℚ) (631/8 : ℚ) (by norm_num) on1 (by decide) R
private theorem on2 : (curve 98).Nonsingular (-83/9 : ℚ) (125/27 : ℚ) := by
  rw [nonsingular_iff', (curve 98).equation_iff]
  norm_num [curve]
private theorem nonhalf2 (R : (curve 98).Point) : R+R ≠ (show (curve 98).Point from .some (-83/9 : ℚ) (125/27 : ℚ) on2) := by
  exact noHalf 98 (-83) 9 23 (-83/9 : ℚ) (125/27 : ℚ) (by norm_num) on2 (by decide) R
private theorem sum_points : (show (curve 98).Point from .some (-3 : ℚ) (13 : ℚ) on0) + (show (curve 98).Point from .some (81/4 : ℚ) (631/8 : ℚ) on1) = (show (curve 98).Point from .some (-83/9 : ℚ) (125/27 : ℚ) on2) := by
  rw [add_of_X_ne (by norm_num : (-3 : ℚ) ≠ (81/4 : ℚ))]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [slope_of_X_ne (by norm_num : (-3 : ℚ) ≠ (81/4 : ℚ)), curve, addX, addY, negY, negAddY]
private theorem lower : 2 ≤ Module.rank ℤ (curve 98).Point := by
  exact RankDescent.rankTwo (show (curve 98).Point from .some (-3 : ℚ) (13 : ℚ) on0) (show (curve 98).Point from .some (81/4 : ℚ) (631/8 : ℚ) on1) (double_eq_zero 98 (by decide))
    nonhalf0 nonhalf1 (by rw [sum_points]; exact nonhalf2)
end At98

namespace At99
private theorem on0 : (curve 99).Nonsingular (12 : ℚ) (21 : ℚ) := by
  rw [nonsingular_iff', (curve 99).equation_iff]
  norm_num [curve]
private theorem nonhalf0 (R : (curve 99).Point) : R+R ≠ (show (curve 99).Point from .some (12 : ℚ) (21 : ℚ) on0) := by
  exact noHalf 99 (12) 1 17 (12 : ℚ) (21 : ℚ) (by norm_num) on0 (by decide) R
private theorem lower : 1 ≤ Module.rank ℤ (curve 99).Point := by
  exact RankDescent.rankOne (show (curve 99).Point from .some (12 : ℚ) (21 : ℚ) on0) (double_eq_zero 99 (by decide)) nonhalf0
end At99

end OMA.A385881Rank

open OMA.A385881Rank OMA.S_oeis_a385881

theorem OMA.solution : OMA.R_oeis_a385881_R1.H3 := by
  intro i
  fin_cases i
  · exact bot_le
  · exact At44.lower
  · exact At45.lower
  · exact At46.lower
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact At52.lower
  · exact At53.lower
  · exact At54.lower
  · exact At55.lower
  · exact At56.lower
  · exact At57.lower
  · exact bot_le
  · exact At59.lower
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact At63.lower
  · exact bot_le
  · exact At65.lower
  · exact bot_le
  · exact At67.lower
  · exact At68.lower
  · exact bot_le
  · exact bot_le
  · exact At71.lower
  · exact At72.lower
  · exact bot_le
  · exact At74.lower
  · exact bot_le
  · exact bot_le
  · exact At77.lower
  · exact At78.lower
  · exact At79.lower
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact bot_le
  · exact At85.lower
  · exact At86.lower
  · exact bot_le
  · exact bot_le
  · exact At89.lower
  · exact bot_le
  · exact At91.lower
  · exact bot_le
  · exact At93.lower
  · exact At94.lower
  · exact At95.lower
  · exact bot_le
  · exact At97.lower
  · exact At98.lower
  · exact At99.lower
