import OMAReductions.R_oeis_a399970_R1_H4_R1
import Mathlib

/-!
# A common small representative and an iterated Pell gap

Fix a triple a, b, c in increasing order and a larger extension d.
Write x, y, z for the roots at d and r, s, t for the roots on the triple.

The two Pell equations that share z can be reduced independently until
the signed representative lies strictly between -c and c. Both reductions
preserve the residue modulo 2c, so the two endpoints agree. Their common
extension e lies below c. The induction hypothesis at c determines its
root if e is positive. This leaves only two possible signed magnitudes
to test when using the higher Pell iterates.

H4 remains open. Joint work of Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace OMA.R_oeis_a399970_R1_H4_R1_H4_R1

/-- Amplify the gap using the signed representative and Pell transformations. -/
def H1 : Prop :=
  ∀ a b c d r s t x y z : ℕ,
    0<a → a<b → b<c → a+b<c → c<d →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    x^2=a*d+1 → y^2=b*d+1 → z^2=c*d+1 →
    64*a^2*c^3<d →
    (∃ v k : ℤ, v=z+2*c*k ∧ (v^2=1 ∨ v^2=((r:ℤ)*c-s*t)^2)) →
    4096*a^6*c^7<d

/-- Reduce to a common extension below the third entry. -/
def H2 : Prop :=
  ∀ a b c d s t x y z : ℕ, 0<a → a<b → b<c →
    s^2=a*c+1 → t^2=b*c+1 → x^2=a*d+1 → y^2=b*d+1 → z^2=c*d+1 →
    ∃ e : ℕ, e<c ∧ IsSquare (a*e+1) ∧ IsSquare (b*e+1) ∧ IsSquare (c*e+1) ∧
      ∃ v k : ℤ, v^2=(c:ℤ)*e+1 ∧ -(c:ℤ)<v ∧ v<c ∧ v=z+2*c*k

/-- Apply the signed product statement at a smaller modulus in any ordering. -/
def H3 : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∀ x y z : ℕ,
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card →
    64*((x^2-1)/d)^2*((z^2-1)/d)^3 < d →
    1 < x → x < y → y < z → y+z < d →
    (x:ZMod d)^2=1 → (y:ZMod d)^2=1 → (z:ZMod d)^2=1 →
    IsSquare ((x^2-1)*(y^2-1)+d^2) →
    IsSquare ((x^2-1)*(z^2-1)+d^2) →
    IsSquare ((y^2-1)*(z^2-1)+d^2) →
    (x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1) →
    ∀ a b e r s t u : ℕ, 0<a → a<b → b<d → 0<e → e<d →
    r^2=a*b+1 → s^2=a*d+1 → t^2=b*d+1 → u^2=e*d+1 →
    IsSquare (a*e+1) → IsSquare (b*e+1) →
    s*t+u=r*d

/-- The remaining extension problem with restricted residues and the larger gap. -/
def H4 : Prop :=
  ∀ (a b c d r s t x y z : ℕ) [NeZero d],
    0<a → a<b → b<c → a+b<c → c<d →
    r^2=a*b+1 → s^2=a*c+1 → t^2=b*c+1 →
    x^2=a*d+1 → y^2=b*d+1 → z^2=c*d+1 →
    1<x → x<y → y<z → y+z<d →
    128 ≤ (Finset.univ.filter fun v : ZMod d => v^2=1).card →
    4096*a^6*c^7<d →
    (∃ v k : ℤ, v=z+2*c*k ∧ (v^2=1 ∨ v^2=((r:ℤ)*c-s*t)^2)) →
    (x:ZMod d)*y*z=1 ∨ (x:ZMod d)*y*z= -1

section
variable {d x y : ℕ}
private lemma diff (lo : 1 < x) (hx : (x:ZMod d)^2=1) : d ∣ x^2-1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have le : 1 ≤ x^2 := by nlinarith
  rw [Nat.cast_sub le,Nat.cast_pow,hx,Nat.cast_one,sub_self]


variable {d x y z a b : ℕ}
private lemma entry (lo : 1 < x) (hx : (x:ZMod d)^2=1) :
    ∃ a : ℕ, 0 < a ∧ x^2=a*d+1 := by
  obtain ⟨a,ha⟩ := diff lo hx
  have e : x^2=a*d+1 := by
    have := Nat.pow_lt_pow_left lo (by decide : 2≠0)
    rw [mul_comm] at ha
    omega
  refine ⟨a,?_,e⟩
  by_contra! h
  nlinarith only [e,Nat.pow_lt_pow_left lo (by decide : 2≠0),show a*d=0 by rw [show a=0 by omega,zero_mul]]

private lemma root (hd : 0 < d) (ex : x^2=a*d+1) (ey : y^2=b*d+1)
    (edge : IsSquare ((x^2-1)*(y^2-1)+d^2)) : ∃ r : ℕ, r^2=a*b+1 := by
  obtain ⟨w,hw⟩ := edge
  rw [ex,ey,Nat.add_sub_cancel,Nat.add_sub_cancel,←sq] at hw
  have e : w^2=d^2*(a*b+1) := by rw [←hw];ring
  obtain ⟨r,hr⟩ : d∣w := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ⟨_,e⟩
  rw [hr,mul_pow] at e
  exact ⟨r,Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) e⟩

private theorem lower {b c d t y z : ℕ} (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (et : t^2=b*c+1) (ey : y^2=b*d+1) (ez : z^2=c*d+1) :
    b+c+2*t ≤ d := by
  have hd : 0 < d := by omega
  have ht : b < t := by nlinarith only [et,Nat.mul_lt_mul_of_pos_left hbc hb]
  have u : (y*z)^2=(b*d+1)*(c*d+1) := by rw [mul_pow,ey,ez]
  have low : b+c < d := by
    by_contra! h
    have e : (t*d)^2  <  (y*z)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d h]
    have gt : t*d < y*z := by exact lt_of_not_ge (fun w => (not_le_of_gt e) (Nat.pow_le_pow_left w _))
    have g := Nat.pow_le_pow_left gt 2
    have l : b+c < d+2*t := by omega
    nlinarith only [u,g,Nat.mul_lt_mul_of_pos_right l hd,congrArg (fun w => w*d^2) et]
  have gt : y*z < t*d := by
    have h : (y*z)^2  <  (t*d)^2 := by
      rw [mul_pow t,et]
      nlinarith only [u,Nat.mul_le_mul_right d (show b+c+1 ≤ d by omega),show 1 < d by omega]
    exact lt_of_not_ge (fun w => (not_le_of_gt h) (Nat.pow_le_pow_left w _))
  have lower : b+c+2*t ≤ d := by
    have e := Nat.pow_le_pow_left (show y*z ≤ t*d-1 by omega) 2
    have extra : t*d-1+1=t*d := by omega
    have e' : (y*z)^2+2*(t*d)  ≤  (t*d)^2+1 := by
      nlinarith only [e,congrArg (fun w : ℕ => w^2) extra,extra]
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [e',u,congrArg (fun w => w*d^2) et]
  exact lower

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399970_R1_H4_R1.H4 := by
  intro boost shrink step rest d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x y z inst count gap lo xy yz hi hx hy hz e1 e2 e3
    have hd : 0 < d := by omega
    obtain ⟨a,ha,ex⟩ := entry lo hx
    obtain ⟨b,hb,ey⟩ := entry (lo.trans xy) hy
    obtain ⟨c,hc,ez⟩ := entry ((lo.trans xy).trans yz) hz
    have ab : a < b := Nat.lt_of_mul_lt_mul_right (show a*d < b*d by
      have := Nat.pow_lt_pow_left xy (by decide : 2≠0)
      omega)
    have bc : b < c := Nat.lt_of_mul_lt_mul_right (show b*d < c*d by
      have := Nat.pow_lt_pow_left yz (by decide : 2≠0)
      omega)
    obtain ⟨r,er⟩ := root hd ex ey e1
    obtain ⟨s,es⟩ := root hd ex ez e2
    obtain ⟨t,et⟩ := root hd ey ez e3
    have hr : 2 ≤ r := by nlinarith only [er,Nat.mul_pos ha hb]
    have cg := lower ha ab bc er es et
    have big : a+b<c := by omega
    have cd : c < d := Nat.lt_of_mul_lt_mul_right (show c*d < d*d by
      nlinarith only [ez,Nat.pow_lt_pow_left (show z<d by omega) (by decide : 2≠0)])
    rw [ex,ez,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_div_cancel _ hd,
      Nat.mul_div_cancel _ hd] at gap
    obtain ⟨e,ec,ae,be,ce,v,k,ev,_,_,ek⟩ := shrink a b c d s t x y z ha ab bc es et ex ey ez
    have seed : ∃ v k : ℤ, v=z+2*c*k ∧ (v^2=1 ∨ v^2=((r:ℤ)*c-s*t)^2) := by
      refine ⟨v,k,ek,?_⟩
      by_cases ze : e=0
      · left
        simpa [ze] using ev
      obtain ⟨u,eu⟩ := ce
      have ue : u^2=e*c+1 := by rw [mul_comm e,eu,sq]
      let _ : NeZero c := ⟨by omega⟩
      have f := step c (fun i j l => ih c cd i j l) a b e r s t u ha ab bc (by omega) ec er es et ue ae be
      right
      have g : (u:ℤ)=r*(c:ℤ)-s*t := by
        zify at f
        linarith only [f]
      rw [←g,ev]
      zify at ue
      linarith only [ue]
    have upper := boost a b c d r s t x y z ha ab bc big cd er es et ex ey ez gap seed
    exact rest a b c d r s t x y z ha ab bc big cd er es et ex ey ez lo xy yz hi count upper seed

end OMA.R_oeis_a399970_R1_H4_R1_H4_R1
