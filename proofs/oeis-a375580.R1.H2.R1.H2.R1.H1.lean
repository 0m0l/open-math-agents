import OMAReductions.R_oeis_a375580_R1_H2_R1_H2_R1
import Mathlib

/-!
Representation in the real quadratic field of discriminant 29.
Use CubeForms.reduced from the parent reduction, transform the short
list of forms, then minimize the second coordinate under the unit
(27 + 5√29)/2 of norm one.
-/

namespace CubeNorm29

set_option maxHeartbeats 520000 in
private lemma norm_form (p : ℕ) (hp : p.Prime) (hl : 29 < p) (h29 : IsSquare (p : ZMod 29)) :
    ∃ x y : ℤ, x^2 - 29*y^2 = 4*(p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hroot := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 29) (q := p) (by decide) (by omega)).mp h29
  obtain ⟨r, hr⟩ := hroot
  have hdiv : (p : ℤ) ∣ (r.val : ℤ)^2 - 29 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr]
    norm_num
  obtain ⟨c₀, hc₀⟩ := hdiv
  have hn (w : ℤ) : w^2 ≠ 29 := by
    intro he
    by_cases h : w ≤ -6
    · nlinarith
    by_cases h' : 6 ≤ w
    · nlinarith
    nlinarith [mul_nonneg (show 0 ≤ 5-w by omega) (show 0 ≤ 5+w by omega)]
  obtain ⟨a,z,c,⟨hd,u,v,hp'⟩,hb,ha,_⟩ := CubeForms.reduced (p := (p : ℤ))
    (B := 5) (D := 29) (by decide) (by decide) (by decide) hn
    ⟨p,r.val,c₀,by linarith,1,0,by ring⟩
  obtain ⟨hal,hau⟩ := abs_le.mp ha
  obtain ⟨hzl,hzu⟩ := abs_le.mp (show |z| ≤ 2 by omega)
  have he : z^2-29 = a*c := by linarith
  have ho : (p : ℤ)%2 = 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hc : (a = 1 ∧ z = 0 ∧ c = -29) ∨ (a = -1 ∧ z = 0 ∧ c = 29) ∨
      (a = 2 ∧ c = -14) ∨ (a = -2 ∧ c = 14) ∨
      (a = 4 ∧ z = -1 ∧ c = -7) ∨ (a = 4 ∧ z = 1 ∧ c = -7) ∨
      (a = -4 ∧ z = -1 ∧ c = 7) ∨ (a = -4 ∧ z = 1 ∧ c = 7) ∨
      (a = 5 ∧ z = -2 ∧ c = -5) ∨ (a = 5 ∧ z = 2 ∧ c = -5) ∨
      (a = -5 ∧ z = -2 ∧ c = 5) ∨ (a = -5 ∧ z = 2 ∧ c = 5) := by
    interval_cases z <;> norm_num at he <;> interval_cases a <;>
      norm_num at hb <;> norm_num at he <;> norm_num <;> omega
  rcases hc with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨2*u,2*v,by rw [hp']; ring⟩
  · exact ⟨5*u+29*v,u+5*v,by rw [hp']; ring⟩
  · ring_nf at hp'
    omega
  · ring_nf at hp'
    omega
  · exact ⟨4*u-v,v,by rw [hp']; ring⟩
  · exact ⟨4*u+v,v,by rw [hp']; ring⟩
  · exact ⟨10*u-12*v,2*u-2*v,by rw [hp']; ring⟩
  · exact ⟨10*u+12*v,2*u+2*v,by rw [hp']; ring⟩
  · exact ⟨7*u+3*v,u+v,by rw [hp']; ring⟩
  · exact ⟨7*u-3*v,u-v,by rw [hp']; ring⟩
  · exact ⟨3*u+7*v,u+v,by rw [hp']; ring⟩
  · exact ⟨3*u-7*v,u-v,by rw [hp']; ring⟩

private lemma abs_form (p : ℕ) {x y : ℤ} (he : x^2 - 29*y^2 = 4*(p : ℤ)) :
    x.natAbs^2 = 4*p + 29*y.natAbs^2 := by
  have hh : (x.natAbs : ℤ)^2 = 4*(p : ℤ)+29*(y.natAbs : ℤ)^2 := by
    rw [Int.natAbs_sq, Int.natAbs_sq]
    linarith
  exact_mod_cast hh

private lemma descend (p x y : ℕ) (he : x^2 = 4*p + 29*y^2)
    (_hy : 0 < y) (hbad : 25*p < 29*y^2) :
    ∃ b : ℕ, b < y ∧ ∃ a : ℕ, a^2 = 4*p+29*b^2 := by
  have hpar (z : ℕ) : z^2%4 = z%2 := by
    rw [Nat.pow_mod]
    have h : ∀ i : Fin 4, i.val^2%4 = i.val%2 := by decide
    have hh := h ⟨z%4, Nat.mod_lt _ (by decide)⟩
    change (z%4)^2%4 = z%4%2 at hh
    omega
  have hi : x%2 = y%2 := by
    have := hpar x
    have := hpar y
    omega
  have hlow : 5*y < x := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h h]
  have hhigh : 5*x < 29*y := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h h]
  let a := (27*(x : ℤ)-145*y)/2
  let b := (27*(y : ℤ)-5*x)/2
  have ha : 2*a = 27*(x : ℤ)-145*y := by dsimp [a]; omega
  have hb : 2*b = 27*(y : ℤ)-5*x := by dsimp [b]; omega
  refine ⟨b.natAbs,by omega,a.natAbs,abs_form p ?_⟩
  have hc : (x : ℤ)^2 = 4*(p : ℤ)+29*(y : ℤ)^2 := by exact_mod_cast he
  nlinarith only [hc,congrArg (· ^ 2) ha,congrArg (· ^ 2) hb]

end CubeNorm29

open CubeNorm29

theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1_H2_R1.H1 := by
  classical
  intro p hp hl h29
  let R (y : ℕ) := ∃ x : ℕ, x^2 = 4*p + 29*y^2
  have hex : ∃ y : ℕ, R y := by
    obtain ⟨x,y,he⟩ := norm_form p hp hl h29
    exact ⟨y.natAbs,x.natAbs,abs_form p he⟩
  let y := Nat.find hex
  obtain ⟨x,hx⟩ := Nat.find_spec hex
  change x^2 = 4*p+29*y^2 at hx
  have hy : 0 < y := by
    by_contra! h
    have he : x^2 = p*4 := by rw [show y = 0 by omega] at hx; nlinarith
    have hd := hp.dvd_of_dvd_pow (show p ∣ x^2 from ⟨4,he⟩)
    have hxp := Nat.le_of_dvd (show 0 < x by nlinarith) hd
    nlinarith
  refine ⟨x,y,hy,?_,hx⟩
  by_contra! h
  rcases h.eq_or_lt with he|hgt
  · have hd : p ∣ 29*y^2 := by rw [← he]; exact dvd_mul_left _ _
    have hd' := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left
      (fun hh => by have := Nat.le_of_dvd (by decide) hh; omega))
    have := Nat.le_of_dvd hy hd'
    nlinarith
  · obtain ⟨b,hb,hb'⟩ := descend p x y hx hy hgt
    exact Nat.not_le.mpr hb (Nat.find_min' hex hb')
