import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1
import Mathlib

/- From X² - d^p = 2 construct the norm-one unit
   (X² - 1) + |X| d^((p-1)/2) √d. Its real coefficient minus one is
   supported entirely on d. This gives a separate divisor problem in
   Pell sequences, independent of the large prime p. The two smallest
   prime indices are eliminated here. -/
namespace OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1
open Pell

private lemma local_conditions {X d : ℤ} {p : ℕ} (hp : 2 ≤ p)
    (e : X^2-2 = d^p) : ¬ (2:ℤ) ∣ d ∧ ¬ (3:ℤ) ∣ d := by
  constructor
  · intro hd
    have h : (4:ℤ) ∣ X^2-2 := by
      rw [e,show (4:ℤ) = 2^2 by norm_num]
      exact (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow d hp)
    have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h
    push_cast at u
    exact (by decide : ∀ t : ZMod 4, t^2-2 ≠ 0) X u
  · intro hd
    have h : (3:ℤ) ∣ X^2-2 := by rw [e]; exact dvd_pow hd (by omega)
    have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
    push_cast at u
    exact (by decide : ∀ t : ZMod 3, t^2-2 ≠ 0) X u

private lemma no_square {d : ℤ} (u : Solution₁ d) (h : ¬ (2:ℤ) ∣ d)
    (p : ℕ) (eqn : (u^2).x - 1 = d^p) : False := by
  apply h
  apply Int.prime_two.dvd_of_dvd_pow (n := p)
  rw [← eqn,sq,Pell.Solution₁.x_mul]
  refine ⟨d*u.y^2,?_⟩
  linear_combination u.prop

private lemma no_cube {d : ℤ} (u : Solution₁ d) (hu : 1 < u.x)
    (h : ¬ (3:ℤ) ∣ d) (p : ℕ) (eqn : (u^3).x - 1 = d^p) : False := by
  have cop : IsCoprime (3:ℤ) d := by
    by_cases h1 : d%3=1
    · exact ⟨-(d/3),1,by omega⟩
    · exact ⟨d/3+1,-1,by omega⟩
  obtain ⟨a,b,hb⟩ := cop
  have c : IsCoprime (2*u.x+1) d := by
    refine ⟨a*(2*u.x-1), b-4*a*u.y^2,?_⟩
    linear_combination hb + 4*a*u.prop
  have dv : 2*u.x+1 ∣ d^p := by
    rw [← eqn,show (3:ℕ)=2+1 by decide,pow_succ,sq]
    simp only [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
    refine ⟨(u.x-1)*(2*u.x+1),?_⟩
    linear_combination -3*u.x*u.prop
  have unit := (c.pow_right (n := p)).isUnit_of_dvd dv
  have := Int.isUnit_iff.mp unit
  omega

/-- The real coordinate of the least positive Pell solution. -/
def H1 : Prop :=
  ∀ d : ℤ, 1 < d → ¬ (2:ℤ) ∣ d → ¬ (3:ℤ) ∣ d →
    ∀ u : Pell.Solution₁ d, Pell.IsFundamental u →
      ∀ p : ℕ, p.Prime → 911 < p → u.x - 1 ≠ d^p

/-- A prime outside d divides the shifted real coordinate at prime indices
at least five. The unit need not be fundamental. -/
def H2 : Prop :=
  ∀ d : ℤ, 1 < d → ¬ (2:ℤ) ∣ d → ¬ (3:ℤ) ∣ d →
    ∀ u : Pell.Solution₁ d, 1 < u.x → 0 < u.y →
      ∀ q : ℕ, q.Prime → 5 ≤ q →
        ∃ r : ℤ, Prime r ∧ r ∣ (u^q).x - 1 ∧ ¬ r ∣ d

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1.H2 := by
  intro fundamental outside p X d hp odd big hd eqn
  obtain ⟨h2,h3⟩ := local_conditions (by omega) eqn
  obtain ⟨k,hk⟩ := odd
  have hd0 : 0 < d := by omega
  have norm : (X^2-1)^2 - d*(|X| * d^k)^2 = 1 := by
    rw [mul_pow,sq_abs,← pow_mul,Nat.mul_comm k 2]
    have e := eqn
    rw [hk,pow_succ] at e
    linear_combination X^2*e
  let w : Pell.Solution₁ d := Pell.Solution₁.mk _ _ norm
  have wx : 1 < w.x := by
    change 1 < X^2-1
    have := pow_pos hd0 p
    omega
  have wy : 0 ≤ w.y := by change 0 ≤ |X| * d^k; positivity
  have shifted : w.x - 1 = d^p := by change X^2-1-1 = d^p; omega
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare hd0
    (Pell.Solution₁.d_nonsquare_of_one_lt_x wx)
  obtain ⟨n,hn⟩ := hf.eq_pow_of_nonneg (zero_lt_one.trans wx) wy
  by_cases one : n=1
  · rw [hn,one,pow_one] at shifted
    exact fundamental d hd h2 h3 f hf p hp big shifted
  have nz : n ≠ 0 := by
    intro e
    rw [hn,e,pow_zero,Pell.Solution₁.x_one] at wx
    exact (lt_irrefl _ wx)
  obtain ⟨q,hq,m,hm⟩ := Nat.exists_prime_and_dvd one
  have mp : 0 < m := Nat.pos_of_ne_zero (fun e => nz (by rw [hm,e,mul_zero]))
  let u := f^m
  have uy : 0 < u.y := by
    dsimp [u]
    rw [← Nat.succ_pred_eq_of_pos mp]
    exact Pell.Solution₁.y_pow_succ_pos hf.x_pos hf.2.1 _
  have ux : 1 < u.x := by
    have pos : 0 < u.x := Pell.Solution₁.x_pow_pos hf.x_pos m
    nlinarith [u.prop, mul_pos hd0 (sq_pos_of_pos uy)]
  have e : (u^q).x - 1 = d^p := by
    rw [hn,hm,Nat.mul_comm q m,pow_mul] at shifted
    exact shifted
  by_cases two : q=2
  · exact no_square u h2 p (two ▸ e)
  by_cases three : q=3
  · exact no_cube u ux h3 p (three ▸ e)
  have ge : 5 ≤ q := by
    have := hq.two_le
    have ne : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
    omega
  obtain ⟨r,pr,dv,nd⟩ := outside d hd h2 h3 u ux uy q hq ge
  rw [e] at dv
  exact nd (pr.dvd_of_dvd_pow dv)

end OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1
