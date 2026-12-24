import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Consecutive zeros reduce to two linear congruences

Use D = lcm(p-1,4). The companion proof gives a first difference
modulo p² which is constant on each progression of step D from index
three onward. Thus we need values only at a and a+D and their immediate
successors, where a is an even simultaneous zero modulo p in the first
period. At each such a the remaining question asks whether two linear
congruences in the same unknown can both hold. There is no search
over indices in the period window for p cubed.
-/

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1_H2_R1

open OMA.S_arxiv_2608_27058

/-- Linear variation of the values along a progression, for every odd prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    let D := Nat.lcm (p-1) 4
    ∀ n : ℕ, 3 ≤ n → ∀ j : ℕ,
      (zigzag (n+j*D) : ZMod (p^2)) = zigzag n +
        ((j%p : ℕ) : ZMod (p^2)) * ((zigzag (n+D) : ZMod (p^2)) - zigzag n)

/-- At each candidate, two congruences in one unknown remain to be separated. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 47 ≤ p →
    let D := Nat.lcm (p-1) 4
    ∀ a : ℕ, 4 ≤ a → a ≤ D → Even a → p ∣ zigzag a → p ∣ zigzag (a+1) →
    ∀ t : ℕ, t < p →
      ¬ ((zigzag a : ZMod (p^2)) + t * ((zigzag (a+D) : ZMod (p^2)) - zigzag a) = 0 ∧
         (zigzag (a+1) : ZMod (p^2)) + t * ((zigzag (a+1+D) : ZMod (p^2)) - zigzag (a+1)) = 0)

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro lift check p hp hp47 _ k hk _ pair
  let D := Nat.lcm (p-1) 4
  have pos : 0 < D := Nat.lcm_pos (by omega) (by decide)
  have h2 : p ≠ 2 := by omega
  let a := (2*k-1)%D+1
  let j := (2*k-1)/D
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : a ≤ D := Nat.mod_lt _ pos
  have he : a+j*D = 2*k := by
    have := Nat.mod_add_div (2*k-1) D
    dsimp [a,j]
    rw [Nat.mul_comm _ D]
    omega
  have even : Even a := by
    have hD : 4 ∣ D := Nat.dvd_lcm_right (p-1) 4
    have h4 : 4 ∣ j*D := dvd_mul_of_dvd_right hD _
    exact even_iff_two_dvd.mpr (by omega)
  have reduce (u : ℕ) (hu : 1 ≤ u) (hd : p^2 ∣ zigzag (u+j*D)) : p ∣ zigzag u := by
    have step (i : ℕ) : zigzag (u+i*D) ≡ zigzag u [MOD p] := by
      induction i with
      | zero => simp; rfl
      | succ i ih =>
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact (R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1.zigzag_mod_prime_periodic hp h2 (u+i*D) (by omega)).trans ih
    have hd' : p ∣ zigzag (u+j*D) := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
    exact Nat.dvd_of_mod_eq_zero ((step j).symm.trans
      (show zigzag (u+j*D) ≡ 0 [MOD p] from Nat.mod_eq_zero_of_dvd hd'))
  have hx : p^2 ∣ zigzag (a+j*D) := he.symm ▸ pair.1
  have hy : p^2 ∣ zigzag (a+1+j*D) := by
    rw [show a+1+j*D=2*k+1 by omega]
    exact pair.2
  have h0 := reduce a ha hx
  have h1 := reduce (a+1) (by omega) hy
  have ha4 : 4 ≤ a := by
    rw [even_iff_two_dvd] at even
    by_contra! h
    have eq : a=2 := by omega
    rw [eq,show zigzag 2=1 by decide] at h0
    exact hp.ne_one (Nat.eq_one_of_dvd_one h0)
  apply check p hp hp47 a ha4 hb even h0 h1 (j%p) (Nat.mod_lt _ hp.pos)
  exact ⟨(lift p hp h2 a (by omega) j).symm.trans
      ((ZMod.natCast_eq_zero_iff _ _).mpr hx),
    (lift p hp h2 (a+1) (by omega) j).symm.trans
      ((ZMod.natCast_eq_zero_iff _ _).mpr hy)⟩

end OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1_H2_R1
