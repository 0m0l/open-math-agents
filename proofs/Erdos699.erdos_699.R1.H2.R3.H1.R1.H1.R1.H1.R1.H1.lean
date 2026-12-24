import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H1_R1

-- Credit: @Cameron-Lyons
-- This is the quadratic alternative isolated by @minimumnz.
-- Related work: @RainRat's exclude_second_pell in
-- proofs/Erdos699.erdos_699.R2.H2.R1.H2.lean for exponents 2 or 4 modulo 6.
-- The descent here works for every exponent at least three.

namespace Quadratic699

/-- The orbit of the positive minimal solution modulo lcm(16,7). -/
private def orbit : List (ℕ × ℕ) :=
  [(1,1), (5,3), (19,11), (71,41), (41,41), (93,11), (107,3), (111,1)]

private theorem closed : ∀ z ∈ orbit,
    ((2*z.1 + 3*z.2) % 112, (z.1 + 2*z.2) % 112) ∈ orbit := by
  decide +kernel

private theorem advance (x y : ℕ) (h : (x % 112, y % 112) ∈ orbit) :
    ((2*x + 3*y) % 112, (x + 2*y) % 112) ∈ orbit := by
  have a : (2*x + 3*y) % 112 = (2*(x%112) + 3*(y%112)) % 112 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 3, Nat.add_mod (2 * (x%112))]
  have b : (x + 2*y) % 112 = (x%112 + 2*(y%112)) % 112 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (x%112)]
    norm_num [Nat.mul_mod, Nat.mod_mod]
  rw [a,b]
  exact closed _ h

/-- Multiplying x+y√3 by 2−√3 preserves norm −2 and decreases y
until the minimal positive solution (1,1) is reached. -/
private theorem residues (x y : ℕ) (hy : 0 < y) (h : x^2 + 2 = 3*y^2) :
    (x % 112, y % 112) ∈ orbit := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases h1 : y = 1
    · subst y
      have hx : x = 1 := by nlinarith
      subst x
      decide
    have h2 : 2 ≤ y := by omega
    have hyx : y < x := by
      by_contra! le
      nlinarith [Nat.pow_le_pow_left le 2]
    have hx2 : x < 2*y := by
      by_contra! le
      nlinarith [Nat.pow_le_pow_left le 2]
    have hxy : 3*y ≤ 2*x := by
      by_contra! lt
      nlinarith [Nat.pow_le_pow_left lt.le 2]
    let u := 2*x - 3*y
    let v := 2*y - x
    have huv : u^2 + 2 = 3*v^2 := by
      zify [u, v, hxy, hx2.le] at h ⊢
      nlinarith
    have hv : 0 < v := by unfold v; omega
    have hv' : v < y := by unfold v; omega
    have back := advance u v (ih v hv' u hv huv)
    have e1 : 2*u + 3*v = x := by unfold u v; omega
    have e2 : u + 2*v = y := by unfold u v; omega
    rwa [e1,e2] at back

private theorem powMod (b : ℕ) :
    2^b % 7 = 1 ∨ 2^b % 7 = 2 ∨ 2^b % 7 = 4 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h|h <;> rw [h] <;> decide

/-- No positive k satisfies 3k(k−1) = (n−1)(n−2) at a power of two n ≥ 8. -/
theorem exclude (e k : ℕ) (he : 3 ≤ e) (hk : 0 < k)
    (h : 3*(k*(k-1)) = (2^e-1)*(2^e-2)) : False := by
  have hn : 8 ≤ 2^e := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) he
  have h1 : 1 ≤ 2^e := by omega
  have h2 : 2 ≤ 2^e := by omega
  have h3 : 3 ≤ 2*2^e := by omega
  have h4 : 1 ≤ 2*k := by omega
  have hh : (2*2^e-3)^2 + 2 = 3*(2*k-1)^2 := by
    zify [h1, h2, h3, h4, hk] at h ⊢
    nlinarith
  have mem := residues _ _ (by omega) hh
  have div : 16 ∣ 2*2^e := by
    rw [← pow_succ']
    exact pow_dvd_pow 2 (show 4 ≤ e+1 by omega)
  have rule : ∀ z ∈ orbit, (z.1 + 3) % 16 = 0 → (z.1 + 3) % 7 = 5 := by
    decide +kernel
  have bad : ((2*2^e-3) % 112 + 3) % 7 = 5 := rule _ mem (by dsimp; omega)
  have good := powMod (e+1)
  rw [pow_succ'] at good
  omega

end Quadratic699

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro a j k M ha hj hjk hn hM hquad
  exfalso
  apply Quadratic699.exclude (2*a) k (by omega) (by omega)
  rw [← hn, hM, show 2*M+2-1 = 2*M+1 by omega, show 2*M+2-2 = 2*M by omega, hquad]
  ring
