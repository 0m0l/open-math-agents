import OMAReductions.R_oeis_a399358_R1

-- Credit: @sturdy4days. The binomial point-count reduction is by @SantaDemolisher.
/-!
The two independent arithmetic inputs are the binomial congruence of Hudson and Williams
(Trans. AMS 281 (1984), equation (9.1), with normalization (4.4)), and a cubic character
at 7. In the second input the two possible square roots are distinguished below
by quadratic reciprocity at 7. See Silverman and Stange, arXiv:0912.1831,
Lemma 32(b), for the relevant cubic reciprocity law in the Eisenstein integers.
-/
namespace OMA.R_oeis_a399358_R1_H2_R1

/-- Quadratic reciprocity changes the sign at the two primes congruent to
three modulo four, while the class of p modulo seven is the square one. -/
private theorem seven_nonsquare (p : ℕ) [Fact p.Prime] (h : p % 84 = 43) :
    ∀ y : ZMod p, y^2 ≠ 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp4 : p % 4 = 3 := by omega
  have hp7 : p % 7 = 1 := by omega
  have flip := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
    (p := p) (q := 7) hp4 (by decide) (by omega)
  intro y hy
  have hsq : IsSquare ((7 : ℕ) : ZMod p) := ⟨y, by simpa [pow_two] using hy.symm⟩
  apply flip.mp hsq
  rw [← ZMod.natCast_mod p 7, hp7, Nat.cast_one]
  exact ⟨1, by simp⟩

/-- The Hudson–Williams binomial congruence with the choice of sign `x ≡ 1 (mod 3)`. -/
def H1 : Prop := ∀ p x y : ℕ, p.Prime → p % 6 = 1 → p = x^2 + 3*y^2 → x % 3 = 1 →
  Nat.ModEq p (((p-1)/2).choose ((p-1)/6)) (2*x)

/-- The cubic character of 7 along the quadratic family of primes. -/
def H2 : Prop := ∀ t : ℕ, let p := 7056*t^2+1092*t+43
  p.Prime → Nat.ModEq p (7^((p-1)/3)) (84*t+6)

theorem main : H1 → H2 → OMA.R_oeis_a399358_R1.H2 := by
  intro binomial cubic t
  let p := 7056*t^2+1092*t+43
  change p.Prime → Nat.ModEq p (((p-1)/2).choose ((p-1)/3) * 7^((p-1)/6)) (168*t+13)
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have h84 : p % 84 = 43 := by dsimp [p]; omega
  have h6 : p % 6 = 1 := by omega
  have hform : p = (42*t+4)^2+3*(42*t+3)^2 := by dsimp [p]; ring
  have hc := binomial p (42*t+4) (42*t+3) hp h6 hform (by omega)
  have hsym : ((p-1)/2).choose ((p-1)/3) = ((p-1)/2).choose ((p-1)/6) := by
    rw [← show (p-1)/2 - (p-1)/3 = (p-1)/6 by omega,
      Nat.choose_symm (by omega : (p-1)/3 ≤ (p-1)/2)]
  let a : ZMod p := 84*(t : ZMod p)+7
  let z : ZMod p := 7^((p-1)/6)
  have zero : (7056 : ZMod p)*(t : ZMod p)^2+1092*t+43 = 0 := by
    calc
      _ = ((7056*t^2+1092*t+43 : ℕ) : ZMod p) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self p
  have rel : a^2-a+1 = 0 := by dsimp [a]; linear_combination zero
  have hcu : Nat.ModEq p (7^((p-1)/3)) (84*t+6) := cubic t hp
  have hzc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hcu
  push_cast at hzc
  have square : z^2 = a-1 := by
    dsimp [z, a]
    rw [← pow_mul, show (p-1)/6*2 = (p-1)/3 by omega, hzc]
    ring
  have sign : legendreSym p 7 = -1 := by
    apply (legendreSym.eq_neg_one_iff p).mpr
    rintro ⟨y, hy⟩
    exact seven_nonsquare p h84 y (by simpa [pow_two] using hy.symm)
  have cube : z^3 = -1 := by
    dsimp [z]
    rw [← pow_mul, show (p-1)/6*3 = p/2 by omega]
    simpa [sign] using (legendreSym.eq_pow p 7).symm
  have unit : a*(a-1) = -1 := by linear_combination rel
  have nonzero : a-1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at unit
    exact zero_ne_one ((neg_eq_zero.mp unit.symm).symm)
  have root : z = a := by
    apply mul_right_cancel₀ nonzero
    calc
      z*(a-1) = z^3 := by rw [← square]; ring
      _ = a*(a-1) := cube.trans unit.symm
  have hbin := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hc
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [hsym]
  push_cast at hbin ⊢
  rw [hbin, show (7 : ZMod p)^((p-1)/6) = a from root]
  dsimp [a] at rel ⊢
  linear_combination rel

end OMA.R_oeis_a399358_R1_H2_R1
