import OMAReductions.R_oeis_a302174_R1_H2_R1
import Mathlib

/-!
# Square classes in the even-square branch of OEIS A302174

Refines @para1lel's Darmon–Merel step in PR #188939, for the statement
by @max-otc (https://oeis.org/A302174). The target is a special case of
Darmon and Merel, Main Theorem (2), https://doi.org/10.1515/crll.1997.490.81.

Reduce to an odd prime exponent at least five or exponent nine. The gcd of
the linear factor and the geometric quotient is exactly gcd(x+y,p). Removing
it leaves two coprime squares. A recurrence for the quotient modulo eight
excludes the intermediate scale three at exponent nine and restricts the
unit scale to p ≡ 1 mod 8. At full scale the first square root must be even
when p ≡ 3 mod 4. The remaining equation in H4 is open in this reduction.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a302174_R1_H2_R1_H3_R1

/-- A two-step recurrence gives the quotient modulo eight. -/
private theorem restrictScale : ∀ p x y g r s : ℕ, (p = 9 ∨ (p.Prime ∧ 5 ≤ p)) → Odd p →
    0 < x → Odd x → Odd y → g ∣ p → Odd s → x+y = 4*g*r^2 →
    x^p + y^p = (x+y)*(g*s^2) →
    (g = 1 ∧ p % 8 = 1) ∨ (g = p ∧ (p % 4 = 1 ∨ Even r)) := by
  intro p x y g r s hp ho hx hxo hyo hg hs ha he
  have odd_sq : ∀ a : ℕ, Odd a → (a : ZMod 8)^2 = 1 := by
    rintro _ ⟨k,rfl⟩
    push_cast
    exact (show ∀ z : ZMod 8, (2*z+1)^2 = 1 by decide) k
  have hx2 := odd_sq x hxo
  have hy2 := odd_sq y hyo
  have ha' := congrArg (fun a : ℕ => (a : ZMod 8)) ha
  push_cast at ha'
  have hxy : ((x : ZMod 8) + y)*y = (x : ZMod 8) + y := by
    obtain ⟨j, hj⟩ := hyo
    rw [ha', hj]
    push_cast
    have hz : (8 : ZMod 8) = 0 := by decide
    linear_combination (g : ZMod 8) * r^2 * j * hz
  -- Advance the odd exponent by two without cancelling a nonunit modulo eight.
  have quot : ∀ n : ℕ, ∃ b : ℤ,
      (x : ℤ)^(2*n+1) + (y : ℤ)^(2*n+1) = (x+y)*b ∧
      (b : ZMod 8) + n*((x : ZMod 8)+y) = 2*n+1 := by
    intro n
    induction n with
    | zero => exact ⟨1, by ring, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      refine ⟨(x : ℤ)^2*b + (y-x)*(y : ℤ)^(2*n+1), ?_, ?_⟩
      · rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add, pow_add]
        linear_combination (x : ℤ)^2 * hb
      · push_cast
        rw [hx2, pow_succ, pow_mul, hy2, one_pow]
        linear_combination hb' - hxy + 2 * hy2
  obtain ⟨n, rfl⟩ := ho
  obtain ⟨b,hb,hb'⟩ := quot n
  have hbval : b = (g : ℤ)*s^2 := by
    apply mul_left_cancel₀ (show (x : ℤ)+y ≠ 0 by omega)
    rw [← hb]
    exact_mod_cast he
  rw [hbval] at hb'
  push_cast at hb'
  rw [odd_sq s hs, ha'] at hb'
  have hcases : g = 1 ∨ g = 2*n+1 := by
    rcases hp with hp|⟨hp,_⟩
    · have hn : n = 4 := by omega
      subst n
      have hle := Nat.le_of_dvd (by decide) hg
      have h3 : g ≠ 3 := by
        intro h
        rw [h] at hb'
        exact (show ∀ z : ZMod 8, (3:ℕ)*(1 : ZMod 8) + (4:ℕ)*(4*(3:ℕ)*z^2) ≠
          2*(4:ℕ)+1 by decide) r hb'
      interval_cases g <;> omega
    · exact (Nat.dvd_prime hp).mp hg
  rcases hcases with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have hh := (show ∀ a b : ZMod 8, 1*1+a*(4*1*b^2) = 2*a+1 → 2*a+1 = 1 by decide) n r hb'
    have hm : (2*n+1) ≡ 1 [MOD 8] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hh)
    exact hm
  · right
    refine ⟨rfl, ?_⟩
    by_cases hr : Even r
    · exact Or.inr hr
    left
    push_cast at hb'
    rw [odd_sq r (Nat.not_even_iff_odd.mp hr)] at hb'
    have hh := (show ∀ a : ZMod 8,
      (2*a+1)*1+a*(4*(2*a+1)*1) = 2*a+1 → 4*a = 0 by decide) n hb'
    have hm : 4*n ≡ 0 [MOD 8] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hh)
    unfold Nat.ModEq at hm
    omega

/-- Eliminate even exponents and compress the remaining powers. -/
def H1 : Prop :=
  ∀ k u v t : ℕ, 4 ≤ k → 0 < u → 0 < v → u.Coprime v → 0 < t →
    u^k + v^k = (2*t)^2 → ∃ p x y : ℕ, (p = 9 ∨ (p.Prime ∧ 5 ≤ p)) ∧ Odd p ∧
    0 < x ∧ 0 < y ∧ Odd x ∧ Odd y ∧ x.Coprime y ∧ x^p + y^p = (2*t)^2

/-- The common factor of the sum and the geometric quotient is determined by the exponent. -/
def H2 : Prop :=
  ∀ p x y : ℕ, Odd p → 0 < x → 0 < y → Odd x → Odd y → x.Coprime y →
    ∃ b : ℕ, x^p + y^p = (x+y)*b ∧ Odd b ∧ Nat.gcd (x+y) b = Nat.gcd (x+y) p

/-- A square product with odd second factor forces paired squares after removing the gcd. -/
def H3 : Prop :=
  ∀ a b t : ℕ, 0 < a → Odd b → 0 < t → a*b = (2*t)^2 →
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ a = 4 * Nat.gcd a b * r^2 ∧ b = Nat.gcd a b * s^2 ∧
      r.Coprime s ∧ t = Nat.gcd a b * r * s

/-- The remaining primitive equation with ordered bases and constrained square classes. -/
def H4 : Prop :=
  ∀ p x y g r s : ℕ, (p = 9 ∨ (p.Prime ∧ 5 ≤ p)) → Odd p →
    0 < x → x < y → Odd x → Odd y → x.Coprime y →
    g = Nat.gcd (x+y) p → 0 < r → 0 < s → Odd s → r.Coprime s →
    x+y = 4*g*r^2 → ((g = 1 ∧ p % 8 = 1) ∨ (g = p ∧ (p % 4 = 1 ∨ Even r))) →
    x^p + y^p ≠ (x+y)*(g*s^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a302174_R1_H2_R1.H3 := by
  intro compress factor splitSq tail k u v t hk hu hv hc ht eq
  obtain ⟨p,x,y,hp,ho,hx,hy,hxo,hyo,hxy,hpow⟩ := compress k u v t hk hu hv hc ht eq
  obtain ⟨b,hb,hbo,hg⟩ := factor p x y ho hx hy hxo hyo hxy
  obtain ⟨r,s,hr,hs,ha,hsq,hrs,_⟩ := splitSq (x+y) b t (by omega) hbo ht (hb.symm.trans hpow)
  let g := Nat.gcd (x+y) b
  have hso : Odd s := by
    rw [hsq, Nat.odd_mul, pow_two, Nat.odd_mul] at hbo
    exact hbo.2.1
  have hgp : g ∣ p := by unfold g; rw [hg]; exact Nat.gcd_dvd_right (x+y) p
  have he : x^p + y^p = (x+y)*(g*s^2) := hb.trans (congrArg ((x+y)*·) hsq)
  have cond := restrictScale p x y g r s hp ho hx hxo hyo hgp hso ha he
  rcases lt_trichotomy x y with h|h|h
  · exact tail p x y g r s hp ho hx h hxo hyo hxy hg hr hs hso hrs ha cond he
  · subst y
    rw [Nat.coprime_self] at hxy
    change x+x = 4*g*r^2 at ha
    rw [mul_assoc] at ha
    omega
  · apply tail p y x g r s hp ho hy h hyo hxo hxy.symm (by rw [add_comm]; exact hg)
      hr hs hso hrs (by rw [add_comm]; exact ha) cond
    rwa [add_comm y x, add_comm (y^p)]

end OMA.R_oeis_a302174_R1_H2_R1_H3_R1
