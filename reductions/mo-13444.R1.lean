import OMAStatements.S_mo_13444

namespace ExponentialPrimeDivisors

private def FirstHit (p : ℕ) : Prop := 3 < p ∧ p.Prime ∧ ∃ n, p ∣ 2^n+3

private def SquareHit (p : ℕ) : Prop := p.Prime ∧ ∃ n, p^2 ∣ 2^n+3

private def Wieferich (p : ℕ) (a : ℤ) : Prop :=
  (a : ZMod (p^2)) ^ (p-1) = 1

private def Obstructed (p : ℕ) : Prop :=
  FirstHit p ∧ Wieferich p 2 ∧ ¬Wieferich p (-3)

private theorem divides_iff (p n : ℕ) :
    p ∣ 2^n+3 ↔ (2 : ZMod p)^n = -3 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact add_eq_zero_iff_eq_neg

private theorem cast_small_ne {p a : ℕ} (ha : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 :=
  fun h => (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff a p).mp h)

private theorem fermat (p : ℕ) [hp : Fact p.Prime] {a : ZMod p} (h : a ≠ 0) :
    a^(p-1) = 1 := by
  apply mul_right_cancel₀ h
  rw [← pow_succ, one_mul, Nat.sub_add_cancel hp.out.one_le, ZMod.pow_card]

private theorem first_hits_infinite : {p : ℕ | FirstHit p}.Infinite := by
  intro bounded
  obtain ⟨B, bound⟩ := bounded.bddAbove
  let n := (B+3).factorial
  let N := 2^n+3
  have n0 : n ≠ 0 := Nat.factorial_ne_zero _
  have N1 : N ≠ 1 := ne_of_gt ((by decide : 1 < (3 : ℕ)).trans_le (Nat.le_add_left 3 _))
  let p := N.minFac
  have pp : p.Prime := Nat.minFac_prime N1
  have d : p ∣ 2^n+3 := Nat.minFac_dvd N
  have e := (divides_iff p n).mp d
  have pgt : 3 < p := by
    by_contra! h
    interval_cases p
    · exact (by decide : ¬Nat.Prime 0) pp
    · exact (by decide : ¬Nat.Prime 1) pp
    · have lhs : (2 : ZMod 2)^n = 0 := by
        rw [show (2 : ZMod 2) = 0 by decide, zero_pow n0]
      rw [lhs] at e
      exact (by decide : (0 : ZMod 2) ≠ -3) e
    · have rhs : (-3 : ZMod 3) = 0 := by decide
      exact (pow_ne_zero n (by decide : (2 : ZMod 3) ≠ 0)) (e.trans rhs)
  have ple : p ≤ B := bound (show p ∈ {p : ℕ | FirstHit p} from ⟨pgt, pp, n, d⟩)
  have pdiv : p-1 ∣ n := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨m, eq⟩ := pdiv
  let _ : Fact p.Prime := ⟨pp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_two] using cast_small_ne (a := 2) (by decide) (by omega : 2 < p)
  rw [eq, pow_mul, fermat p two, one_pow] at e
  have four : (4 : ZMod p) = 0 := by linear_combination e
  have pd4 : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp four
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  have pge : 4 ≤ p := by omega
  have peq : p = 4 := le_antisymm (Nat.le_of_dvd (by decide) pd4) pge
  exact (by decide : ¬Odd (4 : ℕ)) (peq ▸ odd)

private theorem integer_witness {p : ℕ} {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : ∃ t : ℤ, a = b + (p : ℤ)*t := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp h.symm
  exact ⟨t, by linarith only [ht]⟩

private theorem square_characteristic (p : ℕ) : (p : ZMod (p^2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private theorem cast_square_zero (p : ℕ) (t : ℤ) :
    ((p : ZMod (p^2)) * (t : ZMod (p^2))) ^ 2 = 0 := by
  rw [mul_pow, square_characteristic, zero_mul]

private theorem pow_linear_one_more {R : Type*} [CommRing R] (x u : R)
    (hu : u*u = 0) (k : ℕ) :
    (x+u)^(k+1) = x^(k+1) + (↑(k+1) : R)*x^k*u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+u) (k+1), ih, pow_succ x (k+1), pow_succ x k]
    push_cast
    linear_combination (norm := ring) ((k : R)+1)*x^k*hu

private theorem pow_linear {R : Type*} [CommRing R] (x u : R) (hu : u^2 = 0) (k : ℕ) :
    (x+u)^k = x^k + (k : R)*x^(k-1)*u := by
  cases k with
  | zero => simp
  | succ k => exact pow_linear_one_more x u (by simpa only [pow_two] using hu) k

private theorem two_ne {p : ℕ} (pgt : 3 < p) : (2 : ZMod p) ≠ 0 := by
  simpa only [Nat.cast_two] using cast_small_ne (a := 2) (by decide) (by omega : 2 < p)

private theorem neg_three_ne {p : ℕ} (pgt : 3 < p) : (-3 : ZMod p) ≠ 0 := by
  have h : (3 : ZMod p) ≠ 0 := by
    simpa using cast_small_ne (a := 3) (by decide) pgt
  exact neg_ne_zero.mpr h

private theorem lift_by_correction {p : ℕ} (pgt : 3 < p) [Fact p.Prime] {n : ℕ}
    (hn : (2 : ZMod p)^n = -3) (hnw : ¬Wieferich p 2) :
    ∃ m, (2 : ZMod (p^2))^m = -3 := by
  obtain ⟨r, hr⟩ := integer_witness (p := p) (a := (2:ℤ)^n) (b := -3) (by simpa using hn)
  have ff := fermat p (two_ne pgt)
  obtain ⟨t, ht⟩ := integer_witness (p := p) (a := (2:ℤ)^(p-1)) (b := 1) (by simpa using ff)
  have tne : (t : ZMod p) ≠ 0 := by
    intro tzero
    obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp tzero
    have eq : (2:ℤ)^(p-1) = 1 + (p : ℤ)^2*j := by rw [ht, hj]; ring
    apply hnw
    have ce := congrArg (Int.castRingHom (ZMod (p^2))) eq
    simpa [Wieferich, square_characteristic p] using ce
  let z : ZMod p := -(r : ZMod p)/((-3 : ZMod p) * (t : ZMod p))
  let k : ℕ := z.val
  have hk : (k : ZMod p) = z := ZMod.natCast_zmod_val z
  have coefficient : ((r + (k : ℤ)*(-3)*t : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hk]
    have nz := mul_ne_zero (neg_three_ne pgt) tne
    have hz : z * ((-3 : ZMod p) * (t : ZMod p)) = -(r : ZMod p) :=
      div_mul_cancel₀ _ nz
    rw [mul_assoc, hz, add_neg_cancel]
  obtain ⟨j, hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp coefficient
  let R := ZMod (p^2)
  have Hn : (2 : R)^n = -3 + (p : R)*(r : R) := by
    simpa using congrArg (Int.castRingHom R) hr
  have Ht : (2 : R)^(p-1) = 1 + (p : R)*(t : R) := by
    simpa using congrArg (Int.castRingHom R) ht
  have Hj : (r : R) + (k : R)*(-3)*(t : R) = (p : R)*(j : R) := by
    have hc : (r : R) + -((k : R)*3*(t : R)) = (p : R)*(j : R) := by
      simpa using congrArg (Int.castRingHom R) hj
    linear_combination (norm := ring) hc
  refine ⟨n+(p-1)*k, ?_⟩
  change (2 : R)^(n+(p-1)*k) = -3
  rw [pow_add, pow_mul, Hn, Ht, pow_linear 1 _ (cast_square_zero p t), one_pow, one_pow, mul_one]
  calc
    (-3 + (p : R)*(r : R)) * (1+(k : R)*((p:R)*(t:R))) =
      -3 + (p:R)*((r:R)+(k:R)*(-3)*(t:R)) := by
        linear_combination (norm := ring) ((r:R)*(k:R)*(t:R)) * square_characteristic p
    _ = -3 := by rw [Hj, ← mul_assoc, ← pow_two, square_characteristic, zero_mul, add_zero]

private theorem lift_by_target {p : ℕ} (pgt : 3 < p) {n : ℕ}
    (hn : (2 : ZMod p)^n = -3) (hw : Wieferich p (-3)) :
    ∃ m, (2 : ZMod (p^2))^m = -3 := by
  obtain ⟨r, hr⟩ := integer_witness (p := p) (a := (2 : ℤ)^n) (b := -3) (by simpa using hn)
  let R := ZMod (p^2)
  have Hn : (2 : R)^n = -3 + (p : R)*(r : R) := by
    simpa using congrArg (Int.castRingHom R) hr
  refine ⟨n*p, ?_⟩
  change (2 : R)^(n*p) = -3
  rw [pow_mul, Hn, pow_linear _ _ (cast_square_zero p r)]
  have no : (p : R)*(-3 : R)^(p-1)*((p : R)*(r : R)) = 0 := by
    linear_combination (norm := ring) ((-3 : R)^(p-1)*(r : R)) * square_characteristic p
  rw [no, add_zero]
  have hw' : (-3 : R)^(p-1) = 1 := by simpa [R, Wieferich] using hw
  calc
    (-3 : R)^p = (-3 : R)^(p-1+1) := congrArg (fun k : ℕ => (-3 : R)^k) (by omega)
    _ = -3 := by rw [pow_succ, hw', one_mul]

private theorem target_necessary {p : ℕ} {n : ℕ}
    (hn : (2 : ZMod (p^2))^n = -3) (hw : Wieferich p 2) :
    Wieferich p (-3) := by
  have hw' : (2 : ZMod (p^2))^(p-1) = 1 := by simpa [Wieferich] using hw
  unfold Wieferich
  calc
    ((-3 : ℤ) : ZMod (p^2)) ^ (p-1) = ((2 : ZMod (p^2))^n) ^ (p-1) := by simp [hn]
    _ = ((2 : ZMod (p^2))^(p-1))^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = 1 := by rw [hw', one_pow]

/-- An ordinary divisor above three lifts exactly when it is non-Wieferich to
base two or the target lies in the Teichmüller subgroup. -/
theorem square_criterion {p : ℕ} (hp : FirstHit p) :
    SquareHit p ↔ ¬Wieferich p 2 ∨ Wieferich p (-3) := by
  obtain ⟨gt, pp, n, dn⟩ := hp
  let _ : Fact p.Prime := ⟨pp⟩
  constructor
  · rintro ⟨_, m, dm⟩
    by_cases hw : Wieferich p 2
    · exact Or.inr (target_necessary ((divides_iff (p^2) m).mp dm) hw)
    · exact Or.inl hw
  · intro h
    apply And.intro pp
    obtain ⟨m, hm⟩ := h.elim
      (fun hnw => lift_by_correction gt ((divides_iff p n).mp dn) hnw)
      (fun hw => lift_by_target gt ((divides_iff p n).mp dn) hw)
    exact ⟨m, (divides_iff (p^2) m).mpr hm⟩

end ExponentialPrimeDivisors

namespace OMA.R_mo_13444_R1

open ExponentialPrimeDivisors

/-! The elementary lifting observation in the question asks for a way around
base-two Wieferich primes. The exact obstruction also requires a failure of
the corresponding base-minus-three congruence. Ordinary prime divisors are
unbounded, by an exponent divisible by every small prime's Fermat exponent. -/

def H1 : Prop := {p : ℕ | Obstructed p ∧ p % 4 = 1}.Finite

def H2 : Prop := {p : ℕ | Obstructed p ∧ p % 4 = 3}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_13444.main := by
  intro h1 h2 hf
  change {p : ℕ | SquareHit p}.Finite at hf
  apply first_hits_infinite
  refine (hf.union (h1.union h2)).subset ?_
  intro p hp
  change FirstHit p at hp
  by_cases yes : SquareHit p
  · exact Or.inl yes
  · have fail : ¬(¬Wieferich p 2 ∨ Wieferich p (-3)) := fun h =>
      yes ((square_criterion hp).mpr h)
    have obs : Obstructed p := ⟨hp, by tauto, by tauto⟩
    have odd := hp.2.1.odd_of_ne_two (by have := hp.1; omega)
    have rem : p % 4 = 1 ∨ p % 4 = 3 := by
      obtain ⟨k, hk⟩ := odd
      omega
    exact Or.inr (rem.elim (fun h => Or.inl ⟨obs,h⟩) (fun h => Or.inr ⟨obs,h⟩))

end OMA.R_mo_13444_R1
