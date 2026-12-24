import OMAReductions.R_oeis_a249761_R1

-- Reduction of oeis-a249761.R1.H2, credit @TexanJimBo.
-- Simultaneous Lucas-Lehmer congruences for the plus and minus candidates.
--
-- Put p = F_i, q = 2^(p-1)+1, m = 2^p-1, a = 2^((p-1)/4).
-- Primality of q and m forces the SAME iterate s(p-2) to be -4 modulo q
-- and 0 modulo m. For q this uses Frobenius on 2 + sqrt(3).
-- Thus s(p-3) is one of the explicit square roots of -2 and +2
-- respectively. For i ≥ 2, Jacobi reciprocity rules out the negative
-- root modulo q because the previous iterate has to be a square root
-- of 2-a-a^3. There are just two signs left, both modulo m.
-- Each remaining problem asks for finiteness of the visits
-- to one prescribed residue modulo q*m, without any primality assumptions.
-- Only the implication from primality to these congruences is needed.

namespace OMA.R_oeis_a249761_R1_H2_R1

open scoped NumberTheorySymbols

def H1 : Prop :=
  {i : ℕ | Odd i ∧ 2 ≤ i ∧
    let p := Nat.fermatNumber i
    let q := Nat.fermatNumber (2^i)
    let m := mersenne p
    let a := (↑(2 ^ (2 ^ (2 ^ i - 2)) : ℕ) : ℤ)
    (q : ℤ) * m ∣ 3 * LucasLehmer.s (p-3) + m * (a^3+a) - 2 * q * (2*a^2)}.Finite

def H2 : Prop :=
  {i : ℕ | Odd i ∧ 2 ≤ i ∧
    let p := Nat.fermatNumber i
    let q := Nat.fermatNumber (2^i)
    let m := mersenne p
    let a := (↑(2 ^ (2 ^ (2 ^ i - 2)) : ℕ) : ℤ)
    (q : ℤ) * m ∣ 3 * LucasLehmer.s (p-3) + m * (a^3+a) - 2 * q * (-(2*a^2))}.Finite

open LucasLehmer

/-- A counterpart of the ordinary Lucas–Lehmer congruence for the other candidate.
Here q = 2^(n+2)+1, n even and positive. -/
lemma plus_trace (n q : ℕ) (prime : Nat.Prime q) (he : q = 2 ^ (n+2) + 1)
    (h8 : q % 8 = 1) (h3 : q % 3 = 2) : (s (n+1) : ZMod q) = -4 := by
  have : Fact q.Prime := ⟨prime⟩
  have h4 : q % 4 = 1 := by omega
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  have l3 : legendreSym q 3 = -1 := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl,
      ← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : (3:ℕ) ≠ 2),
      legendreSym.mod]
    rw_mod_cast [h3]
    decide
  have l2 : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h8, Nat.odd_iff.mp odd]
  have power := X.pow_ω odd l3 l2
  have et : (q+1)/2 = 2^(n+1)+1 := by rw [he, pow_succ _ (n+1)]; omega
  rw [et, pow_succ] at power
  have first : (X.ω : X q) ^ (2^(n+1)) = -X.ωb := by
    calc
      _ = ((X.ω : X q) ^ (2^(n+1)) * X.ω) * X.ωb := by rw [mul_assoc, X.ω_mul_ωb, mul_one]
      _ = _ := by rw [power, neg_one_mul]
  have second : (X.ωb : X q) ^ (2^(n+1)) = -X.ω := by
    have inv := congrArg (fun z : X q => z ^ (2^(n+1))) (X.ω_mul_ωb (q:=q))
    rw [mul_pow, first, one_pow] at inv
    calc
      _ = ((X.ω : X q) * X.ωb) * X.ωb ^ (2^(n+1)) := by rw [X.ω_mul_ωb, one_mul]
      _ = _ := by rw [mul_assoc, show (X.ωb : X q) * X.ωb ^ (2^(n+1)) = -1 by
                    rw [neg_mul, neg_eq_iff_eq_neg] at inv; exact inv]; ring
  rw [← X.fst_intCast, X.closed_form, first, second]
  change -(2:ZMod q) + -2 = -4
  ring

lemma minus_trace (n m : ℕ) (prime : Nat.Prime m) (he : m = 2^(n+3)-1) :
    (s (n+1) : ZMod m) = 0 := by
  subst m
  have hh := lucas_lehmer_necessity (n+3) (by omega) prime
  dsimp [LucasLehmerTest, lucasLehmerResidue] at hh
  rw [sZMod_eq_s (n+1)] at hh
  exact hh

lemma values (n q m a : ℕ) (pq : Nat.Prime q) (pm : Nat.Prime m)
    (eq : q = 2^(n+2)+1) (em : m = 2^(n+3)-1) (ea : 2^(n+2) = a^4)
    (even : Even a) :
    ((s n : ZMod q) = (a : ZMod q)^3 + a ∨ (s n : ZMod q) = -((a : ZMod q)^3 + a)) ∧
    ((s n : ZMod m) = 2 * (a : ZMod m)^2 ∨ (s n : ZMod m) = -(2 * (a : ZMod m)^2)) := by
  have : Fact q.Prime := ⟨pq⟩
  have : Fact m.Prime := ⟨pm⟩
  have e : q = a^4 + 1 := by rw [eq, ea]
  have b : m+1 = 2*a^4 := by
    rw [em, pow_succ _ (n+2), ea]
    have ha : 0 < a^4 := ea ▸ by exact pow_pos (by decide) _
    omega
  have h8 : q % 8 = 1 := by
    obtain ⟨k,hk⟩ := even
    rw [e, hk, show (k+k)^4 + 1 = 8*(2*k^4)+1 by ring]
    simp
  have h3 : q % 3 = 2 := by
    have hn : ¬3 ∣ a := by
      intro d
      have t : 3 ∣ 2^(n+2) := ea.symm ▸ dvd_pow d (by decide : 4 ≠ 0)
      exact (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow t)
    have hh : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rw [e, Nat.add_mod, Nat.pow_mod]
    rcases hh with h | h <;> rw [h]
  have f := plus_trace n q pq eq h8 h3
  have g := minus_trace n m pm em
  rw [s] at f g
  push_cast at f g
  have a4 : (a : ZMod q)^4 + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a ^ 4 + 1) q).mpr (dvd_of_eq e)
  have m4 : 2*(a : ZMod m)^4 = 1 := by
    have h := congrArg (fun b : ℕ => (b : ZMod m)) b.symm
    push_cast at h
    simpa using h
  constructor
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination f - ((a : ZMod q)^2 + 2) * a4
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination g - 2 * m4

/-- Since 2q - m = 3, clearing the small denominator makes the two
congruences a single divisibility test with no modular inverses. -/
lemma combine {q m : ℕ} {x r t : ℤ} (link : m + 3 = 2 * q)
    (hq : (x : ZMod q) = r) (hm : (x : ZMod m) = t) :
    (q : ℤ) * m ∣ 3 * x + m * r - 2 * q * t := by
  have dq : (q : ℤ) ∣ x - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hq, sub_self]
  have dm : (m : ℤ) ∣ x - t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hm, sub_self]
  obtain ⟨u, hu⟩ := dq
  obtain ⟨v, hv⟩ := dm
  refine ⟨2*v-u, ?_⟩
  have e : (3 : ℤ) = 2*q - m := by omega
  rw [e]
  linear_combination 2 * (q : ℤ) * hv - (m : ℤ) * hu


lemma jac_congr {u v : ℤ} {b : ℕ} (h : (b : ℤ) ∣ u - v) : J(u | b) = J(v | b) :=
  (jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr h)).symm

/-- A composite modulus is allowed. The congruence class a = 16 mod 24
is enough to distinguish the signs of the two explicit roots of -2. -/
lemma sign_jacobi (a q : ℕ) (eq : q = a^4+1) (h8 : a % 8 = 0) (h3 : a % 3 = 1) :
    J(2 - ((a : ℤ)^3 + a) | q) = -1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a = 24*k+16 := ⟨a/24, by omega⟩
  let A := 24*k+15
  let B := 288*k^2+396*k+137
  let C := 24*k+17
  have A8 : A % 8 = 7 := by unfold A; omega
  have Ao : Odd A := Nat.odd_iff.mpr (by omega)
  have B4 : B % 4 = 1 := by unfold B; omega
  have B3 : B % 3 = 2 := by unfold B; omega
  have Bo : Odd B := Nat.odd_iff.mpr (by omega)
  have Co : Odd C := Nat.odd_iff.mpr (by unfold C; omega)
  have q8 : q % 8 = 1 := by rw [eq, Nat.add_mod, Nat.pow_mod, h8]
  have q4 : q % 4 = 1 := by omega
  have qo : Odd q := Nat.odd_iff.mpr (by omega)
  have J1 : J(A | q) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' Ao q4]
    have qr : (A : ℤ) ∣ (q : ℤ) - 2 := by
      refine ⟨(a:ℤ)^3+a^2+a+1, ?_⟩
      rw [eq, hk]; unfold A; push_cast; ring
    rw [jac_congr qr, jacobiSym.at_two Ao, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [A8, Nat.odd_iff.mp Ao]
  have J2 : J(3 | B) = -1 := by
    rw [show (3:ℤ) = (↑(3:ℕ):ℤ) from rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd (3:ℕ)) B4,
      jacobiSym.mod_left]
    rw_mod_cast [B3]
    norm_num
    rfl
  have J3 : J(C | B) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' Co B4]
    have cr : (C : ℤ) ∣ (B : ℤ) - 1 := by
      refine ⟨12*(k:ℤ)+8, ?_⟩
      unfold C B; push_cast; ring
    rw [jac_congr cr, jacobiSym.one_left]
  have J4 : J(B | q) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' Bo q4]
    have br : (B : ℤ) ∣ (q : ℤ) - 3*C := by
      refine ⟨2*((a:ℤ)^2-a-1), ?_⟩
      rw [eq,hk]; unfold C B; push_cast; ring
    rw [jac_congr br, jacobiSym.mul_left, J2, J3, mul_one]
  have decomp : 2 - ((a:ℤ)^3+a) = -2 * A * B := by
    rw [hk]; unfold A B; push_cast; ring
  rw [decomp, jacobiSym.mul_left, jacobiSym.mul_left, J1, J4,
    jacobiSym.neg _ qo, jacobiSym.at_two qo, ZMod.χ₄_nat_eq_if_mod_four,
    ZMod.χ₈_nat_eq_if_mod_eight]
  simp [q8, q4, Nat.odd_iff.mp qo]

lemma powers (i : ℕ) (hi : 2 ≤ i) :
    let a : ℕ := 2 ^ (2 ^ (2 ^ i - 2))
    a % 8 = 0 ∧ a % 3 = 1 := by
  have h : 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have l : 4 ≤ 2 ^ (2^i-2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2^i-2)
  intro a
  constructor
  · exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ 2^(2^i-2)))
  · have ev : Even (2^(2^i-2) : ℕ) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨k, hk⟩ := ev
    unfold a
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod, show 2^2 % 3 = 1 by rfl, one_pow]
    rfl

/-- If s n is the negative root, the preceding term squares to 2-a-a³,
which has Jacobi symbol -1. No primality of q is needed for this exclusion. -/
lemma exclude_neg {n q a : ℕ} (hn : 0 < n) (eq : q = a^4+1)
    (h8 : a % 8 = 0) (h3 : a % 3 = 1)
    (f : (s n : ZMod q) = -((a : ZMod q)^3 + a)) : False := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (sign_jacobi a q eq h8 h3)
  refine ⟨(s k : ZMod q), ?_⟩
  rw [s] at f
  push_cast at f ⊢
  linear_combination -f

/-- The only two remaining remainders, distinguished by the sign modulo m. -/
lemma signs (i : ℕ) (hi : 2 ≤ i) (pq : (Nat.fermatNumber (2^i)).Prime)
    (pm : (mersenne (Nat.fermatNumber i)).Prime) :
    let n := Nat.fermatNumber i - 3
    let q := Nat.fermatNumber (2^i)
    let m := mersenne (Nat.fermatNumber i)
    let a := (↑(2 ^ (2 ^ (2 ^ i - 2)) : ℕ) : ℤ)
    ∃ t : ℤ, (t = 2*a^2 ∨ t = -(2*a^2)) ∧
      (q : ℤ) * m ∣ 3 * s n + m * (a^3+a) - 2 * q * t := by
  intro n q m a
  have h : 2 ≤ 2 ^ i := Nat.le_self_pow (by omega) 2
  have hp := Nat.three_le_fermatNumber i
  have en : n + 3 = Nat.fermatNumber i := by unfold n; omega
  have e2 : n + 2 = 2 ^ (2 ^ i) := by unfold Nat.fermatNumber at en; omega
  have eq : q = 2^(n+2)+1 := by rw [e2]; rfl
  have em : m = 2^(n+3)-1 := by rw [en]; rfl
  have ea : 2^(n+2) = (2 ^ (2 ^ (2 ^ i - 2)))^4 := by
    rw [e2, ← pow_mul, show (2:ℕ) ^ (2^i-2) * 4 = 2 ^ (2^i) by
      rw [show (4:ℕ) = 2^2 by rfl, ← pow_add, Nat.sub_add_cancel h]]
  have ev : Even (2 ^ (2 ^ (2 ^ i - 2)) : ℕ) :=
    even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))
  have link : m + 3 = 2 * q := by
    have ht : 0 < 2^(n+2) := by positivity
    rw [eq, em, pow_succ _ (n+2)]
    omega
  obtain ⟨fq, fm⟩ := values n q m _ pq pm eq em ea ev
  have rq : (s n : ZMod q) = ↑(a^3+a) := by
    rcases fq with f|f
    · unfold a; push_cast at f ⊢; exact f
    · have hh : 4 ≤ (2:ℕ) ^ (2 ^ i) := Nat.pow_le_pow_right (by decide : 0 < 2) h
      obtain ⟨h8,h3⟩ := powers i hi
      exact (exclude_neg (by omega : 0 < n) (eq.trans (congrArg (·+1) ea)) h8 h3 f).elim
  have tm : ∃ t : ℤ, (t = 2*a^2 ∨ t = -(2*a^2)) ∧ (s n : ZMod m) = t := by
    rcases fm with f|f
    · exact ⟨_, Or.inl rfl, by unfold a; push_cast at f ⊢; exact f⟩
    · exact ⟨_, Or.inr rfl, by unfold a; push_cast at f ⊢; exact f⟩
  obtain ⟨t, ht, ft⟩ := tm
  exact ⟨t, ht, combine link rq ft⟩


theorem main : H1 → H2 → OMA.R_oeis_a249761_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  apply ((Set.finite_Iio (2 : ℕ)).union (h1.union h2)).subset
  rintro i ⟨hi, _, pq, pm⟩
  rcases lt_or_ge i 2 with small | large
  · exact Or.inl small
  obtain ⟨t,ht,hd⟩ := signs i large pq pm
  rcases ht with rfl | rfl
  · exact Or.inr (Or.inl ⟨hi, large, hd⟩)
  · exact Or.inr (Or.inr ⟨hi, large, hd⟩)

end OMA.R_oeis_a249761_R1_H2_R1
