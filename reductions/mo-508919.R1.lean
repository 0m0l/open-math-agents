import OMAStatements.S_mo_508919
import Mathlib

/-!
# Finite divisor tests for the cubic in MathOverflow 508919

Fedor Petrov and Bogdan Grechuk derived the restriction on x modulo 48.
Guruprasad introduced t from y² = 2 + tx and rewrote the second square.
These arguments appear in comments 1326243, 1326262, and 1326308 at
https://mathoverflow.net/questions/508919. Thomas Browning's Pell search
in comment 1326574 uses the different parameter x − 3t.

Here the difference of two squares splits 9t² − 4t + 24 into two signed
integer factors. For each t their product is positive, so listing its
positive and negative divisors gives every pair. The congruences impose
integrality of the recovered coordinates and encode x modulo 48.
Every permissible factor pair consists of residues 11 and 23 modulo 48;
the two signed factors have the same sign as t. Conversely, selecting one
positive divisor congruent to 11 modulo 48 when t is positive, or to 37
when t is negative, enforces both congruence tests automatically. The
only remaining test is a single square for that divisor, and recoverSingle
reconstructs a solution from it. Prime discriminants are excluded outright.
The two infinite ranges t = 24n + 17 and t = -(24n + 7) remain open.
-/

/-!
Thomas Browning wrote down the factor involving 3x−1 and 9z²+53; Vepir
used the prime-by-prime character conditions to sieve small x.
https://mathoverflow.net/questions/508919#comment1326574_508919
https://mathoverflow.net/questions/508919#comment1350770_508919

Here quadratic reciprocity turns that condition into a sign-dependent filter
on x modulo 53. The exceptional ramified coefficient cannot be divisible
by the square of 53.
-/

namespace GrechukCharacter

/-- Directly reducing the cubic at the other coefficient gives (3z)² ≡ −53. -/
theorem coefficientDivides {x y z : ℤ} (h : (3*x-1)*y^2+x*z^2=x^3-2) :
    (3*x-1) ∣ (3*z)^2+53 := by
  refine ⟨9*x^2+3*x+1-27*y^2-9*z^2, ?_⟩
  linear_combination 27*h

private theorem signedCharacter {m : ℕ} {z : ℤ}
    (ho : Odd m) (hd : (m : ℤ) ∣ (3*z)^2+53) :
    ZMod.χ₄ m * jacobiSym (m : ℤ) 53 = jacobiSym (3*z) m ^ 2 := by
  have he : (-53 : ℤ) ≡ (3*z)^2 [ZMOD m] := Int.modEq_iff_dvd.mpr (by
    simpa [sub_neg_eq_add] using hd)
  have hj := jacobiSym.mod_left' he
  rw [jacobiSym.neg (53 : ℤ) ho, jacobiSym.pow_left] at hj
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four (a := 53) (by decide) ho
  push_cast at hr
  rw [hr] at hj
  exact hj

/-- For solutions with x ≡ 34 modulo 48, the sign of x forces the quadratic
character of 3x−1 modulo 53, with 0 allowed when 53 divides 3x−1. -/
theorem signTest {x y z : ℤ} (hx : x%48=34) (h : (3*x-1)*y^2+x*z^2=x^3-2) :
    (0<x → 0 ≤ jacobiSym (3*x-1) 53) ∧
    (x<0 → jacobiSym (3*x-1) 53 ≤ 0) := by
  let m := (3*x-1).natAbs
  have hmabs : (m : ℤ) = |3*x-1| := Int.natCast_natAbs _
  have hdiv := coefficientDivides h
  constructor
  · intro hp
    have hm : (m : ℤ) = 3*x-1 := by rw [hmabs,abs_of_pos (by omega)]
    have ho : Odd m := Nat.odd_iff.mpr (by omega)
    have eq := signedCharacter ho (by rw [hm]; exact hdiv)
    rw [ZMod.χ₄_nat_one_mod_four (by omega),one_mul,hm] at eq
    nlinarith only [eq, sq_nonneg (jacobiSym (3*z) m)]
  · intro hn
    have hm : (m : ℤ) = -(3*x-1) := by rw [hmabs,abs_of_neg (by omega)]
    have ho : Odd m := Nat.odd_iff.mpr (by omega)
    have eq := signedCharacter ho (by rw [hm,neg_dvd]; exact hdiv)
    rw [ZMod.χ₄_nat_three_mod_four (by omega),hm,jacobiSym.neg _ (by decide : Odd 53),
      ZMod.χ₄_nat_one_mod_four (by decide : 53%4=1),one_mul] at eq
    nlinarith only [eq, sq_nonneg (jacobiSym (3*z) m)]

/-- When the character vanishes, the coefficient has valuation exactly one. -/
theorem ramifiedSquarefree {x y z : ℤ} (h : (3*x-1)*y^2+x*z^2=x^3-2) :
    ¬ (53^2 : ℤ) ∣ 3*x-1 := by
  intro hsq
  obtain ⟨k,hk⟩ := hsq.trans (coefficientDivides h)
  have hd : (53 : ℤ) ∣ (3*z)^2 := ⟨53*k-1,by nlinarith only [hk]⟩
  have prime : Prime (53 : ℤ) := by norm_num
  obtain ⟨q,hq⟩ := prime.dvd_of_dvd_pow hd
  rw [hq] at hk
  have : 53*(k-q^2) = 1 := by nlinarith only [hk]
  omega

end GrechukCharacter

namespace OMA.R_mo_508919_R1

private lemma odd_factor_nat {d : ℕ} {y : ℤ} (hodd : d % 2 = 1)
    (hd : (d : ℤ) ∣ y^2 - 2) : d % 8 = 1 ∨ d % 8 = 7 := by
  have eq := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr hd : (2 : ℤ) ≡ y^2 [ZMOD d])
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hodd), ZMod.χ₈_nat_eq_if_mod_eight,
    jacobiSym.pow_left] at eq
  by_contra h
  simp [hodd,h] at eq
  nlinarith [sq_nonneg (jacobiSym y d)]

/-- Every odd divisor of a number of the form y²-2 is ±1 modulo 8. -/
theorem odd_factor {m y : ℤ} (hodd : m%2=1) (hd : m ∣ y^2-2) : m%8=1 ∨ m%8=7 := by
  have hs : (m.natAbs : ℤ) = m ∨ (m.natAbs : ℤ) = -m := by
    rw [Int.natCast_natAbs]; exact abs_choice m
  rcases hs with hm|hm
  · have h := odd_factor_nat (d:=m.natAbs) (y:=y) (by omega) (by simpa only [hm] using hd)
    omega
  · have h := odd_factor_nat (d:=m.natAbs) (y:=y) (by omega) (by simpa only [hm,neg_dvd] using hd)
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma table16 : ∀ x y z : ZMod 16, (3*x-1)*y^2+x*z^2=x^3-2 →
    x.val=2 ∨ x.val=5 ∨ x.val=6 ∨ x.val=13 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma table9 : ∀ x y z : ZMod 9, (3*x-1)*y^2+x*z^2=x^3-2 →
    x.val=1 ∨ x.val=4 ∨ x.val=7 := by decide

/-- Petrov and Grechuk's necessary congruence for integral points on the cubic. -/
theorem mod48 {x y z : ℤ} (e : (3*x-1)*y^2+x*z^2=x^3-2) : x%48=34 := by
  have hd : x ∣ y^2-2 := ⟨3*y^2+z^2-x^2, by linarith only [e]⟩
  have h16 := table16 (x : ZMod 16) (y : ZMod 16) (z : ZMod 16) (by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 16)) e)
  have h9 := table9 (x : ZMod 9) (y : ZMod 9) (z : ZMod 9) (by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 9)) e)
  have hv16 := ZMod.val_intCast (n:=16) x
  have hv9 := ZMod.val_intCast (n:=9) x
  have hr16 : x%16 = 2 ∨ x%16 = 5 ∨ x%16 = 6 ∨ x%16 = 13 := by omega
  have hr3 : x%3=1 := by omega
  by_cases hodd : x%2=1
  · have := odd_factor hodd hd
    omega
  · have hdiv : x/2 ∣ x := ⟨2, by omega⟩
    have hr := odd_factor (m:=x/2) (by omega) (hdiv.trans hd)
    omega


/-- Positive parameters. Only positive divisors congruent to 11 modulo 48
need to be tested. The paired divisor is determined by division. -/
def H1 : Prop :=
  ∀ n : ℕ, let t : ℤ := 24 * n + 17
    let D := 9*t^2 - 4*t + 24
    ∀ u : ℤ, 0 < u → u ∣ D → u % 48 = 11 →
      ¬ IsSquare ((u+D/u+6*t)*t+8)

/-- Negative parameters. Taking absolute values changes the distinguished
divisor's residue to 37 modulo 48. -/
def H2 : Prop :=
  ∀ n : ℕ, let t : ℤ := -(24 * n + 7)
    let D := 9*t^2 - 4*t + 24
    ∀ u : ℤ, 0 < u → u ∣ D → u % 48 = 37 →
      ¬ IsSquare ((-(u+D/u)+6*t)*t+8)

theorem parameter_table : ∀ t y z : ZMod 24,
    y^2 = 2+t*10 → z^2 = 10^2-3*t*10+t-6 → t = 17 := by decide +kernel

private theorem parameter_residue {t x y z : ℤ} (hx : x % 48 = 34)
    (hy : y^2 = 2 + t*x) (hz : z^2 = x^2 - 3*t*x+t-6) : t % 24 = 17 := by
  have hx' : (x : ZMod 24) = 10 := (ZMod.intCast_eq_intCast_iff' x 10 24).mpr (by omega)
  have hy' : (y : ZMod 24)^2 = 2+(t : ZMod 24)*(x : ZMod 24) := by
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 24) hy
  have hz' : (z : ZMod 24)^2 = (x : ZMod 24)^2-3*(t : ZMod 24)*(x : ZMod 24)+(t : ZMod 24)-6 := by
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using congrArg (Int.cast : ℤ → ZMod 24) hz
  rw [hx'] at hy' hz'
  exact (ZMod.intCast_eq_intCast_iff' t 17 24).mp (parameter_table _ _ _ hy' hz')

theorem discriminant_pos (t : ℤ) : 0 < 9*t^2 - 4*t + 24 := by
  nlinarith [sq_nonneg (9*t-2)]

/-- Recover an integral point from any square passing the congruence filters. -/
theorem recover {d e t : ℤ} (hD : d*e = 9*t^2-4*t+24)
    (hzmod : (e-d)%4 = 0) (hxmod : (d+e+6*t)%192 = 136)
    (hs : IsSquare ((d+e+6*t)*t+8)) :
    ∃ x y z : ℤ, (3*x-1)*y^2 + x*z^2 = x^3-2 := by
  obtain ⟨w, hw⟩ := hs
  let x := (d+e+6*t)/4
  let z := (e-d)/4
  have hx : d+e+6*t = 4*x := by dsimp [x]; omega
  have hz : e-d = 4*z := by dsimp [z]; omega
  rw [hx] at hw
  have heven : Even (w*w) := ⟨2*x*t+4, by linarith⟩
  obtain ⟨y, hwy⟩ := (Int.even_mul.mp heven).elim id id
  refine ⟨x,y,z,?_⟩
  have hd : d = 2*x-3*t-2*z := by omega
  have he : e = 2*x-3*t+2*z := by omega
  rw [hd,he] at hD
  rw [hwy] at hw
  have hy2 : y^2 = x*t+2 := by nlinarith only [hw]
  have hz2 : z^2 = x^2-3*x*t+t-6 := by nlinarith only [hD]
  rw [hy2,hz2]
  ring



set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma residueTable : ∀ k : Fin 8, ∀ d : ZMod 192,
    let t : ZMod 192 := 24 * (k.val : ZMod 192) + 17
    let e := 136 - 6*t - d
    d*e = 9*t^2 - 4*t + 24 →
      (d.val % 48 = 11 ∧ e.val % 48 = 23) ∨
      (d.val % 48 = 23 ∧ e.val % 48 = 11) := by decide +kernel

/-- Each admissible factorization has one factor 11 and one factor 23 modulo 48. -/
theorem factorResidues {t d e : ℤ} (ht : t % 24 = 17)
    (hp : d*e = 9*t^2 - 4*t + 24) (hs : (d+e+6*t) % 192 = 136) :
    (d % 48 = 11 ∧ e % 48 = 23) ∨ (d % 48 = 23 ∧ e % 48 = 11) := by
  let k : Fin 8 := ⟨((t % 192) / 24).toNat, by omega⟩
  have hk : t % 192 = 24 * (k.val : ℤ) + 17 := by dsimp [k]; omega
  have hbounds := k.isLt
  have hk' : (t : ZMod 192) = 24 * (k.val : ZMod 192) + 17 := by
    have h : (t : ZMod 192) = ((24*(k.val : ℤ)+17 : ℤ) : ZMod 192) :=
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (by omega)
    push_cast at h
    exact h
  have he' : (d : ZMod 192) + (e : ZMod 192) + 6*(t : ZMod 192) = 136 := by
    have h : ((d+e+6*t : ℤ) : ZMod 192) = ((136 : ℤ) : ZMod 192) :=
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (by omega)
    push_cast at h
    exact h
  have hEq : (136 - 6*(t : ZMod 192) - (d : ZMod 192)) = (e : ZMod 192) := by
    linear_combination -he'
  have hmul : (d : ZMod 192) * (e : ZMod 192) = 9*(t : ZMod 192)^2 - 4*(t : ZMod 192)+24 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 192) hp
  have table := residueTable k (d : ZMod 192)
  dsimp only at table
  rw [← hk', hEq] at table
  have hdv := ZMod.val_intCast (n := 192) d
  have hev := ZMod.val_intCast (n := 192) e
  rcases table hmul with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega

/-- In particular, a positive prime value of the discriminant cannot contribute a solution. -/
theorem discriminantNotPrime {t d e : ℤ} (ht : t % 24 = 17)
    (hp : d*e = 9*t^2 - 4*t + 24) (hs : (d+e+6*t) % 192 = 136) :
    ¬ (9*t^2 - 4*t + 24).natAbs.Prime := by
  have hres := factorResidues ht hp hs
  rw [← hp, Int.natAbs_mul]
  intro hprime
  rcases (Nat.prime_mul_iff.mp hprime) with h|h
  · have he := Int.natCast_natAbs e
    have := abs_choice e
    omega
  · have hd := Int.natCast_natAbs d
    have := abs_choice d
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma converseTable : ∀ k : Fin 8, ∀ d : ZMod 192, d.val % 48 = 11 →
    let t : ZMod 192 := 24 * (k.val : ZMod 192) + 17
    let e := 136 - 6*t - d
    d*e = 9*t^2 - 4*t + 24 ∧ d^16 = 1 := by decide +kernel

/-- Conversely, selecting just the divisor congruent to 11 modulo 48 enforces both
of the linear congruences in the original reduction. -/
theorem oneDivisorSuffices {t d e : ℤ} (ht : t % 24 = 17)
    (hp : d*e = 9*t^2 - 4*t + 24) (hd : d % 48 = 11) :
    (d+e+6*t) % 192 = 136 ∧ (e-d) % 4 = 0 := by
  let k : Fin 8 := ⟨((t % 192) / 24).toNat, by omega⟩
  have hk : t % 192 = 24 * (k.val : ℤ) + 17 := by dsimp [k]; omega
  have hbounds := k.isLt
  have hk' : (t : ZMod 192) = 24 * (k.val : ZMod 192) + 17 := by
    have h : (t : ZMod 192) = ((24*(k.val : ℤ)+17 : ℤ) : ZMod 192) :=
      (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (by omega)
    push_cast at h
    exact h
  have hdv := ZMod.val_intCast (n := 192) d
  have htable := converseTable k (d : ZMod 192) (by omega)
  dsimp only at htable
  rw [← hk'] at htable
  obtain ⟨hprod, hinv⟩ := htable
  have hmul : (d : ZMod 192) * (e : ZMod 192) = 9*(t : ZMod 192)^2 - 4*(t : ZMod 192)+24 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 192) hp
  have hsum : (d : ZMod 192) + (e : ZMod 192) + 6*(t : ZMod 192) = 136 := by
    linear_combination (d : ZMod 192)^15*(hmul-hprod) -
        ((d : ZMod 192)+(e : ZMod 192)+6*(t : ZMod 192)-136)*hinv
  have hsum' : ((d+e+6*t : ℤ) : ZMod 192) = ((136 : ℤ) : ZMod 192) := by
    push_cast
    exact hsum
  have hs := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hsum'
  omega

/-- The square test also determines the signs of both signed factors. -/
theorem factorSigns {t d e : ℤ} (ht : t % 24 = 17)
    (hp : d*e = 9*t^2 - 4*t + 24) (hs : (d+e+6*t) % 192 = 136)
    (hsq : IsSquare ((d+e+6*t)*t + 8)) :
    (0 < t ∧ 0 < d ∧ 0 < e) ∨ (t < 0 ∧ d < 0 ∧ e < 0) := by
  obtain ⟨y, hy⟩ := hsq
  have hpos : 0 < d*e := by rw [hp]; nlinarith [sq_nonneg (9*t-2)]
  rcases mul_pos_iff.mp hpos with ⟨hd, he⟩ | ⟨hd, he⟩
  · left
    refine ⟨?_,hd,he⟩
    by_contra! h
    have ht' : t ≤ -7 := by omega
    have hs' : 0 < d+e+6*t := by
      by_contra! hn
      have ha : 0 ≤ (-6*t-(d+e))*(-6*t+(d+e)) :=
        mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg (d-e)]
    have hbig : 136 ≤ d+e+6*t := by omega
    have ha : 0 ≤ (d+e+6*t)*(-t-7) := mul_nonneg (by omega) (by omega)
    nlinarith only [ha,hy,sq_nonneg y,hbig]
  · right
    refine ⟨?_,hd,he⟩
    by_contra! h
    have ht' : 17 ≤ t := by omega
    have hs' : 0 ≤ d+e+6*t := by
      by_contra! hn
      have ha : 0 ≤ (-(d+e+6*t))*(t-17) := mul_nonneg (by omega) (by omega)
      nlinarith only [ha,hy,sq_nonneg y,hn]
    have hbig : 136 ≤ d+e+6*t := by omega
    have ha : 0 ≤ (6*t-2+(d+e))*(6*t-2-(d+e)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (d-e)]

/-- Every candidate in the old two-divisor test is captured by one *positive*
divisor, with its residue determined by the sign of the parameter. The reverse
implication ensures that the simplified search introduces no extra candidates. -/
theorem singleDivisorIff {t : ℤ} (ht : t % 24 = 17) :
    (∃ d e : ℤ, d*e = 9*t^2-4*t+24 ∧ (e-d)%4 = 0 ∧
      (d+e+6*t)%192 = 136 ∧ IsSquare ((d+e+6*t)*t+8)) ↔
    (∃ u : ℤ, 0 < u ∧ u ∣ (9*t^2-4*t+24) ∧
      u % 48 = (if 0 < t then 11 else 37) ∧
      IsSquare (((if 0 < t then u + (9*t^2-4*t+24)/u
                            else -(u + (9*t^2-4*t+24)/u)) + 6*t)*t+8)) := by
  let D := 9*t^2-4*t+24
  constructor
  · rintro ⟨d,e,hp,_,hs,hy⟩
    have hres := factorResidues ht hp hs
    have signs := factorSigns ht hp hs hy
    have use_first (a b : ℤ) (hab : a*b = D) (hr : a%48=11)
        (hsign : (0<t ∧ 0<a) ∨ (t<0 ∧ a<0))
        (hsq : IsSquare ((a+b+6*t)*t+8)) :
        ∃ u : ℤ, 0<u ∧ u ∣ D ∧ u%48=(if 0<t then 11 else 37) ∧
          IsSquare (((if 0<t then u+D/u else -(u+D/u))+6*t)*t+8) := by
      have hne : a ≠ 0 := by omega
      have hdiv : D/a = b := by rw [← hab, Int.mul_ediv_cancel_left _ hne]
      rcases hsign with ⟨htpos,hapos⟩ | ⟨htneg,haneg⟩
      · refine ⟨a,hapos,⟨b, hab.symm⟩,?_,?_⟩ <;> simp [htpos,hdiv,hr,hsq]
      · have hn : ¬0<t := by omega
        refine ⟨-a,by omega,⟨-b,by nlinarith only [hab]⟩,?_,?_⟩
        · rw [if_neg hn]; omega
        · simpa [hn, Int.ediv_neg, hdiv, add_comm a b] using hsq
    rcases hres with ⟨h1,_⟩ | ⟨_,h2⟩
    · exact use_first d e hp h1 (by rcases signs with h | h <;> tauto) hy
    · exact use_first e d (by rw [mul_comm e d]; exact hp) h2
        (by rcases signs with h | h <;> tauto) (by simpa [add_comm e d] using hy)
  · rintro ⟨u,hu,⟨v,hdiv⟩,hres,hy⟩
    change D = u*v at hdiv
    have hq : D/u = v := by rw [hdiv, Int.mul_ediv_cancel_left _ (by omega)]
    change IsSquare (((if 0<t then u+D/u else -(u+D/u))+6*t)*t+8) at hy
    rw [hq] at hy
    by_cases hpos : 0<t
    · simp only [if_pos hpos] at hres hy
      obtain ⟨hs,hz⟩ := oneDivisorSuffices ht hdiv.symm hres
      exact ⟨u,v,hdiv.symm,hz,hs,hy⟩
    · simp only [if_neg hpos] at hres hy
      have hp : (-u)*(-v) = 9*t^2-4*t+24 := by change (-u)*(-v)=D; nlinarith only [hdiv]
      obtain ⟨hs,hz⟩ := oneDivisorSuffices ht hp (by omega)
      exact ⟨-u,-v,hp,hz,hs,by simpa [neg_add, add_comm (-v) (-u)] using hy⟩

/-- A surviving positive divisor produces a solution of the original cubic. -/
theorem recoverSingle {t u : ℤ} (ht : t % 24 = 17) (hu : 0<u)
    (hd : u ∣ 9*t^2-4*t+24) (hr : u%48 = if 0<t then 11 else 37)
    (hsq : IsSquare (((if 0<t then u+(9*t^2-4*t+24)/u
                     else -(u+(9*t^2-4*t+24)/u))+6*t)*t+8)) :
    ∃ x y z : ℤ, (3*x-1)*y^2 + x*z^2 = x^3-2 := by
  obtain ⟨d,e,hp,hz,hx,hs⟩ := (singleDivisorIff ht).mpr ⟨u,hu,hd,hr,hsq⟩
  exact recover hp hz hx hs

/-- The recovered solution also satisfies the signed character obstruction modulo 53.
This connects the arithmetic sieve at the coefficient to the one-divisor test. -/
theorem recoverWithCharacter {t u : ℤ} (ht : t % 24 = 17) (hu : 0<u)
    (hd : u ∣ 9*t^2-4*t+24) (hr : u%48 = if 0<t then 11 else 37)
    (hsq : IsSquare (((if 0<t then u+(9*t^2-4*t+24)/u
                     else -(u+(9*t^2-4*t+24)/u))+6*t)*t+8)) :
    ∃ x y z : ℤ, (3*x-1)*y^2 + x*z^2 = x^3-2 ∧
      (0<x → 0≤jacobiSym (3*x-1) 53) ∧ (x<0 → jacobiSym (3*x-1) 53≤0) ∧
      ¬(53^2 : ℤ) ∣ 3*x-1 := by
  obtain ⟨x,y,z,h⟩ := recoverSingle ht hu hd hr hsq
  obtain ⟨pos,neg⟩ := GrechukCharacter.signTest (mod48 h) h
  exact ⟨x,y,z,h,pos,neg,GrechukCharacter.ramifiedSquarefree h⟩

private theorem finish {x y z : ℤ} (hx : x % 48 = 34)
    (heq : (3*x-1)*y^2 + x*z^2 = x^3-2) (h1 : H1) (h2 : H2) : False := by
  let t := 3*y^2 + z^2 - x^2
  have hy : y^2 = 2+t*x := by dsimp [t]; linear_combination -heq
  have hz : z^2 = x^2-3*t*x+t-6 := by
    calc
      z^2 = t-3*y^2+x^2 := by dsimp [t]; ring
      _ = _ := by rw [hy]; ring
  have ht := parameter_residue hx hy hz
  let d := 2*x-3*t-2*|z|
  let e := 2*x-3*t+2*|z|
  have hpair : d*e = 9*t^2-4*t+24 := by
    dsimp [d,e]
    nlinarith only [sq_abs z,hz]
  have hzmod : (e-d)%4 = 0 := by
    have h : e-d=4*|z| := by dsimp [d,e]; ring
    rw [h]; omega
  have hsum : d+e+6*t=4*x := by dsimp [d,e]; ring
  have hxmod : (d+e+6*t)%192=136 := by rw [hsum]; omega
  have hs : IsSquare ((d+e+6*t)*t+8) := ⟨2*y, by rw [hsum]; nlinarith only [hy]⟩
  obtain ⟨u,hu,hd,hr,hy⟩ := (singleDivisorIff ht).mp ⟨d,e,hpair,hzmod,hxmod,hs⟩
  by_cases hp : 0 < t
  · let n := (t/24).toNat
    have h : t = 24*(n : ℤ)+17 := by dsimp [n]; omega
    have hall := h1 n
    dsimp only at hall
    rw [← h] at hall
    exact hall u hu hd (by simpa [hp] using hr) (by simpa [hp] using hy)
  · let n := ((-t)/24).toNat
    have h : t = -(24*(n : ℤ)+7) := by dsimp [n]; omega
    have hall := h2 n
    dsimp only at hall
    rw [← h] at hall
    exact hall u hu hd (by simpa [hp] using hr) (by simpa [hp] using hy)

theorem main : H1 → H2 → type_of% @OMA.S_mo_508919.main := by
  rintro h1 h2 ⟨x,y,z,heq⟩
  exact finish (mod48 heq) heq h1 h2

end OMA.R_mo_508919_R1
