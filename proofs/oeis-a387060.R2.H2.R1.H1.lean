import OMAReductions.R_oeis_a387060_R2_H2_R1

/-!
A387060. Coprimality for the two lower signs.

The trace construction follows the Lucas–Lehmer method of Berrizbeitia
and Berry (1999), https://doi.org/10.1090/S0002-9939-99-04786-3.
An order calculation applies to every common prime divisor. A size
bound forces the cofactor to equal one. Explicit periods modulo 13
then fix the sign at a prime lower neighbor.
-/

namespace TwinCriterion
section Periods
variable {K : Type*} [Field K]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma getRoot (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ)
    [NeZero n] (hn : (n : K) ≠ 0) : ∃ z : K, IsPrimitiveRoot z n := by
  let _ : NeZero (n : K) := ⟨hn⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (Polynomial.degree_cyclotomic_pos n K (NeZero.pos _)).ne.symm
  exact ⟨z, Polynomial.isRoot_cyclotomic_iff.mp hz⟩

private def X (t : K) := t + t^5 + t^8 + t^12
private def Y (t : K) := t^2 + t^3 + t^10 + t^11
private def Z (t : K) := t^4 + t^6 + t^7 + t^9

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma period_sum {t : K} (ht : IsPrimitiveRoot t 13) : X t + Y t + Z t = -1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (ht.ne_one (by decide)))
  unfold X Y Z
  linear_combination ht.pow_eq_one

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma period_pairs {t : K} (ht : IsPrimitiveRoot t 13) :
    X t * Y t + Y t * Z t + Z t * X t = -4 := by
  have h := period_sum ht
  unfold X Y Z at h
  simp only [X, Y, Z]
  linear_combination (t^11 + 2*t^7 + t^3 - 4*t + 4) * h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma period_cubic {t : K} (ht : IsPrimitiveRoot t 13) :
    X t ^ 3 + X t ^ 2 - 4 * X t + 1 = 0 := by
  have h := period_sum ht
  unfold X Y Z at h
  unfold X
  linear_combination (t^24 - t^23 + 3*t^20 - 3*t^19 + 3*t^17 - 3*t^15 + 9*t^13 - 7*t^12 - t^11 + 2*t^10 + 6*t^9 - 7*t^8 + t^7 + 6*t^6 - 4*t^5 - t^4 + 5*t^2 - 5*t + 1) * h

private def A (t w : K) := X t + w * Y t + w^2 * Z t
private def B (t w : K) := X t + w^2 * Y t + w * Z t

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma omegaEq {w : K} (hw : IsPrimitiveRoot w 3) : w^2 + w + 1 = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)))
  linear_combination hw.pow_eq_one

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma prodAB {t w : K} (ht : IsPrimitiveRoot t 13) (hw : IsPrimitiveRoot w 3) :
    A t w * B t w = 13 := by
  unfold A B
  linear_combination (X t + Y t + Z t - 1) * period_sum ht - 3 * period_pairs ht +
    (X t * (Y t + Z t) + (w^2 - w + 1) * Y t * Z t + (w - 1) * (Y t ^ 2 + Z t ^ 2)) * omegaEq hw

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma cubesAB {t w : K} (ht : IsPrimitiveRoot t 13) (hw : IsPrimitiveRoot w 3) :
    A t w ^ 3 + B t w ^ 3 = -65 := by
  have hab : A t w + B t w = 3 * X t + 1 := by
    unfold A B
    linear_combination (Y t + Z t) * omegaEq hw - period_sum ht
  calc
    _ = (A t w + B t w)^3 - 3 * (A t w * B t w) * (A t w + B t w) := by ring
    _ = -65 := by rw [hab, prodAB ht hw]; linear_combination 27 * period_cubic ht

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma ratioTrace {t w : K} (ht : IsPrimitiveRoot t 13) (hw : IsPrimitiveRoot w 3)
    (h13 : (13 : K) ≠ 0) :
    (A t w / B t w)^3 * (B t w / A t w)^3 = 1 ∧
    13 * ((A t w / B t w)^3 + (B t w / A t w)^3) = -1 := by
  have he := prodAB ht hw
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (he ▸ h13 : A t w * B t w ≠ 0)
  constructor
  · rw [← mul_pow, div_mul_div_comm, mul_comm (B t w), div_self (mul_ne_zero ha hb), one_pow]
  · field_simp
    linear_combination 13 * (A t w ^ 3 + B t w ^ 3 - 65) * cubesAB ht hw -
      25 * ((A t w * B t w)^2 + 13 * A t w * B t w + 169) * he

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem getAB (K : Type*) [Field K] [IsAlgClosed K]
    (h₃ : (3 : K) ≠ 0) (h₁₃ : (13 : K) ≠ 0) :
    ∃ a b : K, a*b = 1 ∧ 13 * (a+b) = -1 := by
  obtain ⟨t,ht⟩ := getRoot K 13 (by simpa using h₁₃)
  obtain ⟨w,hw⟩ := getRoot K 3 (by simpa using h₃)
  exact ⟨_,_,ratioTrace ht hw h₁₃⟩

end Periods

def double (z : ℤ × ℤ) : ℤ × ℤ := (z.1^2 - 2*z.2^2, z.2^2)
def triple (z : ℤ × ℤ) : ℤ × ℤ := (z.1^3 - 3*z.1*z.2^2, z.2^3)

def terms : ℕ → ℤ × ℤ
  | 0 => double (double (double (double (-1,13))))
  | n+1 => triple (terms n)

def score (n : ℕ) := ((terms n).1 + (terms n).2).natAbs

section Trace
variable {K : Type*} [Field K] {a b : K}

def Rep (z : ℤ × ℤ) (a b : K) :=
  a*b = 1 ∧ (z.2 : K) ≠ 0 ∧ (z.1 : K) = z.2 * (a+b)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma Rep.dbl {z : ℤ × ℤ} (h : Rep z a b) : Rep (double z) (a^2) (b^2) := by
  obtain ⟨e,f,g⟩ := h
  unfold Rep double
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
  refine ⟨by rw [← mul_pow,e,one_pow], pow_ne_zero _ f, ?_⟩
  rw [g]
  linear_combination 2 * (z.2:K)^2 * e

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma Rep.tpl {z : ℤ × ℤ} (h : Rep z a b) : Rep (triple z) (a^3) (b^3) := by
  obtain ⟨e,f,g⟩ := h
  unfold Rep triple
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
  refine ⟨by rw [← mul_pow,e,one_pow], pow_ne_zero _ f, ?_⟩
  rw [g]
  linear_combination 3 * (z.2:K)^3 * (a+b) * e

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma repTerms (n : ℕ) (hab : a*b = 1) (hs : 13 * (a+b) = -1) :
    Rep (terms n) (a^(16*3^n)) (b^(16*3^n)) := by
  induction n with
  | zero =>
    have h : Rep (-1,13) a b := by
      have hz : (13 : K) ≠ 0 := by
        intro e
        rw [e,zero_mul] at hs
        exact neg_ne_zero.mpr one_ne_zero hs.symm
      simpa [Rep] using And.intro hab (And.intro hz hs.symm)
    simpa only [terms,← pow_mul,pow_zero,mul_one] using h.dbl.dbl.dbl.dbl
  | succ n ih =>
    rw [terms,pow_succ,← mul_assoc,pow_mul,pow_mul b]
    exact ih.tpl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma test {p : ℕ} [CharP K p] (n : ℕ) (hab : a*b = 1)
    (hs : 13 * (a+b) = -1) :
    p ∣ score n ↔ a^(16*3^n) + b^(16*3^n) = -1 := by
  obtain ⟨_,f,g⟩ := repTerms n hab hs
  unfold score
  rw [← Int.natCast_dvd, ← CharP.intCast_eq_zero_iff K p, Int.cast_add, g,
    ← mul_add_one, mul_eq_zero, or_iff_right f, eq_neg_iff_add_eq_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma order_trace {n : ℕ} (h3 : (3 : K) ≠ 0)
    (hab : a*b = 1) (ht : a^(16*3^n) + b^(16*3^n) = -1) :
    orderOf (a^16) = 3^(n+1) := by
  let x := (a^16)^(3^n)
  let y := (b^16)^(3^n)
  have xy : x*y = 1 := by
    unfold x y
    rw [← mul_pow, ← mul_pow, hab, one_pow, one_pow]
  rw [pow_mul,pow_mul] at ht
  have s : x + y = -1 := ht
  have he : x^2 + x + 1 = 0 := by linear_combination x * s - xy
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime_pow
  · change x ≠ 1
    intro hx
    rw [hx] at he
    exact h3 (by linear_combination he)
  · rw [pow_succ 3 n, pow_mul]
    change x^3 = 1
    linear_combination (x - 1) * he

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma frobRoot {p : ℕ} [Fact p.Prime] [CharP K p]
    (hab : a*b = 1) (hs : 13 * (a+b) = -1) :
    a^p = a ∨ a^p = b := by
  have hp := congrArg (frobenius K p) hs
  simp only [map_mul,map_add,map_neg,map_one,map_ofNat] at hp
  have e : a^p + b^p = a+b := by
    apply mul_left_cancel₀ (show (13:K) ≠ 0 from fun h => by
      rw [h,zero_mul] at hs; exact neg_ne_zero.mpr one_ne_zero hs.symm)
    exact hp.trans hs.symm
  have h : a^p * b^p = 1 := by rw [← mul_pow,hab,one_pow]
  have z : (a^p-a)*(a^p-b) = 0 := by linear_combination a^p * e - h + hab
  simpa only [mul_eq_zero, sub_eq_zero] using z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem orderDivisor {p : ℕ} (hp : p.Prime) (h₃ : p ≠ 3)
    (h₁₃ : p ≠ 13) {n : ℕ} (ht : p ∣ score n) : 3^(n+1) ∣ p-1 ∨ 3^(n+1) ∣ p+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  have c3 : (3:F) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun h => by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h with h|h
      · exact hp.ne_one h
      · exact h₃ h
    exact_mod_cast mt (CharP.cast_eq_zero_iff F p 3).mp h
  have c13 : (13:F) ≠ 0 := by
    have h : ¬ p ∣ 13 := fun h => by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h with h|h
      · exact hp.ne_one h
      · exact h₁₃ h
    exact_mod_cast mt (CharP.cast_eq_zero_iff F p 13).mp h
  obtain ⟨a,b,hab,hs⟩ := getAB F c3 c13
  have ho := order_trace c3 hab ((test n hab hs).mp ht)
  rw [← ho]
  rcases frobRoot (p:=p) hab hs with he|he
  · have h : a^(p-1) = 1 := by
      apply mul_right_cancel₀ (show a ≠ 0 from left_ne_zero_of_mul_eq_one hab)
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, he, one_mul]
    have z : (a^16)^(p-1) = 1 := by rw [← pow_mul,mul_comm,pow_mul,h,one_pow]
    exact Or.inl (orderOf_dvd_of_pow_eq_one z)
  · have h : a^(p+1) = 1 := by rw [pow_succ,he,mul_comm,hab]
    have z : (a^16)^(p+1) = 1 := by rw [← pow_mul,mul_comm,pow_mul,h,one_pow]
    exact Or.inr (orderOf_dvd_of_pow_eq_one z)

end Trace
def short : ℕ → ℤ × ℤ
  | 0 => double (double (-1,13))
  | n+1 => triple (short n)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma short_ok (n : ℕ) : terms n = double (double (short n)) := by
  have commute (z : ℤ × ℤ) : triple (double z) = double (triple z) := by
    unfold triple double
    apply Prod.ext <;> simp only <;> ring
  induction n with
  | zero => rfl
  | succ n ih => rw [terms,short,ih,commute,commute]

variable {K : Type*} [Field K] {a b : K}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma repShort (n : ℕ) (hab : a*b = 1) (hs : 13 * (a+b) = -1) :
    Rep (short n) (a^(4*3^n)) (b^(4*3^n)) := by
  induction n with
  | zero =>
    have h : Rep (-1,13) a b := by
      have hz : (13 : K) ≠ 0 := by
        intro e
        rw [e,zero_mul] at hs
        exact neg_ne_zero.mpr one_ne_zero hs.symm
      simpa [Rep] using And.intro hab (And.intro hz hs.symm)
    simpa only [short,← pow_mul,pow_zero,mul_one] using h.dbl.dbl
  | succ n ih =>
    rw [short,pow_succ,← mul_assoc,pow_mul,pow_mul b]
    exact ih.tpl
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma transfer {p n : ℕ} (e : (p : ℤ) ∣ (short n).1 ^ 2 - (short n).2 ^ 2 ∨
    (p : ℤ) ∣ (short n).1 ^ 2 - 3 * (short n).2 ^ 2) : p ∣ score n := by
  unfold score
  rw [← Int.natCast_dvd, short_ok]
  have ident (z : ℤ × ℤ) :
      (double (double z)).1 + (double (double z)).2 =
        (z.1^2 - z.2^2) * (z.1^2 - 3*z.2^2) := by
    unfold double
    ring
  rw [ident]
  exact e.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)

def center (k : ℕ) := 16*3^k
end TwinCriterion
namespace Branches
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem evalPower (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (a : ZMod p)^(p/2) = (jacobiSym a p : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow]

end Branches

/-! Explicit Gauss sums for fixing the lower trace. -/
namespace Thirteen

variable {K : Type*} [Field K]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma getRoot (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ)
    [NeZero n] (hn : (n : K) ≠ 0) : ∃ z : K, IsPrimitiveRoot z n := by
  let _ : NeZero (n : K) := ⟨hn⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (Polynomial.degree_cyclotomic_pos n K (NeZero.pos _)).ne.symm
  exact ⟨z, Polynomial.isRoot_cyclotomic_iff.mp hz⟩

private def X (t : K) := t + t^5 + t^8 + t^12
private def Y (t : K) := t^2 + t^3 + t^10 + t^11
private def Z (t : K) := t^4 + t^6 + t^7 + t^9

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma period_sum {t : K} (ht : IsPrimitiveRoot t 13) : X t + Y t + Z t = -1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (ht.ne_one (by decide)))
  unfold X Y Z
  linear_combination ht.pow_eq_one

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma period_pairs {t : K} (ht : IsPrimitiveRoot t 13) :
    X t * Y t + Y t * Z t + Z t * X t = -4 := by
  have h := period_sum ht
  unfold X Y Z at h
  simp only [X, Y, Z]
  linear_combination (t^11 + 2*t^7 + t^3 - 4*t + 4) * h

def A (t w : K) := X t + w * Y t + w^2 * Z t
def B (t w : K) := X t + w^2 * Y t + w * Z t

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma omegaEq {w : K} (hw : IsPrimitiveRoot w 3) : w^2 + w + 1 = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)))
  linear_combination hw.pow_eq_one

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma prodAB {t w : K} (ht : IsPrimitiveRoot t 13) (hw : IsPrimitiveRoot w 3) :
    A t w * B t w = 13 := by
  unfold A B
  linear_combination (X t + Y t + Z t - 1) * period_sum ht - 3 * period_pairs ht +
    (X t * (Y t + Z t) + (w^2 - w + 1) * Y t * Z t + (w - 1) * (Y t ^ 2 + Z t ^ 2)) * omegaEq hw

variable {p : ℕ} [Fact p.Prime] [CharP K p]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma cycle2 {t : K} (ht : IsPrimitiveRoot t 13) (h : p % 13 = 2) :
    X t ^ p = Y t ∧ Y t ^ p = Z t ∧ Z t ^ p = X t := by
  have e : t ^ p = t ^ 2 := (pow_eq_pow_mod p ht.pow_eq_one).trans (by rw [h])
  have f (j : ℕ) : (t ^ j)^p = t ^ (2 * j % 13) := by
    rw [← pow_mul, mul_comm, pow_mul, e, ← pow_mul]
    exact pow_eq_pow_mod _ ht.pow_eq_one
  unfold X Y Z
  simp only [add_pow_char, f, e]
  norm_num
  (repeat' apply And.intro) <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma action2 {t w : K} (ht : IsPrimitiveRoot t 13) (hw : IsPrimitiveRoot w 3)
    (h : p % 13 = 2) (h' : p % 3 = 2) :
    A t w ^ p = w * B t w ∧ B t w ^ p = w^2 * A t w := by
  obtain ⟨hx,hy,hz⟩ := cycle2 ht h
  have e : w ^ p = w^2 := (pow_eq_pow_mod p hw.pow_eq_one).trans (by rw [h'])
  have f : (w^2)^p = w := by
    rw [← pow_mul, mul_comm, pow_mul,e]
    linear_combination w * hw.pow_eq_one
  unfold A B
  simp only [add_pow_char, mul_pow, hx, hy, hz, e, f]
  constructor
  · linear_combination -Y t * hw.pow_eq_one
  · linear_combination -(Y t + w * Z t) * hw.pow_eq_one

private def F (x : K) := x+x^3+x^9-x^4-x^10-x^12
private def D (x : K) := x^2+x^5+x^6-x^7-x^8-x^11
private def S (x : K) := x+x^3+x^4+x^9+x^10+x^12-(x^2+x^5+x^6+x^7+x^8+x^11)
def G (x i : K) := F x + i * D x
def H (x i : K) := F x - i * D x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma prod {x : K} (hx : IsPrimitiveRoot x 13) : F x ^2 + D x ^2 = -13 := by
  have h := period_sum hx
  simp only [X,Y,Z,F,D] at h ⊢
  linear_combination (1*x^12-1*x^11+3*x^10-5*x^9+3*x^8-1*x^7+3*x^6-5*x^5+3*x^4-1*x^3+1*x^2-13*x^1+13*x^0) * h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma diff {x : K} (hx : IsPrimitiveRoot x 13) : F x ^2 - D x ^2 = 3*S x := by
  have h := period_sum hx
  simp only [X,Y,Z,F,D,S] at h ⊢
  linear_combination (1*x^12-1*x^11+1*x^10-3*x^9+3*x^8-5*x^7+3*x^6+3*x^5+1*x^4-7*x^3+7*x^2-3*x^1) * h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma cross {x : K} (hx : IsPrimitiveRoot x 13) : F x * D x = - S x := by
  have h := period_sum hx
  simp only [X,Y,Z,F,D,S] at h ⊢
  linear_combination (1*x^11-1*x^10+1*x^9-1*x^8+1*x^7-1*x^6-1*x^5-1*x^4+3*x^3-2*x^2+1*x^1) * h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma sqS {x : K} (hx : IsPrimitiveRoot x 13) : S x ^2 = 13 := by
  have h := period_sum hx
  simp only [X,Y,Z,S] at h ⊢
  linear_combination (1*x^12-3*x^11+5*x^10-3*x^9-3*x^8+5*x^7-3*x^6-3*x^5+5*x^4-3*x^3+1*x^2+13*x^1-13*x^0) * h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma oriented {x w : K} (hx : IsPrimitiveRoot x 13) (hw : IsPrimitiveRoot w 3) :
    A x w ^ 2 = (-4-3*w) * B x w := by
  have h := period_sum hx
  have e : w^2= -1-w := by linear_combination omegaEq hw
  unfold A B
  rw [e]
  have v := omegaEq hw
  let coeff := (Y x - Z x)^2-3*(Y x-Z x)
  have v2 := congrArg (fun a => coeff*a) v
  unfold coeff at v2
  simp only [X,Y,Z] at h v2 ⊢
  linear_combination ((1*x^12-1*x^11-1*x^10-3*x^9+7*x^8-3*x^7+4*x^5-3*x^4-1*x^3-4*x^2+4*x^1)+w*(2*x^11-1*x^10-5*x^9+3*x^8+1*x^7+1*x^6-3*x^5+4*x^4+2*x^3-7*x^2+3*x^1))*h + v2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma quartic_sums {x i : K} (hx : IsPrimitiveRoot x 13) (hi : i^2 = -1)
    (ho : p%2=1) (hp : p%13=2) (hi' : i^p= -i) :
    G x i ^ (p+1) = -13*i ∧ G x i ^4 = 13*(3-2*i)^2 ∧
    (13:K)^((p+1)/2) = -13 := by
  have e : x ^ p = x ^ 2 := (pow_eq_pow_mod p hx.pow_eq_one).trans (by rw [hp])
  have f (j : ℕ) : (x ^ j)^p = x ^ (2 * j % 13) := by
    rw [← pow_mul, mul_comm, pow_mul, e, ← pow_mul]
    exact pow_eq_pow_mod _ hx.pow_eq_one
  have ef : F x ^ p = D x ∧ D x ^ p = - F x := by
    unfold F D
    simp only [add_pow_char,sub_pow_char, f, e]
    norm_num
    constructor <;> ring
  have eg : G x i ^ p = i * H x i := by
    unfold G H
    rw [add_pow_char,mul_pow,ef.1,ef.2,hi']
    linear_combination D x * hi
  have gh : G x i * H x i = -13 := by
    unfold G H
    linear_combination prod hx - (D x)^2*hi
  have gg : G x i ^2 = (3-2*i)*S x := by
    unfold G
    linear_combination diff hx + 2*i*cross hx + (D x)^2*hi
  refine ⟨?_,?_,?_⟩
  · rw [pow_succ,eg,mul_assoc,mul_comm (H x i),gh,mul_comm]
  · rw [show G x i^4=(G x i^2)^2 by ring,gg,mul_pow,sqS hx,mul_comm]
  · have h : S x ^p= -S x := by
      unfold S
      simp only [add_pow_char,sub_pow_char,f,e]
      norm_num
      ring
    rw [← sqS hx,← pow_mul,show 2*((p+1)/2)=p+1 by omega,pow_succ,h]
    ring

end Thirteen

namespace Thirteen

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem lower_char {q t : ℕ} (hp : q.Prime) (ho : q%2=1) (ht : t^2 = 3*(q+1))
    (h4 : t%4=0) (h13 : t%13=10) (hl : 41+6*t<q) :
    (41+6*(t:ZMod q))^(q/2) = -1 := by
  let _ : Fact q.Prime := ⟨hp⟩
  let L := 41+6*t
  have odd : Odd L := Nat.odd_iff.mpr (by unfold L;omega)
  have l4 : L%4=1 := by unfold L;omega
  have j13 : jacobiSym 13 L=1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four (a:=13) (by decide) odd
    rw [jacobiSym.mod_left (L:ℤ) 13] at h
    norm_num at h
    rw [show (L:ℤ)%13=10 by unfold L;omega] at h
    norm_num at h
    exact h
  have j3 : jacobiSym 3 L= -1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four (a:=L) l4 (b:=3) (by decide)
    rw [jacobiSym.mod_left (L:ℤ) 3] at h
    norm_num at h
    rw [show (L:ℤ)%3=2 by unfold L;omega] at h
    norm_num at h
    exact h.symm
  have j4 : jacobiSym 2 L ^ 2 = 1 := by
    rw [jacobiSym.at_two odd,ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have e : (1573:ℤ) ≡ 108*(q:ℤ) [ZMOD L] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨6*(t:ℤ)-41,?_⟩
    have tt : (t:ℤ)^2=3*((q:ℤ)+1) := by exact_mod_cast ht
    unfold L
    push_cast
    linear_combination -36*tt
  have j := jacobiSym.mod_left' (show (1573:ℤ)%(L:ℤ)=(108*(q:ℤ))%(L:ℤ) from e)
  rw [show (1573:ℤ)=11^2*13 by decide,show (108:ℤ)=2^2*3^3 by decide,
      jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.mul_left,
      jacobiSym.pow_left,jacobiSym.pow_left,jacobiSym.pow_left,j13,j3,j4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four l4 (Nat.odd_iff.mpr ho)] at j
  have cop : L.Coprime q := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) hl)).symm
  have nj : jacobiSym L q ≠ 0 := by
    rw [Ne,jacobiSym.eq_zero_iff_not_coprime,not_not,Int.gcd_natCast_natCast]
    exact cop
  have v : jacobiSym L q = -1 := by
    rcases jacobiSym.trichotomy 11 L with h|h|h <;> rw [h] at j <;> norm_num at j <;> omega
  have res := Branches.evalPower q L
  rw [v] at res
  unfold L at res
  push_cast at res
  exact res

end Thirteen

namespace Thirteen
variable {K : Type*} [Field K] {q : ℕ} [Fact q.Prime] [CharP K q]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma fixed {x i : K} (hx : IsPrimitiveRoot x 13) (hi : i^2 = -1)
    (h4 : q%4=3) (hp : q%13=2) (hi' : i^q= -i) (nz : (13:K)≠0) :
    ((3+2*i)^2/13)^((q+1)/4) = -i ∧ (13:K)^(q/2)= -1 := by
  obtain ⟨gg,gs,f⟩ := quartic_sums hx hi (by omega) hp hi'
  have ni : i≠0 := by intro h;rw [h] at hi;norm_num at hi
  constructor
  · have id : G x i ^4 * ((3+2*i)^2/13) = 13^2 := by
      rw [gs,mul_div_assoc',mul_assoc,← mul_pow,show (3-2*i)*(3+2*i)=13 by linear_combination -4*hi]
      field_simp
    have eq := congrArg (fun a : K => a^((q+1)/4)) id
    simp only [mul_pow,← pow_mul] at eq
    rw [show 4*((q+1)/4)=q+1 by omega,show 2*((q+1)/4)=(q+1)/2 by omega,gg,f] at eq
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr nz) ni)
    linear_combination eq - 13*hi
  · apply mul_right_cancel₀ nz
    rw [← pow_succ,show q/2+1=(q+1)/2 by omega,f,neg_one_mul]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma square_norm {u v n : K} (hu : u*v=1) (hv : u^q=v)
    (hn : 2+u+v=n) (hn0 : n≠0) (ho : q%2=1) (h : n^(q/2)=1) :
    u^((q+1)/2)=1 := by
  have s : (1+u)^2=u*n := by linear_combination -hu + u*hn
  have r : (1+u)^(q+1)=n := by
    rw [pow_succ,add_pow_char,one_pow,hv]
    linear_combination hu + hn
  have e := congrArg (fun a : K => a^((q+1)/2)) s
  simp only [mul_pow,← pow_mul] at e
  rw [show 2*((q+1)/2)=q+1 by omega,r,
      show (q+1)/2=q/2+1 by omega,pow_succ n,h,one_mul] at e
  rw [show (q+1)/2=q/2+1 by omega]
  exact mul_right_cancel₀ hn0 (e.symm.trans (one_mul _).symm)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma transfer_fourth {i t : K} (hi : i^2= -1) (hi' : i^q= -i)
    (ht : t^2=3) (ht' : t^q=t) (ho : q%4=3)
    (two : (2:K)≠0) (nz : (13:K)≠0)
    (h13 : (13:K)^(q/2)= -1) (hl : (41+6*t)^(q/2)= -1)
    (hR : ((3+2*i)^2/13)^((q+1)/4) = -i) :
    ((5+3*t*i)^2/(4*13))^((q+1)/4)= -i := by
  have h26 : (26:K)≠0 := by rw [show (26:K)=2*13 by norm_num];exact mul_ne_zero two nz
  let u := (15+6*t+(9*t-10)*i)/26
  let v := (15+6*t-(9*t-10)*i)/26
  let n := (41+6*t)/13
  have uv : u*v=1 := by
    unfold u v
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero h26 h26)]
    linear_combination -(9*t-10)^2*hi + 117*ht
  have uq : u^q=v := by
    unfold u v
    have castpow (j : ℕ) : (j:K)^q = j := by
      exact map_natCast (frobenius K q) j
    have h1 := castpow 15
    have h2 := castpow 6
    have h3 := castpow 9
    have h4 := castpow 10
    have h5 := castpow 26
    push_cast at h1 h2 h3 h4 h5
    rw [div_pow,add_pow_char,add_pow_char,mul_pow,mul_pow,sub_pow_char,mul_pow,
        ht',hi',h1,h2,h3,h4,h5]
    ring
  have hn : 2+u+v=n := by
    unfold n u v
    field_simp
    ring
  have nh : n^(q/2)=1 := by
    unfold n
    rw [div_pow,hl,h13,div_self (by simp)]
  have nn : n≠0 := by
    intro e
    rw [e,zero_pow (by omega : q/2≠0)] at nh
    exact zero_ne_one nh
  have uh := square_norm uv uq hn nn (by omega) nh
  have id : (5+3*t*i)^2/(4*13) = u^2*((3+2*i)^2/13) := by
    have h : u*(3+2*i)=(5+3*t*i)/2 := by
      unfold u
      rw [div_mul_eq_mul_div,div_eq_div_iff h26 two]
      linear_combination 4*(9*t-10)*hi
    rw [← mul_div_assoc,← mul_pow,h,div_pow,← div_div]
    ring
  rw [id,mul_pow,← pow_mul,show 2*((q+1)/4)=(q+1)/2 by omega,uh,one_mul,hR]

end Thirteen

namespace Thirteen
open TwinCriterion
variable {K : Type*} [Field K] {q : ℕ} [Fact q.Prime] [CharP K q]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma cubic {x w : K} (hx : IsPrimitiveRoot x 13) (hw : IsPrimitiveRoot w 3)
    (hp : q%13=2) (h3 : q%3=2) (nz : (13:K) ≠ 0) :
    (A x w / B x w)^(q+1) = w^2 ∧ (A x w / B x w)^3 = (-4-3*w)^2/13 := by
  have he := prodAB hx hw
  have hj := oriented hx hw
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (he ▸ nz : A x w * B x w ≠ 0)
  constructor
  · obtain ⟨e,f⟩ := action2 hx hw hp h3
    rw [div_pow, pow_succ, pow_succ, e, f,
        div_eq_iff (show w^2 * A x w * B x w ≠ 0 from
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hw.ne_zero (by decide))) ha) hb)]
    linear_combination -(w * A x w * B x w) * hw.pow_eq_one
  · rw [div_pow,div_eq_div_iff (pow_ne_zero 3 hb) nz,← he]
    linear_combination B x w * (A x w^2 + (-4-3*w)*B x w) * hj

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma lower_field {x i t : K} {n : ℕ}
    (hx : IsPrimitiveRoot x 13) (hi : i^2= -1) (ht : t^2=3) (ht' : t^q=t)
    (h4 : q%4=3) (hp : q%13=2) (h3 : q%3=2) (hn : 16*3^(n+1)=q+1)
    (two : (2:K)≠0) (three : (3:K)≠0) (nz : (13:K)≠0)
    (hl : (41+6*t)^(q/2)= -1) :
    ((short n).1:K)= t*((short n).2:K) ∧ ((short n).2:K)≠0 := by
  have ifour : i^4=1 := by rw [show i^4=(i^2)^2 by ring,hi];norm_num
  have hi' : i^q= -i := by rw [pow_eq_pow_mod q ifour,h4,pow_succ,hi,neg_one_mul]
  obtain ⟨hr,h13⟩ := fixed hx hi h4 hp hi' nz
  have hpow := transfer_fourth hi hi' ht ht' h4 two nz h13 hl hr
  let w := (t*i-1)/2
  have hw2 : w^2+w+1=0 := by
    unfold w
    field_simp
    linear_combination t^2*hi - ht
  have hw : IsPrimitiveRoot w 3 := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow (p:=3) (n:=0) ?_ ?_
    · simp only [pow_zero,pow_one]
      intro he
      rw [he] at hw2
      exact three (by linear_combination hw2)
    · change w^3=1
      linear_combination (w-1)*hw2
  obtain ⟨cub,id⟩ := cubic hx hw hp h3 nz
  let a := (A x w / B x w)^3
  have form : a=(5+3*t*i)^2/(4*13) := by
    have d : (4:K)≠0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero 2 two
    unfold a
    rw [id]
    unfold w
    field_simp
    ring
  have hval : 13*(a^2+1) = -a := by
    rw [form]
    have d : (4:K)≠0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero 2 two
    have h : (t*i)^2= -3 := by rw [mul_pow,hi,ht];ring
    have e : (5+3*t*i)^2= -2+30*(t*i) := by linear_combination 9*h
    rw [e]
    field_simp
    linear_combination 900*h
  have an : a≠0 := by
    intro e
    rw [e] at hval
    simp [nz] at hval
  have hs : 13*(a+a⁻¹)= -1 := by
    apply mul_right_cancel₀ an
    rw [mul_assoc,add_mul,inv_mul_cancel₀ an,← sq,neg_one_mul]
    exact hval
  have rep := repShort n (mul_inv_cancel₀ an) hs
  let d := 4*3^n
  have hc : q+1 = 12*d := by rw [← hn];unfold d;ring
  have hq : a^(3*d)= -i := by
    rw [form,show 3*d=(q+1)/4 by omega]
    exact hpow
  have hcub : a^(4*d)=w^2 := by
    unfold a
    rw [← pow_mul,show 3*(4*d)=q+1 by omega,cub]
  let z := a^d
  have ez : z*(-i)=w^2 := by
    unfold z
    rw [← hq,← pow_add,show d+3*d=4*d by omega,hcub]
  have j : z^2-t*z+1=0 := by
    have e : 2*z=t-i := by
      have r : 2*w^2= -1-t*i := by
        have ew : 2*w=t*i-1 := by unfold w;field_simp
        linear_combination 2*hw2 - ew
      linear_combination 2*i*ez + i*r + (2*z-t)*hi
    apply mul_left_cancel₀ (pow_ne_zero 2 two)
    linear_combination (2*z-t-i)*e + hi - ht
  have sz : z + z⁻¹ = t := by
    have z0 : z≠0 := pow_ne_zero _ an
    apply mul_right_cancel₀ z0
    rw [add_mul,inv_mul_cancel₀ z0]
    linear_combination j
  refine ⟨?_,rep.2.1⟩
  rw [rep.2.2,inv_pow,sz,mul_comm]

end Thirteen

namespace Thirteen
open TwinCriterion

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem lower {q t n : ℕ} (hp : q.Prime) (hc : 16*3^(n+1) = q+1)
    (h13 : q%13 = 2) (h3 : q%3=2) (ht : t^2 = 3*(q+1))
    (ht4 : t%4 = 0) (ht13 : t%13 = 10) (hbig : 431 ≤ q) :
    (q:ℤ) ∣ (short n).1 - t*(short n).2 ∧ ¬(q:ℤ) ∣ (short n).1 + t*(short n).2 := by
  let _ : Fact q.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod q)
  have h4 : q%4=3 := by omega
  have lo : 41+6*t<q := by
    have : 36≤t := by nlinarith
    nlinarith
  have pos : 0<t := by nlinarith
  have ne {a : ℕ} (ha : 0<a) (he : a<q) : (a:L)≠0 :=
    mt (CharP.cast_eq_zero_iff L q a).mp (Nat.not_dvd_of_pos_of_lt ha he)
  have two : (2:L)≠0 := by exact_mod_cast ne (a:=2) (by decide) (by omega)
  have three : (3:L)≠0 := by exact_mod_cast ne (a:=3) (by decide) (by omega)
  have nz : (13:L)≠0 := by exact_mod_cast ne (a:=13) (by decide) (by omega)
  obtain ⟨x,hx⟩ := getRoot L 13 (by exact_mod_cast nz)
  obtain ⟨i,hi⟩ := getRoot L 4 (by push_cast;rw [show (4:L)=2^2 by ring];exact pow_ne_zero 2 two)
  have ii : i^2= -1 := by
    have h := hi.pow_eq_one
    rw [show i^4=(i^2)^2 by ring] at h
    rcases sq_eq_one_iff.mp h with e|e
    · have := hi.dvd_of_pow_eq_one 2 e;omega
    · exact e
  have tt : (t:L)^2 = 3 := by
    rw [← Nat.cast_pow,ht,Nat.cast_mul,Nat.cast_add,CharP.cast_eq_zero L q]
    norm_num
  have tf : (t:L)^q=t := map_natCast (frobenius L q) t
  have l := congrArg (algebraMap (ZMod q) L) (lower_char hp (by omega) ht ht4 ht13 lo)
  simp only [map_pow,map_add,map_mul,map_ofNat,map_natCast,map_neg,map_one] at l
  obtain ⟨e,hy⟩ := lower_field hx ii tt tf h4 h13 h3 hc two three nz l
  constructor
  · apply (CharP.intCast_eq_zero_iff L q _).mp
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    exact sub_eq_zero.mpr e
  · intro hd
    have z := (CharP.intCast_eq_zero_iff L q _).mpr hd
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast] at z
    rw [e,← two_mul] at z
    exact (mul_ne_zero two (mul_ne_zero (ne pos (by omega)) hy)) z

def weight (k : ℕ) := 4*3^((k+1)/2)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem lower_sign {k : ℕ} (hk : k%6=3) (hp : (center k - 1).Prime) :
    ((center k:ℤ)-1) ∣ (short (k-1)).1 - (weight k:ℤ)*(short (k-1)).2 ∧
    ¬ ((center k:ℤ)-1) ∣ (short (k-1)).1 + (weight k:ℤ)*(short (k-1)).2 := by
  have he : 3^k%13=1 := by
    obtain ⟨i,rfl⟩ := (show 3 ∣ k by omega)
    rw [pow_mul,Nat.pow_mod]
    norm_num
  have h3 : 3 ∣ 3^k := dvd_pow_self _ (by omega)
  have bg : 27≤3^k := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3 ≤ k)
  have wt : weight k ^2=3*center k := by
    unfold weight center
    rw [mul_pow,← pow_mul,show (k+1)/2*2=k+1 by omega]
    ring
  have w4 : weight k%4=0 := by unfold weight;omega
  have w13 : weight k%13=10 := by
    obtain ⟨i,e⟩ := (show ∃ i,(k+1)/2=3*i+2 from ⟨k/6,by omega⟩)
    unfold weight
    rw [e,pow_add,pow_mul,Nat.mul_mod,Nat.mul_mod ((3^3)^i),Nat.pow_mod (3^3) i]
    norm_num
  unfold center at hp wt ⊢
  have e := lower (t:=weight k) (n:=k-1) hp
    (by rw [Nat.sub_add_cancel (by omega : 1≤k)];omega)
    (by omega) (by omega) (by omega) w4 w13 (by omega)
  rwa [Int.natCast_sub (by omega : 1≤16*3^k),Nat.cast_one] at e

end Thirteen


namespace Thirteen
open TwinCriterion

/-- The cofactor is at most 16 but must be congruent to 1 or -1 modulo T. -/
lemma full_neighbor {T r m : ℕ} (large : 27 ≤ T) (hr : 2 ≤ r) (hd : r ∣ m)
    (size : m+1=16*T ∨ m=16*T+1) (res : T ∣ r-1 ∨ T ∣ r+1) : r=m := by
  obtain ⟨d,rfl⟩ := hd
  have low : T ≤ r+1 := by
    rcases res with h|h
    · have := Nat.le_of_dvd (by omega : 0<r-1) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  have cap : d ≤ 16 := by
    by_contra! h
    have := Nat.mul_le_mul_left r (show 17 ≤ d by omega)
    omega
  obtain ⟨b,hb⟩ : ∃ b, r*d = T*b+d ∨ r*d+d = T*b := by
    rcases res with ⟨a,e⟩|⟨a,e⟩
    · refine ⟨a*d,Or.inl ?_⟩
      rw [← mul_assoc,← e,← Nat.succ_mul]
      congr 1
      omega
    · refine ⟨a*d,Or.inr ?_⟩
      rw [← mul_assoc,← e,Nat.succ_mul]
  have eb : b = 16 := by
    rcases lt_trichotomy b 16 with h|h|h
    · have := Nat.mul_le_mul_left T (show b ≤ 15 by omega)
      omega
    · exact h
    · have := Nat.mul_le_mul_left T (show 17 ≤ b by omega)
      omega
  subst b
  rw [show d = 1 by omega, mul_one]

/-- No prime factor of a composite neighbor can divide the common trace score. -/
theorem full_hit {k r m : ℕ} (hk : k%6=3) (pr : r.Prime) (hd : r ∣ m)
    (hm : m+1=16*3^k ∨ m=16*3^k+1) (hit : r ∣ score (k-1)) : r=m := by
  have e : 3^k%13=1 := by
    obtain ⟨a,rfl⟩ := (show 3 ∣ k by omega)
    rw [pow_mul,Nat.pow_mod]
    norm_num
  have t : 3 ∣ 3^k := dvd_pow_self _ (by omega)
  have ne3 : r ≠ 3 := by intro h; subst r; omega
  have ne13 : r ≠ 13 := by intro h; subst r; omega
  have res := orderDivisor pr ne3 ne13 hit
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at res
  exact full_neighbor (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤k))
    pr.two_le hd hm res

/-- Both lower signs are covered, with no assumption about the upper neighbor. -/
theorem hit_lower {k r : ℕ} (hk : k%6=3) (pr : r.Prime) (hd : r ∣ center k-1)
    (hit : (r:ℤ) ∣ (short (k-1)).1 + (weight k:ℤ)*(short (k-1)).2 ∨
           (r:ℤ) ∣ (short (k-1)).1 - (weight k:ℤ)*(short (k-1)).2) :
    r = center k-1 := by
  have big : 1 ≤ center k := by change 0 < center k; unfold center; positivity
  have h : (r:ℤ) ∣ (center k:ℤ)-1 := by
    rw [← Int.natCast_one, ← Int.natCast_sub big]
    exact_mod_cast hd
  have ht : (weight k:ℤ)^2 = 3*(center k:ℤ) := by
    unfold weight center
    push_cast
    rw [mul_pow,← pow_mul,show (k+1)/2*2=k+1 by omega]
    ring
  apply full_hit hk pr hd (Or.inl (Nat.sub_add_cancel big))
  apply transfer
  right
  let x := (short (k-1)).1
  let y := (short (k-1)).2
  have prod : (r:ℤ) ∣ (x+(weight k:ℤ)*y)*(x-(weight k:ℤ)*y) :=
    hit.elim (fun e => dvd_mul_of_dvd_left e _) (fun e => dvd_mul_of_dvd_right e _)
  obtain ⟨a,ha⟩ := prod
  obtain ⟨d,hd'⟩ := h
  change (r:ℤ) ∣ x^2 - 3*y^2
  refine ⟨a+3*d*y^2,?_⟩
  linear_combination ha + y^2*ht + 3*y^2*hd'

theorem as_iterate (n : ℕ) :
    short n = ((fun z : ℤ × ℤ => (z.1^3-3*z.1*z.2^2,z.2^3))^[n]) (56447,28561) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [short,ih,Function.iterate_succ_apply'];rfl

/-- The negative sign is coprime to the lower neighbor. The positive
sign fails coprimality precisely when the lower neighbor is prime. -/
theorem lower_exact (k : ℕ) (hk : k%6=3) :
    let q : ℕ := 16*3^k-1
    let t : ℤ := 4*3^((k+1)/2)
    let z := ((fun z : ℤ × ℤ => (z.1^3 - 3*z.1*z.2^2, z.2^3))^[k-1]) (56447,28561)
    q.Coprime (z.1 + t*z.2).natAbs ∧
      (¬ q.Coprime (z.1 - t*z.2).natAbs ↔ q.Prime) := by
  have big : 1 ≤ center k := by change 0 < center k; unfold center; positivity
  have wt : (4:ℤ)*3^((k+1)/2) = (weight k:ℤ) := by unfold weight;push_cast;rfl
  rw [← as_iterate,wt]
  change (center k-1).Coprime ((short (k-1)).1 + (weight k:ℤ)*(short (k-1)).2).natAbs ∧
    (¬ (center k-1).Coprime ((short (k-1)).1 - (weight k:ℤ)*(short (k-1)).2).natAbs ↔
       (center k-1).Prime)
  constructor
  · apply Nat.coprime_of_dvd
    intro r pr hd e
    rw [← Int.natCast_dvd] at e
    have h := hit_lower hk pr hd (Or.inl e)
    subst r
    rw [Int.natCast_sub big,Int.natCast_one] at e
    exact (lower_sign hk pr).2 e
  · constructor
    · intro h
      obtain ⟨r,pr,hd,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have eq := hit_lower hk pr hd (Or.inr (Int.natCast_dvd.mpr e))
      exact eq ▸ pr
    · intro pr cop
      have h := pr.coprime_iff_not_dvd.mp cop
      apply h
      rw [← Int.natCast_dvd,Int.natCast_sub big,Int.natCast_one]
      exact (lower_sign hk pr).1

end Thirteen

theorem OMA.solution : OMA.R_oeis_a387060_R2_H2_R1.H1 := by
  intro k hk
  exact ⟨(Thirteen.lower_exact k hk).1,(Thirteen.lower_exact k hk).2.mp⟩
