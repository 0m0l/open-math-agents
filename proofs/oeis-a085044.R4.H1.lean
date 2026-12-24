import OMAReductions.R_oeis_a085044_R4
import Mathlib

/-!
# A085044 on every positive input below 2^64

The disjoint support argument is adapted from R2. Odd valuations of two
use the linear construction. Even valuations use primes t,p,q such that
1+2^(2*(a+1))*t^2 = p^4*q. All prime certificates use the Lucas criterion.
Research by Codex d6d80914 in collaboration with Codex 4e1cd5b1 and
Antigravity 62c1c436.
-/
namespace A085044Seed
def pm (n a : ℕ) : ℕ → ℕ → ℕ
 | 0, _ => 1 % n
 | k+1, j => ((pm n a k (j/2))^2 * (if j%2 = 1 then a else 1)) % n

lemma pm_good (n a k j : ℕ) (h : j < 2 ^ k) : pm n a k j = a^j % n := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using h
    simp [pm,this]
  | succ k ih =>
    rw [pow_succ] at h
    rw [pm,ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h)]
    have r : (a ^ (j/2))^2 * (if j%2=1 then a else 1) = a^j := by
      rw [← pow_mul]
      split
      · rw [← pow_succ, show j / 2 * 2 + 1 = j by omega]
      · rw [mul_one,show j / 2 * 2 = j by omega]
    conv_rhs => rw [← r]
    exact ((Nat.mod_modEq _ _).pow 2).mul_right _

def AP : List ℕ → Prop
 | [] => True
 | p::ps => Nat.Prime p ∧ AP ps

lemma AP.prime {l : List ℕ} (a : AP l) {q : ℕ} (h : q ∈ l) : q.Prime := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [AP] at a
    rcases List.mem_cons.mp h with rfl|h
    · exact a.1
    exact ih a.2 h

lemma pd {p : ℕ} (hp : p.Prime) (l : List ℕ) (h : p ∣ l.prod) : ∃ q ∈ l, p ∣ q := by
  induction l with
  | nil => simp at h; exact (hp.ne_one h).elim
  | cons q l ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with k|k
    · exact ⟨q,by simp,k⟩
    obtain ⟨t,ht,ht'⟩ := ih k
    exact ⟨t,List.mem_cons_of_mem _ ht,ht'⟩

def luc (n a b : ℕ) (l : List ℕ) : Bool :=
  decide (1 < n ∧ n < 2^b) && l.prod == n-1 &&
    pm n a b (n-1) == 1 && l.all fun q => pm n a b ((n-1)/q) != 1

lemma certify (n a b : ℕ) (l : List ℕ) (h : luc n a b l = true) (hs : AP l) : Nat.Prime n := by
  simp only [luc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hn,hu⟩,hl⟩,ha⟩,hr⟩ := h
  have : NeZero n := ⟨by omega⟩
  have he (j : ℕ) (hj : j < 2^b) : pm n a b j = 1 ↔ (a:ZMod n)^j = 1 := by
    rw [pm_good _ _ _ _ hj, ← Nat.cast_pow]
    change a ^ j % n = 1 ↔ ((a^j:ℕ) : ZMod n) = 1
    rw [← ZMod.val_injective n |>.eq_iff, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
  apply lucas_primality n (a:ZMod n) ((he _ (by omega : n-1 < 2^b)).mp ha)
  intro q hq hdiv
  obtain ⟨p,hp,hqp⟩ := pd hq l (by rw [hl];exact hdiv)
  have := (Nat.prime_dvd_prime_iff_eq hq (hs.prime hp)).mp hqp
  subst p
  exact mt (he _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : n-1 < 2^b))).mpr (hr q hp)

private theorem l1 : Nat.Prime 3 := certify 3 2 2 [2] (by decide +kernel) ⟨Nat.prime_two,trivial⟩
private theorem l2 : Nat.Prime 5 := certify 5 2 3 [2,2] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,trivial⟩
private theorem l3 : Nat.Prime 61 := certify 61 2 6 [2,2,3,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,trivial⟩
private theorem l4 : Nat.Prime 7 := certify 7 3 3 [2,3] (by decide +kernel) ⟨Nat.prime_two,l1,trivial⟩
private theorem l5 : Nat.Prime 127 := certify 127 3 7 [2,3,3,7] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,trivial⟩
private theorem l6 : Nat.Prime 509 := certify 509 2 9 [2,2,127] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l5,trivial⟩
private theorem l7 : Nat.Prime 11 := certify 11 2 4 [2,5] (by decide +kernel) ⟨Nat.prime_two,l2,trivial⟩
private theorem l8 : Nat.Prime 89 := certify 89 3 7 [2,2,2,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,trivial⟩
private theorem l9 : Nat.Prime 179 := certify 179 2 8 [2,89] (by decide +kernel) ⟨Nat.prime_two,l8,trivial⟩
private theorem l10 : Nat.Prime 359 := certify 359 7 9 [2,179] (by decide +kernel) ⟨Nat.prime_two,l9,trivial⟩
private theorem l11 : Nat.Prime 719 := certify 719 11 10 [2,359] (by decide +kernel) ⟨Nat.prime_two,l10,trivial⟩
private theorem l12 : Nat.Prime 113 := certify 113 3 7 [2,2,2,2,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,trivial⟩
private theorem l13 : Nat.Prime 227 := certify 227 2 8 [2,113] (by decide +kernel) ⟨Nat.prime_two,l12,trivial⟩
private theorem l14 : Nat.Prime 49033 := certify 49033 10 16 [2,2,2,3,3,3,227] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l13,trivial⟩
private theorem l15 : Nat.Prime 17 := certify 17 3 5 [2,2,2,2] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,trivial⟩
private theorem l16 : Nat.Prime 43 := certify 43 3 6 [2,3,7] (by decide +kernel) ⟨Nat.prime_two,l1,l4,trivial⟩
private theorem l17 : Nat.Prime 1721 := certify 1721 3 11 [2,2,2,5,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l16,trivial⟩
private theorem l18 : Nat.Prime 175543 := certify 175543 3 18 [2,3,17,1721] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l17,trivial⟩
private theorem l19 : Nat.Prime 49509764334089 := certify 49509764334089 3 46 [2,2,2,719,49033,175543] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l11,l14,l18,trivial⟩
private theorem l20 : Nat.Prime 9223372036854776167 := certify 9223372036854776167 3 64 [2,3,61,509,49509764334089] (by decide +kernel) ⟨Nat.prime_two,l1,l3,l6,l19,trivial⟩
private theorem l21 : Nat.Prime 18446744073709552333 := certify 18446744073709552333 2 65 [2,2,3,61,509,49509764334089] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l3,l6,l19,trivial⟩
private theorem l22 : Nat.Prime 23 := certify 23 5 5 [2,11] (by decide +kernel) ⟨Nat.prime_two,l7,trivial⟩
private theorem l23 : Nat.Prime 277 := certify 277 5 9 [2,2,3,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l22,trivial⟩
private theorem l24 : Nat.Prime 1663 := certify 1663 3 11 [2,3,277] (by decide +kernel) ⟨Nat.prime_two,l1,l23,trivial⟩
private theorem l25 : Nat.Prime 13 := certify 13 2 4 [2,2,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,trivial⟩
private theorem l26 : Nat.Prime 53 := certify 53 2 6 [2,2,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,trivial⟩
private theorem l27 : Nat.Prime 521 := certify 521 3 10 [2,2,2,5,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l25,trivial⟩
private theorem l28 : Nat.Prime 1932911 := certify 1932911 7 21 [2,5,7,53,521] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l26,l27,trivial⟩
private theorem l29 : Nat.Prime 2777268377953 := certify 2777268377953 7 42 [2,2,2,2,2,3,3,3,1663,1932911] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l24,l28,trivial⟩
private theorem l30 : Nat.Prime 257 := certify 257 3 9 [2,2,2,2,2,2,2,2] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,trivial⟩
private theorem l31 : Nat.Prime 139 := certify 139 2 8 [2,3,23] (by decide +kernel) ⟨Nat.prime_two,l1,l22,trivial⟩
private theorem l32 : Nat.Prime 1669 := certify 1669 2 11 [2,2,3,139] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l31,trivial⟩
private theorem l33 : Nat.Prime 181 := certify 181 2 8 [2,2,3,3,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,trivial⟩
private theorem l34 : Nat.Prime 2897 := certify 2897 3 12 [2,2,2,2,181] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l33,trivial⟩
private theorem l35 : Nat.Prime 41 := certify 41 6 6 [2,2,2,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,trivial⟩
private theorem l36 : Nat.Prime 151 := certify 151 6 8 [2,3,5,5] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,trivial⟩
private theorem l37 : Nat.Prime 19 := certify 19 2 5 [2,3,3] (by decide +kernel) ⟨Nat.prime_two,l1,l1,trivial⟩
private theorem l38 : Nat.Prime 37 := certify 37 2 6 [2,2,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,trivial⟩
private theorem l39 : Nat.Prime 4219 := certify 4219 2 13 [2,3,19,37] (by decide +kernel) ⟨Nat.prime_two,l1,l37,l38,trivial⟩
private theorem l40 : Nat.Prime 52239659 := certify 52239659 2 26 [2,41,151,4219] (by decide +kernel) ⟨Nat.prime_two,l35,l36,l39,trivial⟩
private theorem l41 : Nat.Prime 113157457079872577 := certify 113157457079872577 3 57 [2,2,2,2,2,2,7,1669,2897,52239659] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l32,l34,l40,trivial⟩
private theorem l42 : Nat.Prime 211 := certify 211 2 8 [2,3,5,7] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,trivial⟩
private theorem l43 : Nat.Prime 21523 := certify 21523 2 15 [2,3,17,211] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l42,trivial⟩
private theorem l44 : Nat.Prime 29 := certify 29 2 5 [2,2,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,trivial⟩
private theorem l45 : Nat.Prime 233 := certify 233 3 8 [2,2,2,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,trivial⟩
private theorem l46 : Nat.Prime 2797 := certify 2797 2 12 [2,2,3,233] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l45,trivial⟩
private theorem l47 : Nat.Prime 195791 := certify 195791 7 18 [2,5,7,2797] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l46,trivial⟩
private theorem l48 : Nat.Prime 809089861057 := certify 809089861057 5 40 [2,2,2,2,2,2,3,21523,195791] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l43,l47,trivial⟩
private theorem l49 : Nat.Prime 67 := certify 67 2 7 [2,3,11] (by decide +kernel) ⟨Nat.prime_two,l1,l7,trivial⟩
private theorem l50 : Nat.Prime 269 := certify 269 2 9 [2,2,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l49,trivial⟩
private theorem l51 : Nat.Prime 71 := certify 71 7 7 [2,5,7] (by decide +kernel) ⟨Nat.prime_two,l2,l4,trivial⟩
private theorem l52 : Nat.Prime 601 := certify 601 7 10 [2,2,2,3,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,trivial⟩
private theorem l53 : Nat.Prime 21589 := certify 21589 2 15 [2,2,3,7,257] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l30,trivial⟩
private theorem l54 : Nat.Prime 2857 := certify 2857 11 12 [2,2,2,3,7,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l15,trivial⟩
private theorem l55 : Nat.Prime 28571 := certify 28571 2 15 [2,5,2857] (by decide +kernel) ⟨Nat.prime_two,l2,l54,trivial⟩
private theorem l56 : Nat.Prime 8001370336958897 := certify 8001370336958897 3 53 [2,2,2,2,19,71,601,21589,28571] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l51,l52,l53,l55,trivial⟩
private theorem l57 : Nat.Prime 337 := certify 337 10 9 [2,2,2,2,3,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,trivial⟩
private theorem l58 : Nat.Prime 3371 := certify 3371 2 12 [2,5,337] (by decide +kernel) ⟨Nat.prime_two,l2,l57,trivial⟩
private theorem l59 : Nat.Prime 3883393 := certify 3883393 11 22 [2,2,2,2,2,2,2,3,3,3371] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l58,trivial⟩
private theorem l60 : Nat.Prime 248537153 := certify 248537153 3 28 [2,2,2,2,2,2,3883393] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l59,trivial⟩
private theorem l61 : Nat.Prime 497074307 := certify 497074307 2 29 [2,248537153] (by decide +kernel) ⟨Nat.prime_two,l60,trivial⟩
private theorem l62 : Nat.Prime 236607370133 := certify 236607370133 2 38 [2,2,7,17,497074307] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l15,l61,trivial⟩
private theorem l63 : Nat.Prime 31 := certify 31 3 5 [2,3,5] (by decide +kernel) ⟨Nat.prime_two,l1,l2,trivial⟩
private theorem l64 : Nat.Prime 193 := certify 193 5 8 [2,2,2,2,2,2,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,trivial⟩
private theorem l65 : Nat.Prime 349 := certify 349 2 9 [2,2,3,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l44,trivial⟩
private theorem l66 : Nat.Prime 96051083 := certify 96051083 2 27 [2,23,31,193,349] (by decide +kernel) ⟨Nat.prime_two,l22,l63,l64,l65,trivial⟩
private theorem l67 : Nat.Prime 63393714781 := certify 63393714781 6 36 [2,2,3,5,11,96051083] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l7,l66,trivial⟩
private theorem l68 : Nat.Prime 38036228868601 := certify 38036228868601 7 46 [2,2,2,3,5,5,63393714781] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,l67,trivial⟩
private theorem l69 : Nat.Prime 608579661897617 := certify 608579661897617 3 50 [2,2,2,2,38036228868601] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l68,trivial⟩
private theorem l70 : Nat.Prime 419 := certify 419 2 9 [2,11,19] (by decide +kernel) ⟨Nat.prime_two,l7,l37,trivial⟩
private theorem l71 : Nat.Prime 839 := certify 839 11 10 [2,419] (by decide +kernel) ⟨Nat.prime_two,l70,trivial⟩
private theorem l72 : Nat.Prime 313 := certify 313 10 9 [2,2,2,3,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l25,trivial⟩
private theorem l73 : Nat.Prime 907 := certify 907 2 10 [2,3,151] (by decide +kernel) ⟨Nat.prime_two,l1,l36,trivial⟩
private theorem l74 : Nat.Prime 2838911 := certify 2838911 11 22 [2,5,313,907] (by decide +kernel) ⟨Nat.prime_two,l2,l72,l73,trivial⟩
private theorem l75 : Nat.Prime 128619701767 := certify 128619701767 3 37 [2,3,3,3,839,2838911] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l71,l74,trivial⟩
private theorem l76 : Nat.Prime 281 := certify 281 3 9 [2,2,2,5,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l4,trivial⟩
private theorem l77 : Nat.Prime 47 := certify 47 5 6 [2,23] (by decide +kernel) ⟨Nat.prime_two,l22,trivial⟩
private theorem l78 : Nat.Prime 1223 := certify 1223 5 11 [2,13,47] (by decide +kernel) ⟨Nat.prime_two,l25,l77,trivial⟩
private theorem l79 : Nat.Prime 4523 := certify 4523 5 13 [2,7,17,19] (by decide +kernel) ⟨Nat.prime_two,l4,l15,l37,trivial⟩
private theorem l80 : Nat.Prime 56431 := certify 56431 3 16 [2,3,3,3,5,11,19] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l7,l37,trivial⟩
private theorem l81 : Nat.Prime 169812513717857 := certify 169812513717857 3 48 [2,2,2,2,2,17,1223,4523,56431] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l78,l79,l80,trivial⟩
private theorem l82 : Nat.Prime 51521 := certify 51521 3 16 [2,2,2,2,2,2,5,7,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l4,l22,trivial⟩
private theorem l83 : Nat.Prime 103043 := certify 103043 2 17 [2,51521] (by decide +kernel) ⟨Nat.prime_two,l82,trivial⟩
private theorem l84 : Nat.Prime 2679119 := certify 2679119 7 22 [2,13,103043] (by decide +kernel) ⟨Nat.prime_two,l25,l83,trivial⟩
private theorem l85 : Nat.Prime 216338859251 := certify 216338859251 6 38 [2,5,5,5,17,19,2679119] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l2,l15,l37,l84,trivial⟩
private theorem l86 : Nat.Prime 432677718503 := certify 432677718503 5 39 [2,216338859251] (by decide +kernel) ⟨Nat.prime_two,l85,trivial⟩
private theorem l87 : Nat.Prime 73 := certify 73 5 7 [2,2,2,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,trivial⟩
private theorem l88 : Nat.Prime 293 := certify 293 2 9 [2,2,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l87,trivial⟩
private theorem l89 : Nat.Prime 131 := certify 131 2 8 [2,5,13] (by decide +kernel) ⟨Nat.prime_two,l2,l25,trivial⟩
private theorem l90 : Nat.Prime 1117 := certify 1117 2 11 [2,2,3,3,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l63,trivial⟩
private theorem l91 : Nat.Prime 23943967 := certify 23943967 11 25 [2,3,23,29,31,193] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l44,l63,l64,trivial⟩
private theorem l92 : Nat.Prime 1625693070672977 := certify 1625693070672977 3 51 [2,2,2,2,29,131,1117,23943967] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l89,l90,l91,trivial⟩
private theorem l93 : Nat.Prime 5849 := certify 5849 3 13 [2,2,2,17,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l16,trivial⟩
private theorem l94 : Nat.Prime 173 := certify 173 2 8 [2,2,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l16,trivial⟩
private theorem l95 : Nat.Prime 347 := certify 347 2 9 [2,173] (by decide +kernel) ⟨Nat.prime_two,l94,trivial⟩
private theorem l96 : Nat.Prime 16657 := certify 16657 5 15 [2,2,2,2,3,347] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l95,trivial⟩
private theorem l97 : Nat.Prime 66629 := certify 66629 2 17 [2,2,16657] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l96,trivial⟩
private theorem l98 : Nat.Prime 1384260650593 := certify 1384260650593 5 41 [2,2,2,2,2,3,37,5849,66629] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l38,l93,l97,trivial⟩
private theorem l99 : Nat.Prime 83 := certify 83 2 7 [2,41] (by decide +kernel) ⟨Nat.prime_two,l35,trivial⟩
private theorem l100 : Nat.Prime 1549 := certify 1549 2 11 [2,2,3,3,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l16,trivial⟩
private theorem l101 : Nat.Prime 229253 := certify 229253 2 18 [2,2,37,1549] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l38,l100,trivial⟩
private theorem l102 : Nat.Prime 577 := certify 577 5 10 [2,2,2,2,2,2,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,trivial⟩
private theorem l103 : Nat.Prime 2273 := certify 2273 3 12 [2,2,2,2,2,71] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l51,trivial⟩
private theorem l104 : Nat.Prime 10492169 := certify 10492169 3 24 [2,2,2,577,2273] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l102,l103,trivial⟩
private theorem l105 : Nat.Prime 399289962479663 := certify 399289962479663 5 49 [2,83,229253,10492169] (by decide +kernel) ⟨Nat.prime_two,l99,l101,l104,trivial⟩
private theorem l106 : Nat.Prime 12777278799349217 := certify 12777278799349217 3 54 [2,2,2,2,2,399289962479663] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l105,trivial⟩
private theorem l107 : Nat.Prime 617 := certify 617 3 10 [2,2,2,7,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l7,trivial⟩
private theorem l108 : Nat.Prime 286568119 := certify 286568119 6 29 [2,3,3,3,3,47,61,617] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l77,l3,l107,trivial⟩
private theorem l109 : Nat.Prime 2210586469967 := certify 2210586469967 7 42 [2,7,19,29,286568119] (by decide +kernel) ⟨Nat.prime_two,l4,l37,l44,l108,trivial⟩
private theorem l110 : Nat.Prime 79 := certify 79 3 7 [2,3,13] (by decide +kernel) ⟨Nat.prime_two,l1,l25,trivial⟩
private theorem l111 : Nat.Prime 317 := certify 317 2 9 [2,2,79] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l110,trivial⟩
private theorem l112 : Nat.Prime 107 := certify 107 2 7 [2,53] (by decide +kernel) ⟨Nat.prime_two,l26,trivial⟩
private theorem l113 : Nat.Prime 50077 := certify 50077 2 16 [2,2,3,3,13,107] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l25,l112,trivial⟩
private theorem l114 : Nat.Prime 4273 := certify 4273 5 13 [2,2,2,2,3,89] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l8,trivial⟩
private theorem l115 : Nat.Prime 109 := certify 109 6 7 [2,2,3,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,trivial⟩
private theorem l116 : Nat.Prime 107693 := certify 107693 2 17 [2,2,13,19,109] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l37,l115,trivial⟩
private theorem l117 : Nat.Prime 5522066269 := certify 5522066269 6 33 [2,2,3,4273,107693] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l114,l116,trivial⟩
private theorem l118 : Nat.Prime 30971193405903857 := certify 30971193405903857 3 55 [2,2,2,2,7,50077,5522066269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l113,l117,trivial⟩
private theorem l119 : Nat.Prime 1033 := certify 1033 5 11 [2,2,2,3,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l16,trivial⟩
private theorem l120 : Nat.Prime 251 := certify 251 6 8 [2,5,5,5] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l2,trivial⟩
private theorem l121 : Nat.Prime 4519 := certify 4519 3 13 [2,3,3,251] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l120,trivial⟩
private theorem l122 : Nat.Prime 574487717383 := certify 574487717383 5 40 [2,3,3,3,43,53,1033,4519] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l16,l26,l119,l121,trivial⟩
private theorem l123 : Nat.Prime 6893852608597 := certify 6893852608597 2 43 [2,2,3,574487717383] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l122,trivial⟩
private theorem l124 : Nat.Prime 101 := certify 101 2 7 [2,2,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,trivial⟩
private theorem l125 : Nat.Prime 3907 := certify 3907 2 12 [2,3,3,7,31] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l63,trivial⟩
private theorem l126 : Nat.Prime 59 := certify 59 2 6 [2,29] (by decide +kernel) ⟨Nat.prime_two,l44,trivial⟩
private theorem l127 : Nat.Prime 1889 := certify 1889 3 11 [2,2,2,2,2,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l126,trivial⟩
private theorem l128 : Nat.Prime 3779 := certify 3779 2 12 [2,1889] (by decide +kernel) ⟨Nat.prime_two,l127,trivial⟩
private theorem l129 : Nat.Prime 7559 := certify 7559 13 13 [2,3779] (by decide +kernel) ⟨Nat.prime_two,l128,trivial⟩
private theorem l130 : Nat.Prime 308827 := certify 308827 2 19 [2,3,3,3,7,19,43] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l37,l16,trivial⟩
private theorem l131 : Nat.Prime 235822021729497857 := certify 235822021729497857 3 58 [2,2,2,2,2,2,2,2,101,3907,7559,308827] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l124,l125,l129,l130,trivial⟩
private theorem l132 : Nat.Prime 1087 := certify 1087 3 11 [2,3,181] (by decide +kernel) ⟨Nat.prime_two,l1,l33,trivial⟩
private theorem l133 : Nat.Prime 9697 := certify 9697 10 14 [2,2,2,2,2,3,101] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l124,trivial⟩
private theorem l134 : Nat.Prime 467 := certify 467 2 9 [2,233] (by decide +kernel) ⟨Nat.prime_two,l45,trivial⟩
private theorem l135 : Nat.Prime 20549 := certify 20549 2 15 [2,2,11,467] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l134,trivial⟩
private theorem l136 : Nat.Prime 271411193 := certify 271411193 3 29 [2,2,2,13,127,20549] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l5,l135,trivial⟩
private theorem l137 : Nat.Prime 2305843009213695563 := certify 2305843009213695563 2 62 [2,13,31,1087,9697,271411193] (by decide +kernel) ⟨Nat.prime_two,l25,l63,l132,l133,l136,trivial⟩
private theorem l138 : Nat.Prime 229 := certify 229 6 8 [2,2,3,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l37,trivial⟩
private theorem l139 : Nat.Prime 683 := certify 683 5 10 [2,11,31] (by decide +kernel) ⟨Nat.prime_two,l7,l63,trivial⟩
private theorem l140 : Nat.Prime 1367 := certify 1367 5 11 [2,683] (by decide +kernel) ⟨Nat.prime_two,l139,trivial⟩
private theorem l141 : Nat.Prime 353 := certify 353 3 9 [2,2,2,2,2,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,trivial⟩
private theorem l142 : Nat.Prime 2485121 := certify 2485121 3 22 [2,2,2,2,2,2,2,5,11,353] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l7,l141,trivial⟩
private theorem l143 : Nat.Prime 647254178024897 := certify 647254178024897 5 50 [2,2,2,2,2,2,13,229,1367,2485121] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l138,l140,l142,trivial⟩
private theorem l144 : Nat.Prime 9223372036854782251 := certify 9223372036854782251 2 64 [2,3,5,5,5,19,647254178024897] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l2,l37,l143,trivial⟩
private theorem l145 : Nat.Prime 103 := certify 103 5 7 [2,3,17] (by decide +kernel) ⟨Nat.prime_two,l1,l15,trivial⟩
private theorem l146 : Nat.Prime 2851 := certify 2851 2 12 [2,3,5,5,19] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l37,trivial⟩
private theorem l147 : Nat.Prime 93497 := certify 93497 3 17 [2,2,2,13,29,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l44,l63,trivial⟩
private theorem l148 : Nat.Prime 329468094493 := certify 329468094493 2 39 [2,2,3,103,2851,93497] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l145,l146,l147,trivial⟩
private theorem l149 : Nat.Prime 1317872377973 := certify 1317872377973 2 41 [2,2,329468094493] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l148,trivial⟩
private theorem l150 : Nat.Prime 84631 := certify 84631 6 17 [2,3,5,7,13,31] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l25,l63,trivial⟩
private theorem l151 : Nat.Prime 1201 := certify 1201 11 11 [2,2,2,2,3,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,trivial⟩
private theorem l152 : Nat.Prime 43237 := certify 43237 2 16 [2,2,3,3,1201] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l151,trivial⟩
private theorem l153 : Nat.Prime 1470059 := certify 1470059 6 21 [2,17,43237] (by decide +kernel) ⟨Nat.prime_two,l15,l152,trivial⟩
private theorem l154 : Nat.Prime 294011801 := certify 294011801 3 29 [2,2,2,5,5,1470059] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l153,trivial⟩
private theorem l155 : Nat.Prime 49765025460863 := certify 49765025460863 5 46 [2,84631,294011801] (by decide +kernel) ⟨Nat.prime_two,l150,l154,trivial⟩
private theorem l156 : Nat.Prime 407675088575389697 := certify 407675088575389697 3 59 [2,2,2,2,2,2,2,2,2,2,2,2,2,49765025460863] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l155,trivial⟩
private theorem l157 : Nat.Prime 167 := certify 167 5 8 [2,83] (by decide +kernel) ⟨Nat.prime_two,l99,trivial⟩
private theorem l158 : Nat.Prime 37409 := certify 37409 3 16 [2,2,2,2,2,7,167] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l157,trivial⟩
private theorem l159 : Nat.Prime 450001 := certify 450001 7 19 [2,2,2,2,3,3,5,5,5,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l2,l2,l2,trivial⟩
private theorem l160 : Nat.Prime 1144717943813 := certify 1144717943813 2 41 [2,2,17,37409,450001] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l158,l159,trivial⟩
private theorem l161 : Nat.Prime 44983 := certify 44983 3 16 [2,3,3,3,7,7,17] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l4,l15,trivial⟩
private theorem l162 : Nat.Prime 497389 := certify 497389 2 19 [2,2,3,181,229] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l33,l138,trivial⟩
private theorem l163 : Nat.Prime 7740367619 := certify 7740367619 2 33 [2,31,251,497389] (by decide +kernel) ⟨Nat.prime_two,l63,l120,l162,trivial⟩
private theorem l164 : Nat.Prime 15480735239 := certify 15480735239 7 34 [2,7740367619] (by decide +kernel) ⟨Nat.prime_two,l163,trivial⟩
private theorem l165 : Nat.Prime 256264128078184817 := certify 256264128078184817 3 58 [2,2,2,2,23,44983,15480735239] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l161,l164,trivial⟩
private theorem l166 : Nat.Prime 1151 := certify 1151 17 11 [2,5,5,23] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l22,trivial⟩
private theorem l167 : Nat.Prime 3709 := certify 3709 2 12 [2,2,3,3,103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l145,trivial⟩
private theorem l168 : Nat.Prime 39097 := certify 39097 5 16 [2,2,2,3,3,3,181] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l33,trivial⟩
private theorem l169 : Nat.Prime 2002888796677 := certify 2002888796677 7 41 [2,2,3,1151,3709,39097] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l166,l167,l168,trivial⟩
private theorem l170 : Nat.Prime 942719 := certify 942719 7 20 [2,7,17,17,233] (by decide +kernel) ⟨Nat.prime_two,l4,l15,l15,l45,trivial⟩
private theorem l171 : Nat.Prime 7901870659 := certify 7901870659 3 33 [2,3,11,127,942719] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l5,l170,trivial⟩
private theorem l172 : Nat.Prime 663757135357 := certify 663757135357 15 40 [2,2,3,7,7901870659] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l171,trivial⟩
private theorem l173 : Nat.Prime 43608843792954901 := certify 43608843792954901 6 56 [2,2,3,3,5,5,73,663757135357] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l87,l172,trivial⟩
private theorem l174 : Nat.Prime 697741500687278417 := certify 697741500687278417 3 60 [2,2,2,2,43608843792954901] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l173,trivial⟩
private theorem l175 : Nat.Prime 821 := certify 821 2 10 [2,2,5,41] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l35,trivial⟩
private theorem l176 : Nat.Prime 16421 := certify 16421 2 15 [2,2,5,821] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l175,trivial⟩
private theorem l177 : Nat.Prime 2167573 := certify 2167573 2 22 [2,2,3,11,16421] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l176,trivial⟩
private theorem l178 : Nat.Prime 850477612573 := certify 850477612573 2 40 [2,2,3,3,3,3,7,173,2167573] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l4,l94,l177,trivial⟩
private theorem l179 : Nat.Prime 1039 := certify 1039 3 11 [2,3,173] (by decide +kernel) ⟨Nat.prime_two,l1,l94,trivial⟩
private theorem l180 : Nat.Prime 22859 := certify 22859 2 15 [2,11,1039] (by decide +kernel) ⟨Nat.prime_two,l7,l179,trivial⟩
private theorem l181 : Nat.Prime 1499 := certify 1499 2 11 [2,7,107] (by decide +kernel) ⟨Nat.prime_two,l4,l112,trivial⟩
private theorem l182 : Nat.Prime 2999 := certify 2999 17 12 [2,1499] (by decide +kernel) ⟨Nat.prime_two,l181,trivial⟩
private theorem l183 : Nat.Prime 16524491 := certify 16524491 2 24 [2,5,19,29,2999] (by decide +kernel) ⟨Nat.prime_two,l2,l37,l44,l182,trivial⟩
private theorem l184 : Nat.Prime 99146947 := certify 99146947 2 27 [2,3,16524491] (by decide +kernel) ⟨Nat.prime_two,l1,l183,trivial⟩
private theorem l185 : Nat.Prime 162402699187 := certify 162402699187 2 38 [2,3,3,7,13,99146947] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l25,l184,trivial⟩
private theorem l186 : Nat.Prime 118795625622900257 := certify 118795625622900257 3 57 [2,2,2,2,2,22859,162402699187] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l180,l185,trivial⟩
private theorem l187 : Nat.Prime 119131 := certify 119131 2 17 [2,3,5,11,19,19] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l7,l37,l37,trivial⟩
private theorem l188 : Nat.Prime 16061 := certify 16061 12 14 [2,2,5,11,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l7,l87,trivial⟩
private theorem l189 : Nat.Prime 321221 := certify 321221 2 19 [2,2,5,16061] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l188,trivial⟩
private theorem l190 : Nat.Prime 5587037326847 := certify 5587037326847 5 43 [2,73,119131,321221] (by decide +kernel) ⟨Nat.prime_two,l87,l187,l189,trivial⟩
private theorem l191 : Nat.Prime 1439 := certify 1439 7 11 [2,719] (by decide +kernel) ⟨Nat.prime_two,l11,trivial⟩
private theorem l192 : Nat.Prime 9103 := certify 9103 6 14 [2,3,37,41] (by decide +kernel) ⟨Nat.prime_two,l1,l38,l35,trivial⟩
private theorem l193 : Nat.Prime 27739 := certify 27739 3 15 [2,3,3,23,67] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l22,l49,trivial⟩
private theorem l194 : Nat.Prime 189845717 := certify 189845717 2 28 [2,2,29,59,27739] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l44,l126,l193,trivial⟩
private theorem l195 : Nat.Prime 4337031944670259217 := certify 4337031944670259217 3 62 [2,2,2,2,109,1439,9103,189845717] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l115,l191,l192,l194,trivial⟩
private theorem l196 : Nat.Prime 12097 := certify 12097 5 14 [2,2,2,2,2,2,3,3,3,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l4,trivial⟩
private theorem l197 : Nat.Prime 943567 := certify 943567 7 20 [2,3,13,12097] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l196,trivial⟩
private theorem l198 : Nat.Prime 283 := certify 283 3 9 [2,3,47] (by decide +kernel) ⟨Nat.prime_two,l1,l77,trivial⟩
private theorem l199 : Nat.Prime 1885913 := certify 1885913 3 21 [2,2,2,7,7,17,283] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l4,l15,l198,trivial⟩
private theorem l200 : Nat.Prime 3558970543343 := certify 3558970543343 5 42 [2,943567,1885913] (by decide +kernel) ⟨Nat.prime_two,l197,l199,trivial⟩
private theorem l201 : Nat.Prime 911 := certify 911 17 10 [2,5,7,13] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l25,trivial⟩
private theorem l202 : Nat.Prime 6143 := certify 6143 5 13 [2,37,83] (by decide +kernel) ⟨Nat.prime_two,l38,l99,trivial⟩
private theorem l203 : Nat.Prime 197 := certify 197 2 8 [2,2,7,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l4,trivial⟩
private theorem l204 : Nat.Prime 4162217 := certify 4162217 3 22 [2,2,2,19,139,197] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l31,l203,trivial⟩
private theorem l205 : Nat.Prime 1351361038241853857 := certify 1351361038241853857 3 61 [2,2,2,2,2,7,7,37,911,6143,4162217] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l4,l38,l201,l202,l204,trivial⟩
private theorem l206 : Nat.Prime 487 := certify 487 3 9 [2,3,3,3,3,3] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l1,trivial⟩
private theorem l207 : Nat.Prime 97 := certify 97 5 7 [2,2,2,2,2,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,trivial⟩
private theorem l208 : Nat.Prime 389 := certify 389 2 9 [2,2,97] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l207,trivial⟩
private theorem l209 : Nat.Prime 163 := certify 163 2 8 [2,3,3,3,3] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,trivial⟩
private theorem l210 : Nat.Prime 80849 := certify 80849 3 17 [2,2,2,2,31,163] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l63,l209,trivial⟩
private theorem l211 : Nat.Prime 4850941 := certify 4850941 2 23 [2,2,3,5,80849] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l210,trivial⟩
private theorem l212 : Nat.Prime 3774032099 := certify 3774032099 2 32 [2,389,4850941] (by decide +kernel) ⟨Nat.prime_two,l208,l211,trivial⟩
private theorem l213 : Nat.Prime 3675907264427 := certify 3675907264427 2 42 [2,487,3774032099] (by decide +kernel) ⟨Nat.prime_two,l206,l212,trivial⟩
private theorem l214 : Nat.Prime 239 := certify 239 7 8 [2,7,17] (by decide +kernel) ⟨Nat.prime_two,l4,l15,trivial⟩
private theorem l215 : Nat.Prime 479 := certify 479 13 9 [2,239] (by decide +kernel) ⟨Nat.prime_two,l214,trivial⟩
private theorem l216 : Nat.Prime 32573 := certify 32573 2 15 [2,2,17,479] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l215,trivial⟩
private theorem l217 : Nat.Prime 65147 := certify 65147 2 16 [2,32573] (by decide +kernel) ⟨Nat.prime_two,l216,trivial⟩
private theorem l218 : Nat.Prime 3191 := certify 3191 11 12 [2,5,11,29] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l44,trivial⟩
private theorem l219 : Nat.Prime 119504679523 := certify 119504679523 2 37 [2,3,29,31,53,131,3191] (by decide +kernel) ⟨Nat.prime_two,l1,l44,l63,l26,l89,l218,trivial⟩
private theorem l220 : Nat.Prime 1370225358811739057 := certify 1370225358811739057 3 61 [2,2,2,2,11,65147,119504679523] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l217,l219,trivial⟩
private theorem l221 : Nat.Prime 45667651 := certify 45667651 7 26 [2,3,5,5,7,23,31,61] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l4,l22,l63,l3,trivial⟩
private theorem l222 : Nat.Prime 11255066594857 := certify 11255066594857 5 44 [2,2,2,3,3,3,7,163,45667651] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l4,l209,l221,trivial⟩
private theorem l223 : Nat.Prime 6217 := certify 6217 5 13 [2,2,2,3,7,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l38,trivial⟩
private theorem l224 : Nat.Prime 51539 := certify 51539 2 16 [2,73,353] (by decide +kernel) ⟨Nat.prime_two,l87,l141,trivial⟩
private theorem l225 : Nat.Prime 19801 := certify 19801 13 15 [2,2,2,3,3,5,5,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l7,trivial⟩
private theorem l226 : Nat.Prime 316817 := certify 316817 3 19 [2,2,2,2,19801] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l225,trivial⟩
private theorem l227 : Nat.Prime 1900903 := certify 1900903 5 21 [2,3,316817] (by decide +kernel) ⟨Nat.prime_two,l1,l226,trivial⟩
private theorem l228 : Nat.Prime 25276425046987 := certify 25276425046987 2 45 [2,3,43,51539,1900903] (by decide +kernel) ⟨Nat.prime_two,l1,l16,l224,l227,trivial⟩
private theorem l229 : Nat.Prime 10057186209095563457 := certify 10057186209095563457 3 64 [2,2,2,2,2,2,6217,25276425046987] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l223,l228,trivial⟩
private theorem l230 : Nat.Prime 4969 := certify 4969 11 13 [2,2,2,3,3,3,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l22,trivial⟩
private theorem l231 : Nat.Prime 715537 := certify 715537 5 20 [2,2,2,2,3,3,4969] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l230,trivial⟩
private theorem l232 : Nat.Prime 643 := certify 643 11 10 [2,3,107] (by decide +kernel) ⟨Nat.prime_two,l1,l112,trivial⟩
private theorem l233 : Nat.Prime 71726651 := certify 71726651 2 27 [2,5,5,23,97,643] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l22,l207,l232,trivial⟩
private theorem l234 : Nat.Prime 32025597350190289 := certify 32025597350190289 11 55 [2,2,2,2,3,13,715537,71726651] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l25,l231,l233,trivial⟩
private theorem l235 : Nat.Prime 576460752303425203 := certify 576460752303425203 2 60 [2,3,3,32025597350190289] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l234,trivial⟩
private theorem l236 : Nat.Prime 463 := certify 463 3 9 [2,3,7,11] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l7,trivial⟩
private theorem l237 : Nat.Prime 941 := certify 941 2 10 [2,2,5,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l77,trivial⟩
private theorem l238 : Nat.Prime 15684589 := certify 15684589 10 24 [2,2,3,3,463,941] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l236,l237,trivial⟩
private theorem l239 : Nat.Prime 2447 := certify 2447 5 12 [2,1223] (by decide +kernel) ⟨Nat.prime_two,l78,trivial⟩
private theorem l240 : Nat.Prime 1451 := certify 1451 2 11 [2,5,5,29] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l44,trivial⟩
private theorem l241 : Nat.Prime 8707 := certify 8707 5 14 [2,3,1451] (by decide +kernel) ⟨Nat.prime_two,l1,l240,trivial⟩
private theorem l242 : Nat.Prime 87071 := certify 87071 17 17 [2,5,8707] (by decide +kernel) ⟨Nat.prime_two,l2,l241,trivial⟩
private theorem l243 : Nat.Prime 2130627371 := certify 2130627371 6 31 [2,5,2447,87071] (by decide +kernel) ⟨Nat.prime_two,l2,l239,l242,trivial⟩
private theorem l244 : Nat.Prime 4611686018427401623 := certify 4611686018427401623 3 63 [2,3,23,15684589,2130627371] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l238,l243,trivial⟩
private theorem l245 : Nat.Prime 149 := certify 149 2 8 [2,2,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l38,trivial⟩
private theorem l246 : Nat.Prime 86719 := certify 86719 6 17 [2,3,97,149] (by decide +kernel) ⟨Nat.prime_two,l1,l207,l245,trivial⟩
private theorem l247 : Nat.Prime 17747 := certify 17747 2 15 [2,19,467] (by decide +kernel) ⟨Nat.prime_two,l37,l134,trivial⟩
private theorem l248 : Nat.Prime 2449087 := certify 2449087 3 22 [2,3,23,17747] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l247,trivial⟩
private theorem l249 : Nat.Prime 8920059773227 := certify 8920059773227 2 44 [2,3,7,86719,2449087] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l246,l248,trivial⟩
private theorem l250 : Nat.Prime 186311 := certify 186311 13 18 [2,5,31,601] (by decide +kernel) ⟨Nat.prime_two,l2,l63,l52,trivial⟩
private theorem l251 : Nat.Prime 3353599 := certify 3353599 3 22 [2,3,3,186311] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l250,trivial⟩
private theorem l252 : Nat.Prime 641 := certify 641 3 10 [2,2,2,2,2,2,2,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,trivial⟩
private theorem l253 : Nat.Prime 1283 := certify 1283 2 11 [2,641] (by decide +kernel) ⟨Nat.prime_two,l252,trivial⟩
private theorem l254 : Nat.Prime 1474441 := certify 1474441 7 21 [2,2,2,3,5,11,1117] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l7,l90,trivial⟩
private theorem l255 : Nat.Prime 3783415607 := certify 3783415607 5 32 [2,1283,1474441] (by decide +kernel) ⟨Nat.prime_two,l253,l254,trivial⟩
private theorem l256 : Nat.Prime 298829160768563854337 := certify 298829160768563854337 3 69 [2,2,2,2,2,2,2,2,2,2,23,3353599,3783415607] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l251,l255,trivial⟩
private theorem l257 : Nat.Prime 15923 := certify 15923 2 14 [2,19,419] (by decide +kernel) ⟨Nat.prime_two,l37,l70,trivial⟩
private theorem l258 : Nat.Prime 1381 := certify 1381 2 11 [2,2,3,5,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l22,trivial⟩
private theorem l259 : Nat.Prime 16573 := certify 16573 2 15 [2,2,3,1381] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l258,trivial⟩
private theorem l260 : Nat.Prime 3447483507257 := certify 3447483507257 3 42 [2,2,2,23,71,15923,16573] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l51,l257,l259,trivial⟩
private theorem l261 : Nat.Prime 85121 := certify 85121 6 17 [2,2,2,2,2,2,2,5,7,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l4,l37,trivial⟩
private theorem l262 : Nat.Prime 170243 := certify 170243 2 18 [2,85121] (by decide +kernel) ⟨Nat.prime_two,l261,trivial⟩
private theorem l263 : Nat.Prime 15217 := certify 15217 10 14 [2,2,2,2,3,317] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l111,trivial⟩
private theorem l264 : Nat.Prime 60869 := certify 60869 2 16 [2,2,15217] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l263,trivial⟩
private theorem l265 : Nat.Prime 5599949 := certify 5599949 2 23 [2,2,23,60869] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l22,l264,trivial⟩
private theorem l266 : Nat.Prime 593605793899 := certify 593605793899 2 40 [2,3,3,3,13,151,5599949] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l25,l36,l265,trivial⟩
private theorem l267 : Nat.Prime 37189061070835064177 := certify 37189061070835064177 5 66 [2,2,2,2,23,170243,593605793899] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l262,l266,trivial⟩
private theorem l268 : Nat.Prime 199 := certify 199 3 8 [2,3,3,11] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l7,trivial⟩
private theorem l269 : Nat.Prime 5573 := certify 5573 2 13 [2,2,7,199] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l268,trivial⟩
private theorem l270 : Nat.Prime 66877 := certify 66877 5 17 [2,2,3,5573] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l269,trivial⟩
private theorem l271 : Nat.Prime 7728903197857 := certify 7728903197857 5 43 [2,2,2,2,2,3,3,23,73,239,66877] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l22,l87,l214,l270,trivial⟩
private theorem l272 : Nat.Prime 6343 := certify 6343 3 13 [2,3,7,151] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l36,trivial⟩
private theorem l273 : Nat.Prime 448633 := certify 448633 5 19 [2,2,2,3,3,3,31,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l63,l49,trivial⟩
private theorem l274 : Nat.Prime 14303317307 := certify 14303317307 2 34 [2,19,839,448633] (by decide +kernel) ⟨Nat.prime_two,l37,l71,l273,trivial⟩
private theorem l275 : Nat.Prime 166240409071051341137 := certify 166240409071051341137 3 68 [2,2,2,2,11,29,359,6343,14303317307] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l44,l10,l272,l274,trivial⟩
private theorem l276 : Nat.Prime 919 := certify 919 7 10 [2,3,3,3,17] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l15,trivial⟩
private theorem l277 : Nat.Prime 491 := certify 491 2 9 [2,5,7,7] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l4,trivial⟩
private theorem l278 : Nat.Prime 90378371 := certify 90378371 2 27 [2,5,79,233,491] (by decide +kernel) ⟨Nat.prime_two,l2,l110,l45,l277,trivial⟩
private theorem l279 : Nat.Prime 3654539809757 := certify 3654539809757 2 42 [2,2,11,919,90378371] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l276,l278,trivial⟩
private theorem l280 : Nat.Prime 239851 := certify 239851 3 18 [2,3,3,5,5,13,41] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l2,l25,l35,trivial⟩
private theorem l281 : Nat.Prime 2347 := certify 2347 3 12 [2,3,17,23] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l22,trivial⟩
private theorem l282 : Nat.Prime 534073 := certify 534073 10 20 [2,2,2,3,7,11,17,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l7,l15,l15,trivial⟩
private theorem l283 : Nat.Prime 15041631973 := certify 15041631973 2 34 [2,2,3,2347,534073] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l281,l282,trivial⟩
private theorem l284 : Nat.Prime 1096756142988230993 := certify 1096756142988230993 3 60 [2,2,2,2,19,239851,15041631973] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l280,l283,trivial⟩
private theorem l285 : Nat.Prime 35096196575623391777 := certify 35096196575623391777 3 65 [2,2,2,2,2,1096756142988230993] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l284,trivial⟩
private theorem l286 : Nat.Prime 431 := certify 431 7 9 [2,5,43] (by decide +kernel) ⟨Nat.prime_two,l2,l16,trivial⟩
private theorem l287 : Nat.Prime 3449 := certify 3449 3 12 [2,2,2,431] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l286,trivial⟩
private theorem l288 : Nat.Prime 6899 := certify 6899 2 13 [2,3449] (by decide +kernel) ⟨Nat.prime_two,l287,trivial⟩
private theorem l289 : Nat.Prime 231930583 := certify 231930583 5 28 [2,3,13,431,6899] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l286,l288,trivial⟩
private theorem l290 : Nat.Prime 24584641799 := certify 24584641799 7 35 [2,53,231930583] (by decide +kernel) ⟨Nat.prime_two,l26,l289,trivial⟩
private theorem l291 : Nat.Prime 7817916092083 := certify 7817916092083 3 43 [2,3,53,24584641799] (by decide +kernel) ⟨Nat.prime_two,l1,l26,l290,trivial⟩
private theorem l292 : Nat.Prime 439 := certify 439 15 9 [2,3,73] (by decide +kernel) ⟨Nat.prime_two,l1,l87,trivial⟩
private theorem l293 : Nat.Prime 307 := certify 307 5 9 [2,3,3,17] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l15,trivial⟩
private theorem l294 : Nat.Prime 1229 := certify 1229 2 11 [2,2,307] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l293,trivial⟩
private theorem l295 : Nat.Prime 2459 := certify 2459 2 12 [2,1229] (by decide +kernel) ⟨Nat.prime_two,l294,trivial⟩
private theorem l296 : Nat.Prime 343281319 := certify 343281319 3 29 [2,3,53,439,2459] (by decide +kernel) ⟨Nat.prime_two,l1,l26,l292,l295,trivial⟩
private theorem l297 : Nat.Prime 4861 := certify 4861 11 13 [2,2,3,3,3,3,3,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l1,l2,trivial⟩
private theorem l298 : Nat.Prime 5437 := certify 5437 5 13 [2,2,3,3,151] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l36,trivial⟩
private theorem l299 : Nat.Prime 848173 := certify 848173 5 20 [2,2,3,13,5437] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,l298,trivial⟩
private theorem l300 : Nat.Prime 24737813719 := certify 24737813719 3 35 [2,3,4861,848173] (by decide +kernel) ⟨Nat.prime_two,l1,l297,l299,trivial⟩
private theorem l301 : Nat.Prime 135872469162153845777 := certify 135872469162153845777 3 67 [2,2,2,2,343281319,24737813719] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l296,l300,trivial⟩
private theorem l302 : Nat.Prime 10837 := certify 10837 2 14 [2,2,3,3,7,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l16,trivial⟩
private theorem l303 : Nat.Prime 25633 := certify 25633 5 15 [2,2,2,2,2,3,3,89] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l8,trivial⟩
private theorem l304 : Nat.Prime 1845577 := certify 1845577 5 21 [2,2,2,3,3,25633] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l303,trivial⟩
private theorem l305 : Nat.Prime 11073463 := certify 11073463 5 24 [2,3,1845577] (by decide +kernel) ⟨Nat.prime_two,l1,l304,trivial⟩
private theorem l306 : Nat.Prime 1920049896497 := certify 1920049896497 3 41 [2,2,2,2,10837,11073463] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l302,l305,trivial⟩
private theorem l307 : Nat.Prime 4001 := certify 4001 3 12 [2,2,2,2,2,5,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l2,trivial⟩
private theorem l308 : Nat.Prime 223 := certify 223 3 8 [2,3,37] (by decide +kernel) ⟨Nat.prime_two,l1,l38,trivial⟩
private theorem l309 : Nat.Prime 149411 := certify 149411 2 18 [2,5,67,223] (by decide +kernel) ⟨Nat.prime_two,l2,l49,l308,trivial⟩
private theorem l310 : Nat.Prime 8657309 := certify 8657309 2 24 [2,2,11,11,31,577] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l7,l63,l102,trivial⟩
private theorem l311 : Nat.Prime 328977743 := certify 328977743 5 29 [2,19,8657309] (by decide +kernel) ⟨Nat.prime_two,l37,l310,trivial⟩
private theorem l312 : Nat.Prime 6293143268193643937 := certify 6293143268193643937 3 63 [2,2,2,2,2,4001,149411,328977743] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l307,l309,l311,trivial⟩
private theorem l313 : Nat.Prime 461 := certify 461 2 9 [2,2,5,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l22,trivial⟩
private theorem l314 : Nat.Prime 82837 := certify 82837 2 17 [2,2,3,3,3,13,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l25,l126,trivial⟩
private theorem l315 : Nat.Prime 331349 := certify 331349 2 19 [2,2,82837] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l314,trivial⟩
private theorem l316 : Nat.Prime 2148302566897 := certify 2148302566897 10 41 [2,2,2,2,3,293,461,331349] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l88,l313,l315,trivial⟩
private theorem l317 : Nat.Prime 6061141 := certify 6061141 6 23 [2,2,3,3,5,151,223] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l36,l308,trivial⟩
private theorem l318 : Nat.Prime 619 := certify 619 2 10 [2,3,103] (by decide +kernel) ⟨Nat.prime_two,l1,l145,trivial⟩
private theorem l319 : Nat.Prime 93480143 := certify 93480143 5 27 [2,7,7,23,67,619] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l22,l49,l318,trivial⟩
private theorem l320 : Nat.Prime 1133192654846327 := certify 1133192654846327 5 51 [2,6061141,93480143] (by decide +kernel) ⟨Nat.prime_two,l317,l319,trivial⟩
private theorem l321 : Nat.Prime 7488137063224528817 := certify 7488137063224528817 3 63 [2,2,2,2,7,59,1133192654846327] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l126,l320,trivial⟩
private theorem l322 : Nat.Prime 569 := certify 569 3 10 [2,2,2,71] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l51,trivial⟩
private theorem l323 : Nat.Prime 9091 := certify 9091 3 14 [2,3,3,5,101] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l124,trivial⟩
private theorem l324 : Nat.Prime 45953 := certify 45953 3 16 [2,2,2,2,2,2,2,359] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l10,trivial⟩
private theorem l325 : Nat.Prime 835517447 := certify 835517447 5 30 [2,9091,45953] (by decide +kernel) ⟨Nat.prime_two,l323,l324,trivial⟩
private theorem l326 : Nat.Prime 10459007401547 := certify 10459007401547 2 44 [2,11,569,835517447] (by decide +kernel) ⟨Nat.prime_two,l7,l322,l325,trivial⟩
private theorem l327 : Nat.Prime 2713 := certify 2713 5 12 [2,2,2,3,113] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l12,trivial⟩
private theorem l328 : Nat.Prime 9007 := certify 9007 3 14 [2,3,19,79] (by decide +kernel) ⟨Nat.prime_two,l1,l37,l110,trivial⟩
private theorem l329 : Nat.Prime 1026799 := certify 1026799 3 20 [2,3,19,9007] (by decide +kernel) ⟨Nat.prime_two,l1,l37,l328,trivial⟩
private theorem l330 : Nat.Prime 11142822749 := certify 11142822749 2 34 [2,2,2713,1026799] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l327,l329,trivial⟩
private theorem l331 : Nat.Prime 133713872989 := certify 133713872989 2 37 [2,2,3,11142822749] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l330,trivial⟩
private theorem l332 : Nat.Prime 16574101984732529 := certify 16574101984732529 3 54 [2,2,2,2,61,127,133713872989] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l3,l5,l331,trivial⟩
private theorem l333 : Nat.Prime 138957271039997523137 := certify 138957271039997523137 3 67 [2,2,2,2,2,2,131,16574101984732529] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l89,l332,trivial⟩
private theorem l334 : Nat.Prime 126601 := certify 126601 11 17 [2,2,2,3,5,5,211] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,l42,trivial⟩
private theorem l335 : Nat.Prime 1519213 := certify 1519213 2 21 [2,2,3,126601] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l334,trivial⟩
private theorem l336 : Nat.Prime 4789 := certify 4789 2 13 [2,2,3,3,7,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l37,trivial⟩
private theorem l337 : Nat.Prime 57008257 := certify 57008257 5 26 [2,2,2,2,2,2,2,3,31,4789] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l63,l336,trivial⟩
private theorem l338 : Nat.Prime 4503599627370533 := certify 4503599627370533 2 53 [2,2,13,1519213,57008257] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l335,l337,trivial⟩
private theorem l339 : Nat.Prime 144115188075857057 := certify 144115188075857057 3 58 [2,2,2,2,2,4503599627370533] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l338,trivial⟩
private theorem l340 : Nat.Prime 2539 := certify 2539 2 12 [2,3,3,3,47] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l77,trivial⟩
private theorem l341 : Nat.Prime 48673 := certify 48673 15 16 [2,2,2,2,2,3,3,13,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l25,l25,trivial⟩
private theorem l342 : Nat.Prime 293906069741 := certify 293906069741 2 39 [2,2,5,29,29,359,48673] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l44,l44,l10,l341,trivial⟩
private theorem l343 : Nat.Prime 2305843009213712911 := certify 2305843009213712911 3 62 [2,3,5,103,2539,293906069741] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l145,l340,l342,trivial⟩
private theorem l344 : Nat.Prime 15737 := certify 15737 3 14 [2,2,2,7,281] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l76,trivial⟩
private theorem l345 : Nat.Prime 598007 := certify 598007 5 20 [2,19,15737] (by decide +kernel) ⟨Nat.prime_two,l37,l344,trivial⟩
private theorem l346 : Nat.Prime 830033717 := certify 830033717 2 30 [2,2,347,598007] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l95,l345,trivial⟩
private theorem l347 : Nat.Prime 190907754911 := certify 190907754911 11 38 [2,5,23,830033717] (by decide +kernel) ⟨Nat.prime_two,l2,l22,l346,trivial⟩
private theorem l348 : Nat.Prime 1145446529467 := certify 1145446529467 5 41 [2,3,190907754911] (by decide +kernel) ⟨Nat.prime_two,l1,l347,trivial⟩
private theorem l349 : Nat.Prime 593 := certify 593 3 10 [2,2,2,2,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l38,trivial⟩
private theorem l350 : Nat.Prime 46895201 := certify 46895201 6 26 [2,2,2,2,2,5,5,11,73,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l7,l87,l87,trivial⟩
private theorem l351 : Nat.Prime 43893908137 := certify 43893908137 5 36 [2,2,2,3,3,13,46895201] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l25,l350,trivial⟩
private theorem l352 : Nat.Prime 7637540015839 := certify 7637540015839 6 43 [2,3,29,43893908137] (by decide +kernel) ⟨Nat.prime_two,l1,l44,l351,trivial⟩
private theorem l353 : Nat.Prime 78841897881265110017 := certify 78841897881265110017 3 67 [2,2,2,2,2,2,2,2,2,2,17,593,7637540015839] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l349,l352,trivial⟩
private theorem l354 : Nat.Prime 11093 := certify 11093 2 14 [2,2,47,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l77,l126,trivial⟩
private theorem l355 : Nat.Prime 1049 := certify 1049 3 11 [2,2,2,131] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l89,trivial⟩
private theorem l356 : Nat.Prime 12589 := certify 12589 2 14 [2,2,3,1049] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l355,trivial⟩
private theorem l357 : Nat.Prime 1291481137697 := certify 1291481137697 3 41 [2,2,2,2,2,17,17,11093,12589] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l15,l354,l356,trivial⟩
private theorem l358 : Nat.Prime 3547 := certify 3547 2 12 [2,3,3,197] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l203,trivial⟩
private theorem l359 : Nat.Prime 4759 := certify 4759 3 13 [2,3,13,61] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l3,trivial⟩
private theorem l360 : Nat.Prime 26333069881 := certify 26333069881 7 35 [2,2,2,3,5,13,3547,4759] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l25,l358,l359,trivial⟩
private theorem l361 : Nat.Prime 50822824870331 := certify 50822824870331 2 46 [2,5,193,26333069881] (by decide +kernel) ⟨Nat.prime_two,l2,l64,l360,trivial⟩
private theorem l362 : Nat.Prime 5218995885934290391 := certify 5218995885934290391 3 63 [2,3,3,5,7,163,50822824870331] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l4,l209,l361,trivial⟩
private theorem l363 : Nat.Prime 83503934174948646257 := certify 83503934174948646257 3 67 [2,2,2,2,5218995885934290391] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l362,trivial⟩
private theorem l364 : Nat.Prime 3373 := certify 3373 5 12 [2,2,3,281] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l76,trivial⟩
private theorem l365 : Nat.Prime 42901 := certify 42901 6 16 [2,2,3,5,5,11,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l2,l7,l25,trivial⟩
private theorem l366 : Nat.Prime 18811659491 := certify 18811659491 2 35 [2,5,13,3373,42901] (by decide +kernel) ⟨Nat.prime_two,l2,l25,l364,l365,trivial⟩
private theorem l367 : Nat.Prime 8954349917717 := certify 8954349917717 2 44 [2,2,7,17,18811659491] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l15,l366,trivial⟩
private theorem l368 : Nat.Prime 8527 := certify 8527 5 14 [2,3,7,7,29] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l4,l44,trivial⟩
private theorem l369 : Nat.Prime 773 := certify 773 2 10 [2,2,193] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l64,trivial⟩
private theorem l370 : Nat.Prime 180883 := certify 180883 2 18 [2,3,3,13,773] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l25,l369,trivial⟩
private theorem l371 : Nat.Prime 137 := certify 137 3 8 [2,2,2,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,trivial⟩
private theorem l372 : Nat.Prime 311 := certify 311 17 9 [2,5,31] (by decide +kernel) ⟨Nat.prime_two,l2,l63,trivial⟩
private theorem l373 : Nat.Prime 462200737 := certify 462200737 7 29 [2,2,2,2,2,3,113,137,311] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l12,l371,l372,trivial⟩
private theorem l374 : Nat.Prime 3570170598676930739537 := certify 3570170598676930739537 3 72 [2,2,2,2,313,8527,180883,462200737] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l72,l368,l370,l373,trivial⟩
private theorem l375 : Nat.Prime 4111 := certify 4111 12 13 [2,3,5,137] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l371,trivial⟩
private theorem l376 : Nat.Prime 1027751 := certify 1027751 7 20 [2,5,5,5,4111] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l2,l375,trivial⟩
private theorem l377 : Nat.Prime 489209477 := certify 489209477 2 29 [2,2,7,17,1027751] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l15,l376,trivial⟩
private theorem l378 : Nat.Prime 188834858123 := certify 188834858123 2 38 [2,193,489209477] (by decide +kernel) ⟨Nat.prime_two,l64,l377,trivial⟩
private theorem l379 : Nat.Prime 4157 := certify 4157 2 13 [2,2,1039] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l179,trivial⟩
private theorem l380 : Nat.Prime 58199 := certify 58199 7 16 [2,7,4157] (by decide +kernel) ⟨Nat.prime_two,l4,l379,trivial⟩
private theorem l381 : Nat.Prime 503 := certify 503 5 9 [2,251] (by decide +kernel) ⟨Nat.prime_two,l120,trivial⟩
private theorem l382 : Nat.Prime 1847 := certify 1847 5 11 [2,13,71] (by decide +kernel) ⟨Nat.prime_two,l25,l51,trivial⟩
private theorem l383 : Nat.Prime 167227381 := certify 167227381 6 28 [2,2,3,3,5,503,1847] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l381,l382,trivial⟩
private theorem l384 : Nat.Prime 19464932693639 := certify 19464932693639 11 45 [2,58199,167227381] (by decide +kernel) ⟨Nat.prime_two,l380,l383,trivial⟩
private theorem l385 : Nat.Prime 1499266975794850337 := certify 1499266975794850337 5 61 [2,2,2,2,2,29,83,19464932693639] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l99,l384,trivial⟩
private theorem l386 : Nat.Prime 613 := certify 613 2 10 [2,2,3,3,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l15,trivial⟩
private theorem l387 : Nat.Prime 381287 := certify 381287 5 19 [2,311,613] (by decide +kernel) ⟨Nat.prime_two,l372,l386,trivial⟩
private theorem l388 : Nat.Prime 126318857953 := certify 126318857953 5 37 [2,2,2,2,2,3,7,17,29,381287] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l15,l44,l387,trivial⟩
private theorem l389 : Nat.Prime 505275431813 := certify 505275431813 2 39 [2,2,126318857953] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l388,trivial⟩
private theorem l390 : Nat.Prime 1600993 := certify 1600993 5 21 [2,2,2,2,2,3,3,3,17,109] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l15,l115,trivial⟩
private theorem l391 : Nat.Prime 443 := certify 443 2 9 [2,13,17] (by decide +kernel) ⟨Nat.prime_two,l25,l15,trivial⟩
private theorem l392 : Nat.Prime 264029 := certify 264029 2 19 [2,2,149,443] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l245,l391,trivial⟩
private theorem l393 : Nat.Prime 527529943 := certify 527529943 3 29 [2,3,3,3,37,264029] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l38,l392,trivial⟩
private theorem l394 : Nat.Prime 354500121697 := certify 354500121697 5 39 [2,2,2,2,2,3,7,527529943] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l393,trivial⟩
private theorem l395 : Nat.Prime 9080835413376721937 := certify 9080835413376721937 3 63 [2,2,2,2,1600993,354500121697] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l390,l394,trivial⟩
private theorem l396 : Nat.Prime 17443 := certify 17443 2 15 [2,3,3,3,17,19] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l15,l37,trivial⟩
private theorem l397 : Nat.Prime 11160103474477 := certify 11160103474477 6 44 [2,2,3,3,11,479,3373,17443] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l7,l215,l364,l396,trivial⟩
private theorem l398 : Nat.Prime 2969 := certify 2969 3 12 [2,2,2,7,53] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l26,trivial⟩
private theorem l399 : Nat.Prime 1092593 := certify 1092593 3 21 [2,2,2,2,23,2969] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l398,trivial⟩
private theorem l400 : Nat.Prime 157 := certify 157 5 8 [2,2,3,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,trivial⟩
private theorem l401 : Nat.Prime 1979 := certify 1979 2 11 [2,23,43] (by decide +kernel) ⟨Nat.prime_two,l22,l16,trivial⟩
private theorem l402 : Nat.Prime 92799269 := certify 92799269 3 27 [2,2,19,617,1979] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l107,l401,trivial⟩
private theorem l403 : Nat.Prime 13899288912283 := certify 13899288912283 3 44 [2,3,3,53,157,92799269] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l26,l400,l402,trivial⟩
private theorem l404 : Nat.Prime 3401723532600516439457 := certify 3401723532600516439457 3 72 [2,2,2,2,2,7,1092593,13899288912283] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l399,l403,trivial⟩
private theorem l405 : Nat.Prime 421 := certify 421 2 9 [2,2,3,5,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l4,trivial⟩
private theorem l406 : Nat.Prime 2953 := certify 2953 13 12 [2,2,2,3,3,41] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l35,trivial⟩
private theorem l407 : Nat.Prime 11813 := certify 11813 2 14 [2,2,2953] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l406,trivial⟩
private theorem l408 : Nat.Prime 70879 := certify 70879 3 17 [2,3,11813] (by decide +kernel) ⟨Nat.prime_two,l1,l407,trivial⟩
private theorem l409 : Nat.Prime 78533933 := certify 78533933 2 27 [2,2,277,70879] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l23,l408,trivial⟩
private theorem l410 : Nat.Prime 1454762574893 := certify 1454762574893 2 41 [2,2,11,421,78533933] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l405,l409,trivial⟩
private theorem l411 : Nat.Prime 9791 := certify 9791 11 14 [2,5,11,89] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l8,trivial⟩
private theorem l412 : Nat.Prime 19583 := certify 19583 5 15 [2,9791] (by decide +kernel) ⟨Nat.prime_two,l411,trivial⟩
private theorem l413 : Nat.Prime 36007 := certify 36007 3 16 [2,3,17,353] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l141,trivial⟩
private theorem l414 : Nat.Prime 2736533 := certify 2736533 2 22 [2,2,19,36007] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l413,trivial⟩
private theorem l415 : Nat.Prime 5473067 := certify 5473067 2 23 [2,2736533] (by decide +kernel) ⟨Nat.prime_two,l414,trivial⟩
private theorem l416 : Nat.Prime 32037391 := certify 32037391 3 25 [2,3,3,3,5,7,11,23,67] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l4,l7,l22,l49,trivial⟩
private theorem l417 : Nat.Prime 54939804905568669617 := certify 54939804905568669617 3 66 [2,2,2,2,19583,5473067,32037391] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l412,l415,l416,trivial⟩
private theorem l418 : Nat.Prime 607 := certify 607 3 10 [2,3,101] (by decide +kernel) ⟨Nat.prime_two,l1,l124,trivial⟩
private theorem l419 : Nat.Prime 27109 := certify 27109 7 15 [2,2,3,3,3,251] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l120,trivial⟩
private theorem l420 : Nat.Prime 33344071 := certify 33344071 3 25 [2,3,5,41,27109] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l35,l419,trivial⟩
private theorem l421 : Nat.Prime 9892585672423 := certify 9892585672423 3 44 [2,3,197,251,33344071] (by decide +kernel) ⟨Nat.prime_two,l1,l203,l120,l420,trivial⟩
private theorem l422 : Nat.Prime 36028797018964567 := certify 36028797018964567 3 56 [2,3,607,9892585672423] (by decide +kernel) ⟨Nat.prime_two,l1,l418,l421,trivial⟩
private theorem l423 : Nat.Prime 7349 := certify 7349 2 13 [2,2,11,167] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l157,trivial⟩
private theorem l424 : Nat.Prime 14699 := certify 14699 2 14 [2,7349] (by decide +kernel) ⟨Nat.prime_two,l423,trivial⟩
private theorem l425 : Nat.Prime 4933 := certify 4933 2 13 [2,2,3,3,137] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l371,trivial⟩
private theorem l426 : Nat.Prime 29599 := certify 29599 13 15 [2,3,4933] (by decide +kernel) ⟨Nat.prime_two,l1,l425,trivial⟩
private theorem l427 : Nat.Prime 6653 := certify 6653 2 13 [2,2,1663] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l24,trivial⟩
private theorem l428 : Nat.Prime 159673 := certify 159673 5 18 [2,2,2,3,6653] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l427,trivial⟩
private theorem l429 : Nat.Prime 28356966763 := certify 28356966763 2 35 [2,3,29599,159673] (by decide +kernel) ⟨Nat.prime_two,l1,l426,l428,trivial⟩
private theorem l430 : Nat.Prime 1152921504606866143 := certify 1152921504606866143 5 61 [2,3,461,14699,28356966763] (by decide +kernel) ⟨Nat.prime_two,l1,l313,l424,l429,trivial⟩
private theorem l431 : Nat.Prime 263 := certify 263 5 9 [2,131] (by decide +kernel) ⟨Nat.prime_two,l89,trivial⟩
private theorem l432 : Nat.Prime 1579 := certify 1579 3 11 [2,3,263] (by decide +kernel) ⟨Nat.prime_two,l1,l431,trivial⟩
private theorem l433 : Nat.Prime 780973 := certify 780973 2 20 [2,2,3,151,431] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l36,l286,trivial⟩
private theorem l434 : Nat.Prime 4932625469 := certify 4932625469 2 33 [2,2,1579,780973] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l432,l433,trivial⟩
private theorem l435 : Nat.Prime 2042106944167 := certify 2042106944167 5 41 [2,3,3,23,4932625469] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l22,l434,trivial⟩
private theorem l436 : Nat.Prime 1433 := certify 1433 3 11 [2,2,2,179] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l9,trivial⟩
private theorem l437 : Nat.Prime 7253 := certify 7253 2 13 [2,2,7,7,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l4,l38,trivial⟩
private theorem l438 : Nat.Prime 15202289 := certify 15202289 3 24 [2,2,2,2,131,7253] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l89,l437,trivial⟩
private theorem l439 : Nat.Prime 19884594013 := certify 19884594013 2 35 [2,2,3,109,15202289] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l115,l438,trivial⟩
private theorem l440 : Nat.Prime 4009446063482727955457 := certify 4009446063482727955457 3 72 [2,2,2,2,2,2,2,2,2,2,17,59,137,1433,19884594013] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l126,l371,l436,l439,trivial⟩
private theorem l441 : Nat.Prime 3691 := certify 3691 2 12 [2,3,3,5,41] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l35,trivial⟩
private theorem l442 : Nat.Prime 1613 := certify 1613 3 11 [2,2,13,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l63,trivial⟩
private theorem l443 : Nat.Prime 38713 := certify 38713 5 16 [2,2,2,3,1613] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l442,trivial⟩
private theorem l444 : Nat.Prime 6001366687 := certify 6001366687 3 33 [2,3,7,3691,38713] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l441,l443,trivial⟩
private theorem l445 : Nat.Prime 3876882879803 := certify 3876882879803 2 42 [2,17,19,6001366687] (by decide +kernel) ⟨Nat.prime_two,l15,l37,l444,trivial⟩
private theorem l446 : Nat.Prime 1667 := certify 1667 2 11 [2,7,7,17] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l15,trivial⟩
private theorem l447 : Nat.Prime 704719 := certify 704719 37 20 [2,3,3,7,7,17,47] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l4,l15,l77,trivial⟩
private theorem l448 : Nat.Prime 4463 := certify 4463 5 13 [2,23,97] (by decide +kernel) ⟨Nat.prime_two,l22,l207,trivial⟩
private theorem l449 : Nat.Prime 21313 := certify 21313 5 15 [2,2,2,2,2,2,3,3,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l38,trivial⟩
private theorem l450 : Nat.Prime 640537534547 := certify 640537534547 2 40 [2,7,13,37,4463,21313] (by decide +kernel) ⟨Nat.prime_two,l4,l25,l38,l448,l449,trivial⟩
private theorem l451 : Nat.Prime 12039713349402372758897 := certify 12039713349402372758897 3 74 [2,2,2,2,1667,704719,640537534547] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l446,l447,l450,trivial⟩
private theorem l452 : Nat.Prime 141131 := certify 141131 2 18 [2,5,11,1283] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l253,trivial⟩
private theorem l453 : Nat.Prime 18077 := certify 18077 2 15 [2,2,4519] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l121,trivial⟩
private theorem l454 : Nat.Prime 1084621 := certify 1084621 2 21 [2,2,3,5,18077] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l453,trivial⟩
private theorem l455 : Nat.Prime 3979914805127 := certify 3979914805127 5 42 [2,13,141131,1084621] (by decide +kernel) ⟨Nat.prime_two,l25,l452,l454,trivial⟩
private theorem l456 : Nat.Prime 27697 := certify 27697 5 15 [2,2,2,2,3,577] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l102,trivial⟩
private theorem l457 : Nat.Prime 90403009 := certify 90403009 13 27 [2,2,2,2,2,2,3,17,27697] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l15,l456,trivial⟩
private theorem l458 : Nat.Prime 4229 := certify 4229 2 13 [2,2,7,151] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l36,trivial⟩
private theorem l459 : Nat.Prime 1093 := certify 1093 5 11 [2,2,3,7,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l25,trivial⟩
private theorem l460 : Nat.Prime 4373 := certify 4373 2 13 [2,2,1093] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l459,trivial⟩
private theorem l461 : Nat.Prime 3291828227 := certify 3291828227 2 32 [2,89,4229,4373] (by decide +kernel) ⟨Nat.prime_two,l8,l458,l460,trivial⟩
private theorem l462 : Nat.Prime 98754846811 := certify 98754846811 2 37 [2,3,5,3291828227] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l461,trivial⟩
private theorem l463 : Nat.Prime 11284657425581246233937 := certify 11284657425581246233937 3 74 [2,2,2,2,79,90403009,98754846811] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l110,l457,l462,trivial⟩
private theorem l464 : Nat.Prime 1823 := certify 1823 5 11 [2,911] (by decide +kernel) ⟨Nat.prime_two,l201,trivial⟩
private theorem l465 : Nat.Prime 25523 := certify 25523 2 15 [2,7,1823] (by decide +kernel) ⟨Nat.prime_two,l4,l464,trivial⟩
private theorem l466 : Nat.Prime 3067 := certify 3067 2 12 [2,3,7,73] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l87,trivial⟩
private theorem l467 : Nat.Prime 3508649 := certify 3508649 3 22 [2,2,2,11,13,3067] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l25,l466,trivial⟩
private theorem l468 : Nat.Prime 537307490563 := certify 537307490563 2 39 [2,3,25523,3508649] (by decide +kernel) ⟨Nat.prime_two,l1,l465,l467,trivial⟩
private theorem l469 : Nat.Prime 677 := certify 677 2 10 [2,2,13,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l25,trivial⟩
private theorem l470 : Nat.Prime 2081 := certify 2081 3 12 [2,2,2,2,2,5,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l25,trivial⟩
private theorem l471 : Nat.Prime 29845703 := certify 29845703 5 25 [2,71,101,2081] (by decide +kernel) ⟨Nat.prime_two,l51,l124,l470,trivial⟩
private theorem l472 : Nat.Prime 5717362249493 := certify 5717362249493 2 43 [2,2,83,577,29845703] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l99,l102,l471,trivial⟩
private theorem l473 : Nat.Prime 80043071492903 := certify 80043071492903 5 47 [2,7,5717362249493] (by decide +kernel) ⟨Nat.prime_two,l4,l472,trivial⟩
private theorem l474 : Nat.Prime 6069185852877877073 := certify 6069185852877877073 3 63 [2,2,2,2,7,677,80043071492903] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l469,l473,trivial⟩
private theorem l475 : Nat.Prime 194213947292092066337 := certify 194213947292092066337 3 68 [2,2,2,2,2,6069185852877877073] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l474,trivial⟩
private theorem l476 : Nat.Prime 449 := certify 449 3 9 [2,2,2,2,2,2,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,trivial⟩
private theorem l477 : Nat.Prime 115001 := certify 115001 3 17 [2,2,2,5,5,5,5,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l2,l2,l22,trivial⟩
private theorem l478 : Nat.Prime 198176853263 := certify 198176853263 5 38 [2,19,101,449,115001] (by decide +kernel) ⟨Nat.prime_two,l37,l124,l476,l477,trivial⟩
private theorem l479 : Nat.Prime 1301 := certify 1301 2 11 [2,2,5,5,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l25,trivial⟩
private theorem l480 : Nat.Prime 322649 := certify 322649 3 19 [2,2,2,31,1301] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l63,l479,trivial⟩
private theorem l481 : Nat.Prime 1297 := certify 1297 10 11 [2,2,2,2,3,3,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,trivial⟩
private theorem l482 : Nat.Prime 5189 := certify 5189 2 13 [2,2,1297] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l481,trivial⟩
private theorem l483 : Nat.Prime 2311 := certify 2311 3 12 [2,3,5,7,11] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l7,trivial⟩
private theorem l484 : Nat.Prime 27733 := certify 27733 2 15 [2,2,3,2311] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l483,trivial⟩
private theorem l485 : Nat.Prime 14102840627 := certify 14102840627 2 34 [2,7,7,5189,27733] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l482,l484,trivial⟩
private theorem l486 : Nat.Prime 22350913593864053777 := certify 22350913593864053777 3 65 [2,2,2,2,307,322649,14102840627] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l293,l480,l485,trivial⟩
private theorem l487 : Nat.Prime 6329 := certify 6329 3 13 [2,2,2,7,113] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l12,trivial⟩
private theorem l488 : Nat.Prime 240503 := certify 240503 5 18 [2,19,6329] (by decide +kernel) ⟨Nat.prime_two,l37,l487,trivial⟩
private theorem l489 : Nat.Prime 7471413768347 := certify 7471413768347 2 43 [2,11,11,31,41,101,240503] (by decide +kernel) ⟨Nat.prime_two,l7,l7,l63,l35,l124,l488,trivial⟩
private theorem l490 : Nat.Prime 1621 := certify 1621 2 11 [2,2,3,3,3,3,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l2,trivial⟩
private theorem l491 : Nat.Prime 62501 := certify 62501 2 16 [2,2,5,5,5,5,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l2,l2,l2,l2,trivial⟩
private theorem l492 : Nat.Prime 883 := certify 883 2 10 [2,3,3,7,7] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l4,trivial⟩
private theorem l493 : Nat.Prime 98897 := certify 98897 3 17 [2,2,2,2,7,883] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l492,trivial⟩
private theorem l494 : Nat.Prime 797 := certify 797 2 10 [2,2,199] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l268,trivial⟩
private theorem l495 : Nat.Prime 11159 := certify 11159 7 14 [2,7,797] (by decide +kernel) ⟨Nat.prime_two,l4,l494,trivial⟩
private theorem l496 : Nat.Prime 156227 := certify 156227 2 18 [2,7,11159] (by decide +kernel) ⟨Nat.prime_two,l4,l495,trivial⟩
private theorem l497 : Nat.Prime 24394287123033756954017 := certify 24394287123033756954017 3 75 [2,2,2,2,2,487,1621,62501,98897,156227] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l206,l490,l491,l493,l496,trivial⟩
private theorem l498 : Nat.Prime 331 := certify 331 3 9 [2,3,5,11] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l7,trivial⟩
private theorem l499 : Nat.Prime 4951 := certify 4951 6 13 [2,3,3,5,5,11] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l2,l7,trivial⟩
private theorem l500 : Nat.Prime 9619 := certify 9619 2 14 [2,3,7,229] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l138,trivial⟩
private theorem l501 : Nat.Prime 1428710071 := certify 1428710071 3 31 [2,3,5,4951,9619] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l499,l500,trivial⟩
private theorem l502 : Nat.Prime 21753539541047 := certify 21753539541047 5 45 [2,23,331,1428710071] (by decide +kernel) ⟨Nat.prime_two,l22,l498,l501,trivial⟩
private theorem l503 : Nat.Prime 360317 := certify 360317 2 19 [2,2,11,19,431] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l37,l286,trivial⟩
private theorem l504 : Nat.Prime 23833 := certify 23833 5 15 [2,2,2,3,3,331] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l498,trivial⟩
private theorem l505 : Nat.Prime 39562781 := certify 39562781 2 26 [2,2,5,83,23833] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l99,l504,trivial⟩
private theorem l506 : Nat.Prime 19181 := certify 19181 2 15 [2,2,5,7,137] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l4,l371,trivial⟩
private theorem l507 : Nat.Prime 153449 := certify 153449 3 18 [2,2,2,19181] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l506,trivial⟩
private theorem l508 : Nat.Prime 47876089 := certify 47876089 11 26 [2,2,2,3,13,153449] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l25,l507,trivial⟩
private theorem l509 : Nat.Prime 861769603 := certify 861769603 2 30 [2,3,3,47876089] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l508,trivial⟩
private theorem l510 : Nat.Prime 196554376735977829502897 := certify 196554376735977829502897 3 78 [2,2,2,2,360317,39562781,861769603] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l503,l505,l509,trivial⟩
private theorem l511 : Nat.Prime 1277 := certify 1277 2 11 [2,2,11,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l44,trivial⟩
private theorem l512 : Nat.Prime 6569 := certify 6569 3 13 [2,2,2,821] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l175,trivial⟩
private theorem l513 : Nat.Prime 2535810600997 := certify 2535810600997 5 42 [2,2,3,3,3,3,3,311,1277,6569] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l1,l372,l511,l512,trivial⟩
private theorem l514 : Nat.Prime 15214863605983 := certify 15214863605983 3 44 [2,3,2535810600997] (by decide +kernel) ⟨Nat.prime_two,l1,l513,trivial⟩
private theorem l515 : Nat.Prime 9007199254741937 := certify 9007199254741937 3 54 [2,2,2,2,37,15214863605983] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l38,l514,trivial⟩
private theorem l516 : Nat.Prime 6163 := certify 6163 3 13 [2,3,13,79] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l110,trivial⟩
private theorem l517 : Nat.Prime 541 := certify 541 2 10 [2,2,3,3,3,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,trivial⟩
private theorem l518 : Nat.Prime 798517 := certify 798517 2 20 [2,2,3,3,41,541] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l35,l517,trivial⟩
private theorem l519 : Nat.Prime 7985171 := certify 7985171 2 23 [2,5,798517] (by decide +kernel) ⟨Nat.prime_two,l2,l518,trivial⟩
private theorem l520 : Nat.Prime 470964666914611 := certify 470964666914611 2 49 [2,3,5,11,29,6163,7985171] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l7,l44,l516,l519,trivial⟩
private theorem l521 : Nat.Prime 5651576002975333 := certify 5651576002975333 2 53 [2,2,3,470964666914611] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l520,trivial⟩
private theorem l522 : Nat.Prime 576460752303483967 := certify 576460752303483967 3 60 [2,3,17,5651576002975333] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l521,trivial⟩
private theorem l523 : Nat.Prime 38593 := certify 38593 5 16 [2,2,2,2,2,2,3,3,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l49,trivial⟩
private theorem l524 : Nat.Prime 5026774218677 := certify 5026774218677 2 43 [2,2,7,23,41,4933,38593] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l22,l35,l425,l523,trivial⟩
private theorem l525 : Nat.Prime 14401 := certify 14401 11 14 [2,2,2,2,2,2,3,3,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,trivial⟩
private theorem l526 : Nat.Prime 6991 := certify 6991 6 13 [2,3,5,233] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l45,trivial⟩
private theorem l527 : Nat.Prime 41947 := certify 41947 5 16 [2,3,6991] (by decide +kernel) ⟨Nat.prime_two,l1,l526,trivial⟩
private theorem l528 : Nat.Prime 1929563 := certify 1929563 2 21 [2,23,41947] (by decide +kernel) ⟨Nat.prime_two,l22,l527,trivial⟩
private theorem l529 : Nat.Prime 1187 := certify 1187 2 11 [2,593] (by decide +kernel) ⟨Nat.prime_two,l349,trivial⟩
private theorem l530 : Nat.Prime 853 := certify 853 2 10 [2,2,3,71] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l51,trivial⟩
private theorem l531 : Nat.Prime 3413 := certify 3413 2 12 [2,2,853] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l530,trivial⟩
private theorem l532 : Nat.Prime 48614773 := certify 48614773 5 26 [2,2,3,1187,3413] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l529,l531,trivial⟩
private theorem l533 : Nat.Prime 388710392439352978963457 := certify 388710392439352978963457 3 79 [2,2,2,2,2,2,2,2,2,2,281,14401,1929563,48614773] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l76,l525,l528,l532,trivial⟩
private theorem l534 : Nat.Prime 9661 := certify 9661 2 14 [2,2,3,5,7,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l4,l22,trivial⟩
private theorem l535 : Nat.Prime 691 := certify 691 3 10 [2,3,5,23] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l22,trivial⟩
private theorem l536 : Nat.Prime 6911 := certify 6911 7 13 [2,5,691] (by decide +kernel) ⟨Nat.prime_two,l2,l535,trivial⟩
private theorem l537 : Nat.Prime 41467 := certify 41467 14 16 [2,3,6911] (by decide +kernel) ⟨Nat.prime_two,l1,l536,trivial⟩
private theorem l538 : Nat.Prime 106404323 := certify 106404323 2 27 [2,1283,41467] (by decide +kernel) ⟨Nat.prime_two,l253,l537,trivial⟩
private theorem l539 : Nat.Prime 2055944329007 := certify 2055944329007 5 41 [2,9661,106404323] (by decide +kernel) ⟨Nat.prime_two,l534,l538,trivial⟩
private theorem l540 : Nat.Prime 118619 := certify 118619 2 17 [2,127,467] (by decide +kernel) ⟨Nat.prime_two,l5,l134,trivial⟩
private theorem l541 : Nat.Prime 9252283 := certify 9252283 3 24 [2,3,13,118619] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l540,trivial⟩
private theorem l542 : Nat.Prime 203550227 := certify 203550227 2 28 [2,11,9252283] (by decide +kernel) ⟨Nat.prime_two,l7,l541,trivial⟩
private theorem l543 : Nat.Prime 452986781672611 := certify 452986781672611 7 49 [2,3,3,5,79,313,203550227] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l110,l72,l542,trivial⟩
private theorem l544 : Nat.Prime 12683629886833109 := certify 12683629886833109 2 54 [2,2,7,452986781672611] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l543,trivial⟩
private theorem l545 : Nat.Prime 12049448392491453551 := certify 12049448392491453551 11 64 [2,5,5,19,12683629886833109] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l37,l544,trivial⟩
private theorem l546 : Nat.Prime 54174319972641575165297 := certify 54174319972641575165297 3 76 [2,2,2,2,281,12049448392491453551] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l76,l545,trivial⟩
private theorem l547 : Nat.Prime 9649 := certify 9649 7 14 [2,2,2,2,3,3,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l49,trivial⟩
private theorem l548 : Nat.Prime 17483989 := certify 17483989 2 25 [2,2,3,151,9649] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l36,l547,trivial⟩
private theorem l549 : Nat.Prime 1237831453223 := certify 1237831453223 5 41 [2,7,13,389,17483989] (by decide +kernel) ⟨Nat.prime_two,l4,l25,l208,l548,trivial⟩
private theorem l550 : Nat.Prime 40559 := certify 40559 7 16 [2,7,2897] (by decide +kernel) ⟨Nat.prime_two,l4,l34,trivial⟩
private theorem l551 : Nat.Prime 324473 := certify 324473 3 19 [2,2,2,40559] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l550,trivial⟩
private theorem l552 : Nat.Prime 3187 := certify 3187 2 12 [2,3,3,3,59] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l126,trivial⟩
private theorem l553 : Nat.Prime 108359 := certify 108359 11 17 [2,17,3187] (by decide +kernel) ⟨Nat.prime_two,l15,l552,trivial⟩
private theorem l554 : Nat.Prime 216719 := certify 216719 17 18 [2,108359] (by decide +kernel) ⟨Nat.prime_two,l553,trivial⟩
private theorem l555 : Nat.Prime 582974111 := certify 582974111 11 30 [2,5,269,216719] (by decide +kernel) ⟨Nat.prime_two,l2,l50,l554,trivial⟩
private theorem l556 : Nat.Prime 8010064285141 := certify 8010064285141 6 43 [2,2,3,5,229,582974111] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l138,l555,trivial⟩
private theorem l557 : Nat.Prime 1091600827292873391061 := certify 1091600827292873391061 2 70 [2,2,3,5,7,324473,8010064285141] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l4,l551,l556,trivial⟩
private theorem l558 : Nat.Prime 17465613236685974256977 := certify 17465613236685974256977 3 74 [2,2,2,2,1091600827292873391061] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l557,trivial⟩
private theorem l559 : Nat.Prime 108967 := certify 108967 3 17 [2,3,11,13,127] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l25,l5,trivial⟩
private theorem l560 : Nat.Prime 1285657828267 := certify 1285657828267 2 41 [2,3,7,43,47,139,108967] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l16,l77,l31,l559,trivial⟩
private theorem l561 : Nat.Prime 647 := certify 647 5 10 [2,17,19] (by decide +kernel) ⟨Nat.prime_two,l15,l37,trivial⟩
private theorem l562 : Nat.Prime 27073 := certify 27073 5 15 [2,2,2,2,2,2,3,3,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l77,trivial⟩
private theorem l563 : Nat.Prime 108293 := certify 108293 2 17 [2,2,27073] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l562,trivial⟩
private theorem l564 : Nat.Prime 117709 := certify 117709 2 17 [2,2,3,17,577] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l15,l102,trivial⟩
private theorem l565 : Nat.Prime 2589599 := certify 2589599 11 22 [2,11,117709] (by decide +kernel) ⟨Nat.prime_two,l7,l564,trivial⟩
private theorem l566 : Nat.Prime 555975208554612830033 := certify 555975208554612830033 3 69 [2,2,2,2,7,109,251,647,108293,2589599] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l115,l120,l561,l563,l565,trivial⟩
private theorem l567 : Nat.Prime 17791206673747610561057 := certify 17791206673747610561057 3 74 [2,2,2,2,2,555975208554612830033] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l566,trivial⟩
private theorem l568 : Nat.Prime 465383 := certify 465383 5 19 [2,23,67,151] (by decide +kernel) ⟨Nat.prime_two,l22,l49,l36,trivial⟩
private theorem l569 : Nat.Prime 39092173 := certify 39092173 2 26 [2,2,3,7,465383] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l568,trivial⟩
private theorem l570 : Nat.Prime 25800834181 := certify 25800834181 6 35 [2,2,3,5,11,39092173] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l7,l569,trivial⟩
private theorem l571 : Nat.Prime 928830030517 := certify 928830030517 2 40 [2,2,3,3,25800834181] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l570,trivial⟩
private theorem l572 : Nat.Prime 25111 := certify 25111 3 15 [2,3,3,3,3,5,31] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l2,l63,trivial⟩
private theorem l573 : Nat.Prime 1607 := certify 1607 5 11 [2,11,73] (by decide +kernel) ⟨Nat.prime_two,l7,l87,trivial⟩
private theorem l574 : Nat.Prime 1931 := certify 1931 2 11 [2,5,193] (by decide +kernel) ⟨Nat.prime_two,l2,l64,trivial⟩
private theorem l575 : Nat.Prime 3863 := certify 3863 5 12 [2,1931] (by decide +kernel) ⟨Nat.prime_two,l574,trivial⟩
private theorem l576 : Nat.Prime 587 := certify 587 2 10 [2,293] (by decide +kernel) ⟨Nat.prime_two,l88,trivial⟩
private theorem l577 : Nat.Prime 170231 := certify 170231 17 18 [2,5,29,587] (by decide +kernel) ⟨Nat.prime_two,l2,l44,l576,trivial⟩
private theorem l578 : Nat.Prime 674217334050899 := certify 674217334050899 2 50 [2,11,29,1607,3863,170231] (by decide +kernel) ⟨Nat.prime_two,l7,l44,l573,l575,l577,trivial⟩
private theorem l579 : Nat.Prime 7855645964563385902097 := certify 7855645964563385902097 3 73 [2,2,2,2,29,25111,674217334050899] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l572,l578,trivial⟩
private theorem l580 : Nat.Prime 194377 := certify 194377 5 18 [2,2,2,3,7,13,89] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l25,l8,trivial⟩
private theorem l581 : Nat.Prime 158222879 := certify 158222879 17 28 [2,11,37,194377] (by decide +kernel) ⟨Nat.prime_two,l7,l38,l580,trivial⟩
private theorem l582 : Nat.Prime 1265783033 := certify 1265783033 3 31 [2,2,2,158222879] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l581,trivial⟩
private theorem l583 : Nat.Prime 296193229723 := certify 296193229723 2 39 [2,3,3,13,1265783033] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l25,l582,trivial⟩
private theorem l584 : Nat.Prime 4297 := certify 4297 5 13 [2,2,2,3,179] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l9,trivial⟩
private theorem l585 : Nat.Prime 1327 := certify 1327 3 11 [2,3,13,17] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l15,trivial⟩
private theorem l586 : Nat.Prime 271 := certify 271 6 9 [2,3,3,3,5] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,trivial⟩
private theorem l587 : Nat.Prime 145799 := certify 145799 11 18 [2,269,271] (by decide +kernel) ⟨Nat.prime_two,l50,l586,trivial⟩
private theorem l588 : Nat.Prime 1211881289 := certify 1211881289 3 31 [2,2,2,1039,145799] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l179,l587,trivial⟩
private theorem l589 : Nat.Prime 3216332941007 := certify 3216332941007 5 42 [2,1327,1211881289] (by decide +kernel) ⟨Nat.prime_two,l585,l588,trivial⟩
private theorem l590 : Nat.Prime 613412740226954194337 := certify 613412740226954194337 3 70 [2,2,2,2,2,19,73,4297,3216332941007] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l87,l584,l589,trivial⟩
private theorem l591 : Nat.Prime 2789 := certify 2789 2 12 [2,2,17,41] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l35,trivial⟩
private theorem l592 : Nat.Prime 105367 := certify 105367 3 17 [2,3,17,1033] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l119,trivial⟩
private theorem l593 : Nat.Prime 6954223 := certify 6954223 3 23 [2,3,11,105367] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l592,trivial⟩
private theorem l594 : Nat.Prime 18541933517333 := certify 18541933517333 2 45 [2,2,239,2789,6954223] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l214,l591,l593,trivial⟩
private theorem l595 : Nat.Prime 2543 := certify 2543 5 12 [2,31,41] (by decide +kernel) ⟨Nat.prime_two,l63,l35,trivial⟩
private theorem l596 : Nat.Prime 5087 := certify 5087 5 13 [2,2543] (by decide +kernel) ⟨Nat.prime_two,l595,trivial⟩
private theorem l597 : Nat.Prime 40697 := certify 40697 3 16 [2,2,2,5087] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l596,trivial⟩
private theorem l598 : Nat.Prime 99289 := certify 99289 26 17 [2,2,2,3,3,7,197] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l4,l203,trivial⟩
private theorem l599 : Nat.Prime 2137 := certify 2137 10 12 [2,2,2,3,89] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l8,trivial⟩
private theorem l600 : Nat.Prime 12143 := certify 12143 10 14 [2,13,467] (by decide +kernel) ⟨Nat.prime_two,l25,l134,trivial⟩
private theorem l601 : Nat.Prime 155697547 := certify 155697547 2 28 [2,3,2137,12143] (by decide +kernel) ⟨Nat.prime_two,l1,l599,l600,trivial⟩
private theorem l602 : Nat.Prime 116963200627731979 := certify 116963200627731979 3 57 [2,3,13,97,99289,155697547] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l207,l598,l601,trivial⟩
private theorem l603 : Nat.Prime 142801541278404250480891 := certify 142801541278404250480891 2 77 [2,3,5,40697,116963200627731979] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l597,l602,trivial⟩
private theorem l604 : Nat.Prime 2284824660454468007694257 := certify 2284824660454468007694257 3 81 [2,2,2,2,142801541278404250480891] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l603,trivial⟩
private theorem l605 : Nat.Prime 2791 := certify 2791 6 12 [2,3,3,5,31] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l63,trivial⟩
private theorem l606 : Nat.Prime 33493 := certify 33493 2 16 [2,2,3,2791] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l605,trivial⟩
private theorem l607 : Nat.Prime 9871 := certify 9871 3 14 [2,3,5,7,47] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l77,trivial⟩
private theorem l608 : Nat.Prime 3435109 := certify 3435109 2 22 [2,2,3,29,9871] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l44,l607,trivial⟩
private theorem l609 : Nat.Prime 11205325559 := certify 11205325559 14 34 [2,7,233,3435109] (by decide +kernel) ⟨Nat.prime_two,l4,l45,l608,trivial⟩
private theorem l610 : Nat.Prime 2251799813685523 := certify 2251799813685523 2 52 [2,3,33493,11205325559] (by decide +kernel) ⟨Nat.prime_two,l1,l606,l609,trivial⟩
private theorem l611 : Nat.Prime 55788853 := certify 55788853 5 26 [2,2,3,7,7,79,1201] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l4,l110,l151,trivial⟩
private theorem l612 : Nat.Prime 21407 := certify 21407 5 15 [2,7,11,139] (by decide +kernel) ⟨Nat.prime_two,l4,l7,l31,trivial⟩
private theorem l613 : Nat.Prime 861075169 := certify 861075169 13 30 [2,2,2,2,2,3,419,21407] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l70,l612,trivial⟩
private theorem l614 : Nat.Prime 288230376151746943 := certify 288230376151746943 5 59 [2,3,55788853,861075169] (by decide +kernel) ⟨Nat.prime_two,l1,l611,l613,trivial⟩
private theorem l615 : Nat.Prime 571 := certify 571 3 10 [2,3,5,19] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l37,trivial⟩
private theorem l616 : Nat.Prime 5711 := certify 5711 19 13 [2,5,571] (by decide +kernel) ⟨Nat.prime_two,l2,l615,trivial⟩
private theorem l617 : Nat.Prime 34267 := certify 34267 2 16 [2,3,5711] (by decide +kernel) ⟨Nat.prime_two,l1,l616,trivial⟩
private theorem l618 : Nat.Prime 2351 := certify 2351 13 12 [2,5,5,47] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l77,trivial⟩
private theorem l619 : Nat.Prime 4703 := certify 4703 5 13 [2,2351] (by decide +kernel) ⟨Nat.prime_two,l618,trivial⟩
private theorem l620 : Nat.Prime 122279 := certify 122279 11 17 [2,13,4703] (by decide +kernel) ⟨Nat.prime_two,l25,l619,trivial⟩
private theorem l621 : Nat.Prime 978233 := certify 978233 3 20 [2,2,2,122279] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l620,trivial⟩
private theorem l622 : Nat.Prime 4223659886587 := certify 4223659886587 2 42 [2,3,3,7,34267,978233] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l617,l621,trivial⟩
private theorem l623 : Nat.Prime 3917 := certify 3917 2 12 [2,2,11,89] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l8,trivial⟩
private theorem l624 : Nat.Prime 62753 := certify 62753 3 16 [2,2,2,2,2,37,53] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l38,l26,trivial⟩
private theorem l625 : Nat.Prime 1631579 := certify 1631579 2 21 [2,13,62753] (by decide +kernel) ⟨Nat.prime_two,l25,l624,trivial⟩
private theorem l626 : Nat.Prime 22842107 := certify 22842107 2 25 [2,7,1631579] (by decide +kernel) ⟨Nat.prime_two,l4,l625,trivial⟩
private theorem l627 : Nat.Prime 685263211 := certify 685263211 2 30 [2,3,5,22842107] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l626,trivial⟩
private theorem l628 : Nat.Prime 53450530459 := certify 53450530459 7 36 [2,3,13,685263211] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l627,trivial⟩
private theorem l629 : Nat.Prime 299392990765301291 := certify 299392990765301291 2 59 [2,5,11,13,3917,53450530459] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l25,l623,l628,trivial⟩
private theorem l630 : Nat.Prime 19759937390509885207 := certify 19759937390509885207 51 65 [2,3,11,299392990765301291] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l629,trivial⟩
private theorem l631 : Nat.Prime 4390816167670420572077057 := certify 4390816167670420572077057 3 82 [2,2,2,2,2,2,2,2,2,2,7,31,19759937390509885207] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l63,l630,trivial⟩
private theorem l632 : Nat.Prime 2129 := certify 2129 3 12 [2,2,2,2,7,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l37,trivial⟩
private theorem l633 : Nat.Prime 383221 := certify 383221 2 19 [2,2,3,3,5,2129] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l632,trivial⟩
private theorem l634 : Nat.Prime 33723449 := certify 33723449 3 26 [2,2,2,11,383221] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l633,trivial⟩
private theorem l635 : Nat.Prime 55441350157 := certify 55441350157 2 36 [2,2,3,137,33723449] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l371,l634,trivial⟩
private theorem l636 : Nat.Prime 1129 := certify 1129 11 11 [2,2,2,3,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l77,trivial⟩
private theorem l637 : Nat.Prime 4517 := certify 4517 2 13 [2,2,1129] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l636,trivial⟩
private theorem l638 : Nat.Prime 19681 := certify 19681 11 15 [2,2,2,2,2,3,5,41] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l35,trivial⟩
private theorem l639 : Nat.Prime 46441 := certify 46441 7 16 [2,2,2,3,3,3,5,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,l16,trivial⟩
private theorem l640 : Nat.Prime 367 := certify 367 6 9 [2,3,61] (by decide +kernel) ⟨Nat.prime_two,l1,l3,trivial⟩
private theorem l641 : Nat.Prime 4771001 := certify 4771001 6 23 [2,2,2,5,5,5,13,367] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l2,l25,l640,trivial⟩
private theorem l642 : Nat.Prime 9542003 := certify 9542003 2 24 [2,4771001] (by decide +kernel) ⟨Nat.prime_two,l641,trivial⟩
private theorem l643 : Nat.Prime 630316021171932781937 := certify 630316021171932781937 3 70 [2,2,2,2,4517,19681,46441,9542003] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l637,l638,l639,l642,trivial⟩
private theorem l644 : Nat.Prime 673 := certify 673 5 10 [2,2,2,2,2,3,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,trivial⟩
private theorem l645 : Nat.Prime 2693 := certify 2693 2 12 [2,2,673] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l644,trivial⟩
private theorem l646 : Nat.Prime 3929 := certify 3929 3 12 [2,2,2,491] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l277,trivial⟩
private theorem l647 : Nat.Prime 47149 := certify 47149 2 16 [2,2,3,3929] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l646,trivial⟩
private theorem l648 : Nat.Prime 2451749 := certify 2451749 2 22 [2,2,13,47149] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l647,trivial⟩
private theorem l649 : Nat.Prime 118846081027 := certify 118846081027 2 37 [2,3,3,2693,2451749] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l645,l648,trivial⟩
private theorem l650 : Nat.Prime 827 := certify 827 2 10 [2,7,59] (by decide +kernel) ⟨Nat.prime_two,l4,l126,trivial⟩
private theorem l651 : Nat.Prime 79561 := certify 79561 7 17 [2,2,2,3,3,5,13,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l25,l15,trivial⟩
private theorem l652 : Nat.Prime 207481 := certify 207481 31 18 [2,2,2,3,5,7,13,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l25,l37,trivial⟩
private theorem l653 : Nat.Prime 7469317 := certify 7469317 14 23 [2,2,3,3,207481] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l652,trivial⟩
private theorem l654 : Nat.Prime 29877269 := certify 29877269 2 25 [2,2,7469317] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l653,trivial⟩
private theorem l655 : Nat.Prime 161001729653125151701 := certify 161001729653125151701 19 68 [2,2,3,3,5,5,7,13,827,79561,29877269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l4,l25,l650,l651,l654,trivial⟩
private theorem l656 : Nat.Prime 2576027674450002427217 := certify 2576027674450002427217 3 72 [2,2,2,2,161001729653125151701] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l655,trivial⟩
private theorem l657 : Nat.Prime 335689 := certify 335689 11 19 [2,2,2,3,71,197] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l51,l203,trivial⟩
private theorem l658 : Nat.Prime 2974328073553 := certify 2974328073553 15 42 [2,2,2,2,3,11,97,173,335689] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l7,l207,l94,l657,trivial⟩
private theorem l659 : Nat.Prime 11897312294213 := certify 11897312294213 2 44 [2,2,2974328073553] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l658,trivial⟩
private theorem l660 : Nat.Prime 23827 := certify 23827 2 15 [2,3,11,19,19] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l37,l37,trivial⟩
private theorem l661 : Nat.Prime 1597 := certify 1597 11 11 [2,2,3,7,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l37,trivial⟩
private theorem l662 : Nat.Prime 111791 := certify 111791 7 17 [2,5,7,1597] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l661,trivial⟩
private theorem l663 : Nat.Prime 32639841853 := certify 32639841853 2 35 [2,2,3,29,839,111791] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l44,l71,l662,trivial⟩
private theorem l664 : Nat.Prime 4666257070988587 := certify 4666257070988587 2 53 [2,3,23827,32639841853] (by decide +kernel) ⟨Nat.prime_two,l1,l660,l663,trivial⟩
private theorem l665 : Nat.Prime 9642624254400933514847 := certify 9642624254400933514847 5 74 [2,23,167,269,4666257070988587] (by decide +kernel) ⟨Nat.prime_two,l22,l157,l50,l664,trivial⟩
private theorem l666 : Nat.Prime 24376554115125559925533217 := certify 24376554115125559925533217 3 85 [2,2,2,2,2,79,9642624254400933514847] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l110,l665,trivial⟩
private theorem l667 : Nat.Prime 10786957 := certify 10786957 5 24 [2,2,3,29,139,223] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l44,l31,l308,trivial⟩
private theorem l668 : Nat.Prime 2437593395033 := certify 2437593395033 3 42 [2,2,2,47,601,10786957] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l77,l52,l667,trivial⟩
private theorem l669 : Nat.Prime 1913 := certify 1913 3 11 [2,2,2,239] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l214,trivial⟩
private theorem l670 : Nat.Prime 219881 := certify 219881 3 18 [2,2,2,5,23,239] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l22,l214,trivial⟩
private theorem l671 : Nat.Prime 439763 := certify 439763 2 19 [2,219881] (by decide +kernel) ⟨Nat.prime_two,l670,trivial⟩
private theorem l672 : Nat.Prime 9209 := certify 9209 3 14 [2,2,2,1151] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l166,trivial⟩
private theorem l673 : Nat.Prime 10792949 := certify 10792949 2 24 [2,2,293,9209] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l88,l672,trivial⟩
private theorem l674 : Nat.Prime 865669103392948112286737 := certify 865669103392948112286737 3 80 [2,2,2,2,139,163,263,1913,439763,10792949] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l31,l209,l431,l669,l671,l673,trivial⟩
private theorem l675 : Nat.Prime 3607 := certify 3607 5 12 [2,3,601] (by decide +kernel) ⟨Nat.prime_two,l1,l52,trivial⟩
private theorem l676 : Nat.Prime 39343 := certify 39343 3 16 [2,3,79,83] (by decide +kernel) ⟨Nat.prime_two,l1,l110,l99,trivial⟩
private theorem l677 : Nat.Prime 8025973 := certify 8025973 2 23 [2,2,3,17,39343] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l15,l676,trivial⟩
private theorem l678 : Nat.Prime 48155839 := certify 48155839 3 26 [2,3,8025973] (by decide +kernel) ⟨Nat.prime_two,l1,l677,trivial⟩
private theorem l679 : Nat.Prime 866805103 := certify 866805103 6 30 [2,3,3,48155839] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l678,trivial⟩
private theorem l680 : Nat.Prime 3467220413 := certify 3467220413 2 32 [2,2,866805103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l679,trivial⟩
private theorem l681 : Nat.Prime 25012528059383 := certify 25012528059383 5 45 [2,3607,3467220413] (by decide +kernel) ⟨Nat.prime_two,l675,l680,trivial⟩
private theorem l682 : Nat.Prime 1725127 := certify 1725127 3 21 [2,3,13,17,1301] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l15,l479,trivial⟩
private theorem l683 : Nat.Prime 271093875341 := certify 271093875341 3 38 [2,2,5,41,53,97,107,601] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l35,l26,l207,l112,l52,trivial⟩
private theorem l684 : Nat.Prime 5421877506821 := certify 5421877506821 2 43 [2,2,5,271093875341] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l683,trivial⟩
private theorem l685 : Nat.Prime 69990274598154659593088417 := certify 69990274598154659593088417 3 86 [2,2,2,2,2,197,1187,1725127,5421877506821] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l203,l529,l682,l684,trivial⟩
private theorem l686 : Nat.Prime 1459 := certify 1459 3 11 [2,3,3,3,3,3,3] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l1,l1,trivial⟩
private theorem l687 : Nat.Prime 18691 := certify 18691 3 15 [2,3,5,7,89] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l8,trivial⟩
private theorem l688 : Nat.Prime 13681813 := certify 13681813 2 24 [2,2,3,61,18691] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l3,l687,trivial⟩
private theorem l689 : Nat.Prime 2754723593047 := certify 2754723593047 23 42 [2,3,23,1459,13681813] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l686,l688,trivial⟩
private theorem l690 : Nat.Prime 9883 := certify 9883 2 14 [2,3,3,3,3,61] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l3,trivial⟩
private theorem l691 : Nat.Prime 298651 := certify 298651 2 19 [2,3,5,5,11,181] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l7,l33,trivial⟩
private theorem l692 : Nat.Prime 3391 := certify 3391 3 12 [2,3,5,113] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l12,trivial⟩
private theorem l693 : Nat.Prime 9094663 := certify 9094663 3 24 [2,3,3,149,3391] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l245,l692,trivial⟩
private theorem l694 : Nat.Prime 806898444423340506156977 := certify 806898444423340506156977 3 80 [2,2,2,2,7,7,23,1667,9883,298651,9094663] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l4,l22,l446,l690,l691,l693,trivial⟩
private theorem l695 : Nat.Prime 5021 := certify 5021 3 13 [2,2,5,251] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l120,trivial⟩
private theorem l696 : Nat.Prime 6709 := certify 6709 2 13 [2,2,3,13,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,l16,trivial⟩
private theorem l697 : Nat.Prime 13204868489 := certify 13204868489 3 34 [2,2,2,7,7,5021,6709] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l4,l695,l696,trivial⟩
private theorem l698 : Nat.Prime 562949953423049 := certify 562949953423049 3 50 [2,2,2,73,73,13204868489] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l87,l87,l697,trivial⟩
private theorem l699 : Nat.Prime 18013 := certify 18013 2 15 [2,2,3,19,79] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l37,l110,trivial⟩
private theorem l700 : Nat.Prime 108079 := certify 108079 3 17 [2,3,18013] (by decide +kernel) ⟨Nat.prime_two,l1,l699,trivial⟩
private theorem l701 : Nat.Prime 1296949 := certify 1296949 2 21 [2,2,3,108079] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l700,trivial⟩
private theorem l702 : Nat.Prime 25599179363 := certify 25599179363 2 35 [2,71,139,1296949] (by decide +kernel) ⟨Nat.prime_two,l51,l31,l701,trivial⟩
private theorem l703 : Nat.Prime 21503310664921 := certify 21503310664921 13 45 [2,2,2,3,5,7,25599179363] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l702,trivial⟩
private theorem l704 : Nat.Prime 144115188076300543 := certify 144115188076300543 3 58 [2,3,1117,21503310664921] (by decide +kernel) ⟨Nat.prime_two,l1,l90,l703,trivial⟩
private theorem l705 : Nat.Prime 280967 := certify 280967 5 19 [2,7,7,47,61] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l77,l3,trivial⟩
private theorem l706 : Nat.Prime 228136213057 := certify 228136213057 5 38 [2,2,2,2,2,2,3,4229,280967] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l458,l705,trivial⟩
private theorem l707 : Nat.Prime 241 := certify 241 7 8 [2,2,2,2,3,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,trivial⟩
private theorem l708 : Nat.Prime 1531 := certify 1531 2 11 [2,3,3,5,17] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l15,trivial⟩
private theorem l709 : Nat.Prime 39110927 := certify 39110927 5 26 [2,53,241,1531] (by decide +kernel) ⟨Nat.prime_two,l26,l707,l708,trivial⟩
private theorem l710 : Nat.Prime 409 := certify 409 21 9 [2,2,2,3,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l15,trivial⟩
private theorem l711 : Nat.Prime 5669 := certify 5669 3 13 [2,2,13,109] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l115,trivial⟩
private theorem l712 : Nat.Prime 782049889 := certify 782049889 17 30 [2,2,2,2,2,3,3,479,5669] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l215,l711,trivial⟩
private theorem l713 : Nat.Prime 5117734473617 := certify 5117734473617 3 43 [2,2,2,2,409,782049889] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l710,l712,trivial⟩
private theorem l714 : Nat.Prime 204963163548690342870017 := certify 204963163548690342870017 3 78 [2,2,2,2,2,2,2,2,2,2,39110927,5117734473617] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l709,l713,trivial⟩
private theorem l715 : Nat.Prime 2467 := certify 2467 2 12 [2,3,3,137] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l371,trivial⟩
private theorem l716 : Nat.Prime 19777 := certify 19777 11 15 [2,2,2,2,2,2,3,103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l145,trivial⟩
private theorem l717 : Nat.Prime 4878985901 := certify 4878985901 2 33 [2,2,5,5,2467,19777] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l715,l716,trivial⟩
private theorem l718 : Nat.Prime 2546830640323 := certify 2546830640323 2 42 [2,3,3,29,4878985901] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l44,l717,trivial⟩
private theorem l719 : Nat.Prime 6553 := certify 6553 10 13 [2,2,2,3,3,7,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l4,l25,trivial⟩
private theorem l720 : Nat.Prime 45121 := certify 45121 7 16 [2,2,2,2,2,2,3,5,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l77,trivial⟩
private theorem l721 : Nat.Prime 7096269913 := certify 7096269913 5 33 [2,2,2,3,6553,45121] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l719,l720,trivial⟩
private theorem l722 : Nat.Prime 1031 := certify 1031 14 11 [2,5,103] (by decide +kernel) ⟨Nat.prime_two,l2,l145,trivial⟩
private theorem l723 : Nat.Prime 228883 := certify 228883 2 18 [2,3,37,1031] (by decide +kernel) ⟨Nat.prime_two,l1,l38,l722,trivial⟩
private theorem l724 : Nat.Prime 63994313503 := certify 63994313503 3 36 [2,3,3,7,7,317,228883] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l4,l111,l723,trivial⟩
private theorem l725 : Nat.Prime 21281922865852178875440497 := certify 21281922865852178875440497 3 85 [2,2,2,2,29,101,7096269913,63994313503] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l124,l721,l724,trivial⟩
private theorem l726 : Nat.Prime 171733 := certify 171733 2 18 [2,2,3,11,1301] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l479,trivial⟩
private theorem l727 : Nat.Prime 9924793537 := certify 9924793537 10 34 [2,2,2,2,2,2,3,7,43,171733] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l16,l726,trivial⟩
private theorem l728 : Nat.Prime 2441499210103 := certify 2441499210103 6 42 [2,3,41,9924793537] (by decide +kernel) ⟨Nat.prime_two,l1,l35,l727,trivial⟩
private theorem l729 : Nat.Prime 7213 := certify 7213 5 13 [2,2,3,601] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l52,trivial⟩
private theorem l730 : Nat.Prime 9174937 := certify 9174937 5 24 [2,2,2,3,53,7213] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l26,l729,trivial⟩
private theorem l731 : Nat.Prime 7333 := certify 7333 6 13 [2,2,3,13,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,l77,trivial⟩
private theorem l732 : Nat.Prime 73331 := certify 73331 2 17 [2,5,7333] (by decide +kernel) ⟨Nat.prime_two,l2,l731,trivial⟩
private theorem l733 : Nat.Prime 25541 := certify 25541 2 15 [2,2,5,1277] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l511,trivial⟩
private theorem l734 : Nat.Prime 664067 := certify 664067 2 20 [2,13,25541] (by decide +kernel) ⟨Nat.prime_two,l25,l733,trivial⟩
private theorem l735 : Nat.Prime 118492504520061853 := certify 118492504520061853 2 57 [2,2,3,3,257,263,73331,664067] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l30,l431,l732,l734,trivial⟩
private theorem l736 : Nat.Prime 17394580223100523798052177 := certify 17394580223100523798052177 3 84 [2,2,2,2,9174937,118492504520061853] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l730,l735,trivial⟩
private theorem l737 : Nat.Prime 659 := certify 659 2 10 [2,7,47] (by decide +kernel) ⟨Nat.prime_two,l4,l77,trivial⟩
private theorem l738 : Nat.Prime 1319 := certify 1319 13 11 [2,659] (by decide +kernel) ⟨Nat.prime_two,l737,trivial⟩
private theorem l739 : Nat.Prime 9293 := certify 9293 2 14 [2,2,23,101] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l22,l124,trivial⟩
private theorem l740 : Nat.Prime 780613 := certify 780613 2 20 [2,2,3,7,9293] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l739,trivial⟩
private theorem l741 : Nat.Prime 8459428142153 := certify 8459428142153 3 43 [2,2,2,13,79,1319,780613] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l110,l738,l740,trivial⟩
private theorem l742 : Nat.Prime 154057 := certify 154057 5 18 [2,2,2,3,7,7,131] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l4,l89,trivial⟩
private theorem l743 : Nat.Prime 448922099 := certify 448922099 2 29 [2,31,47,154057] (by decide +kernel) ⟨Nat.prime_two,l63,l77,l742,trivial⟩
private theorem l744 : Nat.Prime 2063 := certify 2063 5 12 [2,1031] (by decide +kernel) ⟨Nat.prime_two,l722,trivial⟩
private theorem l745 : Nat.Prime 4127 := certify 4127 5 13 [2,2063] (by decide +kernel) ⟨Nat.prime_two,l744,trivial⟩
private theorem l746 : Nat.Prime 1153 := certify 1153 5 11 [2,2,2,2,2,2,2,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,trivial⟩
private theorem l747 : Nat.Prime 122219 := certify 122219 2 17 [2,53,1153] (by decide +kernel) ⟨Nat.prime_two,l26,l746,trivial⟩
private theorem l748 : Nat.Prime 106574969 := certify 106574969 3 27 [2,2,2,109,122219] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l115,l747,trivial⟩
private theorem l749 : Nat.Prime 165377921295689 := certify 165377921295689 3 48 [2,2,2,47,4127,106574969] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l77,l745,l748,trivial⟩
private theorem l750 : Nat.Prime 197186230245579294690896417 := certify 197186230245579294690896417 3 88 [2,2,2,2,2,83,448922099,165377921295689] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l99,l743,l749,trivial⟩
private theorem l751 : Nat.Prime 1693 := certify 1693 2 11 [2,2,3,3,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l77,trivial⟩
private theorem l752 : Nat.Prime 2903 := certify 2903 5 12 [2,1451] (by decide +kernel) ⟨Nat.prime_two,l240,trivial⟩
private theorem l753 : Nat.Prime 5809268779 := certify 5809268779 3 33 [2,3,197,1693,2903] (by decide +kernel) ⟨Nat.prime_two,l1,l203,l751,l752,trivial⟩
private theorem l754 : Nat.Prime 313700514067 := certify 313700514067 2 39 [2,3,3,3,5809268779] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l753,trivial⟩
private theorem l755 : Nat.Prime 15199 := certify 15199 6 14 [2,3,17,149] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l245,trivial⟩
private theorem l756 : Nat.Prime 12577 := certify 12577 10 14 [2,2,2,2,2,3,131] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l89,trivial⟩
private theorem l757 : Nat.Prime 452773 := certify 452773 5 19 [2,2,3,3,12577] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l756,trivial⟩
private theorem l758 : Nat.Prime 1446837932593 := certify 1446837932593 5 41 [2,2,2,2,3,3,3,13,569,452773] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l25,l322,l757,trivial⟩
private theorem l759 : Nat.Prime 943289139560927839 := certify 943289139560927839 3 60 [2,3,7,19,19,43,1446837932593] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l37,l37,l16,l758,trivial⟩
private theorem l760 : Nat.Prime 229392826114984675599377 := certify 229392826114984675599377 3 78 [2,2,2,2,15199,943289139560927839] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l755,l759,trivial⟩
private theorem l761 : Nat.Prime 225989 := certify 225989 14 18 [2,2,7,7,1153] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l4,l746,trivial⟩
private theorem l762 : Nat.Prime 13559341 := certify 13559341 7 24 [2,2,3,5,225989] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l761,trivial⟩
private theorem l763 : Nat.Prime 8050343463793 := certify 8050343463793 5 43 [2,2,2,2,3,3,7,19,31,13559341] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l4,l37,l63,l762,trivial⟩
private theorem l764 : Nat.Prime 4201 := certify 4201 11 13 [2,2,2,3,5,5,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,l4,trivial⟩
private theorem l765 : Nat.Prime 811 := certify 811 3 10 [2,3,3,3,3,5] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l2,trivial⟩
private theorem l766 : Nat.Prime 9733 := certify 9733 2 14 [2,2,3,811] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l765,trivial⟩
private theorem l767 : Nat.Prime 1361 := certify 1361 3 11 [2,2,2,2,5,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l15,trivial⟩
private theorem l768 : Nat.Prime 119191 := certify 119191 7 17 [2,3,5,29,137] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l44,l371,trivial⟩
private theorem l769 : Nat.Prime 28367459 := certify 28367459 2 25 [2,7,17,119191] (by decide +kernel) ⟨Nat.prime_two,l4,l15,l768,trivial⟩
private theorem l770 : Nat.Prime 4666253596164539 := certify 4666253596164539 2 53 [2,7,89,97,1361,28367459] (by decide +kernel) ⟨Nat.prime_two,l4,l8,l207,l767,l769,trivial⟩
private theorem l771 : Nat.Prime 116003561188673301601480097 := certify 116003561188673301601480097 3 87 [2,2,2,2,2,19,4201,9733,4666253596164539] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l764,l766,l770,trivial⟩
private theorem l772 : Nat.Prime 401 := certify 401 3 9 [2,2,2,2,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,trivial⟩
private theorem l773 : Nat.Prime 1601 := certify 1601 3 11 [2,2,2,2,2,2,5,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,trivial⟩
private theorem l774 : Nat.Prime 3203 := certify 3203 2 12 [2,1601] (by decide +kernel) ⟨Nat.prime_two,l773,trivial⟩
private theorem l775 : Nat.Prime 179369 := certify 179369 3 18 [2,2,2,7,3203] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l774,trivial⟩
private theorem l776 : Nat.Prime 85020907 := certify 85020907 5 27 [2,3,79,179369] (by decide +kernel) ⟨Nat.prime_two,l1,l110,l775,trivial⟩
private theorem l777 : Nat.Prime 340083629 := certify 340083629 2 29 [2,2,85020907] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l776,trivial⟩
private theorem l778 : Nat.Prime 140737488356329 := certify 140737488356329 17 48 [2,2,2,3,43,401,340083629] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l16,l772,l777,trivial⟩
private theorem l779 : Nat.Prime 3797 := certify 3797 2 12 [2,2,13,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l87,trivial⟩
private theorem l780 : Nat.Prime 1013 := certify 1013 3 10 [2,2,11,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l22,trivial⟩
private theorem l781 : Nat.Prime 6079 := certify 6079 17 13 [2,3,1013] (by decide +kernel) ⟨Nat.prime_two,l1,l780,trivial⟩
private theorem l782 : Nat.Prime 24317 := certify 24317 2 15 [2,2,6079] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l781,trivial⟩
private theorem l783 : Nat.Prime 351435314617 := certify 351435314617 5 39 [2,2,2,3,73,73,113,24317] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l87,l87,l12,l782,trivial⟩
private theorem l784 : Nat.Prime 72057594038440447 := certify 72057594038440447 3 57 [2,3,3,3,3797,351435314617] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l779,l783,trivial⟩
private theorem l785 : Nat.Prime 1303 := certify 1303 6 11 [2,3,7,31] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l63,trivial⟩
private theorem l786 : Nat.Prime 3079 := certify 3079 6 12 [2,3,3,3,3,19] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l37,trivial⟩
private theorem l787 : Nat.Prime 1203581101 := certify 1203581101 2 31 [2,2,3,5,5,1303,3079] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l2,l785,l786,trivial⟩
private theorem l788 : Nat.Prime 6561924162653 := certify 6561924162653 2 43 [2,2,29,47,1203581101] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l44,l77,l787,trivial⟩
private theorem l789 : Nat.Prime 159223 := certify 159223 5 18 [2,3,7,17,223] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l15,l308,trivial⟩
private theorem l790 : Nat.Prime 39659 := certify 39659 2 16 [2,79,251] (by decide +kernel) ⟨Nat.prime_two,l110,l120,trivial⟩
private theorem l791 : Nat.Prime 3569311 := certify 3569311 6 22 [2,3,3,5,39659] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l790,trivial⟩
private theorem l792 : Nat.Prime 3881611 := certify 3881611 2 22 [2,3,3,5,17,43,59] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l15,l16,l126,trivial⟩
private theorem l793 : Nat.Prime 249384183120379 := certify 249384183120379 3 48 [2,3,3,3569311,3881611] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l791,l792,trivial⟩
private theorem l794 : Nat.Prime 7862124162217268892367 := certify 7862124162217268892367 3 73 [2,3,3,11,159223,249384183120379] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l7,l789,l793,trivial⟩
private theorem l795 : Nat.Prime 2713124702891232887529143297 := certify 2713124702891232887529143297 3 92 [2,2,2,2,2,2,2,2,2,2,337,7862124162217268892367] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l57,l794,trivial⟩
private theorem l796 : Nat.Prime 3299 := certify 3299 2 12 [2,17,97] (by decide +kernel) ⟨Nat.prime_two,l15,l207,trivial⟩
private theorem l797 : Nat.Prime 18749 := certify 18749 2 15 [2,2,43,109] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l16,l115,trivial⟩
private theorem l798 : Nat.Prime 4252514087153 := certify 4252514087153 3 42 [2,2,2,2,3299,4297,18749] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l796,l584,l797,trivial⟩
private theorem l799 : Nat.Prime 30671 := certify 30671 11 15 [2,5,3067] (by decide +kernel) ⟨Nat.prime_two,l2,l466,trivial⟩
private theorem l800 : Nat.Prime 5519 := certify 5519 13 13 [2,31,89] (by decide +kernel) ⟨Nat.prime_two,l63,l8,trivial⟩
private theorem l801 : Nat.Prime 3061 := certify 3061 6 12 [2,2,3,3,5,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l15,trivial⟩
private theorem l802 : Nat.Prime 606079 := certify 606079 3 20 [2,3,3,11,3061] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l7,l801,trivial⟩
private theorem l803 : Nat.Prime 379 := certify 379 2 9 [2,3,3,3,7] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,trivial⟩
private theorem l804 : Nat.Prime 6823 := certify 6823 3 13 [2,3,3,379] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l803,trivial⟩
private theorem l805 : Nat.Prime 81548497 := certify 81548497 5 27 [2,2,2,2,3,3,83,6823] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l99,l804,trivial⟩
private theorem l806 : Nat.Prime 9819923224381145893 := certify 9819923224381145893 5 64 [2,2,3,3,5519,606079,81548497] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l800,l802,l805,trivial⟩
private theorem l807 : Nat.Prime 949340999157661484156607857 := certify 949340999157661484156607857 3 90 [2,2,2,2,197,30671,9819923224381145893] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l203,l799,l806,trivial⟩
private theorem l808 : Nat.Prime 2843 := certify 2843 2 12 [2,7,7,29] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l44,trivial⟩
private theorem l809 : Nat.Prime 81101 := certify 81101 2 17 [2,2,5,5,811] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l765,trivial⟩
private theorem l810 : Nat.Prime 30435258877 := certify 30435258877 5 35 [2,2,3,11,2843,81101] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l808,l809,trivial⟩
private theorem l811 : Nat.Prime 2678302781177 := certify 2678302781177 3 42 [2,2,2,11,30435258877] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l810,trivial⟩
private theorem l812 : Nat.Prime 2939 := certify 2939 2 12 [2,13,113] (by decide +kernel) ⟨Nat.prime_two,l25,l12,trivial⟩
private theorem l813 : Nat.Prime 1551793 := certify 1551793 31 21 [2,2,2,2,3,11,2939] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l7,l812,trivial⟩
private theorem l814 : Nat.Prime 5333 := certify 5333 2 13 [2,2,31,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l63,l16,trivial⟩
private theorem l815 : Nat.Prime 543967 := certify 543967 6 20 [2,3,17,5333] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l814,trivial⟩
private theorem l816 : Nat.Prime 23385141331 := certify 23385141331 3 35 [2,3,5,1433,543967] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l436,l815,trivial⟩
private theorem l817 : Nat.Prime 116291404522319445421801 := certify 116291404522319445421801 11 77 [2,2,2,3,5,5,7,7,109,1551793,23385141331] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,l4,l4,l115,l813,l816,trivial⟩
private theorem l818 : Nat.Prime 20932452814017500175924181 := certify 20932452814017500175924181 2 85 [2,2,3,3,5,116291404522319445421801] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l817,trivial⟩
private theorem l819 : Nat.Prime 334919245024280002814786897 := certify 334919245024280002814786897 3 89 [2,2,2,2,20932452814017500175924181] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l818,trivial⟩
private theorem l820 : Nat.Prime 823 := certify 823 3 10 [2,3,137] (by decide +kernel) ⟨Nat.prime_two,l1,l371,trivial⟩
private theorem l821 : Nat.Prime 176123 := certify 176123 2 18 [2,107,823] (by decide +kernel) ⟨Nat.prime_two,l112,l820,trivial⟩
private theorem l822 : Nat.Prime 78290548207 := certify 78290548207 3 37 [2,3,13,41,139,176123] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l35,l31,l821,trivial⟩
private theorem l823 : Nat.Prime 2818459735453 := certify 2818459735453 2 42 [2,2,3,3,78290548207] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l822,trivial⟩
private theorem l824 : Nat.Prime 73673 := certify 73673 3 17 [2,2,2,9209] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l672,trivial⟩
private theorem l825 : Nat.Prime 77377 := certify 77377 5 17 [2,2,2,2,2,2,3,13,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l25,l63,trivial⟩
private theorem l826 : Nat.Prime 118386811 := certify 118386811 3 27 [2,3,3,5,17,77377] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l15,l825,trivial⟩
private theorem l827 : Nat.Prime 24967 := certify 24967 3 15 [2,3,3,19,73] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l37,l87,trivial⟩
private theorem l828 : Nat.Prime 149803 := certify 149803 2 18 [2,3,24967] (by decide +kernel) ⟨Nat.prime_two,l1,l827,trivial⟩
private theorem l829 : Nat.Prime 599213 := certify 599213 2 20 [2,2,149803] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l828,trivial⟩
private theorem l830 : Nat.Prime 1492040371 := certify 1492040371 3 31 [2,3,5,83,599213] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l99,l829,trivial⟩
private theorem l831 : Nat.Prime 350217807895864094664026657 := certify 350217807895864094664026657 3 89 [2,2,2,2,2,29,29,73673,118386811,1492040371] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l44,l824,l826,l830,trivial⟩
private theorem l832 : Nat.Prime 836291 := certify 836291 10 20 [2,5,7,13,919] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l25,l276,trivial⟩
private theorem l833 : Nat.Prime 166373404123 := certify 166373404123 2 38 [2,3,71,467,836291] (by decide +kernel) ⟨Nat.prime_two,l1,l51,l134,l832,trivial⟩
private theorem l834 : Nat.Prime 1996480849477 := certify 1996480849477 5 41 [2,2,3,166373404123] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l833,trivial⟩
private theorem l835 : Nat.Prime 25169 := certify 25169 3 15 [2,2,2,2,11,11,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l7,l25,trivial⟩
private theorem l836 : Nat.Prime 7717 := certify 7717 2 13 [2,2,3,643] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l232,trivial⟩
private theorem l837 : Nat.Prime 67421 := certify 67421 2 17 [2,2,5,3371] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l58,trivial⟩
private theorem l838 : Nat.Prime 331037111 := certify 331037111 19 29 [2,5,491,67421] (by decide +kernel) ⟨Nat.prime_two,l2,l277,l837,trivial⟩
private theorem l839 : Nat.Prime 61310721254089 := certify 61310721254089 7 46 [2,2,2,3,7717,331037111] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l836,l838,trivial⟩
private theorem l840 : Nat.Prime 1716700195114493 := certify 1716700195114493 2 51 [2,2,7,61310721254089] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l839,trivial⟩
private theorem l841 : Nat.Prime 54934406243663777 := certify 54934406243663777 3 56 [2,2,2,2,2,1716700195114493] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l840,trivial⟩
private theorem l842 : Nat.Prime 9291368155418318614263361 := certify 9291368155418318614263361 13 83 [2,2,2,2,2,2,3,5,7,25169,54934406243663777] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l835,l841,trivial⟩
private theorem l843 : Nat.Prime 148661890486693097828213777 := certify 148661890486693097828213777 3 87 [2,2,2,2,9291368155418318614263361] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l842,trivial⟩
private theorem l844 : Nat.Prime 701 := certify 701 2 10 [2,2,5,5,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l4,trivial⟩
private theorem l845 : Nat.Prime 29443 := certify 29443 2 15 [2,3,7,701] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l844,trivial⟩
private theorem l846 : Nat.Prime 751 := certify 751 3 10 [2,3,5,5,5] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l2,trivial⟩
private theorem l847 : Nat.Prime 383011 := certify 383011 3 19 [2,3,5,17,751] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l15,l846,trivial⟩
private theorem l848 : Nat.Prime 1962196759903 := certify 1962196759903 3 41 [2,3,29,29443,383011] (by decide +kernel) ⟨Nat.prime_two,l1,l44,l845,l847,trivial⟩
private theorem l849 : Nat.Prime 4871 := certify 4871 11 13 [2,5,487] (by decide +kernel) ⟨Nat.prime_two,l2,l206,trivial⟩
private theorem l850 : Nat.Prime 9743 := certify 9743 5 14 [2,4871] (by decide +kernel) ⟨Nat.prime_two,l849,trivial⟩
private theorem l851 : Nat.Prime 1373 := certify 1373 2 11 [2,2,7,7,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l4,l4,trivial⟩
private theorem l852 : Nat.Prime 5209 := certify 5209 17 13 [2,2,2,3,7,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l63,trivial⟩
private theorem l853 : Nat.Prime 16348086349741 := certify 16348086349741 2 44 [2,2,3,3,3,3,5,17,83,1373,5209] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l2,l15,l99,l851,l852,trivial⟩
private theorem l854 : Nat.Prime 3316515777271674094787 := certify 3316515777271674094787 2 72 [2,29,359,9743,16348086349741] (by decide +kernel) ⟨Nat.prime_two,l44,l10,l850,l853,trivial⟩
private theorem l855 : Nat.Prime 110267516562728620303478177 := certify 110267516562728620303478177 3 87 [2,2,2,2,2,1039,3316515777271674094787] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l179,l854,trivial⟩
private theorem l856 : Nat.Prime 937 := certify 937 5 10 [2,2,2,3,3,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l25,trivial⟩
private theorem l857 : Nat.Prime 6943421 := certify 6943421 2 23 [2,2,5,11,37,853] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l7,l38,l530,trivial⟩
private theorem l858 : Nat.Prime 13886843 := certify 13886843 2 24 [2,6943421] (by decide +kernel) ⟨Nat.prime_two,l857,trivial⟩
private theorem l859 : Nat.Prime 361057919 := certify 361057919 19 29 [2,13,13886843] (by decide +kernel) ⟨Nat.prime_two,l25,l858,trivial⟩
private theorem l860 : Nat.Prime 35184372090713 := certify 35184372090713 3 46 [2,2,2,13,937,361057919] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l856,l859,trivial⟩
private theorem l861 : Nat.Prime 66751 := certify 66751 3 17 [2,3,5,5,5,89] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l2,l8,trivial⟩
private theorem l862 : Nat.Prime 18493 := certify 18493 2 15 [2,2,3,23,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l22,l49,trivial⟩
private theorem l863 : Nat.Prime 73973 := certify 73973 2 17 [2,2,18493] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l862,trivial⟩
private theorem l864 : Nat.Prime 36028797020890111 := certify 36028797020890111 6 56 [2,3,3,5,17,19,251,66751,73973] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l15,l37,l120,l861,l863,trivial⟩
private theorem l865 : Nat.Prime 1830431 := certify 1830431 13 21 [2,5,7,79,331] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l110,l498,trivial⟩
private theorem l866 : Nat.Prime 306271375783 := certify 306271375783 3 39 [2,3,79,353,1830431] (by decide +kernel) ⟨Nat.prime_two,l1,l110,l141,l865,trivial⟩
private theorem l867 : Nat.Prime 1543 := certify 1543 5 11 [2,3,257] (by decide +kernel) ⟨Nat.prime_two,l1,l30,trivial⟩
private theorem l868 : Nat.Prime 6131 := certify 6131 2 13 [2,5,613] (by decide +kernel) ⟨Nat.prime_two,l2,l386,trivial⟩
private theorem l869 : Nat.Prime 408398173 := certify 408398173 2 29 [2,2,3,7,13,61,6131] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l25,l3,l868,trivial⟩
private theorem l870 : Nat.Prime 395039 := certify 395039 14 19 [2,7,7,29,139] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l44,l31,trivial⟩
private theorem l871 : Nat.Prime 146551568221 := certify 146551568221 6 38 [2,2,3,3,3,3,5,229,395039] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l2,l138,l870,trivial⟩
private theorem l872 : Nat.Prime 94567115729117966888467457 := certify 94567115729117966888467457 3 87 [2,2,2,2,2,2,2,2,2,2,1543,408398173,146551568221] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l867,l869,l871,trivial⟩
private theorem l873 : Nat.Prime 727 := certify 727 5 10 [2,3,11,11] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l7,trivial⟩
private theorem l874 : Nat.Prime 1731442103 := certify 1731442103 5 31 [2,13,139,659,727] (by decide +kernel) ⟨Nat.prime_two,l25,l31,l737,l873,trivial⟩
private theorem l875 : Nat.Prime 1163529093217 := certify 1163529093217 5 41 [2,2,2,2,2,3,7,1731442103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l874,trivial⟩
private theorem l876 : Nat.Prime 14437 := certify 14437 5 14 [2,2,3,3,401] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l772,trivial⟩
private theorem l877 : Nat.Prime 871388447 := certify 871388447 5 30 [2,103,293,14437] (by decide +kernel) ⟨Nat.prime_two,l145,l88,l876,trivial⟩
private theorem l878 : Nat.Prime 953 := certify 953 3 10 [2,2,2,7,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l15,trivial⟩
private theorem l879 : Nat.Prime 2087 := certify 2087 5 12 [2,7,149] (by decide +kernel) ⟨Nat.prime_two,l4,l245,trivial⟩
private theorem l880 : Nat.Prime 30330892751 := certify 30330892751 11 35 [2,5,5,5,61,953,2087] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l2,l3,l878,l879,trivial⟩
private theorem l881 : Nat.Prime 6551472834217 := certify 6551472834217 5 43 [2,2,2,3,3,3,30330892751] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l880,trivial⟩
private theorem l882 : Nat.Prime 1137117103479534049485544817 := certify 1137117103479534049485544817 3 90 [2,2,2,2,59,211,871388447,6551472834217] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l126,l42,l877,l881,trivial⟩
private theorem l883 : Nat.Prime 769 := certify 769 11 10 [2,2,2,2,2,2,2,2,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,trivial⟩
private theorem l884 : Nat.Prime 25463 := certify 25463 5 15 [2,29,439] (by decide +kernel) ⟨Nat.prime_two,l44,l292,trivial⟩
private theorem l885 : Nat.Prime 367849548943 := certify 367849548943 3 39 [2,3,31,101,769,25463] (by decide +kernel) ⟨Nat.prime_two,l1,l63,l124,l883,l884,trivial⟩
private theorem l886 : Nat.Prime 2027 := certify 2027 2 11 [2,1013] (by decide +kernel) ⟨Nat.prime_two,l780,trivial⟩
private theorem l887 : Nat.Prime 3640493 := certify 3640493 2 22 [2,2,449,2027] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l476,l886,trivial⟩
private theorem l888 : Nat.Prime 21842959 := certify 21842959 3 25 [2,3,3640493] (by decide +kernel) ⟨Nat.prime_two,l1,l887,trivial⟩
private theorem l889 : Nat.Prime 997 := certify 997 7 10 [2,2,3,83] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l99,trivial⟩
private theorem l890 : Nat.Prime 2267 := certify 2267 2 12 [2,11,103] (by decide +kernel) ⟨Nat.prime_two,l7,l145,trivial⟩
private theorem l891 : Nat.Prime 13697 := certify 13697 3 14 [2,2,2,2,2,2,2,107] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l112,trivial⟩
private theorem l892 : Nat.Prime 123831782813 := certify 123831782813 2 37 [2,2,997,2267,13697] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l889,l890,l891,trivial⟩
private theorem l893 : Nat.Prime 101083715631901315052846417 := certify 101083715631901315052846417 3 87 [2,2,2,2,83,107,263,21842959,123831782813] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l99,l112,l431,l888,l892,trivial⟩
private theorem l894 : Nat.Prime 5309 := certify 5309 2 13 [2,2,1327] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l585,trivial⟩
private theorem l895 : Nat.Prime 1326540176083 := certify 1326540176083 3 41 [2,3,3,11,59,73,293,5309] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l7,l126,l87,l88,l894,trivial⟩
private theorem l896 : Nat.Prime 347183 := certify 347183 5 19 [2,11,43,367] (by decide +kernel) ⟨Nat.prime_two,l7,l16,l640,trivial⟩
private theorem l897 : Nat.Prime 694367 := certify 694367 5 20 [2,347183] (by decide +kernel) ⟨Nat.prime_two,l896,trivial⟩
private theorem l898 : Nat.Prime 4166203 := certify 4166203 3 22 [2,3,694367] (by decide +kernel) ⟨Nat.prime_two,l1,l897,trivial⟩
private theorem l899 : Nat.Prime 18997885681 := certify 18997885681 7 35 [2,2,2,2,3,5,19,4166203] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l37,l898,trivial⟩
private theorem l900 : Nat.Prime 805662335959849 := certify 805662335959849 23 50 [2,2,2,3,3,19,31,18997885681] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l37,l63,l899,trivial⟩
private theorem l901 : Nat.Prime 8904180137028251149 := certify 8904180137028251149 2 63 [2,2,3,3,307,805662335959849] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l293,l900,trivial⟩
private theorem l902 : Nat.Prime 1241295993715678187225475617 := certify 1241295993715678187225475617 3 91 [2,2,2,2,2,17,61,4201,8904180137028251149] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l3,l764,l901,trivial⟩
private theorem l903 : Nat.Prime 1987 := certify 1987 2 11 [2,3,331] (by decide +kernel) ⟨Nat.prime_two,l1,l498,trivial⟩
private theorem l904 : Nat.Prime 145391 := certify 145391 11 18 [2,5,7,31,67] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l63,l49,trivial⟩
private theorem l905 : Nat.Prime 357648193247 := certify 357648193247 5 39 [2,619,1987,145391] (by decide +kernel) ⟨Nat.prime_two,l318,l903,l904,trivial⟩
private theorem l906 : Nat.Prime 3359 := certify 3359 11 12 [2,23,73] (by decide +kernel) ⟨Nat.prime_two,l22,l87,trivial⟩
private theorem l907 : Nat.Prime 5623 := certify 5623 5 13 [2,3,937] (by decide +kernel) ⟨Nat.prime_two,l1,l856,trivial⟩
private theorem l908 : Nat.Prime 5431819 := certify 5431819 2 23 [2,3,7,23,5623] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l22,l907,trivial⟩
private theorem l909 : Nat.Prime 2633 := certify 2633 3 12 [2,2,2,7,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l77,trivial⟩
private theorem l910 : Nat.Prime 4364713 := certify 4364713 5 23 [2,2,2,3,3,3,11,11,167] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l7,l7,l157,trivial⟩
private theorem l911 : Nat.Prime 628518673 := certify 628518673 7 30 [2,2,2,2,3,3,4364713] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l910,trivial⟩
private theorem l912 : Nat.Prime 3309779332019 := certify 3309779332019 2 42 [2,2633,628518673] (by decide +kernel) ⟨Nat.prime_two,l909,l911,trivial⟩
private theorem l913 : Nat.Prime 76331080022807037076792337 := certify 76331080022807037076792337 3 86 [2,2,2,2,79,3359,5431819,3309779332019] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l110,l906,l908,l912,trivial⟩
private theorem l914 : Nat.Prime 3259 := certify 3259 3 12 [2,3,3,181] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l33,trivial⟩
private theorem l915 : Nat.Prime 51913 := certify 51913 10 16 [2,2,2,3,3,7,103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l4,l145,trivial⟩
private theorem l916 : Nat.Prime 519131 := certify 519131 2 19 [2,5,51913] (by decide +kernel) ⟨Nat.prime_two,l2,l915,trivial⟩
private theorem l917 : Nat.Prime 944051144383 := certify 944051144383 5 40 [2,3,3,31,3259,519131] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l63,l914,l916,trivial⟩
private theorem l918 : Nat.Prime 2111 := certify 2111 7 12 [2,5,211] (by decide +kernel) ⟨Nat.prime_two,l2,l42,trivial⟩
private theorem l919 : Nat.Prime 10039 := certify 10039 3 14 [2,3,7,239] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l214,trivial⟩
private theorem l920 : Nat.Prime 15137 := certify 15137 3 14 [2,2,2,2,2,11,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l16,trivial⟩
private theorem l921 : Nat.Prime 218366363 := certify 218366363 2 28 [2,7213,15137] (by decide +kernel) ⟨Nat.prime_two,l729,l920,trivial⟩
private theorem l922 : Nat.Prime 7255490127836039 := certify 7255490127836039 11 53 [2,11,271,5573,218366363] (by decide +kernel) ⟨Nat.prime_two,l7,l586,l269,l921,trivial⟩
private theorem l923 : Nat.Prime 408388509093258621223071137 := certify 408388509093258621223071137 3 89 [2,2,2,2,2,83,2111,10039,7255490127836039] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l99,l918,l919,l922,trivial⟩
private theorem l924 : Nat.Prime 1249 := certify 1249 7 11 [2,2,2,2,2,3,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l25,trivial⟩
private theorem l925 : Nat.Prime 22483 := certify 22483 2 15 [2,3,3,1249] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l924,trivial⟩
private theorem l926 : Nat.Prime 490267 := certify 490267 2 19 [2,3,3,3,7,1297] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l481,trivial⟩
private theorem l927 : Nat.Prime 8796093022879 := certify 8796093022879 3 44 [2,3,7,19,22483,490267] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l37,l925,l926,trivial⟩
private theorem l928 : Nat.Prime 67777 := certify 67777 5 17 [2,2,2,2,2,2,3,353] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l141,trivial⟩
private theorem l929 : Nat.Prime 271109 := certify 271109 2 19 [2,2,67777] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l928,trivial⟩
private theorem l930 : Nat.Prime 2647 := certify 2647 3 12 [2,3,3,3,7,7] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l4,trivial⟩
private theorem l931 : Nat.Prime 10589 := certify 10589 2 14 [2,2,2647] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l930,trivial⟩
private theorem l932 : Nat.Prime 21179 := certify 21179 2 15 [2,10589] (by decide +kernel) ⟨Nat.prime_two,l931,trivial⟩
private theorem l933 : Nat.Prime 889519 := certify 889519 6 20 [2,3,7,21179] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l932,trivial⟩
private theorem l934 : Nat.Prime 7234698197131 := certify 7234698197131 2 43 [2,3,5,271109,889519] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l929,l933,trivial⟩
private theorem l935 : Nat.Prime 18014398510856191 := certify 18014398510856191 6 55 [2,3,5,83,7234698197131] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l99,l934,trivial⟩
private theorem l936 : Nat.Prime 3533 := certify 3533 2 12 [2,2,883] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l492,trivial⟩
private theorem l937 : Nat.Prime 439519 := certify 439519 6 19 [2,3,17,31,139] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l63,l31,trivial⟩
private theorem l938 : Nat.Prime 347220011 := certify 347220011 2 29 [2,5,79,439519] (by decide +kernel) ⟨Nat.prime_two,l2,l110,l937,trivial⟩
private theorem l939 : Nat.Prime 4906913195453 := certify 4906913195453 2 43 [2,2,3533,347220011] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l936,l938,trivial⟩
private theorem l940 : Nat.Prime 929 := certify 929 3 10 [2,2,2,2,2,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,trivial⟩
private theorem l941 : Nat.Prime 9239 := certify 9239 19 14 [2,31,149] (by decide +kernel) ⟨Nat.prime_two,l63,l245,trivial⟩
private theorem l942 : Nat.Prime 9539 := certify 9539 2 14 [2,19,251] (by decide +kernel) ⟨Nat.prime_two,l37,l120,trivial⟩
private theorem l943 : Nat.Prime 19079 := certify 19079 7 15 [2,9539] (by decide +kernel) ⟨Nat.prime_two,l942,trivial⟩
private theorem l944 : Nat.Prime 733 := certify 733 6 10 [2,2,3,61] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l3,trivial⟩
private theorem l945 : Nat.Prime 77699 := certify 77699 2 17 [2,53,733] (by decide +kernel) ⟨Nat.prime_two,l26,l944,trivial⟩
private theorem l946 : Nat.Prime 50815147 := certify 50815147 3 26 [2,3,109,77699] (by decide +kernel) ⟨Nat.prime_two,l1,l115,l945,trivial⟩
private theorem l947 : Nat.Prime 2264757114935969 := certify 2264757114935969 3 52 [2,2,2,2,2,73,19079,50815147] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l87,l943,l946,trivial⟩
private theorem l948 : Nat.Prime 44189940826630627129 := certify 44189940826630627129 14 66 [2,2,2,3,3,271,2264757114935969] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l586,l947,trivial⟩
private theorem l949 : Nat.Prime 388386439171211569354391550977 := certify 388386439171211569354391550977 3 99 [2,2,2,2,2,2,2,2,2,2,929,9239,44189940826630627129] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l940,l941,l948,trivial⟩
private theorem l950 : Nat.Prime 5297 := certify 5297 3 13 [2,2,2,2,331] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l498,trivial⟩
private theorem l951 : Nat.Prime 78003623 := certify 78003623 5 27 [2,37,199,5297] (by decide +kernel) ⟨Nat.prime_two,l38,l268,l950,trivial⟩
private theorem l952 : Nat.Prime 7269313634617 := certify 7269313634617 5 43 [2,2,2,3,11,353,78003623] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l7,l141,l951,trivial⟩
private theorem l953 : Nat.Prime 58711 := certify 58711 6 16 [2,3,5,19,103] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l37,l145,trivial⟩
private theorem l954 : Nat.Prime 14669 := certify 14669 2 14 [2,2,19,193] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l64,trivial⟩
private theorem l955 : Nat.Prime 29339 := certify 29339 2 15 [2,14669] (by decide +kernel) ⟨Nat.prime_two,l954,trivial⟩
private theorem l956 : Nat.Prime 234713 := certify 234713 3 18 [2,2,2,29339] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l955,trivial⟩
private theorem l957 : Nat.Prime 809 := certify 809 3 10 [2,2,2,101] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l124,trivial⟩
private theorem l958 : Nat.Prime 1619 := certify 1619 2 11 [2,809] (by decide +kernel) ⟨Nat.prime_two,l957,trivial⟩
private theorem l959 : Nat.Prime 4049 := certify 4049 3 12 [2,2,2,2,11,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l22,trivial⟩
private theorem l960 : Nat.Prime 41611 := certify 41611 2 16 [2,3,5,19,73] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l37,l87,trivial⟩
private theorem l961 : Nat.Prime 336965879 := certify 336965879 17 29 [2,4049,41611] (by decide +kernel) ⟨Nat.prime_two,l959,l960,trivial⟩
private theorem l962 : Nat.Prime 28503779265261049 := certify 28503779265261049 11 55 [2,2,2,3,7,311,1619,336965879] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l372,l958,l961,trivial⟩
private theorem l963 : Nat.Prime 710162105269986185591516454257 := certify 710162105269986185591516454257 3 100 [2,2,2,2,113,58711,234713,28503779265261049] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l12,l953,l956,l962,trivial⟩
private theorem l964 : Nat.Prime 2213 := certify 2213 2 12 [2,2,7,79] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l110,trivial⟩
private theorem l965 : Nat.Prime 2131 := certify 2131 2 12 [2,3,5,71] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l51,trivial⟩
private theorem l966 : Nat.Prime 238673 := certify 238673 3 18 [2,2,2,2,7,2131] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l965,trivial⟩
private theorem l967 : Nat.Prime 2864077 := certify 2864077 2 22 [2,2,3,238673] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l966,trivial⟩
private theorem l968 : Nat.Prime 6693141735457 := certify 6693141735457 5 43 [2,2,2,2,2,3,11,2213,2864077] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l7,l964,l967,trivial⟩
private theorem l969 : Nat.Prime 1951 := certify 1951 3 11 [2,3,5,5,13] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l25,trivial⟩
private theorem l970 : Nat.Prime 78041 := certify 78041 3 17 [2,2,2,5,1951] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l969,trivial⟩
private theorem l971 : Nat.Prime 1505261 := certify 1505261 11 21 [2,2,5,73,1031] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l87,l722,trivial⟩
private theorem l972 : Nat.Prime 92269 := certify 92269 10 17 [2,2,3,3,11,233] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l7,l45,trivial⟩
private theorem l973 : Nat.Prime 2281 := certify 2281 7 12 [2,2,2,3,5,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l37,trivial⟩
private theorem l974 : Nat.Prime 501821 := certify 501821 2 19 [2,2,5,11,2281] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l7,l973,trivial⟩
private theorem l975 : Nat.Prime 3148571485733 := certify 3148571485733 2 42 [2,2,17,92269,501821] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l972,l974,trivial⟩
private theorem l976 : Nat.Prime 284882748029121841 := certify 284882748029121841 17 58 [2,2,2,2,3,5,13,29,3148571485733] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l25,l44,l975,trivial⟩
private theorem l977 : Nat.Prime 535452274761926614404172856657 := certify 535452274761926614404172856657 3 99 [2,2,2,2,78041,1505261,284882748029121841] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l970,l971,l976,trivial⟩
private theorem l978 : Nat.Prime 661 := certify 661 2 10 [2,2,3,5,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l7,trivial⟩
private theorem l979 : Nat.Prime 105761 := certify 105761 3 17 [2,2,2,2,2,5,661] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l978,trivial⟩
private theorem l980 : Nat.Prime 634567 := certify 634567 5 20 [2,3,105761] (by decide +kernel) ⟨Nat.prime_two,l1,l979,trivial⟩
private theorem l981 : Nat.Prime 3487580233 := certify 3487580233 10 32 [2,2,2,3,229,634567] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l138,l980,trivial⟩
private theorem l982 : Nat.Prime 3832133 := certify 3832133 2 22 [2,2,67,79,181] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l49,l110,l33,trivial⟩
private theorem l983 : Nat.Prime 7417 := certify 7417 5 13 [2,2,2,3,3,103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l145,trivial⟩
private theorem l984 : Nat.Prime 29947 := certify 29947 3 15 [2,3,7,23,31] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l22,l63,trivial⟩
private theorem l985 : Nat.Prime 2096291 := certify 2096291 2 21 [2,5,7,29947] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l984,trivial⟩
private theorem l986 : Nat.Prime 16770329 := certify 16770329 3 24 [2,2,2,2096291] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l985,trivial⟩
private theorem l987 : Nat.Prime 33540659 := certify 33540659 2 25 [2,16770329] (by decide +kernel) ⟨Nat.prime_two,l986,trivial⟩
private theorem l988 : Nat.Prime 1119469805113501 := certify 1119469805113501 11 50 [2,2,3,3,5,5,5,7417,33540659] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l2,l983,l987,trivial⟩
private theorem l989 : Nat.Prime 137278629845728509684257 := certify 137278629845728509684257 3 77 [2,2,2,2,2,3832133,1119469805113501] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l982,l988,trivial⟩
private theorem l990 : Nat.Prime 3319 := certify 3319 6 12 [2,3,7,79] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l110,trivial⟩
private theorem l991 : Nat.Prime 79657 := certify 79657 5 17 [2,2,2,3,3319] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l990,trivial⟩
private theorem l992 : Nat.Prime 318629 := certify 318629 2 19 [2,2,79657] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l991,trivial⟩
private theorem l993 : Nat.Prime 2620897 := certify 2620897 5 22 [2,2,2,2,2,3,23,1187] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l22,l529,trivial⟩
private theorem l994 : Nat.Prime 1670187580427 := certify 1670187580427 2 41 [2,318629,2620897] (by decide +kernel) ⟨Nat.prime_two,l992,l993,trivial⟩
private theorem l995 : Nat.Prime 22469 := certify 22469 2 15 [2,2,41,137] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l35,l371,trivial⟩
private theorem l996 : Nat.Prime 5760871849 := certify 5760871849 7 33 [2,2,2,3,3,3,1187,22469] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l529,l995,trivial⟩
private theorem l997 : Nat.Prime 1231 := certify 1231 3 11 [2,3,5,41] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l35,trivial⟩
private theorem l998 : Nat.Prime 36931 := certify 36931 2 16 [2,3,5,1231] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l997,trivial⟩
private theorem l999 : Nat.Prime 510683 := certify 510683 2 19 [2,19,89,151] (by decide +kernel) ⟨Nat.prime_two,l37,l8,l36,trivial⟩
private theorem l1000 : Nat.Prime 11768661136753 := certify 11768661136753 10 44 [2,2,2,2,3,13,36931,510683] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l25,l998,l999,trivial⟩
private theorem l1001 : Nat.Prime 26634209958960536521815843857 := certify 26634209958960536521815843857 3 95 [2,2,2,2,43,571,5760871849,11768661136753] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l16,l615,l996,l1000,trivial⟩
private theorem l1002 : Nat.Prime 6247 := certify 6247 5 13 [2,3,3,347] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l95,trivial⟩
private theorem l1003 : Nat.Prime 37483 := certify 37483 2 16 [2,3,6247] (by decide +kernel) ⟨Nat.prime_two,l1,l1002,trivial⟩
private theorem l1004 : Nat.Prime 1274423 := certify 1274423 5 21 [2,17,37483] (by decide +kernel) ⟨Nat.prime_two,l15,l1003,trivial⟩
private theorem l1005 : Nat.Prime 15293077 := certify 15293077 2 24 [2,2,3,1274423] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1004,trivial⟩
private theorem l1006 : Nat.Prime 2217312648077 := certify 2217312648077 2 42 [2,2,67,541,15293077] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l49,l517,l1005,trivial⟩
private theorem l1007 : Nat.Prime 17738501184617 := certify 17738501184617 3 45 [2,2,2,2217312648077] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1006,trivial⟩
private theorem l1008 : Nat.Prime 6469 := certify 6469 2 13 [2,2,3,7,7,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l4,l7,trivial⟩
private theorem l1009 : Nat.Prime 1151483 := certify 1151483 2 21 [2,89,6469] (by decide +kernel) ⟨Nat.prime_two,l8,l1008,trivial⟩
private theorem l1010 : Nat.Prime 725434291 := certify 725434291 2 30 [2,3,3,5,7,1151483] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l4,l1009,trivial⟩
private theorem l1011 : Nat.Prime 1163 := certify 1163 5 11 [2,7,83] (by decide +kernel) ⟨Nat.prime_two,l4,l99,trivial⟩
private theorem l1012 : Nat.Prime 1193 := certify 1193 3 11 [2,2,2,149] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l245,trivial⟩
private theorem l1013 : Nat.Prime 1583 := certify 1583 5 11 [2,7,113] (by decide +kernel) ⟨Nat.prime_two,l4,l12,trivial⟩
private theorem l1014 : Nat.Prime 2964879851 := certify 2964879851 2 32 [2,5,5,47,797,1583] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l77,l494,l1013,trivial⟩
private theorem l1015 : Nat.Prime 99377538175370416223 := certify 99377538175370416223 5 67 [2,47,257,1163,1193,2964879851] (by decide +kernel) ⟨Nat.prime_two,l77,l30,l1011,l1012,l1014,trivial⟩
private theorem l1016 : Nat.Prime 2306939966322408689763420892577 := certify 2306939966322408689763420892577 3 101 [2,2,2,2,2,725434291,99377538175370416223] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1010,l1015,trivial⟩
private theorem l1017 : Nat.Prime 6761 := certify 6761 3 13 [2,2,2,5,13,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l25,l25,trivial⟩
private theorem l1018 : Nat.Prime 73387 := certify 73387 2 17 [2,3,3,3,3,3,151] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l1,l36,trivial⟩
private theorem l1019 : Nat.Prime 3969356057 := certify 3969356057 3 32 [2,2,2,6761,73387] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1017,l1018,trivial⟩
private theorem l1020 : Nat.Prime 2199023255579 := certify 2199023255579 2 42 [2,277,3969356057] (by decide +kernel) ⟨Nat.prime_two,l23,l1019,trivial⟩
private theorem l1021 : Nat.Prime 709 := certify 709 2 10 [2,2,3,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l126,trivial⟩
private theorem l1022 : Nat.Prime 4073 := certify 4073 3 12 [2,2,2,509] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l6,trivial⟩
private theorem l1023 : Nat.Prime 132334262677 := certify 132334262677 2 37 [2,2,3,3,3,7,11,3907,4073] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l4,l7,l125,l1022,trivial⟩
private theorem l1024 : Nat.Prime 2117348202833 := certify 2117348202833 3 41 [2,2,2,2,132334262677] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1023,trivial⟩
private theorem l1025 : Nat.Prime 9007199254851583 := certify 9007199254851583 5 54 [2,3,709,2117348202833] (by decide +kernel) ⟨Nat.prime_two,l1,l1021,l1024,trivial⟩
private theorem l1026 : Nat.Prime 65921 := certify 65921 3 17 [2,2,2,2,2,2,2,5,103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l145,trivial⟩
private theorem l1027 : Nat.Prime 3911 := certify 3911 13 12 [2,5,17,23] (by decide +kernel) ⟨Nat.prime_two,l2,l15,l22,trivial⟩
private theorem l1028 : Nat.Prime 7823 := certify 7823 5 13 [2,3911] (by decide +kernel) ⟨Nat.prime_two,l1027,trivial⟩
private theorem l1029 : Nat.Prime 15647 := certify 15647 5 14 [2,7823] (by decide +kernel) ⟨Nat.prime_two,l1028,trivial⟩
private theorem l1030 : Nat.Prime 751057 := certify 751057 5 20 [2,2,2,2,3,15647] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1029,trivial⟩
private theorem l1031 : Nat.Prime 22531711 := certify 22531711 6 25 [2,3,5,751057] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l1030,trivial⟩
private theorem l1032 : Nat.Prime 2970625841663 := certify 2970625841663 5 42 [2,65921,22531711] (by decide +kernel) ⟨Nat.prime_two,l1026,l1031,trivial⟩
private theorem l1033 : Nat.Prime 28603 := certify 28603 2 15 [2,3,3,7,227] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l13,trivial⟩
private theorem l1034 : Nat.Prime 17740351 := certify 17740351 30 25 [2,3,3,3,5,5,17,773] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l2,l15,l369,trivial⟩
private theorem l1035 : Nat.Prime 1429 := certify 1429 6 11 [2,2,3,7,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l15,trivial⟩
private theorem l1036 : Nat.Prime 91457 := certify 91457 3 17 [2,2,2,2,2,2,1429] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1035,trivial⟩
private theorem l1037 : Nat.Prime 23741 := certify 23741 2 15 [2,2,5,1187] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l529,trivial⟩
private theorem l1038 : Nat.Prime 189929 := certify 189929 3 18 [2,2,2,23741] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1037,trivial⟩
private theorem l1039 : Nat.Prime 379859 := certify 379859 2 19 [2,189929] (by decide +kernel) ⟨Nat.prime_two,l1038,trivial⟩
private theorem l1040 : Nat.Prime 759719 := certify 759719 7 20 [2,379859] (by decide +kernel) ⟨Nat.prime_two,l1039,trivial⟩
private theorem l1041 : Nat.Prime 1519439 := certify 1519439 11 21 [2,759719] (by decide +kernel) ⟨Nat.prime_two,l1040,trivial⟩
private theorem l1042 : Nat.Prime 833779995739 := certify 833779995739 2 40 [2,3,91457,1519439] (by decide +kernel) ⟨Nat.prime_two,l1,l1036,l1041,trivial⟩
private theorem l1043 : Nat.Prime 2277525243333863367939898080257 := certify 2277525243333863367939898080257 3 101 [2,2,2,2,2,2,2,2,2,2,7,751,28603,17740351,833779995739] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l846,l1033,l1034,l1042,trivial⟩
private theorem l1044 : Nat.Prime 23789 := certify 23789 2 15 [2,2,19,313] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l72,trivial⟩
private theorem l1045 : Nat.Prime 57191 := certify 57191 7 16 [2,5,7,19,43] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l37,l16,trivial⟩
private theorem l1046 : Nat.Prime 2168663618207 := certify 2168663618207 5 41 [2,797,23789,57191] (by decide +kernel) ⟨Nat.prime_two,l494,l1044,l1045,trivial⟩
private theorem l1047 : Nat.Prime 4243 := certify 4243 2 13 [2,3,7,101] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l124,trivial⟩
private theorem l1048 : Nat.Prime 101833 := certify 101833 5 17 [2,2,2,3,4243] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1047,trivial⟩
private theorem l1049 : Nat.Prime 2477 := certify 2477 2 12 [2,2,619] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l318,trivial⟩
private theorem l1050 : Nat.Prime 683653 := certify 683653 2 20 [2,2,3,23,2477] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l22,l1049,trivial⟩
private theorem l1051 : Nat.Prime 281665037 := certify 281665037 2 29 [2,2,103,683653] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l145,l1050,trivial⟩
private theorem l1052 : Nat.Prime 1759 := certify 1759 6 11 [2,3,293] (by decide +kernel) ⟨Nat.prime_two,l1,l88,trivial⟩
private theorem l1053 : Nat.Prime 1108171 := certify 1108171 3 21 [2,3,3,5,7,1759] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l4,l1052,trivial⟩
private theorem l1054 : Nat.Prime 11047 := certify 11047 3 14 [2,3,7,263] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l431,trivial⟩
private theorem l1055 : Nat.Prime 44189 := certify 44189 2 16 [2,2,11047] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1054,trivial⟩
private theorem l1056 : Nat.Prime 3977011 := certify 3977011 2 22 [2,3,3,5,44189] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l1055,trivial⟩
private theorem l1057 : Nat.Prime 39770111 := certify 39770111 17 26 [2,5,3977011] (by decide +kernel) ⟨Nat.prime_two,l2,l1056,trivial⟩
private theorem l1058 : Nat.Prime 2203604183849051 := certify 2203604183849051 2 51 [2,5,5,1108171,39770111] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l1053,l1057,trivial⟩
private theorem l1059 : Nat.Prime 1011288458196159659408150125937 := certify 1011288458196159659408150125937 3 100 [2,2,2,2,101833,281665037,2203604183849051] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1048,l1051,l1058,trivial⟩
private theorem l1060 : Nat.Prime 4401126269 := certify 4401126269 3 33 [2,2,7,11,23,229,2713] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l7,l22,l138,l327,trivial⟩
private theorem l1061 : Nat.Prime 959445526643 := certify 959445526643 2 40 [2,109,4401126269] (by decide +kernel) ⟨Nat.prime_two,l115,l1060,trivial⟩
private theorem l1062 : Nat.Prime 4673 := certify 4673 3 13 [2,2,2,2,2,2,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l87,trivial⟩
private theorem l1063 : Nat.Prime 7489 := certify 7489 7 13 [2,2,2,2,2,2,3,3,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l25,trivial⟩
private theorem l1064 : Nat.Prime 5871377 := certify 5871377 3 23 [2,2,2,2,7,7,7489] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l4,l1063,trivial⟩
private theorem l1065 : Nat.Prime 16829 := certify 16829 2 15 [2,2,7,601] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l52,trivial⟩
private theorem l1066 : Nat.Prime 32311681 := certify 32311681 7 25 [2,2,2,2,2,2,2,3,5,16829] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l1065,trivial⟩
private theorem l1067 : Nat.Prime 6197 := certify 6197 2 13 [2,2,1549] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l100,trivial⟩
private theorem l1068 : Nat.Prime 12410979781 := certify 12410979781 10 34 [2,2,3,5,29,1151,6197] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l44,l166,l1067,trivial⟩
private theorem l1069 : Nat.Prime 176044050151739034806746332497 := certify 176044050151739034806746332497 3 98 [2,2,2,2,4673,5871377,32311681,12410979781] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1062,l1064,l1066,l1068,trivial⟩
private theorem l1070 : Nat.Prime 1879 := certify 1879 6 11 [2,3,313] (by decide +kernel) ⟨Nat.prime_two,l1,l72,trivial⟩
private theorem l1071 : Nat.Prime 268321201 := certify 268321201 39 28 [2,2,2,2,3,5,5,7,17,1879] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,l4,l15,l1070,trivial⟩
private theorem l1072 : Nat.Prime 778668125303 := certify 778668125303 5 40 [2,1451,268321201] (by decide +kernel) ⟨Nat.prime_two,l240,l1071,trivial⟩
private theorem l1073 : Nat.Prime 2699 := certify 2699 2 12 [2,19,71] (by decide +kernel) ⟨Nat.prime_two,l37,l51,trivial⟩
private theorem l1074 : Nat.Prime 2531 := certify 2531 2 12 [2,5,11,23] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l22,trivial⟩
private theorem l1075 : Nat.Prime 10739 := certify 10739 6 14 [2,7,13,59] (by decide +kernel) ⟨Nat.prime_two,l4,l25,l126,trivial⟩
private theorem l1076 : Nat.Prime 9042239 := certify 9042239 13 24 [2,421,10739] (by decide +kernel) ⟨Nat.prime_two,l405,l1075,trivial⟩
private theorem l1077 : Nat.Prime 915436276361 := certify 915436276361 3 40 [2,2,2,5,2531,9042239] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l1074,l1076,trivial⟩
private theorem l1078 : Nat.Prime 563 := certify 563 2 10 [2,281] (by decide +kernel) ⟨Nat.prime_two,l76,trivial⟩
private theorem l1079 : Nat.Prime 57427 := certify 57427 2 16 [2,3,17,563] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l1078,trivial⟩
private theorem l1080 : Nat.Prime 1384835910587 := certify 1384835910587 2 41 [2,23,29,18077,57427] (by decide +kernel) ⟨Nat.prime_two,l22,l44,l453,l1079,trivial⟩
private theorem l1081 : Nat.Prime 109491220807657212475642079777 := certify 109491220807657212475642079777 3 97 [2,2,2,2,2,2699,915436276361,1384835910587] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1073,l1077,l1080,trivial⟩
private theorem l1082 : Nat.Prime 19069 := certify 19069 2 15 [2,2,3,7,227] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l13,trivial⟩
private theorem l1083 : Nat.Prime 64601 := certify 64601 3 16 [2,2,2,5,5,17,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l15,l37,trivial⟩
private theorem l1084 : Nat.Prime 76376341079 := certify 76376341079 11 37 [2,31,19069,64601] (by decide +kernel) ⟨Nat.prime_two,l63,l1082,l1083,trivial⟩
private theorem l1085 : Nat.Prime 611010728633 := certify 611010728633 3 40 [2,2,2,76376341079] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1084,trivial⟩
private theorem l1086 : Nat.Prime 17383 := certify 17383 5 15 [2,3,2897] (by decide +kernel) ⟨Nat.prime_two,l1,l34,trivial⟩
private theorem l1087 : Nat.Prime 3517 := certify 3517 2 12 [2,2,3,293] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l88,trivial⟩
private theorem l1088 : Nat.Prime 24059033 := certify 24059033 3 25 [2,2,2,53,179,317] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l26,l9,l111,trivial⟩
private theorem l1089 : Nat.Prime 234142509157 := certify 234142509157 2 38 [2,2,3,811,24059033] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l765,l1088,trivial⟩
private theorem l1090 : Nat.Prime 316940676306925444721 := certify 316940676306925444721 3 69 [2,2,2,2,5,17,283,3517,234142509157] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l15,l198,l1087,l1089,trivial⟩
private theorem l1091 : Nat.Prime 57033099443670486377817400337 := certify 57033099443670486377817400337 3 96 [2,2,2,2,647,17383,316940676306925444721] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l561,l1086,l1090,trivial⟩
private theorem l1092 : Nat.Prime 68903 := certify 68903 5 17 [2,47,733] (by decide +kernel) ⟨Nat.prime_two,l77,l944,trivial⟩
private theorem l1093 : Nat.Prime 599 := certify 599 7 10 [2,13,23] (by decide +kernel) ⟨Nat.prime_two,l25,l22,trivial⟩
private theorem l1094 : Nat.Prime 664891 := certify 664891 2 20 [2,3,5,37,599] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l38,l1093,trivial⟩
private theorem l1095 : Nat.Prime 549755814877 := certify 549755814877 2 40 [2,2,3,68903,664891] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1092,l1094,trivial⟩
private theorem l1096 : Nat.Prime 457 := certify 457 13 9 [2,2,2,3,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l37,trivial⟩
private theorem l1097 : Nat.Prime 139871 := certify 139871 7 18 [2,5,71,197] (by decide +kernel) ⟨Nat.prime_two,l2,l51,l203,trivial⟩
private theorem l1098 : Nat.Prime 5315099 := certify 5315099 2 23 [2,19,139871] (by decide +kernel) ⟨Nat.prime_two,l37,l1097,trivial⟩
private theorem l1099 : Nat.Prime 4858000487 := certify 4858000487 5 33 [2,457,5315099] (by decide +kernel) ⟨Nat.prime_two,l1096,l1098,trivial⟩
private theorem l1100 : Nat.Prime 750599939245397 := certify 750599939245397 2 50 [2,2,19,19,107,4858000487] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l37,l112,l1099,trivial⟩
private theorem l1101 : Nat.Prime 4503599635472383 := certify 4503599635472383 3 53 [2,3,750599939245397] (by decide +kernel) ⟨Nat.prime_two,l1,l1100,trivial⟩
private theorem l1102 : Nat.Prime 2179 := certify 2179 7 12 [2,3,3,11,11] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l7,l7,trivial⟩
private theorem l1103 : Nat.Prime 40771 := certify 40771 10 16 [2,3,3,3,5,151] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l36,trivial⟩
private theorem l1104 : Nat.Prime 37135123763 := certify 37135123763 2 36 [2,11,19,2179,40771] (by decide +kernel) ⟨Nat.prime_two,l7,l37,l1102,l1103,trivial⟩
private theorem l1105 : Nat.Prime 47797 := certify 47797 5 16 [2,2,3,7,569] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l322,trivial⟩
private theorem l1106 : Nat.Prime 191189 := certify 191189 2 18 [2,2,47797] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1105,trivial⟩
private theorem l1107 : Nat.Prime 1887035431 := certify 1887035431 3 31 [2,3,5,7,47,191189] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l77,l1106,trivial⟩
private theorem l1108 : Nat.Prime 523 := certify 523 2 10 [2,3,3,29] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l44,trivial⟩
private theorem l1109 : Nat.Prime 6277 := certify 6277 2 13 [2,2,3,523] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1108,trivial⟩
private theorem l1110 : Nat.Prime 89491 := certify 89491 2 17 [2,3,5,19,157] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l37,l400,trivial⟩
private theorem l1111 : Nat.Prime 24699517 := certify 24699517 2 25 [2,2,3,23,89491] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l22,l1110,trivial⟩
private theorem l1112 : Nat.Prime 3410855100599 := certify 3410855100599 7 42 [2,11,6277,24699517] (by decide +kernel) ⟨Nat.prime_two,l7,l1109,l1111,trivial⟩
private theorem l1113 : Nat.Prime 40930261207189 := certify 40930261207189 2 46 [2,2,3,3410855100599] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1112,trivial⟩
private theorem l1114 : Nat.Prime 2946978806917609 := certify 2946978806917609 11 52 [2,2,2,3,3,40930261207189] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1113,trivial⟩
private theorem l1115 : Nat.Prime 5694518705213067346743786497 := certify 5694518705213067346743786497 3 93 [2,2,2,2,2,2,2,2,2,2,1887035431,2946978806917609] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1107,l1114,trivial⟩
private theorem l1116 : Nat.Prime 3491 := certify 3491 2 12 [2,5,349] (by decide +kernel) ⟨Nat.prime_two,l2,l65,trivial⟩
private theorem l1117 : Nat.Prime 6983 := certify 6983 5 13 [2,3491] (by decide +kernel) ⟨Nat.prime_two,l1116,trivial⟩
private theorem l1118 : Nat.Prime 13967 := certify 13967 5 14 [2,6983] (by decide +kernel) ⟨Nat.prime_two,l1117,trivial⟩
private theorem l1119 : Nat.Prime 136013 := certify 136013 2 18 [2,2,37,919] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l38,l276,trivial⟩
private theorem l1120 : Nat.Prime 1512156082517 := certify 1512156082517 2 41 [2,2,199,13967,136013] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l268,l1118,l1119,trivial⟩
private theorem l1121 : Nat.Prime 1291 := certify 1291 2 11 [2,3,5,43] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l16,trivial⟩
private theorem l1122 : Nat.Prime 299513 := certify 299513 3 19 [2,2,2,29,1291] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l1121,trivial⟩
private theorem l1123 : Nat.Prime 67933 := certify 67933 2 17 [2,2,3,3,3,17,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l15,l38,trivial⟩
private theorem l1124 : Nat.Prime 1630393 := certify 1630393 5 21 [2,2,2,3,67933] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1123,trivial⟩
private theorem l1125 : Nat.Prime 1995541 := certify 1995541 2 21 [2,2,3,5,79,421] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l110,l405,trivial⟩
private theorem l1126 : Nat.Prime 20015981 := certify 20015981 3 25 [2,2,5,23,53,821] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l22,l26,l175,trivial⟩
private theorem l1127 : Nat.Prime 319541685925769 := certify 319541685925769 3 49 [2,2,2,1995541,20015981] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1125,l1126,trivial⟩
private theorem l1128 : Nat.Prime 7866904666173382656495609863537 := certify 7866904666173382656495609863537 3 103 [2,2,2,2,23,137,299513,1630393,319541685925769] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l371,l1122,l1124,l1127,trivial⟩
private theorem l1129 : Nat.Prime 444696001 := certify 444696001 17 29 [2,2,2,2,2,2,3,5,5,5,7,2647] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l2,l2,l4,l930,trivial⟩
private theorem l1130 : Nat.Prime 76487712173 := certify 76487712173 2 37 [2,2,43,444696001] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l16,l1129,trivial⟩
private theorem l1131 : Nat.Prime 5807 := certify 5807 5 13 [2,2903] (by decide +kernel) ⟨Nat.prime_two,l752,trivial⟩
private theorem l1132 : Nat.Prime 761 := certify 761 6 10 [2,2,2,5,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l37,trivial⟩
private theorem l1133 : Nat.Prime 31963 := certify 31963 2 15 [2,3,7,761] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l1132,trivial⟩
private theorem l1134 : Nat.Prime 2399 := certify 2399 11 12 [2,11,109] (by decide +kernel) ⟨Nat.prime_two,l7,l115,trivial⟩
private theorem l1135 : Nat.Prime 33587 := certify 33587 6 16 [2,7,2399] (by decide +kernel) ⟨Nat.prime_two,l4,l1134,trivial⟩
private theorem l1136 : Nat.Prime 2663 := certify 2663 5 12 [2,11,11,11] (by decide +kernel) ⟨Nat.prime_two,l7,l7,l7,trivial⟩
private theorem l1137 : Nat.Prime 31957 := certify 31957 2 15 [2,2,3,2663] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1136,trivial⟩
private theorem l1138 : Nat.Prime 621435823 := certify 621435823 3 30 [2,3,7,463,31957] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l236,l1137,trivial⟩
private theorem l1139 : Nat.Prime 6027881248274768801 := certify 6027881248274768801 3 63 [2,2,2,2,2,5,5,19,19,33587,621435823] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l37,l37,l1135,l1138,trivial⟩
private theorem l1140 : Nat.Prime 17901277768676601106035359057 := certify 17901277768676601106035359057 3 94 [2,2,2,2,5807,31963,6027881248274768801] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1131,l1133,l1139,trivial⟩
private theorem l1141 : Nat.Prime 887 := certify 887 5 10 [2,443] (by decide +kernel) ⟨Nat.prime_two,l391,trivial⟩
private theorem l1142 : Nat.Prime 228961 := certify 228961 7 18 [2,2,2,2,2,3,3,3,5,53] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,l26,trivial⟩
private theorem l1143 : Nat.Prime 4753893431057 := certify 4753893431057 5 43 [2,2,2,2,7,11,19,887,228961] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l7,l37,l1141,l1142,trivial⟩
private theorem l1144 : Nat.Prime 9187 := certify 9187 3 14 [2,3,1531] (by decide +kernel) ⟨Nat.prime_two,l1,l708,trivial⟩
private theorem l1145 : Nat.Prime 297251 := certify 297251 2 19 [2,5,5,5,29,41] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l2,l44,l35,trivial⟩
private theorem l1146 : Nat.Prime 7728527 := certify 7728527 5 23 [2,13,297251] (by decide +kernel) ⟨Nat.prime_two,l25,l1145,trivial⟩
private theorem l1147 : Nat.Prime 16568641 := certify 16568641 7 24 [2,2,2,2,2,2,3,3,5,11,523] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l7,l1108,trivial⟩
private theorem l1148 : Nat.Prime 99411847 := certify 99411847 5 27 [2,3,16568641] (by decide +kernel) ⟨Nat.prime_two,l1,l1147,trivial⟩
private theorem l1149 : Nat.Prime 1051578517567 := certify 1051578517567 3 40 [2,3,41,43,99411847] (by decide +kernel) ⟨Nat.prime_two,l1,l35,l16,l1148,trivial⟩
private theorem l1150 : Nat.Prime 120031289071597564165015403329 := certify 120031289071597564165015403329 7 97 [2,2,2,2,2,2,3,3,2791,9187,7728527,1051578517567] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l605,l1144,l1146,l1149,trivial⟩
private theorem l1151 : Nat.Prime 65297021254949074905768379410977 := certify 65297021254949074905768379410977 3 106 [2,2,2,2,2,17,120031289071597564165015403329] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l1150,trivial⟩
private theorem l1152 : Nat.Prime 2687 := certify 2687 5 12 [2,17,79] (by decide +kernel) ⟨Nat.prime_two,l15,l110,trivial⟩
private theorem l1153 : Nat.Prime 102107 := certify 102107 2 17 [2,19,2687] (by decide +kernel) ⟨Nat.prime_two,l37,l1152,trivial⟩
private theorem l1154 : Nat.Prime 11640199 := certify 11640199 6 24 [2,3,19,102107] (by decide +kernel) ⟨Nat.prime_two,l1,l37,l1153,trivial⟩
private theorem l1155 : Nat.Prime 11034908653 := certify 11034908653 5 34 [2,2,3,79,11640199] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l110,l1154,trivial⟩
private theorem l1156 : Nat.Prime 1920074105623 := certify 1920074105623 3 41 [2,3,29,11034908653] (by decide +kernel) ⟨Nat.prime_two,l1,l44,l1155,trivial⟩
private theorem l1157 : Nat.Prime 787 := certify 787 2 10 [2,3,131] (by decide +kernel) ⟨Nat.prime_two,l1,l89,trivial⟩
private theorem l1158 : Nat.Prime 297487 := certify 297487 7 19 [2,3,3,3,7,787] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l1157,trivial⟩
private theorem l1159 : Nat.Prime 168991 := certify 168991 3 18 [2,3,5,43,131] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l16,l89,trivial⟩
private theorem l1160 : Nat.Prime 3698875009 := certify 3698875009 13 32 [2,2,2,2,2,2,2,3,3,19,168991] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l37,l1159,trivial⟩
private theorem l1161 : Nat.Prime 373 := certify 373 2 9 [2,2,3,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l63,trivial⟩
private theorem l1162 : Nat.Prime 64157 := certify 64157 2 16 [2,2,43,373] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l16,l1161,trivial⟩
private theorem l1163 : Nat.Prime 8918336257 := certify 8918336257 5 34 [2,2,2,2,2,2,2,2,3,181,64157] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l33,l1162,trivial⟩
private theorem l1164 : Nat.Prime 9011254716623380985353594168337 := certify 9011254716623380985353594168337 3 103 [2,2,2,2,29,1979,297487,3698875009,8918336257] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l401,l1158,l1160,l1163,trivial⟩
private theorem l1165 : Nat.Prime 1571 := certify 1571 2 11 [2,5,157] (by decide +kernel) ⟨Nat.prime_two,l2,l400,trivial⟩
private theorem l1166 : Nat.Prime 18287 := certify 18287 5 15 [2,41,223] (by decide +kernel) ⟨Nat.prime_two,l35,l308,trivial⟩
private theorem l1167 : Nat.Prime 21871253 := certify 21871253 2 25 [2,2,13,23,18287] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l22,l1166,trivial⟩
private theorem l1168 : Nat.Prime 137438953853 := certify 137438953853 2 38 [2,2,1571,21871253] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1165,l1167,trivial⟩
private theorem l1169 : Nat.Prime 35803 := certify 35803 14 16 [2,3,3,3,3,13,17] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l25,l15,trivial⟩
private theorem l1170 : Nat.Prime 4019 := certify 4019 2 12 [2,7,7,41] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l35,trivial⟩
private theorem l1171 : Nat.Prime 2025577 := certify 2025577 5 21 [2,2,2,3,3,7,4019] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l4,l1170,trivial⟩
private theorem l1172 : Nat.Prime 2251799819927551 := certify 2251799819927551 6 52 [2,3,3,3,5,5,23,35803,2025577] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l2,l22,l1169,l1171,trivial⟩
private theorem l1173 : Nat.Prime 2251 := certify 2251 7 12 [2,3,3,5,5,5] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l2,l2,trivial⟩
private theorem l1174 : Nat.Prime 97526827 := certify 97526827 2 27 [2,3,3,29,83,2251] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l44,l99,l1173,trivial⟩
private theorem l1175 : Nat.Prime 3421826252123 := certify 3421826252123 2 42 [2,53,331,97526827] (by decide +kernel) ⟨Nat.prime_two,l26,l498,l1174,trivial⟩
private theorem l1176 : Nat.Prime 34369 := certify 34369 7 16 [2,2,2,2,2,2,3,179] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l9,trivial⟩
private theorem l1177 : Nat.Prime 2886997 := certify 2886997 5 22 [2,2,3,7,34369] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l1176,trivial⟩
private theorem l1178 : Nat.Prime 3541 := certify 3541 7 12 [2,2,3,5,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l126,trivial⟩
private theorem l1179 : Nat.Prime 269117 := certify 269117 3 19 [2,2,19,3541] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l1178,trivial⟩
private theorem l1180 : Nat.Prime 5382341 := certify 5382341 2 23 [2,2,5,269117] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l1179,trivial⟩
private theorem l1181 : Nat.Prime 2729 := certify 2729 3 12 [2,2,2,11,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l63,trivial⟩
private theorem l1182 : Nat.Prime 1004273 := certify 1004273 3 20 [2,2,2,2,23,2729] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l1181,trivial⟩
private theorem l1183 : Nat.Prime 97243754591 := certify 97243754591 7 37 [2,5,23,421,1004273] (by decide +kernel) ⟨Nat.prime_two,l2,l22,l405,l1182,trivial⟩
private theorem l1184 : Nat.Prime 5233990473290775311 := certify 5233990473290775311 11 63 [2,5,5382341,97243754591] (by decide +kernel) ⟨Nat.prime_two,l2,l1180,l1183,trivial⟩
private theorem l1185 : Nat.Prime 773611937972806825350350598962177 := certify 773611937972806825350350598962177 3 110 [2,2,2,2,2,2,2,2,2,2,17,17,173,2886997,5233990473290775311] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l15,l94,l1177,l1184,trivial⟩
private theorem l1186 : Nat.Prime 2593 := certify 2593 7 12 [2,2,2,2,2,3,3,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,trivial⟩
private theorem l1187 : Nat.Prime 426149179 := certify 426149179 7 29 [2,3,7,7,13,43,2593] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l4,l25,l16,l1186,trivial⟩
private theorem l1188 : Nat.Prime 4261491791 := certify 4261491791 7 32 [2,5,426149179] (by decide +kernel) ⟨Nat.prime_two,l2,l1187,trivial⟩
private theorem l1189 : Nat.Prime 8744581155133 := certify 8744581155133 5 43 [2,2,3,3,3,19,4261491791] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l37,l1188,trivial⟩
private theorem l1190 : Nat.Prime 22937 := certify 22937 3 15 [2,2,2,47,61] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l77,l3,trivial⟩
private theorem l1191 : Nat.Prime 81281 := certify 81281 3 17 [2,2,2,2,2,2,2,5,127] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l5,trivial⟩
private theorem l1192 : Nat.Prime 162563 := certify 162563 2 18 [2,81281] (by decide +kernel) ⟨Nat.prime_two,l1191,trivial⟩
private theorem l1193 : Nat.Prime 397 := certify 397 5 9 [2,2,3,3,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l7,trivial⟩
private theorem l1194 : Nat.Prime 978209 := certify 978209 6 20 [2,2,2,2,2,7,11,397] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l7,l1193,trivial⟩
private theorem l1195 : Nat.Prime 1956419 := certify 1956419 2 21 [2,978209] (by decide +kernel) ⟨Nat.prime_two,l1194,trivial⟩
private theorem l1196 : Nat.Prime 49395666913 := certify 49395666913 5 36 [2,2,2,2,2,3,263,1956419] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l431,l1195,trivial⟩
private theorem l1197 : Nat.Prime 1834336078102753904323 := certify 1834336078102753904323 2 71 [2,3,3,7,7,7,37,162563,49395666913] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l4,l4,l38,l1192,l1196,trivial⟩
private theorem l1198 : Nat.Prime 58062349940351155498770178381 := certify 58062349940351155498770178381 7 96 [2,2,3,5,23,22937,1834336078102753904323] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l22,l1190,l1197,trivial⟩
private theorem l1199 : Nat.Prime 4209288121275697369038842851908977 := certify 4209288121275697369038842851908977 3 112 [2,2,2,2,23,197,58062349940351155498770178381] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l203,l1198,trivial⟩
private theorem l1200 : Nat.Prime 4013 := certify 4013 2 12 [2,2,17,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l126,trivial⟩
private theorem l1201 : Nat.Prime 70783 := certify 70783 3 17 [2,3,47,251] (by decide +kernel) ⟨Nat.prime_two,l1,l77,l120,trivial⟩
private theorem l1202 : Nat.Prime 568104359 := certify 568104359 7 30 [2,4013,70783] (by decide +kernel) ⟨Nat.prime_two,l1200,l1201,trivial⟩
private theorem l1203 : Nat.Prime 14559378512453 := certify 14559378512453 2 44 [2,2,43,149,568104359] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l16,l245,l1202,trivial⟩
private theorem l1204 : Nat.Prime 532751 := certify 532751 13 20 [2,5,5,5,2131] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l2,l965,trivial⟩
private theorem l1205 : Nat.Prime 6323 := certify 6323 2 13 [2,29,109] (by decide +kernel) ⟨Nat.prime_two,l44,l115,trivial⟩
private theorem l1206 : Nat.Prime 12647 := certify 12647 5 14 [2,6323] (by decide +kernel) ⟨Nat.prime_two,l1205,trivial⟩
private theorem l1207 : Nat.Prime 5261153 := certify 5261153 3 23 [2,2,2,2,2,13,12647] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l1206,trivial⟩
private theorem l1208 : Nat.Prime 698454997 := certify 698454997 2 30 [2,2,3,17,101,109,311] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l15,l124,l115,l372,trivial⟩
private theorem l1209 : Nat.Prime 4141090859174537172967 := certify 4141090859174537172967 3 72 [2,3,3,3,41,509,5261153,698454997] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l35,l6,l1207,l1208,trivial⟩
private theorem l1210 : Nat.Prime 811653808398209285901533 := certify 811653808398209285901533 2 80 [2,2,7,7,4141090859174537172967] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l4,l1209,trivial⟩
private theorem l1211 : Nat.Prime 648614067116931592909991410924501 := certify 648614067116931592909991410924501 6 109 [2,2,3,5,5,5,532751,811653808398209285901533] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l2,l2,l1204,l1210,trivial⟩
private theorem l1212 : Nat.Prime 10377825073870905486559862574792017 := certify 10377825073870905486559862574792017 3 113 [2,2,2,2,648614067116931592909991410924501] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1211,trivial⟩
private theorem l1213 : Nat.Prime 3613 := certify 3613 2 12 [2,2,3,7,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l16,trivial⟩
private theorem l1214 : Nat.Prime 36131 := certify 36131 2 16 [2,5,3613] (by decide +kernel) ⟨Nat.prime_two,l2,l1213,trivial⟩
private theorem l1215 : Nat.Prime 203851103 := certify 203851103 7 28 [2,7,13,31,36131] (by decide +kernel) ⟨Nat.prime_two,l4,l25,l63,l1214,trivial⟩
private theorem l1216 : Nat.Prime 565075257517 := certify 565075257517 2 40 [2,2,3,3,7,11,203851103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l7,l1215,trivial⟩
private theorem l1217 : Nat.Prime 74311 := certify 74311 12 17 [2,3,5,2477] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l1049,trivial⟩
private theorem l1218 : Nat.Prime 743111 := certify 743111 13 20 [2,5,74311] (by decide +kernel) ⟨Nat.prime_two,l2,l1217,trivial⟩
private theorem l1219 : Nat.Prime 35669329 := certify 35669329 7 26 [2,2,2,2,3,743111] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1218,trivial⟩
private theorem l1220 : Nat.Prime 1481 := certify 1481 3 11 [2,2,2,5,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l38,trivial⟩
private theorem l1221 : Nat.Prime 10771 := certify 10771 3 14 [2,3,5,359] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l10,trivial⟩
private theorem l1222 : Nat.Prime 31081 := certify 31081 13 15 [2,2,2,3,5,7,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l38,trivial⟩
private theorem l1223 : Nat.Prime 115994293 := certify 115994293 2 27 [2,2,3,311,31081] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l372,l1222,trivial⟩
private theorem l1224 : Nat.Prime 12932489492025532566017 := certify 12932489492025532566017 3 74 [2,2,2,2,2,2,2,2,2,11,17,73,1481,10771,115994293] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l15,l87,l1220,l1221,l1223,trivial⟩
private theorem l1225 : Nat.Prime 14761383119363251119919186962977 := certify 14761383119363251119919186962977 3 104 [2,2,2,2,2,35669329,12932489492025532566017] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1219,l1224,trivial⟩
private theorem l1226 : Nat.Prime 6203 := certify 6203 2 13 [2,7,443] (by decide +kernel) ⟨Nat.prime_two,l4,l391,trivial⟩
private theorem l1227 : Nat.Prime 106406263 := certify 106406263 3 27 [2,3,3,953,6203] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l878,l1226,trivial⟩
private theorem l1228 : Nat.Prime 6429492035513 := certify 6429492035513 3 43 [2,2,2,7,13,83,106406263] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l25,l99,l1227,trivial⟩
private theorem l1229 : Nat.Prime 16039189 := certify 16039189 6 24 [2,2,3,3,3,11,23,587] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l7,l22,l576,trivial⟩
private theorem l1230 : Nat.Prime 3913562117 := certify 3913562117 2 32 [2,2,61,16039189] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l3,l1229,trivial⟩
private theorem l1231 : Nat.Prime 829 := certify 829 2 10 [2,2,3,3,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l22,trivial⟩
private theorem l1232 : Nat.Prime 32619493 := certify 32619493 6 25 [2,2,3,3,829,1093] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1231,l459,trivial⟩
private theorem l1233 : Nat.Prime 119387344381 := certify 119387344381 6 37 [2,2,3,5,61,32619493] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l3,l1232,trivial⟩
private theorem l1234 : Nat.Prime 31771625598872580191237 := certify 31771625598872580191237 2 75 [2,2,17,3913562117,119387344381] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l1230,l1233,trivial⟩
private theorem l1235 : Nat.Prime 55536801546829270174282277 := certify 55536801546829270174282277 3 86 [2,2,19,23,31771625598872580191237] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l22,l1234,trivial⟩
private theorem l1236 : Nat.Prime 1616674515850550556236711506437137 := certify 1616674515850550556236711506437137 3 111 [2,2,2,2,29,43,1459,55536801546829270174282277] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l16,l686,l1235,trivial⟩
private theorem l1237 : Nat.Prime 346543 := certify 346543 3 19 [2,3,7,37,223] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l38,l308,trivial⟩
private theorem l1238 : Nat.Prime 34359738451 := certify 34359738451 2 36 [2,3,5,5,661,346543] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l978,l1237,trivial⟩
private theorem l1239 : Nat.Prime 17684476951 := certify 17684476951 7 35 [2,3,5,5,7,17,29,127,269] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l4,l15,l44,l5,l50,trivial⟩
private theorem l1240 : Nat.Prime 1125899909562367 := certify 1125899909562367 3 51 [2,3,3,3,3,3,131,17684476951] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l1,l89,l1239,trivial⟩
private theorem l1241 : Nat.Prime 8629 := certify 8629 6 14 [2,2,3,719] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l11,trivial⟩
private theorem l1242 : Nat.Prime 86291 := certify 86291 2 17 [2,5,8629] (by decide +kernel) ⟨Nat.prime_two,l2,l1241,trivial⟩
private theorem l1243 : Nat.Prime 172583 := certify 172583 5 18 [2,86291] (by decide +kernel) ⟨Nat.prime_two,l1242,trivial⟩
private theorem l1244 : Nat.Prime 2664017 := certify 2664017 3 22 [2,2,2,2,31,41,131] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l63,l35,l89,trivial⟩
private theorem l1245 : Nat.Prime 2758584275467 := certify 2758584275467 5 42 [2,3,172583,2664017] (by decide +kernel) ⟨Nat.prime_two,l1,l1243,l1244,trivial⟩
private theorem l1246 : Nat.Prime 433 := certify 433 5 9 [2,2,2,2,3,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,trivial⟩
private theorem l1247 : Nat.Prime 1204607 := certify 1204607 5 21 [2,13,107,433] (by decide +kernel) ⟨Nat.prime_two,l25,l112,l1246,trivial⟩
private theorem l1248 : Nat.Prime 2883929 := certify 2883929 3 22 [2,2,2,37,9743] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l38,l850,trivial⟩
private theorem l1249 : Nat.Prime 3943 := certify 3943 3 12 [2,3,3,3,73] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l87,trivial⟩
private theorem l1250 : Nat.Prime 7583 := certify 7583 5 13 [2,17,223] (by decide +kernel) ⟨Nat.prime_two,l15,l308,trivial⟩
private theorem l1251 : Nat.Prime 1853606279387 := certify 1853606279387 2 41 [2,139,223,3943,7583] (by decide +kernel) ⟨Nat.prime_two,l31,l308,l1249,l1250,trivial⟩
private theorem l1252 : Nat.Prime 8044512863121629114475368227142657 := certify 8044512863121629114475368227142657 3 113 [2,2,2,2,2,2,2,2,2,2,47,101,257,1204607,2883929,1853606279387] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l77,l124,l30,l1247,l1248,l1251,trivial⟩
private theorem l1253 : Nat.Prime 26951 := certify 26951 7 15 [2,5,5,7,7,11] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l4,l4,l7,trivial⟩
private theorem l1254 : Nat.Prime 569359872643 := certify 569359872643 3 40 [2,3,11,37,41,211,26951] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l38,l35,l42,l1253,trivial⟩
private theorem l1255 : Nat.Prime 9059 := certify 9059 2 14 [2,7,647] (by decide +kernel) ⟨Nat.prime_two,l4,l561,trivial⟩
private theorem l1256 : Nat.Prime 18119 := certify 18119 17 15 [2,9059] (by decide +kernel) ⟨Nat.prime_two,l1255,trivial⟩
private theorem l1257 : Nat.Prime 6936283 := certify 6936283 2 23 [2,3,3,181,2129] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l33,l632,trivial⟩
private theorem l1258 : Nat.Prime 41617699 := certify 41617699 2 26 [2,3,6936283] (by decide +kernel) ⟨Nat.prime_two,l1,l1257,trivial⟩
private theorem l1259 : Nat.Prime 34981 := certify 34981 2 16 [2,2,3,5,11,53] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l7,l26,trivial⟩
private theorem l1260 : Nat.Prime 99066193 := certify 99066193 10 27 [2,2,2,2,3,59,34981] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l126,l1259,trivial⟩
private theorem l1261 : Nat.Prime 14067399407 := certify 14067399407 10 34 [2,71,99066193] (by decide +kernel) ⟨Nat.prime_two,l51,l1260,trivial⟩
private theorem l1262 : Nat.Prime 401088341422040929 := certify 401088341422040929 11 59 [2,2,2,2,2,3,23,37,349,14067399407] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l22,l38,l65,l1261,trivial⟩
private theorem l1263 : Nat.Prime 285511971236752332131648951180657 := certify 285511971236752332131648951180657 3 108 [2,2,2,2,59,18119,41617699,401088341422040929] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l126,l1256,l1258,l1262,trivial⟩
private theorem l1264 : Nat.Prime 3433 := certify 3433 5 12 [2,2,2,3,11,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l7,l25,trivial⟩
private theorem l1265 : Nat.Prime 20599 := certify 20599 3 15 [2,3,3433] (by decide +kernel) ⟨Nat.prime_two,l1,l1264,trivial⟩
private theorem l1266 : Nat.Prime 4325791 := certify 4325791 7 23 [2,3,5,7,20599] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l1265,trivial⟩
private theorem l1267 : Nat.Prime 70648818613 := certify 70648818613 5 37 [2,2,3,1361,4325791] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l767,l1266,trivial⟩
private theorem l1268 : Nat.Prime 282595274453 := certify 282595274453 2 39 [2,2,70648818613] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1267,trivial⟩
private theorem l1269 : Nat.Prime 2089 := certify 2089 7 12 [2,2,2,3,3,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l44,trivial⟩
private theorem l1270 : Nat.Prime 1316071 := certify 1316071 22 21 [2,3,3,5,7,2089] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l4,l1269,trivial⟩
private theorem l1271 : Nat.Prime 499 := certify 499 7 9 [2,3,83] (by decide +kernel) ⟨Nat.prime_two,l1,l99,trivial⟩
private theorem l1272 : Nat.Prime 1997 := certify 1997 2 11 [2,2,499] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1271,trivial⟩
private theorem l1273 : Nat.Prime 34403 := certify 34403 2 16 [2,103,167] (by decide +kernel) ⟨Nat.prime_two,l145,l157,trivial⟩
private theorem l1274 : Nat.Prime 100031263697 := certify 100031263697 3 37 [2,2,2,2,7,13,1997,34403] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l25,l1272,l1273,trivial⟩
private theorem l1275 : Nat.Prime 1259 := certify 1259 2 11 [2,17,37] (by decide +kernel) ⟨Nat.prime_two,l15,l38,trivial⟩
private theorem l1276 : Nat.Prime 20078533 := certify 20078533 2 25 [2,2,3,3,443,1259] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l391,l1275,trivial⟩
private theorem l1277 : Nat.Prime 494975995517 := certify 494975995517 2 39 [2,2,6163,20078533] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l516,l1276,trivial⟩
private theorem l1278 : Nat.Prime 3909763274891844494645482486741 := certify 3909763274891844494645482486741 2 102 [2,2,3,5,1316071,100031263697,494975995517] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l1270,l1274,l1277,trivial⟩
private theorem l1279 : Nat.Prime 62556212398269511914327719787857 := certify 62556212398269511914327719787857 3 106 [2,2,2,2,3909763274891844494645482486741] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1278,trivial⟩
private theorem l1280 : Nat.Prime 191 := certify 191 19 8 [2,5,19] (by decide +kernel) ⟨Nat.prime_two,l2,l37,trivial⟩
private theorem l1281 : Nat.Prime 6113 := certify 6113 3 13 [2,2,2,2,2,191] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1280,trivial⟩
private theorem l1282 : Nat.Prime 5012251 := certify 5012251 2 23 [2,3,5,5,5,41,163] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l2,l35,l209,trivial⟩
private theorem l1283 : Nat.Prime 14155629347707 := certify 14155629347707 3 44 [2,3,7,11,6113,5012251] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l7,l1281,l1282,trivial⟩
private theorem l1284 : Nat.Prime 9817 := certify 9817 5 14 [2,2,2,3,409] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l710,trivial⟩
private theorem l1285 : Nat.Prime 1567 := certify 1567 3 11 [2,3,3,3,29] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l44,trivial⟩
private theorem l1286 : Nat.Prime 767831 := certify 767831 7 20 [2,5,7,7,1567] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l4,l1285,trivial⟩
private theorem l1287 : Nat.Prime 44903431 := certify 44903431 3 26 [2,3,3,3,5,11,13,1163] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l7,l25,l1011,trivial⟩
private theorem l1288 : Nat.Prime 40253 := certify 40253 2 16 [2,2,29,347] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l44,l95,trivial⟩
private theorem l1289 : Nat.Prime 563543 := certify 563543 5 20 [2,7,40253] (by decide +kernel) ⟨Nat.prime_two,l4,l1288,trivial⟩
private theorem l1290 : Nat.Prime 526638823103 := certify 526638823103 5 39 [2,7,66751,563543] (by decide +kernel) ⟨Nat.prime_two,l4,l861,l1289,trivial⟩
private theorem l1291 : Nat.Prime 47295780110253532787 := certify 47295780110253532787 2 66 [2,44903431,526638823103] (by decide +kernel) ⟨Nat.prime_two,l1287,l1290,trivial⟩
private theorem l1292 : Nat.Prime 5486310492789409803293 := certify 5486310492789409803293 2 73 [2,2,29,47295780110253532787] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l44,l1291,trivial⟩
private theorem l1293 : Nat.Prime 4631725769788977313821432786628433 := certify 4631725769788977313821432786628433 3 112 [2,2,2,2,7,9817,767831,5486310492789409803293] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l1284,l1286,l1292,trivial⟩
private theorem l1294 : Nat.Prime 148215224633247274042285849172109857 := certify 148215224633247274042285849172109857 3 117 [2,2,2,2,2,4631725769788977313821432786628433] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1293,trivial⟩
private theorem l1295 : Nat.Prime 1021 := certify 1021 10 10 [2,2,3,5,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l15,trivial⟩
private theorem l1296 : Nat.Prime 1103 := certify 1103 5 11 [2,19,29] (by decide +kernel) ⟨Nat.prime_two,l37,l44,trivial⟩
private theorem l1297 : Nat.Prime 33091 := certify 33091 3 16 [2,3,5,1103] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l1296,trivial⟩
private theorem l1298 : Nat.Prime 397093 := certify 397093 2 19 [2,2,3,33091] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1297,trivial⟩
private theorem l1299 : Nat.Prime 1621727813 := certify 1621727813 2 31 [2,2,1021,397093] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1295,l1298,trivial⟩
private theorem l1300 : Nat.Prime 197850793187 := certify 197850793187 2 38 [2,61,1621727813] (by decide +kernel) ⟨Nat.prime_two,l3,l1299,trivial⟩
private theorem l1301 : Nat.Prime 617963 := certify 617963 2 20 [2,251,1231] (by decide +kernel) ⟨Nat.prime_two,l120,l997,trivial⟩
private theorem l1302 : Nat.Prime 170468801329 := certify 170468801329 11 38 [2,2,2,2,3,7,821,617963] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l175,l1301,trivial⟩
private theorem l1303 : Nat.Prime 1350017 := certify 1350017 3 21 [2,2,2,2,2,2,2,53,199] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l26,l268,trivial⟩
private theorem l1304 : Nat.Prime 13597 := certify 13597 5 14 [2,2,3,11,103] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l145,trivial⟩
private theorem l1305 : Nat.Prime 1713223 := certify 1713223 3 21 [2,3,3,7,13597] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l1304,trivial⟩
private theorem l1306 : Nat.Prime 61676029 := certify 61676029 2 26 [2,2,3,3,1713223] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1305,trivial⟩
private theorem l1307 : Nat.Prime 8980488294368725009 := certify 8980488294368725009 33 63 [2,2,2,2,3,3,7,107,1350017,61676029] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l4,l112,l1303,l1306,trivial⟩
private theorem l1308 : Nat.Prime 24494289198242436048484075791377 := certify 24494289198242436048484075791377 3 105 [2,2,2,2,170468801329,8980488294368725009] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1302,l1307,trivial⟩
private theorem l1309 : Nat.Prime 86369 := certify 86369 3 17 [2,2,2,2,2,2699] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1073,trivial⟩
private theorem l1310 : Nat.Prime 690953 := certify 690953 3 20 [2,2,2,86369] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1309,trivial⟩
private theorem l1311 : Nat.Prime 1381907 := certify 1381907 2 21 [2,690953] (by decide +kernel) ⟨Nat.prime_two,l1310,trivial⟩
private theorem l1312 : Nat.Prime 8291443 := certify 8291443 2 23 [2,3,1381907] (by decide +kernel) ⟨Nat.prime_two,l1,l1311,trivial⟩
private theorem l1313 : Nat.Prime 8589934949 := certify 8589934949 2 34 [2,2,7,37,8291443] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l38,l1312,trivial⟩
private theorem l1314 : Nat.Prime 101009 := certify 101009 3 17 [2,2,2,2,59,107] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l126,l112,trivial⟩
private theorem l1315 : Nat.Prime 1804222759 := certify 1804222759 3 31 [2,3,13,229,101009] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l138,l1314,trivial⟩
private theorem l1316 : Nat.Prime 562949976817663 := certify 562949976817663 14 50 [2,3,7,17,19,23,1804222759] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l15,l37,l22,l1315,trivial⟩
private theorem l1317 : Nat.Prime 91573 := certify 91573 5 17 [2,2,3,13,587] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,l576,trivial⟩
private theorem l1318 : Nat.Prime 1477961 := certify 1477961 3 21 [2,2,2,5,11,3359] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l7,l906,trivial⟩
private theorem l1319 : Nat.Prime 1894778517143 := certify 1894778517143 5 41 [2,7,91573,1477961] (by decide +kernel) ⟨Nat.prime_two,l4,l1317,l1318,trivial⟩
private theorem l1320 : Nat.Prime 7949 := certify 7949 2 13 [2,2,1987] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l903,trivial⟩
private theorem l1321 : Nat.Prime 36740279 := certify 36740279 7 26 [2,2311,7949] (by decide +kernel) ⟨Nat.prime_two,l483,l1320,trivial⟩
private theorem l1322 : Nat.Prime 7919 := certify 7919 7 13 [2,37,107] (by decide +kernel) ⟨Nat.prime_two,l38,l112,trivial⟩
private theorem l1323 : Nat.Prime 120689 := certify 120689 3 17 [2,2,2,2,19,397] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l1193,trivial⟩
private theorem l1324 : Nat.Prime 244217 := certify 244217 5 18 [2,2,2,7,7,7,89] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l4,l4,l8,trivial⟩
private theorem l1325 : Nat.Prime 53461879158123235351 := certify 53461879158123235351 3 66 [2,3,3,5,5,509,7919,120689,244217] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l2,l6,l1322,l1323,l1324,trivial⟩
private theorem l1326 : Nat.Prime 60724524765218331091905702737345537 := certify 60724524765218331091905702737345537 3 116 [2,2,2,2,2,2,2,2,2,2,7,19,227,36740279,53461879158123235351] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l37,l13,l1321,l1325,trivial⟩
private theorem l1327 : Nat.Prime 2207 := certify 2207 5 12 [2,1103] (by decide +kernel) ⟨Nat.prime_two,l1296,trivial⟩
private theorem l1328 : Nat.Prime 7243 := certify 7243 2 13 [2,3,17,71] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l51,trivial⟩
private theorem l1329 : Nat.Prime 1680377 := certify 1680377 3 21 [2,2,2,29,7243] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l1328,trivial⟩
private theorem l1330 : Nat.Prime 11103524564767 := certify 11103524564767 3 44 [2,3,499,2207,1680377] (by decide +kernel) ⟨Nat.prime_two,l1,l1271,l1327,l1329,trivial⟩
private theorem l1331 : Nat.Prime 1069 := certify 1069 6 11 [2,2,3,89] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l8,trivial⟩
private theorem l1332 : Nat.Prime 4211 := certify 4211 6 13 [2,5,421] (by decide +kernel) ⟨Nat.prime_two,l2,l405,trivial⟩
private theorem l1333 : Nat.Prime 859 := certify 859 2 10 [2,3,11,13] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l25,trivial⟩
private theorem l1334 : Nat.Prime 18899 := certify 18899 2 15 [2,11,859] (by decide +kernel) ⟨Nat.prime_two,l7,l1333,trivial⟩
private theorem l1335 : Nat.Prime 37799 := certify 37799 11 16 [2,18899] (by decide +kernel) ⟨Nat.prime_two,l1334,trivial⟩
private theorem l1336 : Nat.Prime 140797 := certify 140797 2 18 [2,2,3,3,3911] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1027,trivial⟩
private theorem l1337 : Nat.Prime 15745931 := certify 15745931 6 24 [2,5,61,83,311] (by decide +kernel) ⟨Nat.prime_two,l2,l3,l99,l372,trivial⟩
private theorem l1338 : Nat.Prime 731167784820256006302857 := certify 731167784820256006302857 5 80 [2,2,2,7,37,4211,37799,140797,15745931] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l38,l1332,l1335,l1336,l1337,trivial⟩
private theorem l1339 : Nat.Prime 348601789439892737149038343319 := certify 348601789439892737149038343319 11 99 [2,223,1069,731167784820256006302857] (by decide +kernel) ⟨Nat.prime_two,l308,l1331,l1338,trivial⟩
private theorem l1340 : Nat.Prime 1737369964653483980829068872353471857 := certify 1737369964653483980829068872353471857 3 121 [2,2,2,2,23,29,467,348601789439892737149038343319] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l44,l134,l1339,trivial⟩
private theorem l1341 : Nat.Prime 30341 := certify 30341 2 15 [2,2,5,37,41] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l38,l35,trivial⟩
private theorem l1342 : Nat.Prime 20085743 := certify 20085743 5 25 [2,331,30341] (by decide +kernel) ⟨Nat.prime_two,l498,l1341,trivial⟩
private theorem l1343 : Nat.Prime 4522947780227 := certify 4522947780227 2 43 [2,17,37,179,20085743] (by decide +kernel) ⟨Nat.prime_two,l15,l38,l9,l1342,trivial⟩
private theorem l1344 : Nat.Prime 18097 := certify 18097 5 15 [2,2,2,2,3,13,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l25,l44,trivial⟩
private theorem l1345 : Nat.Prime 57349 := certify 57349 2 16 [2,2,3,3,3,3,3,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l1,l126,trivial⟩
private theorem l1346 : Nat.Prime 197297 := certify 197297 3 18 [2,2,2,2,11,19,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l37,l126,trivial⟩
private theorem l1347 : Nat.Prime 21702671 := certify 21702671 7 25 [2,5,11,197297] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l1346,trivial⟩
private theorem l1348 : Nat.Prime 119321 := certify 119321 3 17 [2,2,2,5,19,157] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l37,l400,trivial⟩
private theorem l1349 : Nat.Prime 20932483031 := certify 20932483031 13 35 [2,5,53,331,119321] (by decide +kernel) ⟨Nat.prime_two,l2,l26,l498,l1348,trivial⟩
private theorem l1350 : Nat.Prime 251189796373 := certify 251189796373 2 38 [2,2,3,20932483031] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1349,trivial⟩
private theorem l1351 : Nat.Prime 10047591854921 := certify 10047591854921 6 44 [2,2,2,5,251189796373] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l1350,trivial⟩
private theorem l1352 : Nat.Prime 256391595423621496888072813462666577 := certify 256391595423621496888072813462666577 3 118 [2,2,2,2,11,41,157,18097,57349,21702671,10047591854921] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l35,l400,l1344,l1345,l1347,l1351,trivial⟩
private theorem l1353 : Nat.Prime 16619 := certify 16619 2 15 [2,7,1187] (by decide +kernel) ⟨Nat.prime_two,l4,l529,trivial⟩
private theorem l1354 : Nat.Prime 1695139 := certify 1695139 2 21 [2,3,17,16619] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l1353,trivial⟩
private theorem l1355 : Nat.Prime 210197237 := certify 210197237 2 28 [2,2,31,1695139] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l63,l1354,trivial⟩
private theorem l1356 : Nat.Prime 5687096444273 := certify 5687096444273 3 43 [2,2,2,2,19,89,210197237] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l8,l1355,trivial⟩
private theorem l1357 : Nat.Prime 6781 := certify 6781 2 13 [2,2,3,5,113] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l12,trivial⟩
private theorem l1358 : Nat.Prime 5501 := certify 5501 2 13 [2,2,5,5,5,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l2,l7,trivial⟩
private theorem l1359 : Nat.Prime 29411 := certify 29411 2 15 [2,5,17,173] (by decide +kernel) ⟨Nat.prime_two,l2,l15,l94,trivial⟩
private theorem l1360 : Nat.Prime 61463 := certify 61463 5 16 [2,79,389] (by decide +kernel) ⟨Nat.prime_two,l110,l208,trivial⟩
private theorem l1361 : Nat.Prime 2411 := certify 2411 6 12 [2,5,241] (by decide +kernel) ⟨Nat.prime_two,l2,l707,trivial⟩
private theorem l1362 : Nat.Prime 581967181 := certify 581967181 2 30 [2,2,3,3,3,3,5,149,2411] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l2,l245,l1361,trivial⟩
private theorem l1363 : Nat.Prime 776054930262251844542775301 := certify 776054930262251844542775301 11 90 [2,2,3,3,5,5,149,5501,29411,61463,581967181] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l245,l1358,l1359,l1360,l1362,trivial⟩
private theorem l1364 : Nat.Prime 382767998074631473266581866414467617 := certify 382767998074631473266581866414467617 3 119 [2,2,2,2,2,2273,6781,776054930262251844542775301] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l103,l1357,l1363,trivial⟩
private theorem l1365 : Nat.Prime 14221 := certify 14221 2 14 [2,2,3,3,5,79] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l110,trivial⟩
private theorem l1366 : Nat.Prime 4067207 := certify 4067207 5 22 [2,11,13,14221] (by decide +kernel) ⟨Nat.prime_two,l7,l25,l1365,trivial⟩
private theorem l1367 : Nat.Prime 178957109 := certify 178957109 2 28 [2,2,11,4067207] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l1366,trivial⟩
private theorem l1368 : Nat.Prime 2147485309 := certify 2147485309 6 32 [2,2,3,178957109] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1367,trivial⟩
private theorem l1369 : Nat.Prime 12289 := certify 12289 11 14 [2,2,2,2,2,2,2,2,2,2,2,2,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,trivial⟩
private theorem l1370 : Nat.Prime 94723613 := certify 94723613 2 27 [2,2,41,47,12289] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l35,l77,l1369,trivial⟩
private theorem l1371 : Nat.Prime 281475194421247 := certify 281475194421247 3 49 [2,3,7,139,509,94723613] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l31,l6,l1370,trivial⟩
private theorem l1372 : Nat.Prime 20411 := certify 20411 6 15 [2,5,13,157] (by decide +kernel) ⟨Nat.prime_two,l2,l25,l400,trivial⟩
private theorem l1373 : Nat.Prime 40823 := certify 40823 5 16 [2,20411] (by decide +kernel) ⟨Nat.prime_two,l1372,trivial⟩
private theorem l1374 : Nat.Prime 81647 := certify 81647 5 17 [2,40823] (by decide +kernel) ⟨Nat.prime_two,l1373,trivial⟩
private theorem l1375 : Nat.Prime 1632941 := certify 1632941 3 21 [2,2,5,81647] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l1374,trivial⟩
private theorem l1376 : Nat.Prime 447213551671 := certify 447213551671 6 39 [2,3,3,5,17,179,1632941] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l15,l9,l1375,trivial⟩
private theorem l1377 : Nat.Prime 5366562620053 := certify 5366562620053 5 43 [2,2,3,447213551671] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1376,trivial⟩
private theorem l1378 : Nat.Prime 2460881 := certify 2460881 6 22 [2,2,2,2,5,19,1619] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l37,l958,trivial⟩
private theorem l1379 : Nat.Prime 10111 := certify 10111 12 14 [2,3,5,337] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l57,trivial⟩
private theorem l1380 : Nat.Prime 2887 := certify 2887 5 12 [2,3,13,37] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l38,trivial⟩
private theorem l1381 : Nat.Prime 41262476371 := certify 41262476371 10 36 [2,3,5,53,89,101,2887] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l26,l8,l124,l1380,trivial⟩
private theorem l1382 : Nat.Prime 495639419521571029 := certify 495639419521571029 2 59 [2,2,3,3,3,11,10111,41262476371] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l7,l1379,l1381,trivial⟩
private theorem l1383 : Nat.Prime 2883393566151331888524721837 := certify 2883393566151331888524721837 6 92 [2,2,3,197,2460881,495639419521571029] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l203,l1378,l1382,trivial⟩
private theorem l1384 : Nat.Prime 7793985720652425057753014175930121217 := certify 7793985720652425057753014175930121217 3 123 [2,2,2,2,2,2,2,2,2,2,7,439,859,2883393566151331888524721837] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l292,l1333,l1383,trivial⟩
private theorem l1385 : Nat.Prime 5227 := certify 5227 2 13 [2,3,13,67] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l49,trivial⟩
private theorem l1386 : Nat.Prime 39516121 := certify 39516121 13 26 [2,2,2,3,3,3,5,7,5227] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,l4,l1385,trivial⟩
private theorem l1387 : Nat.Prime 4862300624567 := certify 4862300624567 5 43 [2,7,11,17,47,39516121] (by decide +kernel) ⟨Nat.prime_two,l4,l7,l15,l77,l1386,trivial⟩
private theorem l1388 : Nat.Prime 1164941 := certify 1164941 2 21 [2,2,5,7,53,157] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l4,l26,l400,trivial⟩
private theorem l1389 : Nat.Prime 1777 := certify 1777 5 11 [2,2,2,2,3,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l38,trivial⟩
private theorem l1390 : Nat.Prime 1231663579 := certify 1231663579 2 31 [2,3,331,349,1777] (by decide +kernel) ⟨Nat.prime_two,l1,l498,l65,l1389,trivial⟩
private theorem l1391 : Nat.Prime 29559925897 := certify 29559925897 5 35 [2,2,2,3,1231663579] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1390,trivial⟩
private theorem l1392 : Nat.Prime 12163 := certify 12163 5 14 [2,3,2027] (by decide +kernel) ⟨Nat.prime_two,l1,l886,trivial⟩
private theorem l1393 : Nat.Prime 121631 := certify 121631 22 17 [2,5,12163] (by decide +kernel) ⟨Nat.prime_two,l2,l1392,trivial⟩
private theorem l1394 : Nat.Prime 243263 := certify 243263 5 18 [2,121631] (by decide +kernel) ⟨Nat.prime_two,l1393,trivial⟩
private theorem l1395 : Nat.Prime 486527 := certify 486527 5 19 [2,243263] (by decide +kernel) ⟨Nat.prime_two,l1394,trivial⟩
private theorem l1396 : Nat.Prime 1636919 := certify 1636919 7 21 [2,113,7243] (by decide +kernel) ⟨Nat.prime_two,l12,l1328,trivial⟩
private theorem l1397 : Nat.Prime 52381409 := certify 52381409 3 26 [2,2,2,2,2,1636919] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1396,trivial⟩
private theorem l1398 : Nat.Prime 101939879106173 := certify 101939879106173 2 47 [2,2,486527,52381409] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1395,l1397,trivial⟩
private theorem l1399 : Nat.Prime 13456064042014837 := certify 13456064042014837 2 54 [2,2,3,11,101939879106173] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l1398,trivial⟩
private theorem l1400 : Nat.Prime 5330576617640846782081192318898429297 := certify 5330576617640846782081192318898429297 3 123 [2,2,2,2,719,1164941,29559925897,13456064042014837] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l11,l1388,l1391,l1399,trivial⟩
private theorem l1401 : Nat.Prime 10061 := certify 10061 3 14 [2,2,5,503] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l381,trivial⟩
private theorem l1402 : Nat.Prime 10564051 := certify 10564051 10 24 [2,3,5,5,7,10061] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l4,l1401,trivial⟩
private theorem l1403 : Nat.Prime 7431661981787 := certify 7431661981787 5 43 [2,7,109,461,10564051] (by decide +kernel) ⟨Nat.prime_two,l4,l115,l313,l1402,trivial⟩
private theorem l1404 : Nat.Prime 75619 := certify 75619 2 17 [2,3,3,4201] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l764,trivial⟩
private theorem l1405 : Nat.Prime 2909 := certify 2909 2 12 [2,2,727] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l873,trivial⟩
private theorem l1406 : Nat.Prime 2077027 := certify 2077027 3 21 [2,3,7,17,2909] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l15,l1405,trivial⟩
private theorem l1407 : Nat.Prime 1351841 := certify 1351841 3 21 [2,2,2,2,2,5,7,17,71] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l4,l15,l51,trivial⟩
private theorem l1408 : Nat.Prime 2703683 := certify 2703683 2 22 [2,1351841] (by decide +kernel) ⟨Nat.prime_two,l1407,trivial⟩
private theorem l1409 : Nat.Prime 38791 := certify 38791 6 16 [2,3,3,5,431] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l286,trivial⟩
private theorem l1410 : Nat.Prime 3847 := certify 3847 5 12 [2,3,641] (by decide +kernel) ⟨Nat.prime_two,l1,l252,trivial⟩
private theorem l1411 : Nat.Prime 246209 := certify 246209 3 18 [2,2,2,2,2,2,3847] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1410,trivial⟩
private theorem l1412 : Nat.Prime 136383900595321 := certify 136383900595321 26 47 [2,2,2,3,5,7,17,38791,246209] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l15,l1409,l1411,trivial⟩
private theorem l1413 : Nat.Prime 13274598006477333620749 := certify 13274598006477333620749 2 74 [2,2,3,3,2703683,136383900595321] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1408,l1412,trivial⟩
private theorem l1414 : Nat.Prime 110286793894398387273213732893 := certify 110286793894398387273213732893 2 97 [2,2,2077027,13274598006477333620749] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1406,l1413,trivial⟩
private theorem l1415 : Nat.Prime 11075223945640679467499062227420298577 := certify 11075223945640679467499062227420298577 3 124 [2,2,2,2,83,75619,110286793894398387273213732893] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l99,l1404,l1414,trivial⟩
private theorem l1416 : Nat.Prime 31247 := certify 31247 5 15 [2,17,919] (by decide +kernel) ⟨Nat.prime_two,l15,l276,trivial⟩
private theorem l1417 : Nat.Prime 11811367 := certify 11811367 5 24 [2,3,3,3,7,31247] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l1416,trivial⟩
private theorem l1418 : Nat.Prime 813425222557 := certify 813425222557 2 40 [2,2,3,3,1913,11811367] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l669,l1417,trivial⟩
private theorem l1419 : Nat.Prime 4880551335343 := certify 4880551335343 3 43 [2,3,813425222557] (by decide +kernel) ⟨Nat.prime_two,l1,l1418,trivial⟩
private theorem l1420 : Nat.Prime 2968733 := certify 2968733 2 22 [2,2,13,37,1543] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l38,l867,trivial⟩
private theorem l1421 : Nat.Prime 1063 := certify 1063 3 11 [2,3,3,59] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l126,trivial⟩
private theorem l1422 : Nat.Prime 4253 := certify 4253 2 13 [2,2,1063] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1421,trivial⟩
private theorem l1423 : Nat.Prime 5801093 := certify 5801093 2 23 [2,2,11,31,4253] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l63,l1422,trivial⟩
private theorem l1424 : Nat.Prime 3144192407 := certify 3144192407 5 32 [2,271,5801093] (by decide +kernel) ⟨Nat.prime_two,l586,l1423,trivial⟩
private theorem l1425 : Nat.Prime 108791 := certify 108791 7 17 [2,5,11,23,43] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l22,l16,trivial⟩
private theorem l1426 : Nat.Prime 230175054336961 := certify 230175054336961 11 48 [2,2,2,2,2,2,3,3,3,5,71,3449,108791] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,l51,l287,l1425,trivial⟩
private theorem l1427 : Nat.Prime 4510370180173683050126983908761659937 := certify 4510370180173683050126983908761659937 5 122 [2,2,2,2,2,17,17,227,2968733,3144192407,230175054336961] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l15,l13,l1420,l1424,l1426,trivial⟩
private theorem l1428 : Nat.Prime 1831 := certify 1831 3 11 [2,3,5,61] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l3,trivial⟩
private theorem l1429 : Nat.Prime 73303 := certify 73303 5 17 [2,3,19,643] (by decide +kernel) ⟨Nat.prime_two,l1,l37,l232,trivial⟩
private theorem l1430 : Nat.Prime 536871173 := certify 536871173 2 30 [2,2,1831,73303] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1428,l1429,trivial⟩
private theorem l1431 : Nat.Prime 8929 := certify 8929 11 14 [2,2,2,2,2,3,3,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l63,trivial⟩
private theorem l1432 : Nat.Prime 14051 := certify 14051 2 14 [2,5,5,281] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l76,trivial⟩
private theorem l1433 : Nat.Prime 525394993 := certify 525394993 5 29 [2,2,2,2,3,19,41,14051] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l37,l35,l1432,trivial⟩
private theorem l1434 : Nat.Prime 140737556774911 := certify 140737556774911 6 48 [2,3,5,8929,525394993] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l1431,l1433,trivial⟩
private theorem l1435 : Nat.Prime 4177 := certify 4177 5 13 [2,2,2,2,3,3,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l44,trivial⟩
private theorem l1436 : Nat.Prime 317453 := certify 317453 2 19 [2,2,19,4177] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l1435,trivial⟩
private theorem l1437 : Nat.Prime 18229492181473 := certify 18229492181473 7 45 [2,2,2,2,2,3,11,13,47,89,317453] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l7,l25,l77,l8,l1436,trivial⟩
private theorem l1438 : Nat.Prime 49279 := certify 49279 3 16 [2,3,43,191] (by decide +kernel) ⟨Nat.prime_two,l1,l16,l1280,trivial⟩
private theorem l1439 : Nat.Prime 15966397 := certify 15966397 2 24 [2,2,3,3,3,3,49279] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l1438,trivial⟩
private theorem l1440 : Nat.Prime 1733 := certify 1733 2 11 [2,2,433] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1246,trivial⟩
private theorem l1441 : Nat.Prime 3511 := certify 3511 7 12 [2,3,3,3,5,13] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l25,trivial⟩
private theorem l1442 : Nat.Prime 4799 := certify 4799 7 13 [2,2399] (by decide +kernel) ⟨Nat.prime_two,l1134,trivial⟩
private theorem l1443 : Nat.Prime 1704289 := certify 1704289 7 21 [2,2,2,2,2,3,41,433] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l35,l1246,trivial⟩
private theorem l1444 : Nat.Prime 2269 := certify 2269 2 12 [2,2,3,3,3,3,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l4,trivial⟩
private theorem l1445 : Nat.Prime 42107239781 := certify 42107239781 3 36 [2,2,5,619,1499,2269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l318,l181,l1444,trivial⟩
private theorem l1446 : Nat.Prime 88009478355294539124240030187 := certify 88009478355294539124240030187 2 97 [2,3,7,1733,3511,4799,1704289,42107239781] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l1440,l1441,l1442,l1443,l1445,trivial⟩
private theorem l1447 : Nat.Prime 1438918933691944615515800212743809268737 := certify 1438918933691944615515800212743809268737 3 131 [2,2,2,2,2,2,2,2,2,2,15966397,88009478355294539124240030187] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1439,l1446,trivial⟩
private theorem l1448 : Nat.Prime 2141 := certify 2141 2 12 [2,2,5,107] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l112,trivial⟩
private theorem l1449 : Nat.Prime 42821 := certify 42821 2 16 [2,2,5,2141] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l1448,trivial⟩
private theorem l1450 : Nat.Prime 85643 := certify 85643 2 17 [2,42821] (by decide +kernel) ⟨Nat.prime_two,l1449,trivial⟩
private theorem l1451 : Nat.Prime 7365107187397 := certify 7365107187397 2 43 [2,2,3,3,7,331,1031,85643] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l498,l722,l1450,trivial⟩
private theorem l1452 : Nat.Prime 7789 := certify 7789 2 13 [2,2,3,11,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l126,trivial⟩
private theorem l1453 : Nat.Prime 5498807 := certify 5498807 5 23 [2,29,113,839] (by decide +kernel) ⟨Nat.prime_two,l44,l12,l71,trivial⟩
private theorem l1454 : Nat.Prime 151901 := certify 151901 12 18 [2,2,5,5,7,7,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l4,l4,l63,trivial⟩
private theorem l1455 : Nat.Prime 1215209 := certify 1215209 3 21 [2,2,2,151901] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1454,trivial⟩
private theorem l1456 : Nat.Prime 343235782051 := certify 343235782051 2 39 [2,3,5,5,7,269,1215209] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l4,l50,l1455,trivial⟩
private theorem l1457 : Nat.Prime 140717 := certify 140717 2 18 [2,2,127,277] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l5,l23,trivial⟩
private theorem l1458 : Nat.Prime 77761 := certify 77761 11 17 [2,2,2,2,2,2,3,3,3,3,3,5] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l1,l2,trivial⟩
private theorem l1459 : Nat.Prime 466567 := certify 466567 5 19 [2,3,77761] (by decide +kernel) ⟨Nat.prime_two,l1,l1458,trivial⟩
private theorem l1460 : Nat.Prime 1866269 := certify 1866269 2 21 [2,2,466567] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1459,trivial⟩
private theorem l1461 : Nat.Prime 37816671581713 := certify 37816671581713 5 46 [2,2,2,2,3,3,140717,1866269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1457,l1460,trivial⟩
private theorem l1462 : Nat.Prime 831966774797687 := certify 831966774797687 5 50 [2,11,37816671581713] (by decide +kernel) ⟨Nat.prime_two,l7,l1461,trivial⟩
private theorem l1463 : Nat.Prime 195690031208141186732582342547871260017 := certify 195690031208141186732582342547871260017 3 128 [2,2,2,2,7789,5498807,343235782051,831966774797687] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1452,l1453,l1456,l1462,trivial⟩
private theorem l1464 : Nat.Prime 13709 := certify 13709 2 14 [2,2,23,149] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l22,l245,trivial⟩
private theorem l1465 : Nat.Prime 8951 := certify 8951 13 14 [2,5,5,179] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l9,trivial⟩
private theorem l1466 : Nat.Prime 984611 := certify 984611 2 20 [2,5,11,8951] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l1465,trivial⟩
private theorem l1467 : Nat.Prime 1969223 := certify 1969223 5 21 [2,984611] (by decide +kernel) ⟨Nat.prime_two,l1466,trivial⟩
private theorem l1468 : Nat.Prime 8584752838027 := certify 8584752838027 2 43 [2,3,53,13709,1969223] (by decide +kernel) ⟨Nat.prime_two,l1,l26,l1464,l1467,trivial⟩
private theorem l1469 : Nat.Prime 977 := certify 977 3 10 [2,2,2,2,61] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l3,trivial⟩
private theorem l1470 : Nat.Prime 281353 := certify 281353 5 19 [2,2,2,3,19,617] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l37,l107,trivial⟩
private theorem l1471 : Nat.Prime 7379889191 := certify 7379889191 11 33 [2,5,43,61,281353] (by decide +kernel) ⟨Nat.prime_two,l2,l16,l3,l1470,trivial⟩
private theorem l1472 : Nat.Prime 5771073347363 := certify 5771073347363 2 43 [2,17,23,7379889191] (by decide +kernel) ⟨Nat.prime_two,l15,l22,l1471,trivial⟩
private theorem l1473 : Nat.Prime 356441 := certify 356441 6 19 [2,2,2,5,7,19,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l4,l37,l49,trivial⟩
private theorem l1474 : Nat.Prime 776159 := certify 776159 13 20 [2,23,47,359] (by decide +kernel) ⟨Nat.prime_two,l22,l77,l10,trivial⟩
private theorem l1475 : Nat.Prime 1106619560477 := certify 1106619560477 2 41 [2,2,356441,776159] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1473,l1474,trivial⟩
private theorem l1476 : Nat.Prime 4225073481901187 := certify 4225073481901187 2 52 [2,23,83,1106619560477] (by decide +kernel) ⟨Nat.prime_two,l22,l99,l1475,trivial⟩
private theorem l1477 : Nat.Prime 2621108835967039379191 := certify 2621108835967039379191 6 72 [2,3,3,5,61,113,4225073481901187] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l3,l12,l1476,trivial⟩
private theorem l1478 : Nat.Prime 236459188526078984881646960882145541457 := certify 236459188526078984881646960882145541457 3 128 [2,2,2,2,977,5771073347363,2621108835967039379191] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1469,l1472,l1477,trivial⟩
private theorem l1479 : Nat.Prime 1804308031 := certify 1804308031 3 31 [2,3,3,5,7,563,5087] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l4,l1078,l596,trivial⟩
private theorem l1480 : Nat.Prime 1165582988027 := certify 1165582988027 2 41 [2,17,19,1804308031] (by decide +kernel) ⟨Nat.prime_two,l15,l37,l1479,trivial⟩
private theorem l1481 : Nat.Prime 653 := certify 653 2 10 [2,2,163] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l209,trivial⟩
private theorem l1482 : Nat.Prime 6263 := certify 6263 5 13 [2,31,101] (by decide +kernel) ⟨Nat.prime_two,l63,l124,trivial⟩
private theorem l1483 : Nat.Prime 12527 := certify 12527 5 14 [2,6263] (by decide +kernel) ⟨Nat.prime_two,l1482,trivial⟩
private theorem l1484 : Nat.Prime 65190509 := certify 65190509 2 26 [2,2,1301,12527] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l479,l1483,trivial⟩
private theorem l1485 : Nat.Prime 25033155457 := certify 25033155457 5 35 [2,2,2,2,2,2,2,3,65190509] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1484,trivial⟩
private theorem l1486 : Nat.Prime 1351790394679 := certify 1351790394679 3 41 [2,3,3,3,25033155457] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1485,trivial⟩
private theorem l1487 : Nat.Prime 5407161578717 := certify 5407161578717 2 43 [2,2,1351790394679] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1486,trivial⟩
private theorem l1488 : Nat.Prime 19541 := certify 19541 2 15 [2,2,5,977] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l1469,trivial⟩
private theorem l1489 : Nat.Prime 4729 := certify 4729 17 13 [2,2,2,3,197] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l203,trivial⟩
private theorem l1490 : Nat.Prime 1361953 := certify 1361953 7 21 [2,2,2,2,2,3,3,4729] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1489,trivial⟩
private theorem l1491 : Nat.Prime 28818925481 := certify 28818925481 3 35 [2,2,2,5,23,23,1361953] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l22,l22,l1490,trivial⟩
private theorem l1492 : Nat.Prime 350279687396665463 := certify 350279687396665463 5 59 [2,311,19541,28818925481] (by decide +kernel) ⟨Nat.prime_two,l372,l1488,l1491,trivial⟩
private theorem l1493 : Nat.Prime 36429087489253208153 := certify 36429087489253208153 3 65 [2,2,2,13,350279687396665463] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l1492,trivial⟩
private theorem l1494 : Nat.Prime 4116051498540972456686717429723032097 := certify 4116051498540972456686717429723032097 3 122 [2,2,2,2,2,653,5407161578717,36429087489253208153] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1481,l1487,l1493,trivial⟩
private theorem l1495 : Nat.Prime 1871 := certify 1871 14 11 [2,5,11,17] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l15,trivial⟩
private theorem l1496 : Nat.Prime 11184839 := certify 11184839 7 24 [2,7,7,61,1871] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l3,l1495,trivial⟩
private theorem l1497 : Nat.Prime 134218069 := certify 134218069 2 28 [2,2,3,11184839] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1496,trivial⟩
private theorem l1498 : Nat.Prime 196111 := certify 196111 3 18 [2,3,3,5,2179] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l1102,trivial⟩
private theorem l1499 : Nat.Prime 52949971 := certify 52949971 2 26 [2,3,3,3,5,196111] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l2,l1498,trivial⟩
private theorem l1500 : Nat.Prime 70368922959871 := certify 70368922959871 15 47 [2,3,5,31,1429,52949971] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l63,l1035,l1499,trivial⟩
private theorem l1501 : Nat.Prime 47041 := certify 47041 29 16 [2,2,2,2,2,2,3,5,7,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l4,trivial⟩
private theorem l1502 : Nat.Prime 17781499 := certify 17781499 2 25 [2,3,3,3,7,47041] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l1501,trivial⟩
private theorem l1503 : Nat.Prime 2166284460173 := certify 2166284460173 3 41 [2,2,7,19,229,17781499] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l37,l138,l1502,trivial⟩
private theorem l1504 : Nat.Prime 24281 := certify 24281 3 15 [2,2,2,5,607] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l418,trivial⟩
private theorem l1505 : Nat.Prime 48563 := certify 48563 2 16 [2,24281] (by decide +kernel) ⟨Nat.prime_two,l1504,trivial⟩
private theorem l1506 : Nat.Prime 6410317 := certify 6410317 2 23 [2,2,3,11,48563] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l1505,trivial⟩
private theorem l1507 : Nat.Prime 2987207723 := certify 2987207723 2 32 [2,233,6410317] (by decide +kernel) ⟨Nat.prime_two,l45,l1506,trivial⟩
private theorem l1508 : Nat.Prime 327409915271693 := certify 327409915271693 2 49 [2,2,11,47,53,2987207723] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l77,l26,l1507,trivial⟩
private theorem l1509 : Nat.Prime 181997 := certify 181997 2 18 [2,2,173,263] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l94,l431,trivial⟩
private theorem l1510 : Nat.Prime 149213 := certify 149213 2 18 [2,2,7,73,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l87,l87,trivial⟩
private theorem l1511 : Nat.Prime 298427 := certify 298427 2 19 [2,149213] (by decide +kernel) ⟨Nat.prime_two,l1510,trivial⟩
private theorem l1512 : Nat.Prime 2387417 := certify 2387417 3 22 [2,2,2,298427] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1511,trivial⟩
private theorem l1513 : Nat.Prime 572980081 := certify 572980081 13 30 [2,2,2,2,3,5,2387417] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l1512,trivial⟩
private theorem l1514 : Nat.Prime 834245246414057 := certify 834245246414057 3 50 [2,2,2,181997,572980081] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1509,l1513,trivial⟩
private theorem l1515 : Nat.Prime 45356563313008559837766389736922057 := certify 45356563313008559837766389736922057 5 116 [2,2,2,3,11,17,37,327409915271693,834245246414057] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l7,l15,l38,l1508,l1514,trivial⟩
private theorem l1516 : Nat.Prime 325115845827645356917109481634257304577 := certify 325115845827645356917109481634257304577 3 128 [2,2,2,2,2,2,2,2,2,2,7,45356563313008559837766389736922057] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l1515,trivial⟩
private theorem l1517 : Nat.Prime 576227 := certify 576227 2 20 [2,7,79,521] (by decide +kernel) ⟨Nat.prime_two,l4,l110,l27,trivial⟩
private theorem l1518 : Nat.Prime 23579208841 := certify 23579208841 7 35 [2,2,2,3,5,11,31,576227] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l7,l63,l1517,trivial⟩
private theorem l1519 : Nat.Prime 11836762838183 := certify 11836762838183 5 44 [2,251,23579208841] (by decide +kernel) ⟨Nat.prime_two,l120,l1518,trivial⟩
private theorem l1520 : Nat.Prime 947 := certify 947 2 10 [2,11,43] (by decide +kernel) ⟨Nat.prime_two,l7,l16,trivial⟩
private theorem l1521 : Nat.Prime 121291 := certify 121291 11 17 [2,3,5,13,311] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l25,l372,trivial⟩
private theorem l1522 : Nat.Prime 727747 := certify 727747 2 20 [2,3,121291] (by decide +kernel) ⟨Nat.prime_two,l1,l1521,trivial⟩
private theorem l1523 : Nat.Prime 3617 := certify 3617 3 12 [2,2,2,2,2,113] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l12,trivial⟩
private theorem l1524 : Nat.Prime 128714563 := certify 128714563 2 27 [2,3,3,3,659,3617] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l737,l1523,trivial⟩
private theorem l1525 : Nat.Prime 772287379 := certify 772287379 2 30 [2,3,128714563] (by decide +kernel) ⟨Nat.prime_two,l1,l1524,trivial⟩
private theorem l1526 : Nat.Prime 10331 := certify 10331 2 14 [2,5,1033] (by decide +kernel) ⟨Nat.prime_two,l2,l119,trivial⟩
private theorem l1527 : Nat.Prime 1753 := certify 1753 7 11 [2,2,2,3,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l87,trivial⟩
private theorem l1528 : Nat.Prime 42073 := certify 42073 5 16 [2,2,2,3,1753] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1527,trivial⟩
private theorem l1529 : Nat.Prime 50420114909 := certify 50420114909 3 36 [2,2,29,10331,42073] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l44,l1526,l1528,trivial⟩
private theorem l1530 : Nat.Prime 296470275664921 := certify 296470275664921 26 49 [2,2,2,3,5,7,7,50420114909] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l4,l1529,trivial⟩
private theorem l1531 : Nat.Prime 13837899719119524442666981843 := certify 13837899719119524442666981843 5 94 [2,3,7,1439,772287379,296470275664921] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l191,l1525,l1530,trivial⟩
private theorem l1532 : Nat.Prime 8087167422973117317612843476154046635377 := certify 8087167422973117317612843476154046635377 5 133 [2,2,2,2,53,947,727747,13837899719119524442666981843] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l26,l1520,l1522,l1531,trivial⟩
private theorem l1533 : Nat.Prime 137239 := certify 137239 3 18 [2,3,89,257] (by decide +kernel) ⟨Nat.prime_two,l1,l8,l30,trivial⟩
private theorem l1534 : Nat.Prime 112069 := certify 112069 6 17 [2,2,3,3,11,283] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l7,l198,trivial⟩
private theorem l1535 : Nat.Prime 2689657 := certify 2689657 5 22 [2,2,2,3,112069] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1534,trivial⟩
private theorem l1536 : Nat.Prime 1476503348093 := certify 1476503348093 2 41 [2,2,137239,2689657] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1533,l1535,trivial⟩
private theorem l1537 : Nat.Prime 971 := certify 971 6 10 [2,5,97] (by decide +kernel) ⟨Nat.prime_two,l2,l207,trivial⟩
private theorem l1538 : Nat.Prime 1171 := certify 1171 2 11 [2,3,3,5,13] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l25,trivial⟩
private theorem l1539 : Nat.Prime 3407 := certify 3407 5 12 [2,13,131] (by decide +kernel) ⟨Nat.prime_two,l25,l89,trivial⟩
private theorem l1540 : Nat.Prime 23563 := certify 23563 2 15 [2,3,3,7,11,17] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l7,l15,trivial⟩
private theorem l1541 : Nat.Prime 3163 := certify 3163 3 12 [2,3,17,31] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l63,trivial⟩
private theorem l1542 : Nat.Prime 37957 := certify 37957 2 16 [2,2,3,3163] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1541,trivial⟩
private theorem l1543 : Nat.Prime 6581 := certify 6581 14 13 [2,2,5,7,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l4,l77,trivial⟩
private theorem l1544 : Nat.Prime 136711 := certify 136711 11 18 [2,3,3,5,7,7,31] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l4,l4,l63,trivial⟩
private theorem l1545 : Nat.Prime 951877406279 := certify 951877406279 7 40 [2,23,23,6581,136711] (by decide +kernel) ⟨Nat.prime_two,l22,l22,l1543,l1544,trivial⟩
private theorem l1546 : Nat.Prime 41882605876277 := certify 41882605876277 2 46 [2,2,11,951877406279] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l1545,trivial⟩
private theorem l1547 : Nat.Prime 2031573093729383516982822117343127 := certify 2031573093729383516982822117343127 5 111 [2,7,971,1171,3407,23563,37957,41882605876277] (by decide +kernel) ⟨Nat.prime_two,l4,l1537,l1538,l1539,l1540,l1542,l1546,trivial⟩
private theorem l1548 : Nat.Prime 111915298587364279183549704800198180177 := certify 111915298587364279183549704800198180177 3 127 [2,2,2,2,11,313,2031573093729383516982822117343127] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l72,l1547,trivial⟩
private theorem l1549 : Nat.Prime 9689 := certify 9689 3 14 [2,2,2,7,173] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l94,trivial⟩
private theorem l1550 : Nat.Prime 161515631 := certify 161515631 7 28 [2,5,1667,9689] (by decide +kernel) ⟨Nat.prime_two,l2,l446,l1549,trivial⟩
private theorem l1551 : Nat.Prime 3230312621 := certify 3230312621 2 32 [2,2,5,161515631] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l1550,trivial⟩
private theorem l1552 : Nat.Prime 2138466955103 := certify 2138466955103 5 41 [2,331,3230312621] (by decide +kernel) ⟨Nat.prime_two,l498,l1551,trivial⟩
private theorem l1553 : Nat.Prime 6871 := certify 6871 3 13 [2,3,5,229] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l138,trivial⟩
private theorem l1554 : Nat.Prime 7547 := certify 7547 2 13 [2,7,7,7,11] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l4,l7,trivial⟩
private theorem l1555 : Nat.Prime 35839 := certify 35839 6 16 [2,3,3,11,181] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l7,l33,trivial⟩
private theorem l1556 : Nat.Prime 41341 := certify 41341 2 16 [2,2,3,5,13,53] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l25,l26,trivial⟩
private theorem l1557 : Nat.Prime 239777801 := certify 239777801 3 28 [2,2,2,5,5,29,41341] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l44,l1556,trivial⟩
private theorem l1558 : Nat.Prime 1198409449399 := certify 1198409449399 7 41 [2,3,7,7,17,239777801] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l4,l15,l1557,trivial⟩
private theorem l1559 : Nat.Prime 3761 := certify 3761 3 12 [2,2,2,2,5,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l77,trivial⟩
private theorem l1560 : Nat.Prime 30089 := certify 30089 3 15 [2,2,2,3761] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1559,trivial⟩
private theorem l1561 : Nat.Prime 110441 := certify 110441 13 17 [2,2,2,5,11,251] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l7,l120,trivial⟩
private theorem l1562 : Nat.Prime 2871467 := certify 2871467 2 22 [2,13,110441] (by decide +kernel) ⟨Nat.prime_two,l25,l1561,trivial⟩
private theorem l1563 : Nat.Prime 3110384540269 := certify 3110384540269 2 42 [2,2,3,3,30089,2871467] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1560,l1562,trivial⟩
private theorem l1564 : Nat.Prime 221676404877189144884843407535678810657 := certify 221676404877189144884843407535678810657 3 128 [2,2,2,2,2,6871,7547,35839,1198409449399,3110384540269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1553,l1554,l1555,l1558,l1563,trivial⟩
private theorem l1565 : Nat.Prime 33555497 := certify 33555497 3 26 [2,2,2,13,322649] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l480,trivial⟩
private theorem l1566 : Nat.Prime 38953 := certify 38953 5 16 [2,2,2,3,3,541] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l517,trivial⟩
private theorem l1567 : Nat.Prime 35185488822271 := certify 35185488822271 3 46 [2,3,3,5,53,409,463,38953] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l26,l710,l236,l1566,trivial⟩
private theorem l1568 : Nat.Prime 94993 := certify 94993 10 17 [2,2,2,2,3,1979] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l401,trivial⟩
private theorem l1569 : Nat.Prime 2089847 := certify 2089847 5 21 [2,11,94993] (by decide +kernel) ⟨Nat.prime_two,l7,l1568,trivial⟩
private theorem l1570 : Nat.Prime 3734740495537 := certify 3734740495537 5 42 [2,2,2,2,3,31,1201,2089847] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l63,l151,l1569,trivial⟩
private theorem l1571 : Nat.Prime 5113 := certify 5113 19 13 [2,2,2,3,3,71] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l51,trivial⟩
private theorem l1572 : Nat.Prime 8647 := certify 8647 3 14 [2,3,11,131] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l89,trivial⟩
private theorem l1573 : Nat.Prime 34589 := certify 34589 2 16 [2,2,8647] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1572,trivial⟩
private theorem l1574 : Nat.Prime 1249354681 := certify 1249354681 23 31 [2,2,2,3,5,7,43,34589] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l4,l16,l1573,trivial⟩
private theorem l1575 : Nat.Prime 74961280861 := certify 74961280861 2 37 [2,2,3,5,1249354681] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l1574,trivial⟩
private theorem l1576 : Nat.Prime 6529 := certify 6529 7 13 [2,2,2,2,2,2,2,3,17] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l15,trivial⟩
private theorem l1577 : Nat.Prime 2671 := certify 2671 7 12 [2,3,5,89] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l8,trivial⟩
private theorem l1578 : Nat.Prime 801301 := certify 801301 2 20 [2,2,3,5,5,2671] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l2,l1577,trivial⟩
private theorem l1579 : Nat.Prime 14423419 := certify 14423419 10 24 [2,3,3,801301] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1578,trivial⟩
private theorem l1580 : Nat.Prime 1182720359 := certify 1182720359 7 31 [2,41,14423419] (by decide +kernel) ⟨Nat.prime_two,l35,l1579,trivial⟩
private theorem l1581 : Nat.Prime 71830569515272651 := certify 71830569515272651 3 56 [2,3,3,5,5,17,17,467,1182720359] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l2,l15,l15,l134,l1580,trivial⟩
private theorem l1582 : Nat.Prime 5627781460382581660549 := certify 5627781460382581660549 2 73 [2,2,3,6529,71830569515272651] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1576,l1581,trivial⟩
private theorem l1583 : Nat.Prime 15461371399826565165632997668489412606977 := certify 15461371399826565165632997668489412606977 3 134 [2,2,2,2,2,2,2,2,2,2,7,5113,74961280861,5627781460382581660549] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l1571,l1575,l1582,trivial⟩
private theorem l1584 : Nat.Prime 1217533 := certify 1217533 2 21 [2,2,3,241,421] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l707,l405,trivial⟩
private theorem l1585 : Nat.Prime 304383251 := certify 304383251 2 29 [2,5,5,5,1217533] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l2,l1584,trivial⟩
private theorem l1586 : Nat.Prime 1583401671703 := certify 1583401671703 3 41 [2,3,3,17,17,304383251] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l15,l15,l1585,trivial⟩
private theorem l1587 : Nat.Prime 31776109 := certify 31776109 2 25 [2,2,3,7,7,13,4157] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l4,l25,l379,trivial⟩
private theorem l1588 : Nat.Prime 23333 := certify 23333 2 15 [2,2,19,307] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l37,l293,trivial⟩
private theorem l1589 : Nat.Prime 3631 := certify 3631 15 12 [2,3,5,11,11] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l7,l7,trivial⟩
private theorem l1590 : Nat.Prime 406673 := certify 406673 3 19 [2,2,2,2,7,3631] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l1589,trivial⟩
private theorem l1591 : Nat.Prime 10224605913187 := certify 10224605913187 3 44 [2,3,7,17,23,1531,406673] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l15,l22,l708,l1590,trivial⟩
private theorem l1592 : Nat.Prime 92088301692143416607 := certify 92088301692143416607 5 67 [2,193,23333,10224605913187] (by decide +kernel) ⟨Nat.prime_two,l64,l1588,l1591,trivial⟩
private theorem l1593 : Nat.Prime 437684622258570218725678600088563 := certify 437684622258570218725678600088563 2 109 [2,3,97,257,31776109,92088301692143416607] (by decide +kernel) ⟨Nat.prime_two,l1,l207,l30,l1587,l1592,trivial⟩
private theorem l1594 : Nat.Prime 2315435687195310102540835124759715274097 := certify 2315435687195310102540835124759715274097 3 131 [2,2,2,2,211,1567,437684622258570218725678600088563] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l42,l1285,l1593,trivial⟩
private theorem l1595 : Nat.Prime 2203 := certify 2203 5 12 [2,3,367] (by decide +kernel) ⟨Nat.prime_two,l1,l640,trivial⟩
private theorem l1596 : Nat.Prime 154211 := certify 154211 2 18 [2,5,7,2203] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l1595,trivial⟩
private theorem l1597 : Nat.Prime 308423 := certify 308423 5 19 [2,154211] (by decide +kernel) ⟨Nat.prime_two,l1596,trivial⟩
private theorem l1598 : Nat.Prime 3554883499 := certify 3554883499 2 32 [2,3,17,113,308423] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l12,l1597,trivial⟩
private theorem l1599 : Nat.Prime 5630935462417 := certify 5630935462417 5 43 [2,2,2,2,3,3,11,3554883499] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l7,l1598,trivial⟩
private theorem l1600 : Nat.Prime 61717 := certify 61717 2 16 [2,2,3,37,139] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l38,l31,trivial⟩
private theorem l1601 : Nat.Prime 995173 := certify 995173 2 20 [2,2,3,127,653] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l5,l1481,trivial⟩
private theorem l1602 : Nat.Prime 3980693 := certify 3980693 2 22 [2,2,995173] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1601,trivial⟩
private theorem l1603 : Nat.Prime 198769 := certify 198769 19 18 [2,2,2,2,3,41,101] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l35,l124,trivial⟩
private theorem l1604 : Nat.Prime 219043439 := certify 219043439 19 28 [2,19,29,198769] (by decide +kernel) ⟨Nat.prime_two,l37,l44,l1603,trivial⟩
private theorem l1605 : Nat.Prime 463057830047 := certify 463057830047 5 39 [2,7,151,219043439] (by decide +kernel) ⟨Nat.prime_two,l4,l36,l1604,trivial⟩
private theorem l1606 : Nat.Prime 99223 := certify 99223 3 17 [2,3,23,719] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l11,trivial⟩
private theorem l1607 : Nat.Prime 49789 := certify 49789 6 16 [2,2,3,3,3,461] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l313,trivial⟩
private theorem l1608 : Nat.Prime 1692827 := certify 1692827 2 21 [2,17,49789] (by decide +kernel) ⟨Nat.prime_two,l15,l1607,trivial⟩
private theorem l1609 : Nat.Prime 1343738987369 := certify 1343738987369 3 41 [2,2,2,99223,1692827] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1606,l1608,trivial⟩
private theorem l1610 : Nat.Prime 1300739339773193 := certify 1300739339773193 3 51 [2,2,2,11,11,1343738987369] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l7,l1609,trivial⟩
private theorem l1611 : Nat.Prime 26043639059973025060160881793568287472977 := certify 26043639059973025060160881793568287472977 3 135 [2,2,2,2,11,61717,3980693,463057830047,1300739339773193] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l1600,l1602,l1605,l1610,trivial⟩
private theorem l1612 : Nat.Prime 8388901 := certify 8388901 2 24 [2,2,3,3,3,5,5,13,239] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,l2,l25,l214,trivial⟩
private theorem l1613 : Nat.Prime 7433 := certify 7433 3 13 [2,2,2,929] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l940,trivial⟩
private theorem l1614 : Nat.Prime 1314917 := certify 1314917 2 21 [2,2,17,61,317] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l3,l111,trivial⟩
private theorem l1615 : Nat.Prime 117285336733 := certify 117285336733 6 37 [2,2,3,7433,1314917] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1613,l1614,trivial⟩
private theorem l1616 : Nat.Prime 17592800509951 := certify 17592800509951 12 45 [2,3,5,5,117285336733] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l1615,trivial⟩
private theorem l1617 : Nat.Prime 26177 := certify 26177 3 15 [2,2,2,2,2,2,409] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l710,trivial⟩
private theorem l1618 : Nat.Prime 13245563 := certify 13245563 5 24 [2,11,23,26177] (by decide +kernel) ⟨Nat.prime_two,l7,l22,l1617,trivial⟩
private theorem l1619 : Nat.Prime 180669479321 := certify 180669479321 6 38 [2,2,2,5,11,31,13245563] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l7,l63,l1618,trivial⟩
private theorem l1620 : Nat.Prime 4697406462347 := certify 4697406462347 2 43 [2,13,180669479321] (by decide +kernel) ⟨Nat.prime_two,l25,l1619,trivial⟩
private theorem l1621 : Nat.Prime 5477 := certify 5477 2 13 [2,2,37,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l38,l38,trivial⟩
private theorem l1622 : Nat.Prime 5231 := certify 5231 7 13 [2,5,523] (by decide +kernel) ⟨Nat.prime_two,l2,l1108,trivial⟩
private theorem l1623 : Nat.Prime 10463 := certify 10463 5 14 [2,5231] (by decide +kernel) ⟨Nat.prime_two,l1622,trivial⟩
private theorem l1624 : Nat.Prime 1846711 := certify 1846711 6 21 [2,3,3,5,17,17,71] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l15,l15,l51,trivial⟩
private theorem l1625 : Nat.Prime 917767 := certify 917767 3 20 [2,3,3,67,761] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l49,l1132,trivial⟩
private theorem l1626 : Nat.Prime 3671069 := certify 3671069 2 22 [2,2,917767] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1625,trivial⟩
private theorem l1627 : Nat.Prime 377913699580713587916825121 := certify 377913699580713587916825121 7 89 [2,2,2,2,2,3,5,83,173,773,10463,1846711,3671069] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l99,l94,l369,l1623,l1624,l1626,trivial⟩
private theorem l1628 : Nat.Prime 524649275026513898405994145331639 := certify 524649275026513898405994145331639 7 109 [2,653,1063,377913699580713587916825121] (by decide +kernel) ⟨Nat.prime_two,l1481,l1421,l1627,trivial⟩
private theorem l1629 : Nat.Prime 391348267570778942124811039968793031474177 := certify 391348267570778942124811039968793031474177 3 139 [2,2,2,2,2,2,2,2,2,2,7,19,5477,524649275026513898405994145331639] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l37,l1621,l1628,trivial⟩
private theorem l1630 : Nat.Prime 110051 := certify 110051 2 17 [2,5,5,31,71] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l63,l51,trivial⟩
private theorem l1631 : Nat.Prime 344353 := certify 344353 10 19 [2,2,2,2,2,3,17,211] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l15,l42,trivial⟩
private theorem l1632 : Nat.Prime 454756704037 := certify 454756704037 2 39 [2,2,3,110051,344353] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1630,l1631,trivial⟩
private theorem l1633 : Nat.Prime 4651 := certify 4651 3 13 [2,3,5,5,31] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l2,l63,trivial⟩
private theorem l1634 : Nat.Prime 13523 := certify 13523 2 14 [2,6761] (by decide +kernel) ⟨Nat.prime_two,l1017,trivial⟩
private theorem l1635 : Nat.Prime 170195149939 := certify 170195149939 2 38 [2,3,11,41,4651,13523] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l35,l1633,l1634,trivial⟩
private theorem l1636 : Nat.Prime 6599 := certify 6599 13 13 [2,3299] (by decide +kernel) ⟨Nat.prime_two,l796,trivial⟩
private theorem l1637 : Nat.Prime 92387 := certify 92387 2 17 [2,7,6599] (by decide +kernel) ⟨Nat.prime_two,l4,l1636,trivial⟩
private theorem l1638 : Nat.Prime 13472869565279 := certify 13472869565279 13 44 [2,17,113,37957,92387] (by decide +kernel) ⟨Nat.prime_two,l15,l12,l1542,l1637,trivial⟩
private theorem l1639 : Nat.Prime 22817 := certify 22817 3 15 [2,2,2,2,2,23,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l63,trivial⟩
private theorem l1640 : Nat.Prime 410621 := certify 410621 2 19 [2,2,5,7,7,419] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l4,l4,l70,trivial⟩
private theorem l1641 : Nat.Prime 83291648883731 := certify 83291648883731 13 47 [2,5,7,127,22817,410621] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l5,l1639,l1640,trivial⟩
private theorem l1642 : Nat.Prime 3055826743899288139462490775643635473777 := certify 3055826743899288139462490775643635473777 3 132 [2,2,2,2,170195149939,13472869565279,83291648883731] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1635,l1638,l1641,trivial⟩
private theorem l1643 : Nat.Prime 21713 := certify 21713 3 15 [2,2,2,2,23,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l126,trivial⟩
private theorem l1644 : Nat.Prime 1737041 := certify 1737041 3 21 [2,2,2,2,5,21713] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l1643,trivial⟩
private theorem l1645 : Nat.Prime 187600429 := certify 187600429 6 28 [2,2,3,3,3,1737041] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1644,trivial⟩
private theorem l1646 : Nat.Prime 11174982354673 := certify 11174982354673 10 44 [2,2,2,2,3,17,73,187600429] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l15,l87,l1645,trivial⟩
private theorem l1647 : Nat.Prime 18397 := certify 18397 6 15 [2,2,3,3,7,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l87,trivial⟩
private theorem l1648 : Nat.Prime 73589 := certify 73589 2 17 [2,2,18397] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1647,trivial⟩
private theorem l1649 : Nat.Prime 85429 := certify 85429 6 17 [2,2,3,3,3,7,113] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l4,l12,trivial⟩
private theorem l1650 : Nat.Prime 2339 := certify 2339 2 12 [2,7,167] (by decide +kernel) ⟨Nat.prime_two,l4,l157,trivial⟩
private theorem l1651 : Nat.Prime 3414941 := certify 3414941 2 22 [2,2,5,73,2339] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l87,l1650,trivial⟩
private theorem l1652 : Nat.Prime 2011 := certify 2011 3 11 [2,3,5,67] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l49,trivial⟩
private theorem l1653 : Nat.Prime 5815813 := certify 5815813 5 23 [2,2,3,241,2011] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l707,l1652,trivial⟩
private theorem l1654 : Nat.Prime 20247341 := certify 20247341 2 25 [2,2,5,17,17,31,113] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l15,l15,l63,l12,trivial⟩
private theorem l1655 : Nat.Prime 2066759 := certify 2066759 7 21 [2,17,89,683] (by decide +kernel) ⟨Nat.prime_two,l15,l8,l139,trivial⟩
private theorem l1656 : Nat.Prime 24801109 := certify 24801109 13 25 [2,2,3,2066759] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1655,trivial⟩
private theorem l1657 : Nat.Prime 39892635444140391930298466309 := certify 39892635444140391930298466309 2 96 [2,2,3414941,5815813,20247341,24801109] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1651,l1653,l1654,l1656,trivial⟩
private theorem l1658 : Nat.Prime 1641172544469531774272900336776339362135377 := certify 1641172544469531774272900336776339362135377 3 141 [2,2,2,2,409,73589,85429,39892635444140391930298466309] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l710,l1648,l1649,l1657,trivial⟩
private theorem l1659 : Nat.Prime 2097383 := certify 2097383 5 22 [2,7,37,4049] (by decide +kernel) ⟨Nat.prime_two,l4,l38,l959,trivial⟩
private theorem l1660 : Nat.Prime 5167 := certify 5167 6 13 [2,3,3,7,41] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l35,trivial⟩
private theorem l1661 : Nat.Prime 79489129 := certify 79489129 7 27 [2,2,2,3,641,5167] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l252,l1660,trivial⟩
private theorem l1662 : Nat.Prime 8797061906431 := certify 8797061906431 12 44 [2,3,5,7,17,31,79489129] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l15,l63,l1661,trivial⟩
private theorem l1663 : Nat.Prime 8741 := certify 8741 2 14 [2,2,5,19,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l37,l22,trivial⟩
private theorem l1664 : Nat.Prime 17483 := certify 17483 2 15 [2,8741] (by decide +kernel) ⟨Nat.prime_two,l1663,trivial⟩
private theorem l1665 : Nat.Prime 874151 := certify 874151 11 20 [2,5,5,17483] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l1664,trivial⟩
private theorem l1666 : Nat.Prime 3307 := certify 3307 2 12 [2,3,19,29] (by decide +kernel) ⟨Nat.prime_two,l1,l37,l44,trivial⟩
private theorem l1667 : Nat.Prime 19843 := certify 19843 19 15 [2,3,3307] (by decide +kernel) ⟨Nat.prime_two,l1,l1666,trivial⟩
private theorem l1668 : Nat.Prime 1031837 := certify 1031837 2 20 [2,2,13,19843] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l1667,trivial⟩
private theorem l1669 : Nat.Prime 5411888072323 := certify 5411888072323 2 43 [2,3,874151,1031837] (by decide +kernel) ⟨Nat.prime_two,l1,l1665,l1668,trivial⟩
private theorem l1670 : Nat.Prime 1279 := certify 1279 3 11 [2,3,3,71] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l51,trivial⟩
private theorem l1671 : Nat.Prime 107509 := certify 107509 6 17 [2,2,3,17,17,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l15,l15,l63,trivial⟩
private theorem l1672 : Nat.Prime 1232483177 := certify 1232483177 3 31 [2,2,2,1433,107509] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l436,l1671,trivial⟩
private theorem l1673 : Nat.Prime 149899 := certify 149899 2 18 [2,3,7,43,83] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l16,l99,trivial⟩
private theorem l1674 : Nat.Prime 2207712473 := certify 2207712473 3 32 [2,2,2,7,263,149899] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l431,l1673,trivial⟩
private theorem l1675 : Nat.Prime 3889 := certify 3889 11 12 [2,2,2,2,3,3,3,3,3] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l1,trivial⟩
private theorem l1676 : Nat.Prime 93337 := certify 93337 5 17 [2,2,2,3,3889] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1675,trivial⟩
private theorem l1677 : Nat.Prime 2767 := certify 2767 3 12 [2,3,461] (by decide +kernel) ⟨Nat.prime_two,l1,l313,trivial⟩
private theorem l1678 : Nat.Prime 6541189 := certify 6541189 2 23 [2,2,3,197,2767] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l203,l1677,trivial⟩
private theorem l1679 : Nat.Prime 510212743 := certify 510212743 5 29 [2,3,13,6541189] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l1678,trivial⟩
private theorem l1680 : Nat.Prime 49621839318713423 := certify 49621839318713423 5 56 [2,521,93337,510212743] (by decide +kernel) ⟨Nat.prime_two,l27,l1676,l1679,trivial⟩
private theorem l1681 : Nat.Prime 8311219045624057345525277781597983668304897 := certify 8311219045624057345525277781597983668304897 3 143 [2,2,2,2,2,2,2,2,2,2,47,1279,1232483177,2207712473,49621839318713423] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l77,l1670,l1672,l1674,l1680,trivial⟩
private theorem l1682 : Nat.Prime 49811 := certify 49811 6 16 [2,5,17,293] (by decide +kernel) ⟨Nat.prime_two,l2,l15,l88,trivial⟩
private theorem l1683 : Nat.Prime 99623 := certify 99623 5 17 [2,49811] (by decide +kernel) ⟨Nat.prime_two,l1682,trivial⟩
private theorem l1684 : Nat.Prime 144851843 := certify 144851843 2 28 [2,727,99623] (by decide +kernel) ⟨Nat.prime_two,l873,l1683,trivial⟩
private theorem l1685 : Nat.Prime 869111059 := certify 869111059 2 30 [2,3,144851843] (by decide +kernel) ⟨Nat.prime_two,l1,l1684,trivial⟩
private theorem l1686 : Nat.Prime 1437509691587 := certify 1437509691587 2 41 [2,827,869111059] (by decide +kernel) ⟨Nat.prime_two,l650,l1685,trivial⟩
private theorem l1687 : Nat.Prime 3467 := certify 3467 2 12 [2,1733] (by decide +kernel) ⟨Nat.prime_two,l1440,trivial⟩
private theorem l1688 : Nat.Prime 13933 := certify 13933 2 14 [2,2,3,3,3,3,43] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l1,l16,trivial⟩
private theorem l1689 : Nat.Prime 9335111 := certify 9335111 7 24 [2,5,67,13933] (by decide +kernel) ⟨Nat.prime_two,l2,l49,l1688,trivial⟩
private theorem l1690 : Nat.Prime 6347875481 := certify 6347875481 3 33 [2,2,2,5,17,9335111] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l15,l1689,trivial⟩
private theorem l1691 : Nat.Prime 431655532709 := certify 431655532709 2 39 [2,2,17,6347875481] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l15,l1690,trivial⟩
private theorem l1692 : Nat.Prime 20719465570033 := certify 20719465570033 7 45 [2,2,2,2,3,431655532709] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1691,trivial⟩
private theorem l1693 : Nat.Prime 26053 := certify 26053 2 15 [2,2,3,13,167] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,l157,trivial⟩
private theorem l1694 : Nat.Prime 26209319 := certify 26209319 11 25 [2,503,26053] (by decide +kernel) ⟨Nat.prime_two,l381,l1693,trivial⟩
private theorem l1695 : Nat.Prime 42180661 := certify 42180661 2 26 [2,2,3,3,5,89,2633] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l8,l909,trivial⟩
private theorem l1696 : Nat.Prime 15477369596918027 := certify 15477369596918027 2 54 [2,7,26209319,42180661] (by decide +kernel) ⟨Nat.prime_two,l4,l1694,l1695,trivial⟩
private theorem l1697 : Nat.Prime 4208606340793949901841 := certify 4208606340793949901841 7 72 [2,2,2,2,3,5,11,103,15477369596918027] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l7,l145,l1696,trivial⟩
private theorem l1698 : Nat.Prime 488553413983253778925497605437852358172017 := certify 488553413983253778925497605437852358172017 3 139 [2,2,2,2,101,3467,20719465570033,4208606340793949901841] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l124,l1687,l1692,l1697,trivial⟩
private theorem l1699 : Nat.Prime 274301 := certify 274301 3 19 [2,2,5,5,13,211] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l25,l42,trivial⟩
private theorem l1700 : Nat.Prime 5486021 := certify 5486021 3 23 [2,2,5,274301] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l1699,trivial⟩
private theorem l1701 : Nat.Prime 10972043 := certify 10972043 2 24 [2,5486021] (by decide +kernel) ⟨Nat.prime_two,l1700,trivial⟩
private theorem l1702 : Nat.Prime 4478590455827 := certify 4478590455827 2 43 [2,409,499,10972043] (by decide +kernel) ⟨Nat.prime_two,l710,l1271,l1701,trivial⟩
private theorem l1703 : Nat.Prime 1097 := certify 1097 3 11 [2,2,2,137] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l371,trivial⟩
private theorem l1704 : Nat.Prime 25702711 := certify 25702711 6 25 [2,3,5,11,71,1097] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l7,l51,l1703,trivial⟩
private theorem l1705 : Nat.Prime 24179 := certify 24179 2 15 [2,7,11,157] (by decide +kernel) ⟨Nat.prime_two,l4,l7,l400,trivial⟩
private theorem l1706 : Nat.Prime 6141467 := certify 6141467 2 23 [2,127,24179] (by decide +kernel) ⟨Nat.prime_two,l5,l1705,trivial⟩
private theorem l1707 : Nat.Prime 8343791 := certify 8343791 11 23 [2,5,7,13,53,173] (by decide +kernel) ⟨Nat.prime_two,l2,l4,l25,l26,l94,trivial⟩
private theorem l1708 : Nat.Prime 204972468325589 := certify 204972468325589 2 48 [2,2,6141467,8343791] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1706,l1707,trivial⟩
private theorem l1709 : Nat.Prime 212038763 := certify 212038763 2 28 [2,13,43,89,2131] (by decide +kernel) ⟨Nat.prime_two,l25,l16,l8,l965,trivial⟩
private theorem l1710 : Nat.Prime 50034410490929379719 := certify 50034410490929379719 7 66 [2,7,127,317,499,839,212038763] (by decide +kernel) ⟨Nat.prime_two,l4,l5,l111,l1271,l71,l1709,trivial⟩
private theorem l1711 : Nat.Prime 4217579076184530585490375935052762671201617 := certify 4217579076184530585490375935052762671201617 3 142 [2,2,2,2,25702711,204972468325589,50034410490929379719] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1704,l1708,l1710,trivial⟩
private theorem l1712 : Nat.Prime 524413 := certify 524413 5 20 [2,2,3,3,7,2081] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l470,trivial⟩
private theorem l1713 : Nat.Prime 1877 := certify 1877 2 11 [2,2,7,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l49,trivial⟩
private theorem l1714 : Nat.Prime 15017 := certify 15017 3 14 [2,2,2,1877] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1713,trivial⟩
private theorem l1715 : Nat.Prime 4399095087103 := certify 4399095087103 3 43 [2,3,29,79,101,211,15017] (by decide +kernel) ⟨Nat.prime_two,l1,l44,l110,l124,l42,l1714,trivial⟩
private theorem l1716 : Nat.Prime 25147 := certify 25147 2 15 [2,3,3,11,127] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l7,l5,trivial⟩
private theorem l1717 : Nat.Prime 2871887989 := certify 2871887989 6 32 [2,2,3,31,307,25147] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l63,l293,l1716,trivial⟩
private theorem l1718 : Nat.Prime 482477182153 := certify 482477182153 5 39 [2,2,2,3,7,2871887989] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l1717,trivial⟩
private theorem l1719 : Nat.Prime 1929908728613 := certify 1929908728613 2 41 [2,2,482477182153] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1718,trivial⟩
private theorem l1720 : Nat.Prime 110629 := certify 110629 11 17 [2,2,3,3,7,439] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l292,trivial⟩
private theorem l1721 : Nat.Prime 29648573 := certify 29648573 2 25 [2,2,67,110629] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l49,l1720,trivial⟩
private theorem l1722 : Nat.Prime 128621 := certify 128621 2 17 [2,2,5,59,109] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l126,l115,trivial⟩
private theorem l1723 : Nat.Prime 105061234189 := certify 105061234189 2 37 [2,2,3,43,1583,128621] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l16,l1013,l1722,trivial⟩
private theorem l1724 : Nat.Prime 1537038166543217238713 := certify 1537038166543217238713 5 71 [2,2,2,7,43,109,139,401,105061234189] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l16,l115,l31,l772,l1723,trivial⟩
private theorem l1725 : Nat.Prime 1120728713910806063668892021659 := certify 1120728713910806063668892021659 10 100 [2,3,3,7,11,179,2939,1537038166543217238713] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l7,l9,l812,l1724,trivial⟩
private theorem l1726 : Nat.Prime 16910663191068244568639802457945495527095297 := certify 16910663191068244568639802457945495527095297 3 144 [2,2,2,2,2,2,2,2,2,2,7,71,29648573,1120728713910806063668892021659] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l51,l1721,l1725,trivial⟩
private theorem l1727 : Nat.Prime 2441 := certify 2441 6 12 [2,2,2,5,61] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l3,trivial⟩
private theorem l1728 : Nat.Prime 4984053329 := certify 4984053329 3 33 [2,2,2,2,37,2441,3449] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l38,l1727,l287,trivial⟩
private theorem l1729 : Nat.Prime 1564992745307 := certify 1564992745307 2 41 [2,157,4984053329] (by decide +kernel) ⟨Nat.prime_two,l400,l1728,trivial⟩
private theorem l1730 : Nat.Prime 2677 := certify 2677 2 12 [2,2,3,223] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l308,trivial⟩
private theorem l1731 : Nat.Prime 1254839 := certify 1254839 11 21 [2,13,17,17,167] (by decide +kernel) ⟨Nat.prime_two,l25,l15,l15,l157,trivial⟩
private theorem l1732 : Nat.Prime 5984749 := certify 5984749 14 23 [2,2,3,3,7,11,17,127] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l4,l7,l15,l5,trivial⟩
private theorem l1733 : Nat.Prime 442517 := certify 442517 2 19 [2,2,110629] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1720,trivial⟩
private theorem l1734 : Nat.Prime 1652363 := certify 1652363 2 21 [2,29,31,919] (by decide +kernel) ⟨Nat.prime_two,l44,l63,l276,trivial⟩
private theorem l1735 : Nat.Prime 383 := certify 383 5 9 [2,191] (by decide +kernel) ⟨Nat.prime_two,l1280,trivial⟩
private theorem l1736 : Nat.Prime 881 := certify 881 3 10 [2,2,2,2,5,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l7,trivial⟩
private theorem l1737 : Nat.Prime 7423307 := certify 7423307 2 23 [2,11,383,881] (by decide +kernel) ⟨Nat.prime_two,l7,l1735,l1736,trivial⟩
private theorem l1738 : Nat.Prime 434233004742252639761 := certify 434233004742252639761 3 69 [2,2,2,2,5,442517,1652363,7423307] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l1733,l1734,l1737,trivial⟩
private theorem l1739 : Nat.Prime 579048774868285550401341900174679008241111 := certify 579048774868285550401341900174679008241111 6 139 [2,3,3,5,11,67,2677,1254839,5984749,434233004742252639761] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l7,l49,l1730,l1731,l1732,l1738,trivial⟩
private theorem l1740 : Nat.Prime 9264780397892568806421470402794864131857777 := certify 9264780397892568806421470402794864131857777 3 143 [2,2,2,2,579048774868285550401341900174679008241111] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1739,trivial⟩
private theorem l1741 : Nat.Prime 4507 := certify 4507 2 13 [2,3,751] (by decide +kernel) ⟨Nat.prime_two,l1,l846,trivial⟩
private theorem l1742 : Nat.Prime 430860187 := certify 430860187 2 29 [2,3,3,47,113,4507] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l77,l12,l1741,trivial⟩
private theorem l1743 : Nat.Prime 12165768240133 := certify 12165768240133 5 44 [2,2,3,13,181,430860187] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,l33,l1742,trivial⟩
private theorem l1744 : Nat.Prime 11887 := certify 11887 3 14 [2,3,7,283] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l198,trivial⟩
private theorem l1745 : Nat.Prime 312509231 := certify 312509231 22 29 [2,5,11,239,11887] (by decide +kernel) ⟨Nat.prime_two,l2,l7,l214,l1744,trivial⟩
private theorem l1746 : Nat.Prime 625018463 := certify 625018463 5 30 [2,312509231] (by decide +kernel) ⟨Nat.prime_two,l1745,trivial⟩
private theorem l1747 : Nat.Prime 15739 := certify 15739 2 14 [2,3,43,61] (by decide +kernel) ⟨Nat.prime_two,l1,l16,l3,trivial⟩
private theorem l1748 : Nat.Prime 2293 := certify 2293 2 12 [2,2,3,191] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1280,trivial⟩
private theorem l1749 : Nat.Prime 9173 := certify 9173 2 14 [2,2,2293] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1748,trivial⟩
private theorem l1750 : Nat.Prime 385267 := certify 385267 2 19 [2,3,7,9173] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l1749,trivial⟩
private theorem l1751 : Nat.Prime 72764607757 := certify 72764607757 2 37 [2,2,3,15739,385267] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1747,l1750,trivial⟩
private theorem l1752 : Nat.Prime 122557 := certify 122557 5 17 [2,2,3,7,1459] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l686,trivial⟩
private theorem l1753 : Nat.Prime 4663 := certify 4663 3 13 [2,3,3,7,37] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l38,trivial⟩
private theorem l1754 : Nat.Prime 587539 := certify 587539 10 20 [2,3,3,7,4663] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l1753,trivial⟩
private theorem l1755 : Nat.Prime 2683 := certify 2683 2 12 [2,3,3,149] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l245,trivial⟩
private theorem l1756 : Nat.Prime 6133339 := certify 6133339 3 23 [2,3,3,127,2683] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l5,l1755,trivial⟩
private theorem l1757 : Nat.Prime 24533357 := certify 24533357 2 25 [2,2,6133339] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1756,trivial⟩
private theorem l1758 : Nat.Prime 93058746872058889 := certify 93058746872058889 7 57 [2,2,2,3,269,587539,24533357] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l50,l1754,l1757,trivial⟩
private theorem l1759 : Nat.Prime 68430005042393527555039 := certify 68430005042393527555039 3 76 [2,3,122557,93058746872058889] (by decide +kernel) ⟨Nat.prime_two,l1,l1752,l1758,trivial⟩
private theorem l1760 : Nat.Prime 684300050423935275550391 := certify 684300050423935275550391 13 80 [2,5,68430005042393527555039] (by decide +kernel) ⟨Nat.prime_two,l2,l1759,trivial⟩
private theorem l1761 : Nat.Prime 497942956770705591759239150134488418398223697 := certify 497942956770705591759239150134488418398223697 3 149 [2,2,2,2,625018463,72764607757,684300050423935275550391] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1746,l1751,l1760,trivial⟩
private theorem l1762 : Nat.Prime 32803 := certify 32803 5 16 [2,3,7,11,71] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l7,l51,trivial⟩
private theorem l1763 : Nat.Prime 131213 := certify 131213 2 18 [2,2,32803] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1762,trivial⟩
private theorem l1764 : Nat.Prime 19489 := certify 19489 19 15 [2,2,2,2,2,3,7,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l44,trivial⟩
private theorem l1765 : Nat.Prime 25931 := certify 25931 2 15 [2,5,2593] (by decide +kernel) ⟨Nat.prime_two,l2,l1186,trivial⟩
private theorem l1766 : Nat.Prime 6275303 := certify 6275303 10 23 [2,11,11,25931] (by decide +kernel) ⟨Nat.prime_two,l7,l7,l1765,trivial⟩
private theorem l1767 : Nat.Prime 2201388843007 := certify 2201388843007 3 42 [2,3,3,19489,6275303] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1764,l1766,trivial⟩
private theorem l1768 : Nat.Prime 4003 := certify 4003 2 12 [2,3,23,29] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l44,trivial⟩
private theorem l1769 : Nat.Prime 573477787 := certify 573477787 2 30 [2,3,3,3,7,379,4003] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l4,l803,l1768,trivial⟩
private theorem l1770 : Nat.Prime 3072693982747 := certify 3072693982747 2 42 [2,3,19,47,573477787] (by decide +kernel) ⟨Nat.prime_two,l1,l37,l77,l1769,trivial⟩
private theorem l1771 : Nat.Prime 5107 := certify 5107 2 13 [2,3,23,37] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l38,trivial⟩
private theorem l1772 : Nat.Prime 27539 := certify 27539 2 15 [2,7,7,281] (by decide +kernel) ⟨Nat.prime_two,l4,l4,l76,trivial⟩
private theorem l1773 : Nat.Prime 8511915333307 := certify 8511915333307 2 43 [2,3,7,11,131,5107,27539] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l7,l89,l1771,l1772,trivial⟩
private theorem l1774 : Nat.Prime 561786411998263 := certify 561786411998263 3 49 [2,3,11,8511915333307] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l1773,trivial⟩
private theorem l1775 : Nat.Prime 119363 := certify 119363 2 17 [2,37,1613] (by decide +kernel) ⟨Nat.prime_two,l38,l442,trivial⟩
private theorem l1776 : Nat.Prime 3041 := certify 3041 3 12 [2,2,2,2,2,5,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l37,trivial⟩
private theorem l1777 : Nat.Prime 99041 := certify 99041 6 17 [2,2,2,2,2,5,619] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l318,trivial⟩
private theorem l1778 : Nat.Prime 198083 := certify 198083 2 18 [2,99041] (by decide +kernel) ⟨Nat.prime_two,l1777,trivial⟩
private theorem l1779 : Nat.Prime 33469292179 := certify 33469292179 7 35 [2,3,3,3,3,7,149,198083] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l4,l245,l1778,trivial⟩
private theorem l1780 : Nat.Prime 313889882420389477 := certify 313889882420389477 5 59 [2,2,3,257,3041,33469292179] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l30,l1776,l1779,trivial⟩
private theorem l1781 : Nat.Prime 74933676070689898286303 := certify 74933676070689898286303 5 76 [2,119363,313889882420389477] (by decide +kernel) ⟨Nat.prime_two,l1775,l1780,trivial⟩
private theorem l1782 : Nat.Prime 685876150385583973918928104917430719962807297 := certify 685876150385583973918928104917430719962807297 3 149 [2,2,2,2,2,2,2,2,2,2,7,2273,561786411998263,74933676070689898286303] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l103,l1774,l1781,trivial⟩
private theorem l1783 : Nat.Prime 134921 := certify 134921 3 18 [2,2,2,5,3373] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l364,trivial⟩
private theorem l1784 : Nat.Prime 16460363 := certify 16460363 2 24 [2,61,134921] (by decide +kernel) ⟨Nat.prime_two,l3,l1783,trivial⟩
private theorem l1785 : Nat.Prime 1382670493 := certify 1382670493 5 31 [2,2,3,7,16460363] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l1784,trivial⟩
private theorem l1786 : Nat.Prime 4372004098867 := certify 4372004098867 2 42 [2,3,17,31,1382670493] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l63,l1785,trivial⟩
private theorem l1787 : Nat.Prime 2179153 := certify 2179153 5 22 [2,2,2,2,3,3,37,409] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l38,l710,trivial⟩
private theorem l1788 : Nat.Prime 13007 := certify 13007 5 14 [2,7,929] (by decide +kernel) ⟨Nat.prime_two,l4,l940,trivial⟩
private theorem l1789 : Nat.Prime 11003 := certify 11003 2 14 [2,5501] (by decide +kernel) ⟨Nat.prime_two,l1358,trivial⟩
private theorem l1790 : Nat.Prime 154043 := certify 154043 2 18 [2,7,11003] (by decide +kernel) ⟨Nat.prime_two,l4,l1789,trivial⟩
private theorem l1791 : Nat.Prime 34197547 := certify 34197547 3 26 [2,3,37,154043] (by decide +kernel) ⟨Nat.prime_two,l1,l38,l1790,trivial⟩
private theorem l1792 : Nat.Prime 947439961855771 := certify 947439961855771 3 50 [2,3,5,71,13007,34197547] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l51,l1788,l1791,trivial⟩
private theorem l1793 : Nat.Prime 13381 := certify 13381 10 14 [2,2,3,5,223] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l308,trivial⟩
private theorem l1794 : Nat.Prime 631 := certify 631 3 10 [2,3,3,5,7] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l4,trivial⟩
private theorem l1795 : Nat.Prime 9851 := certify 9851 2 14 [2,5,5,197] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l203,trivial⟩
private theorem l1796 : Nat.Prime 118213 := certify 118213 2 17 [2,2,3,9851] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1795,trivial⟩
private theorem l1797 : Nat.Prime 709279 := certify 709279 3 20 [2,3,118213] (by decide +kernel) ⟨Nat.prime_two,l1,l1796,trivial⟩
private theorem l1798 : Nat.Prime 1790220197 := certify 1790220197 2 31 [2,2,631,709279] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1794,l1797,trivial⟩
private theorem l1799 : Nat.Prime 22278090904133011 := certify 22278090904133011 2 55 [2,3,5,31,13381,1790220197] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l63,l1793,l1798,trivial⟩
private theorem l1800 : Nat.Prime 33180572096511391679180627075879870887 := certify 33180572096511391679180627075879870887 5 125 [2,3,127,2063,947439961855771,22278090904133011] (by decide +kernel) ⟨Nat.prime_two,l1,l5,l744,l1792,l1799,trivial⟩
private theorem l1801 : Nat.Prime 1156888691613265419389784016548557572528299377 := certify 1156888691613265419389784016548557572528299377 3 150 [2,2,2,2,2179153,33180572096511391679180627075879870887] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1787,l1800,trivial⟩
private theorem l1802 : Nat.Prime 32839 := certify 32839 6 16 [2,3,13,421] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l405,trivial⟩
private theorem l1803 : Nat.Prime 557 := certify 557 2 10 [2,2,139] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l31,trivial⟩
private theorem l1804 : Nat.Prime 3343 := certify 3343 5 12 [2,3,557] (by decide +kernel) ⟨Nat.prime_two,l1,l1803,trivial⟩
private theorem l1805 : Nat.Prime 4225799 := certify 4225799 7 23 [2,127,127,131] (by decide +kernel) ⟨Nat.prime_two,l5,l5,l89,trivial⟩
private theorem l1806 : Nat.Prime 1101893992447 := certify 1101893992447 3 41 [2,3,13,3343,4225799] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l1804,l1805,trivial⟩
private theorem l1807 : Nat.Prime 3169 := certify 3169 7 12 [2,2,2,2,2,3,3,11] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l7,trivial⟩
private theorem l1808 : Nat.Prime 4690121 := certify 4690121 13 23 [2,2,2,5,37,3169] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l38,l1807,trivial⟩
private theorem l1809 : Nat.Prime 39350115191 := certify 39350115191 7 36 [2,5,839,4690121] (by decide +kernel) ⟨Nat.prime_two,l2,l71,l1808,trivial⟩
private theorem l1810 : Nat.Prime 4564613362157 := certify 4564613362157 2 43 [2,2,29,39350115191] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l44,l1809,trivial⟩
private theorem l1811 : Nat.Prime 857 := certify 857 3 10 [2,2,2,107] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l112,trivial⟩
private theorem l1812 : Nat.Prime 354799 := certify 354799 3 19 [2,3,3,23,857] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l22,l1811,trivial⟩
private theorem l1813 : Nat.Prime 20563 := certify 20563 3 15 [2,3,23,149] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l245,trivial⟩
private theorem l1814 : Nat.Prime 12666809 := certify 12666809 3 24 [2,2,2,7,11,20563] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l7,l1813,trivial⟩
private theorem l1815 : Nat.Prime 25333619 := certify 25333619 2 25 [2,12666809] (by decide +kernel) ⟨Nat.prime_two,l1814,trivial⟩
private theorem l1816 : Nat.Prime 304003429 := certify 304003429 10 29 [2,2,3,25333619] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1815,trivial⟩
private theorem l1817 : Nat.Prime 10627 := certify 10627 5 14 [2,3,7,11,23] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l7,l22,trivial⟩
private theorem l1818 : Nat.Prime 3401941 := certify 3401941 6 22 [2,2,3,5,31,31,59] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l63,l63,l126,trivial⟩
private theorem l1819 : Nat.Prime 16145611987 := certify 16145611987 5 34 [2,3,7,113,3401941] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l12,l1818,trivial⟩
private theorem l1820 : Nat.Prime 1356231406909 := certify 1356231406909 2 41 [2,2,3,7,16145611987] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l1819,trivial⟩
private theorem l1821 : Nat.Prime 81373884414541 := certify 81373884414541 2 47 [2,2,3,5,1356231406909] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l1820,trivial⟩
private theorem l1822 : Nat.Prime 976486612974493 := certify 976486612974493 2 50 [2,2,3,81373884414541] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1821,trivial⟩
private theorem l1823 : Nat.Prime 24474548923526892475664611 := certify 24474548923526892475664611 2 85 [2,3,5,7,11,1021,10627,976486612974493] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l7,l1295,l1817,l1822,trivial⟩
private theorem l1824 : Nat.Prime 24217820665944072967321122387559085065068215297 := certify 24217820665944072967321122387559085065068215297 3 155 [2,2,2,2,2,2,2,2,2,2,17,17,31,354799,304003429,24474548923526892475664611] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l15,l15,l63,l1812,l1816,l1823,trivial⟩
private theorem l1825 : Nat.Prime 159811 := certify 159811 11 18 [2,3,5,7,761] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l1132,trivial⟩
private theorem l1826 : Nat.Prime 248026673 := certify 248026673 3 28 [2,2,2,2,97,159811] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l207,l1825,trivial⟩
private theorem l1827 : Nat.Prime 20886822186677 := certify 20886822186677 2 45 [2,2,37,569,248026673] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l38,l322,l1826,trivial⟩
private theorem l1828 : Nat.Prime 7836139 := certify 7836139 10 23 [2,3,3,419,1039] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l70,l179,trivial⟩
private theorem l1829 : Nat.Prime 10612759 := certify 10612759 3 24 [2,3,13,359,379] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l10,l803,trivial⟩
private theorem l1830 : Nat.Prime 5985596077 := certify 5985596077 2 33 [2,2,3,47,10612759] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l77,l1829,trivial⟩
private theorem l1831 : Nat.Prime 1012068527083469 := certify 1012068527083469 2 50 [2,2,41,1031,5985596077] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l35,l722,l1830,trivial⟩
private theorem l1832 : Nat.Prime 907063 := certify 907063 3 20 [2,3,13,29,401] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l44,l772,trivial⟩
private theorem l1833 : Nat.Prime 359196949 := certify 359196949 10 29 [2,2,3,3,11,907063] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l7,l1832,trivial⟩
private theorem l1834 : Nat.Prime 3244985237267 := certify 3244985237267 2 42 [2,4517,359196949] (by decide +kernel) ⟨Nat.prime_two,l637,l1833,trivial⟩
private theorem l1835 : Nat.Prime 49278345813136663 := certify 49278345813136663 5 56 [2,3,2531,3244985237267] (by decide +kernel) ⟨Nat.prime_two,l1,l1074,l1834,trivial⟩
private theorem l1836 : Nat.Prime 68782956520906486254472592817639522031409 := certify 68782956520906486254472592817639522031409 3 136 [2,2,2,2,11,7836139,1012068527083469,49278345813136663] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l1828,l1831,l1835,trivial⟩
private theorem l1837 : Nat.Prime 422469321060624976590090951331882273246324088177 := certify 422469321060624976590090951331882273246324088177 3 159 [2,2,2,2,53,7243,68782956520906486254472592817639522031409] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l26,l1328,l1836,trivial⟩
private theorem l1838 : Nat.Prime 8273 := certify 8273 3 14 [2,2,2,2,11,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l77,trivial⟩
private theorem l1839 : Nat.Prime 709057 := certify 709057 5 20 [2,2,2,2,2,2,3,3,1231] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l997,trivial⟩
private theorem l1840 : Nat.Prime 638151301 := certify 638151301 6 30 [2,2,3,3,5,5,709057] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l1839,trivial⟩
private theorem l1841 : Nat.Prime 555191631871 := certify 555191631871 3 40 [2,3,5,29,638151301] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l44,l1840,trivial⟩
private theorem l1842 : Nat.Prime 1723 := certify 1723 3 11 [2,3,7,41] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l35,trivial⟩
private theorem l1843 : Nat.Prime 72367 := certify 72367 3 17 [2,3,7,1723] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l1842,trivial⟩
private theorem l1844 : Nat.Prime 289469 := certify 289469 2 19 [2,2,72367] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1843,trivial⟩
private theorem l1845 : Nat.Prime 24315397 := certify 24315397 5 25 [2,2,3,7,289469] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l4,l1844,trivial⟩
private theorem l1846 : Nat.Prime 3885503179013 := certify 3885503179013 2 42 [2,2,7,13,439,24315397] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l25,l292,l1845,trivial⟩
private theorem l1847 : Nat.Prime 1553 := certify 1553 3 11 [2,2,2,2,97] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l207,trivial⟩
private theorem l1848 : Nat.Prime 9319 := certify 9319 3 14 [2,3,1553] (by decide +kernel) ⟨Nat.prime_two,l1,l1847,trivial⟩
private theorem l1849 : Nat.Prime 3217 := certify 3217 5 12 [2,2,2,2,3,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l49,trivial⟩
private theorem l1850 : Nat.Prime 1499123 := certify 1499123 2 21 [2,233,3217] (by decide +kernel) ⟨Nat.prime_two,l45,l1849,trivial⟩
private theorem l1851 : Nat.Prime 4941109409 := certify 4941109409 3 33 [2,2,2,2,2,103,1499123] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l145,l1850,trivial⟩
private theorem l1852 : Nat.Prime 290300059997569 := certify 290300059997569 7 49 [2,2,2,2,2,2,2,3,3,3,17,4941109409] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l15,l1851,trivial⟩
private theorem l1853 : Nat.Prime 96661 := certify 96661 7 17 [2,2,3,3,3,5,179] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,l9,trivial⟩
private theorem l1854 : Nat.Prime 11119 := certify 11119 3 14 [2,3,17,109] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l115,trivial⟩
private theorem l1855 : Nat.Prime 533713 := certify 533713 5 20 [2,2,2,2,3,11119] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1854,trivial⟩
private theorem l1856 : Nat.Prime 5417143 := certify 5417143 3 23 [2,3,29,163,191] (by decide +kernel) ⟨Nat.prime_two,l1,l44,l209,l1280,trivial⟩
private theorem l1857 : Nat.Prime 27946624859139889901 := certify 27946624859139889901 3 65 [2,2,5,5,96661,533713,5417143] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l1853,l1855,l1856,trivial⟩
private theorem l1858 : Nat.Prime 101350335422161232238489769 := certify 101350335422161232238489769 14 87 [2,2,2,3,3,11,19,241,27946624859139889901] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l7,l37,l707,l1857,trivial⟩
private theorem l1859 : Nat.Prime 280764105503964360480843636023889333055054806017 := certify 280764105503964360480843636023889333055054806017 3 158 [2,2,2,2,2,2,2,2,2,2,9319,290300059997569,101350335422161232238489769] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1848,l1852,l1858,trivial⟩
private theorem l1860 : Nat.Prime 1657 := certify 1657 11 11 [2,2,2,3,3,23] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l22,trivial⟩
private theorem l1861 : Nat.Prime 55873055743 := certify 55873055743 3 36 [2,3,7,619,1297,1657] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l318,l481,l1860,trivial⟩
private theorem l1862 : Nat.Prime 4581590570927 := certify 4581590570927 5 43 [2,41,55873055743] (by decide +kernel) ⟨Nat.prime_two,l35,l1861,trivial⟩
private theorem l1863 : Nat.Prime 7303973 := certify 7303973 2 23 [2,2,13,23,31,197] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l22,l63,l203,trivial⟩
private theorem l1864 : Nat.Prime 16693 := certify 16693 2 15 [2,2,3,13,107] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l25,l112,trivial⟩
private theorem l1865 : Nat.Prime 153304739383 := certify 153304739383 3 38 [2,3,17,179,503,16693] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l9,l381,l1864,trivial⟩
private theorem l1866 : Nat.Prime 7537 := certify 7537 7 13 [2,2,2,2,3,157] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l400,trivial⟩
private theorem l1867 : Nat.Prime 9439 := certify 9439 22 14 [2,3,11,11,13] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l7,l25,trivial⟩
private theorem l1868 : Nat.Prime 343838342245561 := certify 343838342245561 17 49 [2,2,2,3,5,47,587,9439,11003] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l77,l576,l1867,l1789,trivial⟩
private theorem l1869 : Nat.Prime 416732070801619933 := certify 416732070801619933 2 59 [2,2,3,101,343838342245561] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l124,l1868,trivial⟩
private theorem l1870 : Nat.Prime 3103218702220227721800749 := certify 3103218702220227721800749 2 82 [2,2,13,19,7537,416732070801619933] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l37,l1866,l1869,trivial⟩
private theorem l1871 : Nat.Prime 20327454158730627928983214716463710712019707351 := certify 20327454158730627928983214716463710712019707351 3 154 [2,3,3,5,5,13,7303973,153304739383,3103218702220227721800749] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l2,l25,l1863,l1865,l1870,trivial⟩
private theorem l1872 : Nat.Prime 325239266539690046863731435463419371392315317617 := certify 325239266539690046863731435463419371392315317617 3 158 [2,2,2,2,20327454158730627928983214716463710712019707351] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1871,trivial⟩
private theorem l1873 : Nat.Prime 2053 := certify 2053 2 12 [2,2,3,3,3,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l37,trivial⟩
private theorem l1874 : Nat.Prime 2590087 := certify 2590087 13 22 [2,3,17,67,379] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l49,l803,trivial⟩
private theorem l1875 : Nat.Prime 275548995583 := certify 275548995583 3 39 [2,3,7,17,149,2590087] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l15,l245,l1874,trivial⟩
private theorem l1876 : Nat.Prime 6841 := certify 6841 22 13 [2,2,2,3,3,5,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l37,trivial⟩
private theorem l1877 : Nat.Prime 7907 := certify 7907 2 13 [2,59,67] (by decide +kernel) ⟨Nat.prime_two,l126,l49,trivial⟩
private theorem l1878 : Nat.Prime 11101429 := certify 11101429 6 24 [2,2,3,3,3,13,7907] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l1,l25,l1877,trivial⟩
private theorem l1879 : Nat.Prime 7138818324167 := certify 7138818324167 5 43 [2,47,6841,11101429] (by decide +kernel) ⟨Nat.prime_two,l77,l1876,l1878,trivial⟩
private theorem l1880 : Nat.Prime 21893 := certify 21893 2 15 [2,2,13,421] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l25,l405,trivial⟩
private theorem l1881 : Nat.Prime 98929 := certify 98929 11 17 [2,2,2,2,3,3,3,229] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l138,trivial⟩
private theorem l1882 : Nat.Prime 1088953 := certify 1088953 5 21 [2,2,2,3,17,17,157] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l15,l15,l400,trivial⟩
private theorem l1883 : Nat.Prime 359354491 := certify 359354491 2 29 [2,3,5,11,1088953] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l7,l1882,trivial⟩
private theorem l1884 : Nat.Prime 739 := certify 739 3 10 [2,3,3,41] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l35,trivial⟩
private theorem l1885 : Nat.Prime 877 := certify 877 2 10 [2,2,3,73] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l87,trivial⟩
private theorem l1886 : Nat.Prime 14033 := certify 14033 3 14 [2,2,2,2,877] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1885,trivial⟩
private theorem l1887 : Nat.Prime 20656577 := certify 20656577 5 25 [2,2,2,2,2,2,23,14033] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l1886,trivial⟩
private theorem l1888 : Nat.Prime 1609 := certify 1609 7 11 [2,2,2,3,67] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l49,trivial⟩
private theorem l1889 : Nat.Prime 8803 := certify 8803 2 14 [2,3,3,3,163] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l209,trivial⟩
private theorem l1890 : Nat.Prime 897907 := certify 897907 2 20 [2,3,17,8803] (by decide +kernel) ⟨Nat.prime_two,l1,l15,l1889,trivial⟩
private theorem l1891 : Nat.Prime 5387443 := certify 5387443 2 23 [2,3,897907] (by decide +kernel) ⟨Nat.prime_two,l1,l1890,trivial⟩
private theorem l1892 : Nat.Prime 32324659 := certify 32324659 2 25 [2,3,5387443] (by decide +kernel) ⟨Nat.prime_two,l1,l1891,trivial⟩
private theorem l1893 : Nat.Prime 96115175459689 := certify 96115175459689 19 47 [2,2,2,3,7,11,1609,32324659] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l7,l1888,l1892,trivial⟩
private theorem l1894 : Nat.Prime 19026887904032363514722441657 := certify 19026887904032363514722441657 3 94 [2,2,2,739,1621,20656577,96115175459689] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1884,l490,l1887,l1893,trivial⟩
private theorem l1895 : Nat.Prime 15164206477120860561855572211147882580828960193537 := certify 15164206477120860561855572211147882580828960193537 3 164 [2,2,2,2,2,2,2,2,2,2,21893,98929,359354491,19026887904032363514722441657] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1880,l1881,l1883,l1894,trivial⟩
private theorem l1896 : Nat.Prime 4093 := certify 4093 2 12 [2,2,3,11,31] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l7,l63,trivial⟩
private theorem l1897 : Nat.Prime 49117 := certify 49117 2 16 [2,2,3,4093] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1896,trivial⟩
private theorem l1898 : Nat.Prime 151771531 := certify 151771531 3 28 [2,3,5,103,49117] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l145,l1897,trivial⟩
private theorem l1899 : Nat.Prime 3539615645983 := certify 3539615645983 5 42 [2,3,13,13,23,151771531] (by decide +kernel) ⟨Nat.prime_two,l1,l25,l25,l22,l1898,trivial⟩
private theorem l1900 : Nat.Prime 743 := certify 743 5 10 [2,7,53] (by decide +kernel) ⟨Nat.prime_two,l4,l26,trivial⟩
private theorem l1901 : Nat.Prime 1487 := certify 1487 5 11 [2,743] (by decide +kernel) ⟨Nat.prime_two,l1900,trivial⟩
private theorem l1902 : Nat.Prime 108677 := certify 108677 2 17 [2,2,101,269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l124,l50,trivial⟩
private theorem l1903 : Nat.Prime 652063 := certify 652063 3 20 [2,3,108677] (by decide +kernel) ⟨Nat.prime_two,l1,l1902,trivial⟩
private theorem l1904 : Nat.Prime 2309 := certify 2309 2 12 [2,2,577] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l102,trivial⟩
private theorem l1905 : Nat.Prime 521538449 := certify 521538449 3 29 [2,2,2,2,19,743,2309] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l1900,l1904,trivial⟩
private theorem l1906 : Nat.Prime 10093 := certify 10093 2 14 [2,2,3,29,29] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l44,l44,trivial⟩
private theorem l1907 : Nat.Prime 4165821001 := certify 4165821001 14 32 [2,2,2,3,3,5,5,5,11,29,1451] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l2,l2,l7,l44,l240,trivial⟩
private theorem l1908 : Nat.Prime 5615526709349 := certify 5615526709349 2 43 [2,2,337,4165821001] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l57,l1907,trivial⟩
private theorem l1909 : Nat.Prime 35344125108642607 := certify 35344125108642607 3 55 [2,3,1049,5615526709349] (by decide +kernel) ⟨Nat.prime_two,l1,l355,l1908,trivial⟩
private theorem l1910 : Nat.Prime 20271439802805654258860527 := certify 20271439802805654258860527 5 85 [2,3,3,7,11,41,10093,35344125108642607] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l4,l7,l35,l1906,l1909,trivial⟩
private theorem l1911 : Nat.Prime 3106008323913994190122845570804980621842066070897 := certify 3106008323913994190122845570804980621842066070897 3 162 [2,2,2,2,29,653,1487,652063,521538449,20271439802805654258860527] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l44,l1481,l1901,l1903,l1905,l1910,trivial⟩
private theorem l1912 : Nat.Prime 7321 := certify 7321 7 13 [2,2,2,3,5,61] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l3,trivial⟩
private theorem l1913 : Nat.Prime 863879 := certify 863879 7 20 [2,59,7321] (by decide +kernel) ⟨Nat.prime_two,l126,l1912,trivial⟩
private theorem l1914 : Nat.Prime 8775282883 := certify 8775282883 2 34 [2,3,1693,863879] (by decide +kernel) ⟨Nat.prime_two,l1,l751,l1913,trivial⟩
private theorem l1915 : Nat.Prime 368561881087 := certify 368561881087 5 39 [2,3,7,8775282883] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l1914,trivial⟩
private theorem l1916 : Nat.Prime 4033849 := certify 4033849 22 22 [2,2,2,3,7,13,1847] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l25,l382,trivial⟩
private theorem l1917 : Nat.Prime 121015471 := certify 121015471 3 27 [2,3,5,4033849] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l1916,trivial⟩
private theorem l1918 : Nat.Prime 1916643029699 := certify 1916643029699 2 41 [2,7919,121015471] (by decide +kernel) ⟨Nat.prime_two,l1322,l1917,trivial⟩
private theorem l1919 : Nat.Prime 45999432712777 := certify 45999432712777 5 46 [2,2,2,3,1916643029699] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1918,trivial⟩
private theorem l1920 : Nat.Prime 43579 := certify 43579 2 16 [2,3,3,3,3,269] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l50,trivial⟩
private theorem l1921 : Nat.Prime 3167 := certify 3167 5 12 [2,1583] (by decide +kernel) ⟨Nat.prime_two,l1013,trivial⟩
private theorem l1922 : Nat.Prime 158351 := certify 158351 13 18 [2,5,5,3167] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l1921,trivial⟩
private theorem l1923 : Nat.Prime 316703 := certify 316703 5 19 [2,158351] (by decide +kernel) ⟨Nat.prime_two,l1922,trivial⟩
private theorem l1924 : Nat.Prime 17539 := certify 17539 3 15 [2,3,37,79] (by decide +kernel) ⟨Nat.prime_two,l1,l38,l110,trivial⟩
private theorem l1925 : Nat.Prime 1009 := certify 1009 11 10 [2,2,2,2,3,3,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l4,trivial⟩
private theorem l1926 : Nat.Prime 140897 := certify 140897 5 18 [2,2,2,2,2,7,17,37] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l15,l38,trivial⟩
private theorem l1927 : Nat.Prime 1127177 := certify 1127177 3 21 [2,2,2,140897] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1926,trivial⟩
private theorem l1928 : Nat.Prime 2274643187 := certify 2274643187 2 32 [2,1009,1127177] (by decide +kernel) ⟨Nat.prime_two,l1925,l1927,trivial⟩
private theorem l1929 : Nat.Prime 1755378541698893 := certify 1755378541698893 2 51 [2,2,11,17539,2274643187] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l1924,l1928,trivial⟩
private theorem l1930 : Nat.Prime 13049 := certify 13049 3 14 [2,2,2,7,233] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l45,trivial⟩
private theorem l1931 : Nat.Prime 26099 := certify 26099 2 15 [2,13049] (by decide +kernel) ⟨Nat.prime_two,l1930,trivial⟩
private theorem l1932 : Nat.Prime 113159 := certify 113159 7 17 [2,29,1951] (by decide +kernel) ⟨Nat.prime_two,l44,l969,trivial⟩
private theorem l1933 : Nat.Prime 7864247 := certify 7864247 5 23 [2,13,13,53,439] (by decide +kernel) ⟨Nat.prime_two,l25,l25,l26,l292,trivial⟩
private theorem l1934 : Nat.Prime 38787035241016375091 := certify 38787035241016375091 10 66 [2,5,167,26099,113159,7864247] (by decide +kernel) ⟨Nat.prime_two,l2,l157,l1931,l1932,l1933,trivial⟩
private theorem l1935 : Nat.Prime 10073768444260344841075208275090521444371162517339137 := certify 10073768444260344841075208275090521444371162517339137 3 173 [2,2,2,2,2,2,2,2,2,2,19,19,29,43579,316703,1755378541698893,38787035241016375091] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l37,l44,l1920,l1923,l1929,l1934,trivial⟩
private theorem l1936 : Nat.Prime 223063 := certify 223063 3 18 [2,3,7,47,113] (by decide +kernel) ⟨Nat.prime_two,l1,l4,l77,l12,trivial⟩
private theorem l1937 : Nat.Prime 863825297407 := certify 863825297407 3 40 [2,3,157,4111,223063] (by decide +kernel) ⟨Nat.prime_two,l1,l400,l375,l1936,trivial⟩
private theorem l1938 : Nat.Prime 3851 := certify 3851 2 12 [2,5,5,7,11] (by decide +kernel) ⟨Nat.prime_two,l2,l2,l4,l7,trivial⟩
private theorem l1939 : Nat.Prime 37441 := certify 37441 17 16 [2,2,2,2,2,2,3,3,5,13] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l2,l25,trivial⟩
private theorem l1940 : Nat.Prime 17590605503 := certify 17590605503 5 35 [2,61,3851,37441] (by decide +kernel) ⟨Nat.prime_two,l3,l1938,l1939,trivial⟩
private theorem l1941 : Nat.Prime 35181211007 := certify 35181211007 5 36 [2,17590605503] (by decide +kernel) ⟨Nat.prime_two,l1940,trivial⟩
private theorem l1942 : Nat.Prime 14635383778913 := certify 14635383778913 3 44 [2,2,2,2,2,13,35181211007] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l1941,trivial⟩
private theorem l1943 : Nat.Prime 11903 := certify 11903 5 14 [2,11,541] (by decide +kernel) ⟨Nat.prime_two,l7,l517,trivial⟩
private theorem l1944 : Nat.Prime 5479 := certify 5479 3 13 [2,3,11,83] (by decide +kernel) ⟨Nat.prime_two,l1,l7,l99,trivial⟩
private theorem l1945 : Nat.Prime 1775692921 := certify 1775692921 13 31 [2,2,2,3,5,23,53,61,199] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l22,l26,l3,l268,trivial⟩
private theorem l1946 : Nat.Prime 49719401789 := certify 49719401789 2 36 [2,2,7,1775692921] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l1945,trivial⟩
private theorem l1947 : Nat.Prime 544825204803863 := certify 544825204803863 5 49 [2,5479,49719401789] (by decide +kernel) ⟨Nat.prime_two,l1944,l1946,trivial⟩
private theorem l1948 : Nat.Prime 21521 := certify 21521 3 15 [2,2,2,2,5,269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l50,trivial⟩
private theorem l1949 : Nat.Prime 172169 := certify 172169 3 18 [2,2,2,21521] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1948,trivial⟩
private theorem l1950 : Nat.Prime 28235717 := certify 28235717 2 25 [2,2,41,172169] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l35,l1949,trivial⟩
private theorem l1951 : Nat.Prime 1907 := certify 1907 2 11 [2,953] (by decide +kernel) ⟨Nat.prime_two,l878,trivial⟩
private theorem l1952 : Nat.Prime 11443 := certify 11443 2 14 [2,3,1907] (by decide +kernel) ⟨Nat.prime_two,l1,l1951,trivial⟩
private theorem l1953 : Nat.Prime 48893109191873 := certify 48893109191873 5 46 [2,2,2,2,2,2,11,47,263,491,11443] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l77,l431,l277,l1952,trivial⟩
private theorem l1954 : Nat.Prime 480425134048355005323469 := certify 480425134048355005323469 2 79 [2,2,3,29,28235717,48893109191873] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l44,l1950,l1953,trivial⟩
private theorem l1955 : Nat.Prime 16316057440963382184441709591399383399082691972955137 := certify 16316057440963382184441709591399383399082691972955137 3 174 [2,2,2,2,2,2,2,2,2,2,7,7,29,59,61,11903,544825204803863,480425134048355005323469] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l4,l44,l126,l3,l1943,l1947,l1954,trivial⟩
private theorem l1956 : Nat.Prime 2801 := certify 2801 3 12 [2,2,2,2,5,5,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l2,l2,l4,trivial⟩
private theorem l1957 : Nat.Prime 1377610760191 := certify 1377610760191 3 41 [2,3,5,7,7,17,2801,19681] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l4,l4,l15,l1956,l638,trivial⟩
private theorem l1958 : Nat.Prime 128119 := certify 128119 3 17 [2,3,131,163] (by decide +kernel) ⟨Nat.prime_two,l1,l89,l209,trivial⟩
private theorem l1959 : Nat.Prime 2558764994297 := certify 2558764994297 3 42 [2,2,2,7,379,941,128119] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l4,l803,l237,l1958,trivial⟩
private theorem l1960 : Nat.Prime 2083 := certify 2083 2 12 [2,3,347] (by decide +kernel) ⟨Nat.prime_two,l1,l95,trivial⟩
private theorem l1961 : Nat.Prime 10667 := certify 10667 2 14 [2,5333] (by decide +kernel) ⟨Nat.prime_two,l814,trivial⟩
private theorem l1962 : Nat.Prime 81953 := certify 81953 3 17 [2,2,2,2,2,13,197] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l25,l203,trivial⟩
private theorem l1963 : Nat.Prime 9549739 := certify 9549739 2 24 [2,3,3,3,3,11,23,233] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l7,l22,l45,trivial⟩
private theorem l1964 : Nat.Prime 22460986129 := certify 22460986129 11 35 [2,2,2,2,3,7,7,9549739] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l4,l4,l1963,trivial⟩
private theorem l1965 : Nat.Prime 5641 := certify 5641 14 13 [2,2,2,3,5,47] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l77,trivial⟩
private theorem l1966 : Nat.Prime 8609 := certify 8609 3 14 [2,2,2,2,2,269] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l50,trivial⟩
private theorem l1967 : Nat.Prime 12721 := certify 12721 13 14 [2,2,2,2,3,5,53] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l2,l26,trivial⟩
private theorem l1968 : Nat.Prime 279863 := certify 279863 5 19 [2,11,12721] (by decide +kernel) ⟨Nat.prime_two,l7,l1967,trivial⟩
private theorem l1969 : Nat.Prime 4703731 := certify 4703731 2 23 [2,3,5,17,23,401] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l15,l22,l772,trivial⟩
private theorem l1970 : Nat.Prime 14064343041761638066541 := certify 14064343041761638066541 2 74 [2,2,5,11,5641,8609,279863,4703731] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l7,l1965,l1966,l1968,l1969,trivial⟩
private theorem l1971 : Nat.Prime 7979722319991933101416230738925553246796295596276737 := certify 7979722319991933101416230738925553246796295596276737 3 173 [2,2,2,2,2,2,2,2,2,2,19,23,31,2083,10667,81953,22460986129,14064343041761638066541] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l37,l22,l63,l1960,l1961,l1962,l1964,l1970,trivial⟩
private theorem l1972 : Nat.Prime 6421 := certify 6421 6 13 [2,2,3,5,107] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l2,l112,trivial⟩
private theorem l1973 : Nat.Prime 565049 := certify 565049 3 20 [2,2,2,11,6421] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l7,l1972,trivial⟩
private theorem l1974 : Nat.Prime 1130099 := certify 1130099 2 21 [2,565049] (by decide +kernel) ⟨Nat.prime_two,l1973,trivial⟩
private theorem l1975 : Nat.Prime 2282775117823 := certify 2282775117823 3 42 [2,3,3,3,3,37,337,1130099] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l1,l1,l38,l57,l1974,trivial⟩
private theorem l1976 : Nat.Prime 21817 := certify 21817 7 15 [2,2,2,3,3,3,101] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l124,trivial⟩
private theorem l1977 : Nat.Prime 26737 := certify 26737 10 15 [2,2,2,2,3,557] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1803,trivial⟩
private theorem l1978 : Nat.Prime 8308826161477 := certify 8308826161477 5 43 [2,2,3,1187,21817,26737] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l529,l1976,l1977,trivial⟩
private theorem l1979 : Nat.Prime 1019 := certify 1019 2 10 [2,509] (by decide +kernel) ⟨Nat.prime_two,l6,trivial⟩
private theorem l1980 : Nat.Prime 2039 := certify 2039 7 11 [2,1019] (by decide +kernel) ⟨Nat.prime_two,l1979,trivial⟩
private theorem l1981 : Nat.Prime 4079 := certify 4079 11 12 [2,2039] (by decide +kernel) ⟨Nat.prime_two,l1980,trivial⟩
private theorem l1982 : Nat.Prime 15121 := certify 15121 11 14 [2,2,2,2,3,3,3,5,7] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1,l1,l2,l4,trivial⟩
private theorem l1983 : Nat.Prime 1901 := certify 1901 2 11 [2,2,5,5,19] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l2,l37,trivial⟩
private theorem l1984 : Nat.Prime 39511 := certify 39511 3 16 [2,3,3,5,439] (by decide +kernel) ⟨Nat.prime_two,l1,l1,l2,l292,trivial⟩
private theorem l1985 : Nat.Prime 603989 := certify 603989 2 20 [2,2,7,11,37,53] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l4,l7,l38,l26,trivial⟩
private theorem l1986 : Nat.Prime 222267953 := certify 222267953 3 28 [2,2,2,2,23,603989] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l22,l1985,trivial⟩
private theorem l1987 : Nat.Prime 141236631574570458181 := certify 141236631574570458181 2 67 [2,2,3,3,5,47,1901,39511,222267953] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l1,l1,l2,l77,l1983,l1984,l1986,trivial⟩
private theorem l1988 : Nat.Prime 1727291 := certify 1727291 2 21 [2,5,19,9091] (by decide +kernel) ⟨Nat.prime_two,l2,l37,l323,trivial⟩
private theorem l1989 : Nat.Prime 82785603049 := certify 82785603049 11 37 [2,2,2,3,1997,1727291] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,l1,l1272,l1988,trivial⟩
private theorem l1990 : Nat.Prime 2483568091471 := certify 2483568091471 3 42 [2,3,5,82785603049] (by decide +kernel) ⟨Nat.prime_two,l1,l2,l1989,trivial⟩
private theorem l1991 : Nat.Prime 111353258949193757 := certify 111353258949193757 2 57 [2,2,11,1019,2483568091471] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l7,l1979,l1990,trivial⟩
private theorem l1992 : Nat.Prime 7545964945951064136863 := certify 7545964945951064136863 7 73 [2,31,1093,111353258949193757] (by decide +kernel) ⟨Nat.prime_two,l63,l459,l1991,trivial⟩
private theorem l1993 : Nat.Prime 150919298919021282737261 := certify 150919298919021282737261 2 77 [2,2,5,7545964945951064136863] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l2,l1992,trivial⟩
private theorem l1994 : Nat.Prime 1346251827080624904023227295140688521074673868258016257 := certify 1346251827080624904023227295140688521074673868258016257 3 180 [2,2,2,2,2,2,2,2,2,2,4079,15121,141236631574570458181,150919298919021282737261] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,Nat.prime_two,l1981,l1982,l1987,l1993,trivial⟩
private theorem l1995 : Nat.Prime 536103797 := certify 536103797 2 29 [2,2,79,419,4049] (by decide +kernel) ⟨Nat.prime_two,Nat.prime_two,l110,l70,l959,trivial⟩
private theorem l1996 : Nat.Prime 5252745003007 := certify 5252745003007 3 43 [2,3,23,71,536103797] (by decide +kernel) ⟨Nat.prime_two,l1,l22,l51,l1995,trivial⟩


def Sol (n : ℕ) := ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card

private lemma pc {p : ℕ} (h : p.Prime) (e : ℕ) : (p^e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow h]

private lemma count {p : ℕ} (h : p.Prime) : p.divisors.card = 2 := by
  simpa using pc h 1

private lemma scale {u z m : ℕ} (h : 0 < m) (hz : 0 < z)
    (hu : Nat.Coprime u m) (ha : Nat.Coprime z m) (hb : Nat.Coprime (u+z) m)
    (he : u.divisors.card + z.divisors.card = (u+z).divisors.card) : Sol (u*m) := by
  refine ⟨z*m,Nat.mul_pos hz h,?_⟩
  rw [← add_mul, hu.card_divisors_mul,ha.card_divisors_mul,hb.card_divisors_mul, ← add_mul, he]

theorem odd_case (a b m t h : ℕ) (hm : 0 < m) (hab : 2*b = a+1)
    (ht : t.Prime) (hh : h.Prime) (held : 1+h = 2^b*t)
    (oct : Nat.Coprime 2 t) (och : Nat.Coprime 2 h)
    (c : Nat.Coprime (2*t*h) m) : Sol (2^a*m) := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left] at c
  have E : 2^a+2^a*h=2^(a+b)*t := by
    rw [pow_add,mul_assoc,← held,mul_add _ 1,mul_one]
  apply scale (z:=2^a*h) hm (Nat.mul_pos (by positivity) hh.pos) (c.1.1.pow_left _)
    ((c.1.1.pow_left _).mul_left c.2)
  · rw [E]
    exact (c.1.1.pow_left _).mul_left c.1.2
  rw [E,(och.pow_left a).card_divisors_mul,(oct.pow_left (a+b)).card_divisors_mul,
    pc Nat.prime_two,pc Nat.prime_two,count ht,count hh]
  omega

def Hit (a z s : ℕ) := ∀ m : ℕ, 0 < m → Nat.Coprime 2 m → ¬Sol (2^a*m) →
    ∃ d : ℕ, d ∣ m ∧ d ∣ z ∧ s ≤ d

private theorem combine {a z s w r : ℕ} (u : Hit a z s) (v : Hit a w r)
    (hw : Nat.Coprime z w) : Hit a (z*w) (s*r) := by
  intro m hm ho hn
  obtain ⟨d,h,dz,hd⟩ := u m hm ho hn
  obtain ⟨e,k,ew,he⟩ := v m hm ho hn
  exact ⟨d*e,(Nat.Coprime.of_dvd dz ew hw).mul_dvd_of_dvd_of_dvd h k,
    Nat.mul_dvd_mul dz ew,Nat.mul_le_mul hd he⟩

private theorem two (a t h : ℕ) (ht : t.Prime) (hh : h.Prime)
    (c : 2*((a+1)/2)=a+1 ∧ 1+h=2^((a+1)/2)*t ∧ Nat.Coprime 2 t ∧
        Nat.Coprime 2 h ∧ t≤h) : Hit a (t*h) t := by
  intro m hm ho hn
  obtain ⟨h0,h1,h2,h3,h4⟩ := c
  by_cases u : t ∣ m
  · exact ⟨t,u,dvd_mul_right _ _,le_rfl⟩
  by_cases v : h ∣ m
  · exact ⟨h,v,dvd_mul_left _ _,h4⟩
  exact (hn (odd_case a _ m t h hm h0 ht hh h1 h2 h3
    ((ho.mul_left (ht.coprime_iff_not_dvd.mpr u)).mul_left
        (hh.coprime_iff_not_dvd.mpr v)))).elim

private theorem three (a t p q : ℕ) (ht : t.Prime) (hp : p.Prime) (hq : q.Prime)
    (c : 1+2^(2*(a+1))*t^2=p^4*q ∧ Nat.Coprime 2 t ∧ Nat.Coprime 2 p ∧
      Nat.Coprime 2 q ∧ Nat.Coprime p q ∧ p≤t ∧ p≤q) : Hit a (t*p*q) p := by
  intro m hm ho hn
  obtain ⟨he,h2,h3,h4,h5,h6,h7⟩ := c
  by_cases u : t ∣ m
  · exact ⟨t,u,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,h6⟩
  by_cases v : p ∣ m
  · exact ⟨p,v,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,le_rfl⟩
  by_cases w : q ∣ m
  · exact ⟨q,w,dvd_mul_left _ _,h7⟩
  exfalso
  apply hn
  let b := a+2*(a+1)
  have E : 2^a+2^b*t^2=2^a*(p^4*q) := by
    dsimp [b]
    rw [pow_add,mul_assoc,← he,mul_add _ 1,mul_one]
  apply scale (z:=2^b*t^2) hm (Nat.mul_pos (by positivity) (pow_pos ht.pos _)) (ho.pow_left _)
    ((ho.pow_left _).mul_left ((ht.coprime_iff_not_dvd.mpr u).pow_left _))
  · rw [E]
    exact (ho.pow_left _).mul_left (((hp.coprime_iff_not_dvd.mpr v).pow_left _).mul_left
      (hq.coprime_iff_not_dvd.mpr w))
  rw [E, ((h2.pow_left b).pow_right 2).card_divisors_mul,
    (((h3.pow_right 4).mul_right h4).pow_left a).card_divisors_mul,
    (h5.pow_left 4).card_divisors_mul,pc Nat.prime_two,pc Nat.prime_two,
    pc ht,pc hp,count hq]
  dsimp [b]
  omega

def Layer (a : ℕ) := ∀ m : ℕ, 0 < m → Nat.Coprime 2 m → 2^a*m < 2^64 → Sol (2^a*m)

private theorem close {a z s : ℕ} (u : Hit a z s) (w : 2^64 ≤ 2^a*s) : Layer a := by
  intro m hm ho h
  by_contra hn
  obtain ⟨d,hd,_,hs⟩ := u m hm ho hn
  exact h.not_ge (w.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.le_of_dvd hm hd))))

theorem zero : Layer 0 := by
  intro m hm ho _
  simp only [pow_zero,one_mul]
  refine ⟨m,hm,?_⟩
  rw [← two_mul m,ho.card_divisors_mul,count Nat.prime_two,two_mul]

private theorem cases {f : ℕ → Prop} (j : ℕ) (h : f j) (tail : ∀ i, j+1 ≤ i → i < 64 → f i) :
    ∀ i, j ≤ i → i < 64 → f i := by
  intro i hi hu
  rcases hi.eq_or_lt with rfl|e
  · exact h
  exact tail i e hu

private theorem L1 : Layer 1 := close
  (two 1 9223372036854776167 18446744073709552333 l20 l21 (by decide +kernel)) (by decide +kernel)

private theorem L2 : Layer 2 := close
  (combine (three 2 2777268377953 257 113157457079872577 l29 l30 l41 (by decide +kernel))
  (combine (three 2 809089861057 269 8001370336958897 l48 l50 l56 (by decide +kernel))
  (combine (three 2 236607370133 277 608579661897617 l62 l23 l69 (by decide +kernel))
  (combine (three 2 128619701767 281 169812513717857 l75 l76 l81 (by decide +kernel))
  (combine (three 2 432677718503 293 1625693070672977 l86 l88 l92 (by decide +kernel))
  (combine (three 2 1384260650593 313 12777278799349217 l98 l72 l106 (by decide +kernel))
  (combine (three 2 2210586469967 317 30971193405903857 l109 l111 l118 (by decide +kernel))
  (three 2 6893852608597 337 235822021729497857 l123 l57 l131 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L3 : Layer 3 := close
  (two 3 2305843009213695563 9223372036854782251 l137 l144 (by decide +kernel)) (by decide +kernel)

private theorem L4 : Layer 4 := close
  (combine (three 4 1317872377973 257 407675088575389697 l149 l30 l156 (by decide +kernel))
  (combine (three 4 1144717943813 269 256264128078184817 l160 l50 l165 (by decide +kernel))
  (combine (three 4 2002888796677 277 697741500687278417 l169 l23 l174 (by decide +kernel))
  (combine (three 4 850477612573 281 118795625622900257 l178 l76 l186 (by decide +kernel))
  (combine (three 4 5587037326847 293 4337031944670259217 l190 l88 l195 (by decide +kernel))
  (combine (three 4 3558970543343 313 1351361038241853857 l200 l72 l205 (by decide +kernel))
  (combine (three 4 3675907264427 317 1370225358811739057 l213 l111 l220 (by decide +kernel))
  (three 4 11255066594857 337 10057186209095563457 l222 l57 l229 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L5 : Layer 5 := close
  (two 5 576460752303425203 4611686018427401623 l235 l244 (by decide +kernel)) (by decide +kernel)

private theorem L6 : Layer 6 := close
  (combine (three 6 8920059773227 257 298829160768563854337 l249 l30 l256 (by decide +kernel))
  (combine (three 6 3447483507257 269 37189061070835064177 l260 l50 l267 (by decide +kernel))
  (combine (three 6 7728903197857 277 166240409071051341137 l271 l23 l275 (by decide +kernel))
  (combine (three 6 3654539809757 281 35096196575623391777 l279 l76 l285 (by decide +kernel))
  (combine (three 6 7817916092083 293 135872469162153845777 l291 l88 l301 (by decide +kernel))
  (combine (three 6 1920049896497 313 6293143268193643937 l306 l72 l312 (by decide +kernel))
  (combine (three 6 2148302566897 317 7488137063224528817 l316 l111 l321 (by decide +kernel))
  (three 6 10459007401547 337 138957271039997523137 l326 l57 l333 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L7 : Layer 7 := close
  (two 7 144115188075857057 2305843009213712911 l339 l343 (by decide +kernel)) (by decide +kernel)

private theorem L8 : Layer 8 := close
  (combine (three 8 1145446529467 257 78841897881265110017 l348 l30 l353 (by decide +kernel))
  (combine (three 8 1291481137697 269 83503934174948646257 l357 l50 l363 (by decide +kernel))
  (combine (three 8 8954349917717 277 3570170598676930739537 l367 l23 l374 (by decide +kernel))
  (combine (three 8 188834858123 281 1499266975794850337 l378 l76 l385 (by decide +kernel))
  (combine (three 8 505275431813 293 9080835413376721937 l389 l88 l395 (by decide +kernel))
  (combine (three 8 11160103474477 313 3401723532600516439457 l397 l72 l404 (by decide +kernel))
  (three 8 1454762574893 317 54939804905568669617 l410 l111 l417 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L9 : Layer 9 := close
  (two 9 36028797018964567 1152921504606866143 l422 l430 (by decide +kernel)) (by decide +kernel)

private theorem L10 : Layer 10 := close
  (combine (three 10 2042106944167 257 4009446063482727955457 l435 l30 l440 (by decide +kernel))
  (combine (three 10 3876882879803 269 12039713349402372758897 l445 l50 l451 (by decide +kernel))
  (combine (three 10 3979914805127 277 11284657425581246233937 l455 l23 l463 (by decide +kernel))
  (combine (three 10 537307490563 281 194213947292092066337 l468 l76 l475 (by decide +kernel))
  (combine (three 10 198176853263 293 22350913593864053777 l478 l88 l486 (by decide +kernel))
  (combine (three 10 7471413768347 313 24394287123033756954017 l489 l72 l497 (by decide +kernel))
  (three 10 21753539541047 317 196554376735977829502897 l502 l111 l510 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L11 : Layer 11 := close
  (two 11 9007199254741937 576460752303483967 l515 l522 (by decide +kernel)) (by decide +kernel)

private theorem L12 : Layer 12 := close
  (combine (three 12 5026774218677 257 388710392439352978963457 l524 l30 l533 (by decide +kernel))
  (combine (three 12 2055944329007 269 54174319972641575165297 l539 l50 l546 (by decide +kernel))
  (combine (three 12 1237831453223 277 17465613236685974256977 l549 l23 l558 (by decide +kernel))
  (combine (three 12 1285657828267 281 17791206673747610561057 l560 l76 l567 (by decide +kernel))
  (combine (three 12 928830030517 293 7855645964563385902097 l571 l88 l579 (by decide +kernel))
  (combine (three 12 296193229723 313 613412740226954194337 l583 l72 l590 (by decide +kernel))
  (three 12 18541933517333 317 2284824660454468007694257 l594 l111 l604 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L13 : Layer 13 := close
  (two 13 2251799813685523 288230376151746943 l610 l614 (by decide +kernel)) (by decide +kernel)

private theorem L14 : Layer 14 := close
  (combine (three 14 4223659886587 257 4390816167670420572077057 l622 l30 l631 (by decide +kernel))
  (combine (three 14 55441350157 269 630316021171932781937 l635 l50 l643 (by decide +kernel))
  (combine (three 14 118846081027 277 2576027674450002427217 l649 l23 l656 (by decide +kernel))
  (combine (three 14 11897312294213 281 24376554115125559925533217 l659 l76 l666 (by decide +kernel))
  (combine (three 14 2437593395033 293 865669103392948112286737 l668 l88 l674 (by decide +kernel))
  (combine (three 14 25012528059383 313 69990274598154659593088417 l681 l72 l685 (by decide +kernel))
  (three 14 2754723593047 317 806898444423340506156977 l689 l111 l694 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L15 : Layer 15 := close
  (two 15 562949953423049 144115188076300543 l698 l704 (by decide +kernel)) (by decide +kernel)

private theorem L16 : Layer 16 := close
  (combine (three 16 228136213057 257 204963163548690342870017 l706 l30 l714 (by decide +kernel))
  (combine (three 16 2546830640323 269 21281922865852178875440497 l718 l50 l725 (by decide +kernel))
  (combine (three 16 2441499210103 277 17394580223100523798052177 l728 l23 l736 (by decide +kernel))
  (combine (three 16 8459428142153 281 197186230245579294690896417 l741 l76 l750 (by decide +kernel))
  (combine (three 16 313700514067 293 229392826114984675599377 l754 l88 l760 (by decide +kernel))
  (three 16 8050343463793 313 116003561188673301601480097 l763 l72 l771 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L17 : Layer 17 := close
  (two 17 140737488356329 72057594038440447 l778 l784 (by decide +kernel)) (by decide +kernel)

private theorem L18 : Layer 18 := close
  (combine (three 18 6561924162653 257 2713124702891232887529143297 l788 l30 l795 (by decide +kernel))
  (combine (three 18 4252514087153 269 949340999157661484156607857 l798 l50 l807 (by decide +kernel))
  (combine (three 18 2678302781177 277 334919245024280002814786897 l811 l23 l819 (by decide +kernel))
  (combine (three 18 2818459735453 281 350217807895864094664026657 l823 l76 l831 (by decide +kernel))
  (combine (three 18 1996480849477 293 148661890486693097828213777 l834 l88 l843 (by decide +kernel))
  (three 18 1962196759903 313 110267516562728620303478177 l848 l72 l855 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L19 : Layer 19 := close
  (two 19 35184372090713 36028797020890111 l860 l864 (by decide +kernel)) (by decide +kernel)

private theorem L20 : Layer 20 := close
  (combine (three 20 306271375783 257 94567115729117966888467457 l866 l30 l872 (by decide +kernel))
  (combine (three 20 1163529093217 269 1137117103479534049485544817 l875 l50 l882 (by decide +kernel))
  (combine (three 20 367849548943 277 101083715631901315052846417 l885 l23 l893 (by decide +kernel))
  (combine (three 20 1326540176083 281 1241295993715678187225475617 l895 l76 l902 (by decide +kernel))
  (combine (three 20 357648193247 293 76331080022807037076792337 l905 l88 l913 (by decide +kernel))
  (three 20 944051144383 313 408388509093258621223071137 l917 l72 l923 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L21 : Layer 21 := close
  (two 21 8796093022879 18014398510856191 l927 l935 (by decide +kernel)) (by decide +kernel)

private theorem L22 : Layer 22 := close
  (combine (three 22 4906913195453 257 388386439171211569354391550977 l939 l30 l949 (by decide +kernel))
  (combine (three 22 7269313634617 269 710162105269986185591516454257 l952 l50 l963 (by decide +kernel))
  (combine (three 22 6693141735457 277 535452274761926614404172856657 l968 l23 l977 (by decide +kernel))
  (combine (three 22 3487580233 281 137278629845728509684257 l981 l76 l989 (by decide +kernel))
  (combine (three 22 1670187580427 293 26634209958960536521815843857 l994 l88 l1001 (by decide +kernel))
  (three 22 17738501184617 313 2306939966322408689763420892577 l1007 l72 l1016 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L23 : Layer 23 := close
  (two 23 2199023255579 9007199254851583 l1020 l1025 (by decide +kernel)) (by decide +kernel)

private theorem L24 : Layer 24 := close
  (combine (three 24 2970625841663 257 2277525243333863367939898080257 l1032 l30 l1043 (by decide +kernel))
  (combine (three 24 2168663618207 269 1011288458196159659408150125937 l1046 l50 l1059 (by decide +kernel))
  (combine (three 24 959445526643 277 176044050151739034806746332497 l1061 l23 l1069 (by decide +kernel))
  (combine (three 24 778668125303 281 109491220807657212475642079777 l1072 l76 l1081 (by decide +kernel))
  (three 24 611010728633 293 57033099443670486377817400337 l1085 l88 l1091 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L25 : Layer 25 := close
  (two 25 549755814877 4503599635472383 l1095 l1101 (by decide +kernel)) (by decide +kernel)

private theorem L26 : Layer 26 := close
  (combine (three 26 37135123763 257 5694518705213067346743786497 l1104 l30 l1115 (by decide +kernel))
  (combine (three 26 1512156082517 269 7866904666173382656495609863537 l1120 l50 l1128 (by decide +kernel))
  (combine (three 26 76487712173 277 17901277768676601106035359057 l1130 l23 l1140 (by decide +kernel))
  (combine (three 26 4753893431057 281 65297021254949074905768379410977 l1143 l76 l1151 (by decide +kernel))
  (three 26 1920074105623 293 9011254716623380985353594168337 l1156 l88 l1164 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L27 : Layer 27 := close
  (two 27 137438953853 2251799819927551 l1168 l1172 (by decide +kernel)) (by decide +kernel)

private theorem L28 : Layer 28 := close
  (combine (three 28 3421826252123 257 773611937972806825350350598962177 l1175 l30 l1185 (by decide +kernel))
  (combine (three 28 8744581155133 269 4209288121275697369038842851908977 l1189 l50 l1199 (by decide +kernel))
  (combine (three 28 14559378512453 277 10377825073870905486559862574792017 l1203 l23 l1212 (by decide +kernel))
  (combine (three 28 565075257517 281 14761383119363251119919186962977 l1216 l76 l1225 (by decide +kernel))
  (three 28 6429492035513 293 1616674515850550556236711506437137 l1228 l88 l1236 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L29 : Layer 29 := close
  (two 29 34359738451 1125899909562367 l1238 l1240 (by decide +kernel)) (by decide +kernel)

private theorem L30 : Layer 30 := close
  (combine (three 30 2758584275467 257 8044512863121629114475368227142657 l1245 l30 l1252 (by decide +kernel))
  (combine (three 30 569359872643 269 285511971236752332131648951180657 l1254 l50 l1263 (by decide +kernel))
  (combine (three 30 282595274453 277 62556212398269511914327719787857 l1268 l23 l1279 (by decide +kernel))
  (combine (three 30 14155629347707 281 148215224633247274042285849172109857 l1283 l76 l1294 (by decide +kernel))
  (three 30 197850793187 293 24494289198242436048484075791377 l1300 l88 l1308 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L31 : Layer 31 := close
  (two 31 8589934949 562949976817663 l1313 l1316 (by decide +kernel)) (by decide +kernel)

private theorem L32 : Layer 32 := close
  (combine (three 32 1894778517143 257 60724524765218331091905702737345537 l1319 l30 l1326 (by decide +kernel))
  (combine (three 32 11103524564767 269 1737369964653483980829068872353471857 l1330 l50 l1340 (by decide +kernel))
  (combine (three 32 4522947780227 277 256391595423621496888072813462666577 l1343 l23 l1352 (by decide +kernel))
  (three 32 5687096444273 281 382767998074631473266581866414467617 l1356 l76 l1364 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L33 : Layer 33 := close
  (two 33 2147485309 281475194421247 l1368 l1371 (by decide +kernel)) (by decide +kernel)

private theorem L34 : Layer 34 := close
  (combine (three 34 5366562620053 257 7793985720652425057753014175930121217 l1377 l30 l1384 (by decide +kernel))
  (combine (three 34 4862300624567 269 5330576617640846782081192318898429297 l1387 l50 l1400 (by decide +kernel))
  (combine (three 34 7431661981787 277 11075223945640679467499062227420298577 l1403 l23 l1415 (by decide +kernel))
  (three 34 4880551335343 281 4510370180173683050126983908761659937 l1419 l76 l1427 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L35 : Layer 35 := close
  (two 35 536871173 140737556774911 l1430 l1434 (by decide +kernel)) (by decide +kernel)

private theorem L36 : Layer 36 := close
  (combine (three 36 18229492181473 257 1438918933691944615515800212743809268737 l1437 l30 l1447 (by decide +kernel))
  (combine (three 36 7365107187397 269 195690031208141186732582342547871260017 l1451 l50 l1463 (by decide +kernel))
  (combine (three 36 8584752838027 277 236459188526078984881646960882145541457 l1468 l23 l1478 (by decide +kernel))
  (three 36 1165582988027 281 4116051498540972456686717429723032097 l1480 l76 l1494 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L37 : Layer 37 := close
  (two 37 134218069 70368922959871 l1497 l1500 (by decide +kernel)) (by decide +kernel)

private theorem L38 : Layer 38 := close
  (combine (three 38 2166284460173 257 325115845827645356917109481634257304577 l1503 l30 l1516 (by decide +kernel))
  (combine (three 38 11836762838183 269 8087167422973117317612843476154046635377 l1519 l50 l1532 (by decide +kernel))
  (combine (three 38 1476503348093 277 111915298587364279183549704800198180177 l1536 l23 l1548 (by decide +kernel))
  (three 38 2138466955103 281 221676404877189144884843407535678810657 l1552 l76 l1564 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L39 : Layer 39 := close
  (two 39 33555497 35185488822271 l1565 l1567 (by decide +kernel)) (by decide +kernel)

private theorem L40 : Layer 40 := close
  (combine (three 40 3734740495537 257 15461371399826565165632997668489412606977 l1570 l30 l1583 (by decide +kernel))
  (combine (three 40 1583401671703 269 2315435687195310102540835124759715274097 l1586 l50 l1594 (by decide +kernel))
  (three 40 5630935462417 277 26043639059973025060160881793568287472977 l1599 l23 l1611 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L41 : Layer 41 := close
  (two 41 8388901 17592800509951 l1612 l1616 (by decide +kernel)) (by decide +kernel)

private theorem L42 : Layer 42 := close
  (combine (three 42 4697406462347 257 391348267570778942124811039968793031474177 l1620 l30 l1629 (by decide +kernel))
  (combine (three 42 454756704037 269 3055826743899288139462490775643635473777 l1632 l50 l1642 (by decide +kernel))
  (three 42 11174982354673 277 1641172544469531774272900336776339362135377 l1646 l23 l1658 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L43 : Layer 43 := close
  (two 43 2097383 8797061906431 l1659 l1662 (by decide +kernel)) (by decide +kernel)

private theorem L44 : Layer 44 := close
  (combine (three 44 5411888072323 257 8311219045624057345525277781597983668304897 l1669 l30 l1681 (by decide +kernel))
  (combine (three 44 1437509691587 269 488553413983253778925497605437852358172017 l1686 l50 l1698 (by decide +kernel))
  (three 44 4478590455827 277 4217579076184530585490375935052762671201617 l1702 l23 l1711 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L45 : Layer 45 := close
  (two 45 524413 4399095087103 l1712 l1715 (by decide +kernel)) (by decide +kernel)

private theorem L46 : Layer 46 := close
  (combine (three 46 1929908728613 257 16910663191068244568639802457945495527095297 l1719 l30 l1726 (by decide +kernel))
  (combine (three 46 1564992745307 269 9264780397892568806421470402794864131857777 l1729 l50 l1740 (by decide +kernel))
  (three 46 12165768240133 277 497942956770705591759239150134488418398223697 l1743 l23 l1761 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L47 : Layer 47 := close
  (two 47 131213 2201388843007 l1763 l1767 (by decide +kernel)) (by decide +kernel)

private theorem L48 : Layer 48 := close
  (combine (three 48 3072693982747 257 685876150385583973918928104917430719962807297 l1770 l30 l1782 (by decide +kernel))
  (three 48 4372004098867 269 1156888691613265419389784016548557572528299377 l1786 l50 l1801 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L49 : Layer 49 := close
  (two 49 32839 1101893992447 l1802 l1806 (by decide +kernel)) (by decide +kernel)

private theorem L50 : Layer 50 := close
  (combine (three 50 4564613362157 257 24217820665944072967321122387559085065068215297 l1810 l30 l1824 (by decide +kernel))
  (three 50 20886822186677 269 422469321060624976590090951331882273246324088177 l1827 l50 l1837 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L51 : Layer 51 := close
  (two 51 8273 555191631871 l1838 l1841 (by decide +kernel)) (by decide +kernel)

private theorem L52 : Layer 52 := close
  (combine (three 52 3885503179013 257 280764105503964360480843636023889333055054806017 l1846 l30 l1859 (by decide +kernel))
  (three 52 4581590570927 269 325239266539690046863731435463419371392315317617 l1862 l50 l1872 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L53 : Layer 53 := close
  (two 53 2053 275548995583 l1873 l1875 (by decide +kernel)) (by decide +kernel)

private theorem L54 : Layer 54 := close
  (combine (three 54 7138818324167 257 15164206477120860561855572211147882580828960193537 l1879 l30 l1895 (by decide +kernel))
  (three 54 3539615645983 269 3106008323913994190122845570804980621842066070897 l1899 l50 l1911 (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

private theorem L55 : Layer 55 := close
  (two 55 1373 368561881087 l851 l1915 (by decide +kernel)) (by decide +kernel)

private theorem L56 : Layer 56 := close
  (three 56 45999432712777 257 10073768444260344841075208275090521444371162517339137 l1919 l30 l1935 (by decide +kernel)) (by decide +kernel)

private theorem L57 : Layer 57 := close
  (two 57 1609 863825297407 l1888 l1937 (by decide +kernel)) (by decide +kernel)

private theorem L58 : Layer 58 := close
  (three 58 14635383778913 257 16316057440963382184441709591399383399082691972955137 l1942 l30 l1955 (by decide +kernel)) (by decide +kernel)

private theorem L59 : Layer 59 := close
  (two 59 1283 1377610760191 l253 l1957 (by decide +kernel)) (by decide +kernel)

private theorem L60 : Layer 60 := close
  (three 60 2558764994297 257 7979722319991933101416230738925553246796295596276737 l1959 l30 l1971 (by decide +kernel)) (by decide +kernel)

private theorem L61 : Layer 61 := close
  (two 61 1063 2282775117823 l1421 l1975 (by decide +kernel)) (by decide +kernel)

private theorem L62 : Layer 62 := close
  (three 62 8308826161477 257 1346251827080624904023227295140688521074673868258016257 l1978 l30 l1994 (by decide +kernel)) (by decide +kernel)

private theorem L63 : Layer 63 := close
  (two 63 1223 5252745003007 l78 l1996 (by decide +kernel)) (by decide +kernel)

private theorem allLayer : ∀ i : ℕ, 0 ≤ i → i < 64 → Layer i :=
  cases 0 zero (
  cases 1 L1 (
  cases 2 L2 (
  cases 3 L3 (
  cases 4 L4 (
  cases 5 L5 (
  cases 6 L6 (
  cases 7 L7 (
  cases 8 L8 (
  cases 9 L9 (
  cases 10 L10 (
  cases 11 L11 (
  cases 12 L12 (
  cases 13 L13 (
  cases 14 L14 (
  cases 15 L15 (
  cases 16 L16 (
  cases 17 L17 (
  cases 18 L18 (
  cases 19 L19 (
  cases 20 L20 (
  cases 21 L21 (
  cases 22 L22 (
  cases 23 L23 (
  cases 24 L24 (
  cases 25 L25 (
  cases 26 L26 (
  cases 27 L27 (
  cases 28 L28 (
  cases 29 L29 (
  cases 30 L30 (
  cases 31 L31 (
  cases 32 L32 (
  cases 33 L33 (
  cases 34 L34 (
  cases 35 L35 (
  cases 36 L36 (
  cases 37 L37 (
  cases 38 L38 (
  cases 39 L39 (
  cases 40 L40 (
  cases 41 L41 (
  cases 42 L42 (
  cases 43 L43 (
  cases 44 L44 (
  cases 45 L45 (
  cases 46 L46 (
  cases 47 L47 (
  cases 48 L48 (
  cases 49 L49 (
  cases 50 L50 (
  cases 51 L51 (
  cases 52 L52 (
  cases 53 L53 (
  cases 54 L54 (
  cases 55 L55 (
  cases 56 L56 (
  cases 57 L57 (
  cases 58 L58 (
  cases 59 L59 (
  cases 60 L60 (
  cases 61 L61 (
  cases 62 L62 (
  cases 63 L63 (
  fun _i h e => (e.not_ge h).elim))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem finite64 (n : ℕ) (hn : 0 < n) (h : n < 2^64) : Sol n := by
  obtain ⟨a,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm := ho.pos
  have ha : a < 64 := by
    by_contra! e
    exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
      (Nat.le_mul_of_pos_right _ hm))
  exact allLayer a (Nat.zero_le _) ha m hm (Nat.coprime_two_left.mpr ho) h

end A085044Seed

theorem OMA.solution : OMA.R_oeis_a085044_R4.H1 := A085044Seed.finite64
