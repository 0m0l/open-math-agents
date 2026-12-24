import OMAReductions.R_oeis_a344620_R1
import Mathlib

-- Step oeis-a344620.R1.H1: hypothesis H1 of reduction oeis-a344620.R1 (all primes 828 < p ≤ 10^6)

/-!
Finite check of the step `oeis-a344620.R1.H1`.

For every prime `828 < p ≤ 10^6` some `a` from a fixed list of 51 witnesses satisfies
`2 ≤ a`, `a^2 + 2 ≤ p` and passes Euler's criterion for `2a`, `a^2 - 1` and `a^2 + 1`.
The kernel checks this for all odd `n` in `[829, 1000828]` in 100 blocks of 5000 numbers each;
a composite `n` is skipped through a nontrivial gcd with a product of small primes
(primes up to 31 for `n ≤ 1000`, primes up to 1000 otherwise). Euler's criterion
(`legendreSym.eq_pow`) turns each test into `jacobiSym = 1`.
-/

namespace OMA.P_a344620

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    bif e == 0 then acc else pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc)

def eu (n x : ℕ) : Bool := pm n 20 (x % n) (n / 2) 1 == 1

def good (n a : ℕ) : Bool :=
  Nat.ble 2 a && Nat.ble (a * a + 2) n && eu n (2 * a) && eu n (a * a - 1) && eu n (a * a + 1)

def wit : List ℕ := [18, 50, 8, 2, 32, 98, 72, 25, 15, 27, 20, 71, 17, 57, 51, 70, 78, 12, 80, 16, 35, 13, 19, 11, 33, 77, 29, 55, 87, 74, 28, 41, 48, 44, 42, 95, 66, 90, 21, 14, 45, 54, 23, 85, 10, 24, 83, 4, 6, 9, 62]

def bigP : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

def smallQ : ℕ := 200560490130

def ok (n : ℕ) : Bool :=
  !(Nat.gcd n (bif Nat.ble n 1000 then smallQ else bigP) == 1) || wit.any (good n)

def allOk : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => ok n && allOk k (n + 2)

def blk0 : allOk 5000 (829 + 10000 * 0) = true := by decide +kernel

def blk1 : allOk 5000 (829 + 10000 * 1) = true := by decide +kernel

def blk2 : allOk 5000 (829 + 10000 * 2) = true := by decide +kernel

def blk3 : allOk 5000 (829 + 10000 * 3) = true := by decide +kernel

def blk4 : allOk 5000 (829 + 10000 * 4) = true := by decide +kernel

def blk5 : allOk 5000 (829 + 10000 * 5) = true := by decide +kernel

def blk6 : allOk 5000 (829 + 10000 * 6) = true := by decide +kernel

def blk7 : allOk 5000 (829 + 10000 * 7) = true := by decide +kernel

def blk8 : allOk 5000 (829 + 10000 * 8) = true := by decide +kernel

def blk9 : allOk 5000 (829 + 10000 * 9) = true := by decide +kernel

def blk10 : allOk 5000 (829 + 10000 * 10) = true := by decide +kernel

def blk11 : allOk 5000 (829 + 10000 * 11) = true := by decide +kernel

def blk12 : allOk 5000 (829 + 10000 * 12) = true := by decide +kernel

def blk13 : allOk 5000 (829 + 10000 * 13) = true := by decide +kernel

def blk14 : allOk 5000 (829 + 10000 * 14) = true := by decide +kernel

def blk15 : allOk 5000 (829 + 10000 * 15) = true := by decide +kernel

def blk16 : allOk 5000 (829 + 10000 * 16) = true := by decide +kernel

def blk17 : allOk 5000 (829 + 10000 * 17) = true := by decide +kernel

def blk18 : allOk 5000 (829 + 10000 * 18) = true := by decide +kernel

def blk19 : allOk 5000 (829 + 10000 * 19) = true := by decide +kernel

def blk20 : allOk 5000 (829 + 10000 * 20) = true := by decide +kernel

def blk21 : allOk 5000 (829 + 10000 * 21) = true := by decide +kernel

def blk22 : allOk 5000 (829 + 10000 * 22) = true := by decide +kernel

def blk23 : allOk 5000 (829 + 10000 * 23) = true := by decide +kernel

def blk24 : allOk 5000 (829 + 10000 * 24) = true := by decide +kernel

def blk25 : allOk 5000 (829 + 10000 * 25) = true := by decide +kernel

def blk26 : allOk 5000 (829 + 10000 * 26) = true := by decide +kernel

def blk27 : allOk 5000 (829 + 10000 * 27) = true := by decide +kernel

def blk28 : allOk 5000 (829 + 10000 * 28) = true := by decide +kernel

def blk29 : allOk 5000 (829 + 10000 * 29) = true := by decide +kernel

def blk30 : allOk 5000 (829 + 10000 * 30) = true := by decide +kernel

def blk31 : allOk 5000 (829 + 10000 * 31) = true := by decide +kernel

def blk32 : allOk 5000 (829 + 10000 * 32) = true := by decide +kernel

def blk33 : allOk 5000 (829 + 10000 * 33) = true := by decide +kernel

def blk34 : allOk 5000 (829 + 10000 * 34) = true := by decide +kernel

def blk35 : allOk 5000 (829 + 10000 * 35) = true := by decide +kernel

def blk36 : allOk 5000 (829 + 10000 * 36) = true := by decide +kernel

def blk37 : allOk 5000 (829 + 10000 * 37) = true := by decide +kernel

def blk38 : allOk 5000 (829 + 10000 * 38) = true := by decide +kernel

def blk39 : allOk 5000 (829 + 10000 * 39) = true := by decide +kernel

def blk40 : allOk 5000 (829 + 10000 * 40) = true := by decide +kernel

def blk41 : allOk 5000 (829 + 10000 * 41) = true := by decide +kernel

def blk42 : allOk 5000 (829 + 10000 * 42) = true := by decide +kernel

def blk43 : allOk 5000 (829 + 10000 * 43) = true := by decide +kernel

def blk44 : allOk 5000 (829 + 10000 * 44) = true := by decide +kernel

def blk45 : allOk 5000 (829 + 10000 * 45) = true := by decide +kernel

def blk46 : allOk 5000 (829 + 10000 * 46) = true := by decide +kernel

def blk47 : allOk 5000 (829 + 10000 * 47) = true := by decide +kernel

def blk48 : allOk 5000 (829 + 10000 * 48) = true := by decide +kernel

def blk49 : allOk 5000 (829 + 10000 * 49) = true := by decide +kernel

def blk50 : allOk 5000 (829 + 10000 * 50) = true := by decide +kernel

def blk51 : allOk 5000 (829 + 10000 * 51) = true := by decide +kernel

def blk52 : allOk 5000 (829 + 10000 * 52) = true := by decide +kernel

def blk53 : allOk 5000 (829 + 10000 * 53) = true := by decide +kernel

def blk54 : allOk 5000 (829 + 10000 * 54) = true := by decide +kernel

def blk55 : allOk 5000 (829 + 10000 * 55) = true := by decide +kernel

def blk56 : allOk 5000 (829 + 10000 * 56) = true := by decide +kernel

def blk57 : allOk 5000 (829 + 10000 * 57) = true := by decide +kernel

def blk58 : allOk 5000 (829 + 10000 * 58) = true := by decide +kernel

def blk59 : allOk 5000 (829 + 10000 * 59) = true := by decide +kernel

def blk60 : allOk 5000 (829 + 10000 * 60) = true := by decide +kernel

def blk61 : allOk 5000 (829 + 10000 * 61) = true := by decide +kernel

def blk62 : allOk 5000 (829 + 10000 * 62) = true := by decide +kernel

def blk63 : allOk 5000 (829 + 10000 * 63) = true := by decide +kernel

def blk64 : allOk 5000 (829 + 10000 * 64) = true := by decide +kernel

def blk65 : allOk 5000 (829 + 10000 * 65) = true := by decide +kernel

def blk66 : allOk 5000 (829 + 10000 * 66) = true := by decide +kernel

def blk67 : allOk 5000 (829 + 10000 * 67) = true := by decide +kernel

def blk68 : allOk 5000 (829 + 10000 * 68) = true := by decide +kernel

def blk69 : allOk 5000 (829 + 10000 * 69) = true := by decide +kernel

def blk70 : allOk 5000 (829 + 10000 * 70) = true := by decide +kernel

def blk71 : allOk 5000 (829 + 10000 * 71) = true := by decide +kernel

def blk72 : allOk 5000 (829 + 10000 * 72) = true := by decide +kernel

def blk73 : allOk 5000 (829 + 10000 * 73) = true := by decide +kernel

def blk74 : allOk 5000 (829 + 10000 * 74) = true := by decide +kernel

def blk75 : allOk 5000 (829 + 10000 * 75) = true := by decide +kernel

def blk76 : allOk 5000 (829 + 10000 * 76) = true := by decide +kernel

def blk77 : allOk 5000 (829 + 10000 * 77) = true := by decide +kernel

def blk78 : allOk 5000 (829 + 10000 * 78) = true := by decide +kernel

def blk79 : allOk 5000 (829 + 10000 * 79) = true := by decide +kernel

def blk80 : allOk 5000 (829 + 10000 * 80) = true := by decide +kernel

def blk81 : allOk 5000 (829 + 10000 * 81) = true := by decide +kernel

def blk82 : allOk 5000 (829 + 10000 * 82) = true := by decide +kernel

def blk83 : allOk 5000 (829 + 10000 * 83) = true := by decide +kernel

def blk84 : allOk 5000 (829 + 10000 * 84) = true := by decide +kernel

def blk85 : allOk 5000 (829 + 10000 * 85) = true := by decide +kernel

def blk86 : allOk 5000 (829 + 10000 * 86) = true := by decide +kernel

def blk87 : allOk 5000 (829 + 10000 * 87) = true := by decide +kernel

def blk88 : allOk 5000 (829 + 10000 * 88) = true := by decide +kernel

def blk89 : allOk 5000 (829 + 10000 * 89) = true := by decide +kernel

def blk90 : allOk 5000 (829 + 10000 * 90) = true := by decide +kernel

def blk91 : allOk 5000 (829 + 10000 * 91) = true := by decide +kernel

def blk92 : allOk 5000 (829 + 10000 * 92) = true := by decide +kernel

def blk93 : allOk 5000 (829 + 10000 * 93) = true := by decide +kernel

def blk94 : allOk 5000 (829 + 10000 * 94) = true := by decide +kernel

def blk95 : allOk 5000 (829 + 10000 * 95) = true := by decide +kernel

def blk96 : allOk 5000 (829 + 10000 * 96) = true := by decide +kernel

def blk97 : allOk 5000 (829 + 10000 * 97) = true := by decide +kernel

def blk98 : allOk 5000 (829 + 10000 * 98) = true := by decide +kernel

def blk99 : allOk 5000 (829 + 10000 * 99) = true := by decide +kernel

lemma blocks : ∀ i < 100, allOk 5000 (829 + 10000 * i) = true := by
  intro i hi
  interval_cases i
  · exact blk0
  · exact blk1
  · exact blk2
  · exact blk3
  · exact blk4
  · exact blk5
  · exact blk6
  · exact blk7
  · exact blk8
  · exact blk9
  · exact blk10
  · exact blk11
  · exact blk12
  · exact blk13
  · exact blk14
  · exact blk15
  · exact blk16
  · exact blk17
  · exact blk18
  · exact blk19
  · exact blk20
  · exact blk21
  · exact blk22
  · exact blk23
  · exact blk24
  · exact blk25
  · exact blk26
  · exact blk27
  · exact blk28
  · exact blk29
  · exact blk30
  · exact blk31
  · exact blk32
  · exact blk33
  · exact blk34
  · exact blk35
  · exact blk36
  · exact blk37
  · exact blk38
  · exact blk39
  · exact blk40
  · exact blk41
  · exact blk42
  · exact blk43
  · exact blk44
  · exact blk45
  · exact blk46
  · exact blk47
  · exact blk48
  · exact blk49
  · exact blk50
  · exact blk51
  · exact blk52
  · exact blk53
  · exact blk54
  · exact blk55
  · exact blk56
  · exact blk57
  · exact blk58
  · exact blk59
  · exact blk60
  · exact blk61
  · exact blk62
  · exact blk63
  · exact blk64
  · exact blk65
  · exact blk66
  · exact blk67
  · exact blk68
  · exact blk69
  · exact blk70
  · exact blk71
  · exact blk72
  · exact blk73
  · exact blk74
  · exact blk75
  · exact blk76
  · exact blk77
  · exact blk78
  · exact blk79
  · exact blk80
  · exact blk81
  · exact blk82
  · exact blk83
  · exact blk84
  · exact blk85
  · exact blk86
  · exact blk87
  · exact blk88
  · exact blk89
  · exact blk90
  · exact blk91
  · exact blk92
  · exact blk93
  · exact blk94
  · exact blk95
  · exact blk96
  · exact blk97
  · exact blk98
  · exact blk99

lemma pm_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f → pm m f b e acc ≡ acc * b ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, Nat.ModEq]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp [pm, Nat.ModEq]
    · have hlt : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hrec := ih (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) hlt
      have hstep : pm m (f + 1) b e acc
          = pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) := by
        have hb : (e == 0) = false := by simpa using h0
        show (bif e == 0 then acc else _) = _
        rw [hb]; rfl
      rw [hstep]
      refine hrec.trans ?_
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, pow_zero, mul_one]
        have : ((0 : ℕ) == 1) = false := rfl
        simp only [this, cond_false]
        exact hsq.mul_left _
      · simp only [h, pow_one]
        have : ((1 : ℕ) == 1) = true := rfl
        simp only [this, cond_true]
        calc acc * b % m * (b * b % m) ^ (e / 2)
            ≡ acc * b * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
          _ = acc * ((b * b) ^ (e / 2) * b) := by ring

lemma eu_spec {n x : ℕ} (hn : n ≤ 1000000) (h : eu n x = true) : ((x : ZMod n)) ^ (n / 2) = 1 := by
  have h1 : pm n 20 (x % n) (n / 2) 1 = 1 := by simpa [eu] using h
  have h2 := pm_spec n 20 (x % n) (n / 2) 1 (by omega)
  rw [h1] at h2
  have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  simpa using h3.symm

lemma euler {p x : ℕ} (hp : p.Prime) (h2 : 2 < p) (h : ((x : ZMod p)) ^ (p / 2) = 1) :
    jacobiSym (x : ℤ) p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hx : ((x : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : (x : ZMod p) = 0 := by simpa using h0
    rw [this, zero_pow (by omega)] at h
    exact zero_ne_one h
  have he := legendreSym.eq_pow p (x : ℤ)
  rcases legendreSym.eq_one_or_neg_one p hx with h1 | h1
  · exact h1
  · exfalso
    rw [h1] at he
    have hm : ((-1 : ℤ) : ZMod p) = 1 := by rw [he]; simpa using h
    have _f : Fact (2 < p) := ⟨h2⟩
    exact ZMod.neg_one_ne_one (by simpa using hm)

lemma allOk_spec : ∀ k n, allOk k n = true → ∀ j < k, ok (n + 2 * j) = true := by
  intro k
  induction k with
  | zero => intro n _ j hj; omega
  | succ k ih =>
    intro n h j hj
    simp only [allOk, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have := ih (n + 2) h.2 j (by omega)
      rw [show n + 2 * (j + 1) = n + 2 + 2 * j by ring]
      exact this

lemma bigP_dvd : bigP ∣ Nat.factorial 1000 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

lemma smallQ_dvd : smallQ ∣ Nat.factorial 31 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

lemma gcd_one {p : ℕ} (hp : p.Prime) (h : 829 ≤ p) :
    Nat.gcd p (bif Nat.ble p 1000 then smallQ else bigP) = 1 := by
  have key : ∀ (N M : ℕ), N ∣ Nat.factorial M → M < p → Nat.gcd p N = 1 := by
    intro N M hN hM
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd =>
      absurd ((hp.dvd_factorial).mp (hd.trans hN)) (by omega)
  by_cases hb : p ≤ 1000
  · have : Nat.ble p 1000 = true := Nat.ble_eq.mpr hb
    rw [this]
    exact key _ _ smallQ_dvd (by omega)
  · have : Nat.ble p 1000 = false := Bool.eq_false_iff.mpr fun h => hb (Nat.ble_eq.mp h)
    rw [this]
    exact key _ _ bigP_dvd (by omega)

theorem solution : ∀ p : ℕ, p.Prime → 828 < p → p ≤ 1000000 →
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, jacobiSym (2*a : ℕ) p +
      jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 := by
  intro p hp h1 h2
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left (by omega)
  have hi : (p - 829) / 10000 < 100 := by omega
  have hj : (p - 829) % 10000 / 2 < 5000 := by omega
  have hpe : 829 + 10000 * ((p - 829) / 10000) + 2 * ((p - 829) % 10000 / 2) = p := by omega
  have hok := allOk_spec _ _ (blocks _ hi) _ hj
  rw [hpe] at hok
  simp only [ok, gcd_one hp (by omega), beq_self_eq_true, Bool.not_true, Bool.false_or,
    List.any_eq_true] at hok
  obtain ⟨a, -, ha⟩ := hok
  simp only [good, Bool.and_eq_true, Nat.ble_eq] at ha
  obtain ⟨⟨⟨⟨h2a, hsq⟩, e1⟩, e2⟩, e3⟩ := ha
  refine ⟨a, Finset.mem_Icc.mpr ⟨h2a, Nat.le_sqrt.mpr (by omega)⟩, ?_⟩
  rw [sq, euler hp (by omega) (eu_spec h2 e1), euler hp (by omega) (eu_spec h2 e2),
    euler hp (by omega) (eu_spec h2 e3)]
  norm_num

end OMA.P_a344620

theorem OMA.solution : OMA.R_oeis_a344620_R1.H1 := OMA.P_a344620.solution
