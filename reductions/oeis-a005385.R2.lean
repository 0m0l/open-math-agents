import OMAStatements.S_oeis_a005385
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# Safe primes in Bertrand intervals

Source: https://oeis.org/A005385 (Shevelev, 2015).
Credit: @teamwong111

We separate the infinitude of Sophie Germain primes from the spacing of consecutive
safe primes above 2 ^ 128. The theorem `necessary` gives the converse implication.
The finite range is covered by 160 explicit safe primes, beginning with 47. Their
overlapping intervals cover every input from 24 up to (but excluding) the last
witness. Primality of each large witness p and of (p - 1) / 2 is certified by Lucas's test.
-/

namespace OMA.R_oeis_a005385_R2
open OMA.S_oeis_a005385

/-- The Sophie Germain prime conjecture. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ q : ℕ, m < q ∧ q.Prime ∧ (2 * q + 1).Prime

/-- A relative gap bound on consecutive safe primes, with lower endpoint at least the indicated cutoff. -/
def H2 : Prop :=
  ∀ p r : ℕ, 2 ^ 128 ≤ p → IsSafePrime p → p < r → IsSafePrime r →
    (∀ t : ℕ, p < t → t < r → ¬ IsSafePrime t) → r < 2 * p

/-- Each successive safe prime covers inputs from the preceding witness up to itself. -/
theorem coverChain (ps : List {p : ℕ // IsSafePrime p}) (lo n : ℕ) (hlo : lo ≤ n)
    (links : (lo :: ps.map Subtype.val).IsChain (fun a b => b < 2 * a))
    (bound : n < (ps.map Subtype.val).getLastD lo) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  induction ps generalizing lo with
  | nil => simp at bound; omega
  | cons p ps ih =>
    obtain ⟨hover, htail⟩ := List.isChain_cons_cons.mp links
    by_cases h : n < p.val
    · exact ⟨p.val, h, by omega, p.property⟩
    · apply ih p.val (by omega) htail
      cases ps <;> exact bound

-- Lucas' criterion needs only two tests when the predecessor has the form 2^k * r
-- with r prime. Each test uses binary modular exponentiation.
theorem prime_of_two_factors {p k r a : ℕ} (hr : r.Prime) (hf : p - 1 = 2 ^ k * r)
    (full : (a : ZMod p) ^ (p - 1) = 1)
    (half : (a : ZMod p) ^ ((p - 1) / 2) ≠ 1)
    (rest : (a : ZMod p) ^ ((p - 1) / r) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) full
  intro d hd hdiv
  rw [hf] at hdiv
  rcases hd.dvd_mul.mp hdiv with h2 | h
  · have he := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h2)
    subst d
    exact half
  · have he := (Nat.prime_dvd_prime_iff_eq hd hr).mp h
    subst d
    exact rest

theorem safe_of_lucas_pair {p q r k a b : ℕ} (hr : r.Prime)
    (hq : q - 1 = 2 ^ k * r) (hp : p = 2 * q + 1)
    (tests :
      (a : ZMod q) ^ (q - 1) = 1 ∧ (a : ZMod q) ^ ((q - 1) / 2) ≠ 1 ∧
      (a : ZMod q) ^ ((q - 1) / r) ≠ 1 ∧
      (b : ZMod p) ^ (p - 1) = 1 ∧ (b : ZMod p) ^ ((p - 1) / 2) ≠ 1 ∧
      (b : ZMod p) ^ ((p - 1) / q) ≠ 1) : IsSafePrime p := by
  obtain ⟨qa, qb, qc, pa, pb, pc⟩ := tests
  have primeQ := prime_of_two_factors hr hq qa qb qc
  have hp' : p - 1 = 2 ^ 1 * q := by omega
  refine ⟨prime_of_two_factors primeQ hp' pa pb pc, ?_⟩
  rwa [show (p - 1) / 2 = q by omega]

lemma safe_0 : IsSafePrime 47 := by
  constructor <;> norm_num

lemma safe_1 : IsSafePrime 83 := by
  constructor <;> norm_num

lemma safe_2 : IsSafePrime 107 := by
  constructor <;> norm_num

lemma safe_3 : IsSafePrime 179 := by
  constructor <;> norm_num

lemma safe_4 : IsSafePrime 347 := by
  constructor <;> norm_num

lemma safe_5 : IsSafePrime 587 := by
  constructor <;> norm_num

lemma safe_6 : IsSafePrime 1019 := by
  constructor <;> norm_num

lemma safe_7 : IsSafePrime 1619 := by
  constructor <;> norm_num

lemma safe_8 : IsSafePrime 2819 := by
  constructor <;> norm_num

lemma safe_9 : IsSafePrime 5507 := by
  constructor <;> norm_num

lemma safe_10 : IsSafePrime 9587 := by
  constructor <;> norm_num

lemma safe_11 : IsSafePrime 18947 := by
  constructor <;> norm_num

lemma safe_12 : IsSafePrime 33347 := by
  constructor <;> norm_num

lemma safe_13 : IsSafePrime 53699 := by
  constructor <;> norm_num

lemma safe_14 : IsSafePrime 91139 := by
  constructor <;> norm_num

lemma safe_15 : IsSafePrime 165059 := by
  apply safe_of_lucas_pair (q := 82529) (r := 2579) (k := 5) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_16 : IsSafePrime 287747 := by
  apply safe_of_lucas_pair (q := 143873) (r := 281) (k := 9) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_17 : IsSafePrime 502787 := by
  apply safe_of_lucas_pair (q := 251393) (r := 491) (k := 9) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_18 : IsSafePrime 997379 := by
  apply safe_of_lucas_pair (q := 498689) (r := 487) (k := 10) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_19 : IsSafePrime 1918979 := by
  apply safe_of_lucas_pair (q := 959489) (r := 937) (k := 10) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_20 : IsSafePrime 3178499 := by
  apply safe_of_lucas_pair (q := 1589249) (r := 97) (k := 14) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_21 : IsSafePrime 5574659 := by
  apply safe_of_lucas_pair (q := 2787329) (r := 1361) (k := 11) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_22 : IsSafePrime 8953859 := by
  apply safe_of_lucas_pair (q := 4476929) (r := 1093) (k := 12) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_23 : IsSafePrime 14680067 := by
  apply safe_of_lucas_pair (q := 7340033) (r := 7) (k := 20) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_24 : IsSafePrime 22544387 := by
  apply safe_of_lucas_pair (q := 11272193) (r := 43) (k := 18) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_25 : IsSafePrime 36798467 := by
  apply safe_of_lucas_pair (q := 18399233) (r := 1123) (k := 14) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_26 : IsSafePrime 60932099 := by
  apply safe_of_lucas_pair (q := 30466049) (r := 3719) (k := 13) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_27 : IsSafePrime 95289347 := by
  apply safe_of_lucas_pair (q := 47644673) (r := 727) (k := 16) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_28 : IsSafePrime 152797187 := by
  apply safe_of_lucas_pair (q := 76398593) (r := 4663) (k := 14) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_29 : IsSafePrime 255328259 := by
  apply safe_of_lucas_pair (q := 127664129) (r := 487) (k := 18) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_30 : IsSafePrime 490471427 := by
  apply safe_of_lucas_pair (q := 245235713) (r := 1871) (k := 17) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_31 : IsSafePrime 796000259 := by
  apply safe_of_lucas_pair (q := 398000129) (r := 6073) (k := 16) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_32 : IsSafePrime 1320157187 := by
  apply safe_of_lucas_pair (q := 660078593) (r := 1259) (k := 19) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_33 : IsSafePrime 2323644419 := by
  apply safe_of_lucas_pair (q := 1161822209) (r := 277) (k := 22) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_34 : IsSafePrime 4261412867 := by
  apply safe_of_lucas_pair (q := 2130706433) (r := 127) (k := 24) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_35 : IsSafePrime 6903824387 := by
  apply safe_of_lucas_pair (q := 3451912193) (r := 823) (k := 22) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_36 : IsSafePrime 10880024579 := by
  apply safe_of_lucas_pair (q := 5440012289) (r := 1297) (k := 22) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_37 : IsSafePrime 16668164099 := by
  apply safe_of_lucas_pair (q := 8334082049) (r := 1987) (k := 22) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_38 : IsSafePrime 27351056387 := by
  apply safe_of_lucas_pair (q := 13675528193) (r := 6521) (k := 21) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_39 : IsSafePrime 51824820227 := by
  apply safe_of_lucas_pair (q := 25912410113) (r := 3089) (k := 23) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_40 : IsSafePrime 101401493507 := by
  apply safe_of_lucas_pair (q := 50700746753) (r := 1511) (k := 25) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_41 : IsSafePrime 189179887619 := by
  apply safe_of_lucas_pair (q := 94589943809) (r := 2819) (k := 25) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_42 : IsSafePrime 340980137987 := by
  apply safe_of_lucas_pair (q := 170490068993) (r := 5081) (k := 25) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_43 : IsSafePrime 627065225219 := by
  apply safe_of_lucas_pair (q := 313532612609) (r := 73) (k := 32) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_44 : IsSafePrime 1118302109699 := by
  apply safe_of_lucas_pair (q := 559151054849) (r := 2083) (k := 28) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_45 : IsSafePrime 2186138353667 := by
  apply safe_of_lucas_pair (q := 1093069176833) (r := 509) (k := 31) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_46 : IsSafePrime 3296655835139 := by
  apply safe_of_lucas_pair (q := 1648327917569) (r := 12281) (k := 27) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_47 : IsSafePrime 6135360782339 := by
  apply safe_of_lucas_pair (q := 3067680391169) (r := 2857) (k := 30) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_48 : IsSafePrime 11788611485699 := by
  apply safe_of_lucas_pair (q := 5894305742849) (r := 10979) (k := 29) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_49 : IsSafePrime 18424335958019 := by
  apply safe_of_lucas_pair (q := 9212167979009) (r := 17159) (k := 29) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_50 : IsSafePrime 29614873247747 := by
  apply safe_of_lucas_pair (q := 14807436623873) (r := 27581) (k := 29) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_51 : IsSafePrime 56934086475779 := by
  apply safe_of_lucas_pair (q := 28467043237889) (r := 1657) (k := 34) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_52 : IsSafePrime 108422154420227 := by
  apply safe_of_lucas_pair (q := 54211077210113) (r := 6311) (k := 33) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_53 : IsSafePrime 172588965822467 := by
  apply safe_of_lucas_pair (q := 86294482911233) (r := 5023) (k := 34) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_54 : IsSafePrime 327774724161539 := by
  apply safe_of_lucas_pair (q := 163887362080769) (r := 19079) (k := 33) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_55 : IsSafePrime 572845558071299 := by
  apply safe_of_lucas_pair (q := 286422779035649) (r := 521) (k := 39) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_56 : IsSafePrime 948053901049859 := by
  apply safe_of_lucas_pair (q := 474026950524929) (r := 3449) (k := 37) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_57 : IsSafePrime 1425516825411587 := by
  apply safe_of_lucas_pair (q := 712758412705793) (r := 2593) (k := 38) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_58 : IsSafePrime 2149957549162499 := by
  apply safe_of_lucas_pair (q := 1074978774581249) (r := 15643) (k := 36) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_59 : IsSafePrime 3545650121670659 := by
  apply safe_of_lucas_pair (q := 1772825060835329) (r := 12899) (k := 37) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_60 : IsSafePrime 6529999557361667 := by
  apply safe_of_lucas_pair (q := 3264999778680833) (r := 5939) (k := 39) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_61 : IsSafePrime 10287030789472259 := by
  apply safe_of_lucas_pair (q := 5143515394736129) (r := 2339) (k := 41) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_62 : IsSafePrime 16145228742262787 := by
  apply safe_of_lucas_pair (q := 8072614371131393) (r := 3671) (k := 41) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_63 : IsSafePrime 29632937880190979 := by
  apply safe_of_lucas_pair (q := 14816468940095489) (r := 26951) (k := 39) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_64 : IsSafePrime 47708909040828419 := by
  apply safe_of_lucas_pair (q := 23854454520414209) (r := 43391) (k := 39) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_65 : IsSafePrime 92552490779672579 := by
  apply safe_of_lucas_pair (q := 46276245389836289) (r := 5261) (k := 43) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_66 : IsSafePrime 146648462866251779 := by
  apply safe_of_lucas_pair (q := 73324231433125889) (r := 521) (k := 47) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_67 : IsSafePrime 221116186392264707 := by
  apply safe_of_lucas_pair (q := 110558093196132353) (r := 12569) (k := 43) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_68 : IsSafePrime 360789347491905539 := by
  apply safe_of_lucas_pair (q := 180394673745952769) (r := 41017) (k := 42) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_69 : IsSafePrime 625859610716143619 := by
  apply safe_of_lucas_pair (q := 312929805358071809) (r := 4447) (k := 46) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_70 : IsSafePrime 1108026245821497347 := by
  apply safe_of_lucas_pair (q := 554013122910748673) (r := 7873) (k := 46) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_71 : IsSafePrime 1920785241073516547 := by
  apply safe_of_lucas_pair (q := 960392620536758273) (r := 853) (k := 50) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_72 : IsSafePrime 3140979265114210307 := by
  apply safe_of_lucas_pair (q := 1570489632557105153) (r := 11159) (k := 47) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_73 : IsSafePrime 5467369947627782147 := by
  apply safe_of_lucas_pair (q := 2733684973813891073) (r := 607) (k := 52) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_74 : IsSafePrime 9920867029143781379 := by
  apply safe_of_lucas_pair (q := 4960433514571890689) (r := 17623) (k := 48) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_75 : IsSafePrime 15114080349455384579 := by
  apply safe_of_lucas_pair (q := 7557040174727692289) (r := 839) (k := 53) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_76 : IsSafePrime 23909610421709963267 := by
  apply safe_of_lucas_pair (q := 11954805210854981633) (r := 5309) (k := 51) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_77 : IsSafePrime 37741290777271599107 := by
  apply safe_of_lucas_pair (q := 18870645388635799553) (r := 33521) (k := 49) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_78 : IsSafePrime 69967923810828025859 := by
  apply safe_of_lucas_pair (q := 34983961905414012929) (r := 971) (k := 55) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_79 : IsSafePrime 123281536199639957507 := by
  apply safe_of_lucas_pair (q := 61640768099819978753) (r := 13687) (k := 52) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_80 : IsSafePrime 204413883486719442947 := by
  apply safe_of_lucas_pair (q := 102206941743359721473) (r := 45389) (k := 51) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_81 : IsSafePrime 352559793229071908867 := by
  apply safe_of_lucas_pair (q := 176279896614535954433) (r := 19571) (k := 53) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_82 : IsSafePrime 566624890717246324739 := by
  apply safe_of_lucas_pair (q := 283312445358623162369) (r := 15727) (k := 54) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_83 : IsSafePrime 870888081542397034499 := by
  apply safe_of_lucas_pair (q := 435444040771198517249) (r := 6043) (k := 56) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_84 : IsSafePrime 1307016669456955867139 := by
  apply safe_of_lucas_pair (q := 653508334728477933569) (r := 36277) (k := 54) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_85 : IsSafePrime 2260014379405571784707 := by
  apply safe_of_lucas_pair (q := 1130007189702785892353) (r := 7841) (k := 57) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_86 : IsSafePrime 3506034295509421654019 := by
  apply safe_of_lucas_pair (q := 1753017147754710827009) (r := 3041) (k := 59) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_87 : IsSafePrime 5446401187762745114627 := by
  apply safe_of_lucas_pair (q := 2723200593881372557313) (r := 1181) (k := 61) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_88 : IsSafePrime 10202202394265988890627 := by
  apply safe_of_lucas_pair (q := 5101101197132994445313) (r := 8849) (k := 59) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_89 : IsSafePrime 18239506433256470872067 := by
  apply safe_of_lucas_pair (q := 9119753216628235436033) (r := 63281) (k := 57) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_90 : IsSafePrime 29899866300473969475587 := by
  apply safe_of_lucas_pair (q := 14949933150236984737793) (r := 12967) (k := 60) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_91 : IsSafePrime 49144432055371459198979 := by
  apply safe_of_lucas_pair (q := 24572216027685729599489) (r := 21313) (k := 60) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_92 : IsSafePrime 81760581420699160150019 := by
  apply safe_of_lucas_pair (q := 40880290710349580075009) (r := 17729) (k := 61) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_93 : IsSafePrime 159914824374988102959107 := by
  apply safe_of_lucas_pair (q := 79957412187494051479553) (r := 8669) (k := 63) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_94 : IsSafePrime 309610152533141114322947 := by
  apply safe_of_lucas_pair (q := 154805076266570557161473) (r := 1049) (k := 67) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_95 : IsSafePrime 479726026380890599325699 := by
  apply safe_of_lucas_pair (q := 239863013190445299662849) (r := 13003) (k := 64) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_96 : IsSafePrime 898430223365950001905667 := by
  apply safe_of_lucas_pair (q := 449215111682975000952833) (r := 761) (k := 69) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_97 : IsSafePrime 1553879933792997789925379 := by
  apply safe_of_lucas_pair (q := 776939966896498894962689) (r := 21059) (k := 65) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_98 : IsSafePrime 2460352937575085156335619 := by
  apply safe_of_lucas_pair (q := 1230176468787542578167809) (r := 521) (k := 71) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_99 : IsSafePrime 4650719328887357315219459 := by
  apply safe_of_lucas_pair (q := 2325359664443678657609729) (r := 63029) (k := 65) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_100 : IsSafePrime 7618948024299813846646787 := by
  apply safe_of_lucas_pair (q := 3809474012149906923323393) (r := 12907) (k := 68) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_101 : IsSafePrime 12887338131751261788176387 := by
  apply safe_of_lucas_pair (q := 6443669065875630894088193) (r := 2729) (k := 71) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_102 : IsSafePrime 22768889997155994397835267 := by
  apply safe_of_lucas_pair (q := 11384444998577997198917633) (r := 9643) (k := 70) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_103 : IsSafePrime 35200519763310335422889987 := by
  apply safe_of_lucas_pair (q := 17600259881655167711444993) (r := 3727) (k := 72) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_104 : IsSafePrime 66035211713207683845718019 := by
  apply safe_of_lucas_pair (q := 33017605856603841922859009) (r := 27967) (k := 70) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_105 : IsSafePrime 103910952089063673282166787 := by
  apply safe_of_lucas_pair (q := 51955476044531836641083393) (r := 5501) (k := 73) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_106 : IsSafePrime 178713237177718853467111427 := by
  apply safe_of_lucas_pair (q := 89356618588859426733555713) (r := 9461) (k := 73) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_107 : IsSafePrime 294316768678367768298389507 := by
  apply safe_of_lucas_pair (q := 147158384339183884149194753) (r := 15581) (k := 73) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_108 : IsSafePrime 533740749359858780632776707 := by
  apply safe_of_lucas_pair (q := 266870374679929390316388353) (r := 883) (k := 78) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_109 : IsSafePrime 939543145965813133136101379 := by
  apply safe_of_lucas_pair (q := 469771572982906566568050689) (r := 49739) (k := 73) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_110 : IsSafePrime 1655548352098508740436688899 := by
  apply safe_of_lucas_pair (q := 827774176049254370218344449) (r := 21911) (k := 75) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_111 : IsSafePrime 2913586783134982225365303299 := by
  apply safe_of_lucas_pair (q := 1456793391567491112682651649) (r := 38561) (k := 75) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_112 : IsSafePrime 4695467883383219714558787587 := by
  apply safe_of_lucas_pair (q := 2347733941691609857279393793) (r := 971) (k := 81) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_113 : IsSafePrime 8173547466414507850188455939 := by
  apply safe_of_lucas_pair (q := 4086773733207253925094227969) (r := 6761) (k := 79) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_114 : IsSafePrime 12344341544084978502924763139 := by
  apply safe_of_lucas_pair (q := 6172170772042489251462381569) (r := 10211) (k := 79) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_115 : IsSafePrime 18767364423697503308138676227 := by
  apply safe_of_lucas_pair (q := 9383682211848751654069338113) (r := 3881) (k := 81) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_116 : IsSafePrime 31823763275535498394965377027 := by
  apply safe_of_lucas_pair (q := 15911881637767749197482688513) (r := 6581) (k := 81) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_117 : IsSafePrime 50933253706183941759545901059 := by
  apply safe_of_lucas_pair (q := 25466626853091970879772950529) (r := 42131) (k := 79) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_118 : IsSafePrime 82090898855111779479248175107 := by
  apply safe_of_lucas_pair (q := 41045449427555889739624087553) (r := 1061) (k := 85) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_119 : IsSafePrime 136615871171370784516846125059 := by
  apply safe_of_lucas_pair (q := 68307935585685392258423062529) (r := 56503) (k := 80) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_120 : IsSafePrime 215389477577460021540700553219 := by
  apply safe_of_lucas_pair (q := 107694738788730010770350276609) (r := 89083) (k := 80) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_121 : IsSafePrime 390802196151903485532217278467 := by
  apply safe_of_lucas_pair (q := 195401098075951742766108639233) (r := 5051) (k := 85) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_122 : IsSafePrime 610149696862781802990905851907 := by
  apply safe_of_lucas_pair (q := 305074848431390901495452925953) (r := 3943) (k := 86) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_123 : IsSafePrime 1047916243255074402702108655619 := by
  apply safe_of_lucas_pair (q := 523958121627537201351054327809) (r := 1693) (k := 88) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_124 : IsSafePrime 1708047769204003434292066648067 := by
  apply safe_of_lucas_pair (q := 854023884602001717146033324033) (r := 5519) (k := 87) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_125 : IsSafePrime 2765558047763539534124643516419 := by
  apply safe_of_lucas_pair (q := 1382779023881769767062321758209) (r := 1117) (k := 90) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_126 : IsSafePrime 5170256574075390718116192321539 := by
  apply safe_of_lucas_pair (q := 2585128287037695359058096160769) (r := 8353) (k := 88) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_127 : IsSafePrime 9106905899002899992295407353859 := by
  apply safe_of_lucas_pair (q := 4553452949501449996147703676929) (r := 14713) (k := 88) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_128 : IsSafePrime 14861934399135722217767073480707 := by
  apply safe_of_lucas_pair (q := 7430967199567861108883536740353) (r := 96043) (k := 86) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_129 : IsSafePrime 26641707585460668896104052424707 := by
  apply safe_of_lucas_pair (q := 13320853792730334448052026212353) (r := 21521) (k := 89) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_130 : IsSafePrime 45158814693091387048045152567299 := by
  apply safe_of_lucas_pair (q := 22579407346545693524022576283649) (r := 36479) (k := 89) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_131 : IsSafePrime 69369208041395569084247325016067 := by
  apply safe_of_lucas_pair (q := 34684604020697784542123662508033) (r := 14009) (k := 91) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_132 : IsSafePrime 120233688375553273819302541131779 := by
  apply safe_of_lucas_pair (q := 60116844187776636909651270565889) (r := 24281) (k := 91) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_133 : IsSafePrime 190759132413641388080305648173059 := by
  apply safe_of_lucas_pair (q := 95379566206820694040152824086529) (r := 77047) (k := 90) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_134 : IsSafePrime 288172634105007961912117733359619 := by
  apply safe_of_lucas_pair (q := 144086317052503980956058866679809) (r := 14549) (k := 93) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_135 : IsSafePrime 533819551980484540620900751376387 := by
  apply safe_of_lucas_pair (q := 266909775990242270310450375688193) (r := 26951) (k := 93) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_136 : IsSafePrime 806027711338868238507919378743299 := by
  apply safe_of_lucas_pair (q := 403013855669434119253959689371649) (r := 20347) (k := 94) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_137 : IsSafePrime 1283714110177996495943794241306627 := by
  apply safe_of_lucas_pair (q := 641857055088998247971897120653313) (r := 64811) (k := 93) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_138 : IsSafePrime 2249604446430021601631086925840387 := by
  apply safe_of_lucas_pair (q := 1124802223215010800815543462920193) (r := 14197) (k := 96) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_139 : IsSafePrime 3430896349517702875150827225350147 := by
  apply safe_of_lucas_pair (q := 1715448174758851437575413612675073) (r := 5413) (k := 98) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_140 : IsSafePrime 5595013608594833256518480228777987 := by
  apply safe_of_lucas_pair (q := 2797506804297416628259240114388993) (r := 70619) (k := 95) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_141 : IsSafePrime 10727810117081448367516225051295747 := by
  apply safe_of_lucas_pair (q := 5363905058540724183758112525647873) (r := 33851) (k := 97) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_142 : IsSafePrime 20572701591103934956889996320047107 := by
  apply safe_of_lucas_pair (q := 10286350795551967478444998160023553) (r := 16229) (k := 99) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_143 : IsSafePrime 40024800051606115122856907006541827 := by
  apply safe_of_lucas_pair (q := 20012400025803057561428453503270913) (r := 15787) (k := 100) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_144 : IsSafePrime 69726804352903701171975785635905539 := by
  apply safe_of_lucas_pair (q := 34863402176451850585987892817952769) (r := 220019) (k := 97) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_145 : IsSafePrime 123286626775796678671963366942048259 := by
  apply safe_of_lucas_pair (q := 61643313387898339335981683471024129) (r := 12157) (k := 102) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_146 : IsSafePrime 232944741948539663048435677723099139 := by
  apply safe_of_lucas_pair (q := 116472370974269831524217838861549569) (r := 183761) (k := 99) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_147 : IsSafePrime 446731480375830095152051679903350787 := by
  apply safe_of_lucas_pair (q := 223365740187915047576025839951675393) (r := 352409) (k := 99) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_148 : IsSafePrime 871920506451381659855068385534541827 := by
  apply safe_of_lucas_pair (q := 435960253225690829927534192767270913) (r := 42989) (k := 103) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_149 : IsSafePrime 1702485179720917563715708325696897027 := by
  apply safe_of_lucas_pair (q := 851242589860458781857854162848448513) (r := 83939) (k := 103) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_150 : IsSafePrime 2762991530667052455172638253688815619 := by
  apply safe_of_lucas_pair (q := 1381495765333526227586319126844407809) (r := 68113) (k := 104) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_151 : IsSafePrime 4499571440931708476871001908797505539 := by
  apply safe_of_lucas_pair (q := 2249785720465854238435500954398752769) (r := 110923) (k := 104) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_152 : IsSafePrime 8858058440660415934273026737649483779 := by
  apply safe_of_lucas_pair (q := 4429029220330207967136513368824741889) (r := 853) (k := 112) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_153 : IsSafePrime 15518152717392307648043737747935985667 := by
  apply safe_of_lucas_pair (q := 7759076358696153824021868873967992833) (r := 47819) (k := 107) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_154 : IsSafePrime 24654972595645312140623495507260473347 := by
  apply safe_of_lucas_pair (q := 12327486297822656070311747753630236673) (r := 37987) (k := 108) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_155 : IsSafePrime 42326468175838110334236865029730205699 := by
  apply safe_of_lucas_pair (q := 21163234087919055167118432514865102849) (r := 260857) (k := 106) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_156 : IsSafePrime 69607931685517899188079833789524606979 := by
  apply safe_of_lucas_pair (q := 34803965842758949594039916894762303489) (r := 6703) (k := 112) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_157 : IsSafePrime 119041193927198725625504424091864530947 := by
  apply safe_of_lucas_pair (q := 59520596963599362812752212045932265473) (r := 45853) (k := 110) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_158 : IsSafePrime 219609493705945168255604474868446265347 := by
  apply safe_of_lucas_pair (q := 109804746852972584127802237434223132673) (r := 169181) (k := 109) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_159 : IsSafePrime 423047578845983615862150718919536541699 := by
  apply safe_of_lucas_pair (q := 211523789422991807931075359459768270849) (r := 20369) (k := 113) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Unconditional coverage by overlapping intervals from the prime certificates above. -/
theorem certifiedRange (n : ℕ) (hn : 24 ≤ n) (hbound : n < 423047578845983615862150718919536541699) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  let ps : List {p : ℕ // IsSafePrime p} :=
    [⟨_, safe_0⟩, ⟨_, safe_1⟩, ⟨_, safe_2⟩, ⟨_, safe_3⟩, ⟨_, safe_4⟩,
     ⟨_, safe_5⟩, ⟨_, safe_6⟩, ⟨_, safe_7⟩, ⟨_, safe_8⟩, ⟨_, safe_9⟩,
     ⟨_, safe_10⟩, ⟨_, safe_11⟩, ⟨_, safe_12⟩, ⟨_, safe_13⟩, ⟨_, safe_14⟩,
     ⟨_, safe_15⟩, ⟨_, safe_16⟩, ⟨_, safe_17⟩, ⟨_, safe_18⟩, ⟨_, safe_19⟩,
     ⟨_, safe_20⟩, ⟨_, safe_21⟩, ⟨_, safe_22⟩, ⟨_, safe_23⟩, ⟨_, safe_24⟩,
     ⟨_, safe_25⟩, ⟨_, safe_26⟩, ⟨_, safe_27⟩, ⟨_, safe_28⟩, ⟨_, safe_29⟩,
     ⟨_, safe_30⟩, ⟨_, safe_31⟩, ⟨_, safe_32⟩, ⟨_, safe_33⟩, ⟨_, safe_34⟩,
     ⟨_, safe_35⟩, ⟨_, safe_36⟩, ⟨_, safe_37⟩, ⟨_, safe_38⟩, ⟨_, safe_39⟩,
     ⟨_, safe_40⟩, ⟨_, safe_41⟩, ⟨_, safe_42⟩, ⟨_, safe_43⟩, ⟨_, safe_44⟩,
     ⟨_, safe_45⟩, ⟨_, safe_46⟩, ⟨_, safe_47⟩, ⟨_, safe_48⟩, ⟨_, safe_49⟩,
     ⟨_, safe_50⟩, ⟨_, safe_51⟩, ⟨_, safe_52⟩, ⟨_, safe_53⟩, ⟨_, safe_54⟩,
     ⟨_, safe_55⟩, ⟨_, safe_56⟩, ⟨_, safe_57⟩, ⟨_, safe_58⟩, ⟨_, safe_59⟩,
     ⟨_, safe_60⟩, ⟨_, safe_61⟩, ⟨_, safe_62⟩, ⟨_, safe_63⟩, ⟨_, safe_64⟩,
     ⟨_, safe_65⟩, ⟨_, safe_66⟩, ⟨_, safe_67⟩, ⟨_, safe_68⟩, ⟨_, safe_69⟩,
     ⟨_, safe_70⟩, ⟨_, safe_71⟩, ⟨_, safe_72⟩, ⟨_, safe_73⟩, ⟨_, safe_74⟩,
     ⟨_, safe_75⟩, ⟨_, safe_76⟩, ⟨_, safe_77⟩, ⟨_, safe_78⟩, ⟨_, safe_79⟩,
     ⟨_, safe_80⟩, ⟨_, safe_81⟩, ⟨_, safe_82⟩, ⟨_, safe_83⟩, ⟨_, safe_84⟩,
     ⟨_, safe_85⟩, ⟨_, safe_86⟩, ⟨_, safe_87⟩, ⟨_, safe_88⟩, ⟨_, safe_89⟩,
     ⟨_, safe_90⟩, ⟨_, safe_91⟩, ⟨_, safe_92⟩, ⟨_, safe_93⟩, ⟨_, safe_94⟩,
     ⟨_, safe_95⟩, ⟨_, safe_96⟩, ⟨_, safe_97⟩, ⟨_, safe_98⟩, ⟨_, safe_99⟩,
     ⟨_, safe_100⟩, ⟨_, safe_101⟩, ⟨_, safe_102⟩, ⟨_, safe_103⟩, ⟨_, safe_104⟩,
     ⟨_, safe_105⟩, ⟨_, safe_106⟩, ⟨_, safe_107⟩, ⟨_, safe_108⟩, ⟨_, safe_109⟩,
     ⟨_, safe_110⟩, ⟨_, safe_111⟩, ⟨_, safe_112⟩, ⟨_, safe_113⟩, ⟨_, safe_114⟩,
     ⟨_, safe_115⟩, ⟨_, safe_116⟩, ⟨_, safe_117⟩, ⟨_, safe_118⟩, ⟨_, safe_119⟩,
     ⟨_, safe_120⟩, ⟨_, safe_121⟩, ⟨_, safe_122⟩, ⟨_, safe_123⟩, ⟨_, safe_124⟩,
     ⟨_, safe_125⟩, ⟨_, safe_126⟩, ⟨_, safe_127⟩, ⟨_, safe_128⟩, ⟨_, safe_129⟩,
     ⟨_, safe_130⟩, ⟨_, safe_131⟩, ⟨_, safe_132⟩, ⟨_, safe_133⟩, ⟨_, safe_134⟩,
     ⟨_, safe_135⟩, ⟨_, safe_136⟩, ⟨_, safe_137⟩, ⟨_, safe_138⟩, ⟨_, safe_139⟩,
     ⟨_, safe_140⟩, ⟨_, safe_141⟩, ⟨_, safe_142⟩, ⟨_, safe_143⟩, ⟨_, safe_144⟩,
     ⟨_, safe_145⟩, ⟨_, safe_146⟩, ⟨_, safe_147⟩, ⟨_, safe_148⟩, ⟨_, safe_149⟩,
     ⟨_, safe_150⟩, ⟨_, safe_151⟩, ⟨_, safe_152⟩, ⟨_, safe_153⟩, ⟨_, safe_154⟩,
     ⟨_, safe_155⟩, ⟨_, safe_156⟩, ⟨_, safe_157⟩, ⟨_, safe_158⟩, ⟨_, safe_159⟩]
  exact coverChain ps 24 n hn (by dsimp only [ps]; decide) hbound

/-- The interval conjecture implies both infinitude and the consecutive-prime bound. -/
theorem necessary (h : type_of% @OMA.S_oeis_a005385.main) : H1 ∧ H2 := by
  constructor
  · intro m
    obtain ⟨p, hp, _, hprime, hhalf⟩ := h (2 * m + 24) (by omega)
    have hodd := hprime.eq_two_or_odd.resolve_left (by omega)
    refine ⟨(p-1)/2, by omega, hhalf, ?_⟩
    have heq : 2 * ((p-1)/2) + 1 = p := by omega
    simpa only [heq] using hprime
  · intro p r hp₀ _ hpr _ hgap
    obtain ⟨t, hpt, ht, hts⟩ := h p (by omega)
    by_contra! hbad
    exact hgap t hpt (by omega) hts

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005385.main := by
  classical
  intro h₁ h₂ n hn
  by_cases covered : n < 423047578845983615862150718919536541699
  · exact certifiedRange n hn covered
  have hlast : 423047578845983615862150718919536541699 ≤ n := by omega
  let p := Nat.findGreatest IsSafePrime n
  have hp : IsSafePrime p := Nat.findGreatest_spec hlast safe_159
  have hcut : 2 ^ 128 ≤ p :=
    le_trans (by decide : 2 ^ 128 ≤ 423047578845983615862150718919536541699) (Nat.le_findGreatest hlast safe_159)
  have hpn : p ≤ n := Nat.findGreatest_le n
  have hex : ∃ r : ℕ, n < r ∧ IsSafePrime r := by
    obtain ⟨q, hnq, hq, hq'⟩ := h₁ n
    exact ⟨2 * q + 1, by omega, hq', by simpa using hq⟩
  let r := Nat.find hex
  obtain ⟨hnr, hr⟩ : n < r ∧ IsSafePrime r := Nat.find_spec hex
  have hgap := h₂ p r hcut hp (by omega) hr (by
    intro t hpt htr ht
    by_cases htn : t ≤ n
    · exact Nat.findGreatest_is_greatest hpt htn ht
    · exact Nat.find_min hex htr ⟨by omega, ht⟩)
  exact ⟨r, hnr, by omega, hr⟩

end OMA.R_oeis_a005385_R2
