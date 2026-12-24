import OMAReductions.R_oeis_a065515_R1_H2_R1_H2_R1

-- Credit: @Cameron-Lyons
/-!
# The short prime intervals for the first 1021 cube thresholds

For the finite step of @para1lel's reduction of Chayim Lowen's
conjecture (https://oeis.org/A065515), put N = max(s²,c³).
We cover 27 ≤ N < 1024³ by 170 intervals. In each interval
a ≤ s ≤ b and u ≤ c ≤ v. Count primes only in (a,b+v+⌊v/4⌋]
and in (0,u], so monotonicity covers the whole interval at once.
The endpoints, the coverage and both prime counts are all checked
by reduction in Lean. The list need not be assumed correct.
-/

namespace CubeWindows
open Nat

/-- Use a single gcd above 190, since any composite below 190²
has a prime divisor less than 190. -/
def bit (n : ℕ) : ℕ :=
  if 190 < n ∧ n < 190^2 then
    if n.gcd (factorial 190) = 1 then 1 else 0
  else if n.Prime then 1 else 0

theorem bit_eq (n : ℕ) : bit n = if n.Prime then 1 else 0 := by
  unfold bit
  split
  · rename_i h
    have e : n.gcd (factorial 190) = 1 ↔ n.Prime := by
      change Coprime n (factorial 190) ↔ _
      rw [coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hm
        by_contra hn
        exact (not_le.mpr (lt_of_le_of_lt (minFac_sq_le_self (by omega) hn) h.2))
          (Nat.pow_le_pow_left hm.le 2)
      · intro hp
        rw [hp.minFac_eq]; exact h.1
    simp only [e]
  · rfl

def tally (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally i n + bit (i+n+1)

theorem counted (i n : ℕ) :
    primeCounting (i+n) = primeCounting i + tally i n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [← Nat.add_assoc, show primeCounting (i+n+1) =
        primeCounting (i+n) + if (i+n+1).Prime then 1 else 0 from
          Nat.count_succ Nat.Prime (i+n+1), ih, tally, bit_eq, Nat.add_assoc]

abbrev Box := ℕ × ℕ × ℕ × ℕ

def verify : ℕ → List Box → Bool
  | l, [] => decide (1024^3 ≤ l)
  | l, (a,b,u,v)::t =>
    decide (a^2 ≤ l ∧ u^3 ≤ l ∧ a ≤ b ∧
      tally a (b+v+v/4-a) ≤ tally 0 u) &&
    verify (min ((b+1)^2) ((v+1)^3)) t

theorem sound (xs : List Box) (s c : ℕ)
    (h₁ : c^3 < (s+1)^2) (h₂ : s^2 < (c+1)^3)
    (h₃ : max (s^2) (c^3) < 1024^3)
    (l : ℕ) (h : verify l xs = true) (hl : l ≤ max (s^2) (c^3)) :
    primeCounting (s+c+c/4) ≤ primeCounting s + primeCounting c := by
  induction xs generalizing l with
  | nil =>
    simp only [verify,decide_eq_true_eq] at h
    omega
  | cons z xs ih =>
    obtain ⟨a,b,u,v⟩ := z
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ha,hu,hab,ht⟩,hr⟩ := h
    rcases le_or_gt (min ((b+1)^2) ((v+1)^3)) (max (s^2) (c^3)) with hi|hi
    · exact ih _ hr hi
    have he : max (s^2) (c^3) < (s+1)^2 ∧ max (s^2) (c^3) < (c+1)^3 :=
      ⟨max_lt (pow_lt_pow_left₀ (by omega) (by omega) (by decide)) h₁,
       max_lt h₂ (pow_lt_pow_left₀ (by omega) (by omega) (by decide))⟩
    have hs : a ≤ s := by
      by_contra! hh
      exact (not_le.mpr (ha.trans_lt (hl.trans_lt he.1))) (Nat.pow_le_pow_left hh 2)
    have hc : u ≤ c := by
      by_contra! hh
      exact (not_le.mpr (hu.trans_lt (hl.trans_lt he.2))) (Nat.pow_le_pow_left hh 3)
    have hs' : s ≤ b := by
      by_contra! hh
      exact (not_le.mpr ((le_max_left _ _).trans_lt (lt_min_iff.mp hi).1))
        (Nat.pow_le_pow_left hh 2)
    have hc' : c ≤ v := by
      by_contra! hh
      exact (not_le.mpr ((le_max_right _ _).trans_lt (lt_min_iff.mp hi).2))
        (Nat.pow_le_pow_left hh 3)
    have e := counted a (b+v+v/4-a)
    rw [Nat.add_sub_of_le (by omega)] at e
    have e' := counted 0 u
    rw [zero_add,show primeCounting 0 = 0 by decide,zero_add] at e'
    exact (monotone_primeCounting (show s+c+c/4 ≤ b+v+v/4 by omega)).trans
      (by rw [e]; exact Nat.add_le_add (monotone_primeCounting hs) (ht.trans (by rw [← e']; exact monotone_primeCounting hc)))

def boxes : List Box := [
  (5,7,3,3), (8,11,4,4), (11,15,5,6), (16,20,6,7),
  (21,29,7,9), (30,34,9,10), (35,39,10,11), (40,45,11,12),
  (46,53,12,14), (54,63,14,15), (64,75,16,17), (76,85,17,19),
  (86,103,19,22), (104,120,22,24), (121,140,24,26), (140,156,27,29),
  (157,182,29,32), (183,207,32,35), (208,225,35,36), (225,235,37,38),
  (236,260,38,40), (261,283,40,43), (284,324,43,47), (325,358,47,50),
  (359,390,50,53), (391,420,53,56), (421,450,56,58), (451,491,58,62),
  (492,535,62,65), (536,561,65,68), (562,585,68,70), (586,610,70,72),
  (611,649,72,75), (650,710,75,79), (711,759,79,83), (760,820,83,87),
  (821,869,87,91), (870,921,91,94), (922,969,94,97), (970,1003,97,100),
  (1004,1052,100,103), (1053,1123,103,108), (1124,1186,108,112), (1187,1280,112,117),
  (1281,1341,117,121), (1342,1414,121,125), (1414,1448,126,128), (1449,1499,128,131),
  (1500,1578,131,135), (1579,1656,135,139), (1656,1749,140,145), (1750,1839,145,150),
  (1840,1918,150,154), (1919,2014,154,159), (2015,2103,159,164), (2104,2182,164,168),
  (2183,2261,168,172), (2262,2336,172,176), (2337,2436,176,181), (2437,2544,181,186),
  (2545,2619,186,190), (2620,2685,190,193), (2686,2776,193,197), (2777,2925,197,204),
  (2926,3065,204,211), (3066,3196,211,216), (3196,3294,217,221), (3295,3362,221,224),
  (3363,3474,224,229), (3475,3588,229,234), (3589,3714,234,239), (3715,3846,239,245),
  (3847,3960,245,250), (3961,4102,250,256), (4103,4255,256,262), (4256,4397,262,268),
  (4398,4565,268,275), (4566,4708,275,280), (4709,4872,280,287), (4873,5045,287,294),
  (5046,5215,294,300), (5216,5360,300,306), (5361,5473,306,310), (5474,5633,310,316),
  (5634,5794,316,322), (5795,5942,322,328), (5943,6134,328,335), (6135,6306,335,341),
  (6307,6477,341,347), (6478,6660,347,354), (6661,6856,354,360), (6857,7076,360,368),
  (7077,7272,368,375), (7273,7460,375,381), (7461,7633,381,387), (7634,7836,387,394),
  (7837,8070,394,402), (8071,8268,402,408), (8269,8480,408,415), (8481,8671,415,422),
  (8672,8861,422,428), (8862,9075,428,435), (9076,9277,435,441), (9278,9500,441,448),
  (9501,9734,448,455), (9735,9953,455,462), (9954,10248,462,471), (10249,10518,471,480),
  (10519,10825,480,489), (10826,11120,489,498), (11121,11410,498,506), (11411,11699,506,515),
  (11700,11925,515,521), (11926,12148,521,528), (12149,12374,528,535), (12375,12583,535,540),
  (12583,12866,541,549), (12867,13133,549,556), (13134,13436,556,565), (13437,13744,565,573),
  (13745,14043,573,582), (14044,14353,582,590), (14354,14583,590,596), (14584,14827,596,603),
  (14828,15096,603,610), (15097,15331,610,617), (15332,15664,617,626), (15665,16035,626,635),
  (16036,16396,635,645), (16397,16733,645,654), (16734,17092,654,663), (17093,17414,663,671),
  (17415,17693,671,678), (17693,18097,679,689), (18098,18545,689,700), (18546,19000,700,712),
  (19001,19330,712,720), (19331,19640,720,727), (19641,20017,727,737), (20018,20386,737,746),
  (20387,20757,746,755), (20758,21109,755,763), (21110,21467,763,772), (21468,21793,772,780),
  (21794,22145,780,788), (22146,22565,788,798), (22566,22903,798,806), (22904,23212,806,813),
  (23213,23653,813,823), (23653,24104,824,834), (24105,24615,834,846), (24616,25082,846,856),
  (25083,25490,856,866), (25491,25899,866,875), (25900,26330,875,885), (26331,26800,885,895),
  (26801,27306,895,906), (27307,27725,906,916), (27726,28087,916,924), (28088,28549,924,934),
  (28550,29006,934,944), (29007,29519,944,955), (29520,30039,955,966), (30040,30502,966,976),
  (30503,31004,976,986), (31005,31447,986,996), (31448,31894,996,1005), (31895,32313,1005,1014),
  (32314,32683,1014,1022), (32684,32767,1022,1023)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : verify 27 boxes = true := by decide +kernel

end CubeWindows

theorem OMA.solution : OMA.R_oeis_a065515_R1_H2_R1_H2_R1.H1 := by
  intro s c hc hmax h₁ h₂
  apply CubeWindows.sound _ s c h₁ h₂ _ 27 CubeWindows.checked
  · exact (show 3^3 ≤ c^3 from Nat.pow_le_pow_left hc 3).trans (le_max_right _ _)
  · have h : c^3 < 1024^3 := Nat.pow_lt_pow_left hmax (by decide)
    exact max_lt (h₂.trans_le (Nat.pow_le_pow_left hmax 3)) h
