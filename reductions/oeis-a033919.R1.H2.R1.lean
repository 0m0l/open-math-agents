import OMAReductions.R_oeis_a033919_R1
import Mathlib

/-!
Soft reduction of the dual-Sierpiński leaf for `k ≡ 3 (mod 4)`.

Screen every odd `k = 4j+3 < 78557` for a prime witness with exponent `m ≤ 20`
(kernel `decide` on trial division). The 828 survivors are left as open hypotheses,
split at 40000 so agents can attack them in parallel. Same shape as
`oeis-a033919.R1.H1.R1`, without Brillhart–Lehmer–Selfridge certificates yet.
-/

namespace OMA.R_oeis_a033919_R1_H2_R1

/-- Candidates with no prime witness for `m ≤ 20`. -/
private def remaining : List ℕ := [
  287, 751, 1307, 1339, 1627, 1811, 2131, 2327, 2371, 2491, 2719, 2791,
  3023, 3223, 3347, 3571, 3863, 4183, 4283, 4315, 4339, 4367, 4411, 4471,
  4591, 4847, 5011, 5191, 5311, 5359, 5483, 5507, 5563, 5599, 5987, 6211,
  6379, 6407, 6415, 6439, 6503, 6723, 6767, 6803, 6887, 6971, 7159, 7163,
  7411, 7523, 7615, 7643, 7951, 7967, 8123, 8447, 8503, 8543, 8671, 8839,
  8987, 9103, 9323, 9499, 9575, 10043, 10307, 10415, 10579, 10639, 10699, 10711,
  10847, 11059, 11251, 11387, 11491, 11539, 11987, 12143, 12295, 12379, 12559, 12563,
  12571, 12619, 12623, 12743, 13051, 13103, 13411, 13427, 13579, 13591, 13771, 13975,
  13999, 14011, 14119, 14159, 14207, 14551, 14567, 14791, 14959, 15055, 15139, 15175,
  15563, 15571, 15623, 15683, 15691, 15767, 15839, 15947, 16043, 16127, 16279, 16295,
  16339, 16343, 16427, 16519, 16547, 16579, 16831, 16891, 16967, 17359, 17431, 17599,
  17603, 17659, 17851, 17911, 18091, 18107, 18143, 18259, 18391, 18527, 18587, 18599,
  18611, 18619, 18803, 18815, 18859, 19051, 19087, 19127, 19267, 19643, 19771, 19819,
  19843, 20191, 20663, 20719, 20795, 20911, 20983, 21071, 21143, 21199, 21299, 21683,
  21691, 21803, 21931, 22223, 22459, 22463, 22487, 22595, 22699, 22703, 22727, 22759,
  22763, 22787, 22819, 22823, 22907, 22951, 23147, 23251, 23299, 23327, 23359, 23379,
  23447, 23483, 23603, 23719, 23747, 23807, 23911, 23971, 24127, 24259, 24551, 24583,
  24631, 24743, 24811, 24863, 24923, 25039, 25171, 25255, 25367, 25499, 25523, 25555,
  25667, 25807, 25819, 25883, 25891, 26071, 26191, 26267, 26311, 26387, 26483, 26491,
  26551, 26599, 26687, 26783, 26791, 26987, 27047, 27167, 27191, 27247, 27467, 27667,
  27779, 27827, 27859, 27947, 27991, 28031, 28111, 28171, 28487, 28607, 28663, 28711,
  28759, 28783, 28831, 28939, 28943, 29195, 29327, 29431, 29487, 29539, 29783, 29867,
  29899, 29903, 30019, 30151, 30379, 30407, 30439, 30499, 30679, 30683, 30811, 30871,
  30983, 31099, 31111, 31699, 31943, 31951, 32003, 32131, 32147, 32387, 32611, 32663,
  32723, 32911, 32927, 33151, 33319, 33563, 33691, 33931, 34051, 34067, 34283, 34291,
  34459, 34607, 34703, 34891, 34919, 35003, 35063, 35267, 35423, 35551, 35579, 35611,
  35627, 35687, 35747, 35803, 35911, 36083, 36151, 36167, 36347, 36503, 36587, 36739,
  36811, 36979, 36983, 36991, 37039, 37063, 37099, 37103, 37171, 37231, 37267, 37339,
  37511, 37523, 37595, 37763, 37819, 37967, 38387, 38407, 38463, 39023, 39079, 39143,
  39151, 39199, 39271, 39347, 39515, 39679, 39743, 39751, 39923, 40039, 40043, 40051,
  40195, 40291, 40351, 40547, 40639, 40711, 40939, 40943, 41011, 41063, 41071, 41311,
  41359, 41423, 41567, 41851, 41999, 42031, 42047, 42139, 42227, 42271, 42535, 42787,
  42863, 42871, 42931, 42943, 42979, 42983, 43103, 43167, 43307, 43427, 43579, 43651,
  43671, 43759, 43847, 43891, 43907, 44131, 44159, 44179, 44207, 44211, 44299, 44315,
  44371, 44507, 44567, 44599, 44719, 44791, 44903, 44987, 45023, 45083, 45151, 45207,
  45323, 45455, 45559, 45647, 45739, 45779, 45979, 45983, 46007, 46331, 46351, 46399,
  46411, 46427, 46451, 46591, 46651, 46759, 46843, 46847, 46883, 47003, 47011, 47063,
  47179, 47195, 47327, 47507, 47543, 47603, 47659, 47687, 47719, 47911, 47927, 48091,
  48259, 48323, 48331, 48383, 48451, 48527, 48655, 48683, 48803, 48811, 48859, 48911,
  49255, 49279, 49343, 49639, 49691, 50063, 50207, 50267, 50311, 50363, 50431, 50447,
  50483, 50603, 50627, 50723, 50731, 50747, 50767, 50783, 50839, 50867, 50879, 50899,
  51203, 51287, 51491, 51803, 51887, 51931, 52267, 52291, 52307, 52339, 52343, 52351,
  52403, 52463, 52523, 52531, 52639, 52699, 52771, 52883, 53027, 53119, 53179, 53255,
  53359, 53467, 53507, 53675, 53747, 53791, 53899, 54207, 54451, 54571, 54587, 54679,
  54803, 54931, 54959, 54991, 55103, 55171, 55387, 55399, 55427, 55463, 55487, 55591,
  55763, 55891, 55907, 56027, 56243, 56311, 56419, 56755, 56867, 57083, 57151, 57383,
  57467, 57595, 57631, 57679, 57683, 57751, 57767, 57803, 57887, 58007, 58247, 58279,
  58291, 58343, 58427, 58463, 58579, 58775, 58791, 58819, 58967, 59011, 59071, 59123,
  59303, 59447, 59479, 59539, 59791, 59891, 59951, 59987, 60031, 60139, 60211, 60359,
  60443, 60451, 60563, 60739, 60767, 60799, 60863, 60947, 61111, 61243, 61703, 61967,
  62059, 62119, 62131, 62179, 62207, 62243, 62327, 62387, 62483, 62551, 62639, 62743,
  62747, 62915, 62959, 63031, 63079, 63103, 63139, 63223, 63347, 63619, 63623, 63691,
  63743, 63923, 63959, 63983, 64007, 64127, 64231, 64259, 64291, 64307, 64327, 64427,
  64459, 64531, 64567, 64643, 64711, 64787, 65123, 65239, 65491, 65551, 65599, 65663,
  65719, 65743, 65875, 65903, 65915, 65995, 65999, 66047, 66083, 66155, 66203, 66259,
  66271, 66307, 66383, 66439, 66471, 66503, 66547, 66559, 66647, 66659, 66683, 66715,
  66863, 67007, 67043, 67159, 67163, 67219, 67343, 67399, 67471, 67583, 67607, 67639,
  67703, 67999, 68011, 68087, 68123, 68267, 68291, 68299, 68323, 68399, 68423, 68543,
  68567, 68659, 68687, 68723, 68779, 68807, 68851, 69019, 69083, 69091, 69151, 69295,
  69323, 69343, 69383, 69439, 69443, 69499, 69543, 69579, 69667, 69679, 69743, 69767,
  69871, 69919, 69963, 69979, 70027, 70171, 70187, 70279, 70495, 70583, 70667, 70771,
  70831, 71095, 71119, 71363, 71483, 71491, 71539, 71719, 71755, 72199, 72287, 72455,
  72595, 72623, 72679, 72767, 72931, 72991, 73043, 73067, 73099, 73127, 73159, 73231,
  73279, 73303, 73403, 73499, 73547, 73583, 73703, 73715, 74131, 74179, 74191, 74231,
  74239, 74243, 74287, 74599, 74627, 74639, 74663, 74787, 74843, 74847, 74923, 74987,
  75031, 75087, 75407, 75459, 75623, 75631, 75743, 75767, 75787, 75799, 75827, 75887,
  75931, 75991, 76043, 76187, 76283, 76427, 76579, 76583, 76631, 76639, 76711, 76771,
  76883, 77047, 77059, 77087, 77131, 77243, 77279, 77311, 77359, 77419, 77675, 77783,
  77791, 77827, 77839, 77843, 77899, 78083, 78167, 78319, 78371, 78379, 78487, 78511]

private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun d => p % d != 0)

private theorem trialPrime_sound {p : ℕ} (hp : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1, fun d h₂ hroot hd => ?_⟩
  have hm : d ∈ List.range' 2 (p.sqrt - 1) := List.mem_range'_1.mpr (by omega)
  simpa [Nat.mod_eq_zero_of_dvd hd] using hp.2 d hm

/- Check divisibility only by primes below the fixed square-root bound of the small search. -/
private def smallDivisors : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
  751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
  919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem smallDivisors_sorted : smallDivisors.Pairwise (· ≤ ·) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem smallDivisors_complete :
    ((List.range' 2 1099).all fun d => !trialPrime d || smallDivisors.contains d) = true := by
  decide +kernel

private theorem mem_smallDivisors {d : ℕ} (hd : d.Prime) (hle : d ≤ 1100) :
    d ∈ smallDivisors := by
  have htrial : trialPrime d = true := by
    simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hd.two_le, fun q hq => ?_⟩
    have hq' := List.mem_range'_1.mp hq
    have h₂ := hd.two_le
    have hroot : q ≤ d.sqrt := by omega
    have hnp : ¬ q ∣ d := (Nat.prime_def_le_sqrt.mp hd).2 q (by omega) hroot
    have hne : d % q ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnp
    exact bne_iff_ne.mpr hne
  have hm : d ∈ List.range' 2 1099 := List.mem_range'_1.mpr ⟨hd.two_le, by omega⟩
  have h := List.all_eq_true.mp smallDivisors_complete d hm
  simpa [htrial, List.contains_iff_mem] using h

private def testDivisors (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if n < d * d then true else n % d != 0 && testDivisors n ds

private theorem testDivisors_sound {n d : ℕ} {ds : List ℕ}
    (hs : ds.Pairwise (· ≤ ·)) (ht : testDivisors n ds = true) (hd : d ∈ ds)
    (hle : d * d ≤ n) : n % d ≠ 0 := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.mp hs
    have hal : a ≤ d := by
      rcases List.mem_cons.mp hd with rfl | hm
      · exact le_rfl
      · exact hs₁ d hm
    have ha : a * a ≤ n := (Nat.mul_le_mul hal hal).trans hle
    simp only [testDivisors, if_neg (not_lt_of_ge ha), Bool.and_eq_true, bne_iff_ne] at ht
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ht.1
    · exact ih hs₂ ht.2 hd

private def fastTrialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 1210000) && testDivisors n smallDivisors

private theorem fastTrialPrime_sound {n : ℕ} (h : fastTrialPrime n = true) : n.Prime := by
  simp only [fastTrialPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hn
  have hprime : n.minFac.Prime := Nat.minFac_prime (by have := h.1.1; omega)
  have hsq := Nat.minFac_sq_le_self (by have := h.1.1; omega) hn
  have hle : n.minFac ≤ 1100 := by
    by_contra! hlarge
    have hbig := Nat.mul_le_mul (Nat.succ_le_of_lt hlarge) (Nat.succ_le_of_lt hlarge)
    change 1212201 ≤ n.minFac * n.minFac at hbig
    have hu : n.minFac * n.minFac ≤ 1210000 := by simpa only [pow_two] using hsq.trans h.1.2
    omega
  have hd := testDivisors_sound smallDivisors_sorted h.2 (mem_smallDivisors hprime hle)
    (by simpa only [pow_two] using hsq)
  exact hd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def smallWitness (k : ℕ) : Bool :=
  (List.range 21).any fun m => fastTrialPrime (k + 2 ^ m)

private def screenedBlock (b : ℕ) : Bool :=
  (List.range 256).all fun i =>
    let j := 256 * b + i
    (decide (19639 ≤ j) || smallWitness (4 * j + 3)) || remaining.contains (4 * j + 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock0 : screenedBlock 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock1 : screenedBlock 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock2 : screenedBlock 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock3 : screenedBlock 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock4 : screenedBlock 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock5 : screenedBlock 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock6 : screenedBlock 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock7 : screenedBlock 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock8 : screenedBlock 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock9 : screenedBlock 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock10 : screenedBlock 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock11 : screenedBlock 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock12 : screenedBlock 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock13 : screenedBlock 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock14 : screenedBlock 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock15 : screenedBlock 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock16 : screenedBlock 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock17 : screenedBlock 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock18 : screenedBlock 18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock19 : screenedBlock 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock20 : screenedBlock 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock21 : screenedBlock 21 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock22 : screenedBlock 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock23 : screenedBlock 23 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock24 : screenedBlock 24 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock25 : screenedBlock 25 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock26 : screenedBlock 26 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock27 : screenedBlock 27 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock28 : screenedBlock 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock29 : screenedBlock 29 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock30 : screenedBlock 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock31 : screenedBlock 31 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock32 : screenedBlock 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock33 : screenedBlock 33 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock34 : screenedBlock 34 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock35 : screenedBlock 35 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock36 : screenedBlock 36 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock37 : screenedBlock 37 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock38 : screenedBlock 38 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock39 : screenedBlock 39 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock40 : screenedBlock 40 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock41 : screenedBlock 41 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock42 : screenedBlock 42 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock43 : screenedBlock 43 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock44 : screenedBlock 44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock45 : screenedBlock 45 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock46 : screenedBlock 46 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock47 : screenedBlock 47 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock48 : screenedBlock 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock49 : screenedBlock 49 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock50 : screenedBlock 50 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock51 : screenedBlock 51 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock52 : screenedBlock 52 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock53 : screenedBlock 53 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock54 : screenedBlock 54 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock55 : screenedBlock 55 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock56 : screenedBlock 56 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock57 : screenedBlock 57 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock58 : screenedBlock 58 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock59 : screenedBlock 59 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock60 : screenedBlock 60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock61 : screenedBlock 61 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock62 : screenedBlock 62 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock63 : screenedBlock 63 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock64 : screenedBlock 64 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock65 : screenedBlock 65 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock66 : screenedBlock 66 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock67 : screenedBlock 67 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock68 : screenedBlock 68 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock69 : screenedBlock 69 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock70 : screenedBlock 70 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock71 : screenedBlock 71 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock72 : screenedBlock 72 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock73 : screenedBlock 73 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock74 : screenedBlock 74 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock75 : screenedBlock 75 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checkedBlock76 : screenedBlock 76 = true := by decide +kernel

private theorem checkedBlocks (b : Fin 77) : screenedBlock b = true := by
  fin_cases b
  · exact checkedBlock0
  · exact checkedBlock1
  · exact checkedBlock2
  · exact checkedBlock3
  · exact checkedBlock4
  · exact checkedBlock5
  · exact checkedBlock6
  · exact checkedBlock7
  · exact checkedBlock8
  · exact checkedBlock9
  · exact checkedBlock10
  · exact checkedBlock11
  · exact checkedBlock12
  · exact checkedBlock13
  · exact checkedBlock14
  · exact checkedBlock15
  · exact checkedBlock16
  · exact checkedBlock17
  · exact checkedBlock18
  · exact checkedBlock19
  · exact checkedBlock20
  · exact checkedBlock21
  · exact checkedBlock22
  · exact checkedBlock23
  · exact checkedBlock24
  · exact checkedBlock25
  · exact checkedBlock26
  · exact checkedBlock27
  · exact checkedBlock28
  · exact checkedBlock29
  · exact checkedBlock30
  · exact checkedBlock31
  · exact checkedBlock32
  · exact checkedBlock33
  · exact checkedBlock34
  · exact checkedBlock35
  · exact checkedBlock36
  · exact checkedBlock37
  · exact checkedBlock38
  · exact checkedBlock39
  · exact checkedBlock40
  · exact checkedBlock41
  · exact checkedBlock42
  · exact checkedBlock43
  · exact checkedBlock44
  · exact checkedBlock45
  · exact checkedBlock46
  · exact checkedBlock47
  · exact checkedBlock48
  · exact checkedBlock49
  · exact checkedBlock50
  · exact checkedBlock51
  · exact checkedBlock52
  · exact checkedBlock53
  · exact checkedBlock54
  · exact checkedBlock55
  · exact checkedBlock56
  · exact checkedBlock57
  · exact checkedBlock58
  · exact checkedBlock59
  · exact checkedBlock60
  · exact checkedBlock61
  · exact checkedBlock62
  · exact checkedBlock63
  · exact checkedBlock64
  · exact checkedBlock65
  · exact checkedBlock66
  · exact checkedBlock67
  · exact checkedBlock68
  · exact checkedBlock69
  · exact checkedBlock70
  · exact checkedBlock71
  · exact checkedBlock72
  · exact checkedBlock73
  · exact checkedBlock74
  · exact checkedBlock75
  · exact checkedBlock76

private theorem tested {j : ℕ} (hj : j < 19639) :
    (∃ m ≤ 20, (4 * j + 3 + 2 ^ m).Prime) ∨ 4 * j + 3 ∈ remaining := by
  let b : Fin 77 := ⟨j / 256, by omega⟩
  have h := List.all_eq_true.mp (checkedBlocks b) (j % 256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hindex : 256 * b.val + j % 256 = j := by
    dsimp [b]
    omega
  simp only [hindex, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hbig | hsmall) | hremaining
  · omega
  · obtain ⟨m, hrange, hm⟩ := List.any_eq_true.mp hsmall
    exact Or.inl ⟨m, Nat.lt_succ_iff.mp (List.mem_range.mp hrange), fastTrialPrime_sound hm⟩
  · exact Or.inr (List.contains_iff_mem.mp hremaining)

/-- Retained dual-Sierpiński candidates below 40000. -/
def H1 : Prop := ∀ k ∈ remaining, k < 40000 → ∃ m : ℕ, (k + 2 ^ m).Prime

/-- Retained dual-Sierpiński candidates at or above 40000. -/
def H2 : Prop := ∀ k ∈ remaining, 40000 ≤ k → ∃ m : ℕ, (k + 2 ^ m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a033919_R1.H2 := by
  intro hlo hhi k hmod hbound
  have heq : 4 * (k / 4) + 3 = k := by omega
  rcases tested (j := k / 4) (by omega) with h | h
  · obtain ⟨m, _, hp⟩ := h
    exact ⟨m, heq ▸ hp⟩
  · rw [heq] at h
    by_cases hk : k < 40000
    · exact hlo k h hk
    · exact hhi k h (by omega)

end OMA.R_oeis_a033919_R1_H2_R1
