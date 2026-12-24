import OMAReductions.R_oeis_a083863_R1_H1_R1

-- Reduction oeis-a083863.R1.H1.R1.H1.R1 of step oeis-a083863.R1.H1.R1.H1
-- Credit: @Genovia35

/-!
Reduction of oeis-a083863.R1.H1.R1.H1 (258 residue classes modulo 3^12 = 531441 for the
approximate-squaring recurrence `b ↦ b * ⌊b⌋` started at `n/3`).

The numerator map `g N = N * (N / 3)` has the fixed point `4` (the excluded start `4/3`), so the
class `n ≡ 4 (mod 3^K)` survives every finite modulus `3^K`: no residue computation closes it.
Near the fixed point the map is explicit: `g (4 + 3^(K+1) * t) = 4 + 3^K * (7 * t + 3^(K+1) * t^2)`,
and `7 * t + 3^(K+1) * t^2 ≡ t (mod 3)`. Hence from `n = 4 + 3^K * t` the numerator after `K` steps
is `≡ 4 + t (mod 3)`, which is divisible by `3` exactly when `t ≡ 2 (mod 3)`.

* `H1`: the half `t ≡ 2 (mod 3)` of the fixed-point class, for every depth `K` (an induction on `K`).
* `H2`: the other half `t ≡ 1 (mod 3)` of the class `n ≡ 4 (mod 3^12)`.
* `H3`: the other 257 classes modulo 3^12 of the parent hypothesis.
-/

namespace OMA.R_oeis_a083863_R1_H1_R1_H1_R1

def H1 : Prop := ∀ K t : ℕ, t % 3 = 2 →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b (4 + 3 ^ K * t) k = (m : ℚ)

def H2 : Prop := ∀ K t : ℕ, 12 ≤ K → t % 3 = 1 →
  ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b (4 + 3 ^ K * t) k = (m : ℚ)

def H3 : Prop := ∀ n : ℕ, 6 ≤ n → n % 531441 ∈ ([177151,59053,236200,19687,196834,137785,314932,203395,380542,144346,498640,45931,400225,282127,459274,2191,179338,120289,474583,277753,454900,159655,513949,8752,185899,126850,303997,225265,402412,107167,461461,733,177880,295978,473125,197563,374710,79465,256612,191002,368149,250051,427198,230368,407515,171319,525613,5107,182254,64156,241303,221620,398767,103522,280669,18229,195376,136327,490621,293791,470938,175693,529987,78772,255919,137821,492115,216553,393700,157504,511798,203431,380578,262480,439627,45967,223114,282163,459310,80959,435253,317155,494302,41593,218740,336838,513985,67837,422131,126886,481180,107203,284350,166252,520546,8059,185206,303304,480451,47425,401719,283621,460768,250816,427963,132718,309865,34303,211450,93352,270499,84604,261751,143653,497947,45238,399532,104287,458581,215824,392971,156775,511069,235507,412654,176458,353605,59863,414157,296059,473206,197644,374791,256693,433840,33619,387913,269815,446962,289498,466645,171400,525694,261067,438214,142969,497263,103603,457897,162652,516946,11749,188896,70798,425092,31432,385726,326677,503824,185251,362398,126202,480496,47470,224617,106519,460813,73714,428008,309910,487057,211495,388642,270544,447691,64966,419260,124015,301162,45283,399577,163381,517675,12478,366772,130576,307723,288040,465187,347089,524236,877,355171,59926,414220,40243,394537,158341,335488,263317,440464,145219,322366,46804,223951,105853,283000,9625,363919,127723,304870,226138,403285,108040,285187,75235,252382,134284,488578,35869,390163,94918,449212,21289,375583,139387,493681,40972,395266,100021,277168,86899,264046,145948,323095,106582,460876,165631,342778,23476,377770,141574,495868,43159,397453,102208,279355,10354,187501,128452,482746,49720,226867,167818,344965,236425,413572] : List ℕ) → ∃ k : ℕ, ∃ m : ℤ, OMA.S_oeis_a083863.b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a083863_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn hmem
  rcases List.mem_cons.1 hmem with h4 | hrest
  · have hpos : n - 4 ≠ 0 := by omega
    obtain ⟨j, t, ht, hjt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos 3 (by norm_num)
    have hn' : n = 4 + 3 ^ j * t := by omega
    have hdiv : 3 ^ 12 ∣ 3 ^ j * t := by
      rw [← hjt]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hj : 12 ≤ j := by
      by_contra hlt
      have h13 : 3 ^ (j + 1) ∣ 3 ^ j * t := (pow_dvd_pow 3 (by omega)).trans hdiv
      rw [pow_succ] at h13
      exact ht (Nat.dvd_of_mul_dvd_mul_left (by positivity) h13)
    have h12 : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases h12 with h | h
    · rw [hn']; exact h2 j t hj h
    · rw [hn']; exact h1 j t h
  · exact h3 n hn hrest

end OMA.R_oeis_a083863_R1_H1_R1_H1_R1
