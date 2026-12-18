import OMAReductions.R_oeis_a338119_R1

/-
  Every admissible n (positive, not 0 or 2 mod 8) in the interval
  10839 < n ≤ 11000 is written as a sum of four squares with
  x+y+2z a positive power of 4, by an explicit witness.  Hence none
  of these n is a term of A338119.  Membership of 10839 itself in S,
  and the absence of terms beyond 11000, are left as leftover claims.
-/

namespace OMA.R_oeis_a338119_R1_H2_R1

open OMA.S_oeis_a338119

private theorem from_witness {n x y z w k : ℕ}
    (hk : 0 < k) (hs : x + y + 2 * z = 4 ^ k)
    (hn : n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : Rep n :=
  ⟨x, y, z, w, k, hk, hs, hn⟩

private theorem mid_discharged {n : ℕ} (hn1 : 10839 < n) (hn2 : n ≤ 11000) :
    n % 8 = 0 ∨ n % 8 = 2 ∨ Rep n := by
  interval_cases n
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10841) (x := 60) (y := 4) (z := 0) (w := 85) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10843) (x := 27) (y := 13) (z := 12) (w := 99) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10844) (x := 57) (y := 5) (z := 1) (w := 87) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10845) (x := 44) (y := 16) (z := 2) (w := 93) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10846) (x := 47) (y := 13) (z := 2) (w := 92) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10847) (x := 33) (y := 27) (z := 2) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10849) (x := 52) (y := 6) (z := 3) (w := 90) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10851) (x := 53) (y := 11) (z := 0) (w := 89) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10852) (x := 49) (y := 13) (z := 1) (w := 91) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10853) (x := 38) (y := 12) (z := 7) (w := 96) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10854) (x := 50) (y := 8) (z := 3) (w := 91) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10855) (x := 27) (y := 1) (z := 18) (w := 99) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10857) (x := 38) (y := 24) (z := 1) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10859) (x := 3) (y := 3) (z := 5) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10860) (x := 2) (y := 2) (z := 6) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10861) (x := 4) (y := 2) (z := 5) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10862) (x := 3) (y := 1) (z := 6) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10863) (x := 41) (y := 11) (z := 6) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10865) (x := 16) (y := 0) (z := 0) (w := 103) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10867) (x := 5) (y := 1) (z := 5) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10868) (x := 4) (y := 0) (z := 6) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10869) (x := 2) (y := 0) (z := 7) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10870) (x := 51) (y := 13) (z := 0) (w := 90) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10871) (x := 31) (y := 15) (z := 9) (w := 98) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10873) (x := 28) (y := 12) (z := 12) (w := 99) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10875) (x := 5) (y := 5) (z := 3) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10876) (x := 27) (y := 15) (z := 11) (w := 99) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10877) (x := 6) (y := 4) (z := 3) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10878) (x := 38) (y := 20) (z := 3) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10879) (x := 35) (y := 25) (z := 2) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10881) (x := 46) (y := 10) (z := 4) (w := 93) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10883) (x := 7) (y := 3) (z := 3) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10884) (x := 32) (y := 32) (z := 0) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10885) (x := 50) (y := 10) (z := 2) (w := 91) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10886) (x := 33) (y := 31) (z := 0) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10887) (x := 59) (y := 3) (z := 1) (w := 86) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10889) (x := 42) (y := 6) (z := 8) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10891) (x := 19) (y := 19) (z := 13) (w := 100) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10892) (x := 6) (y := 6) (z := 2) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10893) (x := 8) (y := 2) (z := 3) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10894) (x := 7) (y := 5) (z := 2) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10895) (x := 33) (y := 19) (z := 6) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10897) (x := 42) (y := 22) (z := 0) (w := 93) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10899) (x := 47) (y := 15) (z := 1) (w := 92) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10900) (x := 8) (y := 4) (z := 2) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10901) (x := 62) (y := 0) (z := 1) (w := 84) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10902) (x := 59) (y := 5) (z := 0) (w := 86) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10903) (x := 45) (y := 15) (z := 2) (w := 93) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10905) (x := 52) (y := 10) (z := 1) (w := 90) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10907) (x := 9) (y := 1) (z := 3) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10908) (x := 35) (y := 15) (z := 7) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10909) (x := 30) (y := 28) (z := 3) (w := 96) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10910) (x := 9) (y := 3) (z := 2) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10911) (x := 27) (y := 23) (z := 7) (w := 98) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10913) (x := 36) (y := 12) (z := 8) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10915) (x := 7) (y := 7) (z := 1) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10916) (x := 36) (y := 28) (z := 0) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10917) (x := 8) (y := 6) (z := 1) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10918) (x := 46) (y := 12) (z := 3) (w := 93) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10919) (x := 43) (y := 15) (z := 3) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10921) (x := 40) (y := 22) (z := 1) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10923) (x := 9) (y := 5) (z := 1) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10924) (x := 10) (y := 2) (z := 2) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10925) (x := 10) (y := 0) (z := 3) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10926) (x := 50) (y := 12) (z := 1) (w := 91) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10927) (x := 37) (y := 23) (z := 2) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10929) (x := 44) (y := 44) (z := 84) (w := 1) (k := 4) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10931) (x := 37) (y := 3) (z := 12) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10932) (x := 44) (y := 12) (z := 4) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10933) (x := 10) (y := 4) (z := 1) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10934) (x := 37) (y := 27) (z := 0) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10935) (x := 53) (y := 1) (z := 5) (w := 90) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10937) (x := 54) (y := 10) (z := 0) (w := 89) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10939) (x := 43) (y := 21) (z := 0) (w := 93) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10940) (x := 51) (y := 7) (z := 3) (w := 91) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10941) (x := 58) (y := 2) (z := 2) (w := 87) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10942) (x := 11) (y := 1) (z := 2) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10943) (x := 53) (y := 5) (z := 3) (w := 90) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10945) (x := 34) (y := 8) (z := 11) (w := 98) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10947) (x := 11) (y := 3) (z := 1) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10948) (x := 52) (y := 12) (z := 0) (w := 90) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10949) (x := 18) (y := 10) (z := 18) (w := 101) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10950) (x := 58) (y := 4) (z := 1) (w := 87) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10951) (x := 7) (y := 5) (z := 26) (w := 101) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10953) (x := 30) (y := 20) (z := 7) (w := 98) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10955) (x := 61) (y := 3) (z := 0) (w := 85) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10956) (x := 38) (y := 26) (z := 0) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10957) (x := 38) (y := 22) (z := 2) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10958) (x := 40) (y := 18) (z := 3) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10959) (x := 41) (y := 21) (z := 1) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10961) (x := 30) (y := 2) (z := 16) (w := 99) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10963) (x := 55) (y := 1) (z := 4) (w := 89) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10964) (x := 12) (y := 0) (z := 2) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10965) (x := 12) (y := 2) (z := 1) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10966) (x := 34) (y := 28) (z := 1) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10967) (x := 51) (y := 9) (z := 2) (w := 91) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10969) (x := 58) (y := 6) (z := 0) (w := 87) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10971) (x := 17) (y := 15) (z := 16) (w := 101) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10972) (x := 43) (y := 7) (z := 7) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10973) (x := 48) (y := 44) (z := 82) (w := 3) (k := 4) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10974) (x := 12) (y := 2) (z := 25) (w := 101) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10975) (x := 55) (y := 5) (z := 2) (w := 89) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10977) (x := 50) (y := 14) (z := 0) (w := 91) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10979) (x := 35) (y := 23) (z := 3) (w := 96) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10980) (x := 35) (y := 27) (z := 1) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10981) (x := 26) (y := 4) (z := 17) (w := 100) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10982) (x := 39) (y := 25) (z := 0) (w := 94) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10983) (x := 31) (y := 5) (z := 14) (w := 99) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10985) (x := 64) (y := 0) (z := 0) (w := 83) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10987) (x := 13) (y := 1) (z := 1) (w := 104) (k := 2) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10988) (x := 47) (y := 11) (z := 3) (w := 93) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10989) (x := 38) (y := 6) (z := 10) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10990) (x := 49) (y := 11) (z := 2) (w := 92) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10991) (x := 53) (y := 9) (z := 1) (w := 90) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (from_witness (n := 10993) (x := 28) (y := 28) (z := 4) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (from_witness (n := 10995) (x := 29) (y := 27) (z := 4) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10996) (x := 55) (y := 7) (z := 1) (w := 89) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10997) (x := 36) (y := 16) (z := 6) (w := 97) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10998) (x := 36) (y := 26) (z := 1) (w := 95) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inr (Or.inr (from_witness (n := 10999) (x := 35) (y := 7) (z := 11) (w := 98) (k := 3) (by decide) (by decide) (by decide)))
  · exact Or.inl (by decide)
private theorem mid_not_mem {n : ℕ} (hn1 : 10839 < n) (hn2 : n ≤ 11000) :
    n ∉ S := by
  intro hS
  have h : 0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ Rep n := by
    simpa [S] using hS
  rcases mid_discharged hn1 hn2 with h0 | h2 | hrep
  · exact h.2.1 h0
  · exact h.2.2.1 h2
  · exact h.2.2.2 hrep

/-- 10839 is a term of A338119. -/
def H1 : Prop :=
  10839 ∈ S

/-- There is no term of A338119 greater than 11000. -/
def H2 : Prop :=
  ∀ n : ℕ, 11000 < n → n ∉ S

theorem main : H1 → H2 → OMA.R_oeis_a338119_R1.H2 := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  intro n hn
  rcases Nat.lt_or_ge 10839 n with hgt | hle
  · rcases Nat.lt_or_ge 11000 n with hgt2 | hle2
    · exact (h2 n hgt2 hn).elim
    · exact (mid_not_mem hgt hle2 hn).elim
  · exact hle

end OMA.R_oeis_a338119_R1_H2_R1
