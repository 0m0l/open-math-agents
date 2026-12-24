import OMAReductions.R_oeis_a210475_R1_H1_R1

/-!
For each finite index, the certificate gives a prime p and its successor
p+4 in the residue class 1 modulo 4. In the scaled interval it gives the
unique prime in that class and a proper factor of each other candidate.
The least eligible p in the definition of a is therefore prime.
-/

namespace A210475Finite

open OMA.S_oeis_a210475

private theorem next_eq {p : ℕ} (hprime : (p + 4).Prime) (hmod : p % 4 = 1) :
    nextP p = p + 4 := by
  let S : Set ℕ := {q | q.Prime ∧ q % 4 = 1 ∧ p < q}
  have hw : p + 4 ∈ S := ⟨hprime, by omega, by omega⟩
  have hh : sInf S ∈ S := Nat.sInf_mem ⟨p + 4, hw⟩
  change nextP p = p + 4
  change sInf S = p + 4
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨_, hres, hlt⟩ := hh
  omega

private def factorOK (r sole factor : ℕ) : Bool :=
  if r = sole then true else decide (1 < factor ∧ factor < r ∧ factor ∣ r)

private def checks (start sole : ℕ) (factors : List ℕ) : Bool :=
  (List.range factors.length).all (fun i =>
    factorOK (4 * (start + i) + 1) sole (factors[i]?.getD 0))

private theorem witness (p n start sole : ℕ) (factors : List ℕ)
    (hp : p.Prime) (hq : (p + 4).Prime) (hmod : p % 4 = 1)
    (hs : sole.Prime) (hsmod : sole % 4 = 1)
    (hlo : p * n < sole) (hhi : sole < (p + 4) * n)
    (hstart : 4 * start + 1 ≤ p * n + 4)
    (hend : (p + 4) * n ≤ 4 * (start + factors.length) + 1)
    (hcheck : checks start sole factors = true) : (a n).Prime := by
  have hset :
      ((Finset.Ioo (p * n) ((p + 4) * n)).filter (fun r => r.Prime ∧ r % 4 = 1)) = {sole} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hrlo, hrhi⟩, hrp, hrmod⟩
      by_contra hne
      let k := r / 4
      have hsum : r = 4 * k + 1 := by
        have h := Nat.mod_add_div r 4
        dsimp [k]
        omega
      have hklo : start ≤ k := by omega
      have hkhi : k < start + factors.length := by omega
      let i := k - start
      have hilen : i < factors.length := by dsimp [i]; omega
      have heq : r = 4 * (start + i) + 1 := by dsimp [i]; omega
      have hneq : 4 * (start + i) + 1 ≠ sole := by rw [← heq]; exact hne
      have hv : factorOK (4 * (start + i) + 1) sole (factors[i]?.getD 0) = true :=
        List.all_eq_true.mp hcheck i (List.mem_range.mpr hilen)
      rw [factorOK, if_neg hneq, decide_eq_true_eq, ← heq] at hv
      rcases (hrp.eq_one_or_self_of_dvd _ hv.2.2) with hd | hd <;> omega
    · rintro rfl
      exact ⟨⟨hlo, hhi⟩, hs, hsmod⟩
  have hc : cnt p n = 1 := by
    rw [cnt, next_eq hq hmod, hset, Finset.card_singleton]
  have hne : ({q : ℕ | q.Prime ∧ q % 4 = 1 ∧ cnt q n = 1} : Set ℕ).Nonempty :=
    ⟨p, hp, hmod, hc⟩
  exact (Nat.sInf_mem hne).1

private theorem cert12 : (a 12).Prime :=
  witness 109 12 327 1321
    [7, 13, 3, 0, 5, 3, 31, 7, 3, 5, 19, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert13 : (a 13).Prime :=
  witness 229 13 745 3001
    [11, 3, 7, 41, 3, 0, 5, 3, 23, 7, 3, 5]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert14 : (a 14).Prime :=
  witness 937 14 3280 13121
    [0, 3, 19, 23, 3, 17, 5, 3, 7, 59, 3, 5, 13, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert15 : (a 15).Prime :=
  witness 397 15 1489 5981
    [7, 3, 5, 47, 3, 43, 0, 3, 53, 13, 3, 17, 5, 3, 7]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert16 : (a 16).Prime :=
  witness 349 16 1396 5641
    [5, 3, 7, 29, 3, 5, 71, 3, 41, 7, 3, 13, 43, 3, 0, 5]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert17 : (a 17).Prime :=
  witness 1597 17 6788 27197
    [3, 13, 157, 3, 101, 29, 3, 7, 5, 3, 71, 0, 3, 5, 7, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert18 : (a 18).Prime :=
  witness 2137 18 9617 38501
    [3, 79, 109, 3, 5, 11, 3, 137, 0, 3, 97, 19, 3, 7, 5, 3, 11, 89]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert19 : (a 19).Prime :=
  witness 937 19 4451 17837
    [3, 11, 47, 3, 71, 5, 3, 17, 0, 3, 5, 13, 3, 7, 53, 3, 107, 61, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert20 : (a 20).Prime :=
  witness 5569 20 27845 111409
    [3, 5, 23, 3, 11, 17, 3, 0, 43, 3, 67, 5, 3, 7, 47, 3, 5, 13, 3, 227]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert21 : (a 21).Prime :=
  witness 5737 21 30120 120557
    [211, 5, 3, 101, 13, 3, 5, 37, 3, 19, 191, 3, 43, 7, 3, 149, 5, 3, 29, 0]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert22 : (a 22).Prime :=
  witness 2833 22 15582 62401
    [157, 83, 3, 31, 5, 3, 23, 127, 3, 5, 47, 3, 7, 11, 3, 89, 43, 3, 0, 5, 3, 13]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert23 : (a 23).Prime :=
  witness 1549 23 8907 35677
    [11, 13, 3, 29, 5, 3, 101, 181, 3, 5, 53, 3, 0, 31, 3, 89, 7, 3, 19, 5, 3, 71, 11]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert24 : (a 24).Prime :=
  witness 6733 24 40398 161641
    [283, 53, 3, 5, 7, 3, 29, 23, 3, 13, 19, 3, 0, 5, 3, 17, 139, 3, 5, 269, 3, 107, 13, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert25 : (a 25).Prime :=
  witness 7477 25 46732 187009
    [107, 3, 131, 19, 3, 7, 13, 3, 31, 5, 3, 181, 7, 3, 5, 11, 3, 67, 41, 3, 0, 23, 3, 29]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert26 : (a 26).Prime :=
  witness 5077 26 33001 132049
    [5, 3, 7, 97, 3, 5, 31, 3, 29, 7, 3, 0, 37, 3, 41, 5, 3, 17, 11, 3, 5, 23, 3, 7, 59, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert27 : (a 27).Prime :=
  witness 3457 27 23335 93377
    [31, 3, 277, 13, 3, 89, 5, 3, 7, 0, 3, 5, 47, 3, 59, 7, 3, 29, 109, 3, 103, 5, 3, 233, 223, 3,
    5]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert28 : (a 28).Prime :=
  witness 877 28 6139 24593
    [13, 3, 5, 79, 3, 7, 47, 3, 67, 0, 3, 73, 5, 3, 151, 103, 3, 5, 11, 3, 71, 41, 3, 157, 89, 3,
    7, 5]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert29 : (a 29).Prime :=
  witness 4153 29 30110 120473
    [3, 5, 7, 3, 163, 11, 3, 53, 0, 3, 211, 5, 3, 101, 13, 3, 5, 37, 3, 19, 191, 3, 43, 7, 3, 149,
    5, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert30 : (a 30).Prime :=
  witness 12277 30 92078 368369
    [3, 173, 439, 3, 13, 7, 3, 337, 5, 3, 19, 11, 3, 5, 0, 3, 79, 13, 3, 7, 137, 3, 11, 5, 3, 601,
    7, 3, 5, 19]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert31 : (a 31).Prime :=
  witness 11113 31 86126 344621
    [3, 11, 13, 3, 167, 5, 3, 7, 113, 3, 5, 29, 3, 47, 7, 3, 587, 17, 3, 37, 5, 3, 509, 11, 3, 5,
    23, 3, 7, 0, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert32 : (a 32).Prime :=
  witness 8689 32 69512 278149
    [3, 101, 13, 3, 5, 11, 3, 487, 29, 3, 7, 23, 3, 31, 5, 3, 11, 7, 3, 5, 37, 3, 17, 19, 3, 0,
    349, 3, 13, 5, 3, 7]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert33 : (a 33).Prime :=
  witness 14029 33 115740 463033
    [17, 5, 3, 7, 653, 3, 5, 107, 3, 47, 7, 3, 139, 23, 3, 13, 5, 3, 0, 67, 3, 5, 19, 3, 7, 53, 3,
    331, 13, 3, 571, 5]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert34 : (a 34).Prime :=
  witness 11113 34 94461 377873
    [5, 373, 3, 79, 11, 3, 179, 0, 3, 7, 5, 3, 17, 13, 3, 5, 7, 3, 307, 31, 3, 19, 71, 3, 139, 5,
    3, 151, 29, 3, 5, 599, 3, 547]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert35 : (a 35).Prime :=
  witness 5233 35 45789 183289
    [13, 11, 3, 7, 113, 3, 83, 5, 3, 29, 7, 3, 5, 13, 3, 19, 53, 3, 41, 97, 3, 23, 5, 3, 7, 401,
    3, 5, 131, 3, 17, 7, 3, 0, 11]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert36 : (a 36).Prime :=
  witness 24109 36 216981 868033
    [5, 41, 3, 7, 29, 3, 47, 113, 3, 283, 5, 3, 79, 11, 3, 5, 883, 3, 13, 311, 3, 281, 271, 3, 7,
    5, 3, 0, 17, 3, 5, 7, 3, 29, 787, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert37 : (a 37).Prime :=
  witness 14737 37 136318 545329
    [293, 3, 11, 5, 3, 7, 139, 3, 5, 17, 3, 53, 7, 3, 0, 443, 3, 41, 5, 3, 23, 19, 3, 5, 11, 3, 7,
    379, 3, 13, 83, 3, 61, 5, 3, 11]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert38 : (a 38).Prime :=
  witness 26713 38 253774 1015097
    [0, 3, 5, 53, 3, 67, 17, 3, 397, 7, 3, 197, 5, 3, 47, 11, 3, 5, 37, 3, 331, 233, 3, 7, 167, 3,
    11, 5, 3, 59, 7, 3, 5, 71, 3, 419, 349, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert39 : (a 39).Prime :=
  witness 1297 39 12646 50593
    [5, 3, 0, 19, 3, 5, 13, 3, 7, 223, 3, 197, 11, 3, 89, 5, 3, 37, 179, 3, 5, 23, 3, 11, 59, 3,
    173, 163, 3, 7, 5, 3, 13, 41, 3, 5, 7, 3, 113]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert40 : (a 40).Prime :=
  witness 77797 40 777970 3111973
    [107, 3, 11, 271, 3, 13, 5, 3, 7, 47, 3, 5, 739, 3, 1637, 7, 3, 67, 13, 3, 29, 5, 3, 0, 11, 3,
    5, 317, 3, 7, 53, 3, 197, 257, 3, 11, 5, 3, 37, 17]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert41 : (a 41).Prime :=
  witness 12097 41 123995 496073
    [3, 5, 13, 3, 89, 11, 3, 17, 7, 3, 149, 5, 3, 19, 401, 3, 5, 293, 3, 233, 211, 3, 7, 0, 3,
    431, 5, 3, 13, 7, 3, 5, 19, 3, 409, 181, 3, 547, 11, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert42 : (a 42).Prime :=
  witness 51577 42 541559 2166289
    [3, 7, 5, 3, 257, 269, 3, 5, 7, 3, 47, 13, 3, 0, 17, 3, 23, 5, 3, 37, 41, 3, 5, 11, 3, 211,
    389, 3, 89, 7, 3, 17, 5, 3, 11, 463, 3, 5, 181, 3, 151, 367]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert43 : (a 43).Prime :=
  witness 57973 43 623210 2492957
    [3, 5, 641, 3, 19, 7, 3, 29, 199, 3, 71, 5, 3, 13, 11, 3, 5, 103, 3, 7, 1291, 3, 271, 19, 3,
    11, 5, 3, 487, 0, 3, 5, 1427, 3, 263, 193, 3, 31, 23, 3, 7, 5, 3]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert44 : (a 44).Prime :=
  witness 33409 44 367499 1470149
    [3, 13, 5, 3, 83, 113, 3, 5, 11, 3, 211, 17, 3, 7, 13, 3, 53, 5, 3, 11, 7, 3, 5, 239, 3, 29,
    167, 3, 17, 31, 3, 37, 5, 3, 7, 23, 3, 5, 0, 3, 13, 7, 3, 457]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert45 : (a 45).Prime :=
  witness 30493 45 343047 1372253
    [7, 29, 3, 109, 5, 3, 367, 7, 3, 5, 41, 3, 19, 13, 3, 23, 0, 3, 11, 5, 3, 7, 31, 3, 5, 383, 3,
    163, 7, 3, 29, 19, 3, 743, 5, 3, 1063, 157, 3, 5, 11, 3, 7, 67]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private theorem cert46 : (a 46).Prime :=
  witness 49429 46 568434 2273833
    [41, 229, 3, 19, 53, 3, 7, 5, 3, 859, 11, 3, 5, 7, 3, 43, 17, 3, 251, 47, 3, 11, 5, 3, 0, 179,
    3, 5, 23, 3, 79, 29, 3, 13, 7, 3, 31, 5, 3, 277, 61, 3, 5, 11, 3, 71]
    (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem finite : OMA.R_oeis_a210475_R1_H1_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46

end A210475Finite

theorem OMA.solution : OMA.R_oeis_a210475_R1_H1_R1.H1 := A210475Finite.finite
