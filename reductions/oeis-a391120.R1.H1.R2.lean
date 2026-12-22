import OMAReductions.R_oeis_a391120_R1

/-! A391120: a four-digit suffix sieve for bases ending in 2, 4 or 8.
The three-digit screen also used in @josephabickel's R1 leaves 35 of 300
suffixes. Testing the thousands digit on each lift eliminates 251 of the
350 remaining lifts. H2 concerns just the 99 surviving classes mod 10000. -/

-- Credit: @manolosake

namespace OMA.R_oeis_a391120_R1_H1_R2

/-- A witness in the low three digits works for all ten lifts.
Otherwise test the thousands digit separately for each lift. -/
def H1 : Prop :=
  ∀ r : Fin 1000, r.val % 10 ∈ ([2, 4, 8] : List ℕ) →
    (∃ k : Fin 12, ∃ i : Fin 3, (r.val ^ k.val / 10 ^ i.val) % 10 = 9) ∨
    ∀ d : Fin 10, r.val + 1000 * d.val ∈ ([2, 218, 252, 318, 452, 502, 552, 568, 682, 702, 1002, 1074, 1182, 1218,
      1252, 1368, 1468, 1502, 1568, 1702, 1718, 1802, 1818, 2002, 2068, 2074, 2252, 2432,
      2468, 2502, 2718, 2752, 2818, 3002, 3052, 3068, 3182, 3202, 3502, 3574, 3682, 3718,
      3752, 3868, 4002, 4068, 4202, 4218, 4302, 4318, 4452, 4502, 4568, 4574, 4752, 5002,
      5218, 5252, 5318, 5452, 5502, 5552, 5568, 5682, 5702, 6002, 6074, 6182, 6218, 6252,
      6368, 6468, 6502, 6568, 6702, 6718, 6802, 6818, 7002, 7068, 7074, 7252, 7432, 7468,
      7502, 7718, 7752, 7818, 8002, 8052, 8068, 8182, 8202, 8502, 8574, 8682, 8718, 8752,
      8868] : List ℕ) ∨
      ∃ k : Fin 12, (r.val + 1000 * d.val) ^ k.val / 1000 % 10 = 9

/-- Only these four-digit suffixes require information beyond the sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 10000 ∈ ([2, 218, 252, 318, 452, 502, 552, 568, 682, 702, 1002, 1074, 1182, 1218,
      1252, 1368, 1468, 1502, 1568, 1702, 1718, 1802, 1818, 2002, 2068, 2074, 2252, 2432,
      2468, 2502, 2718, 2752, 2818, 3002, 3052, 3068, 3182, 3202, 3502, 3574, 3682, 3718,
      3752, 3868, 4002, 4068, 4202, 4218, 4302, 4318, 4452, 4502, 4568, 4574, 4752, 5002,
      5218, 5252, 5318, 5452, 5502, 5552, 5568, 5682, 5702, 6002, 6074, 6182, 6218, 6252,
      6368, 6468, 6502, 6568, 6702, 6718, 6802, 6818, 7002, 7068, 7074, 7252, 7432, 7468,
      7502, 7718, 7752, 7818, 8002, 8052, 8068, 8182, 8202, 8502, 8574, 8682, 8718, 8752,
      8868] : List ℕ) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

private theorem digit_mem {v i : ℕ} (h : v / 10 ^ i % 10 = 9) :
    9 ∈ Nat.digits 10 v := by
  rw [← Nat.getD_digits v i (by decide : 2 ≤ 10)] at h
  by_cases hi : i < (Nat.digits 10 v).length
  · rw [List.getD_eq_getElem _ _ hi] at h
    rw [← h]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h
    omega

private theorem suffix_digit {x y i : ℕ} (h : x ≡ y [MOD 1000]) (hi : i < 3) :
    x / 10 ^ i % 10 = y / 10 ^ i % 10 := by
  interval_cases i
  · have h10 : x % 10 = y % 10 := h.of_dvd (by decide : 10 ∣ 1000)
    simpa only [pow_zero, Nat.div_one] using h10
  · have h100 : x % 100 = y % 100 := h.of_dvd (by decide : 100 ∣ 1000)
    change x / 10 % 10 = y / 10 % 10
    omega
  · change x % 1000 = y % 1000 at h
    change x / 100 % 10 = y / 100 % 10
    omega

theorem main : H1 → H2 → OMA.R_oeis_a391120_R1.H1 := by
  intro table remaining n hn ending
  let r : Fin 1000 := ⟨n % 1000, Nat.mod_lt _ (by decide)⟩
  have same : r.val % 10 = n % 10 := Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 1000)
  rcases table r (by simpa only [same] using ending) with ⟨k, i, hk⟩ | lifts
  · refine ⟨k.val, Nat.lt_succ_iff.mp k.isLt, digit_mem (i := i.val) ?_⟩
    have hc : n ≡ r.val [MOD 1000] := (Nat.mod_modEq n 1000).symm
    exact (suffix_digit (hc.pow k.val) i.isLt).trans hk
  · let d : Fin 10 := ⟨n % 10000 / 1000, by omega⟩
    have lift : r.val + 1000 * d.val = n % 10000 := by
      change n % 1000 + 1000 * (n % 10000 / 1000) = n % 10000
      omega
    have t := lifts d
    rw [lift] at t
    rcases t with left | ⟨k, hk⟩
    · exact remaining n hn left
    · refine ⟨k.val, Nat.lt_succ_iff.mp k.isLt, digit_mem (i := 3) ?_⟩
      have hc := ((Nat.mod_modEq n 10000).symm.pow k.val)
      change n ^ k.val % 10000 = (n % 10000) ^ k.val % 10000 at hc
      change n ^ k.val / 1000 % 10 = 9
      omega

end OMA.R_oeis_a391120_R1_H1_R2
