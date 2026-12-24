import OMAReductions.R_oeis_a002981_R1

/-!
# Certified elimination (`2 < n ≤ 150`), structural bounds, and parity split (`150 < n`) for `oeis-a002981.R1.H2`

Strengthens `OMA.R_oeis_a002981_R1.H2`:
`∀ n : ℕ, 2 < n → ¬ (n + 1).Prime → ¬ (n + 2).Prime → (Nat.factorial n + 1).Prime → ¬ (Nat.factorial (n + 1) + 1).Prime`

1. **Unconditional elimination of `2 < n ≤ 150`**:
   Certifies all `n ∈ [3..150]` by prime-divisor witnesses of `(n + 1)` or `(n + 2)`,
   modular factorial witnesses `q ∣ n! + 1` or `q ∣ (n + 1)! + 1`, and base-2 Fermat compositeness
   certificates on `m! + 1` (`m ∈ [38, 83, 114, 115, 117, 139]`).
2. **Unconditional structural bounds for `150 < n`**:
   Proves `n + 3 ≤ (Nat.factorial (n + 1) + 1).minFac` and
   `Nat.Coprime (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1)`.
3. **Parity split (`150 < n`, `H1` / `H2`)**:
   Splits into `Even n` (`H1`, where `n + 2` is automatically even `> 2`) and `Odd n` (`H2`, where `n + 1`
   is automatically even `> 2`), carrying the verified `minFac` lower bound and coprimality.
-/

namespace OMA.R_oeis_a002981_R1_H2_R1

-- 1. Modular exponentiation, Fermat compositeness test, and modular factorial

private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

private lemma not_prime_of_fermat_two {m : ℕ} (hm : 2 ≤ m)
    (hfail : modPow 2 (Nat.factorial m) (Nat.factorial m + 1) ≠ 1) :
    ¬ (Nat.factorial m + 1).Prime := by
  intro hp
  have : Fact (Nat.factorial m + 1).Prime := ⟨hp⟩
  have hdvd2 : 2 ∣ Nat.factorial m := Nat.dvd_factorial (by decide) hm
  have hfac2 : 2 ≤ Nat.factorial m := Nat.le_of_dvd (Nat.factorial_pos m) hdvd2
  have h2ne0 : ((2 : ℕ) : ZMod (Nat.factorial m + 1)) ≠ 0 := by
    intro h0
    have hv : (((2 : ℕ) : ZMod (Nat.factorial m + 1))).val = 0 := by rw [h0]; rfl
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hflt := ZMod.pow_card_sub_one_eq_one h2ne0
  rw [Nat.add_sub_cancel] at hflt
  have h1 : modPow 2 (Nat.factorial m) (Nat.factorial m + 1) = 1 :=
    (zmod_pow_eq_one_iff (by omega)).mp hflt
  exact hfail h1

private def facMod : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => ((n + 1) * facMod n m) % m

private lemma facMod_eq : ∀ n m : ℕ, facMod n m = Nat.factorial n % m := by
  intro n m
  induction n with
  | zero => simp [facMod]
  | succ k ih =>
    unfold facMod
    rw [Nat.factorial_succ, ih, Nat.mul_mod_mod]

private lemma not_prime_of_facMod {m q : ℕ} (hq1 : 1 < q)
    (hqlt : q < Nat.factorial m + 1) (hmod : facMod m q = q - 1) :
    ¬ (Nat.factorial m + 1).Prime := by
  intro hp
  rw [facMod_eq] at hmod
  have hdvd : q ∣ Nat.factorial m + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod]
    have hq0 : q - 1 + 1 = q := by omega
    rw [Nat.mod_eq_of_lt (by omega : 1 < q), hq0, Nat.mod_self]
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h <;> omega

-- 2. Verified small-prime check up to 200 (< 15^2) and witness table for 3 ≤ n ≤ 150

private lemma tiny_primes_lt_15 : ∀ d : Fin 15, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
  decide +kernel

private lemma prime_of_lt_200 (q : ℕ) (hq2 : 2 ≤ q) (hq200 : q < 200)
    (hchk : ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun d => q ≤ d || q % d != 0) = true) :
    Nat.Prime q := by
  rw [List.all_eq_true] at hchk
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm15 : q.minFac < 15 := by nlinarith
  have hmm := tiny_primes_lt_15 ⟨q.minFac, hm15⟩ hmp
  have hrow := hchk q.minFac hmm
  rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hrow
  rcases hrow with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private lemma fermat_table_chk :
    ([38, 83, 114, 115, 117, 139] : List ℕ).all (fun m =>
      2 ≤ m && modPow 2 (Nat.factorial m) (Nat.factorial m + 1) != 1) = true := by
  decide +kernel

private lemma fermat_list_not_prime {m : ℕ} (hm : m ∈ ([38, 83, 114, 115, 117, 139] : List ℕ)) :
    ¬ (Nat.factorial m + 1).Prime := by
  have hall := fermat_table_chk
  rw [List.all_eq_true] at hall
  have hok := hall m hm
  rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  exact not_prime_of_fermat_two hok.1 hok.2

private def smallElimTable : List (ℕ × ℕ × ℕ) :=
  [
    (3, 1, 5),
    (4, 0, 5),
    (5, 1, 7),
    (6, 0, 7),
    (7, 2, 71),
    (8, 2, 61),
    (9, 1, 11),
    (10, 0, 11),
    (11, 1, 13),
    (12, 0, 13),
    (13, 2, 83),
    (14, 2, 23),
    (15, 1, 17),
    (16, 0, 17),
    (17, 1, 19),
    (18, 0, 19),
    (19, 2, 71),
    (20, 3, 43),
    (21, 1, 23),
    (22, 0, 23),
    (23, 2, 47),
    (24, 2, 811),
    (25, 2, 401),
    (26, 2, 1697),
    (27, 1, 29),
    (28, 0, 29),
    (29, 1, 31),
    (30, 0, 31),
    (31, 2, 257),
    (32, 2, 2281),
    (33, 2, 67),
    (34, 2, 67411),
    (35, 1, 37),
    (36, 0, 37),
    (37, 4, 38),
    (38, 3, 79),
    (39, 1, 41),
    (40, 0, 41),
    (41, 1, 43),
    (42, 0, 43),
    (43, 2, 59),
    (44, 2, 694763),
    (45, 1, 47),
    (46, 0, 47),
    (47, 3, 12893),
    (48, 2, 12893),
    (49, 2, 1021),
    (50, 2, 149),
    (51, 1, 53),
    (52, 0, 53),
    (53, 2, 9293),
    (54, 3, 79),
    (55, 2, 79),
    (56, 3, 6323),
    (57, 1, 59),
    (58, 0, 59),
    (59, 1, 61),
    (60, 0, 61),
    (61, 2, 71),
    (62, 2, 6379),
    (63, 2, 71),
    (64, 2, 233),
    (65, 1, 67),
    (66, 0, 67),
    (67, 2, 309013),
    (68, 2, 4139),
    (69, 1, 71),
    (70, 0, 71),
    (71, 1, 73),
    (72, 0, 73),
    (73, 3, 449),
    (74, 2, 449),
    (75, 2, 293),
    (76, 2, 123259),
    (77, 1, 79),
    (78, 0, 79),
    (79, 3, 672937),
    (80, 2, 672937),
    (81, 1, 83),
    (82, 0, 83),
    (83, 4, 83),
    (84, 3, 383),
    (85, 2, 383),
    (86, 2, 109),
    (87, 1, 89),
    (88, 0, 89),
    (89, 2, 179),
    (90, 3, 317),
    (91, 2, 317),
    (92, 3, 271),
    (93, 2, 271),
    (94, 3, 191),
    (95, 1, 97),
    (96, 0, 97),
    (97, 2, 251),
    (98, 3, 199),
    (99, 1, 101),
    (100, 0, 101),
    (101, 1, 103),
    (102, 0, 103),
    (103, 2, 27437),
    (104, 2, 436417),
    (105, 1, 107),
    (106, 0, 107),
    (107, 1, 109),
    (108, 0, 109),
    (109, 3, 1907),
    (110, 2, 1907),
    (111, 1, 113),
    (112, 0, 113),
    (113, 2, 227),
    (114, 4, 114),
    (115, 4, 115),
    (116, 4, 117),
    (117, 3, 46757),
    (118, 2, 46757),
    (119, 3, 12149),
    (120, 2, 12149),
    (121, 2, 214147),
    (122, 2, 359),
    (123, 2, 887),
    (124, 2, 2671),
    (125, 1, 127),
    (126, 0, 127),
    (127, 2, 3407),
    (128, 2, 401),
    (129, 1, 131),
    (130, 0, 131),
    (131, 2, 263),
    (132, 2, 3049),
    (133, 3, 34031),
    (134, 2, 34031),
    (135, 1, 137),
    (136, 0, 137),
    (137, 1, 139),
    (138, 0, 139),
    (139, 4, 139),
    (140, 3, 12373),
    (141, 2, 12373),
    (142, 2, 5813),
    (143, 2, 28949),
    (144, 2, 227),
    (145, 2, 1151),
    (146, 2, 4219),
    (147, 1, 149),
    (148, 0, 149),
    (149, 1, 151),
    (150, 0, 151)
  ]

private lemma smallElimTable_chk :
    smallElimTable.all (fun row =>
      let n := row.1
      let k := row.2.1
      let v := row.2.2
      (k == 0 && v == n + 1 && 2 ≤ v && v < 200 &&
        ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun d => v ≤ d || v % d != 0)) ||
      (k == 1 && v == n + 2 && 2 ≤ v && v < 200 &&
        ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun d => v ≤ d || v % d != 0)) ||
      (k == 2 && 1 < v && ((n < 10 && v < Nat.factorial n + 1) || (10 ≤ n && v < 3628800)) &&
        facMod n v == v - 1) ||
      (k == 3 && 1 < v && ((n + 1 < 10 && v < Nat.factorial (n + 1) + 1) || (10 ≤ n + 1 && v < 3628800)) &&
        facMod (n + 1) v == v - 1) ||
      (k == 4 && (v == n || v == n + 1) && v ∈ ([38, 83, 114, 115, 117, 139] : List ℕ))) = true := by
  decide +kernel

private lemma all_small_n_covered :
    (List.range' 3 148).all (fun n =>
      smallElimTable.any (fun row => row.1 == n)) = true := by
  decide +kernel

private lemma fac_10_eq : Nat.factorial 10 = 3628800 := by
  decide

private lemma case_le_150 (n : ℕ) (hn3 : 2 < n) (hnle : n ≤ 150)
    (hnp1 : ¬ (n + 1).Prime) (hnp2 : ¬ (n + 2).Prime)
    (hf : (Nat.factorial n + 1).Prime) : ¬ (Nat.factorial (n + 1) + 1).Prime := by
  have hall := all_small_n_covered
  rw [List.all_eq_true] at hall
  have hmem : n ∈ List.range' 3 148 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have hany := hall n hmem
  rw [List.any_eq_true] at hany
  rcases hany with ⟨row, hrow_mem, hrow_n⟩
  rw [beq_iff_eq] at hrow_n
  have hchk := smallElimTable_chk
  rw [List.all_eq_true] at hchk
  have hok := hchk row hrow_mem
  dsimp only at hok
  rw [hrow_n] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with (((⟨⟨⟨⟨_, hveq⟩, hv2⟩, hv200⟩, hpr⟩ | ⟨⟨⟨⟨_, hveq⟩, hv2⟩, hv200⟩, hpr⟩) |
    ⟨⟨⟨_, hv1⟩, hvb⟩, hfm⟩) | ⟨⟨⟨_, hv1⟩, hvb⟩, hfm⟩) | ⟨⟨_, hveq⟩, hvmem⟩
  · rw [hveq] at hv2 hv200 hpr
    exact absurd (prime_of_lt_200 (n + 1) hv2 hv200 hpr) hnp1
  · rw [hveq] at hv2 hv200 hpr
    exact absurd (prime_of_lt_200 (n + 2) hv2 hv200 hpr) hnp2
  · have hvlt : row.2.2 < Nat.factorial n + 1 := by
      rcases hvb with ⟨_, hlt⟩ | ⟨hn10, hlt⟩
      · exact hlt
      · have hle : 3628800 ≤ Nat.factorial n := fac_10_eq ▸ Nat.factorial_le hn10
        omega
    exact absurd hf (not_prime_of_facMod hv1 hvlt hfm)
  · have hvlt : row.2.2 < Nat.factorial (n + 1) + 1 := by
      rcases hvb with ⟨_, hlt⟩ | ⟨hn10, hlt⟩
      · exact hlt
      · have hle : 3628800 ≤ Nat.factorial (n + 1) := fac_10_eq ▸ Nat.factorial_le hn10
        omega
    exact not_prime_of_facMod hv1 hvlt hfm
  · rcases hveq with h0 | h1
    · rw [h0] at hvmem
      exact absurd hf (fermat_list_not_prime hvmem)
    · rw [h1] at hvmem
      exact fermat_list_not_prime hvmem

-- 3. Structural bounds and parity split for 150 < n

private lemma minFac_ge_add_three {n : ℕ} (hnp2 : ¬ (n + 2).Prime) :
    n + 3 ≤ (Nat.factorial (n + 1) + 1).minFac := by
  set q := (Nat.factorial (n + 1) + 1).minFac
  have hpos : 0 < Nat.factorial (n + 1) := Nat.factorial_pos (n + 1)
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ Nat.factorial (n + 1) + 1 := Nat.minFac_dvd _
  have hnot_le : ¬ q ≤ n + 1 := by
    intro hle
    have hqfac : q ∣ Nat.factorial (n + 1) := Nat.dvd_factorial hqp.pos hle
    have h1 : q ∣ 1 := (Nat.dvd_add_right hqfac).mp hqdvd
    exact hqp.not_dvd_one h1
  have hne2 : q ≠ n + 2 := fun h => hnp2 (h ▸ hqp)
  omega

private lemma coprime_factorial_succ {n : ℕ} (hn : 2 < n) :
    Nat.Coprime (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) := by
  by_contra hnc
  obtain ⟨r, hrp, hrd1, hrd2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hid : (n + 1) * (Nat.factorial n + 1) = (Nat.factorial (n + 1) + 1) + n := by
    rw [Nat.factorial_succ]
    ring
  have hrd_lhs : r ∣ (n + 1) * (Nat.factorial n + 1) := dvd_mul_of_dvd_right hrd1 (n + 1)
  have hrn : r ∣ n := by
    rw [hid] at hrd_lhs
    exact (Nat.dvd_add_right hrd2).mp hrd_lhs
  have hr_le : r ≤ n := Nat.le_of_dvd (by omega) hrn
  have hrfac : r ∣ Nat.factorial n := Nat.dvd_factorial hrp.pos hr_le
  have hr1 : r ∣ 1 := (Nat.dvd_add_right hrfac).mp hrd1
  exact hrp.not_dvd_one hr1

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → Even n → ¬ (n + 1).Prime →
    (Nat.factorial n + 1).Prime →
    n + 3 ≤ (Nat.factorial (n + 1) + 1).minFac →
    Nat.Coprime (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) →
    ¬ (Nat.factorial (n + 1) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → Odd n → ¬ (n + 2).Prime →
    (Nat.factorial n + 1).Prime →
    n + 3 ≤ (Nat.factorial (n + 1) + 1).minFac →
    Nat.Coprime (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) →
    ¬ (Nat.factorial (n + 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a002981_R1.H2 := by
  intro h1 h2 n hn hnp1 hnp2 hf
  by_cases hle : n ≤ 150
  · exact case_le_150 n hn hle hnp1 hnp2 hf
  · have hgt : 150 < n := by omega
    have hmin : n + 3 ≤ (Nat.factorial (n + 1) + 1).minFac := minFac_ge_add_three hnp2
    have hcop : Nat.Coprime (Nat.factorial n + 1) (Nat.factorial (n + 1) + 1) :=
      coprime_factorial_succ hn
    rcases Nat.even_or_odd n with hev | hodd
    · exact h1 n hgt hev hnp1 hf hmin hcop
    · exact h2 n hgt hodd hnp2 hf hmin hcop

end OMA.R_oeis_a002981_R1_H2_R1
