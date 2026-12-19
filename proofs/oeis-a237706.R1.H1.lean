import OMAReductions.R_oeis_a237706_R1

-- Step oeis-a237706.R1.H1: hypothesis H1 of reduction oeis-a237706.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 3000 → ((2 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ)))
-- Method: a kernel-checked trial-division prime test and prime count give, for every 2 < n ≤ 3000, one witness p
-- (two distinct ones when n is not listed), taken from the table `mk` of m with pi(m) a square, as p = n - m.
-- The kernel checks are split into `PLift` blocks, a trick taken from proofs/OeisA111291.colton_conjecture.R1.H1.lean
-- by @Genbox.

namespace OMA.A237706H1

/-- `nd p` applied to a bound holds when no `j` with `2 ≤ j ≤` that bound divides `p`, except `j = p`. -/
def nd (p : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => nd p d && (d == 0 || p % (d + 1) != 0 || p == d + 1)

theorem nd_iff (p d : Nat) : nd p d = true ↔ ∀ j, 2 ≤ j → j ≤ d → j ∣ p → j = p := by
  induction d with
  | zero => simp only [nd, true_iff]; intro j h1 h2; omega
  | succ d ih =>
    simp only [nd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro ⟨h, h'⟩ j hj1 hj2 hjd
      rcases Nat.lt_or_ge j (d + 1) with hlt | hge
      · exact h j hj1 (by omega) hjd
      · have hj : j = d + 1 := by omega
        subst hj
        rcases h' with (h' | h') | h'
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd hjd) h'
        · exact h'.symm
    · intro h
      refine ⟨fun j hj1 hj2 hjd => h j hj1 (by omega) hjd, ?_⟩
      by_cases hd : d = 0
      · exact Or.inl (Or.inl hd)
      by_cases hm : p % (d + 1) = 0
      · exact Or.inr (h _ (by omega) le_rfl (Nat.dvd_of_mod_eq_zero hm)).symm
      · exact Or.inl (Or.inr hm)

/-- Trial division primality test; it is exact below `3025 = 55 ^ 2` and false from there on. -/
def primeB (p : Nat) : Bool := decide (2 ≤ p) && decide (p < 3025) && nd p 54

theorem primeB_iff {p : Nat} (hp : p < 3025) : primeB p = true ↔ p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, nd_iff]
  constructor
  · rintro ⟨⟨h2, -⟩, h⟩
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega) hnp
    have hmin : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
    have h54 : p.minFac ≤ 54 := by nlinarith
    have he := h _ hmin h54 (Nat.minFac_dvd p)
    apply hnp
    rw [← he]
    exact Nat.minFac_prime (by omega)
  · intro hp'
    refine ⟨⟨hp'.two_le, hp⟩, fun j hj _ hjd => ?_⟩
    rcases (Nat.dvd_prime hp').1 hjd with h | h
    · omega
    · exact h

theorem primeB_prime {p : Nat} (h : primeB p = true) : p.Prime := by
  have hp : p < 3025 := by
    simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  exact (primeB_iff hp).1 h

/-- The prime count up to the argument, computed with `primeB`. -/
def pcount : Nat → Nat
  | 0 => 0
  | m + 1 => pcount m + if primeB (m + 1) then 1 else 0

theorem pcount_eq : ∀ m, m < 3025 → pcount m = Nat.primeCounting m
  | 0, _ => by simp [pcount]
  | m + 1, h => by
    rw [pcount, pcount_eq m (by omega)]
    show Nat.count Nat.Prime (m + 1) + _ = Nat.count Nat.Prime (m + 1 + 1)
    conv_rhs => rw [Nat.count_succ]
    congr 1
    by_cases hp : (m + 1).Prime
    · simp [hp, (primeB_iff h).2 hp]
    · have hb : primeB (m + 1) = false := by
        cases hb : primeB (m + 1)
        · rfl
        · exact absurd ((primeB_iff h).1 hb) hp
      simp [hp, hb]

/-- Every `m` in `1 ≤ m ≤ 3000` with pi(m) a square, paired with the root of pi(m). -/
def mk : List (Nat × Nat) :=
  [(1, 0), (2, 1), (7, 2), (8, 2), (9, 2), (10, 2), (23, 3), (24, 3), (25, 3), (26, 3), (27, 3), (28, 3),
   (53, 4), (54, 4), (55, 4), (56, 4), (57, 4), (58, 4), (97, 5), (98, 5), (99, 5), (100, 5), (151, 6), (152, 6),
   (153, 6), (154, 6), (155, 6), (156, 6), (227, 7), (228, 7), (311, 8), (312, 8), (419, 9), (420, 9), (541, 10),
   (542, 10), (543, 10), (544, 10), (545, 10), (546, 10), (661, 11), (662, 11), (663, 11), (664, 11), (665, 11),
   (666, 11), (667, 11), (668, 11), (669, 11), (670, 11), (671, 11), (672, 11), (827, 12), (828, 12), (1009, 13),
   (1010, 13), (1011, 13), (1012, 13), (1193, 14), (1194, 14), (1195, 14), (1196, 14), (1197, 14), (1198, 14),
   (1199, 14), (1200, 14), (1427, 15), (1428, 15), (1619, 16), (1620, 16), (1879, 17), (1880, 17), (1881, 17),
   (1882, 17), (1883, 17), (1884, 17), (1885, 17), (1886, 17), (1887, 17), (1888, 17), (2143, 18), (2144, 18),
   (2145, 18), (2146, 18), (2147, 18), (2148, 18), (2149, 18), (2150, 18), (2151, 18), (2152, 18), (2437, 19),
   (2438, 19), (2439, 19), (2440, 19), (2741, 20), (2742, 20), (2743, 20), (2744, 20), (2745, 20), (2746, 20),
   (2747, 20), (2748, 20)]

/-- The check on one entry of `mk`. -/
def entryOK (q : Nat × Nat) : Bool := decide (0 < q.1) && decide (q.1 < 3025) && pcount q.1 == q.2 * q.2

/-- The entries of `mk` from position `i` on, `k` of them. -/
def mkSeg (i k : Nat) : List (Nat × Nat) := (mk.drop i).take k

def mkOK0 : PLift ((mkSeg 0 20).all entryOK = true) := ⟨by decide +kernel⟩
def mkOK1 : PLift ((mkSeg 20 20).all entryOK = true) := ⟨by decide +kernel⟩
def mkOK2 : PLift ((mkSeg 40 20).all entryOK = true) := ⟨by decide +kernel⟩
def mkOK3 : PLift ((mkSeg 60 20).all entryOK = true) := ⟨by decide +kernel⟩
def mkOK4 : PLift ((mkSeg 80 20).all entryOK = true) := ⟨by decide +kernel⟩
def mkOK5 : PLift ((mkSeg 100 20).all entryOK = true) := ⟨by decide +kernel⟩

theorem mk_ok : ∀ q ∈ mk, entryOK q = true := by
  have h : mk = mkSeg 0 20 ++ mkSeg 20 20 ++ mkSeg 40 20 ++ mkSeg 60 20 ++ mkSeg 80 20 ++ mkSeg 100 20 := rfl
  intro q hq
  rw [h] at hq
  simp only [List.mem_append] at hq
  rcases hq with ((((hq | hq) | hq) | hq) | hq) | hq
  · exact List.all_eq_true.1 mkOK0.down q hq
  · exact List.all_eq_true.1 mkOK1.down q hq
  · exact List.all_eq_true.1 mkOK2.down q hq
  · exact List.all_eq_true.1 mkOK3.down q hq
  · exact List.all_eq_true.1 mkOK4.down q hq
  · exact List.all_eq_true.1 mkOK5.down q hq

/-- Candidate witnesses `p = n - m` for the entries `m` of `mk` below `n`. -/
def wit (n : Nat) : List Nat :=
  mk.filterMap fun q => if q.1 < n && primeB (n - q.1) then some (n - q.1) else none

theorem mem_wit {n p : Nat} (h : p ∈ wit n) : OMA.S_oeis_a237706.P n p := by
  simp only [wit, List.mem_filterMap] at h
  obtain ⟨q, hq, hs⟩ := h
  have hok := mk_ok q hq
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨h0, h3⟩, hc⟩ := hok
  split at hs
  · rename_i hif
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
    simp only [Option.some.injEq] at hs
    subst hs
    refine ⟨primeB_prime hif.2, by omega, q.2, ?_⟩
    rw [show n - (n - q.1) = q.1 by omega, ← pcount_eq _ h3, hc]
  · simp at hs

/-- `true` when the list starts with two different entries. -/
def twoDist : List Nat → Bool
  | a :: b :: _ => a != b
  | _ => false

/-- The values of n listed in H1. -/
def lst : List Nat := [3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149]

/-- The check for one n. -/
def cond (n : Nat) : Bool :=
  decide (n ≤ 2) || (!(wit n).isEmpty && (lst.contains n || twoDist (wit n)))

/-- `checkR lo` applied to a length holds when `cond` holds at `lo + i` for every `i` below that length. -/
def checkR (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => cond (lo + k) && checkR lo k

theorem checkR_sound (lo : Nat) : ∀ k, checkR lo k = true → ∀ i < k, cond (lo + i) = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    simp only [checkR, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact checkR_sound lo k h.2 i hi
    · exact h.1

def ch0 : PLift (checkR 1 100 = true) := ⟨by decide +kernel⟩
def ch1 : PLift (checkR 101 100 = true) := ⟨by decide +kernel⟩
def ch2 : PLift (checkR 201 100 = true) := ⟨by decide +kernel⟩
def ch3 : PLift (checkR 301 100 = true) := ⟨by decide +kernel⟩
def ch4 : PLift (checkR 401 100 = true) := ⟨by decide +kernel⟩
def ch5 : PLift (checkR 501 100 = true) := ⟨by decide +kernel⟩
def ch6 : PLift (checkR 601 100 = true) := ⟨by decide +kernel⟩
def ch7 : PLift (checkR 701 100 = true) := ⟨by decide +kernel⟩
def ch8 : PLift (checkR 801 100 = true) := ⟨by decide +kernel⟩
def ch9 : PLift (checkR 901 100 = true) := ⟨by decide +kernel⟩
def ch10 : PLift (checkR 1001 100 = true) := ⟨by decide +kernel⟩
def ch11 : PLift (checkR 1101 100 = true) := ⟨by decide +kernel⟩
def ch12 : PLift (checkR 1201 100 = true) := ⟨by decide +kernel⟩
def ch13 : PLift (checkR 1301 100 = true) := ⟨by decide +kernel⟩
def ch14 : PLift (checkR 1401 100 = true) := ⟨by decide +kernel⟩
def ch15 : PLift (checkR 1501 100 = true) := ⟨by decide +kernel⟩
def ch16 : PLift (checkR 1601 100 = true) := ⟨by decide +kernel⟩
def ch17 : PLift (checkR 1701 100 = true) := ⟨by decide +kernel⟩
def ch18 : PLift (checkR 1801 100 = true) := ⟨by decide +kernel⟩
def ch19 : PLift (checkR 1901 100 = true) := ⟨by decide +kernel⟩
def ch20 : PLift (checkR 2001 100 = true) := ⟨by decide +kernel⟩
def ch21 : PLift (checkR 2101 100 = true) := ⟨by decide +kernel⟩
def ch22 : PLift (checkR 2201 100 = true) := ⟨by decide +kernel⟩
def ch23 : PLift (checkR 2301 100 = true) := ⟨by decide +kernel⟩
def ch24 : PLift (checkR 2401 100 = true) := ⟨by decide +kernel⟩
def ch25 : PLift (checkR 2501 100 = true) := ⟨by decide +kernel⟩
def ch26 : PLift (checkR 2601 100 = true) := ⟨by decide +kernel⟩
def ch27 : PLift (checkR 2701 100 = true) := ⟨by decide +kernel⟩
def ch28 : PLift (checkR 2801 100 = true) := ⟨by decide +kernel⟩
def ch29 : PLift (checkR 2901 100 = true) := ⟨by decide +kernel⟩

theorem ch_all : ∀ j < 30, checkR (100 * j + 1) 100 = true := by
  intro j hj
  interval_cases j
  exacts [ch0.down, ch1.down, ch2.down, ch3.down, ch4.down, ch5.down, ch6.down, ch7.down, ch8.down, ch9.down,
    ch10.down, ch11.down, ch12.down, ch13.down, ch14.down, ch15.down, ch16.down, ch17.down, ch18.down, ch19.down,
    ch20.down, ch21.down, ch22.down, ch23.down, ch24.down, ch25.down, ch26.down, ch27.down, ch28.down, ch29.down]

theorem cond_all (n : Nat) (h0 : 0 < n) (h1 : n ≤ 3000) : cond n = true := by
  have h := checkR_sound _ 100 (ch_all ((n - 1) / 100) (by omega)) ((n - 1) % 100) (Nat.mod_lt _ (by omega))
  rwa [show 100 * ((n - 1) / 100) + 1 + (n - 1) % 100 = n by omega] at h

end OMA.A237706H1

theorem OMA.solution : OMA.R_oeis_a237706_R1.H1 := by
  intro n hn hN
  have hc := OMA.A237706H1.cond_all n hn hN
  have hfin : {t : ℕ | OMA.S_oeis_a237706.P n t}.Finite :=
    (Set.finite_Iio n).subset fun t ht => ht.2.1
  simp only [OMA.A237706H1.cond, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hc
  constructor
  · intro h2
    rcases hc with h | ⟨hne, -⟩
    · omega
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    exact (Set.ncard_pos hfin).2 ⟨p, OMA.A237706H1.mem_wit hp⟩
  · intro h1
    rcases hc with h | ⟨-, hL | h2⟩
    · exfalso
      have he : {t : ℕ | OMA.S_oeis_a237706.P n t} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ht
        have := ht.1.two_le
        have := ht.2.1
        omega
      rw [OMA.S_oeis_a237706.a, he, Set.ncard_empty] at h1
      exact absurd h1 (by decide)
    · simp only [OMA.A237706H1.lst, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hL
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · exfalso
      revert h2
      generalize hw : OMA.A237706H1.wit n = w
      intro h2
      match w, h2 with
      | p1 :: p2 :: _, h2 =>
        have hm1 : p1 ∈ OMA.A237706H1.wit n := by rw [hw]; simp
        have hm2 : p2 ∈ OMA.A237706H1.wit n := by rw [hw]; simp
        have hne : p1 ≠ p2 := by simpa [OMA.A237706H1.twoDist] using h2
        have h12 := (Set.one_lt_ncard hfin).2
          ⟨p1, OMA.A237706H1.mem_wit hm1, p2, OMA.A237706H1.mem_wit hm2, hne⟩
        rw [OMA.S_oeis_a237706.a] at h1
        omega
