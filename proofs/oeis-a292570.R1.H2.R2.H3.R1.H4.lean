import OMAReductions.R_oeis_a292570_R1_H2_R2_H3_R1
import Mathlib

/-!
# A292570: six distinct low digits, digit 9 is 7 or 8

Uses the seven-place method of #323689 and new packed permutations.
We allow a low zero even for a leading 8.
The bound on N is not needed. The proof also covers seven distinct digits in
the last ten places provided one of them is 9. Positions start at zero.

Adding a ten-digit partner m can increment the high part N / 10^10 by at
most one. This can erase only nines and at most one more digit. Extend the
low digit set together with those two digits to an eight-element set ds.
It suffices to get every member of ds into the sum.

Split N into its high part, digit 9, and the bottom nine digits. If the
bottom nine digits are below 500000000, choose m with the same property;
otherwise choose m in the other half. This controls the carry into digit 9.
We try to put one digit of ds there and the other seven at the bottom.
A 10000000-bit mask covers all possible seven-place inputs simultaneously.
Bit j of a bag represents a partner ending in 9999999-j. Each decoded entry t*10^7+y
in the certificate proposes leading digit t for m and suffix y for N+m.
Shifting the doubled bag by 9999999-y handles subtraction modulo 10^7.
Only the few missed inputs need explicit pairs, ordered modulo 10^9.

The masks, selections and even the coverage of the scheduled digit sets
are checked in the kernel. No external data is trusted. The digit and
carry lemmas build on PRs #319133, #319795, #319927, #319992 and #320258.
-/

namespace TwoBands
open OMA.S_oeis_a292570

/-- Digit mask of the low r places, counting leading zeros. -/
def bits (r m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun j x => Nat.lor x (Nat.shiftLeft 1 (Nat.mod (Nat.div m (Nat.pow 10 j)) 10))) r

def base : ℕ := 10000000000

def top : ℕ := 1000000000

def valid (m : ℕ) : Bool :=
  Nat.ble top m && Nat.blt m base && Nat.beq (bits 10 m) 1023

def unionMask (ds : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ds.foldr (fun d b => Nat.lor (f d) b) 0

def grow (ds : List ℕ) (r x : ℕ) :=
  unionMask ds fun d => Nat.shiftLeft x (Nat.mul (Nat.pow 10 r) d)

def span (ds : List ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => grow ds r (span ds r)

def has (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => Nat.lor (grow (List.range 10) r (has d r))
      (Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.pow 10 r)) 1) (Nat.mul (Nat.pow 10 r) (Nat.sub 9 d)))

def masks := (List.range 10).map fun d => has d 7

def ones (n : ℕ) : ℕ := Nat.sub (Nat.pow 2 n) 1

def allSeven (ds : List ℕ) : ℕ :=
  ds.foldr (fun d b => Nat.land (masks[d]?.getD 0) b) (ones 10000000)

def prefix3 (a c : ℕ) (ds : List ℕ) : ℕ :=
  let l := if c == 0 then List.range 10 else (List.range 10).reverse
  l.foldl (fun x i => if i == a || ds.contains i then x else Nat.add (Nat.mul x 10) i) a

def ok (a c : ℕ) (ds : List ℕ) : Bool :=
  let h := prefix3 a c ds
  Nat.beq (Nat.div h 100) a && Nat.beq (Nat.div (Nat.mod h 100) 50) c &&
    Nat.blt 0 a && Nat.blt a 10 && (List.range 10).all (fun i => ds.contains i || (bits 3 h).testBit i)

def sevenSets := (List.range 10).sublists.filter (fun ds => Nat.beq ds.length 7)

def bag (a c : ℕ) : ℕ := sevenSets.foldr
  (fun ds z => if ok a c ds then Nat.lor (allSeven ds) z else z) 0

def twice (a c : ℕ) : ℕ := Nat.lor (bag a c) (Nat.shiftLeft (bag a c) 10000000)

def table := (List.range 2).map fun c => (List.range 10).map fun t => twice t c

def stripe (ds : List ℕ) (lead c z : ℕ) : ℕ :=
  let t := Nat.div z 10000000
  let y := Nat.mod z 10000000
  let u := Nat.mod (Nat.add (Nat.add lead t) c) 10
  if ds.all (fun d => Nat.beq u d || (bits 7 y).testBit d)
  then Nat.shiftRight (((table[c]?.getD [])[t]?).getD 0) (Nat.sub 9999999 y) else 0

def cover (ds : List ℕ) (lead c : ℕ) (l : List ℕ) := unionMask l (stripe ds lead c)

theorem bit_sound {r m d : ℕ} (h : (bits r m).testBit d = true) :
    ∃ j < r, m / 10 ^ j % 10 = d := by
  induction r with
  | zero =>
    change Nat.testBit 0 d = true at h
    simp at h
  | succ r ih =>
    change ((bits r m) ||| (1 <<< (m / 10 ^ r % 10))).testBit d = true at h
    rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨r, by omega, h⟩

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

theorem digit_mem : ∀ (k n : ℕ), 10 ^ k ≤ n → n / 10 ^ k % 10 ∈ Nat.digits 10 n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    rw [Nat.digits_def' (by norm_num) (by simp at hn; omega)]
    simp
  | succ k ih =>
    intro n hn
    have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
    rw [Nat.digits_def' (by norm_num) hpos]
    apply List.mem_cons_of_mem
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    apply ih
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc 10 ^ k * 10 = 10 ^ (k + 1) := by ring
      _ ≤ n := hn

theorem mem_digit : ∀ n d, d ∈ Nat.digits 10 n → ∃ k, 10 ^ k ≤ n ∧ n / 10 ^ k % 10 = d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hd
    rw [Nat.digits_def' (by norm_num) hpos] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨0, by simp; omega, by simp⟩
    · obtain ⟨k, hk, hkd⟩ := ih (n / 10) (Nat.div_lt_self hpos (by norm_num)) d hd
      refine ⟨k + 1, ?_, ?_⟩
      · have := (Nat.le_div_iff_mul_le (by norm_num)).mp hk
        calc 10 ^ (k + 1) = 10 ^ k * 10 := by ring
          _ ≤ n := this
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hkd

theorem low_digit (X r j : ℕ) (hj : j < r) : X % 10 ^ r / 10 ^ j % 10 = X / 10 ^ j % 10 := by
  have h : 10 ^ r = 10 ^ j * 10 ^ (r - j) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 10 (by omega)

/-- The carry chain in H+1 erases only nines and possibly one other digit. -/
theorem lost (H : ℕ) : ∃ d < 10, ∀ a ∈ Nat.digits 10 H,
    a = 9 ∨ a = d ∨ a ∈ Nat.digits 10 (H+1) := by
  induction H using Nat.strong_induction_on with
  | _ H ih =>
    rcases Nat.eq_zero_or_pos H with rfl | hp
    · exact ⟨0, by decide, by simp⟩
    rw [Nat.digits_def' (by decide : 1 < 10) hp,
      Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos H)]
    by_cases h9 : H % 10 = 9
    · obtain ⟨d, hd, hh⟩ := ih (H/10) (Nat.div_lt_self hp (by decide))
      refine ⟨d, hd, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact Or.inl (h.trans h9)
      · rcases hh a h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · apply Or.inr; apply Or.inr; apply List.mem_cons_of_mem
          rw [show (H+1)/10 = H/10+1 by omega]
          exact h
    · refine ⟨H%10, by omega, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact Or.inr (Or.inl h)
      · apply Or.inr; apply Or.inr; apply List.mem_cons_of_mem
        rw [show (H+1)/10 = H/10 by omega]
        exact h

theorem high_in {k N : ℕ} (hk : 10 ≤ k) (hle : 10^k ≤ N) :
    N / 10^k % 10 ∈ Nat.digits 10 (N / base) := by
  have h : 10 ^ k = base * 10 ^ (k-10) := by
    change 10 ^ k = 10 ^ 10 * 10 ^ (k-10)
    rw [← pow_add]; congr 1; omega
  rw [h, ← Nat.div_div_eq_div_mul]
  apply digit_mem
  rw [Nat.le_div_iff_mul_le (by decide : 0 < base), mul_comm, ← h]
  exact hle

theorem high_out {a N : ℕ} (ha : a ∈ Nat.digits 10 (N / base)) :
    a ∈ Nat.digits 10 N := by
  obtain ⟨i, hi, rfl⟩ := mem_digit _ _ ha
  have h : 10 ^ (10+i) = base * 10 ^ i := pow_add _ _ _
  rw [Nat.div_div_eq_div_mul, ← h]
  apply digit_mem
  rw [h, mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < base)]
  exact hi

def Covers (N : ℕ) (ts : List ℕ) : Prop :=
  ∃ m, IsPandigital m ∧ m < base ∧ ∀ a ∈ ts, a ∈ Nat.digits 10 (N+m)

theorem valid_sound {m : ℕ} (h : valid m = true) : IsPandigital m ∧ m < base := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff] at h
  obtain ⟨⟨hlo, hhi⟩, hmask⟩ := h
  refine ⟨?_, hhi⟩
  intro d hd
  have hb : (bits 10 m).testBit d = true := by
    rw [hmask]
    interval_cases d <;> rfl
  obtain ⟨j, hj, rfl⟩ := bit_sound hb
  exact digit_mem _ _ (le_trans (Nat.pow_le_pow_right (by decide : 0 < 10)
    (show j ≤ 9 by omega)) hlo)

theorem low {N m r d : ℕ} (hN : 10^10 ≤ N) (hr : r ≤ 10)
    (hb : (bits r (N % 10^r + m)).testBit d = true) :
    d ∈ Nat.digits 10 (N+m) := by
  obtain ⟨j, hj, he⟩ := bit_sound hb
  have hh : (N+m) / 10 ^ j % 10 = (N % 10 ^ r + m) / 10 ^ j % 10 := by
    rw [← low_digit (N + m) r j hj, ← low_digit (N % 10 ^ r + m) r j hj,
      Nat.add_mod N m, Nat.add_mod (N % 10 ^ r) m, Nat.mod_mod]
  rw [← he, ← hh]
  exact digit_mem j _ (le_trans (Nat.pow_le_pow_right (by decide) (show j ≤ 10 by omega))
    (by omega))

theorem union_iff (ds : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (unionMask ds f).testBit x = true ↔ ∃ d ∈ ds, (f d).testBit x = true := by
  induction ds with
  | nil => simp [unionMask]
  | cons d ds ih =>
    change (f d ||| unionMask ds f).testBit x = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem span_mem {N : ℕ} {ds : List ℕ} (hd : ∀ i < 10, N / 10^i % 10 ∈ ds)
    (r : ℕ) (hr : r ≤ 10) : (span ds r).testBit (N % 10^r) = true := by
  induction r with
  | zero => simp [span, Nat.mod_one]
  | succ r ih =>
    rw [span, grow]
    refine (union_iff _ _ _).mpr ⟨_, hd r (by omega), ?_⟩
    change (span ds r <<< (10^r * (N / 10^r % 10))).testBit _ = true
    rw [Nat.testBit_shiftLeft, Nat.mod_pow_succ, Nat.add_sub_cancel,
      ih (by omega), Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, rfl⟩

/-- If `has d r` contains j, a digit of j is the nine's complement of d. -/
theorem has_sound {d r : ℕ} (hd : d < 10) : ∀ j, (has d r).testBit j = true →
    j < 10^r ∧ ∃ k < r, j / 10^k % 10 = 9-d := by
  induction r with
  | zero => simp [has]
  | succ r ih =>
    intro j hj
    rw [has] at hj
    change (grow _ r (has d r) ||| ((2^(10^r)-1) <<< (10^r * (9-d)))).testBit j = true at hj
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    have hb : 0 < (10:ℕ)^r := by positivity
    rcases hj with h | h
    · obtain ⟨e, he, heq⟩ := (union_iff _ _ _).mp h
      change (has d r <<< (10^r*e)).testBit j = true at heq
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at heq
      obtain ⟨hlt,k,hk,hkd⟩ := ih _ heq.2
      have hje : j = j - 10^r*e + 10^r*e := by omega
      have hle := Nat.mul_le_mul_left (10^r) (show e ≤ 9 from by
        have := List.mem_range.mp he; omega)
      refine ⟨by rw [pow_succ]; omega, k, by omega, ?_⟩
      rw [← low_digit j r k hk, show j % 10^r = j - 10^r*e by
        conv => lhs; rw [hje, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]]
      exact hkd
    · rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq] at h
      have hle := Nat.mul_le_mul_left (10^r) (show 9-d ≤ 9 by omega)
      refine ⟨by rw [pow_succ]; omega,r,by omega,?_⟩
      have hje : j = j - 10^r*(9-d) + 10^r*(9-d) := by omega
      conv => lhs; rw [hje, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h.2, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

theorem full_bound (n i : ℕ) (h : (ones n).testBit i = true) : i < n := by
  exact of_decide_eq_true ((Nat.testBit_two_pow_sub_one n i).symm.trans h)

theorem seven_sound {ds : List ℕ} {j : ℕ} (h : (allSeven ds).testBit j = true) :
    j < 10000000 ∧ ∀ d ∈ ds, d < 10 → ∃ k < 7, j / 10^k % 10 = 9-d := by
  induction ds with
  | nil =>
    rw [allSeven, List.foldr_nil] at h
    exact ⟨full_bound 10000000 j h, by simp⟩
  | cons d ds ih =>
    change (masks[d]?.getD 0 &&& allSeven ds).testBit j = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨hj,hs⟩ := ih h.2
    refine ⟨hj, ?_⟩
    intro a ha ha'
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hh := h.1
      simp [masks, ha'] at hh
      exact (has_sound ha' _ hh).2
    · exact hs a hmem ha'

theorem bag_exists {a c j : ℕ} (h : (bag a c).testBit j = true) :
    ∃ ds, ok a c ds = true ∧ (allSeven ds).testBit j = true := by
  unfold bag at h
  generalize sevenSets = l at h
  induction l with
  | nil => simp at h
  | cons ds l ih =>
    rw [List.foldr_cons] at h
    split at h
    next hok =>
      have hu := (Nat.testBit_or (allSeven ds) _ j).symm.trans h
      rw [Bool.or_eq_true] at hu
      exact hu.elim (fun hb => ⟨ds,hok,hb⟩) ih
    next => exact ih h

def Partner (m a c : ℕ) :=
  IsPandigital m ∧ m < base ∧ m / top = a ∧ m % top / 500000000 = c

/- A bit j in a bag gives a genuine ten-digit partner, including its
leading digit and which half contains its lower nine digits. -/
set_option maxHeartbeats 1200000 in
theorem bag_sound {a c j : ℕ} (h : (bag a c).testBit j = true) :
    j < 10000000 ∧ ∃ m, Partner m a c ∧ m % 10000000 = 9999999-j := by
  obtain ⟨ds,hp,hb⟩ := bag_exists h
  obtain ⟨hj,hs⟩ := seven_sound hb
  simp only [ok, Bool.and_eq_true, beq_iff, Nat.blt_eq, List.all_eq_true] at hp
  let v := prefix3 a c ds
  change (((v / 100 = a ∧ v % 100 / 50 = c) ∧ 0 < a) ∧ a < 10) ∧ _ at hp
  obtain ⟨⟨⟨⟨ha,hc⟩,ha0⟩,ha1⟩,hd⟩ := hp
  let m := v * 10000000 + (9999999-j)
  have hm : m / 10^7 = v := by dsimp [m]; omega
  have hlo : 10^9 ≤ m := by dsimp [m]; omega
  refine ⟨hj,m,⟨?_,by unfold base; dsimp [m]; omega,by unfold top; dsimp [m]; omega,
    by unfold top; dsimp [m]; omega⟩,by dsimp [m]; omega⟩
  intro d hdt
  have hh := hd d (List.mem_range.mpr hdt)
  rw [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh
  · obtain ⟨k,hk,hkd⟩ := hs d hh hdt
    have he : m / 10^k % 10 = d := by
      dsimp [m]
      interval_cases k <;> omega
    rw [← he]
    exact digit_mem k m ((Nat.pow_le_pow_right (by decide) (show k ≤ 9 by omega)).trans hlo)
  · obtain ⟨k,hk,he⟩ := bit_sound hh
    change v / 10^k % 10 = d at he
    rw [← hm, Nat.div_div_eq_div_mul, ← pow_add] at he
    rw [← he]
    exact digit_mem _ m ((Nat.pow_le_pow_right (by decide) (show 7+k ≤ 9 by omega)).trans hlo)

theorem table_sound {a c j : ℕ}
    (h : (((table[c]?.getD [])[a]?).getD 0).testBit j = true) : (twice a c).testBit j = true := by
  by_cases hc : c < 2
  · by_cases ha : a < 10
    · simpa [table, hc, ha] using h
    · simp [table, hc, ha] at h
  · simp [table, hc] at h

theorem shift_partner {N a c y : ℕ} (hy : y < 10000000)
    (h : (twice a c).testBit (9999999-y + N%10000000) = true) :
    ∃ m, Partner m a c ∧ (N+m) % 10000000 = y := by
  change (bag a c ||| (bag a c <<< 10000000)).testBit _ = true at h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨hle,h⟩
  · obtain ⟨hj,m,hp,hm⟩ := bag_sound h
    exact ⟨m,hp,by omega⟩
  · obtain ⟨hj,m,hp,hm⟩ := bag_sound h
    exact ⟨m,hp,by omega⟩

/-- If the lower nine digits of N are in the lower half, use the c=0
mask. Otherwise use c=1. In either case the carry agrees with the mask. -/
theorem stripe_sound {N lead c z : ℕ} {ds : List ℕ} (hN : 10^10 ≤ N)
    (ht : N / top % 10 = lead) (hc : N % top / 500000000 = c)
    (h : (stripe ds lead c z).testBit (N%10000000) = true) : Covers N ds := by
  unfold stripe at h
  dsimp only at h
  split at h
  next hds =>
    let y := z % 10000000
    let t := z / 10000000
    change ((((table[c]?.getD [])[t]?).getD 0) >>> (9999999-y)).testBit (N%10000000) = true at h
    rw [Nat.testBit_shiftRight] at h
    obtain ⟨m,⟨hp,hb,hm,hhalf⟩,he⟩ := shift_partner (Nat.mod_lt _ (by decide)) (table_sound h)
    have hu : (N+m)/top % 10 = (lead+t+c) % 10 := by unfold top at *; omega
    refine ⟨m,hp,hb,?_⟩
    intro d hd
    have hhit := List.all_eq_true.mp hds d hd
    change (Nat.beq ((lead+t+c)%10) d || (bits 7 y).testBit d) = true at hhit
    rw [Bool.or_eq_true, beq_iff] at hhit
    rcases hhit with hhit | hhit
    · rw [← hhit, ← hu]
      exact digit_mem 9 _ (by omega)
    · obtain ⟨j,hj,hjd⟩ := bit_sound hhit
      change (N+m) % 10^7 = y at he
      rw [← he, low_digit _ _ _ hj] at hjd
      rw [← hjd]
      exact digit_mem _ _ (le_trans (Nat.pow_le_pow_right (by decide)
        (show j ≤ 10 by omega)) (by omega))
  next => simp at h

def hit (lead : ℕ) (ts : List ℕ) (r x m c : ℕ) : Bool :=
  valid m && ts.all (fun d => (Nat.lor (bits r (Nat.add x m))
    (Nat.shiftLeft 1 (Nat.mod (Nat.add (Nat.add lead (Nat.div m top)) c) 10))).testBit d)

def pair (lead : ℕ) (ts : List ℕ) (r x p q : ℕ) : Bool :=
  Nat.ble (Nat.mod p top) (Nat.mod q top) && hit lead ts r x p 0 && hit lead ts r x q 1

/-- The two partners need only be ordered modulo 10^9. -/
theorem hit_sound {N lead r m c : ℕ} (hr : r ≤ 10) {ts : List ℕ} (hN : 10^10 ≤ N)
    (he : (N+m) / top % 10 = (lead + m / top + c) % 10)
    (hv : hit lead ts r (N % 10^r) m c = true) : Covers N ts := by
  simp only [hit, Bool.and_eq_true, List.all_eq_true] at hv
  obtain ⟨hp,hlt⟩ := valid_sound hv.1
  refine ⟨m,hp,hlt,?_⟩
  intro d hd
  have h := hv.2 d hd
  change ((bits r (N % 10^r + m)) ||| (1 <<< ((lead + m / top + c) % 10))).testBit d = true at h
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact low hN hr h
  · rw [← h, ← he]
    exact digit_mem 9 _ (by omega)

theorem pair_sound {N lead r p q : ℕ} (hr : r ≤ 10) {ts : List ℕ} (hN : 10^10 ≤ N)
    (ht : N / top % 10 = lead) (hv : pair lead ts r (N % 10^r) p q = true) : Covers N ts := by
  simp only [pair, Bool.and_eq_true, Nat.ble_eq] at hv
  obtain ⟨⟨hord,hp⟩,hq⟩ := hv
  change p % top ≤ q % top at hord
  by_cases hc : N % top + p % top < top
  · apply hit_sound hr hN _ hp
    unfold top at *
    omega
  · apply hit_sound hr hN _ hq
    unfold top at *
    omega

/-- For an exception either give a single pair, or index pairs by digit 7. -/
def extra (lead : ℕ) (ds : List ℕ) (x p q : ℕ) : Bool :=
  pair lead ds 7 x p q || ds.all fun d =>
    pair lead ds 8 (x+10^7*d) (p / base^d % base) (q / base^d % base)

def escapes (lead : ℕ) (ds : List ℕ) (es : List (ℕ × ℕ × ℕ)) : ℕ :=
  es.foldr (fun e b => if extra lead ds e.1 e.2.1 e.2.2 then Nat.lor (Nat.shiftLeft 1 e.1) b else b) 0

theorem escape_sound {N lead : ℕ} {ds : List ℕ} (hN : 10^10 ≤ N) (ht : N / top % 10 = lead)
    (hd : ∀ i < 10, N / 10^i % 10 ∈ ds) (es : List (ℕ × ℕ × ℕ))
    (h : (escapes lead ds es).testBit (N % 10000000) = true) : Covers N ds := by
  induction es with
  | nil => simp [escapes] at h
  | cons z es ih =>
    rcases z with ⟨x,p,q⟩
    simp only [escapes, List.foldr_cons] at h
    split at h
    next hh =>
      change ((1 <<< x) ||| escapes lead ds es).testBit _ = true at h
      rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · rw [extra, Bool.or_eq_true] at hh
        rcases hh with hh | hh
        · exact pair_sound (by decide) hN ht hh
        · have hh' := List.all_eq_true.mp hh _ (hd 7 (by decide))
          apply pair_sound (r := 8) (by decide) hN ht (p := p / base^(N/10^7%10) % base)
            (q := q / base^(N/10^7%10) % base)
          rw [Nat.mod_pow_succ]
          exact hh'
      · exact ih h
    next => exact ih h

def leads : List ℕ := [7, 8]

def allowed (ds : List ℕ) := ds

def eligible (a : ℕ) (ds : List ℕ) :=
  Nat.beq ds.length 8 && ds.contains 9 && ds.contains a

def zeroCase (_L : Finset ℕ) : Prop := True

/-- Read k digits without replacement, using a mixed radix index. -/
def appendDigits : ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, ds, n, acc =>
    let i := Nat.mod n (k+1)
    appendDigits k (ds.eraseIdx i) (Nat.div n (k+1))
      (Nat.add (Nat.mul acc 10) (ds[i]?.getD 0))

/-- Each 16-bit index selects one of 8! orders of ds. Its first digit u is
the desired digit at position 9 of N+m. Recover the leading digit of m
from u, the known digit a of N and the carry c. The other seven digits
specify the desired suffix. The stripe test validates the decoded choice. -/
def choices (ds : List ℕ) (a c n packed : ℕ) : List ℕ :=
  (List.range n).map fun j =>
    let code := Nat.mod (Nat.shiftRight packed (Nat.mul 16 j)) 65536
    let i := Nat.mod code 8
    let u := ds[i]?.getD 0
    let t := Nat.mod (Nat.sub (Nat.add u 10) (Nat.add a c)) 10
    appendDigits 7 (ds.eraseIdx i) (Nat.div code 8) t
structure Row where
  lead : ℕ
  ds : List ℕ
  lo : List ℕ
  hi : List ℕ
  ex : List (ℕ × ℕ × ℕ)

def side (r : Row) (c : ℕ) : Bool :=
  let a := span (allowed r.ds) 7
  let b := cover r.ds r.lead c (if c == 0 then r.lo else r.hi)
  Nat.beq (Nat.land a (Nat.lor b (escapes r.lead r.ds r.ex))) a

def check (r : Row) := side r 0 && side r 1

theorem check_sound {N : ℕ} (hN : 10^10 ≤ N) (r : Row) (ht : N / top % 10 = r.lead)
    (hd : ∀ i < 10, N / 10^i % 10 ∈ r.ds)
    (ha : ∀ i < 10, N / 10^i % 10 ∈ allowed r.ds) (hv : check r = true) : Covers N r.ds := by
  let x := N % 10000000
  have hx : (span (allowed r.ds) 7).testBit x = true := span_mem ha 7 (by decide)
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hv
  let c := if N % top < 500000000 then 0 else 1
  have hc : side r c = true := by unfold c; split <;> assumption
  have he := Nat.eq_of_beq_eq_true hc
  change span (allowed r.ds) 7 &&& (cover r.ds r.lead c (if c == 0 then r.lo else r.hi)
    ||| escapes r.lead r.ds r.ex) = span (allowed r.ds) 7 at he
  have h := congrArg (fun n => Nat.testBit n x) he
  rw [Nat.testBit_and, Nat.testBit_or, hx, Bool.true_and, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨z,_,hz⟩ := (union_iff _ _ _).mp h
    have hhalf : N % top / 500000000 = c := by unfold c top; split <;> omega
    exact stripe_sound hN ht hhalf hz
  · exact escape_sound hN ht hd r.ex h

def schedule := leads.flatMap fun a =>
  (((List.range 10).sublists.filter fun ds => eligible a ds).map fun ds => (a, ds))

def lowSet (N : ℕ) := (Finset.range 10).image (fun i => N / 10^i % 10)

/-- No upper bound on N. Seven distinct low digits are also allowed when
one of them is 9. The sole size restriction is after adjoining 9. -/
theorem assemble (rows : List Row) (hc : rows.all check = true)
    (hs : rows.map (fun r => (r.lead,r.ds)) = schedule) (N : ℕ) (hN : 10^10 ≤ N)
    (hp : IsPandigital N) (hsize : (insert 9 (lowSet N)).card ≤ 7)
    (ht : N / top % 10 ∈ leads) (_hzero : zeroCase (lowSet N)) :
    ∃ m, IsPandigital m ∧ m < 10^10 ∧ IsPandigital (N+m) := by
  obtain ⟨d, hd, hlost⟩ := lost (N/base)
  have hsub : insert d (insert 9 (lowSet N)) ⊆ Finset.range 10 := by
    intro a ha
    simp only [Finset.mem_insert, lowSet, Finset.mem_image] at ha
    apply Finset.mem_range.mpr
    rcases ha with rfl | rfl | ⟨i,_,rfl⟩
    · exact hd
    · decide
    · exact Nat.mod_lt _ (by decide)
  have hlim := (Finset.card_insert_le d (insert 9 (lowSet N))).trans
    (show (insert 9 (lowSet N)).card + 1 ≤ 8 by omega)
  obtain ⟨S,hin,hS,h7⟩ := Finset.exists_subsuperset_card_eq hsub hlim (by decide)
  let ds := (List.range 10).filter (fun b => decide (b ∈ S))
  have heq : ∀ b, b ∈ ds ↔ b ∈ S := by
    intro b
    simp only [ds, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨Finset.mem_range.mp (hS h),h⟩⟩
  have hdsS : ds.toFinset = S := by ext b; simp only [List.mem_toFinset, heq]
  have hlen : ds.length = 8 := by
    have hn : ds.Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hn,hdsS,h7]
  have hlo : ∀ i < 10, N / 10^i % 10 ∈ lowSet N := fun i hi =>
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hinc : ∀ a ∈ lowSet N, a ∈ ds := fun a ha =>
    (heq a).mpr (hin (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)))
  have hds : ∀ i < 10, N / 10^i % 10 ∈ ds := fun i hi => hinc _ (hlo i hi)
  have h9 : 9 ∈ ds := (heq _).mpr (hin (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hd' : d ∈ ds := (heq _).mpr (hin (Finset.mem_insert_self _ _))
  have hlead : N / top % 10 ∈ ds := hds 9 (by decide)
  have hel : eligible (N / top % 10) ds = true := by
    simp only [eligible, Bool.and_eq_true, beq_iff, List.contains_iff_mem]
    exact ⟨⟨hlen,h9⟩,hlead⟩
  have hallowed : ∀ i < 10, N / 10^i % 10 ∈ allowed ds := by
    exact hds
  have hrow : (N / top % 10,ds) ∈ rows.map (fun r => (r.lead,r.ds)) := by
    rw [hs]
    exact List.mem_flatMap.mpr ⟨_,ht,List.mem_map.mpr ⟨ds,List.mem_filter.mpr
      ⟨List.mem_sublists.mpr List.filter_sublist,hel⟩,rfl⟩⟩
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hrow
  have hlr : r.lead = N / top % 10 := congrArg Prod.fst he
  have hrd : r.ds = ds := congrArg Prod.snd he
  have hw : Covers N ds := by
    rw [← hrd]
    exact check_sound hN r hlr.symm (by rw [hrd]; exact hds) (by rw [hrd]; exact hallowed)
      (List.all_eq_true.mp hc r hr)
  obtain ⟨m,hm,hmb,hcov⟩ := hw
  refine ⟨m,hm,hmb,?_⟩
  intro a ha
  obtain ⟨k,hk,hka⟩ := mem_digit N a (hp a ha)
  by_cases hk10 : k < 10
  · exact hcov a (hka ▸ hds k hk10)
  have hhigh : a ∈ Nat.digits 10 (N/base) := hka ▸ high_in (by omega) hk
  by_cases hsmall : N % base + m < base
  · apply high_out
    rw [show (N+m)/base = N/base by unfold base at *; omega]
    exact hhigh
  · rcases hlost a hhigh with rfl | rfl | hh
    · exact hcov _ h9
    · exact hcov _ hd'
    · apply high_out
      rw [show (N+m)/base = N/base+1 by unfold base at *; omega]
      exact hh

private def row1 : Row :=
  ⟨7, [0,1,2,3,4,5,7,9],
   choices [0,1,2,3,4,5,7,9] 7 0 591 0x77356cdb7e432c9d5b4c326c0bd438af348b5e0f4c08178b825c895347c54ebc46f5131c22755f5a506c6a5f43245df54a0213ac20ad8a10842b45f56fc06613217b915860f92e74097f432276d40275449c2fc3456481eb387976a480ea7aef1c8061e405dd476534e583eb37d2989587d294b58c530e7497e31c65485d0aad21a44cc54fcb4b1d382f2c7a049381b50a0c113496c1978519e27c872a0a40bc8dda122b62cb444c024519db94878b77626d0353028b79ed7909439464ba2e84174539dd8a5d075c36c451ca450c1fec6dcb186398ec956b08b15ae465007c95777308ec4ec76b5c99e10a847efc27bb34db3b55289d3f4d00f74e8526f46064442d41b42f34542056f3967b2afd7cdc88dc6b5531f281bc0d6c1ba0830a778d98dd2bc93fe38c4859bc07040284334c7ec24fe48a1c2fbb305c260d0a302bcc74e3480b9a2023cd131220fa66332eec681367cd67f43b6586a595050194377354144aec18bc1618446d21d927e9843a0c6575b38cc51e4d803358e48df2407b8cb39bc425f4143539fd2193364425a52d7c7aec79dd685c0c537dd381a59b422f73416561cc9c3d2cfd617d157a2b72823b5115172c689b55f580432dbc462d2ea47a3d3fd35945274c3fb329a45d6d60f21fa32b6a9cfb639c683b47132f0d03ec7caa89ca6d1f608d8b0d65bc7f9436dd5dcd0c0b701274c037f54a5304db70b322a587e3678d137a819c0ec4346a25d534b498f9640c75150b1381ff22af61a48d1b9aa209a39bec55c359cc9c0b33dc57dd491d02dc61ed1d0b792d38949c322b4d02d541e0926a69b3682329f405a44ec459422c481a03062412eb01b972f25ccb99e51eb569d21bd097d411aa3dd2176563e349eb730d3cac4e753f6d181c7f4d16ed4a3c5b747caf972a52bc8f8b34e3405573d23c1b591d5f0d2478407d5bec9c7a6a5d398b7f838dd3944d765328c32985427521730f35168575f86342547d095c70dd553380979824212c415d4fd345656cbb87fb1914510c9988437c122482a48f0a5f2c6ea223d2125d55ab1e9537636abc6a052a480fd559ac5fbd0a8d5985192b646d5bcd7fe44db3492b68da645c732c2fa48ab50b8a52345fdb18d514c342fc1d3a90830b2c2f6c4c9b963b4adc5ca36eed2bb191e243ab40cc70f457ed9d2b92637fbb8c733b3c77e5710a502a7ae4682c84e058ab9663404b852c061415d25fb30cbc15fc4dfa1aa476f24a2d9d22297a4a1c347a211c8b3d6e4f796a10a358fd30453dc27a2c6ea58f1321e39bbc68cb2bef04a54cda3fa425444f9a53323e558f731a6210e35cea7e0d86ea08dd79bb537c1d5b735570b52b3b7663665b15249c0d011493746152514b0f43021348857f4a84451fb5551c7f5d834456c2515c723320740b44281a3ff255150a558a3f3f632fca12440d64870a1a850d9a04b39b32004442bb0f2b9c3c00f38a9373757da1276b532365722202148d17ba6212378d57571b5c64d21e3b4d43693c9a7b8c851f63836d4e122da3085a7b8281bd018a6e43115b961d52e375841afb7d1284526cab08fa6f2b568d34230dbb530a85da363d66e32b3808fc8f230fa25e1c47c2491b888c26347a1a2eeb5a12524b60c4958590da668364734a8a4e7123272f0a98f2,
   choices [0,1,2,3,4,5,7,9] 7 1 616 0x4a8979df197c55fa6ee271ee33145fb46924279f0ccd702b6bc5528c4d9f43ea3628884009ff863e32b0580a8eda05d99be426d462df107e20a7208f694f4dc71b0a27d0839f83ac3aff552986ff0b0c15d7598f333090e04e807c3202479b878d38828a7a3c8631271498fd273402ef49022a649b70499c8b961f21120f187f4f5f0ada5c1940f859fa11e873d0844056cf02970bc94a873458277f245381ea64b1276088b08ce404a209f0250f31ff4e24844d0f0117475b712db044988f77841f82b8425c25762daa76981f3f7fe88de90b7145df4f1d7a70128a1da70f6f29073ec7631f0d567daf8813514193a42db170e797490cf342ef21f75e8f304852e88b903d4f86a713e04530856f66cf580889e970743b0172b73fac994f9d5c6957470466af98c896a03dc390e4887f4dc8288446cf82710ee80ac169604e113437890c7c886fb93e8a3c4891091c9127e74d588bd77d3a0e791cf934c10d7d9430436981725e4051df53815d487737841729a41d970f37826723b78dfc534882db6f8012c090a06b098b8a8bc06f683b173a7f237739a25ad829a1396b68df91f8081709ba0a32256070f0580f34f402bf894810770bd02e14757f84702be77fda0fc1018f8f899d4255c08df8417f97ba52ff45e767400c7857d74c4193091087451f10c876d71cd986e7205a9d620311829b4e91096f1a670f040e58197750c964884ccf7f49530831aa537a6e5f1e979318906f9690212880c46690140167441d774bd13d389d799cdf52410a2a1131682475d868f03470307f850706576f585fd577d03ef88887958a11df576d479521d80cda0f7918cf8ab15c086e984bbf6ff249c5985186258d080aa11d5c60df0baf2f82551f472036912d617ea82a09838f79e80e4023008ff896087cb7353f91475791814f334a1af178927ff262b968b87c724fc75d917b7721010caf2faf51918a386f9850f72da16cf085d15cb83808569f98740bcf7f1c736846b866c83be80f490477003026c448003de96f006c2c14409463686014ff840c5b212d3024652cbc571d1b182adf6e87499f00f918b12d941c2a5d543fe8232143a12a9d5eb01a4f5a2f31507dc47a1f5c72471f290986d09a3240f963ef13871108883f15bf973b69f24ec1459012292a99449918110b9954c5903c7c7b5e4a69a94aff2b584031737a9a40837a9cea076c51e78b497ad8068c50d90059891832ea313132300a922431473752139c39993a339249970c239d0233f9078a8df01baf19bf919270c71bba558f7b375ee043193ae95a7a2a795967948a37622ad10d8187e429c2591282882ff888a29c427090100f5a6958ca5be915081dd770e1575796a8371402cf933c01c99652076754395a81296220711e7757521d87213a444127ef7f6338781d8d85592d221958573230ea9b7a6af17d1679784edf485197cb123882780e2f5b6a49c70e199c11846704c10b8872b25baa20bf52ba2a381d70224765df377a37005d294f874a8f14c1412f0af1190a22c20110040028d83e72374f0a81015945408f6048ff8d5c70ea54b83d3a2e6115f93017102164f003e1241a398141412dea2dd0469286ba4d522c0994e22aea7e016b814d294d7a0cbf31e108075d7f2f490db755ef8a128be91339694133114f60717a5c31210a2e8a87af46f90b1947e14f598c79869a4e51934a50b198945fcc8f5232d00d6142e9,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert1 : { r : Row // check r = true } := by
  have lo : side row1 0 = true := by decide +kernel
  have hi : side row1 1 = true := by decide +kernel
  refine ⟨row1, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group1 := [cert1.val]

private theorem group1_ok : group1.all check = true := by
  change (check cert1.val && true) = true
  rw [cert1.property]
  rfl

private def row2 : Row :=
  ⟨7, [0,1,2,3,4,6,7,9],
   choices [0,1,2,3,4,6,7,9] 7 0 591 0x5a5f492750b00bf541822ad75f851ae9188f2eda10e378ca38946ab733809b6f7eac3dc4753972958242724a87736e7d1d5c4ac430804a63289d36da647245943722570038150f4d733c47dc1afa29544b8730bd9cfb5e2499e563aa6cdd4d8a25ac246979f82c248fc81e8794f0019d4372229443da86d4826b973047a354141ef580747b855318721b37fd454a52700c536df88604414a111c42643db36ad577da907a5ce92833627b777c3c2f09150734636292fd7a0477c20d38154511874932053527272411113c56070c1c1ba401d04963249b003045e5930c336326856f6c66b453f424f48eec99cd083c917d3c6d5b058d5a7a1d804c4cd426f28ee426b4004a7cf510146bf0820c1a5c69c27aeb37e7949c8954150d761a14cb89da94dc9a354f6b69cc55e5084d1aeb90c52fd08145618c84336f4a27dc97bc99543763482458623f0b739d1aed97b553fc17633c7c4d9c3de535ea092d1fb4143529cc0b75944f43c82b92153d56035dbc5507493c609c2215391d8b0c0dfc978b174537488efd878c02f462536e8b5f3b6fd373705ba50a950da46e12102d016a952a67a4003547fc824c487a3f54828c4184336c68fd51bc77b26c0d271b633c8cfd12c327f94b00863f9b7c5b7b4c6b8f9c05d32be749dc730551f41ba31c3b7485375c2cfd02db3035919b49d54dfb20bf7deb360d7422059c58d309241f8a5f1c27ad57522c2b14c43f6021650f6c8a1b29bc265a523d88442105885c3e9c21c3510a46e356952c330414767c95bd85338b4b7d5405f5261d6a654dbc03cd3a7d2313631c309591ba53d38e1c73ab75751b3c3a2b021c79a3881536ac6a3b2fb4956480337fb45d943d2a5c231d0c3695800c99733bf29d1c7ceb5e725b6a3083899b5f920e6547b95fec21a44ffc8dfb6ca382031b7c5b75137d02a566cd21c57f92506294c240034bc45af31d126d94079304c5497c1dac89ed37da716570545a4a8cec7fa410a22755154b60cb02224eb10862373c736566f4812325a30b84450d669d4073571c0df2668a8664108482c3311a924d77dd8a7c24e2134c326d01442c1b5fc57b3298e9964291ab76fc9a657002735c605324f5433b63115835785495735d8383307cc52fcb8924317b81144162575c74f341925f6c103b08fa39532d8a177534da662a870406a464355e4b7433942a9acd246b710450125efd21ac2015644524440e87428b185b5eea257c6f0b3509252293335d143b235bfd0dd30b6b3432210b4d4d9aec6e4a098473d8871328eb98d52e6475f3485b8b0a6adc6d236b459722641490625e6c526b3e0b72eb4afc55cc295b7cac45512032970c4fed027d4bac2b0a4f03249c5d8a5cdd678c62ab1d19679320e50b130ccd2145424d60ba59ca864476ad3ffa88e422729bba67d408fc49224bec03e903db8f148adc82a28e2a276a522370dc688b2b4d9b728214294a8df44483684a7ffb577d8af2478329ed59553683727b4f348335112c7c1a49422c736b9b24d336c25caa594577ea7372316206848be2619b61339964033245aa29af405a190380ba4cf332259cca16a571b283d335f35d2907ea320338349853892119f4299c141011546b3354da2e6a01143662623c617a472a5fdb21ba3cfb76c31c62,
   choices [0,1,2,3,4,6,7,9] 7 1 603 0x27be10661b7c05d77d9f2b7033b3941528624402396d7f6a1d410f4e5497470010a8873d36b766a744d076521cb91cd744179d514ab3111976bf2829561879a74d4908f1371a87ff37bf5e611a5064777f2947b71c9f83a8121c3bac5534043a9c529b9260793103346068e8014705e770fe655859233e27610a15b7887949e737a810cf73a152c24c8e8bbd4cd996e213ac80e741583ca327261ba77cd77cc707fc73ad235089aa4a76151f52d05354236f35a01f5f61b996a477f07dc767a046da29fd482f931076a44cbd06123fb721b36dc282383a0f9c318a1134218a509b3a144e1139970414cf8a7f2b6860f018b98f0e51b090cf9b347fad933f5f49436968df52c47e0709bb772066f9543016ef6d5f12d73c6f2562420961f8882585675f4f00471960597726f883299bd6583242d17188691235f789871348857f495f76777e304c2a9adf1e802897465845901fc12e3796e76c17660f600145c753e04f78348f6ce746772b727d272f9060185157328a5dd9376f851a86f83e0828ca322f208148b512a732281d1797e905ef142068dc5437724056ec0cd782cf3b5929b8461f2c9177a74f108aa83420798736f94c177dd9373f0dd86437547987cf07003e472f7f26c0950955a150879952037f15c74f702b47641f62527d791f055920828471cf927934cf57718e193a79628f58887f77985f2caa04377629522257fc7b2b5f6024306a3f5e5708e7325a137a978a8620932f76608c084d9935d87c5f18276e3a83cf26e275b751e047cf30a7595f20a0942f9b57185f6d921e072c7098ef1ff103783277574f940f11b013076dc70c6b335a049774bf2eb87dd700376cd776aa94ac0c3793aa981f85ef901069e9433774510dbf556846c21ca0635216af4990696f1eb500c82949817787b82cd93817848833e215b82b202b2787754bc5468f198f8dc714ef4d18000836c94c9f82b00b4137f015b1719f1bf98ad1074f07243a701759154885f513a2314815f757f957ee19e8832292624e7458ff18606a56278f1c023fc7835f90e20ccf856253a92d2200af6f0712b896e93990682f037a5fef1445048a3fae09eb9d2a0bdf81f077cf098a375847976254396f43f1597a5991354897ba2aa0283f7a29906d590954c953b96b3a431f09ef07c74c076fe9565835ff1a37352f21379be765f852079a915e589639909f2d291238379f9b0717f767505e55988013472f9f1c98477007d730073097752d1dbf510f91205b9777fc0b9c0fa79a6102f26b0f550897398daa78f80e301f4a66bf83570f898dd220b27377439f61895891312910ab05c77f473a585fe2700f544789377ac19b3032c73ddf6edf13a88b6d43bf65ef504f20770507897c15075c7d0d7a54e890f23dc212aa96879227586d474f91bf4d2f2d8184c86a60149f710d99c029df30df1fb83878820760e2132739c217872c1938ba6a0a92c6699150a009573392581250aa3fa70b794b6708480e029060358d754794290ca716906fb75a971f67396a85ff4ee713b82432354f80d7506184377f41660b8e008f636d4f52093b9f54670ef225d935a788b8002a21f7220f3cd034710b10022f6a772659071f58f21e728c575670145a5a877aa96015008f7ff1736990a273bf740f292a69a2830a2c12413f2bc289f00bb8114752df6057,
   [(4000000, 9685743210, 8965743210), (7000000, 5892764310000000000065839742109862754310000000000096827543109856743210986574321078549632109685743210, 5893764210000000000056839742108962754310000000000068497532108956743210896574321098756432109785643210), (9700000, 5798246310, 4985276310), (9970000, 5796824310, 4987526310), (9997000, 5796482310, 4987652310), (9999700, 5796438210, 5987643210), (9999970, 5796431820, 5987641320), (9999997, 5796431082, 5987641032)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert2 : { r : Row // check r = true } := by
  have lo : side row2 0 = true := by decide +kernel
  have hi : side row2 1 = true := by decide +kernel
  refine ⟨row2, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group2 := [cert2.val]

private theorem group2_ok : group2.all check = true := by
  change (check cert2.val && true) = true
  rw [cert2.property]
  rfl

private def row3 : Row :=
  ⟨7, [0,1,2,3,5,6,7,9],
   choices [0,1,2,3,5,6,7,9] 7 0 584 0x704517fb80678cd323b21ac954fd1e9417a867ed41eb85052f354cc299e4908f58b7253837f773f3140d3c644dcf8164015b7858666d5d4c6f740aaa85153aed7bec900d7a4c117c8a3d86dd58f3826221aa3c938bd28da20e672c34071a0d554c62041a3a0c6b7d24e350045c949a586d8c4a5476ef84df71dd898c843c7c7d8c1c486b82f360db97846cdc51c374d28b94056c6bf48885524328f46f65976f57eb12e400545e2d34b33b9465e443ec388c8b741ee09ac71bfd96e3907c4aba522527bb0d0f04eb6b2c65448434403412ed5be11f6c2bc203f4353249dd45b295ac44b22dcc0c742ff382e4990c7ad569152db44ffb58627f2d410d731b0ba751fa146f010d70d589a45b6a44ed4a5d7954692c8ba35acc67742e5426748b457b3428fb7e5428b2337236d463f48b4c7e1b36256a9b6d4c767464d44b37118a74240bbc338203e461c44caf6a945c622f74215431f417154f2d81c347fb834b3c2c50b462dc0a942be4001c74530a0c088b636c8eda82eb69ca7233541c37dc130c4e1a653c942c6c8c84ed15ec2350260b9d6c9314475c8c2b1c032b9a54a53b04336b563c2b5c0dc38247852c6514642f07bc40303aad22742f1c576f453473d4927a13f451c47542193453c40073271b6a52518c675d921356fb4a0c79751f8b232c6902619a93023bdc802c19c522da5abc347c3d276c8252bb812d66831cfc64e2804404bc9aa39d2f521432bd848c4295733d70ec93447434569f299b8c179b44037d164c3e5405db3a8c193d979506c5905709fb5ebc2e443d3417644b5a73448af2539d6214295c531511c46aa738dc84ab8cec471b21f3052a762246c50e7b185c305b380b39b3221583bd7b8464e43873210515453cec83ea49342cda510c91447d241e626bad9874359d4f1370bc48a402f34f3c257c8d9b13cc510371b428752424456416c5006b80bb61cc4df558cd21b4221c118d1c4d113c9d378137984b2e25297c77c094b3703c5175166c866c973b20a23aec933430e533145f9469fc825c357c802382a498cb8db4796a4ba424fa2045515b4b133c6a3ed4246279fc070b31e511cc5bcc2234193a26bd26626f4c00ad1e6c87bc8ff443248d233c8c324c557274848f7c697c28642f93355291643c1f230d6ecc5ee41e3b28531d5d7d3432720af2981316a41c6b7e252ddb6f544acc5b1d6b946bcc9ac3318432d53b84257f1ccb310b374c362705b45e6b47342ce40cfc441a394a37e8714418bd84ca43bd7b7c860b19fc123c86949a8232da35645dfc4f552a2c934b4b0c0f8b01474f1b400406f4141d9b2b8b9c27fd1d0c1b947155383b21f7481c75246ce5178a2ed48be8603c1fe44cd2316c296484c54f34906a8a7f12ad60dc052572fd859a6d8239bc4c3f98f40b9780aa479c277c14dc53ea63e41e92954d272c83a40f2a3443273b86847d1c628a8d2c576c57c40f154e0446755b840b84198416842d6f74a4428a1694847c82cf9cd30f0b0fad176c6ccc063c07145fe58b243df3436c48b406234f426a4a4d9c30a2627a3682838b6bbd783c678c038412596c8592d3397b075a9a3c466c4d0c9d7c04c258e42e1c4bf21bff6c94516a59256fc4116c1992546c11a39a9c,
   choices [0,1,2,3,5,6,7,9] 7 1 604 0x72096f59566b74803c376ee52f68583631d8827e93fe04c02d8731e487480e3e616d009252473faf912c62059bff887c1c098dd11aa961a70f074a1122188f969771310a3e3058711720247a3c486b7085df515c737186c8374598af8d6f83df3b2f802482287de845077e190490956d3a008708692000722dbf280b2ad083597e4768ae43e504bf5c5d018f86586ed52e451b1c937724dd30f18982265c5d4d56c416602edf24b733a70110816305e20ce9852d59477068814780b73b804919115d2cd6037775fc7fe943991b5197c828ef99c095f0080c4f4c7b283a7001418aa867b08518115050344170686641256a507ab90c877cb06fe94b301ec87f200cf720b782478fe41dc8740023704e6f55d51f68737f5477204a55381b786b452d305d442c497c87274805785f1721d2309135409a411c043c17527806f713f94df832f58eb84d27385793f730002e5853b564920ac864d03b4752df42f046ff4dc50bcf45f732c80d974d3435e4260f0ca88388897166c85ee8618796f86e789438609f44af07d10ae15ae82ba935f80d8989886f6785dc6d402b54983f73e92d9097302df799f78b389a1795612de77ed14ab476575c9f17f745c899523447847752c776d14887780a5519870019a751e733184431105076ff5c308d61540783474d473ea04de0963e4ef010c740c0524f7d2561b906a183dc3a1c436970a863ff92df607d5ab11a4763ef49e92b2424416f3517577f97418f070402c867f735341c37172f41c82ae468df8ad71a42236a82313ed02949413035b792b9057011c018f946900f5f8b279d4000a738489a357e0f3b0c670c438f231f68e816d17d2045cd0b2814e70f41027051102fda76209acd5daf862c2b986737860f1eb58a254b887dc73f2f7f5755782b512ada886888670fdd9cc81b20548808f746af53674600152f63f8344057d851a904688fc053470a54514189c920ff01b82da91b825a49986827e897985c0e3bf0577063af0759043f839d529036d75c9761ec0aa72747078890b93a67768031e887bf6dc8086113882e5926996cc095a9670f94ba27e50c9f039769f86fa06f0c46e771c839ad2a210e8f644051f811512f7757f95f0d50271770803e35a86b7f30d08b488a68477f23da3a27879555f90ce01dba519e51ff5fcf822d34af4d224b983cc732815337718027185a5f8d481538289283d032f72f4f366f20186b8f8a8046e840974fbf93d815f79d799c374dc846f272af55b791df64c848a727ca15091e4f2e41265967c0595c441042ba70880bc90d0d0eb75ac7048764e81337404c7f4158b12629215015510e681c11439a31b98ba75c1816c02c082f1097414f017b601978323a5ccc04882b777a3898a90a7f796827876e324c3433f952327d1517505d07110d7c625c1f464710102f1f81c28198257702798abf7f985eea363041d61e2f18a091ff49ff46ed56472bbc23820a310e946e5733ff91303f7017774b505c525c0716587ed0895a37192ec7651719674d91500f388008c885c157d10e4a05a718df5614519778c96fbf103f5d87540f4ae84fb81adf54d805d116bf46570d524c7410b060cf3dd859781a5f1b473f0f5da083872bba475837503ac090c829706c7f72797a486aa10b0722f926e783b86caa4d485fd97bbd36c9187f406f8fbf5ea8281f,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert3 : { r : Row // check r = true } := by
  have lo : side row3 0 = true := by decide +kernel
  have hi : side row3 1 = true := by decide +kernel
  refine ⟨row3, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group3 := [cert3.val]

private theorem group3_ok : group3.all check = true := by
  change (check cert3.val && true) = true
  rw [cert3.property]
  rfl

private def row4 : Row :=
  ⟨7, [0,1,2,4,5,6,7,9],
   choices [0,1,2,4,5,6,7,9] 7 0 560 0x85bd168c81980cf2322b0bc1291d989058e484ac92db583258fb38185f5382856b40638d865817f782d10c651ccf1e7c8f597fdc957b1e53460a37ea3a530a8c89a8355550c04c2213c34c542b0c12ab677d17bc704b8e7550039aab19cd499714294a6372f562521a7b86e0919d8875258319fd063426b311dc6153373d83ab4fed6d5c2c6a78639a04206b66d24b3d8b0b12ad1d532db470942169834b57949a3c85b212584e746453158193580cbc8b4c1fe718ac81b38f0555ab2263953b7a243d253a7b208f095f702c95c128f53f4c141c070d1fe584d230542b8c4dba6fe38c6f7fa46f3d795b793b170b1c230453582c5a150ca79ac393eb02273d0c364c79b448a7850571e27dc370dc19e39b4c68f472e3172225956d6c030f2d4379bb041b0b6a3ec3373b3bc33c3452bb8acc55d5890c363424036d9b4cb41634246f133486fb299c56e388e309903c8279007c6469932f857da46b9398eb94ab97eb1ef423ec6f2353d398ab849d755c20ec036c43f47eed48738cdb5d25145c16ab0ec71df280954a341aa46c6c077c9b945ffc27e5633b3adc549b70fc48cb0cec1d63948475776ddb20ac84c3506b269393835b5f589b9984186b32351b957d441a4b9d77494b33538abd605b39e36c2b5b74052c0fa3274c50fc02030d94018c2ef45f2321cc6cac068b2ffc523c2a93662497fc62c3204c7f8b5c2b48034b3373ac38ec61ec762b6c70826210f44d5c67d35da443bd9b3340bb6d2b530b422c5078991b76b35dc464730014753314730fcb468c2967111b37cd917c32841c3b52f454f27423735c6de422ac25f360ab0b2367a527bf95131b9c200d9c6c975f6b6c2d3f41b4350c352424bc9beb08b4188d48137c5b65dc6bfb3db306935b137b6b19d3739d86ac8b2b7ecd59a3019762745af42e8332ab554b49cc56f371ab124c956337fc89ac8bac809386e439dc63fc82032bd3929c1f0b552c931c197c97c42b7c84eb13d3777c40cf34af71c32d4c9cbf5ccc1ee455e47e1496930f049c2b8fcd7ae34d037b3454b470246f858dd38aab741d16dd503f096294457a0b4b7b50d35e0c6e64020b6b15018457f582b35c2891c45393052582643ac4751436939113475c39538104431c39373ddc86738e3c69e35a333e845624073b2c8b8b943bf43f74922d7acc41ec07dc80c50a1c02d351032a244273185c2dbc61844713503c3eb40d9c33946f14653c383f5d7c262c8d3440648d2c2874753c606c3b74233b047c912c72dd588f9d2b5933280c4515245b3104524f77cb5fc434354dab451c7cfb5ddc45d336fb38db8ed4619b97e494fc4fac4d541f7c994c320c5cdc7c9f1fc3215c773d328c35d49b973da39393545b97797efb21f316bc54336d44788c517398e23f6c040c80747a859b2c246c9c7c64fc8e8c2dab58a426dc487c383c9d44077f20f35a734a0c0b8b3b5324dc7f1b978c8eff2ad35d0b414b877c372b497d769c69b34f85757c74cd755719988f9b62cb93e43af396d3169c688b42db714829535a9b793431db8994872c7de395450cd44d1c6094858b,
   choices [0,1,2,4,5,6,7,9] 7 1 604 0x72965e5314f075b14c084176cf1872a696c3c6640ba07d974d05c4833f83ec08af909f976f31b7910b8657094499b00255c72085388421f1a7612082ac29075211581df6608884c45a14ddf259878546c5e32c1480f67574d204e231d4803461e9f17a325ab6c2c99dd42b7509c850c7d4752846e59397456289b2399d95e981d9489f0849998342c7552e73c5f039682a32c590ebc050b430c3349105f67e81cb5648d4791121b999921a1256b7d1c72482c217b1f05396ddf7d994fd15f947bdb68e18a123c114c2f4db0369c04b0224f754f48df3cf088185b086a403960941d54e402df8c479ccc57184ea943d0689b83737d545fdd48607be7124066a00ca906075d3848048aa169f010ab63975371330769277e89282737e853a706288db423813010328a763b020769f903309851262802900df714583acf00a8795c629808c37c5f44f71a1f7cb9127051b7098760ec5c171950499825882bdf2ea706878710959f175874e78f581a98068f5b003b59066f5c5301e985a815f98db9877816483048538719c74ff746490f67067923778c592ae7719f20f0788b1c891e588a9078dd02216d4f553792020c602890752891bf600883896e184c0f0d5080242b854a577c09180f847785995d5f3bbf9b37956c2d616f9754a1521848ef33ad29953f107a2f9adc04f72ab0543883249b5f3f096900466f24ef97489c814a4046c030575ddd78006a8885b840bf6b6b65d097c00fc95a4972e034f0890173f95ba148b122c87d777f27362c464f38ab35b1586001a78ca87b1167719728828459d4677034540138516807578e806e6486c77bbf6fd39c114b0016414718902d45c77ff762595a90220112692e08441f52c11b670b97014899f063f85ec16bc714328bc157f72b41609165496c6b8438978c501726482d102f5f1d0712e7033f04bf8f2f300240b785ef4cd807c8607779871ae8684083f8931920386a088fd141c7796021078467112326582ad9739975113678978d41203490116428610f086d1f283047e8569863116eb7569f55003147866c3418767f22693781583846d73c1f584855ed0bb04c9828d96fd7402f543158f99cb420ab7ce727412b5c6f7006cf527916c955fc18c974b005e8921964a05cd005b9478011884af152f10241314c1738331b49c7572831794af742a144f85e7903f959076130398833cf477f05a918c04037805820c82d9a56bf3c5894e997d7164f7ad0335798697c995be992c850406ea0321b35a1946b57301b1813984bcf592939d08e4082009bb1129155270ed88e0059a84fa17fa93fa1133128ff32e733900b294f218b293f9038dc1eaf49f17c7f4bc80bbf66693c801bb85f1711174f503fb125d313d85e4f386555302ec10a294adc34a94579116795095497612746d83908689f48c868d06b6993305ca77e1d06913521469219978887868d6e1f07c10c6c59d789a766890b773429682f58e17b50264f758911ff8f5f07ef70a05d372a4993a15a8726a961e84d133bc845e872307dc76c2819319664842888f82b2f7d294661851a15511499468f495f8ae81f286e3b62cf4af982198a677d09497097171d142758160d176976f091b798ef05a1369a1f0710977bb4413f5e1c72990789511f42c0152043103cc13b818b99404764b811a75309995904901ea4986c,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert4 : { r : Row // check r = true } := by
  have lo : side row4 0 = true := by decide +kernel
  have hi : side row4 1 = true := by decide +kernel
  refine ⟨row4, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group4 := [cert4.val]

private theorem group4_ok : group4.all check = true := by
  change (check cert4.val && true) = true
  rw [cert4.property]
  rfl

private def row5 : Row :=
  ⟨7, [0,1,3,4,5,6,7,9],
   choices [0,1,3,4,5,6,7,9] 7 0 560 0x68f554404f0021746faf1ed72aac275b31b828952cb768bc2ea29c2c40b95f181aa21fc500447e5b6c075bc4640a2dc4023b48d427fb31a23dfb2f483d6548220b3c4dbd960d512c9a10530c4bc38c55033b83532755073a20cf2d9266d4168a764d5dad4592443a58ff21bd6e4412c755f5304486843e5c01ac931458f4565b5104121b132b438b551a63776f8237ad43821c8089b32b240c5522a48694513d2de3365a10e3784b6dcb629a44f350fd2b0b56136d050e9c16b22e4402bb8b2c2e2507fa2ac48fcd9763752f290c527c3b603182317d9c05088b2ebd1933475440ca56c38e331f45817a61148932541216ca65f54e7c1b6a0b731ebb65b2285c657c690a387b1e54182d93d84e4524d3170b2df50efc77a85d2c0cf395da77c45ef2632b05e4810c515432e73ea44c4324038d9b8a137dfc3c758e14381243fb4f147beb570452a57ce347e5911a957405ac729483e381dc4d6334933573887484422e94294c3cca844b2923445d6bc33ed43c041c0377549d7c5c95206a079c8f6a3aef98925a744c6b17a327837a8382da2c6d1b53196c1a674a2a5624723c087c7f5c677397f4378c0f044e74262a03d4858c0c3d002c534b083a69e492332d84430c0a4335c7118b730d09047d5455b4558b23bc3c637f0d680352024dd2653c340d24b4848b33445a6340f75d0d1f335fa33793932c38ec52b3940430fc31db58c49adc157c729c2d1c3353265226cc853b3533410b762335c3151b03ec49ac236c9ac39cd40413369059d427b45a604c8d7980882b77d4263c7f6a7d637c0b6e9c86b40bc219e37c2c51b38bd4725a61c5693b1e3c5d2295148eb54d1d52ec6384587c9a0c8e946ffc4d9c85e304db6c5a09735ecc617b749b8d5479b51d6c68ca282379748acb761c19c3388483633fcc6d045d932c54792458f079a71d827164215c36e2340b1b5b543d6c951182434b2e1b8aec4f048cbc81bd361d5f5f5cc314042d7c45733d8c4b840d0c40dc72c57bbf280b84eb2bf441834dc358f718e3676d68db979b64323b032f9c559447531dbd09cc91ac425f9053817438fc110b327c8b03986b37353ccc555b10b3168448eb126b3de44bbd7ea574147f3a4a8c5ac42eec4553909b7ec46f0b139c60220abb108494c5809c02349b2287b5064269fc992400ab12841aab4f8375140ff305d5913460c264878a7f54145f0b25aa12ad839426e406130cbc9722262371f443175d9c2c63465b84b31fb42a1c573c42124b548a234da29584458b5264106756b36b2c8dac7042832a2fda3f4a6d7344bc255a8e3c141432cd5e245b549be454a39c3c851c767b1fda7a3c5af3966c1b14025b8b94615b5da40b4430745e4470cc164b72049964144a98831d23049c2474293b3b9249df67bc618700f314a40f6394bc8f2a563c86230a8c6ed20723068b10fd7aec693439741cd45e1b67eb6bdb8aaa77bc20d383e5602d23131c5b7b3798dc0e9b383497f27a241d631a5a482b211c303d912716cb89ea491b677c9b638627721c373a974c3c5b1b238b3a72ad3e149bac6c1b65324ee3,
   choices [0,1,3,4,5,6,7,9] 7 1 598 0x88b0dd562144b9f67c54677241780c618381ee20f3b0b2705402caf36c8512091ef53b00c284300133803fd381736d02dfc90487bd7519b05e728e8380f005695c405ad884d1a3812485387121030ef4928171173288c20200c9c1351ec31f22e805a6f670e42097fff96f298217d67482862c0001068f357483ad84b1c02a12e576e7c28cf6b488de840526bbf18515f9407898e2898ed5ad4770983d344c07aaf300931492c91578188c16e080f4175be5fc07c381c39320b7851973f3bc759586ac12f3c91ec674886580537807767990e298834392d1cb491b046e794e87a388d8869c73dd86b110d1f4e5087bd97e941572127669747811e9752b104196518860f52106e3f81400ee822df74c035f720ef59783cdf8a579cc4951098a01427511c40e04ed67818100f49598aaf85a073800dc80b3d23708dbc83131fc7846087cb418782f94c175b18310317c17d11778f870796cf224f85419c4169cf34ef7e7f79d74f4018774bd84a47908f34d09bd000f07981849026b94c90377724086b887af700175608553307a46157373f3679707f8f4c03305a6901a239e150a918e150178039471f60b762a766a14f222fe851e425b1152046872c0c07e71b48692780201b072617419f4acf1dd943c003e76f501f1c5dd93e3076280fef0c984e100d75177f4b3734601bd754d731573c684bd76b158c270160651773d78b17254d4f8f615a7b6097e749e8737940b798fc96af394939ff1dc078493c2046b710d05628461f50f72add57f08f175eb866b05e7063301fb03c6f8ba565f81cd725df2f109448912f0b9907f190d089f94bdf768d1b69396158e53f0f57a98e75286789909565358c785820496c607d277c59671761d0370899f139f972fa771b692126e1870030896aa02b6a8a416d192d8f3a60820f63a1531713c7107976578b5834384ae813887fc52e1769776faf3d91668d39b735b907b07e9c5c3f0e88700f1b78350f2fa598c818c890d78718373851b70d2c68d848d176e04e68885f2d1e648f59358440038f81f73dff276013b4283f96893e180510336f5ed8093724608290220b845772e88a614e4f946899b0823977e098586ecd4179239c6dc0567166f08b897bc792b97c1019b7725f9b7775f941bf5bc071f029cf229047f7658c13a99d703e354508502f168572c86f606b095190221f1d5c3e780de70fa12b00734133381d977da92c0846473202582869ad03398de71987508856611f041580677f052042df7dc1863011e8728f44997a6010e827b0063f0347649f28185ef894c11a7018cf920741af1d570eb782a82c47845047a08477635d4a2f8ce106684be76e401fe0415f1ec7477f74f731606918452726fb5d1f4d170f7004f8128781b11c4165293c8712373a0f5a8f041d387055c028f1545712b0652f580462480514937c36503038846852278b578ea030c197298c8064c812e176c11b170f615ad8446040175bf8252952c743400f879a71117735574df8643765816f675fff497f09873c8183a583bf0698914f2e781a614bbf763f2f400e094ec17360491037b954c84468044864a090075caf28111c8f50343a8d6d7f3cff1c296930020895a846c712584b075678278864382b576dc7086c76f85e497ce0672f0a805e375570195126286800,
   [(7000000, 9682754310, 8962754310)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert5 : { r : Row // check r = true } := by
  have lo : side row5 0 = true := by decide +kernel
  have hi : side row5 1 = true := by decide +kernel
  refine ⟨row5, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group5 := [cert5.val]

private theorem group5_ok : group5.all check = true := by
  change (check cert5.val && true) = true
  rw [cert5.property]
  rfl

private def row6 : Row :=
  ⟨7, [0,2,3,4,5,6,7,9],
   choices [0,2,3,4,5,6,7,9] 7 0 573 0xe9093d0272c3fdf9aac17073a3233ba918144111dfd216a49ef86cd4332982d42ad2c4b88c163b9731a802f2edd46f5890235f3118a59ab575c8f8b5bf49a495aa912702e5984848fab08ca153b28e33cf5359d28bf94bd7b084629218366d307134e049141458c2c2f643b95846cdc6ec318ed131c269a7dfc1dad9bc44f4441cb36673b0a33dc177c2d8c7ea3152f7c4a0acd565b78548e8867c4984b31113bf30f88275b7c855da175fb3ce154676ea312ed895b22a11df297b130733ca3955953024ad44c82916d8c5c6dab19541b17803926f1790942dc7b5b827a404c25ea2974320343620c5a087282cd6f4972ea270d76c96d2b26cb225c8b9c2e0a4b442eba42823cf95e1c7c936305360a914c71e379a4485945cc9bf3569480fa5ae7457c37620cc561ca13348a51734441dc4edc29da4164669d830130e178f3346c48c372a564f498ed2d5544638bb40dd286ac00f4596912c9351c2d9204c49c22856a843c039953348a0311ed6edd92c4446c95d51c6a391592759b548fec30390db43d7b4c2b43cc45dd98f53bac043c4ba778cc1723041482f5767218fd80c31ecc7ba43dd443cf97dc782d30f1515c6082863a8a1c6cf940ab130a236c90895f62357f4bb763d31a240e326e4c4a6a87f477846bba88bc0b7c1e2c6a843ea22a7c2df2626d499c2eed1e4370c18dfc677c4ac438a9520a1ffc98a45ca321f3534b8d6757ed90fc3e8c2afb53e9281b160447644e7c4b6414ed8a1320b42ebd7409753537853ced3b1107d5555c8e7f27b58ecd28416ffc246c83d9469b789c5dcb025b22e3314b7d9398440931420b64d49a397b2c80737c0c09e278fc6c0c8b293dbb8c3922f598d5080c4183721345bb6b0a1cbb902c2cb5222407943773109c0c6c905b8cbc96cc104f953110e36a618b316f4186a94094100446c1267c2bf27b0b756b349c2ca27f228fd344b27a145b5a7f452edb065d686953744c2114133fa45c6c6cc7466b53b47bf1222c3e89332c1cac6b2125d253f894cc427724e95d496774323936c90fcc699c108462c2552c41256143578926c96aaa63b59c34884f32dc92a118216c2d01523ab3218c189376a9524c08db80927a9d084b69e950f45fdb33a42f5a638287b39c6a55240ac95e956c4250341ac43b6d377538a35df14d927e4c657259fc1b2458346fc4708c2e9a08096eac684b2c75224c7e4157758eca1720668333598bd90bd24a4449eb3c6a803308ec14fc781430bc3cbb3cc421ad02ea62312ce4745b258c3dca7ca5869c9a0147ba15341f44116f625116e57fb45ffc74137e63064b122a381d9a2c83e3760c195b9973488c1ae942cb874a2aec17d46ec55f01700d002c277c83b2001a070504e45854724105e13ed434e406d423da621200da92024a79364a8ee15cb27f2b594a918a7af230ac45024be46e3597c56b447135506b6db1046457237bec7d73132b61e116f169a134e24e9c163c8bb5920577b38ead8ef41c419723413587c9860c8a3403d4251a0a9c3fbc7c9c04db6dd35d28211507d397a252f45b452a5986fa46240c5c48db6794392d5c69930d85c341012c15776c836c4fec3ec93a0c,
   choices [0,2,3,4,5,6,7,9] 7 1 602 0x1ce452b17f5514335cd697607d30050892b42f1467bc55b76ae36e6233883d575b316aba3b81625941f89a7b77af7eb620c710d93263409c5d6d847776eb8d3191dd13c793ef1fa776b85b778f7970ed92374a0063407990227839bf381b0db720c41d677b1f3fb2351f594f7e6881077ee7741f145043008ed7795d0e3885d93e413a80550f47418e217122767e35382858782005101ad80a29690f4088324963d00ae70e7826173ccf9c7a6670456d3d862be1120613060e605b079727372a8110305f9a418b47654711d874f034bf1ae882175ae330978dd11d880ef081cb4645861962801c48493c0b24935e5cd08c385b78476f8ccf963f94276910881879290af759704ca121b23a1097d70435531832f41f9059bf811f99f233df8e7c5670037f878d61a791f87827069a07c540af25a3217145df34573872213c23e8563b68770a289cdf7c9780f8285c91ef3c307a081db0871711df508048e13b2b11ff46b735d752d15c8f9a005567246f21d81de0515f643812490f58276f1aaf269111b75bc1425073d80cc191a8789d15482b430f893f076ce06d2109a8416805d00f1a11c0941d3b87954177b05e2412e701c0818823518a08916f111913d84e7710d08580904067f58c4b9739004747b880717747961997a95f1943787ca439e76519294970370ae931784b39484759197757198773a4450f51f313d3991843882b375faf99af93401a702dc01f2928ef88c830a717008a3122204fb207504259428217078261132730487cd06c4013e8705733193581653909287110422706879c4013974c0735ff6c6863e106af6361629f752018d053404e9f8e376a2f271f6e3777986ae76c9f70513eff0e4d1be799512d833c487ae882071d5767771c1230074a2915f830087d702b6f40e01ac8122836717ac573b194877fca94e3495c79476fd964c9871f55419091899138075aa071ff8fb08ff7602f6dd7533d2bc87f2815d9689f4c275b40287003884c7f6980440f3d595e0062289be98ca03507913f44b791e745d8945055894f599c60771f4b6164bc931f574f267a27e80c2940f111cf687f89fd72c074a786707e48857a82f76f787df0992b27e9338342d021f867a9915815973ba18f8035c14e2f03e83639336036e12b7f23804a37034804c186c01e10083196482160145147f01714888022df48ba1938206843b73e3f17b05a311cb74e879d010fc13c988dd75b2901672e31582f3090351a580988b71da754e175e84fb7071762207f671770075b7d57359a1d61715850f13fa93ea065179b4810c735975c1800e14f202cf85860706727199a690d5799f55aff880892707100048f8e3951e77eb1559304af50478049415b33072320564f476d621f0b7970d78af8104f0ebf8d7738c09a395dc01c7f391f8540788113af99b0672933b1736f07c10cf08023258d97982ad94dbf13c10ce51e518d3051bf8a884c697a3d067837472d80526f75824d5089f960a04d9320b09d1286b0972f17414aaf898f12bb4377767943113b5f8b5f0641949689d10117440125416b19374a46f11097323084614081301720005ef10b4900100d816da72c30557108725f311ac753191fc1894884402e0f5cc9821f61911bf975613c21946224d88ec809c118c70710556000a76bc1965935d1549f33c97571,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert6 : { r : Row // check r = true } := by
  have lo : side row6 0 = true := by decide +kernel
  have hi : side row6 1 = true := by decide +kernel
  refine ⟨row6, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group6 := [cert6.val]

private theorem group6_ok : group6.all check = true := by
  change (check cert6.val && true) = true
  rw [cert6.property]
  rfl

private def row7 : Row :=
  ⟨7, [1,2,3,4,5,6,7,9],
   choices [1,2,3,4,5,6,7,9] 7 0 566 0x95c7938206c739c9598c58d26f9b2b04353b203a1d9d4430572316f57d79919b81a450ac1814836365f334f442947e0490144db1897b8e61640d1a2d5bb161b56a9c1e283ada5be57a98418c3bb541d4421c712c6b8a1c4362428b359a1a7e021f2b85d5665d12a355342962059a52025a443a2c17411f83934c7db402755c0f801a51695404180c16041e130ec4663289b53a33193f7c142b243d124e840ab9935b51f5859486a307f386bd03829afd479f0f55404d23db94bf75fc3bf2094b6cdc91f35313374c6f11483231fc59033f23575275426d5c524d808331ad55d529218f7440c768bd837b902d2c831f1d185d324b792a869395f475f200b598a57ba22bad7acb42bc269b761a65ed4c946f947e230d2454853c9b125a335d9853143476c16481273a6bf2340d48c4413b1f0b8c4388e38a422b731cdc5fb44c6b4af34b4d29936bbd8183872c61da4a2a372b8c9b35aa46f42b931a834c2355a931d3146b2f0c376b98674fb250c30d15141c53ea0e33776f6b8c321411aa3c7b8b9a8efc39dc5d8c2d211f03608c4d4454244f0b1e2f19420aa448143ad20b9d58f54aea20d20e35053c7a4416ec0cdb395c94159beb60b4859211d382fc67e36734050b24791f53567a71e46c0a714c36431c1d74d45be201b57dcd1e6a8e0110d5979b766d5d893fac99ac92c1525411e1149499b905aa57b586b46c347ffc6bad4f2c6c7f5dda67822c8a710d20dc0caa8b3a0f2390ab579460438cd89c815c321c99362b3dfb36ca71546fd57d78406a61152d04420c46aa0484373d2b4387e433c38e628c930ec215ab58923abd85ed28d50e5352f476ac74ff3b1518648e3a4fdb9cc23c8a58226edb42ab8fdc5d3b7522298b82a24f324c0d20626df20c7c6f813f2c08358d0207dc852334aa6ab45879204145fb96b946e2692165b39ad34d4a2cf574c51c0a7cdc04c53d94123b368d900c2aab5c834a757414218b09337dd9678f327542dc09ab78d497957ba47df71c2186c57e81067d62dc96d54c82360a2e1a7b593dbc65fc7c244ce918d2309233977c33968b2ded93da283203db27c283d97b3a3c0c808a81fa22b5911b771c437448d4315c4809176426ed44c24b3c56e37d39531200fd55031b052f6c519d4014811168ab821a177c268b15da92dc0f72247d474366b57e5a031d7a5b61993e1492cc4649242a3c8c613356ed09954e6b3d241d0a143c091b09dd2f559764517367a14be90c1c959d838557a9518a36e315b20a957c7473d4600415d422437fb32cbd573910548ba218ca86bb8e0338428421747b4be57b994dad29503ea2277163b20442633a5af4614a600948d11e847a146952669b281319d36e13312387ea9c42020b7a2190fc87a211bc5f341ac56c7192225ab931722659438a49d296eb797c3442055b6a1c927129a9068b3340536a4a9b0cea06b585a91fdb26c88ad255f1593c984333ba107a93dc69e295d24de3424c479274ba1d8a155b24a180020113841a65ca13354f7b62846b2a1faa854935a43e0301c53ae4307961c21de224591f215e3298616bca1ce16ee1351198239a338829,
   choices [1,2,3,4,5,6,7,9] 7 1 620 0x47714a3c115a6e8a22b8170417534287006381c92ac956e789b816af28685faa6e9523537db70cc13ac63178418b6b588c3b1ff5627a92bb18143cc7731d89314f1878330f0f1dc78e6b6eb847793db641f82fd883311a731c313d2634e1139f42e071e76d6945e9324f11e02969247395178dc055638deb390774b86b3f5f1742394fc376b266cb7b113b9f1619967f73516fd730bb397f83b185b46a60321c8abf75c77e0688ab28107f5c0e3f3ed37b877e613b2b76e1447759296dcf1a674faa90f427c975170388877b00325493993052cb48020a4b2e3e941b492b7a28399a09275c637ca44f0063c04328479b047198671b874438172f42a89190685f66583f0f106f87f8997815e263507370368a60b8727f76172a181d1e1200004337f087775d310f378eba35a23e68263f0c5732776039963f137f826087fb3aa84fe813e0801f997f858977ef3a6f4c116f41525899a92f50076909592048827067e849864fc78b104bb793b7216821d077a8494c5e0112eb48870f3556c01dd3289079f712c3149b16903edf5a173b2011a07ac98e8f38ff1ea7606f703039cf14df715080f79d1361f82e89180b06c8013f6cf02b2410f817bd80473c3136eb25281c99478c8bcf1b71355838c33418602f2b3f21b35c686fdf66973bf83c975ace274f92174f1f744725ac2fc856899b159d5f4f37961f98a987004608158396fb8beb386861184a5043a0807033af84df72bf75bc04a07437934f539a0f401178776937175cf0667025730ad87df8978b29119a1731400e4f1c2781190718422b1a2b7b830cfb4dc35e2f32b933272740328768189b6740270590151b647893494c32911b02295a8f181f46a042b7683b84400c686dec74e031a784511e5788f25458071c9c9073a815e93b142e9f64b7542717187a578ff07578921110ec875197c196d138805f28085730308fff052740b8968053e869e868c9536b5a6f7c1b2bbf764b8d307a998d70095b16e353c176632cb126fb5e8f83c80ec877db2e6f378971616d4f042b29ef80a971092c5f5648306031721d031c51219b035f67c42d6f11c1816718c955a12d9f1e70099392272b4930806b1f9b7761df343151096a80977f59b036d19bbf8fa18b87763289ff94c754a979505b0376eb99ef6ea912994d81099f4be83cf19b810850203b55095b2995fa14075ad15470534054f40d997b2779d04cc0567c30909a8f8a7003b00f613f5820e062d9520915007f2799d15d2170f049392d2f914b75af8b67584293b9676835388a535f3357f447e046af6b5185ef82cc01f022af952128e042735af834cf3f518e285fff144f0a2f61810ba05ed99ce96581647929c2617c322103306621486817524b67406748005c3f30217301244472ef50288d1b4e404711134865ca1c306c384aa85bd117d082988361423703bf1fd1671839ef60d021d806b9624845d825c861aa057066a7131024c13dc08b5871684dc11a221b429a2996af2d99499999b01e696ce064a56bb92afa6b413a701f178e739b3069c9329841e05a891a883cd082485a6923e929b0578b94e7372024f198ca018770c86f7870a923bf25073a6b46b34b4377ff07a964939af40e883ec2959f91d0982880078bc897a86f5062c16b627a6914811489891b3329772827e17b400ad90d4844e02c799040485b53b919a84ae00e3172076f800dd709310db08c7924296c7858b840e063f8,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert7 : { r : Row // check r = true } := by
  have lo : side row7 0 = true := by decide +kernel
  have hi : side row7 1 = true := by decide +kernel
  refine ⟨row7, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group7 := [cert7.val]

private theorem group7_ok : group7.all check = true := by
  change (check cert7.val && true) = true
  rw [cert7.property]
  rfl

private def row8 : Row :=
  ⟨7, [0,1,2,3,4,7,8,9],
   choices [0,1,2,3,4,7,8,9] 7 0 585 0x7ea103256c0010e55b31df696a045ec86ec9a82004b6dd284931a7b3fa237d75fe229ae40e482a3329f3df777096fb92aab2e9c56fc0a022be3348c6df875d4236716e282005c5c9a1970f368b63326834b824476c41fb3833c43eb17bc24046ed06e4391c28d942efa3be6225b604794db31dc85a9286468b27816028069ea36d9524b312b0f686a3a8c57334113cb4da4953f2af125ab59a8003c714b7ed37c076b7c7eb0631e18a4725307e46c5873ab8aa6106c0f5a5a167cc35960336f0e3798743dcc8e02639e7a56650e461409e44e223f1e6efb00c388146d1203380ee33a92336c299c938f2a048e5b109f0eac3daa88734a615c2a4c5046de636c7bd23abc10f40b942fc3340c145b3a2c4cff896b82b92d444ef4870687a3709c9a921bbc58125c3c5f9b44a47b22124c447b309c964c74ea7d043590671449440e3453a3443721e37feb8e141a5b63ec97a264d312207b8c8b7a7dfb6fd7848c63ac835326cc4e8422e949b344cf4d04898a0b0a70547c14936f21049a645f6c06b06adc4d4361745c644b6323fc5c947d7a8d1b805204a464ff85b369836784570e3f8b64936f933ccb5b13777c48ec602f884336eb058b01f62c9c6eb42fbc921c5d886f7c541b2f1c1484013f2a3794d4681c88df01444beb1273877c51df24828d3c9c3a75520cdf7e43554394e4958c6f260fb44e042cfc6f645bba1b5a8d6b89b43088907953e445fc8cb3563a9a99235377d224a46bec4a13469c005c34ec05b09d737444076c1f6b1203637c6a5c476a78e44593587a1edc70dc6e641863366c5afe4b742e9b020c836c07a37a2a376b506f0d742904616a08f78a3819a2971f0ceb80622053659283db73e40e8c62a310e78dc46d2a244392682d4b737710421094750378c308cb624b0c5c432c47832bbc110b29ba1f2444d77b2b6c3c1e32857308809a946c5383b46c54478a84036bea230c328c24dc41644cac5b8c02980b5f2cec809498cb4be33c0478a3956081231fec587238d2788a652f4e713e0c3e2802df4a040ffa33343ce2822b445349f477939b544eca20e3664b21a43cb413db12047acc0b7c45641ebb66fa701b239343f459e412e71650203a5a4c4df35977925491ab85648c8c2f673b5482321efc08a29c4b284451fb6bab35d45e5b5eb4528c7ddb082275c429ab1063209370234c4c7104998a166b885b02db3be3748c9d7296b44174364b5d241fd0350434ef512b8a3c14148a0a065a6a832cfa85cc27938bd4111a97347adb973a2654902786e208743a3c36944d1264ac1013902a18ef27ba784c15bc0872527439c3137c18ec67dc0aca160c33bc097f60d33a8493d262820120924a9889541c2511119a89137b6c5cbb7cac73da69e3536358a2419407bb545b5dbe504b86d216a2401b6cab6e448a723803221296e08caa1188843b18cc687b2c2b67d47fdc5af329a39c8275631cb36fba71a2619b5baa6a6a86cc4ecc183c79e27e6a89a3237c052c1e648fc2192a4a5a53ac990a65a4345c82bc0eb49af3064a688a726c77f276537ebb2a4a54ec581344040a322eb34ba43fc400b36c32494a3bd238ea7f720bc261ca89f34a7c8f1b9b24033c5fd48ad397cc75aa28e445bc58937122,
   choices [0,1,2,3,4,7,8,9] 7 1 569 0x8c8870800caa340a6fc72eb540276f4772202fa2785f420812ef3f0f99ac748848614517007130e1881813b176e46a8a8e3f058c8fc181839ae2136837907bc73267103b5017593053a78de1603165f10d6001cb452a22486c38027f26f94928763465582b0f53383d5507f77350928367c79069378819f77d2c8b8c298b3e7182425daa53b741af606f03971ef72a28212580e004d7159731d10f605940994a51a125b87b82621c26c953e290f812c11e244a3c94a8111789223c824fec4d2448a01b87583868dc2b6a6242116f25f84280592b3a5912e40be005bf68fa78571e275daf52ca3f479b1c34076e313650389a185f4b1c1a407edf1b683f878db813ef81486e6a91ff3aa017ef436199a481689a808ec74db743c825925b170b324e4941e97367333f85326c3f8d61126a2fe82de8411a3c511e18540025e4203f0b580aa726af44cf6e8068d95b31739f39074ee84cf779b13442399797240c7f78dc3197220f7d5754186d7834e781c749d032d819685e6880aa50095ec7062f25a97a388e9765b003800889896758c7081198772d576f8a17f009ca6727650f0b0b85c06b0f4ed899775858876f170009fa5b80562f444124f71047437c3b485c882f6886cc1b9405d88c6987a4680441000f6286c8484c785c283884702ec16fe07884830f08a333a96ad95ca716906d9a0b8a6860991c3cd03b61269f140f5867256279207d196b9f9658391742c782f857c81e089999829741d0864204805780730a795f936f90ff32083fac1d624fb747a7845a914f17b028a04da764386eef34794a5177df983c58a94e777480043298375c406cbf706a7a572f079278519028ff844f61679628076a94603e9f61570ef074cf935718bc174110cf5ccf17c97e57754f30ba464b1a774e9c647f374830d22e4a6a6c6b206dc796e2529890790c4f5f8f1167127c6de027e11fb93308611b68ea62e0374783b8507d697188074ce74c08294771b097991f8a9b623d803d0097ef192702887c3786590aea666732b72970634241015ba0596f006025e73bf75e9827294618467f331a9b0796434b1780ef57a9348a80104ed1271150502cd01bf88a5988b84d0727628c1a7c203082426f303f487001478d788a9c0920753868077797851706c724876451890097209cdb752400411ccf84f002a1590f34d02ac928e83ed07900770051b984a2375776f210df9b213e40762035b001026cc710a84d4040d81b921221777f0b270d6a0a398377877b6ff8754d22aa091184374d0c55e492b83090335f39e02e6101270590838811c155794548136f1e0975508c4880e94d10730494e25c718917224f08f107d73cbf91f95d0f6d2112c803e871c01c2a4d822030009f973a38c700e05650797f90a7409954f11a794fa23ca113400d41068875da3cc092582cb03142503119e77cb10b916fa152d096073dc0597f17683f7761195d482b8918f87e17888f33ba46a89831617880c047c9955f08f81c1a70a193f704702fd86587194a8b2037dc4f810c18220915006c51866f3d586ba127b197e4217173285139417a09516060716738370cf70da83572,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert8 : { r : Row // check r = true } := by
  have lo : side row8 0 = true := by decide +kernel
  have hi : side row8 1 = true := by decide +kernel
  refine ⟨row8, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group8 := [cert8.val]

private theorem group8_ok : group8.all check = true := by
  change (check cert8.val && true) = true
  rw [cert8.property]
  rfl

private def row9 : Row :=
  ⟨7, [0,1,2,3,5,7,8,9],
   choices [0,1,2,3,5,7,8,9] 7 0 597 0x9ab34a5605f6687f40b418c798e8614426ef02a660cb92dc183b7a5c2efb3bd9674336dc3b942a2c95c691142a6b0913659250972543033f818229aa452365cf4ede18b809df00622b6889df38a25c34404c1a726c5c718647da957b299840bb441b18d711da499f55ac1da23783485c08f8831b8e646eb309527d6c771c740f47521f0a562e9b1c2def08e33e2b3c7a7be41389979a816126c341675c3a19021fb40f0734f825f964406b2f8eac13db7e9a42741bdc27ff9c7099131a9705a1314c4f741b2a562932b37761220a2d542eda12f490e82aaa87ca08fc5bb185636c5346f32c433cda88c314a7505b587295a455846bfc2f363408830004bb10eb8d1c731096f37cfb7f73835c56c86f946eab34126a8e62f66b835092167c6aa40a5b0df429a30f03258b9b0a89db7bab21628e0333f8356325408d8114db86b416f464fc95946c2c49b37d943ba63c5b082382f8956b232b67cb618c497b79e303fb4adb938357e482f4393b44339a5c094289343554772c5eac4d447b932e5b6833584c45d3310381e157bb39dc68a48a2c102b1fb005a8311b4aa4853322af60ec592b270463640e6f93989caa9714478b5626220b18fb2c5b1a7a81b12532609338a34be450080704416c3e18702874832c7116a6903c53cb62a25920172e731324ec45621f7e927a22fc7e540cc3650a8b8b9b863f901aeb68448b7b3c6b32a264245de70aa713df8e147fa680ab07e272da9bd455ab392a19f38dea50666ca415f0100b492b761f1fdb1b3b66485dfb576a2fb22f5b31f62a34886f6b0c40e239c2992c38730004161373908ad7625a3323287490e36af30fca46fb65e2384c93cb4fca43747e3428da74934c531a2c6c5187f21ac2501889a48d6465641b8c462c9aeb09744e4a506c583301880d130a281b627eb49acb7aa450793d1c3be400d3917b74cc65ec675a4b02542c287920c1111c636b1a9415f20d9a037479cb41d31b0c361390bc83a38b47777b34f00e1f38e28c6c689400aa3e5b838318247a0f7dbc396b1bc289422619481292c3560a5b33668c02965c43582721300f7c4c144b5849d36a5b35ac32d3695b19fc1a1250943f0250e086ea9a6b853a8f147b6b2d8318f294b871b324cb239296e3446b9d1251c25d242c9a2cec13fb6da21a86549224840b740d6b8cc319f257136e5c13c276847dda15386a8b976b048049fa8df30bab4a5c926491849cec470a776f145b8dd2034673c3261b5f223aaa265352845544980a4588045b576c521c1d93348b452b9b83799c5deb6c8c276377d1084a550f4194354a519385db4fa391b2558a943b0aec8dbb079a495c2157501b008a74902fe432e38c1b2a97904c35e454eb7bec04d3208a11736013544398fc97a410997cc2194a74f2617420cf8fe94ff4379b121c071278e305327cbb7ef3177a088a870a2e9a706218830f6b137b6e6b4cb4012b02a34ca211ca874c13848fd33d6387dc5b9b7e3a8a0a6b5b71d159c34ee26b0f5f8b5b1b394b463256ab7b43069c103397923de41b123d5355a329937ecb36931e5b5e9245c27f1b350a347c53ac8e236e9a0b289d5b254b7c12476a2a9381e3112c99630a82602299d2345b865b064347fa1f2246e2986b281c5b224e93220e8e33923b962b00dc7b330e8b5b6b52d3,
   choices [0,1,2,3,5,7,8,9] 7 1 578 0x83977de48a99369a042720377c071b9105d035e983bf29c131ff6a405d8a48bb4c30549b65d2441082000da12f9835290a3b75c83dd84fdb5ad270cd6e8c81d516c77c814b1124b061ff85b48187432456e78df48a630c876c0922c73eaf089172da6d698dca2be18e305a7103f90968207f733f86c75a2f602b3a0718605d5151cf40795302248796708b709d0f8d5a4bb77a7290e894647bd325f270d7616d4f9f5a2a28db054f41370c977ac0035f72f06eb0658f7e628a6b2cc02cff4af11ac1690f342d83306c4721f255f18ce261c96a7c169f01d2642f174744297cc35b104df81b0287bf2dda375b3c4912ef13194b3b83df443703b00f195c2a0e1057b846e33fb18db91cb728a94c6f945f9125201705fa8ea88ebf57c72d2835af9d504af834922880524f012700202edf8c578e409948398998131107150f5a800b2015ff846f6abf4d2f949016a8055724887e8c0b906ff8063f77478a0058570f486882651722ff809053078ecf2d77574031086e0199c03e421bc74f39711f55e97a5a320736976ccf6e145fb0028f15526b7f90495d316c744c8005884f4f17e70a013bc81cc9419004a130d036d1856a32523fd27b6a8a571cf376af5fe891da92a76e288fe4182f33c09ba780028fa218910d1861640c4793f774320030442a5034410929a016e716ba3e4848d3409188d0483f02211f92436024785b492399567f430f00bb3398951235998a1c7a6a494f0a7a674758018e33422f650707b708b4000f782052519768950227e909086f0f98b79d425a2218e04a2094ff10f713df2e682617615258f1724f86da8668923f5f885bef69594a8f0147170817c08b0f44c8969890680eb44ad982f86c68505132cd0278334701ea0f90603069a10720091a90b8184893579c090497680123407c79890a951c3d089bba367f6af25b626f28215194e02be951479b0f30007b1a71a899423d2837688458225042cf5c088a117a6026b999990cdf130a496a3f0f1b946ec924628d29618012fa62d1158891a73d4a55aa41f029b10bc93231896098d04f180791492713897de29bc21287517721799a789aba5150355154208d42270f1d18550f81e8052072cf27cf022a094291a8975a99c9122f20212e870052949f9ce117ef66005db10333468f19f7935f719239a881aa51898d906fe832b962e726d832687cf71b0956d7288a3af906fa818097b335329c20574c3ce7719f1eb1853744b739626ce7196935e747e85b1a88d769c727c1716f24af686f08a23b970daa4f643ee175a945971f0b3622085842889a601f7743b023fa72c25f6010516b992d9798094c5a0a8917483b1714477df072b019c75d718b9950d0705080c9230964c7915183b1861069017a2175990a0f20674fb114da49f98fe27cc91ee142910bc782ea09fa10819c685382336909677409233a724800393cc705bf05ef151f433f729f291a18cf2c623c9a1272784885124769012f2cf09052357f373f9a517c990b091dbf262832d21bcb1d803f4f5acf2a4176693e0243083c1a6351530915e209512c914d512b2a586a85c2501934a95da1947926ff88cf792a7dd230b924c1102004b11b5a0cb095ca,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert9 : { r : Row // check r = true } := by
  have lo : side row9 0 = true := by decide +kernel
  have hi : side row9 1 = true := by decide +kernel
  refine ⟨row9, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group9 := [cert9.val]

private theorem group9_ok : group9.all check = true := by
  change (check cert9.val && true) = true
  rw [cert9.property]
  rfl

private def row10 : Row :=
  ⟨7, [0,1,2,4,5,7,8,9],
   choices [0,1,2,4,5,7,8,9] 7 0 593 0x99a912597e0b353e1dbb449870f137b02a9637ea98e1044b62940ff23e6079c96d3f9150058239b3478a628389f65d2f7292977c8634255e2c2010eb327464db14d23f83505a6fc302e7087742a0589c003835bc2c0b615c76bc32a665e3881a1613669a07245eca94c31968397938db7e284ed7518078b310a37b4243521dc308ae93420a5b8b3c97f20b2f38b20e9b3ce275b46331918a092c9ceb707405ac8b4c882a4844170c801c3d3e78372a8400e732b0329c103f0b933fb32d2c753b8eef63eb4f335b1b68e28d4a4fd20b036fe76a1a4d266dd4545c725282790ff65b2b4bdf3f5206d25ccc620f083a249a0f436b6a40c433c31b741c0b61a415b4836f59744913080696577c9a10fa1840859b262e7b7252fc365b04ee970f25a442077cdc4404553c98bb4cc3271c6edc50e3045a87cc8c83206b4b882b5b18c44e3797ec955a19881d2312541a441ce4637305d8296c44d44ca4506c99fc558793641c9780043d6c80b40e7b8b6b455b7ec33f6e3cac7cfc73f4768b090f0c732a8b065c450c3ff369f416c46a8b850b331a468252244b6c99e40184791853ab84fb545a42e9262a83aa96b44dbc458c9684745c460b032a757a5ab44fa434a289041252721389f263ec89b32cd37564663422fb11da856b016c347b632a1c7c24820924844c2f425ef33f041e6294f32bc256a66a7c944356fb642b762a90131de40623674a537268144d2a5fd258c416e37c2c713b723a7db46bec47fb5602115c4f4955ab15d232b38ac4454c4d646d54614b2d14028c322361fc6a743c0a3edb9c2b59546c7c2fc485ba1f0c0f232beb10444bda2e9433026cf21f2a95e2027b349b362342aa94527b9c72d42deb13ea0c4c9a636c22254b8fab86ca14b402d388e37939020b01fe81441a0b0b7358a75a5b2f5c4e625412677465f31f0a72f232cc6ae310aa20f87d3284da9c8c5f6c53e29b0a4b4a3c34075424e47824185a616c25cc640a969b62639794560c655292fc5e2b22843ca24c2e2da319f2076a60941e7a182c3b124a145e6a96c46b2b68ec916c667420d365aa631c299b89c457dc8dcc08ac38e474b6872c5b5c1aca13f762ac951b016a37e4501b0a0c086a426a328381419c9b45ca8ab349946f442ba342b4716b80ea21b399b40a9b56d952db4d1a2dd30c8b15c289a436e616f143e44ed43aca63f44aa60a4a7de425628ebc37fc8cdb4bf40a33365c437c018733942e2c05ba6ac29c6259a480e474625b6b7b546d8e3a1b7772070a654a006a19ab34540622783c6cac41e290e2853490a336b41a7184ec326a6c398dfc0632534c0be428bb444c39ee414a3d641792233a88a9136c69b6884229ac708439d2766468ac28e211d43eaa07ec11433a097a245a3644e254bc568a5e94516c69d29d1a826b7f2b7d4420bc0a1279aa7fdb8e2a81ac81aa14cc2ffe2d8a2c8913f205121204264a34224d93215c54ec540b7adc2e43737b44a93ba4482f0043360a431177b782cc81eb74dc7f224774376c5a19324c13d9438a998287fa9cb41b722384715463b20f9203f40db470dc1dc248e44b21797a82898c0a05422fe20ece41cc31029c5c750a739220c6861230e44d5203d25b0a4622520a060a93e1709a308441a444d294746e241cc6550b2b82,
   choices [0,1,2,4,5,7,8,9] 7 1 577 0x7a4327106e942d067a416372074996360af53822d210f611f4f52924ae551816b430e002d1125ed9cfc03723f049a97002b320a02af638f0e7764f581181f4a458f0b1907883ed733da140827ec43ff84fc61ec4d9b7b944ddf4a323e171e92622769f879052ce94a272b7f2d3a31b33aeb84089d014e382b2c772f22d983af78532bff7482086c96e9637377e18aa00505945752d728e862c74ba37a4729d87e273e3f08886ecd3d27852c7a3c55602250611f9c324e5b767f88c757fb617a52aa0f97896f50bb877f117762af7a8f06d46f4f9cf96358237a797a5d1a228f64ba487063181cbc17083fef6afb6650824f4ab027e2548f29f4437725aa940a33d711ff164903a25ee7088007c904ab477167682c5798ba604785e06c6c87fa6527032f00b0213a739740c75a7a6dc929625f426c5794d4553448e8174793da237d6de55f67032766f01830279f4d737092073f56e82e0846c7988b6a407a4f12e03c87796735302e38785f92cf4f1f2bda2b594a61826825671cc712604d2f1f3952a091cf9b3f7d0f247226d75ab74a5f11511b7f8739122018b1460f663930d4021840fa31d03cfa123307f0064879301c9983089132349053e7521f18a9682f030f94e12c87353b547f0887916748005c0f9070367f8e000d024c6f746f15906d4887910038983750807b0853df4f7f31407ca110515cbf8367896167e98337113100fb18778af859703c5016472daa1aa298770329250944901db03eca24805b887e5948339888954208695a37624f8c5737cf83709a2207a72bf87669126722b808d93aaf0f28736814c74c671d201d8730881bda0290145885b797546c2776d09942273a2ab9057a220709ab45a73dff3474418c36fa13ca053747c25b805f79718869552b9a4bb785e8379018482a5257df93477f535b1f845788bb6f22517f042f1fc72497702116af672f6a8080f83f557fbf8b6f1cb99b511ca0085f8d9833ef1eb13d776d8f984715af8967464f1e104c2833573e7f0ff700201cfb47d0733a4f5a36e158ff30975f3295d05b301ea3640a18ef63c76d294bd36daf7d776fc94ff0780a7b200cea755a69bf708f21079b4a57313dd0615f54006ae419d170b739d01f2f0ef294a827af7e671adf87f7667f912f50c9646f12e757e024c996e285c792402f5b32cf5c5a0607144a39c7054711672c70951a89e302a16f323cd7673a4497193a880063e085d009511c724aa778ea5dc706083277043278cf5c170afa38781c21340f7d20446f42f02ff5035b221a2871917c5d9f0baf60823df815278b6248b258942b7977b867ef11e894c8695f4b52846f2eea96e08b4b39ea03d864af9b576b7744488a07781f906007c74d27713749926bdd7790269827c131521a510a2f79df93c703a97caa062f289075b01af1085928077da09aa86ee795475e89971f4ca96f382e176dcf2617942a0ce21414757a372741cf70e7439a427a531950624c5f491784ba331214ff8a1a82e843f8228246d136ba55489677005955504df95b47261f6ada33ea13206d3f10df6ea79ba8890f432200a7312a67576b9f41472161205012a7322040879637956a2fb88e6d4c070620,
   [(7000000, 3670985421, 3861975420)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert10 : { r : Row // check r = true } := by
  have lo : side row10 0 = true := by decide +kernel
  have hi : side row10 1 = true := by decide +kernel
  refine ⟨row10, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group10 := [cert10.val]

private theorem group10_ok : group10.all check = true := by
  change (check cert10.val && true) = true
  rw [cert10.property]
  rfl

private def row11 : Row :=
  ⟨7, [0,1,3,4,5,7,8,9],
   choices [0,1,3,4,5,7,8,9] 7 0 586 0x2b246df77e6696247c370ea952e12a4809fb6aab9aa8607a49ba84b72b611ea36a3b0cb45d9318c38d89474c7d8b4b5e17a36ca88f66851497421a570a933fd031a42ae40f97572f5b94024b36434cd38aeb336e93f29bbc1ea9850a7b4a2d82106b157b7e644da349b4043b446792bb703c6a5b6dc39a5306c261d689fb81d46953550e1a124fd35f147066285c193c92a4371466073ac33270968307d3368c7f239a7c647a927e209444dc2d8b372a2fca76e218b78f7705b45c8b5d3c73dc568844c2579380ac5b5c1bcf13bc01669c9864622fee35bc3e121c1366a39c8387735a3b4d425dcc988445fc43c650db3a334a5b5a3431c095bc50632c223b1b16c63eea79724c4e03ac89723ad453ec58da81ce14621bbc532b41739a8c78b415a4734448db157357ec22bc00642f3b92249bd4333c34ea804411db5ccc7684572a4ef259f36c3b9bf4551348da8ec22f6b60bb3caa934428a43a3a566251f2846c057a9ad655ab8243534b46335b1b1e33331b102b3b1f65147162617b07be68ac2de473ca599c466b0a830b4b612c40f70d4b0b3c96f42c3c06ea472c384b0ac453fb2167202a122c52730dfc92f4345c10d2093775cc42e1457435337ddc08c256228d8434dc7663160b33e31b830240771495f369ba5baa0a235f3f308c0b5c1426894a6bd3906259bc44938c0c96f85614280247fe2c6471f420eb13b42cc4745c22dc74747a0b6d58488b2af4615b22a410133d2c835b425b344b8b647c8c549c38c44b0309dc603e85c491ee665b24b667644ee331140d8c141a9177019b8e990c726b0c1e3c826c974c119b163b5b8e3997498c797426e48be41133249a60f6248c6dcb74a4882b62ab33ec44333f9b70e305c34cce34948eee951333a737ea22d932bc63446a139b1b90f26ee361fc099c6cbc66af9cfc59aa879495240ab13b821b0b660c8f427da309ff6c77884e1973212c48e410936f4a6a7b2ca62c2116d347d377c4910b1fba5068919a269304227ec29adc2b8b7c46404b5cf36aec015e208a00922d449a240d846dda9596032b48bc48335c0c97fa239b4a6356db94dc8d2300233c6c4a4304d489ab822b04830a6a957c1a8c9bc200534304868b7e0f9d64852427b786dc8c6c78c4846207e43b640a30338f5227735b4744793b1a4b85540e7394e40042419b8bb37f77580c629c3ef113f49ba4887c148b79a4685c2a130c1394ec1e303a3c55de21c351dc93148f13236b88763a843182707f675229e225cc5fd3647412b3968a85ec071c2f2c08b4143c69bb0c4c50bc39cc414b4ec2711a838c65ac0d140dfa2783621b35ae6cc356c28f536c2296443626567204c384132cd2638c4c5c053b02ec604b0c2a4c9b3684862b8a235b6b99fc705344f3410b463b8d915feb31840213678318eb259c48ca6f3a937322b41cba8b6b25ec3a8349245f894ea25a8641386ef65e135a8f96f759c496bc6e726f5c1deb8b7c821b9c246104056b714334f382bb13c265732a9f1bec9173730463b22654170317fc6b63240438624f64986389043d5463029733324c460a3d6c03a39d1c7cfc2c24696c475b01cc02bc1b234ec49abc5ace73027ccb19f331621183762c17fa3ba8069b04577dab601434db,
   choices [0,1,3,4,5,7,8,9] 7 1 564 0x6f98304188ca0ac9934538c05e5736141baf6bc94b8f9a3990cf4399035828ef3c18105018697c4222241c438f372274968822a7944f3fd74d5a9a90005088d372156aa14d2b05ff73a947097c295ff83ee1091f84c17df006697d5c8d49675a583938b91b6055cb8ddf948397172a7f444f408a1b5f017018903eef278164d19aa04120588f295b4d38859046279149128f9d0c70a81b9a48d90bf091e95b2738b3686d703f818f81990d215f1c5d1374a03c595b4f3f2b5d186291209351a810df6fd7630461d78d985a7827714c8f9928772f0c0f7be80647893b8bd9144920075f2900ac56d015ed143002d76c2f3e715bd83dc83f7027e935d8175176e0131111ef874277206faf266f69c76e142ff005b70c54437f42f89707844782bb145f5f6f4179996f8b72209169f96d477e7f35204a493c0f1b542c040fe77c7f6735345f143f5cf7123083a1336106e96f973ac03b307a4745ef72508a48611f54302010276863784e397db89ad0132f0de45fff55a81b408c28008042af07a137106c5f22880150085f56678fff15c08a3849f7177127587387439851d83af903e81ac077814d9743402b4c3847030464479197506047df098f40472b28102867804cc07f35891865e78adf25d023df1d5f7158043a4138848579027ed054d793b061573790208f3437618f2aa05cc161bf3a9066f001bf99097c1878ec434f67e063ff237f07401d8006114caf50e97a106f2751019bc039786eb0529b6d10301f8c813b6821af0e914ef085585a80868837cf77ff9d1f99b186976a2f69e9694b082088b884184de9836850501f9c09370379763f6e49788982d77a3042e0651168f830d08be81f619a58613f090746cf4167787f028760580a704e1f4439901811183edf4e8f66b791d7691c6c3f05df868307c81aa124a7955f29c0876947979d206f0f8c4865e093f307bf2d1175a87c4724fc93202e6f5e376f2360b40fb085a07d775a29333818b41cc85cbc28501e7184877b076aa876d06c90398781a3501752d96f4017c91fc793f010ef09f83ebf54800b1929e8012818a806af0a0b017991d038084a610a506fe80be07f1802ef901f52a993008f9f3158406846488a29147f3d68748756d80e504c108ca07ce922170381976f8ce764383118327f6bb8563f2887668f7a88277c6ccf1ddc43f7239c583f3fe14d704688912718280f29894161df244f12b73ab02ab96c186b2763b750c313845801671747c7513f445848270ba86bc75e247370910f9108814702f015b413e0762111e1306792c14efa876705bf8b203b07728094b8531f34ff1d54070f56392be81bf803406dd0203f1e6754c977ef314f55517a00970f13179c6823536db83e300c505878332f80507b674bef36903b9d61374dd89187889809df83b97160744035798fa852b1374f00cf56877b6911003d2f8ca9210750810b0a99877d787aa71e3510a007005130814026bf013f6468171f79ff94a705f080f0157060883f07451f3baa5fa76c28954089ec44f05b7f945f34784cac3a919b8f494745e0465756bf697032202d8730e806c8,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert11 : { r : Row // check r = true } := by
  have lo : side row11 0 = true := by decide +kernel
  have hi : side row11 1 = true := by decide +kernel
  refine ⟨row11, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group11 := [cert11.val]

private theorem group11_ok : group11.all check = true := by
  change (check cert11.val && true) = true
  rw [cert11.property]
  rfl

private def row12 : Row :=
  ⟨7, [0,2,3,4,5,7,8,9],
   choices [0,2,3,4,5,7,8,9] 7 0 586 0x16a32104039671bb750975b234fc89e47291257b8f902a3b49ba6d5158d621ff344319c483fc8ea676c6313c1e419287093f70bc5f2b0b634390263b695230a272660d8b13e70b3c423e1d1386c88fda191c775b71587b539ba39452019b210c5a64554c087f49c2760f029c53ef8163885625243ac38cd367c490cc77666f4312eb5b6b82d265436fdb8b44162219399af421f68e4288bb7d5e482684b686a67cf42c924cfa1932893e15b21b23470296c20daf846f07e4136e743739ca88648d59342c821c8dc31e6c1f3c387b78cb4d8b5694789a221a77e3308f13cb9a7c952c6e028e633e6c0e5b0623529a15d329db654b285769ea3013887a510401841a6a72e14ea24827453c7c0a674a395480bb2b644334702f2606196426cb07c317948a239a7375836023485b93431eac329b200376aa86f65c767f400224619462dc0ecc9d0e781220b7371c340316ca8d6491a20bb44f1799c31d1c108422871064272a8c5b8fb20d234d3286534de3402c26128b9a762c3602776f925e2f9309d36756176a09bb51a458fa49dc650c24f39774415b093b27c024231b8c4a3c51d35434337a365c817c85f21bb4127682e46253385c420b6d47066c75022e23207298eb8dd44c7493fa635c1cf32bc38e7b853c8a74148f8a4396848cec34eb96e88e64233a7afb23aa11d279fa7ff36153579a0e277f5f1a0a722a311256b24c87003309b3008305bc6bc81a148216653a93f321ae8f4b142b51732d7a63ec64bc50c396f3389346426d4c07fb74901c8c05541b830e0a099e537a49aa31633126077461ee11df2beb03642dcb0414845c1edf39c47d929c487252377f8b2b494a42639bda4cf436ba784367a415cc48048aa36a0273db07ce975b2e0c8e72419b65a21024280b4c3642535ada767b2b5b8edb5e565ff6482b85e2019651240423805b95ba2c531f5b84540dec4b521fcc68ee5d8a695b63030b23100a81827ee70cdc00c422929c6843923e231fba2af44b740ddc79c351634bc4388a66bb811b02e45973833a7e8a19bc7fbf34c42ae46bc36013915a17fb1867569c248e4cc75671990a6e2a311b3bbb02935f6a2c8327e482db40f444438efe572317643b1c0a5367fa2aaa20847b8345224a4a45544dc227bf54ab046c81423d0c824a32b360aa845a41a467ab560a12cb83d287ea4efc2ac2338a00ee1bba96d4504b369301e38153443c6743255c52f45df2262b9b6449845743053339fa981b18c46fcc068c964a8b7a1c3c76340104202a615210ca653c69f45577236a55035aec3a933aa3458352ca40cc60f476fe250b6ebb8d4a7283556b0bb87884056b018a876c2a24376365e361ea90834af4976b450a56ec3f43075271e48eab338c3e732a338dab0c3268fa0a5207c61ee2492b921b364a711b417b52136e6119f39b6c83821812261e5e9252fa677a02836b93069c3e9a471374ba0cc332fa2e3490fa3f724f334e028073659251cb76525374723443f3705b129b084b0f6f377b05d32bd18fcb430b49d296fc21e3625a3042846318634b3478f21bfb0bdb15d6032c147b0fa396aa5380774a71ce00ac145b8b846abc0b6c064b80ee0d4a4dac5b3a1542584380ec642a0fe33f8a942a3d928f3a2bb2,
   choices [0,2,3,4,5,7,8,9] 7 1 567 0x2ea59baf15aa81644169234188286f9c3b5c35b08864893136888e585b093b44555f5ea07267310d555d0a6f96ef6fb831af5a2b81a01ddf7f3995c7516a1d1336e4113832071a875a2f23af4a49210f944756e03989887003f385785a978ee740847cdb2bb8143f5c3a8e611c379c977d6f6ab0939f8e419c3011177a6017a045df3cff42c58b5d2ba0784950488142754900d319a0318d75fa4c5802683ee9908c2c80137b26d43bdf73b863e73ff05f50813b55302d9807c795090ebb5c9561f0692f14018cb0649746bb95df0a4f0cbf6214343c8fff931798a362806baf295478e065af147485300ccf43e314f0237c0a4737794b60534f0be58d916cc775b0048354445fd82f274d2852184640687713a974ab7489916f33e17abf5ebf324f45b7769b749f2e1758843f974b70117836f126e7574b07af7e205237940f611f2010091729007147688897201fd06d3f60483d9f59981a7790e0419c5def2b383eb870284ee100a060e0722073a72de70dc89c807fe188085ff054c19d374c986bf76d8f1acf353f653971900bbf6e818b9b79873ed34f2f62106ce06def4d5871ff3117874b7b77533b5b1d06a03c7835bf1e09084f21e84c47232f1b9f3e40435b3d8f02373dc8231097ef99c0568072b728c7283824a8411f31786d808747480f4c1879e95abb1e699b0f60d72ffc44ef4f4891183a840cb81e9f89c405f01690250738ef33c0004f733703c76ac31bb03090942772f9371837983bd05af0928f8fe710f7458f608f89282fc787a064c790701eb33c49540016082bbf7d7890476ed88980224770f79a036e5f18e0428f8d8150207a6f463737ef1d178d7018187f3f6b9164b1395044582fe78457109857080888872780e034c096a04528198f14702d2f6ec76d4f300001c8132021009d283cbf96f176c8355752e775278a343ff86f20929820972508640f00977fa852078448951923df9b8895b96d6d70b08f007c473be72ed701a89c9870c8676014d038a07b49909f7fef64a71f083d083e9f049007486371670f2e6f8e79345386243360635853073caf71ef5fe05c2731ff66780dc76bb76aff07e015bf3c9f86bf09046df8013866184e4877306098755051306d3988e76df751e89a700897206f55fc362095013de035c8132883cf0b90692b0b51168f75c050ec2d506607175755e87d57486770737d7747286a550a7060973f20903083d89d176110325097787da33ce8262f24888ec8450f61000dcf58008e67916897c88d67968f210841bf727f0cb7715066a788c83ab1783f866f05372bf728987d703e77932f50805c1124b3050893585b8494b85fb73e30534781b73b806430416814d834a09d71613743a8484025f7164044bf06c75c08734f3f774bf8386013d785371799672f34346d71389057874ab08b004977233f4b912d1793fc55e71f68884784df97cf73af7750527f90088e0f6f901f4734579197840072c015908c572fdb3418850007086c2030205258098f9bb095d026bf1fc832a011474a99644f0c2f3e3f9cdb73ef56574447360726786cf72e287bab30df37f083df7f873237,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert12 : { r : Row // check r = true } := by
  have lo : side row12 0 = true := by decide +kernel
  have hi : side row12 1 = true := by decide +kernel
  refine ⟨row12, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group12 := [cert12.val]

private theorem group12_ok : group12.all check = true := by
  change (check cert12.val && true) = true
  rw [cert12.property]
  rfl

private def row13 : Row :=
  ⟨7, [1,2,3,4,5,7,8,9],
   choices [1,2,3,4,5,7,8,9] 7 0 579 0x54067ba68f9817b24f9f50a6028618821d0319dc687b8d1b924f64234981293b00e913e37f2b7fee989a79d3128f4ab4163a9912618224f3465f0e9f7aa2497b2ceb8e2f2a3937544f5e0ce390f13efc9bab45f29cb797231ef297728a334d2a0ccc4b02431e0ee30dc9686b91144dd811b7240b135f191642ab31a47b1b1b2b87669b024e9480a1344243ac63635de30934830110a43f9f6c428a5b5a4e9143208494d3601641710bfa363a51909d7c10db157b5c4c314c3a295a3b2dfc6f7f6e034a33576425769a43323464a6835147eb959919804bb9586f1a9f954439935ff236cb1de72c8b4f7c03b46cec2de421f288fc692b35035203403b865b8fef526c564f0b371cc41c0e724a87a4381e28536c4c520b1e434f8a25b982cc082a789b6a93841b51a66e8c76236a4372947ffb3a142c84574f718c8cab62019a3411ea1e8365439d5c5fdc3393436c5f0a7bde75e325e22b59216f552b165492d26e821f490e3304c44e4f27a452cb11ab436497048f54031c7e9a312b79439d444511476b7ee4101b96ee2fb23964515487030d9384c11fef2b0b09a48923696c7104599b6a84470a7cb99a5b2f845dc4424c2512188c265c5b8420e7042b8793150b28d20e36011c7e2a25e76e22355b67d906a477f440139c4f85ac9b6c5eab87d21c5b34a467aa8cb34c2f146c988e5bf2140e19f34de4546b81ac1c1f0ea44db4290e640c447c815e92f4498b50b411dc6dfb7b2427bc8e7379da2457877b1f139c7347d2737630334962798c7dbc4543291e469333070f33205c08472733115c163341922ba600b400fb161b09547f6312d25a5131fb932b54e3769b5d14549b047b588c24535f7777bc41da02531a03694b0dfa456a34e362627933354489ab231918843c644e8b518b101a19ec7094678b2e6483a45a622422164b3563204487b277b4991b2f139d4f89645c6324464c440f14501b74fc15a77f123d3b09478b4461a394747b9a74b17c2b003c3e5783413824670c97c33e749c6c4c3235bb055121bb44a34b7403119b4c85429a2e0c646124078f56cb04e47caa1e6c5554672478ab298c9a719ccb65938d898569956f6d6356532c994c3474db73a43d6407db4e1b1e1f58735424881321978ef16e5b0d67084364b3613a77e417833484936749e6055449b482a37d5a7b7f43d327c37303455c7ba3224a72b47cdb64cc66a14a4a58868c69543c468c1dbc1ee38c3f03c3199210b998cc07d4275c832118cb219b332b6279348f456b3fe401146b9416d4389a399a756a6d4b786419242feb78b340a31d02376c228918b949d315693769189b3e9489545d3b9519467c6d5b72f4496b5a24147e2b241a5b5c8c180431545a4351445a931b6c89eb14d47e532ae333bb343b43db36b34ed4401b0fc976dc49bb630c140c60b3969c0cdb3c7484bb89b78901366939231ef7102c739b8f4921b9327408621ffc74420c5436ec4ef45cbb615411a2981434b320ab93aa4b9b44fc20fb20c135cf2ac334a16fc439fc0a6b0a8307522b925e4360fb279488b3183c53eb4d1326968f4c3deb091c397c148b7e733c3c5cd4525b680394bc111b5379221b8a3c62a4984c3f83217b385c,
   choices [1,2,3,4,5,7,8,9] 7 1 584 0x70bb510f362d399b88d00ed35f543ce770d7753b0b273d68292c2b6152f425ad62d380d8934764dc634c8cb235a857e4844f31883e311cd7831f6cbd09fc5797492a93df714098932aaf979d0cba4b5c897f9b3f74b73af78d2825a29065402738274fdf85c42b775e783c973562118414706b6089d42e001cef04db08ff11f9219815c7760f85142a5041097f4f59608edf8bbf100c830c4e8c8a4709335bd4855886655e0057070af912a74bbf4c1064c832776dc8364f4eb86c277e20934166c98be95319654762ec9189062a16df059498008468467331295b340b81617925532a048d812e896aa72ca002877469155f641f297c537c121d73773c072b5c118f544f0ddb14ef8397208f5b4c89c87688214160fc041805b86fd8635058dc3bcf6f5f1f68912769d799df46f0483c506032e169ec950f8c0754a04b78144f3fd06ba7684002bf53cc29075a2f2a4757381948981f1fef023f4f4f372746d855d07a97035121297cd87507829855692c3049e795b83db0613758ff85b0652f1c2709af7ea72b371507558162af46ff59a7251f2b988c615e0922b888ff877874244f6f10dc1b11942f82c1921f96b771bf3e094c5f11c84d58347756698c4083d03ab161302aa77197050169d4477444672f47409d24d040cf3dd07e108f6f1c177bb07de932c895d72e20370063a06ea13a19302f0fc0436f085f276947493d6011c3494f176f023421709ce211f17f0f2059376b70400e9879f786475f5f584f8413720f19895088418c5b4f0baf48377ba79277924788b77aff63a71fbf6717452785b704273f706677935017c715fc086f8de91fdf12a802f34a59951f4011154700400ae84f0f683b90705b98541722484fa87c4f56e7060f64507b40236f42197320321c3be13bbf84ef319787080d082f285c183cf75ac8323f751c07dc00605177745f54af19e980af8bef228f1987472c2088795f6d6f70b779e7577f371704407c413faf4d7d9d61626092901d494a1815741928572f8cf32c7c716046f376997e9b7790633129cf0eb02f2172287240314f687c563c14379839446c36ff9bf75f38261a273f762f2a371a597a1f30ff3a6763e8014763d763c99b373e378f3706911f00775932d7390769bf0d380f311027802f36ef8410038c26f7553477bf6d21940f465736379bc741689b7f9597295724c723297d2f4d3f868c0dd84d400b777d8739f15a178c1f443113f724f78ed75a7f57c77297947007a71c37151f6b4f265105ff934f07af94cf5fe91a0f17af06c747f190f824200b0f1cda3c877fd01c7851f08a4c132820e072392417483291f70f580d909acf13d090073b67498020877b9009789928767f59bf232f53a821505e481b0123e12a010b973e673b1f6d2785c071a76c1710d05c87270f6adf5c8f1f5f4e9827e818a756a71169422f90a7188f3c3798af79d770275b672f8f56102f385b295e892c8f904f7f2f86398f1f2b8834b73e972e281dc15e31351006279d279af822ff4e4073380c6f800793ff48cf0a59740f31d91a312d672c5822392bc8312f1c0000cf052f37d70cf0300f8aac97787a0808606eef887012f1843004b92f9f00a7575f858775d78337651f3c7761419caf,
   [(7111111, 5791864320, 1985764320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert13 : { r : Row // check r = true } := by
  have lo : side row13 0 = true := by decide +kernel
  have hi : side row13 1 = true := by decide +kernel
  refine ⟨row13, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group13 := [cert13.val]

private theorem group13_ok : group13.all check = true := by
  change (check cert13.val && true) = true
  rw [cert13.property]
  rfl

private def row14 : Row :=
  ⟨7, [0,1,2,3,6,7,8,9],
   choices [0,1,2,3,6,7,8,9] 7 0 593 0x51d6839b3f8863886aef8acb91c6215223876f398f762cda20e440d66456973a6e49507192b6302873ae81fb084375cf47385cda409b52948e5f2619796b96d007db141492fc6a683e9313f4780f9a527dde88bc4b6a512b457b34ca878e4d1b424b8b7b806b4da42dd21ab4701354b3420f1fbb028882fb7a6056b3191a063c42594e264fa080ec658c0e834a168a6b208677b7600f516888ac85d296cb079867c453a191eb2a529471413a4ab85fa345cc0d9c3e602adb6a302f917e4b6bf1353e4fc799ab70db4af618bf30a32b50835a3bf75ad0954c535c54e300a46614620b1f6b1b1f467f438f0a9b0d5023eb881b1913017c972067764fbe8f3b1c0b22ba1ca682869837259b1c623eee42b29a2b1973635b5dae97cf8b9269984e4e35df70837f93347a244b08480a2a31ab14935753211b729f406f2e9b14ec5a827e5b18a413620d024fec3663360896832c0b2dc33a5a9b63178484c7903a58db60d77ed341e37fe67c73709b52b7054f1c2285d34e6c407294ea83e36d962d6483c269eb32cb3307640744143cc80a133613626398124210788c170c76ab2d7f4cbf58f7823b3abf03f353eb362251843d0324929d3a276b1f6330fc9a5a60a70fee1aac683b2c6b4c5a28ea76ca6122631c96eb7e0b4ba68b27079a272b76c361ab29ab342b0dfc05ff2a8a31032ad36ae481b3208f4e938d77721b5a1219c663363bcb44c73bf9159e473b654b7e373a449b4b4eeb08542173679f8d63077698bb610b314b5da232f315363d761b7885df638b8c69563b04fb2cbb0a3b55f081a31182834a6fd0069a1e2b3b9a013f14441bc296fa4d12591050b341cf45824c9c94cb17662eef6d143823014e791b13d3054b3aeb41f08c3b3e13129a1a8c18ec05071a6649c09cfb88188e2f1f1236049a367a5384fb0d1a731327bb20a36d9a57a044e72cc33daa061100626a26552e2a24757b49034e3a17b712730209704a731743ac3b279d6a7c4f3c4714e23bf2901a5a6c6ea867008e9318fa438b3d82988a83138e744ab06c9b9a436b0b508288cb628057d33efa8fd39ceb26cb1e3a3e1089f29c938b58722b3957122718528e320dab228b7372448b6bba22ea189235609d522d2138d44192071b83e42a3b7187346f58aa348a978302280b3a8bc9936b558b30e24f481e1343f4392b011b8a1a478a04ea9ba38fa3192306a37af308221fe014df7a938cfb17935abe33da15ab0d6281d3274f57ab6891458f6a37359b74e08917444a5ef80a4284a33ddf5047242a07c31956851a6013768b057432f849c2544a795324837ceb299a46f336d2800248b2418a27170d82184796222de349e3050140671172676008a38ea371b21da3125b0b74566213a153da10d16e47607b05fb14ab215b09aa55a27273918804d9969a540a426b817352a32d734a9b4cd1632390037d1e02f23f97237b17e851470a6b2d6a350b725202ca66b36bb391ba4efa893322a3518b43b48b5a15db970413b0383764b81143541328aa87d379f39c7074eb51ab69016c022372571a85a2644738934d93857b924b1f2e630b8aa0059187fb666b602a248e4bba1b1297931bd26e0b713b7c2b38b06f7f5bf258cb97f32bb35d8720d2957a0f724c2281e2989b2faa5b22761a0993863b,
   choices [0,1,2,3,6,7,8,9] 7 1 573 0x93fd72dc38981ee2195f495b448d74f81a7b9045275f7b641e8d1ce91b20276f8fc42a882bbf4b5052871bf8533781f157b11df898a769e826575fb7197715d8326a1d1f4c619b6772374cd20f6f2222982797334e7d81f718c149c491793d32528a8a904a7856d140208e4287e04c62932844c06b5239a08eb469301fd130bf03a82d1277ff018f35795028534a522a34871e79335741918a8051e1805f03695247774863974e196a671a988fc9202481477235950f1dcc9594920a0d031f4254b886286a721e220a2924120b590fc111f5311175bf53d02e026b6a14e99621862009e919c73a01307a51f9560067683c7c78aa77c182b750e01378162f435f298f39883b9f227f3bb0213718b090cf190813b968ef645f9ac232c896289ce967c2692463df51b207979c052f679ca0649293ef4489657012196e0192b055428de85f6f4b1c5fff99685d19561a2b6197b702710cff491846d0048776219a002577184159988509617f18698cb110404848476047506c59359785c9564f93372e517659198f0410227906422a38207a2a094ba0896138bf62b094f7135217d780685c1f8617489978d962980841823f07f917594ea902d29c3f0d701b3049c07cca41b170fa55b18f1855984f3f76578a1106a29d5809811fc06be258d0870040b7633018d95ba13eb05f283f01714129f139081bb88a8f8c682e2a848a1f475b580251509071d06882184733b983ba162739a91aa92fa70339550917806b19415960e71c381988312f50126431421f3b4085607ae864a06c7f35f96bd13bc54b4f67497c1899645c6085071d982ce239fb85022cd1639f328939df7a7859504eef902f4fb14f2908ba96d968600fb9620a6a0f64bf31a9154024aa868152a7139817219668343194884631471223220bf7480a83f04fc04d171a521c5f80a069884101264a1a1a1bc786cc096146e832e84ed9229780628e8f6cef1b1731e258013bd452414ff97f3f444842b71a236ab03cd14fd069314a38235890ff4e308a406ef92e97095f3daf9040538a10a867b81a20986108c774175d59091174f9333f17508887268002508c8070689b523d406408455f5e8043e78c8f9a8f539b517304b8276013114c094b60694b95df302043f014398774154a6d9093f10b8a0ff2510497d76527982225902658686950e73ca1194f54a81679459120ea01da6b913aa0546f45b85ed1898160240dc87d2177a006ea67593c80798f454846bf22f999390f40682f74b7798931516d693fb984d90cd999c15b011cd872a995ea5a0f3829914f44da506805988cf77e776fea690201918a2848888bf933d099d1743183df4c81359883673a28615744612ab7403032b716d28ac889977d6a9c912da25de0626a7dd06b5089b73fe076f9214a37cc02ea171a82ba4e000028238f05f290f95ec83157894f80000b09630241182a187349606040478b0907a2109826094d68157a08aa4fe8727837aa529059e0922282e87bd75e5976a155521bc032ff6aa1505227a080b28e3a089298df88613f3f52b83252133136d10cb130991688185897075f4f0f4a43710fe85582079062d02ef753280a49,
   [(6666677, 9584372610, 8954372610), (6667667, 9584371620, 8954371620), (6766667, 9587143620, 8957143620)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert14 : { r : Row // check r = true } := by
  have lo : side row14 0 = true := by decide +kernel
  have hi : side row14 1 = true := by decide +kernel
  refine ⟨row14, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group14 := [cert14.val]

private theorem group14_ok : group14.all check = true := by
  change (check cert14.val && true) = true
  rw [cert14.property]
  rfl

private def row15 : Row :=
  ⟨7, [0,1,2,4,6,7,8,9],
   choices [0,1,2,4,6,7,8,9] 7 0 587 0x631272f929d00f6447a03b0a464a832f4f56686b6b20022b6e8c9b6b98ab52ac5708815c98222a3a668e495a5b58576394132f745f707a9f64724da08cbf8a633d903ee2361c3e6a23e2093432b033d05b6b297898a7620f11a4177a4ed2767b48c634f3697b40865aec0f6300df88b80b5a48336f8b662a5b520c0b64336cb07a676d1b45532ea02e7f991861f0495c738b432004332a0365b4065486dc8794204f51c4507f74ab0cbb5646470b37d3015a08f32ce00b426bea287271507c7b7a326f880c72540b973254b617d05cc248eb3cb280172fef34a96d2a870c52ae845b7ee24b1b20be443c3dc245dc4daa128b9ce3333b8b4296404f7444429043641374cf75261cbb0d7303bf67ec70ba7da33bf30679295a18827df0559e953b841e32f413e41e8b69db6b9b695c14ec01f7979b475b3b4415aa643f7c3b4ce8243b9d5b6e9b0d82414227b246c482979cba0182233a9d6950b371d26633084b317007aa4e963b7a7b4b29a22c132d3257f36ad336689bf4496b71239ba2966c50c069230cdb5e8a7ed27b7b8a7796ea29509a1b1046101c67a96144005f490b22d477db313b130a7be37e0b261b2b03425a9a0b950c150b9a626bd25eba9094481023f393a673ec05cf2c6765538b9c2a9b9c3b6b4c5ba1382b6f5c83931d346f937ab01060903312c2274a372a180774b38aea0d032ca75f1054538243272633b325035bc17613030f36b21e731714785b3f0b6a8b04ac932f40a3408487da27614d9f034211f3485c4a34092498448bae2c923b1b6a1a13b38664875c565805e6563c940226ca6358957b772344aa14f885369461331c501b19e47bd0169a917414a204c4587a342380842107157a4f94028327ac02ab72ba56ba6af2197e8c2b77809621006356808c4f15437fca04cf0f0c82bb6b126f63014e383a501039b34dea4ef22b0b7f3b94f226e915fa4b8e15927a534eec4fd41b6238be2f97268c62f38bb75dcf5ef3173c2b2f94b0114267133f7e68935f74707c12c416d0201479d2963b3a31509a185828bc98e3181260a085a351da7e5b48fb3edb62d470e8489331ea4fec7b62678b19841f1a95823bee1f14880625a35dc618ac2e723b73809260123fc4755b7fd397235c4389e9797b9cfa45648ce3122f1cc32b342e8c443a64e4099f7c129bdb543c287a26df73c3358f78f04c6060fb8c1b168394fb36d3128f67c000da082358ab59fb667a203a6b4978e43f62392a1731727a50cb96fa9a934350411c011015341a3334c23da252f93ee889623a0353fa64f21dc345fb438a817290c27cbb02bb79dc61c39c126ee4459a344e689f3f8b5b831c9b21e2637a8960911381fb458c87741563344a82ca449f7cfa92cb2c626aca729279123c3c1b3132e293da0bda86fc2d6339b2836e2c1a5d9a3898426a3b0308335484956311c13581024c531c478a5e7b5cdb1b4c068b9b2008a25bea4ea3753a6f005a41492b24395ac0901a8eea540a95fa80143e607482910a8d1269305a0b17aa165a634362b281822109951b855b33ec5d229c7a1c4a70cc7e420fe3362235640a5b507a700a3a0a30ea785c8a3b6f3738ac8df2362a5f3a30aa1fa209e20caa88982482093a747b935b4a9839b0983270c2,
   choices [0,1,2,4,6,7,8,9] 7 1 578 0x4326d5884a70e815ba90d3704a87eb77fb317274a291bd005fd5f173b926bc595a36c734331682f758f611a261d3241296a50fb51c72a575c5082f028a82207888921441772751355dc4aad04d9428307eb876f1deb542076b443921e7955a01cc172b13ca925603847158885bc5de32eef18df72f183907d09374879e36ccc74c88018793b25a869837e2152707c3108624097438d2d1c349034c22e8881694c6977d8599771e95b11655981a7972939596b20967f94fc5b0113932dfd97e5677f393f168901e1210f53498b9b50f773984d083dfb8e2175d150623c9179dc170f9cc92011003776111e5a95d8610b42780da72e2a09712533366959ef1728317a4ec81acb30083c3844df7b6262013ef12df91407355f4227579f44c876212d139c982da76da9216350af53af999027d80e975d878cc099ef77e84ee863f799a76ba93060894162b9813864df6b992cd024cb60b48bf08c1189381fbf5ff86519372985aa4ff1076812480ea1501f71543df164d9997802a70ddf136293792a9b86801e207ffb7e501651167f06d16ef06ff031a9438f757162647e1f943f66b1193834d127a10a375f485137464384af9af163976d37145232b754406b39551f673a90db9a200e2931802b9f57801457514f348f9108199f176835cf1bb31b1219af4b31382148a0074b6eb78541702f2241304f190a056f5bc879e932300f3846aa902843df459f584159ba65c81a407f981a0242a75488961a1aa18a1a9073954914107a5b66a755d0013792d8138039f12fc4045250104eab58b9208983f76f21027303700240774f522135a94fc7793f4c997c2059ea35589c7124d870f84d297a1d5a370af3069f62e22e5f1a50986422295368653a80713a2a94e109e96a6832786a981d8194901b59439f4bda877f2ba3472f919f7def3c299c584e20821875a8009f7203578f03ca047845f85f2a054902d121506cf772218521396f12e1863762bf59782bfb154956874b8b4ef8843254b267c799da103a822108a1846f5b7908ca42411ca998ea15a159772c2907975d18135f59c85132735052eb08da9bd84a4869e043e189bf1043874192af5a908ad25acf5d91166f7ef95cbc2aa10e6a0d821fd128af41e279fa02ca60d9441128e84e3034b73e8a43e74a2a508853197e125c918d51762226c81f3c8527445801d20ed11b612781288133c90ef87dd104028a1174e74ab817af159187fb836f31c241ef2bb25d3297b14e80937046c20ebf8cba351f1155403f18ba693134e22d61209784c18a223c978fd7941f2ef749c726df19ba14ef4fb204d18d998a5a829a3d072fd86b111911543047305ca919974eea122122f92c494c1372691ff14f3a8748175918c707fc6f8a99f923499a7b529045b144d83ab1173f67fb5ef841b77fda35396329556230f80b824d3205e22d7f0b4a32994ad71329172a95316c80755861ff3268712f3bb24d1f198136ca2ef194526a2a19bf39695f6941f0555190541fe060e91a7a33a22e0a6a09104f428f523a785f8a39642950e25d596c780519131b923135a70f5104774a894ae24e6953fa8bd274b95c278ee9458193e82a484c0196a90a9087d13de0,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert15 : { r : Row // check r = true } := by
  have lo : side row15 0 = true := by decide +kernel
  have hi : side row15 1 = true := by decide +kernel
  refine ⟨row15, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group15 := [cert15.val]

private theorem group15_ok : group15.all check = true := by
  change (check cert15.val && true) = true
  rw [cert15.property]
  rfl

private def row16 : Row :=
  ⟨7, [0,1,3,4,6,7,8,9],
   choices [0,1,3,4,6,7,8,9] 7 0 595 0x6da3907e5531832661bc8f3c40428e00073b078c169021cc848303f6309e36f28fcf87bb0893737c919a6ef6150a59da7f831f0b313c72ff3f2240b42dcb83276cc4895c235a8fd48f4749e144f25eaf2c9c123390e8853b57f741a2225902534b521e0204e4820302be0a0878670ab28f4a523f41b21e6f3d9c2e2419dc3d2c89ea9bda322f74b687a4042205c218925ba24ab291d320c4778a3f2793de335a932f358c175c72d334ea83234beb2e10502b57a32cd802d2039f236840311dfb00d6678372b730846d206ce46ec417b68f247f14816338a416df83885b428e6256048f5206d339380cb26f9253738ce92882718819733d3a9222430238ca63922a7a99227e1f56fc6e3374db439885ca78f81c2e4913117b97266c4a887268be69ba50db14868b1233da826457dc5ede243c002990535f821742249b0fa7886218d342d272401b1a0f8072c250129c6453a33903484e492e053b3763009365348e6a176763647c2673f21f2c298c923a67b358032d8211d36f2a1442009b6f2103fb64646bd601db4ab48fb66ab3187e13ac15a3217263dc3c2a562223135e7005ae59a456140aea973b7aa244b220cb5d22139c35e269fc42f311c60764835a132a596267737e2c000206127ece5fa2796a59a7831b8cda7e12529a6f83115c58b31eeb7ba6425217a3340a6a6366fe5d4e03530c7645ae901e86db640f09e26254125c4a86909a845a1f7464fe2b920654887b01c2396a6f7a88d78f5c9c421e6b229a84bc1b8214e61de21a2a00e153a463ef0902948f1dce601338a2872c22b3460415ea45da51b2062a0a6324927c3c89ee46f34b734c9b06025aea3bcf1522379219a2216e453a69338aa36b0384521e1485304664417c23e6203e4cda524a0cf24a3c5a2232ab2226255f4f2c4b89837739535f0a18cb39e4061e1512671a84cc81ab1e69506b003256647132220342e2367b947a9c7e286b722860d21ce3239c18e48c2a19e264c447dc7de2036b04c348228353748854ce1a83574a4fef599b1f9a265a1d8b0e0313c23d4c848c4fd3531c5d1f1c2b448c2898291a898f27ac9879564667974a6162ab23993e32616c122a6b34108b2f7649b246cb805a744a541e43726ec6545603ab8ae64552316e16da3723250377a0439461fa526c862472ba2e3a6a9a62942d0679a26ce255d703b1710198326c325ddc0d1f86bc7d5a30da1a522c46164445894d5b13dc124c4f8a039e164226032adb3dcc97221a117b533dde93ba460e81f46fa8732e4cea3f5242a113b31ef90209355b65f434595c2326987ad4794468a20c6b99fa7f8a94024662447f74638794812b3122442e1d2a2de3837f110480a44a5b267e470258a350f237fb4f3208c334ba33a41ed233947a42908c36c6087b570b9afb40642cda3b4b135a0724028269a353823b0b484b189769c092923bca08db83f45fae2c1b069330a83eaa2ba3542a54f464be50506d223c9462fa83cb413a33641aea9ca270f27dc21096512b45f99762771c8de2432a7b9b753a674e697c0faa463a0b19544a97b25d6b696628e7146767cb099876c2388e0642521a8bcb2902569b3786870a1a5b525b55c26d6e2a235ada630b733a05f44e2e0e234dc474341d0603c40e42185c5563008209b818122cfb4ea2,
   choices [0,1,3,4,6,7,8,9] 7 1 563 0x6e0b07f88f176e4d96aa698b8edb33924c79825464d04d03982348f0106832d312277e9595ca8ba2012b9b8496837d2383186e3f467c5c9b182325ff47e937616071597f98611b6575e006072ae048d154e11fe867f34d2011a97d0887138b356b937514866c74e56c3c15a14ba014f951831dd01965026f832840d29777789f651f626d911c431b63883e5006d84fb8404893f864900f703ac790403ca791449cd890e1678877e990c7618154891ae285845f477e60994b1e8f802f5a00641c1989754f3b6073b806b88a044e51757814042f4b272022672f8c0cef19e8767805df711b893146c9868845918ba945c021544f7f62e38cc82e68130f4e3b5a4484251ea888e0749808cc4c5a5eb78ee43fc70d391def4998710f45cb0cf74968350192c733180c118919640b88dc3e690b484be9645f2ccb95e746978faf5e785342299842c82c5f445f0ff11d309bd7242f01270ee0283055b05bcf4d8c885c000913b0929730678b746c5f65778b6753b74ad74ce111cf05bb947828e799a73cd7200f87f74f88670c7fc0347760f781fc6c0f377177ab8fa9450f899f0fc882ff36387fdf59a955107dff2c7f2e8827c708c763301cab4b50413933b07159256f14900c8319b77608018920099037664f190f46b8069f357783b86e4a3b38540774d0587159099528009f3d9f9937562f4a2f1e58965d1f6989d85e9f3849904f2b34090059e481571a3f1a94276120af9cc0915d8e6c383f6b206df34e63066038bf70bf552f3f7f91401960889f4f97266938f3578f4c80740f7e5f205804c02ca74528014067c862198c6c7f6112f75f497569196f236f1be101e83d4825af0e2778257697809c3be81c1c97f71401591f58c95e7727c2130c781f955c8a4f63a8203002cf83c7378c4907847f801f156031e135d74d0803800a8c61d8540806685188324591028b375b3d1f77992f9727846f818c355f02804bdf6d3070e767f072f91f1f065007d115ff66b847f73ce706f1312115d02a38587907872f1148f77d2c403f456797184b783de712cf23c91b8f9307476f53f75219062b960f17d03c080b0f65083e1f82871d889d7f4a0f95eb66f194613fb05e695b1f689407414b485ab89a802ecf4fc75fbf832c04476a7f97a13ea97b8f797c61390e1796b47239836f505782505e39301f6d409b6c8daf15d7863c394f2dc878ac969283815948737116a1059965978789303739d70b873b2f6080939a45503fa91ee885ff170f40a063ff66e9168962f761d918cd171b6de79a0f90f83c3f1cff44c9907911bf5ee093c984a0955f2edf892f783880c922604e1c3d58524f0e3185572d8909b40bd733ea962f56d78abc892746370ac87318178f5ef07c0f44382fb172b439896b8f8b2283bf48807dea1541755037124dc71b9f3f3f50547627491d48374edf7e1f5bff6ec743f74f672f17343c3d8843cf6e7040929b137aaf99905c07380f91df4188628810175bb871b03164099b04b025575a0a7b38239f6e8090295c5f2ab212ff6c5114217e7752e89b479d4f0a8f156f955933f773178b901b0f8b60,
   [(0, 4259876310325987641096287543102598764310000000000096587432109568743210000000000063598742105298764310, 2459876310235987641097286543105938764210000000000097586432108659743210000000000064598732102598764310), (7000000, 9562874310, 9752864310)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert16 : { r : Row // check r = true } := by
  have lo : side row16 0 = true := by decide +kernel
  have hi : side row16 1 = true := by decide +kernel
  refine ⟨row16, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group16 := [cert16.val]

private theorem group16_ok : group16.all check = true := by
  change (check cert16.val && true) = true
  rw [cert16.property]
  rfl

private def row17 : Row :=
  ⟨7, [0,2,3,4,6,7,8,9],
   choices [0,2,3,4,6,7,8,9] 7 0 577 0x9b5603cb931b81072a1673fa27b049c979ae5392550a0c6f05c007fa035081576bc1072b22ba74d28df961214c035b083e315ec2447b0bbb5f53259c91d3282307666634082710b9145b8e2752a6360358d78c370f5494c966a3382c68b795d399133bdf843a3eea8dfb92b964171d9b61b20fec87af881b17807056734404e156a3904282336f530210423b50179b030e17375993cb0b7f0eb2243b465f7df3940c2899898e5b9a7049991f138b632f7c030bfb5e6f4b61331f6a14411e9d33710b1b7890bc52a97a1108e373ee60741686613477da36970be25e0320179ada4c824889201e4f4a83247de47c7640545a596bba4abf70f169cb83142ea33feb0d9a88727d7f10726e5314878ad61a920fc9755134770a53529b6c0b39f72a3b6f0720c38a114dc872733d9b3d243a5c729f16b231c28c7a81fc16fb36d478b305b384e129f759c25197825247ef35b230c298bb8c3320fa09430c3e3eda0d5b0c5344496d968a29558b69431f3e0f0903820c7237f318933d3a556b7c6b2173504223fa92430cbb816b81e7191c8a9172eb1f8167f15a3c8b4c3b5a23a9596384a24b544a6c2a8229d2332f374347173fce58f6799750d87b2632e71ae342174e1a10a95c7c5edf1d612bf059be324b3204927393ff600357131e6307b363643d02655a4c7133c23673725b19f72f2350b1919e1e5994e4670358ea26c39a979a4a047a451a36234ef3487a0ddc0d2a51713ef92e035ac345ff529307c8756484eb6ebf34aa36291469431e866c008b6d42842e42774513846b7a63234c58f95d8241d334532f932103949e6d6a7d5644247574308b916b50c399b358a18da372ca9ba29c1c5b1c197271ca327a99fa5953665c59a4928e0b5f15b395591da31de3072e75bf041a55a9553a184990ca1d5b5292170b6c33466389034e7b09d34c4742e3454303539b2b96707f3b980a17426c48878b0ebb64431eea0cec6e6f672b1ff390e77c0126ab422b432b153b847351b1002a223b55cf3032114937fa675b99f6001b834213f3884b13ab498c1e318c19886a05d76d7346fa9bb35582768c2a5936bb2d4c663c433a6c880beb64b367c46c37254901321aa104a97e1626f34eca2fd333366efb48ba6a3b097b08da72b439d3933672bb16410bfc068975c42a5c391b815f4f2a33aa812b5b738f09309f1653349f027372437a93082475f948ca11eb915b01f3821b648325c344d39ab2311446771882313499d4557a4c7b7c47163b16df7fd4495c5480391e10815ae3191129cb0c2b79c34d2b10b7338392ea5807849a76d9595e99237e1f4c5b1f6f331a39431cda523b9cdb4d1b7d5303737fbc78f30f1a6a9b9c63643c41bb01a319c97d3b5bc238f272e732938fbb81725da0377899c381a10c36119b7c292d6b359b75d909f46b2b1c8a6b19823136c26a8b68f3261b8b9b2dba88e473bb65479b5b69623f214f6c026f820146f12b184f6617c75ca152a368a32bf922b450922d294041900330db17fb8cea8fd45d51462907d376eb16ab8d3e1e2e2d6238f97f1c8f2e0edb5b033493610e3af49117592b972357212279306393eb1723728380b3310a4fa22d8b61f34aa1926b,
   choices [0,2,3,4,6,7,8,9] 7 1 569 0x802f6adc765b6ad012739a701e542acd51ac1d7c60af8233908a40681ba8067f7edc204933b318fc9257982f537125026062833738330ca8954751f88b7335d06ab44b070030883050582dd355976c102cef53c81883844390c706914d5d2814991424180de0333f15e858f047b436d90c1083f818b76528223f4e786ec7906175f928903f3f5d686e47707b7e2063eb82284cf75aff8e1f1a99708f3df817089a0b76b55e876d8f52cf03e119df149372d078c462b560283ea04df87eb823346b9127d950a24e3897f84680619479204fe7316902105df72d2f4b138d2334fb97ab20204a894c87522018d85b081c01142075085d7f771777300f7c93a778880ca935bf8e90124f940a3a7052b785d90a2f036000a7804790481b9b173713f032f03ed868884a72522f5eaf937d19094c18617253da736f46f9113c357f46505cc7941f11e78e784e3f37873bf73ec7739f4dc24a5784940ff8460f79c7644881d88ca854970120017f0e3f00f027b987c86aa725686447526023986d873e1734995c6865cf742f871835f87f4f11704a8725776e3f1a280d8370a42a7115f7409885fc0477794052484b5f69d98e338f301b2992794f5f50a88e307d8023a94f8b20084a0757c00799167f25043207767457079bc756182d80176017e81c9140348b5f3aa7479016f739b133df121764e084e019ec4fb84ed00cf00aa70e877ec257808d38854f66815281453f9baf25502a209a9f03ef5e3084af718097cf455c48186b6871d72638272f34cf242370377f67298f1b226f7813900cf708b70648454f6a2022b34eb03d9019776f777ea069e81b9967381f410a104db849978d2f1258533b502775473be13510960f13e070a779c088847cd85350108f25322e5f67b08fc06eff8baf7e2a1707997b6837876846b7244233f742705e4f35871b908e690d070ac4134753ef5fc7887f49b88d317cef499830b8733f4ba806b90951481705df60907f8724079af27ccf194889ec52d7602c543b9c3754884b98763752ff2dfb2b889a4016f074f793284b881acc901a23871c7894c829b78a00131f3bf04b6879bf115121573ee72158686714e781c7352727f88938139f2208367f3d8098414a514fc748700579790739c74e917ca1484810c07c78215f33804050630837ef30789c486ac014db5d481f2120e0699857107f48431f230725f25510646844874d1f184b5af838402fdf356f6c60953a20502a1055645c87790f8b4f70589ab07e884ad7088761e87baf3d57181f019f810f76d03c4765ef2cbf7c9823f73b486d80040d73c868482eef75b7307f2a1f479f05c022423a75026a435f6980711730d765e998827bb020a897bf9bc89341919f3f504bd8385021c82a906c9f137d945136e829c04fa77ae806f01e6f7da85e9055f758d04cf055545c580c374b320ce063df13e749571de0205f78ef5ce989a073783fbf87bf163f20ca0d5f073c3baf54085a97686042d74008878f078f2f1f899742784e873b40604700794f795038370f08b0502967c07bec56c197d8610848d88c0051b931b0933f08283c401c0747d995c77cff12c144e7,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert17 : { r : Row // check r = true } := by
  have lo : side row17 0 = true := by decide +kernel
  have hi : side row17 1 = true := by decide +kernel
  refine ⟨row17, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group17 := [cert17.val]

private theorem group17_ok : group17.all check = true := by
  change (check cert17.val && true) = true
  rw [cert17.property]
  rfl

private def row18 : Row :=
  ⟨7, [1,2,3,4,6,7,8,9],
   choices [1,2,3,4,6,7,8,9] 7 0 585 0x4b40273b2453976906675b440d4e4e5b227b1df942bc831916ee95101df1656a4406077b1cdc75f69b9c9b7268d2983769b787a930da4e3345929d2316dc935365144c1b909c0e0c963249f304476f57329f98d151cc42485c644ad8003606fa357323ea683c05c206842e0247c105cb7c334ec3010e152065e363197de45dcb50ae2efa904e5e7093776aa33b044db67f7e99d90c833feb828264ef206e38ac8b7e0adc404a51d244561d020e473ef67f16362f93fe501a570357820a6e3e8b340c421a5d5c1d1c0abb85868ecb78a216ca9c339953283b3e138acc8c8697329c04823c52a3569f84ba72ba0587580a2d49776c431767bc2aa731d26d0b576b3fcf47c6014c308b887f08e36aec13834dbc31a64bb68baa27731e52563a6ce758fa017a5dbb22f2350f4d9e0c124bc21b3b19344c892d6477be67cb3beb46c3570a9d7f8b2b94be48d22cc66c3f5b26817648cb97d37bda320b7596485b30be7fea00f6474f088a9a3b877b1533775752935963475333838a675a725104840b522b164299ec3e8374c78f56709a784293971a431adf8b738b4386da73722c1a737474327a9210b4588a5b22079c548354139b3b1b4a4203906c1973766a90360aac11df2e4a129a704f6f7311a33b3e4da2233a42cb7c64019a6beb3b2b50ca190420c7832b8a0b1d0b60cb3f7316af9172341c31827c5a8eca6e2b836231b3185b665b3f31356b92cb437329728dc23553882c22367d4e07843def45562993248f774b960c5c535cf451fb8ee3717e4d437b641be358036ecb25623f5a1453065e707b2e1b2233018b16033c2e720481ca10e914a6107a4b7789bb2dca36ab941257ec1f8a0cdf0ad37a1c044a4f3b52aa72f7266f94b31272452b13e3062a6aff863e710b6fea59aa8a2c7177353f7102791c270e4f5b7fbe30ba3f13687783ec4f8228eb91b3467342ec4ee424234f0c69f30f14534314ee131302dc81537ffb41420c437c020db209f2648255c46f22287a98e344e3115a972a007297eb4424594377de9d434e6c3b536f8202ec83fc50ab835712fb38d442625baa30db2c6229322a9c06019336117335e335fb5ebb285b961b40639d7345537a7b6c7b6e7c6cb698626ca3906a5e4a78be1d2a9b47513725fb5bea1bab50eb3b5a14db60e37b130fca939a214301b429430e1a814f2d672b72752b08cb5e4c30574d1b932b3b4c0bca19c4003b537b2ecb4b3447b78b373d836bda842314ae820381b60ed424a767d2816a691459132f539a7a718a7422094726328a6b139b9d1b109a5bba97374e7362ab22f68c7a68f30eeb938e6dda96428272919b2cd65d9627821f042fa372b2980290230f2e351286b2403b2a5a926a66db6ac36d0936b3686b0173348a98a21a8a0eca20dc8ad3304c195a51aa4fc4186a23da8e4399432324616b39528a939432372a749b4cd35e22605207a247ab230c5eab04a36b628d5a23422df4144325f295d293d21cd225fe124b0cfc4bab0242090b492a7f92553a0b8a1c2a89877faa06bb7f8b305a821607db71db822c89737afa2a7b266275343dff4fbb4b532b9b20e24a3313b16ff27b2300aa486b8c120f522d242dbb04034a22770a429286ca4c9a3af45eea874392cf,
   choices [1,2,3,4,6,7,8,9] 7 1 600 0x5f10242c1ad33182572976c161af5721008565e331e34ef5536a05b98c51039f4288272f2c695b378a874da97f7a0d5083ef99605bf57ffd03914af09b57854365d749f07e98766c14670fe71e6b29c8888d44702174501188701d3a07419b8c51854fa362f8222b1983657774d0457f24f86240725a600f684a6b6f30787c8509594ec753dc7e5f05c88c072919625749a16bab7da01737338f36a82f9f3198630f6ab07dcf1e511bb091272f4f32d8612369eb4d688a7010a1179902870b7b8ef71ca7129c066a9b382f3f96ff8edf1f1153493e9f96217e9f271f8952865f9c2042108ee05fc0812052cf847195d0113720b8177f6d3f7beb2e3d245b51e811fd09b152bf6e230b2d1f870a211a227eff6f88014d9cff27752e9c2f4c662727c1748f78404df4166c94b769533fed342f71e710286b00873748e78de05ab8061f54f78b2766793d8f289025d847fd53b87280410b5cd0794f6e830ad771db58af3deb8ccf507772a4715852c79b7750e75eb81718938725512e8801a0758f82bf41872b3154b018f76cc736ab5218046f014f28f04bd8714f268b2678569975a77de83d5f0d133f0792408c17827741fc9847223707af96c76e1f03d772a05db7093b83f32abf5ac893408200215889991c3c10a024c1185f0d2333bf0cb80558143003b80b8942a029b10a01690788b78e4755bb4ce8167f35e08f57519f7ce03a3f1db8255f8cab3bef899794cf55ef862774e82d413cb78d1f48f793b56fac78cf17dc49903958447776c895c895f77610944f886f04093d0892a0918187801e77990f6f755b5773ff6af766b07c9026c06c2d9113327f152057f99cef47a16b8f63988e981aef31eb23a0176179779d70369120d0747f2b54579f7f9812c00588400044406d2789ff7ff377707fcf096b102147687077958f085724df250090979d280a1f771435c479b738c764f061cf3adf1a807e8f700f6a5129075810436f9d18803856586e99717f823708e7651b0cef2e7836b0344717b79be765517b108a8d67df2c37200040680c9c548060005929645076d767285aa068a82bc0757753cf455f2c7073d763c778fd20b737e880f835e803086fff1bf10fbf0ca731bf53e707503fd08bf82c7f36303dc0866743780a0f2b59185057576509187718289a339230860391b46f9b64eb8e07250f69ff2b5f58d778970aa17a6f55d201c01ae00fcf1c172fe7706995278ff422d75a5881ff78e704fc48cf4cf028f79310651f0b3f2ce156f86271010b19773b7f980355e884088f4c61c88a6040a084f742cf7c1f4097219966dc51e30af05f507fbf85c706c826cf19cf79a03eb059e7125867bf39ef5d3750c00b071967913f14879ccf06df9ac78647169037bf02373a201999671821ef080f46d08c43805f90d970d03a3143f81ee1249c774062391a39777102d403ef201190276c400d6f643f8345921f148f209796d32d3f4fc73e5786107d6f93c707df28381fa059870ecf28ef285098002fc8384079f05f4039c915002a2892a32620674788315abf6e9f75780528351001387ec06420855f60b072e89adf270f8dd097e82acf975f71c0712f99a036bf4e8819f04b0f39df0a2f3a785609463f68f0327c37b889df25a04e48302f3c5730c0803f69e714012e008cc1049b35675827873b,
   [(2222222, 6389754210983765421098476532109348765210000000000086397542109487653210839765421083796542100000000000, 3987654210893765421089476532103987654210000000000039876542109587643210398765421039876542100000000000)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert18 : { r : Row // check r = true } := by
  have lo : side row18 0 = true := by decide +kernel
  have hi : side row18 1 = true := by decide +kernel
  refine ⟨row18, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group18 := [cert18.val]

private theorem group18_ok : group18.all check = true := by
  change (check cert18.val && true) = true
  rw [cert18.property]
  rfl

private def row19 : Row :=
  ⟨7, [0,1,2,5,6,7,8,9],
   choices [0,1,2,5,6,7,8,9] 7 0 617 0x6ed72ff774036f929bbb8dfa18471ff326c062228c74045f1e686c571dcc5a6124388cc62e28349f500794d21ddb9ae26b7c291771533c4607201a3f295a8d668f7f802e229b6c6416d02fec0d747d92614382a3860726f76acb76c7735473c462032b7214bb8eb421a894bf037a15c61ef30e9b5af12bb7428b124397773be056eb75421837497f4b2a9adb04e84db431f80c328a0058a0528f7b13461b7013889870fb283f065685974b9f662f7fd34e431b4e77d3789b05eb419472842daf5ef995a4359264be81838d3c629881ef4a83483b9d5a4b837a83866874084e128cdc3ccb6a03613c494f84735ed3525a095207d36e774caa2cb26ffb2e225b327553222384aa01c2288b47f330fa7c5a69cb892820d77b660b4c61067e9375068a4314d10279569209a235c283705aff3d919b023f0783c313ae790f1ecb20746e9229376fea668348e656427dea70334b7723b05bf3134a0c63492362143e335e4b5cde802648971167183237aa51c89aab7dd113830c2083409cda537891826ce2397b81f28eb356034447674a3f0060c35d3317eb143b6ceb4eca29fb985b610931e2876c56cb450208ca8be32b848d037c0b221b596773001bf7406822c38fd358db5eaf6283706b48631f8283fb51fb49db6f1b1adb2346205f919b160266ba9bbe10bb604c8024886005924372771229e35b8b88636e40474b2e1912338a6f79380393352247c79d393cd2441b670a7c128d7a5cc3866319ba02333aaa336a5cd35ba2079a61a34d2b63036ff276327323105695e36a920e2603039bef5fe224681b6a15cb945344da46b8172f0b5a4bf20309526b68142c9a019b4e48148321e21ac2526f9b633c5363db11034e92254298fb3c6348d3278c4df0693296026cab13d31c601baa0c4b12a73e6b92c005d91d6b54da1faf14805e687ffe778337f921b4950023649c2299be8683219b34c265f04230017b3c3062d3976c032b357330c34bab4403491294bb62728c638b7344db7a5b98806a52351242aa4a4f0f5c508a91e35f43170267626c7b673320ab62627efe28486cc38bcb5b5199cb296b3b2a60037cdb539b1a3a500852eb0a5388b040eb137017332eeb18ac5cf824939572639351aa70df0bf19038313a85839c4b73a832fb50ea274220cf4ec338eb878b64e2390b411b17127a9686e3340f60a3545b319c414c45276bba74177f53551473a3157a063a775b85672ceb22e7658b6dd3657a4bcb78580e0f320f691a50474e037d8b1f6a08839c6374b4424a4687193b35d28f1a1f177efc718b437b70d022123d6a18895682471f542f482b87682ec121fa08314d112c0313530d0f0abf27da58326633581e1a271532828894eb93ab4c02126a70ba561a7a0b7fc20f2b275a980b74eb833320326a70261f7152726f13395f23242a7bcb109218c0972a05c13e09901a629b4dda35a23b43306383a0514f3a383bb8476b81418acb7a3b7b28868a49ea476968aa9ba95872111384703fdf709b1b7a77aa4e3a168a30236b0227736fd24bdb41631ec200eb3f7957993c974f9702ba8f231a6766c3430287ef2d2020cb7cb73f6f204b1b022e0b497c931a71628dab27035a03251b5f9c17473bda4a92698a753333223f8a6b6710ea6eda4db269225fb27b010ed86f0a0af2377c069207aa554e17b272194a528ee34eb29a4f1fb048e38e0a65d442f22a3b687f51f275495d5b02a8,
   choices [0,1,2,5,6,7,8,9] 7 1 567 0x4ad48daf725a00100e5070ff478d1e1a9a691a6907b07f2f64971f390aa0213f42839d6965d94c40196309b115035e0c8be704594c7b192f7f61936983bd35a23c998b3818a799b9279498071c378a918bb425da2ef28dd1296b6cb948641bf90cd15e4b54983f482bb07edb21978cb042710d8193526e4750282b283d5354d860ff6fe022c174749c987b839c43744f62a08f687d6824f179f25bd373c0971761e28af86c3879b8954177df20c72de8126044f8568f23e832f794df11c14e48303084715bc871797f2961aa280351746b5884c21dc71b2f38b212094060375a532009df23f83af9589078f86e37518a5c6a8b9264136d1f4bf07ad95fff9a8970811f1061280902211f4b5c5c585301062837e060273fe878f749ca47b151d028b767323fd971f055899ab387a4753799087ba96caf2fe807d81ac302113c400c59059857a0479810e00eb13740737f7c5f1b4035704178986365217b2b46391939784a469f7b88647846e1084a10a087c12b5891c018c95cdb912872e00ce120701a274ad91d571b707d0950a946b069379be94e676aa9264210975b2810604498731f04110c5250c05a714ae902e122e16e4127b847384a1121b00d2156077540554025e948286dc800413a0a2c305be004d10efa66d002ff41410db1216f8e29389f3c20798a3fc839f9199888189a39989954f010402c333fe18ca20e49492182bf510168c8265034090c8324e783f04b5f0e2881d033c132796771291199c781b801da2a9014ff3cf1384a997789595318166236214ea105ba86400f3873f32ca8262188a71692573932a0762980da1a5f92e981931bdb2a0968df49e178891f72646860db3caa49b8888f1b0835c90b197b238bc8800866670c790da281212f27256b6b9f704b012a8e487fe18d2963e82c3f932b78198d8071d892609cb339b80e5a34a1683130e988c2416057177d5851e09b112ae8083f908877ba124796971b2927e87f40183a271972a08cc865d055218e811f605de93232239883899d787fa88348148254408de790d7297384b96ba73df0984893072dcb85d084885a6f9d582f835bb822f03d598ff838f13a99482f7f1a2e2298213e19496a693274d16acb179053ea53a8493f4d79557831fa551c7bab28db36871caa40083be237396bb8118c77d11f2762d990fb863094c13eaa6b2957b2181f7e4160e103f906a867d971e946209be748511e3407185ac18efb9c995c0189102ce174706f4a3b79468a1d614f5018ba7d8f02611b9086c0414865f113923c8260192e40416962d1209104178ed97a286e2a036730af90537dd099f815580cba4fc1917a480844b00f48879f83ca0aa9144943981618895214c07091565f3ce09cb071e24928271a5cd18a0047697c3f64a88f4804612d5a287f2ed273522507638986377b6079f7566a3cc242af55ba574c311a3ae185b84cea2e104668094b958127a906c902d85ec145c031d91e7057c23a59745014e16540137964c8118854314c6745124f8071324401055a58510c604ba87d103c89926a45d272728d6971ff53684b8967e97d7160591572628a1a20,
   [(0, 4139876520, 3419876520), (6888889, 5134987620, 3415987620), (9000000, 4123987650, 4312987650)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert19 : { r : Row // check r = true } := by
  have lo : side row19 0 = true := by decide +kernel
  have hi : side row19 1 = true := by decide +kernel
  refine ⟨row19, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group19 := [cert19.val]

private theorem group19_ok : group19.all check = true := by
  change (check cert19.val && true) = true
  rw [cert19.property]
  rfl

private def row20 : Row :=
  ⟨7, [0,1,3,5,6,7,8,9],
   choices [0,1,3,5,6,7,8,9] 7 0 584 0x700a938a19f92f270cc780da93730bda77f2965a2cf06d4071eb097e3da2503611398faa96fe675b647f545256aa47da84f80cde8cfc88df0c5b698a38a449cc3c20118a9bcb688e51e932521f6a6d1c003268e400cb4ed216aa75640f1c96f86ffa6ea783683fe2788c653f7a847ea44070807c9ba25c923b029d5377da81a342901c903c3c03d24ad20bba5d883b6e531c71cb73e034cb6ae2376a49f05f76704a5aab2f707f3371c001eb7a9c98743498735b55377b1e313c74b741a27a0275a606cf8983771b0ee79a5f323e13622d6b065b527f52c38f5c1d6c43fe57588c72503a6bd446016bda847e31d336681d9704d201862b712de880c2077e453c1a8260cb5d2c54cc4d026a5e949c156b211327c3093a72e28b5488aa64ec2f4a13b037da59ea347b562782f20cf201588cf436fa718a30fb9a2396df52666770013a2e53028b8fda444456c3411047ac6a123272742220b06d212ac83d487e3a94096b6b0fc20f7717687a22937b7d025b3a70a2954a8e033cd747c64d276374571281424da286884612385a940257aa2d22254c220151ba40048a2a3c0864bc5fe3878b87cc722b8d0b783a17322f3393f8122a31c3649457140d5152f369f4353c0ab25092451f9424785a0a3326b014536cbc8c6c2d3205480d3c7da458725c7b834a8b5c8ff2501c5ecc0cac0bab5114378470ba0c6a375a851b94837e78456854ca952a208a78f26f502ffa19af64984d836f7c6c519a42203840df2c82997450424dbc56344b94828a7d5385906be22d0372344f9f0ec091aa05128178727b748a57d33af83a122bcb270a7a4255c010a38ad8638085d2191b73a431aa7d5b74b31dfa26cf25cb1a4a43c29a924c5a397251527c189d73743a19e4140328602a007f301fc186320c42279272729ce2442f819a39ca65e656e367e434ba0732893c27b2454c3f623c1c1459090c091a9d0b8f037cd829c28c9c30586acb49e304c425e29cdf2aa219039b728d4a7e3c3592421f227b963b4ee3218677ae995c3e013f225e5493f205333e6a3ab97ca39aa9771c1ed40b591cd754ee4ab6117a69d032da71523160976b65360e5a5f8a3b5a935a2ddb3d38197875b4391023cc7c142b6a65426a093ab269d44fe2747a71726a1a8b1f7423528c72e8234a0de4742c61aa7d3b5efe7bca18a814eb94ba94e298f21c6a59da35320fdf432a978a38db16d4943272d4153a640a92023ef13afe92e3329a2fc22892707a032a67124e208b9a8bee2e321f37760b84be3da198c461f360bc18345b8a7acc7909020a09c2444a723a6ea42e1c4980346436cb65205060806c8b411c42791c2c638f32667a68608a1b44ba8ec8486f9580296496725638945a0b0391c26e5248880a2079d40d1a547a67ba35ea112a06d389e869724b984ca26c322d69568c900a652a3ca82f83269a540a2d928be294da5e739777153743d20d522c1b84eb42ba5432784278aa1cc286bb65d2369a9d225e221522855a3f4a659823ba3df2338c650f02d078298ac4201f511b58438f1c89826e624558875c8bdb2a9a68447eb685ab21d005823e5a1fe01bfb73b82730739a777a2ee43172310213fa15323b72864a4419468c803a312106b26f589c9c,
   choices [0,1,3,5,6,7,8,9] 7 1 586 0x34a8534f12543d4b51f0630c6d395a370d8f415d007d03e77351563166bc59bb36ca377d3caf77e73a8094d038098a996fed5a3c1aff18af5feb389009b385b45cfc5609733c677153a16b3301c89344263d0670179f7b8489295b7f94e82e131f4842588a6c04b14519132b46f999670fe140b770ef8a7416a5516764102c5831d888c918c104329a0347cf47db389827497a076be84e545831155737fc75598ac764d843917bba457938305d3744bf548070b08dc7278d902c54f8464c97633a0552b05b1f826193f89ccf2bc373e755a1159f703f5b28145849c18bf724e160ff527983f10dda71f013c07f938c5a9a702d495c7757823a3c0f88826799a909b85ad434b1107d70b9497160319d608559597153e184918c4f16c08e4989a7134b72fd05811c8753413dd912b852d93d57792f47912a19381f1ae8028f7d3828d15f810cff47aa70df36e998196c4d5d688ce74d2067d77fb73bb86e0f1b4f72c9550f13b539e9881f90b15458105f770132907a477ec094385ec7937406b91b3785a106d084ab648760f962b020782cc8885f4ec21f3397d82b443ad800274ed31ab86e4f77d76fa96b380ca14a5318d941172b912d511201353b84694d5110b507987d678b2f9161077985d70499287f066b3ba845927dc1554f63ef68594ad1744f11d88d5f1b29128911580e8278912dc554a85201012954475f2d83e942e9645837b9259081883e2892c06a6866df70f747805f3005d8810955c1565023c16b9803735a609c604d031b897ae73c1f18a9486767e934ab8338794306712f8826b940e0600f73a898e94a09980d67a81c986f687e9065b97fc76fb990977ab136c12dc93d2792f9381882b119887e814dc1333128f833db00c987893e6994f807725e276a801b5045d74507906795914d3069ef4d4b54e852682f2863a742ef9ba849af2d9c23099938140c1150157f10091d394c7c21a31b073fc95f106aff526b0fc78c7d014804d08d3030c00ad14a4904f9117148a16bf76ee93ca00e2945e831576d8f45f72773094852581039378f2040569815398309706b5d886869245846af07e79bd143214daf4992666f514f166911753b408b5b9a4f4af70a917ab95fe793b9285a5df90f1b7a585c2910f039211eb184db771f009b3b0726e8485811b364b95e9985d920c871d024d3696934012e784559851119ff152991c03aa74f1f8bd808a043618a6271df0a89452a39f967b94f495e7961616a998cf715074707012d108b505c06318ac101008ba92b372de04cff370c919084204c5f88608de151f92911570148a96da919704049901003a01f2b81012372249f04bf9c7153b39c4129c00b3228d97d070a703ff74e2157f12c79390f35e04b4174db6e7a24090d212a9406923031463147f32df166c9744940bf720992a289b96fb08b214da73a1f6c6060bf06a765bf9219977d850c83d856395009161073ff37517f801c476d795bb10da110811eea69c94ef843803021704834c852b212a777595db54ee74b528cd2511f4e3225516fc73d391bf81b32812801f83fa7839873d84e9787d7110984a27a717ca93f985ac9008b846715f079a724c741595f2771495a01124a986907a0687854271cf078495cf8,
   [(0, 4123567890, 2409876531), (7888889, 4135987620, 3415987620)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert20 : { r : Row // check r = true } := by
  have lo : side row20 0 = true := by decide +kernel
  have hi : side row20 1 = true := by decide +kernel
  refine ⟨row20, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group20 := [cert20.val]

private theorem group20_ok : group20.all check = true := by
  change (check cert20.val && true) = true
  rw [cert20.property]
  rfl

private def row21 : Row :=
  ⟨7, [0,2,3,5,6,7,8,9],
   choices [0,2,3,5,6,7,8,9] 7 0 569 0x554a50825c9e5bd359f24b2e0b66095886709bb37aea16e352ba315a0f4c3ff346a942730c311462920a4e3f0273194a379998b34074047a19a0446281d6170e707f9a311303302130a642b14d9a4ca2171a26b720d1046a7c723151166b5173874692a362f207ce95aa6ffe899a0e7184fe7b766f0a4def102381ba4c893de44e9b63c280113a22327e7f446e5a36325a0f784452d7890c9a0a55813c1a4062356107e91811779c99362c43431a2d368cb929f0579218d792d2129453eb42d238f71de2919696e17ade148f0cde50b011cb4adf34aa298e76bb417f7c3b779476f43c1c415717e134213bf609713ef34e2462616d1c1fb2177653137e032da23d4f63b227704d6352237ccb76a45d9e1da625939d4b9a141e79558b5a0b7b0a85d407cb6dbf2d835361914a977b6ca333f72f0b913b766283337f5c310b8aa48fac7ce3982b189a6fb137644ea217fb8fba0e0c8a5648a3706a68f33de973b466a45f7445b420bb12b6933b5b5908e368804afc46a66e417c59410a5b023a0247328b842d035ea4125399cc01119d3b2f1a024743168a790ae3153b13e368833b1167fe2cc4083e79b767627c1a8b4324e6624161a97bcc680389b24fa8394c14ea0dbb276671c26e2315f7589497c432931302084182c684b332fa34794d2646d84b5b86a33d7c1ad91af161cc623329ca770c8e7226917a5e532b07637f5f8564544a27c301939a3b16ee727e0da26a575cd6049a7c34329a675469fb0e6215f2250486f389090e826504435a964919bf5349907b009b17c959c215da76214e6b9d32453a19264614605c5c83998329fa3d8a3cfa18f37df38dc14bb1100a5dc6357b537a98610cca8feb7663125b1a3c070315fb646c84e39ca907fb001b56eb5591937b2a1973302a7a60642614532268b395d664961a3b7fca15641e9140235fba7023815a38ce5c6a03fc2f20861b2f8b00c9121b3b5a8bde21497494457086497b84136b49e91c6c38a6974c611b3d4256ab5bb18ffa6e642fcb36836ba1028e76b2899276231c8a6d2a6927710b972961913c961ad34a0b2bab521b80f4628b798a748c267404d466fa1ea921a31b4321ce18641b29704193ae1e41516911b95813998b9073271e84bb80eb2ac403732eda9b0386440a4151ca882b50094fc91a49916267e46ac332069989809a081b7f928f4b8144584913c151e158fb4a2998036b0e175c6de211a772aa7fec40a24cb6027965ba0a620f61677c3520004b7d9347928a81049138830d042a3c383832ca52630ad9436e33e92f4105f90d5b1c543ccf299955ba741c2ab32b4b8ce13fac227c5e5970f107f18bfc204e1d190e91552b57fc897e232b8a348459725a3471401a87040efb78934ba94ed31ba2091954320b7943fb82829ad49bca00197001958495f320da83d106f214b9676b4553204b877223894e5183cb3f7a4f635092857638694aba168a37fb29c180724d1e206447a96d490bd3285a0731751b10831d7b184f07a396315031917a903a2e7397335df299b230fa1c292e521d011ac3628391763c7b723a85926ce989e3220305847c8b9d6124aa92a22a42,
   choices [0,2,3,5,6,7,8,9] 7 1 567 0x36988fd7cb0379076a7914d7b00662a973f3f048db97ba9753844e084094bff33a02ba747df4d99760c748484e155a812106da563b8357001f505d921cf77551527865b6031459319544da305f15d889ad13eb832f320dd3c2028a8577888f326ac30b315cb4aa094ef40271d631de0412743804c5f0245410b1ad27a5f6ec753cf5bb090214bd155503d10202701707db76d8161e7689194594b987ebf91f07bc08c89377146400e148c177a117e6784b880b44c8d39f791d833a79027768f88c728df3877350118c56ba073e78c017dc7377905c063993917299830b24a7229f1441415ca505330ef27aa21996f6060af16903d8762af9a3f5cd7961806c11047209c94775f5361112c17248154a74ea75af735a18478229c7cd96ae75e878e0c548747b8676b60a77811024c6a00330737470a6f575096c70ff16317675b1f02045f41a17cd4230f72c1166b77ff680f9cd755c107e744f1583f816f4a10915f56df8a0059bf16e180104e473af0126711e016e7982f38302f4972471b69354969f83d079094051161170119034107b1254025e098f90a4119d884b76d1028410fe228ef67801bb065c849791f57972f1e6f66ab4cf766ef352716a702b08fd83f38657189bf30bf31e16bd835da581110581ce08e80346140e000a855795e3122885f58642982073d1f593f91272bcf14f73a6f086f542f7b3979d93a2869bf83470bef10bf63392c4f468f21006f5a0d4098b826df0e3856674a1f5e1765787a3037e822670e0817b92ff121d807a95f980ba7595f8391175f956f181901d9175926496fa01f082cf9081154f70a603a770ec872204cb87fe050914a7854518f3048e02e6049a02b27390073507e0a4fa881234f6f08071d495c1c458829e7865791674be9418773786b6850370b9f083915b70cd02ef56abf778970e4522c7b0f525f1fa84bb8376880b9909f466014ff02d1224c0c78536802b11d7f217039570441687f4b3f62a810912fb29689840f940868c469a8746f992986df3f276b1991708fe0107a0dd733ef10444da87b60430776bf585f86c03c070bb976b71f71465f71690aef2131005f00792c91404947674aa840f791102c79475063b16f47079f8117887490f7353f4f60386743499b694f7010cf97210d486ea8852f87d91579683864571890753f11a051dc133c10981b918ff07c5a511022b7783f7abf1ca13a188e1999275e604f818bcf82778b7f41d757d92e0706e38a3b9850766700aa907016a1871774f7250c1cea338c26a18d374efc30575ab08989727040e780406320148936895d6f404c07d74858480f7a4a384442882cc70aeb33e040b0078c4e6897693e778c877a89328f88897c010f103f891bf007f724d171878fe727a08dbf24a03a624b57935841b98fa92e1f34503ff71d6799bf50e4285029616d318e47013b0f30068154e85f171dd03c1a13af43d0767169d973c56d07350f45697de06c812cb76c116509626f5b193f2f972a42d951e01309142968e20f18036f04c228c094c116082201523475ef1589521912af5cf1562160512cb863f705890174705713512e7f,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert21 : { r : Row // check r = true } := by
  have lo : side row21 0 = true := by decide +kernel
  have hi : side row21 1 = true := by decide +kernel
  refine ⟨row21, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group21 := [cert21.val]

private theorem group21_ok : group21.all check = true := by
  change (check cert21.val && true) = true
  rw [cert21.property]
  rfl

private def row22 : Row :=
  ⟨7, [1,2,3,5,6,7,8,9],
   choices [1,2,3,5,6,7,8,9] 7 0 583 0x9ae5d02623a63ef718701e484f9053a8d268cdb3581273b38a62d2465c18ef26a2b8f260d8764b221ba2078380a86c3240397cb39137f87518f733e2f8a6d2b2f82051a1a2249a90d434179120b87af5b1c5dcc87fe278c6a0725c1527b07a27ee150bc30192e6446d21723016b78eb854e624f6aea600427d4121a4392836e1ae948c481f33f9a729e674313635c328a171a2400fb8cf615db7c6f616e346a8d4485af319a3c592ac20e5e6926000281466913094969b21d0448b762c9434a34ac060f71c9283b75be70f327c150f756aa0f27523f74565d347033497c28ef7cfb856b1f1469d393ea13fb0d7722d90287615c225a2003737b98336d8e049a0f726dd22949885a13d2529a1f7a79cb836242b6430f986656029357898b88525ac750af2d7306b20c1b2a9c6109412a888e23e96fc27c6b414c7d3e901b4a83263f4fca7c9240726aa75e5237ab28ba18f25cda50232f7387b28a823e0327ca04f105432fb14233125b719e24572833121f0aae10e33b346eba72ba31d6292945827f7247022b0732cb2bbb8d1c94cb0522505b926e32fe64634e1339fb808c333c65979773572179a4080f59a68ab24e0456b73a0243f78bec587e7a4a85ab94738c12005c871b488a126210142043780e27224b94918b5527424b8f8c7c09827294366cf27ea38cac83940e2a89fc931b54e302cc68d2223c62fb2e1f3ec794ee57511a731a6f2653949b2a2116a361336dc3756a35d259592a8944120a3f56fb66a6323305662f133ea248bf10b4628371936a43388a4839961f821c1f0a27ea0f83681b54fb26a6585b9af3120c186315ba7e4c0c0c951e5dee014f10f3123c4ca9132b0533710354a253de2b210a293ad45a937f07086b8a8a235b0e5b6c5330a351fb2f020e4a848a00a337638a6f574767639b5e2e4e3c1e133b68fb2f9615ac6ee91487815e3ed747494a7227729cc456837c492ffb0f9e3b7f49928c81782a4e347e3a1afb3c9b162b3bdc90f333af609f078f19f93e936d1e074b654b1ad207e36dcf86db013b42621e965874067670932b9190037b2751b404e9209701c317bb5354582943bc959e4a9b91678e6921ee53a286b19d1b6713917b4b3b34fa02de163f831991c370645e412fcb996c0cda394e706383a28e1957914e7329b29b3b395296fc93b31c115d52699b3a1b448b82d11b191b723a2e5c4e6f0b627c997f38227734449b1101592e70b49cb36db30d1613431684885472b3170b43da90c15fe268015b0b0ada03e3202b28a332b26b731d01198a027399cc57f97917710f39a4583992094efb1f6360cb21737e331022322122fb7a934f1a48122b0404a204610a0b3c6e87396e932d228e511b49891b4fb29973394a80bb3e879a894ba968c98c695e8a395b49fe4b32727b868339a61631160a61c35c4a4dd453c9205f95c39abe439b17eb7123829383738fc320fc8d1166fb46433e332df417c60e9450d453c32bab8701763b0d22275e476991034cf3633b783b2b5e94a71619784e19ca0e034b993b1268f35fac1579558b0a93431337a65c2b46930362675b92227383326325a9377b4d3363691ff338723b237aa44ad283cb222127d16a72409f46dc9bb151a21351,
   choices [1,2,3,5,6,7,8,9] 7 1 594 0x15ab21437d2861da5e80104a936c36c852845f975e60874f80f27bb17aaf1e9b391d1af73dfd04aa2717903b42ef1bf753ec5cd06ea4281856e505400f6f388d376122410a498aa0128c49bc8163835b904779a726d954389ca06b538fc73a0c315998c84fe849496fa0028573f05fad80b19258258f8f2719d7295a02c031df7e20969f4fc128545dbb87f16e874e792bff609f78638d203c285f5569334c0871904f1825bf926c1d7203f802a756c98219854f51a406ed824b520c15195f7f17c896585089311883d07ecf73143fb95f1f20b02f887a9c7c803dbb836f33bb06b89960386960088e946c0335781dd41894370f83a017405c8763ef9170602459278b7f77971e4390af7bc83beb8f7732e7276f9a5763476c897fbf819938378ed03d2f6ad801847bf0780c0e2f5df81b8d40e754d13a107440794f4ac0196807298b886f6f2e510cc83240222746202cc4740097db19c75dc998c702172d590b486e67920192af8efb12008a6f621409991dd81b605a11502112b53ce766586cf076d778bf92076720191079bf61614bef315b503720348c6f74b73501392f16593d7b8abf2e181a6f6b5f76d0431b153b7e3d435f80e789713d5364f48f989a4741e865f01a5b1380403705e048a35f843207796f751802436e030a47210857174b607950341c517f97c070a07284896c59778a1705788dc5436943186ddc54b8274825dc55f43e807a8f8a0474274f542af7119473c0297c470324d848d88e8f6a1f935062640f1f3e7878972cf7531f60f754445e088928848f72608ae087505a984b506e208bdb7a1257287e7b6aaf83471b4a01308c5792f44b484f0b3140147787b8054973e7466082a30b771ff7927989ff77f0514070789cb719570f0f1d274fa712a72d9f61f494ef1c4f55cf7cec92a0264c97f37aa8313f3f4860902e1c5d781e788da801e27369258318007fef01177417809435172bdf2a10813b366b368f0b5728f78fd0238f14930cbc67bf57ef27b763d0923891e0475572a43db1167779434c2f53cf745727c918f07ba32de762db953421ff57af5ee70fef01c1764008af74a7267822bb05d965d3522c470873ff12df83e087af444f4c6791f747af211367380ab101740e724a6f4ce122e795b03f8804005471011173ef62614a9f4c5745d89baf69672f34024880d01be13fe73e9015986729782f7baf81194aff72ff3a2f34b8964794cc2e796ca095705a432d3b976f965f7cb038f08e3048c70fa145707daf78d46dd70d0b2b0f33d829f14d5074e926af40e830286710078076a082c72be748df73083d0488136ef804a036b049a74b1059129a5890a918114bc71bec6a2f40a04eb888eb183f1090583c36e703bb6cb875675c4f1b2b80108bc79bb8634f668816070958364992e19a5347d91e287a787e6735183074165b292034671d1178a85faf57eb4609236b4dd24fcf620f7c3f727756488e0f808723d72484899001ff3cf89018838b28a852f83c105b712c3f16915890574133f77e5782a89bc03be81709575101076fa71f28888f8bb72a709447758001c82ce7486853474f6f75df0db744fc0527688f91bf6897791f0dbb5f334ae1450f92c711d8886897a76d9167887e5337d7901c96278fb770283a9f0a6795176409,
   [(8222222, 5028976431, 5218976430)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert22 : { r : Row // check r = true } := by
  have lo : side row22 0 = true := by decide +kernel
  have hi : side row22 1 = true := by decide +kernel
  refine ⟨row22, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group22 := [cert22.val]

private theorem group22_ok : group22.all check = true := by
  change (check cert22.val && true) = true
  rw [cert22.property]
  rfl

private def row23 : Row :=
  ⟨7, [0,1,4,5,6,7,8,9],
   choices [0,1,4,5,6,7,8,9] 7 0 605 0x59ef21aa069709446722736a2b909c462736015a74271f534d2499f8478a06475eaf700772c17c833d9389b249035410676c7f87829772b638128c6f87df2bc633e4004a853361a38c1393544368576275b24a8b646b25b318819503946333105ae319471f631899874b51c310e90813136f61f2686c9a0b9b8c6e224b9e37971bb2110b1d965cec33fa64e02a2b70723a0319075ea07e0a6ef6368a55fa836729f1034f54f9098e38dc82810bdf2b6a421f8f8b47ca680e80d63a72801a9c378948857c656782522f0a04ca6fc040b791c622e701b613a24283254e51fa287e693b272074337e3b879f5066959a39f101225f3b0e8a53365efe5f07043e092b8983250b256440d247e76ada35f410b18ff265aa64bb3c46016e2f135f9e739c244a474a59d20152153b067934789c4855f602501bbb517a992a2bea278a46e375875e51485086ea982340b82a4a6dea90e3168e03a78fce7ee067f313f0775f8c028a521748345449b01cea5a228f037ef622df714883f006887b2e29cb79734bef07a250e226c877023a3060d7377a5732778655aa42b4979a7cd7910802ea89c27a472967859221df2646530a2f8b5dd37d5932e21d879d625fd094bb3d8a17b30f7328047ac2898f7bef3eec05464ef22fd373930ffa11d22d228b073dd37c4a0a7a91202c5b12cc88034702141a3fdc8c20699795e38ce899b446b389d26132577a4b267c93120c72f85dab55bb0c121ca83f606b487b3b977b46f305524d2329b71732637b5c2272190f37293f49200cfa38fa5cc01e8a3bd83adb187a551a854a837867b9010a5fc271b352ba369219726663239892e7291f27e30e4f58b27b62941a9a1a8923633c6c731bb97ba883a2822b39638a2a5cdc586a31da45da571b33c8584a8e4b97d3662334da6ba22f3b4bfa147c878b681f7a33332091632ceb969f0e910b3a39f760735813685f09aa376a10394a1b9bb2958b1f020693423754ff9492670934f270837c6e678b108a6baf305a19df556897321bfa4253385a541b864a963a45573b3219504fd09aa22c7a500392021683317b766a49600c8f6ddf4aa9900306af45bb8cb141128fe44c5021120f7805b2985a1ad2077298c37a3732d2164a6bce083a858146d73e710a0b1ba2787f77e075bb1adc8ece5d829a606a0f4c5a6f446ef22b722c3a5c80328f2bda493b747689b18212258a725f44a74d0209ba5aba5fb34afa704c10325e7f9d0f490a12b81fa91c49993637e263c260235baa56ca18af9c43655b67af166b538a2ba30d822ef23def97df6e5f22aa3a9f210a8a7f622a43c6242326db2c333d6b7cd4737a41fa60cb9a670cca0e1a3ca289e268db1b2267e898f273e3398b8a9a76c16f9a6500483398be12a00fe04da3192333d691a055ea2aeb9b9a8489893b7bd244675ee87050752304cf8a011fe4089a0aff5cb32f399a33868b50d7818b5b3b57d24c620e4b72e716f11ebf5a7039a282b3050a04ea98a364091c824f4f155a2b520c6f06536dfb93bb94ba827a2972775b8c8b45bf02da1aef73e998b77d1f53937cab232b692920fa5a0a1e8f023b0052556190f6121e1121781292826b90929306aa22cb1ebb1da39569041b4c9f803a7aa23a908737795a7fe94e8274c2563188cb96ba34970a23467819a26c131af0412b24539d5e3669850a6f882eb3,
   choices [0,1,4,5,6,7,8,9] 7 1 572 0xbf834e53ee853c98c496181906907e15e472c38770906946ec818f53f406ddc747f52c0636d25f12e3b5341624a803f4f4f724290751eb812218b776ca82f97666929311cbc8f318f4f505169690e0c99bf04b97adb7929950b7bf07dc3821039cf0c71653706e398df849119606c9d72bf7caf7601517056b1037f04428df014892924355f10b96f1091277931573b18a05cf048483c6c82146fcc15aa8c7164711ba822176cea172725d93f9859213a69348991e31d6f98f1734102d848f000432cab9a9831421f4f614b8bba8d27226498789a081709107f626040d18f5825693edd14d910b89a802ce8651b30c950d7893024517b61584867a070e7712724db5f941b673348409f7514206a98dd955196122d337d7b00e8727a5d380d1900ff05386ac043372289154230a208574d0148e721f846a73e79655802c8815c1fa85fdb92983cf419aa2cda51d97ba34dff705f495908b8089f98101fd93c6013a1368243e83d516f409258691279c95f492c9b34613af952714787628855211f4a616851835ac90d389c98432c360a7d2159608b1005b098b919817f0770507ff840b18537668f9ca89a3f26c79218514175e1354a87397f19998062b862794b4132e907f731c0724f030f1c5b43a833f8197973b89270589056d771191a9b4e8f8c295b41233f1e880ee8390984182be11c6139875ec85b024ab1204f54b06788167941ea4578829110d901873a332f5228a9197f67d8898076da3e296ea18ab131694f1a52d91141639052680f8143c87d877c806eb106c06b5737b086d06cd856cf27696dc97b5004819c8100f223ff49df3f2146906d1934e015808cb197790148528f632806ca04d30b419767276b915111a88393312179e82fb81d8a41888f919a1f62ef04e11069098295795bb92ec0882312101f000665147f23915610398b6d6108f4648f9b2b6840146187739b9916280c2837fb9baf19e11e400ea1719738e14c608bd935081b406de81fa490232cbf25e95fc057f2716800e196e8158c03808db7109900cf269947284b6a42d8465f492b4ed87a310f61507a6dc725d000b15391695191d139b11d080a5018175b3876d15cbf5438948a4edf8be847e78cf36faf7dd900df18b1767157903e5f2a2923af199283404e3a06e716d849212cd884478da178f82ae007100c9032f480e870a88b7168c000cb5549618847c846597289863060784b818b3c0ab836fc82696ca97ad89d3f8f28986921002af16a00409131f8018f5e98955973b178a18d300f00841994db2d3f8b195ca83719550a959c6728571f3637161c4c69902866e17fcf99a02c0083b249d189f16ed842516a91369987915f61529f20c8304f03581a321a69241f8877355081808eef96a081f98af1837268190b0f0fbf12d93c7906ec73594dd106b188e98a48251f8d287df11eb5095840e16c90347b17608990286891385d2128d84c10135818f23c707d3465714f6964e34d8152cf47013dd87c4184e988103e503a881151506720384e0823e97a711abf55a3695b3ea077e838c01d310d3a0850979952812dc7556913b125fb4c397ae8529a1f821238347962a0,
   [(0, 3029876541, 2309876541), (1, 3129876540, 2319876540), (10, 4125678930, 2409876531), (100, 4125678390, 2409876351), (1000, 4125673890, 2409873651), (10000, 4125637890, 2409837651), (100000, 4125367890, 2409387651), (1000000, 2039487651, 2403987651), (7888889, 3041567892, 2314098765), (7888890, 4231987650, 3421987650), (7888899, 4132987650, 3412987650), (7888989, 4136987520, 3416987520), (7889889, 4137986520, 3417986520), (7898889, 4138976520, 3418976520), (7988889, 4139876520, 3419876520), (8888889, 4139876520, 3419876520), (9788889, 4138976520, 3418976520)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert23 : { r : Row // check r = true } := by
  have lo : side row23 0 = true := by decide +kernel
  have hi : side row23 1 = true := by decide +kernel
  refine ⟨row23, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group23 := [cert23.val]

private theorem group23_ok : group23.all check = true := by
  change (check cert23.val && true) = true
  rw [cert23.property]
  rfl

private def row24 : Row :=
  ⟨7, [0,2,4,5,6,7,8,9],
   choices [0,2,4,5,6,7,8,9] 7 0 592 0x29b485b0a8b66c64ed1675e5b81863f648e792f2978803c1eb62e761d5414b44de7750289272fc44896368192d793c300b116fa1e9f3a9c67de08465c7618db258b33943d24811a911a47671ad42723013a351a1f1a72375b3197521b4a9668000b4c41554a9cd360cb8f9489c9699f1927932c95e3689860d636f3527c83f42c6282405b5a333e3fd20b61335c31098de03c5899678b9b86ee7e5c84b8666c70d44a20607e2252639a246f74fb8b02382072cc3594411c22e7624236871f237026850917d148a94ef6379222f256f209e6919c83ab4aeb505732872ad35ce363820b9390e461e29b520cd2011378894ac20744865c88c237ec51227ae41f2c4a2472f7406a19546c024a2954e1065794537bce1cca440b4e6330da44ec94fc98b1189a1b43258432b63664801c151228df7901872c5a23943f23a27dac997a674a4ce801538f7479d41b86165996fa2d21531464724c9c8f1b72ca57122bac332b13cb0d2b511b78c104fb09731f593a2a7efe386855ec20072da1155a1ab37dc2110b3aa77ef0877092b13caa56aa074f9693053b8142757266ba37214f2b9ca98b333481737833d22133141336c26b61472c2b8159740312978e907b07422e2906036d3f631101ba66993f111d7b55974089820654ca419e678a17db1dd476333f1414a40fca75f34112385454db7012077b232365710fe47a4c0a442612508a7c322eff7a496d89711a71d46d225a1b2f123e6242c19a232d3b73f800903a67560a3ec264ca2b3b3dba568a311a404b46a364807021802e70b21b81602661be8dda25e130ea014254fa8edb115197ec31cf0d5108c691723f2f49d985817ec466588abc873a588433736c619d3a1b373b438bfe0af45878585277ba06eb155c954114220629586198ab9132473f46825f5b3adc99147e92856131aa0e080cbc2f824ef26eca45d101111eb0746a27a3558a4ff189516ab17edf55014cc94cf4532b9ada6eb1898c0d1b42cc62ab1249839b804159c33972506291d2740242fa960a287072424e681f6171595b4a9ab40cda3e3c143280927b690ea167eb03331a43586715cf26da17646dfa0602207a6732320775e33141306b356112438fd42a4c3f9706a982fb10da3b5a937a5c7446163e4c7a9a21c416c288a20fe14de263da99d264dc09bb102a946104eb2dd37bf16122744a677160499144089c49836e09444129476a3a704c98191c4b33eb0be43a9b3fec687f7d0a48a47c8c5b295d09934a1cb071d272662aa10e1083081279986b255a5dd8436a996a42a41a493d420a695f0e5c338f81709078b282bb0f7a20935bd90cb26f833d8c0fc34c7b1a9307aa219b3c5100af5c543d2a8ad6968193d26e31683467593c9a8d39700284e2640a15b49c2b3b515b7904914bd67282184749bb17495abf91b16b6a82546f938bca68a986e4267c6b747a984c3c5399006a4e161b1338d72d4212a22f73006360244c215f2412f61c3948032efc361247b19d22228971fc06d058711dd23bc141221cb95e616bfc46594dd931bc5142085030c14a716f6429ac41c2491474516f3255997b5173b405f223b83d5809661f9150315821081c404196293a8970e18c518c5a644915411d92607a188917c17ef957ca2e41927277948862,
   choices [0,2,4,5,6,7,8,9] 7 1 597 0x336a84a78dba96470cb27f0173f7562f79e27acb43df376c8f800a176ec107d30608486031608a2f505092775b3925078f614bc81c4355e497d816821a836b50697b84ad069f8027064a4f8809ef8c4b2d8f7f58285888e8268f24df57c75d5838797110146b811b459f4ceb309f41bf0e3023496ff773183332995f157f1c3309ea2af0824550286f9c744f3d72840952f38ee775a753db8a3a3eb00fd862d04f050d105ce252c0066a378f33aa593872df12b8281b5af34e7702db5cb716bb31e918f839b965798857864047890d897273468305d93cd3695026052b43919f86300a580fe93c3a54b85fd798b02908049a73d76f9837d073bb604f047944a02c7f06302fe80b9151802e9f12272b9061df8698737083701eb27bf87243732b877290c1548f421900a149a9042a1d4f9ab58a515d295e4765df866712e88ad24cd0332792918baf34b329eb7dd06d10254f892714101abf0240798761719cb85e695caf37881f1f017014f84a7f397f3f9f315812f8249f3d48060052f7309898ef016068c25c30114843bf14a710f8763856af16503de136f85f9998584810874f99876f47248827a86abf6c389c7f8a40463719f181874849485f44bf4c0f400f35ef292097b00e8f1ccf4dd26e241500775f7aaf5e9990bf66c07c2296a88bd850e023c179a7109f2877142827c065af23184da38eb157ab310f6a3783b052d2039a7d34200853f0236f64b9958f55f909c05a5045598789031219676b183f908f2f1e484af048500283294808c872d821a025f3527846e9869703c06a2841a869c74969216a03f91879678883c780d906b00ea02f40812b6f6f357991071a31217b3aff225f0108815776801ac100e09d4b20998383001273d36a5880fb6c278ac88f47595f5cb96649255a5ccf40cf1c6f78b34b11851065674f98785f2d2f558701d73b19112717216c1825f85ef219792eea83a7451973415faf5adf58937728622f03f79a48835973218ce735700ec7475840d19d2b1bd0473f7b8f5f392e676e3f7e5954a75c61413b34f1692a0a8145d1813711f3530871418f006548914f1f4f247f3d1351a09b7952a9816b8d1a471a98231b4f51422d393d8a56c934f884df087863486cf8815946af9a07290004782ff742295d10447f12d772b7750f4f3045e7029988190a20969051c1074f4c9782a824e93f192142689f758b5e412ca8652f8be96e0812b720a188d8940807bb46d73c4000ea1eaa0fc735d73e3f11724f740e679cfb80d73d2f479f77a732e071c7750920618e776c0906e372e34d00887f10cf67579c43099b831f7fc929a1814908d116db1baa273f1de2650849d754d1460b6d5722470cdb32984421031a787141a40b480e1f221339a9378174cf27b34f772cc17079824f4cc175970221436128d907712368706f7a5311b98f2b8e3a607f158019bf71330de9120c2c117473774141a1550180199a5958c14a9463971d7718932c9b556800088731664f660f04b907ec8e21397702f78c9185d915e812871b90605b7b2f608f6200070932f006af00507d0f3a095e805b9010684f0c01b88fc10c115790380904ea4ae966c12e19139150d47fe916295f0907f98b2146a113b84ba793bb7431643746395c514e218a209cd08831690495e953f169d93af8,
   [(8888889, 3129876540, 2319876540), (9888889, 5134987620, 9418765320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert24 : { r : Row // check r = true } := by
  have lo : side row24 0 = true := by decide +kernel
  have hi : side row24 1 = true := by decide +kernel
  refine ⟨row24, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group24 := [cert24.val]

private theorem group24_ok : group24.all check = true := by
  change (check cert24.val && true) = true
  rw [cert24.property]
  rfl

private def row25 : Row :=
  ⟨7, [1,2,4,5,6,7,8,9],
   choices [1,2,4,5,6,7,8,9] 7 0 561 0x1da470e2372b918990d60f197bb612266ee01fc35ac28b7223ec02d66cd676bb57b33ce16dea9bbb467330d38f7f44468193364e79b146bf92c08ce275c3501a3daf674b8861583333464221513254fb3e2e41193d0b828b42f9721366199c19973b13b132011a1c28813b7404236bfb8aac169f24f9679a4c978e8c2f9965847c7c955b3f971a3e4bf1114c74ac7aa44c0c764462d18ea25b0b5512893f83eb8daf84c440296d3a713b003989730c4c1ae294114ddc189392b0615904c626bb20921e5f4ff25a4e1e9b7b9c9c9436ae4a13194e904c1032593c069c19a254893ac997cb815683d42b8c1553751280563f63437e4df04b0378ce27ab133b66ef05eb344330d1392650536a021beb99bb7483526263cb399c04e730c44da617434a596ea73b2980145cfb719b484234b16abb0c433f43629a014a3609574380695cb47ee1387a9186233948dc95e107446f8c09d3667e029321cc569a35cc9cec6b834bf9842a459b5b9b2e4b88a6891e136a6ce34174022b3e2b11c18cdb1aab417c48c298cc6489478440648f3c2a5c81c37e89614c8eec64690ae401338a9c99147fcb3e5996eb3d7c1ceb1b998264920163937233303a58299a9b28d482f3754367d9306b184b9b0777494b184f9e71b30132940320228fd6169b88aa473c92bb216c2a623c28323398ab643b650304720e7b4b8a59237cc17fd8349a0a4385b25a416fe32afb9482424053147911131623119a6387490f5377538613901a8c1a257689a24f337d638f418fb3178a25ee8be92d936b6469e2397b56733e0126038e5e6ee96b0363437c9c5e4244a3436945a944c123ea658e985b329b636e4bd42df452b245f22b8944e210b044aa41b2372253892b3e12b4384932821efa47cc63814f9961ec9ae13e7b4ab99be3521141ab4ddb4e217fbe21737b531a7a782382740c5b800227d191e38a3b0533113356146c5c70bb45ab16da1088071c771a89e4361309c6017a5e4c1ff38a264191657b35bb463b78ab82ae0d1368bb7b0b1ffb738197c12a50795315e31171476c55ab2f33533a3c0a159111f13e135ed67699284b623e4dfb733b3cb385611f59350451c21b710501461289b80eb2172a49f132fb708a553a369171ae7eab539c72b3606b18b4971716b2592b95b061e260c1296b0f13964c5c834ef35e361cc986b9320a7e867f7c799a694380ab40de327366ab78790de42bc707a9445390135f319301416144d338e174de777b6cbb10e126ab1e7a27914ea42c893123207b6053650c03db358f96124e5976f31c13158b04a40ceb716b6ace93fb0b731a0e255470696a51969b88e99b23684169cb5473886471cb0213228b741b102610f4424c8b300cc994d926293a93376b806668f4186354bb85c1082419842461845b6bd11c632689240e091b5fac315366224263576b02b98cd10934005300190e22861f2c03940105794523196a558366e33ff30c0382e370f920ec4fe98c2602eb55f4357214cb1703114377db29d99aab2eb91e3e0b913a319d031a012dab52c991980121427e4d7b43096ab3086657e3,
   choices [1,2,4,5,6,7,8,9] 7 1 586 0x2e1296e8080707604d8a93580c0f0b0f22e427bb41207761742a4c9417ad6fb07a5713af7a3f78aa361f202226789b682a9089978c173a1f0d5b845755dc5daf27fd4bbc86da861a56115adc004c610321d91fc140875077999f684763c186f11af7868730503e7129d165f720ca28c28817105045d81c7043101a1a2c6c8d208d3b72ef5b0937aa632f6bef3b047ca04d41740f3cd78fb03057296261721f5a6b2f87ca33b202585d67654905f351007297935082377ac7321b9264642c51341cc48b48456b020d8cf244a293c03da844282f0830295bff76bc0b3971276aeb0bc77c72717039e91eb93302613955371a704a0f37355a9369513e97310f40c2909996ca5a348c97800f528a73d75127095b48698d1f60a019d03a9f45224fb741e01c20441969ef892d45f735df1fc74ee86c876a598a284af879c736415e524a70024f7f4777598fff4b7f83751a4393bc5d35686142ef41af65405ef8938736a78e283dbf3a2173ef52a121f05bbf03992adf858861171137914f7ef7115085f4140f42b8204b1ce824212a07117f254f67df99f9516c96ef67f00dd28bef9b7944bf845f9b7791c1491f0b626aa037217709781745171307152b91b82a8094b494c29ad723d73bf9612f82c78bb8090b4cdf5a0f3ab7746055e986b13a097b9f1faf3d4988903d67322797f103cf46ff835462470def979a5b494c572d3f2de8296701f9408b4de73f1f6261031f831f115433ff6c5747998bd79217822771526b1f846c2abf5b5704800dba42290e8168f7309f1a6a23216cf154a80668989f5f8f0ad98a7854913b2f0439550b69e73488182b5d312760655f0cc8362891594caf426f3b8f954f8fcf5e3701f7303f0ca4464c777c85979b4f99a9723f22af31677be760910eb978d1566f75c7812f1cac21af46216c694887738f7a50319086817a9f759801f0607966d0463f376415d106ef7f1896301dcf758707813d97227f22c04c7086e17aa985171c347ca4642f41199cb2272975c1543988d14acf1eba32113a8a967c93a474873f7f74b7143a9d603bf18479244286a129a72a2f31e72c321268814f679928095f400fdf166075af3dd9266f6af11734011f8eef60391308454f706f71099408115f6e1976618f527e115cda7e5f7ecf1a682f800d8864af9cbf71378d3071e48a62377f967879012f315429637f301129c1563108af8ff7110969039a37100d21c31451929f1bd420345c5f74df9888955f3a185bc002e81f5f4c876b00444180077d977dc11a037cd9241762a9499592a180317ab90791136911a99c3f456f35910a0076771729041081d942df7093996f48a155505259415f0e2f16ef04e2337f7f37591f4f47760f593819c0899f06e71bc1832f73016d6190a846077dd0352f65817c195eff97c9242f51d8167232ef85e073a964a28e5139918b1f1e1227ac3127822915a164202d8977bf6c0f0e375a5c2dd11a5f75d952bf79f90d9f0ce014a88f9f48ef976f4c819c495b2013b56b976e010c1759891499002920a14f59342092073d8796cf3c994731453131d09cb026391ef9767c3859800965cc8c991180007775a88147532993614e398f8f1c4142995ea70a89735152d72ae18ff11e52510f,
   [(8111111, 5298764310429786531032968754108629754310268975431086495732100000000000846975321073698542100000000000, 2598764310249786531023968754106829754310683975421097368542100000000000856974321074698532100000000000), (8811111, 4029786531, 4219786530), (8888889, 1392567840, 1409876532)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert25 : { r : Row // check r = true } := by
  have lo : side row25 0 = true := by decide +kernel
  have hi : side row25 1 = true := by decide +kernel
  refine ⟨row25, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group25 := [cert25.val]

private theorem group25_ok : group25.all check = true := by
  change (check cert25.val && true) = true
  rw [cert25.property]
  rfl

private def row26 : Row :=
  ⟨7, [0,3,4,5,6,7,8,9],
   choices [0,3,4,5,6,7,8,9] 7 0 574 0x9553141102846d4c01e9223b08ac268a65c083b205b106b80502243f4b6106927a0172e65ffc88c13aa1841f300913f3895607c9735318ca661a64670c7b3fa9231b04118f91588e0ee77afb14417337081a7b0918aa32f179f9903c622b56e20e198732740255517313685085ac47c110533d1b326a40d42ed63eb11d4c6b5235133faa2f92509f13c30c01422e14c2993b8f23502910fe51c370d24b6915c11c5b6f7e53691c4026cc453983bb450751bb44e950c02a3286eb930e3d59432172d15e4290ec35f21c4a7d6c1283417244f384ab360e97f496a924d283d80ab26cc8931f56699d460dc3203f6c420909181a48c3679360d73fa191a11ed373f74de302a2179b913f1d9382cb901665920a4c7c110973542982631aa039fa3589517177c96ec10f78753995ef4d095ec113c90a72635c1ab373f17bfb24d078db48d27679725937ca27bb6fa3318a6aca3811526b693210623141946a4f4b5c8a769254921a4a617832076a5a7edb1bd323ab2d4f8bdb0c990d4b85d04a6395e12838066372aa74da88d70082333237b354ea31d198d9152749710f53438683ca74e37b5b4d9312bb204a8d779a1e59aa8eb08fc1999b54d27ef14a4b51ab916f9328750f850939390a074c324f6311e89529966b50126979379a26ef517c94c130c3378b575976424d4a85c1917a3b1248427ccf46168a98022e02ea853a53b101273d19419f7cfb11428ea864726a3900324a4279e39c8381c198e704eb65ba968b616b1651991b709a1b72744102f2316b577253bf232144937aa98d972c1e4db832612691131997f70eca629e91b21e69991e77b93c9a39210ef7972106ca2e43130166b16f222deb251b0d71986a75ac1be363c904784e27757c7079605f6973831c30b90aaf5ff882e261e1156991892483071b4ae4945700c20c1023549c596d0908bb325a6657804944ba40093f392d2267813c023aba7f0b9bc30d5b09b383c840a166d22aa9840a777146984cec7051626124e70b3265ef31198ee368ab43e976dc12aa3e9a7c874e423fd989c2814851db526e19bb1b700feb188a015b111a81f155b3755315f90c4197261ddf9aa391db3a89539f4cca94ab07f877513b8a60777b4b816a19967a2994294919629220e28299847958f39511234c31eb6a7205d993b10f1382724c1a034b3b714e928d19397f866b953a67596cd97a918cf90bee1e7f1019905b728e845951f72872225a1e4b2f623cf24f666c9041da6f616fab27918c194df24c2271c1458a3a6992e18aaf1a2a373314315679520128a12927073217411b81674207771f824f5a1a9a49ce2182887b3f410b6b84a1379353e28c099c729c4460ee315e8ef8743164f926e971d797d11c7a21aa2b68250c435173019207112a010a155921422d0c01f11db27ca4555a5d4a01c368ba1613701a30a8855436c96ba16ada505935d277a9354f9b4154191fd23de107e211e24c0f7372843286302e89934a40006399303780a256a20cca12fa22525a5b65696ec98e6066f01ca32d7254714ce296db729197bb8583179293d106c835e86a2132a14f0105c96e3255728f1932b106b90d322a643092861a,
   choices [0,3,4,5,6,7,8,9] 7 1 607 0x248561101cc002ac34ef21372d7f64fd3343879894c90cfb7387871092d27ca35e7c7f8729b954b25bf794171ddf3b3f4c23585384ca08d0193c89973ab1060c870403a1977448c2713f666c0942029355cf08db6b9f21f80c684aa74e3b077d111842da8768016f1360345381ba5d4f46993f176bb89cea66f33f5233228c30068c51f896ab73ef28889299275356ec60580c017eb3723a177a772c898273580f346ff0495f677c1bb27223856c432783284697244d31a8932340a97bf73b0c382f05333ba79b5032724dc71aab9a24879d1a1b53479a473b542c185bdf09eb481f78c21ea73c7710d31faa815863d020a04ed88dff2b485650674218c171b04c2730d285ba52f45557073b4d7188704d5b47af42085e118bac32ef8f502a9836c2101a32c4582707bf45807f909c9f305099ac73d099982f389a8854f7298f91f736603c8789cb6a6841786ad06da070308ec069886a07507f26770af81c9753a81a4b0c4f4ee35ce899a0392a05681c2064202dcf9bc057e8019431d878080470442b5fc835a307605b7b1ef72f221332026a8218349b90285b2333e0817a7200693b41a78e8046b84b3c02e8908f341a1cd01fbb8cf026602fb095380ce80302045343722b503ba2793c374896008624179b949393ad04d370f35d00489872ff4b7892fc25a0531a368b894f516a647140f0950316624f0099000e100160115b5def6cf82e504d8050f80fa35077381b0d241b1b57a81b6f777a85985b9c1bdc96af8ed074ea17bb65b06f18403278d057df45e3741802244a90223893586a4c5b086ec8372863e964602da30da79bb841c088e0840b1b012cc7195803ab6b5b75124cdf7ad71efa4e4b154099a8595c75818340184f5af86ba92a4c4fe70f0f22f752a174c021b015f8525a9cf817e299b05da23e187cc00b6f0b8f516d68e434c0551a405045a28c50929277d884706c4345f886a03e78965033b046822ea0673258c03f8832c009a164cb3efc02630a4f4ef099fa3eb2569091b830177c582d939c020f18040a7d3826b2659f364f6760733a80387a580727480b45ca34aa1bd775d043c30279724751287b5c6bea439817bf9d6c99e47658637a81e75a68135b058a79bf192b4c6466480bff5ca02b703d57610a577893e037683cab0627699779fb43185b783db13bfa0e6a44c278028c9981408fcf9b3f7fcf35ba0bd8810727a000a78a58334f0b00469b401846425b185a5012393b584719060b91774ed033cc857824a02f7f72c09919833f451897bf58d73c4076bf7cb174119ab07b6851717ca706a80299609f24b856288e083d3a311059af70e066d03900037b13a4253f7e2c56f01bc70270945f69e017e892e250435b4784592ae8099726303aec84e930e7004109803b2a082f89306b0292184f4f71886da1621865d02aa85383286730f0205037fa44d08bcb2554423b27bb1d202f63692920c36f30192a1882110f532120e268e738b059509d005a77314b6a2a2b385c641aa108088e2048678c782af84db826d00fbb90206af0309b68b790b757804e789bd07df338582a78643f002f77ff1568091833501e7700b165527d7848b2741a045980b30be8092223a071d19d4877801bec513764e052a74c933d025dd858502d18240188e251a783aa77102ef0573f7998196a435a24c358304b020a39760014d2,
   [(888889, 6134789520, 5413987620), (6646666, 6573948210, 5948763210), (6777778, 2134098765, 2413098765), (7777778, 2149876530, 1429876530), (7988889, 2035467891, 2310987654), (8677778, 2148976530, 1428976530), (8888889, 2034567891, 2310987654), (8888890, 2139876540, 1329876540), (8888898, 3029876541, 2309876541), (8888899, 3129876540, 2319876540), (8888989, 3129876450, 2319876450), (8889889, 3129874650, 6319875420), (8898889, 3129847650, 7319865420), (8988889, 3129487650, 8319765420), (9888889, 3124987650, 9318765420), (9888890, 2143987650, 1423987650), (9888899, 2054987631, 2413987650), (9888989, 6135987420, 9418765320), (9889889, 7135896420, 9418763520), (9898889, 7135869420, 9418736520), (9988889, 7135689420, 9418376520)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert26 : { r : Row // check r = true } := by
  have lo : side row26 0 = true := by decide +kernel
  have hi : side row26 1 = true := by decide +kernel
  refine ⟨row26, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group26 := [cert26.val]

private theorem group26_ok : group26.all check = true := by
  change (check cert26.val && true) = true
  rw [cert26.property]
  rfl

private def row27 : Row :=
  ⟨7, [1,3,4,5,6,7,8,9],
   choices [1,3,4,5,6,7,8,9] 7 0 573 0x9924ecb88d71147326a69f494c366e674aa859f89ba94a4737960b281f3176b1f7350ea9b9a78077dea6c8a1f2b3d37664e1e9b0a9728ee6cb96a8439a185267fb12a234f61727e3f1823cf4270965759aa6f1b15b3868a9ae932fa6f726baa1efe1c5425d1420286127809529a2d932071214f78b1747c624350714bbc0c82517f4ae461c971d25c4319396fba35909ba28a9c77501906469b8bfe2ce72c5233237d434ee1274e0810731b56e42066016c331b07d996eb049116e94ce90f648587632264817051313901fb45bf148a0ad2480b7eca24340f59621145524c990efa3f7125729ccc76c211b39af91763638c288364b163b15dd11ff91e7a10bb6dce014742ea5214166b36493f6b88c6079388f13e523bc233e23cf3559c4d1a08011f760f1a386999dc111c700a4479203b347c4ec362642c3265a36dab967c713e5b930ea176214f191b9208fb005936de59ab82e3736c3de4897913336c2470113af4540258046d1191f95c03409a5db2151169a920697b61366476f343b394a23ec140325ff63d199b61060b1649584c819b4b82453b64794fd30d6c2dc2953126333cfe523f7af7748b96620c5106cc5af220f12eea933a5ce733c94d6a36946e0979b15dd9895e25f1254a8b5906c97ccf82c10aac91aa097916ba262430b14bb46ac366a137937af41b737c1f44498c5385be49f247eb15f25a5799b024d1528b8cfc31327f8153023dcb1b2a6bbb51a14651442a9902374a831437235ccc8ffa79ea47aa267c1c21719b512a13f39c924b29091b34141a8b09ec178a5e4e75c9783926c1915b03da0b5c6853520c05c15cd22c1e8aec17097e6476c937a162d9196135221de236ac8a69767f952a2d66808c7d1229a428dc1e542d029a26279365546e811b4f474240e9756c5f923da348e8675835627754604717d9012207fa2b630a7a80e9841b3e1197b624f1168b4cba400f9a64285a8e897fec72330c0b00a3874229c91a734f6350f47a1a99517b5468620fa33fd1353919dc73ee316791b99bdb862c57ec902a8eee82f210ab30cb023a448b510b97d4289963e369cc53328e31881c7971019c062b6ac1523a83f462221a943f0139846cb157cb3c539a3c51da981b6f2f18e936bb4231017a71ca433164916ed192fa257a7303285c3e2b4fba91e8083c072492d25f196d2a105474d7673328f183a164e94141506284b12a7f8d640a3c6edb911943433e7120ba082350a14621916e0c7a0cd167724557803154c95cf10242154979ec7251252303e30c1778962f2b16c936f48121488c615171f270d346d120e198d630a24961548b0bdf04324729586920742b3163ea7a7b9541460b874c3c198371613c3709439020c18672324951533ba0679e4a427c7e046254b32aaa77c91f0c7419683a1c69408175df585a49aa8c0c132b8f9305136e508e7a12a17913100a2b02144159fa5cb31ec2958a6609924a2a0c1b5961015d7a9cac40d054b14f7910720eea2e3c45c1133157a932f122893c392c5e1113749a71993df40c614541506428704bf914b41dc4066c17f95683041a99e9338c1d540d6f5dac25047d511a7a35a16b1139f1,
   choices [1,3,4,5,6,7,8,9] 7 1 590 0x246c1b3f7575875324f7991b0d7a316b991757ec22997822690a1c174f9b7a0208e85e437fbf949f167d3be4005375ff166c7ef74ed7815a34f820b779d36e7834ba45c95cb97fa70cdf30c7708a4bef8ceb5af375cd72aa5e3f2c8789970aa769f53bba057775a228b070b781c892ef5a882bd26a18688a9a737b372c2f50194d7b37171e3f41532c005caf0b622fdf01153bc47dff78976ef765c765600cb77e0887080d682a7f77bd59da88882d28639a7f9b94f0798f74e098808d070d0b1ba7774392347cab117862fc55c3133056a850b799841adc019f91d105ef0fe9639f03ac680f05e31973158f38e14c325b5000aa547a50ca638f17e04dcf36378c406eea5e99497d170a59bd6b3f03da605a85c0750b20327f685d0a43a21d582e879a7769320b8014b343d72fd87fef136f781a845a4d901c1f156b6c5f8f98190000078c4f6d3721df60d89598852f7347598f4b4851aa318a786f6a721cb736b307031518099f01876f0a4558580701482be0090844b11ebf866f408b3e182f2a41828a6a578f72880e9f9a4805fa6d40541720db46d7811a50726cb897a050a84f827cef0441708b6c3f681f0f738edf9107854f98e88c97398338f06d084c28655f935a3cb4192874405088798218bd5d7317025a972910264041e279528b82250261a236da12721cf83d92306759bf62f8722f99a7648f14f493d84150233547c83cba5b987838595f174a7617226f48a9432f035435aa078b428f438a0cd05a50225063408088301765230ecb0fa97b6817a214d7601f79f204bb670096608c2389da3fe03c9a2a7888b24bcf5e687430470890782fff008069d81ff23ad03d8949301b8b115a7a4a656875273d3b8e283d42913f144074ca67f37b073f7825d843189d487d5f02f89bd8728f90a7570835d817bf8f292b77467071d043b038488fc834ff084354ec23c78648609f6ce733f00742967753250c47592770009957409371da5b8a16d22727576076e28ed885105f32837c85b71cd01b188c601a126f58935872e06fe82b279198309131020e427a7a47c70707607386581c0034bf3dc7499b32975e087e605c2840ef7e477d9912c066100ac80e1293db67081894713761a7799874742ad01b7461b105c8930900652900066b87c80b7787837c09131952d042705f7075b722a06779030828c78c3061db814f37976ca29a0d362f753778df673f6f942007727a7a285d480a9b85610bb088e74fb97df81a4152b3012b97405ee943df7aa813e13c4a5ad060b8362026da41e77c9f1ee095087727049201e08f5f94b7172986403a2f3970823040d964f93b2809b049f07ef88443389f24af8cda59b88d778c1f994f9c0803fb0dbf64eb66889c1f578241f004e876983b70950a0ff2176829aa3c1a63f26677855011a149b05ee03c63659f1fd80df05bb32d504f2c710b7cb5029729d126bf0d09332047e974618fa848c7396246f9176f23c0709a51b051da518096f815a898d744c82bf093f03df22a4f06f927476ee12b382143981895597b391dc006c09cc87a3058c0845060e889289a9198e728b887e081b07b8f919f4af87e0a1b898391567002408bf032b8572777d04888106920521130513753b14712803f35b915972ba03338,
   [(6877778, 9132876540, 5319876420), (7777778, 2139876540, 1329876540), (7777787, 2043567891, 9318765402), (7777868, 4125678930, 9321876450), (7777877, 2138765940, 1328765940), (8777778, 6135789420, 9415873620), (8777787, 2149876530, 1429876530), (8888889, 1294567830, 1309876542), (8888899, 1392456780, 1409876532), (8888989, 1038765942, 6310987542), (8889889, 1038769542, 7310986542), (8898889, 1038796542, 8310976542), (8988889, 1038976542, 9310876542), (9888889, 1039876542, 3218765490)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert27 : { r : Row // check r = true } := by
  have lo : side row27 0 = true := by decide +kernel
  have hi : side row27 1 = true := by decide +kernel
  refine ⟨row27, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group27 := [cert27.val]

private theorem group27_ok : group27.all check = true := by
  change (check cert27.val && true) = true
  rw [cert27.property]
  rfl

private def row28 : Row :=
  ⟨7, [2,3,4,5,6,7,8,9],
   choices [2,3,4,5,6,7,8,9] 7 0 567 0x27280b8a82b29493902e0b9332234f4869497f2f77b32e4f3cb342a187fa75e6314e73a107e10baa499a84c11b595011877894da298421b95f091ae18b497b0f541e36eb1b9115693841772b209f6f5282bf5adb133b19210afc6c7727da62d1951b84fc1e6b13ba3b54373859b38229862e55b76b8793bf2b63773b7b1a9a57075153ea32d176382cf94ecb90f923b90b32848680d365305dc19d023ed8337b06f149fa890b08b291164a616cf02aef76979c7b6689745f2dd27eef50d38b104e8a331e10973e906c4867ac62de267b91be67804be884aa8919693a60339d5b166113425a722de390165c6a8cf15124708153bc99a60f1295f18d0f26294bdb55f2100146419962118b5f78174e4b510f095c583df929fc58bb62c97ff93f823b2b48628c2b53596ef20d536f300bd017f00c222d9442e961c813e94d3a928a2923457188aa297761134b78525a63219c820c3a3e1f3e118e5987314d228a6c9d077e0a4c8332e260211208218c125231a197c82f54080383cb887935ba098240918d9b88815bb14c8021fb99306e199b0403e3487744da2e5a1832742a2a01977305064f9b8fca6f7195277aca700013da24aa16b769d27e9a689b125f0b6131e32bbb6af274af7d0316ea280840ef048825be949a61945aba8d530f7b77d246125d348cc17b695d025cbb6f4b1b53995b85a91d126c72215124ea12960fba77c10a76580b33af38992b3a7b8064e93352343b3da15ffa369b3a0a54e23344766e2d7607790703166a78380f50038304e84c5b28c296da7542970249198a028e3837ab2dfe595a9a834b68243e568f4f598c6f5df29b3a439256493a51796136c703a2671a42e276e01292620b77d91b097fd109895d592c7b43ab0fe98fc3733f287a514221ab1cfc0c521e68188163ee48d12ee97b541c9b1fc02873643308f351fa2d623c918e5339626c83642041f1517c36f24a1b0ce99a49086b682c7b120d107e4959ba43da181a1dd97d492fcc4ad1074c47a9508340a13d923cde2b095a79830f48237ac289f93a899bb23b8237d212d022713af12c1f6f094ee992f2559976d924c25a4b355b55fe91b079679042844b11b380a816ba155239e991f7594933ba3caf44b263a14c9b92fe2e9a46e96419717a559668fb220a9b731c13203b45886f138cc06bdb4aaa604877b2752f837b089915f295773bf16b8c810f016358f110e883da663265d33b721a326ab17a2b579f6c7953896eab716b9c429aa11942466a2d5395c363890f9897e990aa47c980f063711111339b3b9b249b91622f1304564dc93ac25129375a90621c689c1194f13e82786138277df330d272888b0038c964d0617029b24c0b568a6b39378b593a75e28c994fa990b81d881a83837993d2953b654a854137b376d10e535d10675a1f48707103437eb944ba57515a60272168811e0353f9584b6d3915a387d93269440a745062fa478302c00ca32b906e929102695618127fef41da6c006920465a22b1313a766b62913f580ffc8b3a4cda202a1432030a05723d2218c16ca268ca02ab46a99ac38d1a45872ab199f02f723d818bea8e63,
   choices [2,3,4,5,6,7,8,9] 7 1 656 0x9842790c16027e51229373e91ab399c74a242e5f82a17c6a7e192394063b44f9154a007d231a65728a53211a754145a7208a84836253999c152f52f7346c07f3447b0b7981ab828803848b743777727b7a4702ad2784364a17e38997236439986bd0115266e443828a09037801fb57226fe266d2446b19b320282da295cf544420638a840b721d4708d29298227a8b8320cf8a6a1cdc46037b9479e711b40d80729877989a8d4f030430678d9cda68ba491802e1007189da533399c0232a801246fa4fef7d83624a03034dec4642270b38e018c29a0a5a3a69cc41952e90273f46bf273807d337572a8c081b451f5052901b98e22ce707284caa01327f8060b783b75b3a19d92f351a4c7e0203ef9014134a4777850102b2476a7973016496fb0d1499851757690f27475f177bea33ef06028994122314d4005f753b00fa713f8dc23bf240f7584f65cd694770af71b74f8066473c5a0aca15c248ef0217444c279068706b7f0de71727730a2fc466f82e081250762261703e2776f08e7f26f47c5043e21dd2378396c83ba8886c165f615f0b4f391a8b373de8906f6df0406787200117975f15d075fb586f3f67726a4cfb11b067ca08ff6b1767cf04125b2f424a407b845f68aa05a366834f68109f197385ff5cb83730768b9cb7081359b239671eb842378a87741789d223178ff7664879fa42d299a054af3172010783b85d28793f003f94a46ee068876d93113b658367f24eca687f4c9f16bf3c5743736431846f23301a1f312f70085fc8298030ff263f85907023066a32fa986891f253c077e0569a2f4c835a9c6840ca0b80578721406fdf1d976cb8224040976adc89b81c3a4b1a0b331b974b5f4eeb358881cb18676121628706b740e368e34f637fb735126a033da01b211bff290a45841252380a3b2b0ce77b032a7f35c07e278ef080076af89a4b626000557e3b70522da591c78cb751af833c26144d6f9150225867bf5f290aa770054dd74c70020b32bf2532826752000a8f35eb7ae80a5087a026d7004a1f6a95131fd96c5b15f3789775924ba102f889b744c88252758f156925b451cb9b402ef31c51533a96801b6f57ff4a2a80e736af3dff62b49640954f543b5dd804ea327f28f44cb0559b44a86e7f14a00ae240f288d85b9142ff374056f8971821f26ab74380760194a8634f066f424f9078142056588f1f48c28d9750e712e8773a232713bf26b357197ed81fd3910452200ef39bdf6c98663241722a10231878ea7c01707a308714d242e1600c1eda6b677db86ac409f71ae86da22bf1394717f0813265bf546f6f9f33a34740983a393b23d0961068b83a5f76e853a0400b6b1f33698f0805071032996f79e29a5f4d30409a906c958262d1078f1eb7683853e0495c737714576c8f696246080fef27206ec8453819c106f2117042d716324ca04c2f443f739f64ea3e301fbf6af748484fc75368263073ff01b004e7602407525bc76c213cac8397578f1aea0de1223982d043386aaf9d6f17e75a807898180b6280866899df61488d3233ea609b9cd77de046938c920f2746790f77286078c01f4059da6b4260007eaa0be8743b1cdf8b2992ba617846af150406df1cef64ba47e0920059f736676bcf440b74e089c18900054a6578353165f194883d8949e255789172296845082277071830df8a7011500ab25121604782f80519088888e83fa21c9f0d6723b036a953a25d4895e04c21330f42593f1835b065289a5872a82d5f8750773106c716402a6b55a76fff40bf0ef070d080a024682a3061a17c492e1a89f94f380ad058c85b9f091775e82ed0604806431d70,
   [(6787778, 9123087654, 7312980654), (6877778, 2130987654, 1320987654), (6877779, 2140987653, 1420987653), (6877787, 9032876541, 4312987650), (6877788, 9132876540, 1329876540), (6877878, 9132876450, 4319876520), (6878778, 9132874650, 4319875620), (6887778, 9132847650, 4319865720), (6977778, 6132498750, 6412398750), (7687778, 9031287654, 1320987654), (7777778, 2130987654, 1320987654), (7777779, 2140987653, 1420987653), (7777787, 2034567891, 9310876542), (7777788, 2139876540, 1329876540), (7777797, 2138765490, 1328765490), (7777868, 2039876514, 4309876521), (7777869, 2049876513, 4319876520), (7777877, 2039876451, 4309876521), (7777878, 2139876450, 1329876450), (7777887, 2138765940, 1328765940), (7777968, 9124567830, 9321875460), (7777977, 2137654890, 1327654890), (7778679, 2049876153, 5409876213), (7778688, 2139875640, 1329875640), (7778697, 2138769540, 1328769540), (7778769, 2049875613, 5409876213), (7778778, 2139874650, 1329874650), (7778787, 2138769540, 1328769540), (7778868, 8124567930, 9321875460), (7778877, 2138769450, 1328769450), (7786788, 2139867540, 1329867540), (7786878, 2139867450, 1329867450), (7786887, 2138796540, 1328796540), (7787688, 2139857640, 1329857640), (7787778, 2139847650, 1329847650), (7787787, 2138796540, 1328796540), (7787868, 7124568930, 9321857460), (7787877, 2138796450, 1328796450), (7867878, 2139786450, 1329786450), (7868778, 2139784650, 1329784650), (7868787, 2138976540, 1328976540), (7876878, 2139687450, 1329687450), (7877778, 2139487650, 1329487650), (7877787, 2138976540, 1328976540), (7877868, 6124578930, 9321587460), (7877877, 2138976450, 1328976450), (8678778, 2138974650, 1328974650), (8687778, 2138947650, 1328947650), (8687787, 2139876540, 1329876540), (8768778, 2137984650, 1327984650), (8777778, 2134987650, 1324987650), (8777779, 1234987650, 4328765910), (8777787, 2139876540, 1329876540), (8777788, 2143987650, 1423987650), (8777797, 2149876530, 1429876530), (8777868, 5124678930, 1325987460), (8777869, 9138765420, 4329876510), (8777877, 2139876450, 1329876450), (8777878, 6135789420, 9413876520), (8777887, 2149876350, 1429876350), (8778688, 9138765240, 4328657910), (8778778, 9134678520, 9415873620), (8778787, 2149873650, 1429873650), (8786878, 9135786420, 9416837520), (8787778, 8134679520, 9415837620), (8787787, 2149837650, 1429837650), (8868778, 9134678520, 9417583620), (8877778, 7134689520, 9415387620), (8877787, 2149387650, 1429387650), (8888889, 2019876543, 1209876543), (8888899, 1028765493, 5210987643), (8888989, 1028765943, 6210987543), (8888999, 6120987543, 5219876430), (8889889, 1028769543, 7210986543), (8889899, 6120985743, 5219876043), (8889989, 7120986543, 6219875403), (8898889, 1028796543, 8210976543), (8898899, 6120958743, 5219870643), (8898989, 7120968543, 6219870543), (8899889, 8120976543, 7219865043), (8988889, 1028976543, 9210876543), (8988899, 6120598743, 5219807643), (8988989, 7120698543, 6219807543), (8989889, 8120796543, 7219806543), (8998889, 9120876543, 8219760543), (9687778, 9137846520, 9413876520), (9777778, 6134987520, 6413987520), (9777787, 1239876540, 8329176540), (9888889, 1029387654, 1302987654), (9888899, 1039876524, 5219087643), (9888989, 1039876254, 6219087543), (9889889, 1039872654, 7219086543), (9898889, 1039827654, 8219076543), (9988889, 1039287654, 9218706543)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert28 : { r : Row // check r = true } := by
  have lo : side row28 0 = true := by decide +kernel
  have hi : side row28 1 = true := by decide +kernel
  refine ⟨row28, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group28 := [cert28.val]

private theorem group28_ok : group28.all check = true := by
  change (check cert28.val && true) = true
  rw [cert28.property]
  rfl

private def row29 : Row :=
  ⟨8, [0,1,2,3,4,5,8,9],
   choices [0,1,2,3,4,5,8,9] 8 0 589 0x7bfc262c02689a9d816d8f7f04ed17f50afa6af28d2d5a048545099d493b43144b650a658d753c0522b7186084dd613778799225877a71e08f830143928c334498781a6d257b2a823d391d17227d7708057c540414ab8f501eed46b835dd842c6fd17bb52c690ff4005c127c8e7597845fb406cd5c5c81e4188d5d3419bd267c768c27052fb412dc7f351bf919b1148b70c43bfd27a15d8d4397467585ad530f477335747a0153a5902214a14c1556f86b2d7bab08ed7c647614420250e963cc74d439531fa907f5768d89c2574b1c4189182ca827325f49876d362d1d8d4cfb3a591cd51bfb95b37af30d5b5cad184d6c2f28d3642d23d29c5d1494153d1245519462755f945abd8e0d98d0075c595b8a9c482a54cd3c9c06f153fc2ecd4dc50a8c2b49247c730b56fa114d45fc8f8c02cd92645004149a3e85026d4e9998e427ef89c00d4552740b5313ad772c8d6d62d404c5482440ac21c13c259d3b568535cd8ba02b4c41646a0f16c5032b3fd349ed59355f7c9ca574fa9a22459d80a0109436571d1d864a34b56bd34705028d0915039c90dd0d4113bd752d542b0c8c273d8cb575cd6d4d511d56bd16942b3d78b941e383c420cd2b63048463f29adf3a95061357c372642cac109d908c0ce1593044553d15767468e15d1c2d5c2d4b0de480271e2b22b511ac9c1d720d60e139ac797b00f10a1d6d2c08ef165a95cd3db40b8c83dd3d13508b068c181c2ee36c1354854ef72319941a48d7248c9454555c41e5174d05745d0579dd626d193b430527a4812d9a13649c40dc2b7994998ecb33151f8464fb33ed34c53094858d52e51113367d650b07e591ab290986831db8523909a30ec507394448198b57149a1d5cb48a7d236f088c3a697cfd14c10adb6593454c5b9d842d5dbb10e5897b5ff468538bec7d888fad04077f941d253ded02247c7b98451057539d41d52a1f68c358db4a7508a593b583258dfc5c6529c535c531853c981ff57385366c9a05319b548c6a8521eb197c4525832c8a942f255bcc3fcd8c5c91843f49880d4eec7905697b259d353c3e414bbc3c2d67545c8597b374248f9d8d8c39f4835c0e6c23ed5a958f15752c6d31676d2045488d66655875116c5bfd98fc5b802d034fa585ab70cd2bb37284509c0d653f2d36947b33329d990536dd30034cf51b5d6d356f2b47952da52fdb408568b47cd470143bcc86f30ab44735178d2ae35a228bd12ef55dab00f59b7452fd95c50ed93b345869508d97036fcb459505e59bad2b2346770e15158530ab7aa3638c613539dc6654274757c852cc18c594820cac25db78fb02847ebd3be459f50b0d18740a63856449bc67147f240cfb7eed8cc2332467d335859483485c7054852343c476cb57bd2aa429a47f7034d49b5d63ad242b7bd301ad6302505d96e0038482945ecc4c557ddd9bca811b63db2784594412db1eb57454034c5c3c1a557e8d684d713c42cd6bac100390bb84a3158b65241a34722570fb4ea58ef31d444d7447fc6acd2884717a9a73728d5683152c1a9d106c2fdc032422bb6f653c8d5b144de45a8495e48b1d4bac869b683c514d796d215d4dcc6c655322789c981b76bb218c824d88d43e343b0c938c8f7a98946c842f64797d9b9c21db8e2b5b24,
   choices [0,1,2,3,4,5,8,9] 8 1 567 0x58296e36b2368700ed9195c80da242a9713906a34b37a5520317aab5f9065235c084b30174495d45ef565896b8049936200620d81e28a852229818d2e98504296f10f102dd851c45fc5858c2e08928800ce5f685da838c1725048059464632586b17c7b207085684f41054115a274521c6197b81281307b6c8033906b613e402a117b182b54522946028b136212581219f06a5971987514088c079d409582a8503102ba3be92fc4937872f35b193de11df82b493de047150de88bf52a0a14fd3b307b793d914caa7bb5391c3b19110004d03773142968995a2a869820a432494b35549a41b345d8096a56f36caa54a93be005707e1276f93d516acb7121105a0459811d4dcd50bb2608591a61693de953d5997075c94efa602d57651cf43b5076b932f14ad9425d58aa69925fd045c085cb07c056b1880b679304f8639869007260779820ea02815fa82dd27612294827b066d0020947a09ae1422816a899d433a85aa9645397fa5679256a3e7180104038559a7cb13fe901422bf27af89933019316936ff904016df04f105671454842007fb273e38f600fc22ae03c6142b091cb3d58837b47f53b111e3a43907a1b5a81338336a0112032900d92956b25f3033b7ec82448717b25027281376a60a34c111e8934e13b311ff216c94d924945548104611a8979607968529911e990a180b37ea833e23868137d30e3739379188b2052141b5810c98bfc31c26b5113614cb843f85c5c51c921013c5a0031223204bd45101ada7759632051691d19214867e191e942c994730d29395d489a4b8979e82d2a954b01f88dc84e611f9348819d7a92c2399818884b709b5179850c1965902fcb491896083a1325f150400ada1a5d9b1083d270bd58901a9a56cd03615b21461186c847aa70b86ab8355c0e30991b90f01a3524e833624df823a10a0a4699826041e541a1097b6b083d31960a821a0a7a2620950154981b617aa10d2162c9591152b208609cfa19d224725ba154f923700c893bc983035b0b5659578298228a7332c061249d0971891491246384585dcb170047d579db1fd132e808aa959b96d3998b5cd84d78130a2ce522922a689198777a76384f6a95511b518d4b67612d312722121b8e58628a6b28980311652f08884d4c8225da157909c833b135d82e216b3b926b45e13a3084bb17e87cf2394037c257721f320b713f5905986f736bc11e01200929f375b01a817b685e6076a900817a5010f987b230422bcb68f80bda82f91d6292906b901460218101b926226962536a8c7a177880d21291502200d96e6861880aa13870023a04b296033fb884602f2835b061334821904b8a1a5950412074f218094d3893bb42cb18311cc945c814f1498a621191ab899a06b10b5283656bf8823984d342315bc323383dfb7eed17695a5b1bfb09fa5ac8745872ec4711923b081998ea0ac01c1a09ca853385b90e2286e21421162b3aa393f060c03a182d8b2af23291965b0842935b50eb0e0a008a68a92aca56aa9d6285194d712792978b2b317c6b85e90ac2077358db06d244c964d41a2a0df9227a80f09c4351e14f9165b9698b4b39,
   [(8888889, 7581234960, 9865432170), (8888890, 1782345690, 9876543201), (8888899, 7689543210, 6879543210), (8888989, 7689543120, 6879543120), (8889889, 7689541320, 6879541320), (8898889, 7689514320, 6879514320), (8988889, 7689154320, 6879154320), (9888889, 7681954320, 6871954320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert29 : { r : Row // check r = true } := by
  have lo : side row29 0 = true := by decide +kernel
  have hi : side row29 1 = true := by decide +kernel
  refine ⟨row29, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group29 := [cert29.val]

private theorem group29_ok : group29.all check = true := by
  change (check cert29.val && true) = true
  rw [cert29.property]
  rfl

private def row30 : Row :=
  ⟨8, [0,1,2,3,4,6,8,9],
   choices [0,1,2,3,4,6,8,9] 8 0 601 0x1f28113d3a6c60aa462d73d343aa362f0f5d76d122970f4d17a591bb7dd802a149ad91cb809a25fa09a36b599d787b6987f48e2d3f8218106834650a19d41b21566584d4725a05df8df97d34070457f39581096d78af1e0d9864514c2acd8c0c4f1f2e8c32a51d801797083c323d9cbf48b4923c15bd28c0041d865596556ed44af3112f4a5949c995135a2c5f7480772a9f9d1d934398df591b34c7432f1f723efc94cc46ff660c7782833b72b930443128051327cc3c452e843418955b76f598ad65d919fb063f5e5588fd75d17b1d64cd28cc6f132c47493b1192724f5c9d7b916b580da56dd54c2b054476441c534ecb036424741a43572c63114d85052565f54e7d55dd726474db603014812c3c50a56a0d9b772ddc827d7a7402c33d9b3644581401ac4afc01a78f385d5d411b90fa8bdd88cc37710ae476459b23025a9a7c320584a4907586e55c64947908414ecd65145fc5612408ac003442693df41a3538bc68cd56153e2512a560a36b0c1ceb385c39736ea1699507e55d8d70454fcd9d7c99045034953c5f0470034024031c87a422455f753d0f593115a517cb01e342bc6aa11b24492434fb9cad529c5e2d086b532374f41964222d472c61dc327a56fb55e7065d6e1b5b8320c4210567634f9775b331576c1d16649411134392b93a551f8c2e91497b3b3c9d731b797d239743166b635c70252e41709592c53ec5189d3ae45ee52714858b5dd59a9b5234679c005d7cbd29f468ac513494ed844a47ac493d91d57e05252179597abc4a8f904591ac2ccc969126d976c481e773797e6d24e525f5293d2f3551043d5559dd39056b1393a45de55f3371d51685727367ed6e3d4d138d7498a386f497024bbd96fd2ff978019a2548154e4478551aca02ad108c384b56ab6d5d2f448f249af2319d9d6146c54d7b132485096ae4526476bc160589985c2c095d458119550dab33c5032a6a1589a568e519231734981c24c44c7d59580c6c9c8c0b6578bb5b6308054471409432310dc41e35494d347b11cc9b540ebc212d4d5a7a153f3d45746b959d5953c3639c80ab56947d5537d95075603b111d9be45a03873493640aa5880d70943e3179c16c64523b816c4b7526f596f8025591c4798b0aa4317c6c4137fc236c8625704b06552cbc40522cc720145709361c6dac115c5d016d7364eb584321dc6325341411024e797e5393b590fd8f64495475cd5593937467bb7cec58248e9c434d52ed8ecb33bb8b42272c00ad882c01941ff46c8381cd621c445410676f9444050f9c486c698c77a495d4107a0cf41d9d5afc6353810b9aac1c2d7b2428798bcd036d20940e3d264c39ed1d3347fb52a530ec633b73cb993369595fe4161c546535bc79ac7eb43e441afc35148b2b47d2360b623c254400c32cb48125106d81513f5380dc4a6d86a459b43fc98fe493db87440cc13cec37cb114350c857ac8ced748989fd269d0bc38b54233b0b5399440fc55729172364d48edb729b41040d7b3ff51573381c02dc85931f1b2b35247b988447d45bd308ab8b1d4b35502423a16fb26914970474130f4c73e3929b000b88b41f0c5b9389ca35a497f372835a5c7fd474d455b3852b53ad72a41c3c94db354d2e3b31a398047c1b441396fb1114759b009c863b0c3353ac8d95180c4eac33dc17fc5cd48ca33e9b,
   choices [0,1,2,3,4,6,8,9] 8 1 571 0x1b522fcc8c406c4513980bc9908060219b2473567ed8675e6650148d948629d885392fbe9b821d6146bd82621a3873c84ffb8eb375e574295bf16b235460722b93b8249e97a897525dc27e6885f283638ca16ffa06b41698609b38719afa41e9016a17989cbb8d81185b5ff941f02e7d9a5c3fc8456186299463958809ab0a0b84152b1d8eea703a5d5381b218c997644a0122c5929b85691d805499758a7d4a7af8496444123cc028295488941c482396398dc906636e295b457cd1508975766f9870a102a24ac05439685d9994734245ea98196ccc339131c15d685ed52e01354054b916689ae12504222a2b10081b6251601450c2516a4a395610099854089bbb7e5972c057e64efb2ca0561918d92d7290d041e041d850c90da04e4b7d8938b452a37aa26ec81bc86440247a77353a2943a25eab0a131142417233d297835ae0227965588af19c2a6b721e981ca873d03c289088039901d23ee96ae056990c5801281b1149a974e39c7b1332515271da39082cfa68f91ae959b0918063381b1886943758661a10435e6819a12e48011884f894833a3d3f402bd122217c7269a01dc9998270b033f990aa036b5b5223296c4394961dd1094342702c93696100ba839181fc2edd77b0467649c14fc86a928a55923a329897a29c1279021494235006ab180a97615478924b310a7c12476119d29c09023b87052e0207285650609915f957112949470a5090699074422d8853e9107121195dc130a881a293ca57383a0a0cc08739155832ba252a890c158286b3698825a30e582b182c9933da47e06a8292c98ce91a6943702e208fa2890962703bb22cd04cbb06a3746031923a004298105b0f016d880e1350e16fad5f29970c46f9660268410d496288912a21a14472681810c12c7a4aa00be6621886f302c832585bf015b808981d514c202c904bab8f1852903df062085d81634282630a1932ea136865029b38052031e23fe277e04ebb933a9be004302cdb1848464a3eb33e8b6c3a53c33cea277b28d12288215071cb98396a301e31169a51f3945d10515d1082691e10050a9b72009093185ce86fc88e1024d16bd049d10109344a82ea28097898927a1f8a74127be99af00cb06f692f8a3023172912238a4c1e718562862a6cd303b366f91939575b489297d93fcd84d51bd9972a3142930086195bb3097a082a51485159485167fb126032e3787a4b5b8b69695a3b5072f883aa29a384296a496e19366a7a8b98d3251c133b80aa8d722d3265f8565a1cba4e9355107fba6bb32038533b0b331199388215d28a5110d30f88990b137a9ba254724db264c8819212c80d20332c4189468a880a36b344a051d99b3b206a3b3243fa332a323999b3373b186a4fb156a668ab01c04d3354f00040099a384a7010154251c83b1800f37a92470223623618754a4f1a723c970337cb38e03002510a591c9bba09084e101f3b42c264930aa21a530aa93580196908eb1d3b95386e8230902d625fb8522b603a5820506183329018983b5a9a21c18d3a52ab1fc4237322c96271776030385f5b10b335da931078c80c400df106101828761234f24b69362a279b82aa,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert30 : { r : Row // check r = true } := by
  have lo : side row30 0 = true := by decide +kernel
  have hi : side row30 1 = true := by decide +kernel
  refine ⟨row30, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group30 := [cert30.val]

private theorem group30_ok : group30.all check = true := by
  change (check cert30.val && true) = true
  rw [cert30.property]
  rfl

private def row31 : Row :=
  ⟨8, [0,1,2,3,5,6,8,9],
   choices [0,1,2,3,5,6,8,9] 8 0 595 0x93d4095095d8656c40940c20513d2c5b0c180eca99ba15733584948568c04fbb54d51d1b799967ec590a4499428511cd1bf984df47cc245342cb2d9154bc63c3633d397521274e6d0f6c0f4c9cc3635d4fef17336eed3ee583057ebf374436ac34ec8e4480f419946d4521e348453c7a4650117d704479c988243c44649409c568f423485a490ced6cc5124a9c4d97bc48970afd43456b1019135365761989db4ecc810165e53d2d2bcd21dc83b84ddc87280c159b2c0ccf0bcd1fd58b5c77c288684a2d090b74b495c5589c6fe536ff13ca33a949ef78554f8b6b3b70dc2e8448b5346c934d973c994c9af552a46e1b0adc7a6f0bad472508d7590470bc4d4c1603172d7b548845450c48fd764b4c1527633fed45654bcd31953cc1183579cd34247fbb05954833131d7f252ee542cc8e6f7c6d2a146b25235a000d59f518158fac0b5362bd6dca49cb8faf25d45ef535037a643aeb51cd11bb8b344a750954215b009468459b9527b53b3d3b7d33a0361c7065560c80d4140c8cab404d8de584548a372ebd56fc72c429344e1d461c3e4d48847cdd8e252a43284b12cd2b551cdf201c5b9d1b03497d20047e612b8c102d0dac34b5874b710f85d2500b5eea04e428cd046591dc49399d440313103301ab93ac09356cac38dc4fcc56ab956498e39c334cbd3e6d8ac40193056d1a347c15502d8fbd79fd100c9a9d227c2b0c09ac052b5d5b44f26f7c51740bec052368f3357d591454d36d6d373c4db4495d4df387fc24c555fb6a72035a252a40af4d6c4a1c5f4d75eb18444ad36ac48415829c624b77b58ffd0b170397229573535a85088583ed38543ffc27a43f1d1038680589ed5bdd13151767038d4bcc061f4c1b014f5b7c548b037d0dd45b6b8b990165906352fc82a55ae2830c638259a4681c0b851394410f2a1b9704539c00fb9c5d521d377c24753b9c6625833c759c38fd4b7b34cd59f115c506b35f2c8ed512eb053481c55c1f851c706d249d244523651c7b1a9b33f32b820c131aef40cd63854f04344c45756ea5364b47ec153d8ee510ab220d1ccd2d8c05e597a588cc7e841ee4133d20944f3b26450df3885c04a5436d6e8013aa4abd01434cbb8f6d436495e57ebd2bb97973352b4603965461149b8506ab8e8c49ab52f59cbb12777de2606584d416ed4a0c648d7d4c5c55444b1cdd3f43561d3483913d20b720d352b347bc4dd386755b95335c1e0d01d77b6d445b57751b1d4d2a44d48edd4e0329db05148dc528038a4d3cb565ba7bb54feb67fb1ef310355e87739a2e333785805402cd5e6d7f4b707317ac464d2d4b24bc4e7b6bab4fdb1eec786146229c046b9b29fd51ea5645909c6565736a60fd1abd222d83fb08bc33ed4d54418d88234de56bc59b4484732d8357f596b141d43e955bb3171a537b794d1a2315e35055700d8dac3b7400e34b5454737af5892b7ab42d882e0c175a506c121d992504732b7475576933023419f393bd731d9c8443f320bd96650b5b57222ab454b5197d99cb4a935c0d763b1a3361553ac5628428432783326d8ae3495271ab1c65332b5fcd72db8a4503772af3250b13835d79949351ff5f722293044b2f45125c3f6d07152c746a5b6ccd214b02e308cd5a0589442b3d38e224e3917d924553c58ad59d5d54752aad,
   choices [0,1,2,3,5,6,8,9] 8 1 570 0x326110a1819530fb5ef4595a8a2d741b7d5339651fe965c3467b6d5b86a01fad98ab56733cd019e08c541f48655217a86e5446a24bd823b03e635db2566146818cde7b727d24041034e193d3931b7c5529508f8c60e835b8625a3c617abb451a2b603d797ec02a221d8d0ba0671b036b86598ebc13533aa88040212482525889689d2ea48c2b1feb34788d789b001b3e76c31e92783c673147b099d95ee935615109080946d04cfb154d3fa80e719b0a43c14c0256491cc010633b3b8c28544b019910257b980ca92353736299e3977810c836ca6d526be4353866133b0d91aa346167a389cd05f05ea854fd882b04697e0960e17afb68895f8310412cd048cc99118f310fe130031f3a7b0025903cc143924de698182f10591976fb55391fc092a04f093b1094a37b1298596aca55b12793841180a36b103af9871817f38df13ef8001917401278863838190cd82e280c2801e95de841a391689af06ba08b910cc977fb415a96ba69bb5dc03a3881da943b33601a0c002046f00d219d180ac99408972c552a5be9326c13324218998a0f1097b228b94aa0113123f8254220785e123be165306678100a6a0262d21148350b17887bf836e477a323b23f487448054034899848279b4dc4230038323128309c60584c095693806b325b029072fd04cb3f9387294dc0838170e13d302d1823b4360b8a38219148ec8af051c1866b86f52ca911003df86be028d15f7013f338d8438097521ff0416b84386f28208846a92d247623771034207d501fa03f085c160a562aca698813702e996f6923c29c820fba81a86b31328834525d32159833d90a195e8173db03f1897877e15bf939d070112cf4799050a939301fe176496b7278208d0015204bc8543b063041208e218f9097d965888d1a9bcb5eea50da5f1822c831b318f958ca8ed9957325c94de157cc74b403b0492225d12da88f78344d4b4a3c9824094c286e63802a66ab6290585815394a49413048a17d1a53c19ab87e6853f8405a098095304f2435101b2a258830d02bda3a207a4141b3186b439899e808e8874a00d8010e59bc6a808f8a4e382611462053d81b504bb962e102d9559c64cb9cd08be071c38bd685032d103c4001383019443a13f876c877005d3c1fb3912358da24904e6873cb1781748107db3f4b1dd187d37d33785a83d806c806b964f0892013a035db8b505b6a4ff0220b37a02a3b730a2d833ad154386339223144608d3974e357ca701b184815b08e90233e19c016889cb254eb3de209295b309a620fda8cf07a8315605b52576b11a1435e15189acc6cb35aa133e00a0297326d61200b85fa35193f984d100ed8066210984e806fb094cb19295f0011c1135102c390eb88588a807f8093c205e8461b80d39c93438b7bb832485880766391b09cca289311f00ffa8f03906984c952d23cda4b8b99589478849a125289e0809283600af18a59918b32f12e5a690023586ca31a415e50009b37e007984418859a88c05fd00e4048606de8759815c0393c81d228b06f7902a87ce099c393628f60204b25d81b896ce3739053e0158378ba62338ac00bd38e0207088299626341fb,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert31 : { r : Row // check r = true } := by
  have lo : side row31 0 = true := by decide +kernel
  have hi : side row31 1 = true := by decide +kernel
  refine ⟨row31, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group31 := [cert31.val]

private theorem group31_ok : group31.all check = true := by
  change (check cert31.val && true) = true
  rw [cert31.property]
  rfl

private def row32 : Row :=
  ⟨8, [0,1,2,4,5,6,8,9],
   choices [0,1,2,4,5,6,8,9] 8 0 584 0x969075574ecf247559e45dba391b16b49b74543140c47c9c834c293486c703da58ad1de31c6039e00ce8915c095938451d00491c78f55ae029d43674786486c989f345816ca97de41bf37c470f1456857c2312c57e4d51e84783948338fb1fbb25d577b58f9b7a5c48e426af2d83523d4104702314d512234094458c1d152fa3864f31c439044adc203b872c060f66ca66dc88cd84ec8fd53dc3226d883c20458f5d020f089a4bd5102029bd0375291466127b20907d2b20643521c41b6f6f2d6b942610336a8e3c19832a2c4108834f4a272d214fa0092c5b8c99ff396778b43a979295109767cc9c245c6c993369e32c9d43742a0349177d0c5d5c2c4c09fc526544fd034d049c67bc0c81180569dd34888f8418731c64561b025c05e5921d6c2455740b2c639f6927731328c44477626c6c3d1cb41d371f4c6134207d082484ef18d5424585546c95590d2b8b81ac719c441d8c7029454b15222c136d85d11b934f65059435840853905481ec5fbd048f50251d8c079c4e3536cc340c55342e631bb4865c73e499f52e7d49bd5b776f9309c48b23850558b300a286dd1093482d68f799a42adc59b51a6757ed7f95016d96fc61e405347505731c3b5552b53b3d8e0c368d687d024b58bc7e3b3f348b1b0fdc720142fc0bdc1ecb816c99f82e259835080d8bb8110b0be53bed7437559c7e2a216f96dd2bbc261413736f176ee36315963c472d63946865639d1cdc928d743d91a48424326c09a7303c4bbf1a142ba34a1b74ac9a030ae85943002b194c4d8c40857f3c7e4c474f429451249185857d83bd5e1d9ab52cac25f439bc3d9c8ecd06d58944654d0dbd03fc0dad202456c52894012d504c688d726d539411145b7d08c387ab61c52abc878444d79624298d3b95138350644cdd3aac43dd38748f54479d80b57a6c6e55463d23ff131372451533305508ad593c60b523856aac14a412151a8c5a65940494693efd8cac0403757740f47dfc3a449a7413956d1426e5337b67a483a41fad2c6c5e045a1c3eb4356b5c2784947d3d15951d659c5396bc4f0f4043363d046c870c076418941ac55b3482fd49df801c821d06d811e596d40b3815ed230459dc7cc503a48e54318496157b5461640a440ad5974470fd96940b7c0c052a944bad17ac4c738fad9ce512cc50a4844c63cc999328b31efb70402dd48ffd79d541e5722c824d7115654b3d6d76ed0364800460ad34ec9192931d6ab407070555883224fd6f8501cd4b957d94277527c34ccc310d205d451b9a4c51146ced6ebb5b2c06bc4cf42e050f7b2f2c9c146f6b2f1467ad3f688c6f9d7c6d9d07277e6c193d555489b0279b66585d4535747581538f7284683d8aec75a480bc8e7d09a531df04a52d047a94948d993d9c1144e39cfc237d472c242421303825974c56146ffc185d16ff000c41f83ead6ab53ed58bb449a40ed49a1c13c43ed31cad6384010337ea1a7b0db30b503d3d42a45b74610d4474745c0c3d8d2c899860dd8f14586c3e2c5f44341415f47fac6fd4617d007d58c43bfd9c020e7c51332f8c1dbc68ed4d5d57a41f3536a52fdd850120ad16177d1c18bc53fb1c4c5985640d59b449ec635552c433950ac421241004956457b992fc2f25,
   choices [0,1,2,4,5,6,8,9] 8 1 557 0x509e92418c2c1f34455a994d22ad86101e158ca864586030606583544f1e512942f8632b6bdc329986596e2852d41018677e08125f592c385315875000e091198d049bb2716912a117421ec001a96815537e6fd075f248ca640088c039393b215d552890208234c98c827f752c3a2a612dd95ee1947a1109134060ea288045252bf137b02bd2235d904d63f1099e6fa92c2a04ba169d178d00a1081071c262e08ba055611b1e7ca11b7153a15a02059067d257819505807670ba237880e80751621024885b180b29884844654475175a8102110088ad3ea0352e78f804e86a0e7df017322870124c317058a56b523e307ea992f03c6d66d09ab971d233690481940911106dcd35c08d880a6b30d22f517d126d589c3086e47b004b92327a1d1009c1949079018a437e7223191470724027c230517d918eb06a79965a6838691277f06bc880a8425223082ce17041732a44c03e609d453f7222c955b829e107780fc25fd90998328156c0921a51615f884fa92aa9816804e102a147c80d1986f833d920c900b1637892b2610a17618560592a65485b802c60507135395bf108a5539178f096116db14ad990a949ea3ec168a93e40221a35c990b29baa2af1876984d04d617b296ca110a12fc8213105d3440a835802f0466998e219d919518fe140897d88141d71a86e497a0098fa56685d3a13616f914d826b8a8a1518d2005283c23ed24ba196f91fb222b110511e797aa00dca6b6d619d4de15ada59cd546944780c4a222919b9619805c0506010982daa3ead7a284de3484189c906200b8972cd47b0068d34b22df9347944399d5a36750d7992c845088d721c121e106c30260278405300335944b0588a8a237c0a57a977a83b5901c14689028157880b8059e54d4a03c8234893d06949940a85f18418372997010f9852ba69782d9126300d61608203b128839a215be11ad92bc189d087d05fb141903b7258f145e88ce93c989b4021896bb818089ae01a709c3988b206a87c913c194f88236064f871281b29754150aa6e01567079a004f087482c091a095d2008fc1fb8823520f169211ea98130250184b123a009c91d394cb0705882410799730a124166a080a1021824cd4c50660141e2161a250912b95719908136e82a797f4a8c7d8022699119a190ad04d94f02871183107c006a9a3ab877600c5803486fc338780df849a12f7310b958208f1a141a17e955d96e50935063e1763870918b590f6121952b514340274132686a49062249701c10893053d190993541682917f000418c0d037a090058bd37c81db506999cb94ec173fa3df093d863a18b496188695916401f58698a78191bb1231d99b9025931f43cf0153b69ea90cd9751247938c957e95e000aa12ca833ba15b0911895f247914be075508f022d5244f914e2095050b915d887202389403153c8434806c085d351593c212d3806e00b902e60064285490ed100704aa034f84b1952886df8303a620096a032519a418b9a16f0422069a149688eb944b205b23dd02a210e820ae955e131d26b1257f894717c531810,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert32 : { r : Row // check r = true } := by
  have lo : side row32 0 = true := by decide +kernel
  have hi : side row32 1 = true := by decide +kernel
  refine ⟨row32, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group32 := [cert32.val]

private theorem group32_ok : group32.all check = true := by
  change (check cert32.val && true) = true
  rw [cert32.property]
  rfl

private def row33 : Row :=
  ⟨8, [0,1,3,4,5,6,8,9],
   choices [0,1,3,4,5,6,8,9] 8 0 585 0x4f9c7de13e326c0593e72fa164ab9aab4e44824d656f215446cc1a581d3f7e2877c393fd268d28250c183cca032d156115dd365d6a6b50993e025f5d346f807339e0382370388f15334040650211566b1ff3606b71b40cec64f469a535577889324c707c04218d9c4f6d078d673523e40b05082232df0f2417bd89805603047c4aeb307f5ea04234052f46834bbc260d160302fb272d821d484d66d4232445097ebc921461cf4855996f2c558b1a47f585749aec71cc7c1463ed5de4080b5e37957440d404ac8a058b3a81830a840d2c3bef0987933068ff851d2d1c879b6579889c7c9b20a55aef1c67987c7cec02b3601c57b58d2a15832c4f057b204c2960004c30bc37f58c4499ad06e50c437833008361b3111466c8515371eb804852a414ed1d34187c20a817cd054c3a7d2f2c60fd456f2567603d592d7d2d46939a65692d982d0a939d588c23819d955514359725893b49c5005c113c445369d3402c575371909b735044240d11e442fb43bf036c35307383400f0b4c6c93888b66db853c31e52bed61559d35755a745d910c51e7067c4673669b36317e455ed15bcd6abd10a40d7c5f5f2fc30ed9095c4c5305f31f345b4d29f59a98356d5b4465f711648c991fc34a8b28eb167b83dc1d0702448cfc207379bd931595e59bbd3e0586537b1360517d5b386544a5374d0ded3ae4505518fd8bad27148c74932407f480b408fb61cd81e52dfd13a50b147f9d651d294d582b61bd470b25d40c853e4b13055e5461cb212037e476342092220302e44f5c71331dcb6d752b15014386c415ab9b5440cd6ae198fc3da36cfd17b5151466b307dc5b6384dd87539acd61fc3f359c0b068c920b31034a87237d855b884b77a4850d733122549c2d7f83460b1c0c64cf36d4978d25738145764b04f5510d92c493dd294c4783748b4f4d599d645c91ac5d953f7539fb9d4468937d4d2d7574eb4e4569cf18d541844c047a757b8d20fc01237a84629427ec3905816d0c950b2c76b42d84694436c55d0b327c7ee916b05c4d954d9ba53bbb0e3b83a5900d6fd57712362d57043ddd53dc09d36d9d3854347391fc3a7388dd2dbd7b6d2b3b3afd3045353b8854663b7490666d43676a44855d5b0d46f4807d07549b424cab89030f6467eb2173019f3f8d8dfb8b348bfd62c38d6941d53b6c9c750a8d107c6375796d0ba4307d63f582c490db432d18b42ec324f3377b4a6492e4501b2f8c411b60332fd1214331a434ac55143ecb08c50f44043c0b8b040d20830583200a84d31391311501d505556ee41a54966d3d0437030bb44b208d54185b19a4115b1f3b13ac2cc394d57b921cf37971339442d32c1c914522a5198c010c4df43dc448256cec2a74052356144a2d4f0c0d649994308c0cf522e828b40784615c1bd51ae416db2ca4859024dc2fa580ff0ccb99553e63759437237993625b50fc50ac177323ac4e2889d415a469bb159429c351dc5c6497840a3c6e9b4f2b5a4d16f3371d2595634d1b7b46fd120086eb3d2b27ad83533ffb5f2559cd334d6f6c0adc250c82334b948fbb85cb681b256305cb193d0ee421f439649b7d6180419337a318dd65e3026d4ea46bd31cbb83fc10bc144d434365ec3583504b8d9a0bc56771,
   choices [0,1,3,4,5,6,8,9] 8 1 581 0x5ba3161a1cb990455b3e4a10369103f48ae15521853a85d8347926487f39140b359d7e302e3d97414a320d49818820a9072150b882d04b6c6529137c54d95ff86b6074ba37900a9429d1084946194a59546588714e3c914e0ff98c297da990fa09556c120ba587c8496924d0244c75c8218d8731949a02e0786124083ce8053165dc3b156bd115b40ad808e2012991d969f921223b943c892eee1509639823e507984ad95ce906fb7cad62584e246c4828c01f10573a4b3190c402399b5817893ab886111ed9434e8181525a540c4e0a49dd0fb98f3d6ce98500486456c837bd0a1175093ea862497f694054011075435d6d643199911171123045d807c046f97dfa1f781bb11b85654857a84291691843f15b881b0990f2467256a405e15b2816b251e061305fb4919079193aa03d108e8257bc6dd1564a3f788f1613129d55076951285db928e899a9361826c178b00e8973d809091909894083099d52427938704c4967283b5084916b00346920e06b218c1828d50ed1883090b816704d4121794dd19a1902f15d0180388f3290d949014111043169297a801bf04710358571c808140bda6b691530154c49182a3933c92fb955a966a1125a8c794a896a2e0a81984931dd3f1025a23588346129619a4030913fc83cca1dc98f408b5971781f999400972123e83a241c697c71970212013c3042600550845173005fa8601580589bb009d01f08269026304150817912600da95c6156794039767183c176a831384b4247817ba075ea36a98f809998715069387a119aad6da17b047c606b9040a25b91630885196a6d53a977805fb80fc012f94f697de0333105c929e0863990007d842ff85352906908f0950c699a533a5001299c2d08332991d180a071586ee03f89531179007f7822e9358d28a9454167d12cc05df08af0935020ba13ad4829603163007dda58819039559855694afd97205280328c06a029815adb1d7252925e2035c947f19cc98bb000694c10607180687a905e484092504025b800c103615dd91118110056316f15734a18f152510a2184920c987ab92c9020d11f591bd14ca064c832196c304a7537087c812721584077a592e014c917b0964d343112b14a0961122401182a6f8944c829693d7a60692208989c464853f968a84d718b4209397c6a459937a855310ba01f1c49937d2112989811193230e1081950f844f14ba121491a7823fd0de9162031508f297b00597061001f204d40324a91891879295060d045c851d157da19c1677c2ac97818181091289c10810116b90e6498d96408453821e03eb047d865f082e840b092921d096e6004b930c912896f02328804aa20e96a627a6106a83c08398886b82dc237492bd90cf972b0385010c2183a2fd44cb132c080b84e7a4410073093301b49911463fa88344dd921b18ff83e588f5853181820109941e806d91cb024c1351080c94450172d0ef89b905e244fc157590eb1812063b004c1728886c10d916c3805886841840957081ffe472a423061c876c0627023885ce0384987090c108f040a919a3087f8210a29c0659011699ab9330971101b912ec044e87ff90018100a307813f0721491a9910992a14f81062876511ec99c92,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert33 : { r : Row // check r = true } := by
  have lo : side row33 0 = true := by decide +kernel
  have hi : side row33 1 = true := by decide +kernel
  refine ⟨row33, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group33 := [cert33.val]

private theorem group33_ok : group33.all check = true := by
  change (check cert33.val && true) = true
  rw [cert33.property]
  rfl

private def row34 : Row :=
  ⟨8, [0,2,3,4,5,6,8,9],
   choices [0,2,3,4,5,6,8,9] 8 0 592 0x769477988d7285e1750a4e7125282ebd3fea47b72dcf493b354315685cfc57f5020d6de3445401f7569481cc53552b6503d2947078fc83259d7f2bed2d353c734c5c59489af794243f45836031ea924d6d0099514d538487697428f339b44ea1721734fa10a86145337f584a0a9d071592985d23646492bc61d302ac6caf64ac467d9bfa5ea050809ca04b9b89c0942b77f5637554cc74df989d006c569b67b08f05638d7bbd5587979b7cea6a88433098294d35294c0b283c3770ef10f75bfd55fd96802dcd768c71a460ab32aa675c83a344d45f8f280c92e0720527fb67a88ae0603b8e4c80ec00dc76687dbf7ced75dc3774106018bd71d355d3039d41341d4c156c862c22cb79a22bf59b4d7f87578741945b4b2aed0097517416254e6549cd66ad3b04342d41eb95b5668d0d7762752d93487d088583bd926350651e975255371440dd6f9d1b9d52a025e73b345145676734bd36f40afa51d460f50f0f180b512581eb333c70855c0b484024eb17659514442b7c3408cb719418a5339c689c59ef076803d52a848a4b4557574b00ac8a4d81f5511d2f3453c51bb4047265ed4f35518d8813163c459d08ec3d75880c7c9c111c12406f7f204c50d49ced4d9350976050343406041e1c83e594ec79da4a0059dc737c70dd439b90d259746f4b41458c8745ac503528740a4403ea3de43e4a7a8c4acd5494058c4be5110d7803738591020f756d53139d8eeb1325454323ad6efc1635772a3d2c2b2c08bc478c0ae40a242694358c930c857c7ef38a04611c0dcc88ed502f19a53bb472dd0bbd3c9c8b0b4a3361401de720bd5394326c028c39e48d7459fc02642a1d59070d2529fd0acf33829cd886a8264d490d6d73962b824333e79b95346c338d28a48c03654a2a934a351aac3ffc1e07586062bc5d451a058ba5267384ed7ed7319c74f49bec70d80cad0d3d89bd666483cd18846c0c4ff45b3c628c6eed785c8a8f297d1ceb366424da72545f8599c4009275bc06243f44217d1b7413945b1c85d41f041524777471745ba54bca8abb3f2130547ccd911c0c241a9d710476238a3d56f44d3d68cd5b6c66d46a3c84dd83d81e1f700362b34df524d44b5515446d9b9c5a20752f54101c27fd6eb28f24053d08dd583c5b941364543b042d558d318475f000421d40528d5f641d5b88fc804c7e058d842b441a7f96228464595000ed512c795c48ad01cd0694592c6782616c64233eb4926454a59180595b03ac51ec36538e4b97521c25816a662d365c07d43a8b0ab49ac44b75935c55f5069d406523fb6b7256e226774d6f0f032aea2f3d105d371c316a0e8a375c86a4699f02ed014d92ea6e84872d629500024cd315cc47ec9af2373436cb01b53ccb321d4a055a626493279d470c83523b056b5c3c13061448d4125f25fd7a3b00750d1485e57ffd73c42b957a2c2e5c245236d283c442041a6d3495482399f363a36ad5356337a476e4699493d4333b3a9b1e05897c3ded4b43443b3a6a6c2493dd34cc388556cd076a456538722bc42bfd25135bfa38d5563393f489eb66344fb509b41bad248c5e23947d4084218f8c4c13146ed27da21ef32490446b67ed056a7b226df2140c13bc0ccc56a43f5b465576cc834d17252e453c8a7e1d15bc1bc40f338764,
   choices [0,2,3,4,5,6,8,9] 8 1 579 0x6f7b77bc4bbd00d66db42f9d34a85ec2937d78a15da54100877532d80a6257d20b81887b293a53414afe974962264b9167e91742777110b017f519b81c107d1161d025691cc8102871488eb11a385ac060b09b496a584e8398cd23ac21f282e85b1c4e50310892916ee10588467939804ad5013583858e98118098063f3a3170155817085be04b7221302d8159256ba0858093dc43c07e7080965e5494bd4a31930b74504a4296f179eb2fa07fd12b2600a80469465892e31f313dca6528841493f853a523292d2a666159288ed82ad927794ff09bc03f0822609d5c591850b09ce880f83b2208983aea0dd19425725818308f9071704a3421e99510853062da09396cc83a5a39f9101a2f98875984d66e600c7214a086799b3177e8732844d072d1788132f22d1008225ed29b9879a01eb991fc4c651d5132e93ca1341a1a6264294510896067485f704ee56b3b315865f41a85845583398c20430044e96ab296705e404c4034f97490616077b07f688810871866cc8a4182ca68913ec84968118a7d50949072f288fa0840712878f106205e998c488bd094d06d4256a1986906088b6955282c50605163f27368756977600ea950a81d3146286a3d800127a867303ba836d20d70670051409bf842c9741063c076c8917850c228481c3064983bc09d196e902c60270048e02b0154080f90355c8e61863906257f9a98f92d318d6837c87e09470a770999ea5b897c5172917f9885989440755814b087b939c8940073217d0925e13ac08c60211a928095597a3184c584322e580a6047b83a0d436d395089030baa376863b006302b2064e15ed08a219c5164a11cb039a291c57f505b708a5376d08d596688265139382d2894681d480d8881a80f396a883718324013b838b0312834203a4809cc2ab237803dc083592511114a9ab126291e60019079004f6868b0857875705fd873fb4900435151c4916d5a327c208f313a7826d80fb161d129e00f8124c932790a7953d156129789416a80d1425875e172f850d139e03e206f48321023f9615024488c7206591430746870bb51222d9a6dc88ec18d98740034417ee02cf8353a34e1078134287b014731660457d82e797b3477504e4a4b295ba0275a99db1cd96f8166e042799ce92e4013436ec1923015e82af29a613601128056d93d39941096fa7ba931a08411594950505ae871b0573167788a108de109183298421053b91b6516f8563992d047f908b073c124980e584fc25a803d504960032816602261964054b97280512a3c6265aa60396d91968a3ce829b869c141fa38114bea87d91d207999313006e93cd071104a65614260654bba7a3c22e8367d7e3119921da2299921f80b8940f06a1837586f9219c08d8b630a8b82793039c98d498ea9992b968e5ea89ac23a2017901c613cc293c0627143e816a051800a296c5019794aa03de150d81f49489805507b2a83903a0899907cf22c7859880030106a442a7d8010717ca53bd27691417a0cca1e5990185b698f181d61365131a879c1854888e1967986e87538248081502d704ec814080c2d45c27db166093df0203907c0850894a071a03e0841f80c6077c59771497139126d2095c841e8,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert34 : { r : Row // check r = true } := by
  have lo : side row34 0 = true := by decide +kernel
  have hi : side row34 1 = true := by decide +kernel
  refine ⟨row34, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group34 := [cert34.val]

private theorem group34_ok : group34.all check = true := by
  change (check cert34.val && true) = true
  rw [cert34.property]
  rfl

private def row35 : Row :=
  ⟨8, [1,2,3,4,5,6,8,9],
   choices [1,2,3,4,5,6,8,9] 8 0 584 0x560b13a3880288d91f43846b480a4bd10d8d27e520eb46a36a74012c1df505f314010ad83485830c5dcc14f2416a1c122b931ff514ab5ecb03242f5d79506ae5932d5f0a260c14fa89a460b33fd215b437dc4a5d7b382a343a4386a438006f958d2b4a63381d2f2f679878349ca22bd5967450b5008d3ff31c425e373d7a054d549c6b3a86bc52ba36251992400335cb5dda777b4ffd4acd613d259d221028f729c733d40c93566438fb71ea0c131d4578048604811510e3628b651d6cbb48cf32c513a71acf75e309c75b653aeb8a3d0bc7397d2c8d407c8a588c552ac73a8565d42c6d2c652beb51da693d283409c97d35248504e90614300069ec09b73db486a0873b1dbd2d454224304465f226380dba8e046c4b4b6a1c034423654529858c0253f52c4f7f8545d505c559f538755ecd444718e3570f7325125d0f3266e53f9d7b35990b2fad667d69456b636c3b7bbf775c9644740c4a34098c6cdd6df55943070d84f250f44e2d848547e50e3d70dc3a6273ed5a5a2a1513d598c230750a6b4e5538ed10bc35c57385208d6f5b862c114505a430e59c259a1771255745347b6e855e52822497f423bc973a859a263b4f1557f55dad952520452e959b7b310566b595a4183b6dea06dd82cd048c8c3d67945b3c5bb2190b15e22de421ba81ad873d9c0950dd7ebd265d7e4c5d4b120398e11bfd5e7555b492bd5a1f6bb48dad3fd40a4441bd1d222c0a856d93c5703221fd696b305b01ac6d7266427b8389851a455ef44da314d53cad4975936b4f8251cd7505798c597a8d8a5c4439ba46bc55bb21056acd86747815902a44cd8e75747d11374b4c769b495436e4380c7b9d10a247dc7323667c1aad54f5818558ad9235245554ad81ea4652055d4d5c9d5f157599b23a4d64931f0c610c4bec60ca4bfd20730a8f88dd1a9c524b109539cd299c156d345f26829ab266441bdd8fa1740a1ced9047369b66a567dc5825191f253d2002786b147d3f53239a937c83e5256c19d58925377d551a12f35cf485b27fc436ed04f343253f4c3c3c4e3c8ad33bba702c852762ed17dc01020065406b92d57b729c2295f541fd241b44fb70e5880a03153e1401c270ed632a632d1b0d749a5c4a064b1e3f2d756a65733a29448e4d08371f7d90626a2d41335a1d4862599a472471c568fb100a6cda949d52f390344fcc55051a225add242c6ebc64f5505d6d05643d78e93a3b858380f515fc61fa8c2d1ffd2ec5020a1c24178d601a4a7402ff175d105f168446ab6bd519655f8d131d814d0e55332a2a0333e53ded10f540fd1a034e2360878c7b7735964c47dd29c5638d49335c2a79bd9a9c335227cd8a43513d186512bd0dac35fb343d77a53c2d606d589a985430f272c586e4490d5d441cc57b6b24b76a2a6db478e288d57ee5450201ed6c5349ac3d53541227b30c5d6f3a2f0d2d4462853a2c5b4c4994756547fa9ae3849335457864834a18831f0213134cf527396c6582ea3d9d0b4b8e9c5afc2a731d6f323521c262653cb13f2493ad541d4c5b76b53c8d16cd7ce50ab52ced5e3523803ed516dd98a187ac707225ea77bd749c163a3ad55af51c3a6955007b978010aa0f92562593059093427b9347819d823a84c2528b,
   choices [1,2,3,4,5,6,8,9] 8 1 599 0x5392698945991c598e007b78882e70a576b477e53bb80002237921706344364867913752172b9d7022e300f912a429f497d4197c5aa0405391b85ffe74f00fba62028b7215237d96191873f893265c4869bc6ec129aa41b44480892a7ac4441b34536ea91f902e1e409069500e6c9050263569e02d1996fc574979e956e8064a81700acc9cbc1d79914405110bb19ae83afa640561da65e26acc2ef1244e159963318c734d8e796b3748528476c82c1b16d6052875f54f987bd0343a302321e28699800276c0610c8fc4747146946abc16d436f48c76190a3890662c75981b5550fc4b2893c274c839fc5f6844fc2ab097405271968003a89b31218d8151867c8be077497c8116c45a2858a14ca03c3b6020713a041029380c9880a399c971f071414e2486e51e4c7be003ba683118143f4986c0852011999d38722a0e185b18397077862910384062686b625bf122608a88447081e299e824608fb9035c12888d9a9c7207616ec0762b8b0939b2536997713e088070836a6f2200f03fb85a38336c34bb3511214473d85850442114dd6ac114a087a828c1378c55f86baa63b25cb932f056414ba94a602a1a29683acc1afb99de70314bc061730ec009908d74000a5f924d9a0d584d4274c00688994364db858382085e9c7af2995004f35a5a3d302fc073628d00972d80903ba3118b67c844ba2419230844d1309058b89c080489307885d88e481c700284234298a830116cb8945a96209afa49e02cc38c102b4a9a984d7a09048ee8763c045a80e28b3926e93fd122010d8176b16ac83f0401b97882296a37c206d84de1027119800a914c7922e8629513f0415a31609288597c751883608490382141731f203d4888a0010b6c0851f200897ef35a70420827894df175b185705aa85c512a9834005bc0486122984ea17ab07dc040a4445850b840cc04a8598016f886f183ba76ea231584c900b06a9a5fdb913c575a1a3225125624306c13308e6c8b7031508c6a399340b150b27b3163e201584ae16df84708702164f96cc49cd09bb025d09a18129239fa535d640252b8327214303a20712805c12ba12ae160104a3902c250123c42778a1a4038583d2a3afc80e048e810126ff04021303003f136280b4a13541d7a68a94c1a35d1689b71a0191011b43c7a0b33095153ba196009b07c585ef812985e6848c0612c9089748055a216132dd81170316a524819c894c80e411e9230b81cf362509c1812092f4a9d7a8bf2694888e279db88c05258333a59d81ee00a007262814896226d89718951da85fb8dc16128866c19a48dea82638c2050a09a301eaa99d897114e39339084582eb885628e1a889a36e087f27793255049f22d08231258e20ee86bca4c4c78f84d8a2a884a0a62313d410ec842329aba91f00fd092127f4883115bba0aaa7e1167717769188411c054203f0a65b3729210685d7836504b120418827a0bea90d889da832a23ba3af027b031408ba2577a5e029c9055f1862000a8611965da21180dc17588225827f198ba0ca868dc96ca0d438338733a808a3ea10faa7be8087b366a969a23f82560678a5ed271e1211016a95900001902e01b9a29f803e1403a4cc92e389ce2400c27221c4a0c1127ca8f7a51ba7bba1be252e82b3097b36148074214da03213b0a839269ca41018c68,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert35 : { r : Row // check r = true } := by
  have lo : side row35 0 = true := by decide +kernel
  have hi : side row35 1 = true := by decide +kernel
  refine ⟨row35, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group35 := [cert35.val]

private theorem group35_ok : group35.all check = true := by
  change (check cert35.val && true) = true
  rw [cert35.property]
  rfl

private def row36 : Row :=
  ⟨8, [0,1,2,3,4,7,8,9],
   choices [0,1,2,3,4,7,8,9] 8 0 590 0x4a787bd042d4563232908f48210739ef232b2fdf781915c4398d81e22b132ab32cc539b20b8515919583370b4f2340cf34ed192335d77dbb61dc59393304594d53e3808c317f6e5d0dd351549d7b83996034344c7de5792f1a99811501fd80647d245f1526c847b7701c937c3a7d59f713615b896a471c1d60cd2c2317ad51c480181df4875c1f183a0019bd12d086a959250b2484e46a7c108c6094755b376d5b7a94282e4d60f139880ab796ed732866e48c0b78814074013f7b1c4b1171281fed617c9b25301f42742ebf08f13dcc7d7703ea812f119d743862dc71a83ab97f595e575204531b56677d506c0c9188992b21c1486c81b5153d3c0418995bf753739c34976c5d2b72c50d894ee40c3548b429c7597c6d948b904cdc13ff38d5756f30a42d1b159f3038901434c383e23d4c5b5c57d3570c2cbc56a5539847d1761d703f7f9c67143e6115837dfc0c4d58640b8c907c05ff4bd4712490344a940ee49385628c0d8343997c6d33cb13344e8430db002a607453c49ce42fe43de78f3c7f3f349c4c7c984c64c44e0c73c064dc5c648adc8a748de85fc1837b1fa443e068fc47c3130503cc474c4f01725b39d43f8c2e5f435936b34263351f4e9445d05f541d0536632fbc921c2e25145513740a0a4bf458f2899c3bfc5ecb07753ef1204b127312c888f401958d3c1fec84db35f47cf353dc1dbc958c8fcb0fb44e04533478ef220481b3735c9be5513f90793f0417f50faa965360d49d5398e5690903aa0aed234c005c9a4b0d2b821343c901bb94a412342db396e1432768647e741da355494867084f4b0c0295304369496a398a010915548761bc89bd5c6c3ca7290489ac030c29c3522c00231e0b44ad659d86bf3f2c58143729550c323f618c8b6c34d064455acc737733e30444592882a421c46f343f89432c585b095447343c789b0d2d9d82d40f840bec857344715e1b0e3b3e8b42bb5f400319722a00ac398524dc41647d4b845c856c0b5f236c711498cb2b3d7b2c87ac90e46a2910673b5095a49cea0ad34e7175cc5873166a897f121454bc851b01c412a400846b03297b3343534432b521a43cb41c6a5bab3bd80b7c272b5211881437dc578c43f45c83514474947bb48d542e7b69e34cac12eb22eb955b0a137c9c181c64c935b5412a62c060046e441e2c2a4326cc278c63dc241c7b04981369b14cc470238d44834f7aeb8a33048c4ac422ab2c33190394646c23364b0e0a3cb962cb70b70649358b27f4687c913c6a8372dc93bb54d00c332e63260333147a7b0b99863026490874471b9a0372ac64ac51134e348743969b55931fc32fcc552425046ad14ea567dc83543f4b574c52d126445629068c86ec175080cc097c07d04cc9690431fc4b747784256347ec46201f5c9aab4a9b29d1809329133cbf932c1bdc9be310ac7dc394bb098a02f97c8a6c9416d8277c87bb72d333c151507fdc2f710cab59139c9c5624818c2973619b535a5bba31744ecc7a7447b42a5b7e685dab052c8dab35042b548d048803215b65a4637c5bd1117c199c42fb84845743385c90f47ebb950311bc1f6177fb85fc2eb374eb576300b3337c0c1c62f48e7c36e2177c19845a2b995c8f1b55b029e948ac34e36cdb0c8b4c3349db37849864,
   choices [0,1,2,3,4,7,8,9] 8 1 571 0x7eb2847d833e0a7590540fcb284a4c3385c380133b48822033b390ee2539656c346468564a164e0b181458fc081c9b1853056c2a211606db65506cc33e74268c1b8e0a124ec888ac2cfa6b651832484a66988bb482e34a506d3d4d403d76689e64fa934c2a81469a254b0a0160c571ca4a091ca1529a466b632865b8752b2d3a22b16a645a229d6924fe969553b86df132ca317c27fa52309093613e189907c023da984c378e0b52334868c1029198a073898a436b3021f2042836d93e9b750b5d7973d86554533e170095aa4f53660312e15e3b0bcb62389bc8099a76f38d809ab22a2071b89199502122b48c3133ee581972a2389a47236d3966b855d9395118e244757de0474944555c8a3f23725243614bb58de1208d83c39a7a93210b2227b31b2d4e492d888b4874501a330bb071220a2b93c02d41411a56db09a28e1059c9141961a152c8709a01c2831b739950b329e326424d6810cb92fa19b83a09653097736bd951624db034a2835a78a967115330570908eb16295ee0845950093cb972d99a837a38080010a143e027ad8df22e0208114fa9480b018919314710593117bb1b4a22d192b158e1326158f94ad842858651822a616227ab612254e952953bf123983fa85b09145a9d00540172115cf2601079b009bb5651785c509311112ec1980956a20ac1562058c942910f3843dc92c048736d150903488b89cb7d297cc1325a1c206afa311257899bd2090119f12daa020255386dfa0b7b2740493b42d2353a06aa58681bd170d1443298c224924ec35ada5d808f084b8152b15940520b18597b384c514a5a3ff202fb57790c913aba69025ac936a13f61109001797cf35ed03e0984288678962892d8767b40423d4080118fc91db91b1b15895ec1619117c9851d4581044b0b2928826931608a08222359633b1afa3a20914b722115f9494037127591728266000fb8073a8b858a980b719b1a11c0413590da171186e180c951a314a04aeb3dd21f5935db171988fc3f1924401731028860e2197164a975216a9140e08d5a774125f271a947888a193ec29baa21d14050433933a9420817a21fb168fa5e8113690c63978006491adb71916639951316b146094d318d6330e130824c41522a705134693dc181eb95e162eb983b6c417d917b614b28243b89009a58900a9ce0360a5a9937b94dc20b6c50004de14249365253e0068b532184a29cab6e8013222cab64788a29923a765207b9069b1aeb5e0b2101438188d179182dfb13a23aeb71d172758469657197e372002fea133904f883436ab991312e6190819a91242b0b8b557906212e5969124ff90ea920d954a34d70957246c98ef918a308f144034e7921f80942515b3071300a84b21c2a067301035fb927321e3b38f909c323e8445123707adc63a939713ca183e8977a9ad307521910527b626a0b4b0d522af82c2343b8212b4edb3871667118b328a9032a86f9694b313128ca38c884d6400801417409617856ea02137e4119148819076221435182888287e995194cd17139112b0ae55701951122288612747149e3137b367c54f949ba51392c3b79692b1255a296db7f89640a0032,
   [(7777778, 9584327160, 8954327160), (7777779, 9685432710, 8965432710), (7777788, 9685432710, 8965432710), (7777878, 9685471230, 8965471230), (7778778, 9685431720, 8965431720), (7787778, 9685413720, 8965413720), (7877778, 9685143720, 8965143720), (8777778, 9681543720, 8961543720), (9390000, 6293541780, 5309648721), (9939000, 6291354780, 5309864721), (9993900, 6291735480, 5309876421), (9999390, 5024789631, 5309872641), (9999939, 5021478963, 5309872164)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert36 : { r : Row // check r = true } := by
  have lo : side row36 0 = true := by decide +kernel
  have hi : side row36 1 = true := by decide +kernel
  refine ⟨row36, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group36 := [cert36.val]

private theorem group36_ok : group36.all check = true := by
  change (check cert36.val && true) = true
  rw [cert36.property]
  rfl

private def row37 : Row :=
  ⟨8, [0,1,2,3,5,7,8,9],
   choices [0,1,2,3,5,7,8,9] 8 0 597 0x46c148384a8b8d591dcc7b1526001b1764574cc7908c95df53d3824f6d88371c190a422830b326a12aea7a7767d00ac93d489bab80b410740f045b0c9b378418786b1c099a39694307ad52c4577f017972876b0a81ac7fac25fc035b860d915d398958dd79ac87752dc320648f1c851f56a23f543ee42b733a440607781b657b582075e403750592395531026c3f6d84955329218e7508fc85c905e73de7065f3eea513d9459648b484326ec9364407c4ea305ab0b69795c150812e32d9d7fef59822d6f09679b049d1a937f16ad40f473ab6cb3250d3a04843486d8692c60ab997519f788ab375b2f414dc0505b131b7f14368f100d14ec3f7895db9453565c169c8a4311b9044c7f730c3c37946f946ddc7c6b1804702970bc48d4167c39b333b143d431a1018c3e4c635c39dc591417cd0984256c3273349907b9212450b59bbd621c78f42c339c4567243c05143d7124724472a45a648254885b28ac410c7dfb60e485ac9b2a2f12576b5c1b139377544f3b6fa49c5b8cb497ec842b49a557841fe960a518cb18631e1439048a6c11e392ed892c57e394bc83536f147c2c2a831f836fc4068f671d5a015bf1693b86a3149137fb56b136b3555c83c11153733c81b50f8c0a01070424ec6404474c3b8b4c037f615ddb303d045c532d3e74731332c4135c70cc685102744fb5337d08ab43c4185a0557678d5a42819c3a5458fc3ef427710cad32657b4b49c5177c3484994d83eb14b561e3157425f7506570f365b4065b8dbb90fc8a9b1b3b81e9628b9d699784058356db1afb69bb5aa341ec012c77847504172b03a501f35ae42030188c849f601b63e250c4679480aa45e415b52d424eb96a837efc67733e257b0874cc50bb08746bb88b4903b455790f3c1ee914624f9b7afa82632c223950881b593d8bba90138df953dc00145d6c94fc082c911438734c6c673a0a0f033b46c417e770344c235bb49d325539969a63dd9d651b0c2b3a4d732d8345516d635f3c2f5b052b9382689420e515940d0d7e5913e47dbc2332280b0229861d7cc434bd83ac2bc417dc1123422d4dcb2b63450164e42b6b181d67fc09db2e93880b304420d92f7c43820b644ebd52b437aa54947d3406d3998c1cb312245b2d7f7c4c33446b2a770544018a70d06a2d22d539441a852bb3477c8a5b2b09144b0053392463f4000d5d1d1c3b931304195972389c043b3c7f3bab182410a343b02ab4128d08a4663d37ac03c38532217303243863896a6883452d5c2468fb93ba20eb173f05fc1db413c38f5c19ec6abc26e333151b13084a7d296e62266450f585db0b6c7c0b134b5aaa790c581d776c135b23c46fd94fd33305898d6c6a78047ddc308035e454eb363d52333f1402976a981ddc98fc535360fb18fb2b1c89849d1447558dd4091c2652897051db2e89704c5b0428eb913b0f5b35420dbb8e84991475eb281c9d0b8d4387cb02a35d7b935c546513842b8485bc3a754fe30cda8bd324e3457b11021f8d757d4c4b350595d4376a2c1c46ab03e43ff419254b233d9d972c98cb5223111c297b680c907390a4120b0d6b529b3469401307237595117133a41f34408416358dfb5c6b48545e8d29e44df120832e1404d4250b5c84889a986b6b3c78144e935cfb530b6c24498b4c34622c3c5b204c537b,
   choices [0,1,2,3,5,7,8,9] 8 1 573 0x2fb152281ab190be5fa969043ff150b5370c60810e38474843414b8472a4136a9a3a8f62258816a35f34660d49506f525d1970b25ea3524131841a41579a6a549ba990c099340842981b725a0d1123016c56822382aa5adb19c18fab69884baa1b52408434e47134942912218a785599317030fa23aa4502483c5f029cd16e0b95407729085012612c739b3930dd7e1b874e901b9979434e6fca7dcb6c412c3b1b1144ea5e9b73c31fd560906a5884dd39c056d968cd7b516ecb94000799318190132a125d0c477b77d8008d62190c4a40aa18636fd83c0810d91b0262c6575c788573f825b444781e829d0936506acb33d83995766b6ce2662a8198878252c06c3a93f876f335c826bc488234d4411a61d890b45d13133293d84d22162807ca263a7b281bb0497a0931841074447af985b002a188f95fe1845182d10a0a5e308e746921219a9bb827c98ddc13cb27fa3a480e2a59e39ce25b389c635b3930c017e95e9042d2991264408e29919829b241707ef015c1567b96e129db8f1297752d5b66123c4853e0532a3fc0012b0d5a4c803c7c67aa652299cb839067789aec3de961887a1420ca680a8c780cf29a8307a137391eea03495c183ef178012c709ccb66eb2101945918912130718c5a9a4a42712b63f0406018c0343a9b193b5b84ca98f46ae309c48b923f4b51f85c9943604d6961dc20f0183a770050583da87f316a1924cc3f696b9175500ff8468116fb872279482dc2367a18606c1d9a40349a2b5c6f906feb59b02658298b3b502d997cf07d7804594c096fe943039b081d8a56a03780363b48326331285a03f24b1a1d831e4a08212ee07c64819b606b896957f49351837a1e1a1b8a7afc107001ea8825592084f031a103029a0202d368388694001a0c8069e0080a63c833f890887e708f10370879cb3cc8785a8911773c2db005a0196831b898382e747ad89a524ad881134b8a6e8b41d8591b4ae06a293ea27691304053382e418ffb8ea188e8954b27a8005900398001762a4e28856932f0065258980a595a090f1306019a6208e03c6b795386b36b8887384290481a64206658350a5a498ce04ba11948560a5b8392fa318616f22e49151103e864b02f282a2a04a236c86e1a42e3148375033e52520287cc848120c36d0246b292730a88287993721f1d4fc22c5a38a84cca9a1016ba61c4736a2558818090d44c8b30ba7b8186c125a33654111b67b034a846322bf894a30eca45fa456082b0711024322ca20ccb09f3110238725be0270824911a3a1f0b5c4052d5389a3d318bc14c4a6a8a584b5858500188c28b603e0b0143402c7b3b21ba125a0183655325321a0b157b0db8713105634a1290f34f92398991d177c4216030db023a092a0b0a72b12b4352e02f11613c45900ff14cb178c8509b951b0c2130e904c21fc375c358b36b385e014f1a8f8b8998598a7bfb021b4ca518a91f6c25d9033279995c4b889c2cb34fa233604c410b4a28422472248b566b1ff3937b64cb595a07fd2d1209e1814038f01bd2826507c96bf35b4370c045e848a867c05632211a10eb06f268ea8ef847606eeb1dc281f2166b08bb604844b1962a2a78,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert37 : { r : Row // check r = true } := by
  have lo : side row37 0 = true := by decide +kernel
  have hi : side row37 1 = true := by decide +kernel
  refine ⟨row37, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group37 := [cert37.val]

private theorem group37_ok : group37.all check = true := by
  change (check cert37.val && true) = true
  rw [cert37.property]
  rfl

private def row38 : Row :=
  ⟨8, [0,1,2,4,5,7,8,9],
   choices [0,1,2,4,5,7,8,9] 8 0 594 0x3b6f6ee70cc7447a63b3100b2a7d744b223b436360ba2f617ec15ad56a6815fd8737350c35403282727d8be45221230231e31f5570e47ceb80bb873d623343776f651d532af498ac15ff1fab1bb11e973adc7e4184179cf28ce3723c09439cfc474440f755613bdc9234650c4db913751d4a00ec72ca0dcb22a578641da40fdb3e1a2f6d892316743fdc81f33798196c6f2061432cd3297c81cc32ad699d33a84834420444dd7d833299171d93cf7837191475b56a3b1af764b75d5b02d54eb47a9c8394971587f99d272e4c20e338c85dbc2dac834c033961e45e7c7a7574ac34ad292c0ad3253303e703d4690305481565684b72e82094192b49a782ac6c946d6b04750ead92e72ee4320f9ad438542553859b883c1367368c92ac3e546cd525a404bf6d640d3b2d3c79a78e534d9c58ac9c8c34ab1e18469495fc1abb2b5b64d36b854fd333cf2b4b52bb834b036d965b5404792430d41b77595412ac96fd0d0b989b20743d9f288538df54bd6b1c1a347ec3119b9bdc7cfc0c879305843b09ab73b4065c1b155acb813a46888ddc2de96a9c77f4853291ba288b10cb571377c584ac440d67313087888c96b477b55e736d6f94d5304714932ec49acc872441f4466d7b6c94382e4399d432bd7194722b439f96e34fd025ac8def703b3d9d1a7c5d247f3c844c690c476c2ef8185b2424496c06d76a7c01d48ab48d6f767329f28eab00448b6338fd7bf57efd5c6328b396d34ec38154521b938413fb47fb63cf2dc2528484eb6b7f70ac8a0132ec2e749bb7456b6db0674525b4037885bd2e636caf75247d9355ac761c590414e20f232c14510b3c4520b32fab0e5b82671eb3027b26446024925c197d7a4572d4579342dd86937a30347397a4825c8c2c053512c38c6367bc5c2c84359c741a0b976c720a254c12754d3b26d4924406ff0e4831235f9c711b24ec07a4576c24b468d1855b11ab361d1b33705b2bd402fb173432ab8ac39d5c74bd22ed283482b383b580641d4404eb228430c2533b5d8234a70be8209d57cc1e7545a830b742ec1e4d6b2b3314828c2b0920d3999a5b9b45eb5ffd01e35ad408ac90cc078567855b5c5f30114b73536225784c3727501b0a0c5ac707531d5463bb000518d13ccd49940bb128aa6ab30eec6c1021b3053b16d38c0b4f9c485d10fc66ef27456e0b374388c555037b24057c5b5a764b2dda1b3b419c8ebc415d85eb7cff5dfd6aca18eb01870b0c98c32e094c4457e7734d48926d33315c7b5440a5813445775e8399248dc363dd5704560c5f8c68fc789317c301929aeb78188b7462f441fc7ab41be43533915446c38cb40d1b40472b0590b470ed000a04c34cbb0e930b4274d788531d9c76642abc87c495cc0a0507ec187416d757f38e751f23006395ac1d7d04d30e6d4a85969405dd3e042c2297d704a35feb80b42897333c14cc4aac3c57397718bd050852e713556d0382aa56f5187d9a646ed760f30b2455a470590d7c59c2121365157d5b82cc81eb65850ecf7d0c822b858a6ddc55ba25c320bb3e9d9d3c726f32254fef6773161a808d889f424b08044803447590a18b49112c770a7fca0d1140fd4c7f697c84a968050bc44b23213c1305370f8fd76d2d78e387eb15f58cab73d424db04b30d9b6e24344a86533614,
   choices [0,1,2,4,5,7,8,9] 8 1 568 0x2a893cec18d636b401dd480514698d234f3993855485203652ad7cad86255e0d398c18d8778c71930b4888fb895b05436c002f1462d02ed30d1853a87b204f8c81d92dae4ec14164111c5bd93d1977a899d856d9479c34b552c14d39212013c93a3343b9696817512dc81895607a91404d04722801393bde32d10a1a434b8db25608312133656f1c15fc08b5514143e69b408ba067e9068567cd2a0038a062c902a951550acb13fc2b99949a191949ee7a2d61383dd551c094687a5e6d921e9973b81da2124487183ba125c942d693087ee47269059957d9624a010406fa65cd6a0a5bc256e250f16ead59e19b2a9d234b9a5a2473c9367308802ab94d65985884741149071d43703d495e4217502f934fc85ed56682010a7ad0222c751064d166e982c4634a937c852a470806496f823b119511569107d8687d28b969c9919956eb18d26d400bc000026a401c3187d08bb03fe165602e384bd811a2545977c974d312b831c889cd897b64c88d205c307b52408164798a8837501d3041f92ca0271113aa003928605a9083b897981d826d5157b84e5b03ea69d020114468288952a3084081587f9844087971262b9cb234081ad1359d8a087d5c367a1ef95df886c126820a587ce063a10ad08500873878f1132126513560508070e1426d2d715c5001194599506d42f15fe87b6149f857993e319d5c97935e4901097a3896f951da918078611a6844907c0885ed7f0850d86ba23f5957333cb0063961707dd921b05b3b88ea03a054912bf83df137011f593da14038383859197b9809404cb81ba4639894511bc19a31725241e18ad06a6946f83b80764191e991e051ea27886f326c116af993c119707e9d3ceb183447ba58bd925b6a003c0874b813f17c41516d8865568855cb109213c860f83f221ffb557c9968806036a89ce00769239225701dc0626355c6051a16816a213d2176f84c8858a08ae91c0811f26a7a99f21b5210eb20183689068a1ab06e584360834027f01d0a36f0997513e046985d482bea83897de888d00dda65f90ce063c962136fc921802e2966e104380c011fe84131465847c588ba15217c009859484830207ae885b923788d386d836f22926d3dc1150157903c457ac01889196094c179594b3a7eb095b300245b9183fa048a6380538d184980280a611d7a30a020b0980516682755504107d10d383e5b26d16dba66714e6593a0587177182738841b56007af59ae96a12485527287d2098c0501042708bec43c853193ffa75bd061817f067b567785ff54c259be864d55bb089a839b80be9877914a804528dd56719832849b22cfa256c37eb193d2b5075ba7b88906000aa717185311ab8329139a832a98a6387480e5172434899366800ca4e802a723e216f600f6811d03d507da079e8037b350d25f8881d966019d13dd1548107f54609489164482bd96b9177b94f4a91720e606c288f6873103ff8842a1fa884d8134053bb062b1a52178006781f1a2640005960517920532868a2473074fe195d3b321c4a4dbd9429632d4e285bc806ca480a8d7033d50388047874f03220448920904a717e50152808e06578,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert38 : { r : Row // check r = true } := by
  have lo : side row38 0 = true := by decide +kernel
  have hi : side row38 1 = true := by decide +kernel
  refine ⟨row38, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group38 := [cert38.val]

private theorem group38_ok : group38.all check = true := by
  change (check cert38.val && true) = true
  rw [cert38.property]
  rfl

private def row39 : Row :=
  ⟨8, [0,1,3,4,5,7,8,9],
   choices [0,1,3,4,5,7,8,9] 8 0 588 0x33d187dc372f8d7a20543ac996da52c911dc5fa7348f97c92d8802dc8c4c090b69bf96f06274006b3d656a3f18b876207e688efa822007ea13e420ec793210723287864357ea7b4f03bb7baa3d5c9bd1315c3a5434075adc333c7daf1ea518476c940ba348cd9a4d76bd03d30e247f342923446d56d582905e9c01520f14518379d250af51c72f4003a5998a8f8c61944bdb8ec28d0f83b31857513709a3142b1f2c06817fa399dd4d237d5200d441ab6ac0928b60321a685ff28c708d578512106831904467201c1f4276e858cd9714827c109c1e2c65f4982343751d1742bd5244687485b20e2f6b6d576389a45cf029335b147283279a73f466f53a0b91d435bc013c0aed69277ba26a6b3e5d71ff0b9a2e037e39476d1b045e33431d9758273344633fa582ad932a4c8c342c315a006499da4c0c8edc1a2838a3738330d4595c34ec006f6c571f241e9c361c14da9b6c4a1365282bbf36bd6384989c54e356d3755d83734ff03cb06bd060a36a1b77c70d4c05aa78fd40c53c988d2a7a494040047c31ba47e4345203638fe307fc353d0bd48c0c28341ab369641d240347984239a40ac44977721c6cd54f3c5944434515d7277435dc49bc829a26874d974610160515130f7c8d84707a18ec2caf842d1b8340624e7c95f30755254401e9205d20f47cbc8de45c6b3b541273073344938fa096f8671450ab6eb04f94983c31dc61da1cab1fd04b4c11a424725a4f620b711579ab963c45440dac4e90425b839444fb2dcc27f388d3729c2f5c35af680d95548364298b3c1c4b5a8fa4039c19f483dd65ac90d40c72755a9d3243bf974c932d83234a5c589c868865d06bcd187c2ecc7044053b7507194c1ca7882b544d0cc71cbb7bd43b22669a909534945392139b26a402c46f0d896c0efd742d58e4347416dd8cc412cc7875834a956d817a879451cc9b7c7ced9b0d777b3e7355249270961a121c68dc423b27d4240b5cb7251c13e2773416d30e5b8f3d4db440242bfd4ce746ad924a7ec22e1c4e9c70e4658f62e7354c05ab5505878c6eac7c822220832d24ab006137b701d477fd226a34983fb46acc95ca4bfc3b15034012bc650f575c76aa532c5f1220e550cc9bc2522a7c2a27cb5aa04d8c720853f426a733c25cd3267c051c0b4c0c4b10ac3e189302474442431a4b176407d392bb200c360d2ea856ca7bb459da3ef1831c18657004779302e41ce915cb2d1b7e7529f38ea847f5033415c0009390b71dcc5c0a0ced5b3b671a9c708ca20ff300df3fab7d9d75d80dfc0d1c838408b4948a74ed1d040705465a674c384d6dfc79958654113c324d27831dfc35ad91c485234c331f729b15549a6dcd525455085bfc5fc42fe586ea30957934617c010c340c21cc35df24fc229c705372a420e361b765d44d149cd4799a43bc605a2a02977c43dd2b740a7308cc24224f3545dd4e2433700e1c72c3123c57b3769f969b270b8f74321a89ec3ada12fd12f739408d127a08429a92f269db499c0dec7e7a3dd069fa2bc4693b090d53aa0d6a101c91626c5b6e5c4f6487e83a4a870c55142b54176f9d1355d0170326178d3d002054ff00e40af202bc0acc4ec4937b833a6abb6faf52083582015432fd278a5955993b1f54908c561c5d3a,
   choices [0,1,3,4,5,7,8,9] 8 1 558 0xdc3002b26fe23ce3ddd0783240008503a8992ba5aa8093416ca9600613a59b00f62638019206ea9611026921939084a846406ed407a8b7889d062c055b03b101e01313560d91f49800d8eb937418f089078234c8b927dc07b2b86606bd04aba646b6f4477b83ca134b132581e8950c516d12655118291383f5946217840384093a94f9b3f3c66da61446b485b9a49ed861182498fb86922084395703d58203556f91de948605a556979420a7c747f6972289b7811b81db095cd524064f98c048c995f2039203b14750880d95c9d33407c6914444a09011d6b3856d0258048c2141099298c402df96f9383012213614a1751821003866a483f212d882ff105818b5816c45f89332a261a4b5655882f6968bc99f94bb943d8636d44b92b9477896f9961b9973a35204a493ff954016aa8413146919cf263697ae250ca4910410065d806e95ea0225874d0352939f90f811c2a694d13c98491259a935a7230846940a80e5960c8444907e123c17a0270490c3045293ef17c103ec531280df181a405f96b295fc8213979116b99149025d9098961e05314633901f85679762a579839313ad0306926d850603ea14fe02d6a2ec88990678094f1789812294d2552a829f20c288132799052187e096919005173a837d936707ac938ed5b61351c46f9207828a89b0815d18641450149b11ba970e1802125e936303f6b53950ab20611786042a9330957c9476341d86a8047494dad62292339240a903010f07b2175ed81e255c98cf01fe6035194b85ba892b295fd20896e280412950079f86da0247a50505b918ca134691a3904c16c497dd19c7042e089692c1d4dc93f9815983a6151c93c389a4d914858496b597e5a8151903986f96ab87c0235994eb800735a2128e193f9182944fc426986b56df93ca9578007605d8d230272e23fc160f16e193d29587a22ba66101ac070c8140567090010442962369c890d6a485018b17ff8045239422fc906c16241415102da0bd1178875022629388996d278f27d5e0d2134a116f9212d809154800b194ac16dad618168304e68317840c071b189ca5adc07393fb8066003d0138896d514d92e00676091e14fa30a596ef83d6896607348742018197cb17e887c5161c9784198b042f933307df852c00d8d6ed171f82b095ff12daa75b97a201ec37c380b601d1193ba8db860596c70745179e9528916ee2970350895e1022989a826b06cf06da93f320a214601756569e051d12ce15ed13bd16158449119b08a412cd93858105806354720819143416ad12d591f386fe983b135c81fe0386a2c700d4042bd3df987d831a87cf22740294901e8897176e111527b1089312d81980935ba00600a981141241924f19b9929aa573557518d78937029d107683321603916787160744095681b6910e19d7a0eb516f09241428059a569e3195949c039b163f032b82cd0971b10400178513081409940986878f0502089097de84da107c89498573823385d68185954219b306341669107b967cd62e93038922121a972b97471924d77e98a184e3b4cc08fda37f84098,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert39 : { r : Row // check r = true } := by
  have lo : side row39 0 = true := by decide +kernel
  have hi : side row39 1 = true := by decide +kernel
  refine ⟨row39, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group39 := [cert39.val]

private theorem group39_ok : group39.all check = true := by
  change (check cert39.val && true) = true
  rw [cert39.property]
  rfl

private def row40 : Row :=
  ⟨8, [0,2,3,4,5,7,8,9],
   choices [0,2,3,4,5,7,8,9] 8 0 574 0x4c2f3b0a26489a251bd55245658b7a0c248b593960bc39880cb52dab7c0d788b0d0b25ab8db41903174f65124ba723950a6b126a08935ca46e143a4d45d4657d4e0758948c8f14f387503dd07215740b25fd7b9579f3974341e76c6f0194487d36030bfb4bfa3e8c210a362c9b6c229d617d267b5be42823445396643b8379dc7a4063ac319492a3969d7ca5797456253a05729d466d66fc8b332ded353d37e75461838d5b3c5d273385007343834810667c8ad81ee355bc78f573f563970cc474b268128d031e92952c94cd0b6c35fa398c06237cc385d466c4150f6cf36cd55235764b6a4a577d742b976b669490685ac4040b86fc117c763c9ccc9c2d29542ad4330341d818303d75109c598b75837e9c5a1a5b8c043d044b333f98bc85d73ceb24ec9133441370281314011c473b1623049b9384608d322473d4728c34f424b459a301ed70545a4433db787335fd8a13364c8bfc36139935577f59dd0ee3714d51842a859d050fbf0c14391b749305c89ac441ac21355560844c871457059bc3316d514c4624782458636894922499cf96652beb89ec7dbc19da31036afb26145f1f5b1d429b6eff98eb21552934304b4ccc75253eab57e415e33b7b650c799d579d8cec626b1f3d8e6427dc580b28e4481b8c647733333b540d476c925f90253a3c501d99eb6e849b4b22eb20bb7bab1b7c1864874393f49423750b594416740c8c795f3c6c3bbc07d77bbc54b5774b6d4c8b244bb438c30554871f39dd2f4496ba62dd8aab31257a44468398d452946c379bfc1554769c754781456c5c331b9213313c8b2b7b542edb4cbd6a631dfc90af18a415cc5e9d93a572bc381d2273808d47bb75e52d344fa3355b25850d94851396943b8c1663377479bc7f33285546944cdc7fa319fc85652a04614b5be3071446d437441fcc80cb987796777e7b55fc4d1f7c6f67dc0cdc0b94659561cb6ecf4f5353c421a74b741c547fb318459c1b617471641434613391ef3365457f60e331e092e57f9369ac426c20232bd2768c560483374cc7913c4c1f38e41b6c4e94114444741aac35af97803563787c8efd6ff42cf53b1c0a5387e811b061ff325c543b30fb252f3e6b0bcd3d8b68ca27d33d0c94cb35043133050c055d8593357f856c5dab5d94431d733c80c51b8b2e5d262c100b89645e359b6a453b18d310e46214912c1cbc933355e457431ca419f451bc6f03855c513c722791b07c29549c0c6b9c5b6a70083c90fb3f3446534fe48663879c14a52adc972408b3009b60f49823929b754c7e471b8477e35f2c089040a30fdc59eb9b4362cc5394883c11a37fc323a72a4546e53f43026092dc29fb25937afc838b8dab415c1ebb2ffc332c3a5a762c9b0b8beb8a0b74c47c6516c02aeb39b41c3b6d24084b862a92642c0342952b0c7b1d133b25539a952f2b140c7e34933c6b3b875b6bbc1e835d0c7d99794c887c723465a074748f3b5f3323bd13bc0e64898b4a754b632db313932f0c2e331e436997036b752f396c6ceb73bc81647e1c23e30c9c3c73640548bb23542da41d846e347f03771334d48e4f62444dac8d1b820c7c7324236f1b945c461096c314a373631603,
   choices [0,2,3,4,5,7,8,9] 8 1 603 0x21bb943248be86b80509910507906bf220b08acc83b037a987803104073306910e92863a25d88bb965cc3cc890b83dc47e2269a2516a2ab8347956f956b2241042a9788641101d9117304cec4a6278796d800d787fb90b3d0c6e58881a08471c766222fa806448905c387d4e7a7a396249d51e6156f1517067e183b14bc96e708aca5f3e93208b708dd91cac0958180a07d879a92f699c440fc08a3a0cd091f1423868e59a42718a637a5649953467ba85585b606e183a409c1856683720619220490e503c5a538a73b555a802c976da86824385227131d8947616514e4c114d75fa631d78c01c888e822edc4ff975240e00057946c421c9535121325530498c20d80db90b4069607ba1139e6fb18cb069713b404c905bd0799948966b0d03b268997ebd673911696b9931b99d4036e065f996b95ff00ea936880f12377997ec55122fb96be9259b892066e069d15699510150511440332151c9879079b221405138312182b833a096e821d80fd0722180b857698b28669200054350199116494bb33bf431502c395c2892697db99a208229003954703bc154d86048967861598ef46ad81d5199b12b3843a1331079002c41535872205070955959989c806320313104811965005995663d5091414f81404974787d306d34082015ec02f124c85e4127405e9c8a404bc11a485e69134634c472100bb022585a3975891e097b7049a158fa4ec040d80cb446f92bca2b1a3dc89a78416136da563865408eb1043824a898d820e2391214a8160239c046724cce00604f1152b87fd027895121570855711b240c110f599261964848310fd96c005eb18de985889bb0066c574050e11a29371854f9501d38908f426b7e471066580ecd9810952867b15e209d008a2a06103c401d28467608c04b894e207f412d3802e040a816b0713a7d2100d113b13bb220d08a8a3d2a79f1722d612897e806012a08445830212b519b6204890ed01918239164e834e0417142ea439078c15f225f9285701f2911b91bb89d284a095be84ee874c883b91b4939ec73f86f205e9153ca41c90c688348149874b86e2459b582189abd084925408d51342a7e01262546f886dc204c38f832218e219ce197995ba12802613213b864384d8249887c109bf98a38446898011a404aa502a967bd802843588339921587512f2013016979944175404f523f783af82e50777834051df998198e8c21206fb942b07b721c114df96f598818959066a089e92d2871480af02558570033f95f4424cb1af90b518a415a7322680b6000f505824dc11ca15920764a6a72988253c8131943594f89565a85207ef039c858010ee829d93610230159c086988d3030bc34981a1978104dd1120d96a055a910680ec0903920a98390334028190ce80ab92f388481506874224a810669265598d578d8202877b09358100c5ed822b096e114285ce107b918e1416814d836c80eb572aa6b0119305049928921b971ba3dd8067908d012d02db01e5980526d3a841924d9463870515cf008e04288678c7eac151917214b0817c805a26d6888f948c26b687f9806e1593800f888685b4420c579d8370036bc84ea84916bad7d080d621f5123f13ca492e83cf834886af482a94ad832a0399a0498555531124e517b996c91392098f95b2007f92ac93a7249e223686c80962044e13a69,
   [(3888889, 6571984320, 5761984320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert40 : { r : Row // check r = true } := by
  have lo : side row40 0 = true := by decide +kernel
  have hi : side row40 1 = true := by decide +kernel
  refine ⟨row40, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group40 := [cert40.val]

private theorem group40_ok : group40.all check = true := by
  change (check cert40.val && true) = true
  rw [cert40.property]
  rfl

private def row41 : Row :=
  ⟨8, [1,2,3,4,5,7,8,9],
   choices [1,2,3,4,5,7,8,9] 8 0 589 0x17c30e3990fb98772d7b1d5b9602920b5f4011f0046203ff7f0d343009ad0ec74e743b27324f7a022d5544336c2a95026d4585b39c78061b40fd2293852a14db56db5853758c934313273d3f620b0f2b99fd041d6ed046bb88dc21f376240c5488ed2df0983f559f7233580529bb4adc3dcc0f6d647b109a94633e8d226f5c3c7e746e05356c61b56af426e04abc8a270ee439ec2667917a23520ec80ce53074412265fc138c170710e3334d0dd533ba997f63f391dc5ec2872c31fa8fc537bc4525810c750c42250e0a2a3f227c8c8b29bd722c51829a649ab3255b868c0bac289d50ad14cb1abc011d043c70fc936717dc67734b4c607c389b26633f7c4dcb64725afa0ce457e56be20a7c73449bb24e84718c625501a36e4557e38a648e5b067d381d3c4525e2797c12103e8a71847ba271972ac38f23841b631350e45dac8a1582db9793117438c44a359aca3dd321fc0677753f417c50849d5c05f26cba8b6d1de54862471c3a555d3497ac2afa7fe408e44c758cbc721d4cd524fb14841d058704296b28357c0c415c4d9c077c0c436ee401d535ca237a49d47a4413041ec515a45be0228f42ff202c3b8d090c8923696c154f5d4c333592476c0c7cbd3b570d129cc41e4c83a5788219b457d45033537c92bb86b749cc1a873a4c446c0f2c91b418a4692d13c3197b10c3687c25335a444f4f76bc8da7834d7c5401048594988d51c42a6a12b49ce583940152894595ac56eb0e8450ba447c9d1b8f0f9a9f163c12c0745b7b247d7306742c146b122fd322d503b7823490eb42337fcc3fcc64fc00930dff4c548feb5a721b9580ac4ad470e54e1390cc427c26cf17d4237486044f2f05e43532878f7963453c57540bd41345294d89d4199a440f7b0c09d48f3c319f8d9328ad0fcc05ac2482259d91855bd9397576fb3c642abf5b220f451e6a98ad960b77d47f4d7c7b4fb4674c32bd522b5bf38d7c65150304188289640b42203c8a441f0b56348a348ef5691c7f442bec1bcd4eb0735c7ae35a235c7b4ba34a6c8e1c3f5f93cf478a738532129252829c634d65eb71738ab42a639c7c3d3d030f17436124726553cb5ec51b8d0a9d5ce433ed1c333c22587c7d2c48cb9aba877a54c45bc41eac02fb4e9d462437f51395755f844b1054074462fa8eaa6b54605b8b35011f7332260c26c4587a08153484419c331c68ab224a24ad1d7c7de45d3a557c530a991396fa635c046d398406fa4cab7cab072c0e34543c284c8a5c843c8d5c03c37e6327a20de207d40395046414b4261a3f145c837be49d6c002376ca297833f424dd399a9594485332cb9ae4016c2bda219b55144ec3937f792c2fb497da4f5b9a3a3e9419f436ac3754467c004a67227b9369cc1c3b7b573d628ef318043ea4629a976c172c586f472b14d4318a811f166c3c6a649c90847d3d2f0c967789f396ea55d300bc29bf9a75172458af97ab556d3bf237e3569c75c7368f4bd489a4809748bc4b5d162c1323555a5765086b680c36524b844c5a30030b6a6e5c9b0344fc210d4be419ba0a0a6aba337c3b2c6deb91ab8f7c023c6672963a2794763c183c3a7c0b050abc2b6c7314482d397c29640b4c3c3c59851b1486ab2f32255a72cc1a2c4aec1cf9044434442607201c,
   choices [1,2,3,4,5,7,8,9] 8 1 592 0x646117e67f79777933e0868c3b538682013251f8632618f4048c518d1aee0d789a733b4b5f0180585a60681053520df9901e3eb91d040f2c894c8c1155fe6ee140667259114c4be057084fc20c4e392c6fe24680987938db56ee514d972931756f185262073b4cb95a8800e10d20264a2219001679a846a131ab1e0d73b25f8906e3936c62d0746194e8928129ab6978969554916aa12b281fb289d63f803a155962481471a07dc88fb37e7d4c7c953870247f885e007eae7b197a39718a3bc514c8422c59d9068c7ae942905b134f2889a90a9090d24d859d708d89269017681ba92866846837383fb355905c592e121ea1344c8d989b190db05b016f684c3a4cac4f994cd80738732034204ab21430118e945d88d50cc58c604d80351d469a76889119154065530a5002a8636214483d2092e092d017e05c9c2b69756042b16138144284054180351163ce72b04828172296f888a092f00d1932e081e082526bab6cf84aa18bf8023e39284c982d38846a110963f96bd2050019394e589a885b7099d94d251d8127502b38799149a8323891c11021801126a24921791055518b91000b61245c81322022b833203bc840f098ea61782cb0674060995178671820e69453191904a130492e710b988a6156b1680194a91745308c3a584ed10c456ee06e704811638901c05aa141ad6fa06a0d7bb031f20d6a2d5a929937002790935d5de8519873781630203219e861aa88b811245df002d09709268047a26aa06c714fb17208800018b99b891e0135f92d51132190d18e6a81652df886e822c912481f018ee165401b013e781041597090081cd025f06ce107b12e6893505d0044f084d02340852016cd0cc026d06c614011740804103f205345820109f5515e76b092c83a5d5a5c201a0719136183f851da2e40530a57162e29185025d208f82bac9a306a4a61f16ace3aa87f3582a27a781bf979d4221e15a873907680868a5c508eaa544503d4684230001d206110276178586199117a6d8a830008486dd9525962c0968025093a401c2974808f30716024d94d095bc18f18175d600c576893e9766059302ac8362884113dc173c82bc83b300b1867b81b9b1420284a0ce97dcb4448063014a0444b52400fe265d001a920db733b9bf032d259008b3e47806f205cd08a4882c97e0830e672a11af08c281ef9627221640c3939408b9216f8836a71382829016136a8954087e97a213da106b94e705c38120c82995b6060807600496831d081082f9d5d6a61049470640898c804f283c95f1000ca6b6299895a917e5863b28a9a9001917865122c909cc05e154af58ce95b3b4af206d8487875000d127c5034807c4860153fe0562293a036d8253d22703a9896415abd483984207c6822f81b7802825e484ea930e82a017f590a5a3e100269292b783036586a9011000b696ac001b82581880a31b124c28130583848d98bf04e8850a379d108691ac99c20032d9a92369012f15e89778103027590139518889cb00c807df168b197220a68351021e843b04ef5714513a07338259807816bf8237856787218677166b053c924b90e50035228016fe8485192283cdd655568da887a446540a92259653888702b198cb804b95a6d0d882b7b88129948314894d041e09d22593e,
   [(2222218, 5684973210, 4876953210), (2777778, 9581743620, 8951743620), (4111111, 9685743210, 8965743210), (8888895, 7130985426, 5319870426)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert41 : { r : Row // check r = true } := by
  have lo : side row41 0 = true := by decide +kernel
  have hi : side row41 1 = true := by decide +kernel
  refine ⟨row41, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group41 := [cert41.val]

private theorem group41_ok : group41.all check = true := by
  change (check cert41.val && true) = true
  rw [cert41.property]
  rfl

private def row42 : Row :=
  ⟨8, [0,1,2,3,6,7,8,9],
   choices [0,1,2,3,6,7,8,9] 8 0 622 0x3e2019775c0168374028806912b927d170a2157b1949891c63d767dc12387c00643065e895f83f004a240ddb7152993107037d2790d0054065133b3c69bc0db534cc427992f14cef971188502f119663486d8f984b2c8d6173a54aa060d01dd013390a7d50af2a1105392700074c9b1b63807db228b51a4429ca651d492b0e3c2bc82f6495c20984786f273c723387e88beb8a34513f2009822a6ad147fd531f72c5955c0e385f69475c4b69112806dc5fd8661d301c366f43540fa5670741642e7d42d7196f51108a6b8eec94481ad59a1b11bc07c518226067939b85eb8d100bab08ba5d77032330a33384834404d32b342e745fff83fb1dd35d5452455625854972232bcb0ce361258280669c554c8571577f1cf88c03906b6af71fa93c9c749d27ab2b2b39a8400033138ad42c9b44078e35781c2e9b95144bfc75c9350225a84c41393f99db15373e089558555340ec7e5371bc835b2b438e434f32439c00a5312b79b5593931ab46030c1446a15523828b68240f9422848f5501394a931b752123060c01fb5dfc3a180e594d017f74178416a41f0495a3860c795f23e3371f5af4632028484f84197b4f236e9105f97c9903d075e71d3450029d1c2ac4494b18904414935b661406d451a306573fd915c042c46441657c14f7160f6b5888ef03f367eb2423175c90a84dc49d3a881c69e48e144c7c5a1b9c081d7c8c7c0c8a23a9650b758c6243513c96eb7e0b949472c119f41b0c18a961ab1b2096f4852851e054a45e7407a16b5b1684355c09eb3be3992c9d0844083f683bcb514804631b9b57ef0a656e0c5bfc6e547f8c6aec2201679f79a016695b23497c98af79248c735a7c0c3c207953f9914c7032132b07e39c8c0a3b62c439a5273498943742039c53745c3b641b25f441a152d8032c60fc957c41cf39cc4f145a9111bb44c96d1481c55d884a8c44bd152b3aeb56b1873c9844504b31e4988346843acb1cfb9cfb3d297d34962b89cd3fbc71c43a64689c7dec27bb81616f68474c18cb07832ccb06113b647044796c6cb587dc5d8c49f35650331949a49871777143ac65c931214c608134097368138ae45a6c744b47cc8e933ad77a7988fd272075b4558b633c736d180c2ca451036c1b8494842b6d002b4d0c1114c54bf83e103fab94510d5b09cb0b9347a4848b659f0e909d230d1438b97264907c8a0c14fc1c5b88a4311405b93f09440c54342e594cda51c48ca86aa328bb8974707c6ab74c5441201164292363cc3e446f9124ec4d8b21bb696c7527501c06a37f419c611cc388c983314f4344a478200b2416b494bc485c274f57ab3370359003092d521b4c0df3188128f4521478ac4f215494006384282702479b1a831963108c516c79f02d3c002d2bf477d3047c107301cb63c949a38cf40e0b13e342dc86d42de335e34bcb77417d74693b453c9461600c478b6164067d58e34fcb09617673158a70b488721c540e8b9b831e2228cc8370966c332c5e9c0cfc8b131bbd901b4b8d8dfc19225f2c27b42bbb11b2237b2f3164c12fbc04e44fe98f494a5c6a4c2f004edb2acb49a83b6a4e93594360bb26010fb4241c7cb745381c233e347ba9352794d905fc368b021389db165b2622346b69418f8319752e5b745467d3984b5129920b0c5b0a7b356883f86ff34bba843458bb0d4c532404bb5859416889b9345b548b6e2344b285a3858b5592003b00fb0fbb0ecb2a742e328eb39643863b,
   choices [0,1,2,3,6,7,8,9] 8 1 566 0x74a45830185a0cc4060b282426607d5e2d0a73e93579195a91820af093e24b091c735a79325a9c900ab8598a6cba28ac5c4b62510d107a8450a061ec55dc0abd70e16991167a75d8102d586a1a4333604d792eab1d5507205de250307c2a89d191a955d81f1b3cb91504466110693bec0503980000da28c1447a99e08bfd77c27fa95a80515e0d800da28d540c743e789896476b54f3089c00bc52f327d32cbd55e24e1553e400b5984902f151ab6edb3ffc7bac11293d907e8185435dde03d2286977c099939ac81aca7b4c4ca35c39224197d270928ca83a019d313bd044b93f691a8393da8af197d93ca9628a1aa11f7387324ec11c4983104e5c91195c292d3890c967d92f8116f85a89965944ed99b438638442706a6a9231e3818c3ae91958306919a974ba2919868024f8436a02e2546938714bd212708e3b4429354130c25a2102712760272946d04a0a186124f24249288359230c99503901ab8cb12712292381fa4b9a6239145294790798901a771a2cb04c583fb97262340318940e4877f24bf150b25510823a6fa335196b99345969000fe99a29777224e8078931834c8b979110092cd83da96aeb62fa0372794a0faa70fa55fa0b8b95b9482250e134ea2571543984215c3228a27224870051e881198dec731a56628ee07da871410e5b91326419867146022c7032238f101ec90f5944ca8b294c292f2236127542595a09386c9937900339707a23902d7b633a8dab388a761b23b16d119948035288b2001906931a183cd1791859d956e1981301392791496a95dc15c008683e1a9463850223294b4152844be065d27ffd584a26f26b823ae13b0c5be981a96073851179d13c1131a91932348298019afc01195f116bd801428ebb4b292432667293b804224f184fc0705b915445da495090a29961554d3d2345b223d04d4a03a10a0b21e12c0a101263a139c23d418220522b23ea524182e495fc591a39598f71926211d44eb02fb88d9886f291a069ab1b310df32f39779b981c38427c4410a885b92d2966ab9c115dc174597729763a56c41c13696916da650954c826d27ce9318232793a12076a0f7a7f5132e28ba2169904b8574800e932314b609d48675b19296769629970815a183d3293f18495836a455a25602ff856411761895036d84d211a091be910584ffa20d139e118d115622c7349215aa45d7a9511686460c97a3002836db964d9081294318e4146be38cb993907e352b9158921319c336d6983612b7c7b9247ab01c0603a59f943193b332ed2505344da88bc0c5a52797ea90ee58d1b94a25f0212ca829b1dc00682776b64b030da8a3a1731327a667144612541041811f01f5b4eaa4a31288a908337cb3f3a82d26a3235aa2dfb4f838ada82b92a59450311eb2dc24c0b581844018413977104b127bd70e31c320a2113421692933b73494a401fdc577a278119b926093c9a157a8e5277d99b125fa11c6b270212f35be22db14df1531148115af23e8a83811fbb172a19d05ba057da5dcc74f9993385423252133136d1551a6efa5c0110c9800a01a8047a85a92b306e8a5d3a8fca1c3918e38760,
   [(7778788, 9678542310, 7869542310), (7877788, 9678254310, 7869254310), (7878778, 9678351420, 7869351420)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert42 : { r : Row // check r = true } := by
  have lo : side row42 0 = true := by decide +kernel
  have hi : side row42 1 = true := by decide +kernel
  refine ⟨row42, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group42 := [cert42.val]

private theorem group42_ok : group42.all check = true := by
  change (check cert42.val && true) = true
  rw [cert42.property]
  rfl

private def row43 : Row :=
  ⟨8, [0,1,2,4,6,7,8,9],
   choices [0,1,2,4,6,7,8,9] 8 0 596 0x196130f33fb325214bf45a4d5024065a89ac7545651436544b9007dc418a8e2776854d980b81345839235647742c5007515d92f1731332d578815af34493589d4d548db397935d5d02cc16a25c9b349b16c858f96fe88e296301702b8f2c2e0d7d9069c304c56bd589c425352458733160090ad361a4948b2e6b92870f721c873b781b6d7f14433381d42a0c53bd4bdb7ed496e50df704a0639337211a4927d120bf4a9c768d043316f210ef38cc273c698c69dc7a3132c96a59976b15fb047b47e014df38ad37ac188434cb6bfb9a732d11449d595b5f2b95a36f7b4f7b75df1bac342b61d0743d907801a41da46c5945ef701c5cc535838a0b455d33dc559d685c52339ce33325473444cb5a4f4c051dac4f2003aa05215ff48edc5a21562b19c5779b195c59b085c80c89832c45dc87e46ef329039349686b00d21c4d0e7388c12d8b08eb65712ddf28046a323f95413b727897bc775b47a36f70338b24bb06ec678b56095ae499338263592d7f499c330c471e7b244c0dc11bdf19ad2c6b2148907d4581462b2c1508d51a3b29fb91db6d84036b8fcf3ed3037b3b3d640b2d693b535c1596f90cad982c165b0f134d6c98030f8432945ce40a1b5dab27b5840c37c49a0b6a4770971a6575f3282b2b642bac23f35110435d3935672993281bc15f75385102d194536b4b6639275402cd14a021a31b2a49680abb5ddb8b432f13935905a36f058b6f57e2066c896d06116d2b676d11039b5b988b70bd87e299bb785b5bfd6a8b0f6c5513536b7ce91ae427611ef2872312ca36794d431ec389b485b424af8d33778b13b33be39c8873931d8b2f5348b43eb32f3d4d0b833c63693f695f4c51b46ecb6f21453f0ea353b9917494b495dd76a42954811d6ab25f150803187b718d7f7311829935092052f786531cda959c307c3449357b8a13640540c90f0c4e4388936e045413739d708a120431110c43035b60bc0f2226e9020457e54cdb089b8ebb4d7361b599af8a9186c340ad00705dcf5ef38f751891081d25c3790241b34e0c657d1c2a12c418ca105462fc474d432387b3917d34a184f38df149fa86b437fb171d22386b7f8ecc45187eb933845adc6223754d80cf61d43f9998dc3597272d25a39bac2ef97b7207a1677a5f5c35ad3197263c1915109359100403918b6881814c709343c446351af3611c44532e2b4f279bdb139367dc048b13d38b51063d2932813851e35dc394fb886c5d3d600b7cb7305363bc03826a6b849b55914ecb1e1b7fa460db1dda8833077b6cec709952ab2b23838b340963ef7c9501fb28a4546a4bcd480487bd9762693376893929405305ad16ad62e542c579f291f15f9348cc6a7f4d1c561c31c93fd40d925ecc3b47194238cd59a32300580c068d5073034b5664876102f38fc066c520a28f941f3409937bed205b6f8b41db35e1163517457e8c524c4f4467a34a3b30bc931c137723683aa189eb825c579a57f5360d96716d3b7b4b4ea35e5319a35173446184b412eb5be912412a1b10cb8eab8cab8fa3069884bb331d6b9d294b37b41b71007b00a38b1b0cf3923b092b11ab3e4c10472c231f3b4244108359c55223351b2cfb11552c13047a6f290e1355db56e9481a34e58dc318d26e33225b48e907f21a83874c935b2f2347832d131a43,
   choices [0,1,2,4,6,7,8,9] 8 1 574 0x6b880bbb77506d9e3dd677bc5ff9927626da48a558b996dc621a683111cc7e2848c46bd48ca1285415ce9b7034f910308be215c683fa7acc5eb043b20a5838e84bf18e8e8be0726e355d701467041bbd355119da7e00101240fc14f297622d705ed4238410196a9295467966779090ea838a576971c929a00cca65d26a698aea984a18a252707a4832a8124930a68f506e0102f19448944281c162d047f8759d0746571177d22ab62fec47403fba90919bc20bf374704f2c53b92d627a3a96f08fc975da1f1068c85050402015aa716146525c136071195a870514913b13610e2995037a04103b2948a11f5258d9233a316021c8846201915c9a79023d890c53253a18727f221f206f8a815846787f802cc90cba4b92315a63684b613ba25360147294d8940462d450939c5498692504693a844877325c2329205f090f5a4cd94f126c9d41429872640a45548b28594c1109261092114da13a82937b2f21374222e9165a02b260122879330828a18aa964101c806a79715082d22a988c7a0dfa60ba12309ac96694780a0f9a7ab91929951318c8266909727eca51e04a389a70656865ba4fa95530014954d294650b28417123d206c17a4164f058c9240a9b6c0e298eda8dca511c150488752ed94d19800b43612cb59c1a47ed957862ca704a64396cd22fb587db3e8934ba99a9505a8a5d7b66275093411f9b49388b12677003141f9225ad16a16d617e7122009408727a168a06d2460028959549896a32d303322971866451785a812d325812975b5e0a18950458515a18d834a91b1187790240204967e85eba62a23b896d3913a21a395c296ea879a2842070f922fa40792b2097f1782a04f800ca09130b7842d9482c7db11fbb2a4198787930062858c1580d4ff07181439e26fa851117587e6e13d013bb2f824263596a63f96ab808299aaa032046803d6a1be33e0a74b210f8657278a017fa5e2a17928ba9763075d37edc42d093e25b8a04e2129158f175806a406d7970094c6205713a3b3bd254038b0980421cc215a17e6068e560a20e9202aa39d1455a73505d9a166b36003eb069e0198092e14af068f184d92e19212869f15b9106fa3e72142b11e80b2c7df23e517b0a530a6df181cd85ba44111a510b414b6290f263185011847257e2878135710af1762203e988ba6d0a44584df248888802794979ba94d12df0113942e22c7223f806408024173a3fe852797ed23862859134633298494e7b110b5a68d0577143d96e681cd918ba8a3a53d2254032ea4091743a9d116f4a1ff28e405bdc9419751a7f2a5c783a9289fa35096c6347b271b1628956d8543069108ae29461605a45c1217820603f327a68677961603db22cc22264175205f20da53be91c323f5825518dd874b05ee2028b7c391dc166215eac42fa55629ce13690976986d079b800695e588fab5c722f4891f258f836ca3ea966ba2d283bb230c1626a39402ef172b29a8808994f150afd9d0a931219d2300a0ba2201269b25a1b1af8148d80f2911d86903bc2413217e122426bea1f6246b109383e2e24e56e6e6efa6f22728a33d08bd200a22ff839ea6d5a73d131b157212369162849e04c90,
   [(8000000, 3591876420435298761097138654209751864320000000000086359742100000000000845697321093758642106453987210, 3592876410345298761059418763203925876410000000000057498632100000000000756984321054798632109583764210)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert43 : { r : Row // check r = true } := by
  have lo : side row43 0 = true := by decide +kernel
  have hi : side row43 1 = true := by decide +kernel
  refine ⟨row43, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group43 := [cert43.val]

private theorem group43_ok : group43.all check = true := by
  change (check cert43.val && true) = true
  rw [cert43.property]
  rfl

private def row44 : Row :=
  ⟨8, [0,1,3,4,6,7,8,9],
   choices [0,1,3,4,6,7,8,9] 8 0 564 0x33430b5f5fff871a266d585f44388bbd72fc6e4a1e587b8d1b643a2200d17b04050989ea0f876d2a54b7520c159f77788aa30d742b48504a9c51887d220c3421627f03836a7d63e25ea40ec9793340046ea497eb19a03da298773f72562347780ad280e36c7c8ccc5e223bf0833a07bd330583ed39f3169c2e831ce20cfa851c974c2b0f8e8c65740bfa012b0ea1639a32a2750c884c53459a12501448556a3f1e32744c5acd49d5981f38345d745cfb80a269f567ed51050c7b00519ab5092a267f88d43ebb7e1c7aa23543738c60413edc97b4512a1bd4410d862f816d4c2360e3084c367b45552998957c2dcc4b345edd6cf31a732ad4779a46835ffd8c347e548f5a1ac71d1d38af507a28930d43831c6243476d169331a20bfd60fc454b3e14574158ac4b4a582496ec369c0fc547c45c4c0ceb583411d34d8c6c6571041b7c0e2426d3691c7ddb42829ad44ba51a94241c44db25d37ffb95e44c6c708d32df05ad967c1ac3058b9ca388f02df581d87463169b62ab0bcc331218832a922f0c855c1fef32bf490c4c9b10d4849445fd18d7100a342c67638b9a0c3f6f8334d0320d6af5646b8123083c35677705200c7c1283047d3d3fc5408b8903842d6f055cd7291400d46f2b2de4416762c403dd203c9d7c18335dcb44fb55b274f39582731a229a42b52dc87a6c7acc919376132e44862483b274845fd5508294633ea38df70b14975c264b40f20d9f41cd2b020d7201507783775b4653453d0f74801c223f05b37a3b16a36ffb140c43ef6b03922c158c12048bda2563126c813c1ba216da5a4c5f536ecc3dd389d54e9413dd6eab3cfd74ca5e7c3af490ab59224344017d63cb8fcb517c676b7c794c8223ba220395ec29121e015e3c488241029c8c1c6473ed16ba87cc55172704130438a593234dd498589a7286945db264b55cf3971c8144236c52dd402404932ef4027a848c53e58f5d75dd3e7b3733215008ec8a0a06057657356a8fab2b447582874c06ec4f14489c45d32bec7fca30ac58e4406b72ab62d475520c8a4a5b9c2c41ac513c06123c88550115628eac4e6b6c33418c3ada11846753452b984a0b8209db8b0f731c6abb4a7d8952078a5ddc77da46f22b1a147c16f748bc0d2c1b7a7003689468647964043a95a4361270fb6ee599555b143972610b6bcf92d58f835975780a90c25d9278556b1c2fe53f848fd297a20ead284a987379521b0f4cb37b034788292c6092582b5693331f4d1b475c793a51438ad7873a9554877471cb8cfc385a9ce26ad27a4b25b44efa2ceb2a4402ed31d492a231246d8d0a9248f20f1a580b4112789a7c257dca3db31d5c98cb863404a4484b9d742c7c188d931b0b8c542422b5000227859d4c5ef43f2a553222ba1cd82ecf18738c6a21d547ec896c58c3787c209a67137dc24bb4512b71b27a2c9cf25634740a7b9b233b1ca4697c4b4f5ce99b2495bc9a549a2229dc06ac4f627bc48cdc1fdb5ed32f1a727324f366537cfa024c4c0c53fc30242f1c2d3a1aa2340c10b585aa3cf3056a136b95946d140714629154d35214333c625a50da71342cfb48a7,
   choices [0,1,3,4,6,7,8,9] 8 1 566 0x1b48702b10993ecc6d1a6bbb21eb01133ae4647941ea6ae88a8c07bb364c470275c859c9400875518c552659257347a303c80b1a9d6b7418641e7bee20e92e9a286e5e2c97f034055c1d94014138024110710e7c48f07d6d31764aa438a98c98173b0e9a3c311c25786206f10a799820706d313050020d5c4f0882b8883804b965b87442936b79db2b1206c117319ce99a0106a08fd91baa0d2b320a969432d064663041986b9c5990e1809577e9215d3d919b711ae264026cb037c85d7837308d286a762ee8410134a2781990526be864195beb45a813385dad2bfa3ea953618d82961224c935b80ff2194968e00cbe962942588a5543d129d162d801291f6039395bdd06ca275a806168aa780877414d325bc937189a780d398e0208e24fca02d146aa0bda7f8167497b5004c235089c8283f069742229054169f911d87cf36bc994653ae092c9321055da49c940a18a5a1d304c924d2290294b2169004f317ba86228638282f050c809d54619859d86496dc064ed7cd08a3130502b5503f00431569849a827e172006ab91270187904a95ca12cd127a054c235c03daa0dd02ae064d104823ae9702879e845694f634e449a412e8804fa033966008a8031c2672133b03a4173704e7953cd3a3d5ec103d2407124805ac1744984d1079873c521b927703b381fd12078836295d04eb849b819e8044a5b021c916ff502293eb865098200421110c01acc22b05d62562179606d295f437a4964b191d9777103e83640727e4b590d5937e88b884438867277820dd2956874a81b414c680c481e4048ca402056b061c950f045284fe01c408695506a21704e285f49840091c28582822a49d103a83c7983411a08060a32b11c5043f172481a804fb174c25740449a53fd0db8904237b9129810be66c99d6d8d683f7b84c834524ee219681590497912200623221901e06f016fd58a76296081802d323ec05a207ee561f860f21208028077506c8d99c09070787114e14b6a753847f266b87ac1390822226000376133f10f584380898801364dc1239872c6172151d93d034ce02a5a516078591ef171433fc16d92106967b084591d7a5fd841e00680058166898a82942b42483369101a098893708b7a19ca8cd156cb6e29346202bd5dea3af245629cb810500ff933509aa851528f486e1011605260231897b035f020e26bd8654828683bd2951d43690f7142ba6bea1a6a48904d118c7241223475878956f84039667049e8000a2bc28481354a15b8045099e828f2544252b14168913a61d94f4c5abb5b8083692e5108a413e059a294a812a053a6520a2224958975414d5896c0177911398c8058b520a1191862493492798d6d1213499d2a05503efa39810c890ac8218810ba25407ae007c199f861a276b8190d2db392e9826097781ff27550077b68f27b584af251411e3268c978c267c938d314b15e8d0ae83912272052284c0223e8487d53d002b22162139a034271c05e754e404b888dfa904d665a65210aa21eb08a532add5c885ef110434ed44a48948004e26b00336266fd2ab298b187d054a9065295594982264a145886e834f5,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert44 : { r : Row // check r = true } := by
  have lo : side row44 0 = true := by decide +kernel
  have hi : side row44 1 = true := by decide +kernel
  refine ⟨row44, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group44 := [cert44.val]

private theorem group44_ok : group44.all check = true := by
  change (check cert44.val && true) = true
  rw [cert44.property]
  rfl

private def row45 : Row :=
  ⟨8, [0,2,3,4,6,7,8,9],
   choices [0,2,3,4,6,7,8,9] 8 0 595 0x34e404801d2016449a10738d609b18549ca21d229d5d03515d75197a4cdc1feb5bba853264f459fa4a2d917075218e9b22b37b895fbb72380e4767d43a458d7032bd5fab3e5092e050a301dd1ce0173540bf2d7a338507c491833eca3c0390c3066c953a373b226d8aed848b8865695c575c23ec626f346c18ef51aa0d7b51d34523949714fd801428741974003544706579205568587f5d963b034a40d57f1b84ff491469fb455a38e08d5b315b0b8451073d8089bf3ca2186c4d8c4ca7997b60956a4f7d8752973404147c3f0b398d7e647be503073d071e7d65d369aa38c327c4777b11045214529d68813d4f12754cf0714751b55e4477da5ded9789164c36df99ed4bf47f9b553b0eb349fb06e4298757e539ca7df29b2c3073416d920c025b40f538cb2dd327a749e257878b6a178b965b03a05f3c857a33a486040324393d067448dd3bdc1ddb457b69d3237c6cea7cfb08241e5c045b0ef013b80b8c9b65832b8c9c2b0c9948290c956b257375ca4e701ab82d986194219c4ac40903475b1f342e2c4d448b63551839174ddc484867e4721509a2704c63775a8c1a3414d329bc13b456dc31339bb70e6c6c7244df122c36383fb24ecb5d3b27554d1f03fb33b58a4c0c034b0a8f1b29d2369b571c2782313c58f559dc91af93e808cc2e0c190368c438fa1e2d934c57ed4c74066892b303eb6b3b15653795146d81ab8cfd1b441a0a2864179c070317bb0fac11138deb77eb08658b8797e37d4d8d8406d227f20dec99943d743b0445ac487a92cd6dbc8fea6b5363f2176a07876d2b2ed80d4c56ea444320b894b588077a34056f7213558487a892154b5b4d0b4eaf31ab1b2c6eeb6c4a02cb89d353157ec5857599825e4a9d0a19d483c732f41b942ee3419c5544344b73975b1c62ec430c36d54fa3033c665c55748b9446bc9bbf30bf7798274252c33633041a51bc107465903cc7708a8e1b392a6c3386dd91dc7d2b6863118c365a8e0d26e856da70a44fa50d9b558a552c02c81ca45d0549b29c1b656360129a0d1d8c79f2330d8000432b85d42c532e5b5dc2850438876be342db24fc731a611d5fcf550b13f33dfa351f2f057d64440b15a3069c1bed92509084464c1985929b1d6246fc663c06ea905a477c81f475326ed755ac239249ac485261db53bb75ad16bd96dc878295bb1b9074072f021d946f9a7ec78aa44fb441183a7d4b245fa544d020ec5df22afc8c6b3722538c37621f2431b75a720e4d23f47c4c8d8a0408216f1d3c02c488453fd29234008428bc470d0f741f7425901c2a2523198c93c50e940f6a56a438b06b7b1c9305da913f5c3447628d2243939a1392400ad428348fda293258ac57e24d1456fc00951a5b1f8a2ce470cf5bcb4154116911f361e07fa3483269f75a02780b943200e33ccb0464326c5f4d816d088c2a02833d6abd5da07b725b2b101413373e8f66a59d45178477688f226b2b962b979c0c0b35ec896c3acb23e4710a5f6a4a7c284c32bb1af58c0244a24f6c8dfc828d854a4fa795c2667868bc68047ff58e8836c5412c7f129aad5eaa9ab2822c1e4c128b80ca985c749422838d734f244b6a80ea001c6d1503941f1c2d5a7c9819a83af442b876c03a1420ab34fc0da445c518ec2452997234a26b1c48920ce3093c6b33,
   choices [0,2,3,4,6,7,8,9] 8 1 596 0x2be334dc63c896e18dec9d2281b13ae2547579923d8c14e003282aa45a4290b09cc824b91d0e0591241b97181d5c4c697f8564380c710cc270791b3963510eed69e8534101281c364e3d081091e163e461898e158cc196f27e5e070988d171e93fc960a21e700f5138a476b951e98d114a9142484de049881014728c721023b52b29232c22966e792dc95d82336847ca5a7277583fd5470007e10a21119084dd02184d913d49749822281e529338230e2b693f66326c76c81c8d618138155a4b50d05f4157d66d6077613ec8788262e621295db240480ebc9c0896a54c5c411017ea89641e698159504c4ff96312936e4df81f3a156204c875ed332591b024a01d38985d09d88a4d316984603c318bd933508d2334b060f98c7813d47b8927b22c4068417209619894a12cd149c1837471497d3620d91af246a1868d66116a0844b9239118290a2e75d800a633b8618080b08f881349001a7e4051c1421d756681102f305b008b9d3c843d31427909f00aa82ffd62b8251904607aa10c502650460955c86f0194e88b11366e40e167e05cd08620880081d8724124529d0c9569295902bd27656bf97f486c49623b66015ec056e87ec092425fca6dd800b974b025223a01713187353da81bfa7a1973717bf11eb0417156a91d1a1f102538678d6e00992d23750fbd2b729279119d8c605e419a4896da00da87381f2a80413c0a63395be027613a99076a57a900602d809a2828581c916a599d7271201268035a905a49a120a902511bb09ab898885eb169e51c7026694c01496028810f207d1699217fa89678255016893d51179836e083b208300b40560a3ce05471450158b0157169a864d831464e921c288395000474f03bb8968890918b8892b05d61734407b1900485e81ff034214dba45a9813952d824c81400809a97425c298a9d8268847a89c16e685b88397943416ed97b2847502df87f71117d35ac2ae816799cf001a21fa99cc989f156588195244227a011214d1c4ee04e8959e08cf010ca2a6958926271171932c013f02c2020695f51793939486b6040786320972179e081995f0200d5287948c0063148919d6067c905098b2589515a8965242b30186193581a400b6a47a84b885de852154e0d86bc2b525fd53a681608549121907d54371452343ab134584d642f4015514948123d93c00d614720405859a00e3133e86b11114807229c40734033607ca145d17f8471d14cd246045156901c593269488c092114117913c928f89add887c80081a926e91668a12b995dd1a545121596037a946ca39357d5a353110a0452090602b10851102c9309d1d6212d1704844e23da01c5875247a5042e153c5590972394c386186337180d951b21f553fb8713b40f01cb85ee837ca3e10784176224e5327011ab2038a52d18a9a51d807a064014eb43b1002b059247b081a2a0e113c625a954bd87fa264812a90140849fd945163e0878022788c3179c80c4c20f01e019a645ee13b316c1154c8061886c80e785ed114597629024501411831118889a03daa34890f1127b05bfa7dc89d7994e02499515866296f953ac530ec224a376057c80589042085281a2076982de822751d4925d089e33968680d582453dd2ea940f850684a6848c837a081206be870e08c507dd83e31278d12a0,
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert45 : { r : Row // check r = true } := by
  have lo : side row45 0 = true := by decide +kernel
  have hi : side row45 1 = true := by decide +kernel
  refine ⟨row45, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group45 := [cert45.val]

private theorem group45_ok : group45.all check = true := by
  change (check cert45.val && true) = true
  rw [cert45.property]
  rfl

private def row46 : Row :=
  ⟨8, [1,2,3,4,6,7,8,9],
   choices [1,2,3,4,6,7,8,9] 8 0 584 0x59e538b048ef52256954542145251dc25145359333ca1f0d84cb8954249b8395637b960d163c37d4514f6ce4669c0255887a24c31afd51b4015a431f41259cdb13e58eb499a342f46181483425f8732370e103e374b34cc267bb99279b54119c7d1f53aa4183500c541c0f149bd4164f2d239b6b259d5e746e3b8b487b4574c363cd05f15d23487b951f94d33ac200255818930b99151a9c73e78e6f87d4908f05070e153f1308af5b830dcb783a59db5c170d25555c09cb2aba9594061d87bc8b64625291ca83cc94da1cdf7e174d8b229083733a8f06345a1c09c239fd520c64d359831cbb84539bd757135d5c2ec336c48e5f216557ab6ee5934a17fc5bfa1a3c0feb1d25827595006eff05b30f658a4c07e36fe7330d41ab63b0860505cc02d43ed448978bdd7657623b33f30f7a6210120244c41463551d3f9347f25a4b58ff887445f44e1d8d409b7d807528c5613c88bc00d47bdd2bdb9adb20a2747c168c958574cc18ac23ab00e356fc90d275bc04ec5a82426c46eb024d6c13224386e3488b4df353c4544458cf93fc037558734bbc66943b64611c39cb2d649b651c17359440f77d1386fc206c31cb87541b847a0425b4193d74471dc48094753d2f4300a4129a8e1c116571541104291c4a65830b7c6404d4447473bc4b55114426a478955b2f729476fc952448d3161f902513bb0ecf61ed6ebc8c7543543c3c218426343cdc0b55772c9a0f1aac709d247f26af77947644931076a47e733f5451c7131c329497134e0432038a355cfb2d8d3b147897418575135ad3738b28b566fc3ad41e734bcb69c45437425b5b2482538b748e3b3c8378bb1f3c305b289c4eeb0edb58ac34b43b0442ac4f3b0b247583666c8e1b1a0b06dd83eb05f415046f9f1be4827b61000cc38bd5331720cb3daf07d491752afb1064621486833b3f172d8bbb028c233342ec2f4b9844834419d4164b4b3c5bed1313332d1d3323d3140d0c43073c96f3661c58cb72ec4c9b4de50b1b5a3365a316cc3d23611a1c349ab3959b702d472333577cbc00b5641d68934dca7df40974824338cc77fc045b0b15319b329c35ec376363fc493496d3014d5e5d8b8f9d730fac4cac8bd36c74142c5044560c9c64085d80b8984b9ac38c93864c02ab020346743b7552d327ed7e5b1b6c15b3214389f5507d19cb9cb368b083639b9b154c0ddd13853efb82949a255e8b19c453a5244b12449b3b6e3d72f86883520b34fc1e0c8eac67ab431c084473b49a970ddb96eb59fb7d043a2323a480034ddc8f9395bc331331236f247e6b4ccc767b48f7392768f3375c6f441de56a1f605c375463dc8ecc0aa54a4d6aab413c6aeb3ce4078f3c531b4b911c6ff48dc3346c4923881b59c354bc9d0374c483d5854b4607571b50c521a4704b6ac4288c7dcb98b463cb27bc6a5c51732c7a8914519d056b40258d4c34cb245334630f7c1cc400d253930bd056a5151c7c9373fc130c5a375ceb5a4471731754060c82d8705c4f0b173457fc5adc93930f5b06d32a440a8c8c7b8307934330944493942f3073478485bc0bb301ef3c743fb4111b67ed4f4c1f245d973afc53b41e39107414f4787359c74adb4ac44cb44e6c2adc3f6b412b20dd6e9c8c647ffc,
   choices [1,2,3,4,6,7,8,9] 8 1 590 0x6835202905896cb634c0806588c151b3656265b15346640b72d955a10e419c1157649b5e7c99340668c59cc058ec094a8ae18e5858103a24826a7310457886b9428a3ae5015446698db8462562549b191108794205829c41458e26a051987cb831e0150801c006289a500399524812cb0125873a1ab840ee58704a0894f1954506f054300fad1d0e97b044a04ee803f43830620805089a7411393b49237652ed531d8c6883ad57d928b679b073a544b9238d427813e4753037424b2c37f6159c311c871973e13c712e919d2535fd9d7821d13e901f494348032e60eb7af27f6856f99d00958821f1864071b8011a70c048217d79140053ea6e000c39628941511f22106a8ec128222501386858652ed55ac111e1703d00ba070a75641dcd3dcd8bc15599374849a01c604b9d772060c99d3881fa2f38034a4d6285b14509787d91d810f885c89ad0640833e80f567fc83c4597d138c03f611d811010226c2f98344069e8590c701914514ed942909a095da88211693e25d179f82f4204008d606542920081a00d983b190e983c6498e117f92158294a720865727f5000c58bf86fba9919809261783fb89b893951502956e06c0871600a807bd21f1668e976f12fe18ced8e6966e9949864648d68007103b867c22af2079034948a203598037941d13f084ce1597883790040148852c8660133d002392de9128836905cf8249a8a5050740ada8170704418b837315d2c456949902a404200430695c817159c1079c04f592ca94bc94940456186e922b81fc198a86a908098366873f8933926c05b79288175602d901c1813f83f891c5a3cb0661a2eb910a974c158391f1a8cc86c2120d056d96e904aa9798167a105f18dc193311b9076002c28700142c8158858b971a991e1605a61e13ad0106c1ac90a0020b8232068d9175407b99689113010fd1a805120166894d0498858e8299a39e061d960d926e95c4925585c8919606faa16d1547901a02dc42ed05a7818b0137146d128a15240406899b917a81baa82b0662083002ac879e801186a4565ba2f91924988888c10337278fd6b1109e10dea321003086a994fe175f1136106f93948866804c91251244236302ce87c205b185fa80ff959283569238471113b709ab890f1296e0a1814216851770817115bf158504cda01f90aa10c1017a14b206b9a3ed073883a08419101b05acc042829f1353990998b0901516aa140890639258896286b209c991da13d3883c88c2890517838642816091b20152584b97d28990825617aa13d907079693a04f08d9a11e935c9218220696ed05fd523a173c832e8952084f972580e182ddc1e307a20718936a28ee04cd16e3116904aad0201936883e8096143f194089c70089a4ec1667d02614b788dd81a5102f084d0432925a81d40083957589cd946084e71900149307588062023359b48263c6ef46628792193f040a817687cf12a70740c1b4d12f88140201294185aa98f0107a1220193516d68648c69f812714b69622120394d11964084dc3ee14e182cc139f131882f1034ed8bea893072b928609a10685a6c416b300bc80b4876518bc822513d812a08994982a02d512dd85a4082d113f1541950410cd160d06f3161f18d8977a974905d216be955383d192e88,
   [(3777778, 9582437160, 8952437160), (8888894, 6012347895, 9210854367)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert46 : { r : Row // check r = true } := by
  have lo : side row46 0 = true := by decide +kernel
  have hi : side row46 1 = true := by decide +kernel
  refine ⟨row46, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group46 := [cert46.val]

private theorem group46_ok : group46.all check = true := by
  change (check cert46.val && true) = true
  rw [cert46.property]
  rfl

private def row47 : Row :=
  ⟨8, [0,1,2,5,6,7,8,9],
   choices [0,1,2,5,6,7,8,9] 8 0 591 0x723d76f157e258b2869c93e74e0780e93acc4c31401f710113522bf889a592ea2a9f57b810cc714a0f30355189917b101ef52fd903c1733a5b14950b2ab0430892d3334b4aa4476436e34e14831180a39c271e05242f813c47e250370b3016893aef13d439ec413413676198746705204c8c3d54723139192b4829bb8d108ccc2527335b364b419434c02daf592b7b9a4b894b7494af62988d3c41f563ba32895e923131386b35ec059b329559993ccb47a3906b51903e0771330e291fd322af9ab00e728e78554c4ca12e5156674379081d2f77550c7b12291398ca69cb2d800cd26a1b3e74928115338fb304f372ac528475e314a4966d2e3f9203997b2b63677865ec962a2a180ac3970c2252668f17f454f858d329c8822527881a5d362a7ac40f6b85f18e0b8fe71033993790b008834a0491d5486992f3662c9aab39e4512b2efc1aa9469a900017653008397b5c612b2343bf5e6b477104284db71c4b27c84d14605b61c9259d15133bbb5a6300a3674b42ab525959e463748d038bf47b837e241da966f03a092e3b5b0b7b50248c93bb4a6409437cd8792c908c48cb26f45ff012cb776b06e85a4c42413a6a2404092b87ef8133059240c260243331405270336b2b2abb4d227ebc990b2a3c7e0585c752cb388254979d2f170a56d269d543eb863319ba839358688834083c5f5b45f14bf44d2b63033673946d8ed3709b8cbb6a92357a60d2847c3feb0be4995c72fb0e5375813e191f3b9c232e8940832d5f681435701da372541483682c96790e0498096ddc10b18a1b7bb101c373943c633459278c5e476b9b768907d371b46c807799337b4bcc24914b7039cb6a6322c055f800998f4330c84e98864f1098738374c421948ed97f13989440ed9534423090fc1ee462d3452c0a1b8c3c87a884fb6c2c326378c895eb9c530beb79180a7b786c06756b84968022638af30aec93b310cb8a8c0cfc22546b2220ab464b41a205b36cc38bcb4fe08e07071b88c560038d7c539b564c87903ee12f79312b40eb265b5a5f93432ba35cf89d5b29e32f1c1333416335c4311c60849b5015a8118867ac958b96fb6ec95193376b79fb860c04a944d43fa94b2886e376d10c9226434ff31e64779f676c957b54ec21a7654b59f881db4a730c8355c83ff0370c753841b476579d3380798d5419a44a233f8a5ca444015d9108234a4c48ab0e91193b49332f8b047c21c11995665470dc258301748c97692d6e6c004b482b766b87d78114324a14929133911036028c539bd32a540b2b225c824b63dc8288632784f390eb9b3c435b994b65943590719c50636e10011b8333791510715ce44b34885070b79a887e4a0342048b6ca342c44b8c26742bf3996b2413823337eb58c388ca8df846d06c7c59fb8141218b8008209b05d2546d0acc0ea37000380b30033b9402c908d25ecb02d85fb433b97f937f4411d16e241ac27ae327fb8bc87d9a436a4b980d2116318f239c4b2593477472422c3320f063ca978365bc851b66f436db7a8377838ebb1fe976fd251b224f8dac832456dc3aa70cd53a0b08c376044b434f8035195dd32ecc29cc6db288fa6cb35d299a098fd3035c17b258fb315b8ee3603c969b9ad364b3182a841c3d44694b1094748d9d4b17102357,
   choices [0,1,2,5,6,7,8,9] 8 1 568 0x881622027373040a704227936071500539416e0122b83f607f1c7ebe0cb412814314740a2fd40fdc86600fcc2fc88cea62624211718009728c5115c91c7a11c1415d9c1000125c1996b33ec15a64652297d408ec1e0b84729b404e1c277c3721714b3193517c9ad408c84bd889db456213bb19980380725186518a6c963b087b1b598e0991782aed00fd866c19784141815a79f8043b62f0784a10d9595099e27a715b7584a97bda03c300300d9855a128f95d9894d953a1031c13016b291bdc1ff978fb212345e34bc19a8a8069027b90e142427f2069b146894dd012096774194a85d064c959230a4175bc82d81f292d82981c807133c3384110721d32062a5f806c29883937d394181c247afa76da1b226ce1751a2e6b8185278a0851525a848a69d36b0a3eb0920d3d5e5dc81139383275aa996926242fe849f117f9834b89010c59360092c1932450aa527904b201eb22da73f23eaa44f1950a403291d171826bbb8ff18ca1021027044a9905802fa9273a879807094c220da079715dda6b3a44727dc24fa211838dc25bc93bb956946f7a552a33627a59264221ca89e2774447723661195a152a210a41984ae950d970f276294ef181f9124255c25a508d710c2095a161fc1b81633205113a0a2d39422404d16569627a00cb952215414be08e29211b69b937e971a839f923f1881839b95321820a4e1052c223812d6c13aa48a20b0b1ada2819802918da3b1a2262104a1dc3729a719b8a02181d335489f25b894d627611083934693bc9522a08c593a212407ce182116509585230a29c490d644071967223291692153d45516e4131305f7247327b81550039d445a449e12ae164ea931090995f9a6ee217d92bd156096fba00b07fda0019039b8ca94f8b60b1396161991d1a9558858879f21c383efb13d182395cb4542a2f20345107f856a969387b6032692c2c0319643127ba20c161ea256a21ea125a9d442c7965da71724dc180151d389cf354c1582d405a4a1198c09c9c8d508f6412e108d067c2336b18c18aa16d2a3d624f1321f132b014e233792911489214615610687a37b84e234d0802099cb17ea49a5286a2684a0e6a01a37fe9433885e902d0715c697959b853ca35b40e793baa8b114af986338999174996054d3263f20a72090c64c120c44b3363e18ac29d49506c109295b821790f3b9b2007920b3a3ed8960856ec566080f957212c046c815ec286c977ca01a0743216e274c85c017a5c4e820dd26c644eb9468a1d6134217bc91b11026105e250542abb701021018e31356284f92539800247c48c4992ac48f96a0a0aaa5f9341595f1249b974aa74694fc16f9180a07f020f487e0a68f02c4a853a0b812c6866d22373937829395e518b6b71e220d9271a607269627a31725a4db887aa1da2956a22e89c38974b08095f8967d9070c83fa7cd23cc2381a1efa565202d953090799052139e27ee9138370d027a93902466925c85179163a9a3a19ba3a5976f15c1a33aa1c8c0561186045015a815bb208292e1805ea90c93da14b717d8b0ea189422e48885472729d214f1b6134511932f17d7160596a9381a288b9,
   [(0, 4239876510, 3429876510), (1111111, 4123987650, 3219876540), (5888889, 4135987620, 3415987620), (8000000, 4123987650, 2314987650), (9000000, 4132987650, 3412987650), (9900000, 4139287650, 3419287650), (9990000, 4139827650, 3419827650), (9999000, 4139872650, 3419872650), (9999900, 4139876250, 3419876250), (9999990, 4139876520, 3419876520), (9999999, 3042567891, 3419876502)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert47 : { r : Row // check r = true } := by
  have lo : side row47 0 = true := by decide +kernel
  have hi : side row47 1 = true := by decide +kernel
  refine ⟨row47, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group47 := [cert47.val]

private theorem group47_ok : group47.all check = true := by
  change (check cert47.val && true) = true
  rw [cert47.property]
  rfl

private def row48 : Row :=
  ⟨8, [0,1,3,5,6,7,8,9],
   choices [0,1,3,5,6,7,8,9] 8 0 592 0x75ac2c1136bd206b46850de0822c3cbb781b791b397955687bd55b319247378466955dac2e4c49ad22f467234fcb04c38413903a75ec039c62355e2c42db37ad78713bf12c596cff18ac1cc95fc542c167e81bc00fc578d012150c3529747e8c595014905ef24e3d13677efc441187bd8205592a1a1b775b20710edc7768177b1a67579419e09c78268b004c70aa726383117f8d6d928883336b742c64fc0d89201405c553734b7385d83c5c35c53c98978d0414306d8ab82a5c2cac215b1d5855ac08a479040ee1140c4e6b9c63862b762d00a306e456e84fd27824933335f3686a621c622c994302a247e95d974cf71a033c9b569d41c75ff7678b4fb328c87184389303e589e07fd367bb48d395fb1f64226a06629874916c7b379bac0033169a11e346e2082422b478fa277b1f9917a11c7b25bc24ac3f273005363c02648acb36fa20e943741b5514f838737d1f66a744a56b290e2175159204506c811c26ad3c5b550b5f39954c970b532a47b0855d502404f1518a48655389495342e5138b4eca40c2453d121377bc45278e7927654041827b8a0a4612042a0c6a6014667449c2500552832e2b470b964d415167757ded9ced6a318d0b083d38f99194738012bb4da495950dfd7595180305d5061152b54d835ba845535d338f5405054cb381857bcd3d730f7b073b45f721c28378119386a41e7c637a5ecc3bd963ef98b31a920122879d58034ea2573c8c99797f54ca757a03eb79fb41a23ccc8f9d42df3c0d038b668d2b2c75eb1e24428356796dcd6bbd7f638653563955ea508b21a42d034ed304b2093c8fc24f8c335446d831c28d84519c7b5c0ea07ec9446a02d82f7564cd98889adc56453b231f3b6d5552a44e2c6859902a2a2a521576742e3857606545705b7e949ca44ec47e1b692d2ac49d49391a8632029c7535502b9ce210f33809950405e281ec83da33021d84893c34149d043f62475a8804189f34b3422c69da42f9011c0a040fe4091749e35a236763488f678d8b644a7315d999fc5a7466fb8fb546c28d5d2e32750b6d5f3e0194840334833a957d12033c89591436b41ac3346a7e854ad510f513833d8d742a7e2b232c95738a7387242b842c6884aa9c940b05578257dc0bf450a04b829a1a7cb965424e38114b0792511277a53fc570cd61d389b308f01d325f8254d5779b3bbf8674534b6d79086b53b30c4c207563cc051b41ca1aac8ddd275c5c2c29b53234419b28f4153a96b4286222846deb8aad035a456a44d558f4198b6c5b217b113a56983bc76e7519321773691d35b261f36c0d4cda8b3d73ca6a94552a7bc368ad404542343e4c0c7c24050914914c52fa1829995491ca1ad4198d3ebb1a8208ec47a36ff5008a19628b093cdc8a1a056d3a2b3d8a5adb1bb3655a190279d480c3121267ba5b05351950cc58da0fcc45cd71ac0fca28da5d6a6a375d4b8a9948ad0d02184c4782187f4037249d8b6b97b403a262323695562223c33db3108286022ee90d189c813f7200315e2249f234fb9a448e2942a277321a6b057a5de223f230d3364c906794539713472a9902708a3fad5485417b440b16d21e30872b7f52191f1ec2257b4a5d4d5255c5777a699b0d43111215fd6489641f6f9341db1c0240f86b9a20425ca9760a,
   choices [0,1,3,5,6,7,8,9] 8 1 585 0x672c957c91a30e3e6ff1987604f56a512050351c4e3e1d7c985b7f216a5d5f060c081aeb12ba44c0434030886f8491617ea86cb98fc0667e2f29872214a82430892e60542a21375004fc2f28430352eb9a4b3e652a8c071166c9395b49ca4eaa82ca112984083fa1988230c14b4c37a060900da8036979d980ec6c627bb0642984491ec41a6a95d16cec09a992ed27494ec88df93b1c49142adb4aaa80412c511b48947e9c0866903f834db2227868a61b1a81e202fc23b908b060f293220f0141a4407972d89d0197858261255c2a2378994c025131206853a4833a437c7f499bf2465321726c4810013f498098826889904db18f92375b6f280cf1766909a066e1314b14e39bc232011dd9061c855902d15779520090a26fbc6f1845951f72073805811ca955898c8212b897b17770473c3d41808121094dc06af981ad7519364992c246f1647a268262a1029107214ca82a381f4e97931bb423a82e6843b059788e493bb94de22d1444a04770382d67a91a384f2a5a21590826da283956a098d866606e2849ea65c246b08f210ec096017a5e0641847187628f78886136a81ab888794d623301272911a02ff872bb6432059a17b5513251996df84cd874cc209186292c349ba2812154c07c0007797c2917fa7cd943497a4b11d071120d1a9cc062783e818c58394c106202c84bc87c8143ba5c19416048db778883e948f0047056b8048998f84cf20e117432656b75517a229c5141da85e03cab5650511111a457b83d919c6098083fe284101f1a27719ae01f927c411a5143126f405ec07dba9760441a4e50044a6b4894b189b10d3833626ac264e807c284523a3b78ab2b9315781b826f494f1a14b14af994aa0f793b6a36080c625a013b5b8b8b035099080bb872aa00017b2a8310352a50696131901084b949d048208f998d50734188337a524611540496487ad86ca221d96d0171d168509d23895254225f9a5a5397e02c0350c173b172ea7c397175020a67ec09c48c7b3bc983545e210f115f0049492038884a5ef00e519ab135a02fc993926f89675915399ce476150cd4781a24580ebd530062717fe49d413a727fea32a2885805c2540b13313b285aa02ec10b72528a54f2715998683c513cd05c2995b594431eb12981188a242047b051e816c3462a09d0467a0dd883c499125f3a8c905360404370da41a033b34a2a63a880789a538bd878c2436b88297bc03f985bd0309017f0568a5d912148741a81f001880e4295a872228c418a2b19b972c09343342a2ae906a870524ad0735019ec1fa343a04efc01095fd110f23e0a1970481410c41e453ec18ee047c391d02fa87b1128ba12415eca2efa97bc41821c101eb86d1831e22e4a2cd869411699596168e2124418f1878806921a0a76e8679c2df112e24fca15b282ab831a262205da630297297dd28a7247a0322945b2786882d84cc47e004b7203ba0df077ba682a16c84c6a8cba79901b4000325d3825ba376224cb7a10921b8bf01e112b82864b41b083897faa0b3179ea4048732037125e30717b1de861583869521469aa93ac5f2e126d61d01e90056b7ca900213852061235ba15f0512275e846121e1858426b12171a7f820f807740486231da54ea40ba,
   [(0, 2049876531, 2419876530), (6888889, 5134678920, 9324876150), (9000000, 3124987650, 2314987650)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert48 : { r : Row // check r = true } := by
  have lo : side row48 0 = true := by decide +kernel
  have hi : side row48 1 = true := by decide +kernel
  refine ⟨row48, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group48 := [cert48.val]

private theorem group48_ok : group48.all check = true := by
  change (check cert48.val && true) = true
  rw [cert48.property]
  rfl

private def row49 : Row :=
  ⟨8, [0,2,3,5,6,7,8,9],
   choices [0,2,3,5,6,7,8,9] 8 0 577 0x3dbc8eb560f06e4f1da438a53cad7fca55d9254a088399cf437c040d5d3a2be5922822e365579a7018ea08236c65114f371d5773351b93e4692461e48a3b33340b2342033b193f93112f35f27ab54dcb8c2513a873fa4ec184734b542275707a3094248a8ed7333b31a89ccd6b457b1b24128c1a56df70cb224c77e024d2020b45f82b6c613d32f508dd1dd2186934022679574f70b59285799f1fd4674855620b147778051075ab9c0d891711ac54ab5e875f1071a17ae32a2702e94a5471bb96849a3597fd1bb83754850a1978503c131c1f043d476d6d621c338463ef3b935e9478457b2c04f94682417f0d5c224f292d990496c41d1a351424cd5ab840c567ba83658555137b3fbd389c3f8f2da24bc04e553a32581747ec36fd30784481589348659d73936d63fa8e57172101146e7867b4063899636c55734554a40c83363b6bb062d5435c154b93f369ea28341e3c80ad7ce745fb3e45465a786c3d35246c20c28eec6cdf36a345848a9f423c09541bfd3a83112456ec0014473c5e5269448b3c83e266ab2f339297508b5b8b07ab7a8f81bd536483cc48521f343c15933c051710ec4de246a5972c5faa513076344a55168d970c99f45a8b252443b776d251342c8b59ea53f305a375059c8429ad813586bf3acb46281ec418924f6a21c04ca7439a826230e30a825c841f55395711a7765802ea45b377d46423353218134a7c2d0400c4164c534f27ac5ffb44e3814b660d26f1220736545a0d448391fb67ac10542083669a522c75bb83fa846367d568f4402a1aaa826a07642fc44d2c85da160254bb8e4a578412b975ec17e1888d80f4324431258391320395d332a3085c61c70f6a55b207a45f3d0ed576fd179f1c85298d6a7228f28fec1f2a58121c62702405429b2584ff30c479e5700d4e144c32953a56b239ef3ef4342f28e37e6f980522341a3b51bc500c2b5a025a378d6b5b4e8438cd984462bb7b5c00f40b128b822a74414a1c0c2042314b45017ca46ad523f49d149b91261d720d60282d937145221c00c289257ffd757f8a1c1bec807a36250143465903640a14453054e2015a6cd2598c29744ce42dbc73447d4a750c47a4476d5e259a0c51a275356e6d3c0402ab10c2295c073557a74df8350b0eca643b0b0d77f55d73561c662461a227ec293d84183cb30fec11fc7229612220870e5b7c94745d76a40fca530842cd160a483202f23c9a428b91249b046495211a12b44af52003043c596c76a1045b7a5320da77fb34528d4476f150846f9c30ac0dd4291b514b21e75dd44f7424fc8717186507046ecd094a9572906b048a19f97f723a2f558c060b90b9687c8b5444b3445921e46bd569c4917b10aa526c577d8c5d815b27945fd20f84674c5ab4274a23bc3ff328228b4407d3778a13a47e02565a03e432bd2fd46397742b3175566793c925d33b6b444224bc6112381d53ec204b520107945222969f1b3a887c161d03d42e334e6c3b428f8d302908d47d15068a2fb44b746e446282412261b90472265a3fea83621ddf5e626ee2992c56fc335411e299b278c441dc5e336802482c84446a9c179a66db48cc65ba2d3383ab3da371632bcc051d67c711d8,
   choices [0,2,3,5,6,7,8,9] 8 1 571 0x5fda21008f188cb384109212735065203f722eb06b3c77c0320240cb0b804d7529716fd385285ef84d6924f2482848730d9354687dd016a04fa369b81a5a82b44eb962722bc94fd24fb52f1815323aea26b9030298c90c9a728a5e6a996b673533110ad917d887a074ed4be8483394e02db88fcb06c227cc47617a7821a083fd0f220f490e36937c1d9964492a2039416a3a51016e7216c28ee87193317d61381855009171f065b004999b133d9069bc794b09837c603fb8405263f281bd5f686e793d592d9b13f1003d93b065188e733750407b03f08505995190e01ac2689079fb2c906afc806c1bc14073146065f231a478d33c7c920477788d989b514e9c56da511a0f987aae893826e90335364951495ba038988f285a6860d91ce490281ab84ffa66b29a3d3b008a3819786fc93573397050e05bb19d6895e834ec34205338603a161b181a51c898125b641b2855a09848017075a280281bd83ba1852154c38c98789a3d391a8173a916f983383f207ca0502557e409b883a80bd830984e9813696f581339641844d99c38755852800f7809c81ff07835288a9bb11c5e0c493da812801c286dca957559d0349864123fa88cb059483b887bf093f13de22be039fb07fa3c017d0029a019fa23f675b81dd06c808092539250293d2811d11e9254e00d7004395f485b88006807d96d68436874d105696fd815727e905ec01bc283727e7d8c323020464298903d851a15159a200008d928f2318937120e6a98b89bda914809f02fa0637037e89ab826781d4801c20730180b99d9445823302c2039c830aa70789a8094281f82928815da277d92b8550a01b54cdd31c972200eda5be509382d5143a44f597d1062228b5067e848900598005a6c48102a6c79447a8d65038a167b74290f5080a25d433cd076d296307ed081141812620a32e842da73e94f4035285c656762100176ca61d01a512fb806d064f999907813235a0c787fdd8dba128808c0039941d219ad472071d267b80b4b1d302eb819c076786b789528242397300d2843ba4f9828e028e238f8920a19823e902f5562c045512ab886c07589435258f1448227808058520a836925482eba62b940f87a82955a94a0915b88ab3a3892e1166c34fa24b15f7001754dc83f582cea6311960a3a7968e91e1d8ffa674234ea0cca7ac0093a174253ba5760650812599d1294190b7889919cc84aaa5b186a5a1ad92df8076a6e6231e83a6175989a605ff83e0a7808698d3e3a72527c6988fa617a257894600395329a28b88b3114d094b18e9964b07ab805ca5b6b03e972702e1d48198fd3778a89607aaa227084a21cd093d9804a3d3263d825353ce2369297a01f5237a21faa50100b921fc26bf2494066ea17d03f8971e12b885ab995402db12b008e7a4702203285883ee93c62361942a8877b97fa0d682fd9187280885a0870125bda89612bba521d587075d213780a91503943d02342734a1f798498210278da57a00a580ce98be24bd250a9867095f8201280196b5169504972143a03b2359a8aa813b294c175a838022ff25a8202318b704cd0329192118a41989855aa176833d087a2748812e2,
   [(0, 4129876530, 4319876520), (7888889, 5134987620, 6415987320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert49 : { r : Row // check r = true } := by
  have lo : side row49 0 = true := by decide +kernel
  have hi : side row49 1 = true := by decide +kernel
  refine ⟨row49, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group49 := [cert49.val]

private theorem group49_ok : group49.all check = true := by
  change (check cert49.val && true) = true
  rw [cert49.property]
  rfl

private def row50 : Row :=
  ⟨8, [1,2,3,5,6,7,8,9],
   choices [1,2,3,5,6,7,8,9] 8 0 559 0x92b3471a040b1be32ebc878d16e89b3b51d02c62194f0f99740a40cd4dfc230711ec6444509d4c845d270f9450153bf2108c01049cb536ff2dac816f59839935662d86259b64396c97d4209586d52efa90f45a7d9120175445c541743df72048684d89359b4c48c36b2009ec6af32cda1dd2885d65ed80bc191b236b192a6d8478a39635719477d7219b64d0247f626432a755cb71ec397c256560f3688c53c3932c7e2c38c38ba04f48075704f70bad595903c193a36c3c0fe24b4f15001be26edd603d8c830f5f6b5a061d37d33aed3fad83e44d4233a36e5b97bd9417507328fd94ac82c7124c3c3d4f7c499307f332b2483b784473f492a83a7429a50ec219bf703446141a4a25b4453506cc0a8d144c2ecc02af733c661c2c3410139a13848d8b3b1b3d94db07b2592b482a543380aa0eb363371284688f58db6f0455b561fc802b29e41a6b33640fab3692024d3a8b44540d5477a437348943861a6ca4518548bc6c7421b54c5d145c113b17fc0d3a4293742c3e241bbb477c7d3b766b852b2bbc753b170c676455854a6357cc681f75e395e76c523c94700c1dd5382c54f45cb55773437431952ef39bc4237436bb5a0310152ccd4db27ce40e2a7014761f17676c4b97146bd491430f4c364b27dd93b41b8b15ea7363949b50dd4d6c74b786dc21e235d2696b51c200d36f141b3a681437ac2bac0be4657332ed69c461d41ae463879be3967755443bbc0a9c110b066384cd061b225b565c7fd3705a6242018c3fa59a0333ff5ded0e2d279c7d5f956268e486c532a349d34e522e6577bc0c6b221403dc9c0b24a42eeb8b9b7a075cac45f3147c96534cdc1d735d972de7427a117218e465533dad38cf0bfc8d83723b346430330d1524f411a44b378bad5754176b757b2673629b05d522674e2a613d3ba4849b54631c9524723bdc2d142ae46dec089b12b438bb6b4368d2805d15257b9d436236ab8ccb43dc92f4552368434b355edb7bc31e8373bc5d7380134fa717bb5c6369fc2e2a5c9717c710456e836ded406a486c914a1f0c88dc874f3ebc1c8a3b3b150c6b358b6340ab6d0d5d3212547c2b465011ca94eb95d4679b7b2d903a6cc33d2b297d9067563b7c6459748f94900460eb3b9c939323a46e8c0cb3578801a48a74916c1ab2931448d4796c70852f078744530356643b5c310c8d1d74c36b8b449c5dbb1c4b50ab56dc26c44adb668d47653ad32fed03d4206849b4473368276a2445c308143d1c11fc888415940a0b883c453987db013c188c1b2299fc2f6b383b3c6d24ea5e6d02ba3a652dd35fbb3a2496c40c3c526c51ac569b2e047a2a8374409b24b4143c754d8e5281934bfc242d66939469343c38034b13714392dc701c397378ab7f2424e400ca535f6a4a039386ec7f3c56fa0463670c9bf35ae47d5c63d40687851b6a9c8d0383427403018a06b2901426eb60ac841c231c5ad3098a135c20048768233c8be27d9b06eb80dc56744a82411c0362765c489f682b32631c338f342cb441bc85cb356b8b2d0d6382d483cb2db33a3b450c8bc49a749ce234170dc4,
   choices [1,2,3,5,6,7,8,9] 8 1 583 0x187b87bc5e41505c0a2495503e722bae480242f482a4999677ed8ae694644a0a6ab87ad05bd178694979099574e291fb9ac39c410a464ef65ef12aa02f322fcc8139887919480ba8829e4eca65c99c0a295189c539c001841a0d7fc536f54bda5a000c091ffe6e780d7124ca93aa93fc7b407f0971707ba02d227cd16128290c90e85980628c3c055d2800ba2b7370a134b830c11fa8243382c082194e2958f20a613a2b1e802b582edc11c61b6243e051a05e8e12aa37202f39875918320f3000721418428a3e7977fe2130828689a066618ccc374018f3079d891a36b13a821740271a0d806ab119410a34733808116be915b07bc839344d7670254af87ee032fa6e698862030a465828441c3c3990616441ab0b0c990883990152993800203a105b2468e09bb02a0d3aa07c50842098a804a116a222264ff038502f113cc02688539021724cd993a04b0074487ae8047197fa10c12a908f205fa095f0738c3d701b505e108b6130316b20934032ac05106d70191040d06e840879363493a83d6950c019797600525a19c85a5945790c8d41f872203a7808e849cc3cb540e81212031886a049b9935426da41e865f0843e05eb1e5c84d032fc56e84378258075f090915f2c585474306211345879505d8c18fc97c070a07284336090107bd8057805414e31635032d05a08274889d01af84ead6f822b494a2e0d100c7d950563cc2ac8250b492809594e4081aa93508810392d3f8c416988a860798d2016511678595a4c257d198f5987506fd8627034c07eba04e836c0640d2109279281e02cf89a7a86538a0574c831405d84020858087e81028a45586cd12b804c705b0d2090459939d15c004c580f0e87088d007f02729885a97d8a5f3868b958224b51079124704bf561e517397c116330537c30513c606e40401859a8776c3c2c88724e3282586ea002a818390d491c1c74817c1c7460501931b9889514499bd148e28888965c6afa65413edc24489a404b49084157f897714e726d595dc216312a847c9c463c31d85a285358206a4a09625022b07dad6091741886ba0175510c64185c6143d954a498b810685b58504949e0225014b908703379873b331c012a47c07df2570949501b810b733380324025e839e184b91cd93e198ef056680e452b080f1848bd6dc17bd18c8c01822f0c3d8467892c9946218c7105e12e79184142b805507938013846316af038f08e30390104483c406739067971194bfa6ad955212b18755c5b3a3f1928f89b1294890ef134803da8843109222292640971e82f502d60420c94c83fa047792a2190a940fc16402b38708174f88c1297819b015ed13a812c2809b8499c12399159142580103be19bb877c854229c3125d20b6054497f905d08524948c804e393ad55a412d005700cc12320064a94bd8ee87b7070c177098db1060d07d9243147290a1141da539876d01a6032524f6811c94de0853212c95b80920880e82f6935497111702029e21afa4df001699738191892b83309675a7e20115014cd2cfd2648790a74888770022a14b04039682891e8973c79fc7378368059304fa172004ae100ec1e962b3092ea08280e0093f869088c0016729a5c1e303ce5154278109d1559fc,
   [(8888933, 5124069783, 9317650284)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert50 : { r : Row // check r = true } := by
  have lo : side row50 0 = true := by decide +kernel
  have hi : side row50 1 = true := by decide +kernel
  refine ⟨row50, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group50 := [cert50.val]

private theorem group50_ok : group50.all check = true := by
  change (check cert50.val && true) = true
  rw [cert50.property]
  rfl

private def row51 : Row :=
  ⟨8, [0,1,4,5,6,7,8,9],
   choices [0,1,4,5,6,7,8,9] 8 0 578 0x77142b55815b5298122f85952631005b4a8354dc24b950ca53022b0b095b71fd42251cff6b6d48ef08e38c34241c500283c01c424bca941b31d45e108c8c6ceb05c96da942ca997a8ac572f46268006489676c1220ab70da326f955f8ba88a722bdf66485cf375fc801b32dc2a32119055fa97733ec320c332d10322220739a833644a4b19895cca17c55441889a69d1296c85cc2a770cd302f31b478eb416524ba14f9a4edc71da698230f180539ab46ccd6c8459ab981a1a13897f12db0c9251a442c0906266e43e312e82250b17ba4c840d3282001bfb937c862281ba3a037f1599fd4384705c060830303deb91415252365c3c8c032d19812b5b183a93932c3b68f262345f8c3a4f02d34690847873cc166c37bc551b84b1255a41eb191d5ec435fa5a3b7ba38f02272c75ba180a4af197e79b8b672801aa56444d6a63417df942b37242833b7e0a97033aa28b1701624f2a3404926c7dfb02c37a7250a371626a32766b965b349a7df45c9c09ac68d2410c21981bd3063705c5236d576b0bd0290c5cdc1a1a536a787973b096ab17946cac41bf7339038a4ef208034c880ffa5e434e8f600b2aa43958534c0b7347c4333b0bd34702972a663c6e6c2d410c8a69d330f4398c19636d543c7266ef676a2ba251521f7b75640c127a645fa98f3429ca1a0b9082055222182544466278e13d3b882123c44e3b3da23d12778b300a645d123393c73f21851404922df7386b07db7d63004b0d524c1f68630da3506a64ad4e656aba756d691b74c43c90009c9d230e9b13fc101b04ba007b0b7c86dc23c19a0a58c48bfb6a5418a391eb030373f437324aeb44ff6ba212c84bfa52728bd47af23b379c7362d357a2287a7c8c5e9b949c607344e540fa64d33eaa15828ccc77d70ff28f6a0693943365bf450280e434f2734327bb2fe8468827ca38aa6ea909a221cb673557c2176a172288ca51db1c831ca805b96f001a5360f77ec437c41b2410333e280d1b3f5c86f98b689003026d037a42ec68e4947c9ae256d224e048ba7bbb6c3b540b65bc7a3797da941c77ef5812903f4439353a6313112c1a2a108a913c431a05924e7a8c1944b2552408eb6ef28cdb1892166b0152012a796d7f7c5beb67cc76f830745cfb9c68912b9b634f8201dc704c54a58e642abb289a117b3fe95f2a72729b529be48de42df283938b3d71fc655b2fa36c58893c7f07219a34c35bcb1e8034d311312a3b0e03557b622a43c53e04680c4c0a3012292b764931f34cd059bc328c8dc298ac89e23a240ebc2ec3367344ab4d688a3c82ac4e7d0cab9bf488bd4da3701c053286a498d37b02481b2553051207ea021c2c2b0f746b138cfc75234f32873098c103aa15aa7d131adb319342f49af2818b85f2504a4c628445237f5f8763342c8c9d3382b353c704ea4dc00012722b4f4f155a25830e1b206a288893bb2b0361bc502a36f4068b743202da1c638e9221db99034e9164712e1a0ca242244fb39c602eb10d9b1a6c067d21844b1a7449816427c12ee4132322cb1ebb632b482b736c1dd46163904456c810d3887a613454ca1f6d379559db49447f8a0a231be3153b7465235b412b789c58049c9019eb975320d2,
   choices [0,1,4,5,6,7,8,9] 8 1 610 0x216198d62bd123ee48ac0b4923bd5a283c194d7b589083f136ec68d557532aee17ad508216a1287e88e086d68d8e0f861fec58f9116052c3427d82214ae3897a7e8631185dac366d97ec03285d7176f9216c92e9129174e943cc59ed15288d45621b6329899325fc419092c08bae45103ad80f9397dd6b8a90f97fda8aa1887e927c0ee31419209431206c7c3749751144f9780070dd7db8911548941b68014b8db99a4087019891628624396588753214ed017c763957812bbd78e186c90dc951e12ccd530530596dac5db87253345d526b35d289d49c79793120e97eac8d792e36192e8661987a15aa291d75446fd40be425e3525a8b32035997c125c96049089c481c3559738c6ccb19b40a885334318054806f890bf0144a60e90cbc4e4b5ac09b6a60a1539016bb5da925698fe82932782423d97e2c7190446a0f585c7b17417dc9003920295b1d5e281c19644d62dd7e0b24907efc871076a151252e39400946b02b1c0b0a4ce39c65998c8f4c98444ba9678d5a910ea33d1178e950012f597ea96a49655808c93ce827ac7281814220f94ec83de432ec815969f11b1165e4210845d156d1333179a4774a851915e2918126e823f37b7d468275fd04e111b6157b56499a551cd35521251988ad7c6a24d10f138f7c49891e257d2160810ea18d1c6ef15a8431608c458df94e306f1181dc735125d106711b4b16e15a1981e174b041e899805fe982e810d35ab50a11309140239828812056c160ac2ed901486e4896a15d855f353a59780162092d6482390c3d2a302b8156e467f16a3c076c6a9b87515a59452422a0348c675171714578690b909d98d9582b93e928a981232f6941b96e9199a14d687329427055013cba3dc347e92ec134aa94b03cd05c71175917b184e46b4486d06c04824c5660111324598a2c10517381740212203ed023f9378955d1183a25081402588c2ea175697f29761327d94a218bd168f9125115e92c2c027154b268844f13794587bc437120194c713b012e014c51976906d341898d491231076026d972a35b7671f176a552f27fe9233184292c699cec308b6b007af12ad9221157d003d27989775c3a8c1355893955c102617eb8051034931cd95fc00c201862075d207a668a39d95054414d97d12699279c0d217f39241982514a0a35728c25507a39f547db52a37a203b4c91d111a93bf26c496721452103019a2456a172501b613e7013e1671c2bdb0d0474b990b42941509106689bb1773129b1911305b20cec51e9067c4bd194691a51193d11d89bc90471367047f4697b8b7168c08d81611461884c54465954523f5a42214b8199f065b990c201ab76997ad863d01c022cd921001a240a1a392931f869a213e9054a7bbc4c102333289a501d3e0b9b21277939c95fc9724a131908994f104071649113415be27b414d0973b2886971220ca2339136092e632fa1055087917e6241d820c85d211f2b731915d94c8b4fd9430e9d518309758262b4608a18698301381850d357e95f1927e444312dc196b988e91c78941c32bc7df152a1518d1ce33dd1718b5d58255128687ab0019135918e6913582d235839766895f143808bb098d115cb35e18ad17c41083c4f586fca912106494f8b08402b04347906d8438b7261334907697d410b6c933907301edb5ca1528144c9124b0e89006422f10538850c37f9591935099b7c,
   [(0, 3129876540, 2319876540), (1, 2139876540, 1329876540), (9, 2391456780, 2409876531), (10, 2049876531, 2419876530), (90, 3129876450, 2319876450), (100, 2049876351, 2419876350), (900, 3129875640, 2319875640), (1000, 2049873651, 2419873650), (9000, 3129867540, 2319867540), (10000, 2049837651, 2419837650), (90000, 3129786540, 2319786540), (100000, 2049387651, 2419387650), (900000, 3128976540, 2318976540), (1000000, 2043987651, 2413987650), (6888889, 3042987651, 5314987620), (6888890, 3142567890, 9324087651), (6888899, 2134987650, 2413987650), (6888989, 9134567820, 9324871560), (6889889, 8134567920, 9324875160), (6898889, 7134568920, 9324857160), (6988889, 6134578920, 9324587160), (7888889, 2134098765, 5413987620), (7888898, 3042567891, 9416873052), (7888979, 6132987540, 2419765830), (7889789, 7132986405, 5420879361), (7897889, 8132974065, 5420893761), (7978889, 9132840765, 5420938761), (8788889, 2139408765, 5420398761), (8878889, 2139840765, 5420938761), (8887889, 2139874065, 5420983761), (8888789, 2139876405, 5420987361), (8888879, 2139876540, 2419876530), (8888888, 3045678921, 9418765302), (8888889, 3145678920, 9428765130), (9000000, 3021987654, 2301987654), (9000001, 3125987604, 1402987653), (9000010, 3125987640, 2315987640), (9000100, 3126987540, 2316987540), (9001000, 3127986540, 2317986540), (9010000, 3128976540, 2318976540), (9100000, 3129876540, 2319876540), (9688889, 6135478920, 9325487160)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert51 : { r : Row // check r = true } := by
  have lo : side row51 0 = true := by decide +kernel
  have hi : side row51 1 = true := by decide +kernel
  refine ⟨row51, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group51 := [cert51.val]

private theorem group51_ok : group51.all check = true := by
  change (check cert51.val && true) = true
  rw [cert51.property]
  rfl

private def row52 : Row :=
  ⟨8, [0,2,4,5,6,7,8,9],
   choices [0,2,4,5,6,7,8,9] 8 0 577 0x222811137f4f7dc5537751d82a03522c8a901c94487470d720833e2382550c236828687335a4350160bb332489fc53984daa17fd5b4a821d79bc830348a34eac365898af68c846bf1a5c449b26eb6bc36c7f53f486ba8bdc2482213211eb836006696cb839a0540256993caa08db0f1a7edc1324222b6b6d721b030460fa42f21f1496ab60886bc93fa7639a2dab75d373324e4d7cec48c56223382b176247ec322b3f7b1b983feb236152d439ab115431bc4f2d43935eaf5bda61bb72da1c2a0aaa112b4eea5c1893e254ed627a6b9d166b9b8b3dd3625a818c33036a23561a26e493a2614719fa109224f7532255fb53bd8c2a567b487d590394f3406f1b8a48bd281374a7430b73ba8e0479ab05b318ac7d4571331553899d023a8755962c58ac954b740a01cb0074476a348b682b93659bb308931bab80691d1575355dad068c00ed59925b93904354c7455a5f3814003b8b945790c255ec33aa95434beb46d476f37b1b12fa3cbd9255198250b2760502a22fac710a81422f1307fa9d734f2b3bcb76a37f5b132a1f6a76fd8b1a36c247b75ac500ac47c3877b1d1d24fa4ba79433980737ab939371ab61e377bb0e12039a5075146b6d340ba30b2a4b750543732d69536025261290ed2de445627b5398f251c22c0b04f8745d70c50a44715b979f8c048ba50ff40eba5b737b2276515db3788d123b002c8f1245ba317382d30d7c03893ec2469b2b3b3dba3a934d7b28a826a38c0348fd56aa17db6faf62a565d556a40cda4ba466c780c59323237c6f4a257218b2946a72cd960d1fd3572b44cb9b232413156b971524021eed5f2513ac0e858bfd8a2c439b1275034b815b8757866f20d431222a5d156894cb006a7a794dac544b8db34784823a31aa7cac011b83045b9f29956d274b120ddc0c3a0325561c1d9a3a1542559873518c739b790361657e721492317a40aa9992047a70f387750aeb53f27dbd9bab178d763f19e48f503f9d436b5ed21bb31d105abb58dd99258fe24d2b02543abb772212c91df54a7238ea52421c127ed521f376bf80f59353499226ea22ad9acb4fb263358d502a4c15da651214cb4dea3b5a14135c7448f542fb6fdb061253db4ed42aa38e4f04ba23e4525a6645975b47397aa32f5f622283d24b3475457cc5401a4112321f8153601339fb4cfa9d6c42925bfa53720d6d4da0042a82aa14dd228b6f7213123ce39cb0419b1042463b5bc871cb2bcc22b38c120cfc73213a6d74e93f02747b0f3475145ce2092d33e47fb310fa5ce57c001e9b8d0b81e32dc1150b52cd87a443ca291940fb0ed463740a1a085376ff5b6a4b9292db363586e530bd445b143384e2640a214a498a90fd35dc0c132703368301f365951b4156fb74544932352297a51fe372a32d730fa34fe21e9423cd8b2c196c906419cc4d412d42576527df971a6dbd217a75c33dac25820fc25d8d5f0d023384cd50fa5a1383ed74059612504a2e9f626473eb731d84f2828b933b173b623b71157cf320a27c1d369b9c056ec30b8492f36e3d512b0d4a357a2be02e195d42540b74ed08e24322668371d591dd62d28c5a3f193ed287525eb731941ccb0e7a3a42224a49fa0a9a6d9a,
   choices [0,2,4,5,6,7,8,9] 8 1 576 0x6a7b83655b001f89270a3c969d5087f0164a563538d383d678fc0e981a9c4dc142e4210849a8064c54d3156989714b58943a50102a6956ea9d015df383f44f02723018095fbb59e91d7051eb45d1104979b0044959882de28a705ee38bc434480d287e4229b07d5346748b730db10a9b304c590929b19a79449c3df812d398c148ec52710b6d83b812b84df9091154c440436d489c24239b37ea98c42d2c1e8264b300e12e032b7b7809152b05e39885099b28ab729c1a8b16eb00bb52597e697de14fa33140241b72ac49d86b7073bb58003f910a392f7862596f99328a10f151e071013ce04d53770136097c0b83790b45444c7c4126ed609894b05f11264017f47578743b8e111f7864594b698c622592339c8b2b881040486e1118910021358974d055701ef93c2125092d2a81db2bb10e346873130843041bcb1c100170334847e32b6a736886c03ec963487e7355614fe97d7149b6367889a0733810b980f901417c187ff823708179182047a86ac980e151a823544c137c3477f027a87d4087492bb98db0483b65e872c058a05db97bd05d5981e094f2520481c03c625ab8507803930678085844295f896281837217e089f9039890995034125b897498780b835d706dc877512e2d4590184c15a016838e305e10957b1dd938f897c946c048d1719136105c80225b845a899b5969779103103869275124f452a011936049294862c96698907099b87e5b1bf016989d496a28669a80041ac803e108d35f01420d0e085eb16830233c4f2c8f7139f17f6345f196418a10348b170206d18db467a856e83f7867915fa11af907c97ef97f081f61827109d88eb94384162b664974f92fc9964457eb54e160cc39901989243875535e619be92a8b7f8126e03a83766016e92898127162439586758166016e5217c1011851430dc1075b584183f16dc1157a117019e9016b9a396fea63cc2689738305908a611ae19648765b01894b2318cb4d8165211cf138bb00534d6993c98fd833fb4cd2399962995d31279987113e3106d26af83dbd261282582711688935705ae17fd192f108786a7138d1645185004e2b554b8cb06dda2a2032917e785351717969a9192b50ab40b00cc13d814f93107982b843a421882ce88f216e310675575969b9175883001b296e088d6979518531616207bb3d40557b4af105c186790f233bb005a12892972b709935bb87b16ec04539072b09b929f12a29961b80a220e83b0c99391f0c99b07f60728997b90cab6ca91f90814913212e8184017d30631125ea97b007990fa144b96998651480483ec17dc030897ad055e15910014b194946281de80cb8365a9aaa1eb1091522517b6125a003a14ea1066311b182381da12c0006596bd96f02478b24f9263b8ef87b8200993a910ea473fa30a649281b2b74620d0d3b48399a2b2191583c811331433835395c237a093fcc5e445cd1046b07ac2a593eb41f5288518b5265d92f5133d82ab139e108f15f2e1fb93b5b857800115b8a9b3c8c017ca192e176d2736009201f0966c193a9220a52297fe995b93829982814c3989207115b1472a3023905c454ea86b8480949216d00588b56d995e98e908b784db1,
   [(0, 2139876540971865432016987543209738654210863975421075398642100000000000634789521000000000003198765420, 1239876540981765432039287654109837654210873965421076398542100000000000543987621000000000001398765420), (7888889, 2041987653, 5314987620), (7888890, 4231987650, 3421987650), (7888899, 4132987650, 3412987650), (7888989, 6134987520, 7416983520), (7889889, 7134986520, 5419768320), (7898889, 8134976520, 5419786320), (7988889, 9134876520, 5419876320), (8888889, 4139876520, 3419876520), (9788889, 9138476520, 5418976320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert52 : { r : Row // check r = true } := by
  have lo : side row52 0 = true := by decide +kernel
  have hi : side row52 1 = true := by decide +kernel
  refine ⟨row52, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group52 := [cert52.val]

private theorem group52_ok : group52.all check = true := by
  change (check cert52.val && true) = true
  rw [cert52.property]
  rfl

private def row53 : Row :=
  ⟨8, [1,2,4,5,6,7,8,9],
   choices [1,2,4,5,6,7,8,9] 8 0 563 0x26f94eba05d210b738d95183595d4d3a9b70967c7e851e4c47ec2c5b294c3a9b69df6873760b5eea41ef24c5015350d33c8c71fa61b8826f31342c34439b3211166486a9357b9bfa154047c425ed71150b8c8da4680d0b8f266304eb822a95d1463c14541ce34b65751550c26339023b549c837b456d7d358bcf0c1d7eb212d05812000581a43cd465c31457307b653374ac2e374d3f8e241132041403bd4bac06340e5024d217d387d43bdc9d4375b51e0c14633e0f9bd96acc6e743eeb479375f83edb5e77824588ed056759d4651237641477411d0b925c0b7f8d8ebf93027fd560dc33ba046b5bfd781c43d25eb76e0a3ee333351c3d0e5c9b8c809c82db838a6e1753fd061809a4250237fc3e6c992477ef43c428db44749974370c58157cd221122372839d861a315453356f737ab24b6356f46c3407e2484b09ec52717f6d682a6962486c0afd8c8b502b493f77b4722a7c87514c248474bf842b1af23c425c527dc370547ac48a736d826e4254242a1c076c041a31dd7a6799f251124b5383842a7c034d21244a7a6d58993b89af58d3561d90ec254f35cb444503971b0538ab902d5ead20b376bc95fc27d5949c5f6c4dac59d27c946dd3048a5cbd41820b723fac104222da4cc576fc2d62335d95da04247ffc55b33d9a594582628d4598946b3b43dc8a3c03d307fd6cdb19295c758a5d9d0c4b8a313d928a4e4245fb64ac8272356433ca09c490b70bec108b1c3415db93bc215b729b1bbd6d6a4dd7768c11e32bec72e4717467c130c31aec57d40f2a987a4c026b643e511c6c73749d2c559c0fca37ac80725acb869d228c64248f5a048551643b1b67aa167459244f7211737df452b21d1490074ea99aa180e45d241e64087b14fa92eb9a84446c10b200e947530efd61ec01dc73933d6471448d0a32d428fa4eeb800309940fc14c443662036c29c4847c00a20ca43c913b8c4a03112262ec88eb34834b1953e7071c91a49c331f3567ed1b5c6c74476b0a7c28ec1aa4526a872d30934daa61b36875444c4a8d34c82e0d1bb287f956cb010394dc629b8c5f0dd251aa7f7a343f95c2119d53da027c6d526d6321c7787c51fb57ec5c3c89e248698a9d39953ab40a9b88d47a7f639333fb96ac873c5054062465cc0d43877b8d8c0b6a79443e54556d19a17d1f2b8447a58afc16f354b387cf75a49164940c19059674799a3e7c5fc4382c12220bac9d7c0de492754abb6c1480bf3da41072124134cc65ac344c1c8317d45dca6bcb2985031a60c473cc062d30f39ba445fc22ca453b25438194454c5a5a757b69cb7e675c9a8be272743d37552b0b1a1613434c2302148c5aba3ca4146c26923f02098a33241f6c9c3c70dd6b1467e457fc33a339af8aba900c024b139d158c8c5493d409dd082429cc02b242b247ba7ea48c7c825c248268f55f444fe421715b9c1d3c00aa366c0aba9ce796491a6222397f94656c589c6b6c708b799f34dc54cb49747597813456ec32d7791f26dc40ec88cc1e4346bd58d9186c07859425879c990d73fc961b69899a1f78b7625b16a4965c14b49a5a044a700c4fab,
   choices [1,2,4,5,6,7,8,9] 8 1 600 0x948d3914286a159d8c5578e148de412c162515dd039487e806397ba10f42129c1f2217e23a021f82629c3c2953923daa67ac8485782481ba534533b1094447040a3e313505e5451011304a547c14580411c52aad05bc98202dfb6a55598d3a1984353bce119203d34ffd8e74352352fd823d5d544e956bcc536e151818718c1576d000dd6df03e8e719b5cf023c06c385c9b1d00199075d89a50853b44e0533b2420691926ad586a41a63d61359a7f75713a80315eb04d985db8799962e478c42c9525ac0b5a60ea7df170485c491f3e34695a194f59738880182b53004029e86deb38083c5c231b26f81e615dda649082b977b5149c99b365e52ea31b7264688ab3918010b08848582b0b20712a24801c3121c3122d7580557340fd69f84d9688d88d6d21118b3b922a84983861772a36f043980a3d49f83a01659417934c945589001a5e833de84c7d9c6829a084e98c70473002404de86a71499392d847509bed185965a5629113a950555b794199510649781f61654018391db0163840e958c86fe07932656934f0393830c138d185885b809a983b1d3c490b7530e00ec864400d81684a71a012e15353685a43d87a783ac1020b09a316f993587db830ca605a2ab47e202fb80e6007e1372150094f1060393faa4ac210b612884aa929c122a8848052c846b081008bb82e7066cd48800f489849222241644721315d7bf80de0449298083f2d19e1766195da19c85405966933e86178912d43b080207b10697a64d13cb01268452a6a093c0139b08230073a4e100ed9287998287d1a27c0071d7b28935d6d9852e158b990557f2017391b594e88726054d073982b584c0191f96a186e58759022f0998937ad4eec71696eea2be0539973727bd978a8853480c82df17ac108a858308dc91bb11d23173e4da960ba200a8f601a5b12902fe516e10690731845051d4d8e7064d3896a1ff95a697e494b798e581528024987b891134ee13e4102f83f68189c2bbd6e681d712c494c7888641e607d6912a8110834d97b006dbd9c46775067882533359891c61ab8191b2ef95e198c4a2738488942682b312038958120d1833849f17850876e417959d18420370996390ce14b3961706f4d6f2124580e915f059321624898f03dd98aa821790ae13ec3028d06828d0016f420bc87a9316808c48df0496d3085449071351e8880b17c404a690da07ea0519b0e558d300c5a413275437cb645913098169b387d6bc84210348826a88eb17da85a810471354a700023685e8978405f3368f2492066623bd80b284a8425603c2d1fd0207d73cd8b7009157a1a44314602453914610c9946206bba10eb7f1810b9051934515ec835919c00109353707bd82ce05f6803040e2b4bf0165d527857381ac210e8277800a8434a68213cc08c1952d96675135c04c304212ba065a95e98340990d069a919f840b122d17d204bf82be88b9d9a595ce085e0709b86026c3a00ca68e3965886e85b1196b936c1642042ad7d1088aa019839486c153d218868769832bd3b794cc814a867d828b1544086f86cf25b205b920291947c76c14d5c51804c298fa00ac05e615be94448411309394bb9727825b86e13701020995890420d088216c127b9118053c083728560269045828f91984d72211f3854448818069901451df8179146f866f0,
   [(7111111, 9682754310, 8962754310), (8888889, 4125678930, 9318765240), (8888898, 4039876521, 3409876521), (8889222, 3129865740, 2319865740), (9222222, 6128975430, 6318975420), (9888889, 9138765240, 5412987630)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert53 : { r : Row // check r = true } := by
  have lo : side row53 0 = true := by decide +kernel
  have hi : side row53 1 = true := by decide +kernel
  refine ⟨row53, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group53 := [cert53.val]

private theorem group53_ok : group53.all check = true := by
  change (check cert53.val && true) = true
  rw [cert53.property]
  rfl

private def row54 : Row :=
  ⟨8, [0,3,4,5,6,7,8,9],
   choices [0,3,4,5,6,7,8,9] 8 0 575 0x54d72c0c94522a9722c845716d946fd18c798739589213e4898550ff96311aab797219777128802086133c8351ec65f9369b330a939b1d3f3979850336291e135fc32ff0612b714203634739879f6227871422dd45aa6f316a84307a04e4198c2dc4274c63af1fd22a3b881d75fc0e121662773f7c8b88ba6563750a06b33c4046f28e60104464e24f3c46838152159a14c25d0a4a9c3a6b884b10337b6a8e490cc415da4b0c14e263cb7ce16e824e7f6e6b246d0043776b54010e8f39323a4a36e875d4644f3583125a71c2722f8130059a26337cec616c55d32468807c4009221c888974cc68fc78671af53bb2456b2de484cb33ac4c0a54aa69fc923f5c4b46d553917fd2563210bc1e292703127910c74c137312337a2e1980ca465c99dc1b89122f17b232736598873325325314985773fa5e1980249d30032388ea69c4436d6cbb9a83438a6903236b06f34d5251246123411a5ae213d44ff31cd24f4b22b47fdc3523432f557c92f22d73961409d44e6478ec911c21b47fba93356f59543a7294775d8cb452b25c2c4079642d048b8ab95e2b08a302dc594b9c7a80b383ca5d3c72ba42927d7470fb8d7729a12fd32ef2787272fa932992dc757a0a9b916f4d0b08f734a41fa22ae8325a664473a92a5c038c6b3a3c4285b353eb517c11425864378b40fc89253e224c7b917a1b31676217c35a3314da8034324291cb7bd158dc361257da402c53b4751d9b547bb000322fa409102bdc254018120ca262ea28b913e39c6b465170ba08bb83212d7c7d412ceb628b36bb62826243101c857c90b434bb12e4719b790a5af4106926729bbc95552fbc3c9a447138c536ea72a95f83160b28d816f14f121ada5efa7578192955f018b917332fa285c551e4883b697318f4041452ec6552884c0d13117b4f434ceb071b2b89301c45ba692c757417ea1c9c49c97c4348c450513e622f9c553a3d059a6d41743aba798b8eb30a69046c7cc296d49353323c076323555ab46ab24fb9925152248022475c30c296e0575449ab0dfd0c9b9bcb2e441af784dc7561055200146a4228b3683c44a2503119f316193a9a3214978c7a8b0c411d0483fb16c2070320031a1c1b68154a3f3c604c7c34124416e35e444a5b43b48d7a6dd9723320e2229b75920722619d61947aca49c472eb8a090f133e4a5e14359157915d523bf339019bf709d8765a94933cd256723da165ba1019069946622cab41093b6299dd8b4455251bc26a5a83948b0b3b13997b1b1b8c196551232c390d6e1a245c18d1780d585b373370f32a2c8102764b86647fc983f48e6b67421eb173ec40ba91743bc41baa0234136b98131c085d729015922c77727b3200e9237c5f0a04494dc380a382ac022a5bf302fb217c5f8a4bc707cd12bb0cea637174e2880989cc558c02728c946be913741bf7021b1ebb984c4fe24be3185a18096ada589b909a6b2d7e8c06023efb2cba8a31536210f3699d780884e36f0b637278b341841361736a6c019c015f025aac15825a5b442a04eb4e7b58221ca34d9125db4ce298997b53857125b186092a4c7ab03d220aea5fcf4d6b62c954e0685142fb04817bd99132361a309262b7,
   choices [0,3,4,5,6,7,8,9] 8 1 664 0x3a84902652ae6e731c6b768e231b426a4245290067d4160d2446179366aa5ba52063458c509c3e1d494e86244c2c9d3508252dbe9ad203e3115d08752c4b81fd9a002aa4939389233414757b96651b85279b719c9543556884fe0e6c5dab6adb3e0b096c855545ad885c224d77357778995b4b0b2f862ddc60111552069c8304583b57b43adc90a55ee55c783db41e5b6c7c1b7842c96d919ce599fc80b355f609eb832c14e058731c0c82d37a431ca12dbd0e00611372752be421826c6d5dd489266158490475ec61409adb409286308a1441f3869b16212afc7f160e5c8da039880ece0ccb36b16c0c900a76510e688a8b605a1ae438303c6b3fbb30c83bd000de4f48640b4ff84e4667bc92b86bac9c5a984b85d376fb17a2670c2fce55484d3b9429328b6d8b16bc11120dcb2f6446f52769940071d02ad8125d2ef132f5066c32a007cb33e268234dd08cc901db84493a08320485a13b241393983c31cc576393f14a99620418f963a851c865a026c9368478b36c1c37b86f909d4d81932d56739345b1227d177084c101002648507321899cf8308d755823a10910729b5a615c2972e49a03999875539a884af88a720691570b8c8c6e714ac458241f2006b0444b90548fdb67e47c9002905f3b91d8096b152b24ca3db97f5c07a05a9b855892d844e850c84c6029f84af073cb260b770832d0698597c00da015e52cee135c0b8968c875f821f0902846a84fdb2b74814b6d5887bc215351094b3c0be08bdc05ec7a781be008e837506a9b31c82b6012993f9181a014f915045e9926e41ef86fec217852e82a7d35b893c0130b5b99387a10f11e616a41190b48a0439c14a97b811c2076db4dc00ea13f281f845dd11b2099395ed12e509c4d9a599d600f4c8269416030311a69514137a4667178481bdc64c38233004c181c06c21c9050e00b50491d232949f8837b25213d103b6008dd7c018c8a04b04be827e14bf137599228044a45cc8e0c700502ab19582a301a562aa874400b98952128499660418181c849a87c7168b07e596ba98a6106d803642b38540198a872293a39143374749bac92e224996ca303a8305b5b90541356db806152f80710834882a331d88c094ad4049440a186a05528010533b08ab92ea004023d4a3d716539175027c95b616029545901f07f732df167d9494103193a006dec208381982dfa7d3803581f0970482abb23d080386fd90ad9836131888ac992047933519c424962c351286d3304c05c496f617a3028f36ce172b8498a5a680c8368d1030004117da116b334294448266000d93fc163a241443768212818400c7022c03cd835fa6e091083310b15489c208c9982ea27e541d18ce01b5109a47adb27a043f13c593a7875aa469b224192719993981478a148596f383d902213710417904a1a135810a1930035c8159077f372086fb28003237c2a1c099c25b165d10ed1396b5bd932847b2987b96b9874d83451846320c668211952184205810f8b09f177ac22b158711ce1648884e95d0b3d84504305603e73531182418cf1989108d096296f2156581ea02411146a330983a862907f296da14279166b16a96e01348028b8228105a35241196a575c0fb043ab8a0176d18ae145e8356b3ff11c026883150949ba095a4e788f805cf861b906f48551206b9b0b740258c00bc04f2810f42db095514ba1975150b80eb078c13ecd2e617a613a729bd00fe144311dd156a844c45f997183756833506b9100b1603979b1961259d970a137c961412d289799668a12e25cd94df16d299a6966fb31213d63482c627870e81b011b2124e101c491443de3186137814fc9435a77919253548377a817234809,
   [(0, 2019876543, 1209876543), (788889, 7135689420, 9413587620), (7888889, 2031987654, 9213087654), (7888890, 2041987653, 4321987650), (7888899, 6123098754, 5321987604), (7888900, 5231987640, 5421987630), (7888909, 5132987640, 5412987630), (7888989, 7123098654, 6321987054), (7888990, 9231567840, 9421876350), (7888999, 6132987540, 4329765810), (7889089, 6135987420, 6415987320), (7889889, 8123097654, 7321980654), (7889890, 8231567940, 9421873650), (7889899, 7132986540, 4329768510), (7889989, 7135986420, 5419768320), (7890889, 7136895420, 9415873620), (7898889, 9123087654, 8321907654), (7898890, 7231568940, 9421837650), (7898899, 8132976540, 4329786510), (7898989, 8135976420, 5419786320), (7899889, 9136758420, 9417863520), (7908889, 7136859420, 9415837620), (7988889, 2130987654, 9321087654), (7988890, 6231578940, 9421387650), (7988899, 9132876540, 4329876510), (7988989, 9135876420, 5419876320), (7989889, 9136578420, 9418763520), (7998889, 8136579420, 9418736520), (8088889, 7136589420, 9415387620), (8798889, 9032187654, 4320987651), (8888889, 2130987654, 1320987654), (8888890, 1234567890, 9418765203), (8888898, 2034567891, 9410876532), (8888899, 2139876540, 1329876540), (8888979, 9124567830, 9320876451), (8888988, 2394567801, 9408765321), (8888989, 5139876420, 5419876320), (8889789, 6129875304, 4320986751), (8889798, 6039875241, 4318769250), (8889889, 9135678420, 9418763520), (8897889, 7129863054, 4320978651), (8898889, 8135679420, 9418736520), (8978889, 8129730654, 4320897651), (8988889, 7135689420, 9418376520), (9788889, 9128307654, 4318976520), (9788890, 1238976540, 8329176540), (9788899, 9138276540, 4328976510), (9788989, 9138576420, 5418976320), (9789889, 9135678420, 9417863520), (9798889, 8135679420, 9417836520), (9888889, 6135789420, 9413876520), (9888898, 2139876540, 1329876540), (9888979, 2135987460, 1325987460), (9889789, 9134678520, 9415873620), (9897889, 9135786420, 9416837520), (9978889, 8135769420, 9417386520)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert54 : { r : Row // check r = true } := by
  have lo : side row54 0 = true := by decide +kernel
  have hi : side row54 1 = true := by decide +kernel
  refine ⟨row54, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group54 := [cert54.val]

private theorem group54_ok : group54.all check = true := by
  change (check cert54.val && true) = true
  rw [cert54.property]
  rfl

private def row55 : Row :=
  ⟨8, [1,3,4,5,6,7,8,9],
   choices [1,3,4,5,6,7,8,9] 8 0 568 0x7ed38b5f74a3409d65952f7963ca5bef2b70718d9aea619c0b20273b12003eec0de20573548d789459b7553594fd111d14a0512c8b2503420df45f1f39f58a5f09ec42da66e56a1f53ba203f23423c5c356d79a12ecd016d20a34605098d41c43a8483aa1c4889dc7caa882284c218a92b748ced04f31c1b9aa39257951c0bad100585b20a0d74c81c01892393e372558dc35a72056b0c155e45574990d27a4798a51a5965587b0495eb527d127a05cf50c2530c7e8d898432420ae782ad1c8b83ac45bf42e20624261d74ab7f01754219b10694891c949c9b4349355a6a37da3873681a146a2f6b1eba477c40ea03836b3506458b0b70c74db4023b6fac7a8206bb49997c2f235469834ba4377204b3078932d83d91545a2afd29cd1f791da37ab31bb4608714fb769b4b4b8d5d4c5119b3247a144426829bc355eb261248fd12e218b9474c896c745d5eed91050d0b717252bb22b036d37c64831d4fec7a0784bb094b6ce27dbc6ffc3a2b260d58db102a5bd23bdc7c050ada1852067d3b8391ab8ecf4eeb7f7f619a29c5492d65fa95948d8d1da5567949643b6a70004fdf18c93fdd4494468c947f876154b23b8d3da20d444d4b8042508b491b5b3769f188157b397b7990f58d5425645d5249da6aba55bc91cd00d40a0361b99b2f70e4180473e151c30f84150a716456f5229d9b048cb31ba30b926c81297d1dc140530d832f823d490dfc5d2d55e953cd3f0b466b6e752293013f34f02e59568a5e7b91df06db08c32aff99d33d1a33f5237d4bc2726c2794712a403b645a26c11544455b1ff43a4365349d172c3f88f4355d8c1a38f7010389ad9c95192b204a4a29449a9c4b85d237a558a246524b1b130c7d857ca35112730f159c77436ea009c89a53671c43d3982c84099b9891221ecd21ea83230f336d0d9062986b0eab5f2315bc3a8159807d0d2b7b6e8a59d538ab3b6c92df65b24ca28bad00a38742817d84ea6fcb67db2553441b18fb835d6bea7f1a5f8d19dc62ca5c0b407b7fbc40c113ea7248598363490479710f117c233a48e507793ef234f97a12336d01e33125121202b2746c93ca523a360c16ca4401383b94510b05122d54bc5b4a745247632a5760f17fc17bf533ca78897bf82eac1ea33e04836b07e42e1b538c323317d93573683242d26b5a7d1850e157d26b8c1d71175c632a8172752b6a223f9267835b821fa57ce48acb444a845c00c492a536251a6b2fb37e45724216dc1f6c673b3c1a22211c33077b2acb22a50512686b46f90b2b1d332a106cc14ddc58e160281773046b558c8ac549bb5fc26704304a0ab276a183ea3f7c07f51aa519ea25f23d0a13cc2f4d295b5b9d6f018d2592b323c98cc3837469d142f278ed274b0d69565c509977c97c824cc969510ea21ed29362288a0c8c7203145a979c6b432123076c551150ca05e18b12827999ba98db347038a215d1032203da29d15a519a3488f25db34852186a50191d5a3b71639d092d62e924d58fb926627359085c829143027ca14332761d20b34b49144212ba24f2993159da5be3041a143a1dba5e1a3dd9342a64f9798a5f290e7354432a01,
   choices [1,3,4,5,6,7,8,9] 8 1 609 0x8ad823f308163b104ee05fa9266979500e52922836dc422869a054f28298165e86b65f0d338039f44c2b71482b597e5320364c987b8d736b590169f42f1401b05fac02699a2981d9308119c81aa815f0690e1dd070a4311a10ec2ee03d50320b2e0923a85e2061916a4c1aec54d164cd54c870185698414d2640836c8c79028035234eb93f8b2058875872b888d383557a3553b80ed95d0345517e94777e84c93ad246ae808c19816651826b47e24d93745d11a0107c8b438a1b24b38c7571d018802072540d27e461d60df688fd28b04373914d36f0650e178801f1976a95f98d54751e5f889cdc5abc92e36a9e370454705588575d866b38587bb85f322970533085a528c190a05a2313682db1503816d825180370156070810e605bbb713636e87f5c03e1226c6eea76a9578098541a512340379187b13958452903d814931ec983a912a379f0413886b043633ee8846d7b083f3833982cb88dc026d07bd60e5b60990e8a0c8097dc32fc1258888060d86b697f084f430f967e465eda0ad91d50401963280513243c8618491045d85eb31df174f12821565013b380d96f8970f04d1048017378478c726100405ce9111395a073106e284540900b66b853410080157986113d7084b32b9955934cc096fc426b8a88410b2a78221399404b185fea16b10eb804e35e685364136975a80ea3674294c1568953495be052e80cb99c4086a928eb4a402b7c3bb17ff096936ff10ef8371c197062f8643e518c922b00f9551041503b5869899070044977a110604419489e35fc3f9b0c50956b7530981b920a83443b840a8a3589949c77e134e019917ad933742b686dd33a30750c71fa0e30300887dc012932e04eb02df3028303946e832353760384e255341c7c28303679720499da7ce075f168628bd981881a3073414d2894fc3d014cf90c1038f93cd075c94dc3462963019d488003545026db3ed1693825a84bf966c2010852a874380ec4202451fa11e91e6e174341c946904b314ce93391889b3d08446c7cc04de95e904c10687937a37b49875137b170300c7e125161bb1f9136b035a9527b7cd03ae177a850608d8c1568003923099ce0845104a04b4432588cf1062b057209497f801c00495b2f295999040c2ea50fc00429124878094678611966106f6081b81190233b56545950735163891218159158327e1016605b985b9a91005ad8544069dc64a10741835a9379716013e152384c217a990d5876e81fea0e914b280e4b8f9149a14e3b09a0438125604f6b47c998e84b798b304ea820806a3015215f699820617128a8380263d116db27e067912fc846c0133364a389582250403a01609919683100ae91304b1286298b4096b94b944ac070d020c83fa1203331f132113a5b15f822384e706fc088206ef987d16c98057b940935414b42140970023c8a7ce8573c7b8926f06dd98fba604115494990262054eb0ac81479524a0c4174593c6301e15f3452296e303049278a543050805a2929d15da28541738a10fa7dd96e2167203ba10fa37fb1494a76b931716a73505866e378d173712de94308095322d14a713ce32e634d448de908081172105958011211948112a1891a53ab749936a20be2688068a124411d2948fc6b8387aa29c19c5100828a0908e97233263350784a0a27c4960147f0545953a1691188b91ef10e1135b914f96ed97fd1,
   [(7988889, 9031876542, 4219876530), (8888889, 1039876542, 9310876542), (8888898, 3029876541, 2309876541), (8888899, 3129876540, 2319876540), (8888989, 9124567830, 9318762450), (8888998, 3128765940, 2318765940), (8889799, 6129875340, 4319875620), (8889889, 8124567930, 9318764250), (8889898, 3128769540, 2318769540), (8891111, 2198647530124689357065198743205627894310653987421094376582106359874210000000000041798653200000000000, 1298647530987530642156198743209728645310563987421065498732106459873210000000000014798653200000000000), (8897989, 9124567830, 9318267450), (8898889, 7124568930, 9318746250), (8898898, 3128796540, 2318796540), (8911111, 5129786430, 5319786420), (8979889, 8124567930, 9318674250), (8988889, 6124578930, 9318476250), (8988898, 3128976540, 2318976540), (9798889, 7124568930, 9317846250), (9888889, 5124678930, 9314876250), (9888898, 3129876540, 2319876540), (9888899, 6135789420, 9413876520), (9888989, 9138762450, 6324987150), (9889889, 9134678250, 9324871650), (9898889, 8134679250, 9324817650), (9988889, 7134689250, 9324187650)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert55 : { r : Row // check r = true } := by
  have lo : side row55 0 = true := by decide +kernel
  have hi : side row55 1 = true := by decide +kernel
  refine ⟨row55, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group55 := [cert55.val]

private theorem group55_ok : group55.all check = true := by
  change (check cert55.val && true) = true
  rw [cert55.property]
  rfl

private def row56 : Row :=
  ⟨8, [2,3,4,5,6,7,8,9],
   choices [2,3,4,5,6,7,8,9] 8 0 564 0x9b430544f22041979891ce3689239b323db95db82157c306419583b42c44c8b85937d633d25668a00c892dc24471ee5398d77494f3a541b272c16d48a3d453a55a55f7257cb181f95c7647d086c8c340b8471a772a4069b6eea1d7b0381547c7c01076c799a44e3658b1e8c46a48ae33d69208395f319dd0ccb309363ea8f3162ab82042edc70e13674930b96448d117bfb151b0852646200f35c251e5706e48b43693a6d835df155517d538fbb9741511c18fd8c82291b0c03090393d38a3c4cb4809467ac7a776e5b9163644a7bf54bba36ba6cdd22d255a10392327795cd976519f32ab27509157c64d246936b9f1cda19970f9c4ecc4bdb848c197a5b436651457a9784940f4f4a863169743df9074c2a075b13078119c15eb32b3b4f3f438b52cf01638aa369aa78e14bc446c74fd2770b41610b8b026c12d1866d1f641fc361131454046419154b3146613ae2769b91e31c1483bb01bb335d94a380813fe260216cd27dbc5b63796b29aa0fc38b042f846d1a3a7a31730b79999b98b40b2a4cd3214c21ca77e344ec71bb0a05609355f326f38e735743277b42534f9b994c9ac57faa9d441164754a362f6aeb4bb761221dfa88db8dc47ba12bbb78b9546c26db620465ca61d396f925947ccb279c8af385eb1b19983a82f45d3445a310e44edc6fcd197c21e41e915a533c9996dd314b394d83c424fc30d535e333836d243f83580d77920e4b9c24669c3da1689a369b7077848a9c75766d46e2899a5c020c2c2271868454da025a1593993196da75425e477d0311d375ea79134c448ee9231578d3903b1ca4538163150a1c47629732732355b41b0415c203a211120662829471277a6906a4072c0e5b23aa68a44f7a4a5c8f7b8693733d647b6e723843621c376c688a680102e11ed955fc7b547e1a5d028183643303ab98ab930119e9426b16f316848ac222034adc71f906b1257c34d3054b20f16ca24dec557f5cd90d2d613998c2371a7f9a34eb3c0371e350833b434ab44fd459e2118158d351f42f9912e2708b3ba401ea69b1195a55414cfb956b7bff569a03511da52d74416343a493fb96ac8eb76f2c75c953b345544ca19c139a4c5ba91ae9182333ba4274374b2125250a17c25a4c1fdb53f9578b410c4a121d0a319164db203b067a18c998e421dd57252b2164af0d1433040fcc01ac54a302e46b8c2f2b414c188b584365f26bbc59dc3b7240321d9c2c2c32c49b5141ac0f4c3ccb80d900bd560b0c612d533f037afb911b39a25ab45a645e921543184b8fcb57ac610a42cb2f1377744dc93e9b51293c8b844a3f0c515385e13b9c249976ab39b71cb3797b8ea510157f648e1144cb0dd998dc05cb378b3f9375e289234e110c0c4b7a7ce978db543b7ee90cfa362c1c7476d10e532b6c5fab8f545c0b5c7a0a4b09235d9239b16e99350b10f429044a728c7a808b41e333e2440a48d408599a9944e214d15a09893b963195dc4a0374a4676388ab81547a89720b467a5f931e2325c10ffc2f02335a4daa45ab579a2c0a3e130c9c7b12548435e46d0459b49d1b617c3e7b3b8305bb08428bea8e63,
   choices [2,3,4,5,6,7,8,9] 8 1 609 0x5a7369b2650500c425a203223e924b211104342b30b4045c431b20dd070136fb3ec844535a3037301e43332c51743254788923454fb05b6383c5444525d408d350ee97965e2b477925b05bf34f1429fa399b90983b5b21d962f003d854fc03153674149812903264777b285906bc1df86fed55338ee58a234b383df04de03b2c50f637153aa824ac2a7b2e80081b02223885414d6a306f590c9b34d8721867b84b0b309d8fb943b518756d7135199cf84bb871285f43114591f05424546201641b0415b0757182a1738b11387cd924bb70d43535088012233294593994fb278297294e4967ae71225f5a8b6c45001b2b794c0dd41a313778783812db27859b208d905d6068707b6b428415d1651995703d98024b5c034621208c8fca08c162b01c8329c895dd07708b785fa80c3c43655b400cb8986260b105bd30fc4ecc0fe314fc82409d68442c6c515c5c3a0373942aa855d104215ee918cb7fb06f2c0680811b44944a9130938263364859b86651438853696ae0427491400598022d4b5905bc2b4c1cb4909b71515ea33fe322f0375487c878d830c8612327d1926853c1636006206189853d75135d805b3c7bc0673905fc5b28973d022873f4932024b035117b2058482e4d78588c0b34e8532b023b77c829b8989069ca75c08d51239b2d558d23378945d401487e8814502f7b284933408401653c0949013c2cc956b30618557b0f335bcb08294a1b68e88b1122335c4d3a78404407e46d1b8e6928a4789332586de36a035cd341d436105b8803fc3a315f5b212a2a60620849ab918c076824c050806af84188260891908e59729b6e4541713978967572d034812042118b2861528497c842508a3014b34c7090389599513c43122e1166e90c647ae80d1b8fa85fe84ed59a3b3e400f2300b86f11605c2f2c1470987460c863d960e80ac8405b70b91d5b8c1a06b21c3b4c4c9680699b7948456081b04cd14f6470bc9c2036b8397c47ba658849b31494725c4c80398821b19c1b83115cc469703e312ce958c056f85c286bb35a787d686fc89a1079141f94904392f03a633a119d482cf022e0793b30217f08868176106ce8953894f3234a63fc0cbd8dc34e30142878f941725e904e092b1b213996647ff023002121177380132bc58a583a7456c181b915391624607053ed17e47e632ab0874964838120066844b4421a9610270b9d2111d08dd1039017fc5c4347989829078909dd06d316fc6e297f195c2b190962d161101ce3388853e01650723a600d724a2e0149c39668655870208ca162a9630022a91e094f685c8a3e844ad827c00e409d085830241148487e9065e9263048d912097fa80c3187293ef029983cac0594200973d899e1223982d043381a200040495880d93f220e78531928f879329479788059a874700ad87de05ac96e9104ca467971616e68295987aa6670298879d07eaa8f9b7ef16089835d588854e38c911ca203c197e84a8923f86e487e1901a80a732f007aaa89c14f314a50657818502e90948841c832c96b083c030a4875d9751838203fdb4484578938108f124b5382f86bf0780858196dc112fb9bb07231907926815f7995e018806ee33e61998930f965281ab984e07a69875037a02ec04132240152515fb900992c7151b9562924682a3061a17c4970c904f984f85c9a84413e710bc17f096a23089a2ec99c31,
   [(6877778, 9132487650, 4319876520), (7777778, 9132087654, 4321987650), (7777787, 9130876542, 9321876540), (7777868, 9124567830, 5321987460), (7777877, 9038765421, 4321876950), (7877778, 9136478520, 5419387620), (7988889, 9021876543, 8210976543), (7988899, 5120987643, 3219876540), (7988989, 6120987543, 4219876503), (7989889, 7120986543, 5219876043), (7998889, 8120976543, 6219870543), (8777778, 9134678520, 5413987620), (8777787, 1239876540, 4329876510), (8888889, 1029876543, 9210876543), (8888898, 1029876534, 9210876534), (8888899, 5120987643, 3219876540), (8888989, 6120987543, 4219876503), (8888998, 5029876431, 3218765940), (8888999, 9124567830, 9318765240), (8889799, 5029876143, 3219875640), (8889889, 7120986543, 5219876043), (8889898, 6029875431, 3218769540), (8889899, 8124567930, 9318762540), (8889989, 9125673840, 9318764250), (8889998, 8124567930, 8317659240), (8897989, 6029871543, 4219867503), (8897999, 9124567830, 9318756240), (8898889, 8120976543, 6219870543), (8898898, 7029865431, 3218796540), (8898899, 7124568930, 9318726540), (8898989, 9125637840, 9318746250), (8898998, 7124568930, 8317695240), (8899799, 9124568730, 9318752640), (8899889, 8125637940, 9318742650), (8899898, 7124569830, 8317692540), (8979889, 7029816543, 5219786043), (8979899, 8124567930, 9318672540), (8979989, 9125376840, 9318674250), (8988889, 9120876543, 7219806543), (8988898, 8029765431, 3218976540), (8988899, 6124578930, 9318276540), (8988989, 9125367840, 9318476250), (8988998, 6124578930, 8317965240), (8989799, 9124578630, 9318572640), (8989889, 8125367940, 9318472650), (8989898, 6124579830, 8317962540), (8997989, 9125367840, 9318647250), (8998889, 7125368940, 9318427650), (8998898, 6124597830, 8317926540), (9798889, 8029176543, 6218970543), (9798899, 7124568930, 9317826540), (9798989, 9123657840, 9317846250), (9799889, 8123657940, 9317842650), (9888889, 1032987654, 3219087654), (9888898, 9028765431, 3219876540), (9888899, 5124678930, 9312876540), (9888989, 9123567840, 9314876250), (9888998, 5124678930, 8319765240), (9888999, 9132567840, 9413876250), (9889799, 9124678530, 9315872640), (9889889, 8123567940, 9314872650), (9889898, 5124679830, 8319762540), (9889899, 8132567940, 9413872650), (9889989, 9132674850, 9415873260), (9897989, 9123567840, 9316847250), (9898889, 7123568940, 9314827650), (9898898, 5124697830, 8319726540), (9898899, 7132568940, 9413827650), (9898989, 9132647850, 9415837260), (9899889, 8132647950, 9415832760), (9979889, 8123567940, 9317482650), (9988889, 6123578940, 9314287650), (9988898, 5124967830, 8319276540), (9988899, 6132578940, 9413287650), (9988989, 9132467850, 9415387260), (9989889, 8132467950, 9415382760), (9998889, 7132468950, 9415328760)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert56 : { r : Row // check r = true } := by
  have lo : side row56 0 = true := by decide +kernel
  have hi : side row56 1 = true := by decide +kernel
  refine ⟨row56, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group56 := [cert56.val]

private theorem group56_ok : group56.all check = true := by
  change (check cert56.val && true) = true
  rw [cert56.property]
  rfl

private theorem joinChecks {xs ys : List Row} (hx : xs.all check = true)
    (hy : ys.all check = true) : (xs ++ ys).all check = true := by
  rw [List.all_append, hx, hy]; rfl

private def rows : List Row :=
  (((((group1 ++ (group2 ++ group3)) ++ ((group4 ++ group5) ++ (group6 ++ group7))) ++ ((group8 ++ (group9 ++ group10)) ++ ((group11 ++ group12) ++ (group13 ++ group14)))) ++ (((group15 ++ (group16 ++ group17)) ++ ((group18 ++ group19) ++ (group20 ++ group21))) ++ ((group22 ++ (group23 ++ group24)) ++ ((group25 ++ group26) ++ (group27 ++ group28))))) ++ ((((group29 ++ (group30 ++ group31)) ++ ((group32 ++ group33) ++ (group34 ++ group35))) ++ ((group36 ++ (group37 ++ group38)) ++ ((group39 ++ group40) ++ (group41 ++ group42)))) ++ (((group43 ++ (group44 ++ group45)) ++ ((group46 ++ group47) ++ (group48 ++ group49))) ++ ((group50 ++ (group51 ++ group52)) ++ ((group53 ++ group54) ++ (group55 ++ group56))))))

private theorem checked : rows.all check = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks group1_ok (joinChecks group2_ok group3_ok)) (joinChecks (joinChecks group4_ok group5_ok) (joinChecks group6_ok group7_ok))) (joinChecks (joinChecks group8_ok (joinChecks group9_ok group10_ok)) (joinChecks (joinChecks group11_ok group12_ok) (joinChecks group13_ok group14_ok)))) (joinChecks (joinChecks (joinChecks group15_ok (joinChecks group16_ok group17_ok)) (joinChecks (joinChecks group18_ok group19_ok) (joinChecks group20_ok group21_ok))) (joinChecks (joinChecks group22_ok (joinChecks group23_ok group24_ok)) (joinChecks (joinChecks group25_ok group26_ok) (joinChecks group27_ok group28_ok))))) (joinChecks (joinChecks (joinChecks (joinChecks group29_ok (joinChecks group30_ok group31_ok)) (joinChecks (joinChecks group32_ok group33_ok) (joinChecks group34_ok group35_ok))) (joinChecks (joinChecks group36_ok (joinChecks group37_ok group38_ok)) (joinChecks (joinChecks group39_ok group40_ok) (joinChecks group41_ok group42_ok)))) (joinChecks (joinChecks (joinChecks group43_ok (joinChecks group44_ok group45_ok)) (joinChecks (joinChecks group46_ok group47_ok) (joinChecks group48_ok group49_ok))) (joinChecks (joinChecks group50_ok (joinChecks group51_ok group52_ok)) (joinChecks (joinChecks group53_ok group54_ok) (joinChecks group55_ok group56_ok))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem labels : rows.map (fun r => (r.lead,r.ds)) = schedule := by
  decide +kernel

theorem strong (N : ℕ) (hN : 10^10 ≤ N) (hp : IsPandigital N)
    (hsize : (insert 9 (lowSet N)).card ≤ 7)
    (ht : N / top % 10 ∈ leads) (hz : zeroCase (lowSet N)) :
    ∃ m, IsPandigital m ∧ m < 10^10 ∧ IsPandigital (N+m) :=
  assemble rows checked labels N hN hp hsize ht hz

end TwoBands

open TwoBands in
theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H3_R1.H4 := by
  intro N hN _ hp h
  obtain ⟨hcard,hz⟩ := h
  apply strong N hN hp
  · apply (Finset.card_insert_le 9 (lowSet N)).trans
    unfold lowSet
    omega
  · change N / 10^9 % 10 ∈ [7, 8]
    rcases hz with h | ⟨h,_⟩ <;> rw [h] <;> decide
  · trivial
