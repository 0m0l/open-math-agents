import OMAReductions.R_Erdos849_erdos_849_R1
import Mathlib

/-!
# Four rows through 10^36 for the half-triangle in Erdős 849

The computation of multiplicity_cutoff is unconditional. The later
reduction uses it only to remove the finite range. See the parent
reduction for the sharp example 3003.

Use Lucas's theorem with primes larger than the tested columns.
For a largest column from 5 through 15, work on many rows at once.
A bit at offset i of band records whether every modular test allows
the coefficient in that row to appear in the comparison column.
The three bitsets in stages record one, two or three possible partners
among columns 2 through k-1. Column one and k itself cost two rows.

From column 16 there are only 7950 entries left. Transpose the sieve.
For each prime, table stores the set of possible columns for each residue.
Intersect the sets, reserve bit zero and count by removing the highest bit
five times. No external data or native evaluation is used.

The pending PR #160309 suggested looking at the largest columns. Its
monotonicity and injection lemmas are reused below. The modular sieve,
the range, and the bound of four are different.
-/
open Nat
namespace PascalSieve

private def val (n k : ℕ) := n.descFactorial k / k.factorial

private def stamp (w j p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a => a ||| (1 <<< ((val i j % p)*w + j))) p

private def table (w p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j a => a ||| stamp w j p) w

private def flags (w p a : ℕ) := (table w p >>> ((a%p)*w)) &&& (2^w-1)

private def intersect (w a : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldr (fun p b => b &&& flags w p a) (2^w-1)

private def countOk (b : ℕ) : Bool :=
  (Nat.rec (motive := fun _ => ℕ) (b ||| 1) (fun _ x => x % (2^x.log2)) 5) == 0

private def checkCol (w k m : ℕ) (ps : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i b => b && countOk (intersect w (val (2*k+i) k) ps)) m

private def expand (p m : ℕ) (x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun i b => b ||| (b <<< (p*2^i))) m

private def res (p j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a => a ||| (1 <<< (val i j % p))) p

private def matchRows (o p k j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a =>
    if (res p j).testBit (val ((o+i)%p) k % p) then a ||| (1 <<< i) else a) p

private def band (o k j N : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldr (fun p b => b &&& expand p (N/p).log2.succ (matchRows o p k j))
    (2^N-1)

private def stages (o k N : ℕ) (ps : List ℕ) (m : ℕ) :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (0,0,0) (fun i b =>
    let x := band o k (i+2) N ps
    (b.1 ||| x, b.2.1 ||| (b.1 &&& x), b.2.2 ||| (b.2.1 &&& x))) m

private def bigPrimes : List ℕ := [131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]
-- First excluded row in each column, checked below. Entries 0 through 4 are unused.
private def stops : List ℕ := [0,0,0,0,0,41289182,2993798,469655,119043,41476,18034,9205,5295,3338,2261,1621,1217,950,764,632,534,460,403,358,322,293,269,249,232,218,206,196,187,179,172,166,161,157,153,149,146,143,140,138,136,134,133,132,130,129,128,127,127,126,126,125,125,124,124,124,124,124,124]
private def top : Bool := ((List.range 46).map (·+16)).all fun k =>
  checkCol 62 k (stops[k]?.getD 0 - 2*k) bigPrimes

private theorem val_eq (n k : ℕ) : val n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

private theorem residue {p j : ℕ} (hp : p.Prime) (hj : j < p) (n : ℕ) :
    val (n % p) j % p = n.choose j % p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := j)
  rw [Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.choose_zero_right, mul_one] at h
  rw [val_eq]
  exact h.symm

private theorem store_hit (f : ℕ → ℕ) {m t i : ℕ} (ht : t < m)
    (hx : (f t).testBit i = true) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun j a => a ||| f j) m).testBit i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change ((Nat.rec (motive := fun _ => ℕ) 0 (fun j a => a ||| f j) m) ||| f m).testBit i = true
    rw [Nat.testBit_lor, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|h
    · exact Or.inr hx
    · exact Or.inl (ih h)

private theorem store_bit (f : ℕ → ℕ) {m t : ℕ} (ht : t < m) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun j a => a ||| (1 <<< f j)) m).testBit (f t) = true := by
  apply store_hit (fun j => 1 <<< f j) ht
  simp [Nat.testBit_shiftLeft]

private theorem table_hit {p w j : ℕ} (hp : p.Prime) (hw : w ≤ p)
    (hj : j < w) (n : ℕ) :
    (flags w p (n.choose j)).testBit j = true := by
  simp only [flags, Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hj, decide_true, Bool.and_true]
  apply store_hit (fun j => stamp w j p) hj
  rw [← residue hp (hj.trans_le hw) n]
  exact store_bit (fun i => (val i j % p) * w + j) (Nat.mod_lt n hp.pos)

private theorem hit {w j : ℕ} (hj : j < w) (n : ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ w ≤ p) :
    (intersect w (n.choose j) ps).testBit j = true := by
  induction ps with
  | nil => simp [intersect, hj]
  | cons p ps ih =>
    change (intersect w (n.choose j) ps &&& flags w p (n.choose j)).testBit j = true
    obtain ⟨h,hw⟩ := hp p (by simp)
    rw [Nat.testBit_land, ih (fun q hq => hp q (by simp [hq])), table_hit h hw hj]
    rfl

private theorem dropBit (b : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, b.testBit j = true) :
    ∀ j ∈ s.erase b.log2, (b % (2^b.log2)).testBit j = true := by
  intro j hj
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have he := hs j hj
  have nz : b ≠ 0 := by intro h; simp [h] at he
  have le : j ≤ b.log2 := (Nat.le_log2 nz).mpr (by
    by_contra! h
    exact absurd he (by simp [Nat.testBit_lt_two_pow h]))
  simp [Nat.testBit_mod_two_pow, lt_of_le_of_ne le hne, he]

private theorem count_bound (m b : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, b.testBit j = true)
    (hc : Nat.rec (motive := fun _ => ℕ) b (fun _ x => x % (2^x.log2)) m = 0) :
    s.card ≤ m := by
  induction m generalizing b s with
  | zero =>
    change b = 0 at hc
    have e : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa [hc] using hs i hi
    simp [e]
  | succ m ih =>
    have h := ih _ _ (dropBit b s hs) (by
      have ex (r : ℕ) : Nat.rec (motive := fun _ => ℕ) (b % (2^b.log2)) (fun _ x => x % (2^x.log2)) r =
          Nat.rec (motive := fun _ => ℕ) b (fun _ x => x % (2^x.log2)) (r+1) := by
        induction r with
        | zero => rfl
        | succ r ihr =>
          exact congrArg (fun x : ℕ => x % (2^x.log2)) ihr
      exact (ex m).trans hc)
    have hle := Finset.pred_card_le_card_erase (s := s) (a := b.log2)
    omega

private theorem expand_hit {p n x : ℕ} (m : ℕ) (hn : n < p * 2^m)
    (hx : x.testBit (n%p) = true) : (expand p m x).testBit n = true := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero,mul_one] at hn
    rw [Nat.mod_eq_of_lt hn] at hx
    exact hx
  | succ m ih =>
    change (expand p m x ||| (expand p m x <<< (p*2^m))).testBit n = true
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases lt_or_ge n (p*2^m) with h|h
    · exact Or.inl (ih h hx)
    · refine Or.inr ⟨h, ih ?_ ?_⟩
      · rw [pow_succ, ← mul_assoc] at hn
        omega
      · have he : n%p = (n-p*2^m)%p := by
          conv_lhs => rw [← Nat.sub_add_cancel h]
          exact Nat.add_mul_mod_self_left _ _ _
        rwa [← he]

private theorem match_hit {o p n k m j : ℕ} (hp : p.Prime) (hk : k < p) (hj : j < p)
    (he : (o+n).choose k = m.choose j) : (matchRows o p k j).testBit (n%p) = true := by
  have hr : (res p j).testBit (val ((o+(n%p))%p) k % p) = true := by
    rw [Nat.add_mod_mod, residue hp hk (o+n), he, ← residue hp hj m]
    exact store_bit (fun i => val i j % p) (Nat.mod_lt m hp.pos)
  let f (i : ℕ) := if (res p j).testBit (val ((o+i)%p) k % p) then 1 <<< i else (0 : ℕ)
  have aux (i b : ℕ) : (if (res p j).testBit (val ((o+i)%p) k % p) then b ||| (1 <<< i) else b) =
      b ||| f i := by unfold f; split <;> simp
  unfold matchRows
  simp_rw [aux]
  rw [Nat.add_mod_mod] at hr
  exact store_hit f (Nat.mod_lt n hp.pos) (by simp [f, hr, Nat.testBit_shiftLeft])

private theorem band_hit {o N n k m j : ℕ} (hn : n < N)
    (hj : j < k) (he : (o+n).choose k = m.choose j)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p ∧ k < p) :
    (band o k j N ps).testBit n = true := by
  induction ps with
  | nil =>
    simp [band, hn]
  | cons p ps ih =>
    change (band o k j N ps &&& expand p (N/p).log2.succ (matchRows o p k j)).testBit n = true
    obtain ⟨h,hw⟩ := hp p (by simp)
    rw [Nat.testBit_land, Bool.and_eq_true]
    refine ⟨ih (fun q hq => hp q (by simp [hq])), expand_hit _ ?_
      (match_hit h hw (hj.trans hw) he)⟩
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul h.pos]
    exact lt_of_le_of_lt (Nat.div_le_div_right hn.le) Nat.lt_log2_self

private theorem stage_hit (o k N n : ℕ) (ps : List ℕ) (m : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 2 ≤ j ∧ j < m + 2 ∧ (band o k j N ps).testBit n = true) :
    let b := stages o k N ps m
    (1 ≤ s.card → b.1.testBit n = true) ∧
    (2 ≤ s.card → b.2.1.testBit n = true) ∧
    (3 ≤ s.card → b.2.2.testBit n = true) := by
  induction m generalizing s with
  | zero =>
    have e : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := hs i hi
      omega
    simp [e]
  | succ m ih =>
    let b := stages o k N ps m
    let x := band o k (m+2) N ps
    have e : stages o k N ps (m+1) =
        (b.1 ||| x, b.2.1 ||| (b.1 &&& x), b.2.2 ||| (b.2.1 &&& x)) := rfl
    rw [e]
    simp only [Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
    by_cases h : m+2 ∈ s
    · have hx : x.testBit n = true := (hs _ h).2.2
      obtain ⟨h1,h2,_⟩ := ih (s.erase (m+2)) (by
        intro j hj
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        obtain ⟨lo,hi,hb⟩ := hs j hj
        exact ⟨lo, by omega, hb⟩)
      have := Finset.card_erase_add_one h
      exact ⟨fun _ => Or.inr hx, fun _ => Or.inr ⟨h1 (by omega), hx⟩,
        fun _ => Or.inr ⟨h2 (by omega), hx⟩⟩
    · obtain ⟨h1,h2,h3⟩ := ih s (by
        intro j hj
        obtain ⟨lo,hi,hb⟩ := hs j hj
        have hne : j ≠ m+2 := fun he => h (he ▸ hj)
        exact ⟨lo, by omega, hb⟩)
      exact ⟨fun h => Or.inl (h1 h), fun h => Or.inl (h2 h),
        fun h => Or.inl (h3 h)⟩

private theorem check_hit (w k : ℕ) (ps : List ℕ) {n m : ℕ} (hn : 2*k ≤ n)
    (hlt : n < m + 2*k) (hc : checkCol w k m ps = true) :
    countOk (intersect w (n.choose k) ps) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (checkCol w k m ps && countOk (intersect w (val (2*k+m) k) ps)) = true at hc
    obtain ⟨hc, hd⟩ := Bool.and_eq_true _ _ |>.mp hc
    rcases lt_or_ge n (m+2*k) with h|h
    · exact ih h hc
    · rwa [val_eq, show 2*k+m=n by omega] at hd

private theorem at_most_four_low {o n k N : ℕ} (hk : 5 ≤ k)
    (hi : n < N) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ k < p)
    (hc : (stages o k N ps (k-2)).2.2 = 0)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ k ∧ ∃ m : ℕ, (o+n).choose k = m.choose j) :
    s.card ≤ 4 := by
  let t := (s.erase 1).erase k
  have ht : ∀ j ∈ t, 2 ≤ j ∧ j < k-2+2 ∧ (band o k j N ps).testBit n = true := by
    intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hn1,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hl,hu,m,he⟩ := hs j hj
    exact ⟨by omega, by omega, band_hit hi (by omega) he ps hp⟩
  have ha := Finset.pred_card_le_card_erase (s := s) (a := 1)
  have hb : (s.erase 1).card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  by_contra! h
  have hbit := (stage_hit o k N n ps (k-2) t ht).2.2 (by omega)
  simp [hc] at hbit

private theorem at_most_four_high {n k N : ℕ} (hk : k < 62)
    (lo : 2*k ≤ n) (hi : n < N)
    (hc : checkCol 62 k (N-2*k) bigPrimes = true)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ k ∧ ∃ m : ℕ, n.choose k = m.choose j) :
    s.card ≤ 4 := by
  have hp : ∀ p ∈ bigPrimes, Nat.Prime p ∧ 62 ≤ p := by
    simp only [bigPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
      and_true]
    decide +kernel
  have e := check_hit 62 k bigPrimes lo (by omega) hc
  let b := intersect 62 (n.choose k) bigPrimes ||| 1
  have hb : ∀ j ∈ insert 0 s, b.testBit j = true := by
    intro j hj
    rw [Nat.testBit_lor, Bool.or_eq_true]
    rcases Finset.mem_insert.mp hj with rfl|hs'
    · exact Or.inr rfl
    obtain ⟨_,hj,m,he⟩ := hs j hs'
    left
    rw [he]
    exact hit (w := 62) (hj.trans_lt hk) m bigPrimes hp
  have h := count_bound 5 b (insert 0 s) hb (by
    simp only [countOk, beq_iff_eq] at e
    exact e)
  have hz : 0 ∉ s := fun h0 => by have := (hs 0 h0).1; omega
  rw [Finset.card_insert_of_notMem hz] at h
  omega

private def lowPrimes : List ℕ := [19,23,29,31,37,41,43,47,53,59,61,67,71]
private def midPrimes : List ℕ := [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
private def stopRow (k : ℕ) : ℕ := stops[k]?.getD 0

private theorem stops_ok {k : ℕ} (hk : 5 ≤ k) (hk' : k < 62) :
    10^36 < val (stopRow k) k := by
  have h : (List.range 62).all (fun i => decide (i < 5 ∨ 10^36 < val (stopRow i) i)) = true := by
    decide +kernel
  have hh := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk'))
  exact hh.resolve_left (by omega)

set_option maxHeartbeats 4000000 in
private theorem fifth {q : ℕ} (hq : q < 14) :
    (stages (10+3000000*q) 5 3000000 lowPrimes 3).2.2 = 0 := by
  interval_cases q <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem middle {k : ℕ} (hk : 6 ≤ k) (hk' : k < 16) :
    (stages (2*k) k (stopRow k - 2*k) midPrimes (k-2)).2.2 = 0 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem upper_checked : top = true := by
  decide +kernel

private theorem verified_columns {n k : ℕ} (hk : 5 ≤ k) (hk' : k < 62)
    (lo : 2*k ≤ n) (hi : n < stopRow k)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ k ∧ ∃ m : ℕ, n.choose k = m.choose j) :
    s.card ≤ 4 := by
  by_cases he : k = 5
  · subst k
    have le : n < 41289182 := hi
    let q := (n-10)/3000000
    let r := (n-10)%3000000
    have hq : q < 14 := by unfold q; omega
    have hr : r < 3000000 := Nat.mod_lt _ (by decide)
    have er : 10 + 3000000*q + r = n := by unfold q r; omega
    have hp : ∀ p ∈ lowPrimes, Nat.Prime p ∧ 5 < p := by
      simp only [lowPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      decide +kernel
    exact at_most_four_low le_rfl hr lowPrimes hp (fifth hq) s (by rwa [er])
  by_cases he : k < 16
  · have hp : ∀ p ∈ midPrimes, Nat.Prime p ∧ 16 ≤ p := by
      simp only [midPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      decide +kernel
    have hp' : ∀ p ∈ midPrimes, Nat.Prime p ∧ k < p := fun p h =>
      ⟨(hp p h).1, he.trans_le (hp p h).2⟩
    exact at_most_four_low hk (show n-2*k < stopRow k - 2*k by omega) midPrimes hp'
      (middle (by omega) he) s (by rwa [Nat.add_sub_of_le lo])
  · have hm : k ∈ (List.range 46).map (·+16) := by
      exact List.mem_map.mpr ⟨k-16, List.mem_range.mpr (by omega), by omega⟩
    have hx : checkCol 62 k (stopRow k - 2*k) bigPrimes = true :=
      List.all_eq_true.mp upper_checked k hm
    exact at_most_four_high hk' lo hi hx s hs

-- Adapted from @BigBastid, https://github.com/lefttosolve2/open-math-agents/pull/160309
private theorem column_mono {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem row_injective {n n' k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hn' : 2*k ≤ n') (he : n.choose k = n'.choose k) : n = n' := by
  have strict {x y : ℕ} (hxy : x < y) (hx : 2*k ≤ x) : x.choose k < y.choose k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (by omega : x+1 ≤ y))
    rw [Nat.choose_succ_succ]
    have hpos : 0 < x.choose j := Nat.choose_pos (by omega)
    omega
  rcases lt_trichotomy n n' with h | rfl | h
  · exact ((strict h hn).ne he).elim
  · rfl
  · exact ((strict h hn').ne he.symm).elim

private theorem columns {a : ℕ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a) :
    ∃ c : Finset ℕ, c.card = s.card ∧
      ∀ j ∈ c, 1 ≤ j ∧ ∃ n ∈ s, 2*j ≤ n ∧ n.choose j = a := by
  classical
  have hh (n) : ∃ k, n ∈ s → 1 ≤ k ∧ 2*k ≤ n ∧ n.choose k = a := by
    by_cases h : n ∈ s
    · obtain ⟨k,hk⟩ := hs n h
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using hh
  refine ⟨s.image f, Finset.card_image_iff.mpr ?_, ?_⟩
  · intro n hn m hm he
    obtain ⟨hl,hu,hv⟩ := hf n hn
    obtain ⟨_,hu',hv'⟩ := hf m hm
    rw [← he] at hu' hv'
    exact row_injective hl hu hu' (hv.trans hv'.symm)
  · intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(hf n hn).1,n,hn,(hf n hn).2⟩

/-- At most four rows on the left half, including the middle, through 10^36. -/
theorem multiplicity_cutoff {a : ℕ} (s : Finset ℕ) (ha : a ≤ 10^36)
    (hs : ∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a) : s.card ≤ 4 := by
  obtain ⟨c,hc,hj⟩ := columns s hs
  rw [← hc]
  by_contra! h
  have ne : c.Nonempty := Finset.card_pos.mp (by omega)
  let k := c.max' ne
  have hmax : ∀ j ∈ c, j ≤ k := fun j h => Finset.le_max' c j h
  have hk : 5 ≤ k := by
    have le : c ⊆ Finset.Icc 1 k := fun j h =>
      Finset.mem_Icc.mpr ⟨(hj j h).1,hmax j h⟩
    have hb := Finset.card_le_card le
    rw [Nat.card_Icc] at hb
    omega
  obtain ⟨_,n,_,lo,he⟩ := hj k (Finset.max'_mem c ne)
  have hk' : k < 62 := by
    by_contra! hl
    have lb := (Nat.choose_le_choose 62 (show 124 ≤ n by omega)).trans (column_mono hl lo)
    have gt : 10^36 < (124 : ℕ).choose 62 := by rw [← val_eq]; decide +kernel
    omega
  have hi : n < stopRow k := by
    by_contra! hn
    have hl := Nat.choose_le_choose k hn
    have gt := stops_ok hk hk'
    rw [val_eq] at gt
    omega
  apply (not_le_of_gt h)
  apply verified_columns hk hk' lo hi
  intro j hj'
  obtain ⟨h1,m,_,_,hm⟩ := hj j hj'
  exact ⟨h1,hmax j hj',m,he.trans hm.symm⟩

/-- A seventh or later column forces a small row relative to the value.
The constant is 7! + 1 and includes the loss from the falling factorial. -/
theorem row_power {n k a : ℕ} (hk : 7 ≤ k) (hn : 2*k ≤ n)
    (he : n.choose k = a) (ha : 10^36 < a) : n^7 ≤ 5041*a := by
  by_cases small : n ≤ 400000
  · have h := Nat.pow_le_pow_left small 7
    omega
  have large : 399994*n ≤ 400000*(n+1-7) := by omega
  have h₁ : (n+1-7)^7 ≤ 5040*a := by
    have h := Nat.pow_sub_le_descFactorial n 7
    rw [Nat.descFactorial_eq_factorial_mul_choose, show (7 : ℕ).factorial = 5040 by decide] at h
    exact h.trans (Nat.mul_le_mul_left 5040 ((column_mono hk hn).trans_eq he))
  have h₂ := Nat.pow_le_pow_left large 7
  rw [mul_pow, mul_pow] at h₂
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (399994 : ℕ)^7)
  calc
    _ ≤ 400000^7 * (n+1-7)^7 := h₂
    _ ≤ 400000^7 * (5040*a) := Nat.mul_le_mul_left _ h₁
    _ ≤ _ := by rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right a (by decide)

-- uses note #1383002
-- @ihor-sokoliuk's prime-power product argument, applied with a uniform seventh-power bound.
theorem support {n k a : ℕ} (hk : 7 ≤ k) (hn : 2*k ≤ n)
    (he : n.choose k = a) (ha : 10^36 < a) :
    7 ≤ a.primeFactors.card ∧ ∀ p : ℕ, (p ^ a.factorization p)^7 ≤ 5041*a := by
  have hn' : 0 < n := by omega
  have h := row_power hk hn he ha
  have hq (p : ℕ) : p ^ a.factorization p ≤ n := by
    rw [← he]
    exact Nat.pow_factorization_choose_le hn'
  refine ⟨?_,fun p => (Nat.pow_le_pow_left (hq p) 7).trans h⟩
  by_contra! hsmall
  have le : a ≤ n^6 := by
    calc
      a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
        (Nat.prod_factorization_pow_eq_self (by omega : a ≠ 0)).symm
      _ ≤ ∏ _p ∈ a.primeFactors, n := Finset.prod_le_prod' fun p _ => hq p
      _ = n ^ a.primeFactors.card := by simp
      _ ≤ n^6 := Nat.pow_le_pow_right hn' (by omega)
  have hn6 : 5041 < n := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 6
    omega
  rw [pow_succ] at h
  have hlt := Nat.mul_lt_mul_of_pos_left hn6 (pow_pos hn' 6)
  exact (not_le_of_gt hlt) (h.trans (by rw [mul_comm 5041]; exact Nat.mul_le_mul_right _ le))

/-- If the two small columns do not meet here, six witnessed rows
already force a seventh column, irrespective of how large the other rows are. -/
theorem sixth_gap {a : ℕ} (s : Finset ℕ) (hc : 5 < s.card)
    (hs : ∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a)
    (hsmall : ¬ ∃ m n : ℕ, m.choose 2 = a ∧ n.choose 3 = a) :
    ∃ n ∈ s, ∃ k ≥ 7, 2*k ≤ n ∧ n.choose k = a := by
  obtain ⟨c,he,hj⟩ := columns s hs
  by_contra! h
  have sub : c ⊆ Finset.Icc 1 6 := by
    intro j hmem
    obtain ⟨hl,n,hn,hu,eq⟩ := hj _ hmem
    exact Finset.mem_Icc.mpr ⟨hl, by
      by_contra! hlt
      exact h n hn j (by omega) hu eq⟩
  have eq : c = Finset.Icc 1 6 := Finset.eq_of_subset_of_card_le sub (by
    rw [Nat.card_Icc, he]
    omega)
  obtain ⟨_,m,_,_,hm⟩ := hj 2 (by rw [eq]; decide)
  obtain ⟨_,n,_,_,hn⟩ := hj 3 (by rw [eq]; decide)
  exact hsmall ⟨m,n,hm,hn⟩

end PascalSieve

namespace OMA.R_Erdos849_erdos_849_R1_H2_R2

/-- A weak version of the classical triangular-tetrahedral intersection
theorem of Avanesov. See https://oeis.org/A027568 and the Roberts reference. -/
def H1 : Prop :=
  ∀ m n : ℕ, m.choose 2 = n.choose 3 → m.choose 2 ≤ 7140

/-- The outstanding descent for coefficients with at least seven prime
factors and no large prime-power component. -/
def H2 : Prop :=
  ∀ (t a : ℕ) (s : Finset ℕ), 5 ≤ t → t < s.card →
    10^36 < a → 7 ≤ a.primeFactors.card →
    (∀ p : ℕ, (p ^ a.factorization p)^7 ≤ 5041*a) →
    (∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a) →
    ∃ (b : ℕ) (u : Finset ℕ), b < a ∧ t ≤ u.card ∧
      ∀ n ∈ u, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = b

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1.H2 := by
  intro small descent t a s ht hc hs
  have ha : 10^36 < a := by
    by_contra! h
    have := PascalSieve.multiplicity_cutoff s h hs
    omega
  have ex : ¬ ∃ m n : ℕ, m.choose 2 = a ∧ n.choose 3 = a := by
    rintro ⟨m,n,hm,hn⟩
    have := small m n (hm.trans hn.symm)
    omega
  obtain ⟨n,_,k,hk,hu,he⟩ := PascalSieve.sixth_gap s (by omega) hs ex
  obtain ⟨h₁,h₂⟩ := PascalSieve.support hk hu he ha
  exact descent t a s ht hc ha h₁ h₂ hs

end OMA.R_Erdos849_erdos_849_R1_H2_R2
