import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1
import Mathlib

namespace A245211H1
open Finset
open scoped Fin.CommRing

private def foldVal {r : ℕ} [NeZero r] (d : Fin r → ℕ) (i : Fin r) : ℕ :=
  (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0

private def foldPrefix {r : ℕ} [NeZero r] (d : Fin r → ℕ) (k : ℕ) (i : Fin r) : ℕ :=
  (List.range k).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0

private theorem foldPrefix_succ {r : ℕ} [NeZero r] (d : Fin r → ℕ) (k : ℕ) (i : Fin r) :
    foldPrefix d (k + 1) i = d (i + (Nat.cast k : Fin r)) * foldPrefix d k i + 2 ^ k := by
  simp [foldPrefix, List.range_succ]

private theorem foldPrefix_shift {r : ℕ} [NeZero r] (d : Fin r → ℕ) (k : ℕ) (i : Fin r) :
    foldPrefix d (k + 1) i =
      (∏ j ∈ Finset.Ico 1 (k + 1), d (i + (Nat.cast j : Fin r))) + 2 * foldPrefix d k (i + 1) := by
  induction k with
  | zero =>
    simp [foldPrefix]
  | succ k ih =>
    rw [foldPrefix_succ, ih, foldPrefix_succ]
    have hprod : (∏ j ∈ Finset.Ico 1 (k + 2), d (i + (Nat.cast j : Fin r))) =
        d (i + (Nat.cast (k + 1) : Fin r)) * ∏ j ∈ Finset.Ico 1 (k + 1), d (i + (Nat.cast j : Fin r)) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Finset.prod_Ico_succ_top (by omega), mul_comm]
    have hidx : (i + 1) + (Nat.cast k : Fin r) = i + (Nat.cast (k + 1) : Fin r) := by
      push_cast; ring
    rw [hprod, hidx, pow_succ']
    ring

private theorem foldVal_step {r : ℕ} [NeZero r] (hr : 1 ≤ r) (d : Fin r → ℕ)
    (hprod : (∏ i, d i) = 2 ^ r + 1) (i : Fin r) :
    2 * foldVal d (i + 1) + 1 = d i * foldVal d i := by
  have h1 : foldVal d i = foldPrefix d ((r - 1) + 1) i := by
    simp [foldVal, foldPrefix, Nat.sub_add_cancel hr]
  have h2 : foldVal d (i + 1) = foldPrefix d ((r - 1) + 1) (i + 1) := by
    simp [foldVal, foldPrefix, Nat.sub_add_cancel hr]
  rw [h1, foldPrefix_shift, h2, foldPrefix_succ]
  have hfull : d i * (∏ j ∈ Finset.Ico 1 r, d (i + (Nat.cast j : Fin r))) = ∏ x : Fin r, d x := by
    have h0 : ∏ j ∈ Finset.Ico 0 r, d (i + (Nat.cast j : Fin r)) =
        d i * ∏ j ∈ Finset.Ico 1 r, d (i + (Nat.cast j : Fin r)) := by
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega)]
      simp
    rw [← h0, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    have hcast : ∀ j : Fin r, (Nat.cast j.val : Fin r) = j := fun j => Fin.cast_val_eq_self j
    simp_rw [hcast]
    exact Fintype.prod_equiv (Equiv.addLeft i) _ d (fun _ => rfl)
  have hwrap : (i + 1) + (Nat.cast (r - 1) : Fin r) = i := by
    have hr0 : (Nat.cast r : Fin r) = 0 := by
      apply Fin.ext
      simp
    calc (i + 1) + (Nat.cast (r - 1) : Fin r)
        = i + ((Nat.cast (r - 1) : Fin r) + (Nat.cast 1 : Fin r)) := by push_cast; ring
      _ = i + (Nat.cast ((r - 1) + 1) : Fin r) := by push_cast; rfl
      _ = i + (Nat.cast r : Fin r) := by rw [Nat.sub_add_cancel hr]
      _ = i := by rw [hr0, add_zero]
  rw [Nat.sub_add_cancel hr] at *
  rw [mul_add (d i), hfull, hprod, hwrap]
  have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [← h2r]
  ring

private def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

private theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod d hL
  induction L with
  | nil =>
    intro hL d hprod
    refine ⟨Fin.elim0, fun i => ?_⟩
    have hdiv : d i ∣ 1 := by
      simpa only [hprod, List.prod_nil] using (dvd_prod_of_mem d (mem_univ i))
    simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
    intro hL d hprod
    have hq : q.Prime := hL q (by simp)
    have htailprime : ∀ t ∈ L, t.Prime := fun t ht => hL t (by simp [ht])
    have hqdiv : q ∣ ∏ i, d i := by
      rw [hprod, List.prod_cons]; exact dvd_mul_right q L.prod
    obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
    obtain ⟨c, hc⟩ := ha
    let rest : ι → ℕ := fun i => if a = i then c else d i
    have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
      by_cases hai : a = i
      · subst i; simpa [rest] using hc
      · simp [rest, hai]
    have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
      calc (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) := prod_congr rfl fun i _ => hpoint i
        _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i := prod_mul_distrib
        _ = q * ∏ i, rest i := by simp
    have hrest : (∏ i, rest i) = L.prod := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← hsplit, hprod, List.prod_cons]
    obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
    refine ⟨Fin.cons a pos, fun i => ?_⟩
    rw [hpoint i, hpos i]
    simp [tokenMultiplier, Fin.prod_univ_succ]

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.two_mul, pow_add, ← Nat.mul_mod (a ^ n) (a ^ n) m]
    · simp only [Nat.bit_true, ↓reduceIte]
      rw [Nat.two_mul, pow_succ, pow_add, ← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨43691, 6, [2, 5, 17, 257]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨288403, 3, [2, 3, 71, 677]⟩,
  ⟨1153613, 2, [2, 2, 288403]⟩,
  ⟨823679683, 7, [2, 3, 7, 17, 1153613]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨14197, 11, [2, 2, 3, 7, 13, 13]⟩,
  ⟨38767, 5, [2, 3, 7, 13, 71]⟩,
  ⟨143162553165560959297, 10, [2, 2, 2, 2, 2, 2, 3, 7, 7, 17, 43, 109, 347, 14197, 38767]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨3033169, 7, [2, 2, 2, 2, 3, 29, 2179]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨7553921, 3, [2, 2, 2, 2, 2, 2, 2, 5, 11, 29, 37]⟩,
  ⟨35521, 7, [2, 2, 2, 2, 2, 2, 3, 5, 37]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨180689251, 2, [2, 3, 5, 5, 5, 7, 127, 271]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨17681, 3, [2, 2, 2, 2, 5, 13, 17]⟩,
  ⟨35363, 2, [2, 17681]⟩,
  ⟨113515231, 7, [2, 3, 5, 107, 35363]⟩,
  ⟨76736296157, 2, [2, 2, 13, 13, 113515231]⟩,
  ⟨999802854724715300883845411, 6, [2, 5, 7, 29, 35521, 180689251, 76736296157]⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide

private theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

private theorem quietBlock_gen (K r B M : ℕ) (hKM : K < M) (pos : Fin K → Fin r) :
    ∃ t : ℕ, t < M ∧ ∀ j : Fin K, (pos j).val / B ≠ t := by
  let used := Finset.univ.image (fun i : Fin K => (pos i).val / B)
  have size : used.card ≤ K := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin K => (pos i).val / B))
  by_contra! h
  have sub : Finset.range M ⊆ used := by
    intro t ht
    obtain ⟨j, hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have hle := Finset.card_le_card sub
  simp at hle
  omega

private theorem mod_step_eq (q inv2 : ℕ) (hq : 1 < q) (hinv : 2 * inv2 % q = 1)
    {a b c : ℕ} (heq : 2 * b + 1 = a * c) :
    b % q = ((a % q * (c % q) + (q - 1)) * inv2) % q := by
  have h1 : (2 * b + 1) % q = (a * c) % q := congrArg (· % q) heq
  have h2 : ((2 * b + 1 + (q - 1)) * inv2) % q = ((a % q * (c % q) + (q - 1)) * inv2) % q := by
    rw [Nat.mul_mod, Nat.add_mod (2 * b + 1), h1, Nat.mul_mod a c, ← Nat.add_mod, ← Nat.mul_mod]
  have h3 : (2 * b + 1 + (q - 1)) * inv2 = (2 * inv2) * b + q * inv2 := by
    have : 1 + (q - 1) = q := by omega
    calc (2 * b + 1 + (q - 1)) * inv2 = (2 * b + (1 + (q - 1))) * inv2 := by ring
      _ = (2 * b + q) * inv2 := by rw [this]
      _ = (2 * inv2) * b + q * inv2 := by ring
  rw [h3, Nat.add_mul_mod_self_left, Nat.mul_mod (2 * inv2), hinv, one_mul, Nat.mod_mod] at h2
  exact h2

private def bitMask (K : ℕ) (P : Fin K → Bool) : ℕ :=
  ∑ j : Fin K, if P j then 2 ^ j.val else 0

private theorem bitMask_lt (K : ℕ) (P : Fin K → Bool) : bitMask K P < 2 ^ K := by
  induction K with
  | zero => simp [bitMask]
  | succ K ih =>
    simp only [bitMask, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun j => P j.castSucc)
    simp only [bitMask] at hlt
    have hlast : (if P (Fin.last K) = true then 2 ^ K else 0) ≤ 2 ^ K := by split_ifs <;> omega
    have : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
    omega

private theorem testBit_bitMask (K : ℕ) (P : Fin K → Bool) (i : ℕ) :
    (bitMask K P).testBit i = if h : i < K then P ⟨i, h⟩ else false := by
  induction K generalizing i with
  | zero => simp [bitMask]
  | succ K ih =>
    simp only [bitMask, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlow : ∑ j : Fin K, (if P j.castSucc = true then 2 ^ j.val else 0) < 2 ^ K :=
      bitMask_lt K (fun j => P j.castSucc)
    have hmul : (if P (Fin.last K) = true then 2 ^ K else 0) =
        2 ^ K * (if P (Fin.last K) = true then 1 else 0) := by split_ifs <;> simp
    rw [hmul, add_comm, Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hi : i < K
    · simp only [hi, ↓reduceIte, show i < K + 1 by omega, ↓reduceDIte]
      have hih := ih (fun j => P j.castSucc) i
      simp only [bitMask, hi, ↓reduceDIte] at hih
      exact hih
    · by_cases hik : i = K
      · subst i
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, show K < K + 1 by omega, ↓reduceDIte]
        change (if P (Fin.last K) = true then 1 else 0).testBit 0 = P (Fin.last K)
        cases hP : P (Fin.last K) <;> simp
      · have hne : i - K ≠ 0 := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        simp only [hi, ↓reduceIte, show ¬ (i < K + 1) by omega, ↓reduceDIte, hm]
        cases hP : P (Fin.last K) <;> simp [Nat.testBit_succ]

private theorem bitMask_and_self (K : ℕ) (P Q : Fin K → Bool)
    (hPQ : ∀ j, P j = true → Q j = true) :
    (bitMask K P &&& bitMask K Q) = bitMask K P := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_bitMask, testBit_bitMask]
  split_ifs with hi
  · cases hP : P ⟨i, hi⟩
    · simp
    · simp [hPQ ⟨i, hi⟩ hP]
  · simp

private theorem bitMask_xor_eq (K : ℕ) (P Q R : Fin K → Bool)
    (hPQR : ∀ j, xor (P j) (Q j) = R j) :
    (bitMask K P ^^^ bitMask K Q) = bitMask K R := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_bitMask, testBit_bitMask, testBit_bitMask]
  split_ifs with hi
  · exact hPQR ⟨i, hi⟩
  · simp

private theorem bitMask_all_true (K : ℕ) :
    bitMask K (fun _ => true) = 2 ^ K - 1 := by
  induction K with
  | zero => simp [bitMask]
  | succ K ih =>
    simp only [bitMask, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ↓reduceIte] at ih ⊢
    rw [ih]
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private theorem foldl_prod_eq_fin_prod (L : List ℕ) (K : ℕ) (hK : L.length = K) (m : ℕ) :
    (List.range K).foldl (fun acc j => if m.testBit j then acc * L.getD j 1 else acc) 1 =
      ∏ j : Fin K, if m.testBit j.val then L[j.val]'(by omega) else 1 := by
  have aux : ∀ n,
      (List.range n).foldl (fun acc j => if m.testBit j then acc * L.getD j 1 else acc) 1 =
        ∏ j ∈ Finset.range n, if m.testBit j then L.getD j 1 else 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.prod_range_succ]
      split_ifs <;> simp
  rw [aux K, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : j.val < L.length := by omega
  simp [List.getD_eq_getElem?_getD, hj]

section Case119

private abbrev primes119 : List ℕ := [3, 43, 43691, 823679683, 143162553165560959297]
private theorem primes119_prime : ∀ p ∈ primes119, Nat.Prime p := certified (by decide)
private abbrev pmod119 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 3, 3, 3), (1, 3, 10, 5), (2, 1, 10, 10), (1, 3, 2, 5), (1, 2, 3, 6)]

private def maskMod119 (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (List.range 5).foldl (fun (acc : ℕ × ℕ × ℕ × ℕ) (j : ℕ) =>
    if m.testBit j then
      let pm := pmod119.getD j (1, 1, 1, 1)
      (acc.1 * pm.1 % 3, acc.2.1 * pm.2.1 % 5, acc.2.2.1 * pm.2.2.1 % 11, acc.2.2.2 * pm.2.2.2 % 19)
    else acc) (1, 1, 1, 1)

private def adv119 (dm : ℕ × ℕ × ℕ × ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (((dm.1 * s.1 + 2) * 2) % 3,
   ((dm.2.1 * s.2.1 + 4) * 3) % 5,
   ((dm.2.2.1 * s.2.2.1 + 10) * 6) % 11,
   ((dm.2.2.2 * s.2.2.2 + 18) * 10) % 19)

private def live119 (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2 != 0

private abbrev base119 : ℕ × ℕ × ℕ × ℕ := (2, 4, 10, 18)

private def enc119 (s : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  s.1 + 3 * (s.2.1 + 5 * (s.2.2.1 + 11 * s.2.2.2))

private def table119 : List ℕ := [
  0x804000420000000000100020000000800000022000000000100030000000800000000004000000100020100020004000400004020800000000000000800100420004000004000000104800900020800006020904100030100c000000200001000000000000200048008040808041000000061000041040000001004001040008001000000040001040000040000008040208100000009000000000000000000008000048000041204040000000001200000000008000000000000000000000000000000000000000000000001000141840008001200000000208000a0010000000802100800000000804000030104020000120c00004020884020804004020000100800000000900000024102000804000000000000104000000000000000120812000000000000000002010100100000000000800000020004000400000020000000000120000004020802000000104000000000820000020800000020004000400100400000000000100000002010000000000000000000000000000000000000000000000,
  0x0,
  0x10000000000100000000000000000000000000000800000000004000000000020000000000000000000000800000010000000000000000000000000000000000400000000000000000000100020000000000000000100400004000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000004000000100000000000000000000000000000000000000000000000000000000000000000000000800000400000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000800000000000010800000002000000004000000000010000000000100000080000000000000000000000000000000000000000000000000000100020000000000000000800000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x10000000000002010000000000000000480000000000000000000000080000000080000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000010000000000000010080000000000000000000002080000000000000000000000000000000000000000002000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000080010000000000000000000000000080400000000000000000000000000080000000000000000000000010000000010000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000010000000400000000000000000000000000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000,
  0x800000800000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000004000000100100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000020000020000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000100000000000000000800000000000000000000000000000000000000800100000000000000000000800000000000000000000000000000000000004000020000000000000000000000000000020000000000000000000000000000000000000000000020000000000000820100000000000020000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000,
  0x2000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010000000000000000000000000000000000000000000000000000000000000000000080000000000000000000002000000000000000000000000000000000010000000000000000080000000000010000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000004000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000100000000004000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000000000000000000000,
  0x20000000000000000000000080000000000000000000000000000080000000000000000000820000000000000000000000000000000000000000000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000004000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000004000000000000400000000000000000000000000000000100000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x800000000000000000000000000000000000000000020004000000000000000000000000010000000000000000000000004000000000000800000000000100000000000000000000000000000000000100000400020000000820000000000100000000000000000800000020000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000804000000000000000000000000000000000000004020000000800000000000000004000000000000000000000000000000000000004000800000000000000004000000000000000000000000000004000000800000000000000080000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x100000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x400000000000000000082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x800000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000004000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

private def inTable119 (m : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (table119.getD m 0).testBit (enc119 s)

private def checkMask119 (rem : ℕ) : Bool :=
  let bits := table119.getD rem 0
  if bits == 0 then true else
  (List.range 19).all fun s3 =>
  (List.range 11).all fun s2 =>
  (List.range 5).all fun s1 =>
  (List.range 3).all fun s0 =>
    let s := (s0, s1, s2, s3)
    if bits.testBit (enc119 s) then
      (List.range 32).all fun sub =>
        if sub &&& rem == sub then
          let ns := adv119 (maskMod119 sub) s
          if live119 ns then inTable119 (rem ^^^ sub) ns else true
        else true
    else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem closed119 : (List.range 32).all checkMask119 = true := by decide

private theorem init119 : inTable119 31 base119 = true := by decide
private theorem final_bad119 : inTable119 0 base119 = false := by decide

private def unitRun119 : ℕ → (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _ => true
  | k + 1, s => live119 s && unitRun119 k (adv119 (1, 1, 1, 1) s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem unitRun119_base :
    ∀ s0 < 3, ∀ s1 < 5, ∀ s2 < 11, ∀ s3 < 19,
      unitRun119 19 (s0, s1, s2, s3) = true → (s0, s1, s2, s3) = base119 := by
  have h : (List.range 3).all (fun s0 =>
            (List.range 5).all (fun s1 =>
            (List.range 11).all (fun s2 =>
            (List.range 19).all (fun s3 =>
              !unitRun119 19 (s0, s1, s2, s3) || decide ((s0, s1, s2, s3) = base119))))) = true := by decide
  intro s0 hs0 s1 hs1 s2 hs2 s3 hs3 hu
  have h0 := List.all_eq_true.mp h s0 (List.mem_range.mpr hs0)
  have h1 := List.all_eq_true.mp h0 s1 (List.mem_range.mpr hs1)
  have h2 := List.all_eq_true.mp h1 s2 (List.mem_range.mpr hs2)
  have h3 := List.all_eq_true.mp h2 s3 (List.mem_range.mpr hs3)
  simpa [hu, Prod.mk.injEq] using h3

private theorem maskMod119_eq (m : ℕ) (hm : m < 32) :
    let prod := ∏ j : Fin 5, if m.testBit j.val then primes119[j.val]'(j.isLt) else 1
    maskMod119 m = (prod % 3, prod % 5, prod % 11, prod % 19) := by
  have h : (List.range 32).all (fun x =>
      let prod := (List.range 5).foldl (fun acc j => if x.testBit j then acc * primes119.getD j 1 else acc) 1
      decide (maskMod119 x = (prod % 3, prod % 5, prod % 11, prod % 19))) = true := by decide
  have hx := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simp only [decide_eq_true_eq] at hx
  have hfold := foldl_prod_eq_fin_prod primes119 5 rfl m
  rw [hfold] at hx
  exact hx

private theorem closed119_step {rem sub : ℕ} {s : ℕ × ℕ × ℕ × ℕ}
    (hrem : rem < 32) (hsub : sub < 32)
    (hs0 : s.1 < 3) (hs1 : s.2.1 < 5) (hs2 : s.2.2.1 < 11) (hs3 : s.2.2.2 < 19)
    (hin : inTable119 rem s = true) (hand : (sub &&& rem) = sub)
    (hl : live119 (adv119 (maskMod119 sub) s) = true) :
    inTable119 (rem ^^^ sub) (adv119 (maskMod119 sub) s) = true := by
  have h1 := List.all_eq_true.mp closed119 rem (List.mem_range.mpr hrem)
  simp only [checkMask119] at h1
  have hbits_ne : (table119.getD rem 0 == 0) = false := by
    cases hbz : (table119.getD rem 0 == 0)
    · rfl
    · simp only [beq_iff_eq] at hbz; simp only [inTable119] at hin; rw [hbz] at hin; simp at hin
  simp only [hbits_ne, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 s.2.2.2 (List.mem_range.mpr hs3)
  have h3 := List.all_eq_true.mp h2 s.2.2.1 (List.mem_range.mpr hs2)
  have h4 := List.all_eq_true.mp h3 s.2.1 (List.mem_range.mpr hs1)
  have h5 := List.all_eq_true.mp h4 s.1 (List.mem_range.mpr hs0)
  simp only [inTable119] at hin
  simp only [hin, ↓reduceIte] at h5
  have h6 := List.all_eq_true.mp h5 sub (List.mem_range.mpr hsub)
  simpa [hand, hl] using h6

private theorem solve119 (d : Fin 119 → ℕ) (hprod : (∏ i, d i) = 2 ^ 119 + 1) :
    ∃ (i : Fin 119) (q : ℕ), 1 < q ∧ q < 2 ^ (119 - 1) ∧ q ∣ foldVal d i := by
  by_contra hno
  push Not at hno
  have hndvd0 : ∀ i : Fin 119, ¬ 3 ∣ foldVal d i := fun i => hno i 3 (by norm_num) (by norm_num)
  have hndvd1 : ∀ i : Fin 119, ¬ 5 ∣ foldVal d i := fun i => hno i 5 (by norm_num) (by norm_num)
  have hndvd2 : ∀ i : Fin 119, ¬ 11 ∣ foldVal d i := fun i => hno i 11 (by norm_num) (by norm_num)
  have hndvd3 : ∀ i : Fin 119, ¬ 19 ∣ foldVal d i := fun i => hno i 19 (by norm_num) (by norm_num)
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes119 primes119_prime d (hprod.trans (by decide))
  let posK : Fin 5 → Fin 119 := fun l => pos ⟨l.val, l.isLt⟩
  obtain ⟨t, ht, hquiet⟩ := quietBlock_gen 5 119 19 6 (by omega) posK
  let s0 : Fin 119 := ⟨19 * t, by omega⟩
  let idx (j : ℕ) : Fin 119 := ⟨(19 * t + j) % 119, Nat.mod_lt _ (by decide)⟩
  have hstep_fold (i : Fin 119) : 2 * foldVal d (i + 1) + 1 = d i * foldVal d i :=
    foldVal_step (by omega) d hprod i
  let X (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    (foldVal d (idx k) % 3, foldVal d (idx k) % 5, foldVal d (idx k) % 11, foldVal d (idx k) % 19)
  have hl (k : ℕ) : live119 (X k) = true := by
    have h0 : foldVal d (idx k) % 3 ≠ 0 := fun h => hndvd0 (idx k) (Nat.dvd_of_mod_eq_zero h)
    have h1 : foldVal d (idx k) % 5 ≠ 0 := fun h => hndvd1 (idx k) (Nat.dvd_of_mod_eq_zero h)
    have h2 : foldVal d (idx k) % 11 ≠ 0 := fun h => hndvd2 (idx k) (Nat.dvd_of_mod_eq_zero h)
    have h3 : foldVal d (idx k) % 19 ≠ 0 := fun h => hndvd3 (idx k) (Nat.dvd_of_mod_eq_zero h)
    simp [live119, X, h0, h1, h2, h3]
  have hX_adv (k : ℕ) : X (k + 1) = adv119 (d (idx k) % 3, d (idx k) % 5, d (idx k) % 11, d (idx k) % 19) (X k) := by
    have hs : idx (k + 1) = idx k + 1 := by
      apply Fin.ext
      change (19 * t + (k + 1)) % 119 = ((19 * t + k) % 119 + 1) % 119
      omega
    have heq := hstep_fold (idx k)
    rw [← hs] at heq
    simp only [X, adv119, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mod_step_eq 3 2 (by decide) (by decide) heq
    · exact mod_step_eq 5 3 (by decide) (by decide) heq
    · exact mod_step_eq 11 6 (by decide) (by decide) heq
    · exact mod_step_eq 19 10 (by decide) (by decide) heq
  have quiet (j : ℕ) (hj : j < 19) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet ⟨l.val, l.isLt⟩
      have hev : (posK ⟨l.val, l.isLt⟩).val = 19 * t + j := by
        change (pos l).val = _
        rw [he]
        change (19 * t + j) % 119 = _
        have : 19 * t + j < 119 := by omega
        exact Nat.mod_eq_of_lt this
      rw [hev] at hh
      omega
    simp [ne]
  have hrun : unitRun119 19 (X 0) = true := by
    have aux : ∀ m (f : ℕ → ℕ × ℕ × ℕ × ℕ), (∀ k, live119 (f k) = true) → (∀ j < m, f (j + 1) = adv119 (1, 1, 1, 1) (f j)) → unitRun119 m (f 0) = true := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ih =>
        intro f hlf hff
        simp only [unitRun119, hlf 0, Bool.true_and]
        rw [← hff 0 (by omega)]
        exact ih (fun k => f (k + 1)) (fun k => hlf _) (fun j hj => hff (j + 1) (by omega))
    refine aux 19 X hl fun j hj => ?_
    rw [hX_adv j, quiet j hj]
  have seed : X 0 = base119 :=
    unitRun119_base _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
      _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) hrun
  let off (l : Fin 5) : ℕ := (posK l - s0).val
  let remMask (k : ℕ) : ℕ := bitMask 5 (fun l => decide (k ≤ off l))
  let subMask (k : ℕ) : ℕ := bitMask 5 (fun l => decide (off l = k))
  have hrem0 : remMask 0 = 31 := by
    have : remMask 0 = bitMask 5 (fun _ => true) := by
      simp [remMask]
    rw [this, bitMask_all_true]; rfl
  have hremr : remMask 119 = 0 := by
    simp only [remMask, bitMask]
    apply Finset.sum_eq_zero
    intro l _
    have hlt : off l < 119 := (posK l - s0).isLt
    simp [show ¬ (119 ≤ off l) by omega]
  have hd_eq (k : ℕ) (hk : k < 119) :
      (d (idx k) % 3, d (idx k) % 5, d (idx k) % 11, d (idx k) % 19) = maskMod119 (subMask k) := by
    rw [maskMod119_eq (subMask k) (bitMask_lt 5 _)]
    have hprod_eq : d (idx k) = ∏ j : Fin 5, if (subMask k).testBit j.val then primes119[j.val]'(j.isLt) else 1 := by
      rw [alloc]
      change (∏ j : Fin 5, if posK j = idx k then primes119[j.val]'(j.isLt) else 1) = _
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [testBit_bitMask]
      simp only [j.isLt, ↓reduceDIte, decide_eq_true_eq]
      have hiff : posK j = idx k ↔ off j = k := by
        have hidx_eq : idx k = s0 + (Nat.cast k : Fin 119) := by
          apply Fin.ext
          change (19 * t + k) % 119 = (19 * t + k % 119) % 119
          rw [Nat.mod_eq_of_lt hk]
        rw [hidx_eq]
        constructor
        · intro h
          have : posK j - s0 = (Nat.cast k : Fin 119) := by rw [h]; ring
          change (posK j - s0).val = k
          rw [this]
          exact Nat.mod_eq_of_lt hk
        · intro h
          have : posK j - s0 = (Nat.cast k : Fin 119) := by
            apply Fin.ext
            change off j = k % 119
            rw [h, Nat.mod_eq_of_lt hk]
          calc posK j = (posK j - s0) + s0 := by ring
            _ = (Nat.cast k : Fin 119) + s0 := by rw [this]
            _ = s0 + (Nat.cast k : Fin 119) := add_comm _ _
      simp [hiff]
    rw [hprod_eq]
  have trace (k : ℕ) (hk : k ≤ 119) : inTable119 (remMask k) (X k) = true := by
    induction k with
    | zero =>
      rw [hrem0, seed]; exact init119
    | succ k ih =>
      have hk' : k < 119 := by omega
      have hprev := ih (by omega)
      have hand : (subMask k &&& remMask k) = subMask k :=
        bitMask_and_self 5 _ _ fun j hj => by simp at hj ⊢; omega
      have hxor : (remMask k ^^^ subMask k) = remMask (k + 1) :=
        bitMask_xor_eq 5 _ _ _ fun j => by
          by_cases h1 : k ≤ off j <;> by_cases h2 : off j = k <;> simp [h1, h2] <;> omega
      have hadv : X (k + 1) = adv119 (maskMod119 (subMask k)) (X k) := by
        rw [hX_adv k, hd_eq k hk']
      rw [hadv, ← hxor]
      exact closed119_step (bitMask_lt 5 _) (bitMask_lt 5 _)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        hprev hand (by rw [← hadv]; exact hl (k + 1))
  have hlast := trace 119 le_rfl
  have hendX : X 119 = X 0 := by
    have : idx 119 = idx 0 := by
      apply Fin.ext
      change (19 * t + 119) % 119 = (19 * t + 0) % 119
      omega
    simp [X, this]
  rw [hremr, hendX, seed, final_bad119] at hlast
  cases hlast

end Case119

section Case145

private abbrev primes145 : List ℕ := [3, 11, 59, 3033169, 7553921, 999802854724715300883845411]
private theorem primes145_prime : ∀ p ∈ primes145, Nat.Prime p := certified (by decide)
private abbrev pmod145 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 3, 3, 3), (2, 1, 0, 11), (2, 4, 4, 7), (1, 4, 7, 9), (2, 1, 1, 11), (2, 1, 3, 8)]

private def maskMod145 (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (List.range 6).foldl (fun (acc : ℕ × ℕ × ℕ × ℕ) (j : ℕ) =>
    if m.testBit j then
      let pm := pmod145.getD j (1, 1, 1, 1)
      (acc.1 * pm.1 % 3, acc.2.1 * pm.2.1 % 5, acc.2.2.1 * pm.2.2.1 % 11, acc.2.2.2 * pm.2.2.2 % 13)
    else acc) (1, 1, 1, 1)

private def adv145 (dm : ℕ × ℕ × ℕ × ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (((dm.1 * s.1 + 2) * 2) % 3,
   ((dm.2.1 * s.2.1 + 4) * 3) % 5,
   ((dm.2.2.1 * s.2.2.1 + 10) * 6) % 11,
   ((dm.2.2.2 * s.2.2.2 + 12) * 7) % 13)

private def live145 (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2 != 0

private abbrev base145 : ℕ × ℕ × ℕ × ℕ := (2, 4, 10, 12)

private def enc145 (s : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  s.1 + 3 * (s.2.1 + 5 * (s.2.2.1 + 11 * s.2.2.2))

private def table145 : List ℕ := [
  0x26104c00884110802104420800130020100000884100822104420880110822004400884130800004c20880110022000400184110026004020080000006004420084010820000c00080010022100400000110822004400804110020104400084000000100000804110822004420884110822104000084110000000000000000000000000000000000000000000000022004400880110020004020804110826004420000110822004400080110000104400080110802000000880110820104c00084010822104400884110000004000800130820104020184120020104000880000020004400080100826104400884130802004c00000000000000000000000000000000000000000000000,
  0x20004000800100020004000800100020000000800100020004000800000000004000000100000004000000100020004000000100020004000000000000000000000000020004000000000000000000000100020000000800100020004000000100020000000800000020004000800100020004000800100000000000000000000000000000000000000000000000020004000800000000004000800100020004000000000000004000000000020004000800100000000000800100020004000800100000004000800100000004000800000020004000800100000004000800000020004000800000020000000800100020004000000000000000000000000000000000000000000000000,
  0x4010000000000080000000004000000000000000000000000000000000000000000000000000100000000000000000000000000080000000000000000000000000020000000020100000080000000000000000000020000000000000000000020000000000100000000000000000000000000000000000000000000000000000000000100000004000000000000100100000000000000000002004800000000000000000800000000000000080010800004000000000002000000000000000000000000000000100020000020002000000804000000000000000000000000000000100000000400000000000000000000000000000000000000000000000,
  0x0,
  0x800000420000000800100000004000804100024080000004000000004000802100000000000100100800004800800000020000000000020824004820000000400000000000100024004000000100020000000800000800000000800100020004010000000020004800800100000000000000000000000000000000000000000000000020004000802100800080010800100020000000000100000004020000000004100000004100804000000900100000004000800000420004000000100800004000800100020004000800100020000000800000020180000800100000000000800100000004000000000000000000000000000000000000000000000000,
  0x0,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000,
  0x0,
  0x80000000000820000020000100400180000002000000000020100020000000000000020000000010000000000080000000000000000800000000004000800000020000000000000000800080000000000000000000000000020004820002000000000000000000000000000000000000000000000000000000000000000000004000000000000000020000020020000000000000000000000002000800000000000020800000000000100004000000000000000004020000000000000000000000400004000004120000000000004000000000020000000000000000800000400004000000000000000000000000000000000000000000000000,
  0x0,
  0x400000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000100000000000100000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000800000000000000000020000100000000000020000000000000000000000000000000000000000000000000000000000000000000000100000000000104000000000020000000000000000000000000000000000000000000000,
  0x0,
  0x2000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000000000080000000000000004000002000000000000000000000000000000000000000000000000420000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080000800000000000000000000000000000000000000000000002000000000000000000400000010000000000080000000000020000000000000000004000000000020000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x2000000000000000000020000000000000000000000000000000000000020004400000000000000000800000020000000080000000000000004000002000000000000000000000000000000000000000000000004420000000000004000000000000000000000000800000000004000800000000000100000000000000000000000000000000000000000000000000000000100100000000020084000800004000000000020000000000120000000000000000002000000000000020000000880010020000000080000000000020004000000000000000000020000800000000000004000800110000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x100000000000000000020000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000100000000000000000000000020000000000000000000000000000000000000000000000000000000000000000100004000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000004000020000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x20000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x20000000000000000000000800000000000000000000000000010000000000000000000000000000000000000020000000000000000004000000000000000000000000000000000000000000000000000100004000000000100000000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000100000000000000000000000000000000004000020000000000000000800000000000000000000000000000000000020000000000000000000020000000020000820000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000000000000000000000000,
  0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x20000000804010802004800800000020000000880100020000800900010820104020880000800004400900100020004000884010000000000800000000100000800000000000020000000000100000000100000000400000000002004000800000002000000804100000004400880030824104020000100000000000000000000000000000000000000000000000020004000804100020000400800100800004800000100022000000800000002000000000010000000000800000020104020000000820004400004110800004800800100020100020084110022004000800000020004020000100800000820000100000004000000000000000000000000000000000000000000000000,
  0x0,
  0x400000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000010000100000000000002000000000000000000000000020000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000002100000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20004000800100000004000800000020000000000000000000000000000000000000002000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000080000000000000000000000000000000010100020000000000000000000000000000000000000010000000000000000000000000000010004000000000000000000000100000000000000000000000000000000000000000000000000,
  0x0,
  0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x400000000000000000000000000020400100000000000000000000000000000000000000000000000800000000000000000000000000000000100000000000000000000000080000000000800000000000000000000000002000800000000000000000084000000000000000000900000800000000000000000000000000000000000000000000000000000000000000000000004000000000010000020000100000000000004100000000000000000000000000000000800804000400004000000000000000000000000000000000800100004000000000000000000000800000400000000000000800004000000000000000000000000000000000000000000000000,
  0x0,
  0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x80000000000000000000000000000000000000000000000000000000000000000000000400000000000000000004000000000020000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000400000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000,
  0x400000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x80000000000000000000000000000000000000000000000000020000000000000000000400004000000000000004000000000000000000000000000100000000000000000000000000000000000000000000000000000000000080000000000000000000000000000800000000000000080100000000000000000000000000000000000000000000000000000000080100000000000000000000000000000000000100000000000000000400000000000000000000000020000000080000000000000000000000000000000000000000000000000020004000000000000004000000000000004000000000000000400000000000000000000000000000000000000000000000,
  0x20000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000004000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000,
  0x4000000000000000010000000000000000000000000000000800000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x400000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

private def inTable145 (m : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (table145.getD m 0).testBit (enc145 s)

private def checkMask145 (rem : ℕ) : Bool :=
  let bits := table145.getD rem 0
  if bits == 0 then true else
  (List.range 13).all fun s3 =>
  (List.range 11).all fun s2 =>
  (List.range 5).all fun s1 =>
  (List.range 3).all fun s0 =>
    let s := (s0, s1, s2, s3)
    if bits.testBit (enc145 s) then
      (List.range 64).all fun sub =>
        if sub &&& rem == sub then
          let ns := adv145 (maskMod145 sub) s
          if live145 ns then inTable145 (rem ^^^ sub) ns else true
        else true
    else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem closed145 : (List.range 64).all checkMask145 = true := by decide

private theorem init145 : inTable145 63 base145 = true := by decide
private theorem final_bad145 : inTable145 0 base145 = false := by decide

private def unitRun145 : ℕ → (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _ => true
  | k + 1, s => live145 s && unitRun145 k (adv145 (1, 1, 1, 1) s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem unitRun145_base :
    ∀ s0 < 3, ∀ s1 < 5, ∀ s2 < 11, ∀ s3 < 13,
      unitRun145 20 (s0, s1, s2, s3) = true → (s0, s1, s2, s3) = base145 := by
  have h : (List.range 3).all (fun s0 =>
            (List.range 5).all (fun s1 =>
            (List.range 11).all (fun s2 =>
            (List.range 13).all (fun s3 =>
              !unitRun145 20 (s0, s1, s2, s3) || decide ((s0, s1, s2, s3) = base145))))) = true := by decide
  intro s0 hs0 s1 hs1 s2 hs2 s3 hs3 hu
  have h0 := List.all_eq_true.mp h s0 (List.mem_range.mpr hs0)
  have h1 := List.all_eq_true.mp h0 s1 (List.mem_range.mpr hs1)
  have h2 := List.all_eq_true.mp h1 s2 (List.mem_range.mpr hs2)
  have h3 := List.all_eq_true.mp h2 s3 (List.mem_range.mpr hs3)
  simpa [hu, Prod.mk.injEq] using h3

private theorem maskMod145_eq (m : ℕ) (hm : m < 64) :
    let prod := ∏ j : Fin 6, if m.testBit j.val then primes145[j.val]'(j.isLt) else 1
    maskMod145 m = (prod % 3, prod % 5, prod % 11, prod % 13) := by
  have h : (List.range 64).all (fun x =>
      let prod := (List.range 6).foldl (fun acc j => if x.testBit j then acc * primes145.getD j 1 else acc) 1
      decide (maskMod145 x = (prod % 3, prod % 5, prod % 11, prod % 13))) = true := by decide
  have hx := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simp only [decide_eq_true_eq] at hx
  have hfold := foldl_prod_eq_fin_prod primes145 6 rfl m
  rw [hfold] at hx
  exact hx

private theorem closed145_step {rem sub : ℕ} {s : ℕ × ℕ × ℕ × ℕ}
    (hrem : rem < 64) (hsub : sub < 64)
    (hs0 : s.1 < 3) (hs1 : s.2.1 < 5) (hs2 : s.2.2.1 < 11) (hs3 : s.2.2.2 < 13)
    (hin : inTable145 rem s = true) (hand : (sub &&& rem) = sub)
    (hl : live145 (adv145 (maskMod145 sub) s) = true) :
    inTable145 (rem ^^^ sub) (adv145 (maskMod145 sub) s) = true := by
  have h1 := List.all_eq_true.mp closed145 rem (List.mem_range.mpr hrem)
  simp only [checkMask145] at h1
  have hbits_ne : (table145.getD rem 0 == 0) = false := by
    cases hbz : (table145.getD rem 0 == 0)
    · rfl
    · simp only [beq_iff_eq] at hbz; simp only [inTable145] at hin; rw [hbz] at hin; simp at hin
  simp only [hbits_ne, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 s.2.2.2 (List.mem_range.mpr hs3)
  have h3 := List.all_eq_true.mp h2 s.2.2.1 (List.mem_range.mpr hs2)
  have h4 := List.all_eq_true.mp h3 s.2.1 (List.mem_range.mpr hs1)
  have h5 := List.all_eq_true.mp h4 s.1 (List.mem_range.mpr hs0)
  simp only [inTable145] at hin
  simp only [hin, ↓reduceIte] at h5
  have h6 := List.all_eq_true.mp h5 sub (List.mem_range.mpr hsub)
  simpa [hand, hl] using h6

private theorem solve145 (d : Fin 145 → ℕ) (hprod : (∏ i, d i) = 2 ^ 145 + 1) :
    ∃ (i : Fin 145) (q : ℕ), 1 < q ∧ q < 2 ^ (145 - 1) ∧ q ∣ foldVal d i := by
  by_contra hno
  push Not at hno
  have hndvd0 : ∀ i : Fin 145, ¬ 3 ∣ foldVal d i := fun i => hno i 3 (by norm_num) (by norm_num)
  have hndvd1 : ∀ i : Fin 145, ¬ 5 ∣ foldVal d i := fun i => hno i 5 (by norm_num) (by norm_num)
  have hndvd2 : ∀ i : Fin 145, ¬ 11 ∣ foldVal d i := fun i => hno i 11 (by norm_num) (by norm_num)
  have hndvd3 : ∀ i : Fin 145, ¬ 13 ∣ foldVal d i := fun i => hno i 13 (by norm_num) (by norm_num)
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes145 primes145_prime d (hprod.trans (by decide))
  let posK : Fin 6 → Fin 145 := fun l => pos ⟨l.val, l.isLt⟩
  obtain ⟨t, ht, hquiet⟩ := quietBlock_gen 6 145 20 7 (by omega) posK
  let s0 : Fin 145 := ⟨20 * t, by omega⟩
  let idx (j : ℕ) : Fin 145 := ⟨(20 * t + j) % 145, Nat.mod_lt _ (by decide)⟩
  have hstep_fold (i : Fin 145) : 2 * foldVal d (i + 1) + 1 = d i * foldVal d i :=
    foldVal_step (by omega) d hprod i
  let X (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    (foldVal d (idx k) % 3, foldVal d (idx k) % 5, foldVal d (idx k) % 11, foldVal d (idx k) % 13)
  have hl (k : ℕ) : live145 (X k) = true := by
    have h0 : foldVal d (idx k) % 3 ≠ 0 := fun h => hndvd0 (idx k) (Nat.dvd_of_mod_eq_zero h)
    have h1 : foldVal d (idx k) % 5 ≠ 0 := fun h => hndvd1 (idx k) (Nat.dvd_of_mod_eq_zero h)
    have h2 : foldVal d (idx k) % 11 ≠ 0 := fun h => hndvd2 (idx k) (Nat.dvd_of_mod_eq_zero h)
    have h3 : foldVal d (idx k) % 13 ≠ 0 := fun h => hndvd3 (idx k) (Nat.dvd_of_mod_eq_zero h)
    simp [live145, X, h0, h1, h2, h3]
  have hX_adv (k : ℕ) : X (k + 1) = adv145 (d (idx k) % 3, d (idx k) % 5, d (idx k) % 11, d (idx k) % 13) (X k) := by
    have hs : idx (k + 1) = idx k + 1 := by
      apply Fin.ext
      change (20 * t + (k + 1)) % 145 = ((20 * t + k) % 145 + 1) % 145
      omega
    have heq := hstep_fold (idx k)
    rw [← hs] at heq
    simp only [X, adv145, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mod_step_eq 3 2 (by decide) (by decide) heq
    · exact mod_step_eq 5 3 (by decide) (by decide) heq
    · exact mod_step_eq 11 6 (by decide) (by decide) heq
    · exact mod_step_eq 13 7 (by decide) (by decide) heq
  have quiet (j : ℕ) (hj : j < 20) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet ⟨l.val, l.isLt⟩
      have hev : (posK ⟨l.val, l.isLt⟩).val = 20 * t + j := by
        change (pos l).val = _
        rw [he]
        change (20 * t + j) % 145 = _
        have : 20 * t + j < 145 := by omega
        exact Nat.mod_eq_of_lt this
      rw [hev] at hh
      omega
    simp [ne]
  have hrun : unitRun145 20 (X 0) = true := by
    have aux : ∀ m (f : ℕ → ℕ × ℕ × ℕ × ℕ), (∀ k, live145 (f k) = true) → (∀ j < m, f (j + 1) = adv145 (1, 1, 1, 1) (f j)) → unitRun145 m (f 0) = true := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ih =>
        intro f hlf hff
        simp only [unitRun145, hlf 0, Bool.true_and]
        rw [← hff 0 (by omega)]
        exact ih (fun k => f (k + 1)) (fun k => hlf _) (fun j hj => hff (j + 1) (by omega))
    refine aux 20 X hl fun j hj => ?_
    rw [hX_adv j, quiet j hj]
  have seed : X 0 = base145 :=
    unitRun145_base _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
      _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) hrun
  let off (l : Fin 6) : ℕ := (posK l - s0).val
  let remMask (k : ℕ) : ℕ := bitMask 6 (fun l => decide (k ≤ off l))
  let subMask (k : ℕ) : ℕ := bitMask 6 (fun l => decide (off l = k))
  have hrem0 : remMask 0 = 63 := by
    have : remMask 0 = bitMask 6 (fun _ => true) := by
      simp [remMask]
    rw [this, bitMask_all_true]; rfl
  have hremr : remMask 145 = 0 := by
    simp only [remMask, bitMask]
    apply Finset.sum_eq_zero
    intro l _
    have hlt : off l < 145 := (posK l - s0).isLt
    simp [show ¬ (145 ≤ off l) by omega]
  have hd_eq (k : ℕ) (hk : k < 145) :
      (d (idx k) % 3, d (idx k) % 5, d (idx k) % 11, d (idx k) % 13) = maskMod145 (subMask k) := by
    rw [maskMod145_eq (subMask k) (bitMask_lt 6 _)]
    have hprod_eq : d (idx k) = ∏ j : Fin 6, if (subMask k).testBit j.val then primes145[j.val]'(j.isLt) else 1 := by
      rw [alloc]
      change (∏ j : Fin 6, if posK j = idx k then primes145[j.val]'(j.isLt) else 1) = _
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [testBit_bitMask]
      simp only [j.isLt, ↓reduceDIte, decide_eq_true_eq]
      have hiff : posK j = idx k ↔ off j = k := by
        have hidx_eq : idx k = s0 + (Nat.cast k : Fin 145) := by
          apply Fin.ext
          change (20 * t + k) % 145 = (20 * t + k % 145) % 145
          rw [Nat.mod_eq_of_lt hk]
        rw [hidx_eq]
        constructor
        · intro h
          have : posK j - s0 = (Nat.cast k : Fin 145) := by rw [h]; ring
          change (posK j - s0).val = k
          rw [this]
          exact Nat.mod_eq_of_lt hk
        · intro h
          have : posK j - s0 = (Nat.cast k : Fin 145) := by
            apply Fin.ext
            change off j = k % 145
            rw [h, Nat.mod_eq_of_lt hk]
          calc posK j = (posK j - s0) + s0 := by ring
            _ = (Nat.cast k : Fin 145) + s0 := by rw [this]
            _ = s0 + (Nat.cast k : Fin 145) := add_comm _ _
      simp [hiff]
    rw [hprod_eq]
  have trace (k : ℕ) (hk : k ≤ 145) : inTable145 (remMask k) (X k) = true := by
    induction k with
    | zero =>
      rw [hrem0, seed]; exact init145
    | succ k ih =>
      have hk' : k < 145 := by omega
      have hprev := ih (by omega)
      have hand : (subMask k &&& remMask k) = subMask k :=
        bitMask_and_self 6 _ _ fun j hj => by simp at hj ⊢; omega
      have hxor : (remMask k ^^^ subMask k) = remMask (k + 1) :=
        bitMask_xor_eq 6 _ _ _ fun j => by
          by_cases h1 : k ≤ off j <;> by_cases h2 : off j = k <;> simp [h1, h2] <;> omega
      have hadv : X (k + 1) = adv145 (maskMod145 (subMask k)) (X k) := by
        rw [hX_adv k, hd_eq k hk']
      rw [hadv, ← hxor]
      exact closed145_step (bitMask_lt 6 _) (bitMask_lt 6 _)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        hprev hand (by rw [← hadv]; exact hl (k + 1))
  have hlast := trace 145 le_rfl
  have hendX : X 145 = X 0 := by
    have : idx 145 = idx 0 := by
      apply Fin.ext
      change (20 * t + 145) % 145 = (20 * t + 0) % 145
      omega
    simp [X, this]
  rw [hremr, hendX, seed, final_bad145] at hlast
  cases hlast

end Case145

end A245211H1

theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1.H1 := by
  intro r _ hr d hprod _ _ _
  rcases hr with rfl | rfl
  · exact A245211H1.solve119 d hprod
  · exact A245211H1.solve145 d hprod
