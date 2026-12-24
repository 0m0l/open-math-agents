import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4` (`n = 13`, 1x5 + exact 2x4-hit share5 + all3hit5).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H144

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i; simp [decode, testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq; simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode_nat, testBit_encode_nat, testBit_encode_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i, mem_inter.mpr ⟨hi, eq ▸ hk⟩, e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero, encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq, encode_eq_zero, nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter, encode_nonzero_iff]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode, fold_map, permute, decode_encode]
  apply fold_congr; intro i hi; simp [hp]

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨i, hi, h1, h2⟩ | hk)
        · exact ⟨i, by omega, h1, h2⟩
        · exact ⟨k, by omega, h, hk⟩
      · rintro ⟨i, hi, h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact Or.inl ⟨i, hi, h1, h2⟩
        · exact Or.inr h2
    · rw [if_neg h, ih]
      constructor
      · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact ⟨i, hi, h1, h2⟩
        · exact (h h1).elim

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  have bits (S : Finset (Fin n)) (j : ℕ) :
      (S.fold (· ||| ·) (0 : ℕ) (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ S, pos i.val = j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, ih]; simp
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testFast, permute, bits]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩
  · rintro ⟨i, hi, h2⟩; exact ⟨i.val, i.isLt, (mem_filter.mp hi).2, h2⟩

def clear (m : ℕ) : ℕ := m &&& (m - 1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count, clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count, clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m - 1) := by change 2 * m - 1 = 2 * (m - 1) + 1; omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by simp only [clear, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by change 2 * m + 1 - 1 = 2 * m; omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by simp only [clear, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false, List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, decide_eq_true_eq, ← count_zero_iff, count_clear]; omega

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode, fold_insert, hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h
    obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode_pair i j hn⟩
    · exact ⟨j, i, hi, (encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq, card_pair lo.ne]

theorem encode_bound {n : ℕ} (A : Finset (Fin n)) : encode A < 2 ^ n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

end E19MaskW13_H44H144

namespace SupportCertW13_H44H144
open E19MaskW13_H44H144

def compatible (a b : Nat) : Bool := clear (a &&& b) == 0
def conflict (a b : Nat) : Bool := (a &&& b) != 0 && compatible a b

def digit (p i : Nat) := (p >>> (4 * i)) % 16
def position (p i : Nat) := digit p i
def permOK (p q : Nat) : Bool :=
  (List.range 13).all fun i => digit p i < 13 && digit q (digit p i) == i
def act (p : Nat) := permuteFast 13 (position p)

private theorem permExists {p q : Nat} (hp : permOK p q = true) :
    ∃ e : Equiv.Perm (Fin 13), ∀ i : Fin 13, position p i.val = (e i).val := by
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hp
  let f (i : Fin 13) : Fin 13 := ⟨position p i.val, (hp i.val i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : digit p i.val = digit p j.val := congrArg Fin.val h
    apply Fin.ext
    simpa only [(hp i.val i.isLt).2, (hp j.val j.isLt).2] using congrArg (digit q) eq
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩

def rank (m : Nat) : Nat :=
  let t := 4841987667533046032
  let c := digit t (m % 16) + digit t ((m >>> 4) % 16) + digit t ((m >>> 8) % 16) + digit t ((m >>> 12) % 16)
  let o := m &&& 7168
  let outU := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 802 then 38 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
  tier * 8192 + (8191 - m)

def strip : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => strip k (clear m)

private theorem count_strip (k m : Nat) : count (strip k m) = count m - k := by
  induction k generalizing m with
  | zero => simp [strip]
  | succ k ih => rw [strip, ih, count_clear]; omega

private theorem strip_zero (k m : Nat) : strip k m = 0 ↔ count m ≤ k := by
  rw [← count_zero_iff, count_strip]; omega

def isGe5 (m : Nat) : Bool := strip 4 m != 0

private theorem isGe5_iff (m : Nat) : isGe5 m = true ↔ 5 ≤ count m := by
  simp only [isGe5, bne_iff_ne, ne_eq, strip_zero]; omega

def countGe5 (l : List Nat) : Nat := (l.filter isGe5).length

structure Model (minL3 minL5 : Nat) where
  big : Finset Nat
  small : Finset Nat
  bb : ∀ a ∈ big, ∀ b ∈ big, a ≠ b → compatible a b = true
  bs : ∀ a ∈ big, ∀ b ∈ small, compatible a b = true
  maximal : ∀ p q, permOK p q = true →
    toColex ((big.image (act p)).image rank) ≤ toColex (big.image rank)
  bigCard : minL3 ≤ big.card
  ge5Card : minL5 ≤ (big.filter fun a => isGe5 a = true).card

def Colored {minL3 minL5 : Nat} (M : Model minL3 minL5) : Prop :=
  ∃ c : Nat → Fin 13, ∀ a ∈ M.big ∪ M.small, ∀ b ∈ M.big ∪ M.small,
    conflict a b = true → c a ≠ c b

def unpack13 : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => if m = 0 then [] else (m % 8192) :: unpack13 k (m >>> 13)

def bits : List Nat → Nat
  | [] => 0
  | a :: t => (1 <<< a) ||| bits t

private theorem bits_mem (l : List Nat) (a : Nat) : (bits l).testBit a = true ↔ a ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons b l ih =>
    simp only [bits, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    tauto

def groupsOK (gs : List (List Nat)) (blocks : List Nat) : Bool :=
  let covered := bits gs.flatten
  gs.length ≤ 13 && gs.all (fun g => g.all (fun a => g.all fun b => !(conflict a b))) &&
    blocks.all (fun a => covered.testBit a)

private theorem colors {minL3 minL5 : Nat} (M : Model minL3 minL5)
    (gs : List (List Nat)) (blocks : List Nat)
    (sub : ∀ a ∈ M.big ∪ M.small, a ∈ blocks) (ok : groupsOK gs blocks = true) :
    Colored M := by
  simp only [groupsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', bits_mem, List.mem_flatten] at ok
  obtain ⟨⟨hlen, hdisj⟩, hcov⟩ := ok
  classical
  have has (a : Nat) (ha : a ∈ M.big ∪ M.small) : ∃ i : Fin 13, ∃ hi : i.val < gs.length, a ∈ gs[i.val]'hi := by
    obtain ⟨g, hg, hag⟩ := hcov a (sub a ha)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨⟨i, lt_of_lt_of_le hi hlen⟩, hi, hag⟩
  refine ⟨fun a => if h : a ∈ M.big ∪ M.small then (has a h).choose else 0, ?_⟩
  intro a ha b hb hconf heq
  simp only [dif_pos ha, dif_pos hb] at heq
  obtain ⟨hi, hag⟩ := (has a ha).choose_spec
  obtain ⟨hj, hbg⟩ := (has b hb).choose_spec
  have hmem : gs[(has a ha).choose.val]'hi ∈ gs := List.getElem_mem hi
  have hbg' : b ∈ gs[(has a ha).choose.val]'hi := by simpa [heq] using hbg
  have hno := hdisj _ hmem a hag b hbg'
  rw [hconf] at hno; exact Bool.noConfusion hno

def improve (p q pivot lim : Nat) (fixed : List Nat) : Bool :=
  let dst := fixed.map (fun a => rank (act p a))
  permOK p q && lim < pivot && dst.contains pivot &&
    fixed.all (fun a => rank a != pivot && (rank a < pivot || dst.contains (rank a)))

private theorem impossible {minL3 minL5 : Nat} (M : Model minL3 minL5)
    {fixed : List Nat} {p q pivot lim : Nat}
    (lower : ∀ a ∈ fixed, a ∈ M.big)
    (upper : ∀ a ∈ M.big, a ∈ fixed ∨ rank a ≤ lim)
    (ok : improve p q pivot lim fixed = true) : False := by
  simp only [improve, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
    List.all_eq_true, bne_iff_ne, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨hp, hlim⟩, hit⟩, above⟩ := ok
  have inc (i : Nat) (hi : i ∈ fixed.map (fun a => rank (act p a))) :
      i ∈ (M.big.image (act p)).image rank := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact mem_image_of_mem _ (mem_image_of_mem _ (lower _ ha))
  have absent : pivot ∉ M.big.image rank := by
    rintro hpiv
    obtain ⟨a, ha, eq⟩ := mem_image.mp hpiv
    rcases upper a ha with h | h
    · exact (above _ h).1 eq
    · omega
  obtain ⟨b, hb, hb', hle⟩ :=
    Finset.Colex.toColex_le_toColex.mp (M.maximal p q hp) (inc _ hit) absent
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  rcases upper a ha with h | h
  · exact hb' (inc _ ((above a h).2.resolve_left (by omega)))
  · omega

structure State where
  fixed : List Nat
  options : List Nat
  pairs : List Nat
deriving DecidableEq

def bound : List Nat → Nat
  | [] => 1000000
  | a :: _ => rank a

def Sorted (l : List Nat) := l.Pairwise (fun a b => rank b ≤ rank a)

def Valid (minL3 minL5 : Nat) (s : State) : Prop :=
  ∀ M : Model minL3 minL5, (∀ a ∈ s.fixed, a ∈ M.big) →
    (∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options) →
    (∀ a ∈ M.small, a ∈ s.pairs) → Sorted s.options →
    (∀ a ∈ s.options, rank a ≤ bound s.fixed) → Colored M

def nextState (fixed tail pairs : List Nat) (b : Nat) : State :=
  ⟨b :: fixed, tail.filter (compatible b), pairs.filter (compatible b)⟩

private theorem visitBranch {minL3 minL5 : Nat} {fixed tail pairs : List Nat} {b : Nat}
    (yes : Valid minL3 minL5 (nextState fixed tail pairs b))
    (no : Valid minL3 minL5 ⟨fixed, tail, pairs⟩) :
    Valid minL3 minL5 ⟨fixed, b :: tail, pairs⟩ := by
  intro M hf hb hs hsort hbound
  obtain ⟨hbt, ht⟩ := List.pairwise_cons.mp hsort
  by_cases h : b ∈ M.big
  · apply yes M
    · simpa [nextState] using And.intro h hf
    · intro a ha
      rcases hb a ha with h | h'
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · by_cases eq : a = b
        · exact Or.inl (List.mem_cons.mpr (Or.inl eq))
        · exact Or.inr (List.mem_filter.mpr ⟨(List.mem_cons.mp h').resolve_left eq,
            M.bb b h a ha (Ne.symm eq)⟩)
    · intro a ha
      exact List.mem_filter.mpr ⟨hs _ ha, M.bs _ h _ ha⟩
    · exact ht.filter _
    · intro a ha
      exact hbt a (List.mem_filter.mp ha).1
  · apply no M hf _ hs ht (fun a ha => hbound a (List.mem_cons_of_mem _ ha))
    intro a ha
    rcases hb a ha with h' | h'
    · exact Or.inl h'
    · exact Or.inr ((List.mem_cons.mp h').resolve_left (fun eq => h (eq ▸ ha)))

def readVec13 (words : List Nat) : List Nat := words.flatMap (unpack13 32)

def selectMasks : Nat → List Nat → List Nat
  | _, [] => []
  | m, a :: t => if m % 2 = 1 then a :: selectMasks (m >>> 1) t else selectMasks (m >>> 1) t

def packGroups : List Nat → Nat → Array (List Nat) → Array (List Nat)
  | [], _, acc => acc
  | a :: t, digits, acc =>
    packGroups t (digits >>> 4) (acc.modify ((digits % 16) % 13) (a :: ·))

private theorem conflict_comm (a b : Nat) : conflict a b = conflict b a := by
  simp only [conflict, compatible, Nat.and_comm a b]

def tidy : List Nat → Bool
  | [] => true
  | a :: t => !conflict a a && t.all (fun b => !conflict a b) && tidy t

private theorem tidy_sound (g : List Nat) (hg : tidy g = true) :
    ∀ a ∈ g, ∀ b ∈ g, conflict a b = false := by
  induction g with
  | nil => simp
  | cons x t ih =>
    simp only [tidy, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
    · exact hg.1.1
    · exact hg.1.2 _ hbt
    · rw [conflict_comm]; exact hg.1.2 _ hat
    · exact ih hg.2 a hat b hbt

def Located (a : Nat) (gs : Array (List Nat)) : Prop :=
  ∃ i : Nat, ∃ hi : i < gs.size, a ∈ gs[i]'hi

private theorem modified {a b j : Nat} {gs : Array (List Nat)} (hj : j < gs.size)
    (h : Located a gs ∨ a = b) : Located a (gs.modify j (b :: ·)) := by
  rcases h with ⟨i, hi, hm⟩ | rfl
  · refine ⟨i, by simpa using hi, ?_⟩; rw [Array.getElem_modify]; split <;> simp [hm]
  · refine ⟨j, by simpa using hj, ?_⟩; simp [Array.getElem_modify]

private theorem placed (blocks : List Nat) (d : Nat) (gs : Array (List Nat)) (sz : gs.size = 13) :
    (packGroups blocks d gs).size = 13 ∧
    ∀ a, Located a gs ∨ a ∈ blocks → Located a (packGroups blocks d gs) := by
  induction blocks generalizing d gs with
  | nil => simp [packGroups, sz]
  | cons b t ih =>
    let j := (d % 16) % 13
    have hj : j < gs.size := sz ▸ Nat.mod_lt _ (by decide)
    obtain ⟨hsize, hAll⟩ := ih (d >>> 4) (gs.modify j (b :: ·)) (by simpa using sz)
    refine ⟨hsize, ?_⟩
    intro a ha; apply hAll
    rcases ha with h | h
    · exact Or.inl (modified hj (Or.inl h))
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (modified hj (Or.inr h))
      · exact Or.inr h

def paint (digits : Nat) (blocks : List Nat) : Bool :=
  (packGroups blocks digits (Array.replicate 13 [])).toList.all tidy

private theorem paint_sound {minL3 minL5 : Nat} (d : Nat) (s : State)
    (h : paint d (s.pairs ++ s.fixed ++ s.options) = true) : Valid minL3 minL5 s := by
  intro M _ hb hs _ _
  let blocks := s.pairs ++ s.fixed ++ s.options
  let bins := packGroups blocks d (Array.replicate 13 [])
  have sub (a) (ha : a ∈ M.big ∪ M.small) : a ∈ blocks := by
    rcases mem_union.mp ha with h | h
    · rcases hb _ h with h | h <;> simp [blocks, h]
    · simp [blocks, hs a h]
  obtain ⟨hsz, hcov⟩ := placed blocks d (Array.replicate 13 []) (by simp)
  apply colors M bins.toList blocks sub
  simp only [groupsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', bits_mem, List.mem_flatten]
  refine ⟨⟨by simp [bins, hsz], ?_⟩, ?_⟩
  · intro g hg; exact tidy_sound g (List.all_eq_true.mp h g hg)
  · intro a ha; obtain ⟨i, hi, hmem⟩ := hcov a (Or.inr ha); exact ⟨bins[i]'hi, Array.getElem_mem_toList hi, hmem⟩

private theorem vac_sound {minL3 minL5 : Nat} (s : State)
    (h : (decide (s.fixed.length + s.options.length < minL3) ||
          decide (0 < minL5 ∧ countGe5 s.fixed + countGe5 s.options < minL5)) = true) :
    Valid minL3 minL5 s := by
  intro M _ hb _ _ _
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h3 | ⟨_, h5⟩
  · have hsub : M.big ⊆ (s.fixed ++ s.options).toFinset := fun a ha => by
      rw [List.mem_toFinset, List.mem_append]; exact hb a ha
    have hle : M.big.card ≤ s.fixed.length + s.options.length := by
      calc M.big.card ≤ (s.fixed ++ s.options).toFinset.card := Finset.card_le_card hsub
        _ ≤ (s.fixed ++ s.options).length := List.toFinset_card_le _
        _ = s.fixed.length + s.options.length := List.length_append
    have := M.bigCard; omega
  · have hsub : M.big.filter (fun a => isGe5 a = true) ⊆
        ((s.fixed.filter isGe5) ++ (s.options.filter isGe5)).toFinset := fun a ha => by
      rw [List.mem_toFinset, List.mem_append, List.mem_filter, List.mem_filter]
      have ha1 := (Finset.mem_filter.mp ha).1
      have ha5 := (Finset.mem_filter.mp ha).2
      rcases hb a ha1 with h1 | h2
      · exact Or.inl ⟨h1, ha5⟩
      · exact Or.inr ⟨h2, ha5⟩
    have hle : (M.big.filter fun a => isGe5 a = true).card ≤ countGe5 s.fixed + countGe5 s.options := by
      calc (M.big.filter fun a => isGe5 a = true).card
          ≤ ((s.fixed.filter isGe5) ++ (s.options.filter isGe5)).toFinset.card := Finset.card_le_card hsub
        _ ≤ ((s.fixed.filter isGe5) ++ (s.options.filter isGe5)).length := List.toFinset_card_le _
        _ = countGe5 s.fixed + countGe5 s.options := List.length_append
    have := M.ge5Card; omega

def readWord (page i : Nat) := (page >>> (104 * i)) % (2 ^ 104)

def wordAt (dict : Array Nat) (code : Nat) :=
  readWord (dict[(code % 2048) / 16]?.getD 0) (code % 16)

def DictSpec (dict : Array Nat) : Prop :=
  ∀ code, wordAt dict code ≠ 0 → permOK (wordAt dict code % (2 ^ 52))
    (wordAt dict code >>> 52) = true

def tableOK (dict : Array Nat) : Bool :=
  dict.toList.all fun page => (List.range 16).all fun i =>
    let word := readWord page i
    word == 0 || permOK (word % (2 ^ 52)) (word >>> 52)

private theorem validDict (dict : Array Nat) (ok : tableOK dict = true) :
    DictSpec dict := by
  intro code hn
  simp only [tableOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at ok
  cases hg : dict[(code % 2048) / 16]? with
  | none => simp [wordAt, hg, readWord] at hn
  | some pg =>
    have hmem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)
    have h := ok pg hmem _ (Nat.mod_lt code (by decide : 0 < 16))
    simp only [wordAt, hg, Option.getD_some] at hn ⊢
    exact h.resolve_left hn

def better (p pivot lim : Nat) (fixed : List Nat) : Bool :=
  let dst := fixed.map (fun a => rank (act p a))
  lim < pivot && dst.contains pivot &&
    fixed.all (fun a => rank a != pivot && (rank a < pivot || dst.contains (rank a)))

def rejects (dict : Array Nat) (code : Nat) (fixed : List Nat) : Bool :=
  let word := wordAt dict code
  word != 0 && better (word % (2 ^ 52)) (rank (code >>> 11)) (bound fixed) fixed

private theorem reject_sound {minL3 minL5 : Nat} {dict : Array Nat} {code : Nat}
    (hd : DictSpec dict) (s : State) (ok : rejects dict code s.fixed = true) :
    Valid minL3 minL5 s := by
  intro M hf hb _ _ hbound
  have ⟨hn, hb'⟩ := Bool.and_eq_true_iff.mp ok
  have hp := hd code (bne_iff_ne.mp hn)
  apply False.elim
  refine impossible M hf (fun a ha => (hb _ ha).imp_right (hbound _))
    (p := wordAt dict code % (2 ^ 52)) (q := wordAt dict code >>> 52)
    (pivot := rank (code >>> 11)) (lim := bound s.fixed) ?_
  simpa only [improve, better, hp, Bool.true_and] using hb'

def skips (dict : Array Nat) (fixed : List Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | n + 1, v, b :: t =>
    rejects dict (v % (2 ^ 24)) (b :: fixed) && skips dict fixed n (v >>> 24) t

private theorem skips_sound {minL3 minL5 : Nat} {dict : Array Nat} {fixed pairs : List Nat}
    (hd : DictSpec dict) (n v : Nat) (opts : List Nat) (ok : skips dict fixed n v opts = true)
    (rest : Valid minL3 minL5 ⟨fixed, opts.drop n, pairs⟩) :
    Valid minL3 minL5 ⟨fixed, opts, pairs⟩ := by
  induction n generalizing v opts with
  | zero => exact rest
  | succ n ih =>
    cases opts with
    | nil => contradiction
    | cons b t =>
      obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp ok
      exact visitBranch (reject_sound hd _ hb) (ih _ t ht rest)

inductive Tree where
  | C : Nat → Tree
  | P : Nat → Nat → Tree → Tree
  | B : Tree → Tree → Tree
  | R : Nat → Tree
  | V : Tree

def readTree : Nat → Nat → List Tree → Tree
  | 0, _, t :: _ => t
  | 0, _, [] => .C 0
  | fuel + 1, word, stack =>
    let x := word >>> 3
    match word % 8 with
    | 0 =>
      let n := x % 128
      let rest := x >>> 7
      readTree fuel (rest >>> (4 * n)) (.C (rest % (1 <<< (4 * n))) :: stack)
    | 1 =>
      let n := x % 16
      let rest := x >>> 4
      match stack with
      | t :: ts => readTree fuel (rest >>> (24 * n)) (.P n (rest % (1 <<< (24 * n))) t :: ts)
      | [] => .C 0
    | 2 =>
      match stack with
      | n :: y :: ts => readTree fuel x (.B y n :: ts)
      | _ => .C 0
    | 3 => readTree fuel (x >>> 8) (.R (x % 256) :: stack)
    | _ => readTree fuel x (.V :: stack)

def checkTree (minL3 minL5 : Nat) (dict : Array Nat) (targets : List State) : Tree → State → Bool
  | .C d, s => paint d (s.pairs ++ s.fixed ++ s.options)
  | .R i, s => decide (targets[i]? = some s)
  | .V, s => decide (s.fixed.length + s.options.length < minL3) ||
             decide (0 < minL5 ∧ countGe5 s.fixed + countGe5 s.options < minL5)
  | .P n v t, s =>
    skips dict s.fixed n v s.options &&
      checkTree minL3 minL5 dict targets t ⟨s.fixed, s.options.drop n, s.pairs⟩
  | .B y n, s =>
    match s.options with
    | [] => false
    | b :: rest =>
      checkTree minL3 minL5 dict targets y (nextState s.fixed rest s.pairs b) &&
        checkTree minL3 minL5 dict targets n ⟨s.fixed, rest, s.pairs⟩

private theorem checked {minL3 minL5 : Nat} {dict : Array Nat} {targets : List State}
    (hd : DictSpec dict) (t : Tree) (s : State) (h : checkTree minL3 minL5 dict targets t s = true)
    (known : ∀ t ∈ targets, Valid minL3 minL5 t) : Valid minL3 minL5 s := by
  induction t generalizing s with
  | C d => exact paint_sound _ _ h
  | R i => exact known _ (List.mem_of_getElem? (of_decide_eq_true h))
  | V => exact vac_sound _ h
  | P n v t ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    exact skips_sound hd _ _ _ hs (ih _ ht)
  | B y n iy inz =>
    obtain ⟨f, o, p⟩ := s
    cases o with
    | nil => contradiction
    | cons b rest =>
      obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp h
      exact visitBranch (iy _ hy) (inz _ hn)

private theorem knownNil (minL3 minL5 : Nat) : ∀ t ∈ ([] : List State), Valid minL3 minL5 t := by simp

private theorem knownCons {minL3 minL5 : Nat} {s : State} {ss : List State}
    (h : Valid minL3 minL5 s) (hs : ∀ t ∈ ss, Valid minL3 minL5 t) :
    ∀ t ∈ s :: ss, Valid minL3 minL5 t := by
  simpa using And.intro h hs

def ordered : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => rank b ≤ rank a && ordered (b :: t)

private theorem sorted_of_ordered (l : List Nat) (h : ordered l = true) : Sorted l := by
  match l with
  | [] => exact List.Pairwise.nil
  | [a] => exact List.pairwise_singleton ..
  | a :: b :: t =>
    obtain ⟨hle, ht⟩ := Bool.and_eq_true_iff.mp h
    have hba := of_decide_eq_true hle
    have rest := sorted_of_ordered (b :: t) ht
    apply List.pairwise_cons.mpr ⟨?_, rest⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hba
    · exact (List.pairwise_cons.mp rest).1 _ hc |>.trans hba

abbrev Block := Finset (Fin 13)
def label (e : Equiv.Perm (Fin 13)) (A : Block) := encode (A.map e.toEmbedding)

private theorem fit_label (e : Equiv.Perm (Fin 13)) {A B : Block}
    (h : (A ∩ B).card ≤ 1) : compatible (label e A) (label e B) = true := by
  simp only [compatible, label, clear_zero_test, decide_eq_true_eq, ← encode_inter,
    ← Finset.map_inter, count_encode, card_map, h]

private theorem firstB_encode :
    encode (univ.filter fun i : Fin 13 => i.val < 6) = 63 := by decide

private lemma perm_of_parts {k : ℕ} (S T : Fin k → Finset (Fin 13))
    (hS_pw : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S)
    (hT_pw : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint T)
    (hS_cov : univ.biUnion S = univ)
    (hcard : ∀ i : Fin k, (S i).card = (T i).card) :
    ∃ g : Equiv.Perm (Fin 13), ∀ i : Fin k, (S i).map g.toEmbedding = T i := by
  classical
  have hex : ∀ x : Fin 13, ∃ i : Fin k, x ∈ S i := fun x => by
    have hx : x ∈ univ.biUnion S := by rw [hS_cov]; exact mem_univ x
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    exact ⟨i, hxi⟩
  choose idx hidx using hex
  have hidx_eq : ∀ (x : Fin 13) (i : Fin k), x ∈ S i → idx x = i := by
    intro x i hxi; by_contra hne
    exact disjoint_left.mp (hS_pw (mem_univ _) (mem_univ _) hne) (hidx x) hxi
  let e : ∀ i : Fin k, {x // x ∈ S i} ≃ {y // y ∈ T i} := fun i =>
    Fintype.equivOfCardEq (by simp [hcard i])
  have he_eq : ∀ (i j : Fin k) (x : Fin 13) (hi : x ∈ S i) (hj : x ∈ S j),
      i = j → (e i ⟨x, hi⟩).1 = (e j ⟨x, hj⟩).1 := fun _ _ _ _ _ h => by subst h; rfl
  let gfun : Fin 13 → Fin 13 := fun x => (e (idx x) ⟨x, hidx x⟩).1
  have hg_inj : Function.Injective gfun := by
    intro x y heq
    have hmem_x : gfun x ∈ T (idx x) := (e (idx x) ⟨x, hidx x⟩).2
    have hmem_y : gfun x ∈ T (idx y) := heq ▸ (e (idx y) ⟨y, hidx y⟩).2
    have hi : idx x = idx y := by
      by_contra hne
      exact disjoint_left.mp (hT_pw (mem_univ _) (mem_univ _) hne) hmem_x hmem_y
    have hyS : y ∈ S (idx x) := hi ▸ hidx y
    have heq' : (e (idx x) ⟨x, hidx x⟩).1 = (e (idx x) ⟨y, hyS⟩).1 :=
      heq.trans (he_eq (idx y) (idx x) y (hidx y) hyS hi.symm)
    exact congrArg Subtype.val ((e (idx x)).injective (Subtype.ext heq'))
  let g : Equiv.Perm (Fin 13) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨g, fun i => ?_⟩
  ext y; simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hxi, rfl⟩
    change gfun x ∈ T i
    have h1 : idx x = i := hidx_eq x i hxi
    have h2 : gfun x = (e i ⟨x, hxi⟩).1 := he_eq (idx x) i x (hidx x) hxi h1
    rw [h2]; exact (e i ⟨x, hxi⟩).2
  · intro hyi
    let x := (e i).symm ⟨y, hyi⟩
    refine ⟨x.1, x.2, ?_⟩
    change gfun x.1 = y
    have h1 : idx x.1 = i := hidx_eq x.1 i x.2
    have h2 : gfun x.1 = (e i ⟨x.1, x.2⟩).1 := he_eq (idx x.1) i x.1 (hidx x.1) x.2 h1
    rw [h2]
    exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hyi⟩)
private def maxRank0OK : Bool :=
  (List.range 8192).all fun a => a == 31 || decide (rank a < rank 31)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank0_bool : maxRank0OK = true := by decide +kernel

private theorem maxRank_0 (a : Nat) (ha : a < 8192)  (hne : a ≠ 31) :
    rank a < rank 31 := by
  have h := maxRank0_bool
  simp only [maxRank0OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with h0 | hlt
  · exact (hne h0).elim
  · exact hlt

private def maxRank1OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || decide (rank a < rank 225)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank1_bool : maxRank1OK = true := by decide +kernel

private theorem maxRank_1 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne : a ≠ 225) :
    rank a < rank 225 := by
  have h := maxRank1_bool
  simp only [maxRank1OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with (h0 | h1) | hlt
  · exact (hne0 h0).elim
  · exact (hne h1).elim
  · exact hlt

private def maxRank2OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 802 || decide (rank a < rank 802)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 802) :
    rank a < rank 802 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt
  · exact (hne0 h0).elim
  · exact (hne1 h1).elim
  · exact (hne h2).elim
  · exact hlt

def startOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [802, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 802) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 802 ||
        (a &&& 31) == 0 ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 802 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 802 p) || edges.testBit p))

set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 6 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 6 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₂ ≠ b₃ ∧
      (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
      Disjoint b₁ (b₂ ∩ b₃) ∧
      (∀ s ∈ L, s.card = 3 → (s ∩ b₁).Nonempty) ∧
      ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂4, hb₃4, hb23,
    hb12, hb13, hb23i, hdisj1, hall5, hother3⟩ := hhas

  let J := L.filter (fun A => 3 ≤ A.card)
  let E := L.filter (fun A => A.card = 2)
  let score (e : Equiv.Perm (Fin 13)) := toColex ((J.image (label e)).image rank)
  obtain ⟨e, _, best⟩ := (univ : Finset (Equiv.Perm (Fin 13))).exists_max_image score ⟨1, mem_univ _⟩
  let big := J.image (label e)
  let small := E.image (label e)
  have hlabel_inj : Function.Injective (label e) := fun A B h =>
    Finset.map_injective e.toEmbedding (encode_injective h)
  have maximal (p q : Nat) (ok : permOK p q = true) :
      toColex ((big.image (act p)).image rank) ≤ toColex (big.image rank) := by
    obtain ⟨g, hg⟩ := permExists ok
    have comm (A : Block) : label (e.trans g) A = act p (label e A) := by
      calc _ = encode ((A.map e.toEmbedding).map g.toEmbedding) := by rw [map_map]; rfl
        _ = _ := by rw [encode_map _ g (position p) hg, act, permuteFast_eq]; rfl
    have eq : J.image (label (e.trans g)) = big.image (act p) := by
      rw [Finset.image_image]; exact image_congr (fun A _ => comm A)
    simpa only [score, eq, big] using best (e.trans g) (mem_univ _)
  have hbig_bnd : ∀ a ∈ big, a < 8192 ∧ 3 ≤ count a ∧ count a ≤ 5 := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    refine ⟨encode_bound _, by simpa [label, count_encode] using (mem_filter.mp hA).2, ?_⟩
    by_cases h1 : A = b₁
    · simpa [label, count_encode, h1, hb₁5]
    · by_cases h2 : A = b₂
      · simpa [label, count_encode, h2, hb₂4]
      · by_cases h3 : A = b₃
        · simpa [label, count_encode, h3, hb₃4]
        · have := hother3 A (mem_filter.mp hA).1 h1 h2 h3
          have : count (label e A) = A.card := by simp [label, count_encode]
          omega
  obtain ⟨u2, hu2⟩ := hb12
  obtain ⟨u3, hu3⟩ := hb13
  obtain ⟨w, hw⟩ := hb23i
  have hu2_1 : u2 ∈ b₁ := (mem_inter.mp hu2).1; have hu2_2 : u2 ∈ b₂ := (mem_inter.mp hu2).2
  have hu3_1 : u3 ∈ b₁ := (mem_inter.mp hu3).1; have hu3_3 : u3 ∈ b₃ := (mem_inter.mp hu3).2
  have hw2 : w ∈ b₂ := (mem_inter.mp hw).1; have hw3 : w ∈ b₃ := (mem_inter.mp hw).2
  have hw_n1 : w ∉ b₁ := fun h => disjoint_left.mp hdisj1 h hw
  have hu23 : u2 ≠ u3 := fun h => disjoint_left.mp hdisj1 hu2_1 (mem_inter.mpr ⟨hu2_2, h ▸ hu3_3⟩)
  have hu2_w : u2 ≠ w := fun h => hw_n1 (h ▸ hu2_1)
  have hu3_w : u3 ≠ w := fun h => hw_n1 (h ▸ hu3_1)
  have hinter1 : ∀ {A B : Block} {z : Fin 13}, A ∈ L → B ∈ L → A ≠ B → z ∈ A → z ∈ B → A ∩ B = {z} := by
    intro A B z hA hB hne hzA hzB
    have hle := lin A hA B hB hne
    have h1 : (A ∩ B).card = 1 := by have := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzA, hzB⟩⟩; omega
    obtain ⟨y, hy⟩ := card_eq_one.mp h1
    have : z = y := mem_singleton.mp (hy ▸ mem_inter.mpr ⟨hzA, hzB⟩)
    rw [hy, this]
  have hb12_eq := hinter1 hb₁L hb₂L (fun h => by rw [h] at hb₁5; omega) hu2_1 hu2_2
  have hb13_eq := hinter1 hb₁L hb₃L (fun h => by rw [h] at hb₁5; omega) hu3_1 hu3_3
  have hb23_eq := hinter1 hb₂L hb₃L hb23 hw2 hw3

  let partOf : Fin 13 → Fin 7 := fun x =>
    if x = u2 then 0 else if x = u3 then 1 else if x ∈ b₁ then 2
    else if x = w then 3 else if x ∈ b₂ then 4 else if x ∈ b₃ then 5 else 6
  let S : Fin 7 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 7 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩} | 1 => {⟨1, by decide⟩}
    | 2 => univ.filter (fun j : Fin 13 => 2 ≤ j.val ∧ j.val < 5)
    | 3 => {⟨5, by decide⟩}
    | 4 => univ.filter (fun j : Fin 13 => 6 ≤ j.val ∧ j.val < 8)
    | 5 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 10)
    | _ => univ.filter (fun j : Fin 13 => 10 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint S := by
    intro i _ j _ hne; refine disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint T := by
    intro i _ j _ hne; fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | decide
  have hS_cov : univ.biUnion S = univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact ⟨partOf x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hS0 : S 0 = {u2} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    split_ifs with h1 <;> simp [h1]
  have hS1 : S 1 = {u3} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    split_ifs with h1 h2
    · rw [h1]; simp [hu23]
    · simp [h2]
    all_goals simp [h2]
  have hS2 : S 2 = b₁ \ {u2, u3} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    split_ifs with h1 h2 h3
    · simp [h1]
    · simp [h2]
    · simp [h1, h2, h3]
    all_goals simp [h3]
  have hS3 : S 3 = {w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    split_ifs with h1 h2 h3 h4
    · rw [h1]; simp [hu2_w]
    · rw [h2]; simp [hu3_w]
    · simp only [Fin.reduceEq, false_iff]; intro h; exact hw_n1 (h ▸ h3)
    · simp [h4]
    all_goals simp [h4]
  have hS4 : S 4 = b₂ \ {u2, w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    split_ifs with h1 h2 h3 h4 h5
    · simp [h1]
    · rw [h2]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx2, _⟩; have : u3 ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨hu3_1, hx2⟩; rw [hb12_eq, mem_singleton] at this; exact hu23 this.symm
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx2, _⟩; have : x ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨h3, hx2⟩; rw [hb12_eq, mem_singleton] at this; exact h1 this
    · simp [h4]
    · simp [h5, h1, h4]
    · simp [h5]
    · simp [h5]
  have hS5 : S 5 = b₃ \ {u3, w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    split_ifs with h1 h2 h3 h4 h5 h6
    · rw [h1]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx3, _⟩; have : u2 ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨hu2_1, hx3⟩; rw [hb13_eq, mem_singleton] at this; exact hu23 this
    · simp [h2]
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx3, _⟩; have : x ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨h3, hx3⟩; rw [hb13_eq, mem_singleton] at this; exact h2 this
    · simp [h4]
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx3, _⟩; have : x ∈ b₂ ∩ b₃ := mem_inter.mpr ⟨h5, hx3⟩; rw [hb23_eq, mem_singleton] at this; exact h4 this
    · simp [h6, h2, h4]
    · simp [h6]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 1 := by rw [hS1, card_singleton]
  have hc2 : (S 2).card = 3 := by
    rw [hS2, card_sdiff_of_subset (insert_subset hu2_1 (singleton_subset_iff.mpr hu3_1)), hb₁5, card_pair hu23]
  have hc3 : (S 3).card = 1 := by rw [hS3, card_singleton]
  have hc4 : (S 4).card = 2 := by
    rw [hS4, card_sdiff_of_subset (insert_subset hu2_2 (singleton_subset_iff.mpr hw2)), hb₂4, card_pair hu2_w]
  have hc5 : (S 5).card = 2 := by
    rw [hS5, card_sdiff_of_subset (insert_subset hu3_3 (singleton_subset_iff.mpr hw3)), hb₃4, card_pair hu3_w]
  have hc6 : (S 6).card = 3 := by
    have hsum : ∑ i : Fin 7, (S i).card = 13 := by
      rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    have h7 : ∑ i : Fin 7, (S i).card =
        (S 0).card + ((S 1).card + ((S 2).card + ((S 3).card + ((S 4).card + ((S 5).card + (S 6).card))))) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]; rfl
    omega
  have hcard : ∀ i : Fin 7, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
    · exact hc6.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb1_S : b₁ = S 0 ∪ S 1 ∪ S 2 := by
    rw [hS0, hS1, hS2]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u2; exact Or.inl (Or.inl h1)
      by_cases h2 : x = u3; exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hx, by simp [h1, h2]⟩
    · rintro ((rfl | rfl) | ⟨hx, _⟩); exact hu2_1; exact hu3_1; exact hx
  have hb2_S : b₂ = S 0 ∪ S 3 ∪ S 4 := by
    rw [hS0, hS3, hS4]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u2; exact Or.inl (Or.inl h1)
      by_cases h2 : x = w; exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hx, by simp [h1, h2]⟩
    · rintro ((rfl | rfl) | ⟨hx, _⟩); exact hu2_2; exact hw2; exact hx
  have hb3_S : b₃ = S 1 ∪ S 3 ∪ S 5 := by
    rw [hS1, hS3, hS5]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u3; exact Or.inl (Or.inl h1)
      by_cases h2 : x = w; exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hx, by simp [h1, h2]⟩
    · rintro ((rfl | rfl) | ⟨hx, _⟩); exact hu3_3; exact hw3; exact hx
  have hf0 : label g b₁ = 31 := by
    change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, map_union, hg 0, hg 1, hg 2]; decide
  have hf1 : label g b₂ = 225 := by
    change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, hg 0, hg 3, hg 4]; decide
  have hf2 : label g b₃ = 802 := by
    change encode (b₃.map g.toEmbedding) = 802; rw [hb3_S, map_union, map_union, hg 1, hg 3, hg 5]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 802 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨802, mem_image.mpr ⟨b₃, mem_filter.mpr ⟨hb₃L, by omega⟩, hf2⟩, rfl⟩

  have hm0 : 31 ∈ big := by
    have hr : rank 31 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', _, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h0_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      have := maxRank_0 a (hbig_bnd a ha).1 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h : a = 31
    · exact h ▸ ha
    · have := maxRank_0 a (hbig_bnd a ha).1 h; omega
  have hm1 : 225 ∈ big := by
    have hr : rank 225 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h1_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      · have := maxRank_1 a (hbig_bnd a ha).1 h0 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    · by_cases h1 : a = 225
      · exact h1 ▸ ha
      · have := maxRank_1 a (hbig_bnd a ha).1 h0 h1; omega
  have hm2 : 802 ∈ big := by
    have hr : rank 802 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h2_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      · by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    · by_cases h1 : a = 225
      · subst h1; exfalso; revert har; decide
      · by_cases h2 : a = 802
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  obtain ⟨B0, hB0J, hB0_eq⟩ := mem_image.mp hm0
  obtain ⟨B1, hB1J, hB1_eq⟩ := mem_image.mp hm1
  obtain ⟨B2, hB2J, hB2_eq⟩ := mem_image.mp hm2
  have hB0_is_b1 : B0 = b₁ := by
    have h5 : B0.card = 5 := by
      have hc : count 31 = 5 := by decide
      have := congrArg count hB0_eq; simpa [label, count_encode, hc] using this
    by_contra hne
    by_cases h2 : B0 = b₂
    · rw [h2] at h5; omega
    · by_cases h3 : B0 = b₃
      · rw [h3] at h5; omega
      · have := hother3 B0 (mem_filter.mp hB0J).1 hne h2 h3; omega
  have hB1_4 : B1.card = 4 := by
    have hc : count 225 = 4 := by decide
    have := congrArg count hB1_eq; simpa [label, count_encode, hc] using this
  have hB2_4 : B2.card = 4 := by
    have hc : count 802 = 4 := by decide
    have := congrArg count hB2_eq; simpa [label, count_encode, hc] using this
  have hB12_ne : B1 ≠ B2 := fun h => by rw [h] at hB1_eq; have := hB1_eq.symm.trans hB2_eq; omega
  have hB1_pair : B1 = b₂ ∨ B1 = b₃ := by
    by_contra hnot; push_neg at hnot
    have hne1 : B1 ≠ b₁ := fun h => by rw [h] at hB1_4; omega
    have := hother3 B1 (mem_filter.mp hB1J).1 hne1 hnot.1 hnot.2; omega
  have hB2_pair : B2 = b₂ ∨ B2 = b₃ := by
    by_contra hnot; push_neg at hnot
    have hne1 : B2 ≠ b₁ := fun h => by rw [h] at hB2_4; omega
    have := hother3 B2 (mem_filter.mp hB2J).1 hne1 hnot.1 hnot.2; omega
  have hB12_cases : (B1 = b₂ ∧ B2 = b₃) ∨ (B1 = b₃ ∧ B2 = b₂) := by
    rcases hB1_pair with rfl | rfl <;> rcases hB2_pair with h2 | h2
    · exact (hB12_ne h2.symm).elim
    · exact Or.inl ⟨rfl, h2⟩
    · exact Or.inr ⟨rfl, h2⟩
    · exact (hB12_ne h2.symm).elim
  have hother_3 : ∀ a ∈ big, a ≠ 31 → a ≠ 225 → a ≠ 802 → count a = 3 := by
    intro a ha hne0 hne1 hne2
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    have hAne0 : A ≠ b₁ := fun h => hne0 (h ▸ hB0_is_b1 ▸ hB0_eq)
    have hAne1 : A ≠ B1 := fun h => hne1 (h ▸ hB1_eq)
    have hAne2 : A ≠ B2 := fun h => hne2 (h ▸ hB2_eq)
    have hAne_b2 : A ≠ b₂ := by rcases hB12_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hAne1; exact hAne2
    have hAne_b3 : A ≠ b₃ := by rcases hB12_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hAne2; exact hAne1
    have hle := hother3 A (mem_filter.mp hAJ).1 hAne0 hAne_b2 hAne_b3
    have hge := (mem_filter.mp hAJ).2
    have : count (label e A) = A.card := by simp [label, count_encode]
    omega
  let M : Model 6 0 := {
    big := big, small := small
    bb := by
      rintro _ ha _ hb hn; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha; obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
      exact fit_label e (lin _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1 (fun eq => hn (congrArg _ eq)))
    bs := by
      rintro _ ha _ hb; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha; obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
      exact fit_label e (lin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 (fun eq => by subst B; have := (mem_filter.mp hA).2; have := (mem_filter.mp hB).2; omega))
    maximal := maximal
    bigCard := by rw [card_image_of_injective _ hlabel_inj]; exact hL3
    ge5Card := Nat.zero_le _ }
  simp only [startOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
    bits_mem, Nat.shiftLeft_eq, one_mul] at start
  obtain ⟨⟨⟨⟨hfix, hordered⟩, hbound⟩, hcover⟩, hpairs⟩ := start

  have hbit_hit : ∀ (A C : Block) (m : Nat), label e C = m → (A ∩ C).Nonempty → (label e A &&& m) ≠ 0 := by
    intro A C m hCm hneC
    have hnz : (encode (A.map e.toEmbedding) &&& encode (C.map e.toEmbedding)) ≠ 0 := by
      apply (inter_nonzero_iff _ _).mpr; rw [← map_inter]; exact hneC.map
    have hCm' : encode (C.map e.toEmbedding) = m := hCm
    rw [hCm'] at hnz; exact hnz
  have hbit_disj : ∀ (A C : Block) (m : Nat), label e C = m → (label e A &&& m) = 0 → Disjoint A C := by
    intro A C m hCm hz
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne; exact hbit_hit A C m hCm hne hz
  have hbit_hitU : ∀ (A : Block), (A ∩ (b₁ ∪ b₂ ∪ b₃)).Nonempty → (label e A &&& 1023) ≠ 0 := by
    intro A hne hz1023
    have hz_sub : ∀ (m : Nat), (1023 &&& m) = m → (label e A &&& m) = 0 := fun m hm => by
      calc label e A &&& m = label e A &&& (1023 &&& m) := by rw [hm]
        _ = (label e A &&& 1023) &&& m := by rw [Nat.and_assoc]
        _ = 0 := by rw [hz1023, Nat.zero_and]
    have hd0 : Disjoint A b₁ := hbit_disj A b₁ 31 (hB0_is_b1 ▸ hB0_eq) (hz_sub 31 (by decide))
    have hd1 : Disjoint A B1 := hbit_disj A B1 225 hB1_eq (hz_sub 225 (by decide))
    have hd2 : Disjoint A B2 := hbit_disj A B2 802 hB2_eq (hz_sub 802 (by decide))
    have hd_b2 : Disjoint A b₂ := by rcases hB12_cases with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hd1; exact h2 ▸ hd2
    have hd_b3 : Disjoint A b₃ := by rcases hB12_cases with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hd2; exact h1 ▸ hd1
    obtain ⟨x, hx⟩ := hne
    have hxA := (mem_inter.mp hx).1
    have hxU := (mem_inter.mp hx).2
    simp only [mem_union] at hxU
    rcases hxU with (h1 | h2) | h3
    · exact disjoint_left.mp hd0 hxA h1
    · exact disjoint_left.mp hd_b2 hxA h2
    · exact disjoint_left.mp hd_b3 hxA h3

  have coversBig : ∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options := by
    intro a ha
    by_cases h0 : a = 31
    · exact Or.inl (by rw [hfix]; simp [h0])
    · by_cases h1 : a = 225
      · exact Or.inl (by rw [hfix]; simp [h1])
      · by_cases h2 : a = 802
        · exact Or.inl (by rw [hfix]; simp [h2])
        · refine Or.inr ?_
          obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
          have ha3 := hother_3 a ha h0 h1 h2
          obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
          have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
          have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
          have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
          have hc2 : compatible 802 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
          have h := hcover (label e A) ha_lt
          simp only [ne_eq, strip_zero] at h
          rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
          · omega
          · exact (h (by omega)).elim
          · exact (h0 h).elim
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (hbit_hit A b₁ 31 (hB0_is_b1 ▸ hB0_eq) (hall5 A (mem_filter.mp hAJ).1 hA3) h).elim
          · rw [hc0] at h; exact Bool.noConfusion h
          · rw [hc1] at h; exact Bool.noConfusion h
          · rw [hc2] at h; exact Bool.noConfusion h
          · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc0 : compatible 31 (label e A) = true := M.bs _ hm0 _ ha
    have hc1 : compatible 225 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 802 (label e A) = true := M.bs _ hm2 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 802 (encode (A.map e.toEmbedding)) = true at hc2
    rw [hij'] at hc0 hc1 hc2
    rcases hp with ((h | h) | h) | h
    · rw [hc0] at h; exact Bool.noConfusion h
    · rw [hc1] at h; exact Bool.noConfusion h
    · rw [hc2] at h; exact Bool.noConfusion h
    · change encode _ ∈ s.pairs; rw [hij']; exact h
  have hfixed_in : ∀ a ∈ s.fixed, a ∈ M.big := by
    rw [hfix]; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hm2
    · exact hm1
    · exact hm0
  obtain ⟨c, hc⟩ := valid M hfixed_in coversBig coversSmall
    (sorted_of_ordered _ hordered) (by rw [hfix]; simpa [bound] using hbound)
  have member (A : L) : label e A.val ∈ M.big ∪ M.small := by
    by_cases h : 3 ≤ A.val.card
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨A.property, h⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨A.property, by have := size _ A.property; omega⟩))
  refine ⟨fun A => c (label e A.val), ?_⟩
  intro A B hn hm
  apply hc _ (member A) _ (member B)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨bne_iff_ne.mpr ?_, fit_label e (lin _ A.property _ B.property (fun eq => hn (Subtype.ext eq)))⟩
  apply (inter_nonzero_iff _ _).mpr; rw [← map_inter]; exact hm.map

end SupportCertW13_H44H144

namespace SupportCertW13_H44H144
open SupportCertW13_H44H144.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcab9867532410cab9867524310cab8976532410cab8976524310cab9876532410cab9876524310cab9867542310cab9867542310cba8976534210cba8976534210cba9867534210cba9867534210cab8976542310cab8976542310cab9876542310cab9876542310cab9876543210cab9876543210bca7698542301bca7698542301cba9867542310cba9867542310cba9876542310cba9876542310cba8976543210cba8976543210bca7698543201bca7698543201cba9867543210cba9867543210cba9876534210cba9876534210,0xbca8976543210bca8976543210bca9876543210bca9876543210cab7698524301cab7698532401cab7698542301cab7698542301cab6798543201cab7689543201cab9876534210cab9876534210cab7698534201cab7698534201cab9867534210cab9867534210bca9867542310bca9867542310bca9876542310bca9876542310cba7698543201cba7698543201cab9867543210cab9867543210cab8967532410cab8967524310cba8976542310cba8976542310cab9867524310cab9867532410cab9876524310cab9876532410,0xbac7698543201acb7698543201cba7698542301cba7698542301cab7689543201cab6798543201bca9867543210bca9867543210cab7698532401cab7698524301cab9867523410cab9867523410cba7698534201cba7698534201cab6798542301cab7689542301bca9876534210bca9876534210]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s5 : State := ⟨[1060,802,225,31],(readVec13 [0x81840a1420a085022805220908482240512088844222090a084842221090608283081820c0251028414049204882411140890442,0x1480a2050825012409103201880c205402901449084822409201888442220910184842221090828284122089042]),(selectMasks 0x3feffd83fffdbc730f80 initialPairs)⟩
private def t5 := readTree 566 0x48c10000910008904008a100008900088840089100008900048840048900028a414000129242400012901005028000828004a0800090800690400690100690800084802a84402a84202a888000848002844002842003e641000111000910800910400a21000109000908800908400a11000209000608800608400609000121000920800bc9b32aba22c19810a1ac210303cb8b202329d48b11cd45dd64940b90bdad42d5cbd9c54508440028420024521100aa1080a91484403c84203c830004828004910006904006901006e62429629e54cccc8888444411ae9d500c5c9187090c0c864ddaea631615aa41a01ed68a562e47027042201e42101e41800241400248200348080362acb2ed088848a4a6266c042c6f214810a668eb0cb614b6534303356ce42f368e49310c2752421100f21080f20c00120a001241001a40401a1100aa1080ac1669795855525442413360214378055434b63b096a7090a2981317ba8c2185ab728c4b61a39210840044a42101544400022908407a05000105000941000121000d20200d210001ca325b8b48ac88891422b2a99811bb3818c295d284261ce0524d358bc65ca3ab544149e095222dd3cf090100625965de1e0cc8d4a444515915980850d21d4e824c42e5c05ea9d70922a6da6d720a2f1098eec631a70421015126690d154af542226a88accae8d2420ce05075623369464d25534b0e8d816eb096612b1638e66a0cf40248880002525028000828004a08000908006904006901006908000e52d28e15558e5e4a5d090d8cc4440859e80e43132cc65145142d1e0a9b2e609ee98f0ae25f16a3145a29048200348080322caf12f534c2226b068888444acc02466f21438902850a04a0960b6ed4712d957314af72ced86857940240401895685977788292365344146916556021934a822ba0b4c087c408b06915a3bc51c62ba31ca776937549a220500010500094100011100551080554a5558a64c483b2474297363311021845c5643b9030154170b092ba9678c872ac63b716a9cb98a3c9c11080944b1b2aa1bc31221308810a229c2ba4805084338acd1951bda44b94c31d58d62d94cb5c409cde61a55111898cc8d1544451ead59c0858e0251a80ded47007212a50a1dad71ca6ad4acf26a1eac6962a044201512cf08b270e66646ac4888222b34042cca9006796d4821632a120a4f52d17448f7052e714f156b33427a49c9645722238883545111647bb950215630742b682c510b1a80b86ab79c434c3a56979c7ba283185aa82595922d65ccccc88911044595d80866952408c208d0680711ecd9ee63169629b2e5eb1a1d4e1ae70488003482003480803288008284008280808428001422001421001228008224008221008c2944a4522ab65313aa92321999888810bb5042d9a3d980ca89a86592344bdd39645d412354caa63e0cb1d216aad2c7128890448acea2d204306760c40ea58294a10ac95185476f2c330f4f47722a988279530442001c41001c40401c4100441100ac1080ac12000c11000c10800c11004211010210810616365554443730217681a30245897506440653b27a1921a738ba92816489a375868208840044a221002128a2000ca0200c8a49249249241801e41401e4880034840034820034808036311000710800710400710100691003c90803c90403c90103c89003c88803c88403c88203c85003c84403c84203de4d5518d1158084c525681c24a04150ded6e09a12ce5d8ca9e44a1e596d1a1e9a62084840034820034808033290803e90403e90103e90803c90403c90103c89003c88803c88403c88203c85003c84403c84203c83003c82803de5110d8d54c084c4949a0251dc410c12a32294e5d99ca69465d61ace1a669159f048200348080322cab2f552c6646a4e2228b08acc04274812e750e0276b5020752a48d6f30d70e568d2e905976a3913c240401896556777a2223563111458456680213940752a0921ca578170b759b6a834684b3aac9b426bc3b1989e15ea2261a94cccc889105185d955a408525c228f088d0c2a1d202e18716e69d6db1e866db16896ce4529055468946333322254148189677789a02189607b3722a0435c850393b1a74561b8ac14c9b6a257b5c48ba60cd2966219ddc888d851855a66ad5100854e0231ec891d2cc15c224da471691ed5905aae72899e4c662a984a115f116044448888d54d10de24ec2596a81904c89c56c3109c2c4ede25951da4d22721ab0c86172ea88480803132cb735000008cc8aa44494a2e6a86e26414ec2b4404c3560990b726d50c4e91330d6109385283b3d4d4e000022219991133bc8a29c2d8a901a2318941308583653cdac3cdd31453e52485cbc4c092954088ca09111133332224554895bc76720a30681c7374216c5136b64ac98b05845b097b49a8a9b92ba5a8120800d20200c8b4ab5c1c99991a93088a222c3010b2d384d9c0320ba020dd51a9535c4bc64a14d1abb945a0be4c09010062596daa564cccc89844555611a00859cd0248df080601d468ed6311a6add2a2d65cae2ad1a45226064567979a3332356211144459645021653808c39b6410c941709a5726a8bca247b82b53a87a9b1a9e0cce15e6995e8888c4451d196e2d111da8086da4216ac89006b0d6c2a4da92e1d7261e9da325509eccc671ab0493c3a32ab2b3191118e222cabcc4b23810e1885ab4913d2183ad063dad4230d9e245cd454dc93539e0dc530f2acb2cec64446829150b114804262e616ad04490812b4138d08af74b4ed72297524f0662d59303a3b233b31911188aa2a53caa81098c184234912d0c85cd053255bb41ce43adaca293d598b5c4c0f76eb0d444468ee62228c8af4d31204272a81184caf243520c195686cf4b70b4906d30d96e6629974024924accb0f0f524446caa72828c2d5731280428e6f0c534a40818ce0998ad62a935143916635127765478af750241001a40401912b696289b00004441111336a7573284625a0814710345350b16cb7a298ab94796b8a90a836a198120200c4ca3b5dd38000233111122a3d189ab46489a010b113640ab058252c9dbc3a9d24c5bd5384bd644c0b4d1130d4a66664448828c2cab8e0428e68150784409660f28b74c38b734ead715232f8d70b8e333c6435244d3bbbaaaab31a2441da19301098a885cba2ab633e0203c3e1349d51924dce59451218c54dd00f512c8d2ecc64446e2a8290aa8d100426ae7374ca4500b016195808390d275178e374e934987828b40244a99c41111b22233a88b3bd33ad8109b1cc4e105a1000c18e45233acd25e38d2dcdae3a951dbb4d0082801e44201e82801a44201a8520a01211081211482803c90800690400690100685da5e5556e888951110c4cd9980860e4250ae90c8e01959502a31ee846a1f2dc66af2c9521584e27041401e48200348080332d0ac68f144e884cc6626a2a04308ea126940d679500b271642d896f72c24b2f54856f02b272820a00f241001a40401944011940411a9a79768652666244451531302138438056b44075ca83a0592186b9759a127a9ba624cb19c39208840204a444201825222101c1291a260ee4e8888d911145559ddaa28c084d64270aad1495c1add24298630d2dc5e32da2a46092b0ec55e9824801c48080322ccc6752eaee9048b226a2ca043086a14cf410676ec0d06f6a365952851723695885168e32d28241001a40401944008940408a159b8a9583333222211100084765c0654234121013240ab3b8a759175a86ba798a37b29860b94122000d20200ca20030a020310a23d4bb52cc491122b9a89a810a41b530c9016585248a605ac1bb0dd632bc59d1a944a3a9c4a0904006901006510020501020490018442018c5ddcd956159908890cc4c5d40852a50215ac88c0e2dd5c2694669a2e31068e26e49a9504e9e5048800348080328800828080824800824100862eee6caacacc844482326aea042708300ad6458e216eae134b286d1577275314864d888635128140401894828044252492482803c888044890044884044882044850044844044842045054200794100794080794020792100792080792020791200791100791080791040790a007908807908407906007bca221b1aa8109891d414823304a1821bcd28c3d5c2bcd339328c5bac48da2c3d0884044882044850044844044842044a5a155a64cc8d4a04519d1968084e11c248eae0c5429c542e1a6e951eda499262925ace9471e50442022441022422022421022432ed0f04446cc6a28a28b320428750f0a560c40d5740d338a326f168ae26b8f0945966c38924220811214011210811199655762223563114764754a02143830a72b0b215679150c87649a359a48b879b4c2a83518a9410a0089088089084088cb2a3a5441999a33088aaad24494810bb118429cd35882ba881d35a433ca3dd6449245d124bd0e2ce08e4d1aad959888d1050625692b262d40860d5c1c9aaca1140da3024eca296e325c651eae9b1d4c65d288422022421022228ed36d422226664448f4cf152a04f00c60a43866852a2f6b634906d2f7489014d32c31694f283aac44111233a0889a9ab44c9ab530109bca04094e3a8b5844d05badc3e23559a6535c99265a631d500928578759c111122233335497bbb9a83604590106c1932332b61526b69784a2740a584879aca2c854a7a21a9e1dd8948d58d05286d65109a00864d14de3092c21019e826c25f196a4ae06e99630a0c572a60676873332362644411586845b021658710793ab6c4350104b3526a9789a425837a928ab149941a72e984444889110ce19e695014d224a016c688911c04d02c61d5a898e569e6dda86dd8e2e5022100812b152115a888890d044454d5a91aede21c25d5a4c1c89852c62c0946c2d9e8e12a614e531aa70e8a168c69828080928080824800824100842caaf084448cec2226a6b0043086ed342500c420ea81356a8d4f38712f5366a5910728b181404019108011148280142524850014844014842014652482803c910006908006904006901006908014c622000e21000e20800e20200e21002921007920807920207a0a002a08802a0840290a007908807908407a05002bcba9a9b220109b09d4324813a481c01a5d2b154b8ac4ba13ac30cd943b8a52bd090400690100645e59a5dd488d60d8514515900850e29e48a02daadc0259f01450a8db1604ea26d194e0d46d25048080312cf4ace44470a6228cc92b5204270a80f8509042616c2a16d374e68b374cf4f1284d366a39328343ae4ba999991108a3324aa24010a4ab0411a6150d01b0d859ce55bc2db463d3c4daa29bc38ccd0844014842014451a5c8889492910d8c6e690cd6184145da9c2248c116cc6e46430a60daad1f216309aae8a11f069a7842100a13106cd2caee4446228c8ca888f5060426eaa12ce84500380d07372d78e30a735795692850f46374b3c61b9b3a4b2931991a2208c2bcd4a5c40d010e42a83b34d9c020c388641c93a5d2de533951cdb514de0a2d404420102524dcdc342bb99111b0b20a2c4c3222ab810b2d1845bc1124b283a3d05a8e35cca558d4c61d139e1e0b2d3044203848201045dd955d488dd98e05151664808504ce029ca418a059c2da71461eae12a66f2914acced6924044880002523040002840032808032840004290500004a48480002524888000252502800082803ca08000908006904006901006908000e641000221000e20800e20200e21000121007920807920207a11000111007910807910407a09000109007908807bca332aa9b9b24010a1a509c3904ca83183aa5b4495320b8d593c49b94c0d2dd31c5ac309040069010064471a268662c0001110cccc889a1d5c859855014d00c09148e6ee9b2de86261f2851e2a5b2a624a2ce8048080312cf6d394f7200008886666444ed0a2a48ec2b20629064082498160f18cb572d74b8f3117355912e5474426596c778398a33235624444111a66a0215340873ab5041a03154a93a2c6b798692c85b7289cb77bcb18a6211000111007910807910407a09000109007908807a05000105007a49b1b3a3aa29aa9110109b9a40b29104ad8385d2a054a1b40db8cb2546340cd96643c309cde61a57111898cc8d1544451ead59c085aa0271a80ded44c04e32a50a1dad71ca6ad4af2692132c5162a06a845938733323562444111596b02176540833796a410b1a509c52b6978aa247b828b3a9798b5c9c1244101e82400042401e42201e81400041401e504000484003480803484000a2cc6aab4890e488e4c622042ec712a94061628ca02a8a8e5479730527750f8d31556f6c31324240401896974465822234834551114680217337ab428502510b104ac54ba756936ca9b89b86728316c99616562a9e62c0000ccd110445d96c8c501909600dcc904805d1ac1f196ae61ab2de616296ea6269a704941200021200f21100f40a00020a00f282000242001a41001a40401a4200051b9b89774684a3333222211105142c47130a2b5132006c39265c4978a58694ab7895a67ba786c98120800d20200c8d4b2a3c44c9989a0b22a9112428091c1b84b1c5b029341501dca60add33c524e30a3d65bd1262cd09010062521155cd8f04ccdd15c89919d0640496d60208f19688119a942cdee44e8a11c66e32aae5e711ea670547947ab9a853333222666111458470218b3607532a23610c1c60b948cba5975a947b8cab7495984ca21249242201e41801e41401e488003482003480803631734f14b2e66664444000028c304a8a66d84160e84620924f6d5318b036d4ed52a2f719420b93021100f20c00f20a00f241001a40401a9595876878444525313360219534a064235b30456609c5b2871a189ab72168a797c781a38e120200c4ab343bba1149b41888a34b2a810a2995b895004881b3d3a63b4dad641ad244dce45a351a35acb056f4e553700000666222288f12ea6840c24b61066c2a8c082b60f315658d196f52d4f9314712f9383c4a32d2b2b19111a0a3bc2a52b810d30984c35913da0433845b42cd5a29bcd60ca2d9d149e0d24e178b51536444422226aa687370ca0c8b0f20c6502240a4f0817626d5728af28c75106f5582e972b382559b64334a34447677181353626a4b02189170234a07851c535c0bc32ab46896b798acb629aa9518ca20df0e2a66e0000088844511e269484dda30d44098904115142c1e60eeb1a31ced1ae9f22a6ae58491100004b3bdcb2cc2aca99111888a3b3b24452b810a61858ac11380dc3cd0464bd4a6359b654a9a5c55e2151b2e2550a8b38e7446664aaac2d0e88b52804308d01246f6b6cc68100686534b962ee3356c38f559362ec9382a5768899644344535511173732892402185a30a649057c14599b0b5723a8b693b2846ca67bc2817caa21155990e1ccc8cd4984595152e0085ec669e10c2ac071601a70d6cb1d224b260deada72aa45e5849249248800348200348080332f0f306accb46caa8444967262e2c043089582b844e0614ec2c160d072b794f7123537588705886b7144241001a404019166675a45994144187b333222501274b39a540b063206426395b1897a185a7c81ac5b6787829b98120200c4b56342b9c99899a8b22221112b00933bc0499c83621450122dd2d8b53cc0ad9cc3e5d40ada93a4d04900384880384565e1b30e11a4d111dc48898d54c0499e166b12c1ec811f14a000da4516aec668d84f22e586a0aa7030801c12ae8b530f304446acc6888222b73004276e60e8538d4482c02c0f6ac979114b3672b70f545862b093c18200e0973ca969644426632334551114556021577809465b3bc51701304a492c6a8b26389a79ab82bb1a879e122000d20800d20200ca20030a10030a020318bd4bc4b332a265961999a2a888a010d33983ae321c828830d9a4214bac55ce5954144bde530dac4e04900182514400e0948ba9a87bc000033332222549b27165804816a02339123c10572b9546a7796b8a46b759ac9857c49e120200ca200708ba9d32cc43321112189bba8109a40a052b5911b9c3838462cc3520d9cae4d5ad94a30cd4704880182514200e097778465569566322234184a1589602145a37bc69224040a75a070519863bc1348b98ab992c351ba9e120200ca100708bd1c2c3cab32111219988a810ba22b40534915998b80835ac1d3cd5c4ae4d42394a0ade470501006252492492492438b152351800008886666444b0f6ce42ae2d21688c684a040c766b58f63130b5228f135795912506b4428040f24400f24100f24040f22400f22200f22100f22080f21400f21200f21100f20c00f20a00f695544367527021432361a7004408569845578192a37639816aa971c29b57687a12200792080792020791200791100791080791040790a007909007908807906007905007b0a22b3abb1c1110109a29ad310010d425c83c23c0cb539ab4c18d3a2cb51c4d8a400d34d0b1600008c66664452e8f8284cf4a2b0186c6403046a16128cf50ec930a92f95756b14567342b45343b8889b1a22211132d338091aca8388ba42164812065635c53a9cac31dbdc54c9d9c95a4d0acf32f150a6646c48888222cab160426ce8158769283206272172ce4b1758a50d744cf94af590353c33c344ba9991b13222088cab3cd20109d4283d9ca32208489c05c4953e229354b953ae5c61d0e2dcf134d7775122222444a8c666b4ca98b8e06d4900f22f858c64e656362b40d730940a48b015336306a8d4425a5c3acd391b11b2a888b24cb2a010bb41c4dd4e0228838844a536122c1db95e5192d65bc98ab5cf0d0c8af35366646a4ca88222b28b3391804278e610c736d882c034072eb6492f1544b0d650f596f62b494c24b2f9157622226664444a92f7572a8c08b30e0c6360645026cac36d28a150e993469356f14390b44f402b34ba1111b31a2208cab3a8109ac9c04593a3120850d05a4d2bdc2d31c3d4a3be498b42c80ca8a95124466acae230ce8a8e4e042ae62616c574a432c101390e9158692b74cd4971934e3293025698ca3b73323625444411677c4a887b021539508134a584bc90104b36728a5b9761826c73a928a96bca61aee6a26e84444888ccd5169952d71c0d852081cc5f0b0d6c589ec5681ae252830916026a62691a705a977589222367311146565c6c9b5330213a440912c072137a8870b76a8b9534568cb9a9c648b3b54aa4125654677a481173969844422258c81593901295360b418091492502a98c8cab73576bca6c7a3babc326b5a8092003c4d4ce439a991124b2088acb1aa9c5810a3d323c092b010d84bd05dc9d2a61dc2b539e42cb2649c4d048801e25619631a88ccc955111045a11280862dde4254ec14d04e405ea89966cd8a2b15eada19ed072258492492aa2d9cdcccc8d8915554445a5a5e0085d25020ce552145a80542a5a891ee31f22cad8e728b2f05d68824801c24401c22b30b6d46926626cec888444c024a630a14c748e841164e116c30b948eaf3436d27912f2592452a44b3d1999912a22330ccbb2010b9ca88411bb11a65835854daa43d39540c4b2e563ad0e24b084404225a5d11960888d20d1544451e1408565e8e690a2c09442c412ad2e1d58e5a62f2a19da8c59665028080c12d2c8ab15066646a4ca88222a8f5120436cec612a740d282d636a14a5890f5317384f1946f6318938124006095898773a3323625444411676843021539b908236b584a09714096a5b1878652c7a36a5bb17a49809100304b2ab419b9111ab3222208ab23dc810b9c9d040925b1240298824acd33e5c543e5cc0bad1dabd4c0905002c4a484801625dea2d715859d10cccc889e1671a619250049ac50169b120d09c09c0e8ddb2e562d72a466d6a2462c9ceaa08bb46984342221111536a99bab4ac705423a6075492b17926517b168c493a0823ab0589c383c619c19d9561451990888dd5d6aa1d2640492c4cc208699ca41d6702d9c612a56da10ea26cd693164e603a586567969b734444b22514858257330129a17608c94c847b0923505ba629ca38c61b7a819c3b2caa20c100009100088a414000129212000094920a00128200022200aa2100aa2080aa4200021200aa1100aa2200049904000444002442002441002884000424002422002844000504002502002500802824000484002482002814000f2666aaa888cce042c86e508c0a0c2a6806ac683950572f53856e3165350f0b334f0422100aa2080aa1400aa1100aa168a4573783332356244411156602176450a837b9a41801908b352967ba8624bc92b93a57c981c9a1104055210001090054cc32b3d3ac49999911222088b2c3010a1b28491a511a0c80d025bb5bc562cacdb63c553cdbe5c0dce090800084802a84402a6552a51d5cea0ccdcf2c99984451491d80865520230daf2586806c194d09e2966ee891e63095cef2a47290478a34689c555522233136164a667b49902175380825692539c7070cb3671a94b84bc6a91b3a84acb91ba81244400012af74e874906888444cccc226b0f0960430ac741890440c32142d36c72f48b78b74f8712f2b70592b944345d39bc1991a3122a88a32a3810b9ab48541a4cd2d818d059a2933d4c323c629458b9640e4a0c88d0b6b466a668cc22e8a8ac54e60430f232048740d0268b36156996cf152a54e7718f25570b9382492448015442015441015428015422015529962e61d65e98cccc88844440010814c591a8dc8b042d0c145256729dae21e6d69ee269acb2a3268844015842015841015824015822015448020442020441020428020422020a2666cce888aaa042c86f082572ac0ac06806cb7452e357043242f5306b0f08f422100aa2080aa1100a999745798458333322244411150216377608432c2c41031960b59ab486b8a959578ba785a1b9211040550a00548b452bc9c9c1919a93222088ab010a33ba8419cdb5a0850a384ac134bd594a9c65645b95d8a4a085002a84402a459e264d55519c8894da4d10444d8d0085aae242309024907145642cedd92a328ddaf328de2dd46a7024800c12aaad506d68706644f48e822c528c0432b54e1666404a838b22c0d4299170f9672f748d1316b2f34122006094d14d2666b444468d2eaaa228d6a042c6ee956256a04a13462118930caf74c915732f63188709302b3abb5422221111b188c4010ba1b1cb852411298820b86459d32d4ac3dad4b59448dc5091440019404019149249249241401e4880034840034820034808035311000710800710400710100691003c90803c90403c90103c89003c88403c88203c85003c84803c84403c83003de4d9dd4d91140850c619d24a831502c05d26c59608e688f2595caa196e9cd62ddf84820034808032290803e90403e90103e90803c90403c90103c89003c88403c88203c85003c84803c84403c83003c82803c908007e4cd115e1480850c5a548824c120dc1d21ea1e94668dc995862a56d1856191e048200348080322ced2b27106646a4c888222b0c042c6ae134700c88366292146a58d734f156852f94af716a2953024040189696447552223463455111466702137880ac2b09251901945b543967ba86a7b397acb8233415a981a9915cde20cc8d589110445599e4085cd502b0e2e41040c6d22cd6899ee6189eb24a6af15d6207278798745a46463222355111845759480213c630716522805cb1605ab84a79c498a379a748bb293c9b6a01e4d9129c8894e614d8444d20e119808696e5c04a1258a9c06c2ac0e9ad167114f21e19f18a170eae80482612ae24284444888914ccd22167199d8c16881d07189855f0c49edd2b22c2561502e5ae522aa4e2d690480803130cb526d086668ee8c8229244042e6aeb042640f410620f186978b22d529578d52d76ac9792434a22d4c341999ab92a088adb15010b1c3a0489c5be2018e2041ad93564bda9354952dcbd32bcc0b372c746ecc6eaaa88910f2534869900434ae204cd50a96900d0812ae6b35025758779242f4f676391482838a65695626332344411587396847b021631507a69b34c4b051a08c57286ab994a72839c7a29b15c7a4151625a68cccc9494451d1966a1900854e05c248edca0040df2f0d32d6699d89e6e6192aa28592684b2aeee768666444b10c8292b147082042b08cf52744480036e21980996a752d30ed757358c46b62d3441c5b332c23aaa111a420a49552e4810be29bb50ad014d81b0d848244928bd3a3641e4d459da63cd094b4c3ab52392aa9199a0a330cc5524ce5810a1b98412d61cda5983285490cac5d0c2658e5c33bb55bb26541316f351466664444222a95156f840cb38e820c67404e22486a414f56d316c909714af2d70a8393420a007898794565466732223144185b5790213694a0b865229a4306890c1785ab51b73a978ca2b361ab96124e7532d4d6aac4c6646888222b110cef36042cea8134d166e8821027214a58ed356f970566b590b9782935024922000d20800d20200ccbd2cc34aa223331999a2888a010bb429cd0b061c5ab8039a5a5c9532c3c956154dc14525bc9090400690100645a1652610c8cd999144450085e8d5ea410c2d895805a4e9216de5ca2eca26923205d620480803129092f4d04aac22252466480a638ec24086b402b3147620e4b08e6d353716ed50ce5691418040e98040e1167445a7a8932335665411150218793b490130b6346c1640a5729a8bcb28cc2a97587588c1592569a1ddce488d052859a111a4084de14c2c9e289311c2d503184a562adb06e6b2224cc571e685ca79a9b333322221114545494b20865341606a3822711203510b4b8596a7a7bc9b8a8c774b959a0a0200c4a4924a566e9edccccc895111a219dd19e5a4408671a0054dc8a532020c12a186696de932d6da9d4648d6d32a904485aa2223463551119448a55021396870722ab65590160aab934a76498b37859bbc331467942216b29cccd8d555190592088a5d10085e259408cc8151e2e6f023129c564591ead86e68eea06727047a965988832235654174a5c744b3021371a60928c6245370b0578c24947ab361b5c69a98315b89c27261ac44450d08894da932e4aaa01d5056181cc51908a805482859e6f0ecdc8d5e5a260e2e6b268957ba42223663444115568845670219538307b2846241901095ab6ac73a9b4c785ba978351c79811e25da4ccc4e0615a5511ed56e920c8804a5a9d82c4d422a4d010a0e970a9ed967061f1af1eca72928865688b477913663444a2256549829a33012a531708b740684ac023845a2689b9a5b195cb7b173c2baa212492493522a9dc55b199ab92a2088ad914b9b4810b1c604a9903a20d00e2c642d5b1ca3db654a14c5e3d5bc3dd3090ae932e6666444aa222c8ad50c04306cae0f874446b60281372c9156a96b14f4d368f251039302ac3c3331991a4923208a2aa23c810c9bd1d409a306304083b632392d8cd2954c595ad3dcdc4cc0d488a75392c666ae4a8222b6e50e6d0042c70921226f6ec980361388b84c77156a595250b74f5153402ba4cc399991b2922208b42333d51810ad32403c9b42da0a8081c630d4e3d123dc955c3cc9ddae4e0af0698944448d10626caceacc92b300428ec621364d50470e0a16e6ce30953772b43375875969593c323b9a1ab1999142aa88a54e59acc010bcdb33811da9528838b86024e31d5c5642a3414a5c64a54e09246495a6cb73333222565881a7b74860214315909c3722853808a07b7b4ca6a594b61ba965c2741c9e20c89565ed91ddd4c9484c5a6ad10106e860d8249ec292e24608191b1ea4d66f20a8db16305a58948a7879222244311153ab78c60b5645c310792b14a1602560a6b97a8b36735a84992384792159e699d0cccc8a11d0596210c0852055942c8e00a50d41a8f066ea1d6a52ddca1a9e6452404926b455a3ab92a2356854411158c37790216c84407228967410c1650b59b4a63ca72b8ac3b9957cb39e19665a110cdce08914445091c0858dd54c284d00a56b05a42d1e4a1969a2e9eeb32266b2385b666a34573444828113993729b3021a87684a5c470801890165b3b254ac92acbc523b7679c961e2a5eae4888910c4454e98e96419508c4601ac98108650146ee96d9ce6a1cde296632dd0e485ab997a12222344111353c1c6b046523b78069247451208590b3645a978a816937a8ab731921cdb1e22b1ad255169f1531110888ccc44594086118d409ed2484e01c420ed1b2e6b16acdd65a9eea262a6a8 []
private def s4 : State := ⟨[802,225,31],(readVec13 [0x4121840c106043009440a105042809240910484241114089044422110c0850424c086023009802c00d042811404a015005820c08,0x8844412203090844421210505082441120850308144091420a085022805220908482240512088844222090a08484222109060828,0x2901440a104a024812206403101840a805202892109044812403110]),(selectMasks 0x3feffdc3fffdfe730f80 initialPairs)⟩
private def t4 := readTree 319 0x602000601002501003e00401500403d020003020013010013004013008013020003010026144280004240084522210022440002240012220012210012240002220047284200284800084400844400e44200e82800082400842400e608000488004484004482004508000448004444005e520200a05000105000904800941000121000d20800d20200d210001208010a0801ca0201d110001090005088007cc82000222001221001220801442000212001211001210801422000412000c11000c10800c12000242001241001796365554443830214137205060576496453395ba2c917821937a86cba9281787c9a68b4a8e08840044a22100224400022888401d05000085001c84801cc10000a1000ca0200ca100020a22100c42400022911080ca22000114a05000105007904807941000121000d20800d20200d2100020c82000442001c41001c40401c4200024200f24100f24040f42200022200f22100f22080f41200021200f21080f794448633356021167a953024809434307340172856a92857916a592a76ab859b16a886204807104807892007120800d20200d4c2400e42100e42200e42080e41400e41200e41080e22400f22200f22100f22080f21400f21200f21080f20c00f79333554540211298560237760350358a432a9841761478694796a858b9ab16497e105007904807941000092006520200d4c8200042400cc2100cc2080cc4200041400cc1080cc2200022200f22100f22080f41200021200f21080f40a000795356443650211254920a908675a0397a48783c4169172b534638b7ba69861578800a02030491081441400641200641080621400f21200f21080f20c00f40900620900f244001a41001a404019440061420067974a575112666233038925486b3306109a07a1961235c9764875b4a714582a4b62b92148c0a02050491081442200041200a41080a41200021200f21080f40a00020a00f20900f282000242001a40401a4200014200a79b988779a3277324041136597a040812b7078a85732649a5c2149b563b56294a62a83658c108407906007a04802104807922000d20800d20200ca20020a10020a020209200209100209040234b964bad4a2221999800028c31390aa419a001a10b0db84ab5d43c94c5ab544ad65d5bc9dd3014c044200e43000e42800e42400e49000c501006c5222100c12924120064140064480274420274440272210264280274240272210199289000c88400c88800c88200c85000c84800c84200ca1000ca0400ca0800ca0100c91000c90400c90100c83000de4ccd5515008449d14980e2418d40d656de0aa505d865e191921ea6e8de286119f844202744401328081344400f28080f5288400c88800c88200c85000c84800c84200c88803c88403c88203c85003c84803c84203c83000c82400c82800de590ccd8808450669881e1dc24c10d4d61161a5c499625610a9acca1da8d65e022102642802742401b28080c42d710f0f5446a46b28228acc8a042726f0d5201523702116d74a568ed276ea842a98e9854c7098d3811081321401394040a19996778222349346511546a5702135107b2c492809714a0a9845a6c38b687ab3b865532b9361ba9a1090038a02039090034a02034920030910034884031cc34b5d22123130889c1aaab010a1b838a52b28a04d4582cc5144d9c933d5941be31db2cd9cbc4c050101049001048801048201084ccd1a615c9d48d4511596212addc084524271ee2dd200d98320dd449232a45aac96a6da8adccd966a8822100212888401c86001d04801484801ca2000ca0200d8a444203285000a84800a84200a8524100289502400a82802e910006908006904006901006c622000e21000e20800e20200d22005e20801521005d20205e0a001609001608401512005d10805d10405d06005fca42ab299810a0acd1b1013b982c029dc013c2350cd24c3b30bcc1a59cb0cad23f09080069040069010066640801520807d20207e20801521005d20205e0a001609001608401512005d10805d10405d06005e04801505005fca2199a1010b2aa519044838a3041a1b4b0cc3d44b10b893d1aad94d5ba2c3c090100626299e2a4888d58d5d045169d940854d02289418a46804deee596d19e28ea2e711e6e109da0dc5327022101942400542100532f316ceeca64446228c90ca888ec0426ab35808454821317018610cf368d74e32b18d4e8507262f6b402108028944765656662224113535878a3697b902187109c63227a1b0cab0b4058376ac9893a79ab5332584451c8a6088401c86001d04801484801ca0200d4a444203285000a84800a84200a85e25b204444889110cce1db2a32a6d41c1815072cad0cb0c906c66165c09e96191a6168e988725e0d28822101942400542100532ed1342222444666cf4cb2d4f16800aca0983664664e2e556314804cf2906b0d34f2850314eb9302108028976782253753154646b574426aa021194390824b761a088a0a076b7358b8a45269b3452c93159b9a1122000121002114905000104801084801cc10000a1000ca0800ca0200ca10000a080124a424000422004229222000221002114a05000204801105005941000121000d20800d20200d2100012080124c82000442001c41001c40401c4200044100224200b24040b42200042100222200b22080b41200041100221200b796465553374640213146032580958637054645a9c721b82a196487829ab713b7a3b7898a120200c4a480816844000442016444016441016824000422016424016814000412016414016504000c2888aab0f0e6667040426cae27212816a8680b6c716ec50334512cf43625134f84d496eb1c24040b22400b42100922200b22080b21400b41100921200b20c00b40900920a00b5948653737433550214421063a526b5809058c53a7843169897a142179a673cb87968420480110500594100014080109080654c8200048100242100cc2080cc4200044100241100cc2200042100222200b22080b41200041100221200b40a00079337466644555021332465097885034016564518246a799cb2a187391827aba79b7a860c080644a441016824000422016424016814000412016414016504000484003480803484000b32f2970f08a66664444220c2f4a826104d626400567260e8d3174ad0b52e9712ca295296f8b52c240401897684a7c90000466455111487932108a32c09b6851301653b0342a857b687264974a295a49915cb9c0a10030a020308c2200042100241200641200041100221200b40a00040900220a00b282000242001a41001a40401a4200024100279868171a69a7933332222045c3871320204128b06139a36c94a75b54a98671476a95bcba58b19609100304a28201944400022a05000104805905005941000121000d20200d210001ca224d3b4da9999888a282ab0108244d29908d1ade2113ad993044e3dd03dd3464b85cd3409a33ac4f0901006262d2a629c000119844451521e8c94208c9c18dac65ac144ec051669e2da125da9d4a9269326e1c67028201912f2f0d5368cc644468aa22950f50042c86138d44508a2142a16c0966f2d4b4b178f172f86e5062f6b4014040189482800042800e42400e60800085242400012924440001292420000949d9f256a2a0888d94d111044596a28086e4218a81c9245c04d52d1d94e2af256f2619ceb2cda25d4c552ea050081e88400048401e48081e84400044401e44201e44101e82400042401e42201e81400041401e41201ee2cca86ea8440426472ae50c0096d42c10941509262ae6a34f0936aece5302cf2fc44200024200f24040f42200022200f22100f22080f41200021200f21100f40a00020a00f20900f6974654535662220213434562002908651a5667981a7b39478149ab339817aa5bb788409100984b4ac42bb9899ac22221112b33280930983c9d04211c8124634228e33d5c8abdd653ac4dcde5e1234f108800088803c88403c88203d04800084803c84403d02800082803c82403ca08000490032484033a4ccd5561e1d111208084d94df102695acc01165a02de8a05a4a619e86c4a269e69305e2842402112d2ab2d1084468e690b4368ccf304042ca6134500e4b74178b0cb0826f6d5239729509226f96e6c3954421100d89490800026591a9e924888d94c45215e95e59c084e0c2509ed88416a0682e1ab165ed0d6dda6311f2e52b0d462e8824402612acb5108e226c6e88d32cb4a024ea4f042338094112109880d52a3646a74d71566f6726d0932814040609677859984b222378354511174aa544a8021a6369024c025179170bcb57ab8c64349358ac6ac9b38b317b5aa09080304a999a46865783573441451566abb6c70218232948b0ac47a90049607581a6bc37c285b15c37ab9c31564a6108806c4cd5e45388889221199314521c28321cb82909ba09dcab2bda89205c351c31053d0424d0bb544cc04880182522200009492100004bb4a33c5c9111b29888a42d2ba32810ba184892d310d648404dc054aa5be1abdb41d23e5b25a9e34551048804c2595521dc444d4e4a515959d8048d892ac46c224e9402270116099ed29a5ca8dea2d1f0d5e6a5081400041401e41201e5040002480195351752b0b62222660000448ed8460a8c24a612268403020f974ad12cf53916b2f757054792018400c898897aa711112442662328a6ab50389490521a44b6781356b512706a3948a2076a0b7914736b898086001c85001c84801cca42201212924420121296251ee28ccc45488919dda6ac6a11804ae58214f058a4e01c80edc1ae961e5252ad4e851b150e9689f2986469482236634441115556a250215a780942a6541501708590b3974aa2c93b836b977b33168b982265a59d5dcc8c45162159a9a9e008690d426dd8f05c260e41a4168ada11c91eaf2884d08ee05167028080c1352f196f62224446aa68870f47912c0994040c83842a2d88a4d6d2717408eb136f42e7730552f0a73c12400609867599114764222365765991a460124353092198124b80a0bb8076b5c9679a835ba6743c74573a9c0910030499c33c3abbd89ac422cab30b4bc910091aa20563ddcc149848534028bd634209bd5e165ca561a93250082800082400842400e608000488004484004c52120002110021149050009048009410001408011108055104055210001208011088055110001108012cc8200022200122100122080144200021200121100142200028200128100128040141200024200124100140a000793336664445550214342185708605347305360c2ba7819a9c2b1871ba927c85a9974861104055210001090054ca4aaac1c5d9111b2388ab23b23a38109ab44d106510bd000adda831da464d23c31cd638c4e1acd9e5d1090800090400884402a65282400082200442401681400041400241200250400050200482a21000109000908800a1100021080114cccc441d23b22a1b0d84aabc1b0b94894c0540cc0aa5618132105b39a985d23295d61450a040051080008480046610ccd915549c0850cc5a489421d6c020d4c1a91e2586dc6a491a261a9d152e9f882400042201642401681400041400241200262cad08e8af2c884442220428706f56844032080352a8072ecb57134cae7170ad78f96af18482000481002442009c42000212001211001422000421002412009c1200041100221200b40a00020a001209001794897a5a7b898031255287a3026168004789046394a215513647924715396aba7e09100304a444000134b13758d3066664442228acad58acf00426881026c44e37206f61660b8c97530d2eb1949570ace84f34f5033b4449a9111a3322a88a544cc010d3a184914ab528860d85b023db1d62d242cbc654b9be598a4d0920a00010a00390900398200014200194040194200039490900004a4888000252482803c82403ca08000908006904006901006908000e641000221000e20800e20200e21000121007920807920207a11000111007910407a09000109007908807a050003c9b2aa9b2220109892dca002ca3dc402a3d20b4151bc9cbd130c51c3b5dc2b0d3dc1090400690100645a5d11960888d20d1544451aa00858dee50a2c09442c412b1410e9d5ae5a2a70e99625dca0e87267048080313756f9950e0000888666444ed572a2550c2a410c86608a46a1680f4378d12d38374f1588738f0f673403b2b5cdac39999911222088b2d3b4010e2a0411c211a0d00c83d9835d3ce2c2d4b65c3d64b5a3a9c8e520c8b129766666444ca8222af4f12eaa0426f41366584a10062d57668af572c90ecb19349192c996c31354c2510ccd4b4b8e8b8e90ce8226e8b75544a04282616f94105330030d74d8e8b759269846b6f2b258764c312754240401896685a33872223546541415484502137897962c062063109cb3a5bc4a9874a8571b98a6ca3147b9a209000109007908807a050001050079048079410000c02070c020664b33a5cc1a31111088a1a8d60163b2109892b384c2cb2a453849d9d3cdc2041db525d40460929a95babc111122223553439783b8960428706a1b7265542146cb213809b7a59403a879305aa1c853c7a41088079060079050079048078a20090a200658ab2ba324ca221291b18810c09b839240119cd00dcdb24db2a3d42c9433c2bd31e25d29c60f4ad6ed0c64446aa22888a8f204292700f4c84530a083208c1274b6f02ed5356af0764662b753021100f20c00f40900620900f244001a41001a4040194400614200614040651693848752444233355102147638014a53095b410a94329a376b8a2981762859a7b58768c11b9bc35312b31199a2208babcbc4b62d010c0a04db401e222e00dab9d14b1d465ad13b5cc455cd14d8aa3d5102800082803c82403ca0800090800690100690800050802850102925e1e156511a8c888d184408584e61d6b0882c2d442a50118de2a6d9e610eead5d94c525a3828080312886001c85001c84801cca49249334c542a9111a31a2a888a4b623bc010b9d04093ab92db00b02da8265cc51bca43d9b4d5a451c9d25cd20c8a8f0a444686eaa2228d3496042c6ec1445716a21431218a0952d0ea6d296712f750726e393303242533a9991a12aa888a334258109bc48589bad29c80b02b2825143b5cb925cd15d1e44e44264d08e952a4446c86aa223128932b40426d060e2536d4a0e30e14c115936b2e94c6970b4f650788b73434c4bbb1111a31a2888a3d2a5bb4010a1ac84615d4c2858d4861822db3d1c3c63523b5ad9418b654f0ecad471686668cc8a2228b137572ae04292504ec760ce0e62781606936b590cb8d4f3084b6f342b19443e5ccd08889999112253b4496655a823c330298951e15a8a195a8d2384c3c0559b3cdd1489c24b3cf0cceb10c44468c68aa2291548916b3204286e6f2c49004b2d421381694af17871633572caf78e6358b44352bc42111a3988aa32342c41339e0109a28cd5940390e3003cd83a3e2c4d1b1e55cc4d2ad59a0db50043000e42800e42400e66212a9994c44d11088a6946722215d95ec04a4d5c22984610824ad02d0256b0da9e2f0d66b19dcd8f0ad2a0482800042800e42400e60800085242400012922200009492100004a7656c9b587333322244411165ab6802135608732424410319c0b306bc79a585a96cb87a897b47c895aa4221000121007920807a11000111007910407a09000109007908807a05000105007904807b0aa3232b199911010a8a1cdb14015404b8319b8254bc28dc0ba534aaa4bc53598c00c8e8ace6664684aaa2228cd354042ceb01667514a21236a0ca085536cf0e497344967132e70d9342b234cba51111b288a42bd2bab38109d4184913db0c03c0c85a055bae4a1aca351dc3c632559e54e0aaf10ccc64668528c82290aa88f20426f4759668c18c1020ed0c08e4b6334496b52a55316f136333c266744a353b35334774511145882ab8302189676213b07906c1c40b0348c7ab5952b938ac85a2b6a94ca4215aa4d1910d11c845cd5cd495c0861a72a2d11c0860006ae429e548e9acedd52719726298ee5868a9c87b333322245511496a55749b02137660a8352235b60105bc049ba7c85914a87649bc882a71ba2218e668e9111088844d959695a96259c085158420d288ac5c11f02d0196a324dd61e6b2ceade0cae71e9021800721400721200732d3552b706aa4446882226ece88e6772aed80426ed0144a84696c02c097006f9350a8f5936ad971532b903958003 []
private def s3 : State := ⟨[802,225,31],(readVec13 [0x3041810c025102841410a02490244121090445022411108844302141093021808c02600b003410a0450128054016083021808c02,0x880c242111084841414209104482140c20510245082821408a0148824212089014482221108882428212108884241820a1048610,0xa4051028412809204881900c406102a01480a24842411204900c442211104]),(selectMasks 0x3feffdc3fffdfe730f80 initialPairs)⟩
private def t3 := readTree 405 0x30040a89400d8020098040088ac04000a04007a01007a00807a040005288500004a450800650100650800044802a44202a4880004480024420024480012541000121000d20200d210000a1001ca0201d11000109000508400509000089001c88401d05000085001cc10003ca50280002525d21c2aab1cbc94ba121b19888810a50482a6598e528ad4059c3c1234e5413dd31e164bdb2cb43e38b45404d0ece4f06668c86aaab4e02804522836b49872a2b0e76e75018c573094d2e0413914ccb660d573849540d4e2c1a99991108880023b452a1a29580819204b098933e5d4c2b4be45bd2b64c9bd946500cf1525502b38b066664442220008ed34a868a5602064804c2662f914ad36cf97530af917305790d4033c11080089444202a2511080390c00390a003944001940401a94442028252221019129244001a42001a40401998a9867a976222211110000444687b53c93521b140024cb4a02b0165a873c98675a475893aa82619734ca6121000d20200c8cab3b45211123ab8889c29b32810bd1d4940390de4800ba30242d25e5a1c2cab4d619933ca28db4e0490036901006459a1dea125511159c444d58d658084e2e09241f05d18005e6c1d724aad0e4f29a896f0c966a946ce7848400348080328801828081843359198f0666644442220010ed6a8f4ca860c54220e6025366512ae82e92d00d4a91350a473902138244001a4040194400a14040a21cab678b8333322221110006a74959765434820612030124a216a597cb8b190768a5b97ab38b0719c121000d20200ca200688840649200508840518cc3d2ab4332a11120889a9c3a8109a385b611538a03ac8455b4559ce3cc5d1ad4b5a192db2289e4e044200e43000e42800e50100686595dde8c888e6204452d9155a112f0cce8086611e8902084ed4005d540eda26b26f1da9aeb0d114a24f069ab822100721800721400728080322101552f1518b4acac64446228ee90b293370d5420426d214d244ce34e0e2137810a9746b1786930b79484ac66e3895c224400012920a00010a003982000142001940401942000314848000252444000129282000242001a40401a42000214a0500004a5d21c2aab1cbc94ba121b19888810a3854a825e1e0d28d4059ab94234e54395d31e164bdb2b4609b452070ea94cccee64ec4aa888300424c756d60a908138c128ea8318b27742b15790e63532eb86337304c12d6543ac8999911088802304952298b11a0819383a090bb45d4ae363d4c5ae329cc5c283dcc09010062519aa61e554444d90c88959d1a110049cea6871404a019dc816c31ae52328e124ed52f2629468d49ee8850400024801922b59136af34ec66664442222000ed0840e62a864c50360860839662ed916b52d974f12b16d2b550d2af4818400c89469588a95a333322245556176a9ba80211390832c27b50437480a356cab819714765896acb4b67456aca6141000121000d20200d210000a10050a020518a5028000261e59cd6965229494cc8d190444085a8e0142cef1065454c250eb09a62dd8a1eb12cb1ee29ec5d1a7897a92580a83533322211004619b2a54360247134001233267c98ba5817b5c786a5b9805b9922a5d64aa0160cccc88844011862ca950d8091c4d00048cc9ee61a9719f262e95ed726006e648244014128a200644a34c4bb9c51111b22228aab3b5bdbc810b21c49582612853382d5a6350e4a418c52e4bc9d8c51418abdd30901006510032461cdd5a1999508890cce15dd4086105245ac88c0e8142adc0f14e62af22a515d866e8ad15a5e5828080312886001c85001c8a49419a55b3a3ab33089aa221112bd3d3dc30092b4843388c2491811865a02de45321b8d5ac55be44ce51924ad608480362519671ea20888d90c4559d19d2adc084e97224ac2c861800662831a6e9d14de0ed32a6d550cd45e67828081413172f7318f80000888666444b0f5994c256a282c1868a64c0408d660b58370f3136f48f38b15524ea74412400a098a67976b11113332222449687b89504a306051b23825431452b219b87ca697a8380b697a1b746c99e09100504b54b2c1e199b9ab3222208ac3b25a5810943c849c5b523ad00865182dd3143cc10b3a9cd592e5a0e4d1043000e42800e45a2af1d5c451990cccc88a569a6ed1a9200495a5c2065ace8940b00ecc2507161632e9eade251c650a8e2a04140002140073040002440154290900004a4a0800088802a88202a90800084802a888000c659d69e9972611110888cccc445968085acc250a09cf041050c2cc1add6a721632e5a9e9ed625d620729044101542801522ed4acf53902222444888000b0f0640a2926c2524c80620967626b9712f4d14b6e8ed57134eb2193824200021200a91666754a3b89922235475481115479890215c676a29002916b1ba9c085c4b8a734a783c5b74c83ab31ca409100504b423cb3a5e11111998888a2a4bbd4c81ad90b031519c0ad0128858824abdb544a43dd3cd24351e425d10910c00390a003944001940401a1493b1d3221ac11123353299888abd3c44ddd010abc8414635918820a485b02d5bce1c39d2e25365c4c94260abd706e770ccab28cac86668a22290a752f4e04295304ec186e00ec2d0b7869647159315648ea57935342b394c3d24cabab3319111a2208aaba2bd3010c5998532915223400832d840bcdd5ca3d43dad49c9618b64500f7174952666644442228a950d377900cb452e0c63846e2a40a0344098ad4f13690316c92f306e83394410c00390a0039404019995ac5646222358344411165a966bb9a870213b87092648b4a701804b4065b3ac57ca39a56b9772c31589a8110c00390a0039139a74758c456662221145335a8378bb3691021ab83096822b16903106bc0594a7c86a579c48c5b4742a74bac086001c85001c8a2cdb4299a1888922933e35bba24cc58091256304188a2c85bd4861812d1c3b5e4ac5d341ad63cb4500914400194040191400a91080a914000910800b149248800348400348080342801542401542101542800142400142100192a7326a1a2daaccccc88884444000211d65914d888404130c08c524e31e5a96dd6e6299ed62ade0b2a0432a0ab2c869b098133322211100047586a453712341632002a4106b7c9a58759ab867539a28b819069a121000d20200d09005508405509000508400589bb2b1c25211123b3b888d999aa810d240495c3928a83c1884a9d64d9b34ad65c324e5da153a09d65008420022521080a89491000690100646a5aade59ec888844440000ccd9d2164d9508e05302c508c842c1a2e9d7261ea5f2196a85b265d40e80480803130ccef32884a84ae22a6ca6ca042470730812f4368c016e94ecb7152556ea7143668d936a38d2c240401a1080a91447679a68a582224753153b50217386968c22500a49140ab0c57394a9b753816a3298b431bc961249244001a42001a40401994f0f306caad46acc8444967262e2a04308994c404f6618ea2b6006b472d790f712353588770548a3914444bd2e451ca89999110888023004452a1a115b092ba01e08b3e54c5abb5d4ab1d94be4548bca0908006901006456595da2ea6060c54d1110889940484cdea632c1109c20812ac1a94ee455da715aea5dd70d0ab26848080312f6d38cf53400006664444222cf48a3066ca80846a40268218564d58b6f31172eed59734f122d193822400aa2200a9159b78656798a4444222333311165021874390423243c1a0150ab06ba7c598a59b68567bc972886c9e1de1255a2a9994c888c511c56552964086cd8c21a88a5d25c1f02a5e86d23071162d65b0e2d68c532e88557989643a36462225347111347b48021355a9a6b228001561603b0368749ba89bc48cba7798514a7a2121000d20200d0900550840550900050840049200609040620a5499086aab2c64f324e8866c62220425494120c9967638a2eb0165952f6f08d39174c6eac915826b14021ca34c1c2b29392d2220b88109ab1c595d2480ab0400e2854a65bb8c11b34be55a154d3adca134116574712c6664442220008eb30d4a868c42e3040614648f536b0cf734aed83256d916a212c14040191080a910800994924a21d1d99725558c888c69129a1da6651e0086acee5648a010321a14240df2d06a851cf19d6c630966cd86aeb09757885666732223154194b54a7902113838a62029b069890b6c6bc471b47a557ab34452ca3a48c9e1e6e296d5598c888c4525d15dea580850da021a889b06c2a4602f165e0d291ede570e9095a8d471278acc7b4987a2222111133345579854c9c6037891062411c532c65362b27b84a54509b79b08a4a088a39ba62222a956d5d908890444d8d58ce9d980864dd021cc89c05b216422e1726ad2b1a5a8d2dcc91d5056e68849229ed26b2088884444cccd15e7232e4d815ea4418b0c4c8c94595b2d9e82d211626de6c2a1281e12e5e9857975688667322231a415954479021134638b642290a8060b890c8a71b975a57493b45b356ab9825d1daa69598c888d1104562699c0854e0e025a889d13014502d16e585eae561e8ee5dacf062e6022101a133156eaaa704448f4c862662cacca728960422e90104b952468c0ab4e12f37838c716d51729652f88f47950248a2000ca0200c8a492492488003484003480803329e1e60d955a8d59908892ce4c5c54086116b18089ecf01d452c0194ea5af21ee246a6b10ee0a904f22888785946367342762554441802116a3a06bc58b40986160c529357abc827319a9b4935b473a94121000d20200c8cb3553c544c0a98a9a222111328090bb3cd40605a103512d25a32cde18e5c29abe1cc39e1c1234d09010062661da0d1d0c4456214d998888d180495ee4246d20588268a832e0f2992dd6a3152adce5c554cb1a704cca96465b85000033322221116889731b402470533a218701c27b0689ac4b55a96b8865a49a3991ba21d69aee6924888dd5cc45a16111d320085a9cc24921c80502e05912ec65a9565f20e9672cd968e97228855b989643736462225347111347748021356a9a67228001561507b0368b49ca89c34cab89728514aba212899864b765ca8a73222345511147c6c50218b73960c2204509b1b4cca47385a96a468737b6ca3b31a59a6120200c4ce2bdacd3d0000199911088abb230c183aa30191e10a00942582e535cbc45e4bab5e4d48ad14b0f2cb6c7107488466c4e8aa2228ef604246f4a12790c0a21030b34c934e7790497934ed78931695384441cbcad5abb2111218998b2b1dcc330108a2a04b961419b043c05dbadd3648a9cdd34ad3e5622535e530924b69837aba2223644451556767a7302113459a270425508bc09bb46c7a34181c8778a63986938659a01a56ea1d60d1110888444e5958c0860d164291c8b06ac12702d171ce1aea259da8d5e4cb1c625897885646665322231449595b902118373876c220a4b05084a495a71b14b9576ab3b28354b8941ea0e155ad919590ccc445151666a0085269ec9da70e004c140e6c11a0a9ef2289161a71e6946de70472f59990ad124aca46668888222d290ed60434eaa10a966e89621827812534c6f4530d6cf6b30f9562d155424040194400c92400c1969484b953322254464138316602118975972a34203ca05083c15cb6ab7c964a879a47536b7940a0200c4a4928a08a6c0b611113332222444699ac829754b0c5071c2322743c4371b1698b0358ab6995a068a51846b9a61e5da26a00000ccd11088a1df1054a901a0540ecd10840a506c215eace5969d6e61a98d8a29e58555674a93932332774661184897844021195835030a746c5a1b60a64297cb2c7b83849bacb9a6859e265516aa1ddd8ca4d0510595921559c0844e58c31e0a551c26ac1ea56a2c590ae196cf220b0e9ed278a55798892223763111456568856602173a44092807216b58870ba53acb9a6b96ba394497316459a2216d94de9cc4cc5951110889b1ed0da40485ce5420dd1610aa00a4325eb2c71ace995e62a9aee8a528824801512924922400aa2200aa2080aa1400aa1200aa959b78656798a44442223333111650218743094322431ca0150aba6ba7c598ac9b68567bc972886c9e1110055104055090054ccb42b1bd539919b12a22088b2810939a2cd1d00420d98da55835bcc2134dc2ab3e4c3e540e4a088202a85002a45a1a56e29d4cccc889110445598085d0d9424d088d05c06c12e1661af29ea5e1ae6169ca606a584280154240152293e32db1cc1a22119b13a2a888a3b81091bad049c035a8e00e4a52a4d39dac135d4c3b6454c58d4d12cb4f4d0926662228aa4448e02486ea6e106236a5004c076a956af30d3568f72d50d4491c2c1e4b3b9a5c11132ab220889d810bb2d4a04902920db8d381ab45e4aa5564dc1dd41b4c3c90d0a72d0f52888844462662cac74b320422e870109444a720a8e1968b4f6d22c7516d6f5314572f93c32ac5b44d1a2221110889ab2b19bb2010d1bacc4a19100a02d85a55abdc5364dd43b3ce1c19538ccf0d2b06ecf915288884446266a2cd36b1060435886e0e9644a71608b8e152356d02d34e6cb39716550394822808031292389385596a5265323344411186a34777990212ac60754b374490515709b8cab942836cb68cba7a67b19c8aa20e0dd525d594cd8c51059da12a99808465e94a1670e8118142ae81ee106e09d18a6f22ce65d93270774495756663a2834841858957460211ba33b7650a46407b1400ac297b52891825a939c6389ac9a16a572cd118c90d495591844515e1e6680848de1824ed963186804c129e6acb16de9318e1e132dc62688493252d4c9ae1111a2308abc33b5b41bbd010a9a4504943a10d04c4d05a3dc98ad3b5e2b261dc2e598e5112a7510b288884442662cac6cb4e0422e8d5010858487560e16b96e72366b38d4eb3752f2d12852ccc1a19931a932222b2b3c2301091c0b8cd1c2052304bcdc02bda561545b29be559e0ae49148eaf30666444688c2ab22cd112c6a0422e9754e051284a61160e712cb03752cac9795358e697346004035004039149228800328080322800622100622800122100162924921000d20200d0a00550900550840550a00050900050840060c44001c41001c40401a14003212003210803414000c11000c10800a4400324200324040320c00320a003244001f94436665553340212137086870164585063543bac92817b2a9789347ab274a946a5986109005d08405d09005908405906001905001921000d20200d0900550840550900050840070b92b5b1abc99991100a435529849080409189dcb49423b4aa33da8256283b9dd14bae546084200225e1ce59aa154920914cc6ed58da25008465c2981e4cf2ddaea41ad1688e10662c4cb169230965915ef290491a5164cce22888d9115559d9d1ea49408584e0a8115d422cc2d6270daf125c69d8ab11e6c6a28b0c6632a077444857698632936459565584021a13970592404b7aa847c04538b1a2a83696251b3b2c316bc9a20e58d69611154dcd198451c9d580864a8415e8d819c2c6f224d52d896269b1edcca9220e6906e67054675112ef36aec8448aca6c6caac79160434280eb6470b006e6e901270d536324d974d382b74529882f95544bb5e440b58c888800111223e10ba1aa5d3018d283912039a31d41abcc55a80d94bc2b4d48e342165009244001a40401a1400aa1080aa14000a10800b19856259cc618333222111000564b79a043102341624c073a1915c7ba968853265b78a826a9785c09e120200d084055084004cbbb99b32c2ab21121c1b3ab010a0c8d05911b984bb3d98582d44da64253528ce492d2229cd4a08930b2ee7146446c88aaacecf4f2a2042c26904f8960a148e16b548d8752316c518f2763124c6b179441404019108031108009952896f74b38aca448666d0ed454c662eeab00432280b4646e6f8810a19480e32d70513578ceb037384d496d916022244aaabcbb29423b1d1bb1993442010b8b54a9843184522d2405a38d15ce3cdb158c99d962a645d5109228800328080322924666e98cab772acc5068e8b4aef33588d1004242c0d350809126b4617966b50e4c3384f48cf723892b762b075c2a494aa40c199911088a434465a103d3d6301c091b091b0200c8845bcaa65ba11b4c55abadaca65cf108b12666ce44eb4a2cc348906c92e042308a046ca84ce0866189463350d96f734d536af1256f73514044b592c3dcb2999911088a239398aac0524d1b01b811e0a948240b4aabd4c5d93a60bb55ac45632460d20a0ded1d955a29594ccd1104658a8922c08648f01680d312c4d45502924aada31e5ea19ef2a21a5c5b26905b9095680822211100048684137a7a526328414301236412918b7954b740698ab579c5a06b940a0200c4ca24441d1e55e5bb1422a19b1b23aa913b0090cd285183a12e2029449c5a3cb5e309dbd5be5348cc6512c55049000c25199a3b3c425caaab4e220d3544cbabab22c0108941dacd812301c0985982b4495625ad60ba534de3be4c565606668cceb1576aead0c882ece504f22042a46894b00069786b20d796c5094e339350f303957926d53c2b9a9b33d24ba292b9c435115399c40cb244810a8b2021429e5c03449856048dbe322de539620dc9dce53b4d708a0200c884018884004ca49240401a1400aa1200aa1080aa14000a12000a10800b9888003882003880803428006424006421006828001822001821001488006484006480806414006488003484003f2c6caaa8887060424d10e800b4a02c88d2a67437254e24e71375302e4e7352690d0421200ba1080ba1200b21080b20a003242001a40401a1200aa1080aa12000a10800d9726b07493933322201588a4653152a603b2112a37989577b048640967a620a49074b8810840044ca49c52a9c3b3a220998b2b12d34010892b83ada4b9c04aac86420d9531a5e1b513c5d635a49c634f0e66f28aab6c84ca4e68c910cf112d35604242660b00f309726b0b814a58f74292d94ed742932d0629594c2491000690100685002a84202a850002842002c66519a1e1e95489519058c60d80845e0e49ed0082b25f12416c70ed6ab22db0d224c92de98d666048080342101542100132f7815472f244422200066a90d7464a846820a0256862052cf142e6cb12d4f12eb6ec0b71c3acd65b8b493088800111223d15ab9c24530098b182e12028a281cadd43cc15bbcb55ac3e34a154e08a0200c4a4924888d8a70c7330664e8aeb0eeeee6b6042432926e0174a189163934919654cc4b746f4c2b0d1294b39443ba2252b34c31949b22cb2ad201098cb8b82d1242638602355ac3994d5c1b15a8c5b19c35e4a0ef073490b28c86662aa2cc4b6c04224a9308a060ea6e80e6b283654d1794ed45137476f518d2c40542b38d38b0888002219bca638d949c536290a385aa1061812452cc3dd3289de3dcd32cb1a644e1698f4e73726664442228c23084410b7486a062449824086803270d4f2f0d78d12b4eed4b4f2d304444a32a9d2b2a3a0998b3499432010893ab829d2159d842c20528d49b5dcd1b13cd5da3ce33c4d093acd65b8b49b088800199a23d1dab9424532810b102e1a028a0814add43cc1dbbcb55ac4e3621d4e0666c968f0caab2b6462c2e84e9204230e6ca0af4520d66f500a834492c99533718f5876915283a60d3b484911088800230211c2dd236299018a4010a1a084c353d933b44ad3b8d2b3cdc709254af0cf7930542226644488d376cec206914f8a03646e428a08a0314ad37508658d2cf536b270e593c21400aa1200a919b782768a6590003322116a364318a7c2540353020481b24825ca6987b510967ba959716900cce125d591d96225905a25850085c924d4de6e00060dc42eeb0aa721ae95a895268916f2403634896b4558522174166a79850211a7983b57c204503b0b79c16a9842c656857a4c2a34992208911155f219958a45d055664eeac0c44dc91a1a70812a4141d2286e8e32eb254e5da315ac9e6048ccd115561a5966d2f14ede5cc99e3222b25c80491842e103299cd4e011a30ef2a49dc64ae9e8632714528a958ed0111532000a37bb71338ca78522ca8c2274969561b7045232410804b21b8597a3a98637a2756c9b8036c1a80ccd11165599e728d90ae21b10aa16dee0c04855eb19c7012a01480d180ee326064a9ea5db22e59d4d096ea8 []
private def s2 : State := ⟨[3073,802,225,31],(readVec13 [0x441214109084442120c10508243081820c08510284141092048824212088a044822211088604282126043011804c015042811404,0xc20540290144908482240920188844222091018484222109082828412208904281840a2048a1050428112209084822241110884,0x1480a205082501240910320188]),(selectMasks 0x37effdc3fffdfe730980 initialPairs)⟩
private def t2 := readTree 960 0x2c04000c02004a02007a01007a04000a020046288500008480108a4488000448002444002442002448000444008c520900210900398200014200194100194200014100239504000484003482003484000482004282007444000424001422001421001424000422004222007221007414000f2a0500020480108aa4b8435559632799274433631110213a095c4cb3910517580b082b4a97c678246ca9827ba63c5468bc68a809a1d9c9e0ccd190d55569c05018a450716930ed4561cedd6a02d8a72129a5c082ca7229b0e4eae70a92a8159c583333222111000476aa543452b01082406213317c9a56b867cba985867cb98273c9019e1222000212000a11000a10800a12000112003911003910803a0a00010a00390900398200061490800025250400012940a00009984a8b5a5900004442222111136796350524027b131403281378c659ab6b78ca959ab47ca640cbc1a00d10d99a25c4559589d0900490ce6861c05c25212c1b1a20ace695d466b1c9eae16cd96972e5098ca825a59000444222111376aba350414221630104238276895bac6b78ca9557c68704b95196231da19ecccc88844440001a1e915a5150c88c64e800a06a841b16d21e61d964de1ad4a5ec8ec067087968756114a946563222375b012915081c9c6b2a024705c6073b9a8c45843b76ab4833159a4b39c0c20020c100208bd432acc1989ad2b3211122c38092a0849d85319381652de31ad0b64c245a53cbc8c1d23b5cdcb4e085000284800284400284200245000e44800e44400e44200e43000e42800e42400f64cd25a51d5dc88d5051605962a0a2408515825c8b12f0c1aac1e9c1606ad926066b0c5b2252d49cceea902210011289100004a2210074140002140072120073040002840032840007288840310900008a488800025250400048400348200348400043316d12f6ce444422220000888ed14a7126a498254025489421402f86b12d6cb70e7930ceb6936ec56194c24100189675a76842224577119358356680216130a289721a0588b04694573b96acb5749a943acb327b64cb9e24e529a1ed5e2044d50115995e90c841cd4a6048512f249a29e9ad6a13180dc14ee3242dd2f06a4da68848800348200328800c28400c43190cecf666664444222000d0f4a8128a872243427401457464d8b0f6930eb2c2f16ac12d0476f138282000242001a4200014200a21ac6b979b33332222111000769485076543492a61203012492178c69a5b69587cbab180873baa719c122000d20800ca20020a10020920020910020904021cbadbc2b59111088880002b2c3d21b41a1950881014dd304d082ce3a45b4233adbaa31ccba895c64e0888401c86001c85001c84801d0a44420182524cd5310e84446ac6a888aeeb2d6b512042c34304e804812cee609480b673194f2b0366d359717846c7974c222009a22007916796393323626114774555602118480935b67157073055a0a24b1c826ab929a3b44b39ab8a941a9925d4888d18d155ddd259a55c0850e0e04a54097025c12ae8106996e0e6c55b29c62aca24dee707769362223477415415466b4a02113580a24072967b87a06974a9b836513ca98b59a562cb38c9810900390900349200309100348840314ab53ac22123130889a9babc8108b1c0424db50a3b04823b0511cada945bd11d5c21aa4d5e3ca049001048801048201065b159de26091490ce8d5d59ad60c085c6506e6c028c131dcedb0d4a9a07121ee8a54e2f18a6929a7022100721800721400721200742888403109002c8bb262c9999110888b2bb2a4e5c24b54038328419150a139b9d0d0cb5be49acc021245ab3ca9d958a500490010488010482010661a5a1d50890444d8da5668c0845d4d021e49c56a02c22a01aa515e4acd72cd90c91e52ae40444200e43000e82400a42400e510006a524280054240054210053336f134d68c4c664690a22a94eaab17804286e12cb878b0260340ce60854f13975316984d6952ae4d374f50212002a10802919a886a62564244113937758a3302117450864b43c179090b790a238bc2b8a1652a96836954b759a10840144bbcb532c31911188a2a2d34db29c010a1a884c161638c383845b829c4b5d25249b2da54a514d9d5cf044200e43000e82400a42400e852dabcb9111aa988a342353c25a31d5481089b604945290d0444e05a833a9d2524d89bb5ce42613d9b552084200a25d9d88951d5044d8da15cc920085914c668831c85280226e8195eea6268d60ed9ceca552e24844880004840084520a00020900210900398200014200194100194200014100241484800084400845244400044200422941000121000d20800d2100012080114a81400081200422897146aab2c64f324e8866c62220426e153809787228a28a16a84d712f94e514d9730e574c78b518d1484c12d6543ac8999911088802300152298b11a0a99383a090bb45d4ae363d4c5ac4e301c4dcbdcc0b0ec6f497244486ae6ccc2226b526042a9012536e4c381435816c068ed8b70b746912f46f2a905694d48250400048400348400033914f2d0cf644442222666000ed0a8002ea846a3267624052b424e918d356d95690f30c95672d56d94034c2232d1111a41a2a888a3440108c9b85160592db80b254ae249c2b3d34549dc32cdbb941de4c0a08000908006904006908000904008508018c624e2ab1b26d49d188d0d5504469d00861aa41b2cc1d44304e9697098e25d2dd0a6db210a4e2dda2d6a9024400c1291100004a50400048400348400032cf7310f53644442222000066ed0a990cea846024a024b4621402f5890d36d9508f73136d872877474032bb4c4c11122b2199988ac33010c52bc811dd118a38081d81aa4b455bc34aa530c4e2395a55cc0aaf2d3086c4c6a4a68822710900422ace12c96b8090b62150a8654f0d7345287647522ee7570f34241400021400721200730400042921200009492220000949080002569f292f18cc8cd09d199844515665008716224e581584c2c42255811c95a328ad28f1e2891ee6ce5eea986586a8a7313359444422256668012531308370942c5029b464a5196ba781ba7c9ab89577abb469a12e8e66d40000d10d54888e1e261848b05c583150162d8919e980e1d2e6962854e5ce6a12682dea707645879c9222364354511164ab6890211653782ca025b0a105cb506b9487a34ac69837a87994c39ba019de166612c888de0d514445d2a952a0084698da4ac00971e45e6f015eae3190d24d62b1ab12ce2cf169024200c136ed0c8e848884ccaaab2e6670c822042a75740878d2a32072a06084ed097582530f564d0f319595740122006094888000251e92e61e0cccc891455585a9d1a94085e9a624c30956ce8014e8c1a852e5e0592e1f25cb12c9923280697388522243643551136878021347640a25892519010bb903ab786956935a78ab47ba4ba92086001c85001c84801cca4220121296645b3b223baaa99999112434dcd4ba009638b083aac192e01186581a4d8b543c55ba4b25c4ad35cd1d2114f56f724442226aa68870f2774c08ea1620c522aa8c4842d4d2694170eb146f24e7530336b130124006097699a311466432332855561a60125678409136138c50b05570a27b982b3a7482a49b79b4b89409100304e4651da1a211108889a9b4b44a9b82e135503a0940a493abdd389b0652ca3481a4484145b5c8cc0905000085001c84801cc10000a1000ca100018a484800025244400012a59332a1e0ccc8d90a551444592ad55e008519c20d6a72d442867028c1aca5f1210a5a2e9c9a0ee5e8edd6a8b65677988222365344411165aa60215b347829402410a1078b806a9b7c535ba6c937a8c99253cb9c19a6a5ee8cccc8899104455e5ae5008455d420cb090d0206102cc16ada71e1da2e526d729a9cd9d67848a94ee71567266a88822accb30444e604227301464c8c4218d2e1680b968f50d37906b4f0b96344f7348333ad19bc1111aa32a0a0aa3a281089c3cc4960310318b485832de254bc253ac0dcbd61d1c5cb1316b34f048884cccaaa226674a908c04226f210940c6aac762c06e848d6f390e5143764b1533794f944444d5319b23a9112889b23254d6362d8109aa084b9013c0dc0461dc3b65ca53aa2e533dcd1de1a4adcd20886001c85001c84801cca4926a548956222347345511146a778c6c02157380927b7251091ac0b904ca6b8536b4a3ca4869583b39aa21aa95de4888d18d144451da11e40845214c2492e0942c5a82ac114e1dae5e631b1e54eea4f2a587656b38b43334664511145796a3502113928283906707a10c9acb4ba53c86546b797a25489b8c9a159d2521cce1ad1105a156a5e2c0856048ca4e83012d4c2d552e1ca69861da4db25d2a99ef2a58a6a88cb11112442332529692cabb705869040719b433b41579a71265ac8349658620a8381cb369a1a5cd908894dd4d1044daaad1adc084d861424a91c91e4042ee40e2dd1a55acd69ea25232972a60218007214007212007339734d2888666444222ecb6f8eb26b4f00238ca0108c7847082471512eb74c8d36f46af41252976a54024488000448002442002448000851820001420019420001948280002524888000848002844002842002848000a5250400048400348200348400042a0500004a4ba438555639792974243633111021340a9504bc3c1a517580b9782469ca827ba63c26c97b5468ac68a41344b199a22dc312acbd4888108b2182d5c810ab824d1c6245a329bd3b295c64d13e48b9d5a34b0e6aaac6c908c84ea042c66314950b208a1616b00a462ed134c324e690538ee533750c515e34485c8c19991108880023ac35229b891a0b19001520835be4d2c4db3a9bacd5c45165c834d0904006253c432aba55224a2cc2b319111ab80929880a5043359401622d5329e35bc4bd9d4e4b8e259a44bde1d00f352aaeea29228ccc644472a024b1074f160cd840a4c14f61235708b2e9663727486290a8d72c63db3d4d4e0000222199991113b438c2e230a849219902091d88503ad44e35b5c3e52cc5ad4d3b259952084400284200245199a52dc3cb3bb9111b20a30ab4dd2c810b24043d912623c982983c9b0d4ae2450ab5e0e54c5d93d61c5540b6d10e944446aca68292330c92042c6e60e552b84980f2b010b42c96ed4b1362972d5651466f73421080089488800025282000242001a4200019849a48667765774544111365365021638927cb40a1a70601a784635298cb52843b9aa925354cbb3ca0226b26168000119844451552189cd261cc82c5ac7028958828518de62962a50d9d14e41daed46608c85ac9511110000355344388927654a626149071502a4b02a03b7894658a73597389938b1ba49a12444000129282000242001a41001a420002175b98b759a8c33332222111100087460853543462b310a24021ca186c9a75b7cba65896ab98797cbc1a4120800c4b2bc4bd4d31111ac1a222088ab3010c19bc81524120da80a82582dcb51c3b54c5e52bdcb3b61de4e0ad0b2eef105246ca68828d22caac042f26950574169810f881160d22b4778a38c5746394ee526933c232ac53ccc9111b22188ab3d33bb5281089a1c49052100c63862cdcb65bd21c3b5c0d52b65c2949cdd108ced670f144446c888aaa222cf2c70042268e144b084aa156381578d57268f0f72d1875378b05279344244001a41001944004142004214000a11000a10800914004112004110804514a25229155b2989d549190cccc4440861da816cd1ecc06544d432c91a25ee9cb22ea091aa65531f18e806334475548669289a24377102149856b9b009770835a346ca2c68b1321ac9b85c41732a35b940268a2dae8624ccc8884440011d721a950d048dc60c102988655f18dea6d619ee6962e4b25825849249214000a12000a11000a10800a15110d7727946646a50ace82228acf8a804368e1273508e21062716170ae4d7394c594b24cb5929476f48d5032ab4c438889a9c3ba11122b5500941a3050d3dbc92812e0563adcb3c1a3659cc4a5420ae59e4cd0848002844002842002659dea24cccc8d09c4455a5519118086d61e28d2418411e6442ecd0996298b2ea4b2cea164f11d6a7042200142100122d0ce72f344448b086626a2caeeb37404308c8124b50474ac0c19566a38f2970f1923738e75857096744210800896a9778b454445775113583562238a021189692423701470b0a74cb53b6a81965ba83ac29374c9b86a012490dcc5c8b4500002221999911342b4ba940aa0b861a0190239339d1b562d8c4c35d0a2dcb454d65d4d00b0eacc72662630c888444cb4e024b0f092074908581646c160c2b4f2a3317836ea72ed356d2832bcabc40889a9a2221112b4a80921b9b5e0e40201349302452bdcc1d64c2e5b53de38d1dd4a0987771300000868a6a4450f390c246828e2c0b08ca4c0416f4114326af2958674f12b2f774b2c342a249bd9991a1322a888a42e550108b2c3849c8352db609a051a142bce5c53496459cb955bc4d0d1288cb044469068aa2228d34a04226e6e1654b44b2162c81909712ad4ed907733718e546f32c20a00720a006a12000a11000a10800914006912006910806c1ab9879a8bc0000444222211118636587993504241273101243ca768ba5856b746b985a9ab40bc29c10a00050880050840048a00208900208840218bc2b3354c19991a93088a2bd22ba64810aba5041a53589b0550e304a94be5c23e44945ca9a3165dcbd10905002c4a490a000509000508800508400509002d4aac51cdc991b12a0a230bbb5b344010d1a4841b5425829b9aa05a3163da8cbd4610dce54a9362e3cf084400284200246659a25e0914915c4d44d58e6d808550dd2a6302dc2e62e81f1d465a0dab2c4d7298c99312ea58421001134f4acaa28e28666644ceb4a88024492d01537066960c586172e2b370ad50f82f64ce3889152833c9c2c188a34a1991b2932c40de560091a3aa040c489e482d6585bb4c23d29354e1355b9b8da654f0850002844002842002450010448010442010c61215d1a9dcc88d5859105156ec0851964c21c8ada6c1d1f2c25470da2e2a471612aa0b0cda65822100112914400189492492492488003484003482003327750e6f156444422220000888f0b2ce6c6a4202a4182a8858140ed912757152f68d3570f3144369940242001a410019186a8a99775245241113663a502153430979b86170696107a6b28594523ac728ac45347bc4cb96120800c4cdae2951480002220888999acc343e12293020a58b3981830d0ac5614bdcd59bdac54c4825591cd0cab2e7064446ad2ee28b08ad14042a6281454124f36a118f56ea2906d34c69712374c84d9678f342c234bc319999112a0a48cbb2e4b810a2bb0419515e2581cd5839d8a42d30acd40e4a4354161abd4f0aeb530f06666444a828c32cea928042ea8c1065858c80e7374166c36b34f0f15228d17950586b373c2ab4d235a3b9d11188b22aa4943a010ab19863e59380bac2885dd24c15631cb425e44e53594b9d4cf115126d88d48c4c66462228aa8eb4eb360428d0612ce076e2b18a361508a52cf96e5536a58693514f7914c2aac9cdd31999112a20a0bb453cbe33010da3404996124233a838552b0d9d3c0d4e58bc65cd9942aa35211114d4988cea444a2226868d46f2d7604226ea10e5853637301211708eb58d72c874b95298784ecb67482492c355bd4bc1991b292a22208b3cc65d0108ab2841e22d9a1e300825234953ae439450c93dc49cbddbe520d2b4ae746466a50888822ad120422f06c1278918940c6360c8b6512f584b36354b12eb76e92832a4b2c43bb99111a0a30d2c4d20108d9a984be11502403b5c43daa4e52dc6348b4a2d6349d5cc0e6f2d0c88c4c66468aa2290f2d40428cb0212d706b6b46020946858ed34b152e553196e576af303caab433a341a111e2a88a314b5010a9a5a04c1595028840ae5c21c3b5d4b0cd9bd63cb951d4cc082801e44201e82801a44201a8626a31596cdd5d08890cc4d85965b0dc085651021c8cb28dc295a81ee862f254661a8618ef26c9152e690221008129110806094ad6df1a6a0c88915dd0cc4d4595e58c085592020a4dcb0f1ec1ac225465d92b29a54520eb2e8a252ae8848200328801122b37152b06666444422200108ed0ac0ca868043626480567514eb22eb56d74f31265156212024400194400611447a976a59892224573513502114836a69202cb0a4914c0b583761bac6578b3a3528943890120800ca200409200308840310c2adb33bbbb211120889b1a8108a49a483919540852b502dadce45455a3659cc1a95e264c8091000651001049001048201085125d965959988890444d4d40845e0d241ac8a0c4291e9c2d6a4da2f1f2962ae4c92e52324049249254ab532eeec46c468888b10ad71354042a63032f781480cb3180968a546d2c7178e4d2e374e5666994035ba55c1111ab9a0a30b52b2d4010b9ca4841603922c031a65a53dc28b51b8acb5d4d93a9d4cb0cacf2e6646c4c228b08b4cb60430628e0e756d63407072172a4d16f50a848b52e98575299244b2abb1111ab188a3b23acb2010aa1c50593d510843c8a861bdc9d32c325cc5ce2612c1a5c9154b2b6cc4446b06222888cb28a8c043470f0124f7042940821578c73970a8d66f56ad2ee4671334429ba1c212212a888b4b19cbb5d1d0108b5ca842482b0d6584e51a3b45142e23d13d9c36139dd3ce0ed4b104448ae82226c6caa66f3204226f2810500e4336d172156d4af08a7749934ca6c594997302aab33e4ba12312999988bb45d3cc3a0108c52284a58299b5a80b5d63c4d65b1640c9254e3c14d9d50044201a251108078955577799862362344441156cb891a021683a3798c00540c57147bab96c61a8b92ab9365278a34c9c10500390500349200349040350c332ba22122930889b9a8108bc9b40425e348a8323854d4c2a91bd4155c9b95a5bc43044201025a15a6ae11091898cccc455ede2512a808459d54212cd8cd015c68129c9a7226284b1e2e558b2eea6804828014252643a579a22276466333515a4899857aba802145710929c6c23a60560bb3a8394741b58c1b47ca8269c753aa10840284bc9b41b1332122199bc2ac3ccb0109ba0a88325a4e1d02cd02839459d15bd3454c5c61235abcb168e8ce72ca4c8848666230af306d1500422d0aa0ed38974740e3410924e774b96c2e508b934536794011080409b234a2bb5515441431321263a8664cc08713692075a049c34b0254ba6738a198a71695278ba59b63a011220000946080005080065080006520a00009490900004a491100004a4a0800090800690400690800085d2e62dd26a30cccc888844440021d581d0914d8496c4288c05728a31a69d2def299225aae61e4f2f06904820031276b134731600008884444222b0ece326aa6c0c4804028c253756b96f47130f7468f152b9291785382b5acdd3648000222199991132c38b932428b81e2099024120850345abd64ae53db4c45cb4d65d1cf092ab14f3384446c88622acf4cef34a042c68712578804300e02b368d96f4870e2d1754b38d0a56757443b3aacb2523a419661aa288db2394c010a1c084c5e6402d058e2a32955bcc1e21b9534ddd3b5319cad109282000242001a41001a420002150280002669e72d6b15eccccc888844400118014e11cd448d0493004a249b2256e9d66f1a9e229a5eeae06684938866673572672445511021394830a75b4a05106198b42b749a3c1295bc82673a9ba88e120800c4d4b2a3c44c9991a1322a888a4281089c1b849c5b02bb40d01dca612dd33c524e3123d65bd62cb0d0ecb527366846e8ca8a222e8ca0428cf7012720d4a318394146e56d34908f8a477256e7178b3024919ae0e24e49c8d91116955859f28e40858d162cb011d5405a022b11866cd1e1f24aac6ea5f24acd6e8857433769222954554a6113439021465a8782ba502015310b35b9467a4768b9ac397862998a941e5e1a190da14889511044d9d808454d4e6830881d02a06d310ee1d9669ae4c5ee269cad52a507843a5558622254333761494b6487021c85130a26b39269059c0c54a1387b9b48ac71746ba859b9c1244400012941000121000d210000cd5449bb5c432ba11120889b2b281089d244b811560a8558645bb62c9bda2cd9b23e542c99625ccd0cb3114e64e48b082226aeacc04226c8536580122112f506ceb6ed4938e86b7314d86b6979243c3a33449b4291129a2089b3c0108ab1acd061121a0530d8601da3c4ad3424d3dc38b95acd4a1075072aacca8cc6866222a8a90774042334ec4ed38780360a16d40a851738e9504f937144936f13824924acead866693044478eaf2888222d6e8042d2ea14508e56982062780d970a934f18d356b4ed717307354832d4adb5cc00001999111088aba38d1832a30191b90c20095a52e5bd34c3cac5d454b4c1dc14b114f152e92aacc64446888222b5004226ce610c48518960c36e16b5298d4b13873956eaf2a7753039b9cb32a221331919a2a888a3a810a2d5c04b561c828db0b025215bad44941bce3cd5c1e5ac4c091000690400651001850801885ea5e259995132cb0cccd1544450086e99cd9f150e41441840d010a5d62ae72caa0a25ef229a26024800c1352f7893750444422220000a90f6a6cb52e926c42821810264a0750ac94ef16d348cf6b125970f3412200609589ba4334734442225616631374502135c689a4022b86a0830b6b3c17459819a7c579ab8275699a12492492486e62e45a280001110cccc889a15a5d4a05945c30d00c811c8df29dab16c6261ae8516e5a2a532e8e8059c586890000453333222874b142957a6160a353201b2360a08457a975498647b8a9986b7394195ed5e20444d4d11108895a640494d9da2465010b0248312d15eae18f1ad4ea29ee5c68e2a50658679573323626444111a565a02113a87073bc644b031340b8a29584526a972a598789c9ab961a15124deccc8d0991544452172a808458d5c24e41a96db061028d0a15e72e29a4b22ce5d2ade268689446582223483455111469a5021136770b2a5a2590b1340c84b8956a76c83b99b8c74a379961a1951e6a70cc8d0991544452551ee00844edcc20e69ad7180680e5930965e2a8921aca1eaf1ef1678567b3599442462711135569a3868402114637084907b14b705b4b562ca5392a6872839ca3caa8c9c16568de9e19dd1890cc4d85948dee2a0085a571321c8254e11402e2c186e9f25165a06ccab2a6d20e805a3ca56b2222344111135366ba5b4087c5687072644214290501a1389ca5b463a749986389cb199c159619d12de3051858cccc9495ae1e1d300489aa66af00d8cdc150b2401c632ad45892062ea5e56d29690492c42b33a3da2123129999888b4d3d4a010b3a4a842182e18e400c31cb492bdd43dd61565a4d135bc50137914d2f0e0000444888666cad4e2a6708a502e08258856060434d78b530f14d2b2cf5736e92c12400609789bcbb811114340000538a65265871949261024c01a425b7a856a73783a3a965493cb309009100304b4b1a424aa92b95399988a1cc0108c3b3ab02de501d5828a5a3e11cc55c54e13a0c965c1c80905002c4a48480162532b5c4acc41889a2221113a8bab5db80921e3d04c08b2590514205d3e2c1b29b654d3e4adb499cdcf136f64f2c444222aa6886ec696f00ab394cc105836a308842d50f40526c612e2696f4b3747243a9b2b1b333a21989b8aad34c2c0109ba9221035249c5385842838b4d5c4dd0d9629cba545ca0cf1506228cc8466652ab028c802468cf2a1038c2680b1606ae5794f1250c954f36f5294b204b3c2b9988a34a1111b2ab58ba324c0091264550389c8925c82c81c362c5bdbe255e3b41ad22d4d08a2000c4a4924939bd43532223131991a2a888a3e55e4b810a31c04b5a9c5a8980a8251a613b5cc3954da93c54e4365cad30eaab5368c8c650472ae22e84ec8042b0c6216d744cea1430a146e9139692515938e9679487393043acb3a423131991a2888a442d20108b1d383b659de2980b0441a51434bac92a5b94ad54ddd4cc0f5134d2b688c4c66668a2228ef36a500422cf0612d78640a0c2c7778944eb712e9358a51538950af403d4d19bb21c422aab8b18a1b515a48109ba4281432ade34e0603d420943b18c95e0e54a35bacdd4e0b4b6d52692cc8aaa626828eb0e6f5204232e8c50d18a167218172f68e4ad75126542847597914f13c2a54b23499999111088a2a32c6659843ca9538398e1518990280d125c2b3d4b245c8cdc2434db2ce13176b4f08e4446cb26888222b4a8f6d2a0422d4660e5492568c1433616caf138b188cf570f8718a6d948249d1e91a6e1558991090ccc4455d2ab2c0847194c25a2d28cec24668294a1db2e5e630991e1616acf2807b8ca743644333525566111422b4021179853a032550c60917c6b49a8b73c29ab98b4ca8768962a24dd2a91090cc8c4454a5d14c1966d0860191f0ec04c256c6a559e8a259c9a114dcaec62488a91594a2444233311125235c4076953286064303bc14805b8a2a79564b917a879a72bb5192124a6d72f2584445514ccc8899e99ee2616810b1469c205cd6cc8048f0285a92561d1a60d22eb1a55ae0e886573a3424499831351566576a80213867240a49b973804ba06b51897ac253125ba37cb8c6921a5d291c88da0d1105955ea5940851a048c24ab22d142a9417061da4da6dd22e71f08ce16409574ba893323525444111648b763a60219357650a3805b41501cb398a976248ac26c7a9738b649a19591625dcc8d999110445595e664dc0844e1ca024eb191240c4d031f1aad6ad64ad722acb226a68a0100712b0100004a2140001291220001120009108009120002146080005080065080006524140001292444000424001422001421001424000529282000242001a41001a4200021578562c73861333222111000654b98a43012541a043037a171267b5c98a5c9ba76898b6208632c9c0a2120800c4bbbb2c99b4419abab208a2b4010a9249903d00db989bd8501ada41534b4ac55b4de4223b4e5a4cd18e98c4aeac000888444222cb14772d40616a824207029046e46d178b2f4b9356ed08d230a9412253c211000a1080091879b68b34333355511477a92547802112a035a576165907809930ac9248b66472b8b63a14493c584aa210840044a44400012941000121000d210000cab1abc3163911088800199b2a5cc50a1500aa048991b20391b3dae44d2e4dd33c45b8432d14e1cd0cab2f512888ae226ac6ac4042a4260846e0368b116094f2b0ed7526d572f158e868d9530d242bac33b41b31aa9a0c21ba9010a1188365a94d6058d485b01d42b4ba399244a53aa3ac5cd64a09222000094941000121000d20800d2100010c44333619bd49a288aca31a1a009195c3860b5ca8418434d4b1d25e13aa12cd3e5e0a5abb0d2d44e090400625555199e120e0d945105da08085094e8c1d6d18d41c1a41d46e0a9d260726ac6628d31ae6b25075874939342235684945656750214182a2608741a800cabc0959673b186b35a947b69372cb3c981cdd4d9a16d198ccd14451c8e5c085492018acdc144185a6a18d329e6e15d289644d2af29e6632684989873ab52236445556767b9a30217146825a4085b0703859c06b94ac1371693ab872c4a283699c12485000284400284200265248800348200322d2d1514668f2a88accb2e646a0252314818c30e80c66ad0006b8f744924a2f344f37898c9170773824100189673955948744466525323701271310480635a8703b457a572a6982a1b9823a469946ba8b5922190da954d21dda5a0cc45508084caa2dd4028dc51442693152709e8ee618af2f1cd51a62a6e5842200142100122ce9272ab0ea4a848666cce76042c2820b50966700eac80f4ae4d35055303646c9530f36b3752c2108008974cab8a5872221110004554ab73694a823215160091325c03734b6a87956947ab64508c2b198c9a142254c99bb43b93a12c3308a2b4bc010e1d1dbb004d300a18a4dcaa15ab45613dc2e0e3d2c614d1ad0106c6cb348884e6468cc2290e0428b4a20f346e0d6122ec9268530b9565076f9712f0554ad242488800084800284200284800085282000242001a4200019587562c83761333222111000654b96a0431c2541a043093218168b5c97a5c9ba8677b687352a9a09e1ddd598e6a20cd9d95045195408588ca4e81ec2c5e45cd829d924b0ead6ae2511721216aee525842100112d0932d0af4aee8886662cb24f4042c46a0f809266368029354eb504ed7923450d6af0c8b3907734244400012707512caecb64ce466888230cb0d20422b460f966949606e2e17064f8ad356d250b58f38292d94914041c21b5d22ab3199a208abc101089232834d1b826058cdac1adbc1354bc14a51c0bd2bcbe49092492485000284800284400284200285442a4cbdbc339b188a2aab3912b8108924015480c845ae1cc522b56239dcbde5319ad30e233e51dad00eeecaa6d066aeac8228ad44042a4900680f238e032eb76e6b53046c8d65153367486d5157328212000a11000a1080099555a6336233256747467447021618183405b0ab539380a052a79c472c1ab7ba86943295b949410880050840048b42bdb53d2222c1998b2bc9923010894a8218421ba458c584d1add4933c396342d0ce362ca561cd0842002259de21a115115c44d58d5a8a99408608c650c1f0411e02a1211d6a6c99cdac966a6eb0dd66eb266839346675855556964417682a824711021623305809441830ba6c3546294871a8ba97cc75a9ba5bcbaa2155529e210da259d8cc896046925da54048924c2441e8df140a2e8e959ec6922f119e5ecb1871ad6cd690a4184ca18733344222111562cb9b78550691a5a03274327350152078059b6ca877489bc6134648ca9b2a6123894cc7788115656446736948cc259012a233b10701420a7395c8846cb4a325968b7a649aa715b5b9a210840044c2abbc0d08889100022a3e5c9b4ad204189013023a9ac9840a4b65c52bd593095b0c514a3c90aca6d4f2688e8d02662ece4d4e804224a6b290100694b219696837054e72f8d13559714d8b37303bdccc2629d9b1252d328b3d292a99b1ba200948b4460d802d3c51b824a0338c962e515c34d1e5bde241a2d604420022522880031292492492674c26b1711112223334456a53750a9ca801302433824b462071b5b9a76c8657a949815bc821c59b8a21a21dd9e088d5cd5d151592808544ca0ac2ac0ea2659c2c1d46521b0db2906572d11cae8e7250467688552532a35744954677021513180bca7970a840959342876ba524c969643ab6a2b838b96296ad9d9088844510cd5a6d88261294c085c48d0940dc11a8166e9b21e52ae1a5c4dd584a0d6586a7567a222211145533467bcb0896a4302431585210310272048b7a6956987a354b18a1b69c398126599e8e4cccd5a145515a16ca8c08649d9cec0310625d01a690d6328906d94aaf05cf2a256232e788755474864455511336825a39690211267042953b19084908a4563a2b98cba73b59617387a47369c162d5e0dcccc895111a19d69f245808606500cb0b11042ce02a8edae95e461e9ae15db2658a8d526784eaaf28cd46c48a4a666ccf71298e22042c28a0958af0620ad014e6ad64e93905913745275692f1477443c3d2c4b22a999a330a3bcd1010c122982de1a3b0828984b025314de438c9455342c1cd35c90f26e690932c88c6622ad0e504eccb6804224a749146162c129081208d0eb74e5751966f42b726b92b9482488b57a975333224555686927b166130215194032028356c8a83a09b618974ba76cbacb957ac234476a41d1625f3200ccc888001128981e05af29d4c4c989042484d729c12d699e25926e2416ce12a416604a2165519a6991d55444d8d90e9c926408589e01ced6c06721a042a95b289d26d0ab2cd4decd62927228887445768655444113368b2990211265705394ab19086908a46a23598ba2734cb1347a57c9921d56e519a9d891494ccd99de12444085850d412b16ccc415a01dd58a1d26b0b226ea62b24a28f268458c95abaaa77bbb668311144292357359701265230a1b74b2c0668904a09574c8c9685378cab613874239ac1241400a12919cbaab32b4551b22a2b22243c8dd1810a8c394265604d0281bb381ac4d8e33d90cd94e54231459d251084201425d0da0d899090cde1d6229a4084c51541a311e4e422681501c668ecadd8692e8e09edaad640398455945653634417682b927110214276305ba37b41051c0a507a89b4623ab8698a4385797c981a8dd4da0c91e6e20d5d548912e64085d904c1172482118c641a95ea12e4ad5c6a31ed58aeae6a6881aba1844443332211657686bbcc0791a953045232b24301c04806978a25687a1bc127a4639c59a11220000946080005080065080006524140001292120000949222000094941000121000d20800d2100010a223432d5299982cba1bb0b9b9009c252d9485b16250cb11231b852de43ac830c58be4dade424c4e090400625655199e120ecd945105da8808508ce4e016d1a941c1a415c6e0a9d2686e5605e0e931ee2b2505885699343373655644116752021628783b05b41a8010940456c7529a872963bcaacb3a37948981cdd4d9a151198ccd14451c8e5008549a018acdc144186a6e18d329e6e15d289644d2b2eae662a689797385456548333646115496250214281086b37c630a1c30a305ba9284748925bacc6b87ac9ab9c1ea9ce5555931194e4d1861188e4adc0850aa2972cdc00e961432c150a1da469ac4e711da606cdf22a886576a444852942663338596379a880215141043b6933805470cc482a967185928ab72a57b6bc9acba01244400012b0cb66e688e6ecaa3290706b0c404264c20f92b31340c740988f1784c33464314f6d578a8f7699382ac233521b31aa9a089b938108931c03582cc23ab0c04329bd954e239d124cd8d52dcbe470f10e72b6cca8c68622a8a8e52a042852260d967002d1500d2d8b74e499094e4b8774f66f5392c2495569dd1921a5b12094ccc45a4a0dc40872d12808d4dcc295055c1c1a4aa1f2ca31a6da3066a6e12ea886b8577344386a2a35571414932202189b65ca045207ab40a79b74b193658132a9813b86586c798162e0d1124d891894ccdd9e268084c514411f161ce9811e82018969e4aa2458af24ea5b2a6e50577943396a228455466914561a02143598b20652c6a073037c74785619a1b4a8cb9c573b8ab961212000094911000049c1d44b2bb2d933919a2208c32c348108abd03e59a52581b8985c193e2b4d5b4942d63ce0a496524500e6f08d152aacc6668822aee404224cca0d346809210270b06b70e4d52f85368762951736f24250400048400348400032d6b0f06886cc86772ad04492024cf26f462161004a8490d8a92346caf2b9630f595362b2f2433322c19a4b99ac2a38aa5010a11bc149d5c300b1db04b028e15ca4242b8cc65d564bc510eb0a8ed36c88aaa6662d05492042e486c0852b067356021740d571298f0344f2ac2eeb92792c249248e59252996c955dc4518d8cddd48e220086a5d015e1c8614320502d01a6c96b20da6eb328dad6ad32e290468987955556411376827a69502112633057b48150a7705ab56842c98296a4a8c91334b93b940d9910de1de15944519a48a1eaa80844d50c2080a46a18292ed29ae5e0f166d5d65ec611a56b260469778585556711364642a24670211253385087b17c9007aa5062ab849349a6b8c5b73ca9349622925ee1e9488910444cd698a4d60418eeb19c0b05084c900d01601966e2962a5d1adf065d6e5467049a49533a51136455567647a9b66280125238301764956c0378c0806b74a829a92bcb1a549173879e15ed1da0d28dcd94910a1a25e159a4c048856528c2945182cc0db2cca5c6152a31ead71e6a6f322e7854ca747a5319256448a1158333352257601247b690311863a8042038b0b5726ca9cb876bc4a9ca996ba41144001894924a919f1594cd9551124e6271ad0889d1c0865d0696010a0de80430c0d644d972e32de61965a2acb2ecde9044895586655224337673236a702191461852020c374509a95368b79a73a984b76a38ac84cb9419aa51d1d511598cc55ca50e2a8085c985410818e4e9ac6c1da1631d26aea08c65d6122f24e2585788686a2263554437375969aa0218153402345274a08980ab037c56b1971b4a67bc58c96ac9628d57222671d91d8dd5d98a511aea80854904e2e629026c20296725da8905b0ace04d5add5f050e704ab0ece86668e64aacc8e9144828620436350d2740a0cc6b40b876683304f758572f792d1197531382aa4b3549b31aa9a089944b810892c218313ade23830c0401c5a54be3d14db8ccb55624609616a590ce5d119544de1e1498aa90085e9a4e500d720ea00070ec1e09585260a9edad1e4af31aa705799676a466455331472689021725154062053939a019b7648a56b7ca823ba738a49388c12cc221dd1b9c35208da91342b8db9aa1810d1634c9903650c808258245bc2b629bc4d2b1e53a5c65a510aa8892d0666cb082f0e44cee2a042846347264ea08e06149161172c38eb0d354f379154d724244500024420024514400189492490a00050900050880050840050abab4678958333236246775556488a902161403854ab730b551c03856724819c2c69ab29c47a9b3caac7a60de9a10d15489659a0626cd19c0845cc80b2da21582ce8115226f19cc6865e922a71690b1d6726042400142200142100132a890d2ee6c646848cccaaf526a042c322072e996d008ea814e944b37055063658b4c70f47337134211000a10800915a9b15bb7133322211145482745086ca590327249130ab5203714a6875b96c8469c7138b32a94a9c10840044a44a5ac3c9b2ab22189b3bb2511ab010c14882d3a159b5483a8645b38a4ad60e11c59be254a5c4e55009199c4b35c63e293a91a222d2c4a53d0810d8b1b3a5054a029dd20646289433dc92cbe095c4b3cbd1e252120f4b36f162220008844b6d486c45482a62c60988e024086e0b8d752f0d512f964a30b530b283ca503cb2b0888002a3112a4629c59534898b1850b0119603382e4a43dd23c2cd613a4254aa4b09242400142200142100133568e6ed330aaacc6e62308884956042e5120d127602b8128c2eb4b744d0f8556629874d06af33893c211000a1080091767a359583255244333669602131841059b4ba380756540929a81b769a286b3a85247ac79010840044c99a32abc31561c98a20bbd16010cb432813a9952401ab9a028bcc5d58d4e343d241934e5a4a0ecaf4a8c93124884aa66623670ec20432cea80870af6741282613054f96d2570d42b5178e59587382490a0005090005084004ca491000690800645266199de169495591184e04d80859e0ed5f102c2965e5019698688d22470caeab22cd4b1f2e66048400312cef2ab2708888cca4a646e024a26c20900cea96e66f4a14e54d3054373175093694d0791c199a2ab3cb8b32c2d4911a88091a4b2034040c95981532cdadb8d32453c5d3e462c21bcdc8084800284200245d669195a6089911204c4e29c084558d64b2d1c012a59f026a24e9ec628d6d0b20c92d9a2e4842100112b0928b0ce6cee8886662ac4ea04224b0c0e5897272e1421674d512eb9734508c34a8d7107928254c8bb5689676274243331168a9c50216583407a04ca317c01cb396b2895a727469598a789ba3b9c0cd111656259d58ce9045894084495cd816c0d2a9cc059225a24971ede8ae24692e225e30492490a00050900050880050840050abac3c4cd631191a2232ab5bd33010a8c384d8432432ca8a40523160c9963d1d9d25e3bc9519a5ce084800284400284200265e4a8a42cc00088ccd119899456229d2440ec94e8501184d8215c95aae610b21e5ec98271e4842200142100122caac732ee484c666aaec702042a2c880936d06f0a0b21514e4c31255978774e93649950720210800895879863631315444a7769aa520126257403c498429707c0b67a195281a86b363a9831c55b49415569a61d9208c95111c5ede6906840862a4cda2d1410415c542c15caa718a9e0db251a0e4aece670a36844b7a5555664243233915888a5701221796059b644850b37c40871a8213c9ac637baab6c9978a01a0e956ab1111199494c8dc6dd9d29e004944e6412f18d500e8e2d429c85aa09e0671e31271eda26e8022100112924924952baa341e5191a92a22333d5db3810c09c81db2ba24839b1a05239530c10acc62cd6434615bce5ce14ab12e746e6acd32828b44042e48c806c0d1302ae2b2152a34570e51477786c86acf0931c49bc232ab331998a8a391a48108944c032d9d82b832352ce3a12894a53d1ce4253b59c63c8110aa8ced446a46ae88aee8c042a306314ec178e11480b334a5692c52f728c756c6570791203d50bb32911088aa299b4c530423d2a18129894a8d81d82be354c39a4534b8d94c0b14cb1c90aa52575666ec6ec4eccae985110082a8427569011920b70e0780ed5386c3295724a34cad8265302aaa5b9b199912b423b515349a010b8a408195944c482dba05ab5620bcb3d5bb1cc56121ac64b0aee866704528aac2d6e8aced028042712334574a40c9606079808eb3156c9035974a7852b3153024d0c8e666caaaa8d2eee284450ca2042913460a412e4f8ac636074913837568d1934a8f84d36753419c52ac33aab99ba0b1214810893a1b02a01ce249a8d032b94d5c4da44630bdd2c435c50ecc8aaf2e46c473282cec900432a86a35016115214a39366c4e97056ce74990e8506b7182bc264bdc1991a123332accd51a18b3810a8dd401cb25631845ad81cbac8962438962a33c3954d5b500cad2f066c9446acb229772884ceef140433146a0680a4e2f6c774e0f235718518cb369428658b915402451000625249249248ee8cb06714a646c4eaaa22c9750042a9060752f20b82e62e1526c569152e56c938318cb70d75973c2410018959546678483836514417620211253393a05b46a507069081b82a7498c9b4b83a7a5bb7c8e15996528e24c8d8951119d960085854dc0f295126d81c42e0d8a569e2caa0c66e1266f29f248667437584555567314a1928950211239305806ab4a60a6b8849472cb192784ba5937c7bb9394221998dce1d0dd1551845094dc08449ea629415ac162841a26d2a48f2d4f0932dc64d92de7250787a3484565443335661156a4202152791046b37a6c0b18308359824abc9ba285c964ac379c960dcd9e21952519120cc685655e08880859e2d01248caa80f14c126c571a2e9f05eda6a16718ae9e704446983835323624555768937a6a02151b4103bca705a9487058462ab7928631c29c6a39cb4799a1512c62a604ccc888445114a19ccc19ee97240ca49904c90140e0529961ee5daeb21646d92e6b26878759489336946556136765b2248a0213248104ba52b3ac70703876915a4bc169c8a39b5bc5ac79c1252cb1508c96f24884aa6662366f4c20432d0aa0860b06639282900e4f974d256ed54b2f971974f938231cbcaaab3a232c19a0c0b41201089219bd2c59864d0282cb3c395658cb143de21d35e54c90b2b068e9264884aa666cd71404262c8e208c0b90756a8ce12551237134e557078ead56d1c3b2bd2354492212a99988dcb40108b3aaa021c2bd9c02d0844953a4b415cb54e09bd5d61c809250950a6aef2c6c4e84866622d134ca0426b0880f2095662d4e36a12c5912af6588d7591270f95793819a222d2c533ac99b20c312810a129b882d81b623980ca5d34512dbe3d14454b5d464bc609e45d4e24a140000444cc895ea11b169eec101884d0f04885021719e2ea5aa2e54d965e6de486664a83395533965791520211293748a30b6c08631670b5b72a1484a7b84958c97841dde55191a191155644c588a1408448d24e90215e4d41d0162db2ea604a5a28eeb21ade8e40544b08c9802221110004458723670a51b932191640234953284a6587b976bac51064b98a901246670c90ad6aaaee88844ce3832f054ec024832b40b80f29566047370acf139743790c48ad4e779347442aac1b31b3a3a9b9b0b4148a20109942a3d25d281a02b48602b0c4d38c95d1cd41c35de44812a4ccca4e6e8f0c7064490f354c30083626a8a0e74d274e1642c135237188eb316658f64cb9530319b23aaa4442d4a3a191d4893c2c80918b53a345048a049a92b801e095cd4de3a65d465c5ab4c1492d2ab706ac6f2930acb056c4c6e68234e042a48e207788c1060b433774b90e87255178e9587192c2f9502492228001224001221001329244001a41001944004142004214000a11000a1080091400411200411080410c00410a004144001942001f19ca844933811332211004567a983202541085303541513476ba98c26b790ba627869b42710940a10024a100210a00050880050840048a0020890020884020860020850020a1000eca222aac43341bb2c231010a9099db3a2bd04204ab0423510bcdc91d39bcd8d533c9cd5c61288b4e770cc64acf16d249530e8668aa042d22e656a1500876780c166c94a430f8b514f962a984f39134c112000910800915558a33389237466ba267644463869a02158110b740b64053b345593a8279b69a7846a2197ca28793ca408840044a444201043001042801051000685099e009118611b8020a4b9c0a2134a852b94dbb2023194135b51a5ac18d3a54043ca80ce138dd64e0910006510010490010482010851dcd198c96164e5d8084d06142a602ce01d9daaa5d9c4b10d6c952244ec969171e102210082180082140083266688af4ef048c6cacc4c8b00246a242e17133406a7080168cb4531096ec36f538ec975392411080410c00410a00419a756874494653836263394560218217142b53004a88a04703679a5b32b498b51a3b569ac9921268455a333976739a1b472b2515948a5698402172633b9a04b9c030856c307286914a187acb5ac4195c78cbac1921a954e4c9528e109199215e5da0084e450541ed80e25416cda55289e2c9a2a4de8ac632ddf2a705367a5c9444423591782b78748539620211863b4093b0943a05a4c9478a62513c87572c1b6ba6ab6a0119cba22aab436451d24a88a39444e1e58bb50092934408180a431a81d233dd23d94e5c394e53cd98d4dadb4d706c6f0a8e932ae850aacf24c3103556ec042a2706939014b006817133962e54c56ec8b44d6af493947442445000244200245144001893554473996b68b2784158925a7a71a3540218367b2c7044705903946c485b9231aabc8a781cbab26596ca8159a21ce6ac4d510a595054a0cce50049a9d5cc26050ad800d219ab2468aed0e91ee562e05e56b27022100112aaa75088d2f04b2c928c4e6e6ea90043262e20d6a14c60a96a735728e50d2d58e563509457190738201c21602345553cc0a45241709b3a3a718795260c34ac78a968298658c537210461a4bacb3017b51b6a421159d50e4c8ddd9649e1a4e0618085610d04e81c2da6d4058eae60a95225ed9c9296ce867250 []
private def s1 : State := ⟨[3073,802,225,31],(readVec13 [0x428212108884241820a10486103041810a205082821240910484241114089044422110c0850424c086023009802a085022809402,0xa8052028921090448124031108844412203090844421210505082441120850308144091420a0850224412109044482221108882,0x2901440a104a02481220640310184]),(selectMasks 0x37effdc3fffdfe730980 initialPairs)⟩
private def t1 := readTree 367 0x100358080018040084510a0001090021146080004880044840045080004480044440044880004480024440024480004440096520a00020900211491100010900050880050840050900010880118a41400241200250400048400348200348400048200473208000888004884004882005108000848004844004842005088001048003044003048000908004904005028001e58d9555110d8c0844d881c2155c0d21254d0da8af245e064a1e9aeeb24a05d669d2a18697854a8a533337465451117486a02182203a0695139017bc383574c6ab894c72b8569a476b5c9abca210840044c9c39daab52a331a19888aa2a3913453810a9483151c38d302c0e04982e24b5bc25e1cbd33dc125265d5e55091100011080108a81400041400241200250400048400348200348400048200482a0900020880108aad3599bb222414a43aa88881089ab2062d58c228049a5a044d311e3d6313cc1c94535be663ccc0888ca6672a5064eeac042a86206f6f0cb2280e09280430d356f65318cb4c534eb195714281400041400241200250400042b2b0c746882228e72e704440250cac02e163058a05469468f8774d12b4ed139793496f728b2820c00120a001209001195567469568375322265401251314b80082075642baa9478b14a939ac387c3a976839b8a2699d651920cccc889c54665152e95008658da0c8096c320e69c100c71eea5a146292f1a8562dddd3288491100010900050840050900010a50400048400348400032a0500004a590a9758ba8733332222111004617aa432826c132040514380786b95ac6c598ab7596bc70729c09c111218ccd589cca619408591440e961eda45010c2b0086616adeca1e55a8a720de6ad228888003882003880803428006424006421006828001822001488006484006a2886cccaaa66e0426490340a0c8f2c8a8a0c739752502e56f43322506ef50b12fc44abdac63e0000199911088abd250bd4aa0161b1081a09920422e4d5c3b3c5cb1b5ad3c034cb14d084200225ccd1956618a154d1d0584dcd8a1c084e504166d2806d0d69432e0da8a1d259e0ab1cb261972f2ae78488800025282000242001a420001950280002524854b245d4319999111088803a8b552399412e0990380b9c0342dca562e24c55b24ade334e04c08890c666ac4ee512ca04308c620ea72f6d2280e15404330b56f94570ad2b390e7490c22bc5b9a9b3514cba208aa810ab321849824c0c53028db265493a4589562cc6395d4d65c70f69128f91800006662224448f4b42352c8a0586c264a0406b0a99356f0cf16d26d6950f32c52c1d3c2432aa9112a199a48b0a334010a3b98814d9d158538c82c1a5d341bcb644d5cc2365ad2dcc089100004a30400028400328400032920a00009490900004a491100004a2b22c99c42491b3bb888b4b4d5d12d2810a2dc1de3a80853180bc5bc36124bd1cd3295e2549246361e45d5067770cb290f086e68c8294ad456042e50b300a7801270276ab068d92434f4852ece356d28ed7953822db1c9bd199b23350aa2a4d919010a10bc183b565b4004b463028cd9a63a142c8bd4e5c2e53cace0b15daa0ea0cd0cd519844551522ede4c0855e508ee1a40582c069e40d690a319d2094e71a31caaeea72906759a848433335671115646467021427a283089b135001a34305ca68b976b5249c8abc9b7ca96161d4e2a518d91554445124c89e9910084498c18b15ec5240dec294132165aae528a1ce5eae2f2227288491100004a4a08000908006904006908000871a96eda56888884444000cd95e100298908e460c14608c5e049a5f12d695d2e9b25ed268ce5f26848200312acaec6868666ccd02e8a8af60428430f2774c0156a9417606832470f4b8c330e51593392b2432ab3a1c19a19ab308baa2a3b1010a10cd41dc30085ac85651e2bcb1245a1539c5cbce354e3cb16e6cb50c8b0ae666828c95044a804224af12a58760261407141694d6b8338924cf0ce938d753304541b2b3aa331a1988aa2a444b1010a90d23b4d9e00b8281cc81ada434e3a1453e5b415d1d3c4c091a3cc5a33bb33b42c4188a2a493932aa810a1198355c480ac0650c3e2a10cd9e52ce525ce3b55c4b5a9d30a934af1466664444000ae8d1442c014f2826f84620462ea5304f30cb4d0997494d12ab873692c34c1ca2ac32bbba199a08ab2c914db401089223d39018609bda81c61acd63b0dc5c9534e55c365a55009212000094f52e6c88d28acc6a662228a8a44d6b404285500c5678e2a609026120930ed974aed17538f2567195914841be1d2ab32a331a19888aa2a41cb810abcd313591e00e0280d349aa5c4d63a3d1dcc643925d4c4e0a66e8ee850d46aca22267248b404228b0cf572a1634c0e0f18073048b4d350568c9527137932c24440001326f47088cc8acc6a662228a8b278e0422f3504d706142ca0814d208a5390f6af8535710e579597383a54ca5411110888801a1bbb2b0253c89a942891810da5ac09dc3b4d238344d31e244e3c7049000c252491aab3c35b2222bb888a9ad4d59264db3c810a94482503a0ba2c18e04c5ace311dbd5c63b5e15319d2449d4074f2b2a8aaa86e22288c6ce4509004224d060ad8e4317410154a094f2a796c58e76f2912cf30d34243b3629a999cc3088aa2a45639da4b0108bc9411e5cd8c9860355032d411a5ba2c53dc33a2e5b4bd0086776cd52ced2e682eb10e4482ab2c042e42a74c40600b46cad756931848f134298e917357078b13c1d6334ca9bbaa3508b242315bc3a239810b109a83cc540a064c1b04ba3d15c2e6254b55929e5d5ae5008e0f1969515551988890d0e625a1aac0491e45c54298c9b0c0099e4126315eacf1e6ea06916e2ae278bbb4a6892222344000353673a631700a679212894504512541813a8796c563a984758ac96b94114400189482400a252490a0015090015084014ca48200512ecb27308866716ac8a228eb44d0042a4f12778ce002f2260940694cb0772e5374ca8c57194d91538432a1dca999a3ba328a5c910108942ac1953804c18983601a64bd0db5b24d44db3a3e54c48084800a84200a466629619918cccc4562529c940860a91019cce585a4141e8c21eeb16468a1d2c961b0d9d524842100512f12b346cac688822672a44d2d2042a4e620c488f8280b1215006d0f5969344ea7174d568f712c641d2dc324cc9399a0a323d354122340108c29bac859a48ce001c5982353928cbdd632d615bb562d500d752d30a888866664422caf0f542460e574d1208a26984260260b00eb50d6cf3654b51362ca93833c1c1da2443b2a3b29babb3b4cd9530e6010a9509c6485064b42065c5a38b1dd2e33d122a94e25c8a1d0090480144a854b5933336461155984222aa6994170215284703296819035760a3096a84b81b9c74b7c56ca37cba032d62e8cccd11088459629e6988c1cae996100c5114980c4e4201d66d8a1ea569e60705258650c78a953363768161754492b56660211248a3034b82a5709603b017cb857c95a462b983bc549411820001220011420001120011220001120009120003948280002524888000848002844002842002848000a5241400250400048400348200348400053208000888004884004882005108000848004844004842005088001048003044003048000908004904005028001e4d9955d1160cc084d52108181e5c5901194cd46c8e6a1aeb24a05c85ed69ae5e2a084820031294d2ad0e682226aaa444f10e88024ec6c0316a252b41041294af789506c92e6b734d8f6374793342c62b5cc4b0000222111088b2bd1b8c5229849a1120e509021c033e2cdc52e3d5c34bdb53064964e0844002842002455da9d2233b33cca999c38aa2be513010a94084e21d809e5a248452290b3c1cbb14d663d32dc4e5c5500b150a948c8cc666622ab090404284f2e0c786d02c12a6e14b025752956ead25095746cf39242108008948880002540a00020a001282000242001a420002933345564964566888311145021175726c98a018a07038bb0a6b7259c942a6bc7c2493ca3bc941595d8d0d0ccd99a05d151480850a05e4f01942ad52a6c2c10868e1e5698631e4b0e73226404469865a387534743631386202112585950b4c009481495a43ba62179832ab67cb637cba9921244400012940a00020a001282000242001a41001a420003146b52d68950ea4aee4666cac22042a9180e8076cd038827214655678f0b058cf357236b4977133022243199ab13b944b2810b229883a9cbdb0ca038552148c2d5be155c2b4d4e439d243090400625565a9a0d14d1106aa088decd9c04995e2412c2aca9159c98310ca9c61258c6ea2c654f1e61e5856b58b96980000444111222657a3716a445309c421204321308067b598ca5c7ab6897ba6c92a980eaed1d95599e650ccd161c51f28980850a0c42714ec1642072d6950859ce25d8a6b31e9ad32e2a708383966a5554663433541115483b902157a6726ab3c001c61c05905428b9a749827abc8924ba789c12485000284400284200265248800348200323712f12ccc8ab504c6666a88222a0434f138c8a6128206c26c0a0b05496f97904f4572f585973913824100189555674389a3733115466222401248787a3191662b5025309041b96aba743c9b4c8a37b58b92232dd6e31e40000ccc8884456918628dd501a4c8804d04b102171aae1e5ad66a1ee6a54e4aa5042200142100122ee6908aacd45327166222975040422ae6ad3786e0210eb860c144d2911655296904752ceeb92c2108008973346595862585374411637328702139741059b4a01b435a50bc36a2874972c986682c5acbac9812496b4d326f10e6466a4cc222a88a936042af4e60790d4830d6082112ac49735852c759052eb794f93c3a5c263cc48000199888911252b0dd1b9a28329e0811a90e0426355bc4b424d5bcc5649548175134b2888444e666702ac2b5004328ce6c058a7050680d8092af1579436b922b572eeed9241b3a2432ca9112a399a388b24c010a43a9881559904a850d22e25b4c1bd39e4b4545b5dae4909144001894924924922ba5b5bad1999a944088bcd22312810bb2c01e4c180d645c88525d4922b3c132e4be15a3b41e5d4d0090400624f2694eadc4445110000895de18b28d14c5a124095048422015daacf25f2e9ae5e951ce6c24845546bb3433359a7615859480215241203baa76305b8960ba519487369824a7179a687c9692026981ed88888444510cdd8e4de151281d8086c5710e08caa22dd72c258d64296a5edb0665ea58875943433444776511a6382723021c2515946b7081a090b9cb432984b568ca96a73c88675ab961dccd596115550c8e059928a15808465d11d700eae0dc024e2812e896470625b2cae68e9ed9e58b953a4467667245333811595769c2b80217a48304c03b91cb491a0ba52167839759ca628567b4c8aa015a6ad254cccc88884451d6ed1d9ce004699e40ed0a304e0ada0e09c15a916811a51e825570a5ea7057853a8943664555111443227a64402112763062c5c0149037b9a548a576cb397ab89a28bc889b9c124aab544885284e5712accc829136e466062864eb450166cc14a99400c9386430f03793438f316eacf402d452b233a39911188aaca35448108b1cb983959460bc8285d2cd420b25b52bc4d32641e3c914866b0eccaaa870722829556500428530aceb20619269606d46842ceb71852e36f194f715242dbc24231a221aaa9b089bb14c010d949ab82352c830850c63a1d4392de48945d565b4c4bc9091b3ab9a26494925535088ab4b394aaa810dbc1a61465028ac8200d45c35e1ac935c3b1bcd5d5a1a3d01706a8af2a88846cc222a64b2c04230acf00852d5633960e19646d29476eb1526f46c9591205ddbd122bacc94c333088a22991ad38188bc13404a334d0d0592505d1ac63a9e2439b92ce3645cd0924919a15e0dcc888da52844591aa54ec08595e91c8329486e58005721b0e9d2266e15224eacb24dee70a8435756965534443687392021328151b50742004b78a46a37695abc68a972934c91c88c13e63ac5cd280001111088a22bc51b0ad3c2118319020825a091c2e33d45cbcb2b45cd284d3ca0a88acf0755268aa3028c8a04284a26c4f40eb6328013158970b2e6d64d1386ce7790c3bbc9c2d2b1b22220889ac92d01089329b0325a138d23840652c11cdcd5c1c4d2dbb23c4c80a88e6ce6511072aa2228846b00422c6b4cf014a96312800f1693046b4d264d52f77538d52026953344b762a4a58836c15452579602147a1380abc8901a804b3a9519276c8c7294c5b76338c98219255d98d954d21044e0c9408449161cc14ad240681ea59cea5d612e5af228852f2a20492874597ac33938b51117648822936536a0211a542032c541690a6ab0477b8c5985697ab39c48cb3ca6a21511ee0cccd598445115a1d9e408449da540e019064d22a420d09d6295e8ae64ab2e8def240564583ba32335991117645574829940211a7463037b98190a7c90864a587b5b236a628cbacbc49a126224475565354881112b483969a4031ba763575098214027c1400268a498acbb635a9cb797c96151e260cccd59844514a68c0844919d940cad904c1a100e2a16561269e689dee9e6a18a81474654515787991286373686032239a15105907a9bca02c5ab47663b481847c2b5c69902e5aa29a0cccd5144448995ed58d7301c62959c80d096c4d2c0840e196a251e6b129e5a249270a6888cb5a84942433337156577652249c3a43bb0218a914047332bbc806a098b5198c6796c5a1527ab367ca6aa12214000129182000122001121001142000112001111001122000112000911000912000514828000252444000424001421001424000432e7116a8ae8e8ea6672c2c8ccec8042304a187735006a0750f8a68d659234d44e82b29759313797514421080089571a05aa9022211100345a9568b098423c1740621a316261a4c8a95b75378b959c3022457439612220000973873864655576538311964673b90211a245043971a0960cb5c584827bc9a6cb284a798ab135bac9e198d6d1d1a251158d5d960900854864d09ce80299dc4220196e2504eaf1669ce8a6d22a2e404888aeacb1666627228c52f3178640252b4c7008f966e8100ca60738356c4e312a4e4d13963499753c22242b3ca99b4bb9523308ac93810ac1c2381a60350a28be1822dd493c65614da95c6339e55cb04440022511100109b3347555668258a48683a9277944939cb72021891150c473c403503a6b5689ab2143ab296c47cab867576bac0a0800c8880088bd4aadba1ba1ad499c888019912a30c48c5220950311b5b15a0359acbc54a3ac11a8d03b865814d089100004a304000284003284000329330c666ac4e6b108eaf4e5528cab686c8042ec3460b1376a12787001074c24e978e99442d7790b953395542bb9d4a1b223a911c3c2e4299a33a33009158a8a04ac11c3803d5d483a50e49dc365cac251d364db50139468c90ae8ae6aaeaec6956e3991248042ac5236c135717201951406b0e48638f264c90d96f562874424490004484004450004444004450002444002c52490a0005090005084004caab43335557962758aa171462640217398580a0b036c54b53cb514928a767162b91468a7a98c939a121521cce658cd908995900495c51ce42c482e8c08de68dae055eb26314969ae1a712e23042400142100122ce6b0888acc49246c232f00422ea6617271900a69490169314f6a2cf72a58d52e5978951c210800894754833a766a974468754210217236590b4858c05313800a698421a5a79b126a9469bb3c9012adbb3351a221c213b8c4c4d134b010c3299a063d803a29d2b2624d5990bc4094d595c60bcdcacd08c90a6c714e66e88ecca84042c42eea72084a1752c2a140f128636b2570794d2911791434322baa21b1dc193d4c08cb51dc0108a29b9c850581bb20c4a1e4c592d3e2b55d140bc95e364cd050400644400444400266511a1a0dd5d56aa5c4dcc909455e7008609a456f29001690ce43201f0da6ec9a05de172eaad12a67848a2000c4a492b31e399a29a232b40c0c5c112ca010993bda5831484d31c83d5b4509baa48c52de146262354dcd0666a8892c50b55222a4cca04286eed0153461216688f796a2c4f42c530b71532b570f142a239c31bcb1aa88a2112b810a1418b3062c80bca404555a1439acb4d65db529e2d9bc50a99ce111195611ea959c548a14408588ce51082af0262907024162ce45b31e15aec9d8ee4e48918a42892221110343776c549807232031c608124606137594a8b5ab94a5977b3821e65d4ccd11d8d4945a9acaa94c085a51c632d14222824ecc10289d865860b149d59d20ea64863643896755642876343757582890126a14515ac402506908ba3c794acb971b8283b7b49b9c9632e1f0edd0cca5651d0440090c8d582a422c5cc5942292d98e6c59160aa649521c0d49c56c86584608000488004508000448004488000448002448000e520a00009491100010900050840050900010cbe4452a2ba3a3a999cb0b2333b20108d942981e5401e285cc3e2a3615c8d3513a0acd4d9c5655c4f0842002255c6816b24088844400d16a55a2c262908f05d018868c58985322a56dd4de27271008d5d0e48444a686395357537a485197522b381021526a432040c0ab469785c97c9ab813578631cbc29b7b989e12ad2434a2199a39d3c3393d20c1900930ac5984d8831e2a04ae1cd65a4c13bd0b143655bdd45acd06e6a908aad4ca56e6630e8ea82042ed48c64147311806a170d2f04a833582f529256356d924235544389762a67841815a99726cc8854b7021193832904050c459b84ccb16cb73a5a472b6cba6a7568aa610d5d59119226cd599d508a5e20e40858854c62ae482ac202251c18d72aee5296098ddf2cf1e58 []
private def s0 : State := ⟨[802,225,31],(readVec13 [0x3021804a20508282140492048824212088a044822211088604282126043011804c016006821408a02500a802c106043011804c01,0x8484222109082828412208904281840a2048a1050428114029104842411202890444221110485042421110848304142090c20608,0x1480a2050825012409103201880c2054029014490848224092018884422209101]),(selectMasks 0x3feffdc3fffdfe730f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 6 0 s0 := by
  have h5 : Valid 6 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 6 0)
  have h4 : Valid 6 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 6 0))
  clear h5
  have h3 : Valid 6 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 6 0))
  clear h4
  have h2 : Valid 6 0 s2 := checked (dict := table) (targets := []) dictProof t2 s2 (by decide +kernel) (knownNil 6 0)
  have h1 : Valid 6 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 6 0))
  clear h2
  have h0 : Valid 6 0 s0 := checked (dict := table) (targets := [s1,s3]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h3 (knownNil 6 0)))
  clear h1 h3
  exact h0
end SupportCertW13_H44H144

open SupportCertW13_H44H144 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H144 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H44H144.solveLeaf _ initialCheck_H44H144 SupportCertW13_H44H144.v0 L hsize hlin hL3 hhas
