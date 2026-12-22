import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H1` (`n = 13`, max|b| <= 4 with three pairwise-disjoint 4-blocks).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H41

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

end E19MaskW13_H44H41

namespace SupportCertW13_H44H41
open E19MaskW13_H44H41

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
  let o := m &&& 4096
  let outU := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if m == 15 then 40 else if m == 240 then 39 else if m == 3840 then 38 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 15 || decide (rank a < rank 15)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank0_bool : maxRank0OK = true := by decide +kernel

private theorem maxRank_0 (a : Nat) (ha : a < 8192)  (hne : a ≠ 15) :
    rank a < rank 15 := by
  have h := maxRank0_bool
  simp only [maxRank0OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with h0 | hlt
  · exact (hne h0).elim
  · exact hlt

private def maxRank1OK : Bool :=
  (List.range 8192).all fun a => a == 15 || a == 240 || decide (rank a < rank 240)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank1_bool : maxRank1OK = true := by decide +kernel

private theorem maxRank_1 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 15) (hne : a ≠ 240) :
    rank a < rank 240 := by
  have h := maxRank1_bool
  simp only [maxRank1OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with (h0 | h1) | hlt
  · exact (hne0 h0).elim
  · exact (hne h1).elim
  · exact hlt

private def maxRank2OK : Bool :=
  (List.range 8192).all fun a => a == 15 || a == 240 || a == 3840 || decide (rank a < rank 3840)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 15) (hne1 : a ≠ 240) (hne : a ≠ 3840) :
    rank a < rank 3840 := by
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
  (s.fixed == [3840, 240, 15]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 3840) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 4 a != 0 || a == 15 || a == 240 || a == 3840 ||
        !(compatible 15 a) || !(compatible 240 a) || !(compatible 3840 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 15 p) || !(compatible 240 p) || !(compatible 3840 p) || edges.testBit p))

private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 4 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 4 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (cap : ∀ A ∈ L, A.card ≤ 4)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁4, hb₂4, hb₃4, hd12, hd13, hd23⟩ := hhas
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
  have hbig_bnd : ∀ a ∈ big, a < 8192 ∧ 3 ≤ count a ∧ count a ≤ 4 := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    exact ⟨encode_bound _, by simpa [label, count_encode] using (mem_filter.mp hA).2,
      by simpa [label, count_encode] using cap A (mem_filter.mp hA).1⟩
  let S : Fin 4 → Block := fun i => match i.val with
    | 0 => b₁ | 1 => b₂ | 2 => b₃ | _ => univ \ (b₁ ∪ b₂ ∪ b₃)
  let T : Fin 4 → Block := fun i => match i.val with
    | 0 => univ.filter (fun i : Fin 13 => i.val < 4)
    | 1 => univ.filter (fun i : Fin 13 => 4 ≤ i.val ∧ i.val < 8)
    | 2 => univ.filter (fun i : Fin 13 => 8 ≤ i.val ∧ i.val < 12)
    | _ => univ.filter (fun i : Fin 13 => i.val = 12)
  have hT_pw : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint T := by
    intro i _ j _ hne; fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | decide
  have hS_pw : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint S := by
    intro i _ j _ hne
    fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | dsimp only [S]
    · exact hd12
    · exact hd13
    · exact disjoint_sdiff_self_right.mono_left (subset_union_left.trans subset_union_left)
    · exact hd12.symm
    · exact hd23
    · exact disjoint_sdiff_self_right.mono_left (subset_union_right.trans subset_union_left)
    · exact hd13.symm
    · exact hd23.symm
    · exact disjoint_sdiff_self_right.mono_left subset_union_right
    · exact disjoint_sdiff_self_left.mono_right (subset_union_left.trans subset_union_left)
    · exact disjoint_sdiff_self_left.mono_right (subset_union_right.trans subset_union_left)
    · exact disjoint_sdiff_self_left.mono_right subset_union_right
  have hS_cov : univ.biUnion S = univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]
    by_cases h1 : x ∈ b₁
    · exact ⟨0, h1⟩
    · by_cases h2 : x ∈ b₂
      · exact ⟨1, h2⟩
      · by_cases h3 : x ∈ b₃
        · exact ⟨2, h3⟩
        · exact ⟨3, mem_sdiff.mpr ⟨mem_univ _, by simp [h1, h2, h3]⟩⟩
  have hcard : ∀ i : Fin 4, (S i).card = (T i).card := by
    intro i; fin_cases i
    · change b₁.card = (T 0).card; rw [hb₁4]; decide
    · change b₂.card = (T 1).card; rw [hb₂4]; decide
    · change b₃.card = (T 2).card; rw [hb₃4]; decide
    · change (univ \ (b₁ ∪ b₂ ∪ b₃)).card = (T 3).card
      have hU : (b₁ ∪ b₂ ∪ b₃).card = 12 := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
            card_union_of_disjoint hd12, hb₁4, hb₂4, hb₃4]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU]; decide
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hf0 : label g b₁ = 15 := by change encode ((S 0).map g.toEmbedding) = 15; rw [hg 0]; decide
  have hf1 : label g b₂ = 240 := by change encode ((S 1).map g.toEmbedding) = 240; rw [hg 1]; decide
  have hf2 : label g b₃ = 3840 := by change encode ((S 2).map g.toEmbedding) = 3840; rw [hg 2]; decide
  have h0_in : rank 15 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨15, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 240 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨240, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 3840 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨3840, mem_image.mpr ⟨b₃, mem_filter.mpr ⟨hb₃L, by omega⟩, hf2⟩, rfl⟩
  have hm0 : 15 ∈ big := by
    have hr : rank 15 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', _, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h0_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      have hne : a ≠ 15 := fun h => habs (h ▸ hr')
      have := maxRank_0 a (hbig_bnd a ha).1 hne; omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h : a = 15
    · exact h ▸ ha
    · have := maxRank_0 a (hbig_bnd a ha).1 h; omega
  have hm1 : 240 ∈ big := by
    have hr : rank 240 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h1_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 15
      · exact hr'not (h0 ▸ h0_in)
      · have hne : a ≠ 240 := fun h => habs (h ▸ hr')
        have := maxRank_1 a (hbig_bnd a ha).1 h0 hne; omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 15
    · subst h0; exfalso; revert har; decide
    · by_cases h1 : a = 240
      · exact h1 ▸ ha
      · have := maxRank_1 a (hbig_bnd a ha).1 h0 h1; omega
  have hm2 : 3840 ∈ big := by
    have hr : rank 3840 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h2_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 15
      · exact hr'not (h0 ▸ h0_in)
      · by_cases h1 : a = 240
        · exact hr'not (h1 ▸ h1_in)
        · have hne : a ≠ 3840 := fun h => habs (h ▸ hr')
          have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 hne; omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 15
    · subst h0; exfalso; revert har; decide
    · by_cases h1 : a = 240
      · subst h1; exfalso; revert har; decide
      · by_cases h2 : a = 3840
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  let M : Model 4 0 := {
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
  have coversBig : ∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options := by
    intro a ha
    by_cases h0 : a = 15
    · exact Or.inl (by rw [hfix]; simp [h0])
    · by_cases h1 : a = 240
      · exact Or.inl (by rw [hfix]; simp [h1])
      · by_cases h2 : a = 3840
        · exact Or.inl (by rw [hfix]; simp [h2])
        · refine Or.inr ?_
          obtain ⟨ha_lt, ha3, ha4⟩ := hbig_bnd a ha
          have hc0 : compatible 15 a = true := M.bb _ hm0 _ ha (Ne.symm h0)
          have hc1 : compatible 240 a = true := M.bb _ hm1 _ ha (Ne.symm h1)
          have hc2 : compatible 3840 a = true := M.bb _ hm2 _ ha (Ne.symm h2)
          have h := hcover a ha_lt
          simp only [ne_eq, strip_zero] at h
          rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
          · omega
          · exact (h ha4).elim
          · exact (h0 h).elim
          · exact (h1 h).elim
          · exact (h2 h).elim
          · rw [hc0] at h; exact Bool.noConfusion h
          · rw [hc1] at h; exact Bool.noConfusion h
          · rw [hc2] at h; exact Bool.noConfusion h
          · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc0 : compatible 15 (label e A) = true := M.bs _ hm0 _ ha
    have hc1 : compatible 240 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 3840 (label e A) = true := M.bs _ hm2 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 15 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 240 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 3840 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H44H41

namespace SupportCertW13_H44H41
open SupportCertW13_H44H41.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcb9a832107654cb9a832107654c7654ba983120c7654ba983120cba9831207564cba9831207564cb9a876543210cb9a876543210cba9875643120cba9875643120cba9867542310cba9867542310cba9876543120cba9876543120cba8932017645cba8932017645c7654ba982310c7654ba982310cba8976452301cba8976452301cba8976453201cba8976453201c7654ba983210c7654ba983210cba9832107654cba9832107654cab9876543210cab9876543210cba9867543210cba9867543210cba9876542310cba9876542310,0xcb9a867543210cb9a867543210cba9867453201cba9867453201cba8932107654cba8932107654c7654ba891023c7645ba980132cab9867543210cab9867543210c54761032ba98c321098ba5476c7654ba981032c7654ba981032cb8a974653021cb98a75463102cba8975463102cba8974653021cba8974653021cba8975463102cba8975643120cba8975643120cba9832017645cba9832017645cba9876453201cba9876453201cba9875463102cba9874653021cba9876543201cba9876543201c75643120ba98c3210b9a87564,0xcba8975642130cba8975641320cba8976542130cba8976541320cba8976543120cba8976543120c7654ba982301c7654ba982301cba9875642310cba9875642310cb9a875643210cb9a875643210cba9875643210cba9875643210c32017645ba89c32017645ba89cba8932106754cba8923107654cba8923107654cba8932106754c76453201ba98c3210ba897645c3210ba897645c76453201ba98c7654ba983201c7654ba983201cb98a76453201cb8a976453201cba8976542310cba8976542310cba9876452301cba9876452301,0xcba8975463021cba8974653102cba8976543021cba8976543102cba8975463210cba8974653210cba8976453210cba8976453210cba8967542130cba8967541320cba8931205764cba8921307564cba8932105764cba8921307654cba8932107564cba8931207654]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s3 : State := ⟨[4130,4113,3840,240,15],(readVec13 [0xc106042901440a105042501240908460228112c406103011804a40510281140494049024112048c045022111048444212091044,0x40a20489104842411204890444221110485042421090608284121440a105042811240910484241114089044221810a0848310184,0x444221110488142421110848414142091042818]),(selectMasks 0x348ffcf1e3ffff3f47f0 initialPairs)⟩
private def t3 := readTree 570 0x508400104400304400065610000d10001601000501001510000d01001d01000481006490000c81001c81000441002c50000c41001c41000794824800c22800c24800022804c22400c2280018a0a08010a20002224200224100224400014400a22400621400622400011400a21200621400012400a12100a184000144002142003e488800488400488200488800048803084800c82800c84800082801482400c828000428030424030508000488007ca21000211000a10800a10400a110001110011108011104012090001090011084012050001050011048011210007900021a98648597316422a75375a56413278974321659872683945134a867602840042820048a11200310a00308c00508a00510900309400509200509080582444462a72e6cc2773514888eb0a750c0002ae8d70e59484b53284cc495262d6b90f50b863630f9692f306d796008900188500184600284500288480184a002849002848402c1111673cacba200014327b97c432a58569274ac35106071bcb10b901802a634b879463268b34c987a234a6022400c4a49044804052000850800850400a1411200a25242aaaccc69248e244cb486aeeb0792850200026716a54a46eed8536ed951788af437129359702e9572385290c756810900e88a00608900608840608600608480606200e85200e84a00ec9111122236437834687550804352c171629427c91ba7a193846a07ba6390b88b634a9497b292083001882401843003042403048800448400448200429001828201828401a891110888a9ba2a1a2b9c0002bb234c0d923390b62409490d3ac6599add43ca1dacd41c3dd4b4b041800a41200a21801821201824800224200224100214800a14100a14200b44cc4c8889150551105da00018d45ed688d1d908eae24a48e1059d66ea59e305a6295d6ac661e5808902210900c1220011210011208010a40210c10080c081d094005089005a244442222ec68aeeea66d4800112a6a4c264e38e26490365368eb2d156d3914890ad5786c9572b3404480405080085040099411200a25ddce18f14f2e9106186ec496664a1891400208545ce71d26d2a6e6e9d15db092a0e88f1a16f04e1a8c4915dac00a10210a08210940050890054270a48ad50ca222346724aeece8001086e42d25462e99662f26336b5179714b284af12c54c95652b3c0504008941120102504480289b295385615bc1333247248251a84ca69900017614632c938793761893ca7ab2541c68574a28ba5b64592c4bab00282084250014224014c94ca2b329bd1899b8922132e2400040ba0dac9bc1e35339ba34e332cd15c118dac55415a8952a4dcf01120102504480289997888bc45122236136134563a492500067751a513492c287bb82a298c637a95b365a4c1468a713cb94a60282084250014224014c999b4255539113ba4ac5323880030ca8949dba994133d149b58c2d9a2428b65bb4a40c2dba64b012800625044804094212006268908c56222984ccc9209189c6d25b15ec001055dd4ca08e5a8e3225cf1e3289906d65852de6a68ad15ada972c00940051090032222226b9696e00006e918b664f70d358704b0c20a20ed402d6402d7251886e4af2768f30a4952a9154004480409597659258a94443372165523368197940001a6213c548743b43acb93b547a8b62c9512a8797186c28acb6aa104480405080085040085041021421804011200a45090410094441002248018244018242018241018224018221018218018212018248002244002242002241002244041c5090005088005084005082004890008888008884008882008848008842008830008824008890004888004884007c8000910c3b29b89222c89b54cc25121b42c9b2c3a0ac3cb1a1bb29437024200224100245088558e8dd8ccc491d96510000856066a0d48ddb14aa94ae0d9e692c521a5d915e268dda461260134322277156562943b273a54000416416823736b952c77a6a78c193a8ba81954b53784a992a859c0224014499c522220addb0891113ad4bd2b1c80039c30b259298920a13394249cbde450bcb2ddd3ac4e64c5d1ad2082240204a089005130ec6424a7690ec2b4a42670ec59928000f10e938a49537864b8a4986236950d2c346f729722cf4624ad4c044802892022cb61461011524c3a035b7a899b537a476814215803818b2573a56c912a0b66a7b340436709a02240204a22c9639d8998cadb89333140c3960003a4aa546294a1b1b5c5448d20d953ce5928c53e31ba9892b500904900a049000114184000144002141002144000850850000948428050448050448000ca12200012442002441002444000244018242018241018424000224018221018414000214018284000244002242002241003e5108001088005084005082005088000888008884008882009048000848008842009028000828008908000888007c800190d4c3231ba8944a1b8c212bc0b192a4abb2109cc2d1cb8a13c32b90242002241002448d591584d9209110ddc654d880004a46e24ea531f29edd52219550e18a45dce56e896d861a8f20ae802222144457a68711333356476a567800098513a21b2143c4392b948237ab69815456789bc9cba7c68b5a7aa0882014848050848000828014828000428030508000488004484004488000288014282017080001922191941d528cb4c288891a58562ca05d4383a039c310aa5311bc20d2b593c2b193c9012400a248445d8d2212d110c4889ace49d46158001e54d690a051e6dca721e8720ed72885a726de996b22cd0d61ab2b00a080112860a999912970591ce64d94d84cdca10ad4a400205c4ed93250edda7122e56a65cca06b2ca1a95f2f2096890ded6d8188226415a1277831425623aa7cc43563000465493b82c87aa28cba9879b1ac754651236789314b6123b95ac120a40010a080122924666824452b104b0c29864e4af90832b40012942f44626d93058ad6e716cb24f742c8d4b368ed370ea7589715c2aa94c391652220cc38895cc9c398004509b1b2ce2a4da5d632662a38945499558bc331943909a32bd106eee33166684aaa32864570cc2440011230858ea8ead34ac4f8ed4ac652902ae697433948771665594411318888c2a2ab180005d3c239a93cccc11b33e5009285b082c020e09c5bd265a3c61d54233dd3a192d206aa824446c642e286673084c82d2b0000a308ef6650a3758472b72b38c695842f730d954ed36d5968f14c05040089446662e848422e8244550ad170caaaec8000e3926d8514630b304ab4727565298ea82d6f50f728c90d53795411103563e3888831ad959a03db54ccb401a2db89290a400c12151e53db1842453b29bb56243828ce0960548ce9925d9dc96c5058e2a8910f0ec000a5485e14d15eb18d52d3129ef04da4aa2a5861ec6d8a18e6e2b017564399a4222199435714425b28230001586732a946824869b9b7ac67c82145b4751a336a7cb385aa21061000051000851000194224006214006224000214026214000a5899915544c4ec8451a4e1958c8e1040010a1e1d85584e6d646aa16f2686dcb12564db2c9d29ead324ea0aa83222746b8a8111124356763442a89000357cbc97282146175891b95cb86c5324a6a7854368a939a67ba412133357746561855266297462c438a35300021981837593567476b495ac1b523c19a7a64287b2acb89ba4caa051148d59d84dcc999150626ad0c00049604a258ed0e69cda9ef269590dc4a62ae1969ee2571c9270583647c9ab482311565646635521210004378211a85c576b615cb7bc99a5234879614a329b8432a97a212c20001a20002a04002a2000192000c90400c92000172904600984480991414102625052000850800850400994908600988500988480999424102625212100112080122444002442002441002248018244018242018241018228018224018221018218018214018212018248002244003e5090005088005084005082004890008888008884008882008850008848008842008830008828008824008890007c800190cc3ac09a2310cabb1924ab3aa5118c21932c39cab3c08b414ba39024403e48102624103e244018242018241018228018224018221018218018214018212018244002242002241003e48444ccc99891180021c854da45a0d0d5985151cc68a1d0e66b1ee160aad659d1668ae281210011208012244448d067082e2c88e672cb7502000c28aa552486f72647298f4470978c2f4a2d0f2d936b510af3437482b912c8d2519c0c2194212ab320bc800099333d5956360d9d2c49b12c29260bdca45bc8d422bcd5dca1bd402140262120264513dd1ae21bc3e121cb888ab351c352c8002a18cc60da36120cb0b5cb55b1ba142bd942e4e1b92d4449bd595606705974e8574ccc2452e82b2f0000e782836d46d68b84d30b4c648b5730f6b2e29152430e8426ad3c08480989222134445ac5943731b194b8466b538570002361854c239a7418268217a3954a8637bab8c996b57acb95716cb0122271484435138548311b96a76456673280005271bc49286a64125ca94a2ca36c9578b843bc596b37a17a839bb0048882eece0dc4d140d14949c701e6981855268eca720ae27232f2e54ca1041d94c19e901c5168d9c688322244413535185523339618ab2c000419788a37254c6439574b9b2b3157a296581b76a6c89a17a6ba202840042820048a4843004c42804c42404cca1208131330a48b62d666a8229466a50c4eeece800028a5972642f90e63526e6d4942b139705968d2ae54d3178b34d1581111533ccbc20888acb2d34229c00029b9a095b10ca433cd109d8923b52c4d2b1da42cbd46261b3dd0021402621202644888dd121d69a8444d625ad155d8e88001ce586ca10866c5208650ab0d61eb1d160dad96e1ea72da8e56981090131266a3293142ce4e4f086acca34b086e00086a24522c6572f38d6cf8d6770b493951968e32ca9035970654c1888a411da9ba423aa99130c2cbc9c4b000239b935590a2e6128a920b8ac9e45d3244d35e44db54dd439b55092492c333252854c57125b34436c967a289616a0002178b8463b7492464cb2193a5c3ab17845612a98a5c98b76a597b21c88916de68d8450494c98a10d725c00145e1224a8862590c72ac5ef2dc994e628e1966d1e971a5aace90b73b2794751612223443639818365a00041319a5b6b2498245c626a2b9437a1685798acb198a53b7875a610446320d65d88889e8f1652cd5d91a0000de546e2984a6061c8862dec94f192eb118e9618d3166a9add2a0136149542247744436238a3226b859b00091571ac48142ab91a289cb56643cb785a3bc6772396588ab56a8108889222c1bc2111199ab53b25c15ab80024d2d589e0931b2189d614e0c55cb212bc35ce3ae45abb4c3dd40872e4a2ca8a24446886e6c2716001302ce96a4d0556e4918f34c5486ae32d6b367951346a2f1934248ccd55586985c914c84decca61b11065e400109a06f0dceae55912255e56a98c9f204a269ee12ad870af16ab0499c718526aa816bb75123473925300074142139b69a78cb987aba455b6a97284356132685c21356a0199860c9c911485948ccd8aae4d600014491c6518d86aa1e48d1920e2d94729d52e549ee0e6a72e27836c5947928911122234364885b7b6000b56743a792318342123611621b9a57894b5ac76897cc549aa012421803c21403c21203c65191a23d954930a8919c2bc2b3b49080020baa2cdc18d3218d3a18e1dd5c2b396492b5c4d4563b65c4b5210674ea2a44428468c8e68b15200026ace290ec62a4f2ae524ad59276914cec957033951649313008500f08480f113593883717a2542662919b564900034a511b827946186a6a8c4b6632487579354b2a379527ba19a04240784a552331ac940bb09a8a492c2b918001b94188c5cd32d3192db5653aa0cb43995a3cc42d5a3e2594e048a50c46a522923162722f1546aecc000704e683578ed48d6b58d76b0a432906ed2e29079852b25694404480989482840042820048a49214a439335587bc325a111736396665428700024a8c8394b67631cb571264ab2c41a973289bcb28ca5986b957ab20a14a51462a16c464d8d9d710d8d1e0001cad85a25084de84ecb1cce895ef26096927152a19e6d61272a9855529872a2314441987131b6883973000891c66cba54894bac6c584b52a3179b32c8716a3b722134657a612105cca5ed9648d84469492254d948000da4929f2d19e9246331459061f1a6cec960e9d629cca46d72a98b744332a9885226514119a5886352797000235411bca4231831b68a42636b758c97c94b58a7629a57bc96aa0888855125e955a04cccd18596646e11e0002d45eb1ce8ae4d90ca4cb2e2626994515ad29f2e1b1d8615f2ab00a08011292488b0d2118561c51468c99e0d5da8d58800189646ae2486add2705d0df04ee9e15a0d92e6a56f11625ccaaa02022cb5651410116242a23063b78996bc7a47524216803816718bc3a65c12a0b35435705a7b3409c1090dd56e5a84845e50d21560d88001c908c62ad9065c566b0d45526f195e1a0ace99e2650a8e1a70313358852ba212263a6478815430005161977b94328728ab243682a56497bb5a1397ac65449b619c0ad5c45e61291904d60d8ac8c59954000c69c919e6150f1055a296f26e4e0ab0dae5eade59caa461280442caeea68a851682632d314269370c000c24b050eb8d7534e3972f93567884d091226d74aea96e655441899a132a914bba1a8ccb0a38000a340a9451a9bc5db1cac1d34b9532094b8c524dd5aca549092490888a9a64543800029a15de5211ad3c4cca2d3113e3082c030de5808509d9522bc6391a2bb459a154339d40c4cd488ef2a862a4626a62510ae0008431230d34c917684af096eca72f527650d4a3472f82a795380908aaaa4bb393ab1a349a199c48004149389db20b9b0ae1541b8ad2344de41956326544ddd22cce064aa92f112e2222a74d870688b6400086e5123350a28cc94308357996ce6b526c578af05738cc4f3c11111b31aac0cab3a2bc32d9c4ca200018d30ba133909e63512e214da9be5c509ca442d3a5e3b454d00a710a7224ed622ce9464688e8d144a0004cb02750330295734c8779938b744e2692f04d6a984f8ad34424eef10c52b2226c26a488714b0848c2200046cb256f88f3150a8a82e917262d56526b655994ec34c7974841c31a29ba090b15a93c2234ab80030a12b0cd13c0a40de5a44e4651dcb2992bb264d1949d3cb0aa5638ec42883726ec3910764ec6000e8748f34b96a91194b315698c64336e3254ed706c426cb342490520008504009149248555491cda65904889598d21d622d10a840004f26a5d9491e31a6e514ae8ed960c4ab122ce85def2861dab0eec011113a6b427a00003b2c6a7b23789563244c9b41086081c4c010815946a23b7a69375c62a752a357a01554a5e0a886911065e04c6ce64de0c0022c499b29d52712eb1b1652d4c4aa25e8cade18d86a084d195e981999277753561856235646433442c800012ca14a579842b79a1cb8679654371298b3a42856bc36b5c8aa604444d1115e5d2a0c889d191995cd640008e561952c65c850a6c86a2c5e92e18d65d96a2cef2a1b1d8ea9853b652c912128388414476593a217745000b35167c8148a7a847b17b9a925bc93a2643187c29b66ac3295aa046050cdd2990d110a0896d9e69645e58000dd949452c528a8c86c94c67311e68da2ea1d6e26db2ea255daa80a08011290d064ade61a4954518ca8cae4e05ddd5994002860c566d9165f2a1e29af1d0d8969e26c8d304b2a1acf08552c048618924a272551ba389373314765000413812b6a9653ac5b4a96b3c5429b8784c67cab792386175a0085115e8d995ca5a60e2d1c5285d50a4c95888000c6ac616f126a1ae25ae266b25719c90c5d084f2299cf31d6ead04141002255d964590e24c4888d4d15856eecc86126598001c6290a7114af2e8e1e2a6e1aa45e0b0d69c7119d67318c692ec8216655548342845a39351671334229b760002178619b8a683b65728cbb15c3a42894391ca679a4ba5c97a81052000892344166657572ab8345964317395122ab848000235a197c14a56b6528a6bc168537921c47483c9b8c9b7b8ac9b21210c01310a0132285506ab66e66466e882b3282ce2540002e904cd87746cb2a97350f39570a8246e250ac373850cf3540085009892122334698817326654219a5b400091647177a35286b836bb528bb6943925174aa789c53ca49621d8a64ad6e1d85104b0a18dce4001e88d1470d52a6f2e51d725286c920d8ede98549a084d5a58a40002a04002a0400890400c4290460098448099141410262520c08131283100202900202300202500203020202820202420203040202840202240228c2194e294b1488c218bbb8aa8dd30004249b9354bdaba32d60e2b8cdb1451a65125c1db4d1c110a1ab3d3014801011801012801018101014101012101018201014201011201124a0e9629190444a45cd05d85cd40008d255e28ef292d2ac85519adcca264dc95a2249db2b0561da6780a1008089008225172a6e888d0c668248e2cc2484e36f0a000642cb4b9662b168d06d5391836e534b04f5936699134e334f95820a10080890080c081332823002025002043004c28202024202149a14a2e1a3c22888c319a92b93da8000c9c1323c8d309d28ddb9d51ca5b4213ab44ad3415e6592453d10182010118010128010141010121010a48898558ccdd460c525da160c000858e112ac85f070ca69ec565a9ea3152e54e9d259962e5d2580a100808900822aa6904ec5796555322ec246b962ec72000e90a68372b511331576934d4498f08656ec26a24f8c426cb48241120102541da3d29513e28913ca61a38b531b32aaa00018b90cae5932b415ab6549538a6449dd209dc32e3a49c23c54d7018803a11801012801018203a121010a48ccc9d89549859da214e6850001c48d292e8d962614dda10d886de6915e506d8a29d6468ae25808900812a64ca72af4a6222484666e8f30c24c36001290f898d643024e7570f84b702d34a84f59672b596c8ad514c0448040928b2472551493143ab31736598a4b6170002a3516697c4a7b57b8a57b8239756414128a96923c8386bca6022404c4a442a9551566e70426736f890d6e42c8aab352800042c6334ea6d158b90b4cb317384c876e28590f59248ed168336814aa55389bb29099a44a44c390b32aaa4a000093998c6559b6528b2d35d4e23935cc20d992d4c3bcc5a1655082240204944a63d999ba909bc4c24b8d13332aaa00010d1c8b65cab6541a2b2b43e5893538a4165dd391a623cd45301120102554b071d8869106a6dd865620dd8ec001d0d491e0ad5232e62acd51ae864dc64a9dae8e49884d96704922a726a68345ca111172243657643368b589b600039514b8c21396234ac11b2a978b453ca6b8c797ca5b847a695b40895f21c506ea0512ec8ccd968699e1526400209cc566ac928e2c4e18f0b2e521db16459299f165c9ae696a82133648b497721449573369521558864b20002193615c63457abc38a78cab94c265145b1c2a87a929a786aa110113a1ac4360808d21b135a982a0bc0a4cc9a3d828e310ac3d0c15639035c1e25a8821d54339ab3d205d4064f28aad31622228706e4674cb084e000c4834a553842d6b63496b8f0d2684c6f5912f16932eb173c312144bd189a8999922a92120c24adbc0c0000c51b3e3a91e5cae0b55cbc992a0c652a43b5e3d120d434dd50b08000688000a880004ca08c01308901308901932828204c4a0908060a40010a10010a08014241400c41800c41200c14203214103214803224400224200224100214800c14100c14200c11800c11200c12800de4ccc61d851068ae664a1d88002085b150e5d4e6ad130e2ce5a84ae15caea1d95521e984490d95e680a08060a100608c0060890060940060908060a10010a080182446ec9132f428c8226a4c76e6a872e000c5162b384315564f302a2e534ca9986a8d568ace730f5873174c2411800c11200c12800c12100c8455558922e265cd248c44d08d21a9c9000058d6a9e166aef06614725b158d05e8ad2189e9e0cb12ccade6a008c006089006094006090806426664344b70a8444e2ed0c7488c83000032d4a2f6a6486cf78c6f265859290b52e3174b96d0972f154004600304480304a00304840321872c914425638716a63312ab7352000792145b54a9b3968436a3b4c52b8c796a57b8114a28213659e1248250070290004282004ca2673147526526a1113432b9b8988846230004a25b97b3184813ba8bc1a812c6a947697543c759c656ac927ac04880044840042900182820190a2221919892911cc38a8d1b18003c348ad20a4b3e18da5d4c322dc138e11c2cbd3295d4c1534b01280381410024480886add921840448daf2ad410e1d71666722d810d1c852005a1e84a1cb2d4e99680b0d4dda9215cec2986211537894893233416a1a712553867a600062b142a841357954cba63c5b8796bc2914235a7689a4b987a820aa705d154cd110d454989d9d8c592e2ed00004e8885a32916edd64d6a0df32e2a49adc662e58624a98d1eb011193475a4b4438b222263535668c19a4300085679721c17629621a86bbc2c9843a543a5897784ab9a3b5aa1208c01308901308901932828204c48888e434e44dc29999badd4e1115b22d4ba441000323c09289943d9990b2518e32a13dc26352cd63dcb2cda63ad5b122d2908a4a6e6e244c950962a8ca70eaf0000c2a46357249092b3187945916f4c30862c4ed6b58f37586f5408c0a9432d22e35c919a3c5aa9534e233a3938001b2c08be0ca99d4d18c5d22bd3214e43d94b461a5c963d32580823004c22404c224064ca0a401b0c08130a081b09081a0a08135241800c41200c14203214103214803218800c18100c18200c14800c14100c14200c11800c11200c12800c12100de508801890206508201890806502801903001902401830406430206431006490801842806890201848806882801bc898282190a2920ab438c0b392b3c201bc0329299433a3b21c01330acb516ec92af3508222b4cf4ed290e640a084623276b6682ae30796d0940c4ea1132d44f0858c173c44d2c3244d52408cde2cc3b8b22b432bb91802a1908be153d90d3bb142b0265c9ad8361a5ce5c89c2a5209520001502001502001c82006482001c42002c42001b941120162505200184a00184600184a005849001845001846009845009844801c9414800a22400621400611800a11400a21200612800a12400a12100b2485000c83000c85002c84800c82800c83001482801482400c43003082402c42403031001449000c45000c43000fc92200112100112080112040111200111080111040110a0011090011084011060011050011048010a2006112001f900032187654321674ba69535894943215876253794aa17983b164275872023001422801442400c250014248014242015890a00590900190500188a00608900610480188600610480588480609200188a001886001852002889001885001f924200224100224080222400222100222080221400221200221080220c00220a00220900222400321400320c003f20006422ac92ec904ac632752e250864ecae5306a870e8b2d02ac48edc049005845001845009844801a14822801422401442402c22402030402d4a11400b08a00811080b3245128882af7468226e46ac8eecd2001042a74a9642d8918c2c935232c76f51690f4a70e76b3985472af4c11040288900c105002904802885006084806061002860402860802850402850802d9000024353546b3a511962734143a5082c65a08077208267b5c82b6947563983a754898a022801422401422405422402108939aab23950aa1ca355440cb15d900018b21c963c5ad2cdc2542e42ac3909b15be498d623b3a3160cd2011400a21200621201611201084621d49988eee59d44e8648b31d4d0001e5312b204e1b262ad8d1ed1946ca9e0e6c9685084dd6884d969049049009094148028128028452490a961a31c41a899d3aaba2310bbb95310005b08bcc1a59bc22d4c22dd6229b920c4b2dce3511464dcd19630d7021803022101821801821401818802c21802818402c12802c21402812402d448888cdd1d1855c5910000d854d609e4850cd20a48624711a62ad5d952e85ea25eae59623822080521201420c00520a00510c00c10a00c0c40050c20050c08050a40050a0805b224446662e2d06e84000f028a92658572c64f0ec6ca4c314ea937348a770ae3530328d1408500a04a00b85200b04a002a16322618444511a95557636379000182329b6542158a54b421a74a689b37568739a1ab7983a697b9c03100543080543020542500542480542420542900542480160a519ba891320c94b2a1ba1800389b0c52161cdb8b4c13accc4a1c28bdd55a36593c2b255a944b09110ea0dc4e4ccc9629c698889e62d450001d8606f0c950c989d312e4ad24e9b216596a1f2965ed66ada06a80c20150c08150940150920150908150a40150920057248f512aa26ca64e64824000862c2ed24b4eb14eb8a8cf70e6569384c7311429727456c31c04a00a094908889bdaa6300001c32b15a1a93543d4cca925283e0b082c10da3086581d1425bb5391ac42339be55941d4012800a265d0a09549a5d0704cc6dd0e4e00021d058b094daeb223294e2a9686251ac49e70da51484d15da68092005122222b706700000acf498684f0d332e5864a1742a209086262165890ec6b4c48f550ecb6d0a549345e1613c9025d0b8aa8964c83855008c31ba1aa38b2842d4d4c42d5a40e0135b9b614de059b9083229d1012402424889e1525ee53044ccd95e11669a6ce18d5800090685a5e0c86ad4af298863161d92ae68dd6d32e61dd625932c014452356568136328949471977ac4383282b40001265195b3c437238a77b8a727643812c98a59bb6ca1596cb4ab41052001894aacdf19926a454e6122ddb08888dd4d8c002d4606091dad4b1a1c89e15866acd4711e718e2906a4d1e552aa814452356761373279454166a8430007211828a539436a39a67b398b6475129cb6985a79b85cb249c24a5d922295898ccd2a5cdd4a158d8c0009451c4ed1a259d8ca6326dc72919ee568ed0b3060a861692889466a738327478986562141533a7b23000921512c364a67135b3bc71ab536a94885c6492a98bc78524a415200014a0006114124016121016114026112026112016a50608058604099142120162508a005889005888405886009885009884809b1222544411977634113523428459bb500037658b4a21b7491c168b7a21b396ac834a985c653ac89a268579aa044802c44202c42804c42404d09919d3522a3b0908c4ac1b1e143800150baca3598d2549da3d88d4dc314c1a312bb6412ba65cc3ab5012222508acf2cc4cd6a8246246b049552000a870f4ed62c758a2d6758717238e4a8c4ae91912794f56509354210900b12885ca0c850854ea945619cd9126585a1680024d061b1d5ea6559d256d6f288d32a1c58caf220af1850dcaeab04134662585976255133362837949000712651a45917b65a3736cb8449a8256478ba92783bc812ca9e0d11a6ce1ce24448a1555da09a924400098c59691d50494a9dd6c8690e62991e1a6deb24e2f2e0d0680482480484a492490999244a2ba28a22539c49c133312a800310b8daa41a35b52e3b0d514a41895e2e3c54dc5d4bc9c295e5302222c6a98f60000d9686e446f13544e68b236c210a5811602102b284d4f64d268a6b2f58648d304ba1441290b4ba0aa8c099ba1c980045a393512b5d6442cdac1e1d0e4d23590bd49b0a3909a2b3ce12e8510464632e82aa2c397286ee600114824aa56d75910af791358c6c53568366f2c62924268acf3c09111d49aa289abb33541409ac380018a2ca3cdb13ca4b163612151d40dbe2c339c8c23ad658c2ce08488aaa666531032e528c8a62756c0010434cec72e90b8ae90750b2b136c2496ed9436758e55236d4052b11ba444522211a8b38b0cb9c22d8002934995c56323c3ac5c55a64d30d92bab89c8de4d48b5121d108c89845d161299c950a608c51ee8c5a040018dd1d6ad60a9056f2e5ab0e6084d9d504b2a5aae150ede6298462882cc23461771ba1b463993530008462a8773a5a9b879cca879c3b14a565291526b21347569a1191308ba2c252a92211c130bdb5e09c08001b423b58ac92a0a62acd5e34c109b3aa5b8e1d565c1cb9545304e62d08ab24d4328e66a462eed2000c246429578974b12f6a735308ec430aed316d906b89745300b312aaa1a48a211e544db8c1bcca33d112000310b8ac2e4b25e2b4ddcb4daa1d094653941be1d41d3c120d6090dba93cc2320999aa239340d4b1c41a980010b22d9ce459a14a46612d659398ac32450e4bbd94d2d3b0d30244f268b0b08c6424f2e2aace8c00108a7226d75250b564f114558aec338992c96630d4e73693012a0e21b1c9418c1bb3a9548bbac320000c92150c55bae4d4bdda44aa1bb10ac3d9b56455b21e32cf0824802c24202c22804c22404c22402d4a0c200808a0080920080c08080a08080908080c10080a10080890080c100b0c0813b26a926ee4c4222e4430b08d8876000a692d15654f042522e3704696f4ad46f0ad28b2d19538682d53c050804044804112c82592a326817a1b914316b8448553000a7346bb8ca5c4aa459457c218576317289b68b1236972c93a42e588cc5552a51dcc94498c99d59eedce0869000161186def1d4eb2566eaa12c9d230658b204db26960d9c852c041140141120164423001422801442400c25001424801424201429000c25000c23000c25002c24800c22800c24802822804c22400fc90a00590900190500190600290500290480190500510480588480609200188a001886001852002889001885001f924200224100224080222400222100222080221400221200221080220c00220a00220900222400321400320c003f2000a642d0e924ac2b270e246c92e870ca4b30e68242ca90e86430ecdc24124024124014450e6ad6a21d18af33118dd9e05984884d6ae00009cd44651a49f0b19e109722684e26dd1966b2ed60d1a852d4ec8672992b2c5aa1551b124970440b06147688876c303a0526a9595474ca3910261abc572b413c7b2106435a808a85e8e5ad110548e1a1a0c72ca895c4001c4d4db2a48922d16e571ee521c904da615da85ef25a88c6298 []
private def s2 : State := ⟨[4113,3840,240,15],(readVec13 [0xc206083011804c015202881420a045012805280920488241120490146022811208844412205088842420a09104482140a2049022,0x2090a20508282140892048824212088a044822211088604282120c406103041810a40510284141094049024412108c0450225880,0x88844222091028484222109082828412208904281840a2048910484241120489044422111048504242111084830414]),(selectMasks 0x348ffdf1e3ffff7fc7f0 initialPairs)⟩
private def t2 := readTree 439 0x284200082200182100182200082100981200381200081100982a40800240402620805628000620800e20400e2080022040260e10000d10001508001601000501001500801510000d01001d00801d01000500804c80806490000c81001c80801f9411200611400011201265061000051000850800850400851000050804849001845001849000048804d114200012200112100112080112200012100911200310a0031120001110090a201510900310a00010900908a015f2484000444002442002441002444000442012424006414006424000422012222018412006414000412012212019e510800108800508400508200508800088800888400888200904800084800884400884200902800082800882400bc88802190d4a3c4b929c354adbb13c2a50311b2cc2101d2941bb2049b54ac23d01140062508480188500004480a84500a861000051000850400851000414224006214006224000650908008904008910001922200122100122080122200012200c21200320a00321200011200c20900320a00010a00c10900c142000122001f2884000844002842002841002844000444004442004441004824000424004421004814000414004412004484001e40004661c949e58d9216d4d92ae18e49205d51d94c4a26a08d1da951ce49d822400321400320c00321401521200320a00311400c11200c20900310c00c10a00c10900c0c4015121001120801f224442ec26c2aa60006888ac3246eb51365356a50ee294d04b366f2d150ec3476c3308af1c088406086006085006084806092000890800890400852016851016885001d1955896a7223331223164450001144b25a5274874323253856691a8cb7471acb699b786ac89ba3569e02820044a10900308c01510900b08a01542909200188a00188600188a005889001885001b144280064180064280164240064140062280182240184120062180184120162120196491000890800890400890200889000888400888200885000884800884200883000882800882400851003089000fc800090bb29a30cada13541a2d1391a8a44bb493c1aa40a1bacd43b11cb904280164240064140062280182240184120062180184120162120192490800890400890200889000888400888200885000884800884200883000882800882400889000c85000c83000fc8000908c395d122b49c298bacb24a29bb12312bc198c232bbb1cc12370224066218006224006214006858d98888e28c549550dca248500011046da08596a64ad5f2966d8e92df214c9219e9ce72065cf2ea28010a00312a444708a877023464aad0c888cc5200022e75308e42d0c2b44f728a566d94852ead93470f753890f27755008480188500508480584500aa1396777b15a325523836124447ca56a810001321c736b45c473595a484952a689bc839b716a28691b62a48bcae120c20000a20010a08010a20000920290908290920007284280004a484840044820044880004480a44440a44420a4448001c9110009108009104009110000910060908060904061090000890060888060884061050000850060a1000091000f944200042200142100142080142200022200222100222080241200021200221100221080240a00020a002242000f2000635304c6a2ea2e8c8e72ad04324c9074af0ca684336a8730482f052cec088814888414914222018221018218018214018248002242002241002e4d9d0444661158a1609d8c8001c949066de30545e2da06ae8e2899cd254dad26b2b25158d0c96a6e7811100c11080c10c00c10a00c1210011208016243286664aa506328b0e60002e82e587156ad27954ad7946a468f0d70a42d2d705282cf508532c088414894221018414000214018284000244002241002244000e495cc444498c9621a15c965c0110d40dd45e2f185626186e286cb29d0e5a55cca932f249a8ec9a72a801208011284ac6ac24e7086664f432a4c800032c331759472e96f86eb10caa650c922ee52b7484b830d785149401050000850060a100009100089080089100005100e84900ec1141133236429425c941b97830002655613a1c3b7316896318ac897ba24c5b45296a8742b875a7948ca204900044840044820042500542480542420542900542880542820564abaa90cc31ca60b31a2218911080031adab922b1661232c215d539e0d4c3b5d3cc5898cc655bc18bcd653012105225052000850400914924855565a0d1f1184889510d6595de190a840004c6a150d49f1e532cb2ccaa7116d84aa259e2eb2e25a85ed91e4e2d01140321108312284500304440304420304300304280314888891129b2a39b5d404cc9c038295c0d810923540db90b2d41bda03a451ab21b2d03b62a14a0228018222018221018218018214018a4910cc585a0a1cd51c0004dc8566d192160eacd89259de14a692885a51485d69a1ce2d63051523343a7b147ba222139679665450004841953b85a6373256268c62a8c749b617b98a1a37b4c798c21baa04420c048aaaba39b1350943ab31aba924a140000a18ca2c32c25dbb65615c4bd329c8945ba1448d1651cdbb651cd40428310944aec66662444908b3562f6001032d2c64e2730b05862b0745648b8c34f96a94ed49378cf4e8b3540850178484178850170484172124725451b76461193233a4a2589700056313849a213bb536a1852ab79c468b6427598274a8c9c7b8916a602420b44a412102a245555198d21d060a169cd8996690840004c5ca6d5960de19ca72d96b1d166870e0e52e92086ae5ef090eaa01210011208010a4015090815429248c66b0ecb44c222286a0004ec855276e958286324366310cb26f4b2f70d08a552ed790b52c09200089040085201684840aa12b741854942333318527240001857136b49b3ca7ab638976cc245681ab2ca18a796542875969602820044a10a02b1293bb94316290dd220c30dd89accc9c31a000451ace2b5ba4e254dbe5d239109a54355a8b460996432909a2bb57022105624c685511d9d488a19ce952551d8000a0c46469584966d0c9096d0e1ea4ed9d6611a8e9ee5b1ee2a678361345571762227437565885c4a000143128935a32cb25b64a628b67598cab6a1549713a98b9764ca002420b449499bbaa4215b50a12990caac333d8003a289b44da1bae1ba3521bd6614d5b410b4c0c1654dd89542cd208308000288004288000ca10a0001290890018850018890001942440002488400488200488800048803084800c82800c848000448030444030828000428030508000488004484004482007ca21000211000a10800a10400a11000111001110801110401209000109001108801205000105001121000111000f900042198735428723916b6345191273564986a5241873a1463757659a720484004482004891aaa5589b2412221d30cd9b90004890bc558aa3495e4232bc3aaa1c3948b31cadd11cde3d4631c3d00214006244444d1119ce11a4c8889152965d600015a8e9c5086de190a0648630a0d166ad9ed6b19e4dd6e6b2e18e6a010a003128e89556ac42e6245090e796ca2c460006a2f1285484d03506d72b8d58272ea4d6af9722850c7536af173502484ce0969599904888dd0d5d15d50a8001e446da0e4c91854e6c9a8f22915e04a6d25f2a2f1d2d6a2272daa00c4015114003228868aaa4cf2244426826820006caf02ac8e84b44ad70f357172270ce55306374d46831374f32c05200a891111bbb3247000027a376527589923a43681b510864b10808b0ca75c4269a7536274652ac546739c028805448acc92a3b2c09111999a4a3a10003288c1ae45c939ca1b515cd3d422c8935a2d5b43be350bc525ce0924865d0da8d58c868c9d55d11a05a18a6480006a0625dae4d952967152af114dc906258ca32adc9ae1f0508f2eb810a0031332486ab02ee266648c48503106e0002d42acb52f270b0b5678ef28904d8276a570d574924e28c5734008500189122536648391383244565617a200021953a7539236b864bb8c7a463597124819674abcb9875b8a19e0cc8e52159d844448e96625496d91c001149e2af064c55964c4c62addf1a90949a522e99324ade299f290377738b3943166618419a1299255240002b8a8acb9576946b7576bcc5431268957152b932a1c84143aca615adc86229e51a0ca0d1cd0ccd1144449800294aa4f1d06e8ec65261464615ccb1ac9519ef22ae589d2171ab090200081202322b08000688000a84000b00800280800a8800064800324400328080024080324800064400a70a08a000129085000049011848411861000051000850400851000049014848414849000514221046250a10000910008908008904008910000890148888148884148890004924200022200122100122080122200012200c12100c12080c21200011200c11100c11080c20a00010a00c10900cf2884000844002842002841002844000444004442004441004824000424004422004421004814000414004412005e4840050ca589d609a6dcd5a950c985d4e01256605d0c1a290165dc698d21d8111029110829222623958ad0ed3044446c8a6926ee8ace0008c2596e253038c56af252f432c6f4916b096a759086b3577506cb9641a221935093c1394913888b42a1ad2c3ab000319cd13a160c50a5e0c2458ca9b4e53da594abb651badc34d2e45cdb01210522504841185200085040099492492424200224100244888004884004882004490030488030484030482030450030444030442030430030428030424030490004488007ca12000a11000a10800a1040091200111100111080111040110a001108801108401106001105001104801112000f90002128763927553624a185419742913876a96431857546938538641772048807c48407c48207c488030484030482030450030444030442030430030428030424030488004484004482007c9089ab193992c28000920a4ac0abd3b14d38b4253311bdc49ab14c3cd625a99bc2b24c5024200224100244ce9ca2491499848884d84d85558000e5d05094cb22adf21669966dc861196f2f226a8c6e11ddac5272901208011248884e25024666ca691095282e32000a2acd69487912b06718e6317048ae36d24ed739524b4e324cf574c391122c30d1a8889893b12c9222b48003399cc1510da0a35a52b9a465b12c3d64e2bd34d89e4c5d5cae4540895d4d112e0e68a1a5c44725618ccd94001e1c70e8550f0906e51a86d098dd0a16e60a9b2da5d72a271ae8ab01111c7a34b750000254b723442896a925308151087b850647510879243cbc7a94633472ab62956c9e1088892222bb44a11119c1acb3d236128002b519e5409398a1ce158cd093d5c4a12b4c3db2e642bdbce455b560c68511144222c6832af232b4d6000f286964b5316e31951963518952e4c6b78eb264cae8c4426ad3c08909a222934123d1910928b38a2a9de0002b1b4c0d8d2e52162a3cde4a3d5c4a1ab643db4d10bcc59e1d43d7084420b04a28a534443796a29967111586b873356000752113845931241b9bca464c6374285c8ba753a8cb672b628ca9ac04c514e565ce4888a110ccd5e18001a0504a4d44aeb2d1d1cca04ad6a5e19cd625aa5d5ab2ead522782759645185a5b1183233a424368700062612375a914cc138918ab9342c5b6794237ba54a6798c548aa20b0729910c6286658c5c9d0a1489d44d5a540019692ea1325ee51cf1cd25f0f2959c86e056e184a9a32e4d46ae2d00908230a08012284280ac4a462832d470e72c444c66682e90ab58c8f6a00052c2b876252f047750257034c68b12ef3694b8d588f6b5308d8f64088415892422486763436177953886255197000193145b68273ca8322983a87476b5a9c42719b15abc649abc5a20de1056596c548889a99d1e285c4cc000de52ea49a0856098c58ef10971e0ea50569f216b26d1a4611e90232a888614715c6194233b54477a56a500035712ba192c7868732438986875946a4593b14a6c9bc159a2baa106100005100085100019484280004a4224000252424200224100224400064888004884004882004888000488030484030482030848000448030444030828000428030424030508000488007ca21000211000a10800a10400a11000111001110801110401209000109001108801205000105001104801121000790003129875439643265a518261721934876568753214965278347a4197204840044820048a2c29bb9b30cc119992b1248a520005a0893cb29dd53b4635ace1aa993b24c0c5a63d14290dcd5464a520241002259088ccdaa961444c50a108d08e10001d146d4b085658e6c69e55a869930a1ee65cad917230de2e61aea9823a21481491458111727b2632563400082756419217ca87b39b879b6c186459a374298365ab64a3c5caba81cddc4b059ad650e250a1921160aea4d400094c685f1e586c58de5b26b1a2d0b1668da1d0c97212e8852e296b8144435261b8822355417943437278a160001329964a45cbc59a87a88b5c514b723692b37a91c6276ba7a386ae06a18a970ddcd466248ccd1992952c91d64002084670dda6cef0da69da6dd98d15c4a252ad720969206f11689ec842240002451a0d4cdca4548d5505118e18c926c58000a85edcf1969e0d1b11ed6a5145ae0a6b194e2504af22ca62b25eb816260525383713a403b425271b0c99913064b6756abc85ba6a8548a4328710650c328172c071a427ca21249250a4872f4a26b22646c8ed16d542c4caaa0003842cb6f06d5588a7593750846c9236f92b0f685366502e9358f600888a341525e000013465d1aa131d3cc921aa98da883c0390b85db80b2561dc491c26352993462a534521066652c430aa2444690686c83496ec00030a308a7664af531734eb258e47282ad596d2e294cf96f498d4c1199aa34c3d208889cb9c1b113a4500043a935e1b18bc0acd14d0ae4d61db1423a532cc5a5ae133ca5d210ec53242668b0ec2882a5756ec70734000e48a578a953795290c65387062ad16f0942f8cb78cf42426ad501a331d29c51e0a4d0c28dd8914d9229380048a3513c2b55bdcc6645b5b431892c3ca18e22d11ca3ab98e2d506aca5706f38e244426c314311544e8c0007168b5968a54eb72e52ad964e632b048c2f0779228c748c3315024a2857815696488319362352b36416aa7c5000194213a27289c794b16a6b8a583cb97897b4c5523a174bc65ab0162088e91d949992544cdc9de0d500011484c6608619dcae9a8d6ea6d86125e949a521e532c5668e784825008c24208c2900042820042500a42420a58a11082312909080089040088a014889014888814888414b122200122100122080112400c12200c12100c12080c11400c11200c11100c11080c10c00c10900c124001122001f2848002844002842002841002448004444004442004441004428004424004422004421004418004412004448003e4000c4a61d5ca5906614994d1685a1d4d0866905a0de988de50929c5a1c811202a22082311082a11200c11100c11080c10c00c10900c122001121001120801112029111029110829e226ca24f06ea2ee888600064a49730c99550a9994d3250a308e6c254f2d6e277314b2ce5632408881488841491166a8b45325391272633347867b54200018417563624998321b24cca8a36b71c95cb98a97c54ab589ba76aa112a51abd92c33888cc11123b455b21d0001da08abc50d9a5960cc353595144be1a2e29c353bd2a49e64abb5602222768b74ae00007548448e4912c4866b362a210e051900430214a8f246d796b28cf9274c98acf3c048411850400848414994924943b122214c909c3b0e658ad895c3b1a8004131a9da54e5ca62c64aa6253094c538dd139c1d8b3d2909a2b3d602420022410024496189e5450a04ccd156689d84000490e0ee530ea5a545d2ae98d4a1851e965da312dc66c9f1aa2701208011268664442ad0b484346a6eec5680008ce82f07262cb653994e50d2b3596e3426a8d0a5134cb539173c1111228a8b408ba3b1c9c52dd320004b23c392c13c9d24923414639c8d5b2da98b648d9a3e51d0add004c72e89275062222664648c4518eac000aceb22e76a389486399518c897344f04cb566570af328c4f174c11110b222abc2c5899b9a0aca4b8cc000328b1995e1431d21a94ae45144ad20bbb24d65d35bcd8e4bc553044ecb68b6f5314226684cb0b346f0c000f4829184842b62a6d278d36375138eca2f9512eb66904730c54c211082312464488a86f0222826c6f28a90d44b2400070acec498436e28797572391734b0e6c515948d2ae317394eb5008a091912a2312ca40a41bbac88002c339b3511895d3924e0a9cbcc362a1c53de25e28cd3c9c54d082900044a492490b232aaa9b9190954399c2233cdca3900023c0c2b1b53ae29924da2d58d1bde0cc30b964dd14c20b64c1e556024200224100244492cdacdd4e84ccc9dc994a440010a05668da0eb071ea1d92add4ca1c525ac9269a6d2146e0966701208011246664a8422502d42712f15750c000ea8cec936628e2a7462b936344f138c8a4f14d731536c856b33c19113231a8e088bd11b92a13a3400021c30bb1290dcdb4665a4d49c1955a2be4a1bb528bac4d5c5d50046e4888870b4c222646650b2af50cc00104ca338684330286d74d62857952ceae650b53538eb176f5934c15548aa29232221a091142caa9c8dc0000c9bb1b245265ba95355c3d9594ad389b6438ca2b9d8c65431d3022226888af30934644508c8ed0a74a00046b52c2983257284e3059162f4970c6b36ed91476b4cf86af14c2aa8a21239b345a418cb955231d313c40001d928c2c92c53d24ac23d44e351e4d9398b5e4b26190b8b5e3d508445cd9115a290ccc88895e59258e6940025a05ee8b04d8a1085cca6f05eae250d5959e6b1232d69e296ea055527862b9b44417861aca8373000789412cb5a54874a9bc39c452ba63971c613c832b67213659a12491111ca22bd45b8b09b2a1b234a2cc3d0003c290e49510cdda138d45c609b263ad339c24e0b1ae4d9ab45540888b0e472d244430e2b586cc70e6000e368a36c5284d095371943886d6f586b350f26b8f70426ad3c1989c923432933129ba1a1a8a930000a148bdd1b992de4c3150acc4b2545bc62a539c8945265d3ce062d3484f4b050566b6868e688ee000265023758e248b058e58cb2d2e90774d47712a8ecb136b4d38318b22939aa910bc99c4c628ba5c310000b3a09c264b12d391d5bc14b2dd2651cb420ae48dd252c3e510a2224ee8cca472c6aa870f0e9734a000690425163433178eacec3534cae64972476e8a719574d29140610000d10001601000501001510000d0100ed01000481006414114000252092024092000228248074228074428000282074242074308000288004282004288002490900e90500e90900009101189041190480e9050000510118504118a100009100089080089040089100005100ef91111222236483645a635900093154c1827a274192c71b2835c69b7a76b34a958467b8a583a546b9c02820044a09201d08a01d0940230a081d09081d52849009c250074230074c91b1420d3b544c888b9a39ac29b1200021912cd10e4b5d2ba8c90bbc1b5a4e2c1b55a6343aa5d639b40cd4014104618804c12803a11803a848889a1c594ccd94585ea10e5400060a512dc9b0ce324ecca295e462ae855d219866951d5ed26b27009201d08a01d10a00a0a081d09081d5264c229070eaa42e2c64c8a4d4f12ce0006c32956b8350277136b08256c6f52e7450964f374b924b0c8f4c2412103a14800214100265208a01d1290910c4455a54985b30d24861eee65968e0000c90dd6d325e8522ea22c519472a0c9e4a9d971a54deea4ad699ec80a08280c401d0a401d120801426666a50b6c2224b0acc250e940004a28896c6ae352c6c6326eea513974905572f8f152d193482f3806040e84500e91222394846a65551453132742168796000793b4186259c543b769562cb71a98a7168c3a4c781b3218baca602820742280748a1240231208231210230a40230a0823124001121001120801824444222268c68b506b4c6000e64aca8c562f62f852304346b6c90f30f59292f0d4ac6b529128090411890811852011850411890800890400b12661333244283a51c2730006951417b8649ba3c446a934236785298a582a5b7157b21898e02420742820048a33a14689a7c5522297635834186844795600023161bc5324ca8b22554398ca679b941b87aa89b6c7135a9c7ae028209c23007428207422807509888baa1aa1a9114999bbb255800120c0b3438965511c4bc0ba9a5b54dbaa4ad4c35e24be2db4c082420744a444446b3934e9222234a968f66c8c730b0000b430d6504356e390cf0c42c7692b58f286ecb5286f6b95138758085013092222664999351111a97374b57365000761834a252194c682961c2b7358ac43b579a4783ba584a659e08888d4585d8444c61520ee111629c00160918d29886e6cc9e6e9c9da32d2966619d44d966ade62b28009081d124670330f902d42286a8b296a90c464ee000482ceab8e62956c58556f2d0979470352478eb5136c90ad34c20c20000a20010a200032908501204500e88500019424404814404842400014404a24104841400024404a242048284000244002242002241002244001a44444888951d51e5d50cc002504ce1850ca88e064a04add6f2251aad1d72a619d661a8da9ed65812100112080122c685104223794c6834e352eaaac000f9088a55316f718a378a2d374e4c788cf346514e492c6426ad4004500e8998724442acca698713331265259736a0007b8413c4bac59436ccb6435a2b8971c25698b71527a9821365a8084807482807484800048808c48208c82800028808c508000488004482004488000288074228077488889999aa3aa3c22110003c0911318a2b49938c9c09d2ce5ba432a653c5b4bacb53545ac809421a159455c2c8908ba429e3334b9b62aa38001d0b8bcaa0b63152b18b15dc3a1ce2d455b94ade41a14e455cd8011403a2488896d0c64d850cd5a291a51959c001509cc6ae08daa6c9e731cb0e52c56a1c52561a19e9522a4678377941b64854424385372311899a6a756000b31821c65749718aa781292b349c7a398b65426ab5c2536ca8124825008c24208c2900042820050a2bc4393a29672c111146225383576a584750006a14893b187c327163b1a3725b964a85962a8cc859b475b9c4a7b4082407429008c28208c3100742900742500758ddb8934e450ad222150a9bb000389122455a1a9ce3c4a2db4e53b4118a98d4b3d2dbc31891b2cc01280461210461410026512921d1baba340888b229b5c4a541b14800128d44d610c3d8b93965ce2365d1abab25e4e249d5c243cb2d55012803a26050c69c50c899ddc8d622c4d94001049b21aa61d49d51e28b1ee44d968c4932e50e6e994e56ae68389918a267617311159b29486434645768230003815257b914ac4b76cbba2416973528289bc3a7465a3cc8a75b205110e4ae558d498e55846df12330e2a8ada56c000984622ad2729f0691add1a4c9c56ce595e09624c9eab21d6ced84148002252226c3a4a594544733111167a92486938590006923b18a23b1ba17c9a821759a8436b4b7856c4bc6587759c2ae111064c99cd5488e85455b21d8edcb0000d844a22dd0af11872dd2a7258d6ae8f1a1e5624ca9c6926288188207c73663147a043b25521b30269991270844858a36a7b8165566325710483a4cb21b37c02c605a211a08a2dd234b111131d289dc3abbb4ca0002a11c0e4d093cc154bacb8b45a1d63a0c2b4b1d5ae45a1b6530626c448a30a4ee46a8ccd136b0e0003254628f706578c4af4d308b592f6a27093903596d34a930003 []
private def s1 : State := ⟨[3840,240,15],(readVec13 [0xa08ca22509282940c922489242920c8a2449222910c862429212908c6223091828c0c5222891428a0c4a2249122890c462229112,0x808e223109882c40e123089842c20e0a3049822c10e063029812c08d222909482a40d122889442a20d0a2849422a10d062829412,0xa00ca024812209084822409202900c6022811208884422209102880c222109082840c122089042820c0a2049022810c062029012,0x10886203081820c085202881420a084a02481220908460228112088e203081820c086023009802c00d202881420a085022809402,0x4089220908482240912088844222090a084842221090608284122088a20508282140892048824212088a04482221108860428212,0x2221108882440a121088842420a0a1048822410a061028812]),(selectMasks 0x348ffdf3e3ffff7fcff8 initialPairs)⟩
private def t1 := readTree 71 0x2228002224026222044cc49002448802448402461000451000c50800c50400c51000450804c49001c45001c49000448804c48408c44801f98a10048a08049420009220019210019208019220008a200591200390a00391200088a00588880590900390a000f3411005484001444003442003441003444001442013424007414007424001244009242009412007414001144009e710800308800708400708200708800288800a88400a88200b04800284800a84400a84200b02800282800a82400bca8090098088112301200901100908400104400304200304100304400104201302400701400702400101400b01100b012007014001e608201248000640800e40400e40200e40800204801204401204201228000620800e20400e20200e208002028013ce10000d10001508001504001601000501001500801500401510000d01001d00801d00401d010004110024108027941140001120121110226424801024401024201030800028800428400428200428800028402424800c22800c24800024402424204422400fc8508020504020a10000910008908008904008910000510028890018850018890000450028444028848018850007920880224200022200122100122080122200022100921200320a00321200012200412100420900320a0000a2004f2884000844002842002841002844000444004442004441004824000424004422004421004814000414004412005e6210900310a0000920040910040c20000a20010a10010a20000a1009092003092000091009c2850800048800448400448200448800048402444800c42800c44800044402689210001110009108009104009110001108049090019050019090000910020908021048019050000510020508027944200042200142100142080142200022200222100222080241200021200221100221080240a00020a002209002f200035304f2830c634eae68d84a682c4a712e6d4e84a3030ec6a853684ad30f41090019050019090000910021048019050000510020508020a1000091000890400891000051002885001f1111122224664755b74530003336c1912ac72814a692281bb45973a8687c4ab359457869a59478bc9e1061000051000851000194844800c42800c44800042804c42400c4280018a12100112080112200032444002442002441002444000244018424006414006424000224018412006414000214018212018284000244003e5108001088005084005082005088000888008884008882009048000848008842009028000828008824008908003c80010c3b1aa48ba392b614559a4948a2c1bb0b1c2152bd2b11cc48abb41bb024200224100244c888d94d14d1adec6510999555000204462514adb0a12ee59e9d498ea1d2484d1e6a2dd8f22a7144e5eaa01090031284240404a122236673883a137625552462748b40004114b28a2c95165abc8956585324618797bac3949a738cb396cb7aae04820382900384240303100dc482005488889921929bc2993333d004d2228239489d342308b55e40a9c15a53c995c2bcb3e595a91bcc4c024201c24101c14801c21201824200224100224104021202104888844454dd150d158e400158d1a9724905d06308608a44dd662d9d6e29a6d0e71e20e6da9e584844805044800088a31aaaab91c90c1121bca45a50a393000609c2d16515a8abb44bb2dcd1da6309543944da1e0a364db1cc3d5d8024800824100814800814400824800224100214806c14406b04cccc8889c56111505960001905509944d288cad2b2e5e4e1c72da696a1c65ae5961ef2a5e065821200320a00321200012200420a0000a20041420001220011220000a2034a244446666a8a8ed2822000f0c2318ca5262e62845267052b968f0d548cb916f28eb756c94b24242120162509200188a00188600188a005889001885001886009885009884801c92222385365371137b466889aa55000841427982bc6a962b681c1a6631bc547957349cb3879ab5159347aa8044802c42800c42804c42400d09111a223bab408889bb1a2a3c51800132a8925b90b25258cbc11dd349d645e3245d4ac3dd4e454b9b2d2106668ea5439424446d06886e2d48b2d8000ca30ca70865797344e49858f506f6292b952cb1636d2f2314eb75c211200a10a01310900310a00a10900b52428016424006414006424014224018412006414014412016212018248006228006218006228016224006214007e490800890400890200889000888400888200885000884800884200883000882800882400889000c85000c83000fc8002190bb22e4995c20d28b9b14c93a9a440a9a33924c2b089c33a93714f08668ccb28d02224744e24eaf740008a47056718eb3262c2c77438c84f12ab28350e98d74f7250b548003 []
private def s0 : State := ⟨[3840,240,15],(readVec13 [0x9444a125052819244912485241914489244522190c48524252118c446123051818a44512285141894449224512188c4452225111,0xc446213105881c246113085841c146093045821c0c6053025811a445212905481a245112885441a145092845421a0c5052825411,0x940490244121090448124052018c04502241110884441220510184442121050818244112085041814409204502180c4052025011,0xc406103041810a40510284141094049024412108c0450224111c406103041810c046013005801a405102841410a045012805401,0x24412109044812241110884441214109084442120c10508244111440a105042811240910484241114089044422110c0850424211,0x44422111048814242111084841414209104482140c2051024811]),(selectMasks 0x348ffdf3e3ffff7fcff8 initialPairs)⟩
private def t0 := readTree 354 0x2006a84800248801248401250800248800648400648800248402644800e448002444026ce21000611000e10800e11000511001510801609000509001508801521000511000d10800d11000510804d09001f952040010240090220090840010440030420030440010420130240070240010220136708000688000a84000b00800280800a80400a88000680800e80400e80800208801208401248000640800e40400fca10900310a0000920040910040c20000a20010a10010a20000a1009092003092000091009c2850800048800448400448200448800048402444800c42800c44800044402689210001110009108009104009110001108049090019050019090000910020908021048019050000510020508027944200042200142100142080142200022200222100222080241200021200221100221080240a00020a002209002f240028652e4b112c2eeca84546cb152286eb0ed48632032ec6b08690d52e8085001894424006414006424000244008412006414000144008142008284000244002241002244001840000c910c98c945ead96665c448d01db2922c01d2e02a0c5e8995188f121686d688dd9ac9462601208011262ab112e2e4c8c8eca34a9646660002c550f2ad64d14e6f78c6b96a326944a29152e5934e293890654420c20000a20010a2000329084801885000114224006214006224000650908008904008910001922200122100122080122200012200c21200320a00321200011200c20900320a00010a00c10900c142000122001f2884000844002842002841002844000444004442004441004824000424004421004814000414004412004484001e40004a5a0d21588dd951645ca960c9065d9d950c8626850de14a9e50dc012100112080122291624c34c39809181540580c652ea5666f3572c76552b251968c20f0486a20ce9508e210a6d82b09440850018948442030430030428030424030490004484004482005c888880001b1aa2b5e2b522914bc211da0dc00821e038c00c9ad23c5b42b1cbd2a3b1d4b42d5ccc0221018218018214018212018242002241002c400008895950e2d4dd4d0465e0d85a2820b10b001ca02ad68e50951e9a264d51e998d52e6401208011229743102e25608740f6160cc538a6468042f26d130ed0f24cea210e46c9782094b970b4d614493408480189421202024a6e5aa0d84d109dde5556910cc6986000048959225cd6f15d25d150dda860a6d4c6db2a32c66a18e2d8b2a81090101222224468f4ac0000ec68d9564cb1326887042a210f84210178116b4c8f92ed674b4d6a46f4aec853c24224000250898c122414b1129119cba2d32ba4530001b0d614895e0a1addc89bc2c5e4bd23412cd233db9cd62d433e5504524aaac902862946246f26ef0000a2c8f62c4b972a54512b5142728f0d8683530d971388e6d57380bba05d11b1c0b1c029a93930e014cc882a2db93c62b52c3d33c221934082b9db1508461da251815d006ecc2222686b055284aec4c50e860008f2b662ad56342ed338318e6c4b0956d2550e68b04a975731402421201625084801894849000c45000c43000c45002c44800c42800d8888ac42dca921a33324d2441399800091bdd48b4634091dc0b3aae24d1bb114ae5d22565bc9ad215bd10218006224006214006644444888dd0d9e4e5cd299c952000211957188652c4926605ac4d1e9a26ce1d689e4ee295d8e96e7010a003124862462424c6ef0e8cd322236aa9200094a6b82c8eb2f0d50eb2306559168ca4d795664f138265579440848018922354449856784113573a24573628a0003611195a21bcc468492c6b6a358b7b8497ac87523a95c697ba41232224546a8c71496133157153452a20009466b2782a57c43a3ac9c859128376a17584b3a5b9817c6b8a41998a108ca6dea86107070d0e0c001214655b2da931ea6e8eed4670ade16884e1cdca5084d59e60753426421291222355343415800018776a62872b6b6597b9989234a1856384a51b43a9147ac961084801885005084805995b614135695b1172283479468aa5453200029347cb921a612518a2c618ab6739a5498c73b57c4867c38ba82c28d50445b24e8850002e499d90d6220de969d672cc6d4418414ae8c9e5193249cd4819325da90a78508400104400304400065610000d10001601000501001510000d01001d01000481006490000c81001c8100059412400612400045061000051000850800851000214842400c4280008a11200310a003112000328484004482004488000c9110009108009104009110000910061090019050019090000890061048019050000850060848060a1000091000f944200042200142100142080142200022200222100222080241200021200221080240a00020a002209002242000f2440208650ca26f092b50acf46c32f0068aa62d280f12d14e28ae92c6e009080089040091147b1261a61c3047c0ba02c0662985253839ab963c2a9927bc64610872435b0814a731047ba6c1574a2042800c4a4221018218018214018212018248002242002241002e4444400009895319f298ae0ce5d50d0805e2c42d71c42006ca9d1661a158a5e90adaa259689266011080c10c00c10a00c10900c12100112080162acc4224a4a66f30eaaa288020e68654ce26e2ad3906d10a256c17159204e59315656c107200904008917731a21816604a30860702c2995a234491b7468728b8746c75108723640a215cb0b3a5b103659a042400c4a2c936a8a6134427779555a44331a618b0001225638b7454a57274594376a1829b591b6c3891cba863896bcac0444d554dcc89c909a52254d259e80005a112d604b14946ade88b2a5e2d8cda52b2e10ea5ecd6da3280484480004a14735555623921622438b49b4a14827000613879ca285a5369695c953b4c812a7b26714c8a7c4b83ba917aa19992485d5248ccc9205d6d204400049cee55d8c632994ee272a2530aadd68a1325d6e312c5095a70293926112427188b34a5161447380003b65a715987691a8b89c7c6219543782c41a6b52437462b5aa00dd984444d0d60aa5095d898a1d0c0011e56cc55aac685da706e324d896129da4aa1cd1494d2eae62800a10011292421200625211200310a00322849000c45000c43000cca9bd23d35b108891119aba2c2488001c34b3a194d8c1933990cb52c5e0a492da4653bd6235ad2a448d10228006218006444446196cb28c00016a18a18d5e5170c81e5841e05eac41f2c6d618e90a5a152a15a490da4d2ca6810c00311200310a003325244d07274e82228ea8c86674c0002e4aa52642eb56e22d0e6495390d7730958a8b74d12691735380850018916362792a285144b37b3b395122460004115bc8a642859a6469c977239514863827a38ab975ab3587a2042400c4929b39a3aca98888aaa999934bb51400041320a1d90e54c28e1c0db53ce45b3a95ca51c3ca56539324d202120062515548466dc984c8d5245aa2d0a0dd8c0012204f2594e9e866ed97322c84d9165ca9e51adcc925e9a30a9840cee47654858178a34c30836022906f3320aac2f70ea35875150eca6c42b0086e6d64819182416546c94c1b212a954d49b20c48c2911b3800196420e2d43dca2dd62b593544d9b8a44d0b1bbc8a190ab4b090848018850051199a7176443281784669139b5535812670001232ba94975576b4375c54c598463821a6cb8c34b1aa82c9ba8042400c4bac30d339b2b4b28922251cc3bb8800091915be1a35252be20acdcb51c5e2bc0d29b248c192c5cce1106888e2b256f2ce462ac8cc24f2a00024647518918d6942c70988b2d50f6e572a356ea3273744b3c241480021420024524925553a84273b691116ab428683c298437600012ac75a51cb98b1519bb5a678392ac446379c29c63847364725ae09650844908cc59ce52ea952059c0005655b2a14f28c671ea0e25094e05ed9e109aae6d09da90ada78a95388833222a95211122c36954aa40001746c426b81c581a71b27837c5a94b6379c546c35b9324765a4089c8551046614444cc8d91c96269a40014d1db050870e10d9eea2cdc66e16992a5e2d71ca6eb1aa1ae9023294444ca3581113295872a57986620008361b64c21a414b671426c978a63573285a98abc795a7395ba6111ab22220c12d4089cb1193b4cb5c528001d30be1258ce0a4d38da52311e455abd9ac62b193c5c93b2c5302b242c682326e8e4cb444a6cf00006f68b96556ed12951952f88252a6f0c2b18d2a2487502573011c4b555362213bbcaaad21c09b0dc0c0000c912b55c3a29d2be3a2a1bb50c14dae0c49db589e24dc311d40142002252563443072a888cccf5262a55270b3976e8000276af7596d28d09730498d182e74443590e75238a4ece846b540a1932b5423aab108a3b9b39d42a48000a1194d340ad5930e5b8e4dd44b621c3cd3b5c9ac45c921cf0acc492904662226ea6868aa8f6d120002ea454472c2f789022d872ce94b1716f952a995704730d53c2a9a3dc34339111329d3cc088b1d4800289a255c3290bcd891228e634bc51a3c5cb54ab1d43ca1dcf09242120062468450e12115d5110848dd861489a5d8c000da54a520509f2c9f1c56e9d2ae164dad8628f2630de31a696a010a003109003230684cf8caf2222268954d068500006f24b572d02eaa290b43648d8f2644eb674d314998ec5313008480189552518616346118477283aac943700013452796451cbba739254581679a4b3a8b392a87668b92a9c115565e0989c4ccd5921e29088c60dc000652daad594ca0a5a872ce5c84d916b21e8672f09d926a1e8077684353a19c5284292b33ab1841617520004a863c63875a7ba9596a3212b784c21c594691b48321657a620900384ac20001a20002a04002a200014292482500382480382900042880042840054a494a9422225abb1b088993a9931942cdb40000c1523c0e26238b0b24b4d2d939cc562c5d4e1929e5d3e1ab5bd602410022562904885d8dcc845d11c8cc959400055aee3104d8c9218d30e6a849ed5a61d6a26f298a525e2d6a782222471453471184b533a8a69675000571662c2ba3b9325ab6862841cb75937846ac9149c58a3791a00c8dc44449d491122496a4e5dda15d0000d699ac4d15a054f20525c654a2af08e6db212a4a1d9e4b12a901489155c1412826a637773939b234600042156859637a57827c6a57713952486493cba28461a9b31bca40250038248038288004284005091141a9a343cac8a0ba39b2d425b5311c80030a0e5990de41b95639590aa5449bcc5ad362a343c9c2e55cd50142002245594650628a190ccda216649dd29eec94a69000051aaea54e2d522de4f0df0c5a611d4a30ad1868b256ac9f1ac8a116599cbc572ac5586214433349343734628000182739715b2a921c4562386514ba8797c586ba4ba968736bab21209200e0a20010a100132915548c5e1da0445d8a91258e5d30ca6440008d96e2944e54d262ac716de4e109a25ee8905f2c9a9daa2f2a82222945717163333145ab97611588000546a4b27231639a2c3bc8c8c156179845aa8b79567984b69e024803828400489131e2253c43088899323d214a9cc51380029b33dcc10a50a1d5288de2654dabaa649b12dbc4cc11b3d202226acd14f124844b3736c670c68f88a80002847190a250e6d4343846b4ec92b712a98f56f4d29726eb4c241480021420024508894a1a335d1c44195bd21932bb14e2a2b800091bc658c323238c30d54c56139aca5ab4de1adcd6239a95457032c655504852370a6eea7268248d0e000366cb8c8f05534ed6b4f78e472a290d29790c47828b47134005080089431550d8e4712aaa7226cc8e82f2f750600026c856594a8c992a4d8a852f143670e55722f16d887136b480cb3a22291da2a9bc1a1a38bb2c8000b9b115144ad64a5310c5b31a58ace390c349dc41e3accb02b4c2882e5169986ce6c652a910b2ae46800028d4536f591748f391714662cae912462b736a32cc7458f50602007d02001114444438d473670d0226d378b888836b592eecae86e00030649242958b0a985184a6d2f0356eb6c934d572a6f4ec7377411092a8d9b1e2443c655ca232bc4bcbd21d1800091b5d59464a96350c15498bb2565e4d230ab1bc239cada5609520001502001502001c82006482001a94829000c25000c25002c24800d0a421201625084801894849000c45000c43000c45002c44800c42800d8c44288adca921a33324c20c1399800091bdb5430c8d1358be33aae24d1bb14ae15d2565a3c9ac2159d102180062240062140066444450d5a9dec0002d9d1d69952249148c329c421a0432a01cc59268ad5924d6e8d9e528a5d8d4a7010a0031236964ea5251034ac6f06c74a2448c000832ac5077250b0d548f16ee472a290c745838b468f32c6e39440848018932315517812645772b8499ab586943000326141b9376b537a89c59c8749a262a345b76ba1894182c4aa4132d5344339a212bd94c9421b0ad8b8c8000a994d6253c644babc4da1c310bcdd2d8d12e30e31a1235e1d309554304e6866266aaac2450a200024ec8c87746530b2730aa528d9502f662a8d71738e84f8d2c210900b12842400c4db4c445291bb089b2bb41a22d554920a8000a19615c20d0b95548bba429b3cde5c34e29329e3dcc9a2e1540212006255506d84a1cc4528a9655cd9d224c000590cb22c945ae95e16b2b1c5b10a4ea2de4b11e0dae50de70514aaa622835637731134958986770001462292c716aa71421757bb843965394b58ab8395438cb99e024800c4a4930d13b9e1aa51999222d2cbb44a908b4a40000c114e5259be3a0c60da39dacc356454a8b5d365ac91aa133d60eef7084d78a44430834276d27086600090b232cf4e4d9536eca58f626a91475708b74328c426acf3c4c213b92930cc20e58b0e1cc1a9a1800244d96133dd633dac2b2539b60ca409b94559a8a5109ab3cf06c4e892518c736f2c2d092aaa2271044400026a95589036a8438a318a4d7526f128ce6d2f79144c6f594c27835996ca6a12318b5a45872536614390001342427898659b6ab91a4965137cb65a327c18b72ca4328a416629d18e9904a64a0d215dc5acc00050c8c8961a45de5a06a6dde90570da132ad71ad0aa14e58482900344a4908500689421201a24888c510546da9044eda95d1da55e280008d5aa6f0866d0c9e092dcd06b25a2d5d0629aea167261cd969010900d12c6a693144442224a6450c68e920002cea7685862902b4d4e52b2914d6f8d134a6f7528e4d71330084806885006919168a62a4755a453421674333100012582384c9532b317c155b6ac4b87196a7648b79a4678299811554864989c4cce1905299088c5edc000672a209594c9eacd4f2f15c85a5216ade5daae05191ea62800661244232b05851ab13140a23648997a780559c465bc4a65a6884621480357b21a3c81301b27c39e0452d92e694a20858b0a5ce64ddaa0e10800050d972adc62606a6546a708d21f195d2adcd6ad8908d95e984c26d135948e9088c4246aab26ad430444000326f65596c8a4af59688a5152f8263134d197462f650f274c332c421ddcbc131211e0cc8d8a0ae3800229be1bdb5344c55d4c58b891aba40a9254b521190abb4e10f290d4c6a44228aeae6cccea99424730400026509917522c6339564ad090a2e5727752e858b6ecf4879502a4000212904a0058490059122221667548594681459333467a3b379813578000a1863b921a76a72c32692ca495178564bc91bc34857495bc8b4024802c4911164dd1e2b8888a55449aba1a33dbab39800421ca8b290a3cd40b10a5961c2554634dac6359ab9cbb5e5506364ca4f09326ccc316368a4e8f1547868ce000268454f18ceab92f12d356e306ca82a751643491856b269582190a10a18a1962e454bddacb9d330c564b3410002bc134c5e3e532d35b5c218d4c39a0ba94909a4ad0923dcd80829000c25000c25002c24800c2480294a10900310a00a10900b331062a76e72482250a48e50c73294ad4e0002c8b591032c37937231356d144e984c756ea86574ae648ecb5008c3b2b91a4bbb8b289219d4c2c330000aa115638ba35c991a3521b8c2d4b4de4512e421b454e2dcf12a6227104eb2f6b046488c2e8b28d59064b400028d597859630313703549846ceb72f5730ac64f56648ceb582c42000c22001c22000a22002a42000a22001a2200072b08000688000b00800280800a88000680800e808002088012108002088006088002ca0920030920002293326aaac570ee95783510d4e34650658ca883678000434ad38eb2b16f730e72f025286cb6550c386985568c2f46c978241480021420024524469022224e46d2cf4884766aab2cb0e000950b0294b76298ae32a38567530ce4796cf4c46f310658d348062004052004113335999a614182417a6717a60003284857396ab932bc1b8ca7b685426ca521476b485215692082801882401829001c28401c48800448200429001828401a09998c3a0d0932aa943a10002130ae41abdb4d59d4e1bdb14c2095ca3c30c523891b2bc5024800824100814800814200824800224100214800a14200b04889044c5918cd61d166400084d15a89f06064b1ca465ae9cd215e166ce11a9d28ed96280a10011228a6ef50c56a24450ca6e732392724c001082934e850c4eb6cf934d06e2a4b71946cac77834926374048aac91b5c12119b8b3abab225a0ac1b9000092554329a621de65464bcad590b1c9358abbcc25bb544d20952000150200150200199694453211769a887891b433225b5a763cb57c3460001248c34812218a138a24a697cb5439ac65b7b697357b9a65b600000888c50c558d9d6a2d1d452e0ad3185682665d8c60819f09c21c81828d2e99606f116894c629114c6e2b077711245699a183a55713224a4693869834500012458678b2156769a925c738a4b3186a5ca439b6b39428aa059908d1610a28e08dd046eda11c65d9d699c44000c97298ae4eae5ead95c8e6059520cb05ead224526145ab0 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 4 0 s0 := by
  have h3 : Valid 4 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 4 0)
  have h2 : Valid 4 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 4 0))
  clear h3
  have h1 : Valid 4 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 4 0))
  clear h2
  have h0 : Valid 4 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 4 0))
  clear h1
  exact h0
end SupportCertW13_H44H41

open SupportCertW13_H44H41 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H41 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hle4 hhas
  exact SupportCertW13_H44H41.solveLeaf _ initialCheck_H44H41 SupportCertW13_H44H41.v0 L hsize hlin hL3 hle4 hhas
