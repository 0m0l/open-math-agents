import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1` (`n = 13`, 1x5+only3+ex2_3disj5+no2R).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H33b1n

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

end E19MaskW13_H44H33b1n

namespace SupportCertW13_H44H33b1n
open E19MaskW13_H44H33b1n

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
  let tier := if m == 31 then 40 else if m == 224 then 39 else if m == 800 then 38 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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

private lemma hne_if {α : Type*} {p : Prop} [Decidable p] {a b c : α}
    (ha : a ≠ c) (hb : b ≠ c) : (if p then a else b) ≠ c := by
  by_cases hp : p <;> simp [hp, ha, hb]

private lemma card_inter_eq_one_of_le {A B : Block} (hne : (A ∩ B).Nonempty) (hle : (A ∩ B).card ≤ 1) :
    (A ∩ B).card = 1 := by
  have := card_pos.mpr hne; omega

private lemma inter_eq_singleton {A B : Block} {u : Fin 13} (hu : u ∈ A ∩ B) (hle : (A ∩ B).card ≤ 1) :
    A ∩ B = {u} := by
  have h1 := card_inter_eq_one_of_le ⟨u, hu⟩ hle
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have : u = y := mem_singleton.mp (hy ▸ hu)
  rw [hy, this]

private lemma disjoint_of_and_zero {e : Equiv.Perm (Fin 13)} {A B : Block}
    (hz : (label e A &&& label e B) = 0) : Disjoint A B := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  have hnz : (encode (A.map e.toEmbedding) &&& encode (B.map e.toEmbedding)) ≠ 0 :=
    (inter_nonzero_iff _ _).mpr (by rw [← map_inter]; exact hne.map)
  exact hnz hz

private lemma bit_hit_of_nonempty {e : Equiv.Perm (Fin 13)} {A C : Block} {m : Nat}
    (hCm : label e C = m) (hne : (C ∩ A).Nonempty) : (label e A &&& m) ≠ 0 := by
  have hnz : (encode (A.map e.toEmbedding) &&& encode (C.map e.toEmbedding)) ≠ 0 :=
    (inter_nonzero_iff _ _).mpr (by rw [← map_inter, inter_comm]; exact hne.map)
  change (label e A &&& label e C) ≠ 0 at hnz
  rw [hCm] at hnz; exact hnz

private lemma count_and_7168_le_one {e : Equiv.Perm (Fin 13)} {b₁ b₂ b₃ A : Block}
    (hb1 : label e b₁ = 31)
    (h23 : (label e b₂ = 224 ∧ label e b₃ = 800) ∨ (label e b₂ = 800 ∧ label e b₃ = 224))
    (hle1 : (A ∩ (univ \ (b₁ ∪ b₂ ∪ b₃))).card ≤ 1) :
    strip 1 (label e A &&& 7168) = 0 := by
  have hsub : (univ.filter fun j : Fin 13 => ((label e A &&& 7168).testBit j.val = true)) ⊆
      (A ∩ (univ \ (b₁ ∪ b₂ ∪ b₃))).map e.toEmbedding := by
    intro j hj
    have htb : (label e A &&& 7168).testBit j.val = true := (mem_filter.mp hj).2
    rw [Nat.testBit_and, Bool.and_eq_true] at htb
    have hjA : j ∈ A.map e.toEmbedding := (testBit_encode _ _).mp htb.1
    have hj_ge10 : j.val = 10 ∨ j.val = 11 ∨ j.val = 12 := by
      have hchk : ∀ n < 13, (7168 : Nat).testBit n = true → n = 10 ∨ n = 11 ∨ n = 12 := by decide
      exact hchk j.val j.isLt htb.2
    have hnot : ∀ (m : Nat), m = 31 ∨ m = 224 ∨ m = 800 → m.testBit j.val = false := by
      intro m hm
      have hchk : ∀ n < 13, (n = 10 ∨ n = 11 ∨ n = 12) →
          (31 : Nat).testBit n = false ∧ (224 : Nat).testBit n = false ∧ (800 : Nat).testBit n = false := by decide
      have ⟨h1, h2, h3⟩ := hchk j.val j.isLt hj_ge10
      rcases hm with rfl | rfl | rfl <;> assumption
    obtain ⟨x, hxA, rfl⟩ := mem_map.mp hjA
    simp only [Equiv.toEmbedding_apply] at hnot
    refine mem_map.mpr ⟨x, mem_inter.mpr ⟨hxA, mem_sdiff.mpr ⟨mem_univ x, fun hxU => ?_⟩⟩, rfl⟩
    rcases mem_union.mp hxU with hx12 | hx3
    · rcases mem_union.mp hx12 with hx1 | hx2
      · have h1 := (testBit_encode (b₁.map e.toEmbedding) (e x)).mpr (mem_map.mpr ⟨x, hx1, rfl⟩)
        change (label e b₁).testBit (e x).val = true at h1
        rw [hb1, hnot 31 (Or.inl rfl)] at h1; exact Bool.noConfusion h1
      · have h2 := (testBit_encode (b₂.map e.toEmbedding) (e x)).mpr (mem_map.mpr ⟨x, hx2, rfl⟩)
        change (label e b₂).testBit (e x).val = true at h2
        rcases h23 with ⟨he2, _⟩ | ⟨he2, _⟩
        · rw [he2, hnot 224 (Or.inr (Or.inl rfl))] at h2; exact Bool.noConfusion h2
        · rw [he2, hnot 800 (Or.inr (Or.inr rfl))] at h2; exact Bool.noConfusion h2
    · have h3 := (testBit_encode (b₃.map e.toEmbedding) (e x)).mpr (mem_map.mpr ⟨x, hx3, rfl⟩)
      change (label e b₃).testBit (e x).val = true at h3
      rcases h23 with ⟨_, he3⟩ | ⟨_, he3⟩
      · rw [he3, hnot 800 (Or.inr (Or.inr rfl))] at h3; exact Bool.noConfusion h3
      · rw [he3, hnot 224 (Or.inr (Or.inl rfl))] at h3; exact Bool.noConfusion h3
  have hcard_flt : (univ.filter fun j : Fin 13 => ((label e A &&& 7168).testBit j.val = true)).card ≤ 1 := by
    have h1 := card_le_card hsub; rw [card_map] at h1; omega
  have hcnt_eq : count (label e A &&& 7168) =
      (univ.filter fun j : Fin 13 => ((label e A &&& 7168).testBit j.val = true)).card := by
    have hlt : (label e A &&& 7168) < 8192 := by
      have : (label e A &&& 7168) ≤ 7168 := Nat.and_le_right; omega
    have hchk : ∀ n < 8192, count n = (univ.filter fun j : Fin 13 => n.testBit j.val = true).card := by
      intro n hn
      let F : Block := univ.filter fun j : Fin 13 => n.testBit j.val = true
      have henc : encode F = n := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 13
        · have h1 := testBit_encode F ⟨k, hk⟩
          simp only [F, mem_filter, mem_univ, true_and] at h1
          cases hb : n.testBit k <;> simp [hb] at h1 ⊢ <;> exact h1
        · have h8192 : (8192 : Nat) ≤ 2 ^ k := by
            calc (8192 : Nat) = 2 ^ 13 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : (encode F).testBit k = false := Nat.testBit_lt_two_pow ((encode_bound F).trans_le h8192)
          have h2 : n.testBit k = false := Nat.testBit_lt_two_pow (hn.trans_le h8192)
          rw [h1, h2]
      rw [← henc, count_encode]
      congr 1; ext j; simp [F, henc]
    exact hchk _ hlt
  have hcnt_le1 : count (label e A &&& 7168) ≤ 1 := by omega
  exact (strip_zero _ _).mpr hcnt_le1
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
  (List.range 8192).all fun a => a == 31 || a == 224 || decide (rank a < rank 224)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank1_bool : maxRank1OK = true := by decide +kernel

private theorem maxRank_1 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne : a ≠ 224) :
    rank a < rank 224 := by
  have h := maxRank1_bool
  simp only [maxRank1OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with (h0 | h1) | hlt

  · exact (hne0 h0).elim

  · exact (hne h1).elim

  · exact hlt

private def maxRank2OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 224 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 224) (hne : a ≠ 800) :
    rank a < rank 800 := by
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
  (s.fixed == [800, 224, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 800) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 224 || a == 800 ||
        (a &&& 31) == 0 || strip 1 (a &&& 7168) != 0 || !(compatible 31 a) || !(compatible 224 a) || !(compatible 800 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 224 p) || !(compatible 800 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 9 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 9 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₂ ≠ b₃ ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ (b₂ ∩ b₃).Nonempty ∧ (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧ (∀ b ∈ L, b.card = 3 → b ≠ b₂ → b ≠ b₃ → (b₁ ∩ b).Nonempty) ∧ ∀ b ∈ L, b.card = 3 → (b ∩ (univ \ (b₁ ∪ b₂ ∪ b₃))).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, hb₁5, hb₂3, hb₃3, h23ne, hd12, hd13, h23hit, hother3, honly2, hnone⟩ := hhas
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
    · have := hother3 A (mem_filter.mp hA).1 h1
      have : count (label e A) = A.card := by simp [label, count_encode]
      omega

  obtain ⟨u, hu⟩ := h23hit
  have hu2 : u ∈ b₂ := (mem_inter.mp hu).1; have hu3 : u ∈ b₃ := (mem_inter.mp hu).2
  have hb23_eq : b₂ ∩ b₃ = {u} := inter_eq_singleton hu (lin b₂ hb₂L b₃ hb₃L h23ne)
  let partOf : Fin 13 → Fin 5 := fun x =>
    if x ∈ b₁ then 0 else if x = u then 1 else if x ∈ b₂ then 2 else if x ∈ b₃ then 3 else 4
  let S : Fin 5 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 5 → Block := fun i => match i.val with
    | 0 => univ.filter (fun j : Fin 13 => j.val < 5)
    | 1 => {⟨5, by decide⟩}
    | 2 => univ.filter (fun j : Fin 13 => 6 ≤ j.val ∧ j.val < 8)
    | 3 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 10)
    | _ => univ.filter (fun j : Fin 13 => 10 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint T := by
    intro i _ j _ hne; fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | decide
  have hS_cov : univ.biUnion S = univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact ⟨partOf x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hS0 : S 0 = b₁ := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and]
    by_cases h0 : x ∈ b₁; · simp [h0]
    · rw [if_neg h0]; simp only [h0, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS1 : S 1 = {u} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x ∈ b₁; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hd12 h0 (hx ▸ hu2)
    · rw [if_neg h0]; by_cases h1 : x = u; · simp [h1]
      · rw [if_neg h1]; simp only [h1, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS2 : S 2 = b₂.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x ∈ b₁; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hd12 h0 hx
    · rw [if_neg h0]; by_cases h1 : x = u; · simp [h1]
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂; · simp [h1, h2]
        · rw [if_neg h2]; simp only [h2, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = b₃.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x ∈ b₁; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hd13 h0 hx
    · rw [if_neg h0]; by_cases h1 : x = u; · simp [h1]
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂
        · simp only [if_pos h2, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx3⟩; exact hxu (mem_singleton.mp (hb23_eq ▸ mem_inter.mpr ⟨h2, hx3⟩))
        · rw [if_neg h2]; by_cases h3 : x ∈ b₃ <;> simp [h1, h3]
  have hc0 : (S 0).card = 5 := by rw [hS0, hb₁5]
  have hc1 : (S 1).card = 1 := by rw [hS1, card_singleton]
  have hc2 : (S 2).card = 2 := by rw [hS2, card_erase_of_mem hu2, hb₂3]
  have hc3 : (S 3).card = 2 := by rw [hS3, card_erase_of_mem hu3, hb₃3]
  have hc4 : (S 4).card = 3 := by
    have hsum : ∑ i : Fin 5, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_five] at hsum; omega
  have hcard : ∀ i : Fin 5, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have mk_u : ∀ (X : Block) (i : Fin 5), u ∈ X → S i = X.erase u → X = S 1 ∪ S i := fun X i huX hSi => by
    rw [hS1, hSi]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact huX; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [← hS0, hg 0]; decide
  have hf1 : label g b₂ = 224 := by change encode (b₂.map g.toEmbedding) = 224; rw [mk_u b₂ 2 hu2 hS2, map_union, hg 1, hg 2]; decide
  have hf2 : label g b₃ = 800 := by change encode (b₃.map g.toEmbedding) = 800; rw [mk_u b₃ 3 hu3 hS3, map_union, hg 1, hg 3]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 224 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨224, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 800 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨b₃, mem_filter.mpr ⟨hb₃L, by omega⟩, hf2⟩, rfl⟩
  have hm0 : 31 ∈ big := by
    have hr : rank 31 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h0_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      have := maxRank_0 a (hbig_bnd a ha).1  (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · exact h0 ▸ ha
    · have := maxRank_0 a (hbig_bnd a ha).1 h0; omega
  have hm1 : 224 ∈ big := by
    have hr : rank 224 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h1_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        have := maxRank_1 a (hbig_bnd a ha).1 h0 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 224
      · exact h1 ▸ ha
      · have := maxRank_1 a (hbig_bnd a ha).1 h0 h1; omega
  have hm2 : 800 ∈ big := by
    have hr : rank 800 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h2_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 224
        · exact hr'not (h1 ▸ h1_in)
        ·
          have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 224
      · subst h1; exfalso; revert har; decide
      ·
        by_cases h2 : a = 800
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  obtain ⟨B0, hB0J, hB0_eq⟩ := mem_image.mp hm0
  have hB0_is_b1 : B0 = b₁ := by
    have h5 : B0.card = 5 := by
      have hc : count 31 = 5 := by decide
      have := congrArg count hB0_eq; simpa [label, count_encode, hc] using this
    by_contra hne
    have := hother3 B0 (mem_filter.mp hB0J).1 hne; omega
  have hother_3 : ∀ a ∈ big, a ≠ 31 → count a = 3 := by
    intro a ha hne0
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    have hAne0 : A ≠ b₁ := fun h => hne0 (h ▸ hB0_is_b1 ▸ hB0_eq)
    have hle := hother3 A (mem_filter.mp hAJ).1 hAne0
    have hge := (mem_filter.mp hAJ).2
    have : count (label e A) = A.card := by simp [label, count_encode]
    omega

  obtain ⟨B1, hB1J, hB1_eq⟩ := mem_image.mp hm1
  obtain ⟨B2, hB2J, hB2_eq⟩ := mem_image.mp hm2
  have hB1_3 : B1.card = 3 := by have hc : count 224 = 3 := (by decide); have := congrArg count hB1_eq; simpa [label, count_encode, hc] using this
  have hB2_3 : B2.card = 3 := by have hc : count 800 = 3 := (by decide); have := congrArg count hB2_eq; simpa [label, count_encode, hc] using this
  have hB12_ne : B1 ≠ B2 := fun h => by rw [h] at hB1_eq; have := hB1_eq.symm.trans hB2_eq; omega
  have hB1_pair : B1 = b₂ ∨ B1 = b₃ := by
    by_contra hnot; push_neg at hnot
    have hhit := honly2 B1 (mem_filter.mp hB1J).1 hB1_3 hnot.1 hnot.2
    exact (not_disjoint_iff_nonempty_inter.mpr hhit) (disjoint_of_and_zero (e := e) (by rw [← hB0_is_b1, hB0_eq, hB1_eq]; decide))
  have hB2_pair : B2 = b₂ ∨ B2 = b₃ := by
    by_contra hnot; push_neg at hnot
    have hhit := honly2 B2 (mem_filter.mp hB2J).1 hB2_3 hnot.1 hnot.2
    exact (not_disjoint_iff_nonempty_inter.mpr hhit) (disjoint_of_and_zero (e := e) (by rw [← hB0_is_b1, hB0_eq, hB2_eq]; decide))
  have h23_lab : (label e b₂ = 224 ∧ label e b₃ = 800) ∨ (label e b₂ = 800 ∧ label e b₃ = 224) := by
    rcases hB1_pair with rfl | rfl <;> rcases hB2_pair with h2 | h2
    · exact (hB12_ne h2.symm).elim
    · exact Or.inl ⟨hB1_eq, h2 ▸ hB2_eq⟩
    · exact Or.inr ⟨h2 ▸ hB2_eq, hB1_eq⟩
    · exact (hB12_ne h2.symm).elim
  have hne23_of : ∀ A : Block, label e A ≠ 224 → label e A ≠ 800 → A ≠ b₂ ∧ A ≠ b₃ := fun A h1 h2 => by
    rcases h23_lab with ⟨e2, e3⟩ | ⟨e2, e3⟩
    · exact ⟨fun h => h1 (h ▸ e2), fun h => h2 (h ▸ e3)⟩
    · exact ⟨fun h => h2 (h ▸ e2), fun h => h1 (h ▸ e3)⟩
  let M : Model 9 0 := {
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
    by_cases h0 : a = 31
    · exact Or.inl (by rw [hfix]; simp [h0])
    ·
      by_cases h1 : a = 224
      · exact Or.inl (by rw [hfix]; simp [h1])
      ·
        by_cases h2 : a = 800
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          refine Or.inr ?_
          obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
          have ha3 := hother_3 a ha h0
          obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
          have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
          have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
          have hc1 : compatible 224 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
          have hc2 : compatible 800 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
          have h := hcover (label e A) ha_lt
          simp only [ne_eq, strip_zero] at h
          rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
          · omega
          · exact (h (by omega)).elim
          · exact (h0 h).elim
          · exact (h1 h).elim
          · exact (h2 h).elim
          · have ⟨hn2, hn3⟩ := hne23_of A h1 h2; exact (bit_hit_of_nonempty (hB0_is_b1 ▸ hB0_eq) (honly2 A (mem_filter.mp hAJ).1 hA3 hn2 hn3) h).elim
          · have hz := count_and_7168_le_one (hB0_is_b1 ▸ hB0_eq) h23_lab (hnone A (mem_filter.mp hAJ).1 hA3); exact (h ((strip_zero _ _).mp hz)).elim
          · rw [hc0] at h; exact Bool.noConfusion h
          · rw [hc1] at h; exact Bool.noConfusion h
          · rw [hc2] at h; exact Bool.noConfusion h
          · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc0 : compatible 31 (label e A) = true := M.bs _ hm0 _ ha
    have hc1 : compatible 224 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 800 (label e A) = true := M.bs _ hm2 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 224 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H44H33b1n

namespace SupportCertW13_H44H33b1n
open SupportCertW13_H44H33b1n.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcab6798543201cab7689543201cab8967532401cab8967524301cab9867532401cab9867524301cab8967542301cab8967542301cab9867542301cab9867542301cab7698542301cab7698542301cab8976532401cab8976524301cab9876532401cab9876524301cab8976542301cab8976542301cab9876542301cab9876542301bca9876543210bca9876543210cba7689521340cba6798512430cba7698521430cba7698521430cba9867543120cba9867543120bca9867543120bca9867543120cba8976534210cba8976534210,0xacb9876510423bac9876520143cab7698542103cab7698540321cab6789521403cab6789520431cab6798521403cab7689520431cab7698520143cab7698510423cab8976512403cab8976520341cab8976521403cab8976520431cab9876512403cab9876520341cab9876521403cab9876520431cab8976524103cab8976530421cab8976542103cab8976540321cab9876524103cab9876530421cab9876542103cab9876540321cab6798524301cab7689532401cab6798534201cab7689534201cab6798523401cab7689523401,0xcab7698520314cab7698502413cab7698530214cab7698504213cab8976512304cab8976502341cab8976521304cab8976502431cab9876512304cab9876502341cab9876521304cab9876502431cab8976523104cab8976503421cab8976532104cab8976504321cab9876532104cab9876504321cab7689514203cab6798530241cab7689524103cab6798530421cab7698514203cab7698530241cab7698524103cab7698530421cab7689512403cab6798520341cab7689542103cab6798540321cab7698512403cab7698520341,0xcab9867543201cab9867543201cab7698520431cab7698521403cab7698540321cab7698542103cba9876534210cba9876534210cab7689513204cab6798503241cab7689523104cab6798503421cab7698513204cab7698503241cab7698523104cab7698503421cab7689532104cab6798504321cab7698512304cab7698502341cab7698532104cab7698504321cab9876510324cab9876502143cab8967530214cab8967504213cab9867530214cab9867504213cab7698510324cab7698502143cab7689530214cab6798504213,0xcab7698520413cab7698520413cab7698540213cab7698540213acb7698540321bac7698542103cab7698543201cab7698543201bac9876521304acb9876502431bac9876532104acb9876504321bac9867512403acb9867520341abc9867540213abc9867540213bac9867541203acb9867540231bac9876521403acb9876520431bca9867534120bca9867534120cab7698530421cab7698524103cba8976543210cba8976543210cab9876520431cab9876521403bac9876542103acb9876540321cab9876540321cab9876542103,0xbac9867541023acb9867540132bac9876543102acb9876543021bca7698543120bca7698543120bac9876541032acb9876541032cab8976543201cab8976543201bac9867543102acb9867543021cba7698543120cba7698543120cba9876542310cba9876542310bca8976543210bca8976543210cba9867534120cba9867534120cba8967543120cba8967543120cab9876540123cab9876540123bca9876534210bca9876534210cab9867540213cab9867540213abc9867520314abc9867502413cab7698510423cab7698520143,0xbac9867532104acb9867504321acb8976510423bac8976520143cab8976540123cab8976540123cab8976541203cab8976540231abc7698540213abc7698540213bac7698521403acb7698520431bca7698534120bca7698534120cab7689543021cab6798543102cab7689543201cab6798543201bac7698541203acb7698540231bac9876541023acb9876540132bac8976521403acb8976520431bac8976541203acb8976540231bac8976542103acb8976540321bac8976541302acb8976542031bac8976543102acb8976543021,0xcba7698534120cba7698534120acb8967510423bac8967520143cab6789540213cab6789540213cab8967540123cab8967540123cab8967520413cab8967520413cab8967521403cab8967520431cab8967541203cab8967540231cab8967542103cab8967540321acb7689510423bac6798520143cab8976520143cab8976510423cab9867541023cab9867540132cab9867542103cab9867540321abc7689510324abc6798502143abc7689520314abc6798502413bac7689521304acb6798502431bac9867531024acb9867504132,0xcab7698543102cab7698543021bca9876542310bca9876542310bac7698532104acb7698504321cab9876541032cab9876541032cab9867543012cab9867543012cab9867543102cab9867543021cab9876543102cab9876543021bac7689541023acb6798540132abc7689542013abc6798540312bac7689542103acb6798540321acb9867543021bac9867543102bac7698541023acb7698540132bac9867541032acb9867541032abc7698543012abc7698543012abc9867543012abc9867543012bac7698543102acb7698543021,0xcba7698541032cba7698541032cba7689541023cba6798540132cba8976542310cba8976542310cba9876543201cba9876543201bca9876542130bca9876541320bca9876543120bca9876543120cba8976543120cba8976543120bca7698542130bca7698541320bca7698543210bca7698543210bca9867543210bca9867543210cba9876543120cba9876543120cab7698541032cab7698541032cab8967541032cab8967541032bca9876532410bca9876524310cab9867541032cab9867541032cab7698543012cab7698543012,0xcab7698543120cab7698543120cab7698543210cab7698543210cab7698541320cab7698542130cab8976521043cab8976510432cba9867534201cba9867534201cab9876521043cab9876510432cab8976541032cab8976541032acb9876510432bac9876521043acb9876540132bac9876541023cab8967542013cab8967540312cab9867542013cab9867540312bca9867543201bca9867543201cba6789540123cba6789540123cba6798540132cba7689541023cba8967542301cba8967542301cba9867543201cba9867543201,0xbac7698543201acb7698543201cab6789543012cab6789543012acb8967543021bac8967543102abc8967541032abc8967541032abc8967543102abc8967543021abc8967543021abc8967543102abc8967543201abc8967543201cab8967543120cab8967543120cab8967543210cab8967543210cab8976543102cab8976543021bac8976532104acb8976504321bca7698543201bca7698543201bac6798543012acb7689543012bac6798543210acb7689543210cba7698543201cba7698543201]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s10 : State := ⟨[1090,1057,800,224,31],(readVec13 [0x84142060a104882241060610288124089420a08502280940291048424112049014482221108882440a141090844420a0c1050824,0xa405102841410a044a024812209043201880c206083021500a4051028321090448124052018884422209102880c242111084]),(selectMasks 0x3fefed83fffdfe6e8de0 initialPairs)⟩
private def t10 := readTree 579 0x120a00020902c11490900010881608a491100011081608a4a0900010900150880150820160500010500150480150440152100012200012080012040012020012100f1208163cc42000444000441000440800440400244002a42002a41002a40802a40402c22000222002a21002a20802a20402f94a424857633333222200151c4203b90a56843345227b578619a689a47bca1695b787928c41b679a9e12040012020008a50403c1290200a90100a89000a88800a88400a88200a88100a85000a84800a84400a84100a83000a82800a82400a82200be524082ba4042bc4201e191111144445399b3722202a6567922031404a198140b8ac78569359b7386cc897a54368b73a52c79c142023941015d20415d20215d099a999311233c2800b0992ba48504491b1d12db8b2bd2448c35ba34ad242144e2d4238cc7090200a90100a89000a88800a88400a88200a88100a85000a84800a84400a84100a83000a82800a82400a82200be65e4e1a1a155ddd11104c0408c841e128d090255661e684d6e98b2db2116855d8e18ae9db0e6ea684808001294081604a40402a24002a22002a21002a20802a20402a14002a12002a11002a10402a0c002a0a002a09002a08802a8201e7949010af1080791040b06491110955444451a249ddc0c204f125c595e941041d6c521949269e6ceb2188cae61b29a2d6e8c9e68050205748085722666664444a30a2888134ec4cb08802654070065677632ead51536c2f0b0b28e2f1882cb36928240402a24002a22002a21002a20802a20402a14002a12002a11002a10402a0c002a0a002a09002a08802f1575822294443557474381101056265974a1c20b540425c88a1b96376b87a3c9a3bc82b9a33916879e1244800544400544200544100544080542800542400542200542080541800541400541200541100550403c502058f22223350d708eeaac66666444406048291864e460b42e216b36ed759128cf31699572a958d150b36cb2cf50224002a22002a21002a20802a20402a14002a12002a11002a10402a0c002a0a002a09002a08802e9266677741445159554313303052210b35a36750648b7564961b82aca9831b4227986aca87914ca99e11200151100151080151040151020150a00150900150880150820150600150500150480150440174cd12c43c4bb408b222219998183210843a19d8d82a12c0ca3d132ce5b4ad63d92c4bb150dd42d5e4d009244100544080582400042400542200542080581400041400541200541100548400048800048100048080048403cf2a1100004a444475773333a54686881b22202051149c8232780643307678b629a5c1697b185acba4935ac976ab1c98a81de1ccccc94d91d0b100410904dc1196ae59cc14e625462cb1a8a065691aa721c99c7214aae25888804388204388104388084348808e48408e48108e48088e82c486666c68444400ac2a2566033215056ec647692b4ed034918aecf70930986f4b0e2931c24080024040011488200a88100a85000a84800a84400a84100a83000a82800a82400a82200b46511e1a21554e684d4cd11904800984c6c20c2d1cb115d226144aa718de95a2f14aaf059f22a671eaca90441005440805824000424005422005420805814000414005412005411005a2acceee88910a8906c2224a02046642f50962e40c808f12cca734f834ac76d344b0a52f4758b133424040009488200a88100a85000a84800a84400a84100a83000a82800a82400a82200aa080796542201e0946e88b0ab0a48884ccccc22e0c062268b8d442c169260a94b24f907579350af64516f39738f16254f403aaa9999932a3b13300831218ad3b50c1829031cdc20cc5bad4e593423c2cd393dca125448090111c25554605d125559a648cc0c04884550e528dc15028561ea2d89e71a62ac9dae12af190a4da1e50441005440805428005424005422005420805418005414005412005411005a2aab5450f50ed288862aa624080266432ec96a840b40b53142e4d136750f78d730c24d38e68f6c5382488200a88100a85000a84800a84400a84100a83000a82800a82400a82200aa08079665d11899a15a95cccccd1508440c1c484298ead0c411a6db211d4a62eb1a6095d2b1625c49d6f26f2a290441005440805428005424005422005420805418005414005412005411005a2aab2530f30ec88682aa624080626432ec94a840b20b3516344d166f50f96d738c426916c4cf5934220802a20402a14002a12002a11002a10402a0c002a0a002a09002a08802d168a48b3697495222233331102c414b586c203213a006357059a7864b47589ba6a791b8ba7991579c1244080582400042400542200542080581400041400541200541100548400048800048200048080048403c482058f2a1100021081608a4a2100022200022080022040022020022100f2208161cc9390888ad3c2222018290ba49b4160b015828a0a593d2cb4459e354bd1b2cbc12a1b4d5c63cb1102001101000452110cccc94991d480414986a109d8e8c10814e52e60571da9c66d6118aea61f26cda4629e488808001288882262aaab306eec4040686370392a94128aa0368a656f30d4d8570f534f84c2714d3504cf3033131999aaa94a3a148083b20ac14c2b59832839d51bd20c495d8d24bc135893c24e51acdd2cb0a6aeef08886a424524710e00d48436b0417180ea94ce48ed522717982d526b6a695913962e702d33c24040009488100a85000a84800a84400a84100a83000a82800a82400a82200aa0807945284403c1291aed1964888ccc58c4555404148c4aa471d5a02c82d4d225ed2329ad05a5e28d0a5f329e5da12a6785266323357644248010454216a34a98306a0b36c7782195ab5162479391b875b83257988e11118cc5d5a948888e54020d0c441e8ae4c210ac8e91a2456dda959d24a971a1f2a45a0565e50555873448611126223353020863218bc2a137059053141ab9847c694268a7b4b95c9577946ba9811020150a00150900150880150820150600150500150480150440164cbb4d0c1ac239999911108881062a32c3499150832818a38aba4c55b53d9b44c23d2de0ca544dbce091020150a00150900150880150820150600150500150480150440154100f1408162ca84403c8420582288a8322342a6ce4444f1088040cac5342566986092082d718b2d566eb5722f86c718eb523174f517402a391114b42a888899900d29d242b4898189380392a0535ac4a3cdc23b560a35c9bc135c9b4a088100a85000a84800a84400a84100a83000a82800a82400a82200b25a5d272e0d218cccc88884440811d0561b0c8a841ec0c55e96629d9311d662adaae4da2e3066d6a704a0900010900150880150820160500010500150480150440152100012200012080012040012100f12081638a50880010840b045251080011100011040011020011010011080791040b0e4cccdd9488889d164020c44a62d000f19cc8e8a7262da451d45d592629d906a16d32ad5971ae58881000880800232ccc66664a6c8f24020a48278d4e95700c60a7296b03254cef304b8944eb7196318f2c30f244404000916112222363774759705063426173841a02138027b2cab598644389561a75cab9489b7cac89961c5a95554cccc88911901021c841510c9da428ee148d69b22dc662eb2459dc65922acb26146ce60c54959a79488882222111102b433a56221010a1890698784a5c37b637b5c64a47321c89764596579e15544445110d9e5cd9220a008194c6e9d226304150106545cae8db24e70addaa68d8a1edb28f2d6a784810001290a00150900150880150820150600150500150480150440154100f24a4a1100f04a444461aa5557878133322603052214b635724094550a7a88a36b19c9ba137867826b9679a81cb949e15ddc8889110cc6198181c4c5490190ee49d01c8ce1da46962ef2a18656a26d5316a60ad2407441336585a622225340201731109a29b420488b3a74683157492487c5a5c698365b9aba96941518888a608d944445dd1406931f0ca244c1c69802099829ad4e52254d2e2b165eee9d08f2166605462222973561111bb601a4c84a295130b12600723c04c7589a68a6457935a93871825376b9410a00150900150880150820150600150500150480150440160bd34a8be4c3319999111088881062425ba91c108851818b30a2b4c3d5c9d23ac395acdd34abd22dcf090a00150900150880150820150600150500150480150440154100f14081628a50880790840b0454cce1220888dd9c44446e9ac0414920b0c69ac424c9421e1ddaa514f2b2d1625a552d9f291da4ca6a885471111836777222265502a4b64917223051a700517b0479568a3ab64938c836245891638b9961110d9e5554444620a1cd9008190e06e9e30524114164545cace9b24e72c9daa68c9a1ee8f16ea684280054240054220054208054180054140054120054110058372a945714d06c6666222244440210e92d0c6622440b40a4ce4b530f6988eb5136d368e6b78c94eb3402491100004a490820160500010500150480150440152100012200012040012020012100f28a82400012a955545250d1114e0d0ccc8888a44440805da14cec885843150061d272d9e9629e10dae72a25eee72a19a9f2e6c8555568444489193393722202057316013a22530954549b482c67ba1a9b7168cc69b784b16897bac9e222010e20810e20410e20210d22023921023920423920223912023911023910423910223b08a2211989999220280b10821d45cbc3b0219a1a3294d0c3d2e3492bb64490bad444ad93c7090200090100045210402a0c002a0a002a09002a08802a92a222416844459455551111336337c0038a32a045091731524c152579c468ba96ab846b8c97867bc9bc6a79ae108201605000105001504801504401549242cbd23d1b1999911108888a2000a2c2b3809d158e1ad261b12bc4de5c4953d35ca2ca43b544be5b52090100025210402a0c002a0a002a09002a08802a8201e3150480782524d0888c6eaaaa932444446c6622040d02f2844b2622068a15346f16c9592d5916e6975912eb78318356f4c1aaa9311a22bc23448888081a19152b20b8e042a014da3cd659ab1c133cdd0dd2e433cdd33c4b0928f0cf4aab0d2444466660402a2435364a66e608a1690caec35712915238cef156d986c8f315342a3311143cd9a8888b3100d23c21bdb098308534812a94d1adc23d2c21bcda2b959c4960c634b090111c89011c88811c88211c88111ca595545120dc554ce0c88081cd905424de89a82d5d150e6c5b21ea0ace5ae26905e325a8a46250420805418005414005412005411005528e0ed29656e22048884ccc51110408195d96ae0b0d101cd41a24c6c931a5de8a6c5866a321ead469ef29048088e44808e44408e44108e44088e5222228c670aea8ee7240409268a3160f44212c26cf42d449370aec90b9350d8546650af51c2484100a83000a82800a82400a82200aa08078c541201e094931999b242aaa9c91111232208810238bc9a950a10a01a82d51bc5b1d64b5d3cc265b4e3c4658cb2e5c520690e68acaad0444486804062e235284d48580ea0b0eab166d52276e3538cb728c72f151975281c398db32acb911121a0102a188d4c12d21481a834bb2bd8d3461a35bc60b0bc5494d9c6254a06c6f34b0aaaee4444868804062c4352a4968d806a0af0ea353718c708c3356f03572c712f58930224047222047220847220447211337a445556822223440203571187025942048354896396b71ca2469b76b8a91a3c6785ac694108201506001505001504801504401549db4ad42ab4088889391222224b81029b190548a162085acd2325bb2c1e53c5d099bc564ad3cb444bdd2084100a83000a82800a82400a82200aa6a2eda715cc99c8889111044444cc100e164dc089104426c8c6d86e1eb15a69ad5e27259e0e96b1e31aa9849210402a0c002a0a002a09002a08802a44021a40821a40421c149272776664688aa9144441333355030c57168043b3c70a7826a741938b4c2c2958bb126989ba2c1a259b1a61e959951a266091108ccc0c0504861d90e4e941d81a65094ec52a2a071d54b1eae62c99d624a58695777478415244423330304262187b4a33960670759c251c4a8ba981b5581b926158b73ba9962090249104249102248cb88aa2222129999abbb90030b1308239dcb88418a21e2193cd2cc15ad32c55cdad46154294bcb088211c88111c45ad61a889c964cccd1110440c1c5d08224cb104c41492dadeadb25615e865ae296a259c958662a68420805418005414005412005411005481043480843724aab750888f2cc2d04444666688006e2c2ae06c084c70a894ea53565836b90723734f190f7355702d34824042189484100a83000a82800a82400a82200aa4ea95999e21ed0444464d49110a8c04294a5a1d06f24502a01ad9e96e1cf08c92a154e71aecb0c8dd1669842080541800541400541200541100552a09a5d1550dd11108888cccc42c0618655c090c98e49468d8e291f26ae615ede072946b262e99e6844108e44088e22cccaeef508864a64a0602e4830330096c814ceb8ea4b42c84f2ca637135364745129103ddde35542cd888889999911122242bd3c0081bacb03209918905a2515e45abcd632c33d93d2434d44e2a4ae45909210402c0a00020a002a09002a08802a4200024400024040024201e495048000252508800025218117694977a653333322202068458703b223b031717c9a695ca4b851489a67a9586bb41c42a5b99e220200048888a222ba129c911035393d5aa491800818b8a4c14b5bac51d5ab1cc635425ac89c2b15c806666eeea8e4cc4cc0204a842a60d09740c730e76693624b514304c92b22b0f4f588d3171c2a9c11111a3bb3bcb555008229b210e3dd54c029013abb09c23cd448ad1db20c49e5942ce1b4b0aaac4e666d088862f0e20204a68572c930eb40a6148af443790d2c3650f349971864c30f2d72c2c23662ba4bc1111088880db229d32910d0e05810653823c34a9d1a4c3b5ac3c9a64bb449c14b088111c251a3343bc40911912a23218481a1a8d0394da5d6134414148b52bde34a1daba8e55de30ac3c8d4c1330cc6886b8e6444014284c2b712084421528cec694ea6316a76c4ec3292f0b4e6b131424040009484100a83000a82800a82400a82200aa523b32aac64dc99999baba50889000b8ba94c58513809b6129d9d0b25c64b4c3a52a4d5965b224649551088111c25998d11d0e2ed5dc94884408145d44c109e24984191331272ae1d4e2a5d4ca629b2a2246cda5042080581400041400541200541100552eea756cc8e888866662222440124b04ace08966226ec428c6af71352d147778552b5903134eb734242080541800541400541200541100550403c62a0900f04b2c34aba3d4112a221999888881810b12c4a2099e083203dd613d4c5e2b54293a4bac4d5e533de4d50088111c2491115e4e908cce1609c00549948410cec219e10d52e686db24ddea6da246168b29d19c624042080541800541400541200541100552c5706c8ae888886666222244012ead04ae0882702654462c6b350ed972c8f5172eb9559631573342484100b02800082800a82400a82200a908000910000902000908079254120000948888a1292911e6444444ccccd94041196124059cc480c908e609a6a1ef157211aadeb26ddadd6269ed6a984445a222263876119599010674532ca18397b04205849a317c86b519637a829158cba63b24c962116659918e148888444406d310e9944a805e8b00249c132e0de94d59e12ea1cf164864e595e5843a382622233111177786990106565402417c71990322353b9a4568281ba793854abac6b8489c79c12040004ac1c5e33b34d1111122220888999c4ad50100ac4ab0190ba10a431a0de4562cbdb4b653a2c9e5bd3cde1bb4558090820150600150500150480150440154100f18acc5b492bb53c19999a222111108800ca28cb861852111a3091b14c5b52e3c32cbd5e58be452de4565c53084100a83000a82800a82400a82200aa582a5d9de2c4cccc888844440115031a415d28c48c481c0858572e61a9e9ae0e66316eae28a2e9e70491100011081608a502800082800a82400a82200a9080009100009040009020009080789040b14541200041102c114942200042102c1144444653536667722232218111010598b6021819402c464a7c49c3658ba86153ac975a3c92b537ab8a9b7aa15555a111212864cce888880805cc5940e4894de95012e11c61aa72e6adc5a309ae54d2c5a2729ee78488882caaa6b12ee73044404028638b516448c128a0ce8af2630d754f663139631346ac5586d96f382aa2c3431a38d1c981031a092bc98d42842c84651a5593b48c39489b2310dd22bb3dae3c70911119d554d61ece14c88808144c5e90c48a982514311326f1a1e8624e859eda1d6ce6b0ae61a7270444455963587236301093621b453274a084905c53792186ba981673a2816a2597ab768b8e12b33b1524a225aaa3c1999a910009338b0220599611d3265dcd0b9344e658d2cc3c29bdd4d3c0ac4d65204a44886666e432eb140204b2c84073575921046846ab0c2f3750f4c2b968316f362e8d06d2424080009483000a82800a82400a82200aa08078a5282403c126867128aaaaa26444448688e22220406ced2a8434843806a0b0caf58c373150e86d7371934916f35997515431999aa8cac991111bba22a0102a530d8113c3e2059cac51cc5318dbab215440d3cde0cd2b30dc4e0889744aacab126666ec88e4440032ec43608610984628aa6aef4c51397436ed138738d38d57119754020c002a0a002a09002a08802a16b4b6258485333332222111114440094796570b312a132b848161a89657cbb67c3a85c9279cab4557caa6120c002a0a002a09002a08802a8201e28102c3150480790440b045250880790840b045288403c88205822444442226662d30e8b10080ca68543127652104602e6ef09794ca94ed2b70d96b4f1238d594a33419999a2a4a3b4111100823ca8a4013b18311d9a151ac50b4e3b8cac25312d45cdcd4343ac8067326aa48492d0c848020c68a36a0950e0d668eb472d0436f35235850cf4e246b171744f9242a3311143cb1a8888b5d80d1c3a1948898595d30012a83ca2b455c52a1bcb4338a4d493a464cb08f4acd22222a8e6666a91046090060594703136c422c56338f6a9514b6e9192c812f56b8cead33432a39114c1a338888a3280d242964388982dd138013905bd3249aca1ab453d5b261cc1cdb40cb0888e84b110c526666aeca444002ace8349061606474911964a2ed7254f62b394ca5356718f334c33c20c002a0a002a09002a08802a1506f512b7975262222444488888ca020a4ecb402384880c56c870567314b8eb90ce734f4396d36e675134c22223b11113d1ad61ac0888818312c8a30594c20852140b91d45b2bcab9b54dc2e455d32ce5bcc0940a00020a002a09002a08802a4200024400024080024201e414a0900004a4a1100004a22239112911dcab343088888085ac1e13b0d0a34821016512de39c34bd49c2de245cd2dcc3b19cd3d10cb4eee90f6a24888466606024c430f296674c0ce0e3284b036934758a854b390cc2b12eb1352c2b5c40ba43dda122191981809310c3a21d1ac85a045cdb0dabcd1149b8b2d528b4bbe522cc54b0445266888ad4cb76222e020b04a79236e83040480788d178c6eb4b2f4d1784d948ef432c7172c27778922222175515444461050186332a054b485047227976a39bc18196ab48ca9b61536ab78399a222110d10d986488802a04955e8d2414840a112119ae9cc656589e862459cf0ed59ce6285555842222893333674a11110304767205b329431105215c1b9ca648778a496cb3bc58c6b9a97a89e12040004ab332d5544bb1111122220888999c4ad48101cc3ab05120a10a319d0de44dae53b4c3de22e4358d1dc63be5cd8090600150500150480150440154100f14a59b8693576a781111144443333220029452970c10a4331462316198b6a5c786597abca6cb855bc8b7c8a611556188895cce8d52444440c126d8c8314c4a18414a05e2f1e552992a1b25ec7296adc99e62584180054140054120054110054255522506c948888aaaa222264600f6b0d274048ca228b6629236f52c5904f196d1374e4d0e6f8733c281400041400541200541100548400048800048200048403c48205892a0900020881608a50880010840b0452333366424582795222211101043567b0291136093586c3248c527a99a5874bc6c879a4bcba5acb89e220200048888a22361cb299110151be2452311809028d8a0285ac3b54e1bcb2c55cdd29bc348b424c80666732aca904e4c4c02048c43120575460e7273686ae290d56e9024b9542d8e8b1718af1202c24cb2ba4399111088880d5e29d3291098e048104db823b5c2d19dd43b22a0b1944bb2464a4b0444cc6888f2b0af82222020a48e6c9183224c0480d45953906af6a6f73194f566ad132907572c19b1a3aa2244a2ac131108881030ab984a289153881a5459e4d25ab3b15bcc6542d8b4d49a3c64ce090600150500150480150440154100f14c3a4abdc55299111122221b19888810ab40bd4a1052118250d801db3e4c2d32c39dce4632d4a9dbbcb653083000a82800a82400a82200a85aee5d95e08888844440000ccd06a714e61d00844c0ad0c2d8972e61a9e5c95ae1b29d6d4228de2704110891290442290900008a482211e88800045241100548400048800048100048080048403c62a0500004a4a0900004a494220000949288400088800088200088100088080088403c6348888acea666664444002e2b887040134ac48668a56cf3497183712aed52cf034558f0d436d3934441000440800440400192444423333536476201025614386179c0ab439034b7562ac892958b781a257ab987c57869a9422040022020008a22221b19b1d92aa910083110d29944ca02ba5a01adbde0d344cb8dc1b552c39b53cac0b954cb110100024ccccd1511d2219598888041c9461289e30c098e0c11996c669e31da6ad162f0669d1a6a86c966683333362667426555427a0107441562ab8a3095363065b91b478a28612b4797a1928c798b585a99a1121195ddd5560cc4e4cc88880822445d14c84a680d1411ced6ada1f258aad52325aaeae119db2c66a888555644c4644515833332222020678145239b273a05403459a196c8b78ca7169bc2bac6a9b17b1a98a21111133ac3ab38888b19c2220182940bd89ca2150493825092d9b644d6535c2bcd3acb59e5a4b41a65008888ccac6ac44506a02046642d6f25508109208c4912a2e75743278af0e2b4d14f6ab6f3201999bcd911113889a4aaa4440283b48d91a8d435849904109a28b643d3d64ab25b25d3e53e4a0a41d510ccecd6f4a6746ad06eaa8888444400386a2c10b84812568c696547432b18e4a979114ec332f1957634f3154250f8a312ccccc34ae8888666644060a5220c68547885418c8ceeae3137590392af74e76956b1233164394c0a89d14a221adb3bbc8880420d195ab3860903c0a255e4615cb29b41952e4bb649a3ad2cb1c4b10222ccc8b4e2a2aea44404086a86216b9446c12350c31759290e6e906b752e56cd290f457392c24a1100004d888caaab39b32221b3a414401021c8d5b24640a8240b02a2994de538c9d313c5b9559b6394ad2cd6510d288cf44446282c70aaa0a02684334b058b1380840e36e68d51734ca9246f2d71962f4cd66f2c324433b9111a0a31caaa82821910a52cd12bc484103a4398b55c4dc318a4d5acd658b538d9bcb0290cb2a2b46cc86670a84e0a6220d706f453972544ad5209903579412a970ed0980b6e88d672c444021c41021c40821c40421a4404724204224084720883322404722202fa20847208823a14047212032a08820f944445697533333222a001219564302a7b028643c43217965a8ba786b9a5781b85b976b1549a9620442510440149202512040012020014a49243c334a75555b39822222344411111020a63765421842109350c717a87436b99cb8a48bc6a9ba9c78c968b5ae0cce255e955552148899cd19100058e086a5490031048d6e92d9325ca1d6da985eea5f1aa24dee272804444456265557c9333368a8222700168721045390832cb453a45ba156879783a9a6c1bc67a9b712ba9a412d112165ce19e4cccd56c888800559d04108f01709690cd4b286e1e71a05aea60ab26de069e2ada6804888890b2cecd0e6c66aab244002a4c62810614b84a68d8a96e36553198ed751432f1716f234f6553c2a120b0b3ca2999a28400d2090d831cbc61da4809bd412a33ccab5593412bcbd91ac564610821288220e70881288220e302812490212482211a8901248880e08821248220de850124848124822095c60948d11121dcc888041ccc54ae25d9168109c2509a8661ce6996e0572d9932a6056d8e23841100550403c24409048080042a0500f04a4a0900f04a4a6448387c555a9412222236761111020a638a942b162108450581b3975acb647ca9b387b649c5c798c9b37ae22100f2090242082240ca2221899c1bb0b11111048238a8e1c132a49023821b35c8bc2d62bb4d18c4d45e2c531d5944a0f0710e44446c90cccc8aaa22220026a946144ca0ae369042593078e9356c372b4f35670538e8f8d53442223d92aa9b354c1b19abba911000d32a08591d03e144a31ad4e4c158bb560b49dc1c1643d5a0cc5e510896e84b2c6cd7906c66aef44440026ca8216e740e45128c6b795904a2f3362d87509935710f94512b4442404842044842084820884341404841044820883322404722202fa20847208823a14047212032a08820f1222324444555563b70103271695b157280a4258049b3c867a981ba9339ab6c4635a69c8790204424504401522010d20410d20210ca20244c1024104423e0a492828091820891824091822091429440848c404489147ab85cc466691113333320302b4287c31923510a60651b6518a497a46c785a7b829728c149b75a9e220224e20210c88898aa3b2221c44ac80119328c2605458138a50a465bcab51c30cbdd1d3ace21b2b93544c80d1766666a468ec449202084e8387642f5141640a72d712cae950cb6f2a2990ced278a553124410448c12048c11048996667587595533322324444040127110732b44268065a53949a823ab97685a819b391bac687ab99a20882444a82089112d4ef022c666932aaa8444420414c966124a784ea20e6a32f52f16c86254ad7590f1522968d70b938458911198a222abdc482831bc89202ad26313b18121b0e45d3cc1b950cc5b4650c9ba8c470926888444399955527532766020a34118965a16b40589045c29c6378b7298637bca47cab1b231c79a08c6d05110cce4c4888029a61996d0e41c84209090f1c9a292ae1d44565e14da9de8566238445266333b44287117010236256b49a3b185043064c9562b87a378a9519c71c247a19588e1ca2d6cd54d110d0888269e91986949018841095ed02165ce85a60dd44c671e61acce60a38470c76f0eecf2b2488846664a09584422ec898a760126e61304c36958b50ead2b703953038ceb3173c5de3a89aa9a2318911015231b5a52db211083dac8204ac398d6449ba8bd0b4c3c4a94c547082211b0220e10481228220de850124848124822094e612208d24cccd5554dec48881c09985160c694905820c20971da6ea50eb21e92246a6dd471e5aae7041100548400048800048080048403c28408b28208b72a0500004a4a11000209022e08222e08822e0900014a546633332888a7545222211110105647ac82911633068023a84b75928665a4b97c9b75acb8c371a4b9a4088884445e64d218d98180c90d4a4195c7050a41c5292a24ded62e8d971dd6af22e28592264882088b82208b22a1645110ddc55560dcc8898081cc5056e4da8a10195c11526c60e9d8caeb22a272db1ed5a8a4626821741644433313622200a1756a5942089210324b43b76c82935b7867a169835948a65798e128440001308884446d4a8f0aace22220206aae6842b74252189405192d78708f5906d2f6c3850d64f52b6d34440a909aa9a22589110051b5a3b1a9203908542c124d30a9cdbadcbd421c965c0c50b3cc70b24ccc86c86aa884440144294e2d36810420e4c4cb0714a97234ea2731677316f0726f51c26b886572225333619a44447104069132032ac44787082a73c8b56ac1916759b8a5c96abb21543599e15544490d90d5a50888028651e056e820c840959855d8e1d26aead24e1d9b24b120cadea3841106682808b82088b41104742808e42406541104172b0f06666444c8888acc4222020e5274f0ac9634681040c69374af90d8c336f7950eb9368438ad338408846208802a44021a40821a40421944046142046141046124046122045a08845594a0822304a55555487344443874333322222111110208976c5339221b10a540156a87436b98ca97bb6ca987b6c8a9ab6c7b0133b3344a22d2293a229999911000dbbb0d02216183159b21e32955e1cd3c0ad8c2cd40dcd62e4bc15002222f600008892ceac726318a5060520a3148621694c958ea930ec4acf654ce52a938411c2492779774934a44554533222001324310ac32827068574b5b8b14c36959a6b8769ba89a68155c9298088889551cd658d9c040dd0d06482c50a0298956ea1c4e9259659ee1ea58e16a25a326281111b700004449675639348b5283019051924310c4a26ba014987625a78266a2b576ac78e0948920cccd099984a00411659d0c09ab22d8208e25455eea5224dca85c96ec671ea055a389926553383664834750405731210a63a15927093569428b1ac764875297b8b428c186ab8e0ccce489555d15c844404295e190c25d0458c20d6b2e2915ca5a4ae99298a2505ac8a25e3841106f82088c41104a329044236104232102230ca22222cd14329bbb911108880849ab1a2813d8d205d214638b44e2ce1c3d544e35be32cc340d9d4e11080871040871010865040a25100a25080a2c488895d5dd519980c1c90605da8da0a06c09c15a4c6e9152e5aaae561d50dace926218 []
private def s9 : State := ⟨[1090,1057,800,224,31],(readVec13 [0x81840a20490225082821408a02500a44121090448124051208884422209102850424211108283041420910446103041810a20508,0x12809204882410c806203081820c085402901440a0c8424112049014806221108882440a20309084442121050818284122089041,0x2901440a10504281]),(selectMasks 0x3fefed83fffdfe6e8de0 initialPairs)⟩
private def t9 := readTree 281 0x5080005100005040005080785040b0a5003490900010881608a48880008840b045248400048800048200048080048403c48205862a0500020481608a50480010440b045250880010840b045251080011100011040011020011010011080791040b0e51110c644484888d9901419c5c51a0ab202690880592595ce2e948f1c660ead65e332d5a16acd26888100088080022666668c88c8e4aaa44020c482c86513360b068608b4f7834d132e3516d854b8f0b6f302e5532c440400091111122663333a87447405023462074381ca0913192438c59b6a776ab548995bc287a5258a97b9a06220c88895d9cccd166410304c60ca5aae08261c148dd1d869662f1166986857119edacb11ce26846670eeeed724a2664caa88808164c306aa988f00e7612e6e5836ad51952c2b0449356b633523450d4022222c2ab2988a19b8101b0892d21b0cb842181a8a415cd33e4b945ad364d25bb944c5bcc80944200044400044100044040044201e44102c31622211115555333304062316579837180a2505132a9b426784acb68978b4a976c54b47a989222020004a22249ca9ab111318081b390e2955bc204248249232d8b9d64b09e2bc1d13dac5b8ad344708888b06ac6a444f0602048642a0f44c941092d4a49626f0d358cb0e77330278aec3772f920251080011100011040011020011080791040b0c51ee888891624cccc00604c6a50e003088ee59c8d5e596d22a069d5a5119e6a170b1a959d2488810001266664444cb6ea6a8294acf01664c0308206552423290ad4e0ed48b210b72f0c51374e771c19998888cc4825e32a12d43200d9cc0113b89c9509e545b2a03cb52a4383a825d434d9bb4c90933bbbb2d0ca08bac22221999910182930830a1e19514038a4dbd5c33ae4c558b4ae29c2612de54e145d5304c886664d0e92eaaa2220205084612cb4226aa091668f0f5784d2856f2d9027972b34d30f752c352aa209ba22aabc38888011941922d3d808448aa3a2dd15e1b44b1cc3d5e33cd40c9b5e0cb4b0942200042102c11468445557111a84933332222020876156132a2350934105c49ab1678c8c9b46a7b4c7986aacb579aba2192219dc888d051aa55541428c4861168ad5e242081d0dcc5aae272d8c52618966aee5a904de5851080011100011040011080791040b0a65cdd11154d44440084d0862a544101da1d5505cdca629b30daa4a2d89628de5aead922833372224596754080546321082681ab103952c7579a84614b69751a47c6a9b3c72a8610881784a44205a824000228aaab15028d372ec6266664444222040e8c93506e454a206b20b06b6d8e934e934d19642d8f71378d9714358444021c40821c4042194402e14202e14102e12402e12202e22102d49296954442464733300162521b74a3050b8a394643681ca279758cb31879653b8c9257188e14100f09080f5202000ca502807825250480782524a1100f04a423030cf3328e8d0a666664406028429306a44619628212b714a972ceb6cf1592cf4a4956eced945740111110888b2bcad3a3981823b18d58bab104c12100c62a1d5b4c43ca2db532c524ce4c1d3dca064666a4ccc8cae84ee02048a436d0f2260ea6c60d5922e914b70d2496e6b7530957309193242222313094b2a2999995401813b08cb19bc5582a48532a3c0c955e2d11a42cd5c3dae4458bb4cc0aeccaf506666222b3648888080e4a430636988d80c60742ced0b356536af04d4873142f1944b31381a1c58cbb2ab43911121a01009a88d4b932a1581a824c42c55b3e49cb0da53ba652b54b1c54bcc0a8cc44452e4d162222ca603472a90570260a214c40e56956ead29134c90e76eb275990762f8b30222223ca91913b1999dc30888800c53a9021996500c4a10ca2db2c653cd8d49b395b456342cd2b3dd0091e1952ac4446208cccd52988880c2152c4248c728ca4205ae1d5e932e5915aa5f2d0b1625d9b14a9e8843664355558622229cb00a317371a65210078265952536b49a8184a3176949b248b9b74a90111110a95a221a8cccd965c8880069d5c72e0ec0088e52132d1e8499625659f06ae316a5a9a70a4ee80422041129222023894444475bb13117893333b592220025ab610493c1a02784163b4b569ca7827583c8ca517c6597a8962a20a2022111021e0482190881aca2019892017c92012111011e0a911143219b1aa80849a0b15c2b9d2154811832c34bad38c5249a5c3aa8cb0b243d4306100ca6080ca6040ca5100ca5080ca5040ca4900ca48409088808f24ccd5911088995540408dc588c15ca212824ca5145ae5e2b286e5e1a91516ae604d9e2042205e12920220510816a0900f0c9a999dc40a222318d91129aa888105b89263193a2c0d01a0244d415b3e4bde49ad30e4acb5444d3b0d1089009a88109a88809a85009a84109a84809aa1009aa0109aa0809b24d4ccd1d889895404209048c196ca90ea40ca1d45a521eea865d593225625a5c691a1824800a24200a24400a32a0500f20480288a50480790440b045250900150840150880150810150820150500150440150480150410150880790840b1648888ad9e5951e220281d186240520ac0c49cca62d1d4e9ae5ecea5585659f104e94e5b2164884080a84100a82800a82200a82080a528888ca6aa7422844120e42428744e2d00c9416a39192ceb476d9526f10a7684b18f53711c4140054110054120051933735155464768a2220204351137229859b0340a5bc68ba297187a1654996173a8b4ab6899220a002a08802a09002a08202908888a2224bd2132d11100451b09cb210285a90d0ba3259bd4c12ad41e3cdc64d9b2bbca5b44a08890f4b8c6cd706c66aee4444002a968212c640e45348c7908b91562f2c36b4738a73965512b16ed40250880790840b044d9d55110444555620a1cd90081cda46ad607120211441155ec8eb1a4f26c99ea4e899e2f26eaae7043664355558622229cb00a417371a65210078265952536b49a8184a31769b374a648b99b90150dd50c001ddc88ad50469a82019c50840cb2dc099e30e16ea5298d1662d254da2f2264a4042205e12910816a0900f08ba1b1dc0aba2cb3311111998888105a28a4c3154990c01a81ab2a65d3cc53ac5a64938e5d3b44b653d106100b86080b86040b85100b90410984900b84880b88840b504d4ccd19c88995404149060d5acaa10ea40c81d45a521eea105d59c66919f25a6e2a1848400048800048080048403c30803e30400a62940a0000949412000094942200009499198ccce9de295908888844404160d6588a1c6ccc19c1ccb23116a6deda9271612e5b29472dc6922688880800128888ed0a6672d2ae4602104e438a6633560c86811330d4e4b795024f2cb6f894d50d378eb242b3922212d9bbb999d80418908bd3184a04c39a9a3e1458b2d4c52b15c8b154c2a5d62923490888ccb2aaa28986ae64cec0410626388c714d5208a16c92539630f4a5871702b74ee50d4438f3342aa8888a2233d19b4391110104239884b41590a82a2e0c26451dbb4d49b3c5e5ba4d2ce3dd1b4cd0911061555565a64e19c8880818c4c6e95a4892c1141d654d9c6a2f26860ddad22c69dea18b1d260555222444967773601053232104bca9520545827871a8369b3971b86a9168a4b764ab8a145dda222a4bac43332911108800b3a99852314930095a4a444d9c2d63c0be313ad58ca1d4a8e1bd4f0c48b166aa688b0e4440144c6f22d68e0642112a569892ea6c31024f486b0d434328b90f1c24d4ef142c444732a6aa8888220806d464122a588ea20e4b72f52f16c646d750af909831236d635193c5cc3b8a1b21aaa9911005262933a0ba811082e35badc1d5a0cb635c9d409a43b4cd1bc0c70aaaec486c86b69644401562e502cb56064212ad24a726d890e357086ed2832b931490f51c24444a22252239411117777950103593624016771c0842724c856a39cb3cab6598b95a86a38689b79e1d484450d90d662488802870e1c596e410842498856ce9ad1e151ea0d65a8f1d91a50e2a38422041129dd5a6665125a0cd451104888ccc40805e05662d30c9e8c1d0124c558a2eb18aae3296f19d9669ea15ae98888043881043880843288065284065282065248065422048242047926666eca44448ca00282e2a6517481806ec652562cae91530f348c592c970ad50f2b0c21102f09508800084810a8411030410b5048000a4d88a605444448899111155641020d94c8512ad5f200868049a1e68f2de6a0daf1b11ede264d6dda7888804388104388084328805c28405c28205c24805c24405c82085a926666c4a4444c6e00828e302765340170ec65246a8e350d2b4f28d36b4d02a8caf310c242000244000241000144005941005942005b1502800102401645284400082200b82400b82080b82400082205862a20202c4a88400088800088200088100088080088200d88200b726666eca44444e8b201062c2b25680078ce647452516d228ea2eac9314f28350b7596a94d72444080044040011777733332635476201062541a73618ba507306393894b2a5cb812694a254b8949c895878e1d95cccce196911088a004188c86514aa6ccc1e81cd3146b225ade06e596a9ac5d661a311225082080b1288894504a447282222eeef2a0204b26c48e2d2f62108404990ad4739671578b2c2794eb470d6ad13c250880010840b0444445554d9e5111cd9220a00810da06add26207014641515eca8f1a4f24ad9ea4e989e2f2d6b2a68555762436435b4b22200a41728165ab032109569253936c4871ab8437694b87a6c98a198e199844550d50d0ec8880286cedc55aa02484099c85b120dd6a6eb1cd2616516ce29d64a23842205e132d98f4914d10e266aaaa8888666440a0ec422c0aa6493869904087183356ecf1742d92f56a53436f30575024200024400024040024201e14401f142005222000121020122005c94a0500004a50480002542aaa8a4a1d2229b9a1999111148888100c533a999310d8862a00bc4dd6342bd43a1b5cdcbe5265cbb6545cd70aaaad08890943266744444040c62e2d0865246b40a8096af02d5397374e2d18962d1374f9972b34253332e306222268266caaaa900046f0c5602618aec94b22b338502774c74918ae55709578cd2e8513c0888bc9999bc32cb5500211892145c81e500b389d29b22964bc3b592cba2cc345e2cc23470ccceaa4ab6ee68e68c12246824374a052d4010caaf072344916e918748f7146af7879291c23332769111112844442766555040653731044bc653509311a8b8762ac972a9b68c92ac8ba8929547a00cc8d995dda1060488c04109655180c5ec86420ddb1f12a615ee2c5526b2950c9b28aada3881204112a266654688ea9d4e0cccd11104444101895ca60cf110646c26805a99eca16515cdb1acb161daf14aa1ee9888204388104388084328808428806b28806624805f2480482480479244442a666662a4080d0a22c0470d4f29300478542f8b29374caae975092cf4e70330c25048000252508800025111114d8e0ccdc888c98444404225a166c09c46d00950d28a3196a5edeb0e1ae4a5af216a95a5f278888043881043880843288083304082304080626666c484444c6800a2ac283247741412ec65056a94e30d30986f4f30ae388cb0f290c44200044400044040044201e1420409810403133336572222457008582141923a04ca0763232b751649ab64a198577b65c38691478622100022200022040022100f0a10168a0816989999a3111112340029ab0a0995dd0604bb19391b2c38ca52a54bc30bc5ac0d24e454311100871020871010865100b85080b85040b84900b84880b84880b52511108e044444d01419c98c82d19c6a4a60107121669d8ecd6629e16dd6d8dea14a61888400088800088100088403c28405e28205e84400024405e24205e92466670822222680a0ce4c84166ce35253006386b490c52eeb350c96b36f16a88af50c24200024400024100014400314100314200322200012100312200349502800102400c4541200041100311508100c2542200042100311510100c2488889991d1560e6d4cccc4440419d16600dc470818c949ab12a54de2ded693261a292e71ee1aaa62e8833253662a94c555842501053241360ca9780673c765b8b172a944821b9a791a23486a56bb89415561d911d1058cce4c8888081e1a45d4cc48aa429502ce1a2dc66b12c6a1da499316aa6cee15a686766222354539443591111010983526c75b11260b650298795438ac3847ac6bac3849b7b97aa89a142042d8950880002459111544e22110e24d88880814c584120dec95d6812152dae8a461e2458ede89b29cea6f1eb2668835a492444554563330015621217b36023906934c5cab142876849637587ab995878b7a8e094891ccccd0844569c0409521908244ea9b0208f08d69da252e311ed6594625ea6dda463850480002542042d8921111c3a243331685555777724050b24961c35877b59a0130c8369b1248ac89643224ac7bb69884a6a222100022200022040022100f0a10168a0816989999ab4911142400090a1b092e2041c83b1939458a2bcd64adb5423d3caa5c3b2d5c311100871020871010865100b85080b85040b84900b90810b64880b524d919954d515598282c90de415a2e6a6084195591c72ce0a1085cc8eb104c5e45ca218 []
private def s8 : State := ⟨[1284,1090,1057,800,224,31],(readVec13 [0x828412208904181840a20490225082821408a02500a441210902480a24111088444122050a084842221050608284122088c20608,0x5202881420a0850225012409104821900c406083021500a40506421208902480a403110884440a2030908444212105081]),(selectMasks 0x3fcfed83fffdae6e8de0 initialPairs)⟩
private def t8 := readTree 859 0x12400212202c9148220b22520a01e094921201e0949242085944403c2284800a84400a84100a83000a82800a82400a82200aa080788880b28820b28840b28810b29080788480b28440b3e54200154100154080154040154020152200152100152040152020151200151100151080151040151020150a0017cc12aaa0a3bca4999830210b43cd9929882c8421ae54b45ba8da29450be535c939e524095363cb08820b28840b28810b28500b28440b28410b2c5221002a20802a20402a14002a12002a11002a10402a0c002a0a002a09002a08802d948820ba8840ba8810ba8500ba8480ba8440ba8410bae4cccc88890590e44402861560e4410089cc544a6ce6add21951a0de59e6ad2ad9e49d161aa485080535020535010535008534880534810534808537292e646a7088800c62424b2941612d870e68370e2ad26b144ef48b308d2f44c4e30b0c221002a20802a20402a14002a12002a11002a10402a0c002a0a002a09002a08802d987855a37b68b33332222102964a6458b3220108403587ab76395a9b17462c91b916578471b5a9811021652100f10901650881650821654a488200a88100a85000a84800a84400a84100a83000a82800a82400a82200aa080796511118d6955565e9a0888e0cc44081850e560b1cc44114116d168b1a5e2e2acc99e5ef072e5a1edc726a98441005440805428005424005422005420805418005414005412005411005a328b34d0ccb08e66664444220774324ed067840208c0a4ee2a8f3156d4a769163493714ea90c2b938220802a20402a14002a12002a11002a10402a0c002a0a002a09002a08802d152080790880b30820b30810b31080790480b30440b30410b308807924ccc992105109dc01494c8519e4021e0d0e91ece185e94a4952a45a06e5a9a5d662d86288410598408598280598220598208595266eeea8aec44400282648350e4012c7086e4ad2b94c9170ad527735076a4c318eb0822042ca4201e21202ca1042ca1491020150a00150900150880150820150600150500150480150440154100f28a2223b28aaac4d51d5161bb8888104631da2d44b88822820d2e491be3459d5b144bc4abd9b5a09365c9d3088100a85000a84800a84400a84100a83000a82800a82400a82200b2651a6962da0f0cccc8888444086d155da24c8804c1c0571cd51e62ada992cd64a91a2f2a52a259e7044080542800542400542200542080541800541400541200541100592aab2c2888ed1270e464422204068a698c5144220a80b70915712ec78756530cf6f8cb942ec37353824201e21202ca1102c9949214002a12002a11002a10402a0c002a0a002a09002a08802a8201e49a8b758664967a21111133332222010945548312c31203409627b68b97a5c5678a9b497bc38ba7865a4bca810a00150900150880150820150600150500150480150440160aaa999a224d0923211b2898883049390cd1a42c082a021e3a95b54c3e1dd3ac4364d933cdd1db8c4f085000a84800a84400a84100a83000a82800a82400a82200b05225a96a1da44cccc888844440ae90ec9a30c480541c0d45c55e5329a115ea62daf1d2a255b25d227842800542400542200542080541800541400541200541100583714906af2ad4c2222666644440217288ed062c62414a046cf2b152f6988af1536d378ceb7189458b4024921102ca1042c91492484400a84100a83000a82800a82400a82200ac521999a2c2aaa98911111a220888b81053c32b1958a10861a82cc8d3ca1b5c45ce53da3cd664d5c33e30dc550a100a6a040a6a020a6a010a69100a69020a69010a68900a68840a68820a68810a7654888d11998dc040944c9601a2d082a4991e9d0d66e05261d5e6a18cc5e9265854e218422005420805418005414005412005411005628c88d4eeae342222c4446666680078e8a414620567828e922e2d1956b6d9314aec513156b2d2cb17544211002a10402a0c002a0a002a09002a08802b152287859967644443333111112030254a307941321402929161986cb57a5b68c78ab5b6ac78a586bca210880150820150600150500150480150440158a57556b944448a2242765311111020872538a4215910b540b1c17c9a836bb3769a46c8379ca6379b6aa2140214d22014d20414d20214d12014d10814d10414d10214e09111223a3c419818290a888539b294d013a3124229db3cc230c34abd24e431bc0cc2084400a84100a83000a82800a82400a82200ac58998511114555554ccce0444480c11c99d0154ce042992e6984af29e065e2e4ab0d1e2e8a2e7256f28842200542080541800541400541200541100544107f44207f44087f9288e86aab5552444450a8222a26002c26ed6f04140258946a52953718f0b36c6d30e94a6d930986f714421102ca1042c914925e1ad6eeda888888cccc4445112d62ac0826165419084cc8426d306de5ea185711e9a2af1ceb1e591d9722ac042200542080541800541400541200541100563729030d4e4e6666822244a48060ad0a255286e2641741051694b72cf952c8ce3374b90f72ce9534211002a10402a0c002a0a002a09002a08802b16779964985515533336222403a861214a93503b257049505ba2876148769c638a489b4a17c919810881650821648a49211002a10402a0c002a0a002a09002a08802b1491110d45555605c8889cce8444080dd18d708a18e4411416d05eacc9a262a71eef25a6e9a319eea468042205d12889110aaa6ecec6540406c826370ed2b3008a10e8a55962e72f254d0b92264370e94cb18220829a20429914941b766669233325420305214518a03a6730746599673cb822b98a16ba4518ab7427c1890108801508201506001505001504801504401588d4dbb5e61d1999911100000ac00ca3123b0191481ae0daa9dbc31cd40dba4c03c0d3a324354bcd084400a84100a83000a82800a82400a82200ac59995551111e44d084ec85d484028c9a8df21102c1e991962546e61f0c8c656e2b2dd724486e6327042200542080541800541400541200541100562f4c62b2d75448884666222240804b0e6b0e89662214a194d456c68f12b91257632b452ed1370d3422043f89948897a776611111333222244485ba601095883a06112c32087432b78795b35b4ca69572ac69b475b6caa810821644a4b778b30f395622222888844446672b16b40214ead00c82648241726856f370b4f8cb8f147194d294c64f30d9764211002a10402a0c002a0a002a09002a08802b16996444415258833372111200a6a2873b048b301394945412a961578a756b2c67a3561b9798b9811021fc4bcd2bb364408888a221111199cac5d80852bd1a830891a10261b15bca3de32c4db1c65d4a54313ce42dd308440b2252526cd57734f9044444888822226670b34e04032aca0c64288420d4763790f7592acb8770f3518e950af66f8d160211002a10402a0c002a0a002a09002a08802b18b566469a12444233311112030875523ba441371086061912937a4b57298ba87466859a25ab99810880150820150600150500150480150440158b4dc3d36648911119998888829a5902403b2909d0a2903aa8a63c4b5d544d8341dd365c3ccd38cd090d992aab20444451108888cce562a40409d595c1844a1081a8e8af269215970ee5e25ef12a1670deda29842200542080541800541400541200541100562caceeef30666688844442084a62c2b0ec472840c621007189537702eb34970b8b52334c5202490821651100f08a4908078252484100a83000a82800a82400a82200aa08078c541201e0948c8da24915e62dec444448ccd110040a196ad06f0c5028e412d8ca1e715aa1949eea5eb2149d1ae5d6a32a042085d128889422a6b0ceeac644040c8263784d3048128a02c8b226f0d570f4b277958f0d746744f132828042e894444575365814639322020367314853a2290b4305471c716b98a58a716b99b85a2157868a9941998da604444e9c4ed5552a10008d92cb0204315915d853185e8a6f0e0d6a2e6569e24dc92ca2a5e7842080541800541400541200541100552e6d310f55538a44446266a2aa94204028ce8d044a76b0074118e743788f2c2e566b35897230d8996b2d4c210402a0c002a0a002a09002a08802a95048078255aaadbd24223349a33112908888100c1a1452b4908832a00b4b1e3dd4ac24dbc51e5c3d2be1bdd61cd10a010ba2511195561e4ccdce48081905c45a94e090c12c14d2609da56872a5da06d49a2de4ee6a2304441852321743337a96661006235172b0439a0657425c4359c87ab161b8398297cb8598a4169610820150600150500150480150440154ac3653ac3bb4a222211110888899805d299183e20108a59398a34dbc4b2d655b3cc62ab53cb651c464dd3092420805418005414005412005411005528e9110d562de9c8888954c444450006f1a1028498145492d149cae5cf2299a32a4e6f160de5a8ea1e5a9064444598b5a933334662222001a876210943a062734823534915a6b75ca68b9ca57b19718c599810820150600150500150480150440154c4a2bd1d29c9999a0a111092a831093a30cc19e21584d28483db1bc5523c0cb5e28ab425bc562dce084100a83000a82800a82400a82200aa59dde665a61d4848910d4554e84082ce90a1e24951411e026d968c6f19e05aae0e4f06c65cc5169a78420805418005414005412005411005528e882accd344444aaa62342680408e6d0616454a3208c974c26f83371592cea6f0b3192357251938210402a0c002a0a002a09002a08802a8201e22202ca2042cc150480782524a4100f21101661041661081661021662100f20901660821661100f24911113bb21a88885049ba33d00c2900b12cb8a12d41ca5b35a4c1ae1dcadd40c1a53b4510820b30840b30810b30500b30410b2a491108c4ce52081c1589444d2a5e15810c0eae59049d6621ead0a1a86960dc85a621084085988403c8240598208594244442228f8730cae174e824b378ce060204d430490eac9472870b6f2d0632707298ad1442042cc4201e41202cc1042ca1373315554468822a0201324715cb268909340586348a165793c671a9b8ab548729b6a8a22100f20901648a2223199ab2a112900090c138ca19050432141cd238ac51b4b5e3acd45ab99cd2ada3c506666768242f44444ec888a012f2ad02166420c8f062a66538d0f56ab4c85115234ed79294b12c21042c89492766698c79ba6c22222333311114448b5a9020958b506321a321064431b78cb957a69c867154a3a8b9c47a5b8cb210820150600150500150480150440154c2053ac5bca299999111088880318cc012e4389d918923032322ba54c5e4e3d0c5ce2d5c82583d2cf084100a83000a82800a82400a82200aa72de89212c9455544ccc8888500e6d9e05a60150e897010140854ead9e2a6189d8ed2d1e245f2a6705332a4455496222232468846cc752a4600c8af50af0426008334c4363476f913748e6b0d84c916e72f6b150210402a0c002a0a002a09002a08802a955577839333334472222150425618164980394275010a03b489ca5a69286ba7a71b89736b9211021644ab134bd2c5b408888a221999911452dc8084a926383089a21835139d9453ce2db545cb1ae4bcc123ad45e5508410b22524201e09490820150600150500150480150440154100f18a55dac29ac9a4a1999c3c3088891000b89390629b0450b5a92e49de4a1bb53cde254354e2abda3214c553084100a83000a82800a82400a82200aa659922a95dd4cccd89104845880c28625c6a50dd0c41a829e2d8b26e1148f12d96f12d649f096e27042080541800541400541200541100552ccc44eaf2b68326826c8344821002c4f2b78734d140ce056e482b12794290eb752b78679491847382577ca869cab111114442222333895b5010a5848606112442073392b78c759ba69b8ac45b63a3727965cba810820150600150500150480150440154b5a43b3cd1111199888880290c8c1c203b1151881a82d2b263c4b5d49bd3452485c82413a490924201e09490820150600150500150480150440154100f18acc433ddcbb5419999a222111108820128e083c9a621104189431cbc2de3545b3acd62d33db0bd4d5e4d3084100a83000a82800a82400a82200aa5b226da6a330cccc88884444014dc500811da0d4844b240556531e61aae8edda2e91a5a2ac22d1e7042080541800541400541200541100552666b10eeeccc828e426642ca4201248ae8d2109860d46f70d06542b71383724994b9562b134f7593c4b33999cd3e08888a1a2929c154149d10082b4242b388922283501e5bc65d14bb14c25e4e5d1cadba55b4d5090820150600150500150480150440154100f18bc1e4c5a4a538888899991110032921c6504390a019318833b0ade523cc23ac5cd65a84d65bcda94f084100a83000a82800a82400a82200aa59991222a55554c58c511c4800861cc90641965929a09161470ae8de68e56dee269eaccdeda504922201e09492100f04a490600150500150480150440154100f14a504807824d0cce51555544c888890d11c4444082de1958cac508430d422a45e2a46f1a9e50dae2d2a55f25ae2a1e6aa863333551aa8322229794454070546a10c3278944203a5239ab7631c882459681ab9cb6975161b89c11122495595618cccdd911c8880059ca842d0dc1248e9154d49d84a2f26b22d865d6b0e45aa2e32e68041800541400541200541100542d312e4d494f266664444222228880616cb0a0e8624624134942c353196ceb67192f0c57952f08b8a98f4c20c002a0a002a09002a08802a198aa6758446733332222111114440209538207c3421130a441a64ba895c67ab65987c8b9597cb685bc7a610600150500150480150440150a504807825111c5955556188a88dd0d844440819c90ec14a4c44211656d699f062ea5e6a30daf1aa4dd2b221e6a8853334c2444656688759990102715120c368899703443b4ab972c638695ac4a2b873a651a789415555a84445a4e2691d088880c2949d06c18c51481144a146a1ef25920f2a5eda5eadeda1a4e2604466664eeb96a89728644222226cc74aa560112951218682042ce76ce2a86f04b34d44b17919692534cf96f8d56420c002a0a002a09002a08802a14d49314ed99222226660000044a77034904ed220602a984a0a098f12d75274ec90c64f3690d525738111144099ad4ab5c000025034d0bb1e1009d82a11c22131dd28bcc8db61c3cab940c2cbc70920c002a0a002a09002a08802a8201e293a884755966982222253511111434001367b40a1260512c8645275ba8793c63c9ab784639bac9b5a8ca4a810600150500150480150440150a32225836926464425511111290406a4387a0541510b2998171c685a3793268ca69a5b3b9758b7a9c111109585d0ccd52148880c1d8964442cce209c11a6f09ae4aa1c654f2299ed5d6a298663841800541400541200541100542941201e0943ba73555742222343111110204526a5763213109b508151c8b9647aa98346b7bc9696838a97981116084c60d8d55c88801d0d99044208c14a69066a55ee4a1b29d688d9314d96c6ae62284444762227a35b365911110307215324c0438910a421821a8c9657b5736a9b8767b858ab692124920c002a0a002a09002a08802a146d0cf2b8aae844444ccc6888822002e718e16c480c484ca2a90b30b586f6b53706e39573571238775348111150088c638c2ddca80024a4381c32188db59021086503ce531c29549ab29b8cb4529ae3b4b083000a82800a82400a82200a85d2266919495554cccc88891100c1185c5a70148e016192568ae2a45deaca19acdea2285d246a6e70418005414005412005411005432b350950842888266644442aa06eaecc2730084785614b40042a768d9152c5176f28d0b382f9713820c002a0a002a09002a08802a16cc8bb6ab97111133330000222530214482765133109522b5594c7896ab9047c683976aba47a78b9e3317125dee8444451108888cce5629cc040e25a141846c90830ce4af26e291d5daaca29d9528d5e59ea2ea04b172aecf572222228884444667152aa02068b0c60c2284840746c579138b6f4d56f1252f5188b96ef2d95020c002a0a002a09002a08802a144418989b336357122225440325766135a903a12b4040b04578b961a729a86b7a88651c78a941248403c12920c002a0a002a09002a08802a8201e294a0900f0491141ad28ada38a888c999ca220032b1118588a01e2512c5213cc3dd31e35c2b8cd3e5a654c3dd3dc5112666af10ed488886aa4440036c50a212e840a85470b6c66c33578f2ad8850e75570e32f52d282343a2d088bb9999aa2a91110182314a885398e29904893c14e0a3545a542cb5e5b3a55c4b3c5cd083000a82800a82400a82200a862de10d48a5554d511104444888186e9ce5a241492850089000adda30e69cd6ae2b04cd65addaa1e7841800541400541200541100542a5ad155cde10cc8cd49544446880289a5f22404dd40559ed4616ae258930aaf0d25dc6112e8daf22784559622228733364991111030653467208932951052a1716a79b48548a679cb18ac84b8a79217332dcde2a444444ccc888911225695004116e2581844a8c83110caf22b165eda61ee8d618a92619dd96aa8497645b8bc6a1111154422223335698490023978530a21a04213c3b1b157b468ca6c89ab57982c8c74769aac124201e09490600150500150480150440154100f14a32ce55408c399999aa2a91110a0801213338541882d91c88d1c9dcba456322cb3e5c3a42cdb5c8c3d5d3083000a82800a82400a82200a869a620e21d49555111044448cc104c4989e42151005420e2e2c96ea4dd9a56e8ad19e6a8d9de6b27041800541400541200541100543718f5518f2444422220000666c214088a30e44c36072c6a4c6b39748f08eb53179650b486f26af3825aa95c67ba111114442222333859a50103758360611b2420a8342bc89b5c7a658c497976cb4a89279b6a610600150500150480150440150dce5ac3c888892a800012218d138c2313b489a82c9a049812a5c353c5392ddd32d4034b23c90924924120054110054480594410594420594408594280594220594208599292490cccd1f055554e0488888d1104445c08299f214496508430d42b25a9e10dae66ddaa2daa1532e2a5de5b2c6b833333a568868794444555227200172b613984200a2543845387592c4b1a79c617a897986baabc916a0112d12165ea19e4cccd56c8888005591c4208d81708f12908d286e1e718f095a56ea26de069e2ada68049191115a5d555e24cccd9198880060a9c4254e0188a8d1528d62455ef2931a26cef0a85ee25ecb06680820859122666244ae8cf02aa6e174264885016a0872d460a4d344e36b3172c314338cf18ad4e9311c12222aa95aa3b999a32800a31910b85983b41ca552bdc4d3210bd0cdc62db448c2bd3549c80888894e444450e6a670b422220602ad0c4146368621284843738f50b6ca6d34ef7912b8f14d2b36f40284029a81029a80829a80429a44029a40829a40429a24029a21029a20829a20429a14029a11029a10429f1111118944333377a02076254a19573b178013304725896b28a649936a5884b59ac6285a8e1048015044015104165108165044075088165044071cace63aa5395c3508888a222199991112809bcacb035095a09a6011842d9bce5542e3b43a4de3dc1534ab5c55708810b28500b28440b28410b285241200541100522924924444395655557b689222833311020a14635c8217391045045a48ab32679a29b787bc16bac87b7c196a21111c6e55558608a099cc08050a0c42d8970d01156ae32469da0ede4e9852314aa4eb1ade64844471995556142252673020382831cb42a6890450594491a7683b793a615ca6a6b37128bc920ccd49d51a528d1119d4dc88005d8960680d0216cacd11eac966319e498626ace1ef269854ea660944456693684a3333465272001927651a843200b2a4336acb815497a5a2b9b82798615517c8b98128984511333346967642222170206754639a163c280b830198b79a415c7896ca21cab1595b47a89a09108ce595e144464942e8aad5d0eda04140c1044df2130a698ea5c9a244a119e9962628b9c761558762222ab80036418254c9b240b07c5a897638ba1741a9436ab31586951238a151114a4da4d2a0ccd1949c8005d896066d0ec01ca90ce6b2185531e5e498629ed146ae609a2e6044105344085342805342205342085352f0ec22228888a70aaaae344004e4cd66806b282042e8ce3315972b930f4734911578736474d13020903f209002a08802997886694a56ba944442222111133330035788256094120138434217867cb95b7a9cbc5193a5b6a7bc69a410480150440148a49284805984405984105984085982805982405982205982085982807c82087c82207c82407cc26668a8e2c884440122c6843881040ef0687484b2b4d630f6eb4c2356c4b274cf0b30c41043ec1103ec1203ec1202cc1102cc1042cc1043e41103e41203e497714444942330065211531749500a8374643a26a5b32a8965328797a86892177e1999de5110d5491098c94c0204a544c5c191582ad911d64a4e8722e2de6f0c96e1e0a69ee404aaad102ccceee486490648e12086a5022d214f1218acb0f6470c369883747986b8f4793745282a8cb93cb331a1a28181208b110c3ab45d02e03b49bc8924521d3c4da2cd31e42c10452e8a6a6732e6a8d422200290548c512616c02c463536994f70ca6e90b78a6d58e4b0f32042202cc2082cc2042cc1202cc1102cc1042cc1043e220829a20429a14029a11029a10429e13338846774829605027142117689b530a37308964529ab52a618a462b434578168211021650a0165082164ca482400a82200a452492492433248888a9999139133320104295b8cb11db418308509d42e254dbaa43d4ba2e41de48a4d2dbce088872624accee444686010d022635684c060e84a46d8e4b294eb35170b6d4ed88b314ea3202224bb8aab3412a9bb9810320a98c5bab43a022863b210d4dc1e154dc96351b5d09c893c480888e332aaac304444ce860402a50639684ac9208a1530b234ed076f274c2f087156d4d66f92822230cbaab4211c439b810428b18a35c2d3c822854a5d0995c349c893c2be31d4dd093e5c8088890ac6d3546666c8ae4400304eb034086f9004a8673572d456ef24c3136b58d9692a2d72f2c222432abd3121999ac3291000d3c988d621904011a5ca9a2c0b13d495d4bb5645dce14dbb424b08888d4a444d126676b0ee222002c26ea4d88640e02e846a88b16f92d52b50d6330b596575127934242232abb5121999ab4291000abcd08a511b84011a5ca9e2c0b13d4de4b423b5645c9621dd4cb08810a68500a68440a68410a68586660621211d5d1114ccc880c098594626d1e8c88250121e54ed8a9c66158ede95caa1471aae6081207b4120054110053292c0ca3998d454999b333221208830492db90431db2204189a552bdce43d492c10b55be548dc3e0acf13324e222ccca8f2a864a6160b248c621634d350122a4cc556e90b16f46f186830464f891202aa933333ba39aa19210401209b88835bd49102b2b3d2c51ca24940d425d1c9ce0d45cc6082400a82200a4695da5ea31a1511108888cccc44454081ae5c49815048cd17040d2d65f2e9a2b2e1a5ef1261ce2dd66a9041200541100541107a4110794110784280594220597296126dd1da09aa4444451110cccc8888040d5ee81904c904c248a1cdeb2159ee565b22a552f221eaf1af166b04280534220534208533288e910eaa6b232c666cf0444004ec8a220b076114528a87124756d8d722752cf571722f154b853421103b20881121102ca0881012403a92402912403a39482400a82200a452777c7846a933962222244441111133001975b506123047124733a27b398ac5a896ca9b84696cb588a5cb6aa111110961a218ce0d5d49c88005a4d5c6808c29508d5216d2c5a6b1ec9a6205eea5af285e6cb2604220534208532252444c70f2d5942222666000048298f0eb48c2216641884e50018270b572cf26b6d34ad16acf5733c20903ba09002a088029952ce7176d6734444422220000066a3928e8e2cb440240a4966a114d2986f752d1705526f14c91746d40088ac3b334b21aa191110011a0a9b8cbb30041248b4652c5bd225d49bc5ab1dcd4392de47082204848403e49003e48803e852411026129209002a0880291492472ab46cc88894ee44444b066222e040a32698c450862216a80ce8af074d7359712b6f8cf38d153639514c33ba899a223aa91111b18102308a0c399549905ba01acacd0bb45b465d4d59adbac4d344d4906666a4acccd348888aa6e44400330f0c2166960a45286ce8c855196e25357302b43396e6eb519342a2222b99b4a43199a629139000b13bb08499d861155a1bc5348aa455a956448abac5b4d8d2ce4d0e8eae44222334666d0ad12440612e8ca9404634ae418e259708b96d34f095363370d306a8765534210429894666672eaa4448f030233328eec0208c30447942c536e12641262f88b4b74c8f174b6a95194eb0d73c209039a09039208838a44034a10434924038121028924037c137333446442550106215623407b95835083445a91768a2977ab4186a979182a78010481b9048015044014ca492911e559d6db1598d08884444402194e50826980846c91606dd1ea4f161d8eaeb0a8f25ecdef226781111642222947a3976600005a578332015b9a26106512b02489b7a89464c86c43a798a9b3494155609111155260ccc99a0005e08e5854112cc19cd50d6caa45e19e29f2ea469f0aac9a7240222281111595692a800004ac36b617741260200542143b3956b85c8739c38793a8758b699010480150440148a50410da2523ba90c491138b1999aad20b0888183ac4231609ca9885b90164c535ca3e3265d0dd613d4224c32d50042d08f23330eaaa44466660a02c8c54210ab246780d2772f44c874e9032f7508af6c9156f241111248888a433dcbd00002d04131bc1e0a29d1032908a9453b49a5bd4c235e40a1bb055cc910410da8410a6455565984ccce095ea511208881021c64e054da891cb014c1a49321ee31caeb119ed855ae56865841201f41200541100524201b24401b524984512f133562222248c66666aaa0270cac4f12221446a052b001496d936f3094ed6894b8f6d8f74948209002a0880292402712200ea14a0821504a6266a377998a481111123643444050325b9789614cb4016907172573acb83a8426ab7259ba6258aca0044445d8cce294e9a5c88880094d2b1502c6a02499c4e445cb1aa159ed20ed5b121e119e6a4854444578a89933334522220012a66871a943200293486284175b6ca5b8a177ac969b55b3792208215108214c8a2221dab1113c3abbd350888800a94b9acdc0b9000b3a124bc359d0b1ac4d142d1e4354b21e4b082400a82200a8220328220d882202a82202e82202649002648802648402744da265e92956de4888891110444454cd4080e1a182948710850254d0656e4e29dadea5b1e632e9aacdf2172eb84921201e094922201e09492100f04a494100f04a50280782525048078252333334679555586a2252284771110206124a932187b10a3505733b97486ca4cba976856c8b96bc9c8914aaa0d0de855d955a6088890d0080d0586694a2d0830d40d6615e31ae84ed91e871d1a2e66d85ea626039761955555183322244402087611b5c2a4470b75045bc69a3281773198a6b98b4a3a8962ca3981556a1c504444cdccda1552518009d9208424c31691cd4544f2189ef268e25ad2b2e61ae9c989262a80491111146048895d8ccce9ea4540c16704901ccaa8d4210ae131a0a6c55e2585eb2d5a62de1a72d9ea803255324b76b9811155201a3c16a47b910654c05754006283b97483429a6bb982839a726890204458d91e460555e88808114e10c409668995850186e6f0aa1cd924e1ee9f295d26ead66404888894cad4cd0e6726aaae44002e47428d0760a046a8d2a98e3951365782d50f32f178d0f22a5793c109990b2aab990ac404d4511231dba8244c01aab004a093539d5b0a39e3d4a40c5b38dc609273aaa635c4588619222233311110206475489321b32160a80a51a958476b723a5b6b498379bc54c9b7a412101a892017c92012092011d088888b3baaa9b45dd385029949920e5ac4d0130a838b39a4c4215bb41e22b323c55cc1a4709080cc4900ca48409048408e8444445d508ccd99a6a95c281c9160c86298d441184c1590ea609eef0a9e5f249ade2f2255248424064424063422062424046422041248041244041242041826666a8cc44c4aa0208430e6c0b04e8721464eca32c90f7437349049512ab72d42eb0c48201e22202ea2102ea2042ec4201e21202ea1102ea1042ec2201e28202ea8102ea8042ec1201e24202ea4042ef98255541477949333060421324879b3a5310590843b96827517652ba18a6b96c8412a6c78e1249399141b3b32c4e22221999888889102043962831a5188c013150e3dcae53c34625cd4b1e2dacdd53b2cdd408888ee4444d166a269226cc20a142a72410ea534d00848f8e6374d930870f42d75350f62ad727345331c2222232aac9999114801310a88da4281813ab2522d3ce43558b54c3dc1e5cbcdb893c1cb0eb6ce3022226666648891104d240812a452b830788d0616320268cf1376eb4d94e8b8cf5384b0ed54024ef1864a44442d0cd2c889422260814e6c2a570c88e20ce418538b3634718d75094b7330a6e7912b3c220435a42033124032921024121023a92222664881725333903041a61542b93763056280621a58947b3c79859174ba87951a88109019109018d0881890901190881049201049101049081060922ab311b1a200821890b122d1bd4844a983209c5293c95babada41dcc3343d3f0a040baa010ba9100ba9080ba9010baa5110de548888d21c44e69954041d94e0ad086db14250828a2185ceae64c592859e6b1e312acd6604a0500f04a4a0900f04d2aac23a1ca41b9a19911108888810532a15b99c90885aa028d62ce533c5d3c21b5cb649c5e4cb65c3d20266728888b2b0e86ea44440050c22a2167007650e6855938ead4337258d6b4c68f714d48b2f2c1999bcd11113ac44ab225208888203b1c096022923085191d89c52e5cbb3dc4ab6542d24bb4d62c4f0cc2d32aaeb5086a86c44440050628e30ec16c0552cab374979146e26295178f3086a38e59292c213336791978628555444222233040a1564106952432503a3c729a7cb16884ac958ca7a87b71986b9e1090191088189090119088104920104910104908105ca12ab323c42a80821910993e2d43184dac032c589d23ca490bc29a30bcd54db3f0a010bb0480789080ba9010ba85110de148888cd1a4459ea1554041d94e908d07225425082c8da05eeb25f2a45a2de72ea2d950ea704a0500f04a4a0900f04a357738944445872242533311110201625689b2a3119074041c767835ab9ca7b95864396a8bca8abc7a20e659e04d72598888844412c568d295e480406e48085a11a1e4e94ef29161d9d60f25a1dee489336844444655553337222002691a11948503025b343a5b72a869b16278c567ba488671a9879610d11d48888e21a69872d4d54042994c49c2e8ae9425091621a05ceae459e50eae61db2e611da66844446323b935865887221111001b76574a02892018c431b897b86a25c59a3b7c6b325973a96ca9a20e4e9862dae4088884440000ccd11e56a169184804c0b0ecdd8171ea62da4b1461da546e6daa31ca8082403c48405d48085d32488873046668e86d50d102222002e54ca409961122f086a3099566a4d2c4b2f5706f38f58b36d53812101f12401f12201f1949632295d9aee6248888915444444cccd000611dd81948c1448e2cc58ad27169e1a69d2d612f2a6a4d9ed26b2b8475354f0aad76d2222310644448800506ec8a13438104a35684a352aec79656f0d73146e8b86ed89340212032212031a11031212023211020924020922020921020c11766822252230406511431297493603c620237641a589857658b97a8a7b589a7e12021744ab3331999c5134a22231c888891000c2ddabc6220500c9b1109a5d3ab464d4c3de14a4193d2e3cdd50049001448401448801465281403c128d554eaab0d91422222a8a44444666600568ed2146360a42b4664a2f74cf09928f134d78d91729277918ed5821478465551a982222255333344003a1647108b2a05325494352a97681cb639ca791c7a878b66bc99e109019109018d088189090119088104920104910104908106090a3b99993322002b10a190aa3c048559bb31a38ab5144d40bcab1263c1d42dc400941201e0934363a57774768111163322220106418547ac128320937037254ba68c99675b48aacb9b69589ab9c11201751081751021750a017508817492017091017091016a0912b11a22223000b291198b244050389924a35289c4bddcbac53add4b3e2cd43f12080788880ba8840bb1080788480ba8440bb088078a080baa040bb2606664ccc85d10141c548d084f1d92012e5c0d26994a1c55e49862a3299aaceda0042801212924924926233aaad3b51c911112a3d99998800a342c604959d81aa10929b2b5bd4c620ce5bd3e5a4cc38c0d4b653088882a4446f26784eaaccc200ce622a8136740a8d084d13718b6f4324f4744b371930e305675304a3a2ab4d2dbb1999a222931000b942888621d02111a5429dbb0c5cd64513cb1e594be354dac34d0e544cab346c0222244400082806ed748a4212420846eb70750f2ad6ec6112c7913530b4b70d2c224b4443109199919aa223c4488803c92d2b0559e02441a10a418e5cd2938b4dbb56595ce0abb55e500924444389c1116453666a852222002873a3b4096718026411284a853b967257a7198b5cb959ba57c9c10a01a892017c92012092011d094baa225231999aa000b9428c8c0318514d9bd3a19a12e32c3b3d34a935a4512db44308440cc4900ca48409048408e844444d1150e25c88ad00aa58a1cd670c814582054501e90eda30632526da9d26158e9e28424064424063422062424046422041248041244041242041824444ac6666a400ea82c26284613500ce476652ec290b50d4eb56930f12b08d2fc2599a7bb3b348a444436777222110016528650a442079279c1cba63c7b58993852c7c86b6318134a9a012021a52021751081750a017509017508817492017890817a09222119999a2000b0938c29da054c832a1c1a0ab94534d432b935bc92b4143cbf1110d7453266e44448888ea6c222352a0026acd590025280e9122487756a53130b6ceae79686f42cb4f795055cb3ad3c34c2222199991110888ad40183528a9b03a099125888125acc65d33d5bce1435a4c63bd4c62d418ef2d7576f0a8888666644442222b5000494c2b0c0e826046e224696b71358ed44d18f1953672b90f2cb501240341240339135c7bbb798580000033322221111a9840456c16754002132ac113b2ba893c6978a528a65937ab96978baa8108803c4a48403c12928201e094a0500f04a4a0900f04a333364994544277111a89668757010253824b617c6c70340397395a628cb2984a5bccb84a219815b6aa410d4888a60951044455dc06964d9dac90419c69402091229d1658e56cda2b2a6e0e30a5ece4831893677544985555111222002ba37a48055b41026141689a483b79627a5c37c21386b637a9c9812508807826ece4a0a19da51555504444040dac94e681584680adacb1db11ce2688de132a6920dd122569e5862254444578857a111010736572340178913824048982b5a67365129ab46c9aab35968a0c94c92de15584451c8068ec4931969c4180c16e516e188d25f0ed09ea1a562669ca1a283253246648811117bb00a2733c5849110609a56648c2b4379a53ac25794916824571b8a1ed548858ea965111160844410059e08ee8d2708421680a5a6add5a0e1d58ef2b0695cee5a132604a0eaa265e6d5a85c8888ccc44410931821e91e8944c852ac0e45b162a6dc09a0f23146417166d81e7842206624806524204824204742b0ee67222c2eea4884608064826a2f0a9427012e206e494d2b1659156d6538d4d72a5518212032212031a11031212023211020924020921020b922226833333670059426141283b0c0467239375a149867561a98975879157a84801282403c12666649528a884ce22233110eaec0204a2c487882f118e06811472b6d505852e8cb7579597374aed34024202ea2042ea1402ea1102ea1042e92402e12202e12202d41636144479913320058264231973270088469643c1ab7589b534a2a558ab6592178224100f10901852021762100f10901750881761100f091017890817a4800021b1b99cc0954b8229ad5990aa30c01830c3925b4ac951ba434d342cc3954009544d8bb662b23a222111108889999a81032d9bab0126108a1e180c5acc5b563bd25cc4956534c45cd2bd3117340d184926c6666222000444aeb08f8254cb2622007644a068f95316c178329170f4cf7294d341bbca2335c29d1b322209aa89108014c39c8c582b6202a3b13253e0c2d4dd5ce1bde4d59092e45ce0940a01e094a1a62acd8a8d110d115554444488004de31482ad016451e885522e9a0f25ce269db2e72c9a6c9f2da8036c8694aa9732221111000055bc48314a652201507c2c10747ba9386389674ba90976883b29404465ae2221dcc910c94c94102884d94660131ac1c6229dcc926b158a9592ce6a2c95e6b264877733315556662562342842540098172611ab3600c8a7579362b5481ca42ba9858b49a3b4b3a981e01e8aa2ed24cccc888844440019b25420d29da8c498496c2c85721ea52d172e629e6241d2170e7024203e24403e229a9d5a526e62a0444451108888cccd6004195cf1580448d091ccc24ad661b2e9e2f29d252caa1a5eae172a08aa48bb9916a60000333222211155c842b04a651057323a1132047c8b9a68637c917967c7a46b99c124200689494100384a502807825a6216b31e71da0444451110cccc8888100e56941904c908c204870dea619ed7231eae5965d2ad96f0adea2b014661898873a56222244455533302057189106325a42506734857691b8aca2394b87ba949c3ba76ca012328d34cc48c5991112aaa999888138a14ba0359182d1d280ac9cb3a4655be4324dd0e5bd460c5b65012080788480c28440c11080788480ba8440bb0880784880bc4840bd24888a054e15d80108c585d0a140ef019ca654951a9ce04dd25a05631285e95adf8a8876696bca8444433332222111158704029517560c413423811032b5b879ac68476a97a9cb3acb59b85a814d432dcbe33d2222199991110888ac01814c0a9b03a099124088125ac565cb3c4e53dab3b6253ae4dd4530672eee88f0cc4288426642c4321404b62b4b0e88c78c06806ec4c38b712254b31798950f33759341840059820059174997666a689111114443333222259801035728560113a432962063b5b97ac8698b4a78ac5b4a8cb759ca8090810892010890802cca4924b998d314a916f4444446666222228894a040eb28c0d8428642619086375712eb8cb4e930eb156736cf12d975603a2322ad99a9c3111124db0888a3010299239abd118de08421828a35bc4d64e455b0d64d4ab44dbd65114f4ad2c8d1506666444422222888b34002cea8b0c0268402654c8476b2f94731788f52f6c51972f530b750466635435ce49999911108888a222cd01033aa293049d90881e2209dadd4e433ca3d3453c1c2dd3c54add40f998f13171584444222200000666d528804ac6d2a805428042706256d18f536b5366af2eb5030cf6ead95018402118202111bb7b546a368a22222444111113335a90206753576022134104bc381b5a49c8a8c9379867b4896a795b8aa80920028910028899a1d4aabdc49111122a88888a1b239800cbb351c8090428a91bc295a45e534aba35cc1dba6555e43565d4088807848408048801665248403c12928201e094a0500f04a504807825243449637b5556482222234331110204176589321b3210c45078579a5cb68a78346b9ca83b8976b91aca408d9911c9562244684d8c0411448d21ec560d025941226e5b1ca959ea6ccb169e2e8a9e62e48435522287954411115bb01a573386941106b2ab5002483794586ba58367c9792428c9b7139214ce4d5d99a26d1110d5488880064ded841b12814892cd8920e0566b1d52f1ca6055f2a685ae1e68488f484ac6cd706c66aef244002528ac340e610f250a8cb98b94562f1638d075316f49456735930109990aaa9990acb8053293a42559a82044c1ab19c8b95b523b48a55934b8c3138dc30c9332d02f55166266668884444aa004ceb6821047408c4a734b07302d6f9596f284f970cb834f7183442459998ca733389622225455111134020872c560932715b1a0933c1a964c78b48a596b73886ab74b6caa412021761100f0910178908179090999a390a219a2ac405058a93091d02c4c482b1a59b0ba592cda13d0cb54ce33d33c450d7774acf5370a666644442222288934a002cf8938c02684026568847730b56d8f530ec6af05134af5138b5433ccc2b4665ac9999911108888a2254a8009b523db009a100994e211dd2cc5b63ce5bc52b2e21453dbcad55048407c48807c45249d1ddd914d61ac88889112eeec58c006a24c5c1d0ac12e89d4d4a564628db315269a2b12a71858ee26882222235aaa93444b81159040367b1370c247881602aa22b543689769578aa9569153461b9011510498621cdccccd54888910026259d446008c1d4acd2108e56f1aa6d9629e2adaaf2985e6e604911111c48a9624ccc99dc60440c218494d651ce25c42d08291b15ee62885ee1b1ed72aac95a65824805f248048248047326666688aa30444ec040ec82a4a34604e2e1126a8684d35114cf12ed3148d2b03504409020924020922020921020a1166654814463b2302063875241690b97508a64873a2491651a797c3182b935ab8016664e21d19a648888e144444d94082108c5d2a54986042e58224f1951ead8f2ad6e1eaf16d28de7024800a24200a22940a01e094c5777331111482222246c86888460a04ea6cf136295680370122e4a6d4f9674ca85794f90d934a7314411111499a38e21a25b428888502349ad3860a3c10c0124e4db3d1a8c35d1acc3d365c2bd8b4a126eeb3542cce84444aa8888c6040e272b02f0c588a940e2148c75378f04b72712d15519662b730234333b555472a7222539118143001418576ab63209012b3745279ab568c3876b4a9c98a9cc8a99a21100f0910178908178ca222219b913c088bc30300a9d0aa96480c3a01c209d5b513acc53b2c4de561cb5b543049000c48400c48800c652420040949577712ceacb1644444666622222a8b48e92041148ae13842a642616aa63756c8f91290f3956cf4d1870f2cd9536c245b9684a77693333222211111545a40206a85c2604312310357571ba97cb4684bc8a6977cb39bc88a59a6141201e0933337584a5744544222211110208635a173b44226190350816b5a987ca87546b9c989ab96b796121017492017210216c91016908bc0a9999a342110104308b918d582492832899cbc5324ada1543adc2c3a4db540061000c60800c454090030963333555974a111113552222237430107684968911b2520539052b3746cba87b4a894a7cb6a8b76a48a40dd111a22222488895d84445500064c95cce604828049522a2569f10dad19e6e9ae85e6d996ae60 []
private def s7 : State := ⟨[1090,1057,800,224,31],(readVec13 [0x8112841410a04501280522090848224092028904442211104881428212108884141820a10488223081820c085102841410920488,0x12086403101840c106042a01480a20506421208902480a40311088444122051018484222109082840c142091044820c0c2051024,0x1480a205082821408940490244]),(selectMasks 0x3fefed83fffdfe6e8de0 initialPairs)⟩
private def t7 := readTree 4 0x24400024205822805803 []
private def s6 : State := ⟨[1156,1090,1057,800,224,31],(readVec13 [0x82441120830308144092044a105042811404a014882421208902480a241110882440a141090844420a0c10508244111840c10510,0xa40510282140894049024412086403101820c085402901440a0c8424112049014806221108882440a203090844420a103050]),(selectMasks 0x3feded83fffdb66e8de0 initialPairs)⟩
private def t6 := readTree 798 0x508000510000508078652088010948280002524888000848004844004841004848000a524810021291100051040051020060500010500050440050480052100012200012080012040012020012100f34c42000444000441000440800440400244000a42000a40800a41000a40400c22000212000a11000a10400c1200079296644442548333300152149c073b6073646143891a759286a8695b72c2ba57358cab2ba789961208001204001202000ca481001482001480801428001424001422001420801448001444001441001440801418001414001411001412001f22aaa2444cccaa82666640602e82b946d04604acc04b7347632f088d512ef9314d30974516f52934240800a41000a40400c22000212000a11000a10400c12000222000a20800a20400c0a00020a000a08800a09000f95523326665b94442304037121054463a83566839b7c279581897a69678b5a981b27524a19012020004a4901002850002848002844002841002890002888002882002881002830002828002822002824002a08079c529104458d54de19ccccc88808215c5188e2492c11430668d66dce29a1b2de9272962d2719c5caa5a80480801428001424001422001420801448001444001441001440801418001414001411001412001d30f04cc2882aaa889226606030442174866cb308e8cacb4d2a364e4f0d350f53798f53276f952c240400a14000a12000a11000a10400a24000a22000a20800a20400a0c000a0a000a08800a09000e9b4bc1877461955333322202016386795322b10a60375896489751a517894a6bc47a59442ca8b981280801094850002848002844002841002890002888002882002881002830002828002822002824002a08079a5440801094444111538539763333220207691cb3378240b45401aa995a6378b7a5b689c56a7b4129ba882659c140415c49999a522323a9a928082b110da1ac8c029cc8219a50cc3b15bb592a5433dd44d3c1433dc70850002848002844002841002890002888002882002881002830002828002822002824003869dcd9a119d1d11104ccc240d44841d120e54de0a99d9458a568eed90a1e616aca249ac6af0658428001424001422001420801448001444001441001440801418001414001411001412001c2646a4ab0aacec84882666080f02420b48c76f26b26ad6a364f1952d08534e30f3565896d50c33021100121040111492484400a84100a83000282800282200282400291008690408690208690108745211000a104009144444f0e8ef1722348886666620612ca8b00878784124e4f2ce2d52996b436ad0e50d4322b57974c30b48284000a80800a81000a80400a44000a40800a41000a40400c135534488715100232162987016430b5874154b54396ac58a13896571a7b4662a79886221010e20810e20410e20210d22014d20814d20414d20214d120005088005082006caa29341999a2000b90a8cdb01d3904529da1dc24d311424bb2bb41cd23b4c30c294c3084400a84100a830002828002822002824002904086902086901087256522de1d18e9844449488cccd00411498429c48ca4ed5d2ce4da2b09e2e729551ef22e72119d629a6884810434808432290880150820150600050500050440050480058a3bba2ab4ccb19999c2a2228889000b415b83a1c82589bc92d4c28d2344bb294565e0a52b165c151de52084400a84100a830002828002822002824002c511aa960d5dd554d04448889004119cc86a61486c811429e150ea6d9ea5a2db24ede0ea4f2e5a268480843129211002a10402a0c000a0a000a08800a09000b1716698a71b53b222224444333310201456807b24342396a1a3638a69c75bb85917a186c95bca95cb87a410880150820150600050500050440050480058bbe559c34a39999911108888290d64b023b599128abd02ca9d3d9c34a045e40b2505c24a44b03cd084400a84100a830002828002822002824002c4cccde9999554520850c85d4840245909dae9430c1e8da6d58c649e31292572e32a09625092ae32704b336aee666cc50911228a4ccc4664e8ab41013628560f0c734c1266ed86508b8f4225974e935196b82e95578364211002a10402a0c000a0a000a08800a09000b169b877607912222333311110534024480763213a1250075514c7896baac9b8686ac19b7c893a69a12422005420805418001414001411001412001482043481043480843481056a3777834f410cc666664444422208490b32a8e660443636602cd76d30e3410ecb14b96f2ed500b8f2154424042189aaa79896ab811111222244433385ab9010957653062143214a9324b7847ac658b7c3a895b496827c56b8a82d7199916e444444cccd989509652890042dea269e0048cc5adc1ae8d520ab24ab11d15e722d26148b20ea04208021292220000949210402c0a00020a000a08800a09000a4200024400024080024040024201e514841003048000452844000128ccce11519120949c8884444042195f100a444dc08d0d0a92d69a5e316b1da26e32ce62eb1586b256803333788648255245010542619c05163a053938cb88b9a2674a712549674b362b789497a8e1112945554cc69ccc8898081e0d06164dac9d011414d0e6f2a1d849b2de1e316c669b1a8a6065888400088800088200088080048800148400148100148080182b06888b1244400e264233144160c88d2a8544c6e34b126b3430ec986af368f0794d0c222000a10400915777a89666784444333320302519107a43932424766b67816579ab53ca845bc8a821b99b15a89812040012020008a42080541800141400141100141200152f06ad12f77524444488882222660426ac2a0f2556842816680d0b70d4f9349136f786b2c719518ad4f48210402c0a00020a000a08800a09000a94674a55511111844423333650034923620bc154031755b195689a7bc7482aa9767a68b28ba29c9a12020004a42080541800141400141100141200150403c6290820060900f08a22233c2aab4d991111ca38888103298c341128a50822845da1d5c9433d5e3cb1c2de4e539b9e0cd50088800284100245d55525d9224cccd55080049e1884294e016c8d728de668521ed90f1aa2ca921a699ed06640420805418001414001411001412001528d290aab3306666c4882422c4060d4eae35286a8620ca17318d649518e5194e97824a572e55731382484100a830002828002822002824002a08078c5210400c1201e114a1100f04b0aaa259bc2ab4199911101040a30de199393482c022aa0bcb59c544d0bd9b5648bd4a65a5d3cc0c4d796e8e222224661344b04b48d42e0722c0070a05268eb506902d72ac90c496ef26918129251c3c3888899200dab19352b88c82521001cb01bca45ad1422bb51cb2b9c0943cdc6088800284100245d11159e960cccd1148005499c84290e2500a5298dce68561ed95ed8caca6186962630663842080541800141400141100141200152916ab470cc66662aaa2444280e432c4e330874a04a068ac06385349714f73196f28f4c916d97534210402a0c000a0a000a08800a09000a97779596662241364137895241030481652cb76a799076092a8435ba8c114358abc38b25c492cba9c12484100a83000282800282200282400291008690208690108705622a5d469a1d11110ccccc888440c85589c1e90c0d2ca30641a22e69971d4b22eac6569ac67255aade904208054180014140014110014120014810434808437311133335082888466662c42a06024ace53008766cd16128e827894ab951654e3162af3456cb4f34240421899c657b98acc22222333344411185b95020a856a1063241324c713cb78c75b9a65b7694a8419ab379658ba814ddbb54ae408888a22219991142d3a80824c1bb0310a1a09d91545e42d3dce32e3559d13cbc62b14c62d3084100a830002828002822002824002a5dd5999a6450a4509cd4c50080611c54ee826dccdd81a5a070962ad11628dcaacd726a32ea48490820160500010500050440050480052100012200012020012100f24a844000824002420801824000429114cce095d909c888444404225d5a1008686ccd080f24aa559e2f16b1da62f2e52e28d9e516a60526323576442480104789415b04198236a03ba7721a6589935247a66b32c893a795861082004492918b34251a333bbb8838229b21580b3c394c934a540ad1e5c49ba8d5e228c5592c89c548090100025210402a0c000a0a000a08800a09000a959b5334a46644443335111220017b21789a40a8301ba237836b954c8a7596abb7c6c29552c6899a10820160500010500050440050480054cb655b9b99999111088802944c208323b118900ca829a9cbdc35459523dbc8558a2403b548090820150600050500050440050480054100f18d223b644bd1091120a2189a88118c29b2c39148261a00653028b545bc8b9b14dadc354adbd5bccd084100a830002828002822002824002a61e29a99ccccc8888444014ee4524119d88c0a049415d4531e1a6ea6ce922c41e925a29ca40491100004a4a0500010500050440050480052100012200012080012040012100f24a59cc6915766a714444422222111133048953807c4a024b12c6320619b86a5c785697abca6bc15b7398a573bae11040044a65dbe24acbd911108888001882a1051bc909895045cb1b22d34c23da3c65b2d5ab44b42d3c563ce090400090200044d110e159d914584448ccc955499c9a20c041ea6c503066ce14119e12149d4ef26989eb0ecab152589ef2b262c04810001290600050500050440050480054100f14a5048078251556248888a9cccccd5a1044440c2119a72c8e854c4148084865f22d29992a5e32ded52ada1e51f2688444001126666b332d2e88890ca4e002e4ad620708e0a848732727038af56cad45694d04f30c2b65512422080089711184754815545512223330203766b9c0152b2a301983a5b42617ac67845ab93189a64b79c89810600050500050440050480050accabbb3bdb1c141b1288909a200230990d4d2c0048e4ba3ddb9b12e244bdb44ae5d1123451ae55cf0920c000a0a000a08800a09000a8201e294a0900f04a3a350c42c529199998aa211110182b8cb3ca1d9219024041590ab4e5d3b450aba4e52cdb4648d33e5108880022511115ccda118cce15488005d849c6410c096c950de50d86561eea16b24a9ac922e617229a48441001124666ec888710d0b64e2220a124c2c9807149222069266572af458c4b4d136ee2b156e8eb912820c000a0a000a08800a09000a1479884a65591555133322221440324a178698c503b25704850a1b3a746979cab1a2b9c663bcb9689e10600050500050440050480050a5048078255554a0ccdd9651aad0884444005a5128c14680b0494ced716e2a5d8911ca1a6ade0659e0a325e6844400112f176ae34b22224440084c0e70614ca434480902928276d30eb4b64127162b38b0e74d1422080089222265333684748a75111040637793260541521023913298cba56774a586b9b1ca85b84990124830002828002822002824002910086904086902086e52c4524abd35c1999991111222088100ab3c83c19590a2438c9b1c5cd32e3ad3da4520e42dd348e4e55d20882002259e571965c0888844440108c0c58e919c86049012f2164e2d5da69d682e1431e69d61a2ea64841800141400141100141200148204348104362eef14a226e64666488972a2220812c44caf00682940e234ec36919244b276f52ad9135790aad15382408218956a78c9cc7b222223333111444859a50204586710692313214c4cbbc8bc5a9765a86919ba3a468b7795aa815dd2accd45c08888919992293314d2300831ba42bc00991885b32c5e156324b9ca65d3d1264aa3e42c3d540830002828002822002824002862421dad9d0cccc88884440014aa2ce9005da4c89466c1454d31e1aa6e29a5c6e11ab1d25302584a0500010500050440050480052100012200012080012100f20b48acc538abb2222219999911088821492dc039a501a59180c330cbc3562dc2b4bdd6593ce555e2ae40d30904000257195ddea6c444451110ccc88a256940408e20981904ed04d289eef22b15ee5a56329166b18ea61dd966984830002828002822002824002a08078a599912aa662084888c510c6cc54080651d5a600a312c1a5921ccc5e6b2d46cd49f295ea2addacd627841800141400141100141200142d4ceaaa88ca48624e62862a0107244f4796802e134b0e94a62ed31642d794eb382578898d7282490a0009088009082008ca490200425208800a09000a44021a80801240821a40421b14925050005048005044005041004852881002129444021c42021c80801440821c40421a985964444254633330015212148203ca037947b43b95682a1767a958a6cb585378b689b76a92221010e40400a20410e20210d09c1a1111312199808322a0959b2ccd051940119b45cbab8c35aa5bc34c8d2bc2c0ba4c512020051020871010866599a0d111154dd88041c8cc59289e4a281941526d606d1ce56a62256dc9d06ae0c6309a30880843126666d32a888cf04568020c8442d86915920a6861352e2a572d1436aceaf87154f0b1224eb2433b31999a91a339292008292209b590cd45031029cdbcd5ac2640ae3b4b45bd63a1dc154c49104800504400504100464cccdca08889cd04456e25004195258c9c6a6db014c808f22ac652a1159deda296532a1d4611e66882200282080222f110e88a88cb32ccca22224004e46c6148d2230055082930870eb374b562eb9517386f6aa566d538410401094f10334cacc2b6e8888666644060a48220d8876650530d0c8f0c2eb536af5396b9454eb973344e393c448911198a222abdc482831a089202add6315318121b48c5e3d55cc3b11bc3a54c9ba8c47091112c889488e244445dd1e5404214d98b1071de8421080a6e15ace6b0e6a1712d59eaa62d8c4f1e787624417618cba912220936a5154b07c0b254a8024c8391a8765789a63631b74659242138e221010e40400a20410e20210d22011620400920811520211609000a08800a0820091201151041151021178a2209999ab1d43c40013890b559ab0064bc25229c1538accac3b10bca55c4d1da920dcb470822002824002a0200490403682203aa52c9655534d462b08888a22219999111021acbb38318a02118e01450bca2b5c2c5e4bde429cc2955e54bdc356110200490408a90108b04800504400504100489008a88208a88108b25d920ccce4d5e908909c005886994f209402e8a0e24ea5ef2d19e4592715c5d232646916e40411021129208800a09000914924f688532cb10b8ee22222a88466660077044d206214826291572f0d124ae94eb74d98b166d792a58b34d4c223241abb94491113ab3199800c3ab20d49105b01c23e2ce2b51c928cdd4209d5bc30adcb9654c12ae4d05110aaa8888e4c222002f2cc6734a8180828f030aae47396d4374a4e77531584d4527730246a6690e4454722222cf12a020ac88a47643750210641154cf0992b6f2c6b6336684f194e8d32c122119cb2bc2888c92805155ada1b64082823a089bdc2194d3654b9341418ca3d32c4c502ac244ee9082884c014ce82746f04806032cea48b34a250c6d2b146d12572510eb30c3122344419a889a99a5b8c883844aa114009cd3b08219c0d2393542cab95cd355e2163daa8cd4c090108a85008a84408a84108a89008a88208a88108ae55cd645a9a18e0cd10d154009c858442e92c150a559d64df22ad24de286a31da58d160aa72e5081204f4110014120013352cf1775132b28888444466662222180acf02ac08844664282072f18f694b78d4f270b4d72a54ed91748208800a0900091493bbbce4c445b3b0a2109990ab10a81829212b43ca41e303c054b489b2a65d28dcd653c5dd48909d5a5110410aa25c9de498ccc5d91112165844102166494dc050e5061cc29eeaca6185558aae307228ca86d5a5033337a6665bb24524324500942121618670c30ab3637bb29a15c4845a8797a855b86587990210213a10413a11013a08213a0881392021150a01150881150821151201151041151021170b4299112222a9a8483413909ada3c8b852a5012c8d433c9c50b231ab258c59cb8c10822002824002822038a0200482203ca5269bb59a47a15b322222444433331110081756906a2134034b2124378b967c5a589bacb7ac8998c615a786aa133332bd088c4b11a194a392820391918d3298dbd03b0855d924ac59d2a3cc62462b0c5ce52c4cc04ce467692ec2230a4034d705892d42209066e1472068e574b8b2ce90f2a4c8b0272b10412001411001410401224022a20822a20422b127528788985666333322203064151178b34923602a028635b49a4a78b15cab94a617589c459410880090820088a4904400504800520810d20410d20210d4a49254eaaeccd129154888846666422060e24d31288266b620b20d54eb0d44b4f1656f38a2c56f90478297442aabc1199a2d231a0b0880839a131280a650b9029cc2c544dbe348a43bd1cdb25e2dc9435490aaa4666674a888c82222020ae90c4b669222500a60686e553172c54f714ceb35916c42ed124344295320ac4a22219999110180ab93883221c9d9154264bac0d349de4c89432d4b8db4353adcc06a66c8444474222f128ecacc020b08ea46122590c2c064c778f57295712b91786972af4e29513340888a31999d62c9ba30b11100152a2bc600985b4b9309b65d32a44cc253d8d4293ba544e165acc08440a68410a644cd8e6691111995d5604ce0888400a5c689a68d430dc0a0d1259472461ed72f12a1f06e5a21a95ee784110014120014810434110264291e1599925966c88888cccc44451100c25f2145808ac4e842091a1ea25d196de6b2ce96531aea1eb16e90422053420853224478cccd14b6a3422644888602070f4e2ad643285280540c830d66af137144936ae6cf16b932c208800a09000944027208810a16489ba56a79251111143442222366501084367b80a1c241204a6a25b9386a37b95c957c8b78c3a397b5a610440050480050440910440790a2b9b46455348888899999111222280852b43ab018d918901d2512de4c234bade35143cdc63a5cbe4dd2084100425249208800a09000a44021a40821a40421a9492b3454c288d3db2222219999911108190abd103621d9c812308823c5cd3ae32c3de4d8e2d3e44dcac55b540968cd4511119d5dd8a8884420164990e40dc9086040d2d9321d4e6ac6a5e3286f215a9aa5ec658714532332672811100a87659453a106910484356c6a372984219bb2839285a64371860a11160cce9199ddd08884441c4a5544c20def09c0590c2e6a5d90963121a6ace5172a2da256a6042085312908211448908b91a23a40caaa2b111198303ac4a58d12c4961980a0509b3acc3e1355e358cd23e4431d5ccd089008a84108a44888aa44445656149d8201ce55cd06814d8a901086d66de1aa30dec71a5a1d51a12ce62841100141200128801b41101d426d526d0b72b02222266664444888a024ce904ec06296625940814b78713534caf74ed70b8972f4b93148208800a09000944027a08810a149999a665ddd5544ccc851886148500c22904a2a40ed5b0259de56c4ed2b2090aae3322555ed0930eae889722b648b4c1111222000510493307a6521a821052b537387946ba4a798694a88ca6136c90108214c4cd49c4322294b2a220889112803c0b31d1c022010990ca3c5ab895d2dd4be4dc13642d39ae34b082200282400282203882203c86a14e58dd2e1844444cccc888915500421f1ca580c708c4816d66ad15aa1ef26ad21a9d66293259cdb29041201f41100141200130801f30401f28801f28401f73792d134cb70e66666444442220008416a0c2ea8664e5822860c9150378af2b5717539218d0ed12eb544208800a09000a44021a40421944029142029314a0821504a82800282400282080232aca7044486a888892222220214c66f74408382cf0a4116ad3174e78f6cb53750d8f247129852c4120014104011141655718443733622202016573918403b825306754a294c356a291897a65ab4ba98c78a09a5d8d115519144444a0041d14a9cf2410c466825216e9a1ccae60d9ea5ee0d689871ae38824002820802820854420853430eb3294ea63066664444040ca88c230e0642596d14126a5698f50c2f6b92e94d12e90b51c20880ba088099149208800a09000a44021a41021a40821a94a5a1a5c6d5ddab0ccccc88888444510082552e01b0ca884c4d9d071e29e6f19663295e9d62dad926296d2aa8333346544498859527221111020956a7340152723c103419bcba8654772689b5c1496ba786ab89a12510ead4c8ccae3088886666440610a2e43348966744410c0ce725896b74338eb912502f374c36b34442021c41021c40821a44022a40822a41022b162744455433300142171234cb0537608755439a68b7198a266a928583a496b97e1048145120114892a5499999bb38892904039092b21d00c310a04a9cd5293d8c64bba5b1ac322e4cd4345088208a244445d0cccde5aa5a2c88015951c90c5e430ec08984e056caa59a1256a2f0712a1e565223841100141200148204328401b4284eeaab112c62222344a86667365002048c90ecea2774260f00a7134c997724d8e53174ea5394c952b48208800a09000942028240821a1597a89b54448a222223333111145540065688716032013c12345b2b4bac75897b9a6ca4378579ba9abca61044005048004a1013ca101390a3a26295d3441088889a2a91111a31808451b3cc010dca8902632c49d365acba61d3dd24395bb42dd34d3092424000129222000094924200024400024100024040024201e294a0500004a4a0900004a4a1100004a848633332776454452222111101076548412791a3b0870234c6ba52c799c84ba5676a98b3bc9a51869a419ddc8489888ccd2670142104448e64edea01c8188d9e9525a32b1a1506d62add2f22514e6484e8e2262666c894a6cb022100c4ae5418b7432e2e720297049974d27138eaec6594d0a89055373022a8888b0ada23384d31ba414d0b811cd28010d89c5a2b39321bd2adb421dc093c9c4414d2444468872ca8a8e222202068b452d883624e108165396b346f0ca70d58f66f8d50710ceb39342463252242233337687199010647852c379a95b03207233165ca4894a168b57b18c64ab69417998155488a110d95dcd004150c8854232da4815268959c66a18ecde86e1a6192ade5ce31e284c882d110706a44666a8ccc440e092aa3004734d4e40867059582c96b2d65350e378956e38ae37353c550bb114a3b0c40966001b29c22dbcc28605655d4c518a6133a98dcc14922b0b0a3a109c709353bc50b1111cca9aaa22208820431d1048a9623a8c392dcbd4bc5b191b5d42be5a60c48e318d5e4f0222448666ec92f30ca0a046e2246093158420274576978b0cf4f2b6c918a749934ecb091c5dc3b14923b0888d15801b28ba2e3c0a858635cd4c4b12651bac1ca13b54d291c252109c70b354ad0ef0f2c4888866664440604e2220d28466b6494f904f4d0a393716a352d934f96ab70c78974027888666971112285322234443a611040735658942c149602811062358ac7b93c4ab77ab8c3a5b96b95caa810901190881048aa22191c199a1230cb550083b12c2a1c3d655c832181a310ac53c8adbc95b8ac314e3cc0dc91108001110001102001101000910002908002904002901003088000848002844002841003048000888002881003e6d59d1110a108cccc005484dea1008d5c0e588590e55e9ae30859629e63256e531ae29e63848200048080022924992dd665d8614e8888891110cccc4440806159c1a484d08eac45269eade259722932d6e30da96b2655ee32a8625c8996895b111122200041a23763a45c104210b2929483a98765b78ba65653b0c97851c039605ddeed8c599de0888955261044408150c4cd9e89254815d842dca168665a2952a32da62a6d24e32a80492666d4d5dadce088895550ccc4005d06e9824898170d6486562a1add324de0a1ea4d1e1b1072e9a7848084844404722504466c9468d288aaa20a122c64c501894ab6e0596722d52970e912e8e3196f54e306d182120232110209158974446443326925802085167314ab6a38903840432175a68921c6c2b57a791b57ba8a12080052020050a000509000508800508200512000511000510200648bba8911432bba099990180aa20ad391c495c83b0493a2d09c35db25449b6545d133d4aa4818cb735776d148888666644442222b14080cae2f0c088462463620656b492cf1395674b31852f8cf8b31550240400094a0807825281403c129282403c129284403c12e32c8888714c6ab66666444e0402eac2a84790560934208b530d66f4acf43193794cf0a96f452d13c2221aa8aaab2091114198103c18b8a529431902284aa2c509dbb494d639cdd25bcb35cd40c90c252284f10acc62649320608eac356186f1352d1012d890356ea4a643896ec990a4ea47752422231c42aacbbb12b9940102899b0dcba8d1a02282c3e51435bc895318c5ca653bcc34dd24914aa6ee64850b088892ec2220024d306418a856c02ca48f76770d34b827148d182b52f6b270f53024a1100f049a22088910921baaac5cb38281c39410e22b13284a100a25633d9cc4bd59c36509e50c2cbb54b048846787710a222c4a0144d4a29378620a12c8f47107284caf642e96d26f0474ecb131419299263c2ab088a3900518d15c32db88304a28ca2e5311a4bc1c213dd348c1cd394345064a648f29162222f240d52e26cb141020c6b6a129796846f50a8a65394f24d0484f8314212cbc333332a9999d24888800aa3d913451858189ab0b2bd49265bc23cc59652d4a4e3c24c54c02893056cd7730f46666aaa444888060e2ac420c66b8a84e96936ef722d51914478b35914f9118c33544240400a14000a12000a11000a10400a24000a22000a20400c1322655558a542324481737010a493b25c24977607256052b61398ac918b3a76a8a81c1864b99614ae5d5353db42a222111108889999d281034c1e3b012091881a1a50dd42db4e3adcd424938c33abcc5e2d4089009a88109a88809a85009a84409a84109a901002850002848002844002841002890002888002881003c49d91115118ccc04148cc85a118e1e429d1410e5e8855a09ea62d66a6e066a19e00494100f04a5028078253b5dab623c8ad591111222219998888118cab603190d211a580c05bdd44b3ae45bb4e52cbe41d2c0d5243d50942201e09222243556498211113b3301a379976284106310326a50c76a4589b95c3b784487c26584a9b9409dc8ce4e7204455c8068d5919228044116d5c1cf24ee0a519c9d8695e55209a08e6a203273244478511129900a2c8136547b10590a7494138563297bb73286a5a265b7869188113bba2225da1b193332d4299ab800a90d94a59b04e01b3dbca1a8b13d462d1b40d42cd945260c4d4f084808c8440824619114ce065110888dcc0821d5894524c9e8d829240d186e6a15e4985e2a2dd86056f0e30428001424001422001420801448001444001440801724eeea2ab0ac8886667052060842a2f4a67724e80ec10a82d4512f772d18a34546d2956d9532853344dbcdbd32222199991110888ac50201e28c2b022118918d88195acde3d434324d3d3ce314bac3de2d40940a01e0949ddde222ae289cc558c5108488c4100594d4a1e9b12481ec2e0a4c6d29b1450eb255ad9e16632ace680b4bb97336a8611112220000515c47340a65218210c2a530747a9c386389764ba9296788a929422221dc445a60c94c910c94100c999446631ad1c1e041e9cc929b164a9526cf2a2c966eb264815556667773332332562a4254008216b1410973ab0a357796325b148c924ba9859b7896c47ba9824100f21101321021321041322100f20901320821310a00050900050880050820051200051100051020078c2bb999b13222008291989343a231c053b281a128c54bdcbd092b43c8caddd2440092488043482043480843328d1ce62665db314444448ccccad9111094042895a1e0c6acd041250272495cdb2a158a9eea5ae1ed6298b15eec0440801129214000a11000a1040099a3a11115193333253c77740087244291a3cb070b8a1671328645c9b58964a67a5b3c645629896221010e20410e20210d220115208115202115088005082006099c2223b91998028932090d4183d24829bb21924c533a9344c58ab0d4cab143bf0a10002a04002a0100291000290400290100285000284400284100324955198910ccc005c84d916a10269940d51d8e6151c85a4e889e6062dc86e2a5f848204348084323952f6eaf26d044444888866622232b4040d2a30ac044868262e20e77318d48b8d56f530d871596f4b7315018402224042191492890824ba4097711111333322200061695305276a137312940627854c8ab9794a8cbb54aacb748b50aa21555220e0d9dcccd9509000589dd8862d4c242894ce1e9ec51a6a152ae4a6d511a050a6a3875822b800a5591111333220004165c3962a54113037240042586c1737b98ac9b678ab5678ab9981a1aaed1ddd664ccc51852848880c28550a1660cdc9b019c82e506e96631329de58694a0550ef268440801131530444c6a954aaa822224486600e6d68f2c102a602442a6a5556f0d89328d97182f5668d712f34142008142007917bb348c769aa22222535484a111183902045319867a251520b110cab8cba9736364cb5948b67496ca657a81248400048800048200048403c42940a0000949412000094a1100004a462768888284666a4aab1320a10244d868af32b8068c086902d64f52f4a5630d570ce36d5034f33444040009543111158333372702084657139079b47b39081364b28659a26548a798ac2546c5ab68a2e5ccccc98d51d0998041891144e81856ae2cc18e71e050a966de09a52a4aa1d5631f2230832222523886443451110403766972904151a4820528c67ba51394a6b91b397a5839aa76b9215d6864448888d8cd11100c051a6086c0ca10d5041c4b259d632ea14da5ead72ea1f1aa5da4866637744955524442336250019217310a64953a0764475821837a9b53cb8292b86a5a9b68ca962aaa044888d595954d1d05a41c29158cab2550906028806ac5dacd225acdd726232464de225ae604a11000049112199bcb3b244308888280c23b1561c0a8c101481b5cdba29d42a34be5d3ad5c91b253d490a71284e466a84222014eac83715900e22096ed067274a48eca52c36e48b50c506d30c334c399192019088add0d035322c91a5882b38aa3dba01c4955bc14824493398ce44311102eee4ce6666332d4889662440812c34aaf8927690a10440e74ce936b8258d5318b74c64f8d43140250880008480028440030480008494c9999ddd4d5490d06044040e12e672c105c5a995c11968f09225a0864ef2a2add4e69e0aa584280014220012354ecca70c76a466488080e5224a2f0c7089221500d848b662f0a72f6463712ecad94b14442000444000440800244000a42000a41000c22000212000a11000c952764642433300182136452a4093650384763b1758a9298547216ba9817b9ba7e0c100f92080008ac4ad663cb9b1111122221998888cba8101c30d2b02118a11a08861dcc52be5b3cc5d22bdd4c5364c3db540a0807860807a45330a2ddcddcbb1111129a2c1a0888c181021aabc33914d28835885b5c659cd239a4abe4553e32650cc65540f12f4886846d2c6ccaaaa22244400270d94f0142c40b62a85693308e779472f0d9578a9344f703382492488043482043480843329246a9072f3330cca22222466664ccc8802084eb010638c636d6928ed24ea79570f948a4a5359756f9724b155422225141111bb1b30888bab8083a99b41023488d33821125cadd1c611c3cad25abcc545c8dab4c095554d99219e89d1110cccc8894026a06c442511c8d408d515a89a2f0d9ea2f2a2ca5df05a305e6e7844804b42204a2308cb066666cc262444040ca30ea8d0025642814a72c850f23538a96ea71492f4d752f142490a222911999a4c3b3320d09103038adbce1c31d0959021814bcb2a0d41435425b9d54abad644dcd0444c8e888d50a92a2202126acae65693702640480f4b342f0c6272cce9851196e35171422402489446757998366222444502053178310642984275b49a6523ca6a15c735b989618817a3b8c108811c4a2222311333493a415510508641762803a9756290231475b3ca8915a8b683c8b7ba47698c222010e20210ca20120a101210c39a20a9910030aa18a193c1054d2033aa14a9c0d33b144cdb90db42c9bbb089008c844082452625c8888954494ccc0c158505921c158cdd02a4a96e60591eab216aca61e629cec5a28490880050820048bdc4b909999a333a22111108802baa4c4348a0193809419d35ac3a64b2d5cb61955e30d55cc28cd0890002844002841002654445d8a09d11208ccc0c21590945e40a68d842c4ad20d6d199d2a244e5ea326e995e62844084544080142200132311088a8ca6646648c00e6a484a37226a1017470a8653034ed78d49230c2ef2d6d73914241021a40421916665b7537869222224444111133395a0206a9385604213421063341b97acb45b9ca7ab86718c7b7a5b89a80a2011120210c8ad5433c2a3cb49111119998888a2254a810361a2d30110a1c0853a18dd44de2b3cbe25c2bd8c4db3dc4e555060802060801e4559996ea0e9d88888911104444cce56808125ce158089cd04410cc5ae6ad721d96a6f1eb226c632adea72a030804230404228804228404242374d30cd48f06666644444888222b14040d4a2aec0668458296c3276b0c99316338f518f692eb0f2b75150184005982005944005942005a1a1b8465198bb333332222244411178502047615760332924a4b316bb79ba5c868c761a5847c9ac9895caa81244400012924200024400024040024201e214a0500004a50480002525088000251999ca2d64a3929391108888083b2a45c010d8b1811e1a3ca2e355cc2d4bc315e559d44bb4e242ce06667110a904c84d4020c844a2701433560c72f078922e4b576ea4c9352d86b6f08af714222528aaa998d39991130103c18b0a2c9c313a022859e4d8d43e3152da443e25cd33514c0c90aaac2c888e706f1244440403470a28cf0584ca0a8092b572630f8f3026d759569796734f1242c24cb2ba4399111088880d429de52b111888648104dba33dc2d19d5c3b22cbb2464a0b194906f4e44652c8cccd2aaaa2220a0708926e04c2ab0220e4577579086f2ac9963174454f2952d1930222412d111198888bb2abcd8083b1e3a15009cad882a111c3b2de544cd43b62de3211d458c4b4c093ccc3b0aa332a0a22219999110182c0b90b3a21d9c1104b034c0b3ad5ca9926552db2e55cdd3c0ce044456e22235232d90c00701492a08b442286656064374d148f3210ead6b84f30cd0ea931c222020896522337777244449861080a1336257024a961510273b98c6ab25b6549aa781b8ca91348c1242080182400022ab0ac988689074686724442220416aed2b8c07644a214a8e35254cf7194f086d7357739102ed3938222000a10400916366825484574753332001841536189240b3a02764c7a1785b9c9536a2a979285c2b9a8c110200449111329999b43ac3d208800b0a3d14d994605060b11993ac55cb2324ac3de5ce4a28a2c47051007c9010004595559e29f2a48888911104444ccd668081ae4d6d81084d08414cd06d661aaf1e72a1d2b206259deae722a030801028400a22940a01e094f7768aac728664666a4aa2223440028c442f206612b62b736b0f578ed0924d1868f50d569194d593402aaabb1113a1999ca2b0888183c220995829c12888294d54d625c3b44d323e5e5c13d348b49109550c737758222266600044a2f0852094ca62a062194a4d88f91536c32806f370904cef2c72c24553c15c9bd00001110888999b035a144a53b0859900b5298e2d4a45be22e454dbe0ca9e413acd06100806080805100805080808524933aa54b4d591088889a999914380832a241b500de18b93d0194bd4a435aa452b5d963e44dc3aa64cf09199a0b24bc2b2a91110810232c4b9d4829391d81a22dc5e4b0bd0c52a360bd0de30cd4460f0eac4ca22200080722ae4712a963200948358c550ed66ac562ed31706d0e4afc492ab933088800181922b934c21c88385450ab29454be5a0258bb2434290dcbbf0666ee888d04c8a466a4a00324cca22f46810781268f585032d56b6ad085196eb72e54f11c054bace641ac199991110880210ab380b52a19a11580d203990b485bcc52dce3445bab3cc5d4b093cc92319143baaa9a22208882d41b38c1339280a600c9063d4d91bc32a0ccc59c5b51d32e5ca0ccd0e444ceaa6887260a086304842ec0b248300c5186e9512b8d31727356e762b4f0c40902089868443337725524420904211353176059348a0834726519abc8b16976286b72a5b8414c4bbd25232a8b3189112a98a01009b248bc0132a165aca23a89c135e5565cc1e1cc3d1b543dcc088100224844d58e5dc9104548100c95c621ae4119c6a004e9ea6cd1a14d94a6a6d6f28a25e1048400048800048403c28403f42940a000094a1100020900fe0820fe0900010aaa9111a31a421999888888082514abe4818b892c2c8142b5e21d3c3c35264dd35b943b5cd34b104107e24948c6599e9111054cc4101d4c5a0a6811d8d08098ee0562a6dd8c561e6e149e72986a63039b87686b72222111100051c89430ca6522a119005245747a8b3c934b98a76963a8ba704902a9a2e12191dc91108ccc94a80c2c5c9445d810d4f296ac21cacc525950ae326705a1e5aa57258c92c9778a4831111000033322261b950cb4a7681340213652065abc974845c98ba75c98a28a379a122200009492100012200012080012100f10a5028000252bb364c2dc4348a2222111110888998254b9e2835a0812609341903cbc632d5c52bde4b5340daad9cd9bd55066668ca889310b6a4e4422220412ad0e7402b24478206832996f14a8ce56d13948e2b36ced571341b341a4c888abb911123223db888102c24b1ae3950a41383084bc5d1ce2b14a62d31ad5c539dcc5d500a888acd42cc93226228aaa4e44860050e6755602212af6588d0d2d38b516e71562e58518335178e734414201f2410001136aa89995b841111123224444b53a5301087296a89b1242140a7094ab753c98653762b35c6a76b5875bca814100f0a100f48c3663b4c52a3d1111119998888a2253a810341a2e30390a190862218dd5e2b43cbcab55e42cd8cdabc55cd5061000c60800c51000c50800c86ede220e1cd984cccc48888598550550082255e921c0cb0b29ae021ac5498e9e546a6f1066f2a9172551ea0 []
private def s5 : State := ⟨[1288,1156,1090,1057,800,224,31],(readVec13 [0x844420a10305082441120830308144092044a105042811404a0148824112049014482221104881428212108884141820a1048822,0x1480a2050428112809204882410c806083021500a20506421208902480a403110882440a203090]),(selectMasks 0x3fcded83ff5db66e8de0 initialPairs)⟩
private def t5 := readTree 609 0x120880109492490a00090900090880090820090a49020042524a0200425244100144080141800141400141100141200162a10002a08002a02002a04002a01002910002902002904002901002850002848002844002841002890002888003e4d998d69c969110005484edea02c191d95a25326558ca05c9166e0caa71a851ecc4ca29e3844080141800141400141100141200152a08002a02002a04002a01002910002902002904002901002850002848002844002841002890002888002882003e5990ccccd088804191604ee949a6418c1cc8a1269e15ee4952921da44a961e15c5261841800141400141100141200142a02002a04002a01002910002902002904002901002850002848002844002841002890002888002882002881003e5110cce15d91c8041608c629098480d2540d12e545ee1aada9dd96a60de56c9a61e8a2041100141200122a01002910002902002904002901002850002848002844002841002890002888002882002881002830002828003e4ccd1111a21a548880824d444eac991c10e1c1256215e5a86e695e185a0e9eca5189e8563841200112910002902002904002901002850002848002844002841002890002888002882002881002830002828002822003e6289d95992c6cd1100e565cc56e9009c429811eea0c86166926d961e196849cca2c5b10a38494040084a481001482001480801428001424001422001420801448001444001441001440801418001414001411001412001f2444506b2cc4e22222021086a65422ce9004c1724b36d0f48f068d4c8b38f2f50a66a974f20240800a41000a40400a14000a12000a11000a10400a24000a22000a20800a20400a0c000a0a000a08800a09000f9344367614532220203178215b625790460b7484c4389145a613698aa783b5689a158612040052080052020050a0005090005088005082005120005110005104005102005060005050005044005048007c999aaaba243a221008299090d4ba43281a022c59bdcc354353949db54be2c90c14b3c40902002904002901002850002848002844002841002890002888002882002881002830002828002822002824003e51dccce1911a098040c944852e1a4c0dd940d29f1d26161689a458a5e2696e11d6a618492480801428001424001422001420801448001444001441001440801418001414001411001412001d2c6664aaeaa48822222660210c52eb622946806a06a92cf0934c57458f08d5172f970456ed352c240400a14000a12000a11000a10400a24000a22000a20800a20400a0c000a0a000a08800a09000e937a222556644546330107341210b94838ba57526a62a79849836b51758a9c97863b4c98c12020050a00050900050880050820051200051100051040051020050600050500050440050480074a2211132ca299998a01838c190bda1b4102383154a8c2bdb4d64d954aa38ac53354a8c460901002850002848002844002841002890002888002882002881002830002828002822002824003a51110cce1a11888895c081d4c4c520899c2d2680d0f15a5e06e9a171e6ca5465da561a8638480801428001424001422001420801448001444001441001440801418001414001411001412001d2e88f0caa8884a6622020ca4642d48722108b210886550ed276af7452f2d14b74cf0e77182501002129214000a12000a11000a10400a24000a22000a20800a20400a0c000a0a000a08800a09000e1c7776343868722222355059613414b82b0512700a3270375a8964651ab8a647919386ba854c9610a00050900050880050820051200051100051040051020050600050500050440050480070a2a113b3cab4a9a220082b189085bcd214234215d4b94649b2e59c6342d389abd11bce4608500028480028440028410028900028880028820028810028300028280028220028240038491095e99108ccc45c0c145cc852e8d8541202dd2a64e09699f2612196689d65ae1a06630428001424001422001420801448001444001441001440801418001414001411001412001c22224444d5308889224081026ae71488c40434e050a374f12ca6d2f0742b374d88ae6b2d1c21200121100121040119492c6cc67bb89ca11111333322224445b9a9a5010895780641923123c4432b75a4b768c6a539a8c72ab568476b59ab410900050880050820050900150880150820150600050500050440050480068b92a032cd419999111009d85a3cb251989000d48a4315abb422dc134ca853c454a2bb9dac8091112666615c68444888ccce9ad621d5804194860e72c49c8c1240d2116ad9f29d58ad31a9f1aa26ea1d72a8424001422001420801424005422005420805418001414001411001412001a26668888ea44450d0204090a2c629444d0206808a7172b58eaf0d34f22ccaf72324e7104c45e3d35c488888a221111199dcd2b330083dad2b8308b1212419a15c3c4b51cdabe254be4129e34652dcd614c8d3330e4662672344445028aa2b7080614ca8eace6659440d00a4b3234d8919634e35076d628f308f795421100121040111492492484400a84100a830002828002822002824002c54461ce165d8e8888891110cccc408055a241f0ae908d06c5298e2a5d972d7292a244d6dda7225631ee90422005420805418001414001411001412001630c8a8eef0b066668882aaa24060a24ce21087686b70e550ed2774d94588d4f2a37124d424953734211002a10402a0c000a0a000a08800a09000b18a6a87499a2555543333222210018456390a25038273917265b678a4c99cb487bc716bca4cb5169c10880150820150600050500050440050480058c3bd6342dcbb1999911108888210d4302ca489a95083a021b9b63d4c5ad95445e388529b2c05cb4e084400a84100a830002828002822002824002c61de861ae44ccccc888844441096964181208ec9c4dd010d856daa631ecaa1d5a842a2582e6d5e689989675768a111113332222444b59ac8b010895b3506112332497472b787ac6354a69ac8b2a68cb47b5a6cac12484400a84100a830002828002822002824002c6249a298dde511110d554444480064d49582853014525ca920ee9e30e599ee9ec4a60ab2cc9a2ae70422005420805418001414001411001412001634c0ee6f0d0666644422220b62c840548ce26a42b480eaa750c72f7129362100d2f497301524211002a10402a0c000a0a000a08800a09000b18ab975877a5222233311110624a4093107822631637016655479a8cbba409783a25848b0959410880150820150600050500050440050480058b4dc0b554b99999110888829a4a4015e3399910a4a82ba8a3e44b5d5d3c5009483c5b4183490f556accf93142222266688884450b56b900212eb66c0c2286693444c965174b2f8cb2cf4f91692506f16b955c2456f2aab10e62888834a66663442d0a4080ec250cf28947661300af0633448d78d6b356c724a2f394515950211002a10402a0c000a0a000a08800a09000b1587866963813331441222104015379527863c4208906263142a35b754bab8a5a196789ba79210880150820150600050500050440050480058c39c4a4dd108889999111028b63d01c0340891921a8292923b454e5dbb43dca3050da4d02490944355b5aa44888889999a221112dbcce3500853e12b83189218a4591cdc2c562353c9bd4c5a4e2b5145b3ae570444d10ed6e22222a54666a52a84e8a006c8b3530d043800643316e2a6e8d696d04e9875759356ae99443cd41c46488888991aaa39254931c8081d32312c008a29ad5bc4dbd4db62cb9e161d2c3593c22365d00841004252492492420805418001414001411001412001530ef50733794e2222266660000448256a4cc9182a06206e8480e0d6f1538b536a7178b334d178a54ed348210402a0c000a0a000a08800a09000a98469955578533341112222450124673218a5301623800979048b93a547ba66ba5b749a87ba86c9a10820150600050500050440050480054bbbd5b35110b130999aa2ad20182092e43d9b49ca83b029490de1a4d420b3c2389265c560dc54cd084100a830002828002822002824002a4d48d9e10a25111154d4444488004d59c624092d405e909a6129a4e32dece56b1f2c8da69ade8b27042080541800141400141100141200152d9924d4f0e666644440000228966c2aa28f0685204b4206c0b5930d6f4cf05374112f036b0f35346465a3d4b508888a221111199acdd2aa8083c2db38308a9a1261992dc2ca55b4d3c623cc155b4b9c4de35550956632bc5b4e08888a221111199c4daa808524c350308a5a14619965bc63add4b4dbad251b92cb9bcc2b5d4084100a830002828002822002824002a61c2562e9c8888ccc4444018868d4854de1890c65901598151e6a32ee916ac1e69d12026de4842080541800141400141100141200152c770ecf344444666222200a42c708312ce4406214a0b4a68f912d7534e6d1680f568104e92424f1112996b22222288844446670b4ea020972eec0c234484906785790b4f792cb68d534704f2d4a7374b4c210402a0c000a0a000a08800a09000a97668978622224441111330214532134678204106a3900559b867caa978b5969a3b878b5a9010820150600050500050440050480054a244bab8c8888aaabb19910033b119a10228829da092dd0c361d3cdb53ac4e5425e4c4c5649091ccbc435cd088889991a12b22d2492d200831d3943c00b59884b34659d13a4aa4a9de4e4395d2bc2a15e5551112cd357422222888666445536af2020e84a6ac0c2246868e4d7715192e734f788eb0cb5851734cb4024c5254d88888a221999112c3d2280823929b3830891a1c51535e2cbdc1c523cb3de4d2b4494e5acf09249210402a0c000a0a000a08800a09000a98bb8769679a22222333311100421950b154832943213407a706c789ab5ac36b58a97a068580c769c10820150600050500050440050480054b40bd4c5319999111088802984a05e1233a99118aa05aa8c9d3c350cbdc8a4033cd25d343c9084100a830002828002822002824002a5a6ea0a1e4cc8891110d544400588556dc28c81195206e5c8f21499e9a92232a66e8ec61e4e5042080541800141400141100141200152ef32ab508288826664c42a061242cd0b34096644ea12f083787094ca58f7524d51722e957242c3b0d364800002aa088999c4d3c59592e4dba513086228b99d05043cab248ab59c0bcc351a35ce45010ac78d187200000888444222d3512cf6e752aa826e4156843828140d793506b390564c30a68b0d753444b54c63c508888a22111199c2bd2b808229c92303089921541a5de42dcbe532c313dacd3b659ce2bd00572eb15976888882aa42662c42cf24226e080a7132d140838a87741173638c46af0d4af84e6d575184ed9355c2492492483000282800282200282400285322d3cc5c43d08888a2221111198014b1ad8390e02190ac1c0b254c35e3ac34a63cadd165b9e4d2d33d20882002245045d5a15ccccd1108880c21ac4841d0d890ca45569866d61a9f22b125d68915e6e2aae5e48418001414001411001412001428ee852aac4c66688884444a2e070d227021646a8e54e020d48b1936ed2914aeb36591974c334373820c000a0a000a08800a09000a16359c6a98c2222111100003334203582684702113014a3746a5bc986a7bc1595a70b893b7ca59b9c10600050500050440050480050b1c4b9b223c911119998888a220505b12c083d12190bc2228b1d4c65b3ac31de4dc4e4dd62bacd64f08300028280028220028240028565f104ce2449998911044448cc180e09d6a005ad30424cf2dd09a9651e2c932969e14655aca5e2a7846994aa8cb111114442222333985a78301035796506112b42a933a2bc9a4b878765c45986b2a3c78675acaa1222212a9b3c8c0889aa99115453c64930085bc09a5848d1a9023d2e22bc615acb43b4dd63b14e5d31b4c555083000282800282200282400285a6a2f1b0a44444ccc00008894dd86110099e440c1504ad5451f229a6e0e5daacde6a2d26aca58888873465781a11133397745569bc22650106b21a408716937b8a53cc39c42b67ab9ac246548972c354b25ac2d669221db044444cccd9988896925dca48040ae95501cc5d8c5a608daf166ade2a12e4d2e271a49531e329eb8492490600050500050440050480050b3ba98b55bc911111999888a220025328c48391581a8bda0930c54abb65d61c5b544bca4562ace24f08300028280028220028240028611d9d5ce9cccd124499956000950588c42e8c12191d58e90a32a5b1c62256ade5e16c466f25041800141400141100141200143110ecb54b02c463246246888008a2ce52b7061520f148f94e2d36b864ad719142498d6673692c20c000a0a000a08800a09000a18b8aa69c6b33332222111000571034842067536231500255a47c86a9bb4198197b6a49897ab960a6d869cc800001110444cce69daa5714a1a5d209440d10600c4ac269c992b2e1f2ae45ae69ce2d8e80566782a88711111333222444859a5401045729360611c3326448bb28b95ac76596c92a3a4bc977a5ba220cdcaa25cc0000111088844569e669b18616d530d8805108c4482c16f26a1ceb261e28eca56922e5e884925a95877b9a111114444333222895a501023856206413b413ab24abc8ac597b697c6845976c3a6c7798ca610600050500050440050480050c645b5b519999111088800290b0a420133a98148ca829a9a3e4354dd9ba40b3d4d3a44d03c9083000282800282200282400285b299e1e244444cccc0008894c9806d0819d44ce8294945451f1a26ae0e51ea925ed1a261ee50299255c911111222534b3863667301054786849a01c625960576ab32ac7374ba28b3a947a59483c9e211e172b2400001154444ccd1e6a2cac8d161a449b02e9458cc42811ee1aa55ea515a71e2cdc61ef2804921200121100121040119492040084a4a020042520a000a08800a0900099b4287c589cc7361111144443333222200a5968807b13042314c245165a69b79ac5b7b793ac8625aba98b76ac1050005044005048004cdad3a340d3ab1999911122220888814ac31d103e189221a80d82b2cdc63c3d65c264bd360cdcbc5d35108280028220028240026595e2aa6a5e0ec88891110cccc44441014a19c41d08d30c984568d9672ae225172e5ad5f2e722a26dda904140014110014120013328f14aaaa66644448888c67022e2040ec314c1444682768a28a72d78f30af5936f1738d7234f105574424f32cb7770d934222228886666444514b402130aed60c2246869244779734f16b0b58c95192e6a944f90ad55820a000a08800a090009953695a78986c0000333222211114416305b7c482043213b102c76758a99687acb268a6c558ba979c1050005044005048004cc984563b3db08889999111000022109ac5caa380a1940080d5b2b4bd44bd9ae433d14db62d35ccd0940400849999add44c3b88888d1aa122311b11ac8023cab413c18c802318b0dbcd614da92be251a55e32d343dde54550828002822002824002660e61b2dc5f00000ccc88884445128c162d951c804c80c44ec995a1ea65dae9624af1ee5a29e566842200242080222924ecccb12f174d22222266664444888b35160210ea8d80d42846246d0865712b4f6b5272f18c5536b88eb97535c20a000a08800a090009968497679583333311112222444002a654715072301b231947a6a8956b58abb6a82998b7458cb39a10440ec4a41400141100141200132b276b14d0f2e222228884444666004ac86f6a0e428084338702d70b4d2b9494e5334771912cf753820a000a08800a09000998a78c94c74a111133300002226128b35a304871163065920665984b7ba27ab5491c5459b7a9410440e84a41400141100141200132f552e326b02aaaaa6888222244408106ced93002a488214456cf72f4712d67471632d9046f2b953820a000a08800a0900099ba37894741a111133300002226508b959324870123013626165a84b7ba24a807958a459b7a9410500050440050480050440e50440e14c5533ddcbd60000019988889112029ca95b423801a18952158b2b454bdc9bcb8e4542933e5632cd08410042524a119651619e9c4444511108888ccdddd0d404aa0d5881a45ed04b280c29d5e722ead272232e6e8e596615edab8411037129050005044005048004cb234524191c91999a222aaa888838b10bc35cd1985a2d300ae014b9dd3124dd46293ce25bc514cd08280028220028240026629e251d284444ccc00008898c22ca6c08e1c454c1ac499596a125ed45e92167291166dea4041400141100141200141103641103552cb28cef0f02222288844446660050a6ce4a0e8260842ae6e2cb2d175315897712b0d374756933020a01a097a78c65698911111333322244459795b010a5b767806319231274432ba9bc585ca394a27cab648569cba610500cd0500c88ba2ba554c308888a2221999112aaa0014193b4c030898229e09562cabd5c45235e5c1bd35cbe5cab5009250cccef316b4c22222666644448890b55280208af2d00d82466246c88e5736b5190b5966b738c549972ef6b55c20a000a08800a09000a0a018a0a01829722578c6b564443423211115550416a97a387814902102a5c0093768b6b839cba123564b7ab959a10500050440050480050500bd0500b94accca9dc1c0a22223bb088891100143b535584920838a4995a559ac54ac1bb5c2d4899b12b3adcd082800282200282400282205a822058822056822054e6199e824adf044444cccc000889050a542d4d1e04acc41ac8d995a269eea16582ade2949f2a6326841400141100141200141102941102841102762f10c8af53022222888866644400526caae40e2260967144a2d50d2f72d969575270f1596b6d9302490a0009088009082008ca49020042524a0200425208800a0900091742a6bbb9ba6751111144443333222250037958c06418042314b23b1b5ba79c68956aa9c786752c8a8695acae10440050480048b2db8c38535c99999111088880004a163d4add23118108c2181ba4d9c3b2d136438dad3ca8632b5cd4520822002824002452dbaa5450bb5c9111222219998888801a9345483890211a588e25b43cad635ae4bcc529e5e43d5b4bc520d328889082eef046486a94a4600b826c4e32e900155730d88e6558d6b8f44c373173866b625130208800a09000914d62b30cf4a9466664444888822220406cb14e0e46842876e3906d17358caea5936d88f34a37313517443924141a32ad1999112aaa220481b8cb088329d93ac3b21c2a151e5c150d64db3cd30a43c5d4b09208800a09000a80801192222366a579711111233444455258004683a360921503412554618a73bc9798b27b895697bacbc879aa410440050480048ab345ba5c951999b3291110888a000baa42bd04918310b58b39a5b4ac53dd654614dc21cada4c54e08220028240024554d2522698444555491108ccc801c5d8a0c82504150564d5068a99e2daae5f22ae6e4e29a2f1a6849208800a0900091519109556aca4c6666773444442222002b2e92ed16640043062744f74ceb298b97128d1968b4d592c8f481d54a234c0ab2a91123b3319981020a9498d0313c3b2541822949d5bdabc240cb3cde2c5ce0d4c082200282400247325d65ed8b04444ccc8888000210d1ee1642918c48c940405ca2c65d96ada1f1a96e4e995a62ea7041100141200123154d72b0c6744444888aee62222a040e92a76e144428e9422d276b4d790f2c971058d278270b2d53c208800a090009193c865a689c11113332222000054b4138570a4621b32501012785c79ba86b63a76529aa7c9967c9c12808010948220028240024569e951920aa8ccccd1d8444488890005e12596940249c6e8c8d2b11f161ae62f1e61ac559309eae2729041100141200122b2ac2905226666ccc22224444a0e0ca8f34e10264c2ca64756b669134974d578a30e90537297134208800a09000916aa659cb0a20000333222211115441385765746a0232130105285896cba7b8937c98baa6c99b879c10880090820088a4923c4e64a334288888999991112222cd3280843ac9d03209518961b2615ae5ba343db4bb45954adc23dce52d6082200282400245e522210c68cccc88884445111401a255c994184c0a46c8d2296d1e2a6ae566b05ee32951dedb26841102613776eb90595000000666222244534f4c0c926e6ea8c004262d72463734850b0a955282f148a4b2f75144208812894445bb8b53811111242333354684860107a262790911a3238476b38a5cb9657ac456c9a7265b49a58a2104400504800504409104408d0a9d3e4335880000199888891142015bcc3d2a280589893a124c592bb4d49dbb40ad34565acb41cd0841004252492490440050480048b9a231cc3544888889999911122aa00943aa390318ad9894a02865a54b43dac9dd543b45d2b4bb65d4d20822002824002451119d960e4cccd044488891550009aa5e084210c0688d2d60e515aadee459d729a6d5f2ade632684110014120012348d492736eaaaa688882222444c004e64c6d0108a0822ed24312d734e79149976f82f4b675370b38208800a090009172c897668b3333222211114554030875476406231231926591b4b9a5786a68c9ba18ac9457cab9a10440884a3b2a4ab4508888a221111199aaad8584b9aa13830899214b89c62cc25364564de4b5659b43b2dc550082204225e221db25694444451108888cce295c0426f1d21818448d08e2cd0ae2d5f269a569aa4c9690dead5b28841100141200141102041101e42c778c75456000006662222444a92270aec2a8d4048620e85410b12d956f470b72c4f2a575318f342bbb78c8a961111144443332225a7a58010952743606b123413b524bb5879a396c8a9c67ca8928756aca4104807d0440050480050440790aba54a4c08888a221999110094293a1b2bb0885a1a815402c9dbe54c5dc32c134bd4a5347093acbadc4c3000002222111088b4cbd1864635a109ba830a011d0a1cb64bc5d2c2e4dc0d512bad5bcb51082200282400282203a64d20e59dc0000110c888445d4292258c8619402c5096c655e68d92e12aedc628a58e59e2a4041100141200141101c32c98d7710000006884442226a03462d056eca0124848a2b4e68ed1537346f712d4e5307292024924ec8cb77376ac222226666444488914af002090ae720c22466854d69657174f92ad3915590ce4ad348ef51958208800a09000914894725b592111134442222355306071364850821c412a955a9936a487bcab87b967287cba63ac9c120806c4b4cc2d3dd308888a221111199cd2b8081c2ba4c030896211cd1a15ca2b63c565d5bcb12d1dbb3dac50057965135076000008882222666b4ef4c0c4a8e98a4c006282d706836af25957130b552e2f745270a6f483d452b33b5488888a221111199c52ae0081dac2418308922149b1b15c5cae3d34de3d3e5c92c23bcadd2082200282400282203482203282203082202ec64a169aa96444444cccd55488900c0a11ed181844ecc94a8a852e5e16a1272a1a5d5e712da619e6841100141200141101641101541101441101362e9710af274444448888ac6222a040d30a6e33404c6840923196b5786ed2d356f6ad59156e6317342492492492493b353a2ac164d308888a222199991112801bc4ac831890239a3090ad5add3cc63464da53b659c5592cc5365d70922221aaaab31e51113aa43899880093c4ab0631402599234a290cd32b9c3e55d9d633d4c5b8dd4c4f088882a444c2e666aaaf220610ca634856e792a814840b0d1956e336d1271250f53924c2f2012aaa3d121cd999aab13000b13c3a0d599b02844a9abcbc0a513595d1c8d5c13420a4bdc70a10002a08002a04002a01002910002904002901002850002848002844002841002890002888002881003c46698555cd591100094c85842d20c2ad1e95a9525584e09dcb260e2de4926cc5e1ae18665a9b9a8766444433332222111158a04098751806b413423611236b54c976897ca3ac9b529cab7ab85ca82199f162ea5951110cccc888844456280c2615c4c1b104c891846892d6e9f225a26d29e5b0a6adde2eb16a04a6f1a8de0aa31c4444cccc0000888991421866d51e848c40f1081325b16a26de1adcf2da6aa14965ae9e9864498a92ba876333555511144405072316220683554174b41a37a9c268b3b8c9c71a79c8c96ab9a14020052200052080052020050a0005090005088005082005120005110005102006cc91145e22b43e19981842588a534d1a9184130854ab90a4c33add3239432ba4bd0ac31376f4b158ed28888666644442222b1406090ea2c0c68264496238496b59370ed126d4f570ca5394af3975043c325dad63288888a22199991112cd54b0083cac1383089921a411459dada4d34ad3e2564b39be5d45b4e2d70925cc65b4b879a91111144422223333985010a8b536061123424c337b2b9b75c8a6897a645a42a9b775896caa21a9dd6de59888891104444cccea540062514e241a881048dcc50ae9ed60a5ae29172da1ab1ed66b28057b6339997744443513661222137700268a4c6109240a64b92b3773a1685cbb89589515ab7158c2aa01dd6ad08ad9859984cc51104888620026a0d6ea01c980d19c88f1a066cd229686f24ed15e55e96e5e8049d99952eee95844445110cccc888a16a404125609c1844c90d188aacee32a6dd596d271ea3258de32a6b22a886679ab97611114443333222259a01048512540631243a622ba3b59c8ab769c57a7986375c98b7c9e21ddd4ce26908889dcd90d44446528005a0956da00ca5d85e45ccae52d6a30d272da292f0e9b152a6804ecb774b570ec2222288886664444b5318ae020f30a520c63048268449676b4790d4d2f89378f46ed5914b36d60211009214008915b86393b44222225357641111a7300157a943a08127059521234bab67c97b4c863c96586a814c8b9e1249287c566686957a222224444333111195a02089531b06c231423411467b9a7bc8565a84a89bc3876a75ca9baa1b1126ee19988888d550dd04444ea0005625d15c1848149dac691acd2694aa2da2eb0de4e850e631e805785bc9789664444333322211118a503098a5169063423221414b6b8b759ca6a3725c2496a775ab8ca2185f15ae8ccc888911114dc44456180825a1dd228088d0646c410ed72de1a6a2e8daea570e571caae808824abb6688111112439a36523952920104759345781196408660b8b92cb4757a82a37c6a5bc3c2a79a422952ed5dade444445550ccc888aa1994009e10d2602484c14e8486e6eb2d9e12632959f0de5892972da9842401042400f2293bbaaac189b9199992215a888890205135ac33c99c8a038882d412461d34b54bd15cbe5b462a4c4e108f0d6d4d240000666444222a6375211694ac205864ac20ca98f1752d28ed456928e306f924220400898b6877aa096111133222005150492734a561103324702764c78ba969cb4821c890b7a638e124ad70f354f06c222228888666444530aae0206b12520d826482684492d736eb590d14ed68ad966f578ef4b958544bb5adbd5111122221998888cba8101abc8b183510a11a08a59dcdc52e3b3ae4322b6454c5c2e4d00c92c955876222228886664444eee901006eb04ea0d227686424356f48d7393694ad790c72b3590b394454535dd9d9b899998a48aa09110ac2200122cd3b28311a04bd5955bd8dbb1944a8e44b43a524b652c65209252f8d50a754ca2222288884444666b3550c020f2b06e0d62468249346856b5786d2b4f69530d84f97118d36b5c13333aae3c408888d51dad9911242220083a55a9cb008a4d583212b23b12e4c53ac9e45b49939dd44e52109308d474c222228884444666b148e02090ae72a0c224684d146a56b5786f14978d50f2c4f37934f74455b2be26455111111999888a222d44b4d8103ca8a4383190a1909a22d5add3cb5431c4bb58bdae4ab5c654084801c84801a46aaa5a5a62084889d0d604c5164514080dd498d01a096dea2a6a62e451ad46cdf21072d9ce0715f2e8049249245334d10ab4cf2222226444e8ce76a68020c870e514a37842e12a10f2692578d08f6b6ca958c790a693595034e5344192c8aaaa9a220888910204bdb51b38128a240849140d5c361cbc5b9213d4e5c1b3ad5cd1552eb0cd4f68888444422226672b404112a670c0d88442286c62972f1748b8ed5712c316b8f4b7394045ddab454dbb199991110888a224ad01844aa24483598918925210dcd3adc632e395638c3ab3ad4e3510f36b0ecd5128888444422226672b40408ea66d40d28442286c6297370b4f8cb38f4ed70316b4f91340235524cdda908888a21aaa9b319111a808243cb543808d922855b4e15d24b9c3b5d1c2de4e391e2b415209249d3b2b3339111142a20888999ab3800cc29e240589582094b1acd2cd25e3c3645bb0a49d3c3d659511229766c8726664aa4eee422288800e68a24b0c0d260af42c3789747053153758ed31564eb28d304354e4664d91110888000199a54aba93099c3a32c90082991885a65bd44b5320cda04525bb4d4c044450f6f73822222646aaa9449505120206d1486ace23286a0560b9759708f2d0d2e546ceb391494d748255332b456588888a121aa9b91c5143ad808244b9c90350be20ad43b65c59cd2d25b145aa3c9339b4de2d4092b167aa56748222223333444111895b020458b1690672433241a1a9b8a9b5c769c735c94b7a8c6758ca209e266a11984ccc48885105686140c11e558951d80e8ad1e825a04e0b191e5af14eead662ade26030800c13252e6cd522222288866644512a0206af0490ac02348873647370cf56924aeb3750d50eceb8d2c1840058979836668aa1111124423325928501037a564537601ab434606a82847bc39a9b75c84b598927b9812492493b2b464bcd4508888a2221111199ac80843e29b035891a092319a15ad4de3c34be45a455952b4be4d5ad306908cccad35222ea86644449100216b4e8ed20636478408b0c49127596f4b367990f02ca352f93432d64be5b3111108888000199cc5221bc1cb3da309208048918354abc51453b28dc283ad62e545ccf0eab14f2d0c666644442222888b520410e8a8a40c6625836a69836b5936f0d512737430d34f34d973c3dad3454c5999991110888a222d48009ba2a0c03518138929a15dade543cb54b5e14e33c4d63cb2cf066eed37916222226668488a4ae4f44008d4af6921063406826cb22f64d5904d970b5052cb9338551744241b22b39c08888db31111199aa5238014bad4128418d8310c39a8e5b624d42a63cdb54e1cd21bb5d510a2559969ae4444451110ccc88966a14041e0948dc19070d04d2899ed66af0e6e32929e19ef26295ae68830800a128ad08f3422222888666444b340208d0e46eac0232686c44f56b319673094ad44ceeb131573283e2bcb452c3111112222088999d2c3d458103dce1ab032150a10a19c8dd4abc5e32dd241b8be4d4e45ab540666cad14ee222224aa648856651145002950ed28af26216a28600cf05895172b64b34f5386cf74713948249236889bb3558c1111122224444775a8556010367a7a098124214b857b4bacb58396896c3253a6c43c9a67b9ac1a11669b16e08888cccc44451129d408116a59ec18884d04d1d0c6e95e6db21f2a18d4a065f2e329680648764a972111114442222333777490039758ab5063120421893a17a46b98964a5bbc92865b6385a7a21226d5569de044444d548888d1cd1d0c00a68da1a42085c14859e546cedd32a1930e2e9e8b1b2e6ad32904440094440082372eccd2f102222266664cca48a48a0216ea9148f002a662d740d14b4573853906e994573699330af402496ed465931a888888cccc44511225540811e15a1c18890cc46d106ae2e55ab1e62cd719e46b225ea7288a79a067368222211110003334a9525694c348b6522110093308b498a6bc7a4b19270864778ac980c2001c4b31d4444308888a22111199c4a80832b91ca2b008e2211c1935c4d5ba4adbad4de153e4bdd2cb061000c251d20e95d58488884cc6a0510564081d4e525a1d8096cc11529ac6ea0a5cd4f2272daa6de1aae60 []
private def s4 : State := ⟨[1288,1156,1090,1057,800,224,31],(readVec13 [0x84142060a104882241060610288124089420a0850228094029104822409202890444220910285042421110828304142091044610,0x2901440a0850225012409104821900c106042a01440a0c84241120490148062211048814406121088]),(selectMasks 0x3fcded83ff5db66e8de0 initialPairs)⟩
private def t4 := readTree 76 0x1003482800082200682200465248440048410048480006510200605000105000504400504800522000120800120400120200108800d20400909000d08200d11000109000bcc44000441000440800440400244000a40800a41000a40400c22000212000a11000a10400c12000222000a20800f966677755431102054321a608376096595711bb83764415a895428b627a91332948a8610880090820088a42080312cccf6ab0d344444222266668896b5194af360213969100c2482664ca8656d2f94c4a32f58f2a71536e8eb719564210401894738d4ccf34222244448886676af576f20212b1690a0c4364284c6c96d38f0a744f4b3895930e70f8b754c22040189b3985968b1111222444333b5a960208753497506112243c3a1b38a615ba7ab67849c867a5b6c9810820084a48410068880004524208058140004140014110014120014880004810004808008394d736b15266664444000022840f02ca0956644612e8294c33166d90f78b570eaed42b2b430d334210402a0c000a0a000a08800a09000a20801a40800240400417758586722224441111330219635412078294147030b675a98ab6984ba9595b38a835a67901082015060005050005044005048005110011202001c9b4c564db911119988888021241832a82489398db4040b1c15d33bd1acdd8d4d5baab03cd4908410062594562a618cccc44448891115556d4d00c22509c9c184e04cb2905d665a2eb2a72eeb1a32d19de95a6e90420803122a2a4c4c44442222888666aaaaca40072870f300d8483492e758a356590d2c36f5708ef7390ead5740248880002692add965a888884444cccd112a561a50aec081261d541b08c6cc69504ede89ae325a32c565eb0e2931d9f226c0679596cab1111222235b34634855a13401067458827901a2107862b8c3679ab4b9aa953c75bc469b3caa629ae0586044448888d24d18d1548e50082a5cd561e0048a4295b2944e86de11a72deacd226d1da5eda884921200009491100004a49220001208001202000ca958a3ab7643644441111333322225801098a572063411a342727a4b58cb9686b9c795683ca59c7bc685a622200022040022020012200052080052020061100010900050880050820060900011100051020074bbbb112ac9c08022a190909b0548310baab91dd3b4c42da31a2d44c5d241cd8bf090400090100045995e6662984445110cccc888a6168042a1d50841ac610d1888e6ee695a26b1d15af28eb1e5f162da8048080013330ced4cb5644448882222666730b4003508ea700d6488252662c572d4f851956a8af2d56d8f318b744253a3333540888a22199991112c52480824abc1283609a1c1313b1da8cdd3c524ab55cc61badd4be5d116f335368ee866662222ccc44454a90f30802130ac8540e26c2ac46472f75930a6a38e91956d2b9716e995544c93d334bd888891111a51a329a4318a008342d5dc3c90b1084b3055c1ac64d262d93dd1a3cd62baa1e530aaa59aed5f15111088884444cce965ee6958081e60d4e018904a450ecd86eb219d149da69f2c5e1b22f166ab06a5874656333311115552228a47aa01057824249063311a5232b6b8cb793a9674b79569a8478ca9c1244400012a5185de0eacd554444488890d18db1d41425a922a41c9705886e1049a4d5eaceea61e0b12d272a1cdae904664599a2222444111133358a40014835731806c2941269352b5ba8628a4796a8677ab59ba796296146dc5844448888ccd111ddd45c00e1d1590c982440a0ead0a9eac625662da2729725ae95e5a70363b494a4444333322211155534080251871250694a372691ba5a64b9c9b376ab9c68cba786c98269eec561a444448888cccdd1e1220d2458082e11d5e818860acdaa1ece2d285a530a56a8da716716d531ea8 []
private def s3 : State := ⟨[1156,1090,1057,800,224,31],(readVec13 [0x82241060610288124089420a08502280940291048424112049014482221104881428212108884141820a10488223081820a20508,0x1480a2050428112809204882410c806203041810a805202881419084822409202900c442211104881440612108884142060a1048]),(selectMasks 0x3feded83fffdb66e8de0 initialPairs)⟩
private def t3 := readTree 3 0x805803 []
private def s2 : State := ⟨[1090,1057,800,224,31],(readVec13 [0x5082821408a02500a44121090448124051208884422209102850424211108283041420910446103041810a205082821240910484,0xc806203081820c085402901440a0c8424112049014806221108882440a2030908444212105081828412208904181840a2049022,0x2901440a105042811280920488241]),(selectMasks 0x3fefed83fffdfe6e8de0 initialPairs)⟩
private def t2 := readTree 3 0x805803 []
private def s1 : State := ⟨[1057,800,224,31],(readVec13 [0x48124051208884422209102850424211108484141820a10488223081820c086022881420a0850224812209084822281120888442,0x9084822409202900c4422111048814406121088842420a103050824411208504181840a20490225082821408a02500a441210904,0x1480a20508282140894049024412109043201880c206083021500a40510284141]),(selectMasks 0x3feffd83fffdfe7f8de0 initialPairs)⟩
private def t1 := readTree 199 0x2284000288000282000281000222003221003281001224003244000224001221001222001224000222058221095f2905000104400d044008ca48420069020048480068410068880008480048420048440048410048480008440b084212b8609000111000510400510800510200605000105000504400504800521000122000120800120400120200108800fcc42000444000441000440800440400244000a42000a40800a41000a40400c22000212000a10800a11000a10400f94484433323222321111105072341764b8a104290a31c365bca9788c9b576ab95a784678c563295a9c68a610820084a4208034440004420583290820160500010500050440050480052100012200012080012020012100f1208162ca42080182400082205832921042ec2200042102c194a2100022200022080022040022020022100f2208161ca3a222ab4199999111000a8a59118054d2b219a293c8de4b43d340ba5ce63c52cb5abdc134b438d4f12080788880bb10200110100084ccd8dd1dc88895580410c50954a5cea40c821d4e1b062926ec5aa1d25ab20965ed1aa28655a5890403c9020584420978808004288988cce22224666400a708c2b060107348348c642b564f13978552eb12596caf4d96ef724c330442000444000440800440400244000a42000a41000a40400c13333652722224537008511b32a040a976329a2323751649ba6471b8599bc68448bc568691479622100022200022080022020022100f2208161408175082176092ca8888d54b2222018110dcd33c3c0822d280a209ab965b4431d964b91b55bc2aa1b549b43cb110800111000110200110100110807890813090412e8410bb08800088813488412c8410038644cdd1118511cccc00848610c2ea542ea0d190cd1c5658a2964a285d9e5b16d9d6f209b21d658420805418001414001411001412001448004444059480800829210400c1201e114c6aaac6ee8888b1244844ecc62220418252ae570c2216a808f348e74d78b175270f8a8d934707394e6c35175c42042cc4201e41202cc1042ca1abb05390773662c2c14178a6793c480b1cb7a196b53b4a925050a2893c806572274346053294208816608216512026d1100051102590820058891432220bbbb29b9990181118cb01e5c202293d22db143ad0b4a9d4da2c3d48a0cdc2d0b64c4c10410b308807888813488412c841002a44e66511221a15549888e5001ccc8602c8152950a6211698e586e9f2e9da4c852f230619d5f286da784208031290820160500010500050440050480052100012200012020012100f24a48410bb088001048005044004841003048000c5440801095108001110001104001102001101001108078c6eed59d1de9a605040090c69e470014ce2e495c6dd4859d20d1b228a565aad220a5b05a0f16a5888200088100088080032ccce68888aa6ec40206462c965350520ca0a9348ea369072f2b516ad16e46e357102f84d204404000955354144849833666600232114b6690057a595743caa317829b9821b4a78ca7b94365278ab6962088009082004899132aa8a889111c4234b2502019b892d40cb6584108295b55a1be44a33adc48e1b53e5d4aa4d433d008410022543ae54b4888baba222199991005a918b03a009a51260c1bbca8dc4b5645e4b3ad316254ac5b4c3155d1110800111000110100110807890812c8410bac5594cce8a044401090c842461c194dd614c4d92d89ea256118a5ea06d6ae5dea711a184808001290820150600050500050440050480054accc2b9bb8c34d11111222219998888206432b82158a19d49093cb154dae3b44325e52c659bdbd0e2c8b545d7084100b028000828002822002824002a5555d991e4ac844450ccd2aa2654041d098c09460c6815e4d8ae5ed5b2b11ce096a62d1a4b2e22d272a9048880008840b088212a6540a00020a000a08800a09000a4200024400024100024080024201e24102c24084ad950480010440b104212a65284400084205884109532944200044400044100044080044040044201e44102c44084ac125222111a444146288030151726b4a7b0892440122993a867b5b683957a5a37c69b346951a78c3a9e22020004a1b33263911111d1a42808248d11c0cac385310311d94c3a32de35ae21d3aa0bcdc53dd4a99dbc4e12080792040b08820ba8840ba8622161d9148888cccc040c865148edd8e8208224f22ae5d531945e925aeda865d15d0561aa72e6050205d126af675044444cc2c8888a6a120ca24e6982b7880c4084d154f673182630af956d3502f670b28f9371548442000444000441000440800244000a42000a40800a41000c126221111555533330403210263987813025a513516c47a98bba94267884cb6a9747ba986c549611080044a48205d84400084205832a2100022200022080022020022100f22081618c394422232922199800a909ba584864489c2321a413dd4b2e5493adc3428b513cb62dd131be4b110100025c9555112099954cc0410c861d4e592500d581155a449ea1adae85ca24a2e9cdc68ee2a2e64848205d12444486a706622286d2a014af0f746c2004ec2464a25135098acea8c71537291746b2ec82329730241800141400141100141200150403c50205862941201e41102c114c7666ca88b0aa7124444488c82222040c2f278542842806a0e974af16c75936d530eb8c719572eb319570f936041a2398aab2bb411112218102a08d4c13521582285ac43b18cdc3d2cb9b5609e30d3cdb9e4d35cce08820022555554ccdc90de51112e0e844004858964d28014619510eb12c865e9a21e9a4b2e61f2cdeca629a0f28844200112a1100f21081608b1bc42aa8888a221111431b8103190acc120bad024082a20c4db5639e539b4c59dd4e3b41e5add4ad00a0412e24c954c91106e30c9a5c028dcc62e91840199d5253166608ee95de94a258485d69a26c920864841800141400141100141200142a0842644ad66339bcc434e2222199988888910203a94b822598881e4140e30d44adbb64363cd5aab2155cac59d5953560884002261665188889454ccd9199e840c120dcb2c4c9a011a4819649ee72a10525d46ae20e46ad471969ee7050280008280028220028240029080009100009040009080789040b125282400082205822942200042102c1148c66aab0444466c622222f0d2020e8b876325234106440a6a6ed358971148f6d389196cf536d08e558b3501999aaaaa22413393948081210d2394629829a18292b35d0cbc660dbd34c460db4d3cb23d9b44c0b0874d4ae92f32444422220366a74cb04323816040552e08ec74b187790ec9242c78908ed6b39093c4ac11111a21cb2a29a08888083a31652a0b0b90420594c13d659cc3341ad63d9dce33d2cc3ae1d44f09422000094f154444d2cc8886ac86b40032623164819580494cc48e8734f790aac3126f4af316526ceb1964b3848201e24204c24104b994444333a5a656001521134a9502707348834968517cb92287659ba368927b49278a688225195cccd1120d1554008484482d8ec162568cd51d2a4a05dae9c6e0d525ae1a329e651da4888400088800088100048800148400148200162b12888a6c44400ec622497004356092ca84732ce62b14cb3074e34568eaa750d7930c250880010840b044a55d99444460a4e16909101008d86e628511d829c41a724d6ca329e11648de9c8d6a2d9ecd5b16e787997aba4b248885666003a123102886167069b5b94c93471a257b3a45c247c869945152c39222100022200022080022100f22081612082598cba199c2d11100092109844940239b4aa9929d0bac5b25b23c8c54a8a353c535bd643090600050500050440050480054100f14a4d4ef3710b50ae64444488886666220416c32e044868268f03906c7714cb92f0b36d4f94cb6832f974aa3935833344b92cd2bc1999a2221110180b090b849a2a19235614355438ae4dc2dd0cbe45ba4d635aac65cf03510aeed2eb2444488866660816d622e14486906b044f8c551236caf0a2d357929794ad870b34f3820c000a0a000a08800a09000a13ba398575616111123334444255500427286903153b41b55496812c73a8b9a87c1b7c26a3ba89c76ac9a608840184a4200024400024100024040014400314100314200314080322200012100312200312080321200011100311200379502800102400c4541040309504800104400c4621000222000220800220400220200220802220801a09002a20201a08402a11000210801a09002e10201a08402fca422219919911910888882833a11cb0bc208521054989acc5e3b552dbb424b5bac9945ae5344652cbd11041017042016454104054108054220001916555748a964472222333355030c119a53295b308254c042264819b7a8a7c169b36bca77b8ac646a87ba6208202a0840288a4abb3330988aa21199a840210925998d4338348d83233c492a55d2e498b959d2cc2d5bd2c13ccd0942200042102c114a2100022200022080022040022100f22081618c43b41999c8cb49111002908cd4104c18211c0bb191bb28e5a532a53e4daa0bdd435ba532d5a2cd11020002559990c4cc88a51116001cc48500ac2a14ef1899cd299e56862e72e0dc5550a271e26e9691a65884800a84200a84400a32e4c668829048866600ace4368712017342690e86744af90c2c314e4b2b84d563158b2b739243cb5bcd41111a0a23a1aaa8283090dd1228abc065930526464bb51db51c8c5b9a94e44b9d34461a4f0aaaa44466666d0ea888d140024e24b8681564108a6924a7342ed790e36d1359571382ecc696d12f3c22040089884000888000881000880800488001484001482001480801844000424001422001420801824000444001442001f3088886466646444222220a14ce684c2f2981428552062b6d4f0930eb8c656b374d196b12f712aed3c003 []
private def s0 : State := ⟨[800,224,31],(readVec13 [0x421210506082841220890426103041810c046012881420a08502280924091048424112048a044822211088824302141090844421,0x84442121050818284122089042820c0c20510248114085420a08502280940291048424112049014482221108882440a141090844,0xa405102841410a044a024812209084821900c406103041810a805202881420a0c8424112049014806221108882440a203090]),(selectMasks 0x3feffdc3fffdfe7f8ff0 initialPairs)⟩
private def t0 := readTree 552 0x221400021100321100121089c4289100008900048840048880048820048900008881608842548822724a0a000208801a08801108403108803142000144000141000140800140400111001910801940800912001910401f9422003421003481002424003420803444000424002421002422002420802424000222006224006220806221006f3048000888002882002884002881003028000828002822002824002821002908000910000904000902000901001e6210002220002208002204002202001220005210005204005208005202006110001090005084005088005082007ca0a20030a10030a101f0a080642188000190000184000182000181000148000150000144000142000141000150002148002142002144002141003e64088891111999802a1e0a03814b29098c59131bd340dca4bad4235aa433cd655a4b3ac44d1e3cc08910000908160904254ca41400021200621400621080621100628400028800028200028100028403c282058281095c2909000108404d084224ca48880008840b088211465248101e48108f2304800084800a84400a84200b02800082800a82400a82200a82100a90800091000090400090200090100090805de6210002220002208002204002202001220015210015208015204015202016110001110015108015104015102017ca22a24bab1999991110008ac2011c8513da1a1b11b158b43d4a8d2bb4c5d4baa35c3c4da8d635d463d1084800a84400a84200a83000a82800a82400a82200a82100a4900144840144880149010018612002a10802a11002a10202a10402a0a002a08802a0900292020151200151100151080151040151020150a0017c99b9ca12212112aa80818d9232c1b2d01904a2c128b65cc3d4c0d3a1351d8c3b4bce345a3cd5e4d084800a84400a84200a83000a82800a82400a82200a82100a48806048203aa0212a4820cf864100f24081624042561102b61022b62100f220816108820a0902b51200151100151080151040151020150a0017c99919a333088891190028a3118848423b18bc3118d5aba34d445a54ae3ad591c4e54e43daa4bd14e0904000901000510016504016508016502016c611000208802e09002d102016090001090015088015084016050001050015048015044015042015210001220003ca88080b12a21000222000220800220400220200220803620802dc9ca308891423b33182820b39d428cde04b850b458a2c99543da162c3993c5d24e2b399219365ccd120801c4881011020011010008488891620ccd1c801845520ac0ec1d88e4e0896d9d4625285915e2a69e5184e5ead322a55e4890403c9020582420b12410b142666622a4444e8b200d02324a09406ec656633058d172e94ab6f092d48d2f50a3497046f8a92824100024080018201718200d980847980805318440004240484220818210b6824000424005422005421005814000414005412005411005410805484000488000f2944200044400044100044080044040044201e44102c44084ac128251111687744440302174a3672b190270514149bc5a9678a2395867638bca95c965ab8254369a24100f24081609082fa2020010c42c3229999911008490e21dc93b0541c019143a8e3a4b53558cba2ba0ac354b2e23d9d2a4912080792040b120212a482162851110cccd962195c402ac8e15c840124d2310dd0d9d461aca45a5d6a0af2988655a4945eae46582440062410062302800082800a82400a82200a82100a90800091000090400090100051000c50400c50800c50200c88800048400de541200041100311b55551744c344a733343322222711110208656332c2911a05401581b7c58ab969b468c7aa87436b9ca9b87b7a69cb822100022200022040022020022100f0a04170a10170a0817211000090811e10216c908173090999a210a2219828310821d4c4c3bb01a219a5428b593cab95d0c352e34934ae4090bad449043000c42400c42800c42100c42200c6080786040b048416105242403c42205822924220b04210b044403c4420584284800a84400a84200a83000a82800a82400a82200a82100aa08078a040b08841608811608821609080789040b1e54200154100154080154040154020152200152100152080152020151200151100151080151040151020150a0017cb9319a20a4122199802909a5c840550c9a43a1b2192d3dc308c35392cb92b4d8c5b62c92cdb63cd0881160882160908078848160882114a5220802a20402a14002a12002a11002a10802a0c002a0a002a09002a08802a08402a8201e6148765815496b972222233331102c41548a20b32137003577b067ca84b956789ba4b91ac69c3a68a89561a810840150600150500150480150440150420158c44049c40449c42049c41049a14059a12059a11059a10859c14049c10849a20802a20402a14002a12002a11002f9333249144737006122139a0b8078345897b744b65a1296539a213a945a485612975688a12100f12081610882c10842c10a488100a85000a84800a84400a84200a83000a82800a82400a82200a82100aa08078a040b18544201e44102c211059a10859c2201e42102c314881166248888cccde5661951100044855a101c0cd0a490ea8a6695b1e2c6e95a1f2df295a6226d1da128e687775436625400018b93b045a81793071216017682ba695465892a43964c8532a2703a458e24100f10902ed1022cd4082ce2100f10902cd208169c8b321223a2199802891a8a49850343243a1b219430bd2cdd2b8c9413cd30bc4d4adc13c6084200a83000a82800a82400a82200a82100ac64100f20902f51022ce0882f62100f10902cd0882cd0842ce1100f10902f10842f11020150a0015090015088017c999ba220a2131802ab909e24805bc1a0c23263430b92d4ab9540cdb5d49953599544b0c6084200a83000a82800a82400a82200a82100ac62200322080322100322020322100f22081620882c20842c20a00320880320900311020150a0015090015088017c999c122220a393802a990a5d30043c1a49a39ba12cc5b0d430bd294ad9548b40cd3534947090807884803884416065242800542400542200542100541800541400541200541100541080550403c502058b2944201e44102c211059a10859c2201e42102c31333341447812225666605035b81062736463a0942234518b976a74ca891b95acb178b79281a8479c24100f10882ed4082cd0842ea2100f10902cd0842cdc999b8d52232980148909bdd8403b1a4251a51d4abb410b410d3acaa3463934adc2a5b4512080792040b08441728421711080791040b084216484216305d94888e24d1100044886d32a401e921d4909a184dd6e694edaa61e61d58ead0d94e2d2304210054180054140054120054110054108056320807910816f10416f10116f10807884816684416684216708807904816f04216f04416e85000a84800a84400be4ccd8a50519cc0150884ed50201e0d06a5e9cca45e95a2618ac5519ce6c9529a07225a28421005418005414005412005411005410805632080792040b10841610821611080791040b10441610421610880790840b104416d04216c85000a84800a84400be4ccc8885d51942804c856819ca018dcdc9a509e61685192966f204592166ded256124e2842108924203224205224400b2410895290842d52100f08a484200a83000a82800a82400a82200a82100aa08078e541201e0934333945555513222224344711110207865632b14210c3508a91478a91bc6a79436b88b79acb4a957c96b8aae1420239410239404239084189220239210195084104920104910104908104904106c92999a2122238082891a58344a98351a23c525498b142b92cdb0b543cbadc3110bd4dc5104215284200a83000a82800a82400a82200a82100ae58998692910555554ccce0444480c1c9902c54ce0541926959d0ab25e06f259ee1e2e4a90dee26b22e4a9842100541800541400541200541100541080562b0d0e6af3508222264668488924020c2a4f06287681912068c932c4f0b7454b2cf974f78d1674ab3956550410846210802a0c002a0a002a09002a08802a0840292080d92100d92200dd14666668eeaab0544452e8222220412cc410e4a263406aae2c2737490d8f499173970f2979294a90d6f54821085a440446210825124023922025121025120825393361344777222005233110742b09428374637a6592b4a6795859a8618915766584a98809200189080189100189040190a490805c9040b045241800541400541200541100541080550403c50205872a0900f20881608a4a1100f21081608a51080791040b0444444400150df260f31d0aacc1aa13148840985c4315c661ce9519ad6251cee69a0d51ea61325a027890403c2440802420802410804225110e4c666880a024624f0692c817060c8d5952cb02e502a4ed52a96f26b5232f8b491848201e48102c121058920858a19167722633344405032119784356204730248aca71b598665b18a79529678a138c44ab28e14082cc4a2222ba9b2c0a31c9910103398a429d11485a182a38a638b5cc52c538b5cb1c54dcdc2d10abc4c11080791040b0a04164a01162855554444cee1a51c9cc081c8c572dda285c14c05526a0925ab2ee989d261a0eae5311650e186586547222983467111146501a528c7811035b2a70027290ba764935934568a7a6b4c39839b448139a120817a1100f090811c910170908171494112a235332b99b9a90009218c839b4902599323d1340d62cdbb28c5d4e22d1e43d8add2c3a4c083000a82800a82400a82200a82100aa59e29a55e6ea0ccccc888844445110085d315d84c8804c12d00c28ee25b169e9b261d6e2a72d96e26531a96b041800541400541200541100541080552a08802608801c8db44abd3d4622499999111088888101ab24c599108a84980a398b562bdc4ae4b5d3c23b54c5ade255365d409040bd08807848408f0810b64840b8a4595510622154e4d88080d19c61c0e08c1256115055ae89c626685acdf09ae68ee9e16ada4041800541400541200541100541080524203024801d30400782988889dde22290444448d50d1108c1419e5a2486d2d040a01c5d0496ce9b24eb1526da8e6e31a28d4ea5eea884403c24204724405c24205c428888866222f24444d0a040c6a421684e294608277230d730f94b18eb4d374ca6f50c712af52820c002a0a002a09002a08802a0840298400318100318200341504401104400c4488889d66056d9060444ccd11d1028224dec84518d00c94309492695e1af226ad855db2e69d232ada8e6ea084403c24204724405c24205c4222222a8cab304444d6e54c6086304460e0e82ae32a2916ad5217528070d34c5695316b12724241400021200621400621080621100628400028800028200028403c282058a2922200022102c21105021085021200021102c31490114025212002a11002a10802c0a00020a002a09002a08802a08402a4200024400024100024080024040024201e24102c79884000888000882000881000880800488005484005482005481005480805844000444005442005440805824000f2cf2a8888c528666600243508046ae070a8c28699256f14d2b2ace57142cb572e4f378b167914d34240800240400114a08078252040152020151200151100151080151020150a0015090015088015084015060015050015048015044015042017c911144a2cbcd1908888b380831ac908b3b4201485c9614d9a462d3c22d3d9b1da33d53aa642c1dd250084200a83000a82800a82400a82200a82100ac50881dd0841dd20415d20215d1081dd1021dd2040152020151200151100151080151020150a0015090015088017c91b2223a21998081290d4a3d3404122821a59da8c53b493acc30b59cac348b91bacb44509224002a22002a21002a20402a14002a12002a11002a10802a0c002a0a002a09002a08802a08402a8201e28102c79b6771811a68495b22222333302c34179a230321570061480b6c89ab75541896a74bca8956a857b9b4caa610840150600150500150480150440150420158c8201e422057c21057c20457c4201e412057c10857c11057a24002a22002a21002a20402a14002a12002a11002f944462733365990103221b648947504308a936b2a15876997a2165875a842153b74ab958c10840150600150500150480150440150420158c8201e48102c442050c40850c4201e44102c411057410857224002a22002a21002a20402a14002a12002a11002f9576a22244485930104221658391780c40b2a24c93ab8576a9b75368751896c34635ba978e10842244a444000129242100581400041400541200541100541080548400048800048100048080048403cb290842920900008a875589967946a544442333321103012c8a443631c105409595b79586ab2568ba72c6719b8bac87127abc6aa22100022200022040022020022100f12102912022912042920c933a3a1219980090b182551c3283e22b9c4b8934c55acc2a390b4ad1125cc538b5a9c5111008710408710208710108691011c90811c90211c90111c89011c8880ca842083649111cccccd100048544e92c15c82610d9128d865d4aa25e2994a325d95a60ca1e99662842100541800541400541200541100541080528801b48100048080092b599140ac520222226666000044836f2aecb6248620784468810f8d12b756750d34530cf14f80530d56b50210802a0c002a0a002a09002a08802a0840294101814401f240400494842149048078451112148888a1cd8cce99544440c05590b20f1d4c41080a5049d66e9a318e95e6e26eb21ec6a62a6dda9048088e44808e44406542104142a504882e226a6e64800ca64a396c74013284287024530b4cf6696f534f096ae2d4cf318920210802a0c002a0a002a09002a08802a0840294201b98400e941033c9484214904807844cccd9725965e888888460d11008204525949d04900d432ace961da6af2af15a1e5e6a2d8da2d1725c69044808e44406542104132eeee88d52aa4464d06040c26836144b10e80f48aec72394c7170536a948336a72c4f0b70324410846210802a0c002a0a002a09002a08802a08402a44021a40821a4042194403a94203a94103ae99aab489867ac33333222224441021576176b3202344a514009385a679bcb85a9651c8b7a48bc59876cba61244400044205822940a00020a002a09002a08802a08402a4200024400024100024040024201e24102c5950480010440b0452844000842058229288400088800088200088100088080088403c882058735546889730622200442731421208e8f4ca83708e47178ca6cb9250e4ad790e6cb5342ea6d24440800440400113333777647254201042617b04983a053937c5838a15269ba16254892568a491b76ba8728e220200048888bda1999bb42c10102a18b58649d10409cdb18e55caa33c21544ae392b243d4d2ba35cd4a0666732cec904a4e4e020e483700556740a72738846c2a90f56b0824d752e38a8d1516acb13283230baaaac911391419a01843a0b281449de63285949341a0bd4ddc8bd23439ab52650ad09a4bcd11080011100011040011020011080791040b090414890114906965110d58888004c84662881811de3150a891e168eda58f1e562cd46699e10ed9ae162844205e12a11000048ca4aa89bba21c51b1110103418bc81b394285cbaa2a1b55948c3d8d41b3e49252c655b22de50cd11100871020871010865100b85080b85040b8c4a15ccccd1000451484e2502809da0e5168e459d4aa208e59d16d9e5da899d62520841800541400541200541100541080550403c288077480800834a8d2b70ed2e4444488882222666043062aec8460842098760138b8f5712d4d2af7911592cf714b34e6d75420c002a0a002a09002a08802a0840294101b98200e942056c150480790440b045284403c842058229911088954d20ccd4ce5c40414a49930e2a6e01140a890e85db2d21e986272c5e14e9a6dd9725da70518a4443338565626020143418b6673a90a3048457ab2596717a912b582159786ab63c7990151c88a19ce44445d48069a550e1084c1469c00a581698d5e1265ed0daa05dae13209ee48e4885b47475638a11112222010235ba87416c210290436295ca9786b4367859a378b6ca59a47349611081784a3a24aab9cc1999aa211000b8b10d04985a31421953a1b3c52dce48d2c3db2935cc5c614632cb102800082800a82400a82200a82100a908000910000901000908078504080508081656e166a9e59e111110ccccc8884440c6c499d810c8ef081068025261d5ab2e1699ee71670a1edd5a862716a8814000414005412005411005410805484000488000482000288006282006284006b2a11000210801a0882820900020880194a88080612ea8766d24a9044c44222020f0c79605222e7492079284952ed6b070d68b58b74d052ef567194b3422228c42b199ac9101048a18c60131d2024389a2b3592cbd0dbc492b550adbb449bdc53c7066ac8968aec8f30444221422d3075699604062684e04b0f4ca572ad29571824b2ecf18734c92c221800621200621400621080621100630403c629244403c4240a04220a04210a042403c5292022804a48403c1294022804a484400a84200a83000a82800a82400a82200a82100aa08079054200154100154080154040154020152200152100152040152020151200151100151080151020150a0015090017c9b331c2ca92a22000909ae4055c03a32b3ca4e254b9b40918ab94c525952c1363d189a4dbc9083000a82800a82400a82200a82100aa54080154040154020152200152100152040152020151200151100151080151020150a0015090015088015084017ca22199c18b2210103a90a59932c8521c01a3da4a8bdc353453acd32c8c0943cb1c48b2c6082800a82400a82200a82100a854040154020152200152100152040152020151200151100151080151020150a0015090015088015084015060017ca221998b98b2910103c10b1a13242821849ac9ad5ca8b43c28cdbb53d5a5d3ca089454b47082200a82100a452200152100152040152020151200151100151080151020150a0015090015088015084015060015050015048017cbbb88c0e41b2b9999814a28ab5398100a3c018bb89adc134d221652b4dcd25c2c4b25d59d34a094022804ab666b4a7a956111114443333222285bb7b0108578061123434622396bac879bac565a47c995c8a4a98c737c5b92b612040152020151200151100151080151020150a0015090015088015084015060015050015048015044015042017cac4bb52b4099999018591a1354189084b84b0ad220b3d2c4cadc10da2bc3d4a33aa35146090200a90100a89000a88800a88400a88100a85000a84800a84400a84200a83000a82800a82400a82200a82100be5599cccd4a048888c10161d29a8ca4c41a408d95c9059e9626461eea2d2a45d6c69ac8e23849224002a22002a21002a20402a14002a12002a11002a10802a0c002a0a002a09002a08802a08402a8201e714652864b0cc88822222b6020ca509822cf4e12c1709268af0739456a64f53074b0ecc5478e496b3448201e2820522810522808522172664344756500121342076a8043698a46b983259871a174352b651c8725b9795a38611200151100151080151020150a00150900150880150840150600150500150480150440150420174b24112bbc329999a22018210908599ba0d23bc932a34ad3460d929dd4b3d2dc434d28d44bc9089000a88800a88400a88100a85000a84800a84400a84200a83000a82800a82400a82200a82100ba521c8895619ccccc45c0c104c85618d4482542ca590a5f121aad29e32da6f15ea193171e8648448005444005442005440805428005424005422005421005418005414005412005411005410805d28888666ecec84444ad0040a62629844d014932068708ad30e3754b0ed632f2b90d654a330f2821105021085011492495434de3d5dac9111122220888999c2ddbd81042bb03190a210a1d9e0dd643cde52b2d41bccc2b52563c48bacb61db084400a84200a83000a82800a82400a82200a82100ae54225d7325ccccc88884444108564d895f0e8904db012d2019e2e9672ac21d6ea1a0701ea421ade7042200542100541800541400541200541100541080572d4770aaab282228ee6ec52540e0c2464b702ef6418a0a313948712c5789314d2c69746c8a8375073c211002a10802a0c002a0a002a09002a08802a08402b95778ac5cc97222233331111043620b6057421321a7404149867c895baa9b08593a650819a7bb8979e12040d84ac23625db388888a221111199dac55a580844ad4030899213c19e15ce4bd2b229bcdb46254bd35ba93acd31d7090840f44dc552bcdcb5111112220888999c5daba810422b6031109a09d39a0dd643cad5e353c4a9cc363a2cd8bde1b4d7084400a84200a83000a82800a82400a82200a82100ae5111555aa98cccca209454800521c508254c216d29d4d20ca861a6df2da5ca9a462d9e6af0da58484215a25211002a10802a0c002a0a002a09002a08802a08402b9444465515792111188835332003826320c51808374145aa142ba679c5679b527ca8b9ba74969b679e1088015084015060015050015048015044015042015c911251c389999a222d0a9032cbd2b0cc19822a101508125b39c4d0dcc38bb4a5b6495c3c58ca084400a84200a83000a82800a82400a82200a82100ae56125d159cccccd11044448286dc9609d84c104e409a410e1aaf15e6a6189e692e16cc596b0a584420764220ac4808ab4220aa4317294f156c222226666888444b716f60210b2ac0c8264629244f7758b48f932ed905196f47518d28e4b58d582108500948880782524908078252484200a83000a82800a82400a82200a82100aa08078e566e1a4d5da9e0444451110cccc880094a501f06810cc5188c5a066e1a971e15a5eaf16f2a9b2e16c9f226a842100541800541400541200541100541080562b992eb7706e666644442222008c2b204caf464482616094906cf930b75512e6b71530378e1214d0f40210802a0c002a0a002a09002a08802a08402b1598b675976a84444333311112203154292670433c1a8020404a978ab56c8b67a9c5bc675819a8b726a2108401506001505001504801504401504201589c9dc252de2a08889199a2221303b0944bc4d0818a01db5001a12b5d464d6392cc5bae15b63a2acb4510902048253e635d4bcde08888a221111199c5adba808429bb030899212649a15d6464ad3db4bd42a2c5cd44e313db2d1d7084200a83000a82800a82400a82200a82100ac568cd59d9c488891104444cc1260aa561d8c81040d8d800869a55ef2212a6dd521acc6a69ef1660490840150600150500150480150440150420154100f1ca3222aacb54a111111a408889a000b1ac3d80905c09263a92d11e43cdd354b9db644d39b40a61cd2bd1084200a83000a82800a82400a82200a82100ac51509dde264cccc5544888500d9a5208660cc14811d1c01485962acb2f0daa1d6a5a9529e6e066042100541800541400541200541100541080562f0cb37316b444446662222008431806c10e2546287608e8a6d96f34b0aed3519778cf362144ad342484200a83000a82800a82400a82200a82100aa08078e54eea25162ad044444c8d11118805cc9965e04430d32a1a400d249e2972ca94ed9f2ae4ae1b11549da8842100541800541400541200541100541080562ce514d52ee6666444222200862b3040aec260430e808e924b8f12d753674d1720b0d4a21564d30210802a0c002a0a002a09002a08802a08402b1b7a359676b2444433322221104171835876442320a91020239cab68578659b7ca56c9b4a5ac369a1249619e656693044444cccd11088a16eadec0415c9a818c490c50eca72e72325e96d96f211e6a0e96da11e1a70ac08210a9421005418005414005412005411005410805733528cece8a66664444888204271302aec064548062c00770cb2f7954f708ab94d38f6a978cf2c210854210802a0c002a0a002a09002a08802a0840298401718201cc9688654a842222233344410277513157602ca34301090488367b9b458a6ab9598164a569ab194108429d084015060015050015048015044015042014c200c0c2004a4b2db3c43d488888a2211101892a0202bb08cd215981c9d5ae3b545cc1633adacb54104b03d44b104211884200a83000a82800a82400a82200a82100a6080766080cf25cd9e226d9488888ccd1104090c5e545d88824d1a06000ee195f26ead05a9d4e866e951a96e2584922201e09492100f04a490600150500150480150440150420154100f18a2496a8a7489b111113222555536010436709215b215c676a548a34829bc6a378c4b98b7923bca57938aba811082904c34ac3bb52c9999a22211018109b083c1d5a1124d65b2a54b40badc0abcb563a5929644d8c2bcc083000a82800a82400a82200a82100aa51eae56568444449110cccc9d418e098ca250412cc315e4014499ee12a696606d6a1d32d71da69eca80418005414005412005411005410805528f2916eb502222488866664aa026e426d1282a807418b740544b096d2f58c52f16f18978cad74b314020c002a0a002a09002a08802a08402a9579a8467869222244441111333021b35136742042109a34005ab78c65a9ac68975b8abc7696b85c87a2125a6c94679711111444222233385bb790108355c061132424cb342bac8ba975c6578ab99768a4a76276ba93ac10600150500150480150440150420154db343bc491112220888999810a990aa3b014a0d3018581a2b543dce55bca442b55ab4cd9d43cb083000a82800a82400a82200a82100aa59119d646444452148888ccc20915c98dd8442c8104d4028d161a6e9ea631d662eb1a24d169e660490600150500150480150440150420154100f18b199ba3d4c408888993212219502833acbc490d65a01883c3899adcd3611352ce25d6145b35a42c5cd1083000a82800a82400a82200a82100aa5291d662a0cccc55448885100ca59c986628c14ad01168114549ae5e2ce1da5a26ac6a11ded6a6041800541400541200541100541080552ce8d0aeb044448882222666042f0426aec05483480612087718cb34f4cb78f13168d26cab3913022105289488414c25d99ce6b2ac444451110ccc88a562ed6c04149da418c49104da08eeeb2561eaf196b1a1e32d652a14de2a70ab8418005414005412005411005410805308042308035728aed2d3022222888666444024a4e6caec220686a04d41295368f0b5370739509770cb04f34d2c2490807825241800541400541200541100541080550403c62af52f0d36d4444448888222666046a6228cf2416843506800a95712cb8f18ceb356b17378ed26d7914420c002a0a002a09002a08802a08402a987816ab67444411110003332455300567624b140723292315c7869ba94ca78ac19b98789a3b69810600150500150480150440150420154c4acb43b2ba2221999911088820c0911d3b0219a1030b0064cde3d42b432cbe5d5e52d5cc2e5bcd083000a82800a82400a82200a82100a61003660803ce55dd92625844445110888ccc04d4c8915d8442d09e8e40292add721a6611aad71e2e1d60ea6da6041800541400541200541100541080530403730402173316888cece6666772844422200aa24542f1260e0566294c697952cb0f2ad0f974b93095174c933424840081299ed9662b28444451110ccc88a616ed9404215de41904c904ec890eeb26e99631e32569ed962b252a249f18eb84180054140054120054110054108055330d12ece888866664442220624352a6ec08e644082a0092b97512cf2cb0f9750c8b64b1596d2c20c002a0a002a09002a08802a08402984003182003399756749b1111144433322201352736576012a430824004b5a86b9c7a47b8998b5a6b8658c2a9608600188480188500188420188440194a484413a2522104ea110502108501942100541800541400541200541100541080548809d48409d48109d48089d44809e44089e44409e44209e4280a0f2a1000aa0400aa0200aa0100a91000a90800a90200a90100a89000a88800a88400a88100a85000a84800a84400be669894a15459800d0c85581d0249e960c9a6dce966105aa1ee491ac572c611d449ab222842409f42209f44209d4220a04210a05308413a84414884214884800a84400a84200a83000a82800a82400a82200a82100a90813a90213a90113a84213fe5156191c4d88c8a1e2180810c846418aa15816d60c61ed5e50d09e254d329e71e69928ec65a504210a01292484213e2524084f09a967b58659c3333222211114448b59ba8020874560623821134b413b7c8b9a5c76ac7893529a95bca179ca64b0108401506001505001504801504401504201512028d20427a0aaa9a40ccbb13991a2220a83811b8c30523c9a52d8a4c1adc1954abc359354890dab54dc50b4b084200a83000a82800a82400a82200a82100a89014488813d0511889e64ce4ccc5544888580211585ea008c148d2588e90c6e25f159f122af16c51e26c5b29e6042100541800541400541200541100541080544809f44409f82ccc8f1152aaa6a2c628e84400464822e130b2c94d04eb0ac36e94793472b6ef5666978c37135303925c2bbb99998888a221112ddc3dcc248034512ae0339889a3a953d922cc5a54d4361d648c25e34bb155e560924210054180054140054120054110054108054880a14808a14810a1936c2f2b2f486666444488822050b02906ce0645682020608714d6b8f2b4cf2ceb42a92d6f4d3930210802a0c002a0a002a09002a08802a08402a40450a4081cc1446787a311114443332201952639856701a434020a034897a6b51b6a25797538ab267988e221eda69e0a6849048c491491dc71c016518e94da0a800e296e1e708571e4d92f2a532ed86051f18e80c63c77ab9222233344411185bab9802085145a6062213438174b7c89bc57a652b99a63a8b9647591a01244209d1292483000a82800a82400a82200a82100a91013a90813a90113b058aac9e15e4cccc888844451100c6119441c8d08c6e410299416a71dae2f2619e1cb1669ef25a916e8041800541400541200541100541080548409d48089d73088d33466666cc244428aa0e44b022b12860c4694ac01468f51736e9270f72d434f6832af6d2c20c002a0a002a09002a08802a08402a2404fa2044f24044ec19687a978222244411113330216354126782041a873a003b5ba7c986a5b88c6497b569953abc9611082784d5c532cdc91112220888999c5cdac803a1c2ab03091a09261895d644bd5ae353cb414e35ba3e50ac39d202d428d4888882222444666aaaab66920e506f2500ca96384a060aa2124f74cf496d10c359359176e72d5504655ab5ab999988889112224dadbd4ae48084212b3831988a163211dc64dbd2c635644b9adcd43d13cb5d25614d5292ae444422226aa68870f3310861977158ce0c25026a2080534072f496ad16d2e4f86d23698b4b0950003 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 9 0 s0 := by
  have h10 : Valid 9 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 9 0)
  have h9 : Valid 9 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 9 0))
  clear h10
  have h8 : Valid 9 0 s8 := checked (dict := table) (targets := []) dictProof t8 s8 (by decide +kernel) (knownNil 9 0)
  have h7 : Valid 9 0 s7 := checked (dict := table) (targets := [s8,s9]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownCons h9 (knownNil 9 0)))
  clear h8 h9
  have h6 : Valid 9 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 9 0)
  have h5 : Valid 9 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 9 0)
  have h4 : Valid 9 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 9 0))
  clear h5
  have h3 : Valid 9 0 s3 := checked (dict := table) (targets := [s4,s6]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownCons h6 (knownNil 9 0)))
  clear h4 h6
  have h2 : Valid 9 0 s2 := checked (dict := table) (targets := [s3,s7]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownCons h7 (knownNil 9 0)))
  clear h3 h7
  have h1 : Valid 9 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 9 0))
  clear h2
  have h0 : Valid 9 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 9 0))
  clear h1
  exact h0
end SupportCertW13_H44H33b1n

open SupportCertW13_H44H33b1n in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H33b1n : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H44H33b1n.solveLeaf _ initialCheck_H44H33b1n SupportCertW13_H44H33b1n.v0 L hsize hlin hL3 hhas
