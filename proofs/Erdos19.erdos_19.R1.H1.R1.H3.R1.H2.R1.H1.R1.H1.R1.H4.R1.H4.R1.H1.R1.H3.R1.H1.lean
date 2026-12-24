import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1` (`n = 13`, 1x5 + >=3x4-hit star5).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H131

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

end E19MaskW13_H44H131

namespace SupportCertW13_H44H131
open E19MaskW13_H44H131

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 802 then 38 else if m == 3108 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 802 || a == 3108 || decide (rank a < rank 3108)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 802) (hne : a ≠ 3108) :
    rank a < rank 3108 := by
  have h := maxRank3_bool
  simp only [maxRank3OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with (((h0 | h1) | h2) | h3) | hlt
  · exact (hne0 h0).elim
  · exact (hne1 h1).elim
  · exact (hne2 h2).elim
  · exact (hne h3).elim
  · exact hlt

def startOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [3108, 802, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 3108) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 4 a != 0 || a == 31 || a == 225 || a == 802 || a == 3108 ||
        (strip 3 a != 0 && ((a &&& 31) == 0 || (a &&& 225) == 0 || (a &&& 802) == 0 || (a &&& 3) != 0)) ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 802 a) || !(compatible 3108 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 802 p) || !(compatible 3108 p) || edges.testBit p))

set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 4 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 4 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L,
      b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ b₄.card = 4 ∧
      b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
      (∀ b ∈ L, b ≠ b₁ → b.card ≤ 4) ∧
      (∀ b ∈ L, b.card = 4 → (b₁ ∩ b).Nonempty) ∧
      (∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) ∧
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.card = 4 → b.card = 4 → Disjoint b₁ (a ∩ b)) ∧
      (b₂ ∩ b₃ ∩ b₄).Nonempty) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂4, hb₃4, hb₄4,
    hb23, hb24, hb34, hother4, hhit5, hall4hit, hno_sh0, hstar⟩ := hhas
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
    by_cases hEq : A = b₁
    · simpa [label, count_encode, hEq, hb₁5]
    · have := hother4 A (mem_filter.mp hA).1 hEq
      have : count (label e A) = A.card := by simp [label, count_encode]
      omega
  -- Extract u2 = b1 ∩ b2, u3 = b1 ∩ b3, u4 = b1 ∩ b4, w = b2 ∩ b3 ∩ b4!
  obtain ⟨u2, hu2⟩ := hhit5 b₂ hb₂L hb₂4
  obtain ⟨u3, hu3⟩ := hhit5 b₃ hb₃L hb₃4
  obtain ⟨u4, hu4⟩ := hhit5 b₄ hb₄L hb₄4
  obtain ⟨w, hw⟩ := hstar
  have hu2_1 : u2 ∈ b₁ := (mem_inter.mp hu2).1; have hu2_2 : u2 ∈ b₂ := (mem_inter.mp hu2).2
  have hu3_1 : u3 ∈ b₁ := (mem_inter.mp hu3).1; have hu3_3 : u3 ∈ b₃ := (mem_inter.mp hu3).2
  have hu4_1 : u4 ∈ b₁ := (mem_inter.mp hu4).1; have hu4_4 : u4 ∈ b₄ := (mem_inter.mp hu4).2
  have hw2 : w ∈ b₂ := (mem_inter.mp (mem_inter.mp hw).1).1
  have hw3 : w ∈ b₃ := (mem_inter.mp (mem_inter.mp hw).1).2
  have hw4 : w ∈ b₄ := (mem_inter.mp hw).2
  have hw_not1 : w ∉ b₁ := fun h => disjoint_left.mp (hno_sh0 b₂ hb₂L b₃ hb₃L hb23 hb₂4 hb₃4) h (mem_inter.mpr ⟨hw2, hw3⟩)
  have hu23 : u2 ≠ u3 := fun h => disjoint_left.mp (hno_sh0 b₂ hb₂L b₃ hb₃L hb23 hb₂4 hb₃4) hu2_1 (mem_inter.mpr ⟨hu2_2, h ▸ hu3_3⟩)
  have hu24 : u2 ≠ u4 := fun h => disjoint_left.mp (hno_sh0 b₂ hb₂L b₄ hb₄L hb24 hb₂4 hb₄4) hu2_1 (mem_inter.mpr ⟨hu2_2, h ▸ hu4_4⟩)
  have hu34 : u3 ≠ u4 := fun h => disjoint_left.mp (hno_sh0 b₃ hb₃L b₄ hb₄L hb34 hb₃4 hb₄4) hu3_1 (mem_inter.mpr ⟨hu3_3, h ▸ hu4_4⟩)
  have hinter1 : ∀ {A B : Block} {z : Fin 13}, A ∈ L → B ∈ L → A ≠ B → z ∈ A → z ∈ B → A ∩ B = {z} := by
    intro A B z hA hB hne hzA hzB
    have hle := lin A hA B hB hne
    have h1 : (A ∩ B).card = 1 := by have := card_pos.mpr ⟨z, mem_inter.mpr ⟨hzA, hzB⟩⟩; omega
    obtain ⟨y, hy⟩ := card_eq_one.mp h1
    have : z = y := mem_singleton.mp (hy ▸ mem_inter.mpr ⟨hzA, hzB⟩)
    rw [hy, this]
  have hb12 := hinter1 hb₁L hb₂L (fun h => by rw [h] at hb₁5; omega) hu2_1 hu2_2
  have hb13 := hinter1 hb₁L hb₃L (fun h => by rw [h] at hb₁5; omega) hu3_1 hu3_3
  have hb14 := hinter1 hb₁L hb₄L (fun h => by rw [h] at hb₁5; omega) hu4_1 hu4_4
  have hb23_eq := hinter1 hb₂L hb₃L hb23 hw2 hw3
  have hb24_eq := hinter1 hb₂L hb₄L hb24 hw2 hw4
  have hb34_eq := hinter1 hb₃L hb₄L hb34 hw3 hw4
  let partOf : Fin 13 → Fin 9 := fun x =>
    if x = u2 then 0 else if x = u3 then 1 else if x = u4 then 2
    else if x ∈ b₁ then 3 else if x = w then 4
    else if x ∈ b₂ then 5 else if x ∈ b₃ then 6 else if x ∈ b₄ then 7 else 8
  let S : Fin 9 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 9 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩} | 1 => {⟨1, by decide⟩} | 2 => {⟨2, by decide⟩}
    | 3 => univ.filter (fun j : Fin 13 => 3 ≤ j.val ∧ j.val < 5)
    | 4 => {⟨5, by decide⟩}
    | 5 => univ.filter (fun j : Fin 13 => 6 ≤ j.val ∧ j.val < 8)
    | 6 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 10)
    | 7 => univ.filter (fun j : Fin 13 => 10 ≤ j.val ∧ j.val < 12)
    | _ => {⟨12, by decide⟩}
  have hS_pw : ((univ : Finset (Fin 9)) : Set (Fin 9)).PairwiseDisjoint S := by
    intro i _ j _ hne; refine disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 9)) : Set (Fin 9)).PairwiseDisjoint T := by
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
  have hS2 : S 2 = {u4} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    split_ifs with h1 h2 h3
    · rw [h1]; simp [hu24]
    · rw [h2]; simp [hu34]
    · simp [h3]
    all_goals simp [h3]
  have hS3 : S 3 = b₁ \ {u2, u3, u4} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    split_ifs with h1 h2 h3 h4
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h1, h2, h3, h4]
    all_goals simp [h4]
  have hS4 : S 4 = {w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    split_ifs with h1 h2 h3 h4 h5
    · rw [h1]; simp only [Fin.reduceEq, false_iff]; intro h; exact hw_not1 (h ▸ hu2_1)
    · rw [h2]; simp only [Fin.reduceEq, false_iff]; intro h; exact hw_not1 (h ▸ hu3_1)
    · rw [h3]; simp only [Fin.reduceEq, false_iff]; intro h; exact hw_not1 (h ▸ hu4_1)
    · simp only [Fin.reduceEq, false_iff]; intro h; exact hw_not1 (h ▸ h4)
    · simp [h5]
    all_goals simp [h5]
  have hS5 : S 5 = b₂ \ {u2, w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    split_ifs with h1 h2 h3 h4 h5 h6
    · simp [h1]
    · rw [h2]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx2, _⟩; have : u3 ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨hu3_1, hx2⟩; rw [hb12, mem_singleton] at this; exact hu23 this.symm
    · rw [h3]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx2, _⟩; have : u4 ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨hu4_1, hx2⟩; rw [hb12, mem_singleton] at this; exact hu24 this.symm
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx2, _⟩; have : x ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨h4, hx2⟩; rw [hb12, mem_singleton] at this; exact h1 this
    · simp [h5]
    · simp [h6, h1, h5]
    · simp [h6]
    · simp [h6]
    · simp [h6]
  have hS6 : S 6 = b₃ \ {u3, w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · rw [h1]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx3, _⟩; have : u2 ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨hu2_1, hx3⟩; rw [hb13, mem_singleton] at this; exact hu23 this
    · simp [h2]
    · rw [h3]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx3, _⟩; have : u4 ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨hu4_1, hx3⟩; rw [hb13, mem_singleton] at this; exact hu34 this.symm
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx3, _⟩; have : x ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨h4, hx3⟩; rw [hb13, mem_singleton] at this; exact h2 this
    · simp [h5]
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx3, _⟩; have : x ∈ b₂ ∩ b₃ := mem_inter.mpr ⟨h6, hx3⟩; rw [hb23_eq, mem_singleton] at this; exact h5 this
    · simp [h7, h2, h5]
    · simp [h7]
    · simp [h7]
  have hS7 : S 7 = b₄ \ {u4, w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · rw [h1]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx4, _⟩; have : u2 ∈ b₁ ∩ b₄ := mem_inter.mpr ⟨hu2_1, hx4⟩; rw [hb14, mem_singleton] at this; exact hu24 this
    · rw [h2]; simp only [Fin.reduceEq, false_iff]; rintro ⟨hx4, _⟩; have : u3 ∈ b₁ ∩ b₄ := mem_inter.mpr ⟨hu3_1, hx4⟩; rw [hb14, mem_singleton] at this; exact hu34 this
    · simp [h3]
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx4, _⟩; have : x ∈ b₁ ∩ b₄ := mem_inter.mpr ⟨h4, hx4⟩; rw [hb14, mem_singleton] at this; exact h3 this
    · simp [h5]
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx4, _⟩; have : x ∈ b₂ ∩ b₄ := mem_inter.mpr ⟨h6, hx4⟩; rw [hb24_eq, mem_singleton] at this; exact h5 this
    · simp only [Fin.reduceEq, false_iff]; rintro ⟨hx4, _⟩; have : x ∈ b₃ ∩ b₄ := mem_inter.mpr ⟨h7, hx4⟩; rw [hb34_eq, mem_singleton] at this; exact h5 this
    · simp [h8, h3, h5]
    · simp [h8]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 1 := by rw [hS1, card_singleton]
  have hc2 : (S 2).card = 1 := by rw [hS2, card_singleton]
  have hc3 : (S 3).card = 2 := by
    rw [hS3, card_sdiff_of_subset (insert_subset hu2_1 (insert_subset hu3_1 (singleton_subset_iff.mpr hu4_1))),
      hb₁5, card_insert_of_notMem (by simp [hu23, hu24]), card_pair hu34]
  have hc4 : (S 4).card = 1 := by rw [hS4, card_singleton]
  have hc5 : (S 5).card = 2 := by
    have hne : u2 ≠ w := fun h => hw_not1 (h ▸ hu2_1)
    rw [hS5, card_sdiff_of_subset (insert_subset hu2_2 (singleton_subset_iff.mpr hw2)), hb₂4, card_pair hne]
  have hc6 : (S 6).card = 2 := by
    have hne : u3 ≠ w := fun h => hw_not1 (h ▸ hu3_1)
    rw [hS6, card_sdiff_of_subset (insert_subset hu3_3 (singleton_subset_iff.mpr hw3)), hb₃4, card_pair hne]
  have hc7 : (S 7).card = 2 := by
    have hne : u4 ≠ w := fun h => hw_not1 (h ▸ hu4_1)
    rw [hS7, card_sdiff_of_subset (insert_subset hu4_4 (singleton_subset_iff.mpr hw4)), hb₄4, card_pair hne]
  have hc8 : (S 8).card = 1 := by
    have hsum : ∑ i : Fin 9, (S i).card = 13 := by
      rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    have h9 : ∑ i : Fin 9, (S i).card =
        (S 0).card + ((S 1).card + ((S 2).card + ((S 3).card + ((S 4).card +
        ((S 5).card + ((S 6).card + ((S 7).card + (S 8).card))))))) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_one]; rfl
    omega
  have hcard : ∀ i : Fin 9, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
    · exact hc6.trans (by decide)
    · exact hc7.trans (by decide)
    · exact hc8.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb1_S : b₁ = S 0 ∪ S 1 ∪ S 2 ∪ S 3 := by
    rw [hS0, hS1, hS2, hS3]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u2; exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : x = u3; exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : x = u4; exact Or.inl (Or.inr h3)
      exact Or.inr ⟨hx, by simp [h1, h2, h3]⟩
    · rintro (((rfl | rfl) | rfl) | ⟨hx, _⟩); exact hu2_1; exact hu3_1; exact hu4_1; exact hx
  have hb2_S : b₂ = S 0 ∪ S 4 ∪ S 5 := by
    rw [hS0, hS4, hS5]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u2; exact Or.inl (Or.inl h1)
      by_cases h2 : x = w; exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hx, by simp [h1, h2]⟩
    · rintro ((rfl | rfl) | ⟨hx, _⟩); exact hu2_2; exact hw2; exact hx
  have hb3_S : b₃ = S 1 ∪ S 4 ∪ S 6 := by
    rw [hS1, hS4, hS6]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u3; exact Or.inl (Or.inl h1)
      by_cases h2 : x = w; exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hx, by simp [h1, h2]⟩
    · rintro ((rfl | rfl) | ⟨hx, _⟩); exact hu3_3; exact hw3; exact hx
  have hb4_S : b₄ = S 2 ∪ S 4 ∪ S 7 := by
    rw [hS2, hS4, hS7]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u4; exact Or.inl (Or.inl h1)
      by_cases h2 : x = w; exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hx, by simp [h1, h2]⟩
    · rintro ((rfl | rfl) | ⟨hx, _⟩); exact hu4_4; exact hw4; exact hx
  have hf0 : label g b₁ = 31 := by
    change encode (b₁.map g.toEmbedding) = 31
    rw [hb1_S, map_union, map_union, map_union, hg 0, hg 1, hg 2, hg 3]; decide
  have hf1 : label g b₂ = 225 := by
    change encode (b₂.map g.toEmbedding) = 225
    rw [hb2_S, map_union, map_union, hg 0, hg 4, hg 5]; decide
  have hf2 : label g b₃ = 802 := by
    change encode (b₃.map g.toEmbedding) = 802
    rw [hb3_S, map_union, map_union, hg 1, hg 4, hg 6]; decide
  have hf3 : label g b₄ = 3108 := by
    change encode (b₄.map g.toEmbedding) = 3108
    rw [hb4_S, map_union, map_union, hg 2, hg 4, hg 7]; decide

  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 802 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨802, mem_image.mpr ⟨b₃, mem_filter.mpr ⟨hb₃L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 3108 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨3108, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf3⟩, rfl⟩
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
  have hm3 : 3108 ∈ big := by
    have hr : rank 3108 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h3_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      · by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        · by_cases h2 : a = 802
          · exact hr'not (h2 ▸ h2_in)
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    · by_cases h1 : a = 225
      · subst h1; exfalso; revert har; decide
      · by_cases h2 : a = 802
        · subst h2; exfalso; revert har; decide
        · by_cases h3 : a = 3108
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
  obtain ⟨B0, hB0J, hB0_eq⟩ := mem_image.mp hm0
  obtain ⟨B1, hB1J, hB1_eq⟩ := mem_image.mp hm1
  obtain ⟨B2, hB2J, hB2_eq⟩ := mem_image.mp hm2
  have hB0_is_b1 : B0 = b₁ := by
    have h5 : B0.card = 5 := by
      have hc : count 31 = 5 := by decide
      have := congrArg count hB0_eq; simpa [label, count_encode, hc] using this
    by_contra hne; have := hother4 B0 (mem_filter.mp hB0J).1 hne; omega
  have hB1_4 : B1.card = 4 := by
    have hc : count 225 = 4 := by decide
    have := congrArg count hB1_eq; simpa [label, count_encode, hc] using this
  have hB2_4 : B2.card = 4 := by
    have hc : count 802 = 4 := by decide
    have := congrArg count hB2_eq; simpa [label, count_encode, hc] using this
  have hother_big : ∀ a ∈ big, a ≠ 31 → a ≠ 225 → a ≠ 802 → count a ≤ 4 ∧
      (count a = 4 → (a &&& 31) ≠ 0 ∧ (a &&& 225) ≠ 0 ∧ (a &&& 802) ≠ 0 ∧ (a &&& 3) = 0) := by
    intro a ha hne0 hne1 hne2
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    have hAne0 : A ≠ b₁ := fun h => hne0 (h ▸ hB0_is_b1 ▸ hB0_eq)
    have hAne1 : A ≠ B1 := fun h => hne1 (h ▸ hB1_eq)
    have hAne2 : A ≠ B2 := fun h => hne2 (h ▸ hB2_eq)
    have hA4 : A.card ≤ 4 := hother4 A (mem_filter.mp hAJ).1 hAne0
    refine ⟨by simpa [label, count_encode] using hA4, fun hc4 => ?_⟩
    have hAeq4 : A.card = 4 := by simpa [label, count_encode] using hc4
    have hhit_m : ∀ (C : Block) (m : Nat), label e C = m → (A ∩ C).Nonempty → (label e A &&& m) ≠ 0 := by
      intro C m hCm hneC
      have hnz : (encode (A.map e.toEmbedding) &&& encode (C.map e.toEmbedding)) ≠ 0 := by
        apply (inter_nonzero_iff _ _).mpr; rw [← map_inter]; exact hneC.map
      have hCm' : encode (C.map e.toEmbedding) = m := hCm
      rw [hCm'] at hnz; exact hnz
    have hdisj_3 : (label e A &&& 3) = 0 := by
      have h0not : (⟨0, by decide⟩ : Fin 13) ∉ A.map e.toEmbedding := by
        intro h0A
        have h0_31 : (⟨0, by decide⟩ : Fin 13) ∈ B0.map e.toEmbedding :=
          (testBit_encode (B0.map e.toEmbedding) ⟨0, by decide⟩).mp (by change (label e B0).testBit 0 = true; rw [hB0_eq]; decide)
        have h0_225 : (⟨0, by decide⟩ : Fin 13) ∈ B1.map e.toEmbedding :=
          (testBit_encode (B1.map e.toEmbedding) ⟨0, by decide⟩).mp (by change (label e B1).testBit 0 = true; rw [hB1_eq]; decide)
        have hd := hno_sh0 A (mem_filter.mp hAJ).1 B1 (mem_filter.mp hB1J).1 hAne1 hAeq4 hB1_4
        obtain ⟨x, hxA, hxe⟩ := mem_map.mp h0A
        have hx0 : x ∈ B0 := by
          obtain ⟨y, hy, hye⟩ := mem_map.mp h0_31
          exact (e.injective (hye.trans hxe.symm)) ▸ hy
        have hx1 : x ∈ B1 := by
          obtain ⟨y, hy, hye⟩ := mem_map.mp h0_225
          exact (e.injective (hye.trans hxe.symm)) ▸ hy
        exact disjoint_left.mp hd (hB0_is_b1 ▸ hx0) (mem_inter.mpr ⟨hxA, hx1⟩)
      have h1not : (⟨1, by decide⟩ : Fin 13) ∉ A.map e.toEmbedding := by
        intro h1A
        have h1_31 : (⟨1, by decide⟩ : Fin 13) ∈ B0.map e.toEmbedding :=
          (testBit_encode (B0.map e.toEmbedding) ⟨1, by decide⟩).mp (by change (label e B0).testBit 1 = true; rw [hB0_eq]; decide)
        have h1_802 : (⟨1, by decide⟩ : Fin 13) ∈ B2.map e.toEmbedding :=
          (testBit_encode (B2.map e.toEmbedding) ⟨1, by decide⟩).mp (by change (label e B2).testBit 1 = true; rw [hB2_eq]; decide)
        have hd := hno_sh0 A (mem_filter.mp hAJ).1 B2 (mem_filter.mp hB2J).1 hAne2 hAeq4 hB2_4
        obtain ⟨x, hxA, hxe⟩ := mem_map.mp h1A
        have hx0 : x ∈ B0 := by
          obtain ⟨y, hy, hye⟩ := mem_map.mp h1_31
          exact (e.injective (hye.trans hxe.symm)) ▸ hy
        have hx2 : x ∈ B2 := by
          obtain ⟨y, hy, hye⟩ := mem_map.mp h1_802
          exact (e.injective (hye.trans hxe.symm)) ▸ hy
        exact disjoint_left.mp hd (hB0_is_b1 ▸ hx0) (mem_inter.mpr ⟨hxA, hx2⟩)
      have htb0 : (label e A).testBit 0 = false :=
        Bool.eq_false_iff.mpr fun ht => h0not ((testBit_encode (A.map e.toEmbedding) ⟨0, by decide⟩).mp ht)
      have htb1 : (label e A).testBit 1 = false :=
        Bool.eq_false_iff.mpr fun ht => h1not ((testBit_encode (A.map e.toEmbedding) ⟨1, by decide⟩).mp ht)
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      match i with
      | 0 => simp [htb0]
      | 1 => simp [htb1]
      | k + 2 => have : (3 : Nat).testBit (k + 2) = false := by
                   rw [Nat.testBit_eq_false_of_lt]; have : 3 < 2 ^ 2 := by decide
                   exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
                 simp [this]
    exact ⟨hhit_m b₁ 31 (hB0_is_b1 ▸ hB0_eq) (by rw [inter_comm]; exact hhit5 A (mem_filter.mp hAJ).1 hAeq4),
           hhit_m B1 225 hB1_eq (hall4hit A (mem_filter.mp hAJ).1 B1 (mem_filter.mp hB1J).1 hAeq4 hB1_4),
           hhit_m B2 802 hB2_eq (hall4hit A (mem_filter.mp hAJ).1 B2 (mem_filter.mp hB2J).1 hAeq4 hB2_4),
           hdisj_3⟩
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
    by_cases h0 : a = 31
    · exact Or.inl (by rw [hfix]; simp [h0])
    · by_cases h1 : a = 225
      · exact Or.inl (by rw [hfix]; simp [h1])
      · by_cases h2 : a = 802
        · exact Or.inl (by rw [hfix]; simp [h2])
        · by_cases h3 : a = 3108
          · exact Or.inl (by rw [hfix]; simp [h3])
          · refine Or.inr ?_
            obtain ⟨ha_lt, ha3, _⟩ := hbig_bnd a ha
            obtain ⟨ha4, ha_hits⟩ := hother_big a ha h0 h1 h2
            have hc0 : compatible 31 a = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 225 a = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 802 a = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 3108 a = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover a ha_lt
            simp only [ne_eq, strip_zero] at h
            rcases h with ((((((((((h | h) | h) | h) | h) | h) | ⟨hgt3, hzero⟩) | h) | h) | h) | h) | h
            · omega
            · exact (h ha4).elim
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
            · obtain ⟨hz1, hz2, hz3, hz4⟩ := ha_hits (by omega)
              rcases hzero with ((hz | hz) | hz) | hz
              · exact (hz1 hz).elim
              · exact (hz2 hz).elim
              · exact (hz3 hz).elim
              · exact (hz hz4).elim
            · rw [hc0] at h; exact Bool.noConfusion h
            · rw [hc1] at h; exact Bool.noConfusion h
            · rw [hc2] at h; exact Bool.noConfusion h
            · rw [hc3] at h; exact Bool.noConfusion h
            · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc0 : compatible 31 (label e A) = true := M.bs _ hm0 _ ha
    have hc1 : compatible 225 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 802 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 3108 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 802 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 3108 (encode (A.map e.toEmbedding)) = true at hc3
    rw [hij'] at hc0 hc1 hc2 hc3
    rcases hp with (((h | h) | h) | h) | h
    · rw [hc0] at h; exact Bool.noConfusion h
    · rw [hc1] at h; exact Bool.noConfusion h
    · rw [hc2] at h; exact Bool.noConfusion h
    · rw [hc3] at h; exact Bool.noConfusion h
    · change encode _ ∈ s.pairs; rw [hij']; exact h
  have hfixed_in : ∀ a ∈ s.fixed, a ∈ M.big := by
    rw [hfix]; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hm3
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

end SupportCertW13_H44H131

namespace SupportCertW13_H44H131
open SupportCertW13_H44H131.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xc98ba67543120c98ba67543120cba8976543210cba8976543210c9876ba543102c76ba98543021c76ba98543021c9876ba543102c98ba76543120c98ba76543120cba9867543210cba9867543210cb9a856721340cb9a856712430ab9c8576214309bca865721430cba8967543210cba8967543210cab7698543201cab7698543201cab9876543210cab9876543210cba7698543201cba7698543201bc67a95840231bc8759a641203ac89b75631240b8c9a75614230ab9c8576413209bca865742130cba9876534210cba9876534210,0xcba7698534201cba7698534201c9876ba534102c76ba98534021]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s7 : State := ⟨[4162,3108,802,225,31],(readVec13 [0x12409103201880c20540290144d006403101810c046006c01500a4050428114019404842411204900c6022211088824406121088,0x50828214029804a0244121090144822211048504241a00c806103041804b005402881420a0249024412088a04481480a20508250,0x1500a40]),(selectMasks 0x37efbd03fffd3c320f80 initialPairs)⟩
private def t7 := readTree 536 0x5088000252510800025441006c60007482000442007441007440407315408000252b00005a80005a40005c04000a04005a00805a8000e7290520000948510000310038308038490000290038288038310001ca2240001231711326c8aca442d272eb4aa888264015091392a4a82e4d422c79740f12c6e15786b168f70e8417402019ab33b2ba23c330222a81908911b9b5b24a2c005c843c8d165acd40ba49dac5d52be0c8018401c15001c14801c14401c84c04cd99aa0a4804894ea60d44125e9d590c89902a56542cf08c62dd472da2a631853222e9c6581240000a400e0a200e3200492a4ab090e6f0d119728b2ac62e04622d40a110b770aef578984c346924938346cf52c587692f40246666088595248335679726714418a032145ca063189b5640b0869271bac48a279b593ca3c827b54a002880384898199413dc890113bd554808234ac29b1a19563ca50d239094032c983db463c0db65c62849083100004a1240001290a200009077275b94a553305968726a4445602319883a7c047b540135446a29bc18726198ab2b3cb616a8c9c22580cd892a0111555599c80c845054ded28d6419e014209e472ad1ca5a98e12689a2ae30078599992667466360834555820321154b7ca6690865a0290378b12a4a43871cb93972541b940e5c0a204cc8a1c0d70488c542591c51a4262a310c9432a148e9c5ac69659cedd6e0ad9d240563664749a8543448a66225517032159127064670a06582189483b7ac3c97b54829b81ba959429000170100028100168020150a482900004a4188000253aa8abd44db9a31d020d5aacbdb31100994304ad613ab030152e41a0dcd51b8cc5a0c2e22649dc61500b328a0448a6ac610d58ee8a22046232ee52048ae2c17006d91748f66ad5188d97052a874324022123cb4d43833ccbc198a8b28118c921c24e5d4039b002cb8d3458ad15c22c1d5a63b2d0ca0004c938b30b066f44eed369422aca0462208f00f3506274b0b38854cf68b0c53785394b677883342292ab4bb1b4a313329bd08a3bad01188c2582b3cb00d063b24d15a9c155c1bac945c3d9e4d0cc00054ac570c6c8976ed70712a228ecb2046221530170ed0328b89452f8a77944d670e498e946b5233c284bdd244b85c2aba395b34c622a29d50091ab0ad9938285a505c8c1d1213c98a6443e4b6542365450180800140800b40100a6564000709482900004a428800018801c18401c24800014801c14401c188000e5112000094434400367565226686545503211780469055b12ca85a39c487b3681ba9745a2b93c27a9c9214199140cd09549ea180c84411cdaecd945c269a8a5e116ca6069d3259e0e550ab2100c200e0a800e0a400e0a200e42202227550ae404662b0b24092d94f28261430c720c4cea49367648b14316748eab70e518092000052007051007190000024354372255437a8b649a1869c2c17050517a26173b4c8a937534b869c62a805463c994000002daaeee505114a848859921e4ca0d4c1021ec926e051d458e8a459d69db255029a89465090986bb369154a778759c1624425a70312908c30743c54aab576432581c216897cb5b67ac164a29c120a40001328f4b052cc0e6b33135022c888aec0642e817413234d682a714f8a573706e4b8506d86d6384a934229aab3b131b32b908a3bad01908c4a02b3b08053b2449ad951bdd142c9d45a495640c5080aaa50c4e066f0cd08828c2f206432a6b0a6cc80f601650c2f5350439296535758352e920500402894964000709492483200383100383080382a00382900382880398a222208b332aabbb563c2cae4189183154a080a1ac33bd5e0dc61481d485d462295c95ce1bc54c018801c18401c15001c14801c14401ca550d129d95488025d55ac0c85cd02d021d65484a1a90624ed6ea605970de651899e06200c200e0a800e0a400e0a200e42ac6c8e6eaa4501114caee82064226812d10f6caf85412b4782d2972f149584b13448b631c05400705200705100719000004155122143a7122264ab937699b8320805252634a53a41579b8c897a611cb7048614a94009710620447006052d10002acd4a58cd9e9c842088501596d2560daaea4d14669e25e15e92e5864444617366a087801a346225799b0132295b14847a8602906c058b713acca78698535c4395b29a1021a23cadb334d039b22425128ab8a0190acb142302c5b503d63a64918c5d6099439d4c5e0dacd4e0888886aec5200cd0af24aa2e0642a6c31280e084d2b34e147036e53950a8757903570b18234c29454c005ab20c3b21a23331aaa3b8091a90638659322dd33a44bd89e2c0d49d8d5e10cd1e42cd1095bcb292a44a82ab0120b899c3a233340109b40632cade1b5821a5d0b9244c93dd60c54e63d18cd24f14cc8b22a068cef2d24aa4f100624a2090c672ecb1500e8324b59672f12f42cf48d168518343b9d50ca02231abb5aaab3110189388253a5d4b29281248dc1be521c5ce1d8e5415c4ac808d0cb214aa422aae9096f49086eec6d33220470ce0c22092ae8c58f2a0717599075699564b7387453948441006c8200044200744100744040729540800025580002e02000502002d00402a1482900004a06636cb47b498c094345555266a7785110321412ba6475960c9100cba732899473a82b3c65b58a8acb9a6018de9a5ca11a29554111099a5e840c84552ce4d6901a97001da60caf321c66ca9a1d2e49e2c660592248a836856a66bb4743555790231194720260b345b095c8a76139ac817b482ba69a3ac4196109200009a05a58462478480434737255661860321105b975497758c60538a1c29b243b197c46b3bc86c9a9a196e5e911219d0cd0895d980c858144a0ec28d098292e5d706295e5a2ea5cd65f120620c04000a04005a00805329052000095b484022655578589a347699a611b0231410342a546051c8b7c9836a6897ba3c7248a92756bc79a201555a51d19d0e56061a6408c5c084d66d1602a5699c48e2d8a51e92958e9ac6d1e220032142160002158a17247aaa993579a360546802a3490721b58c6217546bc8c48b9170899028020144a1111103559ac30320368b775045222a7a1689442976135b675062a5b380495c847ab3381b9b1c02a7ca4195d20aa6600092665e298d94d5110084dd5861c02661a29502c8df208ee854a5c6ed50e851a5888200e88080e2294410068949580002d20002d04002d00402a149249248d4562d0a868cce2eef3648aaa70024614138a4e28c8b12d62e3707441387134965956aed86b5793c412cbb3b219b12002a2bab011889081d2cb85cbc1b452bb295d245c6223e1ca5635258c60052954e8aaa6cf5540b6a8890c046224d18a154a6a806f7212f64c3192630cef0964ec930328012b4223333a13383ba9a9a20118a289c3ada3d02a4c050154dc63990cc3495acd64db40c8072e1050266450e167824462a12c8e28d413118864a156a6a47482cf8af116ec2b3056cf52043a190d1911530ba14c4466519bc0a30382e2d48dc1964489e0cd33a582b5a2cb93b2d031902cc00ccc9112e660e448f30cf42b22a04628b4474c5136ec06f20036b18930294eea477578cb8832c24a222100929a9641daa6d950d18c5408c45e720a00aee91671c024d871d6ece99312e9cb0d1646600887776663546026355490231a14158287727650b0804a3985249a376a5491396b58602655d58e1d498099554c408c58510a5e6142a1428ec11c869a2cde596e6d1cd1aa21882650947773302657ab444a81902316154a37800bb74137c059a286bcb8695a2c9a84c5690008888514de4044449eced40011ca1a6830da0c845e62c0a5609165ab2d90e9c5d52dd32931426048ceca1366712c8058ac54ced102882c046282f870e01526c8b5160b2429596592eb4557178d72b13c2b3133a4c52a21243b19aab88118ab489d032605832c18b95cbe2a39454a41cdd0bc4ac6148000b41000b40100a65ec69d1110cd598296e2671c89a56e1b2804c88501d2e8e4818c29ac565e32a1eb151725a146ce5a0a88a08005a0080522920d900255ddc8a4f1d1aad0456215a19c0c844ca812429c70921dd254daaf2f1a69596e3322e15ec68870b8665927ab64454734455537460123390168564707564c92a138721b8aca8c2ba8524c9a9428020144c1442b92299b2525bbd446328a20b33bccc19018b884e438411d2395b4a20b2e55604adad659dcb329cdd4110401a2512558198f1d2589dd2a52222a919855d4d6408c4482329d91e2c29a1ace49c7165470d12166caea94ef2a088200d12a9000168020148928ba54b99c2a925c2b633d2e25b4ca2441098585608c5349a922a4915e4b83355e3c2e0b1c4823985d2140100a2541550111ddccd12559d91991c669408c44a025651dda421d589ac696286e710b0ee8a2d8ea25890400084400c84200c3292a04000129580002d20002e02000502002d00402a941480002506200009484900004a42880002511200009489100004a221a3bb9b2aa91034bb82ca281908e012a3bada840953421c48dd6331c524de594c9b435e54b000c6910d08ca44aaaeee0642c68f560b0052e2563212c717498274b8d394b17085951042222031b39413039b2aaa81908a22c4a302bc5cce05051389b45e5918d3ce2dd13cd4460acaca8066e4884090cccee06430ab246b26d48e036e0025891356f033755094788f17518012b3b32c219b13022222bac01188c0d1a5b3262059d0383c290d4dacc163c9de3cdacbd48088900004999989111088aa0b4638353b29842cb190149a13d09a38d80dab3c4d23a2c55cb645e23654ca1066ceeeee4aa53210acc0642268814e72eb2ac1012b650a8358522d14a8748c543081cb841440999143819a989130a84b20d23484c41a19285b39b95d20ae5d2cb0dbe2e416538ca085100004a22400012b2d4006c90ca449278eaaaa888064230f741580a4a82e4d298f72714cec7153797914c8563282ab2a019b92210243333b8190b2bac11ac9b52380d80096244d5bb0cdc449e23c5d430535016e544a2acc0cc2e35006922e8c4130ed152a7514a42c068ef672a362f8796a5100013b4424a99a49534babc3e220aa8118a10d8405429ac21cad354b95b0acbe5b2655d5e0a1b64d08cccc110b2a69044acf2e6ce288314046284af40c5136ac81810b26e29578366f31394570758a338520002e02000502002d00402a14148000252a054021d9110cd6c5d955661999ca89c04c9902542cd15a8d2b16a05cae72c709e62af16ea0b0e5a88866260553849624366815544102315807765498650ab46b98721ca129ba4a73c743ba9c8e3010002810016802014ca41480002506200009480948c0670cec4f12cd4eaa4834a300642a81668c6acb61512d4b22f0578e94257372d278316f9382a9ad82332451131c3bd63a8881908a824bac0658c92c3424b1e55dc21d3ce155b23948c7088888ef4b2e4a66c11134302aa064308ed6086701040b6b4c438b36314f9324d892556c3202b99a345413433322a90aa8bb8190a9d2481b5ab2805bb2410bdcd093c4dce561a15420c7061944d6c2290d210c2654e06488600b16ef38b382c062a8037314e86496cf525824d142097853050040289492492480489325506aacd510e088c74822ca04622a4f2912d6b420d6181452b66f956f072d9578e70ae3383123b93c1aa9dab832b222b30118c210c823bb52a30055b592c50cbde4a4c654e2c1d0c6084cb4e4ca6886ceee0112ac8220462a851360ee188c356820c5590b36d3714b31962a75320329123bbb319803a345b0cc0a8118a12a85103c3b1c9b2db0cd3c240d24ddc55159dca0c7036acd655326830b0ed2c8cae1542460a96112d19273436f422e6ca5008858b8f2e481468b242a92a8221b342013c34420a4b38118a298bc28254b42045d035491ae093cd359cad0db3cc800aaaac50ecc60cccb90eb23082ee0463166924ac554ca1372e087638f51916e878858f4923282809a6287bb088845cb24a69b6443350123316580ba8403b745071c692a4a17925759c172493698206a1d259d9816cd149551c804c890419aae60d42e9d5e5504b28e1d068da50d625e1830334a1ac8110164223a70440223748659bb592631a2a46672431c50b39815078a89a5c80987c9a118541eee21dc1d5a221dad0d19994ea4048d450a072e2a1901c1902e694f32a4c96cb2864e49727094000c94000dc0400090400c4282900004a0c400012909200009498b0a326d288844d8e630eaeb6f4002640084e2ad31496024996b66f350d990a6d34f64b53974138142000052006122000092006891006912000052006b955550043766622637580321162498500b769526a80b4319a78a379184b984b7ba8218d400de891099265256211980c859486015c24521aeeb124928561edcda9631e6dea6230444800014801a2880006518d9154d51108a5e581d9d680c8464a015a55ad28209010e1ee87260ee855f09cf246e300a800d0a400d22ce8aaaa88446cc6cea06422e4820b20ad08b4500d6c702f528752f05136f50f8233330141acca2c13d5351a20aa8118a348d03443ba8249a82e150a9dbc3d9624dc5b463a49008746510245816f072266c00042292ca144eca6f088460a962778c522b43314d72e6f51781282580800140800b40100b4080008505200009418800025989942491554cd2116c21ee19a11d2408c4582b1952d5a8ea410a62c51ea0a69c6f30d609e5cc7278729604845475244077683358502311601b96487387350484629cab29a865a795c93ab158e161542d9110c09d2092594da5c08c61444ad4021269eac2a09adcd7259ce271296cd92a638a0080512900b42a0a22aa99aba854da233ccc3b00995e10b82a02a41e4d050cb95b635bd1421c4c3341d5cc0e4c8a490aa6aab5348ec2f204628c05134a14a8260eae4c33156d3696736ec2870f0c63bb053441642483c95434e21b98091dc2b0bdb4c5222e0041b932d48d920bd28e15a52c718080012080184505200009418800024044500c94c9001312dadd6068c9559e2706498516d070295820f1e5492c8e9e272c21c2a0ea58496405a5722536088a77155032163021843a97b27504b589461aa34689829ba4c7686015551dc910990c221ed29e00c8568486559d503025c30928e6da1a8de6d60eda25a1890400084400484200432950200009588000948000b80800140800b480008a520a400012909200006200206100206200021485100004a2240001291955518cd0918861e2155e5d84c824070d60d61286d92858a1e682f10ac25b1d7225dcf24ae58284000224004228088920a6a4a506b2e064282d05692681350150eaeb8742d324aed6306d6f2ed7908232c2a319922103bccb401908c2811ab9caa4053483a1650b45b45b8cce2ba39dca0c41508af0b0d0e0aa8066484c0642a226f72aa60c98e152c904ed23504d568476e971492d1803d4301a9333cb31b55242c2a101908ba205c32d4b2e012dad3a09944e5418bca14e63ddce4a01840082511092169b2159e9c0a2264545808c545dec11e40c21625aa1b08568ed0e8ad4a12dd926ce650484900004a1440001288900004a5b34403757527066664858203211b66984605a50194ba0738c942a372a198b275a3b8798e0211115549ca1d8de9a40c850514c151d6d8262ac21c984e26adc8e6858a9a5a32087434463629580557660321714203645678760b904a341b28959a8b7285591a8b8015518e09d581980de15080c8455042691a1da5581e61ca24692cecab108e2adf2a210979038726406473752561032116455839407a6504b90976a312848a1262b8b98ac8862d1985e6e6c8851ca9a1555a21c50c1d4970e5846dad60ab042991ce71261c28ee2240c8240483200103080108b024232b332ab93d8119a40aa81188d21b4a3c8431ae54005a90bce561545c95439da53cdc90184008244cccd8a44888a0e4454125455e9280cad1c0c6818da1d6465a11689ce63189ee20886736558824549436a7211750321b149480640b28a190579537a628539cb63b8a7cbca8c109200006200206200019485100004aa22229154a9c0043ca4341a2a8118ce385120133aa309ada5e40cd338c1bdcd61e5b163cd4a0a8c0668eaa10eacc4a520642c282472c06d00b6b7414850f2377134e8a6cf5928f0803922b13aa99c44425bca22b0118bd4b462843002a09ad213d0dca60934bde51c9421dc60440443159622022916f2080a6d2a810f2c64238b4686eae5880b157092d602f2c56f51186020005020029149052000094aaaaa0f51488328670d2c38d6c84850062508f80a66c8c0e096b752f84303345178e72a356b2d713c205a2031b2a9161b3a4c5408ab28190b883cc23d2a8862a2a31dcc5659c3654b94dc5ce154908066acee4d0ccca942882f300642820b306d66c91120c4f42936ae513566f5658eb44b18000005892a519a10a3d4c90990da33cc59b2ca823051d9cb060b942d23928d2458bcb9c65c4a0814384b4cb2e91024cc6d6aa8886ce02468a11930ac804aecf522796b24e634d03571374ef6930258800082524920c80040c40040c20043290155500cc910999d9a5622e0440c86849cd58e812c6415f150a25eaf1a2de6a2d9520f252a506366543455522775608667032181340a654925672a90493418abc8ba9176b57b19288803100103080108a819a3b9351383a2c2aab01908d30c49bb9834ada862a5134c10a5449435a6424da43018400825695540dd8a9199821e49105c0c8550c6015a549a52ae41e8e06dca71d1a4daa1322ea230044346868772c6567036a21155503211a4459076b27a1a9500b83a792cc39b8a387bc598b920198d94d554816660a0451d59c0c86c511e1a6ae5601e6942a0ec9cde58a0932a11b2dea380bbcb28122a072839136000a315796410b479b78a423075c32536291acc56161b5295868492022211844dd954266632a1c9d49a9c04ca8912462456da0254ec18ecb29d29adf24e97052d92581044a2a2c2103645aa4022011c8377b65988197643a6a2364172b250c931b508c307b493b19789a055545a61f252d15c156261aaa8d11ddc408ce193151a885652c69c62c0c980e632d42da5f2a89e70580800140800b4080006520a400012909200006200206100206200021436a5078765765575906344422032114028b58354992406b763a18956791abc38b2aca8ab19403080104b091419c831899b913020540a294b85411c3a3324a9a190b2838dcad6060d5bdce55c40444530b08d120ccc066aea8e36a06834324644ce60b20b81708f583308f4a37886d72d519243b3baa292b29aac9ba21423b0190cc009d3aa02a481220b1c5bd4b144d595345c58cb0c60aa4a8c4888668ec8aeaf14ed2c320462361138a80a87861484cf74330e563319478d054f31282c14a03bb221aa2228133d52b8c28db40118cd01d923923a9c382644d8b52e0c4db1649b565cdb4e09288800e88200e88080e3292b00005a80005a08005a00805a8000e5292483200383080382a00382900382880394a442abcb1bb2410b1b30a2222c2d099038515ab63a20d58d048cb2981639bcc159bae5e44c5ce54e018401c15001c14801c14401c848088aa19e9440444931d98124ce8c550841b261a8804ad255e150e25da1d6f2de2e9d6300a800e0a400e0a200e32a0888cccd2af0c066f4b2a4c52206422e8772860caad108149524316f853436ad6b71454f972c0333349bcac02aaab1c3b2423ba0190c90dd0b283c4b05513a9a3c5e4249dd31aa62d8a14d5cb00c6ccb70aa40a6aac92cc82912ee064364350eca112ac0ef52924876315378eb46998f02857530281d3cccba21360422329d332bc2c088190e125cb1a44d23283380392c0dd6518e5a9dbc5d0b94dcf141000b40100a45000002da593618990a33bcd09911551db2a4c44e528312b9d0a9385b48a41e3d24618b85b6011cdc0d10f4a2aeed10e328706a4acee53548026448c08af0a100f4b086364d36b238c3592936ce75712850040289590001c252b3135cc122a88a03bd82ac5221c43b3c8109a1904b3d22ac258844ac1bd5c935e523d30abce450e1d1000888d56b4d10acd0eee8caae220642a468f411120c8a305614f972d72274ac707522572b24034c3cd088292b4a2349a3322abcc01099bc1562a53028d30049d5ba2941dd4a58c23c358be4b11040202564000709492419001c18401c15001c14801c14401ca500cd502214909ae1adddde95300c84649e8ece1d0318122414a586af1b069511f22a4d566e500c200e0a800e0a400e0a200e42888880eca440ad2a6eaa06422c431480810af64af20736d4ef22714a744c690d1708054007052007051007191111170bb9a47302358877a925896204456131b8a757503730a2694b294a6c98b8163728e0156159dd98825e60e96dd29900c85c4868d641cd9420929a269c911a16f15a920f26c663802122363aa803137226900165174955b807423a3ba7018a703621459b94812689b468b5c90158d982a5ed08940d19a1a5e1544580c855c9225831ec2544a8412dcea272610ed4dc932b21658843556a22003956864476671445516903215120b50aa48527494a983c61bcb978a6732a7c9ba49a220803a20203888d31b2a2ac43ba2a2230c3d3145bad2c8236238990491e583228c30cbe2a0cd58161c605b545bb59e413cd5610840182524ac00016820016802014ca492a6666b7377c429714346158a76587501320c0912b647aa65b91046ac58392b583ca4c2b49858b909e1d541a2209f18d01ce9095d980c869144e416e31d5811d9af0e84a52ea5720a6046926e307277980412c2b61669c0c21a1c384533070a89768b5a89b7626214035745a391b64c512ba921a5990155e6414cd19ea09e96140c8448c6e5d8d6dc2a5940120ae9e9c522f250e118a922400969478577207334aa9265557703214131b8a935a760b2b709a264885b46c89a3c82c916901d8d981115c900d55a2d9a0506540c8508dede1952dd90282428a0656df26d32166ae60a8648a08005a0080522a0450808886a6cead32d70b32eee31604623048e492a12e0af40a6d43916c63795749256714d934500402899098546266941167250b9b8a6633475a002139584ba026b4c60173562b7a8c798ca441cc837a1539e24200404a4924000004628a2426648ad6f66645372c912b002d808b6474c64d856352eb188a32f56f4e190f52c4a5b443c2b6418cddaa4ab8990291bd50d9c5b4488ca4361202bd3b2a3391a010542020442806a020776a50f4c78328ed2b1814c856b42924990420d0f44662b6c0ae79073142222203b4490319c2cb42b0a8190bb190d421b2438040d82dd3cc3ad495a951cd2cd440aaa6ad544c800c6eb6f288ee06430264212a14ace9094e94f0c5312764d12d295629100901121d1bc8981b133500832a44aac838c211a5db0e4a3109903ad5b438413be562d450f1354ce910e6e006ac84aaa83632c064344920f40f0a3056caf6752c906b9629358a924d9242452bb3bba23480132a62a5d19cc3c509c0118ab10dc2802254c31c0814e5d2d165ca39de38d1b5cd01084008252560000b41000a452492908b960447685a66668b3324255517032191530496436a580b7c6c82197ab29ba58237c4c4ba7c9c05d9aa0a268b22109ada4d4e5c50c1ad55065a21a9473285e88dd24156501c8dcadc0c82386033697a22505556a766471403215841b2a3553a7b260909487ab7a9b1434c28849c988c12a3220b42ad3d91114a2a39ac800b184181130a144a8de180a5b24bc564ad63dac5db81c3c90eeef328cc4a070ac70885420643042a80f4e12cc937408b0635658b0c83267354b70c0431b6392cbaa9ab23b13a4250190b8c0dd4b2bce305484019454a521a93121c32e5a58c7006266c45120424469670002ae2c92ef3614c864d5060330c065628f4b6ae24b15698ab312020caad4c63cc231b309baa912200309902482b43ab50baa58900d49c363d9bd25e1d95d014e4b141000a26da19800d650899cd5a1dd54651a86100c854643182ee1689ea1ae6a0f05290d66cdf09125dcb2686555540b7a41104a756a8626444b58885031279238b5709406516480a2b796ca372bc931a3b89189e15ddd90cd988a99a801d5d2195a66c6900c8546100de8c1896ca2d1a9e70566e16908f226312e4670 []
private def s6 : State := ⟨[4162,3108,802,225,31],(readVec13 [0x12206403101840a80520289a00c806203021808c00d802a01480a08502280328090848224092018c04442211104880c242111084,0x5042805300940488242120289044422090a08483401900c206083009600a80510284140492048824111408902901440a104a0248,0x2a01480a10]),(selectMasks 0x37efbd03fffd3c320f80 initialPairs)⟩
private def t6 := readTree 126 0x400d2a0400088400f88080f90400088400e88080e88400072ac00016a00017010002810016802016a000398a4148000251220000520078510079120000620078a200006200709200005200705100706200059111110000054754b73a42735428693628910c057cb2672a04538ba97746a83bc51c819534c99602a0038290038288038cb031a83ab4bc2222231c9293301908b8d041a5a1cad834d24b90c55aa93e44d62dd412c3cc908868806caab0c0f2f08a51042c2b20642cef2708f6cab0c100a14642936c253579952f74595633420c40001284900004a1440001288900004cb222299bc12c102aaa83333d201908b201ba2c1b284db4d26410d3dcc95460bd9d5a13c58ca018801e25dcd920d9095481565dd80c8591500e9d721d68264544a26da909ae85e2b2e10b06108860336747504455752629032118412358093546059a0b7291a6c6a78b439aba687b8801981ddd2652e114cd0994840c845d9680da6dcc16e231950a246e90a85a30de8952b22800794557826583346695281180321927430a03b568566ab547918a2b1ab957cc7b7bc418e3010002810016802014ca482900004a0c4000120044a8f4ca6886ce8cef356b02290804634c1160f49630f8828e6ad93706d592b174532582a73738000001ac514d990aabbc408911b4a2cda3202b9399c15014b0ad25b8cb5d403e040c53947095288050eaa6cac4cf10822aae0462272d608c4103740a986934f70f9453708ed74b06e320000cb22ba9a21bba0cbb33429124d4009914835a83aa315d2a261d8cd438b9ce45d46529c6314c122ea177623410e2878015464aea64930c4e36935795220a80ac90e479906eac4970c6a058c213044040709510101e252b00005a08005a0080532924eeeee0ad2888aac04c970492ca662c320462c636f4e1389700a79019042d356553970ae98b4a6975404649956562db38ba14dc44b4ddbc0a3041828ad48d45cc1358ba6539812bb2299221d31902ca0cecc8f0aaee10508ca6f262b4a04623094152d10ca02f2a0b8656904753978572e874a8320011111a3c8c00888d3d55400239b4a825ab49909b8d0151b8c3a35e4b22c3c0cd94525a8480801e194995551255c9522aed0cc61e008c6e864d9016c152710e82721c85aa4a1b1f2b1e1aade60055258976604724655331780231137944b6548c75063a02a97b89a2184bb86a36918628200168020148c444423a21aa9cd3e5b552a392b332b8099158c8425ad385033a518d932cca615b8c60c4ab1d4cd140100a2444444ea8b216a008cd1e292400888e945ee58e596dc4c85d00c1c94252f1a22d6a5231170a9218278a0080588080f2292aa0c4e908ccc04ca8a8aee67132b100462a62f92ace88f40c130055383765914974f5634703738290400012a8100004ab00005c04000a040053290520000941880002521240001285100004a224000124cf8d13330716b30e8744d6c2a48206ea994d3371440a518416ce782ad828e610a954b626128232c2a31d122103bccb401908ac2815ab9ca405b484a1650b45b41d0be3a39d4a0c210d34eea88f0868006caa440642c4220f729408b104b2b0c75723886cb4ee9772e51910035abbbaaab39aa01b232108190894a24562b8023c4d605b14d0c61930cc45a9cd465c517044f4cb06906cace40884c5722c0a62d4281124ea9640f5604714ac2f36735182f2993279283231b2bcc92adaca81c3930a4201908942063b2d04b82b24a5398e415d9cc53e33c55da54800626656525404244867552002d08b31180eea86588540292c4d662b14e32cb78f40b6ccf12420c40001284900004a14400012012f4cc90f72e88868ae6aaa440642c43181008d36b94a56872e371954e6c9230a7024d5202a3019a3aa83bab315140190b40a091d339b052a84862145c8d24c3d59ba5c4dc00072e94aab00caec6448c20642ec2a85152b56a40f12126ce83756c730f769395104042aa995a38431a332b48c401908c5aa354a9e3928514039b0d62493cd5b5de3ca3c3180800140800a4520a4000128aa4a00c4888672972ecb0c230f4f404632620ea128a30794898c536f1504d6b4f8d97157279302292aa122218441ac88cd30118c38b382cda2881a022943d34dd3141cd2b3d4c3dc200430d234aab8916c444ec6f306e0287484ab6538a4118160c29366f028d14e734e2cd391c24924a0aaa80664884eed34eb38f022ccd40643922506b46a802c08d616529590ef79135915276d713008808a119cd1101263da8019a34c3d04ab289389ba529a10930544de3403b5ad5d9c44088888c70ea4106e15222d4e0642e42ab528ec8a0361140d1674e6d2e50b136d32570c221a229aaa902ba8234c08c330190db89b8522cda80c153249a3d345b4945e4c4d396450022234747591606462af740048f4cb28e57012a26c38c0914c086a58f36a85366e570f3120240891a13d234003d51e1a222a9b58092ab610088255ac4a59c95b3e1c3cd1b5bcd4e3b42c900cec8ab142a8aac16ef066888cd0b4042662f250ca980e6d209403573196e503452f457953282a080051281a5915122b15550558061998ce291e5e404ca0c9ee59503182d4d3032449e2ac6268b32ade88dee78606a57565839455502a434861b150231196244ba57c847006c0a32b918c9a8374829ab7990080cc4044888011b154e82a606720d1ade72095d8f0548118099016ea61128de606de2cdc6a50 []
private def s5 : State := ⟨[3108,802,225,31],(readVec13 [0xc04600b003600a805202881410a04500a8032809204842411204900c602281110884441220309084442121050508244112085030,0x3201840c106012c01500a20508280924091048222811208842901440a104a024812206403101840a80520289a00c806203081810,0xa805202841410a014c02501220908480a2411108824282121084680]),(selectMasks 0x37effd03fffd3c730f80 initialPairs)⟩
private def t5 := readTree 109 0x20500004a82100b12a21000209001208801208401211000209001e08801e08401e0900024a88080b8a00078c00049040008440048420048410048a000a8388000984000948000b44000b80800140800b80100940100b48000944000944000f140017408001108017401009e520c40000a400a0a200a0a40004250800044800844200848800044800e44200e44800014801614401628800014800e14400e248000188008184009e444444c9110ccc88ace96c0021a40a46c5010dc95890dd61dab256f1962ea5e921ade0728d71e6680a200a12828801c320010308010ca80888c27365454655549a34466102311b8a855c00941b3067972bc934a2a796b628a91527847ab69e028802c4cc29a0e5b53894210a89a302811a4dd1cbe545d39c830c2492c3b0ad3b40da903092845018400825c19d68a62100cd6199de1180c8504e85cdea0259261c3092d9654a62ae24ec92f145b09664842480001880081880006602b11ab161e2a65599982622491c9d5540c852ce519d606015965c00aa44f2d1308edc6a2e98d2f30a9c6a89666648492b55434477b62885517032191790643a72905a081b84b3ca2953a7bc68c4c67518ca59c24100021100121080121040110aa0400088400ba0080488080b42b100012900017010002810017002012802016900011ca424800018800818400818800085910d160e09549ded56142599e126a9a580c84431d161a96d81e814ca469f2c8e2506f129f2224d1a68b2ea80c200412a0aab2d350688088856ef0cccc2e0462a2f24a99614ec6c0872435917654f311287428b174c70f3824248000250a20000942222264c64864a00879716aad4e10f29402a20d788b2af6c468d2f59247516c8f19504d26f84b342822239b292b931b3c44530190aa2400a39c4ad40523391d8e4d92cd38e3db1cd934e0c6008906f0caab06ad2a4e488064228241290f4b2e09495046d6f2f526d0cf66d75316ad91832abbbb33425251c34aa93c8190aa0859ad3b3b282030c121cdd49c51213b4538ca1640c7128e6554aaa4d008e5310d795670e08c386b6b521504b9014025296ce66d6e8324e90742c642b30602000502002d00802d00402a174444c3c58a92a6c63877729c6175558144032105b940c70746c5813a6b8292a93618b3a92b794b165b8aaa301000281001700201280201681000221002e80201220202e0dd15aa932a219baa3a543c33d4aa8b328c8118a0465a0425498331558e34bc93c0e55be59c0c943ae1cb54104400f04200e45411002410802114a30002e22002e20802e20202e30003a22003a20803a20203a0ab00005a80005a40005a08005a01005a00805a8000e72924832002c31002c30802c2a002c28802c3200383100383080382a003828803a8ab19a3dbba12a934ccc48aab28990009b9ccbae2884350dad12605c3494325151b2245d3b23dd4d018801618401615001614401618801c18401c15001c14401d05111114d89d5640d601dc0c85840ad0d0de9ee541e15e1b0a8946e261a964e51845a2a6300c200e0a800e0a200e32c0f08aaaecf2a06690cc4a50206422875306eac0ca33016c8e573158574ab872d94f68572832c0540070510071107555a3aa4b42867934098b66695810321459ab53cab24608076012983ab7b8179c6ac3c57176241a001666591199a81de994e155520515dc0c8605ece5c1249941e91650cae288eb06db2d086326d6e1aa8048eaee13334cd1080c6cae704aa52288a206422d752ed92f0ca811600744a839647579050ee7368991754c1101142cb4508808bd4b2a8281bca4b20e190963d59a9aa2a4100cdb3dc003c3d43642d3049148000b41000b40200b40100a85598d9c2cdc955221e2209a728511de9a96580c845241a1ed412829e60d306c964eeb19d6e309e0e6ca9646b088800b88200b88080b88800e88200e88080e62ac000168200168040168020150b0363241cc52a2201a232aa93b930ccd2be01908814bb1caabca305adc1538ce6459d322d5e1dd6453dc0d5141000b40200b40100a6401e125f10d54da21a926531a18561408c5c4a8301659ac6424d2cb2948e1ad0eadd52deb19166a7088200e88080e22a20802e20202c8ab00005a40005a01005a00805a400115286aaa9911099ae4598d960e0955dd01155dc4c8081ea699221945e5d444e60af20f2c25aea70f128316de6a84188022251d4d58e09989e19a181de556511100c868540e55a1dd9501d010a6b21ccb246daea26ac4aac5268566668447790834a26855510321439107a638b849575069812ab2cb527b136ab5ba478a28040168020148800005258be1b90999ab95311108e5182dcc4324a81a1295128993dc4d233a58d5b8348984338cb450140200b40100b104017101016854cd90110a20951e5d415599912a29d80c8460268dd1619d52c18ae8655ca6b2d20edae8e5c9a0667888200b88080b88200e88080e82200482100462ac00016a00016804016802016a000394a643387777766950455586699a86b2944b560312810373527968055b4059cba281a24bc693c19c74a481acaa141111999a1c9d59ddc0ce0925a56240c85452e8d1dd8e016b1800a616ea886e71ab20d2c4a62c670a01005a008052200c6d0b4f048aaa906ecc52aa89322cc06430e1340f04cb2b282b512656f6699456d4e698349743940003 []
private def s4 : State := ⟨[4136,3108,802,225,31],(readVec13 [0xa40513401900c406103021802c00d802a01480a2050428054019404902421204900c60228111088244061210848414142089042,0x44822211048504242108d006403081820c025802a01440a105012481220904450224110852028814209404902440c80620308150,0x1500a4050828214029804a02441210901]),(selectMasks 0x37effc03fdf93c730f80 initialPairs)⟩
private def t4 := readTree 511 0x282100b12a0a00120880120840120a001e08801e08401d8a8c00048480048420048410048a000a5388000984000948000b44000b41000b80100940100b48000944000944000f14001711001740100910101714000fe524150014148014144014648a00108900108840108a001c89001c88401c2a002c29002c28802c2a001c29001c28801c320010310010308013ca221a34b332aac4b82bbbc28190d01ca3a353ad840cab064109d5c9a409635bc943b0d294d5cb014800e14400e188008184008148014144014c5dddd00928d4e58099a25622110408c7199e5d849502072a1016cca90e56ac629e54a6d70d2a2e680a200a12828801c320010308010c822c895d91139864310c1888c58024bd1ab2589059a908209da63c2c9d34bb449e39464b03c2d34e018400824c4ccdf1a90848891ea4d1042256994980ca012581168c52259ee5e04dc6c9d22ac5ed6a38483200103100108c025231d2bc45d4ab333044c14a13baaa8190a211ca33ac0c02b403e5190e3dcd49de0e5d34a5ade538d30188008240165221dda599dcd0ead60a19940c85106c201da2a5ed85a288e56ea4c5689ec8e95314b11e589666648492b55434477b628855170321591790643a72905a08184b3ca293a7b68c4c67518ca5982120012108012104010ca88800ba0080488080b32b1000129000168200170020128020169000118a48320010310010308010ca422f4930d173364aac6aa876e888c4c02640e07382b02d2814ad1566ea538d15784b78e97950e4992f44433021bacac401ac4b2921320190a08d3cb19cb4c0405c293a5d6135caa53e1e25395ad3c800aeb5514cec4f2c6cd268f2aa49006432a8602ad570ca0116e8703658e950436d49343856f3930062002061002112022255a7961101118c975bb3504893ca6824215404951b0b9573a6830a7681bc3c6727ba63960308010488888b9d54ab000005d19cab1291a3cc54301208254d1ada1b3d92c4e13c28b8653e0db29e314c0b030d50ded990a501a52270a5d554619c0c852d60eb11e819c4941d09a2ea4e5c630ae326e846b15a80055547728698a03386662447b51a032190543a65376c640a58471b29a8bc1a22bc9711b89a942820016804016802014ca02225c9ac9354329b43bb94a08bd2ac5520190d883ca1abd8d022ac95e45314b1e41e23dc35ab9654353141000b80100940100b110017401009101016c5421b825521342a829abb4b3bb94a4335c0190a0cdd3ad303aa831a10dd64949c0dad1e3c623514c5e51018528e8aaa70cec4ad34d3068822e0462ca97560a80b8c8318d64e72f25870552f7034735032c411002410802411003c10803a1518001710401710101718001d10401d10101cc5580002d40002d20002d00802d00402d4000731492419001618801618401614801614401619001c18801c18401c14801c14401d455a1dd58cd1494985112621e204c81404b1d24e116c69968632de58a831a58edf224c1e91a42580c400b0c200b0a400b0a200b0c400e0c200e0a400e0a200e8288888e6c4aeae0eae0b20642c420748e8736552e0d10d6b2a3516a76d2ea9822c51910061007052007051007190583754a995644844066557780321821ba9747a6695057104b837a32a9369281c3a6529b89202900382880388b021a4e4b9142ab82d2c1c43ba32308190e0ad4da2b4c013b290561c5cd1b520da639da4613dc8ce00f2eec88d0d40d2cca70aaa8308aee0642902b56ec0864ca0f48a573835647079484e7936391533824ac76c8eee84850090881676d34aaa2a20643134194c8af6e80b10af9062d4462d3859672f563453940003332294bba221a1a93442a88190c9309dd023c044babc4e542a18d9525e65b528d4bac70acccc6f305488888744caaaae06435122920c8c14f04b40f36274e513647676ec22f90b1c520002d00802d0040299400d2ca90f8aaae88a670e4e588892b0cd740643020760792ae8c8cb4535178e523564e790d7438950334c43be3b1aa23ccccb1adc312553122a809939884bcc5382052da0d328dc61335ca654c291562dcc110401710101710401d10101c86819992d55c9ca6011118cde622986e9d451b3100c8660308d914de2a5812e46970a9c6f1f21968d52c62e5eb84924a20803630003a22003a20803a2020394a4ac00016a00016900016820016802016a000398a492419001c18801c18401c15001c14801c14401cc5089cb225a22cabbc2a2ab6663b33109905d10b8a9a662b453d84c1d25814c9d014262bb44d833dc4f08066accecae88f0cc088aa0642a2446e6d6c928b001730f23459735029276b1754af8318062007061007054007052007051007296033a575248250444679856603215119a83405bb45686047b29ca28179a4b3a7c372a9789003080382a00382900382880390803ca2aabc3b2c19a5b3529108190a8a105019ab642b3145c3d0cda65bcd25b949e4bd4a0c9015001c14801c14401c6411152a220ddaa6624981c9ad114c5c08c58572ad2520219028e308d45edb24945ecf1cb296daa67048050d554a6a680532ecaeeec828ae20462830f751254a0ae933407784d26cb638af9179170c76938052007051007117088435927259394765a5761032154146ba89830075608c7923b4271ba62b5ac8156498c1233330442ca92419ab3cb9338a20c50190c22e50318c4dab205844938dd62513cac9e51e413daa4e014401c244c0cdd8a6e048088e0d96c0411e680571650c89222d062d99cc04a965e18de716a9b1423849248156559998a52a4211114ce4955e040c85c521a8d018ed141f21a69c60af272c688f21ef0ae9e668074a96b9a55664787715ab02139843105263b74a105b029a78b346c21786c256894588223205d0d554b0ccc85d0a9a69851809d5ed420ea60d704ac51aadc2731a52022a498c9424039708283132287053c2123150964b71469098a8c43250ca1a596723a7153b75b82b6748c0e5c0a204cc8a1c0d70488c5425905c51a4262a310c9432948e9c5ae9658edd6e0ad9d2305663647498a544348a662255710321959127064670a0658213c97b5483b7a4829b81ba9590158d991d26a150d12299889545c0c8696449c190dc20196086520edeb325ed20a6e86ea5640a40005a08005a008053292492510448d2af4c6cb2a0ecf356882aa2c04630e4124f58d6a128166b831356f4c278d48e79083669938032a8513d2221bcbdbada9b088118c8a2452bd3828b602d9534c1e3d941b15d4961dc60c700e4890b26d100ccccf0742ae2a04632849508d96d0106e024b374ae36746ad53738b3743200391242dd344033333c198a8ba8118aa121c135cb4041b85d20abce4e55b2b9d64dba2c8c8000848d2eb2f06d8b12ed956822aaa046342096c12ab182d6b8f2514c78e8567054f957146e32c02a92b439b34233131abc88a3bac8118a0825cab3c038cd4b94dd1bc515ae2c159e451a658ca0a022913126d2a0ecc9486aaaf04e02650a28f22d0068b9461930f44d7725470cf6d964974b2800592e5c453321a3b131ac4d0a23bd28118c8833c0345b42624bad9895461d10ad954ce39adca4d0947224894e2d3484678e222af00006e4d36a43012cc86214d04f78a64911752ae878f78106284b38504002d0040291590001c2524920c800e0c400e0c200e0a800e0a400e0a200e6370888006ecaf730cc6eb0aa4406432e8408c20b73504296b14632ef678d46b2575310d4f72406200706100705400705200705100729212221006711aaa7844658369b405382a904841802743960653c972531b72a6517a8603080382a0038290038288039088088919439c8119c25b39024a92d33209815c2cc00b9a12cb523c50bd1dd8bc54b3c4015001c14801c14401c640000084cc55c88570921dd98e522e4669918080d1d08c56c6164de9722a6c9ea0095aeb2404443405726656638492915778a03219871c046379610b0758b9275a348225ba995b1ac8690260e519dda589a99a6285d461100c85249680dade19401214a8662f30dedacf1d5e86d52a4040434a5776a682979936682755711a03218504b6499766580aba5371289341cb22a99bc1c58b982d21ea26e0409d665ae68cd911155659c084e0d026972cd5411da04a9ef0a9da46988732285af0e70a008051296400070949aec901f295a984542691999e24d54e21111c084ed0a1eea41b18550421f0e256aa48df1b0aea6e05712ea04555569766690086547714477850321b4210350a74967458b791b8a4238a893263ab1a96c922dddaae666c920941920de22955459840c85249021e6a732e141680c5aa308d85ed8e72d069d166803425c71a7011126aa35c0003232325856498507b651aa6502a635c4189b79243817c9b14b29b809e13b1384c255aa12b03354899c2223bbac0109a9c083ada349bd6204b15ae589454945632ba565c9ce0d0c86eb2ca0693130d0aab4c4406248a2085016b2ca52f46ec978f0756272356ec349918441006c44007441007440407214ac00016820016802014ca49031b3625ba5ce4049a22aaab133cc3a888190e2095d323acb064884a39d415dd39941e32d2c54565cd11272f0ad4b290cc6aa08884ec4f5206430a28520eb480d90176a46f42cce2774791748d91732808888995b648000045bb3c99193a44ad9d2812083da39d23cc53591c16348c04b60ab91ab49044045878f7222023774f460660e912b78ca248427694728ef8c04a6312cf5012cd16158af2403de11cc5b32c83b1cb52911320ac3b81a0d8b9245119d3102e3cdb0e2544a60ac1c555cb42cdcd141000b40100a4642c651191554ce46eda2a5d9109e0a9404ca6c16a52d690e416306dd8a9a0689c630da11c9cea270a008051280000054d6a704cc84da2ddd5054889ea9a252d0a5d80d6d9d458aa11eacce05254e02e6c304a9f27889664445360770158936865942240132567a17650968092bc9357acb1838ab547b23c42a90220803a2020388a88200d129580002d20002d00402994924e304ae888eef274344ad71270d70008d824614058931492aec02763526d8a8d04b38d788f59676ea1445552003b199c3b3c3ca21b432a088128b559a81538539b0cde092ca463c592ca464958b1a64a0cacc80e707210448ccab714f6aa04634908472c4ec30a010a26f5369382ece575538b7493240414ca3baaaa502932e45ca219b8c340118e4d333a4abe1aa021c064938b54310d95bdd441dd0cd004444286ad2022224c776a0008c50f348186f06422d316052b16e874cb2f42ca96c99498a1283833ac2243c51a4912b539b35c20a30c8118aa0ac8501256432055ce1b2bc9c0dce1451659dbae4e148000b40100a455246800596150d16e1ddda659ac9d129404c96081e822d5d9119d7064ee064aa0c626b2e8918f1e78a00805130104e812822ad28a551118e66c8894cab00426c641531490276188b72aed52e595636ed4ad2ae38740500402c410069142296666a8755067540b89993b47445190231a871bc25680945049a6cb388b713c3825a72c43a9c9e21200321080308a492b00005a40005a08005a0080542924924924acc6d12e694aa448f2ef02b6a8c8264080c350cf2a4a83043799472e1166d813556978f28415302aaaaa019ba1210223333c8190c0ac311aa1b5248403cbcb50d95c8bd45a41e4bd0dc40acaca8066e4884090cccee0642f0ab246b26d48e036e02589135703375094788f175102ca833bba2330122ccaa2b198118c0909dbac3cd23031842955a64960dd51bd3c4c23546004aceceac906c4c088886eaa0462c3035280ce8a8146b92f26437159056f356f06b51718393b83132a1a4b5c4c3a3a23aa9d0118c0db5023c024a2e4d84311ad0e5d9489d2c651ab0cca0c880eeeeb4b8caa104548686cc04632ca30e08ae42a8c130947370d8703564f45727752d201cb841440999143819a189130a04b2d8d2b484c41a99205b3b95d28a6524b5be26416538c808489619999e9ce9a2d5051e90da1c048c2009125cadab1d85646ece2a43169e70d670acef1425845092c6378968442445563023161571b0259c490589ba73642a89a37567ab3678184044ce24989666c898a1691e21a9c144d01d8c286449aa16ea6031531e9891972d652cdc1e62e58532330284649076665ab3985557770241a131729360b8605a576b231ac899c8bbacb97584a79614a4a4812b3322b93b24321a1aaaa40118dab8d00cbac432285c81b955c11e48d453453a1b5d4b0ec4e9270a00508b6c6aacc04628e482122e18b516ab4cc6e53147132916d87388d08233330442ca9a4112b3cb9b38a20c50118c212bd03144dab2060449b8a55e59bcce51641d5a8cc148000b41000b40100a659985801e95d10ce6c5ae2651d5551e4892804ca0b02582cd2548d722df2861245aeb1e2a62ad30c9688a08005a008052292404446033589629668647852855517771032165907c463a6510b74a8c17b2998ab2c3cab3a1a9b59e15ccd1a24a1a199915654545e80c8514dd280da559402dc4aa25e245e8a6eacd1b09062898334977296266648891751840321473a55036789500b8b251a49cb278ac463b2ac418a15ee9ca94a55c68105226511554ea18048ecf1829d150d2d4049dae62a04d9e62e872158ae650a0080512924a8828c130eccc660c2d4a953930ab16e440265442f728cf46c0a46ae131974b1228f7499518b86574002aaab1433b183332e43acc0a0bb8118a459a492b1553284dcbe45b9d8e3d21e2163d248c808aaaad52ccc6010cee6a288ef00462f0a8204a12f6ca9172f425276570734ce58314c9184a4a41333a233b003aba12aac4d99d20091c1b0834853229a95d64593a5bd0e48c60c59529c4b173326e499700a720a8aea888d4f6c66042ce90419315349960e78cf62a2b44d04330e6ca2692c4a00064a0006c8400619492492ce2ac49b41123b32238d1bcbcac30309904e290daa46514b0cc0d43ae1d85339a05c6155a5d04d0c6a00e708484c933290b08cc0642eb44320ae12290d774c6f6b4c4922b10f947915910143821a209119c83bb899e0a04b2d0c92d844a3a91a0355a1b52895cc0b5bc52463c440cee8010490cd073512cd72b2982204628386aa0e40d4d22e7945094a7795704b376e8963200000032549db0888ac49a612191ac4bdbe138a809052da321acc53592411cd434e31d38c70088890d2d45612675709542a32a06430c8ae6e8736558115212ce2b058a4d6b2f896f031c281123449b342b35054a252aa8bb8118cae1a3c13495322806489be4c450db9bc5d40a58c80067064ee244c085672267000042292ca210ca8e68f4a46095838d256315172f4cf2f16a1202541000b40100a452622540a754443697946068865a35c181c0231b7208c29a84a96b805b7c1839751c3ab7492b154ab9e149d41a0dd1d111149d554e61808c619046c15024d6a8c1c9ae25ca9ae626e610f1da22858557764443727482496536970231985012a570849ba0bb826a135b6a39a49b5364198a28020144d30b24d8a2aa9123c803535b22219bc0091d1ac0834a02d992a4c65d3c8b3c4dd96643db91d4b121001825aaab01f21c91e6f1d814d6116e12058500c856ac08eb32ae19ae019d4c64925c4c926b1652166688480048420042292c40004a40005a08005a4000442924906400206200206100219486f26d99996971115e5504cee108804c82dc0e9ad58c9505d0a0532de0269e256814e72a3249aa68a8457858687055403324260321851137b9553064c70a94827691a26b423a7bb8a4968820de1ad699d91d8d980212154a40c8606501f21a829945096ed60f269dd04ca49f26f0aae400c40040c20042318ccd24ab3522ae5096d10f0a28612ea1674d2382b71302c4f4a7748e460c8f448c46411c06100209955558279a82032203754466170341a67108b526a49b680799231b7a836cb3a582b5a49890124288898f84caf30d6eed2710ac4002640a1094388f94e3010ca26f36a5592756c447668b79328045aac13bb01cbb992ab08190a0d221dadcabb3a84e046509341d489134524243c1008950e4cb10ce06650ac2064282c8b3668ee6e10341350d2a4f7942cb6468b735040ccb81e088dd0443a1b0002d11a4293953b20e4c64a882020b5ad193e2b591d046335bc609062002061002114538508666246376075557414032198417b056a9265402a9a9238787c3143a59bbc7c8b8e0308010481999c15011114548028b4bc05ba318990aa95820ad4b242d4bda311c5d3aa43f006626b24540442476752002c8b30d00f96a864a8e56092d52ca38e637142e194ccf1100595d9c899a839aa940916000140abcb260823d4dacc21903b3c329950e5c48b155a9d5c6324b0906400206200211422d592b573290ab0aa866ec844002640e16c4262ae79281084f570caf395698d09647959532802aab2413324334b01c94abb8190a48aa1d42b383b2d83dda409954c49d09155c4a3c401880082551111de19a626d88d14d55c08c6056869c1264ac115820c95ee9cc72a50b2318e9a184666655728453953a6284417032154891370650b27a4a01953bc827b97868bc699ca8828200144a82aaa01d43c8bdb9c4b48c91322245db4aa8189351064ac2649585a2d9d3b40cb9e50c0b3d65ae325520b1000104a492419000818800818400864112501489999555a591dcd0dc5408c506e289189e4116142b0f05e6a0e686cedaa30adea2480c40040c20042280a6b0ecd0e806eab13688c064348c4322af6a0d2916158d28f07242b06e558a5530c06100209503347766927064585551603217462189377306a5250c9184bab9683842ac89ab484010d119e15559a96580e5c846dd40c8685510a129ed81c58164ee8a2625cec8f2a722a1a380aa3a2821230b5b3913600028157964b108497ab8942307578c961352a1621b5cba86248e118d9828895e01ee214451559c0c8560512e9800e4a06de568e5ae271e8e71cb1960ae28066b2188111670858392b40006442397ac2075432889513063c159b4a2765a241c79b8c1a9201052a8ac8804dd16a908480020cc705d662e0259d0e9e88dd006d5a0f09472595ad24ec25a258541000a2599dc14cd0919416ad92595a0a9a225aa7100c851e068dc0dd2014a12e1725c6aea44b08eb2e72f2d288663908834442207465586567ab19854032161753a940a46920c471bc953871abb8c2ab9752b961288200e88080e229580002d40002d00402d40007214859999621656a11150d185cde2089de8155a04c82a40af19125c61d9c944e6f2950c2e70e68aef2972a02a0022228765590111127a925003618793ab641842108a5201958a4370bb9732654a46a96b539202accc1559e25e5999ea1108e0866a841486050cad4db1500e6902a62df0dcb246d92e15a59e2e68a0080512cab6a81508cc44092f2f50e30888aad2ca06434366f8b28c40a168d58630e6e3192517352b518d4f402c8000e129a1a1901d54ade014cd1a1a5e986b21710580c85d148e58ed6082902945ef2492a5306d9ce265ef2ea885663608b7a42250436966897551160321457249860c7a08512b18943a5a73b983724cbc95922915a2e888014e19a2119d9d051558640c8514482e02e92549d27295e264daac59cca8e71f125884200c129580002d0040291493b3b3d5252c413209a230cbc132baac3409905a018d4ba54c32d90c05a9a631b8614d65e5c94c5acf0d0cc80aaf100a668cf50e5432a0642a846372ec6b6e170ca12e2957453949670a2549118022220542a934c9addac210b0c38190e591b48524d584363d61bdab18cb944ae25342b8c70132c8f0aee40e6695524caaaee06432826371526b4ec1656f0b68d944c91347905922d1850040289088280472465339a9896ba7a76991a50231b146598490b713095726bc524a86743bac57b31c961322322853bb29102b9a364a234350aa8d48190d3c995c203e2a5c13281b8d5ae59c8c5164d644dce0d3128ccf2ecc600a6e8a50a8883720642a24f00c80ceb4e4966b3195670395530a964391c42100209560000a250b35b22bda2492a2c2b099b34d03a42648289904d951be32b9a30c90a2c5d04e5d4603a9c3e564614d108cc6c12eeb2480aaac70cce42902e06434842b92eca14ac974e1271968702924735791175245b3430029a21133d1cc3bdac8a3340a0190d28c83b06215b13d42a1d4dc2e1c892dba4c555bcb09444007c40407c4400744040721560000b50000b41000b40100b50001ca524905400785200785100786400786200786400706200705400705200705100751663664434455578058a809677032191704b68c47509a7259236cb1a483a12b48c9b8a2c1592031003c3100382a00382900382880394a822234412b34019ca3abc10190a8a0cb3a18452c3310243dd2c938cdd61b9e4954dac5015001c14801c14401c65818d41d5a5e1111118e4949980c8545c6820d2d0e56c1a6a5c862af09f22b16ea0961e638bb93ba345552888750954642114660321817703ab8b40541aca0c6b92a3749626858c9275c196112d100d9556d81e9e1172209985640c86d89dce51c59561820160f0524ab28c72a66de8a62e5848014de5918a64ad111920e21f165845580c85c6de024131a2546ae6288d6df2108d72aaad8b29c670095753a789704344665522181032186a5447b540b6250928163ab77913ba68a92a8c18a0880885d566044046959920014ea6c1e59289086ce958e4d605c0ad31a5e213231d58228a08005a0080522925414470a8859533071c74ba6b226ca4760132a23568478502739a09a81b4679bc165b98ba8bc3929e0044449aa48a00c8cdf328009ed1a5600c56d04f0902129d65c9ae0de5aa024d84aa15e304666664cb0cf2c2888882f5300f3404a20d706f846965578254ac31412eb192e0a8b2156d12400112331a9bb4accbc2508c0118ab502a4384b2c35d449a8c3a539de64958d5a3c10830cd24a222870364c006e4ad34466900f8e0b42d8ce82086d167924b73144b36c78a4156f28440407c4040711560000b40100a45216a865455c879845424617766633005b5912304c32b976457160a4150c8ab9782bc9acb72b703a98a00088890e5c60044469eaaa000dd1a5600ed5a50851c680a91e58d61dcdae066ca28ed4230827573563331a9394324a9156790b0c241069708c8a736b3182a621cba58540cb764561bac99628020144bbb8b804232a99d4c2b254a412b293580993c1884b82ad461cadd65b120a4c1323d58c961d24b092b00005a08005229249256b0eb89197371482888a2664aa4c00264119522eca9876a0e8320b0594cf24cf7346d6730d153051b504ad2d2842a31b112308190a430a13db001d14c5d62c5cbb2c1b8cbd93cda2e4300ccaf2eab74e6b006cec84206430a428734cae0ae11056947123964d5368d7489730c44112ab544dbd3aaa801213b99c48318c11ba04d92a85be0b9c0b154a5e55b248da351c0c808c8a80b152f644448cce672cec0a62824e2740841341786c972b14ead350f5704f970318110112661ad08808a1552c8019a34c03c9a8b290b91d2549a461833a8dbb4385b644dc460066264b245404424978752002d08b30d020f6a864b6480c92d52cb62e63914e6194ecf11c0189995949501091219d54800b422cc0c603baa19621500a4b3598ac53cb2dbd02db33c47092430a662cd68f194444506a6b26b542c81005752ec64d033410328a6196f38af29764cf4992001cbb22aac032b9d112308190cbb0aa145caa52903dcd31c4b9b3d8c562455c3f00cceaeaf4a14b0664c8420642ad2348986d527481116ea508336536ce6f76b2fc3aaaa9cd34001b2332910c88190d214ba03c286452bc148b1e53a309cdd5cc125c100eae8accae0c6c874a4430e0642a24d296f52d16d414512a62f698719778ae529045040028949154940189110ce52a61add85c6e215c08c624c41d4252f14f212d886a1e49ab1ee6ea16a4da58452554244430593a8118a60231895167059c4b10340a297568b6293a867a887b80010494048000492969869e2266f10da454a72194d0061d025c68ed5888e959ede2609e28491509182099984419da5296e0cd6d5e5e8084d0c54a61183180e4615225eb2c95eb2eae6ae1c72684443456355522057504a9611968803219a2137084594501828b69a7cb3c7ba6a89672c8c259a1524899460005994d25e5e18d0048e6895022c258e8965071d62a85e10eb2f1edcae384825995d56aa9e114950189110cdc66e5c08c6d8c631d954290210e689ac7260b25c6b2ee30e6e60002877666446754234431a70231815a95b00592641846a531a8b3729b67a8bc988228d101895619f021ad28ccd1c5de40945850ca2e530294eacd41905e60a0725e609a5ae30 []
private def s3 : State := ⟨[3108,802,225,31],(readVec13 [0x900c6022811108844412203090844421210505082441120850308142a41510a5052426413109504a41a40d106503241640b10550,0x1440a104a024812206403101840a80520289a00c806203081810c04600b003600a805202881410a04500a8032809204842411204,0x5202841410a014c02501220908480a24111088242821210846803201840c106012c01500a2050828092409104822281120884290,0xa80]),(selectMasks 0x37effd03fffd3c730f80 initialPairs)⟩
private def t3 := readTree 4 0x5440003440055240004c40044c40002c40054a40002a40053440002a40073240002c40042c40002a400a2a4000f2805803 []
private def s2 : State := ⟨[3108,802,225,31],(readVec13 [0x828412208904281840a1520a8852829213209884a82520d206883281920b205882a8152252128894249424912448c84622309150,0xd006403101840c086023005801b005402901440a0850228054019404902421208902480630114088844222091018484222109082,0x44121410908423401900c206083009600a80510284140492048824111408904421480a2050825012409103201880c20540290144,0x5402901420a08500a6012809104842405120888]),(selectMasks 0x37effd03fffd3c730f80 initialPairs)⟩
private def t2 := readTree 207 0x9440008a40078a20079240008c40048c20048c40008a400a8a200a8a4000a2801a4c800434800b22924a08402c4a508201625282800482200482100432a3000121200121100121080121040114ac40004c2000494000b92000b90800b90400bc0080490080ba400048c000b88800ba0080488080bd2053862aa223141226a0008a68530cef0c420a42a0834b95172c68ea9707752e6768c0878f528610002490005c84005c82005e00402480405c44005d00402440405c978476663325595781675043120967516385306848b9a71254a16a2498724a92a3b88621200121100121080121040110800001a8889a461a2a5b2a8111110d5dac53cb49588140ac422e51e4da3b23d1abb0109b064b2b98d01088009084009082009044009042008a4000020d44692ad2a4b31008888acdc60de5949c4226068921330c986511ce569419cd82d59452a708420048410048280048220048210045223486f4cf2ab6cb94d6d9910c4504e8ee0028406a4e02a2ce5612b96952d790788c7290f93477570734841400241100241080219492505001b04201a4548100689902429553376788a177156b080780431228562815307b3ab9c7416a9bb4a5645a8c698ab3c79624080344829930435a2ac8c40cbac29c81209b3c95c04c282ce11d0bda30a5d2d611b394232d0c5120401b05001b04201a6409165d48d99a5a22a865ca010c4946ac181cdea5b10aa460d5a131cdd2d6d1e54ee22090200d82100d232e6f2aa48cc0cf10aec00606824a208ed0b21034cae526e90c748a574d3063350570c481006c14006c1080699072702544668a67835516962024135190767a0b864658329a17bc895c9b38321a54b88a2220032208030880311aaaa233c3cbddd0b43b44012099ac10482a543238d4b3d10c18c962d4ddacdd21bc7105001a2414901988d55a1dd9a25d594a410c4a066d32982594d68108e25c69cec572529dd1a16e3050820162541100241080211492518001710401710101664062ec210000ca4d1088a8cd642668c65d95a5d6ced04108c8722e69d63118d2b2008e16e9c18a6890400b90200b90080b88200b88080b5308872cd24aab30cd0ec08426214e928d2c2112e4b506a434c6d6e50a86e474eb00481005c80405c60005c41005c40405a948379a64245097661587504032142603391984607b8aa518bc2c59a356758a15627b88240202e30002e20802e20202d0a444434aa123a9b3a88b318198190a149d43458228b6034d9d3aad394bc28bc4b22950c6118001710401644dd1d52889a021d8c4e9540a641084d9651ec42080d626d2a25f2ad855e9a48f158689e308033469a2a55557988667777538161032142073135ca980bb6b91749ba25a6347456188924a962088012084010888d1bb334aac2abbc434d0b442d52209902104520abb13c5db4a581ce1da9e2d3da9a0639484b10440090420084450101e188ac4e1a565a110cd9c95dc4c94280c9c2c5c9852db310e2dee569a2af0aa565aa165849249249288200d1292aaaa85591233443c8b30cbe19919b80190a51a82c08594b445ca558cbb664bd444ae161a33925ce000e6d0aa9104ec22aead40b33206428372810eb03452d094e6d78546ea6b24d873564c31c2c08a03329acb4b93315420ba9b80992b2380cdb4adb046649541b91bd2450a3d0bd21d948110401a24111e5548c9a19d6a5d95a20c10c49c629181482426cda285ee64d6990a18e9149e6ea2888200d12124d14c886a152e2af0ae8eec0482626ea5414c8e11396a572cf3702b4e4a87150c9631844100689492687643451886a07970514769312304051b282894a15a98376ab05cc36c7ab3b2ca65b9922208034483bbb8129a1b2cb4c52d0b29c42ba0120989403b4e3842b345a14d58e2b58a4be2515d4d9c4a04f340cc484ad2ee2cd302a6466e806824ca61472d04ec0e168b7343903968b50ea90b37512400322b391134b9433ccbd0199925bc440218a8d1a4013934c54e3438acd3260bada194e5dad0ccd0a22220e8ccd5c959d0526d602d082404c098529ee4e0a80dd2daf16e58696469da895ca251cd4668028217111b0527000ac51a369348094a6217317066c285a2375974b792515983a0842120032110032108030ca302278b6488b555963138a994499507802413129862560863c0cc7bc8196ab51a6a74a2b3c47a9a020dd955199199d455d264e00d049e8a40d95940258d2a25c496ac5d618a6a1d2861084800484400484200432829a8c504448184d0001b0da862dca5e496032dd68508501df120a594ee9b114cee5866a0ee25854527433767655a88648704312150835603596a92471c89b6a917a862394a28b8000000332286490e08a22c32d46444519d25968ca441de1e0ace22690496d1a8d1427041596cca60776779a8992555b8006b3615a014648945b1423032061755c9c012c74a763b8c4a58b6a9ba89823ba0140521ad362ad3bab34c4b5831112a2888a02109b995083e329405e5a544de29cba533414d8c1cdbcf00068b4eeccf10a5622cd32e50872084262ac412114d6330d68f87654b4978ee859276eb1c282100b12a10402c4a822004821004234066918d10b8b4aacd5537032ec444a4e110e2eee006428850e6a6c10d56211856e3336d8b58b2d6a68f9369564421002420802411002410802213934306625258558817a99738858092004213768b03546081a17924ac9bb45a657c95ab62a7b19a2088012084010882a23564d55d83b1b892ac323bbbc544140218934bd42486528365a91b8c4a98dc992654208cdb2cf090041acb34ccd3429608bc3da9bc9bb35b1a24550190a28b82055344e0dd4a3c196615d313e2b59a5e4a8d40006694cd124aab0e2d2d14eeeb2d07206428824f700a0d2e34b855370f96a6cb71669285432800221c5354452aadc88c33834b2c3bb021099894d382a2c48bbdd344d959532b5ada1c1948ca0a08402c4a508201625414002411002410802195180009090009084009082008856200026100024a0005c90005c84005e00402480405d20002460005c44005d00402440405e1029c31551118a0913500045342986737862105215041a5a8b963474b8ba9739b46043c7a90308001248002e42002f00201240202e22002e80201220202e0ca2343b3992ac2b3438a821892851a2a04358ac93d4489d98d43e2b3924d4b39541109000908400908200866a2980ce9d5165560ea648c45165d9adc59080c859d94dc66a0c1209ee72f122d433168eee502268842004841004822004821004420000106a22895694452a80444566f106f2c8a4e21730344909264c2f4e774a0c26c136ca2952c414002411002410802194d4ccc47044aaaeb2f08f556222685144e427208a0304cad042976b5876f520937126b8ce714980f3c414006890524066235568796697a5652043127819b4846076b0573249ca1b3a1ab853796837861411002410802420805994904ddd4ec89a6215d9011955e0a224731244c81142325e1b04a9146ceea5da824d9ecae4d96ac942788c000b88200b22022204c00068d4372ef6680a8512b506ae2c28c10867446b34f0524f4a12e42cc0f0c4819a535142aaabc4cb33bba9cb08190a4103989ad93c855340da658d31a3a2d40cb1244710440090420084401cd25566619989c5562018a25600c851c51a601a96486226adcf12ce8d5ecb0dac9d06384924924a2080344a4934cc9ac392a93d1bb8c32a89cc010210b18d2dc82402bb1dae125589b2643a4d4644b391d4910a6b0f10ce06e4c228ccaa06428c28b2ae12f002a0d4f2765885731468550d583040088881280013922aa54428139b3ce245b8d2981289cb13a4d2db448d35820e4c01244080868caa4cc4cc22b2af2905206428a214e8d0ac32e065936f15874ca775671725031000c3584b80021231113b9a5b850ca9c21ae48a138831223cc51b5ab3b55a813c4501b45110401a24111d5548c9a19ea25d95a0c10c4a5c6011514a8024da605ee8ea0ae18e52e9d8a61088200d120eee0cc686acb10cd02ac10e04826a2514f32ce10c350a8f536836744a857292a750c4410068937577026343568a7716815939974024135629079a683760b045b821a6ab47548291c5a88e04e244ac0448901808a9812c48d4e55e101d94d2acc58912a4861c2db25e1a546a6169a3000000818aa321344122180223a91447695c8572b4036a4247a861593b965680b9b039185a921ddde2d64d2559a29556a9851580c06004c926ca8c5d801296daa4520eccb1e61b31cb1661e5084800c84200c22000005828452248ee2224e811706f7426d2b08ad14609524e266f72c4a950ecb148c16432af2c4240024210021128748652421366890450586725cba33710264091c763b29361ba540b89cb9a8541aa7cc5a92001d0e19a209555c59da826549a2dc1084e84e4a016da1c6964a1d2a712d194a2d25eacc64081748655a663566a975792859964b0a4a143207239b08615615bc143872abc4bc985b70a03279815aa5e102ae59d6201999d125cc94c96810c846e19115c1819c54ee1aa0ae4d6a249e56a4ee8a608c2aaa133c7a3106642055104420330220110ab897656548382b4193b0216574ca19ca65843c77c921a420ca931661f2000000002d451108ccc88844662ad5a5c2d0ce89445eaa6d18a06d9de6e15a610d4859e90 []
private def s1 : State := ⟨[3108,802,225,31],(readVec13 [0x82441120850308142a41510a5052426413109504a41a40d106503241640b105502a44a4251128492849224891908c446122a1148,0xc806203081810c04600b003600a805202881410a04500a8032809204842411204900c60228111088444122030908444212105050,0x42821210846803201840c106012c01500a20508280924091048222811208842901440a104a024812206403101840a80520289a00,0xa805202841410a014c02501220908480a241110882]),(selectMasks 0x37effd03fffd3c730f80 initialPairs)⟩
private def t1 := readTree 72 0x200714400e2522c80041291a40029a2002a64002164002a1492848004842004841004329500402094b1000129000168200170020128020169000118a419000818400844116ec95888b280a1886284462c00125ccdd06c9a948412ad0ad62a4dda5da15a6dc422596054c2700c2004122222286d740000146c8a8864f30caa242197052944612e8d752f06a6e15280ad1694a71808888bacd4198000059cd45b1192a3c94303a08262da19b28b3d954e2b2bd59c4960c54a9b14b141000b40200b40100a640000210526288c4cdf24848852cc15e59a9d40c420956510d1c4aea3122465e8e04ed88ae1b260c00804a00805220cc6cb6844b0e0b10d2cc8288aaeec40642352ed17304c0f56a19263086f74b751246e972a8595383ab1a8c211544d8d45d2cdd63ba322e2945099003e4ac09b15be4e089c534ada5a1cada3c125303a0352088890f0aaacd274b66a4e8530f2ce7250c0642212c9500b6c12eb4e5123976ed909794b6709584a3544421002420802111111137cb6a200000a68aa922256515507b3794485b310016a23a36a76529bb589697b5878c422984ca421040104a4000009637264446266cf4cccf6242d8114c736912aaed2806212c4848c516e38b4790f43072356798f4a5540111109d988d38189a2addcb800ae11c244b33d4a11da0d8124a8d9a8c353ac3cd45004153e304d02926354222ec092604c000544884142b0f66ec18b14c204aca8ae569270f2c950105476982733024034493a79556b6bb045624a655177b022b47190321682c90ba590515875a341879b83a273cba2bac7698cac294e80ec9e2201a25549da91d25458d80c851466ea2d4250601430da689ed8f1d5ee18928711e604a1080121040108a540100825620002520002e00402500402d20002294832001030801088244d94311145012b10e6088ad80024b99b0a659352908255a42d49bcbb4290abb42cb053c184c01840082500cd589e1d01dd6998a51180c856468c4ddb00992242c993226ada0e691ed44a695220111116855b9b0000075a968822354792ac301410858542485673ba9397c6786573623ab629228040168020148c81a252a93b1341b34bca0bac2a2201908b865232dd4a024149b0d5963ab29db9b2c59455bca0086442ee2231002d872466ce000764c42c934ab915242e88260d0e96c725534f0c770f80d6a58a13c322243c2cab341c2b1c93a124b8b19250190ac01d2405abb306394d0dce0d34ba653d258892dccd108200825d4d9a8e28aad1151119a5a20b05d5581200dc0c8472e4c19326a1c2f14c85e60aa71611992d5ca1e969002222c6564bb0111178ba59400035cc2916847893a539672152170c7456834a94569bb81268c00ab43a41a201d4919261d8c0cd589125e00c8454d921d1c1981ee268908e69668e169206495c66304c80042c8005232ed0f0eae4b8ad14d20aead31288c66a408622412930874041784ea36d156b785350942d46eb934451004c5100411999997aab8a4a666750065385288837560421130289ac7a680796b125274b3459235491637cb59a00e5d11dc95a200d49191da191c0c84561e610dc1819c0a629ccaa50d26a2950649946a30 []
private def s0 : State := ⟨[3108,802,225,31],(readVec13 [0x822410a0610285482a214a0a484c826212a09483481a20ca06482c81620aa05489484a2250925092449123211888c24542291144,0xc406103021808c016006c01500a405102821408a01500650124090848224092018c045022211088824406121088842420a0a1048,0x4242108d006403081820c025802a01440a105012481220904450224110852028814209404902440c806203081500a40513401900,0x1500a4050828214029804a024412109014482221104850]),(selectMasks 0x37effd03fffd3c730f80 initialPairs)⟩
private def t0 := readTree 169 0x801a944000128c90000b10010b10000ca5440003440055240004c40044c40002c400534400072a0500004a5208001088009082009088000852a0080412a8100004ac40004a40005c04000a04005c00804a00805a40004728490000310010310000ca4288000245ad114e164a6e1855ddda9990915544c811e011d5aa505d9685aea0c0b0e272c828e328edcb2e4278655077784666a4a6386272550321419035a7654706506a824391b238a947a1a9b882b918e02111a565ada1dd8d980e1c8916940c8514a5c1a421885d64320eadc50ee0566b04d2ad71eea58402a5286633770777965a84444160231519b8b78606a43406a291c58bca26959317c8b453ca96301000281001680401680201508041a35d2b3308bb4bb1e455aaaa913d0018920cd03283290a92e41cdbd241e3d25ce41ba4c1245cd0180100940100a452c4000412aeccc157828956ea088eee2d2c6ab187204268512c98f490a0e181753042b975122e58a4d663356b403113ad28c3285545c24dba2a99b38109a30595294a9b01ae4dc320bd4b8c26595bd29a0bcc900a2e538442c07262cc23540004886b308f076e72cc420ab48125690e2d4779908d6e0305412825808000261a0d816662914b141318e199a61e29445dd800c8509e582684195f1c62d4d30a694e32e892f0d2e6adc6a0776709914b550228a7864a995556336021341897097ac85059c071a6c3b4c3b61a8932b48a4598109200006200306200019b9924076a368886620b54446371750231495098c5ab47087c6c7b1235a16329caba5a91a41941011121a09540cdd99e2954580c8508c610da429956816a1c724ae5e1ae9c91e6e5618540100825602000502002e00402500402d0200029b795073549476a03448686227555811803214689b40642c2500a738b1c979b13a6ca53a7b915ac99e30020128020148c9a301bb12294283d4ac4cb3388b90190a41dc85584e43605123a8dc22bb0cdd0ae5d2b1544a0ee6a146a46c4720d0f496eeaaa31724700842d530e008cf92b8084d350278650336c8b68634b713842080209492560000b41000b40200b40100a8553dbbe64e55132ccb64b9d523c42b28009902118c3ce5538c0c054d9b2a13ce1db22db2582ac1204f000689152aaaeeeee6a84cd1220642842c0a0f47290ad2f1847691237594a6f57024ad318504002d00802d00402990747803362527575aa74866661770321413a83a046890b092845a1bb259c4a9759ba26b919228040168020148a02223baabb40cab9c81b43baa933801892109d04ad342843b2d964d309c4dd60dca52bd3594b140100a2661e225111e4d998869ad55c4e4102a21c94c04d0ae19166d09b09a9c41a0e466b2dd7169e69f0270003967377b4285a74485b88266a51160350321429a8047048a9c616735c6b29839ba55cb5c196b19e29d115661589d800d9dcd9121561d5a2640c85086e5001e92049640e3269a4ee8632cdab2de096e704a4100004a540800025580002e02000502002d00402a1418800025c18d1da219d495620d02a70a699ae96c40c85329e42201c94558405aacd25d4a4eeb13226dcaf116808b3b475a79900374862255581603214710a9b05ca98956567238514327c8aa66ba1c6498e3010002810016802014c8210a81098010a36522963851e51ccb43ca8db29b0164a031196542d8e0c1d23ac3c1c838ca4b140100a24044440910008ce112858f100cad1f244a196691618690c061cc24e4acdb15d8a69eed5cac15f2e705808000256639e52c2a43935c4184ba3c12a2a88b30190a0b4865ae502b028a93cd1a5e5439dc9231354dc8ce1456c8f30b6d040b2878748eacc2204628ce16d340a2b83072b048f4b6558f09919567311c1189e5d4b300003433b14d0910a232c4a39dc3182c4a96352855b89a161a0d4bc580dd38480c0cce4ee88b106f2a054a6774d11233537004826a330cef887010800f57242b974d38a558c286b574063b3842c9ab5d12a233b31161acd64c5d32b98218940a03a031965d285d33cc0e2ca9c0d5e5b948cc65209424002420802114a8020104a588000948000b41000b80100940100b480008c520c80040c40042292094746278376b5556c25b999a4466702314ba814520c640b5697bac531872a183892c718683ba9a01d1622269a594d81cd8915540c85184e282601e8959632de4924dc6eada712044992a28955777784666036a386292550321491078507b54a0659a8249b1c348a761a9c7b26a18a02111a156199ddd8e580e5c8916540c85294a1d1942d8a9d41a0c6e690e6f060e53066de86480c4004134ec692b30ef000c69104ea4aaac06428c2143619174eaeb3052d4924749718718c24b68d20088889d4ba2200000424bb631211ac493d330a88021daa231d9c164d3c5bcc50653dcd1b149141000b40200b40100a64a4889d191d9cda6995ad60dd011022b0454c0aa46c9905d325ea16c268f19600ef2160ad02b1e270c00804a00805228f4cc10708884aea192eee4d6ca2b5922c0064290796d10f404b8f6054d22eb5863270b2d703692b40249031c3052cd1252daba2341b3344bcc288bb8190a513e3249d832bd80ad41dc962dc614de1a50e650d00ab2ea0d12c44f94886660aa312f43048026ec8449807758b5340d6319378d02b22d0f6e79241899dd144c00001db6419490910a5c2b4a38d2b1812992412a338dcd1bb2544c5600bde38490048c2ee23160228532444f160014886b314d7872a2f2e240a4a6f5698d8c9470f0926c0d61282aa71a048495338086719857b6484422601325a369a0492074c342c9a716b5861b57b3cb8b52961011121a09540cdd99ea954580c852c8c610da4259568261c72ca9e1a5c91e2a56080847b829545336025577a6789b84197c8aa2430231576a375ba5903b098214ac648b2c9a3c6417b96c1a62104010488888adddc9e460000061be334c11121a0b905d2bca3643da885e1b12d2a31b94d4b9d2445a00d119534540924ac00016820016802014ca4aab4c0f0c90f12206ef46aa22c8c5325406842ce738af6a03352c10e6529751945696c3184d719384c229d195b3802293c5999abc2823094c0865c85413561c2dd24933aa58b9bcd3190ac5000e6b114c4c908886c52eaec2206428c2b752090136cd02b46f85364e75508b658ca314504002d0040291078490225348667a7697535655b11702314982b92609516077846a3bc4318accbab9158ab9228020144804443a123bd3332255de5a41ab4a1d00109aca10e05203cb4343d4b18a90ad6190cad9abdccb0ee6ee172a8844ca06d0f535358aaa22d8f40642902592e0b096a05835726ed1934c79704c8b0833844ccbbda1ad2b03bdb1341b23a220bb2281289c0b164d844024b265109c4ad15e0d5e4dba29d4c0a8200144a9682bbb543666a0846976a7375555811023149870220b69a5065cc4982137a74831bc7c95ba9615958e1499c010d9909555e180c85218441e421aa5dd6a4d21eca90ee70ae07296080111042400323b87b31b5064294a387596a132817410b28308567a9b264395a574a6a98c0c90008b200148cb3832bb432c245bc92019a1ab3412cab8219089b55e4485504e28a413dd3ad9361dc56393e2ccd0a52000e92000b104004ca644549a91988a716c867a43337305c9222287a05321430241bb0683aa59b7c86165cb79c71ca29a8b6a4000001526d444c9510909c0d888633044654e25ed90a84160ed050d9609e6af1e629681d9d25aa68911679384703553588064227706521435801a297b7a681468a2385941a74792380199c151e89a2008ad660dce5d9664d121d959410c484d2c9282f20141e8f1606f25a892549dad9e24688 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 4 0 s0 := by
  have h7 : Valid 4 0 s7 := checked (dict := table) (targets := []) dictProof t7 s7 (by decide +kernel) (knownNil 4 0)
  have h6 : Valid 4 0 s6 := checked (dict := table) (targets := [s7]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownNil 4 0))
  clear h7
  have h5 : Valid 4 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 4 0))
  clear h6
  have h4 : Valid 4 0 s4 := checked (dict := table) (targets := []) dictProof t4 s4 (by decide +kernel) (knownNil 4 0)
  have h3 : Valid 4 0 s3 := checked (dict := table) (targets := [s4,s5]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownCons h5 (knownNil 4 0)))
  clear h4 h5
  have h2 : Valid 4 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 4 0))
  clear h3
  have h1 : Valid 4 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 4 0))
  clear h2
  have h0 : Valid 4 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 4 0))
  clear h1
  exact h0
end SupportCertW13_H44H131

open SupportCertW13_H44H131 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H131 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H44H131.solveLeaf _ initialCheck_H44H131 SupportCertW13_H44H131.v0 L hsize hlin hL3 hhas
