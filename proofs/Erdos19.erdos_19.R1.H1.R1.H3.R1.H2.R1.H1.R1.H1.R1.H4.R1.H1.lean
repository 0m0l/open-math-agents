import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1` (`n = 13`, two disjoint 5-blocks).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H1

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

end E19MaskW13_H1

namespace SupportCertW13_H1
open E19MaskW13_H1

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
  let out10 := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if c == 5 then (if m == 31 then 22 else if (m &&& 31) == 0 then 21 else 20)
    else if c == 4 then 12 + out10 else if c == 3 then 4 + out10 else c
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

private theorem b5_encode :
    encode (univ.filter fun i : Fin 13 => i.val < 5) = 31 := by decide

private theorem b5d_encode :
    encode (univ.filter fun i : Fin 13 => 5 ≤ i.val ∧ i.val < 10) = 992 := by decide

def startPairOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [992, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 992) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 5 a != 0 || a == 31 || a == 992 ||
        !(compatible 31 a) || !(compatible 992 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 992 p) || edges.testBit p))

private def maxRank31OK : Bool :=
  (List.range 8192).all fun a =>
    strip 5 a != 0 || (decide (rank a ≤ rank 31) && (rank a != rank 31 || a == 31))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank31_bool : maxRank31OK = true := by decide +kernel

private theorem maxRank_31 (a : Nat) (ha : a < 8192) (h5 : strip 5 a = 0) :
    rank a ≤ rank 31 ∧ (rank a = rank 31 → a = 31) := by
  have h := maxRank31_bool
  simp only [maxRank31OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  rcases h a ha with h1 | ⟨hle, heq⟩
  · exact (h1 h5).elim
  · exact ⟨hle, fun hr => heq.resolve_left (fun hne => hne hr)⟩

private def maxRank992OK : Bool :=
  (List.range 8192).all fun a =>
    strip 5 a != 0 || a == 31 || (decide (rank a ≤ rank 992) && (rank a != rank 992 || a == 992))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank992_bool : maxRank992OK = true := by decide +kernel

private theorem maxRank_992 (a : Nat) (ha : a < 8192) (h5 : strip 5 a = 0) (hne31 : a ≠ 31) :
    rank a ≤ rank 992 ∧ (rank a = rank 992 → a = 992) := by
  have h := maxRank992_bool
  simp only [maxRank992OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  rcases h a ha with (h1 | h2) | ⟨hle, heq⟩
  · exact (h1 h5).elim
  · exact (hne31 h2).elim
  · exact ⟨hle, fun hr => heq.resolve_left (fun hne => hne hr)⟩

private theorem solveH4_1
    (s : State) (start : startPairOK s = true) (valid : Valid 4 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 4 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (cap : ∀ A ∈ L, A.card ≤ 5)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁.card = 5 ∧ b₂.card = 5 ∧ Disjoint b₁ b₂) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hb₁5, hb₂5, hb₁₂disj⟩ := hhas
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
    intro a ha
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    exact ⟨encode_bound _, by simpa [label, count_encode] using (mem_filter.mp hA).2,
      by simpa [label, count_encode] using cap A (mem_filter.mp hA).1⟩
  -- Build permutation e2 mapping b₁ ↦ {0..4} and b₂ ↦ {5..9}!
  let T0 : Block := univ.filter fun i : Fin 13 => i.val < 5
  let T2 : Block := univ.filter fun i : Fin 13 => 5 ≤ i.val ∧ i.val < 10
  have hT0c : T0.card = 5 := by decide
  have hT2c : T2.card = 5 := by decide
  have hT0T2 : Disjoint T0 T2 := by decide
  let e1 : b₁ ≃ T0 := Fintype.equivOfCardEq (by simp [hb₁5, hT0c])
  let e2 : b₂ ≃ T2 := Fintype.equivOfCardEq (by simp [hb₂5, hT2c])
  have hc_rem : (univ \ (b₁ ∪ b₂)).card = (univ \ (T0 ∪ T2)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint hb₁₂disj, card_union_of_disjoint hT0T2, hb₁5, hb₂5, hT0c, hT2c]
  let e3 : ↑(univ \ (b₁ ∪ b₂)) ≃ ↑(univ \ (T0 ∪ T2)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc_rem])
  let gfun : Fin 13 → Fin 13 := fun x =>
    if h1 : x ∈ b₁ then (e1 ⟨x, h1⟩).1
    else if h2 : x ∈ b₂ then (e2 ⟨x, h2⟩).1
    else (e3 ⟨x, mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim h1 h2⟩⟩).1
  have hg_inj : Function.Injective gfun := by
    intro x y heq; dsimp only [gfun] at heq
    by_cases hx1 : x ∈ b₁ <;> by_cases hy1 : y ∈ b₁
    · rw [dif_pos hx1, dif_pos hy1] at heq; exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
    · rw [dif_pos hx1, dif_neg hy1] at heq
      by_cases hy2 : y ∈ b₂
      · rw [dif_pos hy2] at heq; exact (Finset.disjoint_left.mp hT0T2 (heq ▸ (e1 ⟨x, hx1⟩).2) (e2 ⟨y, hy2⟩).2).elim
      · rw [dif_neg hy2] at heq
        exact ((mem_sdiff.mp (e3 ⟨y, _⟩).2).2 (mem_union_left _ (heq ▸ (e1 ⟨x, hx1⟩).2))).elim
    · rw [dif_neg hx1, dif_pos hy1] at heq
      by_cases hx2 : x ∈ b₂
      · rw [dif_pos hx2] at heq; exact (Finset.disjoint_left.mp hT0T2 (heq.symm ▸ (e1 ⟨y, hy1⟩).2) (e2 ⟨x, hx2⟩).2).elim
      · rw [dif_neg hx2] at heq
        exact ((mem_sdiff.mp (e3 ⟨x, _⟩).2).2 (mem_union_left _ (heq.symm ▸ (e1 ⟨y, hy1⟩).2))).elim
    · rw [dif_neg hx1, dif_neg hy1] at heq
      by_cases hx2 : x ∈ b₂ <;> by_cases hy2 : y ∈ b₂
      · rw [dif_pos hx2, dif_pos hy2] at heq; exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
      · rw [dif_pos hx2, dif_neg hy2] at heq
        exact ((mem_sdiff.mp (e3 ⟨y, _⟩).2).2 (mem_union_right _ (heq ▸ (e2 ⟨x, hx2⟩).2))).elim
      · rw [dif_neg hx2, dif_pos hy2] at heq
        exact ((mem_sdiff.mp (e3 ⟨x, _⟩).2).2 (mem_union_right _ (heq.symm ▸ (e2 ⟨y, hy2⟩).2))).elim
      · rw [dif_neg hx2, dif_neg hy2] at heq; exact congrArg Subtype.val (e3.injective (Subtype.ext heq))
  let g : Equiv.Perm (Fin 13) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
  have hb1_map : b₁.map g.toEmbedding = T0 := by
    ext y; simp only [mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; change gfun x ∈ T0; simp [gfun, hx]
    · intro hy; let x := e1.symm ⟨y, hy⟩
      refine ⟨x.1, x.2, ?_⟩; change gfun x.1 = y; simp only [gfun, dif_pos x.2]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
  have hb2_map : b₂.map g.toEmbedding = T2 := by
    ext y; simp only [mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∉ b₁ := fun h => Finset.disjoint_left.mp hb₁₂disj h hx
      change gfun x ∈ T2; simp [gfun, hx1, hx]
    · intro hy; let x := e2.symm ⟨y, hy⟩
      have hx1 : x.1 ∉ b₁ := fun h => Finset.disjoint_left.mp hb₁₂disj h x.2
      refine ⟨x.1, x.2, ?_⟩; change gfun x.1 = y; simp only [gfun, dif_neg hx1, dif_pos x.2]
      exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, hy⟩)
  have hlab1 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_map, b5_encode]
  have hlab2 : label g b₂ = 992 := by change encode (b₂.map g.toEmbedding) = 992; rw [hb2_map, b5d_encode]
  have h31_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hlab1⟩, rfl⟩
  have h992_in : rank 992 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨992, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hlab2⟩, rfl⟩
  have hfirst_mem : 31 ∈ big := by
    have hrf_big : rank 31 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', _, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h31_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
      have hne : rank a ≠ rank 31 := fun h => habs (h ▸ hr')
      have := (maxRank_31 a ha_lt ((strip_zero _ _).mpr ha_le)).1
      omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hrf_big
    obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
    exact (maxRank_31 a ha_lt ((strip_zero _ _).mpr ha_le)).2 har ▸ ha
  have hsecond_mem : 992 ∈ big := by
    have hrf_big : rank 992 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h992_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases ha31 : a = 31
      · exact hr'not (ha31 ▸ h31_in)
      · obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
        have hne : rank a ≠ rank 992 := fun h => habs (h ▸ hr')
        have := (maxRank_992 a ha_lt ((strip_zero _ _).mpr ha_le) ha31).1
        omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hrf_big
    by_cases ha31 : a = 31
    · subst ha31; exfalso; revert har; decide
    · obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
      exact (maxRank_992 a ha_lt ((strip_zero _ _).mpr ha_le) ha31).2 har ▸ ha
  let M : Model 4 0 := {
    big := big, small := small
    bb := by
      rintro _ ha _ hb hn
      obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
      exact fit_label e (lin _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1 (fun eq => hn (congrArg _ eq)))
    bs := by
      rintro _ ha _ hb
      obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
      exact fit_label e (lin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 (fun eq => by subst B; have := (mem_filter.mp hA).2; have := (mem_filter.mp hB).2; omega))
    maximal := maximal
    bigCard := by rw [card_image_of_injective _ hlabel_inj]; exact hL3
    ge5Card := Nat.zero_le _ }
  simp only [startPairOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
    bits_mem, Nat.shiftLeft_eq, one_mul] at start
  obtain ⟨⟨⟨⟨hfix, hordered⟩, hbound⟩, hcover⟩, hpairs⟩ := start
  have coversBig : ∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options := by
    intro a ha
    by_cases hfa : a = 31
    · exact Or.inl (by rw [hfix]; simp [hfa])
    · by_cases hsb : a = 992
      · exact Or.inl (by rw [hfix]; simp [hsb])
      · refine Or.inr ?_
        obtain ⟨ha_lt, ha3, ha5⟩ := hbig_bnd a ha
        have hc1 : compatible 31 a = true := M.bb _ hfirst_mem _ ha (Ne.symm hfa)
        have hc2 : compatible 992 a = true := M.bb _ hsecond_mem _ ha (Ne.symm hsb)
        have h := hcover a ha_lt
        simp only [ne_eq, strip_zero] at h
        rcases h with (((((h | h) | h) | h) | h) | h) | h
        · omega
        · exact (h ha5).elim
        · exact (hfa h).elim
        · exact (hsb h).elim
        · rw [hc1] at h; exact Bool.noConfusion h
        · rw [hc2] at h; exact Bool.noConfusion h
        · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc1 : compatible 31 (label e A) = true := M.bs _ hfirst_mem _ ha
    have hc2 : compatible 992 (label e A) = true := M.bs _ hsecond_mem _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 992 (encode (A.map e.toEmbedding)) = true at hc2
    rw [hij'] at hc1 hc2
    rcases hp with (h | h) | h
    · rw [hc1] at h; exact Bool.noConfusion h
    · rw [hc2] at h; exact Bool.noConfusion h
    · change encode _ ∈ s.pairs; rw [hij']; exact h
  have hfixed_in : ∀ a ∈ s.fixed, a ∈ M.big := by
    rw [hfix]; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hsecond_mem
    · exact hfirst_mem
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

end SupportCertW13_H1

namespace SupportCertW13_H1
open SupportCertW13_H1.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcba4321098765cba4321098765bca9867543210bca9867543210cab9875643120cab9875643120cab9876543120cab9876543120cab9875643210cab9875643210cba9875643120cba9875643120cba9875643210cba9875643210cba9876543201cba9876543201bca9876543210bca9876543210cab9876543210cab9876543210cba9867543210cba9867543210cba9876543120cba9876543120cba8976543210cba8976543210cba9786543210cba9786543210cba9876534210cba9876534210cba9876542310cba9876542310,0xcba4320198756cba4320198756cab9876543021cab9876543102cab9865743210cab9857643210cba8976534210cba8976534210cba9867542310cba9867542310bca4321098765bca4321098765bca9876543201bca9876543201cab9875643201cab9875643201cab9876543201cab9876543201cab9867543102cab9867543021cab9876541032cab9876541032cba9875642301cba9875642301cab9865743120cab9857643120cba9875643201cba9875643201cba9786542310cba9786542310cba9867543120cba9867543120]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s0 : State := ⟨[992,31],(readVec13 [0xe207083821c08e02700b803e10f047813c05e01e887423a09d02e80f243911c84e4172078a1c48e22710b883c30e147093845c21,0xa1450928454217083821c08e02700b441a10d046813405920c886423209902c506243111884c4161830a1848c22610f803a01c80,0xc40e143091844c216107061828c12608b043610b045812c05601a885422a09502a80d242911484a4152068a1448a22510a883430,0xa205082821408a02500a802e006803201880c206083021808c02600f003421a08d02680b403910c846413205901c486223109882,0x2841410a045012481220908482240914089044422111048604282121088843a00c806203081820c086023009802c00d802a01480,0x810a841410a045012805220908482240920289044422111048814282121088842420a0c10508244112084c206083021808c02510,0x9084822409202900c4422111048814406121088842420a103050824411208504181840a2049022]),(selectMasks 0x3fee71c3fffdfe7f8ff0 initialPairs)⟩
private def t0 := readTree 424 0x1712000f11000710802710404708404f0a000f0900070880270840449f04001f02000e82003e81003e80803e84001e82000e42002e41002e40802e44001e42000e41004e21005e20805f2ba0000f90000b88001784002780203f8100078080038040138020224a644001642000641004621005620805624001622000621004620808610809614001612000611004610808e3428003424001422008c2200ec2100ee08002e04000d04006d02006d01006d08002d04000c84004c82004c81005e6a10006a0800290800a90400a90200a91000690800290401288401688201689000688800288401188401d88201fce12000e1100061080251080351040360a000e09000608802508803508403582000d81000541001d40801d40401f9d04001d02000c82003c81003c80803c84001c82000c42002c41002c40802c44001c42000c41004c21005c20805f29502000d01000500802300803b00403b40001b20001310002b08004b00407b02000b0100030080230040471c80003c40002c20005a20006a10006c04001c02000c01004a01006a00806a80003a40002a20005620007610007f289100049080009040108840148820148900048880008840108820208420248500048480008440108420238a0a000a0900020880210880310840318200098100014100194080194040194200094100012100112080112040179484001482000442002441002440802444001442000441004421005420805424001422000421004221006220806f304800304400104200884200e84100f02800302400102200882200e82100ea08002a04000904006902006901007e641000640800220800e20400e20200e21000620800210800a10400a10200a110006108002104012084016082017cc460800260400050400650200650800250400048400448200448800248400048200844200a448002444000442009e5208807a0a000a0900020880221490400088400488200488100488800288400088200884200a84100a8480028440008420098609000608800208401108401d08201e05000604800204401104401d41000540800120800d20400d20200d210007cc82000c81000441001c40801c40401c42000c41000421001420801420401422000c21000420802410802c10402f9890400088400488100488800288400048403084100ae608803d08203a09000608800204806108201e05000604800104801d04401d41000540800120800d20200d210007c99999911110888008b0519311a8c9a925dba2c34d52cc3a5b4a4535bac3a52cbc4a534504420162541000540800120800d20200d21000520800110800910200911000510800108801508201509000508800088805fc928a9940d1940c9920a19388041834ac55624be22bb922bb5d4c0934d5e091a5acb58e3b41d4aa34f08c10004c08000a0800ca10004a080009080089100049080020a484401e82401e84800284400082402482201e82800282400105221001220801220401222000a2100029824001822000422007420807814001812000412007411007504001502000482003481003480803484001482000f320800320400110400710200710100710800310400108400508200508100508800308400088400e88200e88100fe400851822d5651c4f2ae0da51c9448e18551c55cca19289cd965c590dc044100244080222222224444486b486f286eaaa86f60170c0d22a45156325028e71394c76f590d2e92b78a8e73546c8eb4820880789482202c84800244ccccc8888844445216d21e169e151e568016581acc84b0c4cac6521f1a6ae151af1e9626931ead1b29d261ab8811015411007488003481003480803448002441002440802248015440814244013b224728246a8246c8268201048a16738cb0ed2b0e2c95912454f36c62b58d4316e6856d4f1c2484403e84800284400064ccccc888884444515552629d259d261d001e141b0c488c448d6e92169ae725d3229ae126eb1d9dae6e631aab850400148400348080348400144400244080244400124401e24201d9222222712b4688886ee4440064ec0d428f438842e4730a8f6d1926cb572b4f70b16d6ac53124282000a81000241001a42000a41000221001222000a21000121005c9504401f02401f048003044001024017028003024000e4ccccc88888444019d45828ca08c46495262d1969e1d16ada5d16a5ae2c5229d5208325532443288320026311609547485851732489a5627816945a36b48a9179a7680118200094200194200099482202025222007a12007a0a007a22000a12008211007a09007a12000a0a009209009208807a0a000e11111143555437643864387b238baa00ab90241b55a1b5a19647362c953267985b83a72c7896a2694827a6104804904403c8922221199993b294c29434b4e434625d3803d4880aa499c23a49d93b0d1e2d15ac34138dd35ab8e2e44d0d5084444529e551994ac890ccd5920a20de8d58019e6c23064aa05a884d0d6db29ed5209f25daad1670c951f2e6b82137921378214421321388844495005876706b9848494a5a213bc9671326b5a932c59b75abba639c1241201141101022904403c4a44007a24007a14007a0c007a24008a22007a12007a0a007a14008212008211007a09007a0c009211008a0900979122221345174917391734900a58906725b56a2ba8b1937a526734b8534a76c483b6991683494120404110404505003d09004108804104803d08804504804904403e488888ba91ba11ba29a2913c4803d4c18328e5d258c34b924d6212b4d2bb594141e2b1cd345ca04666248c24b424a824a88908aaa6f36d540072d020e4694cb47152582f516caf36d491738f6ae832d78f50242200f41200f41801242201141201241100f41401c4120114110109284100e83000e82800e82400e82200e91001e89001e85001e83001e89002288801e84801e82801e850020848021e541001d40801d40401d40201d22001d20801d20401d20201d12001d11001d10401d10201d0a001d09001d08801fc802a190ab0645a51489dc1b3aa3d2298a328b9149a8b0bb1a1320a522854266628a428a5070a6e4452c72007092e20d5315864f308b6d94b758ce47714d68ca28cf57402a04001a02000a0100432b20000f10000b08001688001a84001b01000700800300401280401aa0000e90000a8800168400274a2410042210052240012220002210042110092140012120002110049244200c82800282400082200842200c608002604000504006502006508002504000484004482004488002484001e541000540800120800d20400d210005208001108009104009110005108001104011084015090005088001084013ca50480030440010420090220130210130280030240010220090641000640800220800e20400e20200e21000620800210800a10400a10200a110006108002104012084016082017cc81080912a8e6a8e6a8e64440022c15793951444ec50a8ec33068a630d2ee690c2b30a578672568b1c2a192a192a192a190020b054b4c543db8e5ba98e3559212de0d19a90de43151b8cb243b4c808c10004c08000a0800ca10004a08000908008910004908000888014890004888002ca414001412000229282000a81000241001a40801a42000a41000221001220801222000a21000211002a10802a12000a1100071450906529464a8a64c8c622200840f02b58cb42d302c4b6f0d472474f7888f2d70b567238e76ae313c2192a194a194219380210832dc4b0c0bbd2c23d4adc19948bab5129bc54a51e5b0b54dc60a0800290800690200690800288800488200488800248801a84200b24911104444495e6096a08ccc00958190dc60e452c4d09625cd1966af19e1e616ae9d8b0e15ae5e6850400150200048200348400148200044200244400144200024200b9248888222224af304af04666004e60c92629122962744d4ae692af3794d0f0b4592d50ad0ed74b34282000a42001a40801a42000a22001220801222000a12002a10802a12000912006111005e14a05000449a222111111cabc1d2bc002c18325490a49652109b3c4a62dc1ae30ba8b3d5bc89db43b0cd4a04aaa488846664eee002c42c0a868f06a8e7252a26f0944cb0957032d319743152d7910192a99221944193b802990b02bb243c20bd41c90aba411a40acb564b58c8e5d324b5c408c10004a1000ca100049100089100054a484800282801482401482800284ccccc88888444451555262a5d619d699d60012dc18c84a8c4c96e851aa62f165e32d29a16d2b1e1325ada721ec841200a1232712286882e6ee244426a44b54a92b600330c0d258956f844ea36af28d167590a728ed7076d594d1679501920a1950b9948b990b992c332225ad4cc8013a883235d24ce244a9c0e2db5139d5ae45bc309ae55bcb455d608a2000c4a41201b1290a006d10402908406d06002905002904802989111108888a2aaa1bd21c4d31c631c00254b831588a92cd0c9261d5c2b9b4d5ac1ba35bc24db5e39c352084803684203682801482401484888884444515550de8e2669911800ea5d4189c45094a86520ea6cee615a328d9dd924e2e1f1926824717246162818241524ab5577766389002ba9c037566788658a2a1b953841ab63935b148a39b934c1a4044444cccd111155548888d16d148d48d08d14019ea2c24688e5055ca28da632d1e9a59631ee0adaa5e632eab8c80003c40002c20005c0101ac04001c02000c01004a01006828c10004c08000a0800ca0400ca10004a08000908008904008910004908000904010884014890004888000884013ca4140014120004110043291040110840150900050880010840114c12000c1100041080221080d20880d282000a81000241001a40801a42000a41000221001220801222000a2100079904001902000882003881003880803884001882000842002841002840802844001842000841004821005820805f200420a748d263054f32ac26e8508ace474f0842ca6ce684a314ea90ce0190b3190aa990a2190ca23e3364a801540324ab5a2b4a19dac3d3490bac4d58d1ba45e38d4d945d3e0d20642ee642cc642aa64288acc991336ef6005460ec8d0eb2c8ea750a98c44375890a3672af4923751919752358230400130200028200328400128200024200224400124200082920a000a0900011484800284400045282400182200044101a41101a504001502000482003481003484001482000442002441002444001442000e3208003204001104007102007101007108003104001084005082005081005088003084000884034844034824035e400c4816251a091cea61d848d51c94c59219508c61e85960e51d449b0441002124266642a8a428e42ceccd2601953006ceb2d270b64e2b16682492756ac48f528356a4f14c832c1999b111112aaaa2224c3b408018d20192152a922dc4b8b65d3c6558b4d65b8cc34abc35cc0bcc064c2c64a2a6482865088aed95540054820c8eaf094b3670336d8a4730d6aee7530432b8e71752e33c10b1b10a9a90a1a10bbacaba633354801521832e2bb232bc159a4c560cdc23a948d45e18bdd445d498d2066666ee8ea444442222b0f2d4b0eb0e008d360642f84426270b4d37893178d48a8eb752d14838b30d4f4c23040012840032840013290440404a414001124888852cf4422250cb2cf22a308d666600474a09234283707448d970eb2d74af84cf7930f8b06cb0736f501321c1321b929a9324888aaacd440010bb3840abadad4c131be4d2325458a1cd5e1a64c1558a1b4e064932648d064aa648f4f0aab6c22200430e8134b0b6b8e2769930c4474f8d3093158cc2f54c29673c3d5cab9163c48a45e1999aa2b33088cba440011bac8298928b30d3ce45d2143d612da64534c2558e31a4dd50b0100070080008ac80003c40002c20005c10009428c10004c08000a0800ca10004a080009080089100049080008880148900048880008480248500048480038a484400a84200a8480028440008240128220128280028240010604202605000604800104806504406541000540800120800d20400d210005208001108009104009110005108003cc82000c81000441001c40401c42000c41000421001420401422000c21000411002c10402c12000c11000409004f90021059a4899788672137542a3163467129563587124a32548a154377010440244919992aa93bd14a21442321b3ab41b0048881a2aba3a9a5c4391b3c0d4cb15620db5c54e14dc29d58e3b540941000540800120800d210005208001108009110005108001088015090005088002c92220888942b94ab952d98280b25d0c3418ca19a13cc2a535012e35ba95cbd343a5e3b14c5ca04288426643104344335308f6ec0206ac906753168f0ac40ea87902574b26924f9577189596b2f34230400128400328400124400224400122400522400172920a0008949210802a1200091421019814001414019411019504001484003482003481003484001444002442002441002444001424005422005f320800310800710400710100710800308800508400508100508800304800b04400b04100b048002848032844033e400c841e616111da59cc852698c958549e0d2294c914e461e909459b0422005421005224a8a4666509248e4ccd108f260043220b0672b476ecca54ec99030934f68e2cb58f6ca735036934210802892222111143554374363558a47700ca7602581455217261436b8a593a49b6c88ac9976b129438ba9c0cccc88884445952595de59d15e6e2b2a480da084c60a05cd9d1672c1643119ed2816f12c066d9412802646254528482333273736665554840021a1063556385b346729c18a7b94a7cb48791cb8a79cacb914a40c850c85cc85cc85cc9622511171aaa8009a2c121e9165922a54dc5ad72484d5b2dc4e72d72291ea61869845100064900044523561b518b5cad4a3412aa9222119993313800bcc06299a289a2b43a1344e3d94d8d6540bde54e458cbdaa55704a2a4828462642e4d0928cf7150aa00553060a8696a708eb04c35366ec32f5638c6f4f0a9374d833c0a3219c1bbb8cc8d2c11ca12211ab9d313000962c824d9a3bacbd30c2d15d9630c41b2d5d38dc1e55c32d4088500048480008a304001302000282003284001282000242002244001242000222005224001222000b2921080ca82000a81000241001a40801a42000a41000221001220801222000a21000211002a10802a12000a1100079904001902000882003880803884001882000842002840802844001842000822005820805824001822000422019f20064352f30b09264348b02e6c4ec8624b2aec462914a8d06c84af6d82108028953774344536653864865a790032127b14c969a8745682179a356472a895a813a8b467a92b1596084148410840c841a68d999111f066155d91acd1dd2880e56284682254c82c8e2a550dadaea60268a3a7b36643984352444287825552665b5167003218a4968a8565644258bc9739cb17a2971cb3ac917bc74a19b01182000942001942000922001122000912002912000b948a2189e5d6954911a55e695aac888d4010c6a245ea149d0f0adb1061e96cc5a7259ecc62f11d5a8e2ca9042100512a6ee8688a6cca70cc8eaaf00064304ec28acd1508af302546756528f937436912cf52562b24082208198811082b4cde2619b3d2cc0124b1bd91bb9884132a5820a945b28dc349aa6364dc0cb08cac92b266668af2f330f478e964c750c00a42e2d273567730498d5036b4f04a8a8590c62d590f625594c2460800250800650400650800248800448400448800244800a44400a448002428012424012428003a541000521000d20400d210005110009104009110005090015084015090005050025044025050004850030848033cc82000c42001c40401c42000c22001420401422000c12002c10402c12000c0a004c08404c0a000a0a00ca0880cf900321a589658947893216471a32557638214a24638a615474721566c08480244b2b22cd2d1aba613b933119922144243c59802908b3a4b3d1b3a4dc2140e39cad65cc649db54dd0e2c18a5e5708c10004a1000ca10004910008910004890014890005c991c144d5bbbb130a40a38998a50a48010a99c3c3b51abb434c8a5d12e1262cb5c563cd35a12a4ade5520a94a8ec98b06263302662aa2cf5165400924cf539670ca70c6ea2579492944d0272f50f45698cf24b442244001242000241004221005220805224001222000221004220808210809214001212000211004210808e282800282400082200842200c42100c608002604000504006502006501006508002504000484004482004481005e521000520800110800910400910200911000510800110401108401508201509000508800108401088401888201bcc12000c11000410802210803a10403c0a000c09000408802208803a08403a82000a81000241001a40801a40401f9904001902000882003881003880803884001882000842002841002840802844001842000841004821005820805f3118200098100014100194080194200094100012100112080112200092100012080211080291200091100011080279482201e82800282400082200885241000221001220801220401222000a21000220802210802a10402a12000a1100021080261824001822000821004421007420807814001812000811004411007504001502000482003481003480803484001f320800320400110400710200710100710800310400108400508200508100508800308400108200904200b04100be40006251e195e6988c914da685c5148e1d98dc49214861d58d268d095c04820004420024408024440014420002420184208057304401e84101d04800304400102403084100f02800302400082400e82200ea08002a04000904006901006908003e44c8cc5091058800058d291e58d1d62848d9611e84961ee495a4e8515e2a4a61d94a1822100b12a08002a0400090400690100690800290400088400488100488800288400084400a84100a84800284400044402fe6245d51051198594a8488cc4001e26f10998c890ce146b25ee854a1ef05a916249e4ead5658ea268460800260400050400650800250400048400448800248400105242200f41200f42400142200041201241100f4140014120008291080091040091020091100051080014c12000c11000211003a10403c0a000c09000209003a08803a82000a81000241001a40801a40401a42000a4100079904001902000882003881003880803884001882000842002841002840802844001842000442007441007440807f200042f2ad088474a742704ace842ec6a90a8c6430f2e950b0d42e6d8220801220401111111122222435943684365648354000a771b22a9a1827145367b9834b568a96498bc5983cb937b65a0104403c4a411016424001226666644444222228eb48ecace90d48ad4000b127844622474308af318d6ec96b134ad4f78d4f2992918f75440880aa08803a44001a40801a40401a2400122080122040112400aa2040a122009d91111179458664563332000765712991c631327945a8bca583244276a8543b788a42958a158a8510904cc8c5588558a1e2315572526ad0c002a06a3114ce6e4e170addaa5885ea2f0918e69ede594592df2d046080025080065080026520880809488801e84801e82801e88800284802084401e82401e84800282802482402482201e828003840000084ccc855085908596150b1deaaa25c20cdc26e01cc99450ee4549a60ed92617149db1106d59e8841201241100f22222228cacc8670444492ed048744f652600072ca2d4d827243286af37155730e8b074f6e4b751096eb54c2133099198a3b8a128a12aadab2224d4b1b980034c0b299a53cc1ca313de54150cc35e295cbd54290c53de5609209008a0880811482201e2522003d12003d0a003d06003d12004511003d09003d05003d0a004109004108803d04803d06004908804504804bc8911109a28b240b1c0b1a20004abc1252cc955ba8b1cba9531adbe1d434da39dd440b51a48090202088202282801e84802084402082401e84402282402482201f2444445948d908d914d14950c8001a61dc72e6285ea18a52e116a70d51f0a48dad68ca29ee40325553444366611113274b876825526332000879aa5414165139362a789c29b784786cab89b1a279cba419998cccd111044455d48d04990498c498d098d04002a615d94e5285d621b2ea68ee61e529f2f06294aca61d6c054420082688401ac10006c08002a0800ea0400ea10006a0800290800a90400a910006908002904012884016890006888003ce82000e81000641001e40801e42000e41000621001620801622000e21000620802610802e12000e1100061080279590000788000584000b44000d80800380400180200940200d50000748000544000b40201f408003404001402009e511080209221006304001302000282003281003284001282000242002241002244001242000241004221005224001222000f2a08002a0400090400690200690800290400088400488200488800288400088200884200a848002844000842009e5408807c0a000c090004088022155535111112222244430040651212525148a7a3869b7c9c78a36bb9376ac83a9487568a369941504d504d504d504c0049c2a7261e1a98ad51af0a8d0d4af21854d8a5d29219e4deaf228460800260400050400650800250400048400448800248400105211007a12000a110001955355222221111768376839b9a6b746c38001b045a225c1c5a2b6b783a9483697b4a389c465796784c74a9cae141000521000d20400d2100051100091040091100049100309080324891c2091aa091b2092091c8029d054632b4343bd8925bd2b118cdab4192ce3c8bd5a2564c490a4aa622226c506c4f4c4f32ccd2954e991118f6a0027208ad43510b516d2596e9448af9526e68579256f8870d6b6c2c04001c0200022b20000f10000b080014ca304001302000282003284001282000242002244001242000222005224001222000b29282000a81000241001a40801a42000a41000221001220801222000a21000211002a10802a12000a11000714449333322221111765004a041735223112387c56a98b69c5b87a5a8c7b69628541986759010840144c3a343a343a143a999d492aa888020b065ada9c8e549c3b515a4bc5ce315210d2b994d5b31892cd0666644442222ca92ca98ed8eca8c01144062454627702ecb308f74aed709528cb530f6b72328b593c2b4a43bb89490b52b4944411aaa1a239cd5b232800990245bae123d4e093545b9b1c8a2e54e18d5b3d6595e4c2da088900048880008c98cb1bb42bac1bab45a2221c99ab15c15c9000d14de32429a1a43dae5091d3b0ce5bc10ab4d63c8b2da563d702b2f69570ccd0946a66d31356ee94e68604240b26d72ece071482d92a986a370f457038918a2d8eb274829c29bb3308ca9a3b24d22da44495c131d5612800a1435bd335d0c652a1cc3d59a93ce5a38e42c9e0cb94d591d90b41000740800320800f21000720800310800b1100071080020ac80003c40002c0200fc04001c02000528c10004c08000a0800ca10004a080009080089100049080020c4423bbbd52d5e1190b990a990a190804b0432badd23c5899634a2c90da329909cd2da3d4c09a45e5010d3444468cf0ca6726ee2e8b0cb8a8a800426146e4ed71990cb72942ca831536b5228f65528f86314013bc534d2c530b2aabc43ca1aa1ba1b00109bb2e2bac365c3a10cd9d498d9234490d2254dba4361cf0f12668ecb08c4eb230d2aa880064328c6ea94aeb22c514d2f0556375065662b1448c3142282000242002241002244001242000241004221005224001222000221004211009214001212000211004e288200884200a84800284400084200844200c82800282400082200842200c608002604000504006502006508003e508401e05000604800204401104401d41000540800120800d20400d210005208001108009104009110005108003cc82000c81000441001c40801c42000c41000421001420801422000c21000420802410802c12000c110004108027988c10004c08000a0800ca10004a08000908008910004908000888014890004888002ca414001412000229210802a12000a1100019421007814001812000412007504001502000482003481003484001482000442002441002444001442000422005f320800320400110400710200710800310400108400508200508800308400104400b04200b04800304400084400fe40106269a169cdd88c84e0a5158864d1a1655d8c851691e0d4865da824400d4210052308201a84201d04800302801a84200f02800282800e82400ea08002908006902006908002888004882004888003e59cc99cc8460014a72206c51945219cd14a69cc952698d2a5449871cee8d09e882400182200081200b81400181200041200750400150200048200348400148200044200244400144200024200bf2642c642c642d00029319152f90ae8a64b6922c42696b2e264ea8d2cb954f664fc282000a42001a40801a42000a22001220801222000a12002a10802a12000912006111005e187568756875287514400352c92b4ca619c44817b23a6756a1b23583a96674321194b78a1182000942001942000922001122000a94909000505002904802905000509944393d0888993192d4b4c2b192910023d448bc609433a89d2dcb62129ba5434b259e55e1a2a8bcc5108240142459905dd04ccc65088e5e24926980166859c9c8ce9a58852ce1d6a9214ae272d512d5b22b208e6032613271424132132844666a337770059816477644369783a28b95c29158cabab9512a58b9a7649c0844599992226690dcd0cc525c65c61c488a00165284d9a8e1a62c905ca2f1711d6cde6ad729ecb16308daa8444400044200845084010884018c10004c08000a0800ca0400ca10004a08000908008904008910004908000904010884014890007ca10803a82000a81000241001a40801a42000a41000221001220801222000a21000220802210802a12000a1100079904001902000882003881003884001882000842002841002844001842000841004821005824001822000821004f31182000981000141001942000941000121001122000921000413457365239523456a684744b7bb222001676b64c9b48235718a9c475ab81353891ca7298a1529679e195559cce1108a4cca95e215a56d1211c005a94e4e0924919506629eaf21d8664b05dae9f04ae88e78 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 4 0 s0 := by
  have h0 : Valid 4 0 s0 := checked (dict := table) (targets := []) dictProof t0 s0 (by decide +kernel) (knownNil 4 0)
  exact h0
end SupportCertW13_H1

open SupportCertW13_H1 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H1 : startPairOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hle5 hhas
  exact SupportCertW13_H1.solveH4_1 _ initialCheck_H1 SupportCertW13_H1.v0 L hsize hlin hL3 hle5 hhas
