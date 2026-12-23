import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2` (`n = 13`, 1x5+only3+2x3disj5+{5,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H31b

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

end E19MaskW13_H44H31b

namespace SupportCertW13_H44H31b
open E19MaskW13_H44H31b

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
  let o := m &&& 6144
  let outU := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if m == 31 then 40 else if m == 224 then 39 else if m == 6176 then 38 else if m == 1792 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 224 || a == 6176 || decide (rank a < rank 6176)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 224) (hne : a ≠ 6176) :
    rank a < rank 6176 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 224 || a == 6176 || a == 1792 || decide (rank a < rank 1792)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 224) (hne2 : a ≠ 6176) (hne : a ≠ 1792) :
    rank a < rank 1792 := by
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
  (s.fixed == [1792, 6176, 224, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1792) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 224 || a == 6176 || a == 1792 ||
        !(compatible 31 a) || !(compatible 224 a) || !(compatible 6176 a) || !(compatible 1792 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 224 p) || !(compatible 6176 p) || !(compatible 1792 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 9 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 9 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 3 ∧ b₃.card = 3 ∧ b₄.card = 3 ∧ b₄ ≠ b₂ ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ ∧ Disjoint b₄ b₁ ∧ (b₄ ∩ b₂).Nonempty ∧ Disjoint b₄ b₃ ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂3, hb₃3, hb₄3, h42ne, hd12, hd13, hd23, hd41, h42, hd43, hother3⟩ := hhas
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

  obtain ⟨u, hu⟩ := h42
  have hu4 : u ∈ b₄ := (mem_inter.mp hu).1; have hu2 : u ∈ b₂ := (mem_inter.mp hu).2
  have hb42_eq : b₄ ∩ b₂ = {u} := inter_eq_singleton hu (lin b₄ hb₄L b₂ hb₂L h42ne)
  let partOf : Fin 13 → Fin 5 := fun x =>
    if x ∈ b₁ then 0 else if x = u then 1 else if x ∈ b₂ then 2 else if x ∈ b₃ then 3 else 4
  let S : Fin 5 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 5 → Block := fun i => match i.val with
    | 0 => univ.filter (fun j : Fin 13 => j.val < 5)
    | 1 => {⟨5, by decide⟩}
    | 2 => univ.filter (fun j : Fin 13 => 6 ≤ j.val ∧ j.val < 8)
    | 3 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 11)
    | _ => univ.filter (fun j : Fin 13 => 11 ≤ j.val)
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
  have hS3 : S 3 = b₃ := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and]
    by_cases h0 : x ∈ b₁; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hd13 h0 hx
    · rw [if_neg h0]; by_cases h1 : x = u; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hd23 (h1 ▸ hu2) hx
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hd23 h2 hx
        · rw [if_neg h2]; by_cases h3 : x ∈ b₃ <;> simp [h3]
  have hc0 : (S 0).card = 5 := by rw [hS0, hb₁5]
  have hc1 : (S 1).card = 1 := by rw [hS1, card_singleton]
  have hc2 : (S 2).card = 2 := by rw [hS2, card_erase_of_mem hu2, hb₂3]
  have hc3 : (S 3).card = 3 := by rw [hS3, hb₃3]
  have hc4 : (S 4).card = 2 := by
    have hsum : ∑ i : Fin 5, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_five] at hsum; omega
  have hS4 : S 4 = b₄.erase u := by
    have hsub : b₄.erase u ⊆ S 4 := by
      intro x hx; obtain ⟨hxu, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => disjoint_left.mp hd41 hx4 h
      have hx2 : x ∉ b₂ := fun h => hxu (mem_singleton.mp (hb42_eq ▸ mem_inter.mpr ⟨hx4, h⟩))
      have hx3 : x ∉ b₃ := fun h => disjoint_left.mp hd43 hx4 h
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hx1, hxu, hx2, hx3]⟩
    have hc_er : (b₄.erase u).card = 2 := by rw [card_erase_of_mem hu4, hb₄3]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard : ∀ i : Fin 5, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb2_S : b₂ = S 1 ∪ S 2 := by
    rw [hS1, hS2]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hu2; exact h⟩
  have hb4_S : b₄ = S 1 ∪ S 4 := by
    rw [hS1, hS4]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hu4; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [← hS0, hg 0]; decide
  have hf1 : label g b₂ = 224 := by change encode (b₂.map g.toEmbedding) = 224; rw [hb2_S, map_union, hg 1, hg 2]; decide
  have hf2 : label g b₄ = 6176 := by change encode (b₄.map g.toEmbedding) = 6176; rw [hb4_S, map_union, hg 1, hg 4]; decide
  have hf3 : label g b₃ = 1792 := by change encode (b₃.map g.toEmbedding) = 1792; rw [← hS3, hg 3]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 224 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨224, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6176 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6176, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 1792 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨1792, mem_image.mpr ⟨b₃, mem_filter.mpr ⟨hb₃L, by omega⟩, hf3⟩, rfl⟩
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
  have hm2 : 6176 ∈ big := by
    have hr : rank 6176 ∈ big.image rank := by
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
        by_cases h2 : a = 6176
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  have hm3 : 1792 ∈ big := by
    have hr : rank 1792 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h3_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 224
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 6176
          · exact hr'not (h2 ▸ h2_in)
          ·
            have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 224
      · subst h1; exfalso; revert har; decide
      ·
        by_cases h2 : a = 6176
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 1792
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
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
        by_cases h2 : a = 6176
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 1792
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            refine Or.inr ?_
            obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
            have ha3 := hother_3 a ha h0
            obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
            have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
            have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 224 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 6176 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 1792 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover (label e A) ha_lt
            simp only [ne_eq, strip_zero] at h
            rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
            · omega
            · exact (h (by omega)).elim
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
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
    have hc1 : compatible 224 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 6176 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 1792 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 224 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6176 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 1792 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H44H31b

namespace SupportCertW13_H44H31b
open SupportCertW13_H44H31b.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbca9867542310bca9867542310bca8967543210bca8967543210cba9876534210cba9876534210bc9a876531042bc9a876514032bca9876531042bca9876514032cba8967542301cba8967542301bc9a867523014bc9a867503412bc9a867532014bc9a867504312bca9867532014bca9867504312bc8a967534012bc98a67534012bc8a967543012bc98a67543012bc9a876543021bc9a876543102cb98a76532410cb8a976524310cba9867543201cba9867543201cb9a876534210cb9a876534210cba8976542310cba8976542310,0xcba9867534201cba9867534201bca9876521043bca987651043276a98cb54312076a98cb543120bca8976540132bca8976541023bca9876540132bca9876541023bca8976541032bca8976541032bca9876541032bca987654103276a98cb54231076a98cb542310bca8967542013bca8967540312cb9a876543210cb9a876543210bca8976540231bca8976541203bca8976542031bca8976541302bca9867542013bca9867540312bca8976540321bca8976542103bca9876540321bca9876542103bca8967542310bca8967542310,0xbca9867542301bca9867542301bc9a867543201bc9a867543201cb98a76542130cb8a976541320cba8976543120cba8976543120cb9a876542310cb9a876542310cba9876543120cba9876543120cba9867542301cba9867542301bca9867543012bca9867543012cba8976543210cba897654321076a98cb54321076a98cb543210cba9876542310cba9876542310cb9a867543201cb9a86754320167a98cb52034176a98bc51240376a98cb52143076a98cb52143076a98cb54213076a98cb541320bca8976521043bca8976510432,0xbc9a867542103bc9a867540321bca9867521403bca9867520431bc8a967520431bc98a67521403bc89a67540321bc89a67542103bc89a67542301bc89a67542301bc8a967542301bc98a67542301bca8967542301bca8967542301bc8a967543201bc98a67543201bc9a867540321bc9a867542103bc9a867542301bc9a867542301bc9a867541320bc9a867542130bca9867541320bca9867542130bc98a67543210bc8a967543210bca9867540321bca9867542103bc98a67543201bc8a967543201bca8967543201bca8967543201,0xbca8967543102bca8967543021bc9a867543102bc9a867543021bca9867543102bca9867543021bc8a967543021bc98a67543102bca8967543021bca8967543102bc8a967543120bc98a67543120bc89a67543210bc89a67543210bc8a967543210bc98a67543210cba8976534120cba8976534120bca9867510423bca9867520143bc98a67540213bc8a967540213bc98a67541203bc8a967540231bca8967540213bca8967540213bc89a67542103bc89a67540321bc9a867521403bc9a867520431bc9a867541203bc9a867540231,0x76a89cb54312076a89cb54312076a98cb54123076a98cb54123067a98bc54103267a98bc54103267a98bc54310267a98bc54302176a89cb54321076a89cb54321067a98bc54320167a98bc543201bca9867543120bca9867543120bc8a967541032bc98a67541032bc89a67543012bc89a67543012bc89a67543102bc89a67543021bc8a967543102bc98a67543021bc9a867541032bc9a867541032bc98a67543012bc8a967543012bc98a67543102bc8a967543021bca9867541032bca9867541032bca8967543012bca8967543012,0x76a98cb54302176a98cb54310267a98cb52104376a98bc51043267a89cb54103276a89bc54103267a89cb54213076a89bc54132076a98cb53104276a98cb51403276a98cb54103276a98cb541032bc98a76543021bc8a976543102bc9a876543102bc9a876543021cba8976543201cba8976543201cb98a76543102cb8a976543021cba9867543210cba9867543210cba9876543201cba9876543201cb9a876543120cb9a87654312067a98bc54321067a98bc54321076a98cb53214076a98cb51432076a89cb54213076a89cb541320,0xbca8976543201bca89765432017698acb543201768a9cb5432017698acb543210768a9cb543210bca8976543120bca897654312067a89cb54320176a89bc54320176a89cb54210376a89cb54032167a98bc54301267a98bc54301276a89cb54310276a89cb54302176a89cb54302176a89cb543102bca9876543201bca987654320176a98cb54320176a98cb543201bc8a976543201bc98a76543201bc8a976543210bc98a7654321076a98cb54210376a98cb540321cb9a867543210cb9a86754321076a98cb54203176a98cb541302,0x769a8cb543210769a8cb54321076a98cb54301276a98cb5430126789abc5421036789abc5403217698acb542103768a9cb5403216789abc5432016789abc5432016789abc5431026789abc5430216789abc5432106789abc5432107698acb543102768a9cb543021]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s14 : State := ⟨[2562,2305,1792,6176,224,31],(readVec13 [0xa085022809402a00ca0248121090448124031808a04442211104881424211108484142060a1048822410a082c806203041810c04,0x22090c085042421110845202881420a044a0248122090446022811208843201880c206082a01480a20508260128092048a901440,0x49024412109044812281120888442]),(selectMasks 0x1c8ffc73fffdfe578b70 initialPairs)⟩
private def t14 := readTree 568 0x1302006b01005114890008888008882008881008884008850008848008842008841008844008c4001565288400d88202522a28002a30002a22002a20802a21002a20402a280195caa0080a12a8100368080288aa2000a12904a0068490129148284194290034288094c85400505100505200505080506400506100506200506080504c00504900504a005048805062006861012851032f944210142510a0069090051144410ce25cddc862c00d04981c055da65ed72a5890696ce2a62dcc911a44a29614e90548d19e182222001325107a956214289a8277364895a695718343a985746846a7346357a0c954c9100120ca4055c59692711d5a994c662c8e091ae869ccb221c658c9a5c6208555572220083211600474529352a85723746a19a798b164b647189a98a6b3563482028419449091120a230ab32999a93c223cb801028b1c5a3211e4d21321d5ba8c9c2b0cc3e543ae55bcd5c60d3c5cd4082600282480282500282440283100343080958911110888ab2551b9b524200101ab1b8a46118ac8955e35acba544c33dd61d3242cdbbcd8dc32bccf028801b1080bb1040b824801b1080e11020df2040b613001412401412801412201564ce905584888880040d506630964cac85c8da12e55a9e9945e2511dace0dea5929e162042622288888a798e4446266a332b44c0040ed15782902592a8658974d12f8b1262cb4ed9356ee47516b12d755c1491108a8c221999bd142332a280103089bd4d8c11e358c232bc525ce564942bda4b5d2e5b3c1aba4d1083100343080942881942900342880954a422801a22404a44888884444550e10d11cd980040d599e55e0904ac59288e96259ee190deea6e4eb161d26b2a2e57278222221111139473768900103465672958271321a7ab9365a48459ba387a68c4b759c84965b9402a0028288028290028320028308028310029899999888889110008132a33d9941d0a989214252cbdb22c4d33dcd2c5a33d24c3cad44046666422248ed0d086f22aaaec0060550913783670b4a334aa8592e62508f4d72c2e5968b2cec9519442412801a12404a4520a400d0a2025228a8902a2cc4444a9126666ed5200e08252d02684d9262652d6b8f5150a836f98af174d278b374b4f0374c2a2a8c234311112429999d3b00382090cb1c1a965cb190b5a4d3e52a43cb0a453dcce5b1d63a8d5cf046c674aaaa0000a86c2222928f6705238e4ea26080ea21174a652d5968d30571274c58c10928d9514010b324c848000258ac1410ab639d31dcc22d01bb02824cc28dbd1363a5140da943e48a03c108e322bd1064746d0b8e2ea4244828928cb5000e026852c7786e8c558834d192b78b02e47356330d8aaf5336b0f5482482500344a4828419429003488a200689203289103289043289200685203385103385083388a00684a033849033848833862006852032851032f93333222244440700511663293484b23a48297856a1ba87b1596294c53857b69b976818a02881942841948919992212c3d0ad19ca22338018090b35a421d62d21c2532945b8ccc2b8e3a94c5d4ab3893e5cb4e01420ca2505083388a00684a033849033848833862006b1222234443758834655002031126749b2c169458abb739c8a48c739a165b4c356789a965719222201ba4021b64101b22201ae2041aa41017c26019c25019c24819c24419e891121a239ac001018890b3aa291d424c25c5bad48b4a19353b561ab43cb4d3a8c00654d030e2ee24228ef28b1264800c0a6ad362f1429450eeb8578926b5283505674d739108b6972c6544199991112222a132c4ca9bc938a38010288b361c59a65194a21b43adc8d3cad8c3d415e2cbd345c3b60d309048833862006852032850832852006a9242211118475566649473200103b3b6a9b72612514692698ca5b35a48739c218a874a3645798a9a02841944800028b14998888a9d9359a50a2bd01405a300cb8099b4d3c31a941cd3a94c615d2cc635943cb0a8aa2224444704c954e96e6e00a08262cd9034a52583452f729470cd296f0a6eb728f9130ec75342342674aa7891111222263653aa56002074511789b21a1ca26964978b35ac54397b8394c8b3b59b65834a60888a6232950cccd45da621d0008150448ecd608e91a15e3065a1eea9d65906e69b1da4dadc69268482500342480948a418801a18404a1440ca1420ca14801a14404ac5211400d112025226666aa8a444496eecccc0060822c4eca6e564ac64b134e963189319562eb691952312d8e871533419999111242b2932980102a08b3a5d19450963c9c4a350dbe3c28a4b2c3b4a32cbc5461dc8022220000a86c8ca4d2f7908722402602aea20f4e10cb468534a8d2470d07374848c5315192405083289255c16639ab278817a376624001095734ba6a5848b6ab6c5684721323971bc847a9123c8924c3459e088a5ddea198cc4d5061505e1a000c1084f195e88e0ade19ef1ad4526a85525b2114c72ea61272558a88568359795ab11113333444924a2100905226c637b81448931148657b9a257a826bcba45c7ab73689ac7a61062006861012851032852006851012a93333222244419871a631582003084166ba2b374492354c7591b68a678a19b551789a6b85c725c99c0d151a4984488894d50d10d800824615e9f26d0852094505da60eead5ce9a618ee164f1e9a85e6088800a88200a88400a88100a4292540801b40404a452412801a12404a4520c400d0c202522666672a3331838844448af4ccec0060a2565128654d278d359162e8a9152e2b6b22e8d14ed0b642f91495012135888a99999c3b23a2091100205a92d4de09198a193abdc4d30c523b5cab63d44bc24d30acb6450086882622244444b50f34cd226e00a06892d16388442c4346d530af70e756d8934e6b178eb0d52f6b144099998a2210c4141441b4c9bab14804820bd2ba559c3424c29509aa65dacd093389362de55cab315bd6530e22830d092ea72444466a6888996c00c0a22456e7225050748b4ed39638eb356d1386aed5708b97314f95008c0b4aaaa4588aa211999a5b4d61380082b195518cb8a29d3dce242b313ce5d464dbb54121c65bc313ca5509209400d124444690a282f22226e4b110ced4c00406833557042d36430a8ad36e78b89726f4f894c6718b570ec8b34c28aa40ba11131441aaab8cb3c80280a11c3561ac4cc2908d4bdb1a238d951623db439db5324d61ce0a6aa22224444924d0aaf12e8f000a126486d578a5542a42cf3168790872cf9716332f90c870ec953c11214b333bb9899a0baa0c2b4a805009409db5b91e1b3bc2c525b4e1e28a4d5a4d2933a46242d5ccf045306aaa96902222d0e8a658ec76b35200c0542e32a84378a8993526d0f6a8f478d1716c472f4984271752f5c2412801a12404a448889115058c60444e549dd1e8dac00811861f12485e9085d5964ea2f171aa0e6de0d25968eb2de2d5a69833331992166222275667434140020a13455c9632448669681795abab74815c17ab8c5b7a2887b39c08891a599ddccc4d505d5062da402810a04ed9d48f0d9de122946f2546129a70f14662ae712e689a78540101425502006d01005114825003424809489082a9082210819cc5daaab33343bcd0129bb5ab6259aa42100e4d818a15461500ca1c64dc350c64d352020ccc2044420aaccf2590a5074d56276886ed8a4ca70024eb72b2082516150b2f52108e2e09313432a2993a3b8888931caa2adc9001024289c4bae0bc8aa1b3d5941e55c4b24b219453b655e5d1c34e068886eb044448d43110b6b30c26c0080e64e2c499718506a273748e72f74ac2a493574b033972ac354427359225211116a6645788624a930020137146b9292618b357ba8c4b43a9685a8593c47c854b62a3ca010c9444440015ed15e4a69d98630c3251ad6a0500a1d14a4e908dd626d50a4dee29c08068e4888100a12a41002c4a88104e9200652295020060954400ca25209400d129062006852032850832852006a14908a006892222211191533344445378500103656823724bc213a3927c5a96b885abc97697ca8bb9714a945867a00c911048444e25a1d51a400820cc55e86d3262852e91a4eea1d51896b1609dade49972da54de5822222111119843577544001053466729a2717214ba2369584a7bc8a639585b354768ca3986b960888884444660d51dd15400414d199caa49c5c856e88da52961ef2298e528e61ae15dab252ce580a106512666668b3022b424444ccce973400c0832e4f43064c792c264b291956f0ad9294b6830950a5970af53442c1110888a24a31999b2aa13c464801828a1d3c8a11dc48aa40bd294635b5c3d49664db3d5e52e5d3a35308ccccc551105a208889daa5d5556002818452c8e50c94b118e15245e9a2f1e6296df2299b09ee5eac67298422221a18497733332b74255500306141365cb72385914757842956a84a69ba9867c9ba6a891cb9c106200685203285200699489088844444cccd55692625c800410dda270f09458864cee6292db1e990b1ee2da269116dedda17278222221111153444537500103659868b372412b19ca795a863b8537b9a6a9b447a89458679008cccc44445556518dd800c1d490918684e6d486e5610a99cedae6311ea9da125e32a69624062821754179893333222444460020511383b69423ca342945978a6b17ca5b668975abc59817a6b9c1209400d1288890a962ddc5d4c4cd05124d19c00c049659aac9f20dd50856a1a6f227068d1b065aa1ce116edd6326903b9b7518881211626542443400702354168acb18968462859a37b35a27481b2793a6c599756a39a10ccc5ddd48888d110da129940100c608595e0cae515e0568d92e6ea1e72e59469ae6a0a8659d66811111228544445629aa73357800b028644712614aa212a89bc73567c3b85693a79b85973a638959c104882a09333322224444549756665aa7146a379003051816c2b3864c2634a26875b1a992c48b75b91c597cb8b87a91ac0e5dd5161a6c44448ccc9556d29c00409188e9d59c73254c5951cca6ea225d1aae6091e862e6daa1280482500344a2221919a94c93ad0888b1b3459cb200206450b4b0a39c398a4b0e5293c4dac9635d1942e5b94e513dd2c550c73288aed14222244446670f560120c882a4e4b22e7084366b6d3914ece715350d6b878c518a8f53c20c400d0a40650a400d32c8cc2234698ea6aa8774444400208cf0ab964ca25032d65526f7890ce8714b2791374f872314f3414440aa9cdd153c8bc9b33100083acb21a61dc53562c5b2b3a4109a14dab9e38a161154a5e4a0c40018c800a8c400d310209c8522222253545a1111173897941498883500807562795c26a15819246acb1739a37546b48a3bc349ba6a6b894ac1444650dea89888d0cdd29d6a4801404904ee09c4f1a889da922d645ecd22b1a5dae2a7216255af2785266672ca8259946446775443330100211734b97c649439812a657ba2c85965c3a8b2a98b55bac38a028800298800658200328020298080654a091019124444422222866667493092aa6f2aab40020ce8ceab65438624a6a5789306d4936f512d790f51936d3490f758219998b08891114b39c42d3d09b8018312a244e29c9150c590bda2c51b4348bda3db4d3542d2bda4d009482006c8100b9152400ca252a0400da0202522a8801944a09400d0920252283100343080942881942900342880954a422801a22404a448888844444e62aacd62515c0080d919e870ada284ae87160f2925dd64e2918ee15e7115cee51e1968022222111115486b78965332a745003319284a819281465b807a8a4705696579cb9607965a4b9608888844444e615d1d51400414d199ca689c5c854e8a90e721acda52169ef2298e515a3212f258418801a2692aa25308444449a65554cccc009d90e14004ea6d84d44d722491edadd209aa515af1f15e1eea09280532684a6147764443332222003051417b96c83452a372b9a8765b1a645988bc9a52bc916897a9804620589111ae649c88ce6916151e001c0c484d5aac4a4710e2622592d5ea6add90955b2ce6b2cede9972a0412801a12404a450520068510129145a881616b22225489333371a0070415296b382cc93132c64587a99854b17a45789a6c39b4ab7615a0110d0958f080000c984445a5e822e56d2905d0305f05f0a4e9a16a188e56c98d6246c20c996526031333955b2222597a6344458002061741c8953243a2531896b75acba98167b467ac26b857481b9a1209400d129062006852032851032852006a14a8aa22224444ccccf248eaa00210686d054ac36a24c4b3290f67599694f126e357092f8d4e927738199991112222c92b2001020a8bb1a4193bd121a45bc2d30cc2bd8cb51c354acdc3328dc601440ca248ccc910961d4554ce51119c00c0494599f2cd52950e12da8a31c666146b1eca62a59c49ea25a60418801a244544888a0d5cdde2e9519980080e610587105ca5cae1a9ea714d9170e92e254a6d58c69d6132603334444222254658657b60040517121698b3237482b36875ba915397ba934c59a8a86719900cccc8889111511973294de4860024145c598a1cd0accb111da1d6e46aad6066a62dce69a322da8678418801a1480ca14801a6591944444cccde22124d9088004115ca5e8eda05604c8ca4a129ed5b12d6a5d872a4b22d5a5ea6000005378888111156723334ab4a912026854019481083a7b2635995ab763a86c63769c27592104a00684901291418801a18404a14405c14801a14404aa5211400d112025222222666708ae8b32445000206c856e7032cca643264b39748f1148b6f2d8ed5168ae55635192c19999111242b2932b80102a308b1b89e454939cddd230cc3cdc2bd232c3ca5ad8d4161c606666444490eb092a8a0060a2824cec4775304a7396e98d03553082aed08ed7342aed7971c1999ba3888931112cca45532803820cac418c99591bc8d1c14ad35a63243ad5a2b5bc9232bc0b4d04244832d02ac6cc84aae76ae6400403126959084cb572b8b2330e78948a270e4ce76350f6d952f73c502006d01012b1000232001721482500342480948a0a400d0a20252244444a686622222686ec9536b600408ac2f10247726432694b0f38d6d492af12e958d0b356ead6f594419999442908888b3c43295a380482a40b33d09c6540d9a94b5a3d5b5493a2bda6292dcbe1549a4d0a6aa8222224444d05374ed0f60100a68a6cf56a42432427536ed09287570caed09954f9368f26d38111112a3ccdb538888c2d43c999801022b18e4d9510c89d3b4c262cc535aba2b424d5b9e2445b9ab500c80022c4002340801ac04022c08022a5209400d1290a200685202805102809200686202806102808a00684a028049028062006852032851032852006e9466646aaa48222200602b04cef662a32b56293255690ce950c52f692f50c4874a8ed8514192a9922002c1099488322dd65a3a9b3b1a5cd0c392a0cd1b4b8c3c3123643d01440ca24488884ccc521625d490cda0008061055db2ca4db0ea0ed5049e2ea251db169925d69e6a6d51a6000000213321776555767938c844ca2162554b90570a3770b132bc689971682b3683a9ac5a6c1989c0d111044444c888a631e2a09d0c01018e5562585268ac71086dcda096a89af1e28de596d9cde16a678213332144421664483b7995563800402192775a934b6a47869b826153a571ca6b368c9a75819a8c5a0288002990003a8100368080298080114a09400d0920252282a00282880282900283200283080283100282600282480282500283100343080942900bc2900342880978a21080a1288868444442220040628acf56852284ca28f2d516ae66b14cf36f0b74c72714b230d1043b52aaa9100ac3a19229d04db2cd2b34e3a418c8db1ba40bc98342020c883d0826002824802825002831003508000021aaa1b3baa4dc08e5211b110c504b832bb85b9a2c15ccb9a35c2a2b1e54b5441c94801300141240141280146491108ccc995dde1102f298495e4418d2014d1c12a08d5c65c9ae2a69484e55a22a4620434441111123227653429b72380040589a679b14526a14c2186a9b735573ba68c3b82c95ab769789e11200111100111040111020111080110a00110900110840110820110880128a510801b10404a4528c00678a006790400d90202588206788106762a80219c4aa0400da02025229209400d092025229052006851012916575b4a1482222548933336148007051296a3c529c9343218c5b6a986a4c17b59784a612378bc487b16a615d1120adb04445214cccd6a001c18848d864d072a30d0ae11d66915e6ad89625daeda60c62949e67842544825b6111154873333c76007082139613a41cc9b3426759ba88524a7694958b62aac815a79b6a0105112631c888965e1518ccda48008144c58e9d908d2af1ade55a0696ad1c663216e9e6a14ac5f260e88345887457111125498666322b74002053119b67681282a765468c3baa8459c73375a8b49ca96429a3ba42629dda5cdaf318a9155551110cccc040084d2270d5f11d4edc5a28a71a2de689a2dc4a6a89ae3059216ea04536914ee4ec92ed178d86666aaaa88802a0426271816a610af894d12e59770ce3254ed314458d492cb496758314d59388889bc29a22442a31004019098b3da48c5463a4bd9d322ad93c9b554ab9322e5942d4e4e0904a0068490129138279596111126662a7b44445c38003025148696a14b699417ac2b358295378ca58bc32a716a78c957ba610962d9c4444d110d551cd5d40102084c9c5aa072916549ace52320ea5cada5d62dadd8e45a4aa683217b98000056b9113132176c4a74ba0508a4870519cb192a57386b3978265658291b33692c6329c228019e41003640809620819e20419d4a4a8100368080948a662643323755a17c334961ab4488600a05213588659343b81c972ba424ac17b9b72ac9567b9c85681427a8219164cccc991ca16044459dc008164451f2d4ce1cc55209aa5e68af1916db289161ab2d2de69a686566a13b344437852222461a78590040312276864b8cc2915937b4a3a578961b95a1654b7a3a8519ba20e9b2286d109154961c6598d888500181cd14ae251d5970871ea4ee3069e2e4d1588de06c690edb06688a6b58789122215551333947a246b00501423478c265a83bb6315a92a91846b71ab9647c258739698aa2241003640809620819e20419d0a49502006d010129122532444446b516a293333899975722001067b3987a2c44437a516b8c968ca1b75bc82a51656c382c79158ac08e55999844456250dcd111d268840140c8592a1a85258e9ea164b2f26e14c9e1b1ecaf224c49d16a28877a38b9611114875222269a2835500704321465b7199c253954c6a8c5b8346a8697ba3472c19358b6a21e5a9550464452d720ce0d190888801815c84e8a285314cae5d30dab061aa6de6915da2e2e54c4ade68822a92111119b54635774446388556580040523215c248178b84a7396967ca8b37b659ac239b67aa84b69a8220419c4a90400d12924a8100344a46a6a70d48828224850acaee4574d060040a629792c62464c8a6c9358f7030e9592cf571931934e345370f54192a243c4088b92112a3519630010298a4d46320dd94453a35d1cacc3a3129bcb2d58dc3b64b98ce03306c68886eb044450a48d4eae00806242ed28571984f2ca71882712ea2d4f4b731092d46b7342d3c2572867991111222244443bb3943800206315364921b82c94897b835a657a69c879a6b7a4c51bc587aa21a91d61c44451110ccce14940101885c858ef062d0e4e695f18ade1669a61698a0d1d5e4a2a50822257a4111743475966646255271008032193bca21664546b7c8a2395ab6984375a8bc3a9b119758ca4148c24b33111122221999b2a3a9ba80204890bb1bd15e21b192d4c3b58c65ba8cd2e4c5592d2462e0c510aaea8c4222268886f0a46540140c42a62d36a2969970f9264d08530f674c6f34c49592b0f328440827095464e4c2cec708e70aa888aaa4450600806322caa4856aca51786f4336e70d3435730992f16d58942f74834a430aac14cc0bbaaaa2219980201318990dae2a2b9cdb43d093c55b490d26135c3d4b6245d4c11020d02511110ccccd8af1a9dc4461662a5159800419488da4d2c5cdd2a55a1f2df226c96a8615b2de628a246ad6a060800c60401960201932ceee8430222ab32e4666668884cae00810c631736ea792826eaed743044b356d9484d053714ac8f853482520801b20404a4524a8100368080948a412801a12404a45052006851012917527a4628811115489333389b00705211963c719b9383a29b568a48ac4257654287b6934c54a762ba02928c99599c4445214cccd5001018844a19ee870e58e8a312d5e69d625189725e2ce6f25d4aa26078776989412221555333a466002074331569b72c75693bc218a451a8794cb46a839b526a196849a0a6d31551658c49a21e1912844400c0a9545e560b1120618edea4b2e98c9e65ecd9295ae1d1c4eea785866b847111144442222397368a6a0010532b364c612c4142a76c8359b5a8769b3b5c7891a75879baca4104a00684901291333a62597175212241449465780080134276b237432b9431a6859cb5681ac72ab19c685ba67589a9e290cd9a488890d990d651540080c5d845d58ca299594ee92461ee60dd0692963272ca65ee2483313c441441953697778418a222551a003058262593443c4729a8cb716c1698b7a8c1536ab7ab5a9bc68a810cbcc119110a35a9aa8933dc21a4b6380084c229652cde592a59b4b8d443aa51319dbd430cd9e3a53c1b540c844b33466e6b082222850a4c0061522ed196462730d30e48d4b6c944b8eb86f156950b772e330502006b01008b0200899414449525a2226c3688313a98c4740030597216a842354958c7186a5b9ba3761c46b7982c71b9ab631a42810035810039808010ca412801a12404a44cc4cd58a2088624d65e5451100100a9dae5e0ca94d21cc5aa2e71605a5d6eb149a06aed085187270924aa757713316644925800604533218b7a3676c74a86159239a17b2855248cab842c598901d8d6561da108892a8ce444401008c584b26a90e48662ad159f25216ddad61f1a4f0496cd6250448004444004441004440804442004428004424004421004420804422004a2a20418c4a88400d12a50018e48018e81003641018e40818e40218e48019628019e41003621019e20819e20419e2801974a0910631282500344a0a106312848219449003429019c28819c28419c45003425019c24819c24419c31003429019430418c28419429003789220068a20318a10318a043191200689203189103189043190a00688a0318890318884318a2006892032891032f981820c61420ca45a11d8c9a2a8cccd5551110804c1885d5d2410e810d69169d86ca259627089a2e722c571c661cae709247967a6bb333355554444b2801306213514c04350485b476798cb2aa86712b92698ac7c65879ac2a21a1dc9556ce845448ccdf266a48440041a112696cdc651d4c6f0eb1e1895e618a995ea630ed188a9322698483100342901942881942900350b15bd123c93a2221999aaaa80a0310998c01da2a821e4293e45b54dc138cb53b145e32e4e3cd45ce01440ca25911d949a28cccd111555480501884dcde1410e40d52969d86ca246e26889aa25da6ea4a1f2e58b847a2376893333444555529013062178c945043205349578ac1b966781b92a26c4856c178ab29a241003621019e20819e20419d0a940063a0400d90406390206390086352824418c4a09400d122222a886ed100000510c579886ed3534a65802b02120911826d6508af58ca46f6c96e26580d6b66e4c94c34a3b2ac3191999a2222aa94400a03109bdc2821c52a12d3b0d94c14654dbb4e15318dbc8bcd45ce084ee8a348d22222466650eb24a0020c90e66d74e3922730a68513794f7284ac8f6ad538d054b1973c502006c82031c81031c80431a134443758222246a155558a8861660040731276245b8c256ca39b147b9783a613249ab15cb9aa9b613a2220819e20419c8a52800c72400c72100c72040c72010c72400cac5048831894cab0f292448488886666b8aec46e500340a4227212a86a12704b771834cf2f714d98c4f70e9374cd5718f5434442aa14cba2221999b2db9b200a0290891c85425c029d4abc50b4de513b144bb6659aa533e495cf0d114d28e44488886666aaaae5040281242266e0708aa08744b74c38f12d7592f4c5370cb791974ed40484031c81031c80431993333444422221aa7866662697a83a30500591126943a63472435a7bc19875c8b945b28c78abc1897c1ba6240818e20807889119221a0888c2340ae154cdb3919a12003044aabc8b934d5a0b8d1d462b59b454bd9526441a5929bde2cd509290400d12a40819a4801948aa0400d12a8801944a412801a2520c400d0a40650a20650a400d424c925076f4ee66668888aaaa02610432af0086e1268aea82c5175936f522d054c56f18ad656334d3c05103289684763268aa333355544442013062117579043a04b5a45a761b2896589c2268ba7953cc2879b982611da0c9a2a8cccd11155548804c18861d5e810c814d295321a866dede071aa51acad6704a1f2e706555299c147344427a819b7125002096336bc9a5416b9844545638721a187c37958acab1817b2c39e1062006852032852006999a221141567744437773823004051361c517248ac179793a98b62589b23a5626b845ba983c6b98195098e596dccccd555111c04c18856621e810f010d6d261849ee99d66c91a0b25e06a0a5e4846830eeeec4ca2222848868eb10b20100c644cf342d6e30e835930a6576b452878b34f66b88c76b1354441c3a34a91111a221bc2d4c001018da08b4a415ba1543d61b2ca5c9bc52b1ab61654d3c8b2ca0888666aaaf4650aa50cc431136e2880060c24428b8970c86b8ac956d02f38f875739346f70d4f0e52354c48103309222234a6345513337a285558189922340060a91759b82352685b9a4316cb78b46c71ac4b97286a117c498aa240805c4a54400ca252111100002333b069167cc353c5ba44182599a47c1033a01c3c058276b9a7659286278b57286856a79a20cccc888911049c59c4e552a4008194451da30c90d0ae50e61c6d69a9671ea2d965a2ae1e9665813a622229488545333a78765002046531179b3524823a87b79c816a947c566249ca75ab961c961965e2ccc889e25190ccdd1466401c19520492288ecd4d25662e99c4ad15aab2c61b244ac65e9668b9963c442a7397187258842231100c076ab51219a88bc924812b654337ab693794568c356543129c12a0400d12a880194491110888a2221cdad52cbb43b1935880102c1ca35210bbe0d2238dbc2b1cd2b3ce41dd2942e599cb5c65307264b822224c6ec748892a258e01206ad508ce6294ea350f0ad356456e6d3196a2f7048b085973432acd99251a48a413bb440aa9198040253cb0d0acc3b4c2a29a2c1bb09625954d59663db155e18ce04d4a2b0f069062d4f64aa83086600a0f28c477950b96ad1166e386853505294c2f22ed6e42b345382a0400d12a8801944a111134a67577863241969527b41a800103526abc413758a7979a4638b52c975682438bca1489cb9b62a4104cd0489061999a160aa88cc00c251705de1cdaaaca0e69451ef24ae06509708e722d9595ee58c6c548a7377644155a91238296003042979148c7ab4575b57482361b12a9638ab12863b9ab5ac9a1110ccd5562ee26a3189545128cc1c020498868d2d6f0d5150e5da2c86ab1da49da728624adc5a670 []
private def s13 : State := ⟨[2305,1792,6176,224,31],(readVec13 [0x90448124052018c04502221108882440a121088842420a10305082441120850416403101820c086023009500a405082821408a02,0x128092048824212088c045022411108843201880c206082a01480a20508260128092048a901440a085022809402a00ca02481210,0x24812209084822409140890444221110486042821210888422901440a10504281]),(selectMasks 0x1e8ffc73fffdfe7f8b70 initialPairs)⟩
private def t13 := readTree 550 0x4a0801aa0404aa0205465280800a9003291844001444004441004440804442004824001424004421004420804422004540001520001504001508001502001f2a21000620804e2040a8ca8a0065129482006c8100bc808151952800032400032080032100032040032020032010032400cb0504a00084901284881519418800218404a18205414804614800214404a142054e5211400d11202511102a3290a20068a10128a081509083289043289200689101289081541144001148001142001141001140801124001128001122001121001120801114001118001112001111001110801f305080962101b4482194c922006921012d0083bd0043b890438912006911012b0083b89040088a00088c0008890008888008884008a2006f9828404a2820551020b6649100349080949040aa80416e80216c8900348880948840a980416c450004460004448004444004442004510037cc11080114400d14202512206512086512400d12202509207809105b92885003484809488a888d19b1800811a3b5c9d0cc4498b9292529b63db2c0b9252c935a42c3215bc522b45048801a2880c62840c62810c644801a2480c62440c62410c7060a20068a10128a081509083289200689101289081504903bc1442801a42404a4220546511111888880180922c510c125490bb53ab39a5c4d3cdc31aba32dcd45cc31baa31aa44048801a48404a4820551020fa8612200692101291103291043291200691101284904004883ec1818800218404b1040b86489488c4cd11110644455c9d4c8d80041599d308e885210dd0e6e2971a5d5866a32ea549f2e32e61ea61aeb2b8418800218404a1440ca14800214404aa5211400d112025224444422223069289488766f000206cceb897243048279452b0cf9570c774b2f96952ecb50b26ef30cb94c1a18991109423ab9321a20010098ab5c24d195d2924d65c4d2bb0ca1c3b2ba4ac6338d6443e35cce04444422222ecac8cca86f3634e600652d4a433342e5268f160b4f6c8a61178a60f08a09718918d38062000c4083511422110c25c70448d990d10c8ccd511588004094655e0d2c4da29911aa486df219cca16695ae69cb22a6f2ae1e68814400d90106a90086a90406a12400d50106a50406a7266646e84a22200e046c8d0277226ae74f82492cb5170a8f4d2493456aac50974b030c482000c84000c81000c80800c80400a9482900342880942840a95001bc2500342480942440a9ca0c400d0c20250c102a3290a20068a10128a081546003dc6003608a00688901288881541488900348880948840a99001f99001f48500348480948440aa089919801b08c820239d5abc413b90a9c53345492a0dd11a4b293242e4d42bb1240048801a48404a12410412210244801a44404ac80100c800fb0612200692101292081504884191200691101291081532003f41828801a28404b1800db1800d885222400d22202564008064007e64007d21400d21202572222820a6c802e513002f5523408ca652f0536aec694e68a50ccb8684b046cef812200684a042888441849040912006b2004232003f32003ec1848801a48404a12210422110644801a44404ac80100c800fd060a20068a10128a081546003da1444801a44404a442054c800fcc800fa42801a42404a422055044444800dd8868142105a862655c950e5a2610cadd99ce6150965a11ce908d5f024400d24202509208209108122400d22202564008064007d83108842d0982851111142434376758500a064467151b8781245172a9c3b6b42a39582396ac7b95326785ba399c051003540808d42008cc888892a551ba3800819914c55b38c350baa29b3c9414aa31c55123c2cb4258e4ab23c4014801a14404aa800d46506200686101291422542c65328848ee6f0aac0060a22af75282f91288b04d4779379124c74824ce6b04d48b6d6514f3c0a20068a1012c60036c6003da14243462635111004011627875c64a896a132a8957b63297b452a95b78385341ba59c88044461a0a0ccce521949d80041cd0916e2cc61204dd89eb26d6618951e95a8725e8b164a5a96e60418801a18404a182054c8004614801a14404a142054a800de12801a12404a12205564e55119899928dec44c440140885daa617119851e8d24ae0d2ea325d214dd84a6f14de2a2b2de6680c400d0c202562005c0a400d0a202554006a6352c8e6666ce8cc444400c08a224772c7084652eb719488b34ce314312a8cef570470e356b24320009310009502006b01009300809480400b1482500342480948a41420ca14801a14404a645100345080942880c02840c04900344880943080c03040c04500344480942480c02440c0310034308094288197ca2108301288500348480948a22087f12cacc434e01002527742ec92cb51892cf2269654856f0a6274e2516a90b526a4c68f0c122006921012c4103ec4083ea1864aa6488007145221608cb23528ea8ea462978ce84ad1636ac5502e78d10c6e25042221cc09911830ab95142a5cb5d23c8d3e4284b28db1bc004b2c50d81a32ba1884112010d414206024801aa020d4a040b622801a12806012406012206018801b1020d51100478444444a25499994e8004088cd2719c4eef245929589d26a1162a49ce61d52cea151dd6e1a64812400d12202550106f50105b11400d1120250920300910300c400d0c202588205cb222222444466666d32a002084cae72643351242685752d0e8ad88eb1748b1596ed148eed0b532c2412206018801a1480ca1420ca14801aa508a0068911111000006587b67432339c1a6523297931404a031902c6b5874a75846236847a548326bb7c58a9e02a00e42900e42840e43200e43100e43040e589111129aaa08880281a33b394bc940952de0db44a539c09aa49a4d58c539b4d232c5c401220611100e510404665888a055569110cccd109540082c5d8e591508f29d5116629c986ee9e2458726a0ee5f21e0865a680910300c400d88406e3274e70c2aac28844448886aa0040e26592c8a865750a88b16d382f5662ed53122f0d8b72ed079733820c400d0c20250a20650a400d0a202552908a0068890129111111000006547337322259c1a4423290901387301990b768c54aca5b7468ab47568358ab87625b9e08888844444e5291d9180040cd95d891a4a84a05aead0e715e22e514e9e9e26ce9626521d6e5014400d1420250a203012400d1220250c2030626666622222444002050accf66a86425026852d4f70a88b134cf752a8cf71492cf37510062006c4083511613359175a18522223334444003011262b698432c4273845798b6ca65178ba9a9c57b849b759a869e188003990003a8100358100398080398040398a09400d09202509102a3282841942900342880942840a908a200685200705100705080709200686200706100706080708a00684a00704900704880706200686101286081579488500348480408440a8ca448801a44801c44401c44201c44101c44801a44404a44205506122006921012c4103f11040721848801a48404a4820551020fa86235586620020131975a1659b8467345583142a7b948271343a67c287a26498a568009100349080962081f4cc22734474004023158796a2958b4a126156b389779a5816321764b38a6917325458204900344880954041bc4500342500382480382440383100343080962081728888889919b93a393910008123ab1e54891ca18bd5c5d4aa631d13b5ac5c4e2352b622c1c2b4cb083100343080942881942900342880954a11400d112025222222200000ecb04aea50966634ac46461602b95202d012ce490b656d2e91514af6c92f0993734e93c0a200689203289083289200685203e05103e31333235552411100502734673148315395bc1b4a89762a682497b2a97618125ba4a868803100362041a888a88891261999a221b89b8b00203112dc28b10a3cd141cd4b3e45ac3a8d4b5be4b5d2dd1e23d644e120801aa8002ec8000aa40024a8001ca54a0000c82000c84000c81000c80800c80400b1412800212404a1220546506200086101286081519484900344880944840a95001dd50016c4500344480944440aa0a428801a28404a282054645100045200045080045040045020044900044a0004488004484004482004450004460004448004444004442007cc24400d24202560207b140801124001128001122001121001120801114001118001112001111001110801e309100349080949040a98081b04900044a00044880044840044820044500044600044480044440044420078c12400d12202554007854005b4222222444448886c6f4002086ace8456391242854b0d936f71274aed86b0cf52ed5290a734d12c0920068910128908152a003ba111111aa25433337454005031267a1391486a3394298b7c67b86529c9825a6742a596b8784ab96108842d094a04046a10046a0804624801a24404b2040b52010b52020b422801a22404b445100045200045080045020044900044a0004488004484004482004450004460004448004444004442004510037cc11100111080114400d50202350402312400d90405a90085a90105a922222c84b66600a062514f83122d1666884d6af532d14ea84e84c7274a982d248f5080a2006a81011a84011892006891012c8102d48042d3942446263511110040215678916947a6b132395ba87a623489585a2937bb73842351c88106200086101291484900344880955001e15001dd50016c450034448095c888889111122219ac4c8008242b3d3210ce490a14ac1b5e3dc4a9bd31d2dbc34bdd231a9bd5c4c024801aa800f4a800eea800b684444448888998cd5d80041d95114a64872e0859526e8de2ae14d25ce9e616daa1ce0da9264012400d122025540078540077422222244444aaac68c1001228e6843242d744aa8f307596f71586d2c6f70934b152e70ca92021108791246cca2222f332888864666240060490b48cb22c9027230c5536aeb46570ed6f90c85972f590f56b3c0a2006a8202e28102e092006c8202e48042e48102e3932335255411100301876267584931b5a17289ab64b523479624a738a6948194578224100064200064080064040064020054a0c400d0c20250c102a54002309400d09202509102a72a90e28444448888a25f10d99802c0c85d94ab28709865d6d1a0f21256ceab0de2550d22a5ed625159e8812400d12202512102a5400774284868c4c6a2222008042cef036934d62727450af6ae50d4936b274f044c68f12a6a3914062006861012a9002e194871322222244452b8e92a60080702ced5738438576a8cf479526a8ed12f06ad7470ae54d50a8f34092006891012aa003c2a003ba1424346263511100402915678ab4616b123a9857b86253a47a593b78267328a359c8425000064800064100064200064080064020059000118800118200118100118040118080130a0940010920252283100043080942880b82900042880954a11082f12845003444809488888891999942b4513baa22228008393a499d8ba431a0c5e2c163539de492b53d12b5c64ab464d352cda5406846622422a912d0ca86880040ea2ed39626d8d42974712b6558f4a8f306c684d2b714f39924b173c2111124434278393343557002035165968713ab145ca4ca72968b7b8c29a6a938647589ab6c42599c05100345080942481dcc9111131b288888028231bbc091892415358941cdad23a31c53cdcbd29dc24a2c52b0c4083100044a1108761222442a710b33888a6668ccc4560020562d50ef6270530d24d30a94ce78974ea708cf956b8334ea939754c092006a8083528203519111119244b33785490010325286a7321b76a413974b368959825a674b9a64857c936c5a89028e94a2165a7110888cccc444440081971dc5946e8a6a0e44f1c92e19531a6ea92e0de71d92e16a5d288418800214805c1480026508843b09422801a248888844444d26129112cde0c00424d9db156c872484d289a0ed669ef129e1962964dde61972a19f2e884313322122478726534440020a131658ba932bc6245a91436785749c8b571ac987c6a9b89576980444440000195d19990dd66c292cc8ca71644232806669d914ca0ad4f1e12152e9cde0969e31a602353384882999b111134657765c00b0653217899a318a18397642bac9145ca687862542a67b42b547aa414100054200054080054040050a448004444004441004440804442004428004424004421004420804422004a2a2100362080962040a8ca49482006c81012c808151949502006d01012d00815194904a00684901284881519414801a14404a1420546506200686101286081519b18115355522297653a64544400302164852c16745c24bc8a73b919735a486168b937a7b928a6cb7c9a8a80cccc8888844445d65a92a9800c14519ec848f148c4b2721dad162692d59d1961e72f2e4de1d1a2a6800c400d0c202588106f3223022a6aa444e4ea72c8a8880061024c84b443368a48395306ed72e6b490c2d1726f56af590f58d734420a400d0a20252332b2274cee4444ec6668888ed00060a230853452778e84970794eacf9566d0a34d30b6ead7084d943314c062006c408351100000658722221151137749b9a6c5113278201909205863b74aba58c4363b456c4786a2c743a89a104a00684901284881519414801a14404a1420546488889d664d615551110ccedc40980472d108e8965065a8232df1ee269958c1eaf202e2b1cd9d25a0e880c400d0c202588106f32a86e44445268ca342e200a06422d14ec592432c8b2f7472296c714f268b4d0750f888eb16d2849a22088b1a189ba4953291100280b11dd261c0a109424ae55bcd1a3b2c33d42de4d940bd3adcc34f082900342880942840a99001bc2500342480942440a9c9111143a360888899a29ac1c00503118e13390c5e18da53cab44adb2563adcc39d239b2d4a5c2d23cd1014801a14404ac800d4651051215ec8888a190cccc008204c6a519508caf15dab26e2e55ea31a99d14625ce6e94715d8e60482500342480948a414801a14404a4488895224cccc4451a55521ea5401c10858ca0c86f24cd45a1671eae712e29d92e1e71aa5196c95e9862980c400d88106a88406a32444490a6666ca88f0b54200e08422d247249572758a2912cf6950ae2d30af96d16b864caf14330062006861012c408379900005436111143644c39527b48319c276a7041071c03b5a28962643598a5a394628802586b5a29a000011059488859931c24856e1ce98f16522e8dc19412cb1c6a18a556b1e462e0aea4501e0845e51a288a1114589a66722222333367947b00905131268531262936317a8cb45cab974587c85a9b447caa7486ba4104a00684901284881519414801a14404a14205465cd9d61a4488895554521a12c6c00c09d2ea629d6c970a15a70a10c706a58e11d1acc6a4624eb11b245e980c400d0c202588106f324444a9066670228712a8c00e10422d453842a726d4c2b08f56b4978cf2930f74cb0ae97987653011112d3bcda220a252b3999b4480102988c4d2c921a391bb8ad5c34b652c38dc525e0cb1db456135c5109502006d01012d0081519482500342480942440a8ca0a400d0a20250a102a324444548714222226d56eeaa60040828ce344b9442b330a76ec90699536cec751738b912c6f6730caf44062006861012c4102e1942210ea24c8ccd4954444451c800c085619c60d2545d4a62e99d2108da6e9da8a6d22d51aa5261e9a40313236154915200301743678aa38869715a8b7245413269b625149b89625ba245a84110510ccccc88a165da1d59d00100848654cd320d08c65eea19721a5ed6a985e572edea18962a6da78661669497814bb8274528452333005016a326c6799b384a32b712ab58914c85741a6197258ca4c93b8a404469961a56ee1b220e15cd110888801005c8c9ac62592c4af254d29dcd6a72daa5cd5a316de46952688ea0777644443b2b36a87a5328532111100504148c7b79b48b91c25b6a93239c58a698253c6a39a8267c21c7a823000e22801d28100368080954080e14040e18a412801a12404a4520a400d0a202522222230d4a7844f32a708a89686c00c0e24974e43576b24826b8c531534cb08e7134ea7966f8c90a7705350062006c4083544203519111113954222224a965538004031766718b1252a25c9634a78b389b4a76a583979583ca5486b99a03100343080962041bcc888889cc2111112b232c1b802018cb338d48b115165451acbdb1acd25bc3b45e229c29daa3c64cd026666244442912908854cd366f40060322aad8f8684847254e2b0d96ca90f37530f74c9156af74eb0d4809999891110a34bba39452e5c1d280180b4bbc2149bdd91cd2d0db6413620d2cc0bb24c2da2d6456322d311800911400e740801b40404b402054a02076c504a00684901284881519414801a14404a1420546444445594ee889ee54e1151190d80181449229c86db164906ce9ca632699611ce2f19cea564eae09e6922a00c400d0c202588106f3222222872a44444eaaaccc600a0628ccf30c2a4544c3528ea770f6758912793156e9691346b38f3400000190bb990b1220dcbb99c5caa85131a22ac6021d38358a1963c53c160b5c950c35cbb1c0ce4d245209482006c8100bc80815194a8100368080968040a8ca412801a12404a1220546505200685101285081519311113c27c344442555526a8a005021498b915ac64a11432865727a93b866327c89b36bc9a788637b9a40888898d244444512911d4cd80100c45de22c90a84b295a60edf28d65a2edd29a165b16e69659f22788384511111222266626453757a00a04918678b862162173a4bc59b83a79454593a7bc564b23357a8ba2159d9888888d0e0c44456e9950e1c01804884e698f0865e69ad61216d2a5cd6e699d22b1216cdd21f25698468cea8aa222264524ec8ad59545300060822515744cb42c48d2f67197490eb92f2c879718ad2f72f707550111121a229bc1cabb0888d2c00501920934093da0c0b3a9dc54bc1db4aa1dbac54b2a5b2cd33dcd082500342480942440a8ca0a400d0a20250a102a328848f04a22226a67054cee0080a226d32877182e756e50d2a4f36ca74b44cf69104b974d29157341999aa41111232b3240d5001829108b3c1b5c95334aa40d3a8a455bca3c2cd30c23dcacb9dca044448888666c2b10d2a90ec00e064822c76514926972ad0e34cb1562f322ead571952e6b738530320018502006d01012b0101830081829482500342480948911112aa2988888b21ad2454bd30010208bb3c165a90caa5c31bce1d4a45bb2b2461d5e55cb1c9dac3d202044420ccc20aaccb36512b066d42f8288764c4d6b6a02851350804f4b2130af552090f4e129134108221083b9081aaacba2321cd46505bc2b2d22d3e1a09903623830e159c9b810b4d8c9b140cab4e0c8001d40801ac0801cc0401cc0201ca504a00684901284881519428801a14801c14401c14201c22801a12801c12401c12201c14801a14404a14205565221400d21201021102a326674490f0400406228b7073512c6acb344e90f3854ca90c2b68f3294cf6624acf042193219280341cc94885b562b1a9aa093dc211b0ad3d212be40ac250bbc0a3d044f2c6f4004862ae300c517506c68ca352e2ead3668caf242909136e64a8af408a00684a0070490070488072111111222255453685700105324667418525ab3a8649b7bca97346764b3589a897b23a788e0840cc841dc841999a5ccce6d56e86209151cdb1e58c649030ddc8432d293004aae6822e5a52a2684a4100364080824040a8ca4a8100368080968040a8ca412801a12404a12205465062006861012860815193333289452111116466628799003041c6751a3699196498257ab25ab74688c4725baa25cb87472ab35a41899444445090d0e5e62162002c0d191e0705a45206568b0edd1c996ce8ca5ee29558e8a496e9da702222286497111133368459a9450070612335b1a23cb12ab84975689a7b465684975ac5496bc47a83ba215a6e088888e0ccc4445729950e1c01805084f08f1c8661d5ae691d72ea18d6d299e62a2e5531d29ee16982622ab379459111a1345a8894972570060321819b7219b98754a368cbac6723547836a4955abc4147b56caa044459d18d52925624888850cce162802418c60b19c64daca2acde517121db2ad5f12ad659526de3284a9ea8a0400da02025a0102a64003b64004952466664888822222b12ec8f6c65440080a702cf2688325344a78f76d592eb0f0a596d55916cb2e53516d4c320009502006b0100930080930200929181114239b526666424599933b35c44003071687a9c1439691a9472685162bc75a583cb2a72ca57b2b3ac8ac19001228100368080968040a94040ed488c08da11cb293363214acce19d42da001838b43d4a8a1cb48a159c653d4a393428b155c3e2c1dd16265ad56120801aa04022a02022a0201c85284002282002280802281002214904a00684901291414801a14404a4506200686101291181113555522b2753666544890030214642ca167b562419735a486168b937a789c32abba79c887ab49a41110c88888444455556ce5e0014104d99c84916094509ce1a6b2e728e1ed92164f2e6a19ece25ea7067332649a1111155555434448700203162b5a1435c541453a6289b796cba7837c86b9b97ac88a9276a2105200689411913655a222a532625784430030511678bab1279522c863594715a69834747bac84986cb6a48b9a011996108884445e9d5ccccc800814591cde6cd9f2084d6918a6e1224a9726a04d2f169eb1225a602222254799b8b4533333786a9611100204153c7942c239314869c7a5a7b69854958a6c4761cab88a5176a81052006851012b2003504a006849012a9222227895311111466b354300207964187621a27619364b58a35ba947854a783b985c93bac58639c02900359001c88a0a233abb91111324999801020a98cbdaa119398d42dce3432a48bd345d3c9d4c35cb5d2c490c80008a10008a08008a02008a04008a504a00684901291535541111122222a534379846a008059316725b512231968b473aa43769b54c96a87bba4687748ac6a2105110ccccc88a25d59d5d001008588654d228e48c61a5ed6a185e952d5ea18a5eea15e2a6da58448004444004441004440804442004428004424004421004420804422004a2a2100362080962040a8ca8a0071129482006c81012c808151952800e340801b40404b4020552020e32010e2c504a00684901284881519418801a18404a1820541420e214801a14404a142054e591e0c444451d1188888800c144a62c524a2849166adcda1b2ea1d16a14dade5ef24e9590da25e6872b4c2bc1888824444111106857033a7408198c40356b297a562ab7c92cb965a31296a56432519a00c4ce8866e42dcc83068ddca16d0299b224ae10de0d4818532806d6a5899c414c9291c724571ee678a0400da02025a0102a901071900871530b28a4444466666f2b8f56c2222a00c08264f186a44628ad4f7138f712d49512ca96f734ed08b2375914c502006d01012a8101c28081c21485daec5ea0ec61da6991110cccc888140050891a4d22ccd89e06d6a7159c632a45671e1a9d65b22b15c92a048a981111377654559587b300304128271b78586152643a9786c395ab49ba234c67519acb6279818dcced2588889d4de55a5151040460c810aa5e4c90f1682e199e61532e02d68d9d72e0a941daa670a0400da02025a0102a50103b42904a00684901284881519414801a14404a1420546650960ccccca589555121e000814c470d4a2e98d45aa5d2f22b1eca519209a9c65edaa7152ea1e68666397251b979a34635a080061452a869c769cb128b735ab87245a335271a944358163241921a0f308888dd9d514d61a6800c108445729caf1c95e926cda1b2ea561124daa05c9662d1e55a5876547a73322224446537b11110030241129834a721b638ca595a9b8736ab8679c579a5b684b5689c1290400d90202590102a3292a0400da02025a0102a32cc76c4444a70f102222394ca870e00c0522316518c433512b66e938e956a6b674ce90756ca98ee9934b4c2a3b1999bb24a91111088cb3c5002820910d618c195a52bb45cc4a32dd3b5ba654c35d49a3b42e0cf082500342480942440a8cb2a39111432a519999c3a880302099895d1411e24b3dc62c52b4bda3c24b2d0adba50cc5c93cb0ccce88466666aa4e5280060c830a34c6a68af75384318502f3742b308f4452ed0af4531835e463a538acde5dd4b2a1919d1c80303990a1e5bcc44b158d2b8ab54122c50cba1da4532c914c1a8d1140801ac04024c02024c0802485d24a0da6a88888444624de196c00810c4516ca7287254da29d0dd22b15a1a5cd29609d5af2d5a1e78a0400da02025a0102a50103b436cae622222af308886c730444400c14248595626285276aed91174ea6d270ad734eb29590e7092b3c482006a81008a80808a808072152800e2a10008a08008a02008a04008a4e61d86a15671f104ddad5551108880100d4870af169d16c9d8e62ac586cde268ea1d8726128c9a5a1072a0508004504004501004502004430d0f062a886350eaec888445000c06a42931708904f956b226b0d2e7438eb4c2774f965256d52f38003 []
private def s12 : State := ⟨[1792,6176,224,31],(readVec13 [0x8214105900c406083021808c02600aa01480a105042811404a014c02501220908482240920289044422111048814282121088842,0x920488243480a205042811404a0150065012409084822409202900c60228111088444122051018484222109082840c142091044,0x21810a08484222108a405102841410a044a0248122090848223011408904442210c806203081820c085402901440a10504260128,0x92048824212089024502241110884441]),(selectMasks 0x1ecffc73fffdfe7f8ff0 initialPairs)⟩
private def t12 := readTree 127 0x44400144200042200242080242100242400142200042101d4208649292100052080952040a92020090a4a000212844008a80002a40002a08002c04000a04002a02002a01002980000940000910000904000908000902000901001e528001221000521001120401220200920801211000610800208800a08200a08400a090006088001084011082013cca0000c90000c82000d01000481000c80800c80400c6000045000044400044100044200044080044040045000179418800214800414400414100414200414800214402214200814100890103012800212401e122008121005c43200003080003100003040003020002a0000288000290000284000282000260000248000250000244000242003c8a20009210000a10008a08008a040089200091100009100089080089040088a000909000089000888800888400f9818800214401e14801e14201e14800290403090803090203105091007892007890807890407892006a8100c28200c28080c28040c08a00688900788880ee114400114800114200114100114080112400112800112200112100112080111400111800111200111100114400df302a002828802829002828402832002830802831002830402a0a22800a22200a22400a22080a22100a22400d60201860401860101860081821400d21200ac309100368080628040628020608900358080618040618020620c4880004820004840004810004808005295000054100054200054080054040054020058c42000a42002240802240402241002422000a22002220802220402221002412000a12002210802210402211002794a8003091000a90800a90100a90200a90400ac54a0000c90000c82000c84000c81000c80800c80400b9418800310403110803110203110103012800212403012203a1210c9250a2006c8100c48200c48080c48040c092006a8100c28200c28080c28040c08a00688900c08880e88843271144001148001142001141001140801124001128001122001121001120801114001118001112001111001110801f30510036408062410062404060490035408061410061404062088888911111d1980081a44954b10ae390992b24d5c3da53c1ab53ac324da43b5cd29ab3c5c901880031040311080311020308548100c48200c48080c48040c092006a8100c28200c28080c28040c08a00688900c08880ee114400114800114200114100114080112400112800112200112100112080111400111800111200111100114400df305100364080624100624020604900354080614100614020620a24400da02018a04018a01018a0081822400d60201860401860101860081821400d212018c309100368080628040628020608900358080618040618020620c920001904001908001902001901001900801628250034248060244074242191089200686200706100706080706040708a00684a007049007048807048407062006c4100c44200c44080c44040c7911111555962222200132204095168512583678a94b48a9b7367b8643a9639b5874596a74b39403100362080622100622040610c32398d88891112aaa29b9980081122d49a98c0a91ca4565bb2458cb1bd5a33e4c364a43d2dbe44b501240003208003210003204003202003201002a8000e91000a90800a90100a90200a90400b8504a00084900784880e84841721424100e25000e24800e24200e24400e24801aa04030a08030a02030a0103022100e22401e22203a22105fc45100045200045080045040045020044900044a0004488004484004482004450004460004448004444004442007cc14400d12200f12400f12100f12400d50201850401850101882891003488803c89003c88403c88203c89003580806181006180406180206084802084803c8440774c24400d22200f22400f22080f22400d602018604018600818831091007892007890807890407892006a8100c28200c28080c28040c08a00688900788880ee114400114800114200114100114080112400112800112200112100112080111400111800111200111100114400df3051003448803c49003c48203c4900354080614100614020620a929a3131a0888010289abc30e2ccb589a514bc5ab91a35459ca143d249b564323d8c40a08002a10002a04002a02002a01002a52200112100112040112020112080111200111100111040111020111080110a0011090011084011082011088013caa0400da0200aa0102aa0080a4810318c000a488005484005480805481005482005b2a8800284a09400d09202509102a0908644219001418401418801418101418201413001412401412801412101412201418801a904046910046901046908047e444445955552c8a8004d08266945a14495c8d1d65a0daea1ca51e2e4e99a9d2e24de29890f2500c400d4820234880234808234284900354080614100614040614020604500344480944440aa0a24400d24202524102a48108148088122400d22202522102a48107d48087d21400d21202521102ad309100349080952082052022048900348880952081f52021f60c0c800a0c200a0c400a0c100a42a4a68c4c682220080a2c4f1358b22d8253468f17144a6d6e772850f4ce6352a48f751020c400d48202348802348082348402309400d09202509102a0908649284500344480944440a8442191092200692101292081512043224044090a006909012908815108432088443892006a8100c28200c28080c28040c79824801aa04030a08030a0203085daa00ae7044048d1d61a69670e90965ee1e6ca1810e241d1949cd0215958108e000c400d482023488023480823434c316666702caa444400ce68420126a4a64e390d48aaec31348942caf303934916f04876f24244002a42002a40402a40802a41002a94a01010a10010a08010a02010a04010a5209400d09202509102a09085a4284900354080614100614040614020604500344480944440a844216a4888889111141aa4000bc510318a90c163cd21adb229c34bd33ada41cc1a2cbb5da4b29d3c8024801aa04030a08030a020308512200692101292081530042d30082d11200691101291081550042d50082d10a00690901290881569848801a48404ac040b4c020b444801a44404b4040b54020b5041400c488525a1ca5cc9d15a261d964c52514c5da159e25054d929a853575811192222b5366454400302141642571624198a6cb79735a84686a7c93b5c793ba8ab982c9c0c5da6d6da5605e11110c888880040c9091a22d0a28d4725cd865ee9672855da1659e2af1ee4d952a806008076080076040076010076020075264667448ec22222a6a9126e9000402d92b0762b2974e518cce5748a71524d68f52f96b096994aed140003 []
private def s11 : State := ⟨[2306,2113,1792,6176,224,31],(readVec13 [0xc206042a01480a204c0250124090d202881410a0450128054019404902421208902480a4031808a04442211104880c242111084,0x9204882421208902450224111088443021410908444211480a20508282140894049024412108c04502241110884320188]),(selectMasks 0x1e8fdc73fffdfe5b8bd0 initialPairs)⟩
private def t11 := readTree 587 0x508800308404a45288400188202522924a4100364080948a5280003240003208003210003204003202003201002e520940010920252282900042880848a418800218404a4508888d299e2c221a2e1da331111000812b3bc19489dc9b0a152365c3d4c52a4b39d244bae5dce543add64356024801a24404a1210be1210b68444444c8cd8991289c004148d5da64f06a1cc51a8a292d65d2c94da26126dca9691eda2e1a65045444aaad3263226662510888800408ac8ead572466b13290e763914cd18434f634738f2d4f6390f6b548092006c8203048082fc8102da111113333666654907006423256ab381993816aa27b8549879254ab49a158587bc2749a8c1e29ad69921190cccc8888444440080d6cc59e4508d308504f1aea1e56ae25315ef2a195e5d9262a2572980c400188401d88081d3266666aeb2e2224444e2308aaca0040ce89146a2a6526a22a6f5298d70c8f3195772d91535690d04f7594c20a4001129062000892222244443a331311163a798740020586175b484219c421387a89b56c9ca356b1395a78a67b956947aba60cccd29e1a66444448d89d2a000c15148856659cc6e886522adf251b196cc509da25e2972eb2190a7844673868995921332144216600305178ab5749a43b84a96c6125b386c21357b1268c92597ca7ca49e22200862020848a111112752444a22724883330070325636518b412c19843652a79489c8b5a49763aa576b9ca9b869c2420086404086410086408085420085410085408085cb8b951caa22000c11931832854c3b222ba129c8e4343891a9a4d28b58953bd2dc0082900042880848a0c40010c202522e53849088cccc222226646a8500020a4766cf0a8435826cd458eb7152f508b7395125876f2b18f6952d4c2caa8b089999a091a2a920c900284a3b453c0e5a998ad9d133a4d45a390d4b45924be4d93d356344f018800310803a44a49c8555912104445098c8cc0040c95ced5e2988725690dd592606eea498e1da72169219ee72a6e7892000190400190800190200190100190080162904a00684901291414801a1440424460d60488850d12d666161da59f00240e299cad2320a51208946ce5a8c65699ed58d05eb054ef1de8549aa00c400d88401d88081d32a6a8a4450228288a6f6a60040e227534b0a4c48272ed7394310a6d572f28f0d668af0c8c51353020a22199991112c9534c44bbaa00200b18c2e1123b992145c38d4ab2d0cc5b664d3b40cd2dbcb59d2d1082900342880848a193b80002192e6193bb88ac334509800b4b53e582bab9aa410cd921dcac52d91a454d414a0e4a5cf018801b10803a4491d996644445610cccc008054508e2e258ee584dd0a5a961aaf1d21531e95ab0a11d69ee4090400190800190200190100190080152920a400d54002154001d09400d092025528888896aac58444ccccd215ea05800c1945d0b1648ea8c649a95261ee71adc5211e16da72ad921e2711eaa0111165480000088b3565552caa190623c45018920219b67c4a33459ba76c64b89376837b4b7489a029003550008489424435a630d499999a2222ba801810892bb254c1a9c523d34614d92dcb3d0b4228bce15abdcbd3650014801aa80042a8003a64cc4cdd12158a0884896a6a544010158de6ae9e0ca508a985e12ad6e59e14721f24c5ad6312446d1a805b55434243797711111682869273750060344178b57851417c28b63a95ab2c4933b692ac89a6c8229cab5aa24040064020048aa0400d1292482500344a414801a2519199a122414388b3309daa4a3aa80182c12b3da61b2d2434263150cbe2bd918c4d0cd5bb0be55cc0d14dd51224b430ac28ae88866644440140822766c91648506e852af31794cca2f153738aec6eb2d712eb938444010c42010c4041099333331aa17298222297455600a054165b3b483272a7253871a5694914ba796854c6c81b978619b9c0310036210076202074cad53512108888aba145d199980103ab1b98c1cd2089589a4a5c3ae36323942cc4dbde534c244b12cf033026490c50ce8488666aaaec76a006024236af2b828d886aeb0c538f74d730553094f6ed573854d0734c28888c94b199992110a28a4b3cce10010421ac538d9894bca99c2328d3e5b2ba46155e35534c5baa35d654084444d8a919e9ca888ce51615a5c800814d85606dec4a470e1f2259295ee72e99095e922ce92f26125ce980c400d88401d222a222444666892d3026e2c01209444af0a344326c4678ad57290e96a2cf50f37568d0ea6d592c1bad1cb332aaa0889111335e2392488802841989344ab3289310cd1ba45e65a451bca45d4ba64bd43da2e5560920a400d64002164001d09400d42eef0e48b52822290e6666aa64cce008462cd36e2b3746212491439759120490b875796f0a092b45140320030b2000e9123313bb4700004b36272765a351b18109a54309b0b298a43276426a896c87207431682984679602900359000848a21a23acc4088cca9999c5280203b10895e34a0bc9d1a8bd5c135c2bd6312b1a3ca9464c312dcc014801ac80042c8003a656a1a1452c8889214cce65c01c05049a5a10e0a64ecda1506deb15e2e984915ee65946a14df2584c88976ea704666e992accc5111554ae60280624351816870d6944cef8c3250a568b92f8d2a76f3450b2f7955c2a2229cd311999c3323b94b92180983890adcb0521e54b233be2a134512d4e42e439ca9545e4c0dcf120100225502006d010129149209400d09202522322226766c8488a546a28b1108ccc42e002159790d2f626cc69090712cb484f4f38a4366b72f584f1344af7936408908a1b5a1cb9a11c2ab332a4bb80281338d409b389d0b2bbb4d2412e5e59cc25141e594cc5d22d5cc53022238a4728e766746ac84f2c84b1000c1478350336e2683291711284ecb4b64d538eea725578d0ea596b502412801a12404a4511121daa8561c88855919a18ccc02405cc8f111d9908e909ed472a632ad4661c566ae1d86d723254ee90962644402144000213777a35578c19b6350947460a033b92c618c2a1b8391a2738c07a8162ab98125ec894e5d0e19a2ad948ccc01809084685ece32d8cad7121a69ee3295e5225f09054e965197268482900359000859000742500342480954a221a32b3311112bd9bc4888880101ca0c62b3a10b130a5d4abc619b2bc54de2bd9cd411c53dd62cd0014801ac80042450511159e8888a51d520ccc024148484e916108dd9cd86269ed61d9146acda6ea2d8f1e9ae62580a400d64002164001d3290ab4222c4444a906668d201002424b2cf66a432626cf6b09532b096cf588f152d6cf6886f52c2222b637548b3533188146941719325a7002046a1acbc8231578289a876194a56b97c5345b7ac6c9b37b286cae11d109649d8cccd999522089d5004c2048669d8190caa58da26c86a1d625d2e9717126e8d72d72ae784a8100368080948a4904a00684901291414801a14404a45111111a3bb20a88898c4ccb565ca980182b24d15bc10c93c88b92b9c255b35a53ae4525ac1b6465a52c534d60908a006889012912222111133353468c45530010649167b3532a215732875a49b868a47b69cbc9867a4a5c9378a98049003425018024816cc8888a111a2dd42100102a099c35bb38cc930d429a5143b1c2bb254a4bd2c55a91bce44024801a24404a1240be6444450950ccce550004195c899ed28c62504ce14a1ae69e289659d0a569d218e9ee56200c400d88401d88081d3244444b3022e26e666ccc8a9200408e228d06c246b94428d34af9671192a94f74af718b1497271353c0c91121a229c29a19baaa934b25c100203388e541ba91dd22c2ddc89533e409b6213cdb54635cd0c3ce55408290034288094891911622209bb40d0d91ba92ab2b004029ca2db13a10b5258b29d623c48b39952c48e4d459bdc64bd5653018801b10803a44c4ccd055059488898daa21c00c26049c9ed618ca729a61c532d62928559cee95a532552ade2e60482500342480948abb2d4308888cd999a42a1a3a9110018433921658a8a990a4b4d5c1e3d2cb5a3c2532bc4dc5ce511d365302cccb148c4728888e556b06600604e2e32a88d8ac868f9451362b5704a2f3196752477315950d3422524db5b8c1909128a9b4a439804028a116355c64a13da9d0bc35ce118acb50bb49a56341ae3bd4f162ad6f531108894a26ccc4444490e66660080c2e472c75684730c62af093592f5902b75196ea338c4f6a8b83602482500344a2764896c76c3333555544442bbb8901307a215840943bcb53c456ba712898671ca92267ca876982b365aa80310036210076202074cc88893b9aa1a2218b189110040232b2d38b90a5d3c993dac8c5131cab545e0c65ca1ac54134cb048884ccf2a6666aab0952cef5602c0624250e61686e8cb8699256d14ef563924c9371750af3914b3c49114253a30888893b4dc59999380102c21ade4c21098c1e0de32d2493aca45b3d533dbb4ad1e354d0066672b4d7644452282f4f02cb0e60060c8a24f729065564276f4ad903291294ecb94d6a92d90f4b13442412801a12404a45052006851012914e548c50c56a6666aaaa8888ed20260e44392a0a87746a8a9136d02f95024f4d72ed439316d92f27194453a2aa9199990a990a0000332c3948e5b1d852e2a0180a091bc4dc64953da1460ca53bcc5044b018801b10803b10103a645445c8d6210ccd05884880180c55165cca04e68a20ae56922dce11459ee5eae591aa5d8b2a5041445698782222568894a33356002074131ab958423428b8361b9a75c8974c165759ca37916c26b9e11290e4ca14444549119dddcc95a000c1e61846931506c4d1b1e609a9d6d6e4b0ea2daa60b14e2eada8849482006c81012915240003208003210003204003202003201002c520940010920252282900042880848a111112747296b84b2223333455500105435378612a7318576724859a429b6a8c894ab7c69ac86bbc6a93a819958c4444888911125e0c024120451d8ad908694914e26eb1e966f21cdd960e6eae95cf20d8a606466897c343332222243811111002064355167c6212a316a8b4c597b5438a794ba9787c89b59857baa2219d5e9a448950444851110cccd600040a51ace5a9c4e51c8dae9d63255dab262c9720ee94ac5e116f2a98414800214404245191998888aaaaa5a4a11bb14380186250a30a89a289cac3dd16344cd163da3614bb4559433dd33d2d006684622252a8d2aaee60040862c2cf1746aa2f354b284d168ca57351728750cf24f6f1572039c2ab950e0d10911189a222001058a1b34bc5294118a2b3d5e4c4be0c1ab51dac4dd4b638a34cd1208003210003204003202003201002a48a09cee2444445511114e5e9e891a58008160c52b049188699a4d72dd31d62a6cdce196b2572da5e5caf22b090100190080122a8100344b0aaa98999111124bcad621e42a20bcd180283b10d459acc992144bcb24528c60d3db1d3e45b24e3c5da31e5580a47722f30f022224448888d09576400206ae6c8d2638249097712e6ad4f314a7852d4b4f196d34b9654848040089540801b40404a45321a211110c888ac412ba29d19b4a33c0010528b63dca4410c89dcc32d39a28d3b5e4db2e39a5455e3dce14570ca8aec4666672f0d82222b6f291400a042483356a7066356ec4b492f84d71494d72e991592f30acf744222219991113cc43aa0cddb2c8c1980200b930b11a459a5159cac3dd30d5bcc0ab564a93adc53cd632d209502006d010129149cd1106c608a48961a550a8f0c59c915401824c5f2ac920c69c8d661d6e99285924ef2325aac9d60672d632ab8414801a14404a45514944444cccd99d925e108940180906a5e06d5944e8ca5e90b2e2d5262b1d2a5f21af0966298e707335388546412222344375800209341a1ca6832b8448617359cb5b97c1a67cb5a9a596712b941991988454461e069e48ccd5149da00100c4d62af1a1944e69cc6e70b0a6916de611f28989d2e56e8a2902875233211164661518359a97bc6880070451246b386631913858274bacba9524762c3ab997ac845a9ba611aa18aa4dc15088911121b33bd2dc00083212be3d98c8939365c4a3562a529cb459aa4d3dc449d50c3d206b34f8ce224444a6aa868830c004092830b6c2a524b028d4f227714e876d9367318ed4f74d513024a4100364080948a94000190400190800190200190100190080162904a00084901291483100043080948a4849003448809550017d50016c450034448095888888a121b939b3519100082b3ac4ba6094a0bde59531c4ab1922d44d5c992b441abd21b425d4c024801aa800c0a800b6644444649124ccdd650018148495cc4a06cd18e292619cd6289659d1ced6b2daa61e631d2a4012400d12202554005f3222222864a86504f280020c4eccf90b437143347294c56a4a6e8d369646b30f0a7930a69920092006891012aa002faa002da1111118259333395480050341267b1321cba637768a594b8a259674a85427b92978c6946a90110520cc488888d4cdd51e4458400c1909d9f2a490cdc8607225ae95e256db2966a13285a26e16e69e8844e44aaab10c302666330e88880040708a78ad0846b50934f2276d98372ce5434d1936f34ed82c85740092006891012aa002faa002da11111328532857527004016736671b9a17a4918239546b382596ca598342b725a89ca48a0888891151999844444e55ce1ea0e40082145286f11886d09a96e4de2b1eae30e5624d9d721eae4dd256ea0c326c7777a454111116245323349a006032179178b7c187a432ba654985a32c98b89246ac5a856b94b95a824100064200064080064040064020054a412801a12404a44c8ccd0a24444454d55d09a9a92000c1c865d86cea54714a11edaa6f09254e2a62dd1892a1ed996b22e903333341442222892755767490040563115738324c25b16ac7897b194a68c9ab628975baa849b69a0841dc8410840e222e5dd556d9a28c70d195b1d520dc68a411f08050ea6d2404ad6820a69564226890100190080122a8100344a48444450a98c8cccb1c94d6912db2269c0242085a1c51448e94d1df121ae6ae8a570d926e1d719eae296d272b04686672d302222a44e8748732a80040ac2d0ae3586533632f1894a4d1346e8ca962e91974f84f6d53c50a2c8bab0a9911199a222004810a09314341a1399a2bcc5d63328bc4d5d5e43acdb4562bc908688844442222d0a2e8f894d4e00a0c6270cf7848324e253158ac77726950af516f93134b6c4b373c350ab23bc08889111999d2c5ca9100083a1a11b60be13993ab46524b45bacd250c1ce52cb45cc2b2551045442e933306222730cc4ef112a8a60020ac48774b8430d12cb08278f744b57286e2d56eb7484d0f2874c48040089540801b40404a452412801a12404a4488889d8694c62044c62656a9254d80240c4992c9e0866a629cd9ed2a17119e16cd5c72cd1b116ee529b2a01111129aa733852335745a8444004065162cb187134a739a9258637589ac2b67c64b849cb25b7a89e0444459090cce149e962159109c01c0d84e6eb1a064d20c6a59611ca55dacab32e515cab2e6096ea784cccc642aa86832e40001952e643713780b00ed68cd2a08e54b18262b2f468587052b43846e494e2d401aa39acd21928888004d3b3244284e0930ad38d02b9a14d415a9a44bc5211bdc8815983dc808d0c969d66444449ae58eaa51649dc020104d5af1d8c65ee69d1d58aa2c96a1930c921673209321ec86904546a5325933339476668290130256214780a43b3496b1a578929b5a128747a9b887ca5b169412a0400da02025229209400d0920252222222c48a646664a4526f68908f37801410c2d0e2862594668b6ad50f38f64b538cb8916cf32b916f25575419199aa2228b08908b3c4255d120018128abdce3418a218a13ab4564cdc5193e6354add35bc93b4c50046444a6ec8828c2834510646eea800a08632d51792436d08702b4ed72ec654b30d57928e372b58f9144342528aaaa10bb10b9999a333109100201c2c192e5b44a990dbd4a3454e13ad8dba0d46495bcd34dd3d206866ae4b33022229088c67528b444420080ce64d93046342926596af134d74eac919196b2ea56d9502f7502523268344491911275c335359ca76200804b1671a4721a8c432a96285b7c5ab69719635c8ab469a93bca608a8a31911044454c9d4c9ed4c0042ca90d95a5087065218dd66e29e2cd5b256689cdb1e12e5e6049482006894a5000064800064100064200064040064020058a41280022505200089483100044a1111b53c85974445353466622220060134a217981322c6a4218a549673c49a873b57ba98789cba5687bca80444448889514cd51cd598004114c99e6b1860a098569e24d2e9acd15a9e66b12dd0ede6161e6601112433746a755553222299983002013749b1a8915532969137468acba587bc4cb68a674ba8423675a2160dd68c84444599991110888c8010196ada468851a090449a4d6f29e31ee4e2960df2e6de270cf15e8888082112792d952e688884444486622222e0160cb5024ce918425468259268ceb0e6b375930b6d174cf270b34f48511112aa09b34888a0919992a2d9c000832cbdbb42c90e3a9d32a65135c1c264b5da53e460a44d543a1cd40464450888aaaa222226466850d8d960020b14736af0842ac862b4ed09975394652d6f8d12f76ed538952f54490000c82000c84000c80800c80400a9544ecc8aaa2223850446666724af93400a0290326f0c66a4e26d6d4b3890f37144c94ec93791374f5896a55429c24b88a11111c1b2222ab54003010b89d63dc9489d125c34e2b8ac9d5b43d45e2c9a2bb425e54e120800321000320200320100284908acd598c445d4f0cd0a668505e58988020094c726e988c5ac65a68d1d62d9d629249231e96e9e1312ea25ec09010019008012292484888851104cd4cd8d0aa1dd5e1ea710008159465e6f08dd920cdef2c49226a2b16d862daa6af25d61906b2b01333312221694646634728585a30030541a77892b36a627ba8471b85321598a6479cb9c8a59412cba0191110de2c4a089554a586e9c4d401c0648d96a30d146ae5091158a1cc6dea571a1eb2c72a18e272e804cb4e2b73688886664445467242810002ac246d2878865648b0cf75234b196ef12b595302ed18aed5405928b32b8a2200009113ca19a4430cd001da3b5853163a092cc092825d2b43cc3ac8d14bb490534ee88888c222caa666510742ea400210d2e778a8e30a886f6a2d45926c324a5174ec595730cb2785480888859644480004e4a959911400e1bd022b2c1d0cb881094bc38e2db421b4a864d921b62d1a5a4b541d31201002255020068949209400d1282900344a33533a22214511211a49b69362800205a65798b631712b316c9ba75248c749b86a45c973648748a9cba41556e1a4c444451d89e4cccc00815914a9ec4d730c684d5aa09d2e6249ee992329a5ee521d21a6088082112a8aa644422222c4e5091572c0040a9066ce358a4224834ae7512d69728b18d36f4712ce872f6d3421d19a08891110c43994ae38a98008353225bd949c2a8cc153c23489acab15d22e539cb5c543de4cf026666244428f2aaa4928d574e6c004149230d0f926b6a49926f830546d16922ed42f8d1750eb6a494022bab0b33534a9113a198b419bcd80100a289d43c93291b1dc2cd0da3bd8a6344e45a3d5e4c212d4651064666ad3982223076a6f4888f44c40020d0a49490e629238e4d370f58b2ae7654d936c5032a8f152b748199d44410a232333a5128c608c993b801812a5b64bc1b0e45322b8a5bd2c952459cbce128bc8b4a9dd453095020068949209400d122222264668555254590968a6ab706ca0020e48ceb2a8251462b4b9949136cf3654ed8790f36d6d8f313477580000009110b2c2a9b441b14bcdba25d2c289a1a3902dd140401d0db4b930be54bb1c64cab0dbc965500686662564c9750342868ca6ee4af00100a8c42b372e625448f8f74d9302aec874b123759259136d4ed483656593ada22219998888cc3cc4c2001809310a35a1a61ad8a2bb44e154a93c55b44a953d44b3a9bae52046444f4d4a22226b48773286924e420080ecb036530428d1522cb07752ef28a47966d4f7878ea9134cb4c22444233255533718676b47999945a80030126216aa543993645bc7c25168a74bc58b978a187c1b983b6a60cccdd1492248884c5a5dda960c00c0919445a91cc97286c9ef1d29a16632ce952e271e58562f268482500344a0a400d124aac732356c51126d582eee4820040946a9176eb03138f8eacae90463834d6846d7582926b0d9533c4404108965746268883333555444720150346217b80943a4958437a61b289965ab21297ba68a7a1cb92059d851c6688888cccd1128d400c085855e1a5188ed0e092245ee95b2ad626de16a66da293165885553712711444389928c5163b00306827649b9254ac495a5548671321a78c6b971c3a6a72bbc9a1290400d9020252294a0000c90000c82000c84000c81000c80800b1412800212404a4505200085101291418800218404a452422801a22404a4444444888958eaa4d5ad211802c14d91ca9f06c84926870d965eae2a5a14f1260f2d69d6191e65e0a80112113423549883738960020547167ab49135139ca39c586ba7b8452a763628cb59276b846c96044484cd0a552150cda20008159059e6ae04dc4e2e8dd24a15aead70925d652f29d8ca6a1db2582222211117648573457860020435135ba1623b912aac68754a394b6798c3a74869b578946b9c98048451110cccce5d5c84898696800816319590cd05dd08ce261ea572d9a486ae32c6325e5d69ae6e128842444353811681338374754222120030157697bca943c83712bc6ba91256854a2975bc97a168ba9a65ca60ac889d1294d5444444c8cd09a59670004190dda55d0c862d0c56b29d2da61e2ca970eaf2256699e3226aea89200019040019080019020019010015282500342480948a0a400d0a202522864ee222200000e864e8c4d730ab358658ca20f743000c2648ed5311468f2d76e529078904d75362744322253d908888bcca9aaa91001021b8b42d4a12e48aa1c3265bce3db52c1d5cc1bb15bd419434c0c4c8c2666a5102aaaecef308800804ca62f36ad2c6a90e4751962b424d70f33568f1684335934738482000c84000c81000c80800a148290035500085500074250034248095499919ca1288888ab24cb9255ab500483a10bc1e59c8c98dc21545ab3c2a13b562b124d59dad3c33642d2014801aa80042444d045d660888a8e15d11118c00c19d445a88b062f109225eb1ad6455a0e9dd66d0aa254dade6268658722222576663333349b498111006015721ca362a3231a86945b7b4576ac8c794ab859b187448c9a224040044aa0400d1292412801a2520a400d1262666832a824a44449070d534eaa0060e2c2ed75064b9304559388b4f6d722e98709516ce8b8d5309374c199998930d4cc91114ab243a2001023b0c3a9ac192192cc1c50dabcb58e24d65d33ae250b5c3d64e02222248a46666e44471296896a0020f12aced4862577426950a4f8c735296eb0c5318cb952f0d8b3c1111122222bd189ac39ab320b3d801009acc4365c9423215d31c2dd0bcbd89d4abe3508cabc59d6250062a8a62446ecc56eeaab293310ec00a086463314d2af104b6d3626c84f5442936ced95237095943914424552c35c8b889111999b49249b8880103ac218b58d0d11c98d4ac5b23b243cadd43962b3dcc3212a65208d55549a1e444452a08dedd11e8c980280a624518b14514e2d594d1e249e2cf2699e86db0f21ade7292900a400d64002122a88692532222286a86ae4e002048650ced748392330e6a904d530c6af44a336c6b0f74ed924209202b12a930a764ccc66668ee8b16ec9110402e042a434c1706d46f0d8738a34ec48b8534af699293597193574821c5a093148888999aaaa135300082a193be32bd8cd89c4acc23d95314354dca9e314c3d52644c0a8100368080948a482500342480948a0a400d0a20252283100343080948a8d453cb12cb221111222199980100cc09db3a511e12521bd42cdb38dbcc30ad4ab38e5c459e62cdd010708444422222b24954916e004108a6eced57022546378e748cb738a7172ec92b8c72d8a8e553020c400d12e33308a4eaccc4444cc666600402722f94e6d24b46cc770af23694e8b14372b1694249910b893032443198abcc999a2111100180a30a8d1313c1c9a495c2b3d4d8bdacd45cbc255a9362d248044444828862662928e66d142cf60080d12aace5584864876790b2d42f6f4318cb36312f5572eb715403d3ba994c9b2a4140888cbd222299002018b58e3925cbc248c155e49b2c2d13b599db4d2e1242b4563d20e8cef14b962222d0926a6a86d864440020b31447764e2ae3864751378c8ad51892ef0c8734a316d25574c111122219998dd50c90b26341ac63c4801038a28b1ba1519a151e4d4c0db2be53b45cac3e2da4e352c4dd4108209a2544200089508209e25290400d12a4800064100064200064040064020054a4a1040742500048a84105c0a400122666762894cb944444e2ccf3392a80060a224f096c65328c7524d36f0b88b0d4e8376a7450f2b158916ce35444402f42082e111111525842347c2c4147a63a00103736ab59b81c48544a926c73a9892785b421576692ba376b2959e2104074491112d5228c4888a1c431bbbba48010099b3dca8b10be5410bb229dc4d261dabcb12da5264b42e5424d2083100042421761041702900050a9a23445888b91109a19ca2d00102bdb54b41d2148c190d3a2cd436631a2bcd893e4dae54438db1cf11100bd0820b844cccde55922088884d45ddc00c104498ad2718c9e26e1e55c5229aa1316df20ee991658696725884101d12829000449999d1120b3410912bbbaa1d2080100aaccbc5e41923139b53b52c4d8d4aa58c625e5498c4b25a633d111100bc260e1044488894584d10e23000418dd659e8a2a048850a1328d95e714ded2d66b19671a9cd2e6589040019080019010019008014223426e66c88892b464444e8d08f2a6aa010162e2b28443787284b4ed09397350b6ce6d7950378d4b2c4f0755c2a002c28402c480800c80400a14911d165558cc4ccd4909d2146229ed8802405086b19690e2148ce0b22dc669965db2de126f2de71858972eab0566277978a825b3644113584b3004012127bc76a6c8874b81a346c529b1395a598cc39ba55234769e210407448111008883b28b322214c64629dd538280a1e3213198a139c280cbb134ac52135bc4dabd4c642cce0a8000aa1000aa0800b201002852508203a12801a4542082e05200691259a763316891333815444465003021124b7b8a36a3941479528cb7a796a85126852cb94bc8c6975a0028814142008541008426014025014024214024814222017a10417248888999a12224200082912b44d398a2a18a31b3a9545c9c14d3b538c2b4bc4b9c3543108203a24cccc511088890a9a4d96125c00c1585c56069cca492f0a2285951e72da62a6960de56291eadb26833332222149661269a7589894700201654375b14319823cacb8165a476a498b7578ab975ba62bc89e21040744a22208889919bb0c2a4b2149180083b292bc9a420dd8ad1e32d593c4c5933c9d142633ad4c4b51ce120800321000320200320100320801ac800b0c8000b08209f05250820b812800244cccd9ad905554888861e9266655002010449e58d8ca594a4f1e861652d461d328ade8d932e29ea319ee9884105c126666324ea4904444d10eb322801808226cd566c6533093302ce94a8f94b76494a6b790f5502af73806200084842ec2082e19436a58281117222134339459002064918c978ca252319875ab4c665349b7a1b6aa6579b4712839a0c8cdc59ac620484526650cd5480181510dd672e0c55a60e09d1a6adf05aca2869f2caf29c94921a7892001690801690101690081654005150805160400584104f82824214449b3322420dc0b92aa94b3919999a62c8030090d62a54b2a1a5a89cc3d131e2c10bcddc33d25ce43d13c5d656108203a24d9e05969111095548ccc9d865c01411848e49228d52d4f11db04965ec5aae61f1ae2a2c5ea5e27278 []
private def s10 : State := ⟨[2306,2113,1792,6176,224,31],(readVec13 [0xc0854029014409804a0248121a405102821408a02500a8032809204842411204901480630114088844222091018484222109082,0x124091048424112048a0448222110886042821210888422901440a10504281128092048824211808a04482221108640310184]),(selectMasks 0x1e8fdc73fffdfe5b8bd0 initialPairs)⟩
private def t10 := readTree 101 0x400d2884001882025229290400d90202522a4800064100064200064080064020054a412800212404a4505200085101291483100043080948a4ac6c4444a8888917686a63220040362f14c92d65046e83534a90ec6ae339156d86f34b1592c724b8f440000111132a3a34159c0e15263809ca98822810b48c3b5c9ad54aba31c2b245d39c4b3944dca01210b625110846e24d61d648880080d445dad26128d049a68f2a2dd5a24d9d6ad854e26de31d1491a48762333374888463222215aa3002014155b783a2963278aca574689197a51684c91b469c5b4c3ab99e0895d844cd0cc45914e7148a00040951e6adc8c860528c995a32e5eaa59522dde15a68d32a6dae267888205a124888ad022222666eb32984445401206cae6f429686239224af14d24a90ad9744f95712d1686d2f9154411111ba24b8c088a1c412b333aa3480100c19b2dc8b10be2450b254ab41dd1be5aca2be54dd92d4d3e24540829000428809489999bd32c5da1111088dabce2438018210890c55b194ca89de35cad23c2cd23463a634abc521db3e32d206667376af544444c86a306900080e42c250f66c652b7953142ce92ad2e8b1432b90f6c719694b34482000c84000c81000c80400a154222ed8f4a966ce6d0b3112908a6a24400c05443138f62c8ea9058745728330d46f6b6f86d15369394778af5c052006aa0010aa000e99000032183214118166b62475caa413086599601295458b34c9a7c823b4794218376b87b0b72a98190012e81003581012e4020050a482500344a414801a2520a212aacb333999dba415528c002809909c363a1cb2dd3523d4c3290a654d8b915bc49e245c3a936510a26824e82ccccc66644440060b282f50e446d646cc4ae2936b50b630952e975912eb9512972844202d091444666277723339458581800601321235ba74398672544c8971ba5a9c612a58c3c4ab7ba6599822081684a1220d48aaaa999bb33a4429001812091c5ad3a1ca4b2c3348bc2d94e50b9420b449d65dbc8b54d06aee8888c224328acaf157584400802e46713830e8ce8a42f34c3671956a52cd7152b5670c54b933c20a400d12222d2732aaa4f669109224f4800602c4d090a32379530aa305686ed5887254ecf4a5956eae68c53844202d090111077022228b567847639ba8050544392a123173278405b6a195687a69c28164a5b94690044440000c999a6d8d61c4a232f112689cc815311442200c586e8da49e318a56adee4de9616699ef280640030a0400da0202560203042904a0068490129122221a13564663336494579a495a68c003051819c27623a214c6b2a978b4655ba79c816a895b743abcb378ac14d5444448c891dce6d6255884c80042a2992109655c5c6f0b25e92d8e114e4ae188e6a19951de72e803383111b7644292543b56384556270020931715a186325a14c489875b46ab7c92a866b83ac799abc2ba4241000642000640800640200641003640809550012d5000c20a412800212404a4520c40010c202522868990d8e72b24444a872222220180f6c242ed08559522514ea736cb268f7154b678ed0b248750cb7442223c4410911090c9221999980202cb0b9dd41a0c211aad3b65cc5bc952b0c8add352dbe33c54cd03102a8844c44a846726ae3420060e2c46f50d30486437302b4ec838a8d74eb672f58d75129371341999c4ccb2ab9111452bb522242804009890a15e3194c9aa4ad0ba43638d3425d25abb63d933cd2e50083100043080948baaa8b0899c9a099a53a9091002813d1a6244da990d195d3a2b4c3c10dcb6234be45d5ac30c364d06eec8d06aaaa2a42ee8288004062cac553708eacea83465316e6c4352911627351952973524490000c82000c84000c80400aa0019482006a8101928101841482500044a0a4001122f2704ac888c8acc46666a22258f60060308556e946d79068832c42b58f77854af30eb1374d358b84d0f50124a2c9888c31999b33211111280180cba455dad21891b093ce2c513a2b3cdd3cd465c0a2c33daccf0342acc87286e46664aaa4ccd78e00a0328436428c2712cb52d8704b6f5194f37492f1675914b098f40412c20b338bb8a08c99992111922801810cc354e3540bbb1d392e5c9b25338a492c22d5e4e5c2a1ae511240003208003210003204002c8005d20801b20404ac0405d0504a00084901291418800218404a14405c14800214404aa5619d218d226a8cccc88884444400c1610b05db08c44caa8721d2ad6599225ead569a12de6d71dd26e8833337524111a2222a5349968140020195769b1c8321423193657a89b48a67c45ba48b7cc687a8659e15999508961de6660cccd09909d900240550c44ede9a71c8e9d2a146c9b16e09c52b1296e2f25a6a2e88 []
private def s9 : State := ⟨[2306,2113,1792,6176,224,31],(readVec13 [0xa205042811404a0150065012409084822409202900c6022811108844412203090844421210508182841220890426403041810c04,0x22110c085042421110845202881420a08502250124091048423011408904442210c806203081810a805202881300940490243480,0x24812209084822409140890444]),(selectMasks 0x1e8fdc73fffdfe5b8bd0 initialPairs)⟩
private def t9 := readTree 72 0x82400144201844401844101854000150400150800150200182801a884001882025229290400d90202522a4800064100064200064080064040054a412800212404a4505200085101091418800218404a448e091112a69e84444d66cc999802004ec6dd258850931a985658ede319e6a0d48ca2715ef1ee6956092982842a1133333687444712222004056155b3c2396c143327792bac819175b8a6b7ca69847a9569489e03100062100748a8a9c899091123332141bcab80202d43b3e5912b4d4c13b38d245b19c89256409c4e5498bdaa50dcf066ace8ef111424882466a4ab4f280060c52378cf10698ae770a9642d5383524ae8c52b571832d5750694c111d28a228bbb2c099c1b211261cb4801812bc4c539594e621cb90e2b523dc48a3ab528b459d6360d5cde55120800321000320400320200285291934e608888ab333a15ca5a14a99c003023b8c51e0932650d9cc3512dbd63a5c4adc992d3c2a449d5cb656014801aa80042a8003a640000c85cc8504cca56e161d99eab1001958e40ee512ea0c49726509c62d548525e285ca962326054004aa0400d50404a901001429209400d1230ee316ad13926664448888ac92d80140624268d12e6a964f2856e31592d2b0ed74304698ad934b74b6f500a08919994bc4cb4432a21aa5001809138b2d458cbd9c4d25395b1a2ab2153a4dad34bb42e41e5ce0d2eec2224a6b1117562e63446400c0ea72970822f18a372a2f2ca74848738574e58b054c98684d13c08888000193b2b1ab1cc5ddde3ca20d5c4102a621085d00e3db51a93c4e2931cbc1c354abb1e154bd00c8001d40801ac0801cc0401c85209400d0920252282900342880948994122bbb3433088c1b119154a004809ba0d3b310dd3c1310ad9ce523c261bcad9ac3264d4ade5ac251024801aa0803a22801a12801c12401c12101c18801b10803b044444d8dd9288888005508d1c2021c4988c50e569d9262de5a0d2958e6a329662dc4a2042351131429888866675ba9240030981217615b5868167acb5493a27a723b9459234c597a68acb9c0444400010c9d90d90ee632f1ca5546ad2481971604330049ee2518c9e9d8d22ea5288d9e626a1a1e8090400190800190200190100190400d90202564004a54000e82904a00084901291592277774464c1111624532333b98005016431b8732177a4312c56ab986a32c98bb96458cac85ab9a927a81e9dc4444e66508cd0a19099d980200c96d5b0545cd86268aa132e4cd14a29ed18a72a91a172dd0678418800218404a45499962215d3044459088ce6c0182d5c60c628d8660b0e615a91caa495ad1d5ee4f29125e8eeb268366347139b2515227841440070934562a836a6542b41b3ac968c59178ba61c9759187a25b9224800064100064200064040055000d24100354080d140803a0a41280022506200085202c85200099366644713b28b51552883c144700509241cab6b65a648cb49a139682c7c91325a37a9b29137a85786a20f21da5cd112c88890cc4444540081591e2861eb08448d06660d295b0e55adee15a695ea6e2e49a7036654212375714416383229b74004056251987a961ab23c72cb36974887b5ca318b9aa5987cab369e106200085202c8520009955551a11338341324962416200503462bcb78c53981953a96248b7cb24168a7796ac8a627b9759a044448cc926265269194d54c0042520a959de0866f0c6552caa0ddab12d8da91e2ee0a99d7250 []
private def s8 : State := ⟨[2306,2113,1792,6176,224,31],(readVec13 [0xa02500a8032809204842411204901480630114088844222091018484222109082840c1420910448213201820c086022a01420a08,0x21210888422901440a10504281128092048824211808a044822211086403101840c0854029014409804a0248121a405102821408,0x124091048424112048a04482221108860428]),(selectMasks 0x1e8fdc73fffdfe5b8bd0 initialPairs)⟩
private def t8 := readTree 372 0x282006a8101291400e090035108061110061104061410005420005408005ca4a1100361080948a510801b10404a45249482006c8101291492a0400da020252292412801a12404a4505200685101291333332222111118657b4a7a674c0900451673823a12c31a2c94865aba894b76576894b5c4a78b6b529c8a80c9994c9044445556eece662c01298b1c1db05ae104655e0d1a688e89d22594e492260dee8960e9e78a47651111229585227633b8233008045143bbc97261232346a79b8c7946a85b5c8a39ac46791596caa210520068510129143266111143256b92889000077ca0351077616031b85852469bca2934ca56462958aba82940893c9e228da44448888ccd91662800c214451f2aca7244ca5692e61da26dd971058d5e11a2e9d9492507b668aaaa78213525553764441111004032b19689c5a4a5126835a7997c832b6b532789c349c1772c64ba815ca0bb2aaad431a39221999aa38888018092950b4219caa0e3c4add35b4ba1454c613d35b8e35c53dc64d40ae6d422224444e6b08f134c00c06a284562570583114ac692f31894ea6e87572ca738ce8b135302698311165443333258987cb344475100302612cba48c713448159627a8b8ba7296576b59ccba25917c93aaa11110444cce9e595ec9e98a100100d4485f24d294650ee1a6adc95ad5f0a268d9721e0a5aa9a2e68482500342480948a0a400d0a20252288886664444f2d4a2310350600602842c8ae93074442f512b62eccf1394b72aed17946b798b6c733c22221991114b20b441b0c03800c90ab29ca411a14253c5b2c8c2bb58d4b1cbd5d1dae29bdd4a084cc64684acaaaceeea674800602d022e572c6e6b2af0482eb52d65302949314f67517528571304ba1c4315b54bbaa2ab29199801812088d33d1c2c39e2e59534a3935cab8a4e34125d15e422de4d0904a00684901291414801a14404a451110cccc88885a945a2ced5a81c010485924d2a0d488d32145ee6a9e1946e6d5e71aa1a5e32f22568034443782222465739199960040238116275429842986c3751ab8173ba65375abca91756b46a9621521a6659dcccce6951d8c4400c09044ade0a2724c5d115a5eaf2e30995295aa11d896e8594e26867a81111275b44449a5369233300406519137a34c2143c8b82c7659527a9b8687a6b2956b2873b59e12540801b40404a452323336249111119864844948352720030765178cb31a31825a6cb789a92b76c58b479a562948ba652acba80ce4cc44449cae1d5111194c00c10848519d4d060a669719ee1a62d4a9ee254e9da2d1a6b29a260517133363222257519a6844440010234329b71c3246b51ac989c8765ba5a761b897b8a468a59679c08d915544444c951c9e519d80002a2688ef2de1405585c1f226c90d20d9f2490724d4b01ad0e6151a808c74836111156398657a4b422220040531252194a341923a876b9579a485b68b6a97c3c21769bc38a014dc96620444511111a1e9acc888800c05649b3052a1050a5d4daea1e8dae2555aacdf26af09d9671e884950200689437382a22111115c678a262c854439995200403713591a3c92641b9b849365765ac2b78a6b7858c49ba7b2a86b21888e9684444c409519b329d14000262648edec040b1a85c581710e1aca289d15a2d14e1c17113228de90a945333164844456aaa8bb222167300b0152127c35b63428a376b59a815a9b8176847c59379c9c7462a42a1e961c86265592d8dd1110ccc888801028484edb292490e5c9db2e25456619ec6a1d5af2da170f2456984a8100368080948a4990d10888864444da51af162095d14e80082d855e2e5228a0472a25a95cd05718ede59d670d2eeb1ce9e4a2b032166000032157136665552cc449ab3c2047106550865681379b2a3829ba17a213789b97a878599c170c950c519a4ae490c984440001e9e22712c15c1d85083294d26e24a94e32e2ce495198084e6987280111118459978a3333556798a222200105425233915b19324b679ac879a6bc84b87964a5b367ac4786a211110ccc8889d505529a14da4862ec00c05c98593116cf08aae562da9c6add6065a0f269d6e25660df290537762222a84f74ea8438f98666a840120b06c7835784386f0c8f3750cb8514eb28b4cf2905448736c34841ac88889191349b23bb521200084192a2b4648b8ca161ac34bdd539a132db4ac5d1bba540dcb09502006d010129149209400d0920252282900342880948c1c2288889111123ad4bab33308008341433cdc360991621e55aba4aa1bdd4c21cabe5d3a34d1a98dd1042aaa42842666ab177730e80114e464c0d72a868a76ac24f3148982c6f3433094f4e2d13236d302aab28911199b8bc2935cd12200281ba50a461adb14a1dbb514e0c465b50bcdd49bc0b642a6313ce08888822224666acf4ad14d4470e00804a26313928d628677504b378e56ad4f12ad5364f0ec5138eb4022bbb33099999c525abc588891248038130a9561b398b595e4bd2a425c53cae52d9464a48e2429db4d10aaaea642892952642a9286d9600011130256c0cb4a9388a0556e38c627492ce47934e5636e026d946f482b112218888c28d13a4d4c5311199980283a1b3e0a154a090c9e4dc3ab14532ce5bb5ac625c539b4e5c530b110948a65674b8ceeee87244c22220080f024394d1729056e312b6f46d6c72a959952ac7648592d9354c24a4100364080948a49502006d0101291943ca522611111794423b355b8666620040326187acc21a13638974b527549c8ba5a3c978b9b8567ba5728ac21d50ccc888a599855ddd2092a5800c144ac5b25cd889d95e291a4525ee86150d72a6552ae29230ee80c774915a666225274b71ba85421008036a3b267792c67914a3b8655c89ab14493b8152c543948721a0332e8cd0d5984888952aeaea150c8020058c649b14cb19e691e2e595ee06965316e61d0d2ae1c71d0a882838125352434176a7781856a5277a10080b25497685747561249cab3c92ba165931cb4aba396cc18369a81243a752222111116693484857357224300a03421596ab21c142c547a983793c58abb8764967ab9885b9c6a81215c888cccd94c5621adc69c80240508d05a688ece09d5262d859e16452a95f219ea6ede9592608754333311119672b859884a63007012314269a3681c45b8ac692c57ba249957b26647a585bc39a12a0400da0202522729046a8a22222e50c672e50a8aaa0040c6a28cf36a3426b086d36f591568c4ef294d9170f3865375148254c3290888b289999bac111100302590c39e590989952a4bdb44c5a352bd5c2ca49d2ac3d34cc090ea6666222332c5510a88b52600e0246284d30728306d08eb5658b16ec54b6ed8552b6ecad89342540801b40404a45e2cd48a8858445465611dccce10a8800c118859261c94c5d66deb11a17185ead216e49ab28ef2256e6a98874533322221566187845246760030812b4169736a2865781469aa47bc159593c2794cab5593b9a18dd48c844455d861cf161a890801811c865226c864709cd92ad62a4ded21615e9318ee2a54eae6849482006c810129149502006d01012911a444122833733c966247b255986678b00105234b6524526326a418b7c98bc91a743851a9b798bca579a86cae04864cd800025ee8854d5980c851222709d16a22c58c01532de69509295e4b04ec1c5892b18c658e9e8847569a8111176b5333334759222200604a112b9bc332132a597b4c8c9a48765478a65b9c8545689a7a219d2255084445d5a8ccccd9d7088880180508eaf04f0a04c9165edb22e3269d521d196ae562e69d22d690488d5508d98444456aa5c9a22232e9948c02024c4529d961a066ed08de97318dca514a6b1ce609ed1d316daa83785344111178722964629837800402511526b8c47128c93ab4659a78365b3972ba3ac9354a969a0de14d1108889c6d85991869555401020c88c5ae291499704ea51e26dc61a8de6c5aa9626dd1f26704a81003680809488cbcb2a2a9111138b199ac625c3cbc80081b1121d2cdac11bb20bc54dd458ae2345bb0a54e1dd642d325306f0a68844454ad30708d52a2ae00802644e2d7189450ad86308f276ea2d34ed7507236d4a8f3734333344aa0888c1d22221acd911100303c0891d233930a12e5bd1c4c5c9ad63b9ade4d43e21cb42ce08cc8cd50a044446e8d8890a7155a2e8d5081c0250462598d63048f215e6adadd263296b091e0ede96da5c92ab89c6c7320000649a321555553214889816b0714ac55a0544296a1736ab49732b369742103b7ab269c12520801a2524a8100344a4904a00689414801a24ccccc8888444451d992a26196800c1505d9ec8e0498c60aa2519ed51a1ed66a5712ad6a6e1e50b29a88722223431111128654555890020741655893291361534672b8a979ca64398a47ca7b988b3a469815514c44448889254d19a1a600141904dd9ca96ec54899ce521aad22aca6d2a1e6631ce84dd662686348951112322549a8486b238001024765bc2a9171a3284a617b595634928737c49a9835b63abc9c0a19c60ccc96d05a99d5d8cd110014048c52e629eccd91da616884aa15c66d32a58a292f26d5d8b27869773595518c9983bb1a84b6771004072532a7b7a965b713c89642519482a384ac16c8613a632541a0224c999844448888d555158a465e00080d04d15ae9958ac561ea0e552e68721ee611ea0e5eb25ee89288689a644232252558379935a9b1110060821815a2b4745b291476c93a89a8257c33c6917bc343746a5a220888d0cc4444a555cde1f2a49d4d8008211a15d0c844d5c5da6a2f1095b12696ce5aaf12e61da86e7290446444e6ea222228a666aeac5250506a140134c992824ae2271470978d2d0724f6ab573196af08ced5897501bac1a2211115cc1aa3540b8b80204a91b0b5c624143a89dca5341bd0b2cda8cbd54b8d9a152cc0911aaa11b308888a549993cccc3ae52b1004829b24538acdb0c09d3d15b622a1dd3b14e455e413ca1a395c5508888444666731230ead30ce3440080264ac2d69065286e4eb18d5630b92f4f3034c8b974eb793342222199991110bc0bb1abbab2cc8020509428b4a191ca11cb4b8ae5c6450b5dabb653cdd4321464e088cccc911044445958eac9192a5e48d09c2001f05669b0d0518c51ee48e16b209f2596aa1e72d5ed9a62e8ab02144213300006c7ab9bc33ba47655384901295b43036b0b68123479a681429a7a69872768110a89c04888861644cccd111215d9e6c9a96ca45dc0101c4e29db090e508ca99460def2ea072596571a9d6ae3192d66c04a4100364080948a4a8100368080948a482500342480948a0a400d0a202522a86cc2222000006d6870a917304554a7884e20d6e32010328a6f50c768cb359926ad16eb08f932e3744322253d908888bcca9aaa910010218bb42e2a10e48aa1c3255bcb65d43a9d5cc1bd9365419434c0c4c8c2666a4ea2aab0cf0f08800804c663712ad4c6a8b053578e26344d70f34f853109432f297538333b25c4192a212d3babb1998888030091a0acc4321c38bda12cd61452ba4dae4db13d1e0d5c9359d0044444a8f330f4e666668d30d222200408a2e799446572632ed7490b1572d8a96d092b4e82d7914b0d44222219991114c228c1b9b4bb5132d802038940b52a1d9a511e3ac5b548b63c4d8ac33e15e4bc2d2e0cd2082500342480948acb8a1a2d3d08889a14414431b0008123294520c3a0b544cd2bd941b2e23c9d9e3ad5c95d2b349e4f0b088706a4c3352850e46480060aed0234b686e736ced0a84e335916a28456f53994d12795242540801b40404a44c8ccd49d046c45cc99511199a4c8c0102169c5a64c5d8560b15e62e95ca2ae4e06e7168aa2dd1a91b2905728596111144434631a3822200602597134c2468142835b96a75ba63798a5b1794b7ac38ab5980daaa5f04445110d21966948880180d05e0952b10450968dae25e6dd4daa0e31d6da65ece0a56604a8100344a1e1991110888b2a33cd933c9a51e42900203a889acd1941350944c251b2bb544dba633ce5abd644db45d5508888666444429026a774ca4d0ec0080e252e2d887668446f58e372b10d4b36b0c352d34f0ab7153822221110888a9a5993d41ac5b448020538931b621c92089339c654adacb9c5b542e3dccb62cc2bce0a8100368080948a482500342480948990b30000190a2319cc585ca13c2ad548e192b835a0192033a1b650c8b123cdc310bc255cc63c0be500a4f322666a4cc2ab4f06c8800604a8e4291726c6a8d12eac5034344f6d130cf75378e946372832a511111199ba42c4b42a08880300b9589de3d19148a2b5c54bd6434baa2cbe53244ad9e522cc08888844445512ca6b26f50e22200806a4ce2f096844a3906d2b5738d6750f74b2ed8722d1039334222219991113aa0ad5341b490c580180b92b0b3a1d9a51524ac5b538d5bac0cb4c6295ae44c9dbce094420068949290400d1292540801a2513cb95dc20a2229aab8931542b239899802809209e64bdd5aa211c594e5339529c348cb53e43cd9c33542e4d70d034a8f3374aa44444f2b0cc67460020e86856d784ad24734d70e8aeb15922906352f42f6711482ad443d5b4a9999b3e58888a14c91c2aaa00100b1b24488cd2e198add3c1234d9543b21544bbd5e24462bda520ac866630e88888d0ccd2c644430b600602e42552986c6852d6f8b53702b3634cf10f6b3470b908b8e548225245b981116366a4759c8612234300208a1436cb267c61193958bc74a675398a49a85b787539b27aca42da0d0cc55c488890e25ea0440081d0525aaccb14c844e96da5e122d9ea5159e1669e295a54e588410561286c2864a000003726b110ccc4888870eed5360b90eed0a01092a8275643864b35665231952842642b9755045002c28402c28202ba8202b2132335255111116a849757487932a3200b0461639753415a9192a98b7c6482a5c624c3b84a29877658aca622800154200154100154080150a1ca8988913112a22d65333465c0bb80204a895bc55330a11539ba2c5d4ad9c4be0d349de4e398a9a45d310820ab40801aa080aaa040aa84e0a4e9104444565550cd9d52ea0888801418c59ef265c91444cb24e1aad12da5629e9ef2260aadd95322a084104f1248864eb022222d766e58aeaab66904f2690a1200842c32c88b162f5865530d712e4d5870b8f4974ae6d47397164284028a82028282027994a100a8a080a6a080a464df29111084445488965aa2644c9d1000c1d9216e46a5908c6d1e8d62c4a1f1aa6d5aa5e71d62b18eca29860805160405160205132666654c4322230888c90aea6400e08c242698704e286d36ea990b44d7350b2d76f2b152b44ed30420827502006a82027281027420826c82006a82026a81026c1834a637612b415155328c8954849260070216135caab96541862a879cb3643175823b9c7a84b2ac9475a61288400d882025229290400d9020252292a0400da02025229a3214ca8444455a61d8d10d5552d08a300141d85ed326144a1050a25a8ed5d31dae4e9af0dea628b24e6e8b2c0225933333592b11111768976a4444002085341483214a314c68a7b595cb76a989b7285c66cb77a6295a418d04c625dc8888d19a99621150c4440081a4696e2ca1c491d866a15dacda0d15ea4deb26f2e14d24aea9847429536aa2a82ee46ccd776f82652800e050a90d6b96d2f8ad232714c8588e6c430543870a853754f374c2438888999b11314baa53142a00404b8990ad4cdd8919a2b25c53ca5c3ab56653aa135b4651acc088ccc911044446698f295e99b11488a242001651869acc50c5c8dc9532e5f2096e69626f1e9961cd1f226ea8856b592111133333746c74922220060152a84ab3123132c4b5786998564ba757c4a69879c478959c28100354101314100eccb5aba22a18999b93a8b354a4c1b1091480200a9944965cda399b10db4c562ab563c10caa0b3c5d4d3a5e455114007140801b40404aa0407085d0d08b0844444dd559e6160a12514ca801019c58a60522895072e25e96cd972ddaa4de9ac8e2692e1726aa84a410036408094891193a9b08888d5251b2aaacd623164a9c04004b8a0d21153d0a93449dae23e2c1cdb631cc5a3b594dc3e3557140801ac08096c0406264850c8554000027119dd615e51052aa69cad8c9d901401931486e24ee04d9708e45da212f04e325678a0400da02025602030326508650a2222288890d52aaaa4ce60080f02c24ed4b282b752784f71064f374c651592cea792958740482006a8101928101819540801aa0406ea040626539bbb1b349208a8aa9943c42ca3d13002811b20d65be4b2a0c310c9dc653218bac14de15244db9aa4d5d30660e42888f52042666ab388001112c4284eb106b668608d4f63856f344c8341362b60ce2eb34d34502006b01019281018993333928b1181127776b45762950030481615463cb717aa594b8c28b5a642928c9aba9349785269a24100364080954100bccaa0400da0202550202e32904a00684901291653b41112222253895747c75946600607b141792c2b1a627393658741a48bc5395c34a98ba698bc8aa224d6844448889a1de9255d9240040d4920d9eead45c8a4ee691da1e8d25a2c91722a0ed9145e585333147883657169b96883941220030a549729a3889892485267315746a1bc6bc54a176b7abc259c28100368080954080b8cb21219998888c213dcaccac22930018538c0b4aa49d8d354b42b923b5ae5412c1655a3d5ce3c9c4e0a2100362080948a4a4100364080948a4a8100368080948a4d0eea46430342ad10e848854a82867200a0ec278936f9450828712d456aef90c3536d4652b78367395370d58341ca40c913ba991aca43aaa33003061091ad5d62b89b1449b2c3a0a3c60dd4c59a4d160cb25d5bcf0d0e2a8a6b569044444756eac222200c068a85438252aa4370d4e7926f19356952e6d690b6f3072d0f442aa999a22209110bac4955b4a33998010289b0b22ae4192249cc38b155e5c350cbcadc3d54e3dc1546520f56ea84424ca92ce2eeaca664882800603050d38f6b51264e834ed93717950c2b32d944682698a7735482c44298dab8b343dd59b33ca1121221480184093b252c35e3590b2c9d3c529e58cb9389a4d664aa1560d4d5114009540801aa08094a04092850da44c44888899119d715562de04d002c258861e32954508a90dd1a2ea5a8e462dd1a71cea4df156eb2988a0048a0400da0202550204842e8684578222226eacf16b048c8a65200810e2c54c29124a839312f4b66d6b2f94c6f97247511394a9574c23244327811111666593323a957856327944a00b0431819644c8613458392ab7c527b9a8a2785b9c6ab7525c6ab22810035810039808038c990b190a800003336420ca5a9933bcd588285c3b5ab06324192cd58d129a4c1a8c95424c2521c0ce120801aa04068a0401c6515548489059a29124ccdce09996b0d1e940081d05872556cc9198f26d29e315f060a6eaaf1e262ace5e0a6eb8 []
private def s7 : State := ⟨[2564,2306,2113,1792,6176,224,31],(readVec13 [0x920486901440a085022809402a00ca02481210904480a4031808a04442211104880c24211108484142060a10488224109900c10,0x2421208902450224111088443021410908444211480a20504281128092048423011408884421900c406103021500a40510260128,0x920488]),(selectMasks 0x1c8fdc73fffd5e5b8bd0 initialPairs)⟩
private def t7 := readTree 560 0x60400d12a0900351080611100611040610a5082058254220068949442006894a3000b22800b24100362100b22080b22020b18a54020582550200689492412801a2520a400d1222222494a46666c4447128e89338a0120cead024682537462695144d6f8ab68ed5189396f14b712d8f50b758111393338ad389999a1233355e00102a089dac3491e4b10b1dbe22d44bd4c22a43d9d0bcad4523cc5d102222248a46666c44471296892b60020d4aed0e4682577426918e4d346b5296cb0e93950b8f2caf5913480aaa9c2163bbb9111199b328d22900100ca44b39c3a925a1b3b55c4e0aa3650cb8dd611a645d0e1adb4d30829003448c88c3a2291a9991118c20a22dd804031ab5d326209592449a4e11d2bdabb0c4e51e3d52cb5b8c3e54d20a8aa64442222c4e4706b12d00040a6956ce2b56a5125436f1472d890c8b2e702d730e98872f8d342111113233429624227495556b57a0010546357389312563c1a5b94ac678c8249ba7492a8ba6879c78bca60444448e495554989110e9964024149d191aceb049c69145e8a6d60da0eb25eca132258edf1e2e68776599298a882ab564663177414315500703214b96c8787b4965b81a352c25a316c4a389623c7b5a18c92bac12232228666711113ab324743445c15200108754ac6892146c64976835a9b945a8372a9b71c3c85ba5b9a67aa08551662cc000110d488485a25e91c963001acdd41926c84e6e8a157228c6d89a4628d1b28e5206702164688080000cb56622159b83ab3179745863860550865ab19247c294a1b54087211ca4622a799c11111345a199c1a42e0ad0b8988b3ba4c80102430e4d339409d939d4b9d2dcb22d91e42462d5ab8a4e5cbad3570222288b7900000c78a844cb020f4f2496466349020f68e204756b04d2b16c68d40b393186acad533c2482500344a2222568543a3337162149941114600203851cb38a2317829b97675149a8c97a5b6449a6c3c5b65a8b7ca60cccd6066588489da5d2a105000806150aed964c90ea650e595ea2c69c99463071ecdb29da269668575516688842224554a639a2200503613127b6b52886528a9ca4731b48937aab49738197149ca69c08889a611d4cccd85e06285215402410944ced95c8e8e09562ad25c5b21a46d29d2a6d19edeea61a7848a890232aee710c8c27444468008042a4d7962c90542cf24b5178e62cea734906d192f52b6e73738114129abb1a9b8b30a520801022c899545cb11d39b3533a8ca54543a0acd9a4615c4acdbc809209400d129052006899253481c4666111133a7559825400305927a8b6791821366515647cab2ab84729c9b357a4cb3a86a49a408888d10d61e4c4e211999d940081cd4459e12c8f2d221a944e5e992916e24e6da865e8570916e683333988152521227a6749b6150080375446c37932628a53a54b78a91627491bc1286ba64198c5b9c0888a9ad51d451125e5a20cceac0280994460a56490d18f0e21d2d469acf1ea1a522dcd69c6f1da67822223444378431488196525a7690040537116ab89247c48282713b65a95b73ca9635cb691b75c86aa0105124619c48a0e1a496cd55d4c8c0202c5d53328a5215d90ca84aadb25d144e1c99a26eb2cd6b245a888a002c90400d88402c88202c88082c5292540801a2529a42911108a08bb332221ca94e2dc5100301b88bcd12b59228e56531cbc5ad9ce53c421e339c5cd2cd42595712b58c2a8e866668884444c2ed47601210a2846c5868e8514f70d2a30cae3734b4516771234e2cb2f7441d3b9aa944343142222999b635ba2008048ba8dd23c42a341a651adcb92cc313961d5cb495d65b0965521528a666c2855176444c2f8888a31201602c6f90a4b6c6485862f72b50d4b316ce2433128f8b50e947348341231b8888abba2cc9919a22492b803010c1ad64d88bca09c93b2de545a9d34614e515add4254b423d20b250f4eeac7088886664445231429600e0ac2628d6488e6465778b122d4b16e334d38b50950b9732ed94c482006c4201644101644041621492540801a25211111429a323332a82535948bc9b965500a0627158673129a53158b49ac76bc2a7634294b8c9684b747c85bae088889111144444e85cde4d996400824d4519d2108710860e166dab2da4e961dea25ae6329594ede7897ba215351219336000066032144889c27a5488c1603504cb97a542a57492c13b07162a5b631693a7a20888a5294daccccde20699195ea0a6401c1914c631248ea88c66ea5e1b172496e992dc7272c5595d062e9822226cca49711117b834334396b825006047a13157821ac2a328567b49ca95683b4c9514b85a9b89567a6111914a52a444088993d4cb22add38801029a430e4b10ad1ac8dbcc620d542131db9dcbb62e3da3b5d1d20666ca8ea844444cccf462a801206e24310974652ec4708b3634ef6918a34b3490cb1374d6f28111122221999bac23b63b590ab254c400201b890b1e4941a519432c38dcd543b4ad8bcdb2e4ae50dce22d4091111121ac88888d3b42c21b35bd3d21a80104218cc3093490c3b2a649d5dc9ac23e52e45cbd5ab1e3a2db5506f0a6882222f6e4aac8c5306f00080426a24d7188e2b0ca75692550f66d9372e4d535166a952d34329933c48888a3d1999c2cb911100300a298a5e1cc90992bb2455ccc55b2ba5e5243b945d2b5bc4e110405910105845249249242444428882aaab0e7052d6f56b538e80040702c6d89851508b6b692e258b4d50f727726cf02f46d2f4833958251a9a111088894439ccae5b93180102b8aa4dd0c9c341488e3c23491a9ba55b365ba35ad1dc3d64d008450648ccca11cdc89121954d9400c1904856a62c4984d1e15e09a8d665b1eaed21669b2ea1d26b27852222161863333432842545007056141aa96b8239318359472c5b8a6917b5c69cb479a847a941c9cd270c4910c4440003066c1aa955e30a4c156d059c6c42a4d0b2a19a9e0a62c190a8d9e6098d26e886223c7bb3900002551111a55ac70644587293044b120551b169352a6878a796c61c830a36798293bcaa414bacb0addad8888999a222439c25480183b1292325c8e589a5a0abc34d634513c1cbe33ac95454291e520d4b0eea92a4444868c6c69240140ce2a364f370436e848cb1472f386c30d695126b394286af2c09bd2334c3c89113aa9c536351192d80200c48965c2d965329cb5ab2390c1b9e4dc2362e3d2489aa3d6530466630a32ae4aaa6874cce4ccee888006050228d3086ad746f2c99236a4d5588f164b5391952557122f4c2333319991a8722224584ab6555a2920050361142394325b9577637814b6a9b678cacb2768a5c18b98aca6000004888514d0685554a5df2d19ae004ce699894072096d42a0525cca92e1e45d26a10eae5f0e6833333222211111a48a462c7896b72278940500745519623832b11c3687ac49bba49c8a87b69c57a86b49a62ae1222222854311111466b49995556b7782840050a4331a679261921279b84a36c857acbc498b6b35c7a67c8b3ac0c8cd62d44644845f0e91126899802c09d4d2b1e0c51844da195eea4a5189f09ea6e21b1326e16a700000263511113444cac65914a5927b08c623194c7041701c76a295348b6589a5396a4a5b28302a69e12a0104712a8aaa51104227884532b6e666e8d38b0008034c432ed2a46712a35104f56d96694b748f92e782d74cf7195421113333abbbaaa244520c2d4db01800b9990c3492c3b213c4dd2a40d58bcaacd8d2355921cb5d4e0000044442223554c8d96a78b7460ee5032a872e3614405363610ca9958ad270c87153668d0a4d893c440416094a4100344a492a0400d12910a2210bb94d9a9bb62aa8a089c4233e280401c90e555aa3c4baa58e361451db9d8a1534c4d311db453b4de2d80d092d8eee4ccc70a2968aaae424600a0292c34f8cb68aee8690c7254336744f18a7906571345791534419199caaa40888c5139b32224611900083adcb523c98a28ab12b4bdd465c3d31618b2556144a65cd2c52088889266d6d8cccd2a86605965e1c80281518c4ed208e8a686c4a2695d931e617131ed55f05a321ee5a9022224aa489333312857765790020546311794823a6329b78945761aa485c657b856b1897ca99608ccca5e92a10554e60ddc905d5599801410d886f1a4d6eda969d9f08e106e0b2e865161f22b26a0a5c698482500344b23b99110a5c94441dd0b2b34c9a801038a52d389bc4b14e63422c13b189e25ad0bdac1dcd622e15d51044451548ace66662ccaf28ce01004a862264b247574d2d32d14e82a8f37198eb757028f90c92c109120bbc0cab1b3214b9aab99001050c35a6542132ab4e4d8cc39e252289c3931d5e1d65c28ccd092a0400d1262666c2448288910a5355491664ec40060e2caf51270850694d2ac39564c432974af937738cb02b72594c122188880003b926133009a1dbad0c65195caca2a88202bd4149b5a10d8463c349b13cc21d48b4d0c6c84442222ea716d2b056c88e004102862af6d2846c329472f6b90f27750b90f4a552cc94e47343c193acc8888a2c1999b44b291100300a150a559494c189942ba355cce5b3c2a1a63db3e52d5ac4e0844444c998c95508d09a62555621ab04ca41c02ca916a324495a1646dcf2691990adcf29e26de52ea211cdb2b8237a6366131121559848416a9a22006013a574589b54691823789a25ca43671b5972b2cba843b679e1211111344435662aa3c24776765a49b143080093526a8c41a67415671b73982c4257ba979ba89b52c528c3bac04445110cccc9dca4aea992195a40101461d498ec5d0524cc65a5caea14a5a31d66f0d6a2e18b2a70322251b48184111732693446927a0030254156c78214ab7689a4a9bc352619a8776c584a936c85b9e12a0400d12444446954222234b36d0af467329784e01210a8c6ec9642634522e4ae789571148af8d730a70f8d6b38d554111122219998ca29d120d531b5c83800abc30b2994d5a41194cc3db0ad263c1dae48cdd43c2632ce06444a332c34c282ac51268b144ee00a0426ce911242b72d0d6f28f566a4763129596e95946938c73c2520801a252495020068949209400d12905200689483100344a214442133216663393447885004052195768b43ab34c6837a2b15692c1a5697c9b78a1879a5a2cb9e0898894444d2e9cd50d002018c9465d92c9e885330ae561868e950ee25ced19d5e9661a324044431111222226916a768750010863a56742b49512925435a687b97498a3987acbb5783a3b1c981c669d6d0888891192220cccc01019444d8ca0a90ee088e32de59686705ead59f25691a45e172668333331a716696222298744544003046115426753242a3648581ba697c78a9b9c78b2a58179b5ac9c0444449148cccd8888e252d11540041a965d9dcd0496e84d22b09ae0e7252daa1ca72a171e5a2ad67823333111127957757395841443800304269668a1b374219c91c52ba9385c42abb75c8a8a56745c8ba0105200689111112585239792623a34444a70010927654685412cb531a47529ba689c3b87a628b4a9687c753b9e04888870c5e60d514989d20c00c1d445916ee5896eb1a699049ce1629a71d29d5cd22f132a2503858445446bbb7192228838712b6a003065491752b8b8a442aa136b97c7a9c351665c729c63a9728c1a408c88a2aa5c4444d10c99d0d15a148401029d64732248511a985da0d6a6ee1670dc8da1ef2ae17252d9e9842822accaf4f13264448886ec9351220040862a72d743382c50e834cb12f976b4cf136487918eb75064d4c11113c4bb29999894a4442a89001023ab09d3a411ad1b5b444ba530db52394cdd42a58cd2e48cc04644ec8b774222265072c8868f9712200412aed038f042828b76836d2714eaa8c547924d5879530d56af502412801a24c889605e19c44448d90eacd109c4004121652f22485295b1e96eb258c915a0deae4e69c59d64aa1ae886958642637222233344414970020561315a673524a238745867b19ab7489193ab785ab9b981960c62106d868ca650a98ad559cc00c185c95271f22566e1eaea0864d19144a18dc72969321d6f26032444111100000c3c45288cc8b246913269a7ca9375095a4ca1c0081b2397654482369b5869b2378b562761bb012540801a2488888d6a444446e5d2da328ce2211e4800c1d954522049ce88491e4eeb1971169e6dadf1926a4d721b12aa83994668b72236118459225c9b11100305427a51bc9126b29149b7a3c8a687948a354768ba354c869e14ccdd9884885c591111488e2985800c05e64922d0c499091a29ecd726ae721d46a2df2e2a5695a2781111426385863bb9aa724277394500205146179a81b2478ab5b38c6a99cb54326863795258cac979e1242444430ac28888aaa4d15067052af8e4600a0e26c276f2487518890e8c3758534f8d373570ad12f6d5934758449519dbb8a991c248caa23cb111004011a8b263b51a51c33c90d5abb5448ade4c58d2b3920ade24f0466710a22e84c2f354a4aa8d46d20100426e8d72862a7134352ad3684e734cf6570384f0cb6994b3c0888a221999cc4b1b252b3a93ac3800844922935a0c9ca189d6463b2955bcd314343d5c8c622be14f09502006894889a8d51565c60455e191a8551e9ccc8014098e4af32c9d0d65c68daa72c610651a169e1b26ca286cee32a07377a12623254231b67685a91400706283a4c95697482b42b5391ca64327851c9ab156cb887ac9a1a4ce9d5c9ca0518ccc9115e84440100a559c6f1cc518dcc6a1ad4924b269e2d662af1b160926a270255569968842667c9543335841aa0070361231b48563a97839a846a52b12579cb6cb742a12c78a49e04444d10de15622a91a5c9e0851a80041d4cdc993061e528626d88d6271325ec8d5a5aea69894af2784928a002c88802c88202c88082c429500816094912aa933391999b4b553c2441c39aa0c880280b10a51ddab3c3529c0ba129e4dbc64da4dd42390cd3e64d92557044446666ca22f1425288968b5000408ca26906e655366542952c36eb16ad8f33508ceaf7134d38b3c18b324cc543a0889111194ad33bd880183a2a95b653410b493d324a9de461d2323c09dcc3de2c2a0cd520888f2c6664623110aaa46ae943322c008064e430d0c82eb3086b395664e2e9597942b70f972d54b2d054c36122e25652aa1110888b0d9ad4c3b80104219c5b65128b89550bd3a41b5cb4bc2da6144acbb1a9a5cb5308610689ccccd67161c8889a2daa51100041159d64c8932f0a0cc921c55aae71ac696af225db2a5e05cda98466111173ccb9700064230264580a9732b151916b55106c5a8963427a34879720a4b48293a879822200b22080b22020b0ca422226e9244444ed6a2ae68735970aa680020c72a4cb502552a46b086ed3574f883168e70cf50d69317895542ac899c3b3199ba4911135242d200182b88925b129b1cb165a53ce0c33a5d2b955c4ac30d4c0bdce028835186667154e8c4aab132cccc0080642ea578c8732c6ad342e8b651482536b450f0f37836f913c441016440416111111222375736a2a5668b9b6c9b1a228361040085374a41b1acc2697ba69c358c548a19865bcb32879567392b022020b04a46666a4aa2422284514c8aeb8d17474af0861200e96254c7064b8a362b4c4e93917852f472e8d70f4d9298d7160320023304022c208221933331211425887539a616ab4771003072418276c379a18b8a75468c982354c526bba9456495ab19c190010d82010e104108c99992a2a88888c515c5cdd4ca1983803122b3c4e1b09a8c8a9d3b46592425bd13ce55243214ad64e108207d08402e45420820c2082042081f9922221444133336b462b659a5a3294784002051716a83324584c33549a16c87b69872c56ba9875bca9719aaa21041061041021040fcc914942c18a2221c98b33254bb09980100c38aa5b291a46231be52cb58ca93d44e5d32d1dc93bd44cf09288400d129290400d1292540801a252482500344a111253995a444747288296684596600801233671c617979864614952b8a35cab743928a5bcbac7ac532ba80ccce96055998849d0dd26d85402805d509cb2e0c99a4da4d52de2684995246f071e22b0a52296e702222354536a84336629954568a00201371179898236b56ac95a31847b4cba7931b546a2c7a857949e14d5444448c89904d55eac58a0f001419ca921246d5088564b126a2d8dde0eb26d9a5e1ad20dc6a268022221114587733399946b8746530030725119a8a6239219372cb5768a44c8657ba6cb4893b4cb6a5a016a66e1ddcccd110888958a058c593000c2ac4491a9e4c91dca5dae05669645daae230ed50e616d961329866c9884742271b55b36354a8343111200506749a18636181853431ca9b52788c472925abc736ac4ba9c2a80e69a585e1c8454d50d1ad2e1c88555400810ddd32b1946c5949d1660f1ca862e4d932ab224a6e0eae61aa04444c70eaaaa29234428670c72956eee0040a2d748eae4a78656a6e76c291343368d95083951338ed0537502b40b23cb1b9999112222d38c480405988d1132259b9a149a3d4c328dacb3dd40dc612d3cd2accd0a8a09e5dc644455e56d190510a308e98e4c01c0d4984d2ec8d1f070f2594aae29a5e052d6e61ab2292169e5ab83334444222268ba573917251a916800407315216bc3424c2387b8c965a69781ab585a796976b94bca00f11045d8e21615a0a5dc88a50cd2d86ceec008160452e9ed18a848e1f19ce91625b29e6e5d6b1a6d9708c66ac0a0400d88403a8820383291194588b21aa23a4ae39552551ac3130048109a8e53d93550e425342db9e48b39c4a295be4a2b5bc4dc6540488943464eaa6683294cb2ce440060a90242d36e8750724ad2248ead0acf51236f66d930f799134093d42333313c39a9a15a2d5408b805014a289ae65323b31895cd28e433a49942c3d9ce65895bc4cf0948200689422228488a4aa70eb0d75434d84ac8e8e500120f06630c882f496b4984f0d276b65278d0d5652f39436652b95c2b14b198b3b999a2211112d23dc2480184308925b611b9a394bd645ac8acb38d5c4d2462c4ae2e5d500c8007ac80078c80076658d61a92444445f2ee2b111508888010158c859ec4e50ac68969a25f0e6a2dd651d61a50dee30ea678a0400d88403a882038326664a8aa22222ea4d30d0eb09345600a0e68c35136628a631774c52f88e48d4b192f9145572e4d27402533366661211154b38837775962789a44448300605322149a731cb6871749a73b528b24a9c5a98cbbca5c896bab419000e58200e62080e0c99d1a22208888a944cbd52c21191b00202e35be41398c52488d4b54c12dbc35962951cbda9b43d23500948200689495020068922228133414445485a2336874366a993002078115a67b29343264399c8517ba851cb4a7769c96c5658cabaa21e94eca6684885104cccd9261d5002018554871a5c8dcd264dd2986e149e69a152e9ae0b269d32e783a85411566611122243447bb7479800103a5532b7481b9126642685973ba87a35c4992ac78cb6c98a028100359000dd9000c4c9919a92a88888bccbb54522c21210028319349c509caa88b124b3c565bc12a651bc5e4a3d5263dc4f0c80064c10064c080626448884ccc615225adca8dddd5498c0241061505da8a5e0ed62aeb0520d8aeb12596e9d1cb2e5698e78640030a0400d604030326867294a22222ce506cf5774508680100ec852ae4a6379562349592cf04ad48eb30718c4b276d95340290400d1292a0400d124844c266c2aaab66a448f2f491392670600408e22d7192574e652ae718ca2f692c30a9948f0d574d1334795853b2ac922242433392aadcba5519980801b0990e5ab44c2b5229e3d48da15a4163cc63db4b945d64d00302a4a6888c6ec7453054aa84942e00a112246d48836a2b488430f6d5926ed877053138ef16d2af740502006b2001b320017193353649b6411116295ab47481322200305689a72ca324931a2b769518c894617a56ab5c7b328748ba019000bd8200bd8100b8c99a1aaaac8888d28ba3e3ba0dc111002811b1346509abd29c8d95c4d630a235ce54bd241c3a35cc6500944200689514005920801b1080591040588550081609540801a25248250034488909999a393aca512943444a5b438018228bc35e40e18993bc0ada3b4e54e529243315ad4a4d35e29d5d402822466652d064eccea88748800602b0c2ae39625126c9491256e74af894b772d4ae4cf31912573830a09a99911129d0bca3362dc2001833c40bc93109cd9891365b242d3cd2be5a42a3e245d4ad61ccf04666222248f2cc8ee916b79264a00212c514d18ea6c342eb2738549670b49318568f356c548f0aa3401b4a52926292b9408889c46224c9480402b1b8db58cac4260ca153e1b5d6293b59ab8dd1124d1bc2535214f0a5157364442826666932b54822c00412ea2c3186e527835662ed5296b10978ea870c5950cb728e4d4c248aa6f22f0c4665183294ecd70824006032f345798a6cd396d4aac84f06228f25516589750c2a96a7944343b51b2ca220889999c92900402310908aa5ba1c98c49bd345ca934d3945ad22e4d3ddb3d4a0ad2ac6ace6664448883083460060ea36248d25268965908ecb03536b2cf714304d86f2f154b2c482006c42016441016192238416651557744792333395a664841980020571639a5b24c6c536b84719ac7c18b59ac32a84a821b97a8bae22080b04899989110ba3ad55aa294c4c4bd95190a4998300463bad3191d4e12bbc9da0e34490c3625c20add34da5428a65909482006894888890d1044445d29f14d2ee15aa2b114c00824d99ea23086c51486e6e95e258e5cd2971a4ed71a6a1dc932b0269244235581b3554179569943a0060182371ba4985845959aba2317642c81b673acb8bac7762b9c28100359000d59000ccc949121a308888ab1a92452441bd804812bbb0d40932240c5de3a9d4b2d9964d3dc2d4349ba2d4e4e0c80068c10068c08066644ccc4888616125a18de891dcdac0080d51605da0e524ade2ad2c568a0f2a6d595ea6e5a91d08727064000ea0400d60400e324644a6aa22222d096d553084e560080ed2a78d184354b6234b074d368f2a6e50d8e9912f06857338412006a2100c22200c22080c214a1040b04a84400d129288400d129460016450016482006c42016441016440416314a8040b04aa0400d129e5de099949cc9956dd1262ad110ccd40400c850f1d8ae9d5190c562b25aeda9c6248b296262e4f2a461b16b0987aa6288723624544445583333010062134a958435ab32816ba79b76219a8c56b876bc7941297c5a011da566555508884444d8ace04e2a8008150c4d95d666c8646adaa0f11de61a9114a1f321e9ae091eda90aa896c487912223333652249311170020584315ab926a234317b5846c94c6795b897ba8c64758b17caa421e8519959620944cccd8a6a10c444400819d0eeb062e688d8c5e72d5a1229d50ae54a5f21a710566b1e988a002c90400d88402c88202c88082c528888222236b944724b08f90d352ab6aea0060cae48ac229382933064f74d74ca506f9367154f8d705146f758482006c4201644101644041621462b4828882666e8e444514f2aad6c37300060c32456a8798e84ad8770334f02d56934a6f0d358d710f52b7581b3108b88c23aa3331c39111245c500184a0a8944b38b1239cb542bdca1e2d4dac53a955e4e51ba450110405910105844d554490897054d121a22adcca931599d890800c065e058a55a1508a16f06690deadb1e72a2e51f285aea6dcf2c888082c12948200689492540801a260e5d0d111eeec4454998e699172a400416289d612c6e4591acae24df169cca5931b0a0df16a704ca1e903443675636a7892212144158b90040635221b764a49572c9a34157873698b6cba58cb2135a7899a1969d4604444908cccd1f1a2c880101d58a6dcc70688e4c961e529aea5521ed8d7061a69916a6268597758434444222111163b6368700908531a2674bc724412375869bab6a73598c21b869ca359a79c08989051115e2e64a61950cce5c56401805e8c926cc9e924e31c6696eac5a31159ee314c62ae0995e8013661544a2133258a7445a39613990070819b249c346a4c9641287538236b17578cb5cba28b2765aa000d1004444481710ac512ad9550149dce182a659f0105168516f00c86188ee26994a2948f260a4eae804444693b39873315796b22154451a0080136272c34b64323a4576ba9811b986a75815c7c9b9a7852a01290400d12924f0aad1554888822266672a6f46cb64440081704224d4852a29476b57192ed790ead53086f82f936c52b0f542b3ac248a089111999cd9209d0b80104329a8be0dcb91c9bb3ac24dd54c20bb64153454ae21355ce0d28327088886664444a36c38b4e0080b0246ed897086504f4f70b2c2ad2e31744b3586ad5752ed382aaa9d19994533cac4d39bc122a2438080230909a2cad39aa548e459335d39cc144e53593a65cb5be510ec5088868c730444546f52a222aa4a00c0774382a8a50a84270ed579358d7072f24cf70f592872f0b441999b33234cc88965ab8a922bcd3aa800843391a2b4dc98931c45bd2a612cbc5d1450a4da453e0ae5d10840cc4088932e5cf0dcdc896ea4c4199e28425158a9e0dc88eab050166e6030c516d32165c2d146e280a278289697646a355533311100501423214875bc538319cb672a4782b694a8b976a7b584992124a2800b22200b22080b22020b10a5402058261195ccccce20d25d999ae611d55554809044a80700d6e96c0d966c8daa1de729221b11e6ea5f05eca72aa03c59a5756811142442a174766630010253432799b6c178468a35c2b97b248a418a9b67ac5683179c1e499e220aa16551110d56250d9980140c851c5b216ad6211ad9c8e46a94c648e92ca64ee985eb2e7888802c88202c88082c328888666671362b2f4450392d28aaaa00210ec4e6a8788a64a54c3718f734c510e4356d135792374c94444101644041611446c29213636588777774335547ab380060124521a96874832753859bab916acc671984ba3c15324aba422020b048888d5555bd9a223c10b519caa0acc22c8018143213c558b0a1d0a2d93b644be42cb1c2e4b62b9639d4dd402aa56d2ccb683255554c633588688886660e110ed4248680ca14d58f36ad0244f9729126562b972506f8b5424a2100344a4a4100344a485861663bc64228799148633524aa8717700501b3237a9b7682369aca981542b61c4a974c895ba17c2b5c63b009d148ccc64aae1ad5154447125ca504014249d9ce6a9604ee590a4e2b2e9d509a211b2e9471b0520de90575532282b92647accc72ba456553960100318421685cc56b2a57a3b9624673a89b9a346839741978ba41214c999c1ddbd1b28942208894be2a900203290b429ca5c989ae4c26153b3e123454d35e43c0e53d2dd20d25517762c28a2e888866644440080a306a62c48e4876e52f5916cb6ca2f530ad539306f30d2c650c91111249b3350888bd341ac9a1bd628030423ac11e158b10cdce50a3c25d43ca9cb5622cd9bbdab1a5506666c88933064442223426f15962b504880060d2a4ed48ca2648838b6d358f19750af2e3705974b12e477542520801a25111046c4ae9ccce59717108a58d1d68c02205c8c86805190c850df1ae96256e6b21dae55f166a49edb298608032604031226c883370f130a244aaa44888800a02744c2788ae8a56492c70f562f502d2a78d0f350f2d6728502006b0201811433352555b58893299541137b300406871621ab453815abc2469a739a6475b28ca679219a28961482006892555444449cc3331217581767a838218300501263798ac4453741b6829a5bc179b8a62ba1293b8a665b7a818200bd8100b889d99bc348c9c3d10b538ccd9a18280345a5ab56311c4cd6263a948d9450d98b39522ba11218cb0944200689514005920801b10805910405885500816097777519559ac64634bb95b222a167743002034186b587b97625b64bc8a91339645a81a9345c12c3a8a2c7aa16ed64e1110ccc8889865a11c4ec01029448c589266cd28b2e561a85eb19c5625729c8e61d916e27090400d88402c88202c326c662222349349246b0f1047332e5000804cea636c2e783133694ad04b2e944c78496ad5138eb578f4444101609111399999a845825716b6cc3a8a783950040b73212cba9a19c97a78653b425b836c85467b6345214658a6192e8ccdcca9892444462592a715554dde000820d45055d94ee5cc72530aa1adacaa71221f1a1f2e926c96a8 []
private def s6 : State := ⟨[2564,2306,2113,1792,6176,224,31],(readVec13 [0x90d202881410a0450128054019404902421208901480630114088844222091018484222109082840c1420910448213201820c08,0x24112048a0448222110886042821210888422901440a08502250124090846022811108843201880c206042a01480a204c0250124,0x1240910484]),(selectMasks 0x1c8fdc73fffd5e5b8bd0 initialPairs)⟩
private def t6 := readTree 107 0x801a2400c22100c22200c22080c214a1080ae1040b08a4a2080ac4a4a5000ae4800ae4200ae4100ae4040ae4020ae3000b22800b22200b22100b22080b22020b30a444277a98a5177788596661552699b4803004321c4796475b78956b253a61c93b4a2ca6cb181ac8528b3a21ae1511164a21cce0d19929c9dea0c04c1d4859952810dc25aa2dd9504b272a26c86f18d64c609caa6e7892002b90802b90402b90102b90082b8a002c88802c88402c88202c88082ca2711088d4aaa6ae83551128eeed66c040068422f6d0ea94eb0d8b2247748d8b36d753866536c258934f48444016442016441016440416215280057210057208057202057201056a4896ac651111d984ea4c889e66195980041cd609d2d09a5b109aa6cc5d632acd14c6b21e32d6694c62a69890802b90402b90102b90082b4266668884444c76d128290a34f40060eca24ed6689851570ec334b2784b7530c2f0a35723092b93444201644101644041619221244466565515b27b33843425cc92999356004016a819687254c47a63ccab93779b62ab78351a5c1823b87a9b422020b04a49290402d88082d22666688844442ea934b14a824d2717668c0120f4c2ec5166e429864774af78330b4930cb57972b8cf908ac358482016c404169179843332222961ab4313a525783600907681426b9ca362237b479518a5c934b56b1c875141458a69e24100b62020b489999a2211110aaabb4309249b9a1b05004348c134e1a926132d2c658cbda1c3cab58e4c38d8bd25e50120805b10105a44ccce890444488850da5112648d4c80101a29d97054c92c9e45aad9e28a06d94e5f2296e51de256ae8088082d124666cb0232e4cd77088510686aa709001402f36c28a86d12b6828aead865512f8d94e594a2524f59374844041689333344422221749a8a41259683534600907a61756bc37214262b3a57cb1988a495c58b19687c845a6a212494a0015c90015c84015c82015c80815a9257599988ca188815577474446c76210300432194ba65842958875c53162ab63b9c23bac711c67b46cbaa824800ae4200ae4100ae4040ad0a22219991112a409b9b3bb10b4c80203ab0c131a3c9e111cdc3d34a8e5d2a454658a8cc55bac8d4e121005720805720205664cc8da91c464448568ed1118d4a20c0100a5d5e2d58c510472261d6e989a71ce8a966daa189ce522e8090402b90102b2274a622e88ec28870b331116d34a4620100a2c4e57366914308924f36d948ec26ab46f36cf4a46d6434448081589177753368881a32a24b1845bbaa9734a0010465229cb9738837b8ba4862715335676a42195bac949c65a605ddd4cda2204cc98aac6116d0e91cd2800429a48972f1ce20da61f12189c54e52d5e9a90b16e86671ae984a2080ac4a92002b90402b90102b90082b8a002c88402c88202c88082c82ec8626b2a935512502e266688844440060a2d0258c4ca76648a25390f56f2b6d4b50e3336918f09738d4c482015c80815c80415c42016441016440416312993315515333444222274a9746003078161286c2353452bba7c89597ba897486c7156ba4b81a69c22020b048b099b4a33999d08911142bc0d61540ba80184a32a5d4d899118bc9665c328b3c62523e2e32cdc43a2d5d40889422eeef56652c4362b26668d2ad2890006174a42529086ea2e6e28d45790f50b2cd739150764d918cb542510405625249292002b90802b90402b90082b42667457510a444392268c8888d052eea0040e6a22f18c648693108f7142ceb3356b86d95256cf7952c30b50484015c82015c80415994531227777813255542a2b8699910080934667a57982267593a12b456ba714318a53bb9a44c613a9e24100ae4020ac8c39d2ab349320899944b89112ad8a80503b4214e22dd6428931a8d1c265b54e398dbca4bdc31a8a150120105624889918ccceae54605221a6851559a101c0209844a4d48e2d968c55721d2a6ee4f291f065d321d71aea9033344422225c12a537a474867831146509005961189223b434a62417c658a1bb95c23a578bc87c67b6aa60e287311111d04a688cccc88959dda54a140042e19ed1a321cb250dea44ace172e915a6c54e8a9a56865a2a844628577763996668a8155538292933474005074212134a49595637829253ab7ac8b46ab189bc1386bac1aa09da2a891068da1deb24662446d9cccd111014008d6448d11ce5a9c525dd8a9722d72a2db2e4ecb2216f186b023365598b725589a1646444c91aa866a33c0050467112438354b5a1b6a7b9852c18c37929ab628c4737b9cac1441015894a4800ae4200ae4100ae4040ae2800b22200b22100b22080b20b8ca9d3b5b1110a09999a352d920c880104bac2e4198953509318d33ca5ac4a5b3d3a641ca5b4c293c6531210057208057202057110059108059104058c4e91dc998945e05544cccd96e22002419c8492daf255d58e152064f2f1c9a68e46ad04a12b1529e7088402c88202c224442220001835976a2caca4b9382ca8ee50c87366e9040d23600b76993500346494ca9130b346c64354823685952aba4924674338b582979524616010036517341c39ab572a39a724cb868a45c7769c98c2abc815a80ccd110888a4a285d252144cd180201e9845d5acc9250c89ce95f2e606e961a6546a1ed951ae58 []
private def s5 : State := ⟨[2306,2113,1792,6176,224,31],(readVec13 [0xa0150065012409084822409202900c6022811108844412203090844421210508182841220890426403041810c045402841410a04,0x21110845202881420a08502250124091048423011408904442210c806203081810a805202881300940490243480a205042811404,0x2481220908482240914089044422110c0850424]),(selectMasks 0x1e8fdc73fffdfe5b8bd0 initialPairs)⟩
private def t5 := readTree 3 0x805803 []
private def s4 : State := ⟨[2113,1792,6176,224,31],(readVec13 [0x8884422209102880c24211108484142060a10488224109900c106043011804a805082821408a024c024412109044812241110884,0x11108843201880c206083021500a405102841300940490244121a405102821408a02500a80328092048424112049014806301140,0x9204882421208902450224111088443021410908444211480a20508282140894049024412108c0450224]),(selectMasks 0x1ecfdc73fffdfe7f8bd0 initialPairs)⟩
private def t4 := readTree 531 0x222000a2100022081519490800290404a90205465412000c1100022200c22080c2a0000a82000b01000281000a80800a60000244000241000242000240800714a110006108002104074ca498003110800310404b102054854a0000c90000c82000d01000481000c80800c80400c60000450000444000441000442000440800440400714a210062204062202060290005208061210061204060250004248060244076886100006200006080006040005400005100005200005080004c00004900004a000048800048400062000c4100c791440012420001420011410011408011240012220001220011210011140012120001120011110011108010c8000f302420003100062080622100622020602900052080612100620a90401890101890081812400d50201850401850101811400d1120189228800229000228400228200228100224800225000224400224200222800223000222400222100228801b204031e60884008a2006c8100c48080c48040c092006a8100c28080c411111233338800371250680186413b5346875924ab69ba65724a24987475a98b293578803100062080622100622040602900052080612100612040620e39492242333308888999942a1000829d9b3c22310d609b354d2c163d963adc54d5c23ace2c4961dbbd4dd512400032080032100032040032020032010031400011100011040011080011020011010018520a400148201848401848101809400109201809101d72948100c48200c48080c48040c092006a8100c28200c28080c08a00688900c08880ed914400114800114200114100114080112400112800112200112100111400111800111200111100111080114400df30442004510036408062410062402060490035408061410062088888949a1418023b9a8348540d0cde40a9944a33b151a3adba9a1344c4a31552944b45028801b20403120803120203024801aa04030a08030a020310444444a114a514021dc981a440c50632a85d095a0ee96492d8d890d5e712560dadd4e26300a40014820184840183277132c908e22244424a6a286880040e8ab4f0d92588a42902f526d74b66ed3077138f4cc6435778c6b54c052000a4100c24200c24080c213b7b966768112222125351434400904455a6768b2b65214718a93cbc5438a973b79c68a83c175a2198ca622020004a54001890400d90202532a5000064800064100064200064080064020058a510103014800290403090803012800212404ac5062000861010914a0444694e916f12514cc519888800409099e0edc4ea28710a4f1e562daa55219ce52f1d4e972ca5d669b22a811080114400d14202509205f88085b12400d502018504018822222252684e60130e4a0c814e834a3378e34a52e6d0d14476a8a46f2d1469150a684d140a20068a101284842f84842d892006a8100c28200c28080c4111111294825450017528063084915ab961596324587a8ba24736524c3ba74896c373628c113111b9ac450c0999894422220010232a5ab3e411d1c4c21dac8e533cd310dbab8d4e34ad3d88e3d4dd2028801b20803b20403a24801aa04030a08030a02030e4cccc888a1da400c0544852e1d88d5ca4e92561e91aea5d1a145298e15a45d32166a188808180a400148201832831000448888bb25d32511999991112aaa80180cbac8a54109b619292a433e54dd3a35e44b2c4a5b545be5bd24c5302c2a66c90e8a46664aaa4ccc006024295228f962706b90c8d64af3530556f64cf354930f6eb17533c052000a4100c24200c19418800218404245c8c892111999844444cc8d50a0004168ee5d8b1085990c5a8add722a55e12ea7228ca56df1625ed2a6e98575516113333412345524192005094762c781ba53315b3a6294ac8b9b41276884b97c7829a61a689e24800064100064200064080064020054a510103014801a90403090803012801a12404ac4ccccc888844446d5b1d1e9e9ac2001125d88c4d4c85c4c9a12f2a561e51b16f161ad2a6569f196a24b2988808180a400d48201832f8866222244446f10ca8d5000208c477356c6343044c8ae75731278e90caa4d296f572a99032af38052006a4100c24200c194243411119283372766647890500821176cba496174a6829a573c942538ab5382acb7538694359b9e24020044a640018a0400d2292510103014801a90403090803012801aa51111128ac50a551999e3c4ddaba0018230cb95ac11d11b4d5920b643dce30d2a3c4a1b562e20c3bda8cb54120103a24801aa04030a0203022801a1280581240581210590646108488c4ccd8dc01c1905594a6ea728a0cd494692d9e0a0698e511eeae25d5a12c4a63888081848801848401832666662a4e30904444cb0c948800408c2f5738b0649850707142caf7283374af92d4aaf83296ce3354044040c052006a4100c197438324b826891111333555472003054215169ba31c1b3695642987ab7b48a2968c572879ca8a4b67a20290035208061210060c98999a092a0ca911244431b3ac00403a093b2d34995e141cb2e248bdd4a0db2d1dd64338abd4dd4625109259a94a2149ee08d91115a191dcccc0401484de6f1da9a1e10dca9a552ee3086a568a12e46ea4f2472adea80a400d48201848401832a30cf32c8888444666d1400806a2644cf69330492752f16ca2d96f0a34a864f62d2f50f4a328241240562544040c24400c24100c24200c217717594661622223783554844008016132675c724ab8265a94a3185ba7b96c5c3a92319b47b84539a02202061208061210060caa12b333bb9999bc22a4b200b0129091d483a9d4b41bdd240cbdabb560d4229c4a15d25b0c4cb11010309100309040306491d195da20cccd1115554a00502d884ce1c150f0d52615e5868a2c9a2b1dae685e6caaa5c58a60488018482018484018322222598b6c000096a8e66cb151268464036e821030c178d348e64a562d2ec94ae0ec64b2af5330254001890400d90202590102a42a5000064800064100064200064080064040058a0a400148201848401848101809400109202509102a7283100043080943040a8ca424801aa04030a08030a0203022801a22404a222054e53bb398888aaaa9a4cc003912a000c8abce40abad0cdd1c2316345d11a12339d5c1d4e5c231b5ccd048801a48404a4820554020b6248002250002244002242002228002230002224002222002221003a604882d892006a8100c28200c211111132337277432001042556793ba139831774629458ab9b28a75645ab8269a74b6986539204900354080614100614040610888889111ba399b21000821aab43acd893d10cb92454d9ab5d26433cb1ca52dc3c9da435454a09329b111152a2242411a29b888010098c3b5a54b4391c20da28be5cd4c2a53b1dd4e39ab2b64d45d14d112020b624801aa04030a08030844445110dd49998c00c0a086611c6e858516992adc8d624a56f21e9d8a94e6150daa52e3012400d5020185040185010184222226666cccc94a00604c4e483356c2706cec32ae50956f13694a54f0b7298a35128b118052000a4100c24200c1925262444485a911811a335626697c004078331c92ab2141436b6538ab9c76c5ba782b5a7c891987562943cac24800064100064200064080064040054a0a400d48201848401848101809400d09202509102a7283100343080943040a8cc429a088891111219aa534380084493b495c6509b139b1d22bdce2cd233dc22b3d4e239dd4ac260ad00ecb0222200000864ea64ab37354f84642a1202f20a256e8750d50c768af6ea486d0c691950c2934052006a4100c24200c195553514132222648b6379764005073a1862c15221b529cb9678a49871a64363b7948a74359cacb89e132000c502006d010129949052006a4100c24200c24080c04a006849012b1171196424333835266588594b4ca30060127ca37b816c34893b1a9658472157a62b99cb45a2728b3ac5c9aac0290035208061204060c98999a0a920cc111134439bdcc00104a0b3b53aa1956141cbc2a48db5360dacd1c8aa3ddd643ac2b5d1014801a90403090803064445dd9090cf0d4aa9621651108c01c06d862ceb20698d224d2a59611c95a9f0ae6572dcc98a6e97262904f278b3654d110444a6986eb288c82e200c0a4e28305151848483530c76eab536f8272e758ad66d7351529958052006a4100c24200c19565519148526742353381700201513679acb9854313642ac87b739521684682b79a8a4b46a796104883189414801a90403090803090203012801aa4cccd89848448489e66d221056000c125521ade4c969a4c61a2a6f11d59491c629ceac709e2ae5699e8848801848401848101832222288cb6e00006eeac84a934104c467236e621228e1730d46e56b7054ca8c2b04a148d0f70930052006a4100c24200c19a244765828333344497655550140262139ab08435a3488bbca126798127a96c78cb966bc5c57a9a24800064100068080024080064020062800022200022080022100022020013000622100062080952080b92040bbca09082e128290005208061210061204060250004248061886200006040005400005100005200005080004c00004900004a000048800048400062000c4100c44200c44040c791440012420001420011408011240012220001220011210011140012120001120011110011108010c80000c2000f302440002420003100062080622020602900052080612040620999991110888c25132d4b2001022aa30dd489e5993889bacb245d5bd2432cb63d4c1c4b63c2963dcf0188003104031108030148002904030908030902030e51cacb4089bbb8890a211ca900082a25a33cd448b50a3bca91d43b59d92e54341a95e4d35195c1645d0028801b20403120803120103024801aa04030a08030e4cccc8889d840080450e62194d0d48c9daa95c6192525a85d619c526a1691e5d4a210920001904001a020009020019010018a000088800088200088400088100054000e88400150400e50200e50100ef29052000a4100c24200c24080c04a00084900784880eb90c40000c10000a80000a20000a40000a10000980000920000940000910000908000c40010a200f0a400f0a100ff2288002484000284002282002248002444000244002242002228002424000224002222002221002190000184001e6048400062000851007852007852000a4100c24200c3963526717685b4444351322200402119a87238c49b734b251697b8a6c85b3a9a9568713c52ba94a57a0031000428803c29003c28403c2900052080612100612040620a92a09089999b0bb24bad411000835233e192dab198cc1949455e23aa1430e5a4d3e45b5c22bcd64dd11048002884030888030882030a08002a10002a04002a0200291000090400090800090200185284400184202584102a329442000c41012c408151949482006c81012c80815194a500006480006410006420006408006404006402005ca414800290403090803090203012800212404a122054e542c1c111152a3a625312a1ad8888010388b3c2cc1592c20e21cdb60d452a4bb1b2d9bd64d23b59cc1e4d5b56024801a24404a2420549020b6848888c44465a5da1e4151080420ae44a4c41e4a1e94db2de5b1628d8d6a1d32d5cf29a14d92500a4001482018484018328c8ccc444555559d2648e28ad000c1c59185614e644d56dee8a5922b09d21a58a52ae1c91eb2ee30a869012400d12202548205b48105b42222226466e4ea84e002086a6b30cd229462ee550b6d286e5350ac8b5704d36494f0ec551c052000a4100c24200c24080c21424801a24404a2420549020b622801a22404a222054e49050ca454a0561622402421919eb22d2126de0d5084f1a8869ed4d8c8515eac4d4a6b1dcda65812400d12202548205b32222226466e4e8e4e00208c6ad307262ee62aea509752d704c8b588b5704d34e85304b311c490000c82000c84000c81000c80800c80400b1482900352080612100612040602500342480942440a9c9d543288b911112b64a1a2200081b925c4d58d1122bb18d4ac2ce5c231b2ce1dc39d448abb433d8cd0014801a90403090803065ea2cc4444888d9d4d11040140849a522f204d090e55a1ee9aea4d5e28dade165f2e9250c559e600a400d48201848401848101842c6acc232244450a74ea880060e42290d4d624c48b36f8914f46b308cc2a6f5310af27956557330482000c84000c81000c80800c80400a9490490128488151114400d14202514102a88105b88085b11400d11202511102a09105b09085b0a400d48201848401848101809400df2222224870486aa010eea20c1243138b627248ceb4a48c7573686a4d4ee70492d894716d1c04842d852006a4100c24200c211111143852222373435760080621367ab9139c2ba94876b5543768a945869b7acb54a27a98549802900352080612100612040610800003b2a11111db2d88b8ce4509128983204c810ab3e41da62b423d1da2b18c3d3a2dc1b1c254d09d1688888995d10cccce1258444401804884eb114c8c515da2ae6a72dd5222d9eb25272a16d9de32e56900a400d482018484018481018428cb06666ea8ca444400c0e4623512a56651894cf2b72e350c956b2e830a30c934e53671848040089540801b40404a45249052006a4100c24200c24080c04a006849012b159633796c51aa84444333222200301212468c344c3aa27a859b176b7986a51956718bc9b5724685cb9a40290035208061204060c8b223ab498b4419999112220018090b95b4aa1a19442338c5cad52b38c5cc54ade4e2d395d4b3ace014801a90403090803065494d044464a119985248d5dc004162199e9715ac64e5cae931e0d0cb2e9d4d20aa72c8eea52c86a780a400d48201848401848101842642aa6428642e8888ccd3960094f06c0c056a988caf6386af572e251734ab4246f30522d1530393828388956aa145822234634644911b002013974bc8a824a3157c1a6b989346a753ab57c9661b25742759ca602900352080612100612040610b2220baaa43a911199802009891432c9a14a9ba8a4534dd4c0b2be4d3b0dc163dc331ae470a2918d2ccc666690e44454ca70828800602424ed6d8726c4939690b4eb430f6d3908e32b531956b14b2f754241220c625052006a4100c24200c24080c04a006a98b7766382445555444333301002321586475c345437a187c29b89b1ac7276298ab986a5bc91a69a1220061210061204060c9419a223acb2aa999ba2009812109342d1a821b5a4510cb2bd8d4c3dd3cc33ad5cc34d8bd49014801a9040309080306649d511208e5914ccdd9dc05008c85721ade810dcdf1684a5a1e8986165ae52286f261b116e500a400d4820184840184810184252a64c85088888666aaa0260ac42ef094a816790ad64e315384c352f72c4f1428772d0739242a0400da02025a0102a3292414801a90403090803090203012801a12404a122054e5eadade159c5664cccd1110888802c3087118d2cc8d2649225d6c699d6a5b2059d62a471459f22e89d4e980a400d482018484018322b4e82ac62b12444488886660080462c56d1885268f26ea336d14ceb03356a2cf357152eb198b6f3c052006a4100c24200c24080c21424801a24404a2420549020b622801a22404a222054e444444888954d50ed80040d5499c9c86e086564da12e69e6e8e1d1924dda962e268d9d1224012400d12202548205b3222222490e48706c00206450ab354e30d03766a48d34f0c92e6b4974ead2731868ecb1043444ca148c1b0a1a0b9b534caaa9280403a12e2dce424cbaa318d3958dd4193631398d5a18db3e290c5d5509d712998998cccd521c4447298926ec0140608ed8584e7186e69d50ae209526e9e9261f18b261d50aa8e72a80a400d482018484018481018422b2d630ec4444a90e666600804626b4c4f6538470e2ac972c308eb56b69032cf2ace903595282482900352080612100612040602500342480958bc4bd34d1499999aaaaa22200802290dc62399e292a3c150ce5b3d448db130cbd145cb453e1db44e014801a904030902030651110889e28ccce1a51dac0500c885654c10f092cee6d469a1eea1855e605a5e9a9e14a9a72500a400d482018484018322222000864cc860c87734eab718e522a214202172d4f08c6552c46972f09246d90e7904e9612c052006a4100c24200c24080c21192c666a7400003214321655087393bb547c0b640a6c21374981492c8a7a8219bc4172a8906961290400d90202590102a32a5000064100064200064080064040064020058a412800212403012203a65290201890401890101890081812400d50201850401850101811400d11201811101db228800229000228400228200228100224800225000224400224200222800223000222400222200222100228801be60884008a2006c8100c48200c48040c092006a8100c28200c41222224657465338001211332725ab9a65478a900764598c4658701b59746ca86947860510036408062410062404060490035408061410061404062088888abb42bb419880121119ac8dc8d4b22bc015c53a32d803b42a562cc53b623a5444105244aaaaf49622222c85266500120682cd8af642b426850d758ef7492d198d2506e91473975718eb44290401890101890081812400d50201850401850101811400d11201811101da228800229000228400228200228100224800225000224400224200222800223000222400222200228801b204031e60a2006c8100c48200c48040c092006a8100c28200c3933332554511100308514667b1a375312984a67b86a2b497724968a54a971252a98224100064200064080064040064020054ad1b5ae1b4d40ba222111114b2aa80180940922de2412532c5e3cacd39c5b639b0cd5dc31e3c8b3cd2653120100225502006d01012914424433231111157c3a749299c265a400306916878a4134194b26ac5875ba786927a2c3b56c978b525ba38ac25a64846122aac4695d9258cccd40040c9095f0e445e18ed4a8531de5ae315125a2caadd5b32a15ee80540801b40404b4020546522212199908888cabacd32451433ae600202989c3e3209d8c63d2c95e315b53e44cc515bb2db124d39cd45d60a2a9c9514e8d464e449d18a11800409d61b2f2a55e5d628d2c8924c6f20e056c9924dc7211aea4e70467841a5548733332222008023a126969b3a291458bc7c7649a51b57846196487b1953c8e1aaeda2589d111115554ccce6deb00401e0c84e56d3150d5eda04aa5869ee60a2a45b09f189ee970e2884a4100364080948a5280003240003208003210003204003201002c520a400148201848401809400109202552960e2088a552ded298890d4c44440081c5459e260a88e2c7229525d8d952deb25271a8d611f2e68ea531aa012400d12202548205b48105b42222224444aa8a68ae0020a464cf0d4372428b093076d4f7152c8e6e68b50d2934f0d86f320052000a4100c112422211113333755614236426900105c4b798b325a1373956a497b897426b8a648a9c856a97b61a8ca20290005208061210060ca525351111424467777659233900504168798c457a1b74392a6bc87b624985a2a89cb3683a92b361aa0049003448809520816cc88888b2a3b2a2942c98d5ba10015b50acb8e490321dd431a90243baa1b405543141b8451240003208003210003204003201002a520a400d48201848401809400d092025530724a22228684928f0ccacc010076a2cf53832c8c24b186f57726854ae654f0d6b8469132a4f9538052006a4100c1146414222233336777548800201753185a44273381976ab85a861b95463a98b41ba96b92657940290035208061210060c9abaa8c08911129d32a23801839408a342d894923c9ad42330c5bd1ce2bc9b54253cb594e24a1208003210003204003201002852414801a90403090803012801a12404aa4888898d24444451211164d9c008205461f2c92885d0e595eae294e619edd92a614ce59f2a56d8f2780a400d48201822302226aaa4444a6666a9280060c502e8f1226b648f26b490cc30f35976944d34d6e92b359712c052006a4100c24200c191111635a722975379b544400304251148a81bab247935a4866c537a982598376bb7692a962c9619998c85109eb1400002714c85ae26c51cc31a98101a15c6490c4d521e890a614dc62a4494a16a5e7890080112a81003448888892112a29a99341aabd4db333d410900303ada540e0c492b2d8c549e25bbda11cc51bcde421b3d49b6251590b33266eaccd11062ab3486330eeee04008c6430ef30c6b8c8e84ad563279693548a3178574e2b46591482a0400da02025229273433111922b285666542a393c68c49500607171c5b236b12323a9875ba645ca78b49a9b854c749c8a16298ae0290035208061210060c999998888a9241491524233330018124a8bb089930a1d3242d65bce294d45bd3a45ace643d2dcb4e106788888830ca34f644452ceaaaa002047124b88a76884a76c3350f8f7430d3522d96f0d2af86f58d442414801a90403090803012801a12404aa4c8cce85d6d4a694e69051000c08499261cf2ded266e961871521d88c469e56189daae172922580a400d48201822882c92af644450ea8666010046a2694ce8538476b30f4c356af122cce2b16308d4f6cb51c052006a4100c24200c19a25236c490000543611117b08c1c9127272070c124a53896a3b49685b643a5285964a303900e4ce16c8445ddd06a688d591108e1c01008561b2e8dde2905665686f18ae271894ea72ce25d22d9295e98520801b20404b2020546529400019200019040019080019020019010016282900052080612100612040602500042480942440a9ca858389222454b424a62b435119100207131678982a23841c537b6c9a8a54976365c9ba1749b67358acb6a804900344880944840a920416d08888891112a9ab3a18008192933e2d0ca10c2c9cc5a353da539c4b4b1a3adc3dcc51b225c8014800290403090803064ea2a59211c464888494d450d100081d056d5e1a8b11485205ea4dad5b0dee60ee271e9a4c872e596a889200019040019080019020019010015282900352080612100612040602500342480942440a9c9d2c4088b911112c33a1a2200081a2925cc58c1123339d4dac4ad63b219c2b5cd3d34d98bab0bcce014801a904030908030644d11048884dddd0dc9988010188d61a69209d5cab0612e55c4e7292c568ee3264d45aa2e6a50904001908001902001901001428444449ae111111949e0ccccde721495400414d915e6860c50d6e099f2a62b2e5589dacaa720b26ade1ab2deb8698a73745b45372222247b51111006038912bacc2721596b3a488596c4733485a6b9b7a963541875a01502006d010129149321a20c88911412c4429dad20a35e1bb803038abe54924409610bcc32d3a18acd359e562b49da1c14d5de54d7014801a90403090803065494d044464a119985248d5dc0041626199eb15ac64e5cae931e0d0cb2e9d4d20aa72c8ee92c6a685a9322222467946733335a9b1111006013451c29238b2317ab48c599486cba78b476a959678c47a58a2055111e9998cccd21c888a994e106000c049c4b1a10e6d8a194526e9edd6125aaa2dc7166a71cd616ae9041220c625052006a4100c24200c24080c04a006a957b859a1111422846b3333002073456411b23ab113576542a898b9ca7645a89c79376282986961220061210061204060c942aa223d9b44c999bd500e011a1093252c821bdd4490d32bbd4ac33e5a428d33cc1de347014801a9040309080306559816ee9e84444000c9551020f1e484529846c1a959d4ee4a322494e9e9ce2588de018a64088400188202548202e48102e42a4100364080952080c12040c10a92000190400190800190200190080152824216849d1dbc23ad0aa89110c2ca232211a993880183234e63c1953c9aa5dd309464acd5b643bc2354a889565c0d9cbe5a014800290403090803090203085c9684844ccce06211e5c988801014d862568aa0c5e0caadd32596709946e1d9652eb212eb26d8d27890400190800190200190080142824216849d423b4b88888aaaac23cca45d111001810b092e4d2ba8c9559b64a464b1bdc2234d5c1ba59562c259bb54014801a904030908030902030848889d96ccccd952065e801404c49212dca2b0f2a5c559211da4562e605e9159aea249a4de4890400190800190200190080190400d90202560202e60102e82c234eeee6a666877286b04444572d480020d0a564ce32f464f2b096c3948a73971148b972d730395942ae958442000a41007a42007a40807a1520801a90801c90401c90201c85490000c82000c84000c81000c80800a9482900052080612100612040602500042480942440a9ca75132212444346666873b1121007054268491a6c2b641aa3759b8cbc5739a88b125c399a3c78459a86a405100345080945040a94041884900344880944840a920416e08c2489998aa28040291b33cd2d651a4a9bc89a2955a410b3c90a2c5b3a348d3c113c30148002904030908030658e559ddc44448884d0c6515800815d0e29e04cadcc86551aae31e9b116e61ad17262a72c5689a2e780a400148201848401848101842aaa6c4550f68ec842222666400c0636a32b06b584308656cf529108ed79353568d0f8eb458773933c482000c84000c81000c80800a1482440a848a200685200705100705080708a00684a007049007048807048407052006a4100c24200c24080c04a006849012f924352435111110050617167889ca7132342758c69a42368b42356ab823564b9789a488024203829003520806121006109989bb0b911145aca22001829310a43d9cb99265a8cc530d4dc3b2bb09d2cc2a53645d23c8014801a904030908030902030844445d9500003320c95ce6e2b18044c814664012d5d8d2890d949e299162c8de9d0e149a2e4890400190800190200190100190400d48400e48200e48100e82904a00084900784880e994849003c48403c49003540806141006140406045003444803c44407648a20008a40008a10008a080089200089400089100089080088a00088c0008890008888008884008a2006891007f9822100228801a24401e24801e24801aa04030a08030e6104e104c88802019c94594e6b248a64e1856d1c514ee9aac51a5cd08e1b1e1160014400d12200f12400f12100f12400d50201850401850101882a642a642a64201210ec8eed45592d1848a273942a68516ca246d749062b28f6830434aab40899998891a211ca9300082d24a63bc288a1d2934c3d635d294c3c4a1363dd311c5db0c4d11110aaaf554c86428642864200a14ed1296ed14b3506428d3964326996f286436d946436aed8b34003 []
private def s3 : State := ⟨[2308,2178,2113,1792,6176,224,31],(readVec13 [0xa405102821408a02500a803280920484241120490148063011408884422205101848422210908182841220890426083021420a08,0x228112088844221810a08484222108a40510284140894049024412108c045022411108843201880c0854029014209804a0244121,0x2481220908481]),(selectMasks 0x1e8bdc73fffd6e5d8bd0 initialPairs)⟩
private def t3 := readTree 821 0x250400150800150400d329284400182400282200282100282400152a2020084a88400112a2800084a900802129482006895280003240003208003210003204003202003201003240005050484010941280022520c40010a40020a10020a40014292e9110a444443590e786ea896014c2ca2005269045068490b34e636c8f2b74c2cf97270b2358e774b34c0508010933367771111127256984a9cc90020346285317a3211781cb58b6a9c49b4a76ba984569b5a3425867a0120c400112852905422222672768c484440060ae86ad825086234c24af50b8d72d0494b2f66f390974d2f0d753c23bcb4911112430ad19999800842a389d3db63914d11ad328c25bc3b2a4a8c5e325cc5e354a4b0c6c4442222290a9549266600c1248cef056b2c22542646b49370e8e73916b738af10af548d72c0b09a1293ac3ac44199992324ca380180a10cd53e58c4c11bba345ad62122b63cbacd358c32d4a9db155309052000893333a29216882122755674aa4100201579cb3c6832442538a56a789b17964a18b14b69cb79c63a587a20cccd6485e1c888959a510d0008105585305cd8ca5c99d21865d16ae5aa16a71ee16e328e6ad6603233719b16612114a548595200302487345c69831569a692a74698b791342c8ac57b21a7c58b69a24100064200064080064040064020054a48444491dcccccd16d21e665a9d645880041890e56ae050dc4e4b1ca1a569a11e966ca9ae315b2292a09f16a81116535522223836a4757567a00604291398b4a135522cbc4a7968c734a8b98a74cb7b983758619c24929491444459599ecd314d9802404e2099e9ee985584d0a5cf2a0f0ad15e8931e56a0a6d14e62707858424432795111116486495253006023731c8bba814158a726cb95b9c47a2ab695826a9c77a4853a22408006404006402004ca5440004250484010946a4accd1342226559336f6c9282e6400604ca9690cea28ad343654f39062a3536f118e56850a6992f570d5401110088832a34c99a1438a2ce555d318019c29094c389cb3ab830a5924bc23e5ac32a594c25ba8cf04666222248d2e82d2cb074c6b000208a44ef15926ed42d7511258946ae930b6ad28f8937046ca373c344ba222251ba9c888890b95c9999801042b309a625d0e2209dbb4162cce5c3ac29cd3b95d344d12bb5202887062acb5782226e46a4c889115000804e6a5316696cc628a70d4eb394384f394d30f0c52b54f23974c480800c8040091540801a255100010941210042504a00689494433337222525a644689927357800312167a0b0b453c3492949876a2511c9876abb81c56c8ba68abc5a809e1ccccca151999089d4d55180180508466a6cdd954c9b0e2c9e452916ea61b1ee861e5492e2a67022223333149669a6127584758500204164375b1823ca315acb816a4976a4987b5957b962bc858ab9e11112e2898ccda5d61c48884516118030144c8e51d90cac48665eeb2196d9669f20562971d28e1f2e5a90664b992aca3773552666a854247375010082b41796b67ac954a675183c9b24a98235c783c81ab231549a612540801a2524904a00689482900344a2622899586a1344433327771b800204355b791924c793a374c18ab569ac6b28156a81bc456721c67ba2195c55d065e21110cccc888800c245468adb24d210ca092dc625a96a15c6da59e62e9e96f1b2e600000144133336653894b80c422aa671752823b0690433068514ba79147c8b9685a765189c94159a1919488844444ddee552628e240140c9099e1b059e908470a72adce11a925630ce56ea20e9d6e5a70377722123466666451578855470050312219b9a87656258681837ba493a8b49b5a9144a3c7bc9ba9e1cccc44491590888d110de2596180081e2c46e98d0ca645312595ceb22f261dae95e6295a896f096a804222919345a333324887577596660020714618b93723ac986671c4285aba81b7945ba165c43a2b9c8a20cce54911213090884669965d5d8a0c01c20c546db2e68c9d0612561ab2e6a115d8a19f2e5a6ac71e88e9899794b764333875422225a261358980030b141286bc93293428a7185b6c65c7a41b9758a18547c63c6aa60da5ddcad546854ccc9110de10a686a800c0495e2a2d245d9cd152a6f158e09a854a4ae5ab305a6e122daa075a7c319bb3334444222265968318a400302171646242395c4bb2a95786ba1ab978516589c789c35a4c7a8104841209412801a24d554a10e9dc4448e5d1a6e1108d4014049a06f2dd45299d5ec59cd62490a619ece8d26af2a722698a8883591314528245266379775a0060412171ab3b9a7816b4729b3685a453267a5c49894ab68c2960d110888de225a2569245305d9801405ccc49ae2d0b10a9a1268e2d5db21e546eaa5d94724ed6a6849290400d12a5000064100064200064080064040064020058a482500044a33331aa716555222298994674a5400804162b2536329a9543a71b856c159874c6c418b738ca729ca17ba61e18e4cc959514d511084444400c150866e9e0854d147318aade25b24de2ea1a6e9e70a9a291ae6823334999151621113573878a25003024814c79c73158318a546b2c926b58a4576bc5abc6286479a9e088891112454c4c456e69d9dda240101968499e31c851085e8e571a2d668de2db166ce0e29ecd166a802444573311113373466645c22b003029517bc918436361a6754a29828a5cb79a9b78c7824ab56819e241000642000640800640400640200549919a12208888c3abc631cca39291002032c18c511e238e12bb45ce54995235a93ad4b64db51d2a3c4d2120400320200320100264d110d5548888961659d1aedddf20e50c040218485e8ad15d68ad62cd1aa70dae722a5a2de61e90d84e72aa8901001900801224444714822222a672e55554e9718b24700c00b06292c34477443456878eb30b316c8f8b36ee8cb86cf138958480400894222246cc48888c5371126f34b516f7824600c0e648b518e290d0837884d2b477264d4af0f396b23912b47795c1212cc8888b2332e600003ac9932444c398d918509303088325e4bd29d33daa193d92dd03ad1ce24f092aaa9a33111112424bd2b19ad5545a229a008041b90d4932a53611a589b63cc4b240e3dc0dcd63c2cdd39dcd70888c26aaaa6670ea84444ed02d30006162842e4d486a72a5335718ec3912ed634b356d0958f46593c3d3bacb28c2199a22211114b45b6500381a890993239c32211b52c48e5ac5bb548e42dd4cb8e6295500a4020084a4a88000a48005a42005a40805a80200a40205a480009ca09080212920a80020a10022266a6ccc428a3082228b264446400c0f67134f0462c2d362554ae9391736af488b518eb8685370cb3944050801093a7648211111222266643444002075395597b16243211468639c78acb43a857b9cba798bc8a959a0cccc959c4444488a22125664580081d530e24f28c9c4a0662e9d9465195ed29d966ad2ad952adb27833335a55b12722227193566858003041764964a73252578b6ac8b968c14a5c498b1b23ac917896a9e199d84671211095548ccc9c5a2940141c4b0cea111962c4d91df14a4eaecaa521a45e28b19d646e6a80908016902016901016900816424444968e22a226ef2cccc86b24e5040060c8282d4504ec942d6b715872f96b51353166b2f64b4e730a94c48100b50040148040b19544000424cccddd9c444460a91126d6e524c89c00c09969a505ce845d306caa256d2ca615b19caa2e94e3217191e986a99447143335842222283351800a0154612364937934257692ac8b5a7957816b784ab1c578b69a280200a40205889199908892b320cd2221c443bac9d098900385aa32d4b21cbc0a2b465d1640b192be55c5bce3949d4a5130d60a599961215dc9c949e526ee0d11ed8e8cccc0400aa484ef1d891a26deea056b25d8c572916a2d3109870f1626c08626544579711179aa68688922a410300857321c4761964a27614953b87aab5c9253c2b9b6c4a54ba012520801a25294000192000190400190800190200190100162904a000894829000449999b0a3c6266111132ddcaccca4001840a8cdbe3194d159e492d40ba35a38ab44d4253e0929d3b522bd3068b44a422222e4450d08696ae00406d294f123944225028cca756f38ae87126ad6f553668ecb313812222b508888999c2cba11111380301cde21bde0a1a9508943c4b512a42b4be5d4e3b42ac51dc53cf03508244426664eee7288caaa4700040d2328af7474eae4986a8a2ce4702792cad197534c370f7095400a4b1c198ad3911520bba2b5c1ab0018128a11644bb11d1bb55b38a542ccd20bdc2acb65c0de4b9d6511240003208003210003204003202002a5aed1465c88889591cccccc6169d110004215a4a0eecce7088d29da2c567245a1e9570691daa71e12b1a9890400190800190200190100142572d0e662228246e6aacaa88c58752a004122ae2b499268782a72f1564d8d97250f5196e8d49136ed95150481000c8080091498ccc605088889161e5cd6a91ea8e5acc01018614694ace0885e8a862d8f116721e6d99d6a7251ace26f1ea85555298993338952a464476673b0100421213677534569a56a1879b2cb8a23c4b698874caba68c9c1209d5d9acdc5484905119266715400820e9cc65ab2591ca59155ceeb06892e25460ddae0728d4a67890100112a81003449a55111108888ccca1d22d95b3bcd2c4100482ba1b4360d49590b8bc2c1a55b655a4631acac1a2d4e5b963560d753284aaeeb034866668910e4c20080c54a427275897350a634ac36f84f72a4d627190ce93912f3c2111133332422247534256988b87296a113940070a645a98c2138b31928385a4bc766b49a725c75a6b5c816b9cb209895a8d2dc4ccc4885555e6260d08024115a9061e08dcd4a2d49aa46d30dc5a26ad271eb0699dae2808220028210022292492494a000b48400b48100b48080b48040b29492969e64722208889998ccccd21ab054008145d18e10de8a258a0e661d6d286f0565b16ac5149f2e86e5b1eb0222269b837511116a543b97943002083541148ca6219b527b5984376a6a785339a8c69c2775964c9e20880844a3333765796b2222a8a45cc840020c15118a39a63295a2bc5b7168948967454187ba92734874b59a220408848888b652a5000030bca09c35acbd923816018831d51e413ad92cc264c2932260a9054c3c7121002d20402d20202d20102c84e8cde6488889e0c44445625e9111000c15d9892d04724c885321aad5e66ace1696131d71aae1e326da90902016901016900816326b4b32e2c223248cb4f54f29464456a00604ca30482d6a432d4345678e8aed712895916f2ea790f076935048080b48040b112665284133373886a122234a65149962008031215a9c7968cb9532945278361acb4758bcac4ab76b74a5caa24020584aa19c3408888bc44391caa1114c9b621ad80102d3d35ce0c9c140c8cc632bd5a19bdaa3251632961bbe55b2570a666aee239525847528888d54d2ca448ad000608304284b6e654f182854ea6d37136cb8f2d56399167352f176024948400b48100b48080b48040b212a552114444411673a53222277656600108396476cb511474269523acb87893a5b368a7ab8c593971baa6240805a40405a402058cb52b1cc08888a424b1999222c49003029390ba65b238a09cc1561acd2b3c52c5ca2c35d3c5d1c94e120202d20102c4519114cd4444455464cd8eaa1d2c808019d50dca9114e684ee6d45b1e318a61e6e2962d31b1e0aa678900816122ce42882666691106d2a4b70f4ecaa0080ea2462b175086a6af4c3249718cf3752ed945391765492d44143492a90b888d20cc9e23239db513a00483189ac5d3cdacb8e53290a3c1942cd5d3a35c6214531962d2092528002d20402d20202d20102c85223229aac311151553734244a6482008067341549ca254a38145ac6b97531762b879c626bc5937a98ba20888af1d19284445a19660d5000814d90c461d18865d89172ea25dce6159721cee54aa24dd2a588220211288862224444c2f0c694a74200204b0ea8cf9368542925470d378d4a6312a6f4c736d0f47192848100b48080b48040b1984732210000099932831c24647559a6b33106549c290037a8c67b1476a247b1a821648aa3182c9a240405a4020588a221b390a890c442cbbbbccc5232001820a8934c55a43bdc0ba5b2d64929e35511c2949d5d195ab4f120102c248889ec58d99844454d1d219254a0a000428dd0ea719c8584a590a2965f24dd62a2cd725322f166d228822227553a3431114a9658644172929c0010b36357b8c6214521362a7498b96578a49a7c88cba941859a4124a50005a42005a40805a40205909113a9ae5a2221b1bb408890a4cb9dc003010aa60cdd291cac0a09c5d4b23e3c2d65c9b453b14d53e45ad4121002d20402d20102c64c8cd55444445d108ea621164918014099e0c5e70d55044d9929ee24ac9529c9ae72a26b25229ee70902016900816224444e6e9288a22304eccacc9706a40020c6e926d68e42cf428c54372b0b2e715472b19459791748b4048040b09233327b29c51144183b67655438132004a97b695080a34578c568752168431927cb49acbc3a8672b1a2099c86e0d9225045088d5566630ded45000814d8e9969f0866cb256de0516d8d1a0a9e129e7225c7062a9849294001690801690201690101642a1d1b12c492849554998cccce1e96640181c485166530d6ed8c4e5ef09a2968a31eed06a1ca9d671aa629846335552222111136975449630060827451812ab31c59224ab47983c9758639b6ac83a879b7a98242005a40805a404058cbb1bcc10a2223458aaaaa923899801018b0c25d63e2da229d449dab0db3944c99543b14bd4654b4e120402d20202c448c89110444469e9c9959192e68a88200194d5cea604a990645a9e172e6ce491e19e6971ee08d72d280901016126ccd0ef222222ab54e6ce2eb650c6608012464934b70caef562e56918a2d3487137758ab8926c517544119992a08888b4231bd1215d9d42c1940480439322d3089b5ab88943a164a9d53ce42cc255b2351cde3d3120103f04404110103f04403c8548100b48080b48040b19412103e25d5525844444ca1ddd59919e8cc8800c0a5158b2c616051cc58a2a72d6a0ed26acb2631a96110f269e88842023842022822021326c68890f0a8b0666484400622f242d200c870487504b72ed50e8b5774ace2cb5172a4f31c48080b48040b116974938688133aba7418863554500322511250b07c3858687574abc9469ab2947b6ab934476ca19c20840084a84400112928840011292520801a254a0000c82000c84000c80800c80400a94904a0008948290004499998a432d4311115333c8a3c3a001828b3cbae63194931b09248d2c65c5248bdae5ad141dca0dc52652066672f2d0cc4444ca8908308006102c8248f34c652e6a84372cb14f0b74f836b138a654b42e9734062000c4200ec4040e9914661733883252246419990020531329c87576287639a681479a5a925b4815bac4ba61ac4b7961088858d68d64ccc9549ddd19e00181056461c60d48e99615f0c49d2aea6d1f2ae110d8ae6e6b1a278414800224dcd0a8a4444488861d151b1900080d5d4daf286cca09ec52a245719cd1e1a69626ae32d1d5a5227033339b64a12222786999840070516421825336329b8a9149758a6a84b75715b9543b1a74892072604884cd096a991da22098d2800824dd56e8c61e6989ece11458ca1c6dd67129ad33164691a32e80904001908001901001900801430d98746a2228f2f5119026e88c4444006028a4b2571926e830592ac317579526caee96d578d12c86f574c480800c80400913777649a25222665a43382557bb466833010034121bc79876565b236c9ab7284843ac95c9b58ac97419ab8ac24020044aa0400d12848465e4d1112cce88495571a5594e05c0180e0a1e966d44d25151611d8b2e8e6dc58b2af1e72ac4a1a69ea8677515559a4b9322228a64443133004012781395275234523ba6981c79c86ba51a4c6b9a87486b99e0e218968aca889150e64d11a2444440180d5ede72086090566a4625d28d94ae29cd05b0aea2ad971e804a666444a2c8ccf30b06355684e8c63306b2004122a292f95072450cd5188acf746d14a8f630596e97279794f6039cba528aac22333191395b4ae18a2003010b98942c2ba15b629255a44e09be54d9a8b54c5d43e354d109290400190800190100190080190400d5251356c68888866662d2244458d2aaaa0060e3148eb792668484b14438f6c330f78d42b6ed94f319502d350480800c80400914228677433335a534268668b25a7401002695319ab2574b367b84317624b89a517ab259ac8a8c4b9a024020044b9111c188a2231d42212aacd493b62c0018328ba0e53951a28add62b43d935c1d4e3b4dc5b155cc18e520a444666aceef0904b948736b7513822200410c287632e50636e78d8a48f3534c8f6b14d96b185528d234c2494a000b48400b48080b48040b214891115e846c4cd554d929a9c885610014259c4f2245d146ae06b22d8e49529da4a2f224a52f1ece1a8a90573326457881111333444264200305a97519168b314438848759b62a27a869a52b2c79ab2796980cccd62a5998888850c5d6195c00c186245091adcc9a0c9a11e46e1696d271de9156a5eca07166090801690101690081632666488822222acc5106f091256c00806ae543134688c22ed2d4b0f644b96f2c92b8e7735652b593848080b48040b11444133200000bbb646382538b5b4477ca96152197004b334008426598aa568198c23329ba18156a2a024020584ccc9d45091111223198aaa93ac8a22a00180c5363a64aca5d1c92a5bb64128b450dbbde459e341b3d4d20666629231554444accb16e894724c6f2008042f0a2578c6488c746cec2b7153394f70d2b772858eb1394c2520801a254a0000c82000c84000c80400a145044acc2928883990446a7468ed262e01002768a756d258cc46864ceb149239302f74b2f4d74f94f30b75032221ce0bbb92aa94409ccb89b003039c0a955ba4a2e2c23ca2b13c189549b0de165d65d21c354d1208003210003201002660898ccd05111a214555614ed084800c1e585d2d4894e2514a865b22ddb1e52e870de6ac9a5a8c6278900801128cccc49449dd888a6d28d955729218c01410660866310c955cdce1a865e3118adea6d5a92db1ea065a881a7b322223a42511116592700088986b30465402035b5121079b624a971436ba73796374a95960851084c00003156dd048462dd9933108666ea18a94e5641160c18071e8acf152104ae9ce18dde12985d6a04a4100344a94000190400190800190100142904a0008948888702d045222226e8cf776446a00204712f564ac824294568b4f3706c6d0eb374b8e71952cb30b9442121c908888ab33423a39bab80482c11a333d08a35cd8bc5b561ac141924bd2c4d6129d994d4b066665230c8c222248af272c560020e4950b74d8e62c2a6928b0f52564d2918f0a5394ec6b6953012aa93992450888a3a9b19b1c400284a3b10cb453a8d0ac51de122b54d12349bdd94c61cde5c3cd12080032100032020026556148cc44445998ca56652528c9401020995c59e96cd8466232925c8f2e6129ca2f1e51ead6f0da789010011246664ea4d2cc2ee262b6aca91874e640101484c2996d46eab36caeea42d0872318f4957335187705294811bb90a90c222aaada1b6609dc43bbbcc80281b2310cd4a3ad2bc263d61430d9d90a61d3414ddce53544d40924948400b48080b48040b194ac88e605555622099c4ccce656a050008059d05e950ca24ee94d2b2c99d46e58b23269b11ee26dab11e906b569913873443771a2229240060183515acb9754997442456327812358ba86b932cac786ab96092585ac4cdd99091ca24a1600140c5e4d22b2da5a9920e4655ccaad0495d92ae09d72e9f056589010169008162324aeec228222caa690f55108a64400c126e6851953634ea230487936b752c465788ed89538ad70f3c30400e48040b11474999133332896a15553a5481222004015621752b942b935352a8b6c37176a4b87489a8c6b89a67a018200698100688a4a422813333b97a81555329681440020517486b9454bc23b354a8573691b7a619ac96962a87c2789e1d984454921c4cceaaa4995c018114c9144e4adae84e12a31509daeca255ec632a191e68e4090101690081650801c50801a42654ef22222297285400000f746671138ac86ad7106162c202076a878548536c4b8e92e54a54cf293c48400b48040b28400da8200d214223335555543316b269a8498877100304167a289c72353585a79b61c4a2216bc4a98b7b9c6b8971a0242005a40405942006541006509e51cc222224948bb89999aad41110028130b0b93d464a4a5a194518ade3dae354593cd8acc555c3500928440011294420008949290400d12a5000064100064200064080064020054a482500044a0a400112666648a4222224442ca8d330eaa0060e91939742c64b076334ac42f129128d974eed94b76e4a950d394844400c44040c1156859a11111b29985333330020647743bac91593911356a482bc78562794a5826c6a8b278a49615998a1d4e684c464d5110a1c802010a447059d6985225a50d96a2c9dd50e6c9d728ee29a688dee7052764448971111463623245c9b700602381aba752a21946712973ab5c88b936ca5379b5cc856438ba0105200089333378b121121225665443610060145275ab738326964134875b9ca7b29a18c9ca7b86c89a4859a22200604999992a4440888caa3b3800839221355941b18b89c3bb14ac522d4e25dbb4ad6589c352c7120800321000320400320100284d4eb0ac000018e885155dd26484ce226049531dac0dec2414ed31a8549a90ed4846699d0659ca9d25a909020019008012268894cf444444ccb886704ab328ed06602006e2838b3508caeb246ed14f85695076d8b7951336cae357315448040089540801a251291519a0a22463c128aaca3b2189980100b43cb3a6511d992a298dd434e3c55e22c8e0db4514dcb53c531858f55432e97170c2cc488f382068ae27240d914d8094c0251752ae6a516e3330ca8784c684a3341bbc412acaaab312222452491bb00801b0918a55c9ad432aa3d4e0a5b913cc51b65d54e465c314ce091911489c61ccccd92495562545ca7331580102098c669ef10d4a85d72a55a2f0a2d9269c5e246eae118e9eeb83327510449b9c431022667a9103388980a415b672439653b4230b7ca52172ab9140a065965727c69e12520800321000320400320100320801aa44e5c510888895554d8e85eaa5ae15000c2105c95b0a950f0a923051da6e5cc6b1a2e5e29a2d645e4ef2989020019008012248c648e22222aab06e7450a9288400a0ce522d508cae2a3487652d50e68f172927750b66ce655373c48040089245324611111a8a9942443a85b6240700862513a7b5a61a1497526cb38634758b289ca9cb39357c6a01509198844445e2de2508d4ee499ecc802028d105aa452da6c5670ade94d25ce16b09cb194dea1a325e9049294001690801690201690081642524512d78ae6e88864622222b74d100040a6e8742ad0483078831896f2b4d124cf92d156af452c737954c48400b48100b48040b19287321100000748148324476b29c9a613a5065c941900363a2b8571284a372786b546cb7351b29a240805a40205889110999800002a32dac9161b35b9441d248ba0cc651019d8013abb64a532be0b2ba54a1ada8b4dd4f120102c248ccca689444451058d6a5950e24c801021c9462dae8d1699c6a1d485a10ea1ee5726dd32d99cab26801333122000005748bb8143bb3276318995a421a42960035b2b00376c183a72a5786178465a468b75c6a41290400d12a5000064100064200064080050a125573844444363326821111a2c9550030a7658a9c5b5347414159b12a8c6783692ba2ba987c93867c9a608c892212c6c4504ca4d9d5d5880081d8d522a6e2485e246de150ee9a5d0da54a9971285e9963268904001908001902001324f0c4b062888cd262aaab288630004162c6e975996ac88b12e514a2706f6534230552f2f8cd473384810008923332a721c1114415357767493889200408a13568b993477b917875216843c425abac5b695cb662caa20851084c000018d91c48895726d1908621e964a8d61a01194c3009a4c85e92da85e4ed25da96c4df2e69084201312a10805c4999ac40931112a95c8a3a423218ad52a21380180b930a55649adc59925432924b8cbb652db3d4e49c5e5c3b4d8120402d20102ca1002aa10028861a2de48888a528ccc44444e125c00c19d515b062e10948486529e6d65da291db2e60d69a528f1e704a2100044a520800321000320100320801a852412800224d09519622204448890d1121ae240080dc4567218c85989c529a56a0eddd50f2a6edea6a4b29d6e5a8042286377753335552b4946900301522119a67523685a74b61ac492a4687b3b46b13845978a940cce50a061c889915a8dd556900140518c49aae1cc971620d2e585eb21c6a592cb1e546ae721260762333b1117619459c5376180070659b44ac2b398a3ac1c62b9571a9a54867285264328521396182004a4020048b31a55111112cac1b33be449888880283523da4093189544930e45ad3a1bc9e5c3e0ce5aa52cc23cf0a1000aa0800a455690dc44445a1a08d165eee8c888801824d165cb2e146d08464ae25b1e8e9da270d2f1d6299e95228060801160401150801160400542a4ea56ad50822288866664c6d376002128550f86cee2768347654b0d6f2a5530c338f2b90a851593c482000c84000b0400230200221333948555558162a321444479a66600307211986bc935b8355467a12489bbc4127a8ab67c73a26a9a01442000894a4100064200064080064100350cab3ab42b551110a099999a43d20dd801040acbe5c4999410d51dab4d25bc33aa4e58a33d64a2b38b16530c1002120400245919d1c4cccca1606124e4e849dc0140710a9ac8e19e5f18e5d2268c945d306886a166d52ea2d5a70a0400d60400e232f72f42044444cc20898b6a20671131948206877564d4c4486a12f668362f4a861820acb2eb2ed38304007b02007a84007a8200721aaa8591333346b377122222215700604781847295a4387b329b9c325611569c856b19448a5ba679c125044000254140014210004110014108012151010042525180001140001110001108001102001101001140004e5500401095404000252a200021282420084a16661223178383546592aa4399688200907241ba7c86b9a2988a54518736254acb73957cb13cb462541acaa260624ccc91d8c4d1995555892000c051c8695f2e0d54dab146a619d09af1e5284a09e62e91acaa67833235a7b6a11826433455115c200308467989ab73811b3c152a64795b9a456247b2986c982754169e0595a666609492dd998c510ea1555c01014c84b26dd892da59629d0c72cef228b0e146852a1f2a0de469086439baaa1963acc4441982555776100c0713225547cba8bc5a47bac96813b849b97612978623643251a620e11d94894899155ddec55c60c50d00200a584730ae0969d649d26acc71198e2ae653292a0db0e69dae98466688884444cd50eb187230838c2e600816ea22d7246c8685852f92f0374acb71355192f712b4c744ad4c199b20a3bbba22129929c435d0020394890c39d9a3ca45bc8da964b52c9563452b0db59ad432cc111000110800110200110100085244eee930a222a24c94d466792b0eccc69700040629036ce6e933426cd88ae571586a4930d7958b24f6b597135c3a221ca8b29133142099ca998b5c00380c92d45d8a31ce51a23392c18963d5b4ac5be5625a93c64cf0444aecca3222226907554888d044008126ac2704e428d03450ea7734d346af192f096a9738eaed93c0aa90a21800004b2e14231c29cc8cb9953d55e0be04b2a24844a10e2b45b41d90c3dcb159892b291bc25311080011020011010006549000109540100425999155d48888a1612aa5671ee6298d8ccc04018d044e5e9a0896a0a69e8f12ee31e531d66e106db1e5316ceb8b2499483657666775322a77354440100239821a9c267b9767241b4ac3ac153634b8a5681a59ab989e088850d11e21459528caa8eb2c988e5442400a1f21e5b098d322905e6d710c5dadaad44e9466cac6151a98881000880800229292000212a8020084a488846666222232a65770a8d36f4e988600408d0eaea38943076c2c774c4f2b15136d2af953185494479735431a8a0ba3b888bb29b192255c410008193a1954bc0a40ad39c33ace5db12aa31cd24d35e3644a94e097484a222304af2c68890d6a44400c06e348f37962625362854a8f3186d30b855106d4b330ad4f38199a22211115320e28ca9c5c1c3b802010abb0b43995ca6191bacb8c55b2cd5d45b3cdcad3624ad4f084445ed58ccd0e095a85d1321564654802008d928cb1c65284c5669d8a32eda4ad689331ade11a1ed6690333758422225779b8842134660030b1547216b3789328668754a1956a148196a54a9c73a25940cccdd5dc444459d0e61e6f0caa88888800c21149149a8c605eb062aa0a591725a2ad926e718d591ed7298540100424a2209dd8904445920e645d1a2aa1c81400d0aa5726e18e9e2c669949e050d3058ea6cd6f19d2c95f2883335222144424889a5a946137002031578168b3299286497765bac41a51676a859a37b428594124924b3329d5cc4888a2dca991110cc9055e52c400c3160591b0b1cede509266c629896a2e55d64ee99cd862a9462b83ba44426769271331855346662970040215a18cc6b94543665aa751b3829573712c9829b8a7a47b9e0910a0c9cd6a985de2665cd1518580102860885af12a661d1e59648dec61a68d4515ae0d6f295a3278444433322225aa56259999818268a00407351316b24a7934c23aa875b9165986a778cb61742b581ca00cccc8888444455aaf1caae6269989d2601001d5254658cb08c448db1d2a16e91ee16d71da0e2b2dea1a6a0444455531111136638777a9bc96422222005028398426146551172bc83976a37ba86cab9786354ab9abca812aaaa21a111112342a3cd3b4cd1c29b18080398d20dc4ab1124493acbd435c363d9bca5d350e5ac51e4d30444422200014b6139886984974ee5136ac272ec420a2041354a930d09274a8774d08c62cb072c19998b332baaa9391948d4a41d5da0891001848953415a1babb2c2b5cbe153242b8ce24dd654239cd5c0d40a8080284899989110c42a32b1a13ba23db93199084802c50c4bb59b2511bc39ad8c4d61652bdb34daa628b5a6155304884664eae2ab295466ceb082801002f244c2d48a76690f48b650e32d314ca2f0d6b75337872c421000411001410801194928c00008840008810008808004292a02000124445110ec6ca222ce864ac8d43136a4002086f673918e42d0c4c56ae9134a34993694b2694e2b957270b504c2531998cb1a24438cc15ab32880603899095aa3e5d5259c323d6494abc62634d433a94b21928ce12554ee8c882226ca6a52b168ecee0100a648436e6942aec28aec71539516522ca791738957850d33c39a0a8b32b088b193d52aa95cc4c8008391a2155b448a8b5b54c59539be11cc52ca43ac1be24235cf110800110200110100064d650888444449991612a22e668d61d01c0261cd869b25886c6090df0aed52a18e12e965d58e892d70e90881000880800228444555000002ca4d94955130c58590c21f288e524a1c146114401618b1ece5ae9d8a8d2d1b2868dee5a98333376255521763aa122b8814440030517416248935263a5a8c9b4767a89b894529bc77a896198220200048888922292a991918c3445acd5e38941a380502b94cb432a09420d2c09be5b2591ab63c9d5b55e4e1d24bd5090888999800001b9a0ddd922463ae0bb204b1d52932dcc0609a1c8010e14353d3c15ac32ba5120e3c2e425406666cc4a2a4acf49104506f4e8880061228a2c48f06c4d4ab0f519368e3731574f2a5276d42f7340aa2999891111d5b2acccd2e322c204000bc2118d332949ba92e50c39dbc0e534a355bcde23cdd4e10420042524924923333422111118aa8385c9296b97a47454557100205487656b313a2231154c94857ba8a9bc694cb9b67ac782c69b41999911044445d28e524e60d9e9a99ccc0801d6e148e5059e52c4728ed6a1dc8ee568f22e29b27150a2e98333342211111a56aacb2867b354343457002054a768b61c3582171949b4ac285a5b9c69478a39778296ba8048884cc6262214a5198e64928d5dc85ec028152c60d3318964eda19d585ce091e92f1669f2d72a4986aea042aa8244000010530c888668ad7383068b6ee557903210eeb2406092b230574cd36694c54366c2b14878cb54344431108898cca0bd1a5c14c32aa802053ab1892cc492b8d141b5d623bd1a5cbe15b20c49db1ace084444888ccccee0af266499eb28505554d81402109de1590c62484ce455ee9b2e69921172da2af1e6891daa88958443225323a9566676bb84986301007231214abb8a745b26957b39ac659a8584773ca841c6b9c1299b8cc8c423adc239d19ae453249959323010030b92895349c64b9c1dbc8a42e3355e64dd45e152538ca2d6026662442a9110a8cee74f6c47262e0140a903284ed66b44970f2d832b064b2ec9856b342c74ed9382424442aa30f067512e8888f2e494d68d46a00414c630392a856eae5098ca330774f4926cf94b659326cb17542221aba88888c44aba3ab9c54b1b981005311b21540a43ad88bdcb559c5be2c4cad65d49a9634a4e037062cc288864576f5894d2aea4a2400c10f62e6854b64cd789250a27294f2eb4710d352a5863973c2111133355524277219888467c17aaa892360010653445a73c17835c58a6a8274b979268b6b9cb2c9164ab3ac00ccc08804445de2cb155720dadcc1e66a9d901492604dd484c4da0c2c53099eea11b0a1429d1a167842886264444554963822e74f4d30a2d2d2e80060d2310b5858944774432f0972d62eca8a76ecea99136e70b58422006422005917885342222299584a3365aa4697010075316319a289238a23b617854476b98ba47c467b96ba59812511001510101510201466e9089844445e21cd2548da665214b1dc00c149d915e06e6048e4661ab1cee10f29d6e9a1b2ad6529b0a9888080a88100a22cc710a2222950ae6f669752d08a6040028b28e5742ca30d437072f56a478cf912ca6f35065729341dd8ad011116563b808893948218a5ac44c02299832311d0abc90a5d0b12a06533ba4b54dad4abb1d012cd0882226a5104cee6eab2ed07348c0041428a6e34e8d148362f17924a70c59359572b6c4e6b297402508400025249460000444000442000440400214324436e2666670e48cb327592a8888910e00410ac2d19568515692728b424e78d8c52af2f974b56302af8d55c33ca3da9114425099db92a918888804049a3298930cc2a09918dbae1354d3cdc23dad6344bdbc254f111000110800110100065a651ddc4444569d68d10a10da48889001c18960c48e66dc605269316da4d6932d9ae8f2219d6d1ea0a90884000880800226674aaa88888ccc578f4b178c46444480200eb52c24c686d6b08985724f514ed19790336e34f314b3874c4404000944aa24884eee2cc8a27066e9139864634a0080f0572c6cf4ad6990e79944a2f73127572395144ad03348b5009990a20bba922355cbbc19998900202cd0bb2c351a3a1dbe1c90b2dc552cc4c132925d940b4cc084ccc48855555e1cecda649a62a2cd111540082b1c5851968dd091566e2c4f0a6ae61b1e6b22d9e8d20af2a8133314817767993422262b55551200305a18746295397839725871a2b6494c6bab4a9613babc89a10889332a9aa1422c9cb4a8cc543c422b100081b23b9c4e5892b50acc515b26161a5d55abe1d0e5ca33c154108401308401108400e6622151089c89a5590e0dd4d1980401d0868c66ee29d0b08d985e1532ad4e55dae68e26da7165049211179943a6a58b122226b362455978b300105784a4829c153912a25397b6a8463abc7573b6c18bc6789a6222001a21001488b3d240aaaaaa9233ccc199111001835388a54e291cd91ac13c0ab5d2425b3d45cb1ca3b8c4cb0c886a64564ea493110664ecaab260200d2834e330c96669050aecb5736b30ed72542f6914784f341aabbb8a24a23a40999b328bc412381000c15309d5aacb3c5a1bdcc251a8e5cb35e54922c93c55ce088cc844000015e6cccd15b32dac9e2329a5ca906620c4040c0eda8a515c55da925ad69189551ca686080041290c46a8222ca8666ef06b2a010032c4e4832f0a249026b8966d4b75872b12f4c56cf451822ad4c8bc443d3d8dccb6343529999ad910100298a209e292c4c9c449c4a3b5d0b3de0d395d625b3ab1265509422000c21000411001410801412000c1100031510100425442000895280003240003404001204003202003201003180001140001110001108001102001101001140005a44c4992d65ddd04448889664caceaa80041590e29a085e5f06e4a924d6996f20924e2994d15e32dd1b229888800088400088100088080042a5000064200064080064040064020054a934ccbbbbb88b542aacbab54150201a9a108a5c00cc83ad4b5b919e42d8e5d11b354165942634ce121000320400320200320100285d9511088c96a61ddccd186a80100c95848624d289e9c9a9615e6e0658e06ece619596f126488810008808002292908003a0080288080392000242452f162222eeaccc68482d3464e4a00c046b096a304e28ed428f951726c86a717592f9296546ad3140484001c40801c40401994442237737853211271945a6600405236187a64872b71a349ba55a19cb596853948b98a13694280200a20200c8bb2a2211191a4cc2bd23bb3342300d0192b0994841daa4913b4d5a3ce5bb0e5459d0c28adc24cc140100510100645104cc80000f010a71982d0d10d69a21c8665d412d44d5c252884c1dc9a1a24609ad0c872a6e58495558de11062654448988456a4ce4888c905001410e2e5c92d646187108e9da16e611eb18eb2df2da5ea8d86b890100112cc8664aa48f088754a51506ecc700200a69222534d0ae690b4d792ec691654ef730a439728d37342221999111139a3a3c10c451ce21ac02804c2b0b8cda5311dc146621935d2d8e4b43c8d3a533298cf104200425422000894944200089221ac888855574a3469798b51b16333782224005036c14132482599728316c3b8a95b76c69a7ab45c971bac6b0085e64cd6199044888956925acab0cccc0041a1d51628e4996448cade2af25a9d2e472d5f11b2105ea8889a141bb211159aa3828a3c9953334440706654272134601b40cba98c32565178a4579cc98372b5a8a20a6069ce8de61188489cacee5a1110ccc1401c5158850daeb052cc99729e261cca73066de997216e12887899556acbca293611833b276a3344455504007a48b123457c195353c8726a9476bcb98712b8662198aa61284400184200022944200089528000340400120400320100318000111000110800110100106210daef05dce720985989151dc40169ecd089c2721d9b2ed9ce528604f25691486a6560d90c9467090800190200190080188800088400088080062d4c6484eeae8cc6666f510d20200b084286b0cf2d4e712ae574f8b26825350b624c508373244404000944366222265ab531346129b8473288070098371159824a16b423bac96258b3ab759a159a66347c89e2d6f144445ccde8000042410d5a9196e226129c8cc805acc4aa44155e8ad1e8130d16e58a519de71a80484cb777585a5339ca897114255443330600195622154337cca9731756b8a84a27b92b8614c6a9b82a228d8c4156e7148111565084cf319a92226289cd005daaa5596d50cee5c48ad01c6ce9082459c9c1a78 []
private def s2 : State := ⟨[2178,2113,1792,6176,224,31],(readVec13 [0xa00ca0248121090448124052018c04502221108882440a20309084442121030508244112084c106043011420a085022441210904,0x1480a20508281128092048824211808a044822211086403101840c085402901440a104c02501240910486901440a085022809402,0x490244121090245022411108844302141090844421]),(selectMasks 0x1ecbdc73fffdfe5d8bd0 initialPairs)⟩
private def t2 := readTree 395 0x4a08002c04000a0400291000090400090800090800290404b05284400184200082200282100282400182200062a2020084a88400188202522a50000648000641000680800240800640400640200630000228000222000220800221000220400220200228000bca0908021282500042480948a414800214404a443100003020002a000028800029000028400026000024800025000024400024200031000429000828800828400bc8a20009210000a10008a040089200091100009100089080088a0009090000890008888008884008640000610007981420042505080004c00004900004a000048800048400062000b922723334566686451100204121897c5324b631631764b985a4b967a85537ac9ab24788a539796028400026000024800025000024400024200189113440bbb9a223100100998a4d3c23122c5badcc09abb51ad9230b542cde094a3acb41c704445752a72b022226b8c888e90f20020c62e90578c432546a858f73490d378ad0e67134af974d7890e6b5542543399695aa822227177b3666493500204111798bc732aa972a64a5c368b86b35417c5648b3258c458a79cac11999932c0c40a08d3bb4de3a00382110a4a99d318c42bc65a934bd21434aa58d35c4e6559cb932d4f01220001210004485084c85dd56199d1002e90d61816411e9154d9d1e0b0668ce86c9e60a5861da4a860e6384829000428809489a19d2c10888b91131c321dcc2300100aabb0e4de190a5338dacdb946233a9d24c524ae343c149dd5e54d4066662442eaa4244cae890702004108c8953786c65064ea94e2cb3970d6b432f62d0f4307752f34b3c1999b934d08909122b22c1a8a80100a3c5c4e61b992995098d3a345cc5d2a0cb23e454b5b2be2a5b501110001104001108001102001101000a54a0000c82000c84000c81000c80800c80400b14904a000849012913333518c5444622229b9917a76487900804129243c632979473b751a46cc51b68a916bc578aac5b327a8156ae088899224504e0468d555e5dd6f002004c99d6c9e4872945eada114f0e932d9e72611ed25a3098ea516904444497348a6c2222ed2d1470a9000e0a62503656c4334cb12c8f4a787174e99348ead126b8908d86f7482aaa2223bbb990990a990a0028343b4d4b39a2d24bc41318e5d18c165d4cd189345892e10a64b05644e894cc3022b472ac84a916e00e026478b169242c8cc8b4e791735078b7246c2b2f1574e390d34948482000c84000c81000c80800c80400a948c8cd4950444460db08d26511d099c0201d856686cd170659a5ef2a09d48e2e6a8a19e6d2d1ce949a962ea09b4155536222111684789865005042231879a1c5128b3a24976a6b487939b47368a43566ca7599a0cccd44449899e6dd260d950014108c465dace05caa05525b2ee124969da695d2e12f2a0ea09e6088100088080022a4100344a9400019200019040019080019010019008019200027282420084a094001129062000852001050801052000a1333624971111179275555486ba002034485319b37119561b56824cab9c648b9a77a28c6a7c28396a85ca6028400849999caac525511110b98cccb20018208b39565b194e2c5292d30ba4c5c622bb23c55a59c1640dabb500444506b1332c22232eca888690a002086628f056c43254d2854d12e96b6a6ed195194eb6b78eed74a7480b09a1293ac3aaba9999923244a380180a10cd55b58acc11bba365cd42123b654c2be358c32d4e1c59553090520008934475b6211112222477365b336002095548ca17942112781c7859a3463a95c6b836b8a94a39c7678aa218d9044488894604dd8e511400415cd91e2e88986605891268e16dd58e6eae5e296972e6250aa60111122293843498349576775001072328762a9c18bb2c978ba347656834c5ab489a56541a45b69a24100064200064040064020050a11213733b444495b32271246847953550080b7165c42a1bc3942576b849ac9a85b6735a7289b6ca21c9a836ae1eeec85112d82c84ccf128d64000222608590c2aedecd0c291e45589ce589145e8085499669c55ea5a889010019008012295100010941210042524666624c431134445370e98c889340040a2e36870c648850718ab634d12ecb8f572d6b8952b6e70ec3354c00000bb099991c9adbbbbd8da2054a9302a61b81d9bc1bb630ac154d48c128b5ce40c15c10ab54d052ec4a2b8e686aac884448cee140062623512b72b9228f84a84e6d56490ccf5172c71596e972d1380111008882a1b3319a93c0c2e3d55d41a033b20893430992c2c85e3a12ce58465cb92283ce1caa0cf0888822224444ec26cb0caf07080020f4b5513844833624848cb536e70cb078e6ed752e6ad366d6b3c22220b33393c2ba1999b4c3520911002048a895b61a14a9b193c54b5e0b9d2dc143d0cc4dba2b2d5c3d205268a8cacf108c224448e43547318200604a8e314d570f6834c588778d238a530eb73951526f6a682cf4c2520801b20404a45294000192000190400190800190200190100162904a00084901291482900042880948a0c40010c2025228488a4a622222e666f3124ac440080caad162548622b28247072ed956f4490d8a574d930f874f70f9134c32a1999bbbc3b2c911108a0c80280bc08939c9253193b89625c2b4d534e22c5dc522b4c5b2664d9cf08888d64222626666ce8af544440081032b4f126a86464234cf53970cacb6f53904d96f3708f26a4d74420c40010c2025232d544f822222f77648c00000b126659760b8235600a220a6d314e4850e92d46e98d0724c94f128d3c30a48a9091139d24424dcc80301a8b4bc29543194c14b98d243dada0b293d23add1d18c255e4b08618d508961dc6554cccd0a909d9000c052066da268d49c8e9d2e95f05a55a09e5311db2e472962eaf1a983433855696622221764355540070419122b8a3632835965a98175b41893647b4c769abac81b7a9a10520008510129128ab44547359111132336246276001075386c7944a19a431965a78b29cc68257b39254c68b21a6b5caa40ccce05e1518888985a56a92001c104494ace0d8ca69d9296a25d2c5269da0561a6df2710db16e6892000190400190800190200190100152904a0068490129148316646682aaa2422ef36cacd04e01008e26d3956ca630ae76c94a538862b3855850974f25508d6ed254c194299408888b332a14cdca00402390abb18d654b0cb211bc5e29a943cda2cc51a393259ae33cc026aa444486c86866aecf30c8a0100286433924b4e46a8f56f122cb6a630c928d56f0374f2d196538223a11114a9999a1b2c3acd3b200200b108c54da1a91c195c4b2e3d538dcc32cab453a5bde4e55bcf1208003210003204003202002852222251553333395a76588846a489c4710020615394c3827652387a78149b649158baccb649a71672bcaabc9ae11d2844618d6954d5ee30888d180101da086c85451486a7325aae0dea0d91e6e694deda0e256924a7844c84eaeef244468666870a73422200402ace270e5854e634d72a99113486ecb968b0d3492370d1753440008620a358499818ba4b9c2c11182535bd5c04a1923a8b55e4a8b9353b082a190cd5b64bc9120200225502006894927177415531363c5643389799b9486822005024a189a33729753839261ab5c48c6157ba482ca6b26719ab68cae11110888ee8555e55cd984a0624c00c04aa1da31312450aaf185ed62b26d69f0e62a6d95d18c56d8a804389111143867b164a552222389001056437729ba91221aca58c46a7396a348b7c48659b95cb68c2a01d6a5c6221110ccc8889a71949184d003005dc48dad2224ca08e95e186e5a2dea546532e96d9532b24ee98b767ac14294c6129555222485733330080b1173536a7c229a535cb948676a9b841c4856a19487cb2a36a61191a33588a888a2ab4c42bacbc192200501233c658c98a8b2c8c263d314259e3b5cc94561db91d62d5bd306c622334082400126ef20486b09137584d8a2a652c20ab70d68f452ed62870e0c64694e0f832c2a0400da0200a22a8800284a412801a12404a451991aa2ac20b32090d31cbcca290b4002813bc655cb18acad4349db460a391423dcb55239e158cd65dac65506626e82442452b32d048a690ec00e0a97471384472d350492a2f790d42c8b4f78902eb646acc3513c0cd511112199bcb32a1ac59ab2480300a108dad3c531b91d194c0adbb255b42ca3a4be5c644d45e4d0022226746ec90a868564ad30c5092a0040d26e2b62f426426589930eb6c950b974f2cd952b0f65135714843c4a313352a092c9999b3b124988888028395409e59c0b34318dcabe5121452a3dcbd622dc959d3cde4540913b199e3aac2440910a1d12d33334c001020dba45be4c1a9932b4d2d8a13e0cba2dd4628d49d6458cb55316c33506666f090aa6f3544d6c00c092a2438466b04f0ac74832f94518f536c28ac868f8af62530111199a220b1d2b14b1b8c3ad480400c9a0935a5953b994a3d3c4b0adcabb5c50d1e242adcc2e4d104200425422000894944200089528000320800321000320200320100318004f20801b10804f10204f10104f45209101d1292080742500048c8040e892006a8200ea8100e88a00684a01388880e848813848413862000c4200ec4080ec4040e852000a4200ef914400114800114200114080112400112800112100111400111800111200111100111080114400d90401d90101df3044407424409c24209e22007620407620207522007520807609111329b2239999cbba801820c0cd2415b91b0bd210bb2a44d54c5a2b58baca9b415b3d2cc4a012104e18800310803b10203b10103a14800290803ae4cccc888596144855e91100081184d1e4dc60c50ae692e456299e959ee6321499ef2629618ae6600c400188401d88101d0a400148401d48201d6266676ec2f324444928ccd4004b0228087720e64cc850cb570f38298f2314ab4f0970546b8d82b34482000c84000c80800c80400c82006c42013c40813c40413c1482440744a0a400148401d48201d09400142eb48cc6223226667282444440060ace256cf146c2424aa8f3795178a8f31538a90c93146f314c973c24400ea4100e9166661314777244173625550060432718598b6417575b942358a52ac9319ba8342a8693b12a896029000521007488c19a2213148ad5199baa20018130a0d63449d21b122d5ce0c3c8b2943d3ae44dc392e4dabc4b014800290803a90403a66050e45484895ddd1a10e4c014098c999eae21e6288c4e9315eee44929a05256e91706de0c66588810278808272294a000b48400b48080b48040b21492ea92e065a1c8889998ccccde1a8854008145d17250ce8a0d8a4d62516de85ee9472d86712e1f2685e1a6eb088101d88081d48801d32666636d08b444453550c2c8006082e24528b0c652d46ecac32e990e98b134a2d17386b156af93044080ea4400ea4100e997133414222555553893411800807263b9a76143584a2211973abc6b1468a48c7a9c5b697a62998242005a40405a402058c99a1d2b9111132c88888c24b1aaaa8018234394c51188cd90aa653c5b4de452a4b1d23dba1e455e4bb52120202d20102c44cccd5d932044450a5695a1d28c88c8c02420919ca8c54c5da6854996e0511ca6f162a5aeae0f1f26d51aa088082712a4100344a940001904001908001900801429288081d0a400148401d094001428cccc62129114888859e5a671500201054dc90ed8ca61e924a9b2e145c5659d2e9ee9a0594ae5605f288663111222225715483469900106436978b2526118229747a58b938394b7a5a4685c7a53a48b9622020752200748a199bccab2d11113ad1c1c23803820890c14b529944d1a9d40db23ca5e2b42b24bdde32350ace4d110103a14800290803a644445111ef3000025ee4cc8c9a054e4810c29a904192c58ec9e60f15721e4aad6a1c856a251d4a680a400148401d226666525822224449668ed428800402cb6a952a7064846e34d2e903595136cb8ef0d536b9138d0f38482000c84000c80400994528e6664b0ab04ec8d2cb4708c22200602ca42d4b7666e8ac352518b6f0f24d588494f9037528e731548052006a4200e91333319a222468a6555546007052431158b938b32259416a578b69874ca179b6c47a986279024020044a5a73c4b1222228b7544442c86991555500308967196c445bcb592458bc6a27174ba3817a3898316a39617aa0cce095d28889dcda211112ac44440081854e9a715cc9052d2062f268de09a569da62c97272e5d6a784a4100344a94000190400190800190100142920a400148401d48201d0940014268670a42222f2444e6e8711728e00402a9178346c6430ec30b8d4a5368f0a7492d2d8f7464d753374f4824400ea4100e9133336821744222297b9835440020a1186b564c73242b34557a9b86149815767859a9ca7539c6b9a0290005210075208074c9ad54ab8890b914b1b22221b001810a3ab2654c5123b08a2e4b91dc4c29db53b60dd5ac6145cb4d014800290803a44cccc6e9e2208889192d8661d000c1c54490aa2d8ca690e17146da25e52d95f29a5e905d4e1a55270904001908001901001328d546c6a2b0f6aec294826f088444400604a2a5790d42728a84f297590d0eca7343726f18d152f6f9734c48080089333354254181444936a8b2221aa679837002061851c97c634223a1b37a5918b684b5c7b6597a9bc478a29cac1502006894920a400d48401d48201d09400d426666f34a22a244442c8cf7288004082ae690b8c6484262f14d9172e9172caf95572d194512d4b73824400ea4100e9122223a83475433395888470020411961b97a523889268a631547b48a59654a679c3b71b65920290035210075208074c91113423c3b9a2230a8a9b802018b8931abd3124a513ad40ca1b5db40abc9cd42dc2ccdc549014801a90803a454d5088844459c8926e4ed9e80101c58e95db0a54aca046e0e925b1d68e61eda60d2b24d162a5868b5455547916a222235835211110030764982154ca8a25217a943b686c3b5794bc9687b7c9a3169e1e716d11129a448c9554c89520444400c1d5a5e852d204ace114619c8e96659ed220eea5db268a31a80908016a0080a90081688800a88080a88100a4880194840194820199282440642420642420a4c8aa8bb899a1b532a994443bbdd54900502132435c9c2b3bad1c2c98a64595ce0930952648a1b4d950dcbd4111003b10203a91003a90803a90403aa5d8aed44605d8650e530c01c19055728ae4662aeb0719524dcaa4d0a18e1518a14d9ed084e484a1100061080008a510800310404a454a0000c82000d01000481000c80400c60000444000441000442000440400514924200c04a00084900c190c08000a80000a20000a40000980000920000940000910000908000c40018820188840188808180a4001482018f2288002484000284002281002248002444000244002228002424000224002222002221002190000184000188001e6048800048400062000c4100c44040c052000a4100c396164352757751334442200401261897835a637a4b721b35c89a9a568173572b98ba492496b89602420003100062080622100622020602900052080612100620988892b9acc222209989100383152254498d8a291cd92e18d4c34dab43e532e55c3cb3942bd64c0188003104031108030148002904030908030c488895dd92984444da6116c00410e0e709e89c859cc5af2961d2e4ee196692d8d522687249ae966890400190800190200190080188800088200088400088080082920a400148201848401809400109201852cc6d50844844a850664222220060aec336ec4d427842d914a936f730958eab484e730b3148f07733c052000a4100c11444311122225671532539900106842a678494b1a72973956ab8b5a386973b87925c16a315c4960290005208061210060cab662dd0888942394319998010258caa1d60e0db189b3a9254c6294533a2cc59253bcdcac3b4b014800290403090803066050e45084895ddcc98d2a8020159ca59ee521e4a8a9068dd6daac50e6154d062db1706c4e2a5888080012a4100344a94000190400190800190080142928808180a400148201809400142a9284ee232226666ca28a444a400614e956cf022870e262571254eac8d74b853093790c72d4b192cf4444040c24400c111111233244437574469699300105282556ca44178341496b28c37ab8926a7a659871aba8b6c3982202060290005208060ca0c4001124474aaa88f1228862c625000a04c833934e8e48aad4977826f30d34c270f90e47357874ad712c332888a221910ab3ab398008149a91954a3db10da2451e2dbc4bac34d64bc55dd238b29c7014800290403044ccce05611108889a6c669520008105c5a9d0e98ca5589165605d32ed865629e1b1ee8a0f225d668904001908001900801326a7585600000c74428aaee93242671130248b8ed606f6120a7698d42a4d4876a43934ce832ce54e92d4848040089133322244444572513cac6998b3b7111002068358654c43792944c797b5a68317bac5a86b199a267ab128aa1482006c810129152800032080032100032040028520a4001482018484018094001092025524445092ee6f4222266cb2c8890e0040e626a2f18c433864e832d0b49798b74d093092caf46c57158b748052000a4100c11343397765662222a348398540020518911857a632876268c49a751bb95364caa6bc942937a1749a0290005208061210060ca9542c9aba2088cb2119c1a3300300bc108dbe19c0b49521d4ab42392c155e23cad43d9e65b2cd4e120800321000320400265d556cc8444469e948e6659259148e00102095c6a5b16ce846608de272d66e1dab0b1dad208d329f10da98540801a250910ca044445555d2326accdd249949000c1a160996c4514e86464b24dae9e2e8b1a51de29ad5cf1269eea85816a4444aa12425553b834511110030827962cba45a7a9545187623cb967b9489328c7986a73169e24100064200064020058200118100118080122100052100112080124a412105024c99094c6a59d124e08488a26519944010055c61ef30ad2565a895acea1d31608df286720ede5aacd96ea2a80908050908270c40018840268808260a40014820184840188220620420ec44570a668934f74c4a88d8a65056706f0320ad56210cf2a6e02b92e0c33571c062000c42013052000a4100c24200c2968251a33334835992222006787411900c342351923271649a585b4ac8675ab674b185ac6992241000680800240800622000220800221000221000541003940803a4a09080212828800029000026000024800025000024400024200031000429000828800829000520806121006025000424803fc8a20009210000a100089200091100009100088a000909000089000888800888400864000061000062000054000798122000121000188002148004148002904030c60c48854d5111195da0004208d499eae56918a5161ce1866aed8c69d66244ede721d08ea380c40010a200f0a400f0a400148201848401862e6e22244448ca906947400e142d12ad9626f2424a546b48d73128716cea91274b6d0e968324003 []
private def s1 : State := ⟨[2113,1792,6176,224,31],(readVec13 [0x88444122051018484222109082840c1420910448213201820c086023009500a10504281140498048824212089024482221108882,0x11086403101840c106042a01480a205082601280920488243480a205042811404a0150065012409084822409202900c602281110,0x124091048424112048a0448222110886042821210888422901440a10504281128092048824211808a0448222]),(selectMasks 0x1ecfdc73fffdfe7f8bd0 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1792,6176,224,31],(readVec13 [0x820b201880c106043011804c015402901420a0850228094029804a02441210904481240512088844222091028504242111084841,0x910486901440a085022809402a00ca0248121090448124052018c04502221108882440a20309084442121050818284122089042,0x21410908444211480a205082821408940490244121090446022811208884421900c406103041810a805202881420a084c0250124,0x124091048424112048a04482221108882430]),(selectMasks 0x1ecffc73fffdfe7f8ff0 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 9 0 s0 := by
  have h14 : Valid 9 0 s14 := checked (dict := table) (targets := []) dictProof t14 s14 (by decide +kernel) (knownNil 9 0)
  have h13 : Valid 9 0 s13 := checked (dict := table) (targets := [s14]) dictProof t13 s13 (by decide +kernel) (knownCons h14 (knownNil 9 0))
  clear h14
  have h12 : Valid 9 0 s12 := checked (dict := table) (targets := [s13]) dictProof t12 s12 (by decide +kernel) (knownCons h13 (knownNil 9 0))
  clear h13
  have h11 : Valid 9 0 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil 9 0)
  have h10 : Valid 9 0 s10 := checked (dict := table) (targets := [s11]) dictProof t10 s10 (by decide +kernel) (knownCons h11 (knownNil 9 0))
  clear h11
  have h9 : Valid 9 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 9 0))
  clear h10
  have h8 : Valid 9 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 9 0))
  clear h9
  have h7 : Valid 9 0 s7 := checked (dict := table) (targets := []) dictProof t7 s7 (by decide +kernel) (knownNil 9 0)
  have h6 : Valid 9 0 s6 := checked (dict := table) (targets := [s7]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownNil 9 0))
  clear h7
  have h5 : Valid 9 0 s5 := checked (dict := table) (targets := [s6,s8]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownCons h8 (knownNil 9 0)))
  clear h6 h8
  have h4 : Valid 9 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 9 0))
  clear h5
  have h3 : Valid 9 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 9 0)
  have h2 : Valid 9 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 9 0))
  clear h3
  have h1 : Valid 9 0 s1 := checked (dict := table) (targets := [s2,s4]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h4 (knownNil 9 0)))
  clear h2 h4
  have h0 : Valid 9 0 s0 := checked (dict := table) (targets := [s1,s12]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h12 (knownNil 9 0)))
  clear h1 h12
  exact h0
end SupportCertW13_H44H31b

open SupportCertW13_H44H31b in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H31b : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H44H31b.solveLeaf _ initialCheck_H44H31b SupportCertW13_H44H31b.v0 L hsize hlin hL3 hhas
