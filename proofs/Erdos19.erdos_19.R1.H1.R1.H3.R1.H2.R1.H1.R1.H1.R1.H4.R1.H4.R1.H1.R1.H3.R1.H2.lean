import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2` (`n = 13`, 1x5 + >=3x4-hit tri68).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H132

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

end E19MaskW13_H44H132

namespace SupportCertW13_H44H132
open E19MaskW13_H44H132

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 802 then 38 else if m == 1348 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 802 || a == 1348 || decide (rank a < rank 1348)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 802) (hne : a ≠ 1348) :
    rank a < rank 1348 := by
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
  (s.fixed == [1348, 802, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1348) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 4 a != 0 || a == 31 || a == 225 || a == 802 || a == 1348 ||
        (strip 3 a != 0 && ((a &&& 31) == 0 || (a &&& 225) == 0 || (a &&& 802) == 0 || (a &&& 3) != 0)) ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 802 a) || !(compatible 1348 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 802 p) || !(compatible 1348 p) || edges.testBit p))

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
      Disjoint (b₂ ∩ b₃) b₄) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, b₄, hb₄L, hb₁5, hb₂4, hb₃4, hb₄4,
    hb23, hb24, hb34, hother4, hhit5, hall4hit, hno_sh0, htri⟩ := hhas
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
  obtain ⟨u2, hu2⟩ := hhit5 b₂ hb₂L hb₂4
  obtain ⟨u3, hu3⟩ := hhit5 b₃ hb₃L hb₃4
  obtain ⟨u4, hu4⟩ := hhit5 b₄ hb₄L hb₄4
  obtain ⟨w23, hw23⟩ := hall4hit b₂ hb₂L b₃ hb₃L hb₂4 hb₃4
  obtain ⟨w24, hw24⟩ := hall4hit b₂ hb₂L b₄ hb₄L hb₂4 hb₄4
  obtain ⟨w34, hw34⟩ := hall4hit b₃ hb₃L b₄ hb₄L hb₃4 hb₄4
  have hu2_1 : u2 ∈ b₁ := (mem_inter.mp hu2).1; have hu2_2 : u2 ∈ b₂ := (mem_inter.mp hu2).2
  have hu3_1 : u3 ∈ b₁ := (mem_inter.mp hu3).1; have hu3_3 : u3 ∈ b₃ := (mem_inter.mp hu3).2
  have hu4_1 : u4 ∈ b₁ := (mem_inter.mp hu4).1; have hu4_4 : u4 ∈ b₄ := (mem_inter.mp hu4).2
  have hw23_2 : w23 ∈ b₂ := (mem_inter.mp hw23).1; have hw23_3 : w23 ∈ b₃ := (mem_inter.mp hw23).2
  have hw24_2 : w24 ∈ b₂ := (mem_inter.mp hw24).1; have hw24_4 : w24 ∈ b₄ := (mem_inter.mp hw24).2
  have hw34_3 : w34 ∈ b₃ := (mem_inter.mp hw34).1; have hw34_4 : w34 ∈ b₄ := (mem_inter.mp hw34).2
  have hw23_n1 : w23 ∉ b₁ := fun h => disjoint_left.mp (hno_sh0 b₂ hb₂L b₃ hb₃L hb23 hb₂4 hb₃4) h hw23
  have hw24_n1 : w24 ∉ b₁ := fun h => disjoint_left.mp (hno_sh0 b₂ hb₂L b₄ hb₄L hb24 hb₂4 hb₄4) h hw24
  have hw34_n1 : w34 ∉ b₁ := fun h => disjoint_left.mp (hno_sh0 b₃ hb₃L b₄ hb₄L hb34 hb₃4 hb₄4) h hw34
  have hu23 : u2 ≠ u3 := fun h => disjoint_left.mp (hno_sh0 b₂ hb₂L b₃ hb₃L hb23 hb₂4 hb₃4) hu2_1 (mem_inter.mpr ⟨hu2_2, h ▸ hu3_3⟩)
  have hu24 : u2 ≠ u4 := fun h => disjoint_left.mp (hno_sh0 b₂ hb₂L b₄ hb₄L hb24 hb₂4 hb₄4) hu2_1 (mem_inter.mpr ⟨hu2_2, h ▸ hu4_4⟩)
  have hu34 : u3 ≠ u4 := fun h => disjoint_left.mp (hno_sh0 b₃ hb₃L b₄ hb₄L hb34 hb₃4 hb₄4) hu3_1 (mem_inter.mpr ⟨hu3_3, h ▸ hu4_4⟩)
  have hw23_24 : w23 ≠ w24 := fun h => disjoint_left.mp htri hw23 (h ▸ hw24_4)
  have hw23_34 : w23 ≠ w34 := fun h => disjoint_left.mp htri hw23 (h ▸ hw34_4)
  have hw24_34 : w24 ≠ w34 := fun h => disjoint_left.mp htri (mem_inter.mpr ⟨hw24_2, h ▸ hw34_3⟩) hw24_4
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
  have hb23_eq := hinter1 hb₂L hb₃L hb23 hw23_2 hw23_3
  have hb24_eq := hinter1 hb₂L hb₄L hb24 hw24_2 hw24_4
  have hb34_eq := hinter1 hb₃L hb₄L hb34 hw34_3 hw34_4
  let partOf : Fin 13 → Fin 11 := fun x =>
    if x = u2 then 0 else if x = u3 then 1 else if x = u4 then 2
    else if x ∈ b₁ then 3 else if x = w23 then 4 else if x = w24 then 5
    else if x = w34 then 6 else if x ∈ b₂ then 7 else if x ∈ b₃ then 8
    else if x ∈ b₄ then 9 else 10
  let S : Fin 11 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 11 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩} | 1 => {⟨1, by decide⟩} | 2 => {⟨2, by decide⟩}
    | 3 => univ.filter (fun j : Fin 13 => 3 ≤ j.val ∧ j.val < 5)
    | 4 => {⟨5, by decide⟩} | 5 => {⟨6, by decide⟩} | 6 => {⟨8, by decide⟩}
    | 7 => {⟨7, by decide⟩} | 8 => {⟨9, by decide⟩} | 9 => {⟨10, by decide⟩}
    | _ => univ.filter (fun j : Fin 13 => 11 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint S := by
    intro i _ j _ hne; refine disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint T := by
    intro i _ j _ hne; fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | decide
  have hS_cov : univ.biUnion S = univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact ⟨partOf x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hne_if : ∀ {p : Prop} [Decidable p] {a b c : Fin 11}, ¬(a = c) → ¬(b = c) → ¬((if p then a else b) = c) := by
    intro p _ a b c ha hb; split <;> assumption
  have hS0 : S 0 = {u2} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1]; exact iff_of_true rfl h1
    · rw [if_neg h1]; refine iff_of_false ?_ h1; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS1 : S 1 = {u3} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1, h1]; exact iff_of_false (by decide) hu23
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2]; exact iff_of_true rfl h2
      · rw [if_neg h2]; refine iff_of_false ?_ h2; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS2 : S 2 = {u4} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1, h1]; exact iff_of_false (by decide) hu24
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2, h2]; exact iff_of_false (by decide) hu34
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3]; exact iff_of_true rfl h3
        · rw [if_neg h3]; refine iff_of_false ?_ h3; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = b₁ \ {u2, u3, u4} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1]; exact iff_of_false (by decide) (by simp [h1])
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2]; exact iff_of_false (by decide) (by simp [h2])
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3]; exact iff_of_false (by decide) (by simp [h3])
        · rw [if_neg h3]; by_cases h4 : x ∈ b₁
          · rw [if_pos h4]; exact iff_of_true rfl ⟨h4, by simp [h1, h2, h3]⟩
          · rw [if_neg h4]; refine iff_of_false ?_ (by simp [h4]); (repeat (apply hne_if; rotate_left)) <;> decide
  have hS4 : S 4 = {w23} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1, h1]; exact iff_of_false (by decide) (fun h => hw23_n1 (h ▸ hu2_1))
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2, h2]; exact iff_of_false (by decide) (fun h => hw23_n1 (h ▸ hu3_1))
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3, h3]; exact iff_of_false (by decide) (fun h => hw23_n1 (h ▸ hu4_1))
        · rw [if_neg h3]; by_cases h4 : x ∈ b₁
          · rw [if_pos h4]; exact iff_of_false (by decide) (fun h => hw23_n1 (h ▸ h4))
          · rw [if_neg h4]; by_cases h5 : x = w23
            · rw [if_pos h5]; exact iff_of_true rfl h5
            · rw [if_neg h5]; refine iff_of_false ?_ h5; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS5 : S 5 = {w24} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1, h1]; exact iff_of_false (by decide) (fun h => hw24_n1 (h ▸ hu2_1))
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2, h2]; exact iff_of_false (by decide) (fun h => hw24_n1 (h ▸ hu3_1))
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3, h3]; exact iff_of_false (by decide) (fun h => hw24_n1 (h ▸ hu4_1))
        · rw [if_neg h3]; by_cases h4 : x ∈ b₁
          · rw [if_pos h4]; exact iff_of_false (by decide) (fun h => hw24_n1 (h ▸ h4))
          · rw [if_neg h4]; by_cases h5 : x = w23
            · rw [if_pos h5, h5]; exact iff_of_false (by decide) hw23_24
            · rw [if_neg h5]; by_cases h6 : x = w24
              · rw [if_pos h6]; exact iff_of_true rfl h6
              · rw [if_neg h6]; refine iff_of_false ?_ h6; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS6 : S 6 = {w34} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1, h1]; exact iff_of_false (by decide) (fun h => hw34_n1 (h ▸ hu2_1))
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2, h2]; exact iff_of_false (by decide) (fun h => hw34_n1 (h ▸ hu3_1))
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3, h3]; exact iff_of_false (by decide) (fun h => hw34_n1 (h ▸ hu4_1))
        · rw [if_neg h3]; by_cases h4 : x ∈ b₁
          · rw [if_pos h4]; exact iff_of_false (by decide) (fun h => hw34_n1 (h ▸ h4))
          · rw [if_neg h4]; by_cases h5 : x = w23
            · rw [if_pos h5, h5]; exact iff_of_false (by decide) hw23_34
            · rw [if_neg h5]; by_cases h6 : x = w24
              · rw [if_pos h6, h6]; exact iff_of_false (by decide) hw24_34
              · rw [if_neg h6]; by_cases h7 : x = w34
                · rw [if_pos h7]; exact iff_of_true rfl h7
                · rw [if_neg h7]; refine iff_of_false ?_ h7; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS7 : S 7 = b₂ \ {u2, w23, w24} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1]; exact iff_of_false (by decide) (by simp [h1])
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2, h2]; refine iff_of_false (by decide) ?_
        rintro ⟨hx2, _⟩; have : u3 ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨hu3_1, hx2⟩; rw [hb12, mem_singleton] at this; exact hu23 this.symm
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3, h3]; refine iff_of_false (by decide) ?_
          rintro ⟨hx2, _⟩; have : u4 ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨hu4_1, hx2⟩; rw [hb12, mem_singleton] at this; exact hu24 this.symm
        · rw [if_neg h3]; by_cases h4 : x ∈ b₁
          · rw [if_pos h4]; refine iff_of_false (by decide) ?_
            rintro ⟨hx2, _⟩; have : x ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨h4, hx2⟩; rw [hb12, mem_singleton] at this; exact h1 this
          · rw [if_neg h4]; by_cases h5 : x = w23
            · rw [if_pos h5]; exact iff_of_false (by decide) (by simp [h5])
            · rw [if_neg h5]; by_cases h6 : x = w24
              · rw [if_pos h6]; exact iff_of_false (by decide) (by simp [h6])
              · rw [if_neg h6]; by_cases h7 : x = w34
                · rw [if_pos h7, h7]; refine iff_of_false (by decide) ?_
                  rintro ⟨hx2, _⟩; exact disjoint_left.mp htri (mem_inter.mpr ⟨hx2, hw34_3⟩) hw34_4
                · rw [if_neg h7]; by_cases h8 : x ∈ b₂
                  · rw [if_pos h8]; exact iff_of_true rfl ⟨h8, by simp [h1, h5, h6]⟩
                  · rw [if_neg h8]; refine iff_of_false ?_ (by simp [h8]); (repeat (apply hne_if; rotate_left)) <;> decide
  have hS8 : S 8 = b₃ \ {u3, w23, w34} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1, h1]; refine iff_of_false (by decide) ?_
      rintro ⟨hx3, _⟩; have : u2 ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨hu2_1, hx3⟩; rw [hb13, mem_singleton] at this; exact hu23 this
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2]; exact iff_of_false (by decide) (by simp [h2])
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3, h3]; refine iff_of_false (by decide) ?_
          rintro ⟨hx3, _⟩; have : u4 ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨hu4_1, hx3⟩; rw [hb13, mem_singleton] at this; exact hu34 this.symm
        · rw [if_neg h3]; by_cases h4 : x ∈ b₁
          · rw [if_pos h4]; refine iff_of_false (by decide) ?_
            rintro ⟨hx3, _⟩; have : x ∈ b₁ ∩ b₃ := mem_inter.mpr ⟨h4, hx3⟩; rw [hb13, mem_singleton] at this; exact h2 this
          · rw [if_neg h4]; by_cases h5 : x = w23
            · rw [if_pos h5]; exact iff_of_false (by decide) (by simp [h5])
            · rw [if_neg h5]; by_cases h6 : x = w24
              · rw [if_pos h6, h6]; refine iff_of_false (by decide) ?_
                rintro ⟨hx3, _⟩; exact disjoint_left.mp htri (mem_inter.mpr ⟨hw24_2, hx3⟩) hw24_4
              · rw [if_neg h6]; by_cases h7 : x = w34
                · rw [if_pos h7]; exact iff_of_false (by decide) (by simp [h7])
                · rw [if_neg h7]; by_cases h8 : x ∈ b₂
                  · rw [if_pos h8]; refine iff_of_false (by decide) ?_
                    rintro ⟨hx3, _⟩; have : x ∈ b₂ ∩ b₃ := mem_inter.mpr ⟨h8, hx3⟩; rw [hb23_eq, mem_singleton] at this; exact h5 this
                  · rw [if_neg h8]; by_cases h9 : x ∈ b₃
                    · rw [if_pos h9]; exact iff_of_true rfl ⟨h9, by simp [h2, h5, h7]⟩
                    · rw [if_neg h9]; refine iff_of_false ?_ (by simp [h9]); (repeat (apply hne_if; rotate_left)) <;> decide
  have hS9 : S 9 = b₄ \ {u4, w24, w34} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    by_cases h1 : x = u2
    · rw [if_pos h1, h1]; refine iff_of_false (by decide) ?_
      rintro ⟨hx4, _⟩; have : u2 ∈ b₁ ∩ b₄ := mem_inter.mpr ⟨hu2_1, hx4⟩; rw [hb14, mem_singleton] at this; exact hu24 this
    · rw [if_neg h1]; by_cases h2 : x = u3
      · rw [if_pos h2, h2]; refine iff_of_false (by decide) ?_
        rintro ⟨hx4, _⟩; have : u3 ∈ b₁ ∩ b₄ := mem_inter.mpr ⟨hu3_1, hx4⟩; rw [hb14, mem_singleton] at this; exact hu34 this
      · rw [if_neg h2]; by_cases h3 : x = u4
        · rw [if_pos h3]; exact iff_of_false (by decide) (by simp [h3])
        · rw [if_neg h3]; by_cases h4 : x ∈ b₁
          · rw [if_pos h4]; refine iff_of_false (by decide) ?_
            rintro ⟨hx4, _⟩; have : x ∈ b₁ ∩ b₄ := mem_inter.mpr ⟨h4, hx4⟩; rw [hb14, mem_singleton] at this; exact h3 this
          · rw [if_neg h4]; by_cases h5 : x = w23
            · rw [if_pos h5, h5]; refine iff_of_false (by decide) ?_
              rintro ⟨hx4, _⟩; exact disjoint_left.mp htri hw23 hx4
            · rw [if_neg h5]; by_cases h6 : x = w24
              · rw [if_pos h6]; exact iff_of_false (by decide) (by simp [h6])
              · rw [if_neg h6]; by_cases h7 : x = w34
                · rw [if_pos h7]; exact iff_of_false (by decide) (by simp [h7])
                · rw [if_neg h7]; by_cases h8 : x ∈ b₂
                  · rw [if_pos h8]; refine iff_of_false (by decide) ?_
                    rintro ⟨hx4, _⟩; have : x ∈ b₂ ∩ b₄ := mem_inter.mpr ⟨h8, hx4⟩; rw [hb24_eq, mem_singleton] at this; exact h6 this
                  · rw [if_neg h8]; by_cases h9 : x ∈ b₃
                    · rw [if_pos h9]; refine iff_of_false (by decide) ?_
                      rintro ⟨hx4, _⟩; have : x ∈ b₃ ∩ b₄ := mem_inter.mpr ⟨h9, hx4⟩; rw [hb34_eq, mem_singleton] at this; exact h7 this
                    · rw [if_neg h9]; by_cases h10 : x ∈ b₄
                      · rw [if_pos h10]; exact iff_of_true rfl ⟨h10, by simp [h3, h6, h7]⟩
                      · rw [if_neg h10]; exact iff_of_false (by decide) (by simp [h10])
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 1 := by rw [hS1, card_singleton]
  have hc2 : (S 2).card = 1 := by rw [hS2, card_singleton]
  have hc3 : (S 3).card = 2 := by
    rw [hS3, card_sdiff_of_subset (insert_subset hu2_1 (insert_subset hu3_1 (singleton_subset_iff.mpr hu4_1))),
      hb₁5, card_insert_of_notMem (by simp [hu23, hu24]), card_pair hu34]
  have hc4 : (S 4).card = 1 := by rw [hS4, card_singleton]
  have hc5 : (S 5).card = 1 := by rw [hS5, card_singleton]
  have hc6 : (S 6).card = 1 := by rw [hS6, card_singleton]
  have hc7 : (S 7).card = 1 := by
    have h1 : u2 ≠ w23 := fun h => hw23_n1 (h ▸ hu2_1)
    have h2 : u2 ≠ w24 := fun h => hw24_n1 (h ▸ hu2_1)
    rw [hS7, card_sdiff_of_subset (insert_subset hu2_2 (insert_subset hw23_2 (singleton_subset_iff.mpr hw24_2))),
      hb₂4, card_insert_of_notMem (by simp [h1, h2]), card_pair hw23_24]
  have hc8 : (S 8).card = 1 := by
    have h1 : u3 ≠ w23 := fun h => hw23_n1 (h ▸ hu3_1)
    have h2 : u3 ≠ w34 := fun h => hw34_n1 (h ▸ hu3_1)
    rw [hS8, card_sdiff_of_subset (insert_subset hu3_3 (insert_subset hw23_3 (singleton_subset_iff.mpr hw34_3))),
      hb₃4, card_insert_of_notMem (by simp [h1, h2]), card_pair hw23_34]
  have hc9 : (S 9).card = 1 := by
    have h1 : u4 ≠ w24 := fun h => hw24_n1 (h ▸ hu4_1)
    have h2 : u4 ≠ w34 := fun h => hw34_n1 (h ▸ hu4_1)
    rw [hS9, card_sdiff_of_subset (insert_subset hu4_4 (insert_subset hw24_4 (singleton_subset_iff.mpr hw34_4))),
      hb₄4, card_insert_of_notMem (by simp [h1, h2]), card_pair hw24_34]
  have hc10 : (S 10).card = 2 := by
    have hsum : ∑ i : Fin 11, (S i).card = 13 := by
      rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    have h11 : ∑ i : Fin 11, (S i).card =
        (S 0).card + ((S 1).card + ((S 2).card + ((S 3).card + ((S 4).card +
        ((S 5).card + ((S 6).card + ((S 7).card + ((S 8).card + ((S 9).card + (S 10).card))))))))) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_one]; rfl
    omega
  have hcard : ∀ i : Fin 11, (S i).card = (T i).card := by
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
    · exact hc9.trans (by decide)
    · exact hc10.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb1_S : b₁ = S 0 ∪ S 1 ∪ S 2 ∪ S 3 := by
    rw [hS0, hS1, hS2, hS3]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u2; exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : x = u3; exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : x = u4; exact Or.inl (Or.inr h3)
      exact Or.inr ⟨hx, by simp [h1, h2, h3]⟩
    · rintro (((rfl | rfl) | rfl) | ⟨hx, _⟩); exact hu2_1; exact hu3_1; exact hu4_1; exact hx
  have hb2_S : b₂ = S 0 ∪ S 4 ∪ S 5 ∪ S 7 := by
    rw [hS0, hS4, hS5, hS7]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u2; exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : x = w23; exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : x = w24; exact Or.inl (Or.inr h3)
      exact Or.inr ⟨hx, by simp [h1, h2, h3]⟩
    · rintro (((rfl | rfl) | rfl) | ⟨hx, _⟩); exact hu2_2; exact hw23_2; exact hw24_2; exact hx
  have hb3_S : b₃ = S 1 ∪ S 4 ∪ S 6 ∪ S 8 := by
    rw [hS1, hS4, hS6, hS8]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u3; exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : x = w23; exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : x = w34; exact Or.inl (Or.inr h3)
      exact Or.inr ⟨hx, by simp [h1, h2, h3]⟩
    · rintro (((rfl | rfl) | rfl) | ⟨hx, _⟩); exact hu3_3; exact hw23_3; exact hw34_3; exact hx
  have hb4_S : b₄ = S 2 ∪ S 5 ∪ S 6 ∪ S 9 := by
    rw [hS2, hS5, hS6, hS9]; ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_insert]
    constructor
    · intro hx; by_cases h1 : x = u4; exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : x = w24; exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : x = w34; exact Or.inl (Or.inr h3)
      exact Or.inr ⟨hx, by simp [h1, h2, h3]⟩
    · rintro (((rfl | rfl) | rfl) | ⟨hx, _⟩); exact hu4_4; exact hw24_4; exact hw34_4; exact hx
  have hf0 : label g b₁ = 31 := by
    change encode (b₁.map g.toEmbedding) = 31
    rw [hb1_S, map_union, map_union, map_union, hg 0, hg 1, hg 2, hg 3]; decide
  have hf1 : label g b₂ = 225 := by
    change encode (b₂.map g.toEmbedding) = 225
    rw [hb2_S, map_union, map_union, map_union, hg 0, hg 4, hg 5, hg 7]; decide
  have hf2 : label g b₃ = 802 := by
    change encode (b₃.map g.toEmbedding) = 802
    rw [hb3_S, map_union, map_union, map_union, hg 1, hg 4, hg 6, hg 8]; decide
  have hf3 : label g b₄ = 1348 := by
    change encode (b₄.map g.toEmbedding) = 1348
    rw [hb4_S, map_union, map_union, map_union, hg 2, hg 5, hg 6, hg 9]; decide

  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 802 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨802, mem_image.mpr ⟨b₃, mem_filter.mpr ⟨hb₃L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 1348 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨1348, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf3⟩, rfl⟩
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
  have hm3 : 1348 ∈ big := by
    have hr : rank 1348 ∈ big.image rank := by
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
        · by_cases h3 : a = 1348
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
        · by_cases h3 : a = 1348
          · exact Or.inl (by rw [hfix]; simp [h3])
          · refine Or.inr ?_
            obtain ⟨ha_lt, ha3, _⟩ := hbig_bnd a ha
            obtain ⟨ha4, ha_hits⟩ := hother_big a ha h0 h1 h2
            have hc0 : compatible 31 a = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 225 a = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 802 a = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 1348 a = true := M.bb _ hm3 _ ha (Ne.symm h3)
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
    have hc3 : compatible 1348 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 802 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 1348 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H44H132

namespace SupportCertW13_H44H132
open SupportCertW13_H44H132.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcab8967543210cab8967543210cb9a875643120cb9a875643120cab9867542310cab9867542310c9ba857641320ca9b865742130cba8967542310cba8967542310c9ab856731240c9ab856714230c9ba857631420ca9b865724130bca9876534210bca9876534210cba7698534201cba7698534201bca7698543201bca7698543201bca9876543210bca9876543210cba7698543201cba7698543201cba9876534210cba9876534210a6c957b840213a6c957b840213a8b759c6312046ac7b95804231a8b759c6412036ac7b95840231,0xbc795a6834012bc795a6834012bc7a695834021bc975a8634102bc7a695843021bc975a8643102bc975a8634102bc7a695834021bc975a8643102bc7a695843021bca7698534201bca7698534201cb975a8643102cb7a695843021bc9a875634120bc9a875634120cb9a875634120cb9a875634120bc9a875643120bc9a875643120cab8967542310cab8967542310]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s22 : State := ⟨[2088,1348,802,225,31],(readVec13 [0x900c602221108880c24211108484141420910428184091c00c806083009802a805202841408a014c0244120289044222090a0842,0x1a00c2060830092409104822180a405102841280920320188b005202841410a04500a8032809204842411204]),(selectMasks 0x3fcfe943fef9aa730f80 initialPairs)⟩
private def t22 := readTree 649 0x82401c252490a00110840108a4c000444800444200444100442930040209490480159000108a412011129249414002412002410802195180009090009088009084009082008a52a00804131080ecceaaad4162d332286585363309142cb6eb4b568ed4064068e5180e6d0eb206c04b2001991320c2332a81908ad43a9984b90281334c4a0bd5e23cdc511a5a8a532b52400caac88c90ae044e4064222a472a900932401514c86af2730cf56e6494cf0ac90f508424002422002421002420802210000895c344360a777a117928697b12071844083154c3a296236b95857a0c365ab64538c211001210801210401209001208401148888ca999b24043c4003c9322c20108d829b1cc55b9b2d113a44ab0bd259d10cd329c4108400908200905000904200884000285cd0dd411d10461a484a10c482c2611d6a31659cd69099ce4f1ac196c429e546288410048280048240048210044292a98033657a7580914cc01432958c76b9ba13a9ac11b4257680a28540634070628360258c0191155585d1e4c8dc0c84596ce0d02494101269da6c4a20a8dd92d45aa1315e1a08025444697588275023113108380a4a467b64c92695876278939b49571a475a67e0218cd505591115808c45c8e9d000a0e6e02ee668a1855ed51a69719690559e1f882800482400482100432a52908946559aae21619dcdc0c8512e0dc101d8a6095a827144ea2c5cd6f322d587258af2648083426466554776203214513757006196a405ac9268347182397aba9858b69a580110804c4b80009aa0009a90009a84009a81009a80409b20009b04009b00809b00409a60009c12002410802224009a20809f903365254144566032112479a8335875060c0ba497189a58275679a638a4126b48011080444b80008aa0008a90008a84008a81008a80408b20008b04008b00808b00408a60008a44008c10802224008a20808f909962754114566032152183a7940980166c0c3a45b287b38762b4879a54546878011040210a0021084020cd200023200043040045004023004042a0004460002422002421002420802260004412002410802224004221004794336225444556603219750790334a82404258ab189c8a7c1b638b516578219658010480144a41201112aa151ddea22cd9999880ccd29650884940c4a8218ed68c9d81d9e5452a272e462d5052716d5d250af1e906080116010116008114c00114880114808114480114410114420119266ac8cc8aa68c88e062441128f06078caa16e4ec9235034922930aad04f42a4d00210804096080086010086008085400085200085080085020085008084c0008488008480808448008442008441008428008f266c448aacc60624e284b006e604cc8a172f1422937154c8eb72eb12b0c8ec2090028948240222527876644498a5505254066266082433130213b1956c7860864570bacb9ca572987c112ab8c7b9445a39a4180404d80204d30004e09001208401112004d10404d10804e0cd1cbdac2b30831330080921c5230b51b814c3064ad89a15ac23a8be542bd1bc9a2c30c02022c01022980022910023042008890022882022884023040d955dd159815ddc880c489065ca0282055d9a724d6e6a20d2d9d2950eb22d45a210a008046008085400088c00048440048420048410044c0008824004821004448008442008441008428008421008f206c4a228eacd0120642e8b5312660f002c4d56f15294b6516692cc38a824ec8fc20900289482402225249241201812924925333548aea46acc20c46c0038e50ec352a61744c8114a43890e7676a319097872a8656c51c219a2230b32a83b1381908aadb819b01232ba44533d894c9543dd244a89cc364a41004c6caaac88084804622e348912af00a960cd24b126f054e726cf50b342f92cfc0119b28ab221a2a01188cbd221104398201cb3cc2b38dd434ad952c0ad33e42bf03304234476c4a0ef0e92064cb4ee89208270438d42136c4a730cea10e366ad074308299ad2b0b33ca203b1381908a41b81d304ab22d25c4933c0dd154abc23d128dcc33c30000d2d86886a16f26444450f2269196420c4c8810b0f4a7632832af4cd2ea06a5754c11826000ca2400ca2080ca2100ca1577b269555a648688851320a43c8197678651b1a01094b2692340642ba7a53942058613000611200611040611080610a5200185080185008183212e688c0009072232a476c94432e248100a70cf0a94764f0b56d4e8610ceac0fc29000c28400c28040c196465565740321123157047850049908365942787262a394463786856e10480604a222ab9bc1d21b1ab2930489108d9a824a42b803c502cd1b3b41bd0c1cb263512392c40824030240ce11495259de5e122180c4a0469e18d42409c170ae5e11a855a69cd2d5aca91b29220412018120a6e88ad08eca0d4cce444720625422ac52068491560e9150a96d933678a2d4f8736b16f2041400cc1200c20900c1914422867567383779363331420650b730414a21b819a859a6c3b09b7a854259b36a2868c130004d22004d20204d12004d10404d10804d8a19a8ac2222b35050b82b401893b4dd44998012a345a48c153d90ac4d31e42ba5d363a460980022910022901022890022882022884022c504ac9133bb92b003a20130209c88aa31dd84513b363d1c4952db2d25e120acbc1ad41450a80022a40022a10022a04022840e089946559100c8465519ea2961c8103032628dc596dce4cad504d19d9d85400085200085080085020085008084c0008488008480808448008442008441008428008421008d206644d028ccaa049006430a370ae0c75248b20d48f371492356e656eae36c99490426008041352b76ec6e9400000008488864ae46664ac54c33719020694f2762c03424ed88a70a534cf6ad8f248f5158ad5c209002898ba5473bb50000005245532482333247219a68731058893a170161247cb63549b75aa298495248b60a21120011108011104010ca4924120051290480444a4970dda65a123280488888000000da84454c52c90a0196c6615e628e5b1ead18d21ea4caddc2f1a85ee6904120181302232d2910ee6044468666b20a488e304a602b70c2ee17528c7192cb9578d24275352ed120244009a40409a24009a20809a21009a92222616a777626044955550413801b475427867200a5c943b3169baa1892c35a79683a8c12200452020451200451040451080454a4922400b22100b22080b1903342665185636803211425879a3c760060b485192a7985ab259413ab4a94767e1c00059120059108059104059099a9432301908a1033841ccabc22b9340d4c22b994ab09b5224a8b360c1002c88402c88202c659d1999554c08c601094c84261966025d610c5e8858edd1d225459255c0600816448016442016441016432aaa8ec822c00462ca648040ad522f030f08c4752e91876ab2d09026e8e830080b22400b22100b19733765411467032150254028398717019a94652b8694a364b7635941867411200551080551040552200212020211200211080211040210a0021084022880002ca199ba83c35088b493da4b08902ba19845b2bd44942b4a5a3506299551e23c3082400a2586a1b212810d110088888da80000da0ee45d4ac50ac296011c8de25586985e0e96611a4f1d6994c2804120051290480444cd42da11dd8099998000004250888aa4b2943b1180cd8d9a9dce439a5125132bbd342303d452a40cf089002a88402a88202a91001090101089001088401088201085001084201145110995559819d54000c845cd254210c59695ade249e8e4a09a61e1269eca059f84120051290480444a4924824030266652b1e18e2c40c8cc04444490095a8618c5e6c2cd42e1caea0d51914a19dcb1269ce5529e50412018122223266c8610d40000d0f24916a3004292d3504ae680d4ce744a6ae82e034c8a70420900c0921229715170875000068693b844a8032c952981a6271a345670a91672b053754182104806048339a424bb385088a1112c82891b59b89284c4a05dd2c235d1bb2ba5d0c36144249bc40824030260956509a21a558998cccce1c1d0448c418e972a2d42421c996529d26aca91d6e122c663048801348081344801344101344201352888904acaca60eeec66206430ec54e609010d72946af34336ac54a91378296522b08244008a40408a24008a20808a21008a900009a734430236311112695b8489312072b4074c6573a948163aa3870c51b78548411200551080551040552200212020211200211080211040210a00210840228a22219aaab30193000118c328a30123c1aabb4dbc95415bd0cc9c3a5ca54c0abf082400a252090088949055c44534a3c8ab939888888a2212a8193354838c022c2422ce11d3cb5ad5c9e1591bc18a5d362ce08240302400269891490219444445d61e4ca10ea04c08564212ded89254d5d2e9ae5d804ab182204880134808134480134410134420135206b2330d08a0eccc848406252a834c4e12f3014b85074c876ae296334f0744f96d08244008a40408a24008a20808a21008a97331779465430666225203122841b6203907668a975a4b1c8594a815b443895ca58411200551080551040552200212020211200211080211040210a002108402288002d2199ba044e08c3490b99348905c219d43a338acbd2312a834a528d82283f098020104a4120051290480444abaac543a5db1011190b3332c208c8ac0190a04b95b2d8c5d0629bd625cc51cbe494629aa33a0ce3d01088009084009082009048009042008890010884010882010850010842011465e65118948408880050daea90a066410a145da0e4ea055d66de1cda159ecd5f041200512d128ca6e204444022232ac00012af15687224e643760d5515384a86a90e6c8ce4aeb902c8b213020900289482402226ecedd6a0f040444408888e280000e259d2c6b1049ac0a6564da9161f21cd915d728d8e14a94260448015442015441015488008480808448008442008441008428008421008a2a66888a2a08eea0642a08432e07508b914cf124d4325046ce8632cb708e8221002220802210802194d768eea2c6b200000004444446e8a666e8cf37935702c82144f7646ed501546eb2c6290338b2b908d84b2a72996827aa4b75c85000000023333284622284587c9ab164910c34a027c3b938567214815b775864586136725ca610480144da1cc5353880888811110424800423b59ab42ce1895c901565b543a184a1b3caaa40bbb421538cd08820088500088420086524924120051290480444a49241201812924924929996ba783578320132310c4b6735019681c4253ba824b703a54a8756b2790782826a58a0115489a591d580c8450d5ea142dc260832684d92961d20e59e2d58558a451e8037455626564903122116894050752909b468735a4193768a4a85239875a67a0444c90d159d4c95600a5172540c6a11e052e1e8c158a589426859c19c4d099ce0045664445186a4777370321120a70968754704c8285361a99283a56b4b6397159a4840848c50d52d51455601a4a82542088e11ed96b210dd86685014dcc4c5e4adda46002121341757b451558039456750922684ab3b8a8931507423592c0602761ba64180101221dab0c2ca52b33a81188b55bc3901484618626449da0ab95cad32e24bc09d33c3006e8aac4cb29406244302b08006ead2c168d2e6b04346f3748a4d30f34aec2aadd249bc49c01891810b58d31c02a9063ca3cc48a5939c3153240ca2bca329bdc208cccd959ca56c444445919812088420419cd9a4e415f2e128965d6d22ab0e4d29c9669e3004322547875663503211641b6790528206098347a1957356a49a7a45982877a11040660a00648800063609132b03b9bb888c1c922ab3c0985c4922045d3a3548c9ad33e3810add515a0c60882031048030440002955c891e8198d984460e486d21904c01d4a16632254d2e99ede6a982c85009e546304120181200002a924c8044442c2af0e736474462e170b0909730284cb4e2cb2794080ed4b2c831420900c09bb0a94965971222211110308665a328120594324a9730495768a741297460c17875a48a10480604a9aab3b089b4ccc9113a223ac0210991890242b258482de52db1e453c3b5d6562ba45b451c91066eccc9088ae60aaaa14cc148440625022eb2ca6860d0a172996534f4296f31958952f64f313004ca0b329432623ac42399a3d35381891288419d4b43b04bddad58b2163dc1e4e21265ae0d2dcc088201085001084201065dded2914a9169c0556222180d040c4958ad6201ce410ae5eb0da6144651aae8d308e5906d9e58412005131330eaf14a00c8b45622346666444c8ac0285686e026052d974138d90f752a8f0cb9186ac3674572f4420900289665c73b74aa10434401111105370005365298b749241a671023a602ba5748c638b954a909571a835c6a410480144a4120111281e55a9a252568010510185999c5dcccc8048d4a3118ddd8ee1082af06d92572a0a72ae71d71ea56e28856559780a69b22233004765608241001a1927356787ab2ba85b16497c483c4c3b35c8b9a9011040210a0021084020ca2222c99b43b808880113c32b0109dd149882a58461be3d3e43128b5464aa4ad5a2c33cc7082400a25209008894674776e6d0f4c310c50222223288732ac084a6521029483361975940caf1745858b0cef2cac8e676f4420b3644522469007770466535103126718c7658501429acba38b4a69537ba9a4a29852948e12200452020448819abb1322c1b3155018910a2a38d29c8034320545493a8dbca55c21c3e3b3d088201085001084201065de12d14a916e4556664da1d040c4b1a8ad641e0c50801502329945ce2ada8d309a9d1a63840f32c6d6f95642444442688a26cc2227146f68090b44c05092ce2c156f8796e912b0796af34346938a35795820900289cc8ca57c68a1011110233302570002582b496c17941387b05b3b6b254a89375264799408632aa519e265ee70c5518000000090d109cd4889cd9e54aa2c50d84152a30ac6a81659cd1704e319eee099d3256c9e6a842800442100422924924120051290480444a49241201812924924924a265621d8919d6c04cc04969cd02e5a060e54f29c82da94512882de451dad9209692180362144559603211543887004724a2056561398aa938675a98797412a657600d89d61511a80c84515a65d8c1c16c1521061cd8a6a1e888ea5aa190a855e00276335855446902316743891004135650485b9287ac127ab9862c476756b87c010d9d5155199c0c85060ca60d408164169ade550d88469a1e519e26a5dc51e822211456855435503197296504223101a0087943a8568365a4c5842b78a16747e00ccc0159c99408888a10658d60850cc840a02612966d85e91d66d96e82dd9e5a8210133115a256a12222840963472083850126b26a8a527399457a034b51671596718005548688e494260e42118ddd65016a404d5069a85a25c8eee18aca1070d4a9d860006443356a69453577770231682079b0a713a9b37c59ab624818215b94784a56185b86018e655955911e1d49c0c858465d1c18225502912cc95a29c688ede30e0a6f16296104000152a6ac6a06c66622230f25430e7024094d21098d2e7648a48af2d66e80b754c28b18029912a3323b31a0190a0a8933c001303554c1aa53c8c9bc52bacc5da44c23d0e666eed333114aa28aaccccc2084a604b4c26d0f22730328c56b4817458f008756f2f15720000054a1a21bd04bab3911114348d29c3d90810ca42045c2b21bd4893dad1b38365649aa48082403024000244d50d00d8d04445a1e4a849cd4482821525a22cc516999cee56d1d832816518e28412018120000ee484ea09288222350d26a26e90260c5490b31032ce54a86ce3440d356a1944af1420900c090466a2458596b0585557777330321a749537b030a8968ab78145c6291294bc236ab42491892122323bc9b1355ac11110aabc2340a819c85902c230c38d14d0ac99632534de621039e24d5be4b0e00026a40026a10026a04026a01026c10026c010269100269010272419908945d5100c8459d48de0d814810292e546ea2a54de12586926a119d09999c531135686284881436045220421677a80689092c1a20b74b35768a5ab8943b5ca351b739810a00210840208caba19cccabd233333100912aa8b841895a1b01422cb9c80566342dd10d3c25d25e2c1248dd3cc082400a25df21a270e41892640c8ccc092000091c86d6ab2c64e1c1c65c31849724e99121ac9559d26ce28951a884120051290480444ce239d1b45b00b1b30000000a1c888a1a93d4e41302cc80b9aa8dc2a315bd1dd3243a145d94d1a0c500850010842010469e6e1945a64049540000049844c9221da9140a98c6ce4e44f02109da915ead5a72a0525e404120051290480444a492412018131115526d66e4a40a26a042444026188c328ca4b134156e815122f8648ac76ead2f18276e35313020900c090009135434037311117879261528312053854608b47146957a3b959476046aa608210480604880bb82039154d90110c3499521c4918b3aa424c540b382129b3ad28b485e0ba84108240302410ddd51525a01959a0888d00c4a88465898301d66171e0e151a8650ee324e92e5e9d6284c72b8e544e3420444022206e086b10f548436cf20a4828c80e631272ed4aa79211613051c244009a404099100096523516034311749228aa563140707311785382496945a68960b102837a2a6694c88d5a186120d0d8114441049a6dea18240c689c70811cd71a2d6ea2522d6dcd5e64042800842100823475964c4ec2e20440222206c0086b112f4a4294d4184884e8d263006acf72e72ad0d53052066642dd293450000000099998a2b088a2d2450cbd93249009e380c91dc9a5d3c2b12ba55c43d32d30b2a465609048014483cc543e3cd31b33330a890a222199aaab8118cdd0328ca31862a9a5e3c14e0c13e5593db24a4565c3d2082400a241e6a1ede698d9998544851110ccd555c08c66294185118c2d54e2f1e0a70609f2ac931966d2a5e70490480144a412011129240d6b36c2298b4e486888ee6eec6cc40643193694e0c052300b5586ec98b16b7934508b30c24b173820900c0999694a78621202210103047712a423195a4383986c06a72b51861286595a78b56821048060482a32a299c6331411133bbba28109ce50810b86149b52cdc25ac4d0e2a6545a1ba49b5c47087538f0d105202444400026c2286eacb9485606d428c404b0f821727512f73410c2e32b12005da9124e32d4331b309c39b8a01908c3a934c5bb090285061d2344e3be2525acd255aa4c80850010842010451511de2699a40e898005d5544c08c628925ac1140de32d32456ada4698a4e2d4b15ce2ea4041200512eeed1144aa04a2a800628462842462e612d148b2ca0f40550af851674f6c22d36697893968277938209002894824022252cce55c43a1390a01a09011081c00882cd301e3b214c28ac3ac5bd80e312399d25b65594c0d9a4d0146d0c30a94eaee822ca702a06422e8440ed50cb215395876ca8512773137096d72f1021400421080411939776cab8580a407880a6530421314b19c89b7076870b6c3a925a21456235453653881209002894bba6a5739ac8103233301111025900025824b679124381b9a043c83c7c27a9356856782a6b895b90a51a810480144cd3dbdb553813333000c1aaaa89122208190cc21bb04a8125e25ade0b4513c5d1be1ae324abd44ce090840111040488a492a000928100928040919482400a2540c0092090089150820242520900c422009115108024252490b4b088c11142a28553d50284b9abdd12a308018943596241cad9bcb2463538cc5b140a61491204025201024440950d19991552dc08c44c5ae1c082251969031a29e5ca8e3161d14a858d2559f89020129008122204a868c2caa12c046226972f2440f00cb50b50d522e6d4f84f682b12c68b6ef8480409094335424617957477270321126570a3360948bc0b9961a588294767a4a3865145b88410cd11185da1541d89c0c845d69e00cd0091952f161a686e4a19eacea5056a19a5e100000752434460661662222281933c87682102a9448bca4317591675a5b76030b25c9a548e12494112c231d19b293b9bb8120aa4338489504c1ad85489dbd3235ba93e461b0aa42e1c3066a448ceaee8a064228c26e0c70e4100132d56b1092b653094a8d252b08ec392ab9a308b2bb4240118ba100c052b4c38863194dad1c5b295b25aa53d1ca3bf004866accca870a80462312210f40af26d6d352c48e4b0e4914b84a29668ecf43b1299a30d429c3428118a3ba5c04b9041d6480c930a2d144b35ae0a32d1adb3f0866848cacceaeece064224826e1472108d520b14d0eb24f304b3690d22a8acf820900c090000a17247502622111168693199724130808a4548a8672b34572a5267035b10ba9548a10480604aa324142aab3223b9381c441d0190890abd43a58482a05cd9c0cb55133dcb1cba21ae34d2c90842010252490840544b999a92ba3a541cb223aaaacb0310b90c25281d9ce2b80485b2531240d6241cd0c5994e0bc9084202a240cd599d194ddd9200c85c8495d204c2258171aa5d2a2692d92168ec5668959f050201542101522068904a22b6e04eeccc064304a94ecce1212a37155069464b4f2b2c276c96330b0428040aa1080a919565724646753447337032112615403a504894b90ca83782695a26ba53b4a9816821c00021900021804021802021500021408021402021300021202021108021104022ca19b112a0a330190a28cb04ab9a1c012305c4d3bc28b95ca9c52a10b53ba082400a26ee1266571014c95410c9100ca00000a4e859f2285522c1a26a95e4d055c88610d98ad625308ec19e68841200550201250081233324e878eb80000000a86aa486e4444729630cb56210b2e04f56ed682cb066942d14832f2ca69074534428040909490480144a4120111292490480604a66668734aa884202212204314030b9531752b466a093a2988a34b78517c452bc174c16a895196155559dda66a911110a04dc408cc98152455205e71af04d81ea228926d6e80d6a09da20412018128888ccaab26a6621130062442c546128c70ce0176b14ed0eb234f488b36f8e24b0420900c0911113437470000042a68259ab39802213154805478639a745620ba119763c76a48210480604ca2ba0b244dc51111110199aa0289bcd38941aad834905b05233c5a0e35444a59bc353cc70824030250d125a9deed5544441a25200c4a5688c40129c65c32de90dae0a1b0d6af11a1261c9a28aa37a90ca672212222100136111438578ca426036a150624543c97b68b0998073bc6817599210840204a332c2208bbaa9912803acc499b40118c99209603481d20bdc84d1445be2d562b43dae35424a082400a26a529deed414c954000010c9cc910a8c661914a05405c11c6adace9a6c8a4d6a2702e5d8e0d32a6841200512a0600490480448a84101212904806211004889999a4a2adc4b3310b38144392010ab8a44b41a1be5a806581253448d5e4b18c2d1d2bcdc8082403025ddd6505a01998054c0c84490d2581dd5a6829a28d06a148e5709ed509e151e841201812d776cd14673120ea50ea2ea0a4224869953760ec131818f15826a8704ed6ec6c4290c2108040933cc5676519102201110350003482770aba42135802574644891c3a89659b18a9739b68c124120051290480444a4993889575532e2044444022220874000a70d6eca462b441094b04f498736c712ed938e48d36216e34020900c09b0b6b949c387122221111305064ca8a42510521357827a367849083a9667a230799c18a00cde519d9955415956d2e91c4840c850860d6ace80601972711a61e8aae49631f1a11deda48421008129a6199aeaeb244088804440d80010d5f01e90a8658805ad1510ca1ce2a56e14c99cee26546484c00084808084420084410084286684822acc611012064324ca830f26e01082d4d314eaf04496aec752b568f420900289aa9878bb7377657092330444261565203125164873a4c08a94b02953b661b97817c94528c7ab59a10480144a4120111289d4aae692e685811104444594894d981e0da8e6105491b0902402d5db24cf2dea297209ecae0668a964298a54732077133666151032112454973668102a900bb9854acb37a67548b6c8a8a10840204ccb2b95da950811008881a8001a33c48455210cad80ada3a259b11bb542b2d19461498c60928100928040911482400a2540c0092090089150820242520900c42200911b346abba5424102222201111143837506c5281a3b0b89c894a597b37469a7926463c10a46909610480604819a4328ab23bba44aa301908a391b9459b055602cc0de54b23e32ca5c3228ad3c4208240302511128a9a194e62654ccc6180c844a5ee58c12819141629d46d9e2cab1e550f1896c5e2842100813288944caaac044aa00262f4488e0643450d2a6169492b7974f38f0c772794f10ec358cf17242090028997798b8b36664500791579533349420132456a860b378ac207941ab91ba2819657418c653b249814020484a41200512d0f0ced2b56640666a28222f0a445288e0642b412c783144d48016f2a9790f6d9368d2350aa49933c20900289b89355c6c4011111000004372222394b856a79145107b25a92624c8a6339c874840a3176a3296199e5e522ed4c808a8850ccde58454511d540c85a8260b0dac66d0021d3162e5d62b14a9268d719ad288421004129298b433a7565ca012222200000015461114a58b9b3776432c02b601392a19a587bc4465a8c85a6cb58714c8ac10480144c5d9b49a6254881111008888821c0001ca2db3d33a29095c58428cd3aa4bd1c1e24b434611dd054950090480144a4120111292482403026199909162965ddddcdc40505a100c844acd5e45a01823032aed24d710aae56694e90916ea484120181288884eeae0f0cc10260642c426b2ca0869721568f4d0304b4f24cb6682f34af820900c0966586969501111000232746701a4120538731695329a584b2018909a5758467c10480604a2a23b28c5d448191930bca381908c49ad954a603853606228b14bb59c2a542435d2c40acaa44c9511040670222ea8ee064234c6d26e2a80e411818ad38969675929749452ed14210804095b66785976a2422933330594450241b41816203603475ca0cba26587a9c7b383695a178c10480144cd962b22b62c4443a0d088813b199bd48118a2b39dc09049ca5d048135d63bd342ce52aa43624c082400a252090088944564ec48958c1332b320022d08b06660a63162e53411006e9792f88caf94b752c4cb94568d46534241abc2522b30343303b81a110190a30aacb5b9a383a358e1c0d2c955cd1cc2dca65445084201026d6ceca8a6604088804440d400d19e9404e90a051480c91f255ae4daa1e59e14e3165c630 []
private def s21 : State := ⟨[1348,802,225,31],(readVec13 [0x82841220850308144091c00c806103041810c02600aa01480a105042811402980488242120289044422111048504242109060828,0x24412088604281480a205082501240640311600a405082821408a01500650124090848224092018c044422111018484222109082,0x6803081820c02490]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t21 := readTree 245 0x242400341400e41200e4140034291040384a48400342400442100444400342930001141000d1100111080111040114a60400350400e60080450080e4304800904200908800688800a88400a88200b04800684800a84200b02800682800a82400ac80008a8001ca4001de690001190001584001681000d81001680201180201550001630001241000e11001210801210401130001621000fc819b112ba0d22ab30190acc459a1bc823012b05523ce0dc5ba54c609565a8b2e260b3ac6088800a88400a88200b04800684800a84200b02800682800a82400aa4001cc08006a0801cc01008a0101dc548004681000d41004680201140204630001241000e11001210801210401130001621000e09001208401211000fc99299219332d088b84da084290b250532b4391d42a49a94b84259bc5563c94c321c20a0800688800888400888200885290007302001a8200728100728040729482800a82400a4641000d11001910801910401a21000d21001520201611000d11001510801510401609000d09001508401605000fca528001d24001d40800720801d20401d20101cc48889ddcd10d50c606420a2840901d65e1d5964d06981850ee56acdd88d16caae58e1892000ea0400390400e90200e90080e5286844caacc064280500a8648ecc2b66e393143274f168f50b330c2aad2f0f0380003308003502001b02003300403300803314555424661160321004739595416150b283a7c93827b94a87a6461a852a9847c10500150480148c82001a22003221003220803442001a42002a40402c22001a22002a21002a20802c12001a12002a10802c0a001f9776a98598a0521880301243c483a07962750b25a194b6169582a4786b3916a5b734588181000d4100398020114020390a4140054120052320800708800908400908200910800704800904200908800688800a88400a88200b04800684800a84200b028007e5502001a2200b50040222080b21432532432a9a11117098641075b64aa9a8273b604553294b0602c54857c23968282281000d11005a8020111040590bb3392a200190820b01b54c3aa143a9b48a891cc3d4d4231bad32144ab9082800a82400a4641000e11001210801210401221000e09001208401211000d11001510801510401609000d09001508401605000fccd534cba2c08192200092b1c2a0d584c5499638a32925ac1bb33e11c0bd4bcb59c1088400888200885000884200885252000e50800e50200e50080e4291080151040150a00150900150840150600150500150480160a4280064240064210063291080191040188a494a00074900074840074820074810074804073132447576232561819096a8104370b3893845c547216a3265a70c1742b25a47a96284248003a42003a41003a40803a402039499a932233a8190882b8219c33a154320b9452b4943b4add4a3d1cc2b4a8a3c121001d20801d20401d20101c850d991154559140c8480c825a51d1429a161cc698a69e0d06daa1306254565e1f870001561001590400e90200e90080e520aa88ccc8a064222b06ea9440cac0808c52f570e527155270a714eb2cf16f038000330800330400330040330080329086254974560321134739850807926a05a1a2536949478a24b6675a4986177a14800554800191080191040190a222132abab42391bbc8190882b84d2342d383228993cd341dc394c59cd644b25950ac50e00010c20010c10010c02010c01010a40010a1000c88400c88200c84800c84200d6510d15999540c8449421c10e95819d6518dc66a124e09e0a5d466a1298a15e04420054410054280054240054210054180054140054120058308d2ac88a4a6aaaee6eee07484064220cae1056d32a834e7302eb4d530c57075896e94c855373028400728100728040719bca794c616500000002333324962224974553ba818510337a024b3b5264a8159679a47218c679765c36429cae180201d4020388d4cd55c45bb9211190abbb5c530c8aaaa2228190b1812bcda0d402c023845cbb65459e0c962b1cb23b0e22d609080068480088420086524a080062528100a094c08006252824003424005421005814003414005412005629442001a12003210803422001a149290400312948100b094a81000c49b19b4ad55abc4580a200912a4021bd0cd231e43a9833cc0910d403ab55ca9dbccb592c6004c2eb0a88ce04266a292ec4080b50c813070e4c335512e26c552952aeb468f8011319ba8d2a2330118ba343c929402b182024d2b8e4dc4dac3d6091e2328d35a410e0003520402c450d089d559925d40c854224052cc9caa51a8e5d5aa045d4e51a191e2f21289a160052001a902016220448a6b2ecd500cc604622a4cf053680d4d01226ae97196862b14ef95295098a92d0c28400d48100b11024335885647365023161a679020938b48704b7152946a2857a9b35a7ca585946821c0006148006281000d410061402061802059882bac1a243b3428118892cb22b0205481b53a1d14bc58891bd2c4cb2c5a3c50a400e0000cc2000d408006c0800cc0100ca4224891991a15d00c84451d5ce1941a48142724d215e86e9a4d1e0caa15ad22ae00610018520006228888456b22acc0c72cc0e20642f0ad4068c4b48c818636f52b130a2756e574d371384f0b2030200c282003214003210803210000a543635408576118792b2a89120c8165408b6497534a623b56913479073a61c438a1c0004548004681000d41004540804540204584004641000d81004540801a21000d09001908401b4819a113338aaca0190c293ac318190334a88358c3d4a64bd0e25c24b9dbd5ca2c0104800684800a84200b02800682800a82400ac5ae2e665dd94d549540049a110904cc08c61254100de72d5e9804b2e98e086ea1591ad69de920e71e80824003424005421005814003414005412005629442001a12003210803422001a188885597a973b302177032133002541a473686805ab50c927b9a3141397246c82b61b68a5c419818100614100190a001908401909919c9293a033a8043488589b809c342a24c152b13c98923ad04a339dd2e3aa0401208006c08022a0400d10800684800c84200cc51111c84555d80e59800c86154580d212841195ca4dadea268a0d9ede532e68a1d6104280054240054210054180054140054120056292d256e22de598599988088c95154440c49ce58951404228131ca1296ce6329eda50dab26296c5e6280502006428006424006421006420494a66cc8e0d2cca4a0426a236cae10106ce8d46b3144962e924f505098f07368b0c28100a094c0800625412001a12002a10802c0a001a0a002a09002b158889974b674c101111103244032900053a62951a48910958768b367b4ac22736bca483719bc0a02c7a4209000d09001508401605000d0500150480158accbd635dba08192200888819480029531c5aa0cc882dbbb19525b641361a453c2149dc0503e44d085000a84800a84200a83000a82800a82400ac54cbc52b5951020aa8091100bc8020c1bd61a94ca042642150b5a91be3b2d49b0e585b05039b4b0a0400c85000c84800c84200c841151199e0d8cdc880c489c564c94181a6e0185526de292ce254e9f212ade11f0502014129214002a12002a10802a0c002a0a002a09002b139688c77792521202221505510690113b84ca325539b187a78c46c01b926a567540982b90ba1a0647a210a001509001508401506001505001504801589db64a24911082aa8901108348089dc3b3a1a95cd09a1262b80e4abc334dc0544d285d0d04324c085000a84800a84200a83000a82800a82400ac555d221e9c19a198004a51150ccc08c4589d81500e6328eee105da965609e44a52d72926cea2584981000c4a824003424005421005814003414005412005629442001a12003210803422001a149482001894925408006269dde255450e2ec0d0188565d081d8ce90140e054aa1b05245a628b0edea99e62d521807566734455012341152654829050748043967182a639a879b5a8573a8676019d8e5560911d804c9045a25815702cc11094a8e05e6e8dc9a6e22995e5161f003328661175440321565144330601402889698abc2752b95a8c7b74a747967a1494cd9119d5d91dc08c45c0dc1490e29656e249a1e904610a95a6d2b2a22a45a000784585911470666260231ab5163786901b7709b25943a8348257bac64426a54c9840850484cdcd49455601a51425412068a1ee1d2a188680d258d145dd88dcb0da4a004048d4c822aa90aae804636ed2b0160742f88a156e6c549124c93906f53032c26b040431a428a3b320118a9290b804418c984cb554c3db2a39ab1240a53a24bbb091291a1d5655900ccc9a040c844dd4ee1220281811649d69ac45ea530aec9b2509b1d62861001a1204b0f08cacad0c04622882ec64c1412ea166b0d528f248b0e6347253114af0214003210803110100115ab6522122777834965982370a74a2418608021365b945632737ab705a69186221000d090019084018c819a442ab3b3a55b5333293d81892c0cb3d998404aa505295d33a0ca10be54da64c40e22c8104800684800a84200b02800682800a82400ac524444b3be5da88192a80888819480213562db28c48823c21cb994e5d3294b529de4085b85061bcd110800684800c84200c64e26616d2e9c4841108408c1589ea990a4d0d1d4f1c562c1908216885d865c606daa18428005424005421005418005414005412005628f16299a5ca88581dc48088416404ee132ad1cb24c4d9cc258a8162c905d5ea602146e568551a6042800642400642100632108ccaeac910aeaac444062446236a514c0f280c0f2f2ca683472b149186f3148f08412001a12002a10802c0a001a0a002a09002b140e9312c4588ca00aa6a0d47794682206248a30b6f80344ad72e5947396d0872c8f1572f056e91338442001a1200321080319033a9a55244b686676482803127611b6833090458404b92a5cb177c52a6b89c49a7588130200189504800684800a84200b02800682800a82400ac5288400382400482100484400342a30001241000e1100121080110a54010082550200189039227487466550060321613655a97124524680c4973b8a1bc49378a72b95cb5a848601dd9d9955100c8544a4d014061901961d0c9a2a6c60ee9e5d2496a5195dd856523734aa8748062119a70156302a75204873568b4a9263798418439594357c088450e10e150d5408650f21408ac405c02a1d9294e2594d2269e85d5adce591f89040038440048420043206644890af0a0aaeaac0642c284b160a4ec952082f31956d14eac3374693074f8cf0c42100241400241080219b9b798868251222211307415a326106873257a4b30a9854b6084921726959568a184221000e090012084010c840a248c3452b05199acc101a14b8a1b4838a5ae02d15b54c590b940d4b3aa9b5bb2e446104800684800a84200b02800682800a82400ac52a6a59da22f040c998044440ca4001095c4f1586e5011a1021cde8ad724aa5db14e0b0eaa0ed4670428005424005421005418005414005412005628e666222ed9885822048088416404d5d09a9208e606e18c298f0325691c5531e41c72ae946dca6082800482400482100432072b0488ca6c6cc86e06248a236ce140e56ac80484f30d42b2c6b5072f90f14900003 []
private def s20 : State := ⟨[2084,1348,802,225,31],(readVec13 [0x8c04442211101848422210908282841220850308143801900c106043009802a805202841410a014c024412109014482221104850,0x6803081820c0249024412088604281480a205082501240640311600a405082821408a0150065012409084822409201]),(selectMasks 0x3fcfe943fffd28730f80 initialPairs)⟩
private def t20 := readTree 591 0x84800625248400342400442100444400342930001141000d1100111040110a4c0100825302001894c800082540a001894a09000c4a4a21000e09001208401211000d0a8c00049040038440048420048410045295004020954080062495c2eeea599b1dc0a208d05720e609896ad9c12af06694d300c51c31668e5c1861180563802415768655440213469837c0573064405a78a92c1b32a781919a26597514b67e00cc459d4a9599100c4910a21c019e4550411a695e70ae26d69e308f2d4db1c6d6082221114355345435587092c85012b6518235186a4730b9793b4a06a36947260b64186241000e1100121080121040110a2221aab308d2ba4994bb0118a00c85c23b28b485345195cab91e3cc55ae56153a3ac4b4710840090820090500090420088400008c96a9590109121e1c6406d06502958ea22ace1cc952459d58ca58af09d41658ca3084100488400382400482100442a41000c4c4281cbdab34b84c3222008a193ae208dc5a1530d4635ba9d604911abc4852483da9b012c80e4ae68cce8aa048a0462ac2e10d300260b2776c724975025530e959492b48b0d00442001c1200241080219494820018944443758815668a06326002314956c02446075aa867b1a39287523815bc9ba67a48197b8e0090cd9e195261a008c5144a164019ce2d01eadc58a91661ca594daaa624e915f804546565787694833302314126321405308a409a85867b9a17b5a2469b7959a7b68400e0a1d99d955119d80c85144e96926241910142605ce8a6eca24de84ae9f19ad60849410802094924928385224667c645982ba032155490098371a2c024b6a13785b9371a94cb6764b8685a48a022580210889515e44d9ac169da48c409d2c9c660d9168c6615152298120b01f0033175678665440312414687a350920649406271598ba5728a939c835b61b67c0d549d19a5618d200c85081602965a4a9e299e0e516845d0e271dacd0544a59df87253746676558645023153128092a601365a0c6792a844a89b194cb8495735a48000894dd1984696020d2008c515aa25c88258070e2d9e0e916e6dd262a8492db0565a1843347466186955062503214473a803b7094652a168b29a1c717892a95bc65a759484000008cc99110c109115da1c6406e90608214d12ce1588dc6a5da8a55f1a6de818d66a2884200784100722244422286c86aa42aab30e122068a0f0571432458d0e8c0b4c68eb374786f6952d6310410802097335846626493045850312471601803b3a7608b267945a858249a9a5a94b5c2a96842084010490910998adcde2120a252d43849033a043159c1ce2e1c520da8148aba5324d3a8acb18c6104200824000044d52d29e810d09dca0864194509e022d85310e6094e9e6d8d6529ed8e9c2a594e3084400344401144101132e00022a80022a40023408006a08022a01022c80023208006c08022c02022c01022980023108006908022901023e40cd0899d469599100c85106622ccc1e4150982a95e6c722dd6b2244b2cdb1591e2104240111292505000904200845460002424002421002420802210b9b00082226546708651793154b5274b2913027a0ca9a865431139865ca868c52364808e2120012108012104010c819a112b0c32a9c4228190a0b843d499d10612d4db0d23e34c65a5b630acd12a3b42108400908200904200865dcd0995559a119000c859c560005ece6942a1ae9610a508ea24e525dad0ae696008410048280048210043200016a6c228d4a0d94670f25568b4264117302c21092ec956a48ec652eed874472a31041400241080211035522618644573384367032171958479506a20bb04aa861957b3b8a76c64b75219a48a224a44514e1519a512d5582150084d0dc681ae6241c6198321708e9491e6b1e8a9ad6cde92485028006271d61eee191d810c9980000014ca0c954c9c6a6da4582b201605f0504d21a9e48a1d3194e8f2ca9224d492a842401112eaa8532f10c0ccc00668ea8aee20624a250c0cb20f2c3752b48f0536f707497894876a851752c249249282800482400482100432a3000121200121100121080121040114a52db44c4333d08393b8209184b389d2a02a4623b5c10dc83a99b8d12d614c318412db46109000908800908400908200885110959d99551e5dd40c850c21cc11455a996c2699cca046124a8a61a62930a85a0884400484200484100482400482100452088acecaa8706ea0624a228652807521740b150d4f372f08c56d18ca48c4f0afc4210024208024140024108022100091634365086b411879205a9812074814b5a8c32763594a6091376b372041a538421040120a001209001208401108004bb112352841d5088c1c90234d098234390ad4459aca5d3b3b02cd390aa0590abc4105000904800904200864001148cc991429a909111e244085e9040ee5ce94df15aa4a12ce181646619202d8d4a28248114222554b0bb5011109200069375a36b198210312606a674a8507594b84c8829745437a9612504200825554e612ed0a081051004880404d95e8d0a156818ef01de06e924b1a520a69d8668a26d9e40821004120aa8ccc8aacee700624a6240e64b6f20cb0f8c30872f30e49433490b4c308f4410802090007162327a0a9a911545930286391404b843a172b5a6287b35091876510b78628220840104880b382201d0944819a144ab1b2dd190a03b210b9644b809d2ac503c4a59caa33c10c02022c0102298002291002290802290102289002288802288202325112158cd96a2656644088084d1d8e4a1108054dc2ec1ee97205a29a516b1a4ab145ea28428011128b46c888b274133200306a28aaa4024f30cf20d480b6c94499624b270336ec716558306658ed3021200889491d5e5cccee56c408cc0444409c010a196290c691cc1a8ed5e6ca5ee961887027218a46a015a6608280048210042206a4ed4c88ae128e6ee06428ca348f00c124c84a8f03276b5946f193070d64a3104393422bbaa33102482c03aa0109b098d4c193904c3b065a2dc9d22d45c8b3d5ae2b52450a05000c4a5048006252508800625288400312925208006252999aa566276432410432401c728741096903a6b56b8635c8124721b34785a5c9a582ba38e1591921951d420dc0c8508541e528125a03289a14de44c592149ecca4de2aa19f8198111a44364306643790215b76a7180216738a20b9548356489302958a9354c26840096959c59d12249008c54d6e501821d5902606ce09e46989ee8e1e8e8525b256000564649681847508333032142713354a9b0a5b04582698b7a1a96b81272687c5c968628ce911985da1d541ca1c0c851525c0cd8211958a5589ee305246e1e4b2a966c6715e20000a9a3b43543065b622222789104736210c2a59a7175984b163a6b38954486852b0c608e12400110b444664ac10cec222f29134ac28033506c61162e745692ae4b6c84f8846b58c11403a2233432aa2a8118a190b29004d235844d3394a9c0bc1ac9d3bcc0b4233c00cecaac822b08b0d00462a64950400f2a300956930cb486ecf077362e54d92afc019912b20cb2ba14c48190abaa1cd183c1020158e44d8bd2b0a3cb454335d2a3400980031208006888030882030864cd5559de59e110c218a000c855326284c0216514912c699e0ae499ee8632da9cead963003384562549677978488650312411a786350902705c2b97846a15269a783b5b3a46ca48c0166e11588911a01dddda258ce80c4a0551d8c0c1d0b2e50aa2971ac646da562b2b08e569d25082101812069334b74ae88cd022cc8cca606248e402d2174334f4b914b06496f864a8d90eeb077331924249210060493d899c409130b3855503440184a29b20d44b9902194052c12a348de55abb0ce3dbca8e1d490908030250cdd154959801a200c490506421cd4c11656dd6a1924a1ca9a4e6a89a1ca9df0484018120aca88b2e48d00e6710c0624c2a287061412857156f34a8ce24ed871364b14d9290841080c090437a65466459066455303124112a9520c08a6957b8397451827534bc78c3b689684130004621000d21004520204611000d110045104045cc99d3aa3c2242b318308812bb81892c248bd1d980ca3033593a42d5cc5bac956565962e5a49084802225209baa45255446971387437763a110312462087a0a81ca56b54c3759c28b3b67919c8524b6c849810900604823b42a2aa3b484c19b38190b120ac988583c2cd4c53d2a43109dbd1314d21ae3242015266680004a92500884644f22d6aa34e872604260f0e854d2b0c250958b1690c0d1514260080412981000c4a8140031294120018949442001c12002410802422001a15180009208007088009084009082008a550040209540800624c94c90c999684445c25ad04214859280d961c8ea1524d4a5c212de2a1e4a6990e086465655440321402538496754075a0126739a8938167b923198468715720cd515d915900c85049418ce5d421802661d298844995d2629c90e25de15d890400384400484200484100442888caceaac444444007028e9040086ce4c2e751782b322a6f174d254a728ad23504421002420802414002410802211112524a2313233878709160b3091a75184a587524390634265963ac27414965282210401221000e090012084011099992bcab5249a122203b841098b42039ab3803a64d5934228892c5cd34dac1ccd32bc5110800704800904200864cd15959d510c08899a1980c850068a18d4e510a9c2455ee32a25ae9d472499e2d505e28b73666a9b44000000144316133278569a204426a362065a138b759c5970b19a87b1a48135994130004621000d21004520204611000d110045104045c80021aa19a330111111aaac38cb53590a82042b144c0ba1d4dabc9de0a56101bdd2349c6084802225e54911d2219888e19999d509dd40c85044229810dd028b2d6dcea125662d9e6e8db166dd6a658a695ba99a1777470111568b563648342201325289716b165007b2083bac954347a96a7b4ac865b384a208ade69e66d00010e1d0ddd54d445850e10c0986e9881c960672826550ea1edb0f1d692e1b22130d6c669850400344400444100432924c080062528140031294120018949422001894a21000c4a4a41000c4a000033354a5b4502222228816907421190583ba32387654bac96a4519b7c3695740bc67390133cab3308910a0d1981a12c031853ba313c8e5d1caa42a4c53e5de090c4ac12d8c10866888aac5006248a0260e68e90c4b450ce336d2f744312b4b0d2f52ce408891a11ab9a292ac0348d032820e4258ac544b9182b2498b13d93993cd39b4940095614ded98891000dd004c9d068241626c9a109b04dee2694de06ae711459eca99e100276586533440213a751348024a3604098162a957925761a8ca58b7964741089d9e1911154020e808c5d588240a45d1cd516f2058ea4c59e2a6f22552a1a2d2104911119dda62225515555400c048d2469401d09e1e1a24c985ea6d89728f2adac4d24e2da380224396551866688840231657528792a60306059a31c7b43984a1c14ab5b1476800094cd19445d10ddd008c514985e6024c40d2e9698ae325d65aa29ee09296e11f882101890400344401844101842a4aa8ef1322c660eccc600482a736d40eb0f340639830548ae492317948d4a478cd71143c04c3c35b59091110888842821c951928d04bb232ab0245b1cbc210b9be23050c45c9bc70800010d90edee80888890451da05640aa0844c19a314a61e52e94d950e71eaf0e9e42dd58e4860081aa0400344801a44101a82101890400344401872222286a87106a2c4122e14640c42d08d4b1368eb478e86a5214912b62af2f0022243c348b2a8491139c3bb430190a2a591bd0363502cd8bc1dce544b89d5b2e145360adcca092484018124444aeeb1333088888870aac0c26503880b6546e08e1366b0c34eb0c986f5652d4b2e3972024200c097334856626530548403125971a01803c766a2679548a4825a99b4635b4b2a967e12100604c41a0b32a91323bba3218189338a9380545312cc29a0b655cc1ba4d5c9d2458cab4209080302510d0a199dd94009c584c0c850116414612a1dee18ec9726288e546f1a865ad9ea210884003484011480811844003444011441011622222888ccb4cb02444440a68812e630d240843608c998d590b2f666b3194f6f374a706f6b2421200889972a7bc7344810111100000472224965318a314062929452b8457863ab7610bc8c560ca77b5a29a129ae8d6cdc9c444c99919a50c888a529d00614de405ac82e881f272ce92152e95a1e607151a6cd628a90494445549ce150118998000000c489110b5ba2c33a180c5955b1d2d8ac939a3429ce0d3a3832c49235500910022908022901022890022888022882022c4002210d10d821c6c88889c654de51ac84296109dc8550ee698d868172181ae50d5a18428011126d0964b36e024400000ce22286c8af1946402d22868592af6042ce4b31152a16f0e95031c212008899a3a874778201222000003711139654326a420139197592b3ba46587c03186b608c7785b192140a001894a09000c4a4a11000c4c53c53cce6259882192008888995012b40e32094585e284bc9bd5c2a312b9a3454a1c4bd1ab3cc008684d22caaf110a2ee6c06428ea950f0984040a1672c3596e5270c36cb308c352b0c42422c2b3432a3088811141a8189421bc893a60580e5345a9cd3e1d4abe5a55922b3cd46131271316b36f42444422222610c08a62f4a42412d692cd6610b48f21894e70af8450947720223a08b52b3294032c111bcbc40109a04a5295a4c0b300639b2d5c4953ac98cd59b98dd3481108006908022901023088006888022882022c522222445a355660669160370143978ab60125845062b9a531b8713a7b9c84bacc478988180205a81000d1100591040590a2221ab2912b38099230a093822d014c044532c9bdcbab0c1d5c9acbc39140800688802c45489cdd9555100008c6521848009ea54d150e9e25ac6459e8e2d1a05699d0424011130c54d2c907240222000006c4446ae292b74820eb2530b56670c8f536ce4163186f8cc79452428140031294120018949422001894a21000c4a4f4d8ab536ef3024444422220c69926c428140aea04f08f52d06a752d89172a70374f7831c012b2b3a8c222212a0118b49bda5031b403a44d415a89b892cbd35de0c3acb23f0866ed52c888aa00e4a0642eb0c6007314884a3358e2c57054cf033771982b2c9000002cb259a21a83d55111113c488599c51083ca253ae5b21c2c89428b5b450a1304b0451208006888030882030640cde91562661d854450980c49ae1c05a8c826c571671e2990a0af1a9d2930dd166e189338a56454a777402526603124011372636a905b80a954b81c86a47295647b26b85861b250ce26e1e0488884444c21b11406e9486824d909d9ce516ac201261d6ac9e28260ca306b9498958c781222111113086b4501ca521a09764326a3945a078049873a57c22308328c01e0598ed55581a8a8c8cc9521008519e46e8d03119425d4a1ea458cae0e522ea4f2d571a40884003484011480811844003444011441011628ccd66a2599a56c1a0511101c48e10cad00dc299a55ab21ed4485e568a2f2055ee48e20a0400344401622a66aaac90c8eca00642a050261276ea8813094d124e2508d432ed522f48ec212008898c352251886b079670222384774034160b1a905c3728c2ba4856b1a794356759ab16958a6921300402094c080062540a001894a09000c4e44d9ca1cc2e00000000911121c8888b53ac1328095d8b63b1249c53da9bcd42a5d25c1d214a398cf1088d1114f356262666aaaad0cee2840c2e522aa96f1616c540f3780f874b4649520b164d324442001a42008a40408c22001a22008a20808b1222244466938111111073660753264291062a04886738cb95a5b738ac9cb519b485a98a10900444c2a2299ac44311314199a4a3ba0310a038a951a5b9c0025a8b4d3b3dad154de448ac8dd3c8159908a6ca2044440222292a000092c9156e6c24e6435608b5129316c6eb284ca6f04cb722a8d2138525c4abc9e3800000091112a48888aa3aa55c1e130981258ad5312de1b44ba2cdbb41c4bbcb214a8500882008850008842008652492494e11335a4ca4400888888000002134922132d39b598a80958234abe2ac13e541a5b21d44d5bc1564ca3b6550882022241599e125515e402488806cc6995680c85451cb065942a124b2258d171e2ecdd2b0e8aadb12a1e68428011130b8534f10f4802222000004ae4486b2d6d4628038e0530698664ae296af512528ecb751124d5302120088974c2a9477b9a0111100000427244236582ba31601c7049735a3325486ab959149656cb87842a99a216266a559e8ea99e04459d6d5dd0e108804c94d028545d68228080f2269ad2e5519e72d1849d9eca2884aaa8f986540466660000004a90444a8eb722c8d2260eb605166f46d6a94e308f12555232b491042cf4421200889755a27899066400334854588503125412760a5b08a79169b5862a48c37a61923b4489b78e15293c2dc5a23808888800000212c12212b9549b4361880cd0255bbd23215ab4c1e2d9643ce1da8c11bdd308480222514a5a9115a400e0444454a0d54c08de6c51c06a499592a81b0e2965f2ca065ae27120edd24854f16ae75477602222200000064b44664ae4912cad882051407348e28c852ed1678a76f3522f164b56a34c212008897385b377ab80111000003272332465929aa41018763b7453442b3685a96b018ca602c7921921aaa5df0db100000000c9110ca548cca589f122ea0595c42d2a80ddaedd4a71520c6485a0e325a90554a25eb06b766c584300000002333327642227657632ab9147510337bc268aa048a78349169b8259c55b41846215a8121000d090011084010ca4a080062524c08006252814003129412001894a11000c4a51080062524a41000c4a492a04003130b0caeb57773340028862404e92090c62f68ad33662a50c0e4b47802d4f366f16d4b100128bb43222c8109a1b14cba8320354022c1c3928cd2c14898d3d22b8d1a3c0044a66ec30c88aa04628e830f244140c8068b2d4e3937136d4f182796b0cb72fc041c3c333b222a8190a0932ac851ca32c02049dc0cd138931c3cd3d1252bda3e04442286a86aa86ab00324950a0656c2442d30d28a074e0e734a8ce0d8e634ce90002ba4babc4422332b330118a2cdb1b0400cc23843d2931d894b8ad1d9d5a1450a5bc302442269468b62a6ab00d22416a0a509226f4d050d2740a8ee86c52f688e386ce30403aaba331c9c2c81b99980a12c0d9892b05032a3e434a39c15595258cc3dacb63453c400447094228b2d00d8cc0462af14d36440a03286c36f194c6a86952b16f2e96b02e90c000054ab21b2185ade5911113c48a13b5b9081d3503894daa40b1c521e4ab1c2e45a49ab480000152846886b413710a44444f1226a6f184204328e80f6ed687952b04b6c350d8d4b26c92441080c0991113957255668b06654600240432177b680a10195c3568c9452837a4378abc2c7aab12ab920e41265ddaad048888444418c216c68ca0481a8d891a968165d2e191ee485f2259e2515e38046486869a957437333951116490321412032184b30a5a657a6a89c7b58c674b29bc5495bc8961242801a1266662cb2489136608888a4b20c0e24d43096a06e60c989592ce25530ab4f1655716e7230cb2821400d09443426686557555670321474185071493280a0062a58979b3751369a962689a7e10a00684822a8ba394b2b2b1b313981892a245b439ac80654d051ba128b40bcc315d4a895c24309442001a1200b21080b422001a149290400312844466490c90caa820c9ce02545e90d814462252a61ad408dad1ecdc815925db30a992287000161286844eaacc92ea0642948052028704af2d426eb2d5112a748c36f114ad0ef030200b0902433588564736502314641a679005938b07b87152946a2a675925ab8394a7a18020584822a32b2c43b4a04198118a0a12994a3038451d4c0d33ace5d3ab12489cdb38c4000002287348710e2c86c432078f0c4c008a34c2b314a92506e52716e8b648f4a700000054ae21b2185ac591113c48a153b5b9081d303894daa40b1c521dcab1c2b249ab44085002c84202c4410d099859561d49459c0c851650165e12cec259718dc8722a6a0dc8699ea0725a08700011520011a04003504011500811904003604011600811884003484011480811b2066852cc22aae806428ceb30ed06060340a2c9452f197452f89716a4294af02120088939cab3b9669ba20122200000136113485737a42802a6013645a4435b98a679c725198c86c7b5199c140a001898787aac684604216605215502180002173b9a61b3658c03a57034c2586b4911978624597cb5ca2947a210900444a3d4bdcd2ac1aac011243a1b18118a0b0ca938405a83ac9c54b25e5954bb36556221d8d470954465d4d34e5bb393b8a8898a22213312a8190e41838a4233052ad04a14db1e3ac4bde51dbd4a592e4d2085002225d565ddea598c98a00cd21516140c856905c8c56a62dc01b00a28e5166c4a2591b1d22ade40424011128e6a659990b10085100000085848e15c6e29501e9808da8daec6a521d48ad066161a5c946648034759956444684554695032141212087a0b367947bbb538a66785a8239496a1582140a001894a09000c4a50880062501a08cac52da4333bbbb931131229818924c0b9386020d5cd605ae49d45b1daa4b4652e452dcbcd0066550ee2c88ab998d390ae2a064348a858b26700cb60808c30f453736e3144c77356d51c0104b5129220db40888813c4990a9bc098633aa483de043154a9cd22b0a432a553143006af6eb08c8ac10948c44526e06248422a85206131578d1934e78a3750a8d6f2f8caf491c023c3b3d5322e0029a814121a088189210b4a95ca00c3642d59bb25ae4ab9c59644dd3be34908893316f10eb4cc0ea60c6c20a7644406428a490ed697213181934a70f4378796aed435378349342120088909a5b69864c54003405355739772032141216457a907b8a28483a6985bc37c42686cac7b16941260400312a05000c4a5048006256aaa31d2d9d3040444440c9100ca00014e5a8a14652a042169d90d9ed27089cdaf262dc6ac240b1e80784477a65559b00033561664451a032148a27096440a75c8612a869bc1c38b9b929b45c2b79412d553e425b4260808888192201940029cb513d28ca54083ad359b45a4e111a35e43bc09c8163cc1108006908022901022640444010cd950550d65e61ca46618ad4a4618284229d0ed499d4d92ea55f0d90200424011129307252eab4220222044406a00690ce275482a48a404b6d86d2f14b6f702c1379144e0c732444dc49b1baa138aba0a2200d18910ca8c05132d81b3a604941bcc0094d265b5362bddbcad198dac4f0a05000c4db4b99564e520808888192201938001955b42993c30a5bd81e25ae1abb4c211654b2c3c50d204a8cf08480222528ed6dd9a48404408880d400d061e4d629048d68118988daea5e15d64602329d8a6da28492492a2c3a5c33c649b333348494a2a21998118ad0bb04aa31bb0025d5a923dc50c5162c965d9409e53cf06920114d45242444420028c2268eacb7464e06c020c450b93096e28d30f5357160e32b11c2528a0bd3d4b323333019cabb9281c14d90c301ab8aa0635db928d24c649b2e3c51a4a40d4908b4676eef354222022406640ae0448b0d56d483068e646f432d8196a2d04af73813713005532c214008890887466645553655999987433702314121b599880306505aba2497376a48927aac643a169010900444c3ac438ca2d80192333332aa1b98118aa10c05b2d33c4dc8651cba10d5b4d2dd6163a0cdbc9132ef7156c20d6c80a2281108466aaa5602652846ec3302150aa198a54f6c96f2c954d930e8b8f5384c53e5ccb919010910189980ab8000ac8aa45338e2a11c3c824dc92358b5592b9abc1d4c2e598536500981000c4a8140031294120018977766b8caa94c50255355001364434122032149875a074026ab85b9c13b98c2a3b8495c1658a46b96a2126e031a5de6b08488884004d8450e166d6908c118841f05970da2696de18e486299e825c2484a21000d09005908405a11000d0d912c2a08d32cb484b9c822a00118ba440cd2112858b865a3dab549c1cc2db3d351e53247085002c84202c4411e159951d815490c0c85d058608cc2c215d6271ea50d88499d65324aaad1e8884003484011480811320c64489130aec0aa6b0e0642ca2c84aee120535694974d06f22306b8d5751929002120088946b656923ab8110222011103600347592b8a427146c052a50c8356789ab93b71683c7c89ab942af19e55d11841091004444095c00095894ee2684a0d06dec294d80e4c971d229966991e18adf294680 []
private def s19 : State := ⟨[2120,2084,1348,802,225,31],(readVec13 [0xa00ca0248121090448124031808884422203090844421210505082140c2050e006403041804c0154028414029804882405120882,0x6803081820c0249024412088604281480a205082500c80622c01480a105042811402]),(selectMasks 0x3fcfc943fef528730f80 initialPairs)⟩
private def t19 := readTree 513 0x248420082524924924924924924924924855104455888a11501de40c69608d90a40c49c5dee4169920eda61732e292589a2b062002644553546602134116778620894065b0a249783952837a91359a6438a578009055e219510084d058a25c941cc211301cea56c5b0ca962da9965c55299e0089600842225457913565877a629130274b0b9183645a319854648062a42c07c00cc5d59e1995100c49450e1e8d8248192ac189c56a26d5ca6a0532116d9a55f023311127a4a4244486091257408386317b19865294073076a95a4b3a625195728010d55111985e15e58c9dc0c852015c1952e692029a08c6965caa4dc6f0b0619466e9a2002437566784408858023143178a6220610a449b68b73599c5a713b8c2596a594682065844514920982d0ade40cae9ae1da240c51de05cc1254a99518f16268951528c610425543466187570723770231546178054b0948a5ba6832751a993a271bc2968b6a988810cd2119dd99d55158940c86122d414dd80519642ac699e0ae49e6a04eeb0ea58a52180000344366964022222579aa8719038621a80c2465b487534b1a91697a532bba750c9534900000044550d58f004ccce61eaa1ca4192cca840e605b231a1d4eca9d168a4ad151e8315906484924a4cd8a55d105158e20a00c85495201e0cc2a52e82de44961ae93059ab3195d05dad218397244a72336209512a65864103104372b0a3796825478517c8a98634ab760dd491199158a140c8548c12018e45226e99e0a69505c6632984e5d6dd611e07255774661a65063430231492853a05603769b69821b54a84a1a9b12485719b4800154cd198594da2008c5509020a559e0c26e2586615e9e8628995e9184edd1e87295374661185003450231432610802a9671c7bb6ab3895479485a824b5c75a4800000888dd5295c94d618648ede94601224a8c482258d5c691d9258f101add501f84924866a888d02cceae64e44e06428a96530066148d6cea130c34b975138e39522d71234b141c2912333aab9ba0190aa301380acb12ab434c1bd0da0c49d5da451a3c3cd3d0872a888cc2ecae4c64e06428a814416ad308c16d04634b2e3346f0b14e756c3190401299a33435284120118aa30dc3ca838845e3d314a52bc953a89db2b24c1d23e004a868cc2d4b20e4e04628ac94f12a10e0366e2d2654eb706534b6d6534c350fc21aaa12330c3ab839938190aa230bc02b04a452dd3411ba8d4c951b8dd9cb43d4c106666cceeaed26b0a210930c0824c24ea0846c74ce00d4eb3895108b525943695073036b1c1c02393dc2c2088889111039834d2518a94839091db526033c522cdb8942b2854bcc322c7076186e76cb14d6222222444407080f26b48305210246a8e8a80f74d3906d14f2cc05912d58b2c25355676788839399111aa64a560412392810a755aba80b00b7463b9c267243ac41546328b7940000251948891502a2950d5e24d19b0a9d4400c49eddf22991644e54e10462a0816da2049250770828aa44acd132f320888006251239208d0a80e84d96b67394e6f7034d4a4756b42cf7240000088a39aa180999c3bc31481d25993883438cddac2a339cba953624a35014ad0c30a80034c80034980034890034882034e00034a10034a01035050cd911154895980c4925d16401ccea108209686e2721eb06c56cca1d45a5e060801a12866ae8cc4ca610aee06248a82402e06c708c154d2e54b130e53756f12d8cb28fc30040d0905358146622753634738a031247195798b506a02bab638947aa148597c246521a69861804068481b208c2bb2a223ba34218189242903d41052c8ba4de341cdd1ab5d14ae1da0bcd34309281801781401642101632924921c2a223308b3abca31110190a4a8904dad18120c85b451be2dc9d45bae3533c3c5d24506aa888cd0b0c44406428ea10412a8648c82d2270b56e7237154cf4e2ed152f40129a2330b2a83138118a1aa0bcd2c04b832dd311cc38d94b8c1bddc5635423e004a908d42ceb00ece04628b082e704406e036eb756d92a714d036d25352d8a8fc512aa1a330c3ab8391b8118aa2a0bd82b403254cd34193a8d4c9c138e145dd4b2410866908ceecceaa0ec4064308b076b2740028ca18e34cf05732557028b4d5252900221a3aab413329b308a9bb818923a048d382342b45040ba9954944a55dd09dce14dac4102802c84202c440cd1561899681dd0a100c496184dc61c14115a2eada151ca58ae92e9ea6f0aa5a088180174210162208682acc4cae0e2eb10062482c94f10e0612a5576d262b6f51470592c5704d34b0440c00bc0a00b21080b19000023325465a60424497a87190a65841a30b493488389725a136157269b27bc5623881248098aaa9a466ddd510d1555560980d06a041255c2ae32a5e6ace2d59098f065f08c9ed987226586080191200012b444a61166663128048ed066205882542f90ea72d48c6b0d56ca12e4cafc30080c890000966a115440857424832910c6a932430c67613b84a952b78a275b751b80187658618020644ab42113b2ab2523a019a30190b2289481d442b9285058e31a3b3cdd0e3c49adc50bc30e00026a80026a10026a01026c80026c10026c02026c01026980026910026901026890026882027a40cd895510515980c8548519e660cc21d41aeaa1649e905e609ecee945a91e049252c89554c3330eea4464aaaab08c064284204eb494b1752120086d18373076cf787168cc38f32c30400c090334765856436477703214512082793b31054c6975a84b786b9ba5a698a64157e1804060480000a20b5346009993ca13acd0b2d993a0201a51144528b44d9a9be5c33d84c30d430c01030240cd491869916622111a540c85085ce2a5cec210242f2a58549ede9b31ad65886d5218888411563364945540240865021384a7b90258860713ab69ba24527b91c632ab6c17958c1c000455000454200454020459000458200458040458020453000452200452020451200451040474819a13b2caab220190a10a1cc5d182c082a62d3935cc63c3593e4b52b20bbc0eaf9771966a0646660a48aa048e00005049432d0f426af612f9546d84d02692a9302b72e5042c9608d14c5d29d6325e5821222000000192b919995128cc35c38a04ab81a0d0b09345a529ad14b3cbc5e4abc161d531110966ccd6a8b322d2608aaa645462668c96042f934f2a5050616ca1760992e3027588f134c858b438ed5024924924eeeeab328d29066082480624660214ac430a874ef216b3916d22749705856c87178344f2d9053033332253bdd3c90189810910422b0cd2194300125631ad09c3cad93adcce0c1d3adc8c50cccd4f70b370724062604244028af734a646c0194b0f0d0296f87248f432b3690464991803c24b4b32a9b08a91cbb81893a2a009d03d953462db0e3cc114c1ad558c3b4c5a343174e910f2d84240420220c60b348d464254d8f662b8860b1284c2f16d0cae8530a8f0c1cb8d9e3b6438842c45550a2182130921645582429e05c4d29cb3d8e33a8cda3c19b10ac70066844d750ca93350f4aaf328cc064308a275366c0e418580d139496e2f70b396cad8482f24354d2b24aa22c3844c3bbb80a1118091b28b64385548532642d9263a98c9dc558c9da2195b4a06f2f6a326c6b6f04111028222e8ea4e4084ca486d020f4258a61814922b974d72c7593512a7973383bba94420a32a8322001c2b4bb3358190a918d204bb835922dd5c531e4cc1d8d45d64a10cac4b10af4b78d1135820440222206a000708e4ca47484374a21291909870acf5376f26f8522ac1271302492492492494ccd52c41b229b90209a0100d31a3b215ca804525d63c095aa1bb1e0bb14be40a91dc146006488cc2caa0a6a06428508caaf412e0cb916c6530e3074e32536e334c368f401ad2b48b3a243938190a9228bc83043ab24a06141bc8d349d09d121dcb542be00cac88d2228b01066606428c4ea66a812e02b703150c8e53653570f6c2f4b92d00219a423438b3aaa03138190ba2c1bd9db48232a8050d33c15c944b8dd2de0cd32410666ad2ac4ef074828a4aaa082472e188a06912f714134a562ce2c9144d36e51870c710299aaaba21233428532444401892b8c95449a382a45805c3b0d10a15b49d4b1cd263ac5024876eb532ac90726f101102460e6c5931482c0338ac3810a4e957596096b64f494eb142999aa87756c42420413402120135286a542a9007ac29b6713b465c83c6145873718b688c0195911a44516020ccc0c851891d4cd425c056e062a191ca6ca6ae1ed85e965f00006c36135b01912222337894ba5a71240302735674a635192961845589832c0b6a8600ce11949915de5e1221580c4918469e14d82409ee82e5e1168596e08f188e9172521840a6a88b0448ceccacd11306e0624ea234d161610852189272a8d635306f57446f938e91802b2a22d43a33841c9a1101892288ad194801255e2343dac530ccb1c3d65c3cb5c108ae4c750e6b6a22024044406e80d2f17482528e42518d6b80c6a36f26ceb351861033511c49c941363b3dd08088811101b00021c2cdbd20954b10613a22a0b1cd81e3543c58b9d2b4a8ca0924210161288636b5132ead4c0c2c044e406a062482e96c5491804b35738702b6cf4b0696f4f07399132428400b21080b1153375446476007288031265141908a3530548cb4267a85a729683b97826947a142005d0840588819c23313229cca440189242b0dcc39d04853a8338c2295d54a12e313a15b3d0a0102ea0102c84202c64195911961d15c20d48880c49206468ca4100922f2e1ed92546994e9e6cdeb29a00498777840492023665222219433581635940076261183a74bbcb5a962398ba05a7882c904a7961245bbd2c19c4908088111101a8001a0bb481d2092a2d05b993c91e2c4b55cd8e452b1652cb44b0980022910022901022890022882022a50d0ddce666d9800c9ddc16090c45a41d9140ade5b1914eea04a16ea070946e8e004955652e1ae5c8888889c4e2158d84d55dc4cc2905e180aa158941dc27070eea520da712eeb286e0d25f2ea04cb997545b000000513554137134419132a869873205c70492926216845c37356ab4ba8a60841b99e21ab1caf2e0000001c51dc8518488860524e95aa44c1e1b09e2496450d5e9892d8d5ecd2151aeac2784af15dde726728404444410d1014dc0001654d2ca19e288512dec05e6adda96118e4f189528a2548ea00d66a84f551972cd46202222064660c4e0000d4a850b51268274e216ec968a8c550e65366af38352300cb33c45dc35552b3c920b3a012098b30118b1caac4bd850bc56300153aa5e1431e255ba09acc60e6ccd726f564204442cac826ae2222746a05094f2b04d4e420cf34012774b0eb079693716788a98d402492492492511179698ccb4f46062466082480032d06ec6a90a8056d534f432986ea459632b4a702e857252c24804400116529ac80888a21ce42ad5c8e050542ad19a0924ee8d5d926d4a45d96982104223347615653565502314a74915028893600a57a1687689512baa2978b867a1151115a2254008c08c50d986421c1c52290224964dc5895d4a6949a2cd1d862256458194967743023163785270240a68b90a995134b18a594cc1475b367a1210011147754a721222298863902b462390108152b8583546b7a97c3ac4b746a0a5086008d1156159159808c58d1c419c224515ada948d29e0a604deca61d6255d007575475224109343063247a61236808302a54a9b57691a859c1bc84917147a00cc891a25991540259e4161d40c85e692e554c060994b2b20591e6ade06e90ef30d1dae380336455657635788444790321821108a43937058b76562948a798a612abab495cb58600808c9ddcd444446aa80a19240a52052808e8de1e0e0188ed525d8559455da42d5e180434854769568064666a1135903215472b6210c0159bac893845762a53ba87873ba89a48e014d219dd995141c8892930e600c8528454a500c0a1a9a2dea196d2724ef14726ce9e2da384a0cd85d94920a4c088881d41ad00c51ed860a5ced4286266ad1ae8a196a13172f0dd5a69e404337447556a636566277031241941a608373840a70967589225a968b9582ab1480018c8996115d010d1de180c861854491dc182495ea951a0ea60e69066d8e12e5600095111657228580023a20366b3a94440347b91572469904c12b8183a6725bca5bc878a92c6cb69a00ce4919a9a15548a21d515d189de40c851c442294d8de24166f0ae2b111a6ea0f2ed505a9e65884b6226a9c5a1101110222035000368479103a41a2856072918533964ba7cb6457c36c5ba972982af251f165414515400000851c48886450ee19f1a0d40de8b0e49a46e9651c92c55ea26ac1d928827864667c573c310323301111052600005752a489bc98431467016aba39a524cb62b538787275c92b51a015b41c245a5caa2900aa93bbb90cc89110a0831d298cb2bb4b956584002091cc2e55c53261e4a3ad3dd1082a9215155921cc8c5c9d894646008c58e6d00de9b06816e3249d5a52f1ade26329d172a384c0011488011480811448011441011520a84ecacca8e64d4066064284322994692114409176ecb0353126eaf36f8af4249249a2f21561cd99c000000044444551c8889616924f268c0456ac95a8989520da5ed1ee30e52e2d1d9da70aa04925266844ac32ca810a80eee92c0642a8e2518f67805351734c296b8f4b16d46ca92c359118222242b0b2a1903440190a102b89c83a5c0cd01b2cc0b9b5531632ca4294bbd12888b2ca44c06620eaf00624e20c8470069725314f2ad4370f47174ace9142ad00221a1432b32bb283bb9a8190ab82094d3ca44305818b2c9451d5cd459e22c58b4008888aaac4cc0a62f32cee0624a205080f368cead526c552f07357034c709842af04244008a40408a24008a20808a112668889111260735545043583221904506bc818c7a9243b6b7a9a475a687391801f16aeca9404444410d110d680000dcd5a249e858852c16e4590e6a11d49609cee2a5e0d2e8e5c2704aa21dad709c0488880000018dc4445a28e51e60d081a2c68a856d94a5d0dd171a4ee01915d66c66898a468c75c012220000036111593472b85a42019914552bc021386a7583a7036867ab18c29d220de9819940089615052a4084d5244dd8212122adb2a5cd6edcb072e6895d4e6da28495a51ddc562c2008888800000124119993cb2dc393084bd9dc38ae12ca1e34252cb15124d5c231d4e09e1c8e92591184d8d8ac4449e1ce004d5ce6d01869dec102930a1a966e256e8a70b15b252404210161288882eceacb2ad2ae44e606248326914a409617810e4c703346ecb57442f50cfc4d1a113ccab0333280a8c4c2bb8190b202a1b045651495c3e318ac39add5ba3e4495a3c6074670b7176a0222000006a4446e8c3262ed4820470496e987374d0ae4c0acf9350b0f251c24a12a58f311710000000488888d284444e2d951c8580adec4e22570d6d1e5a929658e71de4ab28c2704888eef14acca000cb55064cb222062493029614e922ed8f6d90a7364a716547365385691c21080b090531aa76445081822235031251744698280ca47ab3615a9877635b99392b687c28e31c99aa98000048888e044550de432c6900a4e0529514ad8204da15e5ed58ca6255a307435bb593c8000012222381113574698026a4025a81b77813a54b96c83166ca5328a9b08e261da64d45000000008ccce514888a59d12ae2859cd442cdeca52adca4e1905205a96315a11d56698a884929478aa63b53a00000001222234a1111379485a82c60127b1a9965c354b78a64356cb8377326bab19e10e1dc9a6298000004888e044550de42996902c8e05d1596064b00da16e5e958e8a27063005377756886248662a22374458503416491106a203478abc8c56b19a395b97c53ba27928e21f2a550e840888804445ce80001d5ce2d929864d085ec20e4a15d49a90f2d525b096e9ce9825850899196b54a04cc6a0126f26a444928206428ec330c0965155835278b4f7076d82af7296cae9302babcb8c431199a0112aa22450118a984c0b192aa4c0584638cdb526154d3562bb243088200e25260080712990001c4a814007129249414003c1080391518000f08800f09000f08400f08200ea404440015259928808888a21ce415a48e2c5448192e9a1d64d28d1eea531705eda91942308440078480078420078410074200006668ef44e044445102b20b4d6422810650670a8f36c8ec35356b2ec80e6b2908421003c20803c14003c10803a100001154931a03333678729053483264056138c8185129247a96b52a9750916a482210801e10401e08401cc800019a3c950111120c0ac813b4108b05d194241c2a54db398cbdad4b2049aba40108200f05000f04200e6400008895126e80cccce19e1c6415d64c6081208eeb0a196d06451ea5ab29d82d194a2082800782100722ccac864554466e28ef110502a80c8e14f112d63750c224a873612b6c7864e54f87205142a0a38bd0ad2d1101111999a3ba22034c5a90b119823a63a86053459c8b5d453ca8dc1c54d8cb0ae6eaaa950890f200444c2732d0accc0642b268e1720f4d4a9798c2913571478e3744d82a31693424066288ed04534004440eaeed0acc068b3022854f676d88534d0ad316f38f59566ae390d63928019a88a31332ba2533badc201892a3948543d1dc4832e635924c558cd195bae0aa34309010228900228820226548915559d99e084459e200084dc50d28420cb0255a026d9ce61e6ad6d0a2a5529a10343b57bb5901111100000053743554943a826978a21063a5b19a6749572b34892581cb0863752949e124a924d8f2e26a1c4044440c8ccc12800015189ea6184d52804e95f16cb22da91a61ca6f211ca6dc670638ba2ca686910111022203800043758b27a512a3804b69449c9503a86757b1632c89518e259d6171d11198c40cc88a099644440c4966111ccaa644151802eb19ee55ef22a328aaed5e48480ce695129199c615ddddd990440c4a15d8821e4d048122f32da4650b2ae970d16e3216300638876446503535567031261344281590778459a956a7672a9ba715a4b897a120204d12004d10404ccb198ab21124298204cc84018928a43293cd1d03b14e5cc0bc23b2d0da1d45abbf0eef04b732ca42022044440a0006c8272a0d548256ea0693708c7750b87824ed8c4b4f30f2025bb332e6280000002992aa1319221b99194548b23c0852bd232cb461aa4d894d98bdd3ba9d93490dd10842008252493c2c5dcabba33220a224b3133199994c5c3850958a82531c1a4db858380ca56112d4b4560c31e2a965bd316a6f699744e000002222248a448f270c10d4614326a2514f25298a74e4c1918af628ac4e95284453ddcb0b312300413d2a9288a42198109a53acb0280c5d5b18454a0d93a4b2be4a159ad0c9bcd150aaf26f6520222220000006a4e466b2a5508cf6d88202b40757326d2b0589648d0e71896a2e6537401ba295d5dd38000000911110a9d088aba9ca433c30a0149d10c5ccd34adba189a33ad46539965da8500933a19d93353800000011989930d09133aca42bdc2a009cd011b4cd2e35ba108923ad45d3b558dc1cf08ce88d1154044a40072c68caea0642852230540e80c914f966d508a6b3736ea702d52b1849d6454a94008888800001a94919ac2925bb4bb412085c89bca423229954c153461b8add0d284c084200825249249249224a54c4e2e31c101899981091100a480baa5929e11a4d0565bc340bdb11caa4ac35453db2543db4f088a8aeaeed26cccc06628a06428424ec0728ad0e14134aec7308b152314d9297042f101999bbb2c359c14422221309029c202c52098b8c4cb5a103ac5d4b122bcb649d483b4400f4902aac4c960c6ccca64a71006248eae2d6b0101135794a74ed282494563373898528f2024e888eeccb4b90000674c4cc8aa06249842e02c68a08eb730d5167845350377932a95370f20332232ab42001baab01893b289204a9a300c3d4a9449a553cc55cc1a58b943d088a90acaf50c6c672448e0624824a206e508f617214d22e7050b48cf3749952cb042490840584a40000226ad64ac6024444e8eef108320d87648e6105224b0d092756caf4b6872b94f82d352031b32c2c3bb9c8001122aa8092351b0b80ac3025be59cca99455c09ca44d54a3d44208888f350ccd2ea4044a6aa024684682c42a08b12c141871436f2b0f673756f4d130821080b09000092a15480438122373910b256a76230b795a74c8245913a1285984b815647e1084058480004930a8b83c389141c4a5122d338918581a939dc290bcb23228cc3524ab0bf084202c2400004c5699c980848ae6d2a10e68655e092c8300ea21a10c5c95a655299d5cdd85618444466a8185ab02339007695552240321497183503450268c4c8b753a27a18bc6b9ac691ba6961919929215662c8d55488888190cda01cc58c45d6481814e96e2c1a905e26e1cb2b265d122ea6607a7b95cb940513550413440137000191328a697682547c02c4926b137b59a43a581c873b40a096b9e299a961ee1a5081121554d544444889e5cc108e2ce59171854aac2402de11b28d5e272872c5a09e6a80888bab755594a41462477627796251116a3302138439047a89c1c50a03062b974ca27cba6cb6b58835a41b32a91499d0000000050d1058d4445a98cee24b1d6080d2e0069aed5c591f0c8e0925668e9c5465ea8849249031c4248d232d2bbb93b8a8aab1a208190b3cc5bd28203426648499232dd611e5d0cb945a564cc00a728908acce4e4c2c680642a42eb450c66008f7408372ad0f5930316534896b00041a4a4c3b2b2abaaab089a40190b90a152b099803d5b063c9462d5a4d35c4cda453c414740cecab24e42444420026c22870b596f4a4814d220a888f06c5826d6f13192f2130118246726c8e756ced2242230088eab804a20708e6c2a92b31944450148d13976f86c14b759692021080b090532496456044657303216251a196870b024788c37a586919357298bc747610840584831c422b232c83a2b889b0190b38ad14b908604254459d233a94b29cdd3cdd23f1110ab52f48ce046ee006c86844a06428c2a30f210804b4cb787695247436f2d974912d11c4544caa2aba3983220499832b1340190b2508ba11c2c84ae4dab453d896631b965c5ad3c48156f24ac466206466022220a4c000b2a496f14c3188634d20e872708a572ec56b512f2d6c14a3302492492492ac87a898cbbc712222221111110645349872612060ab7835b4953b738695aa94b37954739001f25d5e8dae848888844445214f2c5a94904814d912c1e3164e99e422ca601cda42183331775aa6a93962664545408241b5c1760483970b0ccb289165a6248bcbc1a21738612c449edd111e22421d599998148e28550e198064902f0306dea4c9d60e6a6f150a8e204444585776840337515566032142132b3950466709a08a671159b8a839ab47a289840ec15aa25e4488884445cc192f05690a4601cded68e81a61d20855b0a5e219526004454997562683033317627490312417558367a4990aab0bb761824527869c8412a86881244446565999ac29222035b076071326b51820c746089aa49623a753b1856ca74b31898a11111a15dc00dd5580c49a14c4a405492d9c192626894e9e2868d1a9e25d064446575677303312268031261235493a254880aaa0781265c978b794b71957c122333085511569226746294983ca7240130645b6a973c3c1961570cab848a6b70b5ba19859010840584819a1333b29b938b08190a90a22d3c0c9c03cd03492dc54c38e3255b2a53b084202c240001edacc958090c8444e12441c49960a4502e0da1f2915e58ec9255ea4d59df85066cb6f110f42222284888ed2ce46a02a0810349872f9045252ea2ce157357268caed511c1999bc42aace09112b8c23d4b20901b0401d948d1d4d2a223b593c00e565b2c2b64c30f0887314eeb04644accccc0a68f00462a6283256c08092f1180f0b536d64b537788af433204545e335a933231baba398219112aca0094ab9d00b381532ac53c8e259a58c4e455de2192cb4b0965d9a60e90ec4088880444440e40012115da8e45d1886164190a096d24e2e8de92e1f26cc2ae2688339b54654a3026071510825270321651744961a380b8a7cc254968769cab7ba8c9588140a003895389a9b682a7102222201111039000485346a918762c139052b8b5b49a6c73a874679cb70a4198129a9ee556484088804441400dd18e0ac59e90a4594116dcacea615de249ace5420c620 []
private def s18 : State := ⟨[2084,1348,802,225,31],(readVec13 [0x88844222030908444212105050824410a0610287003201820c086013005500a405082821402980488242120289044422090a0848,0xd00610304180492048824110c08502901440a104a02480c80622c01480a105042811402a00ca024812109044812403180]),(selectMasks 0x3fcfe943fffd28730f80 initialPairs)⟩
private def t18 := readTree 3 0x805803 []
private def s17 : State := ⟨[2084,1348,802,225,31],(readVec13 [0x8844406121088842420a0a104882140c2050e006403041810c02600aa01480a10504280530091048424051208884412141090842,0x1a00c20608300924091048221810a052028814209404901900c45802901420a08502280540194049024212089024806301110]),(selectMasks 0x3fcfe943fffd28730f80 initialPairs)⟩
private def t17 := readTree 364 0x801a4440031292420018949282001894a8001cc08006a0801ca0101c85282400381400e81400332a1040384a844003129442001894929040031294a0007490007502001c82007481007480407310336225741a4556630321546899b3507804605ca4a71b9c8b748ca91a7c15b216c486248003a81000e41003a40803a402039499a3932ab3220190b201c039acab23b2295bcc0e550963cc5cac0cd3120d3c140800720801d20401d20101c842220000e90d50c11a4840d951ae2604815a1c8669d14dd2a54c86de295cdc8420090200e90080e22048a6ad02ce8872c0462a8b72f0440f26094e1906d3639450f6c28d59702d48b0048040709aa24355661157740732702315661790a5a0851649b6923587b48327b4a9bc89a748988009cd55a26995d1164a6408c5590e5040261d692adf060a5cd598a1f2cc721ae86ad6200000a9a56435430b544422222879140864721032a5a8b89b5471637a63b951376c2b1536a92044451119a4d9ca4488888d2910160c65f0811448210e9825a8e1d672ea4ae315b2d5e19ef2504a41000c4a528001d24001d40800720801d20401ca60d8b31d56d95da6604d02d55ec6a60c830665c54210eac98ca99d201169a5d0820892000ea0400390400e90200e4266ce4a88aacc0642a880d00e670acea2842f593717452e3193087344c2e8502001c8200748100719077700054435430b8912075846197a1205878935a6412a54293b636729663b7c24080384812a1a340b3aa9cb0118a2c20cbc103c982d38659b4e0c5143db0ab515c352be0a848aaacc232ee92064e04628cac2f149320a2c800c77524f91064f69527590f71081c82cb4c393da8911108888318522cd1938b03109c2ae25854bda43245c90c15bb64c2a3c809442001894ac892f2eaaad08c91050066606428a3506728ae16b418c0e32c857456f52d036f19254372001c143b33b2aa233b0190a328952d25848322284c0b9c9559dc4d390cdd63dabf0066844ce32caa87110e2e806428cad30af061440e4a174ec389722f36958d136548b100222114338b2ad4551bcc8b0190a322952c9a05904c28318c3b55e3ce09c55db2dbcc4509249111133343c44d5c929aa8522300218b10c2ca293a05345dd018c4d3ae3a62c9e59cd0b1b8c4a00000ca86222a9610f226670f24c048ae2641114838d18eca5466a8d734f3747296c310021a3bab4334552001283c38190d30b2143aa04dbb265498b45d4a91cae5de1528bd0c50e6684cb0acd27080a8c0642cae2500026c74ce16d70b2e48850b354b73498f351040000339a889b31025d91153c248d81c8c11203ac1892c554a1db3ad3b25cbb62e34a9c50202332a0660c8834c80898d0f24344af088436ad26871956a0642c0ed56b2f56d26a1144442112b19b2a4a2aa00a04328091c353dc80cc428391d5b55e0a2a0abce13b1d5e13d34711117556b58880a64aa086488065000006464c2f316c2a918130a8f0c865742eb24e36a79543938560f3550302001a8200728040719502800625412001894a69774ab985525535577377b63422210321b60a58760727a8990634b89a131ac5648c841bc42c19a01d55999e515c000cd21995516640c851449c0996825aec662dd24b2a28dd2eea32292ae624075526674889322346666054277503214a11830650676a90b5b7a38493a8b92a95b84429b79214020384a4924924a622eecea8e89080848881051004c05d60d949122281ee49eda870ea5590dd2256cda9b26f15a60132777663632ab4644587bb15403603a48b118c79b7a160593c28a9c5a282565a042c8a02921599950d88dd61e9c0c8518440e6029695a716d9eacca0a2d1d67092ddc925a1003426581b64955aa989946032145a71a7936080b9270b89214a6783413c5b6cc24578800809109a56944444459581d21ce5428c84d8120522a12601c95a4d1dad481eddaa56ca304a3989777a221101120220374085376a41224791c726b5b059a138638a5978966983568c0d2400231a8a4848888400518444d1d5a6e8c9c0d806018a16d612dc51a55ea6b22adc656248491e264dade9e0440444408cc09810a55e1a9068d1b0166c716cad9ea0f08f02299f0e4215e4803589644175707377946803215865217a4080b6177b4623958ba93a18ab4c925a8200d0a564559201e1e265140c8515c9a9da4142c96186e24c529d64f18edeac529a0898495957a5b210111022204500043867caba3122858019736334651b045a2979a68b470a49941254199b4b4dc0808881919813000212bc33d2091d31809a52dc9634dac3d8c04b6463b82c4ca0d409690cd2022eb065090e26a4108c16393543048c192716f25678a6eae74ac0490851b5e325d0a022208808983301998482943acb43920cb2195d5a902b24498cd8d3e4325c2b81acce135330ccf4a06ece800a2910c86664acac026490432e1500792d76f56b73584d02a9838e58886b0f3c260400312940a0018950480062525088006252884003129290400312925067088eccec8eab4144c06428d674aa720028cb017852e9758234cf0573936f7292d1001119b2ab2bb220118a28a144128539821a038d34dc3e3cdb50c2b54ddcb3c006644cea30acc8806428ae8514660f20a90812b4f3639136b194e2d782d6af4199123aca2b332a30190a28b93019cc1050048d3da2cc4baa5340e2cc20dc3be0844888ecc2caa8a6caa04628ce16a0524f08c03062f5731914c2e7734b653594904012c2b30b3a23a1248118ab22d218303cab204431c13d0dc953c18dc98dd64abf02ce2235064ce64195984b208e512d86ab20a28f1430e94d0604812ec477076d64308199b323b92da2888888822c04311d4bb0801a8b5dbcbd5ca41629242dd4e4561a4e29c50066548cb10c8ea010510123206428ca970f260e350ab9583254f68c4af36396c768d3518419c223ac3aa3b358592d84a0c8190a4339de49800a2b364514ba5d288d2bc15ce55d34cc800664a9308accf0910f2eca0642a82250ce6a1240f56192e90d4a352d04f74876b9491001a3d2ba4cd2a3333233408a9c8190aa39034085d0acb4554a939a45e1da2bd145bde4944808f2f0f2aa7572c24444222260e810b84d484620f428a4d8b660f5370c0f36d075046d34320249c00634be4d390911108009b088a1c2de2d21501b489025b2e1b44d2db8b593cc563db4b84b0924866c88acab10ce615440e2e08806428d2cb56e686108b590f6ea32c58336e5515330258b2021992b3a2ab0440328190aa0a0cc381a982a43add34213c13d349351d4d4bbd00868cc92ecab408aacc6e0642a82254a500e10cf536e6e936a5126a971570392d04029a132b32c238343bb9c8190aa0a0943b84844b5d461cb2c210d11abcda552db410e66e48c22c8aa608acc14c806432b0e42b7274614e2a148d5136c493150b77199290c1bc455c65aa8290aa80000190c10999090b24d3c162281c31b2bab410ca3d658d3da49e48c5a3d58500a6962a5a71d58ddd9dc54ccd111044859580c8552081cc10c6e2416e119eb214ae9eda24932f2a6ea8078559477654906244003367526620321479318408506a51b95b219674baba94bacac8ca8901260400350400e50080e504003429412001c0a00740a00199508201c25422001894d0930cd096b75424444442222228606eb314a4624160d6f4d68d072f8a6e8b137958935908f2d3425208006240000ccd51ef1d408888a2a05a4115ec846418e288e1195eeb2669146d9d4d31e49922090200e128886ccaa32c006046290ea4204094d3350af27042d46f3082cb692ad0ee8212231b2a88bb4411c0118b22b28c04a030d83ad593c49a491b5bc5564d9bc3e0f0130f0c6d642444422221080a770546483412e8b6940f06cb52ac42e6ed2d630cb2f14022243c348b2a8491139c3bb430190a32a591bd036352cd8bc1dce544b89d5b2e1560adcc8094b853de3a334609111088889b8049aa6045211890484b2e41abc3255ba98d945ab653db50490e6e844c32caa13206c90e06428c02a52a10f8434b916c6958f5127696d14e368b04019a11328dab21324522c40190b2a0b84d5386415e5c28b4a4c33d25ae1b3a8bcc4208a39486512044444022222a940000a8a8d6e7158c6436104f8d2af75290696a70f3537503348ea13c2804070959990c53772c00000002444472c2222726b4f08d7468025562534ab66f16a8d32e4d090eaea6ca6834022d23bbb0333330010d2222daa99c4009925448bb02a2a39dc4935ce55b8d290e1cc1511c3ca0981000c4a81400312a09000c4d15bbc95d2d218088888800001951922343a9934b8c035a3d31ae1a9245e4965c22cd48e41cd204e09272f124acd00222220007044486eb01454a2c0904ed6946f34cb17246380e36d913611804b19120a2552ac2ab911423bbc0318aa4c082d1053924d5c5c8b1aa1b5ac39e5b6523947094e935334a0aaaaa007048886ccc22700426930e54a168c922d6c6d144f930b596e582f9722d30249500039420039402038ca4a06003a0500388a84100e129249249294000e92000e90800e90400e90200e90080e62ab0ad0c9152977422e6048ae4620b202c96d6b4708e552091924d6c74e50d24900490007484007482007481007480407292743765566402316425308026a6076458731b4a917893a9a8291a149572242003a41003a40803a4020390a0aaa22331132800099228b90182a44a152b1d0cdac3cbc1dd0db543b44d3bd120801d20401d20101c64111cd59899501804c919c4a06516601b12ad95e10ca8d4a60def169ce619e090200e90080e22048a6ad62ce810c0462a84b70f052f20378e3946d7891366c88d45306348af44804070901948856622a543633501329818c3760b9a8260b467b1ac495a9574bb15c234758200a8cd1a85991d4d495408c518a455d419e0d9432e624adc51929e606a2f128e120861115265778879a0444a57555042361a1849501b682b0cc257698337926b94ab8367b388e1246666f2ecd44d0e6aaaaac002846d02ea00a718ec1396c4914b29224f55684378912d10481007480407114743556626500013254741201047856a9aa6937258893239c8ab639857224020384d3ca19b2a9133000b0099323a2984053a994cb12db8c54d0ca45e435d9242bd00a4668aeccce86ce804628ca434d120ae6d615742af1730e5483913282728f424909b32adbc101223349391409a8339a592448cd2962a0c0439db4d56385c9d3e5a055c4121001d20801d20401c6505551119889940004c91451c80c16250a958e866d61e5e0ee86d9a1da69d890400e90200e22088e6acc4ca80c02648cea250329300d890ecaf086546a5306f76b4734e8481007090245356b1674086023154295b87827901b371ca36bc489b36446a2981a476009119995445e101c8dc08c5249585ead25406116960c9ed2a4e69e2cee29ae5f830858768667b12222111183094b85a329120813625c4a467b2108b4977a967597546880e0161e19899d448888444420c25160a8ca46822cc857128121ad69d9e45ee59d25d51a304900005ca112213582b130888c3c985bd4b4098430a6242e3d212dc99934ad63abd9528c500ae86d08ccb294d004628caa33450f620d0f41874ca490e51268384f672cf0019a114b40b2aa4324cca0190ba42b9c2cd0495e1285b4c250d30bda5b538953ac10088844d42ecab29107232c064294caf70b26904084a0f4ec2737874f7038d563310840a0070944444ccd1414eb84a6ab308992c722860a4e02b2965530d4302268eb9270a152ed774ec0f9128019a112a8ab3402c3bba50190b2a0b1c53c05492b935bcd5c24a8d5c5ca3e0b22c106d98b76c867430022220000046c44472ea82c14834059253670b3276c8eb58e2c50f8f14c6515341593e2bbcd601899981091100d00000a8ab25c564b21950413b39b489a2e54bada0d44e1c54d82c3d00a1001ca0101c46554cda692e09c0889198599d5145dd614408c6e5a8ca1969cc2003146522e9c6ae5d2612db132de68050080e129249d14ccda5dea88888888040c1525555452029da60ac16544dec59c51b2a02d2a324ed9aa68e31e684681c1236a63000000213326222459713b7a50a346291a3b4b20b6136c87958857729818e19e6846dd9a80000008448d88894e1258129408564a0596d2ce069d9ce4a31dcd1ae69e30489353676a900000132331611124857063ba40a346123795ac18c02685b996b82a71b928e25d2d6af1a0800000488851844525d4d2c2a8c189e462a496052dcda0b1462d9e11850e2385544686b16626670114754527752330123549a08615a78b0b3457198c2b6a78b949834293894124854b4914f6f36a4ce4eeeca4aac882ccc662046330420e6b88d88e0618035138ad7357189707573135482187333686a8551125513237aa74712405620085a37a7b3a9956294850bcc9646b4b9ccb39010cd091959a94c154201a040c8559c50a561cd8291af2ada6144aa562de9c6e5200848bb79a753715776035344416661522031254320973446b80c2a1c8a75965b7a89b9c892a6998225991621ed45dd5dcc0445110cc8d9594048e51d8a1c650c1a242a819e966172e89092eeb26e26850400344400422990001150003981000d4100390a82400381400e81400332a1040384a88400382400484400332a30001241000e1100121080121040114aa4000494000e92000ea0400390400ea0080490080e72066c44ae8348aacc0642ac8312f0673608c4a1494f383716e953182d8f4b8ad700490007502001c8200750040248040729336725445566032164503807341562554a271c8b91b2a798c98469a76474241000e11001210801210401108000199aa3d93a811111440b4823ad90898419341c232bdd64cd258b2bbd263cd324310840090820090500086400004c5649ad4088885a1d258051c9068220c94e322ac59e50c95cea6d695da58e108840038240042280002d0d08890ee821d2844461e542c5a6b0540e04b0a219e8d196715d0ea5af1ccae5a30038287667655446760321467513a5a4b906445098173a29b2b8937a19bacb7a124e6624cd2e8ed11264510aaaaa14406490ec330aa06e18cf3901492d9036588b56d369637432842080241400211000022231a5a75035568684920174a549302621b6b68935a74b81a5937183b728020a00104819b1128aaa24302c3bbb0190a5a8a1c53c05392c9264b28e455cbd35c5cd4e234100ccc22240004a9032e0b444512e6ca0696e902cc46211752474b6f65294b2f38d4a910302001a82007116a79996c8aab551355590020636378837371240a69145807689c9c1b32687ab573ca2b482b4a20b43a212494200394020388a4a06003a0500388a84100e12b11109d56b1a22d9a599ac2e0ed1dd40c86106982dd1d91f00271670a8e1848e2ea4d646954a066700000a166530752911115a8294a09b82b120a3861687c4156935632743754a395347860d4ce199595ea664a611104d581084d85ee5100da41b22818de16ac8549ee62acab09c623881400e134945138cd310022220000048c4468af14b462c0f4c052c6a6649231699124d23716ef2a55241b99a128abdcca234c111141aa44183209ab884c131bdc6085001d2bb4c5d5925ad315a8dd64b12f2968f8ad6222ad2532ac8e84cc664e0264a95003282ce8061604d2f4b18e990ad427158a47533828040709baa6c2776a00000001222215471115454b893a7943052ab01b72a66156a392475813984845719369e10ea122dde694d9cdddd94d559110598886600c852f041c9411d91c0b3145a2f166a6e8e1ae0ab2626a90a55544778c690662666003334584255281858b03214a197680b5b54a7c7172c68ba8b9a4cac993b4291ca812840070959225577879360111111000000325233252524ba8c6a7413012b357474642bc968a356b938a699bc8aca62af190a21dc0000000488885504455152ae4dda610c14aac50ca9d8565da0921584e6321d5f1a60 []
private def s16 : State := ⟨[1348,802,225,31],(readVec13 [0x8144091c00c806103041810c02600aa01480a1050428114029804882421202890444221110485042421090608284127003401900,0x1480a205082501240640311600a405082821408a01500650124090848224092018c0444221110184842221090828284122085030,0x6803081820c024902441208860428]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t16 := readTree 4 0xd0000ec40004c2000432805803 []
private def s15 : State := ⟨[1348,802,225,31],(readVec13 [0x7003201840c106043009802a805202841410a04500a601220908480a241110884441214109084241820a1049c00d006403101840,0x14209404901900c45802901420a085022805401940490242120890248063011108844406121088842420a0a104882140c2051024,0x1a00c20608300924091048221810a0520288]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t15 := readTree 240 0x182001c250034909000d05003904803905000d0a49080062524a0800625290007302001a8200728100728040729484800a84200b02800682800a82400aa5c0001584001681000d81001580401580201548001641000d41001540801540201621000d21001520201609000fc800053b52999aa23c148e1a10802c1dc9c205b152a4b88c9253b2d33ae3d3082bcb1c4084200b02800682800a82400a8584001681000d81001580401580201548001641000d41001540801540201621000d21001520201609000d090017c99b3aa92b32200993842329a829b01215bd0c4e0cac513d9c0cb4a0b4534bc3e0c08006a0801ca0401ca0101c8520a002a0900291a04003504011502011500811904003504005502005500805884003484005480805824003424005421005814003f2086a00087534d0444e328c42ea0414b13507096ec2a2a72914ca7820d2e6940d070820a002a0900291a0400390400e90200e90080e904003504005502005500805884003484005480805824003424005421005814003f2866c4aa828cc606430a0e0686a80d4a2514f365502f3696cf4a2936f254caf4281007280407116565795a8a8b43833327141659657684a50321093c16939ab7b081062587ca957c42b46c27a8b14274b8a814020384a4c0800624caed145948d52d80000004444c94c98c932a5e298306d444edc292e8e10a5d589d65b1224058e62e09f12a8500805488005484005480805428005424005421005418005414005412005a31104b4c8d56828088202612f44c83070476a74d660b4c328e4e090b23100ae4e32a510280402c42001a42002a40402c12001a12002a10802c0a001a0a002a09002d100a011329a5a4b4432467867c85b746003126c019167239a458842a5b30a35b82185328c1ddd91592ae6232c2664c811951a919c45699280c8606681e9d641f2042115a8f0ad890d6eb14f09cef064ae2c049252000e50800e50200e50080e42894856ad70ecab0706670022c2eae54e88806432c60388aae016a838f457912c57591366d4b4f22984f35542840072810072804071995b9566577a74802232684867655694703211302a89767050b76853b49a9bac4145c2834c87a6415a014080394020388999cc90bc3a600000008889b9929925d34c5290589bcaa4852451a36389345a3b1b82ab10dc22d94f0a0101c248c88d8712215d000000044449c8d08d6f1ea5a29502449c60182962898ee515cda6dd25c509d6e0d72e987774594bcab9ac802232868567644695aaa03211342a8779b042007b6541bc9895a6c15832c36c85a65a61250400312948003981000d4100394080390a824003424005421005814003414005412005620e88454ed82caa93126d33463106e0642ad37128041144a81862f948d0e6c3731448d6b714e98b73c412001a12002a10802c0a001a0a002a09002b19c4ba22285572105531044103096a2754832734b23b1098a57409a5481671ab56841298690181000d410039408038cbbbba444ad52a49819994324ab433c32601908c01d4bac50503e434de210b228c965a12dd3adb2136510a0401c266e9844898d31000000084884c4d84d08e55e2af010a546324112484ed699e0d592e9c4c19970aa1ea884981000c4b4253233a44c4dd1a99993888a3233aaac819083d9c8d4362bd0288263c4d953124d3dc4935258a962d2085000a84800a84200a83000a82800a82400ac64ce66911e8484808840440d421a909c84dd509255450229c58acea62da0dd82dce61a288240034240054210058140034140054120056208ef0d1882cb4cf77772952660642486b72e72160ec218a308f45352430ca98ad0e8d511c20900709492492446d6ef2a644936a0222220000046846a52d94cf1563810c80e42e353452a6d690698b12ca286a7217056b3582090028908952278b6445a0463478777639655a032116a4730972b4504ab6c7859b1391ca8246c5b79c25a89e10480144da5e12c9b8acb3008888000011a91b14253d2b0845a828b40abc13a1de549d3a14a1349b2185c90cf0eeee888b33316606664ca90cb2caec8b2c0642300730f2e920e16c4b91562b436c48744f570b854d694823c1c92a228c0000000888a12a11a40c53cb519058bab9a048545228b4594b45abc9a91a895b2459d0006ab0cc828c8b4e93332f4eea6d51156754064243334e00ed7300d895662b04e64995778a396eac99174c4c4bd3c5e22bb2b2912130b319bcc20ac1819082511b49cba2c90280e45a32d45658bd3994a0e453dc520888974ac32cb38ecc6b2ee6ee77110c88b177406424f330f6814110182156a258652b8c870cb8cae96394d58244442b56a76558b88738801161737247542cb303219a5800b4a570265c6732ac89b39c6b8586c447c1aba9ac012dd2d51a1659dda199a4444ce2922d280c84960da85cd4241a72625169adeae11caf292cc5d4aa7897447957896a4b3666660333158577a4488b170321259683b45656070c0a78c4182ab1c4c5a893bc4b7a19ac12424003129242001894941000c4a49302001894a05000c4a5048006252884003129290400313288924acc22ceb0e0c64ee006428ef0148b32212d96c774f904b064b4f7346d82b482570d24492b9a333c22ac1228118b28c054d49c049803189243d4c515ba3dd6120adbab2411326b288cc228eeae46ee064208cf50092830ad62c47694f0b046f6b5254b0d322b4d10019a123b4c34a2ac39401908a2c2b9a020283555b13cc558cd10bc231b5d9cbac53430066850ad022cae8944a911080642e8d5314600340d62d364b894e50f72b8d262b8970f2b205222112bb43b2acbc81b1cc0c8190a2a9dc82195013ad8533c64d88d31dbc4e35bc28a0c5c9006682aad6534a8d0cd331108a0624e83350c0a0b571817522a856e4f30d477847909628f524380008a90008d02001a82008a80408c82001b02008b00808b00408c42001a42008a40408e10000c8b4811154652793461653200121608218745b39a7a84596397a37b589648010900444819a14d30b32d25c4442acca328190ba0c2cd8305358455d4b0a13e14bae21641b62cd8ba54a0c8ca92eb2f14e64ee86ccc6aa848220642150ecaccb88a0206eb30556468f75131973943745229385d9e24608a114010910000009a09a89cb3d5229035a4c883dccc09b296251d3395b42a821c40b9acf0a05000c4dcc29133c8b2242c21c23b8bb9b52b2819082d239dd2153a904818b4e455b5b8cae56325e41362dcf0848022240dd48a05d91154cd64d95e9c0c851586e72a808140931e62d872aa5ce189aa25705226305028006261ce56ca90c56d980444400000c94c9a1e528f0409d4205a06d18ee52b148928dd671e8996c2a5867842401112202b3860440b4637460670a4f128ca496682f6e5454ed0260cb3810a72d31747882ac1182a35837a39b5b874044446167a33225a136b0621970426834ab02c0ac3981751a65b7898c251bc3b5c79a6122e912ae2595d544d5cddd0d0598880c4812995c12119d8a44ea2d658d6e68632b2e71cae0a6605846a56a7b79c3033376166555444186b403212593b685050c48a091a67b92c8261b79b4a7c89714c8a41260400312a05000c4aad3ca3d5ce2234b01b3339bbd4212a81908a435bad02032b2041cbde410c1509cde4e159e54212cf0848022240012864a8c912424884458e15a1d41dca040e84e625558e4ad2b099068d1a2d0dc2ac2305775789a694636166433355514422031205286305358c47c241a7694bc7961ab8abab9289a79619919615929d25cdc88944cd191594580c8412248c12aea14a5f0721ce6e98552dea62ca8626966849088891a11dbbb258000006321139be0bd893ac52cca304118d23c604433d13259e59a294ad00e3b59dace5502222466497596000000c44586d63924eb0eb282c61043470170cd448f2a6e94b92af832ec476b293c24a34434bbd518199ab0b2baa2238bb819092341bb24c38258053b55ca8cd295c64d4d8aa895c4d038392694cc917600000044443026826b0eb2d5686104306c0e10ce2b94772874b370a90836552553c2504003129260400312940a001894a09000c4a884003120000c8548222879407086644444f12b6026e4a0c42e34ee307496d2ab08752d7307496a192d2c019a142b408b2ba2512a44420190ba2b54c5180d0358b4d92e253943dcae3498ae25bcc60066a308d044c936b428b12b00624ea8d533660058184d1428b2f630f5686d5648b18f5182222112bb54b2ac4dc1c453b09b8190822a455c0616412ae1cbd30e5be31dcd0cb38ad948c90848022254d548918599121ccd21cddd540c8655041dc158980a1296986e25ee60deae6a852db22a384864a17b559897255466663372471032105735636b5460907b4192a824a7b89189cb1ca8ab8962d6089ad929a0cccccc84888545d06415e42904ca614ae9cc2405d16269a9ace1211d1686d9f2600855228671644989a379b316b37575a70321456b9bc50205504ac3187c96b7361b8a926b8a9c4a9c141c454adca2233b811212b3ba9ab22b1c81908c20163c1d20405ab98c34e32cdd3e0cd1232dbd34cf12879076ad76b8000002222646506528f5516ac03283792d66508acf448750ecaa41040e5124499945d33a31180000010910a0a18a25cac3d1b28611aca1c833b0a2bd9452450d935818db540d4e092406cc308ef54a8d80a6aaae72ef0890d1213940624482b8f008e957694f0b24c3973167858b2c76f237593542bab4c33ca5498199933332224acc2501908a941a32a1c205005cb5138c38acd3d5ab63d94d5bcd0ad64225068a788000000424426a2826474d2f48b0124ca02b714f436470f2a76ec90d808c7172853c419cc446523aa4b388a8b1333244a921a250189045a8a3519c2dc83816253b253c92d60abdb5414dbd10ab4a350f46ee6d2c6e666d2ccc892a508e8608240a3068d8a82f8a18136e74d05144b375176d04e337482490800625260400350400e50080e504003429412001c0a00740a0019940e884556d82caa93126d33463106e0642ae939128104094a966cf95122e6c373144d774f82b6d3452221133ac3ab34bc81a9cc0c8190a32b1dc821950135850bc2cde0d29dbc4e2dbb0945c700668532c2ccb48b1110ab328ca0642ea8315360c12d014f52c284f658f6b059677562a8f2013a2c4352342b34332b8aaba2393881908241b2a315c90483e4a50da8dbb1acd1d655a58d4e4b0a0101c24d8d8462da108800000084884d04c4d6569e91b0088d0060a51e44d5ef2a0d15e1994171206ada6803b2a46a86647553838885395a9649192a03217b61855ba00650ac719287b4693a7c1242c9b4c694a01250800e50080e2289088de154f062cc04444400000a08c8d92a69d507018a1941ed94ae91ce24de72a146d2264edd6707348598694568666527554437270132048916543baa0902679153a7a8245b6c1b4c29a78e14020384ce2b9b8e593a80000008889b99194a4353aa3040a3bc84bb5995ad091d342a94250c5a9948007452a89168acc707110e6eec9252ae06422c87318e00b0f8aa936e2c5585572c36954d896b2c260400350400e5040033295954d2612a2a62dc8888891011159694058c065e0a92d5a6b285c541dace6031225cecdca3026f27888722c6377c53103321022101010a489a56743248b2877210593cb60cb65139630579965900ccf0458a2d5d400000084884c4c4e6926295d90248d058269c86d209d58ded5a1ae56ca15e50 []
private def s14 : State := ⟨[2114,6176,1348,802,225,31],(readVec13 [0x9204842411204900c602221108880c2421110848414142090e006403041810c015402841410a04500a601220908480a241110884,0x1a00c20608300924091048221810a052028814209404901900c45802901410a04500a803280]),(selectMasks 0x1fcfc843fffdaa520f80 initialPairs)⟩
private def t14 := readTree 543 0x2488800625248400312924a080062524c08006252504800625250880062528840031292520800625253342556611687743028770321147a903530951a6a64b28975c8297c4bac7b64bc8a5b469010d0999559dd08ddc0c85901c212a55a269604a4dda868dd24a10d69d646ca056004525344668167543277023158970b5a60941b6143827b9832c95a7b276469ac18a48600918d9545612825e408c451a6268821c06d5d4eca1d3288e2a511b15ede68d2d6089924b66551167740327702311957a09650861a4b532ba87648327b4a9436a859648c8824ce155d99d95d1249900c855a1010dcec541031ea486e170699e0ae4cab132e9e9618000043543666b50111179aa4782960b12a104756c7728493ab58935c24b538103894a6359000002e6d18444d681555450d121e4ac1d61080612c71a0f19ce8a50d9668a55cc2858a698e48640006700006a040036040066008065400064c0006904003444006442006a2066c44ae8348aacc06420c9311666f208c4b548f383716e95318264f6a2b82d90028200309043425661655782778188303210447987435a50bb569821c7ab2a3871a36946c851b968c14080184a2223932a88c34c0193449bc9b8190da284cd222850e5629e3c34953993545c95a0b5e0c2dca0a0100c2544200189994422759756647835b6818803214ba0a80496125076c357bc4a11953a78b23c696c2ba59000cd0899c65955ce21c5d00c84115a15e0ce881096e6d871e905e62ea89ad66da916184e444aeeb0892d546e66c90aa10d0406292a260b456418e94150ead2378718ad78324d536c836f34242003090000594113415b06a1552829380476752024a84b8c3941a5b7513796917602a3b61861ee0adc8965d505a6522220d0549111298058c0aa60ad240aa83058965ecd86e571eadc595e0cd16e288504800625ed5e66272ecc084cc000001485c85569922850c1a9c1669330a1c5acd45e6ce14988f0659e2d4a67846659455468388822326656770312450182860975b0791543a7b397482a6918ba95b1a78e124928875ab3336a2b2013302122201480159a863298830753c5c41cb672494ab97861b477a695746981420018482ab23a332a9bb121401890288991adcdd02d34124bc5c39ca54ba42e313b4c2400a0800c240d0a5859652222155a900c84115e29c0e62c68aea698d09ee5a06c9b1325459d1610502006120682ac52b2907132c4cc8a062408ef2d078d6a102ed122494aeb2794474956d6348f1028040309036175854469b9b737778a0312065247905c41571478293b6aca839b263ab48c1624880095990cd19561e652121c99d1c084c10466281a1e58d711ca6ae09aea714ac58ea28d5d240508d3348668cc2046602220480104eb0cf26330820b26d76594876ea5580c54e8b82e0cb32024200309036152254687193776031206454978ab370284b89136a7597b6a1594c258647c141200189494220018948670ed2e848ecab4035412f3320c8062508b53866e02c8ab72258ed15696ed043966b4c573915342a0003260003482001a2200322100329134111a4222374360a478905c42b76a910512828859a37406904763a516b733b658414100184819c22b12a231cbc4c4301890288bc31aa4863d25cbc1350a93544ba1dac9525bcc20a0400c240009989c44ca8c25690c92d6164700de1142ca184da12508f29d965c92f2a982ad05c230500806120664e8aa8ae8ccd2ace8cd3006420b034c20696eac537348f650304a953796714f994b180550b342099b0c04e4a112a1da22013ab518b9401825b1d5a62c348bdbdc942d4e38c12dab4a08b48ae8a78d646444ceeeee6a8b2663088b205220d052f4a461701938974c6282b9152d56d9036ec70395024924b49110d76d474202222064660490000a4f3572246b0a090c2b984ed47692974ec6e3188c7320e8d3c28040309000232571ca60111696b478439a0251460c1938a858352947b67506a9274107b36a288031000228455302444aa8a20889a5cdb16c5e9a288c05a2ca0e550e451e9525c1161ec90240ac9c11b4ca49300000213321422287568c69073840251a8bb1a54793643b2597407366129a941559898ca84088844044c1580ccc16d1e69a2c85590daa2d825d048e15325c1169ca615c0e62587a77486585938251999944641131a6023104268904b19760c5cab283764a5b9784b52bab15a798008e1a6ed19555d11056155e198c5c62408c42de914990642d6b32325a8dc66ca0eb0a9189aae72704981000c4a504800625250880062424d299954465dd00889c859a314e240c86a14b182416d871294d2a6df2224de92f2e11ee70611a7003352644168732674a48803211975784380a0140b4ab26c759698a279b5b68c259686010d0a1954465dd00a5dd9998d200c86d215e98202606aad4f0aade6248dd2f2905b306d664850080612668c6b0a64b0d202220a4c9408246d302e088a36e1719950aed2556a4738ef4d3254d11802e60002908d1ac828892593b91134c232998bce389200b35242d49e5c93d2a64055bc11d84a0d2acf1312aa0667000e56c888f4cc220624ae6260a80c8a396f6d12558519374cf3898970556f344b24cb3b9e5990819890110823008882542bd35c195310a4bd29d82b46589261ac84b1c61382a4ce0a09000c4a4a11000c48444ab22c9534a0039b82a9aa31d01894c20bac500db3a5e531a55c891d2b394dc6315d65c4a008a8c8e4d0aa66ecf3006240a6226eb0d0c0e92f2e8ca43053074d52a515748fc022b2b529123421999bbbbaa3018902c089b831db13cdbacda640d452b24e5a1455d4c50a0100c242521ad84652140995e21cc0c845cd50a03009c656add0e6a1966990d49ead2ad921019b1115703a0561402952772226943a5c2806871241367c435980ab07b952b803a7c5a8c1302001894a09000c4a4a11000c4a533575a4b84786660299906716045032184a9b634309546ac42ca78b9112785abc35927c81bc79a130001a41000d1100191080190c19c223b43b23aa9a13280190c32ba859980a32cd514b8b5258d33c15cd14da65ccc300664c9308caae910f2eac064208230ae747240e5792e90b4c2d2a90f6548a76cd530c019ba33a42a3429aa2ad0d35d819084392951d9d84d3e40cba341540a33ace25acb0e4a47010c4e8e228acd214ab2666e88064228f0b66081442b728f3518cb650ed7358c496a79311c05c80060919d92c82910d5099888b4ba452b9354980a01b352be5c94258a4295943861c23d4a0e6acf4ad28864688b106b376c42b24e06420a309176f208e9852ac794224d2b5914796994cd313454bbad554aa62132244339ab3a9110b381908609a402d133d052e342c9a58bdce231ae4a0c5cdc4e092504003129302001894a09000c4a4a11000c4a510800625252080062525223132a88dbb1b191b801908a29804224b0ae2e5d3cc12419353dcd34dbdc5394ab450884946caa22a704d00462290101498e62b26ec55968e51536d452a8ad76d2eafc0221bb2a8ab31b401188249493a5a02ad2bc1b10cd0ba51b51c5a6540ac4b3d08888c6caa22ed2476e04622a0a1128d2c280a474f9731046d4f7294d7914cf0b00299a92a2434c3ab140190bb20c051d82ca02513438dcc893c32d1aa5364bc3abf00000969444664a0aaaa684890f23614eb0821086d0c2ce5727484b72324ec1863472c518482001a2200322100319a360998755a75c39448111342cb0541193b9a68b28756ca0075632c8a37467864028600cd0a1985954c955c5de580c8419515de0f01a95a50862adc6a5ca20ea52e1d8a52a20000032632a9650111122528367849a07414280c61b7789365a4b3b25a9c61b09856c53b8e00002a594c58c4054488889cda1e52c2105c90309a621e58d6ad0e946e5b285d42db0d6a3848c88eef12d74c6666732ae97342a40c90462e0962f634970ca540b30d8784b490a0125952024200309733427665865325969b0321a694150913070b6b725a4c82985a1736b488b4a67e1d552eeace8c4ccc94526452089895005882e60e6082d428590e9e6106e9e1a59710de72899d6605286b4ceef8c0222200000048e4666528b14ec42167272ea2e50946b6c8c3156c8563174eb915304420ab1132a03aa319a3c3b2818913218c9846009563d32cde23b4c5bcd2d5e40d5ac40a09000c4a3338dbd2224298a8cd041992db28d50189234c49bb35020662d3c190cde52bc4960cb2bde15a4d12e34cd855768000044446c223270b24e9004c2c2d2966b0f74d80468ae87900a68ea11404255544aba919112b333323a9998a3ba011884c095b049d3d5e23c2dce0bcb242c155a0b629a4d4f093020018950480062525088006252884003124444888cd15122222220ca6c0ae744c820c4528178cb7318f470ae77538f638a6871731801121cb2a88b4241c23bba01188ca2b45b9280852cc1b6525be449a15b5d351bcac2120800688800c441d1189954461800ca0240c845d1562652986e1508df2ea5e88ee5a19d3295aea000334265516832675a58803211457478538010b5ab26c97469872a986b67c24968001111c9954461a4c9a14ed4ddc0c84115d26951c06b14ede2689acc9aa27205a70629a28bc9b5a5a66a9000022223167148950380421776476315894ab1ca953b852026835a86088884cc5a96c00001ac5cd99a1d24860d0104b18ea22706dd0d659c16aac15e4d966a28463cabc7ab01111000002462333245987a651210393a45b527b638a449178686079b6482a922e26de8b19a900000044444ca0c910c965daa171004e52d9514e62931c88f269ee1e0186a082584c08006254120018949422001896664438bba89910111104324328c257a6171946904c59c352ba70828ba0537628907a38549200cd211d5d658999151dc0c841d845a50dc1e2a8a116a5851e54a0d609a62a95200017444173838997334225580562097a13b25540a48b813c67a6178a9b33b4ca28618624e515159dd90cda14d15da80c841e046296681c81ded194a618950ea064e2daec92181112223669b600000562ab45587491c3a30421852b88a93674b556709a763c097ab518a2e62855995c1ddd845444a18ce4d10090ea00d5c408ed91f32e56a1860a72ae4a116ca9906484924924924924924666688acc22cb740924ee00048226af004670e838d2d396a54f144f31988d6774ab390d1c02233b2a8ab233cc81188a1149b801c32dd4acc523dc3b09ca354bd952dd433e0048c6caa2ae804f204628a4d3148b0e03772a724f491674834d6af8f22750cf8494a35b2a88bb2011bb81188c92bd04b0430d25ac193da549dc3b221b542cb252c1004866ca82aace86494046208534f418f06a96f31242f4ca29730cc718ead630b001111424b21b0a610888c22ac02b99940082d93c8d035d4229bcba634d624d932d4b3d24604442eef0d27354488a80c6cc0a86e4a280d0402f3515370ac872c716368f858b7463651822400322200322100319444422659115677028331003214865370349021aca98a56379bbc785a629577b61a8880000258a8cd94045c8889e065141ac4c8421d8c8e2109864d2965eda5d42ad1e950e18043425661655782778888360321048479874bb509a569a2137bca321526a41c861b958a1dc5d125ae1a2540949420ee64090dc484a815e6d28132f0da2d684c659e1895a4e922c63804442a671665578635a13887b032106845b894b506ca579361728a3ab92127cb4cc19768e101a2112cb30b4a3adadb3bbc48c0190832d5c3d24c4835e4d9c3a09b48c511dd2263e0d2b490a0102a240cd1c954455a40a1d5c0c845511a19e80e1c6ed4aa325a49aa2ecd51e6ad255f8492363365567787594088104420304125346894b3a02579ab3a6cb15278b9b19a37ac961258e1900019c00019820019802019500019120019108019c81bb4caa588a2b0190831a2c14c053c8e2e1521c35bdb929aa430ad8d33a0a1000c260cd21954558d91500c84551c82640e9e282d61da52a865a096d3192d89d5e05020061220220660d694c2089330f0526164a852a2f46ed8f0214a468d08a8c2d134ca610028040309000021275351b023649684a910257349808a15bb8672149a373c6437606a6521801e5d3299a114d9554a21e6519088c99c04c82685650a1d8302dad2854e5f126e0516deeb28a2de687b5482267a806666003334754577751031224916085b72a9c95a4789bc18b4a5a56cb83b47a9c9a123d223ddd99501099800000123909124b0c53b29843494a59acca1d38c0b9452b0ae1c5ab9562cd014acc8868caad0a844af32eee04260842304f52f0c15926d0b56966f4d22b85366f0914249249249200088632233244087aa111795407ba150c9a8343817632b59a594c62627b0b46260861899991c515589408c45d0de6400c19252e09296268944de1a9d7162e19d0023365815643290231152449705783540ba892a71658976639a4a76b867401515995045a11888808c4114dc8820e986d6a2a559d32e521cea2585e1259e80382265815567423440321a53794405782540c9893a7165b879a162ba41a667c000295ad4488501ddd451561e4c80521d4c2d8a620d645289a95258da5d02c4f182100009aa35111430444153558792b0617452083a1b6885349a2c7329594760265a60841120019110019108018c81992aa40a22bb00533048190aa53a34b1bc2a35d4c4d0b92a143ce0995d30e5c41006730f2e8aac2acc8ce06240f084ad46e20eb0aed528303254966a96d30d512fc01cc22d12a4b01bc1c432818912a08bc302cd93d5e4bc2350ad4b3a1d2b5b263cc100aca88b2508ec066728f3100624d0a2272610e854b9152a96c2f6cf1455684f39490c024492c22aa3b319b24b33a819082a389b082c4ad95db92a5340cc3953549ba5454c3017622258000ab42ea0f344c444927101478b25684820e88e4d2b4f306ac762cb6d0d81180198d32d912b23b433d3ba22a4b018902b20c3c9acc015de55ab38e4da5398e2a14e5c4c708aaecf0c8f2464647622c30a8b110b5120462ec40522a10f5720b708d2754ce992c75693429570f3c02239cb45b2b919112b3bb3a42a0a2551d0118843095ba42298554e634b9a8c2de4c9543dce2cd45d009248f2d044720cde6415569400a4522091101949ee9964121304ece20931da6adae5f0b2869a2c9c4e7041557446622b558888076963990132251848005b9642aa693157879c3baac41ab63b948c2c5545105dcd1e51898265621554098e9ee058256159026a308529ecdc8e5e92ca0d2b06385458498687212293033344416661702135497023546950a61c8627ba748a5b8c9a7b91ab6922a55dda91e585c450988896114d560c04c812a0c49656de818321c5ad0da5162e5eae11a2de50411492cae44d480022208e88af2eaaa602644f0262912b4c56738f8b748d2cf53970695716ad2c02bab32c23b213114c1cbe48c810982960a14064db545cbd2b5a09d39c28a52659ac30924924e88aecb14f0d248066460a32a1100862f0a472a9018d1759836b4e4d2d122558966457374d28019bab2322b1c293b3a0190822889539a1024dadbb4dc5423390c9c52d2c64b3f00664a9308acce910f2eca0642090230ce75240e5792e90d4a32d4f6548a76ab4904021a2aa3d0acb023333bc9d8190ae24134b85bad455b98a2cb45c1c8951b40c4e12c3006e44b28aa8ec0a94c6ccf606430a6234cc18e4b0538f6a6d31492f7432514977090c01100029dcdae08088c3d12a1143a4cb5198a4129085b643ab650b9ca2b32d185bae304600c84aaef332d002222ecae926ee08471826432a16f4b302e8a4d87569187854c351734b1c4a542d54a2992aab3989a2210b3138190851c3a9823503e61354bac08c25b4c95c245cd34c90d10913276ee2046602222090000084ca535168a635002d2ecf697854650b468a476ee992e328282001a22002221002194981000c4a64000412a09000c4a4a21000e09001211000cca8c00049040038440048420048410045290cd49119845a1dd4c0a1dc0c84551ea40d8250692996ca25f120a5f16eb0ed96f22ad6306362554457762377032156407086815a494a3259781123768a967498b949817c241000e1100121080121040110a1a23132a88abb0193b80190b22c3d04a030ad2d41ba495c9935bc5212db8c55cc421084009082009050008640cd0995455a9cc9de180c841151e21cee4069656689a1ed066989e896db1a06920884100488400382400432000042642ea64ea042ab510d0926048a9120d46d758d8a462f736e246a94360f132e314442001c1200211994422759756647835b6818803214b5a0a8049825076c317bc45a1953a78b23c696cba8c0cccd59962089a2cd888a5d541e6641c510d84a540ea6988301c55b22e9e116e72284edd206e585048006261a0c5ccdd9a2289dc4058465124a541096c681c56124f02a6b0ded894a459e2eb0929952cee660476594554683888223266677031246501828a075b0c91543ab7397482ab9165b9b1688124aad756667584c4026604244402800102f340ae650b013064b882d758e92934d6ae368cd592c93041400241200211036175954467a9473aaa0312068524ab05a1577478293b6ac693812b18468162800099568cd159a1e651521c9d1c084cd904662581ed41b29cae2509669218a856d22ade2805c117000537b1abb06962a22289468a093b63852410812ab4593c72175917537364ca8c13020018956592a1629924444441a1116653b73a5087326a04b1563a10b0a782b9c15369827a748c58c59739c1a6d6cace444044c0ccc810088812b1e29951c4e58a8d68826d860912e5842415c60d5d224049188b319d12cdc044444000000c9908cc9898ef1ea5629144c04a40f129eaca5ade14d9e2cd1726c6259215f2c050eb6d4c710f4244444222c226d06668d3852a8010ea52257469132668ce178cb4390e9974b590780f444ccbbc35c5d1a92aa30199b3a1331381908ca2ba81cd33c002e1458b23b0c55c9252c5625cca088400825249254444ca91352b66666668808890af02ec0301472964b03594300e936d94f8b2d6c6e4a4eb3712c000012919ad98088892d1453c24c832a0a138328b9e3c512d9a351c15a8b05c4e34c300aeb0ce2c890a44502710ec06420ca884712ac0d3488f4c271366f7583258eb57350c03bb2aa20a2b349cb42a339bb81908a1294e41b83a8652450cb59dac34d325ae45594c50900001193331d00888b42dbc53c24c82b20a5b81b9b5e3c594ad1e3091a8d20144e294402022080c74a20670d0f05323408464ea3486f8f0814ca42d26ad66b0cca8f00888913dd0389023ca421cb3811a824a8c1db4421903cb2b92cb8e50352b3c0ec92a8d4ac6aaa982e8304468c6e0462082c4a250e13976708d6b34f3490d2714b517753202cd9b330958088880000012191121d4bc52a338845492b531121dc0a9b4abc29a38c21be5c90666aa97512f036c2e4a8f06b0906a4c200e28c38e750b6450468f374b60c8e8734ad213592424908006252504003129302001894a09000c4a508800625288400312925208006261210a1598455e501c8ddc000c8462de431182947119a288ee55e48dd52af292e995ae623802563644185a727702311546789006961ba443a2875b9732a95576498835a47c01090d9954459dd0cc9dc08c59215e68016586ae168a1a5f2e0c9ed2a506d706a5a1000032432b924aa4326761993886170b074baa47563281c41523698bc5008545280000010d90ea56c0444517111e0a6805c491c0da985e6d1608d890e1a696180e16d94ea2803342a655116884a28457774032105468779035a19bc59a26c84b2b8794ca636b169b58c04445891a9dd12244161698d98148de2d165804681f312ef18ea0a60e964af0a4650c9e23803342655168b32675a5588032114a478573800150c5a926cb7469872a9b6b67c24968800d521a1a55d690088a0e1a15d40c865084aa04141e6e9f12e0dab05f194d26b192eda532400366155442256800888094476597031224a187486a07524b49b3561a7397b8abc53ab51ba994219a315e615c285e49985992850888cc04c970d019009aacc32862715d069625d2e31dee648ee268ac4b9c66392321033120222104601104a857a64832ba6c1b6359605c3271447b5c098189c705499c14120018907c7497566ac84311162893345575222031207c8135056296ab8b9b7a384c7a5cb498ab46abc499c25930ce1d919ec000048cc490464a965e8600e2d184e5f1c9218d6aca902c59c14a1d623087578a7694cb232229666664544331577b023108512b60423890acc5a748cb176ab958b414a935a7a01302001895048006241a9a5591dd6d240089c810e12ce184440c856884b12ac055ea720e597122a0d2d65b2a5dce1ade700494664a876553628203357b110321952142739b01605ac7a4698cb8ab371a568b9c548c265ac51169a000a15c4845ca55ddcd808d12558c06641ed04e28a0569b2daf2296b1a3295ee5049249252b80776aed8f9022222244444408e1286d50ea2448121730b6e96ad46f871940d140c8ae751730019a132a8b449933ad2ac401908a5323c2b9c00a862d59364ba4c13cdb5b3e124d4200d0290f06ad32044ae6eef14048730c2254e4198ae9770ae72942d1358774b346a2d10044228ab3112c8049a03b342bc018913a189d34c2c2955b5b9a4d3ca8d25e2d5b60a53c6022224664f8b940000178454a7730c9224e08084c31671550b258c8e6f2b4c60ed274af71c1a1e214943881110a01a208400881d32cd3e3592409d3ae382b1240c9a4ac03b0b45c82b9c9088830acd172422cd404446aab430f204268af16c528b40d6194f092272b674f8ad6f0632f5282406b148d4448aaee2eed13110aa8acc062458372f1468c0580962f93516c74b22978b49796d28088d4d1400230ab811112c1a2bc9b0c5248128c2d0345e11bda1ba4b45382365b0420cf706658ccf00000426642c252b492d4e3006b2c46d398364eb0695680b028aee810c204698814ac657555311111444777860532043925a10478bc87bb1693a64cab2986ac228367942566659215400dc859999110444dc08c570c9e01a90661e918f2d629d16af209cada6ea3058c6e6a87352aeca22a20e00907310a6e4c2050296340d90596e566a934f7966b59290b52930b300254d2bca2991290b199a22088b301908434d391820cc635b54da944523adbe22e5cc3460941000c4a604003129412001894a11000c4a884003129252080062524424355661157780a32880231749a8b0645a510696923ab758432798bab84c9617b860d5589911d95cc9dc0c8615181c056da925288dd46264c99e28561b224651e058362554411762237703211684070965451046a98375b8237b6a9a45ba99ba7c00958d9106169c9dc08c455199e2402586e910e8a1d6e5ccaa555d9262169e00825366441167753327702311584479a00a6199b45289a76b8327b5a95ba46b580018d4959045d51819dc0c8451e11eb0d6406aa20ed9e50aa25158b2ca56e62df0000032532a95301111658627849a0137146705ab179b3584268623a945cb03864628600cd0a995445a2128a115ddd00c84151da2de416866f16689b212f1e2c93298d9c66e2005352644166872674144a03210576578495c0b4964a321b87913872a3a5b6989c8200cd15958461650088999591e80c8450960a19c0dc6e6a9e96272d2a59611ef25eee52284800008cc969ae9804445e0ced5e1270148850c4150def1e18ace9261645aa881a265962883358644265065490312257471019b338a0c49768a5692b5ab46864a5774010d95d6c4519008915640c8456e9a0a15c0dc5a2e4d522adcb0d522a529e59f055546b9b3340213304214402100021a789a625734605a35cc294b76811869b4328507b19869412057ca23356970686622822254a855041339b816240a5c391ab8625417a96b78c795c4ab97920195118ce55c01dc1129a198084cd45085d216190e5e1dac965669f2ec94a6246a084bb578997232103310221001465a90c768323b4149b78015a62c3c3a1760678598842156221c910a581d1102d9a4094944d6418c608dc52d96821f2eb0e5d2eb0549a5eb0906ae4f260 []
private def s13 : State := ⟨[6176,1348,802,225,31],(readVec13 [0x8844406121088842420a0a10488213801900c106043009802a805202841410a04500a601220908480a2411108844412141090842,0xd00610304180492048824110c08502901440a104a02480c80622c01480a08502280540194049024212089024806301110]),(selectMasks 0x1fcfe843fffdaa730f80 initialPairs)⟩
private def t13 := readTree 610 0x92120018949242001a12002210802222001a14980008a08006888008884008882008a5260080412981000c4a82100484400344400544200544100582400342400542100564000493480008c8000b408006c0800b401008c0100aa8000b18000920800708800908400908200898000b108007048009e40cd8895d069155980c842622ccd5e4119096a91e706e2dd2a63054f2d85971c859d22044400544200544100582400342400542100563408006c0800ac0200ac0100aa8000aa4000b208006a0800aa0400aa0100a98000b10800690800a90100b088007e4cd955c951198c0c4901c20d645599514ac5e26b28649f2e20e69ada11e491a9f844100542800542400542100543401008c0100aa8000b18000909000908800908400908200898000b05000904800904200889000a88800a88400be49944d8889dc5601a2411e684e2c810ca099ee4190c694e994056a5cf15d85056de1042400542100522a8000aa4000b208006a0800aa0400aa0100a98000b10800690800a90100b08800688800a88400a88200b048007e52d59ca61111da1e9aa2814c70e8055264192aca40d66ca1c46a1adcc89e0d958851c9a3084b74684a97a3933357177796659b294848262032105327b6390c4b0a1c8ab7258149ab5c24c86a761c59c64b0141000d1100111080111040110a4930200189520800688800c88400c88200d10800690800a90100b08800688800a88400a88200b04800684800a84200bc5111149598461d694cb1c000c845a802d12545a258ca5e2f2a0c969ee6d0e171e291e6d9640904003444006442006441006884003484005480805844003444005442005441005824003424005421005e2888ca22cae666463004628a07140832692f4ca5370c4b530f6b04ce430ed6cf2904224003222003221003220803244002a42002a40402a24002a22002a21002a20802a14002a12002a10802f10009482552707655111693a825130b795498134627a588743a0906b226b40c7a4284241000d11001910801910401a21000d21001520201611000d11001510801510401609000d0900150840178a20a1cab92ab35528b38009913450622382ca33c0a949bd1d0c5ce263dc35e2b1dcac4120800688800c88400c88200d10800690800a90100b08800688800a88400a88200b04800684800a84200bc54a2a2b22bbbc30319990189400991855b3bd63cda430a9092b4624aa54322c54e5a430e66ca8ca2ee8ca80642e052147652ed148cae31312a8d4426b1682750b8c8f4260080412a41000e11001210801210401221000e09001208401211000d11001510801510401609000d09001508401581000fca5401008244888445d9a1884cc14e6890c00b1c59a121d6af2565aae1d215cc65950ac525a0063366485515032110427035765604987c2ab8259a1743a896934855a47221d95551088c80c85590082615d26e0de9858dc6e2a50a9da84d205d951d0848004844004842004841004828004824004821004448005444005442005441005428005424005421005e312f10a74c20466002494eac633210d0a4346c8f6943246a764ee96acc4e8af4482001a22003221003220803442001a42002a40402c22001a22002a21002a20802c12001a12002a10802f11001314358421222662785ac72904016b63945b7a8743a9851a1b4080593c307e11080111040110a00110840110a493a115d9b3be1b00000008888899239199231254ac52860c1481dbd35d094a63429a34d9bab5e040ca3b9ab657088400a88200a85000a84800a84200aa5214003212003210803190555446686a95222284134470321013247565708bc2a81846397a36c489ba9579a5a67b8901802021480021420019108019104019090019084019c82aab33222901908398c3c2d2032caa313c9d4190cc524992da330a53b9088400a88200a85000a84800a84200aa622330e556ea4840884c0ccc416005d1aad48de20c5169072c12ae588d669c19e248181cd658a60cc8544b1cb3000000213332174122175b72986aa6402398024b99315ba37627185246c750587a34165ba61a514d6d9480000004888850d44450d88625ea9cc08a2704da2016d14a9d8e69851d2f019712d45d2e8844100448400342400442100442941000c4a4930200189488200b04800684800a84200a85442001a12003210803422001a1488200c248888d5598455ee681d1dea961810c6dde690880145b081a70d52e2a0d1ea6f1ac86ae18c62566052000644100622000064a64d44806488aab0e3329082b00ab580914e656c28f652c279660c4f3426d6514282003220803214003210803210434265516aa7267990321174789540401850c58326ca7b63a7283b4b9654a298584110401609000d0900150840150d325b38ba2a811aa8330b3021a108190bc4ab23025ac02e11dbc5489d323c9449a58c65513c4cc088200a85000a84800a84200a8516a65ededf28840cc480888415c05161aa2ccb15d065290e5c062c8e995cda024c597082029a66844100582400342400542100542a21000d09001908401a11000d0a4410061294820018900007863323278095bb111594cb2b15021a94c60815463a7924632587a37086a78a638a0151595c59218cc08c50c88e1019d82941de5d4491a06560eaa5a2505629de00454656511867403330231132237450801949a89a68275ba856b47947ab65798801480019104018882322b2b08baa11129c8190811b95c2200b4ac1b2bd45cd5b49a43c6264a0abd3410a0800c88200c85000c84200c84195599051d5489cc0c8408e08e16a405195e25d916e2992cc85296de451e59f044100582400342400542100542a21000d09001908401a11000d0b1130b2d3a4c3c9020a2a9aaa80109bc4a281528324da4c1d2dc38e360c59bd652493dd4624a0a0800c88200c85000c84200c8415d915e119814d100c499444c8c2e121e0321e964d8489d926a6d29e497295f049220802c12001a12002a10802b02001a9510800684800c84200d0880068666509d49aa9a04044440c95400deeb204d65081685f0dcb1916095ece11a585922ca1a9264850400644100642800642100642428a2428c86266d0e124772610b6e588b14a2c605228e406f4a8cea208d22f4220802a14002a12002a10802a16cbc37c7ba20122013330157006184a29823b76036a69147a38525724cb95041a508054990110401609000d0900150840150a8840034240064210068440034333330caaee2660426042aa018cf57086b29214eaca4d19428624d70749283042e374514282003220803214003210803215455448665228032168031295757a0a037489651263497c75b944a91872110401609000d0900150840150ca1ccca5b345082aa8088881a39a029345b928c4a84b0d51d25c613a639d145929b0e39bd5ca092441005428005424005421005429214003212003210803199995bb56a8682102221506611037a2728694913a8518c045b26373604a994870ac4834c5901104019090019084018c822332ab201c92a8190a10893a843354d042cc1bb539d21464b59caa3453abd088200c85000c84200c640005054e9404cda5e1ca6ad08ca02c10e18ee25869d4914c59c4145d8125945f8441005428005424005421005420a88ee8ed04464310d0aaa8220642106c500b82934eb53286e554f6d30d886f56c82b731c220802a14002a12002a10802a1775464a76862333310224957411023165893259010bc039b5b46a8c97a2645ac78a5418ab9211040150a0015090015084015082a932d3b2241193c41c421aa890190b58a3c4a8085204a5992b43d4dd34bc56249b62e5bc909080068480088420086524a080062524c0800625412001a12002a10802994a21000d09001908401a11000d0a4929108a964559a5c20ccd801c40c8518dc0d2820af095b16e9d260669461f2f0969ae5186e1658022437559a684a636640231915687220809504657a3b84c113789ab42b6a95b5416861c0001a81000d8100198020190844912332342ba0190808bab9c32834922e49a42bd0dd349a3c19542a5b455be0a4000c240002a4d90d90c15910888a1e468a12084129a422de552c58c5d8ea552cdd431e8ec95a305040064280064210063208684d62caaee510e2e06420a914f28a80d0c4b670434f2cc713434772972922b4d0c281003442001a1200321080321000032325b567b03255a998149796519308048aa8c8b431c72645261b3a270170ca6238c209000d090015084014cb453babca329a92abb093322120998118c482b251c3803d6095cc31d133a4ad8cadd252458cc3cd085000a84800a84200a64de9dd112f32c48110440444815c088d5a2a250569cc8d2cd2ec19e066897298219e68254a018a670824003424005421005329442001a12003210803422001a15066a2af090e8d3608e97256b6062505296066803132d9456af4c32cae99504a34e94ca2cb242900030903322567154438776615032106447683320a24a8157a9bc95b1ca86b7584c952958414100190a0019084018c8005198a8a303a989c3c95989419052d2a3041ba48db293b20caa33c82a54b03f0a0400d10800684800c84200c840026c5c8486a01111485524edf191501c54ea42220d8ae5c4e684a19c9c30aa982104a09000d09001508401581000d0a510800684800c84200d088006844000455316e948488891251021ce6a588d01d0060a21ad5eb0e4dd26d69946cc2dc315a864850400642800642100632f0aae8d0caa6642c0642e288602a06e13932c916a544c6f0372c4b14b50528f8281003442001a1200321080321032400325a2c43255778719c9615174a008488b4356219932a56b45b0670026938210a0015090015084014c85b53a222b9919a48cacb3320910190843a9cb351022c6093dcd64541bd8a9e5b3ca20c55c9104800684800a84200a65354ab9654da2080888192201938031ac513d8a33b02e2361c955c63929cd3dc29d884204c0ca0a0400d10800684800c84200c8418c89925ed618e2840c84051522825ca5ad1cd952e0464de15a8b155e4ae9e8584662155b3b0000002313321451221482ba769a49033870265a86ac172c39b441bc536c78097251b48a612824003424005421005604003429442001a12003210803422001a1046488755656a442223218111703210932b1456780ba28c6c753ab99a56c47bbc43a4c59789410a00190840188842aa234322aa193088190809b9b8ad484b42b5cd241a93932448d92e4b9353a40110800684800c84200c64119221d5595a510ccca04440c8404dce8516202ad22589d66eb25d5ad0a92adf149da284280054240054210053214b0d4c88ac24228eeeeeab08a44024669122eb0041920c8f3915664d462cb6d697908573528412001a12002a1080299a7b55489966c422102341043106103a759abc324a68359c526c1047b832018b74c3860760982981412001a12002a10802b02001a10b722b59c596a4426366544347837115032108169407612cba28583b9ca573a7694b8b7a699a7c85a010a0015090015084014c83a44ccb3239d19b523a22aaa8c1019083091a2ac504e5bb48dc3d216459bd091c5ace2b5cca09242100412924924924210051292490840184a4924a788aaad2ecce906a64ee206064348e01192c24ac197112cf484253470e8f34b6752cc368b28012a1a330b42c853d01188aa544a904380db5349943ae59c4b995b22b3d4da4bb41084cc868aa30ece046ee046228af14d2012914c0b064ec3534724f6d69654b08b3710c019a4233bb33aaa312819082414a99b48832d4d8d33c15cdb8cc53925ae1ad33d242000006886cd2c8022230b2e70e5287625020108d490ae7585724d2f4aeb820d2ea06cb691c32000ab8000ab0400ab0040ab0080aaa000aa6000aa2400aa2100aa2080ad1053524466116450321423877950a801c0b6a2498793a758236b51597661a847c1900019c0001982001980201980401950001930001912001910801910401a881ba912334cb228190829cc40835394e1630d1a42bdbd8a2135aa9a43322d3be0a1000c84200c440cd2195455a4ddde06100c84109ca1ce96815f2546591e1a06e6a4ead2e19156691a20508015421006220000686eea8e02230c730c52a64250208d08b4f70d468ae52f437606294ed2188b271028100aa8100321080319000023325a64b60244489798719ba5419503043a88b86724b153157269320a6790c26358e1402055402019084018c80002cd31921ad820a2992ac0c9423a1a88305425dc64bd18ab10b13c9d4bb02d8613b1c70e00010c80010c10010c02010c01010a80010a10010a04010a0101098001091000c84200c890010884010882011e50cd911154895980c48a5e401cd0ea10821686f2621eac70c56d1961e851a55f0421005133729115584802444082688027000002e6cb4ce49120b34ef6836704d4a712962c2592a743120cb53c21080289a554b228a9737167803334b5a45186503122607375a3b270c95b4a69181b984c946c565ca4418bc9e10840144a895889333a96001a344444452235155021785604b5205a83c9c47a891b197b6c612baa427337b6a9e18040218020215000214200214080214020213000212200190840191200211080211040230a1b222a92b30228189338c38431a8822b554a394a9d1459bca514c29245bbc084200a252482694891845196d5e215d98cd5e92680c8454e0ec241d886c332b124d5ed1ab25c9d216f130ae1a7050801542100622066c4b22a8cd0c88ac0642048f12e675140971752436ceb34a246b6992a2af710028100aa81003210803190644656522548411185380312063718746b102aba89865347aa53789594c94297b5861402055402019084018c80002cb110992d8199a90aac248c35b9aa030541ddc54bb122d0a10bcad13b0060bb1450c01010a80010a10010a04010a0101098001091000c84200c890010884010882011641a14899c6115548c0c841910dcd6e59c8166a184ea69e1246569222d44a6d9f04210051292490840184a19bc33c94232a9808a84cbcc82301891250ca9d180b22dd625bb416534be45c3652ac5cbe5bcc0a1000c84200c4614d9a9d11541d249880c4946440aa0d8192e732295d0a1ce9658ede10ae5e9d2005080154210062206708aa4a8c732c8d0062450c32ce6a1214e18ae308c575528d496af66e8b9130028100aa810032108031900096b5611383078853254291c73a8540605b1448472a3896596253a86016270b7a861402055402019084018c821cbab22aa33844321b301893c8943104844ae63dd1aa5b090b1d3a5a40cb52aca430a80010a10010a04010a0101098001091000c84200c8900108840108820114465c4455c8899201da240c6891a128a40c4a16c165d8e5cd51a959d0dd1496c5f849ba55478a422222255155666738883446609310a726506585046831489abc139b4792cb6a9c1773ba8a622edd4a5aa4cc0000004c8cc5094444518b0631ea9d810ee006ca0e54d26dc949aa551d65818f12d6451aa04924210051292490840184bbbbc6135aaca60808888211a01181c2d130a23bd84928b4c91c5a5631dd4e24d8ab9b542d634c084200c241e9955105580cd9051c0c8548c8e1020296126d19d4e05e865a325a925dac4a5608421006124044080f2e22023554d0c7322aa274515092e510c40ea268ec94862e0d4a6ea810421080309000023325c65b60111183793a8749b2a5149020831b8b839257a46457a69065790c36258e1402055402019084018c82a2112c30b24819b4cbc81908a9a9bc8405143a5d5c2b6253bc0d4b55a24b95b52c30a0101098001091000c84200c890010884010882010e40ccc0015294948088a261c64e9d0870da05022da2d689a652dd5acc295e4d6590210421005130c86c4f9762044422022806c0688150af496a434c4854b960e7032c86d30e12c303386e08732c2108028969a83b79baa10111033230427000046285a74c13a760136a6b74715892893459c1592ba804599810840144a492421006131110ca92ef448402440826802618af42d8490d016cf2b462a9847367368ad343024e7735202108030909758441650668359032112437680409816b64a29358973b5aa25c4728a577a10840184b8d508c80358ac1494129b3a1184d24aa3c54411883b2a4b0864bbd0a8b183d084200c24119a5d5d091959445cc9ce80c49254e05da42e418228c951c6a29ca16db296ea25218500815500806421006320c88cecf32a8a86650f100642046a27092f4139570f0ca8582ce36b57088a254d04280404260004244003210803224004221004220804395a5073766b8091806914322a845c95b1ac160163749808374bc495720360257c10840144b4d43bd94d4a2000000a11a091b8888931c2d4388263b0e3b235d929cd43e1955acc102925d4a84e092421005129240728e8d318d0aa64650428688aed62064216e4a81883298b4b6f4d13658d346e3256cb0394d7513821080309033254a8456348879760321041186735a92072bb97486a51a685b2a46a3956c748210840184821a42a3b8ab4323334b89a8190814134c9e3d284dad98a3d344ab8a45252c1d5a515c5084200c2410da15dd55190088a29a0e40c852844a60142e16b2dea150da6e4dad06ce499a95ee2284c000848800642100644800844200844100862866e88cd02caa605101320642b0e91526c0128cb6c2f1254e5563944b682734b6a90c210802899c7c4443c91024411011302702330a568a72b41a7434a6b70195b8322685905076989572931961084014484354231a434ba223cccab999b8b93028903d0a481a3dd1e359d22c610c1535ab64a5c291c5ccc084200a2505da42d32ab26481b30cca4b9bb88908190c153b4db80c82d5c61e2b4253a51e44d1b922da612cd098001091000c84200c890010884010882010c418c89aa15510c8d1cdc0c841c5551c29a6895120da1ec5aa606e0a99071add5f84924921080289528477770531340000002222224904666a8ed52a022cb2772b9858946cf08514ecf1740c958504e77402440032108032240042210042208042944445665793826221035502134a7728564b069b015c2b3973518c2a86859a4a31768610840144b113c42dd008888211a211c0000149b2d30c8a4815be2129c23539c2ba5b18b92a5d4415384a084200a2621e192e2d0044440000018e08889a4d6a950c404a49a5f25a8551cd19ead5cf0502de2195ca5842100512e910d382e6e80444400aab22ce288820a474f6a4030e92f0d831694d26c279576550c795275693421080289481192e11ce65c5555444444592c888188c29c945418b2672ab11e4e2d1da2ce12e94c6611e165842100612d06ecb30ca8022044a46e0624ca088212775749874f0d36af3499126a2856d0eb042440032108032240042210042208042953355564a24054766660312280110693c85ab8b6847994271ab374534796ac57e316c9dc92b00000004c8cdc904445d4da25aaae240ce245ea105c94dac914db189d417250915ac6704921080289491999b2ab4bd3921113808002c52209201b0a9501d22c0d8ac33ce55c5e3d4cdbb0449ba64b4a084200c2411105d95489a44da15cd5cc0c48056126952c0ab15cc5a6a2cdeea19c9da530a29a184210061222224848f34000054447706b32b4cc06430b097068558ed6e86d3420e2e0b6c8f0424400321080322400422100422080429000033365490222249b8719368ac21805634287652191597a47b0a4750b54367e10840144c2aba3cd48089098199a22333338109ac03d082a3245a33c928c4b9655c5a11ce2d4db3c7084200a26e52a2cc9dd800000444448d88d109661ea170405652dd4ccae5922b0d92b0a281d818e8ae48421005120ce90a9044c0066608a88ad02d32a062454e6268f12a5712b08d432ed1378b94ce957957324423b5da8c445800000118998a409110ae64a35531a861a495c3cc8bad1359a0bad63062ba89bc413d0088400e88200e45260080712908401590001c8a49282800742100622a30001e11001e12001e10801e10401d4a29aca23308b42a8113908190a4995482d8120d35364c3a541be2d9ab5bb8dc2d345a45108800f09000f08400f08200e840cd0a55984594dddd240c844a61e2681e442da896d216a312c91b16cd699951ea0884200784100782800742100642000022a9263406670f0e522a6865080ac2714d0a25248f52ccf44172ea134ca300421003c20803a1080319043425661650777850321123478870a95176b69258ab3a85346b7b69a425a967e210401e0a001d084018c822213ab308ac494ac3198190894a499da0300db43392d5c5bd642c63e3aca52c3b43105000e84200c4400031154c4d2c1ce5505560a5a9c5a61482150dee15c92a6ce84ad891e402c70c59220421006448008442008441008426666c8d0853126aaaa4c880c0e255082a08a6e02c5613178ac8f5252d90706f4964351182108028959544a96a7316668033348541588103122860637598670b418ab975a9b2c79c45a37c441b2a9610840144a48ccd96696022689d089c55955d8ddc490010a096ccdc6e32c452a5b2d9422a65a90e0f256b265842100612000ea4ca62b608a24444d09270e3382480cd07751694af2c6a29344c0e65416e1042108030907396754445601366262703129134512a0c79484c58752ba73896bb5918287ab58210840191200211080211040210a53355574a84630460877003125741167b3a025ab997c96948612c364829874b25821500019108019104018cb99bbab221242a81893ad0cb0431883a48532c125141c4d2a14b395a380a6696824ac0000008428862a42664d2d12f54f700c87268d17042ae6c25296ae0cb6c5342a2f453821080209b7425c76bb3700000011111136242336721396895aac401182903cb883867ab52264753579607b9a24536cac10840104a492490840144a49210803094911112b32b99b3c20c0a082b4aa820995c882c156031dbe5452b238ccbd2c665b59cd11b5bcca000006ac6b53602222ce8cd0e53463024d000d44312c6f84a96a8f2d8a06ae80b28751022080a89474425566115785888003603211284800a499516ab6375298b93c7ac64763a427a95881104018480000a20bbcab81899c2224314c8d29921801245dd4358a9b953b49bd863b285228e44084200c240e5199549901dd14950c0c498645e15c241a1eb150da1c8e4a9222d2ce9530869610421006120e682caa4d61108acaa60624428f12b014024b36a74ed9693468c34f66d2f8c92f082108030905448a6a51546422265166390321082729634cb804a7b3165a9b79a1765894534ba7858c11040204d239abab3111d9d44402aa8230820949b3c02c1b282943350a49c0bca5d5e1e15cd10cdbc8084200a26f1ef098a6404888144ddc04d800068e129c649d881ea57184ec9d194d5ae062c118d66421165842100512d37078f395420222066466084e0008c50b4e242696ec06d4d8e8e2b1251268b340b9573008b330210802895495b7ba874676111120333645442225031276c313b540208ac0c5ab4c6798a9b759a4a98b28c99c10840144a058ccc59a874b6111426366653552220312049716b0562ca7a9b385794b6738ab98c443a659489a1104020482232b42b9bc951101aacb418109bd40892b2405304dcac4939b2c60da6361ba2dd2440f770c52d48800000028488264a2226ca2f915516c0696e024e92a873704a4d52a7120c8a76a426d3c333c22455ca5a9911290d19983c3088bac48190a33a901b018a4d5063d424de2c53e2dcc32dce435a51088200e252484200a252490840184d22e3adb2d1c4888888911111020239d3c289130403d4b4b1a465ca29d344d8aa4dd39c6349084200c241dd199549910cd1495240c4a85e04e54dd98142969a4a6ca922251d6252c861e004210061200006a6eee02236ed70c52a82d4257208b1703046f2a8ea62c8074c812e86af8210803090000a9653156049122222b849337c151b2407832a854a5796b9146a670021c976584110402049111323421c5bbbab9b22034c0289948a0b82594831d84c64bb22d41d4b5bad1618d445084200a266e1add5d488948da0459110cce0048c29850850e02a72a19e551ee5962ad55c712cdea2384210051390d1568aef700000022222284c6487926f48cb20251298f0b426934c446d56b0a0ea0c64972821080289044899ac8755611152663664342227031208a9716b442905a9a7358cb3c7ab68c453b649a89410840104a492490840144a4068844b114ac8cef4eeeac22a334713206420a2f63290f24196d358a690f67156d84796899184d6b4021080309054457576164945666771733032102a2697343680b98a8156a4b9a715987a4c34b52988c18cd59911c51d4c9dde0620290880c85a695ee00d0c9902c0aa61c6a0716ed6a5e7130655a48421005132e96a34eae6caab0ef0508c88666c046234c0b0907340130c4974b193624ec4e96b449674d32c2108028986674838459502553773770624631602138549570647078b94c6ba51324ac9b162a5ba8a3198981084014485d212d08ab24001b3021a2239ad3bb901908cd3b245d83c8b13e1e2b4a542d6415c12db4c2d4e4e01531074c6ac084aaaeeeef6466888ccc04831722ace0609076cb646eb533458c34578b8e629315382484200a252c4412dbbe3932032230109102ca8c98218d1db24942b82e55cd8e1ba154cbd5b09c1462b8d5e4d0132a4948c2b66e66a22aecc2e06420b0886d12d4e0d3742586b049516f74b36d450e914210802896846977932210331220214061014a857a193c32a68167a5c949356008b2439b28b0705499010840144acd3358cd4a2000001209a109b0910a9c3d463102632932a2dd8b9cd46118d5bcc583a14b84a0eeeb0b698d09860c888126660caa424cea06430522946ea610d7372d6b1498237538d6eb48f8b44f402491b108969955a24a26654044c5d19dde2900c872c6640612dc9401d60da92d2b0e18dae52ad589e9680421005120e75370ac8ac64c6c302282eae445006420f068c38ee521715936b588b168d54c98b6a9931284ab2bb3b4c2411911508088a22199c340118acd33960aa184e06243a5d63b52c5cac35ad1c5bcc084200a25331952508a4a8429aa8039a43344201908a39c2c833410dd663a564d955cabd92cb4db63a49016e4549110aa46aa26ce6e2c0642134c88b120e250999572268f4acc556b12d4d108003 []
private def s12 : State := ⟨[1348,802,225,31],(readVec13 [0x6103041810c02600aa01480a1050428114029804882421202890444221110485042421090608284127003401900c406103041810,0x1240640311600a405082821408a01500650124090848224092018c04442211101848422210908282841220850308144091c00c80,0x6803081820c0249024412088604281480a20508250]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t12 := readTree 4 0xc0400312805803 []
private def s11 : State := ⟨[1348,802,225,31],(readVec13 [0x6013005500a405082821408a014c02441210901448222110888242821210848304142093801a00c806203081820c086023009802,0xb005202841410a04500a8032809204842411204900c602221108880c242111084841414209104281840a2048e006403081820c08,0x3401840c1060124812209044302140a405102841280920320188]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t11 := readTree 298 0x300403b0020108a006920c00720900711488201c2521400221080211498000889000888400888200885221002a20802a14002a10802a0c002a09002b200022a000729000728400730040228040761a40004640005610005608005a008046008055400058c00048480048420048410044c0005828004821004448005f206ec44a89328b4cc0643731020a94e52c058c08346b96f0f4630a6c90e86b8c4ad6f10210802a0c002a09002a9000728400730040228040739520011508011a008045008118c00048480048420048410044c0005828004821004448005442005441005428005f266c4ea88aacc6a0642490027260ac920ce8e2557318f303756cf4b9530d4ad0900224002221002220802194a4001ca1001ca0401ca0101c85224003221003220803244002a40402a24002a21002a20802a14002a10802a0c002a09002e10000885a334436086666111792a667120b9844085817ba35294367b52357a0c345a249539011200191080191040192200152020151200151080151040150a00150840150600150480170c144953d9c818aa8120b3d2a2940452349c58bc993281083c2b0acd3951848341c10a1001cc01008a0101c6517194896e92c00000048891444518cc625eaa0c1ca244920c852d65a9f2f00c59c2d919672d50d8680442004441004421004330a4596a2e96e6000000222224ea44886642679134d4c06325005906906682eb73448f6a0d2a94ecf36ab6ec9602140022108021149250201412ac673122d98d6880000002222246c447268452b50f46042e6c24b88a968b6772d4f1832104f0156d298f18936028100a099677696aa5a8b308335a141075747674a603212103b179309acb8ca796b4825456b8145c296c45428aa414080504a2412c8cc99400000009110a208ac99b352bd5b8312200acb3219c5ad59448dc38142d62498b8c61d00a866d8d68e8d10000000222246c4470696c4b34f4700426c24af0a048b66ec935783218c5363138f9169502485000a84200a83000a82400a841dc8915a51a164024d9814d5ce85c0c85205ad5e80492cb225f0e51b16a169a6c60ae9ae932126842800542100541800541200542ece452e8d0b4a11100aca0ee2806426c290b4f205704192366cb2957095236468d58f92d20214002a10802a0c002a09002a1a65994486650887800156642203213174803482a4b958a0c1937a596752159bc67b4b298e10480384a48420082526000222100222080219498020104a4120114120056400043292505000904200845460002424002421002420802214a8020104a99b2aaa08a44bb18510190c4cbb81a98128ca2d5459423b24d313e3252b0e438a5b445006644c9028ccaa064302b2ea6612e40a04cd08f371482f5364c96a274c894cf8432a323423a811a8190b8884d3a4024d304549433ab21a94e2192da9c3b12cd3f1090009084009082008665112c959859d658cdc00c86150c00d25d5892f1861f2a494c69d4ab12c6a1a99e161884200484100482100432e6e84caeacc910c800642683000274d64a124cf5350ab295024f92d6ad08b096f044208024140024108021903342856117564369995803212479786303901b405c6a2756b8b94a7895b15a6154a78a20a00120840108a2221128bab343a01bccd401908bb3b48229d128123059d0dc2a9cbc55c54a2c3e14c3460e00022a80022a40022a04022a01022c80022c02022c010229800230420088820228840238415d0445c000dd0a5a18d0a6a1028c841c48699661e550e254591d2d4140ec5f041201141200522aaa8ccd31526c2cc406648882aa20624e40c54a8aace0d71431374e9073575290f26f69632f130209008a09002914066ecd2f48d0aa010900acab2922240624e430b672630c8b6195694d0f33174287538c52b6984d38260008a40408a20808a21008a103318542245663099288031218649873a079026ab57a95145789ab364c62b57ca4840d6e9dd62a90000909dd9d554586519980c84d2419ed5c5d2c32264e2e9969ac859509d2b216b2066804420044410042204cc66a9428aa00eeee111112accd294d14a046242ef512d6c6860b892549796350f346f2a970b42936b50220802210802114aaab4cd0537498001262e8eef12d1128aae806244c20ef8ac10c58914b73566830772e94d27596a329155031b34cca44528003a90bcca2208bab5401909a92064b200cc5c35b9e351253ae0d2bab53d90c5e4e084200825283852240a4667b31737719349156545a88c613200a97c9b86312ac2168b5904784c9b75c2769a64b4a58a8065d0dd6ea5ad20e0ca155559dcd92aec48c01a0a2d51d586b2858552a4821f210e6e5099e4f02a704120114120052286688f52cb34a60b0aa0eee1090500642d230b4e68608cf40a2d042d56f36a54497913697392c249214002210802114980008890008882008652600804129320002094924a0a00120840108a8c00048480048420048410044281594002d888a28d5423221e504c209c54a45009d9f29f2a618d2d261686ce25698918ec2403752246684589345032115698900602927b867438a59174385aba7c3416a2514802120012108012104010c819a13ab308cac1cd4a3819093b4c3b185008258b4592ba4e3c2dd22ce60ac35aa5444108400908200904200865cdd09599d9552195000c84d060004e568982dd5da269caea6d206b2319650a52da1084100482800482100432066852acc22ae906eea930064248cf136606e03140d6d124b69952f568b582b502a98d18414002410802110000a53223324650444525578919b14851073473c307a385a2b69c24856168926aba9628e31716aa91a652d961e665e2191c80c48d466e2941dc2a5982c3108e1dad450b0d150c9e88592587000115400115200115080115008116400116080116010116008114c0011488011480811448011441011e20cf4222c8000ae8a53074b6b1224406420cc81912c6e8b48f2b0637072ec97430021400889a66644495aab79b07270044656602313b17502650684a98499a8b753c72b5898327b1aa931896162ad96ed868808888000004d8444d4d21e695080a1ac6c95d104e5d629ad840f260de40da9c6a56787845587779644000127555568b866843012394605a4b56b5744093b8b12ca86a32ca1913ca728937a0129d72d994ce894440888044440d8000d4d1e2694c8591ac0b0e950918f229d6e5e4602e319c6e5a6ca908aa8668b95a70007496666555224741852032137b056a562698051b7483ba9cc18724a4c4931a91274a411200111040108a49248e4aa0cdee5de4404444400000dc888d5a128d4582ca48dd48514d225aaded8322632d8311de290a78488011480811448011441011420000b2b586886a0a7064444f1236b48644218ea80ece330696d4ca724350c763388cb14214008890000466a2226508221111a95879370b321130a862428b59674aa51394679547a0b95468c15ee05662880888804444e0000d4d19e6949886012541104e62995eded4c81e2984ee25e8c2509ca8b3245210122200000851113349674a83620b991b43714382a7b5c62850735605a8547819621e20edc925914001908888851555a1804e4e1c40ae056a6016b1a9d20ee485ae91f1a71d196ae689991557a44458b888470b3265677646031215068ba957540b8906375c1a2a6327b3ca423b9a249a1a59948ac652c0000004888d4444d8df0e31d29a14309a4492120d1e596ac4c1ed5ee9ae8e564e8678441004421004230a456f4366af6000000222224ea446684e790d294b2062c500507471882f4ac56ce6a19358c2e94b729950214002210802114b445574cc66d8880222220000046c446865902cb30f56e30084c04a688a2ac794d316f2e3701139264e69755c209a63549754b67007777061642a14391023159b8726a20435837bbc1a59b6484297868ca985ab59c22214629de50c1ddc10cc155891180c8451589ce56c2e9d01e9586a62dacd0a497229a5224048420082524924922c1d115b2ddc408808888111101b00024d3d2b0e14a310195c2e259d2cbe346081cb63c4b1c01bad0132246aacc88d845010700aaa034ec0269250514b738a18a8588c2756f963146f6ec2f14784d2c023311150003b230bb85550908a1cc2c30abcd2b1809903219a4bc53ca58e13cd5a85a4094914cd526f152e0ee8a0ccca02a44890024668a2ed7416d133912356879750e4b538930aeae48d2c2c5b0cb31d1011110000009a888b1a43cd2ba100c280b532209b2c4db992d8413cc51abc9d34b02508c6ca00ad4933332eceef0ab111482460546f2f70a3182082c0a8c57599526f678b5696148d3801988a3d952a33324aa131333ad93a528189425d4b39983c8830e062bca455a4d2965ad145bdc64e0ccceef735360006a8e6e8c6844ab14406422a9018ecc04f5371276393514b649528a742c924af3401993b248a232aac2a2ac4ccc3b144538301908d43ae498245822d65cba0d133b5d141de61b4a354d00eeec22a96748a52044c9108cb5292eaeb1604266d805516f5234e018a876d56a509373988b6c3318944210802094888850d0aaaf366e066acc2ccf2aee82940642530276c094ce4a098182d53970e773517572aaf5314025352d2ddd930881111008881a8031a4bc532c1948b2a025931259d4b3c2c48983a9c9843d4a09249254000e50800e50080e32940c00709508201c252492494a0007490007484007481007480407290376225449945a660032136489180407a2962c94a1358b7c7ab185b4865c526b782248003a42003a40803a402039099a13b2ab322019093204009a9ab23b22de153cc0bcc0dd1ac0cd3423cba121001d20401d20101c650894d1198459551808c4d16601c8982505559ece26931eb22e6b1ae5c616d1f090200e90080e220486ab4c2ce8810046268cb0f04c0f20c8963634472ecf43125355312a94ef448040709029433566115847377502312546787090a93180b168a25c49b9857a4bc56b14a68200ce155d99d95d1010900c8455a1290d42a419326de6c86a1719e0aa4eadec4a5a08033428568166554a254888403211477a98a30b0665069c21b4a78b4a29c7935cb27958a0721888aa0446dd54ad6c6aa8250e705d5e8800108622daa130d961d950d25ce5b158c6305222177a65a5798827094666604131725486b2930758b08093a4b17c694a53c82ac96b38e1cdd09a95d61912190151c0c84d1460028de60a40ae6dea15195a1246d6a9af0a45a184aaa44b68bb85990872076174032134759509aba04b6ac8b71c832656581276373462158e12220e66d1125e949dd58095919808c4d505c08612da25003308e5e96dc95aa6ae2855dae6484667b878554737788246445652326601321570845a29680a50c639b14caba8732b1a91bc2a9b9814200394020388d2acddb440a9000000111109b08899a54bd2b18092b20a12a261bcd5ac340834bcb4413bc9dc4c0a0101c25aec9d29e2108440444408881100014d9a54e92dc60ad2431a2990f166ca29e457026ae10dc14e2706c5733729668751101111022203600033474ab9a56314256c0836254423b79a586b781098ab7ac987a21250800e50080e228e4aa0cd8a59a4404444400000d8888cd5e12a5945c2d648d94530d225ead89c322e32ded18e90a70a5571933820222201111380003346a9a5724218053524136b95a8767b80976b6819b3508e14020384b33125b8c43800000091142888a1cd21d343a849348dc249e4559338b82293d2b29aa418c80a8c8aa9351530001664ef2f782ccb6e06428b5220eed8cb4b7597092624d30e5830787165492c24a8001ca0101c45281800e12a1040384a438ce445962236c885111028888012a6642d12900e0a43156d6b926f4ad290f94f34d74e4324291108c3b2aad3c80039b35b018a212b284b41150ad8d55db9a44b39cdc44bc9c0d2440e6e84d4aeb0c890c80a8e064268ea300146f05205737508cad09236b54d78522d042222113b0bb2abd01ad444281908aa3485c025c10832a41bcd5e31cbc5135e294dd4300222444a000e7431560444ef290d28d60a712482e82406b0ecf74a775292d958b746a118519b5ab341081111008888300019a3d4d2b3a10b041b229209d2cc33ca8844393c5c829c480a0101c2529219a2a5649c08958599d45dcc408c516180ad921da4ec2462569e948dee62ab1144dea400a2334a518564697888879996a777543023116a2b8c90079386b4455ac16bb27ac935c24ba649811200104a64000454000e50800e32a0600384a84100e12a0a00104a8c000484800484200484100442a90001250003a48003a42003a802012402039881bb112a24ca2d330190db22c48c023d14b1602509ae5bc3d18c2aa41ae4b5be124001d21001d40100920101c84cd89d51155980c84951d0228cc15a0052c4a2a5f1e606e99e9e61585c08480048420048410043206684eacc232b073328e06424a8ed30ec7402162d164b894ef0b7295396b0a950042100242080211034425661655786778032134654798740850b95a61a38272197a856a1b92c97c20a0010480005528891099a8459a8aac3ca4980b5b2a065d1414463e2891ca39aa30d3c921b430466a228c14d08aae2ee52d311046200ac88f136791224aa98f50c16d934f06cf72956b18284007093962c5445966000756878647744710321356810b83a4c624147c259ba8895ab7ca9b589ab9215111565ee19a419a59800cdd155120520600c84965dac05141162a1a9c66b0acee46a324aeb1e0b2e88 []
private def s10 : State := ⟨[6145,1348,802,225,31],(readVec13 [0x8444212105050824410a0610288123801900c206083021804a805202841410a044c0244121089044422111048504242109060828,0x1a00c20608300924091048221810a052028814209404901900c45802901420a08502280528092048424112048c04442211090]),(selectMasks 0x1fcfe9c3fffdaa730380 initialPairs)⟩
private def t10 := readTree 792 0x242400341400e41200e4140034291040384a44400312921000c4a4941000c4a4a8001ca4001cc08006a0801ca0401ca5222002a21002a20802c12001a12002a10802c0a001a0a002a09002c9700005640005610005a040036040056010055400055200059040035040055020054c0005884003484005844003f2066c44ae8348aacc06423311666af208c04aa1548f383716e95318246f8c8cb6ed8910221002a20802c12001a12002a10802c0a001a0a002a09002c1640005610005a040036040056010055400055200059040035040055020054c0005884003484005844003444005f266caae4acc88026460e8ac106a908c4eb45032f96375384f0c3529342ca90ef8412001a12002a10802c0a001a0a002a09002a90007302001a8200728100751520011a040035040115020115200059040035040055020054c0005884003484005844003444005442005441005f266ce4a88aacc6a0642e01127088ac4cac2944f183723654f3198a90f67348c2b00302001a8200728100719490480144c82001a82002a81002a60002c42001a42002c22001a22002a21002a20802c12001a12002a10802c0a001a0a002f95408006a08022a040226429d000294ccd510222487221950e4480e2d82c92a5d586865d9096699d1d4d9084218640011a040035040115020114266c848aacc06422810066ae8caecb64f30394924350f650b28c72b0ce8e8209002899040035040055020054c0005884003484005844003444005442005441005824003424005421005814003414005f332f748ccf62a64c026414b0c32860c30a386168a54c4f470a80e55293694ef0d00209002899040035040055020054c0005884003484005844003444005442005441005824003424005421005814003414005f2c66a888c2caa684ee00642280e072d048cb5657314f82d3037458b0f698752b6a9082810070949281002a60002a44002a42002a24002a22002a21002a20802a14002a12002a10802a0c002a0a002a09002f153455566767483573271030321697004a51256098ab468197b42a2a3841c78a543b968b79014080153000152200152100151200151100151080151040150a00150900150840150600150500150480178b22ab2b2202999803018909398239caa5aca02948b5d43c4b0bd521c36341253ac10a0400a98000a91000a90800a89000a88800a88400a88200a85000a84800a84200a83000a82800a82400bc40d49991195400d1025c0c8485d255806191691b1e4eaca0624dcaada2554e29ead2185020054c0005488005484005448005444005442005441005428005424005421005418005414005412005e370c94ef531272c4a986420e0339146b86f092610f14b2c96c42ea2854c4c80aac90824c080062524c0005884003484005844003444005442005441005824003424005421005814003414005412005d2a41000c4cc1ac223308a3bacdb91b8001908b3804b25d20e2c5a5b14c51ba2c11bdad4e1451e34d2c490c08022240951d1985d61d8808c4592cd412a502e4215d8e0a945e564a0c60d30a196a59f84c0005884003484005844003444005442005441005824003424005421005814003414005412005d28a90ccacae89332640440625061248ca317881658a36c6f5156eb082cf486d52e2f310260002c42001a42002c22001a22002a21002a20802c12001a12002a10802c0a001a0a002a09002e910b0cb91143742a8aa16226285974a203605617716b8a34bc9550b39487480c29307518c13000152200152100151200151100151080151040150a0015090015084015060015050015048017481a0ab112d234ab32bcc481890b3d4801bd896206145c4e1a52b9d2b0a642d944b25bc5098000b10800690800b08800688800a88400a88200b04800684800a84200b02800682800a82400ba6221e66e99714f0c10840c84065a9150e1600a6b1e7183086d9cd145a951c8e6ca129eca384941000c4a52000e60400350400e50200e42a21000d21001611000d11001510801510401609000d09001508401605000d0500150480170a520800625111149598459d4170cac000c845ee00d2a5451a7018ea5f20ade494ee2a09b1191eb2a164090200e1288872caa2ec00604622a40409352f0ea8caf06c43528ed062c7390b2d6914ef821a23132a88bb0019481908aa840263b0d4db22a11bcd45c5951cb3b5c59cc23c342110800690800b08800688800a88400a88200b04800684800a84200b02800682800a82400b86e9664ccdac0c85810854069e8a196430d0ecc2486da115c529d5a0a1b251e560924e2060400350400e50200e32a21000d21001611000d11001510801510401609000d09001508401605000d05001504801708000199aa5cb0111112a3ac38cca410a8341b61d40b2a3dd4baa55c8b51188583d2311c6110800690800b08800688800a88400a88200b04800684800a84200b02800682800a82400b858cceaa9998044541c901049a55c40e0e9a69cae532149261d72d06dcd4d09a2960850200e12aa162ab30dd809859801105c48945d45e24108cf05a4164a9e8ae0305e194e69d2e60eeb19551ef2e5a90488005484005448005444005442005441005428005424005421005418005414005412005c288cca2ac00106acca064232640e964c32118ca9674af148e434f3086b368f4afc24c0800625442001a42002c22001a22002a21002a20802c12001a12002a10802c0a001a0a002a09002e152080062524a81000c4bb8a9c2334922000009915b04d38b44b8223b58d461a91d093adcae442a532da400eaca8a66920426604300cf0e6a352c04ea922d0b24d0892ed248f308e0034b1c2ab92200994a08bc332c0182012151b8cc5d1c9635ba5b352d2bba022264c64d48648e0b2c90e8037025534e0a6c5490a648130d4a312c26a46f022221c2b308801c481188db2812232885233c99564291c52cdbdd4644ba3c33e010d2ea226a028a048674e48510c02e133036d2a474eaec90756b92b02d42f0442001a42002c22001a22002a21002a20802c12001a12002a10802c0a001a0a002a09002e18887a9b559a1032401110326a43541880b550973ba6724c279436ab97168c177b18412200152100151200151100151080151040150a00150900150840150600150500150480170a2232b112c8003193bb81892b9883a48a950459445b29d0ca4d432e5a1b54a3b441110800690800b08800688800a88400a88200b04800684800a84200b02800682800a82400b86024226a5696c4888844451d8e8094841d229a11450edd71a681a5d4ee27022c18c61849254000e52000e50800e50200e4291200151100151080151040150a00150900150840150600150500150480168a4924a50003a48003a42003a41003a4080394843313aa208a2cb301908ac99d324480b0162825bc29954954bc5d45a33b5aa63c42124001d21001d20801d20401c84d98895115580c848c201d9049d915591e8c6da245e62e8d525e6151e615d890800e90400e90200e3204cc668aa22ac0a04622530f4cf520366c0b70492d4e92f1746d0a84a8ed568fc48200748100711055434661645460231122989008746b35a506378591734189b47a8a6297a847c24080384812a42358b3a84b011889249c139b80dc23a8655b64a9c5c30dab4a133d2d2a3f10508c6caa22ec80046e046224a1210d36c348b370b064f695346cf68f8ce94b094b0c04218bab31132ac4c4cd42302092c1cd5584a900ae033a0ce5598ba59d5bb4291de31bb470e00010c80010c20010c10010c02010a80010a40010a10010a04011241050cd9548959804c8dc6a5e9260c290180972e1ea60652e986d5092195f15f0448005444005442005441005428005424005421005418005414005412005a2228aac6a88c13532084440e042637124a0e2b172860b4792ed170f46d8c972f8c48ace91c224002a22002a21002a20802a14002a12002a10802a0c002a0a002a09002a90007284007281007690002442542601111157268a8739b7a1370c840518408a52463b93529a66415a927b06918e14200394080388a489000a88800a88400a88200a85000a84800a84200a83000a82800a82400b452420002228ab7744244450af0e738c847008123656c106e8b74d2eb287544c632aec0d4318014b19a2a88b1b93a0118893abc004a98de582c5953b24d4a45b1ba34a52b423f000004448b29406666ed70e328e4a6360c5105514a8f722cca835226b4120f68c6508284004281004114555244661163463300321178a30057a415b54632794829a8cb826c7958b67948011200151100151080151040150a00150900150840150600150500150480168a222bbb33a49c191128301893c8099258320c9035acd3e4439add29d4a52342d42c2089000a88800a88400a88200a85000a84800a84200a83000a82800a82400b451291e59ca1cc04540ccc180c4895a04d180662e26af261d492ac9d9d31694da92d662050200e12b311714a30d6000000048885044450dd0d565aea9d82ca58495e64156451ce308da92e230eddd0ea120298448005444005442005441005428005424005421005418005414005412005a2eef33066844062604240802ad56c864f20b274a17096250e350c84e3572c508eb270c249224002a22002a21002a20802a14002a12002a10802a0c002a0a002a09002d14911d055598895e00004e6a14c0c489242e11a9949ec1b159cc56e2a4f1e46131e5e2d2ad640000024524993203233aa687195b7831a0359b659a8742b5136642a151b04276064286000008895194e808cce21e1c671910c6024c9ad4ad821d644e851d6a6e8a95d0188e18448005444005442005441005428005424005421005418005414005412005a2a88d50cac8906f04044a60624d0610496b142e1256722ae94cf4c32b9294b2e98f30c224002a22002a21002a20802a14002a12002a10802a0c002a0a002a09002d10444626515677633317914903212835374c4b60704ab9185bc2a526a97a8487a9b9858a11200151100151080151040150a00150900150840150600150500150480168ba232b115ac1b844151ca3018929b0c1a62039554001535ac23cb28bd8ca5a4ab5c3c4089000a88800a88400a88200a85000a84800a84200a83000a82800a82400b45565621e4e8e8880c4c084804061295d8c9641219da2d41c6e8d8a5126adda249f16d0e3049252000e50800e50200e33333256b510d780d0f1000e28c66ecceaae292064249060b276c514b19214e2ac9956396e4c946b94f62894b5c28400728100711457264c76c700000011112352223863441958aa3b011254249b942938b5764a87a62b70c86653a1830a414080384d34d55b5c3814112803a349b22cbac3a581908ca938498355c514455c9e3a0bb0a5aa31e4a9e0b262d10932b3522c523c00019994114b2cccb2c322401893898493584a5bc5621435aa450badbd4e0ad52be58ca53088400a88200a85000a84800a84200a83000a82800a82400b041d158955a218e2564dd0dc0c48918624301d4a85d41592e1b28e9e60ac528e6d129620442005441005428005424005421005418005414005412005834d76cd338ee244042202a0c0b087465042b22b52e8b860e16d14842c8f013194f6d8651824a4001ca0401c46599b132d6ccc04444400000d08cc918915a629e9ec6011a4e6d9a4540cb2169d28972e07299f09155c29850200e126f08c7654a00000022224e4446ea688330d556a402290472929926cf496e506cac16aea98e2b81383491662ad1a0000000888a3122132919a0c4bd53da820942432b841c293cd1b35e4a54d8a909d9d8500921000c4a4a08006252604003129412001a12002a10802c0a001a0a002a09002b14a11000c4a8840031294199942c8d2b33d8332a3000a021094b6059c19c565ab385ca28b94520cbad96634a9d39d634b00ce866aad2d0946b2f20462ca531400e273166b80b174c48e284e3750c8f144896b0c0000549b21aa1862e2111143c899424108352c840adbcaa58b1d5b1bcaa5a3b033d132460000153644884b412cac66470f236aed062043290811156a8e4d52664b6c352ec18946c91c02421340b2abba94b8b98190b2a4db9a02034402abe1c10d3cb0c5314d15ca59a54ac40e00022a40023408006a08022a04022c20023208006c08023108006908023440cd88955c512580c84a11d214c0c815410596c61ea5b25e871ae2a5ce5ed91f082400342400542100581400341400541200562570f26d35516ccac222228ea8880a472e0c2e296600cf4626b134578a534d18e50ad31489172c412001a12002a10802c0a001a0a002a09002b19999884b14cab02314000002312225786a35402979281558a637b4a61c16a74bc3843c9972c609a10a00150900150840150600150500150480158b5c5daba90a50120a0000010a891361cd41a04c3b132d1ad3038bd924c528c3a4c2618cd3aa04c0981000c4a824003424005421005814003414005412005629422001894454226579b863273331116054032195038144302ca87105a67c8b9ab5976c862ab4b94a8b941595492862580cc5140c86101cdd168ca02406d6906e61ca8d9209a696e165d1f8884003484011220330aa2c4e900c6664806a4b2c2688126b758e0d7424c8f1452e3178e690e314f04412001a12002a10802c0a001a0a002a09002b1a98a75744653233345156892220321710435a932046b08bc9a741168c75abc9687ab56b49010a00150900150840150600150500150480158b3323a2aa530aaac19439b88881892101ac33a882dd8449dbcc25115b542533cdcd2454c710d154ce372b806866b60f4c52eccf0a9296c0462284721050d561078816f8d2a3712f78834eb38a4d88f50260400312a09000d09001508401605000d0500150480158a508800625442001894a41000c481a214ab42b2a5bbaabb8b0190934be52018c85c235844d11a43898b2c61565225cd5ac6004a6688ecb268520462e2832c010c749470a091256aec250f2ad70f8e8b2cf45a22313aa8ab20199b408190aa1b9cc205861303295bad348cc10de3d5425d443b4200000242b96d740482930b06538a8e8740324f10ecc10b227744ecb68326d56e0c290c03aaba33322ab19a0c8190b8991c0ae348258202b493b2d424d41b8d43c5a94c401108006908022441191e1d5595a5114cce0440c8584c8e8501602b122416a1d66c99ec9b12692e5ede22082400342400542100581400341400541200562ce74b2ccf15570444220912808e24a0a6424372d12d54926108e6b969670f8a0f68d9759724214002a12002a10802a0c002a0a002a09002b10746622594a7557586768331880312273156430802b04ab9a1a6b9458495ab7a949388c69012492428005424005421005418005414005412005629287c9567c888ab912222211111030364a45231208068760b51b367a95c44c3a79795ba9a59419600d10a5859561ddd4580c84a251d61d30816414131a4dc84d86ea2cd9d6ad2a5a0004742671655788285193032175648a9340068645b053921a7867b21a2cb4c379a58400d115d5da1a10d8d994d600c85c4c98965002ae82d226695a11c45e24a91eee128562042800542400542100541800541400541200562f293048acc6c2ac8e2e80266602644a80ce0751906b4f63496cf24b2c5512356b78912b1c214002a12002a10802a0c002a0a002a09002b1b4946ba8138c021330000021222597aa46c30548251c52c61963ba7849871a786349867209210a0015090015084015060015050015048015894ad4a425c481a0a000001a989938b5623a03141d24929b05add30c0cbae1b8d5acc52e0480a5ada6610c45c0005d511d2048885e45d90148cdaa0091a0a46e6b10560f1eaded718d9f2a56932928042800542400542100541800541400541200562ce82ecca862026444af0e2a0624d060a6492f6c140511568328f350b6312992956b0c6611e0c2c2180000008889291129c21a0b3d4d5bc82093132a403210abc1d59d5ca439c52ca95984f09214002a12002a10802a0c002a0a002a09002b107b42259986b402633315117aa77032196533810c729b52a60cab574c6849b8cab548a44c69410a0015090015084015060015050015048015884ba9123a334141c0b08ad2aa8190bca1b40aca905813255ca1b3e1dbc4d653dd2a5445085000a84800a84200a83000a82800a82400ac49d262a4da80cc4c0001910589c5694ed8c1ddacb0a194b10e28646166926022912022041200e12924924924920900289482402225249249249111089585995e600a4ccd800c86c4e80d291c09a70a6723195c6e96df2291ee945a151e1648025334666885382402316118740027a36b509c9967845928457a3794b54165a9800090cd5859d101d9c08c4c55e2489a1c191022ae559e86e25e9acaa50529652d6000355224616485606694032114798a5b0a70b925c5b89a35147378c6a2c8c3486c948600001a594d10d429e68888a1e454e2a084009912a2d1d2ce8654655e99a5d40dcac0d8a30043422691156647277709950321653789a408920b426ca7b8a59a3c84bb457613c685b78e0000126d0444dd4229e850d21a4acda9908061e47142305e90ed6495caa55a8092cc4d523800009233354a0875222a879145686210b08234398c37b52a1174a969a75053410a638800000dd4505cc2258c4ea1a490ca68c82c21d15662329d458d085d29d5a4185282d4620333351652a779a3888452966041212780c6363860c59709bc52491a9145ab4b3a54b378b9000002d9451054d8225cc4ceae1e492964cc82c2290dae2329945ed089d45a705e41d00596407000135400135200135080135020136400136080136010134c0013488013448013441013442013d2066ca4a8288acc0642824f3506070ea0c18b7492e3134b04e64f2c2d148d6af8380008aa0008a90008a84008a81008b20008b04008b00808a60008a44008a24008a20808a21008e909962754114566032115283a7940980166c0c3a45b287b3875284664a576b57c1c000219000218200218040215000214800214200214080213000212200211200211080211040210a0021084023ca19b112a222ab301908cb83c819a54120212c558c4e453e0d92c5b31abc4b2be082400a251a48e1ee5201d59c92aa884548895120054e4c5e840ac0e9082295cae51b31a6e1ed59d0da72231a804120051390947265314062660000042824442902ead758c60a8a046f06ee42997305491356cd158922a9522740209002894824022251250dd0aeaac048880000050c44450d5a1e9d880d5807209546a6d2e9c8cf1a6e22f251d28e644a786010085400085200085080085020084c0008488008448008442008441008428008421008c206c4a228eaccc1206422e8b312c6af002c40b4f1529076556492d46ea9748f420900289482402225243552284a4665a0693900318674716603212ca9095406b24c546a7718c95ab1b73a8b3895c87cb89e130004d22004d12004d10404d10804d481b2d1488a332b93923201908c22bcd001c4d0e05e4941bb21db22bd345adbc62c420980022910022890022882022884022a45d508a0445cde82a01cc24998e528e11401085c6c6e6a1d0d595a609e552d8cf06105400085200085080085020084c0008488008448008442008441008428008421008b2066c44e28aacc6480642f0a3314606b240cc0ae9136f568334f4568b9094c8f829998a86a6cb00072487886337b64724556032114503893868990b5c72614cab2a67b5a93274751cb45a410480144cdb1522c338003aa199b32b2c43a208190930981b48455a4d0c3d24c12dadc3c95ae23d6363a4c0924120051290480444a49249442279a33895033630155046105212163854430b23878b1c975ab66c879aa7bc494768acb9604110042aaccc0dee09d646998c89202068a9224c1d1459644d52cc725d01a0df8546645541167004379858032119720296a30519cb85b436a8783ab726c5647899b486015108946591d1dd84ce600c8485d5ccd016026b2ea6944d21a1aadd691ae1a1261a184c001348801344801344101344201352a668a2ac4cc8e60e2ed1006254812f106a612ac8542d56516334ea8f74b853088ed0c260008a44008a24008a20808a21008a919641113233278073208809a5c2742a89b00413717563b42ac659891c6468c53b418614200214080213000212200211200211080211040210a00210840224c99b43a2aab3186288190b8820541c9894ab5dc955c396243cb23d4542a335a3f082400a26a228a6e1cddd900ccc158445159140c4891d5ce2cc2ea2415a89226dad5e6aa13192a5ac5a6584120051354f49146562044402220860000e6cf22b14c4642e820ac73312ec50b46b8f68af788d08f568d3020900289b7ab59722254838482455017333647940136a60185b023792c9c0487615a97a1b4cb4c8a6a22989c1111a99e1f2e8a5488a599821e64e61d155a008c46e8b1900a55a31241421d2cc5cc56b0d2de29e056d5aa049209002894824022252492492492176b1115227c35a0a864902785a334490412816c2c908763a5b69750c7152963b8186015118d8455d2008c4548a591c169c30225221d9650ea4dca18edda52a15d85a65445486708230321513189a48049760b0925436a7628579c24a738576a7a1d4d9491445a8a54900c845902628d601c727028d61d891ce5295adedd259ae1f80668345576505220231a421276407109cb648598263793a8573b6684a59877a0090cd945914d55808c4515e9d08268216ce42e24a9059e1b292db099d26dde844445665186508838015032161378a044068a29c99b5132672359a74b6b57942758400000849729d50090522e60c6689190ec021c993055e2d5e52a44de996c0d9d418961802449a563a5642162577202133589177408b90404bc6a185b3c7b6a14c9b2568c95861111095995d9222244c0c8494de0251504825a282a596084e4699ee1298d51e2e000335264169584486650321154787a303860420bb99a215b87a964c9639ba55788002110999469a914d4ccd9a5200c84855ce652c218241ef16aca1065e1e96c9052b16dda30084429686564a466351198032125373714b010bca450a9a28347b8967a2c54658b7588130004d22004d12004d10404d10804d4a32aa12308c2d2801c8b8190b219053aa043a0da8544349ab994354dcac8db3bd4420980022910022890022882022884022a4255000188dc9e01d8860668e8b108626c0500dd5cdd4dad0ab15a625831ed5b116104c00084880084480084420084410084280084210087288884aa22acd00a6620c06434e7070088ae0a2d65132f464a54d71392923748cf308209002895aa9785879088680026533255544420312173480a305b64a9ab2b95a716618c9b714923a674898104801449d5cc9d4bba81393802b208a222299a80944c0b1058825c9b9d25a2ce4153655abd61c28b5ac1cd082400a242e9325845691c015d419da08a20e1d2dc08c46e49590821b06af2261cdae516926b1cced2964f1678492490480144a412011129249520023da55544891111088889a29bb56294898483d294429ba304e5a1cc35ba5e030dc0410ca107084ac2caa0eea02c606436808f20f125584b162c70f274372c50d6b46ae892b0400003ad12138149088b4349d8d19309844224c3dca5133a9a3952934853a880aa4108888b2ca30d0806672caea06422c04772690f54a014f2ad4250a5172f1696f0c98ed1000004d212292043a8888b5c3c9a141c309830ad4c65bda154a9caa3d3153b00e0130c40910026890026882026884026870d831691dd1a62221d908d4564022e68b0b1ca2dd90e2c6958c50dd2404e99c052104880114480114410114420114288684aac22ca133320ac064228e53012970a214f756ca64f06ed684d4a6d588f0b08244004224004221004220804214004210804314384226715660277101503216504790a4c827a26b1398b53a8b94b45a693c685b78410480144bdba08cac1ab2a8033933999a33a301188cad2849b8d1e403592d44a3da134124e3a1455cda4b082400a262185651154001d0d488a1ccd8e1d20084c66e809e24d52c16b2251c59ee987196f1d20a9a596604120051290480444a491db1cd4abc5c80911000001a88a30bd1929021c8a420e3e1bcdb2c52b3c54b4d5ac614104802222d34484805440006d072b6b4ee406310b2303673456ce8c68f344c080c8e10000004d31229204328888d3c3c9d9461c09810ac846253b124a9baa5d324bb05130c209100268900268820268840268511108985594c1618cc0c84861dd4c12c09aa529584e62615eda921e46925d5f048801144801144101144201142e8884ecacca810c0660642e2865072960ec14b430cb452eb0732570942922af82440042240042210042208042140042108043104442271566325063303217a46183849a20b0699a7385571b98c25644b7b957c1241200513198f4716ad600000022226a44446ae7294d5124023305172c46d6a950ea68ed4806eae6982ae13420900289588557490007423339722128746031259861038925986aac475b764ba114b65473b99a68e10480144bc2151dc1a8088880001a91111ac1ca5353ce2884b93acb61b5c253aaa341d218dc430158491355332c2f6000e68cccae710a8448eb00642294604d5312e41156ec97426b782ead8508f18b88b382482400a25209008894434566511680009387595947777220321698a0754c76120b1a9b563ca8438abcb24a18942c59812200211200211080211040210a00210840218a32229288d28011c4a81908b39a04ca6428b0539431cbb92cd455adc1b253abe082400a2655e629a9400090e0ca484452211c084d4dd180de865a031f26b16d0a952ddb150ae186da4041200512b918cf2d75202222000048466648c4b0f74d224211074ac74a651286cf68e5572f81282861282492482400a25209008894924844468d6dddda2d201111d56559810ca8a124ac5a029f2c401ced8a724e16eb0ea445b15db1e5800009122254a0875111a8793451686130c8124298b2b5a3374a969075452430a62840000289ccd1c21d888a1a4509860c842d64dce62b25d29451ce95d901a9482d4a00000041457374303313525a82197b66325908a48bb3a4825791aa1423c1b0907566c488251108985d956814cc05dac0c8685d0ec0d200a70915725862aee1daa709951699e162044801344101344201332088922ec706d0806664aad20a2544e26ab2985606c196d375122d50ee35890ce930e714224008a20808a21008991855111622277517a729900943b358799606041280bcba873464a9747c6132c562318811200211080211040210a00210840214ba22294b9bc9c2031baaa83031093989c282505cbe5a4dab51311cc54b421c2e0bd0ac5082400a25556de65ee80245cd0ee08488891124058d8f080d49166d142926c5aa05adea22971dc6a2629260412005124e49363496022220000084648864e6d0b352ea2105082ce2cd46952b650e768a78e5207576613020900289482402225269b986a8a1cb902111000002422225473a3641059827615512653ac87b47b9a8794b8936c3096112004d10404d10804cc83b29138b2328022019bc019090a1aa1c2d3c92604b4b8d44534abcb5428da45b41089002288202288402265555489051198c21d04c00c8484da60c1542092d19add06a269e1aea5d6a566120044800844200844100842800842100852f66c44e28aac0460068ae0642286ad01172b64f944b49318f34c316c92b9498c904241200512e552712aae06cc6c9130b386aa88820462f04cc9014b0080a3792f675242f4c4768f7382eb493020900289a7897a65a2303342225656554447023119806328954b47c057a196b675ca8a3b84819b94901241200513534c5492b4ae000666222ed0cccc92a806424b500e2d0d64b37509370f93698e4e8796a3894b893820900289a66a58580085422237577748546031214379026a75096b8a41b9519b8a3ab68423a67c48e10480144b3c4333a2229024c8291060e18abd28118b514ac94403b255a5abd41e618dab9c5cb55a5624a092090028948240222556d5dd18452241028d19c899619928c08c453280895581c6dda7229922e4ee2a72cd65f2967126844800844200844100842800842100852ca6ac4c829140c48006ae06434a6e2900b8b2c312515296ee4694d789036eaf2d0420900289baa897b570673700235328884442031219a6470a589b4786c28b1c5315c769a4a25699469010480144c44c2d292332000209ade189999a44200b94950b02c31dd1640351a2dbce0dcaa3bb414d3d5cb0f8f8ec4e96d6022222000004e6444868ed3643314b4a632059004c9299726f0ad4475096cce356b178e863582492482400a2520900889492474670f14452892a322280aaaa06c0c2451420ae6ca1059037386d53698f4f9368ec692ca770f30222212b34ab0012bb9c8190b0b881bc245450205dcab4b944929b461a522cb38ac10888826b06ee00c6acac0c2427240eb488a301012f4c4a74f732f035692c6a9047040000532898a9303bc90915d4249e0cabc12042d1bb041dd9a8a14b4a2d33a3810d130c510666a30a4488e708c80aa0cf20c24514280ae746105773952b508ec292f56c72ce6b36b1c5ddda39b231a4cd55544cc3a102891908d04e5dd4384b9863c092a632d1b329ab19243b4708820108500108420106591119d845d55c189400cd25c0c8458a170252411856a328edea48a2add6e131ce126da30412005132aac8cb88e00c286ee2f103466448c0246a8500f006ace52137433788a635937174a94f8c52d3020900289c7543662aa501222000001431115365978bac282045401c696199a537a2b37a548813753b46b29a10480144e23365288a444990113a999bb2323b2ab01908bac11d351be0829004b4aa5c3d25c4d645a4dd3cacf0920900289478a7447118932022563c36476654754032115a0263aac641090b4b7958ac78c39b8b6539b6c5b9c10480144cdbcad1540000a3199b2ab0a38a38189123ac01ba83495c533a65490d5bc34e2a31ad64248082400a24ece28d18e2c0000048884d0444d20d4a9aa315c0a14855e6584e6ae19d1271ee9e6e103102508b59632a45700000012221431116356778c9aa54307254213878047162597a36bca996356c2b4709e12482400a2520900889ab33aaab00228422b624144496969861750093725483a9a011a2318b653c67cb85576768b4c929a11040210a0021084020c8088cad0039b8c330111452434a4e1b1b1120d4500a8c3dbcd229dbcbb05ae101a843082400a24e169e1661999989044414889112004c8dd24184096ad29a520d5ee96e6a0eb15ec661ed240412005126a88c2ca4b3402ee2700008c8290d1460244b134e0c98927506f714cb624d78e52b492f796b2c53335d51ccb902091039b8189a89ca23810ac2b1213bb3054e4a18dac561c5a3e544a9e234e54c09249209002894824022252493999b4c0bbd25c2a22123c2aa84b02908d1a5a81b2833d43e184940e5d394a465da314d6354a4c008684cccaa88eeea7120642c302f70e00b4d740b72712e4d247490534a98a98310402ca930b223bc1438b98190b0a2c539aa0034592061c90d3c31cb54ad5a55aa44c1000014ca464b6c0ef2e222950926658af02804226ec11188ca5752728b4ceec16556eb140a322cabbbb5518c19912b22309813dc01814a58b0bd265412c1db24b402a9d624bd55ac7008882ce530d46006660caf04e0a25448272b6980ed26748f0a2d45734eb76270d2af18d1c2140042108041108b3110005b43424401b165226827ac734516350210693c628794579b83a84a59ca0c918e10480144e34d512cc28291a8088881180011c13a35540da8a383d4c63b8924ac1b59b22dcb2c11ca0418cc082400a26221e955125c000669a9990cc85205600c49ed941a60e12d65413121ecb1868b1e6c4f1e4ddad668482400a2458daade222ad555555c0098d8dc8ea0c6501082d641985c632060f1e4a92e90e6f08e91a708b1670412005132b52828ee60ec806660acac4ac8a0642290e4e7506128f530ad3502cb74244b16c9937892020900289a69aa78879900082455257823236268043115b40359703a89697ab8751b22614c392b6c4c85c69a12090028948a4228995bac05767700615336154446032125837c043052974ac9b6185ba7c1ab8c68b4a399769e10480144b2b12542a40003a0c88ad1abacba30190924b980b1e2dd448634545a13bcab15c64a5365bc90924120051290480444a494180559cc43d3891111088888182b24d49b1289040542aa53e21bcdc1a33de33e204b03d8c900000e8686e152c2230d24ea2c4d02416a9093115286ea46e34a6d207602a6f43a4a1130b2ab02b1980c4019090a9a1c05a5938532ae3b0c4d44d3b249bcdbd62c10222200f3770a244458cf4d948c7312f86480a3741280890e50ac70eb4a2e612c2b41100222112caab30132b099d0a0190c0bdbb19d05092e064c62b453cc1b213dd5d23dac3085001084201045d4d489dd199408d9025226100c85d04c5a4296a09c161ae2e524c6d6aca19711eb122041200512e972b34a80aaca082440c2c68c820462f3450a500f3880f5626d158d4ae866996d25136b2020900289a163171a9a8244444922203696738502751a5904b23067aca507183bc36518cc74b38918b49410480144a4120111392f09538a77202222200006846648cf4b457082610e758cd82ac5269568f72b13010536412421400421080411875482116540633005676603211875343904a6814246b7a9b7259ba8579a8c9880122080909492a000928100911482400a2540c0092090089150820242542200909510802424625888b044510d80cdcc2eeec025d521ceacd8481486230b2a165195e58d31a9d26d186caa50b88175674447192c7a493923505066c39a8228b4c82b4073a19579a176a8a46011048820d12194559000d9dd640c84608825e9214226f1ad64c6919f0e6995d10da94ada0854648285556644772039938032151217a984807059c06b38ab69a264b7b37a44359178a10840204a6444636989778533255554634402318c310b514954069bc0a8a27a9768b762a827c187ba901c000219000218040215000214080213000211080211040220a19b112a0a3301909228c84ab9a1c012305c4d3bc289b54ab0d2a35bb8082400a26d468e8d228088880444410c0000e125adea1648544084e649f119e2e8d519ed9231618d2914a60412005502012231876a548f4000000444428622226e9316d4eb20246a037522d290ce746a90d716e86e6854ea5302482400a26695ed4f1991e8000000488850c4444dd262da9d4c049d605258a51b1229eccd632ae309d88e930278412005130af50caac0cc6c0046ee622348840624af348c0ee033897185508b672b0d53694764e29320209002891b1b7183193600063886842244443a602755a12908b204b7acac9468593c3c9b67791156a4196128100909482400a2540c009209008915082024246445dde61a1909995900d105488148dcf29812c449e01e30e552e961a72a8b246468d2e9a48444492716653a62513367032191258a8304006c5b7651398728ba94a9753b4c788210840204a222393b0d2a2b28019b14cb0190c3960a984a5cbd658561b340c92ba45ad0dc24bac4082400a26555e86a4818ce219d59c8891d180c8461410e2496a802d9ce245e851a54f1d11e2db2d638cc9bc763ca4000000111143222235461897aab653081b826872624359ba3596749415413b46098124120051290480444a49d191ca2555a91095496c2ece19d80c86b08542e11d61d40326da24e844da520dab1329246e50033465156a977761580321214947a97303607c6bc851a29285736584a85b467c00000c51b11a8088885e5d614e6daa509448200e08d2a1d145a64715ec6c19c1a9210466680a7b5822122210013114397915682b0864a1042a5a397b8c3b59623587c05c08810840204b999c13abac4a012a2221b49b8310d4488ab201b3983d5c65b24392dcd414dae51c8ac5082400a25a9ac51620154941a5980cdc9c9240c8452a4d58d828551eb25b12c49d6f260a92ee3121e404120051290480444da2a08cd5b560000001919baa2a3a14098bdcc031a4838d916312c3b54a2b464d3243ad4dc9084201024d655e4e9de804440008c88d1ae256a06070150090d55098a5ce61a9dec1a8af0608 []
private def s9 : State := ⟨[2084,6145,1348,802,225,31],(readVec13 [0x90848224091808884422121088842420a0a104882140c2050e006403041810c025402901420a084c0244121089044422090a0848,0x3401840c1060124812209044302140a405102841280920320188b005202841410a04500a501240]),(selectMasks 0x1fcfe943fffd28730380 initialPairs)⟩
private def t9 := readTree 610 0x484800625244400312921000c4a4a080062524981000c4a4a05000c4a5048006252508800625442001894948200189492a1a2aab30ccbe42213110190aa104325483acdc903b5e489c3d0d1e3a5c65b18bd2453470066c44ea34a88cc06422890f26610e0a8048d34ae3937136b0f58257876ad8afc29a9223343bab11b81908a0384ad4325caa5b25109bc4c11bacd0e3429c8b4524008a6a888cce30eb2c46e0642280e0ca9134900eac47536f0304634b2f5656b0d574d0c0910889a51a2b8a9ac034d882829454a0c3d3394349d02a3925b1cb9da1b95b48c11106a488cc228eea0046e064228c12109136834ad36d46492f6b046f6b538eb4d0b4d1000003335aa1aa183cc211113c48d35b910823b2b03e50c4a1d2dc5a9d0ca1c4a9a151b1470066854b1222cb0860eef772c06424aaed6e671202881439350b658d7314498cf436ac98d20044212b58b2bbc3b3c8c9819092a3cc9c2dc103d05861a30cdad55bb10e53589aa524450000042a42c82ac808429552ef0e72ac6874e0e14b170579168438c6b362a48d58c2f20c43240000320a90a90b20554a10a443c49a91d42184053ade33bdda096329cda892533448e0130c90920886000a2233726807b7159131945c84719a83014038376cb64592ca92b7652c7a295636a9220cd611989914c1240c4891c4265cd8c21a842195d224a84916569e9925695df020330220495ab53505a787192b1451b8383a2965c98760a413294705666473064a8400444009648962850aae118e645d50edc58100849022989624de15a8e4f1e981e0a10700011540011520011a040035040116400119040036040116010114c0011884003484011844003444011441011f2066c44ae8348aacc06422a93116660f208c4a1548f363916e9591225966b8ce9002120088949208852336000a226817906b6131974c249a618301430853c6b57492ac9b2567a9726c5053a921ccd099615990d8140c8491c60004e5a5e02ddaa965ca14aad2696d0da96515f0011152250025861964284793523a64431709204018b9752836ab85a697b871aa6284080cd9580881114d94161e245006ead44dd8dc90a9f20980c65661015a62950e58a1075554476866a813436955503428b2130015a6594604ca76238938a91779aba9261b7880f05ea90b2230088880444410c00010dd0d966eb18854424499c31a114ee2a5ced51f22a55e0d2ea4ca90502800625e6612969d66cc1456108ce19886210500c49d594c259228129810861ce6f04b15ee2a7128ede6ad680424011126ed056a88cc068006b0eeb0e06242d44810d2104cd292eb13635862f56b78944b377491824888316b2eb4d6c0a6a0c6cc07044e5308062432eac49881433721758796b4cf114b82970e8731958f4421400889bb539070296712011112522234a389b6801ab40249063c441a293558a79076565c877518e10900444b2c4b4a222bbd81120019ab3aab0190cb18905c402d326523d30cad3dc54d964c5ba0c38a490a05000c4a5048006252508800625442001894948200189043422877665574b9b67850321245b814309a0654650863a9c7b11973b48aacbc17ca68c0210cd9c59514e5808c4514a642821cc550dc2dc9a251699e2a455aee5a919e804645656118574083302311422374509301a469b8695827ba786ab459ba877b68000001190cc94c815550c91e246809d5040ef1655c5ee10e858a24c91aada2728258a18000044b612215a097524147893ca28a4304954276077b5681a32c165b93b8c36a16288016949a45911de49c5cc0c859616dcd50101a029224e4869e184e989f26aa55226080000972c3232a70a231115385949166a150c0b84ab788c7423596b3a52679474101628a000018c70850858c2aa4c84e21e2552e168d42029d2f25dd2cc4b19164ac50db1a240986384d0ee88b44cd0f20006b48a64a06250f22146ec0b48d6993662b0e52cb57125682f0a3291c01ca94338d322a0518c2819092a33d438605c524a264c18a93b1bcde0db4adab400980023108006908023088006888022882022c4cccde15895a55eec25458910104a0d32d00cd42a1ada672ad491c60499671e9e0669da30424011131110ed2e88d2f4466a044a8aaa80462ec82659124a0c940b60832d6f946b396f152c3142d2434c999a65a4b0000001909a1090a210b10890c2d3d34009ca9a1e4023c16534bda0a93db564ad33adcde05509302001894a05000c4a5048006252508800625191044e55e1d6181d9cc189412418484e5e1525c285eee2d2e4e9608996f20eb2a690c96b0e584366445515600387570321179202b64304c8a657831a62947a981c599687598580018d85115489d99c4dd25240c489155e29ac280a30152460deae44ddae2b20ea5a6d62074642255717640036318340321a45509847c027a2b538a9b6c1936148a7ca91b48b588152222b32c9d4c421111032831c8389d240902a3900b545c34abd9e53c92d9c64e1ba28dcc80d06844b22cc8f1310e6064228a8b6e095204c8c074b2c36f076ae24f074d950fc260008c42001a42008c22001a22008a20808b14866a8892d02cab64c4c10206428aea416670128caf54d316f833902f4579362f8b4d10300808d02001a8200899032500032967b0814920a31415855308b78643927b59726145aa6726707410900444c44291230cb2d9a3a01982ab23819093a0c81c430514dde3db620cd2d39e365350dbaadbc80accf10513260228e666ecacae8ca8ca0624521426d06f01218d8ea9744af1565895628b38f695344554ab8c42200012192b192919992a1283488d3b035381e2c254192b8b49dadd3c8ca5a16545e44e0a05000c4a5048006252508800625e4d08a6215590c954e84e81dc0c861c1969dd42c9711806a60dad2461a932f2e6c5532638065564717558613703212543483590b208a047861352917968ac7ab95984780215451908962645e1ccc0c48958da514c240aac329c611659c529a32cd5d2ade00444422651165900653893803212453709447a210b1838675ba98b5ac967a6847b6841659046195551c05de0e18d9880c4951cd1e02b18055e6cea26d30a58a2eaea4a96926284c001188400348401184400344401144101162e86844b0f2ac8600a7026c0642480c80c92f024f95030b46d72f752a8c36b5737108212008895866429455470275336b6617032187934036bc60258cb7198542aac1378ab9914a798812492579322ca55ab900000013231251111256784a240139631625a806462837b4a95a79b39b875bc98c0a0130004522004521004512004511004510404588c4088bd11a92c01bb05504b25ab92cd4480209b8a9d233c995e35c2990db1e4120c3085002225c99cd155699891522661e211c08c4d8442a4a9601d59a032e2924dd48d2712aca456da6384240111206844ca2ae890d0d77569432d4064248cf0f680b3440980f352a762d9670a78aa38e952d20259d3d15c81091000018a09998bc8ac232d38b105a11d4459ac0aa4d391bd04b5b61483ad4abcc0e8ab14f15320d120aaa0e26668f48d4026452c32a82a10af3810d6e5752950856f62c8f56c76d342536844b00ac9622274accae72eeaed4826404e6c3172af853182e1072a1491958d6a974c952e9934214008894853a9446757674926866180231371257200a60349b49998627a8a453bab81b55ab86109004448221d30b3aaad10292a142240118b3c48baa5e25d02984e151bc8db5b4a4b663b453c40941000c4a4981000c4a502800625282400312928440031222224b30a710e82884c80aacb2c0c4703680b232131457916c4e8794c6a8f936f946b4e2f4b2c000025a312920149088c3c49a035108985baad3bb4aa141b51420c9b449c5082b1420000062a6352ca0444422ae70e934108482e0ca565130f26cb496762b934d782ec0c631421a2393b30b2a9a9b018cd3819094042d4ba5db022a050bc2495b9b0c945652acb45ac516c66caace44ea800d048875540824e7021280674a4d4b596cae3308f0d372f96506e32b1c442001a42008c22001a22008a20808a922228956633758000193544041382cc0446226a30aa61ab54897759ca18bb9735b7b58a1090044483221c430bd4bac1102aaa1b350118cc2895a925b40504e23b0e1c59d394b65238cda3c348079952b5394044440222286000086c876f0b4c4e43216cc04a2926ad1946ad4e913092e68330613462a4bd4e63d00888800001b91111a21bc2b5d2430814493e265411daba4b539ad8cb09a81d4a584e0a05000c4a5048006252508800625442001894a41000c4800044529929904631888bca51b160a03cc2a8420b3d1adc91cb95d3293e5a54b1420e8866caaca60c0462a8042109506e860f252cae350ca48f524d72d12ce4022229ab38b2c32981188a311442620583cdb4d2b4398bc9a90d4554a3d2bc088e844cc30cab2006ca32064248ea8120944d6cb8c774392f14e712316af6914b04029a9348b2243b40c1819092c22bc3aa10482059cb0dd3c349b90db253ad4b3e08888b0ac44ca00a2f270606244806c0f099048356d16b2e2d4742b738f94f0f6b04000054a99929903ac0888933c4a513e238a030ac83db14a9c532459964ad1c35130c300aaa8c8c6eec5504668e6aa0426d52e2490aea0e1611628d51924d51679233883890c442001a42008c22001a22008a20808a90000a953325320768311117894a0c2c614057b5172596832ab44832695ab864163841090044481ba9130b322049b41c2ba3a819092c20cc4863935025adb0cd645439aca55de352a44093020018996998886a357000473122297411147357024569a801299187a5b476ac3b174a5bc638cb35269cb19e15ea561d9800190c8899ccc4d9d19c084d522440aa4d5a2a1aadd2455e291646e918aeb12e48a686584851a00039222239344437536097115642026a4ca7643879b5c19c8351ab8b75b6bc2962265999dc22d104911dad89494dc96494d468c010492da61da25c45ca0ee81316a70c0ea6b16e3152804924924924924924888844ad6e2cb0e04e666c00642a8c701497004d4852f832cb0f753702eb473832ad5731c0222c2b30b2a2b4501188a9151ba01ca86582a354c238bc0d1ccb5e313a3c2be00004664f286c684902b3260c82e0f147374a410a8462cf4ea9362824ce0b44f8294a2aab30c3ca2b91b81188a15383234d2c002ddb4190d23ca1cbd09e4c32562c100000b24a66886a0f0744444f122a116ec420e4894ed708a6d52226b2d530d478208c5142474422566816550263300103215474380947a26b825b617389aab19c89bcc6a549a68811e50cd5984554009408c4d1d182011d8c6e2545adca2a6ca692328565aa15e8034425961655077581803212434788706926bb05a963a7219618abcb7315a4a95820221095ac595de1d9e464c0c849591e64e16081e82c30d1866d6adc8729ac4d5292218000014415694130313387ab8729907532730c846385c48bc1452a925a916b617a06518a1111089a459955d018ea621c0c84529416012e09828971e6d8dc628e5ef04b24e922d6283333626770076451444765187a152006524859391b60c41b7ca8b498c629a3a9c39a7b4690128255388772072561444126185163005234a6b5b1c8941a978632a59090baac779ba5c478e040440cc1ed1685011da18a6c409509e461ce290ce18c150865d917295a4168df800002127a6718042585453970a39438206417b641859218a767b69ac31506917e1120045110045104044cc4430ba2b92aa2598553a919848189245655984404a2d8a5e4e2918bb0bcb5935614d33ac8085002224088a1959c5da6000cc155650a600d05a1c4d14caa6b06ec19d668e121a52af2c9c6d4aa1648424011129240888d0ac2ef0d26066eaab340642c86264b288540f380d34ed16259197315962a8ef6b18019a12b332a9abb81909248a43b8985035d02cc34b95143a4dc31a8c252bb0000176e4242f40ca82d0d26e0352b08616ae505502c842f4a68e72c654812a4fc0808b230198360c20243c4930812caa10bcb9e1d3dc1b0094a2352d45a509aa3f012cc222a000a8c3016aaa52e74d28f0e62c4a4210844730c8b4a7174f208d56810451e345db46201111008888180001a31a2bcdd63210b812dc302a89cd3e24323d1cc49b41e0d490ce0932944d4b106acaaf0666eceee8d08c406243080a7720e4b5216ed48b703242d7953428572f195383a25ad39baab3033302c1104088a43a4381099a49315a5042bb482e4c4a559bc1de55d623e4d0e2cf0924924400186a64446b432eb622222114f12877912280c0f84a40eed12a774c966a93590c9754c32402c29350b223ca148b98190c2b3aa49a820343025d1c90d3c31c10bdd54add23f0000134ec262a410a8424b09272436d048171464e1142b4e292c68caf36e6b44cf04223a11338b32ad0531809cb819092a4ad04240134a32dc39b0dd449bd448e4bbadb430137400702226aa0ee2aa6466924d61390eaf6868030294252cea6d0655990f2c0541100310a22cc42b08253a9ab3bab0121c8ac0d1b85b1a448546392b50cdc959e4d162d8c450890022888022882022649511e1a4458cd081800a1de609404514d01e52e6b04c0cda32951e6ea6e1b169aef1a284280111206472ee000a562ce0222aaab8d12967504c2866a521740d634b08f0e4729314826ae114212008894444335655697289502289988a023134261728468035cab009156b78ca9b7b7a415b158c121d22522718000ccda99969555489c45180c8625c4199d14ac81456ad259e3263292ecf1f2e6aae6804924924908b30aabd0bbb1181113a42b31811a4b0815ab51d2b858622bde454c54d9a6548bca3462c802066020eaae4404d670c9226b084927142af8b0640d5282f432f654ec60ae0f841b340aa21130018abbc8189129a203bb50413e324d9ae30d40d4adcdb2d3cda4000b2844ac22c80eed0672064248aeae6615043763534b068d68d2f518d230894d0001aa88a433932ca3ba114a94201890a1c33dcae450828411e23cd35ca65d31b55ae23450cacc88930732e00022668ac6aa0246ec304188d0b493956c52b4f790f6762526f0c54918224008a22008a2080899100011135b9ba2122235730587499068a24308051b2685736ca4975943a4c627c6a18810a0044482b30005989b303895511113c4ba182c20e5349201c64152db0bca09dacbdc9ab158440848022251110cd9455640d5a09e0a22081cc689a4421d1200d66e4b159c6ade8a272b05ad0ad62866677a498001142a837522b25845803129637503672906c75b3ac8948954abbc148a6b8b4921e9e916eec8408880444100001cd5ce45a291c8c85d0252f2625d4a1a8ea19158d546ce990e504cf6e8cb498a8f0ab042220c4464d34a02648ca0302e052d95960d4730979356e6874b5693172c2120088987ab8364554085122791619023137864452071085ac99a67b43c2a37a96b95cb58212228d6a5d32098088994559d8599111c55c08c4eea49d6258152d18025e960f04f1ed62b286e632d2884924799556a74788000333652556878664142b960312a720c53974654b40cb82b67a19c1a8c649acc8b9a1b5aa19599570692e0de8a9c0ccdd909dca15a00c8452628f190dd283182c09d46a12632d5c66316e6e7278b6667455a573003331488649161495499403217a200886a31b58cb54c9ab7289a7cb129c564972c5a031d4d06b0a8000000444495088950d5225eda8d502455c48e62409a96e9a051d8ee22acda1288c27048d8c4b71494e0017270aaaacd91092822ca06424f6614a2cd048e80e30f7591338744957272a2cf2944013b92b3162032224dddcac9bd43d440218928bb255bac86560b518c2e44d6191c33cc295ab4b0921000c4a504003129302001894a05000c4a504800625284400312a21000c4a4a41000c4c422113b43b2aa38129b2800190ba52d80a405932a12d49b3d5a488cb1d3c5e5cce354b47004866ad0ac9530b0046268c30f2041270f50e16e2a568d24cb48ecb698b48cf8012a19c28b5b2a1b12b0118da53b3c00141cbc85e45310caa38cab423d5a4aa53410666644b2cf2ce78888acea0843275080a86a4005195570ce32a2d2f6b505536c6e2d10000054d98a20ad04aaa9989bc4958b42b990214a3a03b9b4589d4a50adb1542e45230c5009284d42caaf3050e2e60642c8a90ee68a00d156a1672434f0c356c4f753868b130800001898d3b1d3811110c9aac2a4e04b128d829a414163c4a1b0d3ddd09b3a4ad38315c6028884d3700ed0c22e6e2ab27122a400c64eab69632408f298752cf161174ac74f6d490752053bbd2d99c41b32b9321888a8249490210dce434083819545bb5022d9e34c491a52de62bce4c4c0848022251a999132b32bcc0154002a39bb8210c988d3841b03935d954e2329cc5ae3a44a4d421d8ac8008c844eaaacc864a068e0642c8232b26e940e4085194e26d074d12f75116912b002b1b653b52d83a339ccac988a19a2e4280a15640bc881864e5845239dd2b12a35413cdc3949c134e13156b2529748608c80a6660cece2caace0624550286d5061728a172acf099424e5395038b4f38eb3c260400312a05000c4d1b9912a8554634b33348228b9b9cb9d0a1011a8b4598a4953640bd205c4e1dba4e402c5d65de2ce08480222415990952ad1cc0ce465a99480c8518620de5a81832328a546d1f14a8dd1ed6e165d6204865a87abc102220111034000368369157a46232164104a997937586b4a67a2585b38b0c32941290cea22166d814954185809c5e91105e808c4ed897192100e15026605e95a6f1e72e9a9f2de2f2a804924924924927444275b1c5668066536001032124956a084747cbbc68c9351827a3b9a21c35a849a68a0090cd5a1592616008c4d18861e41a4e1d01c31c54a91a5aa1e96cad6915d805445757916640657602311a8226974b30ba90648835974a1a781396c243a57c00002698891490191504445e24c906dd1c4c29641f1aea0b254e150d8aa18ee8592100000aab5435430745411117892a0643411207a5b9b763864251853c62b892809618400d10a585955e2214580c8491e5215e12c81641431a4dc84d86e9f1a2ad2a59f0047426716557882851930321745648a9340068605b53921a7867b21acbc349a580000005c6c8c96c15514486a124df18a568502a0d58222ce4492dd9195e69ecaa58610133350b92686937b441557771402963a0485436751919ab7624a829608cc8b8c5a75880044400dd64d5c4088ad9a2aae19264314c919c62c0c46162acd71d25c929309d81682285678153c0a36b72991902228588842107563394297b850484435b1697ca6cba10a3bba869010a0044489113aa888a9b852d000035dbb44a0b941d582135c8e1533042d3cca9a3d641a18e38450848022251110cd5956a190d5b008adde5c08c610705889d2f0d400e81e5461af2629a6e2a11e5630886a426c9403233011110200024624578ba9165317086568a51279ca43647b29a873940c3194210d2b30a6680488800000504450d50e19eea4d5c804d860a56261514e8acd1ade9e965866c2589444725a6667320323111548824879875032169a303814a4960c068c5a972b7a85bc5cb9c4b759a224e132aea640000004444908890e10d59eea4e18144d8a2d60154930de84da51e9d2a449c82584924924924924924929ca2aab53b33a41ab9938818190b2a380525b892b04da640b3d2149549c0e4551dcb462c8006a848cc2ceaa0e6e06422928f14ac10e0ca4f6d447363904743316a752d368fc21aaa12330c3ab8399381908aa33c02a304a452dd3411ba8d4c951b8dd9cb454c41000006886ad2ca044454f350e32a07043500848d6490f46b62922b2f4c696d2ea0c6510021a0aac31132a383bb94cb01892a41bd4da04481552de3450bc8b1da5633a14db5c34500466eeecd495060aaab2d0c042946a4a2ce0136f58f88d8851263728302b0654d316b140000112a48950088c3b5439cc82a09c205b410ae1143ad09c9a3d4b359ad3b03294200000262e44f404250c6d0c934048492a167064f16b0d22eb486f43278ae2d20a250800000998ae32930109144bd5c3a49e52924885bd9d441b4530a9259a2b8b4de03c8b12c60968d55793112cef118eeae6a0642924300f49317500c00a6372c4a8b236ec46aa684d51852cb50d24dddc419819a2233b32838911d09ba434db055c0043229e13c928e43caa6135e249098d54451e989915cc60e08c9c26e480c4925aa01e17282c5941ae71d22acaea4dd16a09326da5808a4116552a648059933460312164879337060519b5c5ab8642c727ac8bc2b64b58401594446800098e46241dac9488b1e61296ce5d055409041deb26ca9a229a4d2f2318d408c6503455bcca83365a00001222131113574989508012754b16c377673cb4589a9b2a6c95362a2a09621d6ae0da61c1999029d680884451d1d4084cd209a894295a6e631ee93214d6cd1e672d1e7186da70a7a4b54657435195803338661988142203127980532a6386a092c1b4597c89b754aacb4a6278bc9c1d1316dcdd5a5819981548821c4451521c084cd6898ad290215e7226a271acde0d72ef29326dc6ae7849249249dddea260d560a480c4c084880311a9c54ca5d4c12965eda45ae08d1522b1ae72e04d1863844441159655677166502703129483367a458015b09a07a62b5293a7bb894a58b68200002a5d04886819989050e2568185d90c095ccb0df1225c52896164662ed0098608033416626588775269031218454787330a90ba506ba971291258ac65b76b467c00cd45a4991619912140c485591ea1ccc2301024ae68496de26a131aae55d59f0084485652a5464611533980312249371364051c06b5a69b82c4a785a7b2bc9479a8402110a9a8599514d9a54ccd200c845095e4e52c201a7142eae0509e629d6c4ab11eda20059541b64764700b6022585550213974a172858053169aab623a48369b7c4bac868c68a101aa8e2415a32d804d5013bb418b0189228b2d3c2e033e24b4bc49928ba1c4a595e455d3c800c8830ca52a948b2a4e6e062428c74d314811700b7746ec482b0f739446ef8cfc231b92ca2243a814001cd50b0b8190a3952c02bd00c125bddcb09bc5c9b2e34e64a654460ceee7506cd6761228828e332acc024a4f086098ef3214d6d362b1746484a99144b0790d1c34b5da95563000000189990a09110b0a11c4dbd32c021b2815d413c0b9249d2a0cb3d4aa309aa639d0090eb2b718912000666cab6d4ed2cc88225406430ad204aee0cea96943957904e5189356759742ec2b4424924924925185ddc9d365088888911111a2c3b52028b940485a3aae1e4d03a321b44d44e3141c958c800000cc482a80f224450f126814f42a4610caaef6c48b2328366ad08770414c2fc00001213b8a0088c35b431cb80c189c282a496243492539abd14d58c9328290bf0000048a49348022230ead70e7280506270c0ca39750f649526b28af4d852ec0c430800004d2e18a9808c1111533c4a602ba0b120292cb9bd429dcb23409d5dc30d81b0c208889050d540c66266eaaceee2a40072246eb692f0c22cb72740d410571968cb3530f10222212ab388b2c9011ca9b3994401908a905054c2642885e39b2cd5c1bd35ca3625bc3ac7008a92b2aeef012cc6666885740c42a8502d6740f72f50784c74a8b359116586e29033142222112b0d328119d04b4cbbca0190aa3009c842439525d4bb2d8d439ac635d8ae443b46114b0c6ef420444cccacea2228e8ea0426752084d42af0016f71386a8ad09472568cf3736d243b341a3d3980888800003191113231dac554ba28863495bc5b9320c9d1c4ad228b2061cc904a09d6545db11990c606d80c8dd05555e9c0c4a6c412ce9515d82e01f1928a24b24e2b22aa5ab1a58854459528860618a33416617031294503203c4b6a87ab18524769c73959bc487b5842edda8932d00000004889cc4445d14ca6196ada6004a605924d71ccb290e1529da8d0c96df025849249249249200001114569ab40133338458729c06a324107851acab685462c925749abc3947b06318a0110d5598595159dc08c454c89e1d022542d169a684ee25d04d9ed0a9ae15e00535444661185962370321172347a95098016b656a2879b837a592c68a5ba47c000008891550540444595de1ce5029e04de41885a0a25168d8d51ae6c8e95e41a86100000111477557012228a6a8639902b423a408a15c3b5864735979bab12756405218400000894e44a804461daa1d264158c520c320856c8a168650dea59ad169d81946000434156a265076755803121463478870b9168ab2b962a78a375c97325b49a57c251105d5988968005d58cec0c4a945d00ced2024b1b09a4562eade16a6b095921da10000082863135205452212a749180b66532407a73b37b64859a1a914239851a0b638412480444001d1169c4088a19e218e6c294c8dc86a242b2d61d0a9915ce530645ad164210443411566226418506031224a39780a940712c7b678a53589c69365b49b57811555119898d8e00c48920dc4c21d5291800184a61e68a6d55a5ea299c00535714662253934370312254316988650902b7a67a84719a58b574a6a4678011105a148959dd618c0c48905651cda529c0a282e0c58d62da4715a966dde04c664cccb18aae4000b13332f82e06288e344133076f6cb14d42af9055098567746e824b1c223a0aab3112c000b99c8189128ba3019da2d29035b40acdd4bd5c2434bc4b3e00aaa728ce4ed000220888d50cb60264ea6843092b2d52f76cf42714c4f16759848af7191c02221aab13bcb000882aaa1a2438099341b90ca8a4a52bddb3c311cd450b55cb95c5542c712eb346ed0e0ccc80aaaa024448e8f0024669342cb216ad97516f287183568e75908f14c52b2853dd3c442a840b200199bb0b3a0a1101892b5a4c015d3c2ce128d2db4b3ce525a624193e344a092aca9126322340135320509babbbbc40190cad61b042ab8125c3dc5230dc8dc9c61e4e523da4b0146a451328ce00c0e290cd10e06424d668b2315514538ed8f628d06ae86976b36a90c665e353b0053890088891111b229ccb142c00be212503b221bab549d8cac1bc0410431986b62925600000022228464886a6450f4d4a92c1038e83112c874ea564ea773374a65366812c27877b4559588360333644246788667572703121862394a7936b50b0057c8a16219ca4ac15b4c9ab4a0265a6d159d50c404610c8e19e22191880c496a49c4c25f22e81143192ea1ca98d165f296e32e5849249249225233655ad9cc1018998109100a03b2d2489c13a39035d362e0ab9c954252c60c49cda4c1ca006684ccecaa6f0ea2d0064250828ea327601138a0d734e4304eb534d736d48cfc00003150a8b02bc10939c4a50b24c4918581a91bae3c10d32a522bb43e085b0bf00ee902ab24c8c0c62ca64700625508aed2b616172d388a630d4965025357594e90b0c22221132a8ac400029b4cb5330190925cb844ba20312c444e351d8d29e0bde389a3dac50068850d02cca96eaa6b22ef3145320642c8548b6f098120cea19126284ed518763759356b243b3a11428ab23392a801c51b520190cb540a805bdad12a24d39b45e1c0cb2464e4ba53c6126af32c44c756822288880ef0ec0b044e2663894e0d1256c00f0c6b5790a9922cb735631c32b5ca4ad204c3a03433019c3942088190ab909cb1b02ce538dc5b2bd623e54a4165a5490c4a0ccd6f554a89110a840446ecaeaec8ca062429127058d40e1480f2ecb0336a327787789572972c034620b554cbbbbba8de0999b13454102a1218c13d0c183054d484c0ae25136425cada9b598cb09246a4225a6556832989950313747778a032164b19903844725007b7856a411ac386cb9ab5c959614dcda66e2870044400008c8915da2458c205008d49951070b2e4e5ea11a69e8ad0618033359712a62002206447878304515276912a483a79ab3668715ab8b429c3b49b76860ce5229d699dd5d9044414959109404c8e1e581c418ded2690a962e562e69a71205ac9230 []
private def s8 : State := ⟨[2084,6145,1348,802,225,31],(readVec13 [0x90448123011108844242111084841414209104281840a1c00c806083021804a80520284141098048824211208884412141090842,0x6803081820c0249024412088604281480a205082501240640311600a405082821408a014a02481210]),(selectMasks 0x1fcfe943fffd28730380 initialPairs)⟩
private def t8 := readTree 132 0x1003488800625242001894941000c4a54000e60400350400e329412001c0a00740a00199508201c254220018951080062525208006254cd15561a5da5d1296899c000c865528020cd86d592f1249e26e986059e4aaf2e1ef10564090200e12048a6ad02ce8872c04622a8b2f0440f26094e1906d3639450f6c28d597148af8441a42ab308abba0011b81908ab304822d4da8b24d311d2cbda411bda5495bd5d4420666636acc44cb4128880aec082446d094086e185732d590b22f62b6f93518ce6b4f0b1425221993300312a89aba88bb0b9801312c8c20c518625cb3a5142e5be2dcc534dc15cb4600000aa4c262ac10f4424f0f2962c926480a10a747118f4426d284ca346cf35642c50c0000318a10a10b185549909bbc3caa132d39a8385425e445d9896322cda091d333ce130c70c6ab4cd2732755644448088acaaae10e26c825690ac4a0d38140e3271578e9876516f302e292c282400381400e81400332495280715246a2cc6a4844a8eaaaa2ec0148ec4e2b74331438872105975097872130c7197952c019a8111b828de0d5509008db4c22814a351b8a1934355c29900b8c3ca83ac4e3925440c08006a0801c454d4a1911b2d6580a99c6650e86911dc680c8619401e54e5231e150709a2ea684f194af29ef26d1e784924888644f76f272000000264624822224d14b44900268d62c4f2ecac4af7073896eb473951398a13422ab2245bc3b500008c1b2a1aa8091d230903b2b82da4654d9943a34d4c51e495d495cc60e4ce6a8894cc4a8b1330f10ae04626c82215255300e8cc19714b26e846b38b57236c91401a11328aba243435dd5a50cb5019092433c3da02cd10263cd5a9c8b659c29e2ae3d4b460e8d6eca928a2aac12d06630d034540624e8c40b2679156165030cf48b956d28f70b92558b2422ca4b613288111008881980002a2a43dd531bd90a9c842514c41aca31524adb0be1b38b18ca0981000d41003941000cca504800702801d0280066542080709508800625442001894a41000c4a55552246618b7432633300321458630095c72ba696bc81497a1794a8cb8ac54a7c886281000e41003a408038ca21a2aab308b1301908aa3810522ca8bb193cdc65249bd59454344d42b3a120401c25110d995465800c08c5521c8081229a51655e4d886a29d20c5a2c6561d9d04344626551176683280321164558904c70109a54837a92bb3269a8789ab7867c11104a2199556e800095d8d8248d071841da51e162e9b288e45e0e6ac9e72ad4c61618043425691655788851690321249748a784320a50c9361cab7693821c68b5cb9580111120a19c5954021e4c64dc0c849d01416691a72d530da1e6885e4c68a1aa1aead6180633588617a9748c204443366a025158341ca4239680a973761258b697ab5bac729b868c32ceadd16e808888044450c00010d0e631e994a48640d589450d619ee8e2d15a9e0e9d8518250c557673ba4b000000111127233327249896aa74520115937883482c9b4a637b165a69452b470981254000e50800e229281800e81400e22a1040384a49249294000e92000e90800e90400e90200e520c88222f4000d08852a7020ea474824a20ce419472d08af75270d2f0d0f620f8490007484007482007481007213752764466503211543408a3606a7084972185ba5798212893915b46e242003a41003a408038ca12aa223308b28001188a2938182a44a0d2b1d14dac3cbc1dd15b343cd33b120801d20401c44111cd59859501808c4519ca0a516601b121d95e10c68d4660deed6a699d090200e12048a6ad62ce810c04622a84b0f052f20366e9946d7891366c36d453148aec314a3332a8c3ca3391b81188b215382a2cd340065ac190d23ca1cbd09e42d5b3f088884aacd0ecae6c46732320642ae900613492b1008ce64b837432f4578d7518f6d0c0988c12b33bbd64ac928323019240c98c83288543dbe5b59d212d124ac1c66533dac3006884caa2acc1110c2e064248a690ef00b2caf6d4a27505324374f97073552cfc00002a93098ab043d1093c3ca5830a499202c29d1c463d109b4a32d1b3cd590b14100000d2622662a410f4424570f292a0eae448190c6471197862a93494b2c2cf56ac30c40a0070944444acaceef3100148eaab2720862c4e8210b64534af9793868d134c27170d6962f4b1401a2112a8ab3202bbb819092298b453c04c92ba35bc9d24528c5c9cd3b52bc130aa663088e34c46ed2044aeaaae04688d242c056b0b0681618f5032d97758d4f78354c320260b541b53a01111008888180001a1a5ce453ab490b810dab12d1e2c4a532629bc4b541bba0cb0a1001c2588d69d911d40000004445088d108c8ee6a29d5ac244dd285916c8da716a0c961d271a31c602587ac55763438800011166a623222237477015458a69026c92b54ab24336b8ca79ac8bc138b98b79a1250800e129334cb5c2b423a8223a200512c99bcc88b8189432d2081c984dc60a62be455ac9163b45da8b1955a4f086673572b572022200006446648cf124af02c026a8749697658f0d34ab802ecac518431841354b1c4098198901108300884822de254b3a99310932a9a3025cbc094d45e0c39bca3a1c9099868256ca00000022224864448687314f4caf01632c2497324a28ca74e74b0c5074f0cae1282b5554933469901111100000342332424b8a7a95761203593b6569532c84a74a28c681a789670982165991ddd0c4495554209c8e11004c9a10c4054096e69d2ce29ae61a6b0ac5272aa1228 []
private def s7 : State := ⟨[6145,1348,802,225,31],(readVec13 [0x842420a0a104882140c20510247003201840c106043009500a405082821408980488242112088844222090a084842120c1050824,0x3401840c1060124812209044302140a405102841280920320188b005202841410a04500a50124090848224091808884422121088]),(selectMasks 0x1fcfe9c3fffdaa730380 initialPairs)⟩
private def t7 := readTree 3 0x805803 []
private def s6 : State := ⟨[1348,802,225,31],(readVec13 [0x5402901420a085022805300910484240512088844222090a084842120c1050824e006803201880c206083021808c02600b002690,0xa105042811402a00ca02481210904481240318088844222030908444212105050824410a0610288123801900c206083021804c01,0xd00610304180492048824110c08502901440a104a02480c80622c01480]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t6 := readTree 4 0x34400312805803 []
private def s5 : State := ⟨[1348,802,225,31],(readVec13 [0x441214109084241820a1049c00d006403101840c106043011804c016004d20688a1850a252128894249424911908c430c1850a90,0x8844406121088842420a0a104882140c20510247003201840c106043009802a805202841410a04500a601220908480a241110884,0x1a00c20608300924091048221810a052028814209404901900c45802901420a08502280540194049024212089024806301110]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t5 := readTree 19 0x50a001b0a002ca2001aa2002aa1002c92001c62002462001a62002b0a001a920072a2001e1400d601005e00807600402194b40003b10001308001308002f0400394a41200b1290a00110900110840110a002d09002d08402d06003905003904803a4b3a91110888b9c21bb9b31aa8b2be64590454a0138e413c83502881a33ad5cd9893d41324a98a25d1b52084800884200884801684201682801c82401cc55a0d4d89ca91065d659a1dde129810c8440dc91268c1a0202695e2ec94e5d66d96d08469ae258542616621553133144122197346895cca7576b0879a2064583c450260a01754623b91854b368b39a7a29baa1d59cd6e99a2220506a492660cc549c99551e00d0480e58e08540a01a91e7196e5cf052b24b2e9d946deaa0765a8a042591779866969587047865521043213a94a1470505b610b682a792a38c893586491b7326a01e25949d5c1616a8cd19982a5a89e9ecee15915008c50481c81ead8d8192d6b04a61e16e464ef2326050e52b0 []
private def s4 : State := ⟨[1348,802,225,31],(readVec13 [0x42821210848304142093801a00c806203081820c086023009802c009a40d11430a144a42511284928492232118861830a1520a88,0x880c242111084841414209104281840a2048e006403081820c086013005500a405082821408a014c024412109014482221108882,0x3401840c1060124812209044302140a405102841280920320188b005202841410a04500a8032809204842411204900c602221108]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t4 := readTree 18 0x200783002182402119000899000aa5001ca560040209492c2000412a2eaa2525dd1dd5a46660cd861489451323095d2d680c8581f26cde280ac12805632e51aa722ecd49d64d1984a92d8a54986749996833627524514757668a03211093378b0a601962bca5478429857486a5379b6254a9c2e5192160dd4ccc9a21d911ddd95692aa2e640c8440ea2d0dd82964189162b066289e990ac57250ae5d698898a86a6323335616577752294848776a9503214037697a2a04204198a65cb869b1a37b59cb1551cb4a42e9dda3205c654a1219990256519126dc4c814c520da81c685eddae5610260ca93189563258a681e78b4ac73b500000005136193141541269915b32c69a87a0984706a2526267142b583c934a89b448c373152baa0cc89aef00000010594645cc50c4896451f10d65ea28058d6dc99094960526e29da6cdaa0250cd92e1c82a0 []
private def s3 : State := ⟨[1348,802,225,31],(readVec13 [0x4142093801a00c806203081820c086023009802c009a40d11430a144a42511284928492232118861830a1520a885422941490990,0x841414209104281840a2048e006403081820c086013005500a405082821408a014c0244121090144822211088824282121084830,0x24812209044302140a405102841280920320188b005202841410a04500a8032809204842411204900c602221108880c242111084,0x3401840c10601]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t3 := readTree 76 0x5240034c40044c400332801d0a001e0a007c92001c62002462001a62002b0a001a9200741580100825602001894b0800104a48280062524840034240044210044240034298020104a2aa34db4dd51051111b08882bc2bdabb2ba5a30118c4960ac104d30550daba4b1c639b5ce2424dac0e1d3e25810d5774d152e000468ee6ecc6c222528aaa06428b00f2d436b20aa2e4751936864d88f51528f90d6314421080209896797495b5325223271110a44a86a6a8508a6303214b9201b4707c70514a3859bc689c657bc6ca14c56a8ac1248400312930200189a15369a677b5177817766160849822835450013245b70650623c3052b8ca21b4949685abcc8a4993cbaa624d591aee84440450110c1980cc14268a15f260850990d496a9ac0e5a1c526c6b1ece191c28e660b37aa85a36600000052153218213212164b7986c40568a3a474634218b57a91723b985ba915a909c2556e0f19ad40000000c8cd89c91890916b0aa605d64410d69ad6296e8a250c59d1ae1c6ce5cdd8852884c08006248b158dda9d690111110c6d826c6dccc55680a0654c9218a40d0c142871e9962ec59ea3268de722d680276585568204244626607a7a3117a5021347598467b059105087ca946b3a3284bc63bc9189211568ee1ee908888888044595995dd6295119eecd824c62a48055adec00b1314d1a69e20e532eda96450f1ea2c08ab91593897778276666a44393555285196480214307b654503b0576ac982b14283ab19ccab628a1ac43a8120a001894921000c4a6bb8874564b6000000021342172142164ccca9835a0c3a7048a76b427169b53195463279c52971812c5a629c65a26a1e9c110d18d824e08895540c4905519e18194142e4c6b1ee0f262ad1ade9f217092585665b78b7a63203339111a4922845505aa03214683a16a2700510495cb6787ba94cb68bc15924859e1260400312ae6de9889a66955545551dc8cd0491980c520194decc83299c931da246852256b2ea669ade30a6026387848ca011111000432324328b6759a8410a648a193624c57a236897c580529037358e1e5e9d6a218210a199811cccd254084d06d61a5c298142d31ca6d6a688532d89b15e84e3084ba59754b900000021342121421568a37a510386469656924a57b13132485b7948307b99031df1a2d21ec000000048904d44d062ccde2a5896900c9d412ace145ad1c94cc625b25dca605852e2804921000d09001108401109000d0e23542912cd30019a9d43d4c3c888c394a2b82189303d5c80c591a945ce2533bd24ab5e62a42be5e3095308420082525a1d4cd5ad88894a9e9a5d24445cd16981084c20ae82706032cde531a96d1e56da14dd71ac6a0e784921000c4c9adc3113362822232543d4c39088c3d9e01a092c8652cb0d05b143dc9e2d3d1dac64e31b39438dcf114866c22cf2aeaaaecd33482900d1084a60252cb72594657828116f35914f880680d626811282bce3c3152630023a2444359288891ab829894b405c4d89a1e311ad3e4dad124b5e52644b50cb14ab33288f6b06e06650d0ed2cec8cb110d744b6064282710b26f20812128d74f8a4397054eb54b6384ec295824140031295ae86a672ad488888810dd0d0e10e50d40d1195e8186244902df22824b28251cd5ac60e19d46ad5dadf1720ac0c839a677abba00000042132121521216bc28648957a30b483054b7b64721ca896519256ac39a816367a425262a996ed409488c1e1921d99e0dd61e9701084c649c2501ab249959ea04ed7213146ea0d2e7329e88 []
private def s2 : State := ⟨[1348,802,225,31],(readVec13 [0xe006803201880c206083021808c02600b00269034450c28512909444a124a12488c84621860c285482a21508a505242641311830,0x824410a0610288123801900c206083021804c015402901420a085022805300910484240512088844222090a084842120c1050824,0x24110c08502901440a104a02480c80622c01480a105042811402a00ca02481210904481240318088844222030908444212105050,0xd006103041804920488]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t2 := readTree 158 0x305000c4a00694a00325200325080330a00330840330600330480314a003a0a580201c252c1000e12b4000384a483001c82401c452494800394200394080394020390a502401a2541400641080641200640c00640900640a006314805679a8a8c12222221111110a4063542b190b34a62751c0a9876537a398962b78079aa35b89820900360840360480320500310800051a2232843ac91111543c8b09c91085c1a20445bd3129ba2c9b53c82a60d52b1a45014ee4c66a6ac01489016222ccef25608430a68a32ecf87610c7294b659052d56e9582d2705787343cbb445a9a0c42930bbb8a91934b24a009920543815c33d2460cbde29d4b2e160cb2dacd2295234e0a1001ca0401ca0101c653cc44bb355990199a888a0ba9133cb3ca0190a041d0c593dd00b3e4d42a5cda9521b62b4e42a92635012ce9190a022222000008a44490c90f3746c246213658752974cf0a70f64ae8b42cea80b09852c28100728040711888a9a567034336300a25957779a6414502314183b08c796b341059a2b56a297b29c5862c185a7b6a01402038484ddd352bbd4939bbbc24c29a910a623334530190a183c45d10622d35e1e53c2d8e2894dca0cb5c28a34d40924512cf48b496022222200000746886f06a52cb0e4361168e5036a08734aec96f26d8c634f2a7755814004992c33b3a9911bbc221b51434c8190a0a83d20642b4c2ce32c39d588b51395cd9a0d55ac9158d690af602444400000922228aa90f4c70e8a64156324a4348d6eb0730d362f2a64c0e93261304bb3ccd280019a9211342bbba0a4530189240c815e3c4a0551241b5e28bab4b1e0ddd32c2d3cb1754e92f8c802222200000524884ae4ad7506ca462156972f0cc125906af28b8487122af4632c13420900709532d2b0d69102688888623422d0664cab333570814e4240942b306e0b9120cb758f4c4776e8ca47912ed787584b2b22964180888888000025199a32b45cdb945210b84d9d13c8c9a35abc32d1940e2a285a55404e09249249364bdd44646580888888000001c1a21ab9b4a93d90a053da343b0b41ada4953acda151ac81d441a92510a55492a0de8404444000009c954a590e068c582d65525145c9e298ef319e31d82ea1d0a164074349697569022206513a8803214674925084c86709b3b9651acc32b5a1aba7816842aa1dde5a646596106214548d9290a804c9141e63029d21ad070e5ad629c8f0ef186d5d4b29e58999b3641b0111110000009633354594a827568210a9b3a4593a5914627468b3852704b66427398028ddacd56985149544444449890c9cca025229a4146dd9015d722c8daa611e4c9b2e70dee8b20e700a6bba6575b14525311191126243273280948a370512064b77cb8c24a5386796341bc6319caa859c298cd5ed16c000000088888d4d10e58df326a24595c4308ed1ea9c8e2d9d506521722e58e0496e45280777a6244300000002222294333965766cb8a159810b27b3a9a0b739561426413c864526c74a9539c1a66ad50992c000000044444e8d10d94da31e60968c82066d1da01dd0ed49a9318eaca561472ea85280887855bc9678161141203335a52b294a6839a03124567103a8c2560b6cab97c49a752b4a4b378529c6a413c245dd23b9d8999199d08c88921429313c53184b28db81e0ac5d5bb0381251cb62ca5c64122ce21363d309aedea26568c044444400000a88cc9495add22a4904c2ecda5c5a4b150dea14b0d2616292b02580675554600414407773b5666a1220312475238479c675a82bb481c9156983a89a25868a0c5e04c49496c0000009ef2c86255485569e6d1aa618150ecc902d508a8559ce29e44f2c29e1da71ce306a04929322a65cabc6000000111111262332452414c398475a04182939759cc26538ab74863b80b427b16a67b53aa011519d945e4a4888c58599546662919ec08c5028b181662e966a0d9f2ae5d70c6cd105d70e6e1e707569423a83900000022122181331458176ba5a40827939a709c1625cb34436b1698c0521488b29a26c8a20d2d0c000000444444908cd9c95a2255a9e901860a4e260c48ed59d916e141d09c56892de8e804a0e22d4d999ea1c5ddc2c0141186a866269c9040c99d0321289ac9854deae327296d6d25cd7186a56800454676517929222316166551998a6b0231405a2c60597bac88967ca3b759b1b344a831b8794219aef06214c00000088488604cc512a51d6a30249a4ea1a8c5324dd4905ce146d01d5a09a482272ba6c354a01111100000544332294549182397b86a1409294a33bc206b40c1587a5c71653675825c38aac124925284576c6ed960000002222224c464a48842d934af14182652772a988e24ac94e70f56c700cb7080d6b075033bbb354ca0002429888aa4d9a41135d180c12be008bc9b25125a4549dae44d31b4dbae11ab1954e0d32ab56d4068666002eb2b2ecc8294e0462850781350acc768152562f83750aea551168a2e8d3024523341d9b000000088889311929224adcd2bc51008a49b4a8623492c5a61bb9531c28e3a365b9cf0a62264aaa910444d5088c88d0d8d4d5e86181c1458a25a6a851e68ec9f15817026e0f2d1d2d2ca68a2799895068850071475667371402314263802967a38ba097921451b5a64583bc565488c155521e24660d9999000ccd2548adddd409980c850698819709e6ddc2e606f12a608632e96ad16329e887b279c5a469011111000000542233762381c8b3a6a4130c29284358855ba796749ca67139c5149652a2124944c23bcd5d5a80019ab33333429123c3c48190a0a8631c513d602db454de2a0b90cd4be5cc29263cf0eccaa542f4a000724464446a686e720c8302a8056cc8aee19167255628f34b63513152b2f246319a130ad000000091111a089b9acdc4dab53a0591c89442c1cb2ba5d38cd2355b9822d38ca1532eceb508088480ceeb2b26cd226046290c298f34174c18312e4a744b156650c28ae76d2034cb3550c3a8001c2911111a9a1b1c204a0b8a98114ca343053d1e20c2bdc5aa0d5e3d42e14a13744ab06c680000002222228644a8a48b34ed15660e2a524b2f8c296d4f0a74850798806c917302483001c82401c4527464778ca8a30333230055566996246779b8530521413b094897847370c6c8ab291261b9a2cb4b6518ab3aa14080384d1a52b34c00013ab33b194293ca3a30190a0a85b21c54d8424b14b8e4398ad5163ac9c5a65acb0ae6594d2b0d0000000444489109588ce12255da882066116d820c689d2af0d949d2e6b1e44eb1827009145766658868625221ba745746a0132437a8241b30c0a02b4c96a53791cb8ac5798cb59010480384e5a95c9e64c8088888000019111a23b1489c2d3b520c0194924260c19db2bd3d2d932a54a849b338500924820d096185955c9c9dda6658c9a12a92c200c85165ee680e172894291a06e9f2d8e072dc4e6db11a78648473a6a930111100000223324624587b9a6210b483566755a2839c7ab4823c71a9419c09225889ed22a0000000444488cc9d095f259d52acc304a0e5654495d8ea11e2e8d9210aac4f0250767a439920000001111722274354186b53a740b17924880258736a91465b969b3615a2309002615a991118dd1d1c98cce8a085690280c4965e1c4ec00ad15af29a6c54631ca2b30ea515d2584a1001c252503001d02801c461999129422d08cccc48969d55989e4042d4dc8da19226d156281e472b1201c686f270e3081400e12e6864caeacc0c92008b10084264ce334026f0cf6d885152b4b24f8b476314af844a39e0444d20d5403032abb0a2901319d280a4a8c5d0321cd93e592e1cbe3339c110cab2b2c748ecb08ea266c8e8e026484ca15027740d8a9712cf44e247163938536b0c39a3b2acb1901132a9acc434bcb8190a0b4514aa64385b02cd98a63c0e555ca55e42c4142800f82401b84201866904d4cac00000008cced488a18446ede005112b1e59502ceac962865a4e1d2125c9e1ad58f2455e04a90 []
private def s1 : State := ⟨[1348,802,225,31],(readVec13 [0xd006403101840c106043011804c016004d20688a1850a252128894249424911908c430c1850a905442a114a0a484c82623061828,0x82140c20510247003201840c106043009802a805202841410a04500a601220908480a241110884441214109084241820a1049c00,0x21810a052028814209404901900c45802901420a085022805401940490242120890248063011108844406121088842420a0a1048,0x1a00c206083009240910482]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t1 := readTree 134 0x801a4c8004129609005aa4002aa1002c64002264002a9492490a00110840108a4c000444800444200444100442930040209491040150a00150840159000110d20002320002b04002d00402300402aa0002c60002424002421002420802260002c14002410802224002a21002f9037622549945b66032159881040a729602c41a35b87c7b3c4364b773516246a58010840144b04002b00802b00402aa0002a90002a84002a81002a80402a60002a44002a40402a24002a21002a20802a14002f9396527544668031224080945120674b71539ab817385365b4a379858a677628020118020155000163000121200121080121040113000160a00120840111200151080151040150a0015084017c81b128a22ab30101908a44d029bc123302d9c4893b9c54d93caa352bd2cb23d0a8000aa4000aa1000aa0400aa0100a98000a91000a90100a89000a88400a88200a85000a84200ba4401d4dc444dd94a9ea0a50da89020020c70662249cd916a5c9595da41872c11460874466675a89823856366a35227447aa0321108a640426a42903971b85aba95795c4873c1b589b79c1120011108011104010ca56775556444880224290399757667476a80321102a0b75654a5897963a1bc3a9b282ca543b89b4816a202ad59a0e66498894d1dd250cd28dd409846a09dc24da4252ce945e12c9ce0b152a62d6d144e584420044410044210043206684caaacce911092eee934d324a16ec06422916f41792cae10d24a35375885665148a7828d2f6b4022080221400221080219484445b32000d9cc5980c8888aea1ae5c609d2a5564289061af0110192ae0dd6725c8e3201cca04f1d429050f726446ab54000002466248224a750ed92c814708024b50a566f28d8d6780f40ae926c432b2c220802a14002a1080299596778396b31011023302605a74918213b6507535324a98b6cc61407a040823849841e14ddda52260cc9199981d0d6965408c4508ada1d81ea2dc0299465290a4e6d56a6e10d46a50428004421004229019a15b0b32c23a113a4aaca543152d8343b81908abc4b801d5b3da4544b0da562d4e11de4264b3165ad3098d54d8c24ae205ae08452950d55e0c51c00a09c57055a61d6e524c9832930a8e5ca298db2a658428005421005228ab4f510d44c4206240420a0286f1366c64aa829128b760f4c6522f56c0ea0d231351002139a8aaa534002b3045c512551ba81188a3b5c114d3ac48545c2a309c9cbdb6134a3caa52cb09210802096334888b16697738999555554a6244708520749032116925030349867b8cab1c24a95c2ca7b87b5ac6c748ac10840104a26336446aa97722050244449363573b928011500b473a294a77b73618b9895c08c356a136a95b9a01a12119566e808949dccea58454c0c852244a8c180516ad265ab2de24d8a2d55cf1b1d23842100412e6ef34a28a93460688cc6cd6f044ae4b2064237084c0eec4036b194b892d0874526b898cf1572b3824924924924904cb3bba0a22ab5801c3039bb29a101908a453dca8143a65ae1e20d3459545b49e52d2ca15c3cc0a0400c2400010950449ea80ea5090e0e4541e610c2131469a2cd90ae55c9dae49829d85d94a18500806135545190666d04f2a972e0a2a8046c7723550827630caf0c40978acf30af34e8c4070c0442088900012330b305514113ca9a02b4d3c4091883e3d11ca32cd314b5a8dd41920846033302cd2e36eeeb5454a04a668c04682a0f40e712d6cec4913436a49187256af148b270d20099b8910b9a812d00000413a4a1434a0d5d021c32151c414b8d9ad3382cc9b62b2bb94a8c808a6b20012ee442002444426a222690d52b00548a02d20496e736ecaaf162cf077174e2c7324219c33388a33aa98148ab2aba213b90190c258281a1bcb0add6153b4c65d3e5ce14d34ae5434b0eaa6d34911452648ccccea8aeea70046236010cb6cf39514a46f0292d65478936b1888f63328013442a223b3001ab84444921ca9c501188a2be43104bc235bd9a38cd14dd2b1562d4da1d0acb0922e1ab42cdc44900000091109a8889b23b54ab80922a0d3592459dad3cb63e018c603943649c4c11070b50ab244200244426a22268ed530ec048b628a048b674f210f60c3060f36c27311403c8c428b3c8b8551a442bcaa12301920a9b5405824c33b55cdab989614d2d9631e5adc4704ac44462676c2aa1822099218400184692f10b42e8a560846a7699270c2f52d4e1432c4d50f67342491111552d819838d580088889e3bb995c34a2d4048a163d19441b582ce233824c835931aa1bad4c1505398f1470e0222000006e44468cb7348a216ce5949286d3156ae4e0a2ae270c6f1831823a19cb43281c12b030c2bb3c50118a30116025b9c52dc34da0bd90cc9d2be4d0bd4b45022224664d68e000018505078f2a4b50b2c28610437476b4f1248ec768e4a02e08d26eb2d20308b32a04a540a92921ba3b3a2bc9890021a9498e434cd9bc25582e3c25950e12dc535447080445c8ac000db0595980888a2de9244a8161650dd9a09461248066316cde925972eadcc70eef290280b4a79b60069752822361968786851123046a5211478cb05c765c973b9a238b28a5a540349011200111080108a499000104a546674b56cccb2eae4504cea8e732628400704ce276794c2323296ae119908a58490b0975212841400209000095212214450745155879360234b5308862b28875214963a4159917a0ca1680009c84458001d1a86a825888a254d1816a6049c8c42321d8e5295e98a69144edd92e1817781661578325248334767956032417502397096c80b64819ab595382a8b275abb6a8a24d889555eaecdd5648889e21dd80c512245480e9e816c2ee1cd1a629b06ce05b29859230a55789b2b33000003133211221a4a869574033552934b416a2978516a80817507c66298c02210996559a8dddd018cd2256226269d80c84551e4ea302182adae546ca8a4f10b16d2b054a9da700186aaa91518b9079774a44468c66209b367a03251427b430ca6a59a9427918bc5384c6b763c858261a41da180e5d11dc951da200d491900c84561e610dc1819c0a629cd26a0caa51528659486a3044978763033568807524646298032115368474076607b98a249a385239a548a19572198c23200113200148db98a20e633000002931921190db4389b2bc4cd042ba29a30822920cbc1d1085c403b64d31518cd1824017824015824012646221e95559826665410018e1dc50d9dd450c8824c1c46295e196b10ede52e8e69a2d1895aac9668 []
private def s0 : State := ⟨[1348,802,225,31],(readVec13 [0xc806203081820c086023009802c009a40d11430a144a42511284928492232118861830a1520a8854229414909904c460c3051824,0x81840a2048e006403081820c086013005500a405082821408a014c02441210901448222110888242821210848304142093801a00,0x2140a405102841280920320188b005202841410a04500a8032809204842411204900c602221108880c2421110848414142091042,0x3401840c106012481220904430]),(selectMasks 0x3fcfe9c3fffdaa730f80 initialPairs)⟩
private def t0 := readTree 290 0x400d292001a62002262001995288006a8800a98800298800118800698800aa88006e51a2001894909000c4a490800684800884200888800685260002282001a2200222080221498020104a60400312a11000d11001510401609000d090015084015900011cd20002320002d02001b02002d00402300402aa0002c60002482001c22002420802260002c42001c12002410802790336224751a5446603214988b33079056024aa579c1b8b75a98c1cb134c52167482110401609000d0900150840150d02001b02002b00802b00402aa0002a90002c82001a82002a80402a60002c42001a42002a40402c22001a22002f9336557254466303124070839315656452b1789acc1b2789a9a65847824657810900150840148d00402300402aa0002c60002424002422002420802260002c14002412002410802224002a22002a20802a14002f90652360003325716791439a2879014307563b416982a5846512b8b5860025a37e150001548001641000d41001540201530001621000d21001520201611000d11001510401609000d090015084017c819c1243b8aca33182928190a32b41d9cd02b38638dc4a395449250add650a5b65ac3098020104ba24acbc5d229011132888844b41ba9abc0118a3160a6104da84d41bdd2361dc54abb653d58a329c3d10a4000b208006a0800aa0100a98000b10800690800a90100b08800688800a88200b04800684800a84200bc61515195d25a00d680c8504a9a1c011a582454dea498a550de04cb0de16e51e850400344400444100432924c0800625482001a22003220803442001a42002a40402c22001a22002a20802c12001a12002a10802e14444656751175606333290032140380345961a7b98b75c29a79568a2b7bb1a84152868a241000d11001910401a21000d21001520201611000d11001510401609000d0900150840170a2a32b95aa19a89c400992301c4825bd3510b543acb1aa094b8d0944dd2bca3e089000c88800c88200c91000a90800a90100a89000a88800a88200a85000a84800a84200b8511099d5559819d94600c8500c22528496c9a0c5eae270ad25c4ea569d3215d9f8904003444006441006884003484005480805844003444005441005824003424005421005c2888866aa2eacc1250ea0046280ce128d26a6aca556330f837058f354d5696350b04482001a22003220803442001a42002a40402c22001a22002a20802c12001a12002a10802e177622486155443233350032140530978a2572409c81a65b1768b9acb8614b8ba48221958445d6e2129110c88895e55e95a1d64c10c8581249a4062c171ea2ce5ed670da9e60af1f20c6a8044100442800442100432901c42b2b9c9d380222103b2bd32d58b2c42cc82109924ba44ddb4bc06630a9c614abd1c8dc63d0d9358e54044ce50ac4b280888622220caaced0eb320862460922ea810b734d4b7126f0d4e5338e374a6d905384c24db435900000009110a1c08a3b10d1baca28391c58cb538552313c59c5b0ae43192cab0a4cc0908006848008842008652504003129260400312a09000d090015084014ca88400342400642100684400342ae88e4f2b4acc900cf31000222c0642830610980c4b744d654e72971793470eb72748ad92f28282003214003210803194344255656783366030321471680945005825a59176a24ba97386898b972a197e209000d090015084014cb9b53b31c39a40c4304892a8aa200a1192c1282034836648b1d3d90cd459abd43dcd24db48085000a84800a84200a651d866155e59804554008898e9c680c490a1432dc2515a1a70d65d22ea8f1c6eaecd3069a2488240034240054210053212b446c266cab2f11102e2eec886320842af70e9280c07805185876b4cf424b738d976867512c2504800684800a84200ac0800686159488d9ce1966a92a804e42120541085e6a8256300a2ef050f19e6d058dd62531acc99ece504280054240054210053288e8c9334e6026e04440aaa2c062484d064ab217313836d074f2d88e354b52902f6d10412001a12002a10802995371186a257341444262609559204123609463540158b0928ab75cac673b899c8a378a8c2422a8cc2422d8599984dcc5125d5d617051480c9ace1186a72068de5420af15c2f21189266b2de70504800684800a84200ac08006855d24a5a1561130c8cce2c04599d59c0c85058c05d4ec94016aab262d095e992326e6a6db2265842800542400542100532af0d2aa9128110720022caf50c064282c520f40d4b64b18b6c86594e789534e76d691142484200825249249111226169d55da5889ec858d980de044714200c850881ad2306a1426a8e55e9b2dce2e732d4ef1287256a042100513108ef54aaf48c32426cccc112e6670042682a2c100476eacb810f7493345897384d734e696b2c21080289508883174aaaecec232e0c4cc0530326042682aed2914170a8b80516f8d272476f5587494796b303004042a0004284004280404260004244003210803224004220804490684226718544023032146553730806a2549a7613b8a78591a79c4129467610840144ac3c24c3aaaa3a301998335304c2911081892489b1629834ade5d0dc24bd643d32598bc5d2dcd4d04452d0eb534808886c2f20aea2f0ccf74086250a9524a80c4c1826f57390eb746397537056270d385dc65929da9c00000009918b92888a4138d3a34ab021d380d129c49a2de1414bc366231bcdad8c4cf00160f0d20cd46e22aaa832f0670c444f70c62a84084b536c2570d9792f2d569191860f4b54e721893442492c61bccc33e2c800000088889a41111b1c5a514ab008d9c14abcd9a432bd62363c1a53621c2bd14cf084200a26e218e5d4e964044440089b1e51d140850da0841e2526eb332de68d59d50ead72d8e1299640421005120e8f64f550a400aaa0cccc8f06662082652c2ac69472a36c96e53590f50579832904f12b203bbc1143550221aa081b39b088bad481a09202a603c895415bc14b51b45accda9d34b0cdac91044aecae110c6d32d2668a8b022ceea86820552f38650370f3490ad4178af6d81941684b4252c220803894444686589557b32233216b66079111850697503214232b604a1a650c7a85b9ac78acb98c58974917c5a61084010494ccaac5992c0038b61c39c4ba11b3b4a530209a908545cd04a95dadbc235120d43b6533a6491e32d00842008242a21d958e6cdf201110add9dd595445a69728641084ca12dd214042ea565a54e1ef29a4f2f0b0e89b06ea0488800625248400312925040031292604003129282400312951d219a1d4566290c20cc8598581d6dc40c8514e5812d82d96ab2df224cac569e250b2e66b304aa280500806120000cc2642642aa14f2a42b4f0f28d4904a81610c6a70b4e247368f6625538f79276c31801b35423baaac34181aae1be35610189230a8bdb506382ccbc95430a5d4a1c155da144d92490666cd10d68920428806426042c000434eb12d486c602714b8c58f68b222b6f2498d8f3700b3730253b5a52a4cc02aaa8041b391339b888109a50a859103ad8ce463254d99b5d2463e34c631cbe4c0b29312aaaef48d72ee6c4cc050a6662204268a4ec0818636ae2e05730d4991729955950ca639734282400312a66828d2b0b2950630300cecc0eb2e2406248af0c4726128ad780f8d374255728b0f9585579693429988b4d142b221b4303d03c930189243ac559c9848aa483d4b596295433de5da50a2c510f30e50e59326c666a0222cf0ac8ce88f6068250a783300c12154e90556b88cf8556b79242b56d93c24994959965de4aa0c45042220d9540019cd0409505e0970259ee8e9a9650b2dee28a6c6d224329e68818a6691107645007587657223304321643401802613bb7b894a526a9b75a99c55792a8c1122f1e9d98404541a1421d488a0c04c91668591ec0e69ab1e1c566cf2a116f25ad58ca638488934b28b0ecd06f02ccc06aa222406428a650c0b0394a173672b16e54f34c91453974e92031b332c3aba2181b819042cc818922c88b95358432a24c12bd0de41d145d212dbc10981000c4a50480062528440031292854d3516b56ee61266e0ccc0b0a064290276c8ac12d0e4f027348597055722b98b4b96f52802423aab2bbb01b13c9a8190a288b4c82813ad53a9da54310b41a4d5c454d93bf0eca8b2aeeec90c04440c746a064290224610ae48e0f59572d90a274a96d313571490c31c3332c4bbca2031c93d4558c0190a3aacd825b4033a5e511cb8c2cc09956565293cc5076ef12f134c8c3304088aaaa424c208246ac128aa84f814ec271357835730c6596f871472023a234359cc988119808881230001253ac4b1598bb600a5d2d512b45c9e2339c962bc9428c909282001894981000c4a5048006252844003129442001891111849643664a292222084880573162208516096cb6ba845379534ab79ccb35aab7948c000029a89048854216ec90521e4e82dee50c2289a115c850e5859668dd4dd24859610904003444006228888a4acc22cea0a6520006428ced500690a392d746f9250f24a7516d83362f1002222142ab2b401330189c0190a383b184a542cd29c1338dc8cc3153d2d4c138ac008688452aaeacc10ae022307206428a0cf612964a4cd0f27949750ae73795152590b0c22222b32b914b008989344d3b818924828d02a53b13dc9ab645d0b9c54d49c5d94c2c406f268cc952044440222286e0008770ad2e3643012ca42906f2b5878b14f2884d14e94611c3bb99c4c2d193094a02222ba8b30b810a1c82925bab1a81809455cb63c165ce5c5d48d31c810acb26b70d06c2e222e8444cac0ef4a820470802574cf916894ea76192b56c72113526518f284443d52cca902221a0833b2b888b2ab01a09381a30440d2cd6352c9b95ac95c3631d93895cca0981000c491412cb2953cc8199a1802b2b3888ab021895409d8448cbc4baa3655bc33ada516262633d14a1293308ae8c0c6ca007072a2224406428b02ec15232e5907968d4eb0c8b7564f96a4f1024924924922224b33d0aab4c981c193b0bb82d8190a399ab82605b2c533ac60d495c54958d64dd589434a00000836844ca0c4a222b0f2740f2502610a24c9162ec84ac8b526f8756a5294fc031a142abab42013bc08ca8190a2bb3c8d028c3ddc2cd931a541d90ad1d4d124b410e8ec451330a912caaa066cf006428ac2a074f164a0416e30972d55309636c7254290c312230b42bd2ca103bb819848c0109a512bd9c1504b2e4e0c3da1b2d0c5e5c49cb55ac50c664eef16accb26e2a288814d5006292ca434806c16ed901450b738d7228e58b17124f1814d42acab91043bb9b333052999a200a192c0bb28252ba0355c389648a94d5d44db59a44c8104536f2f12406eea0068ac6ac8c2206284b02e0c52cf635875304b689734cb91158a8d6f2035419bb531d3c824c8109103b2aac200a29b09495c6049b5de609ba44a3d44b3e509325a9c9091666b14088b612acca42444e96eea902c6412aec4d36f46822e2970b8153157219914167512c1112b32bdc4ca221a4b2bc33888b2ac01a0939825c940b10503529cbdc2bc564e59d63b40aca08f4888cf0b7406a23001646ee666ad3003248ea23214e768acc78ad75312f71458f564470c92c2491250dd61155f1adea9a86208254446408c515da822f065d40c224d5c9af0a70d1aa18a97125005a4665847764022328687a110321483152790b1a675bc7b5694ca8a913c39bab684215e98a996411998011d514ccc44104c9e0c58214e9c6f12ddaa495ed4a6a6e4a224a20748785558441011566660752227301324592316980b754a0a7a198b384ab7b396c5b68a141000d1100108a4c080062532000209504800625288400382400484400332cccd088aa44a96f54107544e86e00624ca952e0ca0285738a37086f5270f734392b79383124420802414002110744765515664976899032147528293409a08a653a71b4281387b95c56b1ba7c221000e0900108819b4c4c2aaa25319453bbb0190a328d3bc98102a2a29648c55b48c55b1643dda34200a4400076222a4ae155436c7646f28ca40942f8506802f576c8b25067314ad3138cd071823cb2ac293c9042c400199b3a3b308820994a8c034e3290ddbdb24d16252bdc64d5dd1d16490aef88caaa898ef5142ac4cc1127271204268ea54c0e0628ad68112c55837276f511793037328260400312444d10cb532ee666870ece0ac222ac08624f0a60e40305016b8c97350c8b34f7974937343243baa2a433341b329a8c1bc3c110190a3a84b2b842314818aa54de3da0c5614d589543094c9c2a2bd52331829b303b9b85d490954a9088190a5c3138cc385d663511aa5b4653e2c8db8e24d42a52091254a66897202222200000708464a586d14f28ea2c0650748cc2651936eb72548b6eb8958f3301a4bd1c4aab53bb52ab88088b5a5b1425302109b92a80c2231a81065cd3639c44d1db64e5c495cd0b50a900f72f5524ccc6eca44088c6e6aa08642292054920acb00e6b51836716e48c4f7536d12334262000a64002918259579240334396706576865856648b704312136bac809aa09c145827ba57b26c38abc77c2599a1384000b80400115290004244445e5ef1a5d2222219114a9eaccec168c249b014c852290070258e1f295e6f18a6d69a0edd885ecc9a9883276265374804547697054123194a0b2072a87563a68415481563763927624456521c0d4ccc1922089dd9c194850ce8060a5dd25469da2d4aa2a185115ca600 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 4 0 s0 := by
  have h22 : Valid 4 0 s22 := checked (dict := table) (targets := []) dictProof t22 s22 (by decide +kernel) (knownNil 4 0)
  have h21 : Valid 4 0 s21 := checked (dict := table) (targets := [s22]) dictProof t21 s21 (by decide +kernel) (knownCons h22 (knownNil 4 0))
  clear h22
  have h20 : Valid 4 0 s20 := checked (dict := table) (targets := []) dictProof t20 s20 (by decide +kernel) (knownNil 4 0)
  have h19 : Valid 4 0 s19 := checked (dict := table) (targets := []) dictProof t19 s19 (by decide +kernel) (knownNil 4 0)
  have h18 : Valid 4 0 s18 := checked (dict := table) (targets := [s19,s20]) dictProof t18 s18 (by decide +kernel) (knownCons h19 (knownCons h20 (knownNil 4 0)))
  clear h19 h20
  have h17 : Valid 4 0 s17 := checked (dict := table) (targets := [s18]) dictProof t17 s17 (by decide +kernel) (knownCons h18 (knownNil 4 0))
  clear h18
  have h16 : Valid 4 0 s16 := checked (dict := table) (targets := [s17,s21]) dictProof t16 s16 (by decide +kernel) (knownCons h17 (knownCons h21 (knownNil 4 0)))
  clear h17 h21
  have h15 : Valid 4 0 s15 := checked (dict := table) (targets := [s16]) dictProof t15 s15 (by decide +kernel) (knownCons h16 (knownNil 4 0))
  clear h16
  have h14 : Valid 4 0 s14 := checked (dict := table) (targets := []) dictProof t14 s14 (by decide +kernel) (knownNil 4 0)
  have h13 : Valid 4 0 s13 := checked (dict := table) (targets := [s14]) dictProof t13 s13 (by decide +kernel) (knownCons h14 (knownNil 4 0))
  clear h14
  have h12 : Valid 4 0 s12 := checked (dict := table) (targets := [s13,s15]) dictProof t12 s12 (by decide +kernel) (knownCons h13 (knownCons h15 (knownNil 4 0)))
  clear h13 h15
  have h11 : Valid 4 0 s11 := checked (dict := table) (targets := [s12]) dictProof t11 s11 (by decide +kernel) (knownCons h12 (knownNil 4 0))
  clear h12
  have h10 : Valid 4 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 4 0)
  have h9 : Valid 4 0 s9 := checked (dict := table) (targets := []) dictProof t9 s9 (by decide +kernel) (knownNil 4 0)
  have h8 : Valid 4 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 4 0))
  clear h9
  have h7 : Valid 4 0 s7 := checked (dict := table) (targets := [s8,s10]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownCons h10 (knownNil 4 0)))
  clear h8 h10
  have h6 : Valid 4 0 s6 := checked (dict := table) (targets := [s7,s11]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownCons h11 (knownNil 4 0)))
  clear h7 h11
  have h5 : Valid 4 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 4 0))
  clear h6
  have h4 : Valid 4 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 4 0))
  clear h5
  have h3 : Valid 4 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 4 0))
  clear h4
  have h2 : Valid 4 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 4 0))
  clear h3
  have h1 : Valid 4 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 4 0))
  clear h2
  have h0 : Valid 4 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 4 0))
  clear h1
  exact h0
end SupportCertW13_H44H132

open SupportCertW13_H44H132 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H132 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H44H132.solveLeaf _ initialCheck_H44H132 SupportCertW13_H44H132.v0 L hsize hlin hL3 hhas
