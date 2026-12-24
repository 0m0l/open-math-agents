import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1` (`n = 13`, 1x5+only3+all3hit5+deg3ge3).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H32a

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

end E19MaskW13_H44H32a

namespace SupportCertW13_H44H32a
open E19MaskW13_H44H32a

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
  let tier := if m == 31 then 40 else if m == 97 then 39 else if m == 385 then 38 else if m == 1537 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 97 || decide (rank a < rank 97)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank1_bool : maxRank1OK = true := by decide +kernel

private theorem maxRank_1 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne : a ≠ 97) :
    rank a < rank 97 := by
  have h := maxRank1_bool
  simp only [maxRank1OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with (h0 | h1) | hlt

  · exact (hne0 h0).elim

  · exact (hne h1).elim

  · exact hlt

private def maxRank2OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 97 || a == 385 || decide (rank a < rank 385)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 97) (hne : a ≠ 385) :
    rank a < rank 385 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 97 || a == 385 || a == 1537 || decide (rank a < rank 1537)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 97) (hne2 : a ≠ 385) (hne : a ≠ 1537) :
    rank a < rank 1537 := by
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
  (s.fixed == [1537, 385, 97, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1537) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 97 || a == 385 || a == 1537 ||
        (a &&& 31) == 0 || !(compatible 31 a) || !(compatible 97 a) || !(compatible 385 a) || !(compatible 1537 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 97 p) || !(compatible 385 p) || !(compatible 1537 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 9 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 9 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ u ∈ b₁, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ t₃ ∈ L, b₁.card = 5 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ t₃.card = 3 ∧ u ∈ t₁ ∧ u ∈ t₂ ∧ u ∈ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧ (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) ∧ ∀ b ∈ L, b.card = 3 → (b₁ ∩ b).Nonempty) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, u, hub1, t₁, ht₁L, t₂, ht₂L, t₃, ht₃L, hb₁5, ht₁3, ht₂3, ht₃3, hut1, hut2, hut3, h12, h13, h23, hother3, hall_hit5⟩ := hhas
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

  have h1t1 : b₁ ∩ t₁ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hub1, hut1⟩) (lin b₁ hb₁L t₁ ht₁L (fun h => by rw [h] at hb₁5; omega))
  have h1t2 : b₁ ∩ t₂ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hub1, hut2⟩) (lin b₁ hb₁L t₂ ht₂L (fun h => by rw [h] at hb₁5; omega))
  have h1t3 : b₁ ∩ t₃ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hub1, hut3⟩) (lin b₁ hb₁L t₃ ht₃L (fun h => by rw [h] at hb₁5; omega))
  have ht12 : t₁ ∩ t₂ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hut1, hut2⟩) (lin t₁ ht₁L t₂ ht₂L h12)
  have ht13 : t₁ ∩ t₃ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hut1, hut3⟩) (lin t₁ ht₁L t₃ ht₃L h13)
  have ht23 : t₂ ∩ t₃ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hut2, hut3⟩) (lin t₂ ht₂L t₃ ht₃L h23)
  let partOf : Fin 13 → Fin 6 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x ∈ t₁ then 2 else if x ∈ t₂ then 3 else if x ∈ t₃ then 4 else 5
  let S : Fin 6 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 6 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => univ.filter (fun j : Fin 13 => 5 ≤ j.val ∧ j.val < 7)
    | 3 => univ.filter (fun j : Fin 13 => 7 ≤ j.val ∧ j.val < 9)
    | 4 => univ.filter (fun j : Fin 13 => 9 ≤ j.val ∧ j.val < 11)
    | _ => univ.filter (fun j : Fin 13 => 11 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint T := by
    intro i _ j _ hne; fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | decide
  have hS_cov : univ.biUnion S = univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact ⟨partOf x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hS0 : S 0 = {u} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; simp only [h0, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS1 : S 1 = b₁.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp [h0, h1]
      · rw [if_neg h1]; simp only [h1, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS2 : S 2 = t₁.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁
      · simp only [if_pos h1, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx⟩; exact hxu (mem_singleton.mp (h1t1 ▸ mem_inter.mpr ⟨h1, hx⟩))
      · rw [if_neg h1]; by_cases h2 : x ∈ t₁; · simp [h0, h2]
        · rw [if_neg h2]; simp only [h2, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = t₂.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁
      · simp only [if_pos h1, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx⟩; exact hxu (mem_singleton.mp (h1t2 ▸ mem_inter.mpr ⟨h1, hx⟩))
      · rw [if_neg h1]; by_cases h2 : x ∈ t₁
        · simp only [if_pos h2, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx⟩; exact hxu (mem_singleton.mp (ht12 ▸ mem_inter.mpr ⟨h2, hx⟩))
        · rw [if_neg h2]; by_cases h3 : x ∈ t₂; · simp [h0, h3]
          · rw [if_neg h3]; simp only [h3, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS4 : S 4 = t₃.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁
      · simp only [if_pos h1, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx⟩; exact hxu (mem_singleton.mp (h1t3 ▸ mem_inter.mpr ⟨h1, hx⟩))
      · rw [if_neg h1]; by_cases h2 : x ∈ t₁
        · simp only [if_pos h2, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx⟩; exact hxu (mem_singleton.mp (ht13 ▸ mem_inter.mpr ⟨h2, hx⟩))
        · rw [if_neg h2]; by_cases h3 : x ∈ t₂
          · simp only [if_pos h3, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx⟩; exact hxu (mem_singleton.mp (ht23 ▸ mem_inter.mpr ⟨h3, hx⟩))
          · rw [if_neg h3]; by_cases h4 : x ∈ t₃ <;> simp [h0, h4]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hub1, hb₁5]
  have hc2 : (S 2).card = 2 := by rw [hS2, card_erase_of_mem hut1, ht₁3]
  have hc3 : (S 3).card = 2 := by rw [hS3, card_erase_of_mem hut2, ht₂3]
  have hc4 : (S 4).card = 2 := by rw [hS4, card_erase_of_mem hut3, ht₃3]
  have hc5 : (S 5).card = 2 := by
    have hsum : ∑ i : Fin 6, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_six] at hsum; omega
  have hcard : ∀ i : Fin 6, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have mk_u : ∀ (X : Block) (i : Fin 6), u ∈ X → S i = X.erase u → X = S 0 ∪ S i := fun X i huX hSi => by
    rw [hS0, hSi]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact huX; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [mk_u b₁ 1 hub1 hS1, map_union, hg 0, hg 1]; decide
  have hf1 : label g t₁ = 97 := by change encode (t₁.map g.toEmbedding) = 97; rw [mk_u t₁ 2 hut1 hS2, map_union, hg 0, hg 2]; decide
  have hf2 : label g t₂ = 385 := by change encode (t₂.map g.toEmbedding) = 385; rw [mk_u t₂ 3 hut2 hS3, map_union, hg 0, hg 3]; decide
  have hf3 : label g t₃ = 1537 := by change encode (t₃.map g.toEmbedding) = 1537; rw [mk_u t₃ 4 hut3 hS4, map_union, hg 0, hg 4]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 97 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨97, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 385 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨385, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 1537 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨1537, mem_image.mpr ⟨t₃, mem_filter.mpr ⟨ht₃L, by omega⟩, hf3⟩, rfl⟩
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
  have hm1 : 97 ∈ big := by
    have hr : rank 97 ∈ big.image rank := by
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
      by_cases h1 : a = 97
      · exact h1 ▸ ha
      · have := maxRank_1 a (hbig_bnd a ha).1 h0 h1; omega
  have hm2 : 385 ∈ big := by
    have hr : rank 385 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h2_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 97
        · exact hr'not (h1 ▸ h1_in)
        ·
          have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 97
      · subst h1; exfalso; revert har; decide
      ·
        by_cases h2 : a = 385
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  have hm3 : 1537 ∈ big := by
    have hr : rank 1537 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h3_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 97
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 385
          · exact hr'not (h2 ▸ h2_in)
          ·
            have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 97
      · subst h1; exfalso; revert har; decide
      ·
        by_cases h2 : a = 385
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 1537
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
      by_cases h1 : a = 97
      · exact Or.inl (by rw [hfix]; simp [h1])
      ·
        by_cases h2 : a = 385
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 1537
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            refine Or.inr ?_
            obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
            have ha3 := hother_3 a ha h0
            obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
            have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
            have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 97 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 385 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 1537 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover (label e A) ha_lt
            simp only [ne_eq, strip_zero] at h
            rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
            · omega
            · exact (h (by omega)).elim
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
            · exact (bit_hit_of_nonempty (hB0_is_b1 ▸ hB0_eq) (hall_hit5 A (mem_filter.mp hAJ).1 hA3) h).elim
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
    have hc1 : compatible 97 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 385 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 1537 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 97 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 385 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 1537 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H44H32a

namespace SupportCertW13_H44H32a
open SupportCertW13_H44H32a.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbca9786541320bca9786542130bc87a96541320bc87a96542130bca9657832410bca9568724310bca9876541320bca9876542130bc87a95643210bc87a95643210bca9785643210bca9785643210cb87a95634120cb87a95634120bc9a658723140bc9a658713420bca9658723140bca9658713420cb87a96534210cb87a96534210bca9658732410bca9658724310cb9a876543210cb9a876543210cba9658721430cba9658721430cba9875643120cba9875643120cba9657821340cba9568712430cba9786534210cba9786534210,0xbca9786521430bca9786521430bc87a96521430bc87a96521430bca9657843210bca9568743210bca9876521430bca9876521430bca9658743210bca965874321065a978cb3421065a978cb3421065a987cb3421065a987cb34210bc8765a932410bc65a98724310bc8765a942310bc65a98742310bc65a97821430bc8756a921430bc6587a921430bc6587a921430bca9658742310bca9658742310bca9785631240bca9785614230bca9875631240bca987561423065a978cb4321065a978cb4321056a987bc4123056a987bc41230,0xbc65a97843210bc8756a94321065a987cb3241065a987cb24310bc6587a941320bc6587a942130bca9658724310bca9658732410bc65a98743210bc8765a943210bc6578a932410bc6578a92431065a987cb4231065a987cb42310bc6578a931420bc6578a924130bc65a97831420bc8756a92413065a978cb4231065a978cb4231087a9bc563241078a9cb5624310bc6587a932410bc6587a924310bc65a98731420bc8765a924130bc6587a931420bc6587a924130bc65a98732410bc8765a92431087a965bc4231056a9cb8742310,0xbc65a97823410bc8756a923410bc65a97832410bc8756a92431065a9cb874132087a965cb4213087a965cb4213065a9cb8741320bc65a98723410bc8765a923410bc65a98724310bc8765a932410bc65a98742310bc8765a94231087a956bc2431056a9cb783241087a965bc2431056a9cb8732410bc65a98734210bc8765a93421065a978cb2341065a978cb2341065a978cb3241065a978cb24310bc6578a943210bc6578a943210bc6587a942310bc6587a942310bca9658714320bca965873214087a956bc4132056a9cb7842130,0xbca9658721430bca96587214306587a9cb432106587a9cb4321056cba98721430a98765bc21430cba9876534210cba987653421087a9cb651342087a9cb652314056a9cb783241087a956bc2431065a9cb873142087a965cb2413087a9cb564321087a9cb564321065a9cb782143087a956cb21430bc6578a924310bc6578a93241065a9cb783142087a956cb2413056a9cb873241087a965bc2431056a9cb874231087a965bc4231078a9bc652143078a9bc652143087a956cb2143065a9cb782143087a965cb1243065a9cb8721340,0xcb65a98741320cb8765a942130cb8765a942130cb65a98741320cb87a96542310cb87a96542310cba9658743120cba9658743120cba9876542310cba9876542310cba9875634120cba987563412065cba98721430a98765cb2143065cba97841320a98756cb4213087cba95621430a987cb5621430cba9785643120cba978564312087cba96521430a987cb652143087cba96541320a987cb6542130cba9786543210cba9786543210cb87a96543210cb87a965432106587a9cb423106587a9cb4231056cba97821430a98756bc21430,0x5687a9bc431205687a9bc4312065a9cb784213087a956cb4132056a987bc4312056a987bc4312065a9cb874213087a965cb4132056a978bc4312056a978bc43120bca9567841230bca956784123065a9cb873214087a965cb1432078a9bc654213078a9bc654132078a9bc564213078a9bc5641320bca9567843210bca95678432105687a9bc432105687a9bc432106587a9cb324106587a9cb24310bc87a95642310bc87a9564231056a978bc4321056a978bc432108765cba9432108765cba943210bca9785642310bca9785642310,0x6578cba94312087659acb431206578a9cb4231065879acb423106578a9cb4321065879acb4321065a9cb784312087a956cb4312056a9bc784132078a956bc421305687bca9413207865a9bc421305687bca9423107865a9bc423106587a9cb234106587a9cb2341056cba97843120a98756bc431208765a9cb413206587cba94213065a987cb2341065a987cb23410bc87a95642130bc87a9564132056a978bc4213056a978bc4132087a956cb3142065a9cb782413056a987bc4213056a987bc41320cba9658734120cba9658734120,0xbc9a658743210bc9a658743210a9cb875643120a9cb875643120a9cb875643210a9cb87564321056cb78a941320a96578bc4213056cb78a942310a96578bc4231078cba95642310a987bc564231078cba95643210a987bc564321056cba97842310a98756bc4231056cba97843210a98756bc4321087a956cb4132065a9cb784213056cb87a941320a96587bc4213056cb87a942310a96587bc4231056cba98732410a98765bc2431056cba98743210a98765bc43210659a87cb32410659a87cb24310a98765bc4321056cba98743210,0xbc87a96523410bc87a96523410bc87a96532410bc87a96524310bca9786523410bca9786523410bca9786532410bca9786524310bca9786542310bca9786542310cb8765a932410cb65a98724310bc78a96542310bc879a6542310cba9658742310cba9658742310cb87a95642310cb87a95642310bca9658734210bca9658734210cba9785642310cba9785642310bca9875623410bca9875623410bca9876524310bca9876532410cba9875642310cba9875642310cba9876543120cba9876543120a9cb658743120a9cb658743120,0xcba9567812340cba9567812340cba9785634120cba9785634120a89675cb4302165cab89743102a89675cb4320165cab89743201cb7856a943210cb659a7843210a98675cb4320165cba89743201a986c7b54130286cba79542031a9c7b58643102a8cb695743021a9c786b543102a6cb897543021a986c7b54310286cba79543021bca9875642310bca9875642310bca9875643210bca9875643210bca9876542310bca9876542310bc87a95632410bc87a95624310bca9567823410bca9567823410bca9785634210bca9785634210,0xbc87659a42130bc56a98741320bc9a658731240bc9a658714230bc87659a43210bc56a98743210a8c9b65741302a8c9b57642031a985c7b64310286cba75943021bca9785641230bca9785641230bca9875641230bca9875641230bc6587a924310bc6587a932410a986c7b54320186cba79543201bc6578a942310bc6578a942310bc8765a943210bc65a98743210a986c5b74210386cba59740321bc6578a921430bc6578a921430a985c6b74210386cba57940321a976c8b54320186cb7a9543201a975c8b64310286cb7a5943021,0xa6c9b78543102a8c967b543021bc87a96542130bc87a96541320a6c8b79543102a8c697b543021bca9786541230bca9786541230bca9786542130bca9786541320bc87a96543120bc87a96543120a8c9b56743201a8c9b56743201bca9786543120bca9786543120bca9658741230bca9658741230a986c5b74310286cba59743021a985c6b74310286cba57943021bc9a786523140bc9a786513420bc9a786532140bc9a786514320bca9875643120bca987564312068cab95742103a897b5c64032186cab97542103a897c6b540321,0xcb87a96532410cb87a96524310ba86c759431028cb5a79643021bca9658743120bca9658743120a8b569c7432016ac7b58943201a896b5c74320168cab59743201bca9785643120bca9785643120cba9786542310cba9786542310bca9876543120bca9876543120ab86c975420138bc7a69540312a7c9b56843201a8c95b6743201a6b79c85431027ac869b543021bc87a96541230bc87a96541230]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s18 : State := ⟨[2180,2082,1537,385,97,31],(readVec13 [0x6403081600a8a08502280940290848224092028884422209102848422210505082441120850308144091820c085082821220908,0x2481220904450224111088443021410906203081820c08520288141094049024412108c04502240a8052028814209804a02480d0,0x2881420a08502]),(selectMasks 0x3efb7f7bfffd765f0c00 initialPairs)⟩
private def t18 := readTree 762 0x214000a1202e114a10008a08008a0809865281404c129288404c82405c82105c82205c84404c81405c81205c82404c82a4041704a90800490400490200490100490404c5281501304a41280980c80b80c20b80c80988505082e0973337854a4476964a6349222284511032116302b09c361896842102c50aca735b9879a4bc56897acbabc85745b2159d58d5895a0ccca09126aa40d05c44c11c2ae4f0ca28900a282c596e25f255a09f05699ed12d698a8806105c12cccd14b94e8466672b310f64888ea06422e33660d50c6708c1909018ac34b3784ee49792b3436454b36e8b5824128098252b3bab5351411999b92223ab4081a08c4ac984d5b99813852121506362bc0dcdbb28d640e34ad924641530f397372e66ccd10943720a65484302c0ea40cf50c1068730072e34a844b3482f74b8d28b7632c34539088bab38d5000429124d991c1bcd948250b25228810e202e3c349dc3162bd43cb2985ae04d0b114ea4d2e666cb04eca8806424622e6135790614952d81961042acf71236ead254b8f6c9728b34240d00b80c20b84505082e0935456c77476a3a6a98222295110321134792c0085a5b7ab7210205784693a5b368bc9146b8abc498645a60cce109d62911154aa25c0c848585d800e24d0ed52dd8169c2da25e884626d68961a6e531e925806105c12cccd0aa4f46666af2f05088a06422e8276816e0c786cd40e92f0a53895625351714433950b3648b3c24444466b2768868ef54ea22204a2290c51812f04820480b4348c0ac6f571326f6d98ca7367512cf382b908b642b8dd554c38131b13aa4826455c8455d86541dc928b1c89b12a2c2398a109b8c7066684aa8a88a4eead0064246c22ad460f26901348ae0170308ace5243375091532ed76d1c21100ac810024808021949240d00b80c80b80c20b8648ccdaa91111556595d4d95d8444409060884252ace4e82c13061168062b1c98eda32de65da2b1ad5f254ea806405c06105c2288e86d332b4466748ae8230c07222a44700c04869716f20334ec030b35966aed0c48f56ed714aa93c03082e09255576488aa32445956a5b997660231127169c81054a09038a98a0643b75284c4b89c3ba672637cb45a4122222b9192d4999b33b3c2a8882109410ab0205a1a3ccd1029d40854ab3dc6344e1d8dbb64be2d41d00464a6888a734e6ad0e04c284422a10096555296c8a0f50034b30e6c26f152cf726d8b071c43b9a99311555b2429b98888cb350210aa13bd84ad3d8a805938d45601b62c49a65b4e49b45b1c24e4c530903402e03082e1148481a61420b8448888d84444d6656d6115d980a2a1cd0410ae8a4985ec6026540570ed299d65f2a130d91d4f298e7055547862423495343a0521632115398ab506790a67b80a912436a874a7c72489b4b58978e01841704a2222b3341b49d2d32c440821090939a5d402a4b020833c4c00ac933d1cd5d3ad91bad1dc9b4b00001096d4c445690f222268a1430664e4f80ac0412b2a5422ae8d316789497194d2f1686d30f3021400ba1100ba1200b9940a809825206404c12904a026094905202609484501304a6333444625562858496370421172409a103454b8c5790ca07372695a3b9b2681a568cb197a8b359c10d11cdd4d48da1590108454c902266d005d2015e559e828cae18649cd469a1eb2e5a29aa40333345522224665c78138a804030122a36b53562b91a712894c0a75678b947654899760949211110ccc8889941c1c1c5328260cc052c9250c46094da9c495d822ae5b15eae61e172596896509445556667223544353650421132143077640654ab69002ba88c93b127ba86791a587cbc98589825e4a99554d110d0d0dd9409445c850201b2685a2ad64312c2628d2c99ee5ccaa18ed6322ddce60222555348996835436654350261812150704b29c5a79860a970b1a3487bcbc4378a13b5ac6a9839c0d9a6609695dd152accd9444411c4c889431e6980e6a014c585e42a090d6d992e07129626d2e1eda7855594a2227644873436c9417052181234cb006585a79a26b070ab136ba98ca743c619b85c39c7399e12254599688274736445895111203b163227b0c895609a9a801c790135a47c6814cb3aa45c7b3a7b42a010903484a93abaa22b4c219bb54011898930a9cd2014d025ba050464c62bb10dc955bdac4b3dc6324808481a4244cc5c48856d0d5b2200ca994664c11dc0d19cee88211482486d915c85a2aea19e5611623848aab92726cce44514af9772830820463026cf40d34a4560167918d60a33908eb5193428e76e8d524e8b4c052026212064917573522266434743a830521462813989a07b107072a676095b349a1841538b9a845bac6a9010888a239b13c1114e234c00001a628d5d99b2050ab090a2d292041282343c9de5461bcddcd3b4643cb85304445296d30222ee72f000068a340068d0e636ac420b94b64054a9152c769928e7196d4f3192c53441082e41102e40c02e40902e2150440e82529080049020049010043292491999ed5214888ccce221a699d11df140c86444e4032a18d8e0b25c20ac2969db26c52de717296e12d4852916c0555466799286473936c269110521453320358a95bb6309a1878019a26847b1b947a1ac48c27ab469e12a221b3d1111b99aac95db40cb8190c0b21400255a1e4aad48215c80bac3549d3c0dbb462cb10bdab51086cb0ec84a6b4844ccc1242e6822b3410f20acb40e5076c1048f742566f1592a30952769202a22333c999911122a322c2e5388118b38c2013cb4211351cb059856465a28bcd42dcbad58e4561ccad20a8950d273064444acee933110ecc0462a228579061284e4012f174138d6b834d0af578756ac6f74c88f4c2492a4229b31ac999b53111248888390c3a88b9460521a058310e1505cdaa3d46363cd5ac24d9b64d1a500c9170444f68f8e223000724acb08ae78c542c6212842064201134ce15792f08d490f34b75242a4341113ad3b3888c001cd82041331e5911a50ca29081809cd3c2b25bde0a54bac3cd338c908888b2470aaa70e644c6f00a42270c2aed21928a81584800657516cf2556232ed50cb14f6692c2222434d11999ab4bb8a8a8190e09339aba04d2181e20545d3861428db4ae43b15acc0d933b4b120400920200845240000aab90f4d044518b6ca222666c81532f2e4820a8040a665629948637912c5562f0cd0b357074d8e2b5022225c19349199ad2c2a8888210bb3908d2a402185bd84adc809c3d49b142b56495bd42e349ccc0c666b04452e888ccb254cae3120842a30e64811526816d64615721098c34a42f92f56ac356f12a73c08889e1be339113cb5000221e28d0435c004de32892a0a1284129a133dd4bc249bd44da539cb39ce0844045202008452466672cc4588e9488ab750c5732d0ae0642302e816780686caa4129492a1193562ed2e515742d84b0f78ad5430206789000063798a222264794341156abc78119c13650223c2504725104b8a36796a479b98a3348904980cccd5d91e091115a21d5459a40c8560a45ae4e00d0c2ada1650819cb2e6861e9669d2e9c85b152704444535875633686978111799b032127651109c8b43a3008a14b6402658ac9782b5b92a9a6cb7459e24080124040118200a18200a90a0540701287148eaae484aea666888ccecd2f0e0642324272d1818ac074a0d604d4af53197097239974631505792a95461cd3aab912ba99a2233b33c38190c090ce034d842b21d2a3051023d65c31dc641d5ce5c9560aa4e10880990280b90240b865288404c1294840024820024808024820262140a8098252c010c506404c2282501304a414809824d998e948891116551e218e98c81485c64a26f02d958200a9d29023320da9c65d68e6f05cb2cd5066d0e986448223355722547749483023161512b0cb7842027a30ca58099c846a71349a6b76931a95b8459a0d99515d0d251518cd94888208584c520025e19294c9e82e481e70daa2c45d16f26a9f170a254e68496776456485553342226b87092131318b2700b35573c52a020ba1a49cb8664a89b8a97964781459e30043144a337346494556444575a222886132003607c839a134917b218152b80a456b7986ab97780a2ba56945a00888e9d2254cd99e129440d0545898d5af01c8e01a902724aea6114dc452e72a1e6a05eca248c010c51282501304a4ca9b45a313999aac13d5b08190c8ba186305d49c1aadc8615c05123b4c0a4310be552628be2aa4f08f2ab0c448aa66e4cc80a4268622b4012d46aea76c4104c1230e99568f7512f71253176d202580218a2511116562ca8cd4ddaa29e59c580c854c850dc32250e8182e9d2c903055dae6149aea2a571e48631a288c010c5128886acf04aaa6844d546e08422d26294016d28af78ae50b2c04712f62ed1564e350a87387128600862894444769553333967281510421712685bc04894340503a535b0a8791b621287a9a87992c6639410880564040108a492c010c512ee8eacd110444686b758d122ad4064226d3860410e70cef1960e419237952a8c97582b5097536a848b486008628944443537636933578866510421295214b86a0430c4a0b67605a37a9bc5317892a7b19c85763963004314492a99191922343aaccd1a20882c8b38932c4a052c20283ca4a00c399535c6455bb1e5e1db8d194d180218a2511128c8d664cce65605858108485c9501eea50dad30820e681e1a9c72d54da2ada170619d4e58111167924a3222b668000448451a09073c1b846512251a26030a5443978bc6798b389687a3b4929c044457162964889cde9f0000d26d869200d4880c5d8487210982e9812295cd26dee626e311e54ea56804280174220172281501304a580218a0c80984504a026093333757656222465484746c8aa039116195092c73037a067a282cb0bca481954b5618c98b5742cb24a204449980009719d7061b14e429d1c9050c2284e59e0048c16c6d49269a289e56e1aea56115a50c010c512e86eccaa4910c7292ab125426a008044b34378ec2d4cb62e2b5747930084708e19186d727485306008628945558877629333a959c2741410321812467036a95338007b8b9705126a4b5c6ab914c2c86aa7549c04446e6d08e08cdda5e800093214682c1d1856a1944ca44c98140d5212dcb2a689e611aa631ce0da78908004901004608016608046429206106a1266d0aae99156af2c66a9044eac98206423442605416738a72f01736581790d5229158e8d2f0af96c94a9506008628943357585764553966222740321984117b2a0635609b9600628a8a534b7137b48ca79b2c8a54962154a9a70d088999d522611a5008c45cc549c2f254829a9942f0c1a8ede050a325d26ae70de11167052cd50444a88ea6690ac48b30e0642ea2624e7414cec07650120a57034d36f9972c9715318294a9386008628948836645533554867403212121796b079b838a0864aa9809a25731b3c2b569c47a6548a24200124100118100f94101990ac010b105404c2282901301501982501301901701841701901318ab42d39312a223b99c22ab1481908b09901d0543a49b9285e2358462a48d3cdb10d645ce53c64aa4f00c20b8259568e90888ccd596511185c0d0565c846de2814f00890200926262959ec69a72de2e98dae56e60c010b112ced6a44508a64f0888b32eb420682e6a2c940170c44b0c49616980756f38310326f993426d34c53842202640a02e114a2101304a52100092080092040092080988502a0260940c809825209404c1290520260946b736326a455c33a5445778280321611308908573b34ba790c58076745ca21ac62198b2c6b499ba849a61cd5091cdc8c888cce296646d801d80e190472ca90c86a72a50429da6e15d0ad614f211a5d60966876654874749454333652220321562143209c0641a380a9692b0a17695c89a4587b15b8a87ab7b9a21195e964948d55110d99dce85080c2010ec65c596e91e5a8585e2896e182495e8ee4a132f0ae55a78444525b297225233768465071a6008332139ba142c5359471481989b6ca076a25908b06aca78b549e11192d68a220cccda99e56d545d8108492c55c130250e5620c14e2dc09ed872a5ae4a9449da6b2a1e0e90944458966773353c62224987865a032123514207bca43086c6204870bb19c65a495a87bab951cca1767a610880564080108a491999ae3d4cb3225a4343c2d0b38a819090a91845481a559a4e306303c8c9462d5ae0a5d423d92bcc32353088886a64c6e66730aed2a2208424ce42300950860b395013603592d6eaa6cf716552af8d706f302999ab494442221b1a9abb8cc8310908921e24859a4050543a404bdb29d648abe5512b65dbc32bce066672a494d4c890ab2222aee06422cc4896e720682110402e0d6ef58d1372b491153784af574b341aaaa21111c3a12c2b2b4c49888230c9b9ba4e5d829024d104d9050e432bd0d8d6453b2645c56294f09100169080164502a0260940c80982522aaa44391199949abd2cab40c108230b8b2105e50299c519045e1c580b2294bd5a548be333d4cde12c5300b00160a80160d00160c801614809884819ec5d10d8dd95d98d9554108610485ac2c151a8d4d4260e68249d206ae05a4deca309ea55e305040d11266668e570d0a88ccf34acae06424b242212700686ed140c8d2e1744ea98396b13574999630a930000024b1339919c454d088925a850e123b0e50328184c43289c2da1ca5165bd39244c4e1db3891ce1210009204008c0802cc08016852481601801501801a01801901810bccbc4112999b4234a33bda90210b898906501cc5c1c13d849d8564a3528c25acd625162b322e2b4f00c80c025191565a298d4da11c88a1c0c844c845eca6810f1414120289d1a62e960d9e6d1b15e5e26952584acb116c444666ce9096aece064228482135856a0714a112c57003368ed94c7396ea3528f52af3002c03009783832654649552204213713612a408596509a250752b81347a969ba84c3887ac968619de248880cecdc84442c020d64729a110691609cc1494840c85972da69e61e9824ea132d324c2684669a47725a956b622694871503218313420b7c065c8b97280b2078136a95c5c8a4591baa3c7549c24200124100114200294100290a05404c1281600281500281a00281900281901314dcb444088e662a0aa0aa12a104519b3992854e5c043d8b060e03db3a291cd5ad2491b395490b4a0cf0eacecf24b0666aacc4ee88a064226422e741300696a12d6d0f2116f4938524915788b4d790a9301111c1a21aa2ad34c43bcb428138a1388a8390192a4b5a4605338309d25ac1cd65b29d4c5d6434d10240b885002485003884801485409065894a0483384a52100092040092020086524924924666c8ec44450ae888aa6ed06e0843222415810a6972ab85340a4192d0f68351758ed59730cec63166f482bbb299a12329a2334ddd0190b889184e05d3a21b3aa584540162c1b8cc12cd63464ab48dd424c0c6a8cac6b0688866644f2c0842422264f017808e86112550d40cb536f4cb319274f6b4b712ead3423b22b219912aa99bcb14c0390a0b0944d04d82e29ae190159d3b24c5d0bda42533dc0b3d4c1acd0488af64d0526670448af7426c0a6004742ca2868a5782f337032050f48d0cb2f4f948d73411093422cb29911249c1ca22e3ab0c1010180bc15e359c0a3190dd30bde22bb503ae454acbd25c9d622cd088c6b044452666928eecac1003840e10a4f6398287468864e022561590d2cb3794b2cf15356d0a694024a94cc64452a66c9108eaa820642422e6f6417206ad1584b0119330a82f74a9394f194c956c72c9382b3a23c1ba319a911202908b1189d104c3858a1a64104d5dc3a2d4b2dc4ae3d39ab45b2470d1444666aea888eace2860ca040632557882e49426d3703314ec04af0b2d68f30b870c51c244446588529593368222571678042161332b3c4a04340b0b821208c67a5b157a96c5976ab1587a978a2111195e660cce15c899580c85cc8450ca40210dc12ae4971a56631e85a269dae906ad96216484888e6b0cf2cc666d3048e4aae206430ea21658b34871815608b2e08586c3714d5782c5136cb375893442aaa449bc999a3113d32029093a08995400429c82d6192361b8cd325c365badcc0c34d3b2490a8aad0ee4c667072b4a4882cc2e10434248940d812a678f66e0c68e104d4339770a9533714583378ad482aad24b2335a1a3b2911150888c240190a1cbb394005aa0caacb108063541ce5bc59b565d4bc1e3d5c22d4120400920200845248dccd168888a6511218d6e86586181085c45d300828d0d66308c42432eda1295ae1f26e159ea6b15ad4e980000b8b732722237c95a1113340a695816391054020474238154317a926b379a67a89ba8b6c5289c11111d4c88e620e55d99584410860d48502e9e501a12409da98414ede309af2e7295c564ee8da604444b839262333558a11155042119726357480431b00ba71095386a73c2856a9b2678aacb9659818dce54888aa9519215144445ddc0c858d0e1ef0820ec41aa4805ea7291b1672ae2615dae1526ad52804220229010042292499554de08889120ea5315997305180c845a1f2e4a4161410209b2d01e85cd5a6ae9ecc66ac64e2931d16980680d00610d00640d00580d04280cf4240cf4220cf73321500d980aec8ec632a4e48072e763935833518368b1760cf1464b6c50e8ac0a86469181999ab3c4d222243394b32b88190c3928c811c01a1de5a403248832d5be0ac54be4d58cd2b1234d06666d248f10888cb2f6acc2206424ea4294a720686101094d0028f456ad38d78f957232b14ed33439b544911232a22b2c5088bc01908a29bb5e105d20c0501488645e4a2b9b53cb1d4365c92dca2cd0eeca6a444568872cb542222c680e430eb15348414e8217605431612772b0cd136798d26eac788873c48100248080228400fb0400ba1468f94ecccd72774b104444aeaab88360642268250b8120cd9014c4a84f0116b2f4f526395369186e9572a958239a376666b855892222a44495032181714642cb705076906245b063578938cba38a97cbc3a91549c08890ccd55de1a2aa6581cc4c4509499cee016a42c0ca6e5969859229f216ad326105523090800490100460801e604017429240d01980c21980c81980b0198855aab56111119c99c44232248a9002a014a60d298bc558a41990dabdce3054d5b8343cb5e534b9b4e085019a24219884419a65d10d8d5949d8d915410845c8612e2681180d4e5420416a2dca93271ace5e6a89e62d4e300610cc0640cc0580cc3266688c44b292d2f10a940642264220f065860c969251414f12ca916ed2b5738ed14d6eaa92402c06609857249342349766aa2458206311771146cb0659a06c59a0a5b83b24857c2b8a3cb9543792289601603304cdb08bbba52a0aa2a129440651c349cae054e5b80c09b845303b122cdd1d2a11b4158a10b10cb18751244456e6ed28888ad22a20642c6314ac94418e8e010492a18922b16cf0c7756af2756b22f33848100248080228400e28400ba14003a11003b141240380c20e00c20386505100e05080e05083819337358654a674666772222550321134a2b9308b36c77c0219250b76948c85a91b178a4998b54a549e10d19888a95566ea11a1c0c84844c421c8ee101aa549001d91aa1ee64eea1e9671ad2715524866567222983333a5ab9b44475032126189a30270163c4682044670cb5a195789bc98b57a4ac8549c10a0031088031088028ca508809825288404c1294840024820024808024820262140a809825206404c1282501304ac010c61282901304a2221b31aaa9ba999ad5b133ac84108be184a63821c358a2b4850324d1ac0d95c3d0e14945d143d4e2b530914eec8668acca66a4ea540c42e82392010e76d0e7566e0b412a28535164d897053188cb4326b341b32a29a4ba22a3199113284109098d1004c3b23a9b2c903d048d9b4c564c22dd38c3d5a545a9cd0caac66d292c66eaa8444f2110384040e96431438a726aa7250363090d94e120f0d575728d8f69469401a222cb912b1aaaa33c4155309c8210b8e1a45ce0422b8228145304d8b291e3c596538d5b49cb0d5b1d20b0043182501308aa3b941219219111ac349b0882b08a45955db84b90c0381c88654a311abc5c9a362d3b55e2ca41c4f180218c25221d51988d54e8c88d01c8592445681a1ea1426a2d882c30648d9d60dd6e24dee8b1250e4048888b56d66a666f0c444502b52c20843922ec0495808674cf165412172eb0d8350392aceb18b0f367474c2223391139999c33340ba8819090caa21a9044a184d559300252d3c0e4d8c54be5bac3c2b33cb091001d202008452494999ae51211322221b1ab98888bb8410abd10bc6281a264e4950805b8c531cade5a5434dc32cd345bb1d3088886a64f26666b0ecd0ca208424ce426d080e869814052c14b7152d79262eb179503572af2b301b19ac153cca2abb44b3888a30290924119d854c1ae2805a48c980d313a5c60e3555be24354bb3ce08888c64e4a6667532a2ca2c084242e50981152861687452141130ed4396b86caf70cb8336ea7302ca9a213914a23a9b28888cba8210b1b942306042a0a55d11885854bd5b62e5b39c364d1cbdc1cce09911162665f0ccd5889e8555450208485a0d0c30290e6c2ce496b125e1a8552ec9daae30626d9d5a7833335a97a455728711140321192684a423803510a0592160998a7456b4b7c786b789a568e10a005d08805c8a05404c1290320260933336742788a5467c8565481111490321796210c0a537b439a85105b017b698c2a42769abcbac49b5c54a80cccd64a195119a11e25155dc0c8690484edec20d9a4ea601425ee4562b09a0916f29e6f05d9166842280980a819414809884819380218c128098c50d119495c954d5922200c858c4856a7201142dd9022b01e0dcac5a69c568d2e5e5b22522400580ca4280c9c010c632888ae444a6f286aa0842e62430900d6a940f3304a060cd6a630f463294cd0f54cb30c2333649222245447569b177781032118635c7b2a034b0704297aa099a45861b198cb65acb96c8459c11112a089cccda2a9c5944108485954cc192610d2ade4a80c28ad58661c5e71aee5731e164090800490100450800f50400f42925a934766665478839b22227c4c4b850321a19128c606a8c0907624a2c06a957b38134a5b8b43c3759b154aa1154cd25e19ccd508896921c0c8499044c81a254dcc02a4a1b02ec615e9a5ed2169e6ae2ad95260359092222b3685811119000334a175737601642b4620c542103c02c9ab38ab95688a59698ab7839c12a55678888a222643333747641230906057135a852291c1836bb819ba7465042b9497aa7cb40459a0889e69e044619a1c014c66d952011d4680c8458cca580c94261daa9172a5ee5e12949230b22336934436525787104515b698115a80624076ac65007cc239ba813c2b8a79743a278c24200124100114200758100390ac010b105404c2282901301903230043182501301503201901318a11404c12ac6a884444b08e8c74cb10084262c28e0050c989674501313412ead7039734f86a2792f34f6ad3422b2199291243b31a20310a89891384d1b041b5c925045baba5c498b22cd8d2bc4e53a447180218c0b01900a8190659a2e54cd108d0996e9cd44a815d8005ca2719145918c5d1c7282ca4d60a28ee72e2669224e50c010b1136aad46667644508accd49128a24612100e6e582ca4530346d162792f748ca178934196f3094e8b384840024808022840062820062440062420063149034063830863913373865444524b754528224611110321a38710b30683b8aa942109c019754ac6b5c6982a97bb65c9754a6018431c4b33342abd51999a943c9242281908ca38d81e35031da3528255a84124dbe490dc153c142cd3aa4d0960086309c222c36657434422952311049113b4729407682408a06915a0676c2ba38a835b7a5785b6a359630043184c994232321b2913a281b8ab1188a05485c4b4644a103d031dacd0b22dc2c1bb95d2944180218c24e0d0955151149dd580c85cc98469c0e2e4d2e52d5c182205159ca4a6a22ea569b2522077839222566563744445c1119503212b7811bc294076400724160a935abc8365bac8ca9698375549e242001241001142006d4100390880150a00158a05404c1282841730042dc1a006c19006c1901314a3bbcb212ad31999ac61662a088190c09261803c5b9e55b2e085483b922b4c5d4b42d9245d4db4d2a510889470aa6c4444ef58aa2663004a282f125812c0e844896a06cb20d26e371434e71770d5374c71382a22391113999b223bbc8888aa0190d2c1b0b1843821dd649388015d63dac34cdc2e5564dcb42aa4f09100ba2540902e894941102e8951100bb1040bb4020b91020bb0900bb2020b90820bb0500b90480b90420b90440b90300b90280b90240b9c524903402e03202e03082e194855a392222776333878445a1191032181620b9675353c7a24101720bb9a846c5ac845986a9bcc9ba7645aa019017018417089999c2a12d2142a53bcab33501908a10b3c9db9c0464d03b65c8322b5e52a0cdb892ce412d25c45cf00c20b82532a94641a351a212b2d53cdbbb01188918c5ce502a38303253ad0420d42e4db93cdb1d8e49e415ca2d11466f0444f288e72ccd0ab0a0642834826c052c698a16e4c0136c36f14738b8f6b915512f628b302862c47433455544958675aa11023136217bac90c45096930a05a182b438a76876cb9128bc7a9b745a008c94d1114de58d5e840905049da821140a4a69ad022ea02255e98c5cee064dd645af24e383833b72222447799454b6656c11103215638a69c40373a0072461206c1c5ab97b85a98cb15ab79ac854a61206805c06105c228aab064f2ecd26caca88b0222206432e48218f00b7314d4e8218c0f668b3854759757072446d5708b4403082e0933385627426663579a44450321172813abb70369c00895460c58c49a7169ac281ba2538a745960cccd5649611565ca60445180c845da92da8c20d4432825c71c18b16521ad71e252e8a1eea5166088205d88405d88105d84405d84105d82405c82105c82205c81405c81205ca29246666a95394cc48892cf72a2c310a0642e2446f156069806980300d9176b34e2b6e935250ceb1572ca8b4c1999aab43a122a4b2d4abbc3401908a3909c84059a3a9e45bd2045b5c8d3ad360b2d495e14b522ce06666a88ce848894cf2ae2220642b0442216720696b9516b1402cd9512ec94f3744aed2f30c8f303ba9a1a3361224a9a9888c2a28390a391084c5633a5845300cb6581db51d435cc11ae539cdd422ce0ccc6aa444944a6f708eaeee4b40682273304f9430c00b8048ed80d348e436774a931634d16734ad3c40c02e40a02e40902e194941082f44202f40c02f40902f214924b00431449c99a52a394442a23b4dd1088ab0190b89d2584041a1abe35880c034b1262dcd13cd2a613dc935642b52180218a251110d4e98d8ccd5e61995410845c944ded0410e01a48181ad6aea25f28e6e1f2288a5e1699658c010c5124aa64646488d0eab334688220b22ce42cb12814b140a0f2928030e654d718756ec796476e34c934600862894444737b2393338859161604218122575048a4306b3b09b2c0a96781ca5a369c787591a67359615d4d0c50d19a925de2221ed9814485cc89a32e416aac241e182a2cd071ac51d725870d4d0a6922704b0043144ab311c1bc22299334dbb888a832098a1134803c31de32d5880a38611c2d4d9bd65e4c2c513a43cd180218a24cccd509a111166a19940c845895c4c29864d270e11c12c149daae6a62dee8a0a5d69d230c010c5126666ad0548894d322a20642a2448e616b1269387480ac4e16eb430d82f5156f1530c8d1824ccd108aee7274ecb68e8b150c98062446242f2180c7715410f2cf700984ad2a74499692334f7828b40088c5bcc51112343800223a28d03019a192dab890b4d1302852a40cdd4313ce3c5bcd1a4324a044495062226f6f540008868a34cc08cf1020ae4236b8a412414850c7727934730f52e690872841082f44202f40902f19779888b11355bb9755a1a96822736045224334506817ba8981502751807ba16394cba6c6296a437c19a4206017a0481788a35544422296634a576a5b69781895ac0321139718b00c5464742c0b26b70abc83169785aa28c38abc945a828aaf24ddc4449c961ad1589a11004d094ce190680842de815da5c151daa2e70d466a2e5a53209e7082105e81805e2292c010b1126662ee2aa888b2a748b94c4d2300685142e270018778e76a805498e0cf2b174454d136d1236d38ad40600858894378853566456a7563a51042134221750abb789800576b8690312a4849a51bb391c6a9679030042c44b4cb992aa229ac922c0d0b901a090bb4326055c985ccaa045a039c328b948c55d5941b5392ca100f42a45945180232266642600d0a728b6482cef6d3514a08cc42611724eb530e28134f8966053440c02e40a02e114944402ec4102ec4202ec2402ec2202ea94922222766ab95358834946471116970251135568020a281697bc10a5098c9a4b7367c4a8349ac674b3c34a60444528d9ddd1116a609589404c8c99e22f041c5191d02e51e680a94db160a4ece695a2962e5660a333575824245536478748666032114221390c79350b6b6a05206a175ba39884cbac718979b8459c0000251edae088ad260445120f28655d58a8c0d809d2c0904c54d22dd669a54a2ada9e631a0522680000474c686222c6a87911134b50a1a349272b056028762c3151574694a3cb83a97a6978b3b81489e2208176210176110174cb23199cd21411c34b5abaacbb3ac0190a09109e58031d1ce05abb154843a5cadd620c4a6543ac5e22d110900bb0880ba452675383aa748b88877294517ca5b46032121369720ab580378ac0b190a6b962c5148c47cb6395cb4945a41a60489de22245d66dd44511940c90a998d4409261e020a8101ec54e6addaf06a4f19528ec61660565aa5854799337a2674a868990321715132038c097a329a40c40b948521b6a7c81c8b6cb64549a21201744a344b885792727a795b8411655a6a303211322870c604a18c89014b2850a4379b56c7ba69abc463c945a4190cd61e1a620a9d15d8551c40c84a4c4c9aee9000e0269d2412e90689ad5e32c631971659525881405c81205c82205d4280c242800a529288205d88405d88105d84405d84105d52924e666a950844928892c6ad62222cc0e430e442c0e12686b156462180c2d74f30a917951394b774cb92874c4429a1b914ca2229c1b2b0a8210bb110a30385c2424e49034dd01d339b8d5e0d9ad451acdc2c4c06c66b250f508894c52b2222aa08424f0c6696e126978140f8206a38b4f0434ce5134d79370caad381999ab921232444bad332cc8190aa1089c53381c5018493b584c42ca5d2a5bc65b50ab94dd234c09111165ddcc8cde1a15698646ac10860484d23032d0dc1081d46ee426a197259698ae26aa71d8cd678333356629486a4774551032156224138450a36cb3a96050b115a798179b4a78297c9b678e2204176110176048118ca333896222544a745466481957777a0321213b69702b3c360082697490a4c5a819cb15b87ac1a48b545a40cde1e9861ae5a55469111c88900c518dc54814c8ee9c1e0150b082ee5a32a11a61e6a2e6945a66888105d84105d22c8c4846746ab30f88906af0ea22c804629242476142d3040d86802a76d5178eb88f7358d512eb596ad48409062409061c2202e99a436cc1111497b6a44457624b55520312673c895015ac4c00a146595082b9738a892b7638b2a7ab974a410a0031088031088028ca49250880bc25249249253334b827c266577c6346a111150921452210a948373bcab24106801894a573b57a98c9b6cb869a563a40888e15111ad59ea60ce044409051ee8c9c10249da0ae90c42c0658e169f06b265a16166ad8d66000006b674a92229bc61114430a874a85215436020b3932c1314c71a68b567289759b64958ab9980d8cd608a1e91565a699c4451814849224cd00824d472df08068e0219652add6586f1eae1a9d19e70533354242944443373111660521192a638060a341ab9b201b860b8537ca954b78c658727a946980d1552488891ddda65844619d80c844d616de08255c42940a45e83118e2f0d1a2a592aea4e2d1927048cccd1908891d11e55608446180c84619d4966830d040d80946e02e2d1daa4a5eb2f26aea559d167011118a680222969a000531a575492402b13612b3072a30085689a7b579b4786a89465498e0cccd4a26915659e444500c8460899192cc24d442d42285c221ca515aa71ee5db1da2a9238555867a748887a114636649a594b8021313272609b758c60087165c50b4c973614a8939b2a3bac2445a4123a3697714867a75554222285648031263198203cb39b500a7528cb021cba869454c7ac6ba974c145a021a55d9d111446088895200c484d9c5a2cc1e9083241c4ad016e72a14dd21a6e98ee5611640c080c0c008c0c040c0c020c04280c14280c04220c0724ed30289692c8e2668142a2d446a9814af1936ce8604186b168462d735391304ceae514245a6711145c66a577782222c5644603121839329180a6cb00a17240b725b4ac3986897bac4359b5845a40e119555cdae94889c4445d100c858d22a4a65422c4141d4852c2ae1a8f25ccb1b192b25e116584280bf4280bd2292333957511816c7635a4444a52203122691830a2837c546710424b09c6ab97a758bc8cb5796c3a459e0e0cd90889a19195585c0c8494d1c6e8024d0de61c8156dc298612462d26a62adad7152302222446693c76a88411157502319633511800829c42ab6810b057a4c9cab785479b7a65345940444615cce59ded5888891d804e8d220e46c0185c9452cf0808115a61e9916b2696a522d94a5084405e12932dc34111154cca3b33d2223aaae48190b09d893e2d049c2059322a14039de4d533dc0ac6565b9d0a2d20d350666292d0444e223600124b580ce610e49604a742ca6420ae6582d6936918c95297530e31302bc0a2244c4322cad33329115480993a9909b6593c6035022b13025cc639d3d28c4dcd60ca5aa4d10880bc25239b49911162a6632bd4ba2ca0c435c181908a1c894005be54ade150429402ce3a30d5635dc32b1dd3ca2d5090802c2594da205c459169d99111d54aa40c494c608d826ce2e1280591501f31a6a0b25eead666f29c9526848ccd19095549a624d99d6931504455880c865c858eea84c010e015b042de1e0a6f2971d2e6a522e329d16a0341a548238975229577b653344012656131927b9088a00cb273cab4682931576ba84ca98476439a12200f84ccb541199ba434c5aa35b888b281189a10c652e0c8394849de0853aba132db455a65ab43a6522cd108817d0880bc84800e84400e84ccce1c44451a6af15721d218892a540d4959dec940404ea0e6c5582808691a5e29b252e52091f2ca9929848800c48400c2292491999ca31664aaaabdba538888a230190c53140d86039aa1ace4085020d14bc635955ac4b23394dd22d106666a4f0ae8aacd502228c0642324508b486106b616112210d534ac8e56f4b2d6f4d8f28d244a2111999ac4332ba0888d20118ca93438d39b82406041d0cc051235caadb65ce3d932d2234a0888aceb06672c822e4451528b6062450ace27501886737202550136cf588b96c374af536ed0a9342a22bb34d088b212ae1c441bbcb0091d9c90e2885d2085a032c5560442291b3c93dadbce5324b3ce085017a251111236088a442d353a22331c01099bcad8902d014314d8821c3b0423ae4b9ad55cb3dd2cc234c0888326c66d036b44443280e644c62af1370ce9016167458a8034b2d314f34b12c2e88b1830400609422224866664b531194a4448f0e026ccb714a211782082c07856a6818e54ad372c8ee935512e4934295138888c351100003b1d44caa34aa1185891e0a18903583c52b4bb62c23d4ba540345084400a85000a44d512e8a889d62ad6599044461651b0d940c869cae05a30192ac1c098501246b0d61a5e69cef24f231ed516b0 []
private def s17 : State := ⟨[2082,1537,385,97,31],(readVec13 [0x90448124051108844412205090844421210505082441120850308144091820c086022841410a04488242120889044422110a0848,0x1820c085202881420a084a0248122090846022811205402901440a104c025012406803201880c205802a0149410a045012805210,0x5102841410a04490244121090445022411108844302141090620308]),(selectMasks 0x3eff7f7bfffdfe5f0c00 initialPairs)⟩
private def t17 := readTree 198 0x21200021102d914c08000a08008a04008a0800089000c88400c8880008900008840008880988840b76540a00040902d914a09000208816c8a540800120800920400920200920800109000d08400d08200d08800109000108400108200108400f0840b7c502a02602902d914818816c489200003400303100303080308a00002c00302900303200003400003100003080002a00002c000029000032026794851000052000050800050400051001850816d89220001240001210001208000a40020a20020a10020a080211200009200209100209080210a00008a0020890027982820002488891118ddd8d55408c45902209c094952f1e503142dcddae46a26cdda06a8e4611a8e2555a5822224449759635766023115c0842a0262b4b390467689035bc781a89ab51739a53178b6c8a549801840001500001600001480010a2222b295d9449999bb4bd53c2b28190b0a81da44a19d28205d354a824893d5c60be12b4c31563d93c8c63c5700a80000b00000a40006502a00302c00302900305202605102da93733b5546297284446a65370821513809259340456ab430490632cb8a751c87a196b1a27b89c6abc76a40150018160018148018ca2a999b1213c342bacb82909a0a8425982c489ac531dd04b5124bde08a13b55c133d4634953ccc0903202609412809825241480982508a026094444553666397333c79672aa042151208549a43405b1c6a083a06c1978ab2ab791c287928b583c76963a601a0174190174184174c9999a222b312b22c28190b0908459d01a1ca52633c864d952cb40bcad0bc293e45c12bdd324a090e8cc866aacca66a4ea520c42822c1370614cf4c7566e10a162e85371485738f2a491858af12a73c199b33293ac122924524938338a189a4b0031ad5b464118485d38a944d60d424adba95e154d8bc2cf0aceb14b06a4888c6c555260c42822692af3408194d60749441102b2764e2b06d2f6c570f2596ef13c03406a83206a83086a994a6b6891104eccc66f2a8e0c426a2b4d016eac1086750a0281838f49724f724d842772924f157893809106a83206d83086d9944533322263544032125163a008b94a86344b27017b51879a679ba5ca7369169578948a111116560d70cd5618a989ddde5810844c4edd2c290dd0324229e3025b14862e8969dac49a6f289a24d5aa0412809825165d1488914ccce655ea184440c845d8ec092adcc20e6248066b01f121a96d295e2f1b15aa5162f19e90444562225355743496861b2023a04182ab945016875291a919053a78637a49c8b7c6063b75396242001241001240401110808d12005610401908808d0a005a1040024a05404c12904a02603206c83086c8320262141421b225052026094845013049d99bac4d313e3222231b29aa8410cd2824c389a02b25d2861e02a613d40cdc3d9b4896314b88c3d5931d406c70ed0e4448b6ee52a882c80006a3342586e7533048038836d4f964b0e8cb96d7134b70d4a66538222253d08b09aab32cc2d18209118884204d232565b8d1044833b5ac14991bce5c2ab5e2e5bc1b4cf08f48cc8452aa6f6710cca4480642222561538d40ad1304c00a5171686b4f294792e708f587972eaa94430a309b0a35a2aaa2219991106152bc22b8801e2c9a5101a9c1384633dd48e50b4c3d8a455cb14dcb5100c21b225999a29729d08ccce56621ec9111d40c845c70ed82a18ce101b212031586966f09e492f296686c8a966dd52b0482501304a64556977769322228535645a08123080421cb79a52b21a17687ba1c596308b436954ac048cb936a9745a620883684b1b2991acc23ba3242103109b8a8d81dd4b3c634bd063905452a5c90a29d0dc4944d922c2a4a1088b4ad2a46aa886eecc723440660136230ec8b74908ce298c214b70e524a7316055730ce54af342c453a934b999b2c13b2a201909208b9854ce419d065338025c0dab3e44d8bab4952de4b6252a4d0903406c83086c9197385654445245354b22824611110321a782c007b6951aca942101b608b54c3676379ab52a38936b89754aa01843644b333412bcd1999accb91422281908ba0ca1d603b1b58601323012dc4a538ae5c55d40ae142cd3aa4f08aab2cc4f06666ab04b62e28c06424e29186cf20a6c1974c020f2c572a91949950f33094563750a940484002482002481002281002a84002a82002a11002a14002a12002c940a400a0a40284560085b83100283400283200283202603102db1414400a1440284508a02608902d91484a001449001448401444801446001445001449013048816e08c40020c20020c10020c08020a40020a20020a100209400209200209100209080208c00208a002089002091002f9824200a22400a23000a64d0cd51951d659940c85048208ea9cf302ee5c20a421d215da46dc5214dab15a686a6f15a406020d7112005118005114005425080985040b78041af8011ae4880984840b622411e4480984440b71041b02300082280082240083080983040b7e622221b191114329cac2db0a101bba0b90b5a551a181340e40cdb52be4802b59c3d2c4e052c8644ce08ab2d28ee85106ca68464a6e3240100d423378b0f28b4e4390e36768ae0d408c7350447758c6d568b4412111a1cc1a5b331a95122bbbab8c40348cb0bab46501353805c53903c64a1adc6098a12dcd21d4e5e59a59570b0042dc1a006c19006c1901310a3bbd3212adb1999acc135ac88881908a43180545b99e3ce2c083de064a2b5395434ad92594a5345cd2a5410ccd10ae5266672c4568888aa064234e3086eb60c6d6013448c14a3516f2c44f295136b038f936a940502000482002480802482000424003420803422000424000420800244003a44027a42002e148150130489200003400303080308a00002c00302900303200003400003080002a00002c00002900003202602a061029061797544333375275866665455032111509b33b467035ca806460a9927a814cc852149b789ca2a2798b64a201483084a052000136888cd0ef16466668ea8cc85552a0642ea2947200c8676ca2ed40c1582568b39192b7055302e4519356eb540290000945447652873333598b62976132006401ab47ca43b83141b959a1928cb626580c9758a282976a759c1206404c1282501304a4148098251120d98dd4de8ccd55e4a5882085184c2d23190e419696412e41608e9ec5aa5c862f16ae449e2b15e88477466429569533375220a21461150ab8a379906393083b208146b5794b5a78284c1c58a2769615d666608d11a119d08d458c08c0106e6aa563224462d5d145829309cc0ddae8a1db0971ec96580640d612a8cb3044ea666888caad2364050e0076316e874c2884a26952f4ad8130c72f74b8552f4d00b33032222c354919aaa325a3b3d402908918a3e44d8218546185cb485612a0bc5ab13c63dd64993b51c4f08290130250308250130ca2a23b3b3d19b1aa12120410aa988d84c53a185cd61d83504c3390ad5b9322c48cc35e13c1a4b08cc6a8a4aaa6ec4c80e430682254f6106ca170f5240a13224ce7148cb5373914f692c918502000482002481002482000424003421003422000424000421000241003a420052410056140a80980a40b6444900001a00181880184500001600181480181900001a000018800015000016000014800019013018816c160253c888880003b2bb2a13b9933402d1909904300bc38364dc0dc0d22b3a49d63ab11d24d22e5c9922e5a4d1081901304a09404c129d111a59654a4cccd16e33294442c860846001ea50cf1acd70410d826ca9d232ca55a29deaca1aa55d5298366555373744763362620521144120458b5649a500a9b8ca01b26a789a97281cb368b97c8639601a03541900288a239ab11142aa9a23c338210988b104cd5022c3b2294182e0634389dcb8d5ac9c5b4d3944b5cb0222288e71000013127584846a14534ed960f6ca20028b0a2830866cf25974855936552d06d0e5073c502000482002480802482000424003420803422000424000420800224003a21006222002c120002110062110057940a80982503086a0942480000d000c0c400c0c200c2280000b000c0c80000d00000c40000c20000a80000b00000c8099a51110cccc888a19619961e80c845481cd24d1b00e91882e68812a617185ed5a285e626c5ea165ef1aa8806200006100005400005800042818801818401815001816001909999b3a33a32bb332aa901908908411d229b6182ae485d4048c33cd124a2dc3cba0c53a4d5c534d00c400c0c200c2280000b000c85514ccc899e1d955814850505640ec0d6224d69c81ea40a191ed868acd925ea1e1a8652a38054000058000228888ed0530f46666ad24eeb0cac1642c42ea61930874812612ed880702eb56536550ad82b16395974e935020610d412920a10d412955551990ccd19110e62a9c9a0148449d2416ce95015a718e8068304919ce25a0b2e721c6ae9e26c9ce904487a67597575336284206213143430b90a4585a3a1540c09987261ba52bc627b9828a1697b960d1ce28888e195d490ce4564190009a46a85eef29de08c464814f2192a1d59242d72197090d25806800006200006100032b7154266672d0aa84444144ea2c944c166173274aa8642006d182f28eb95128d90ef2902d032c1a19c324ab91112534d43bbb0da802983d5d98d19160b98933e0b4a3c5d04a2c634205ca2d4b4314f12888a6444a66c68c8ae934e2064252e26f85580875612104b56036ea930d432d91630ca6eb5168b3c003 []
private def s16 : State := ⟨[2184,2116,2082,1537,385,97,31],(readVec13 [0xa4050826012809203401840b00525042811404a0148424112049014442211104881424210908282841220850308144091820a10,0x1440a105042811240908482228112088443021410906203081820c08520284141094049024211808a0448150]),(selectMasks 0x3efb5f7bfeed7a5f0c00 initialPairs)⟩
private def t16 := readTree 615 0x94200104a4a06000a05000a048008ca8410021294408010949480801094a42001241001280400a4040110a40b00040a4004452413000412800412400464ccd2955d9a66488891ce1611580d85d04c0ab160ca1409a06726c0995d32ac52d5f2061adeaf250e9e6980940020920022266ceae90d3488a706444ec064282c26052112688e6f041574c0d0952a32f56a570eb94d6a32af3404900109444525b38722723336a86901460054879a41534215323a19319b89b6ca07065762c70aacb978b29c29552dd99d24cce2188895c5240c8614590c2701d4d6e218902c829e52eb056a5e2f0b28c5d25a9aa80052002128888aa7072f0a712c56ca6eeec608424262c168172914aea76e10f412ac59424ad1259351794c3726f4824922b9cc211229411ad2bcb308881b0bb208dd05d0391c5413881034b9a2e4d44ae45d2e25a349de615008894a4e50cc6912e64a60842c26e28d340108d369052a060aaf58d63052f447756b0e34eb243dc2d1112b92c5088c001ca02403b0a3619d5910b2908181db4ac3da544a3d648bc2cd3594908888b2470aaa70e644c6f00a42306c2aec13388b41784809457146cf232ed505742cb14f6692c22224bb2b1999b39290a8c8190bc8d4341cd04219cb5022a58496540dbabb155c2e5b89635a4b12080094020052020086520580020520022266678af452d108896cf3562b2eae06424c247610d86158609830914e0ad695324eb798b75222eb0d2a94c029001090000c95637c111b8937b2223340a2685c19a104701096154272453389bb698a75cb6297ba5833b9c04446671aa1c88b1ae400155ecc6959510040c0dc49a464a00c90d6b189e29e61adeea569d22e0a70a01002901004229205800205200222a0ccd15e64a295524d9aa1ec445d80c851e30dac028d251ae684042db0b20d6d9ead0a14b0668a25d51698ba5935111886961822634409c438232620b8170a315124008744596b73aca75965b75a9861796014800849999abccb942224b433a88b30190a92289d35049a401a480e4a3b33d92c13dd0c4d2d93b45d3c4d022230d24c78466b39940004d0e97410a6e00b4c8e2768a64803382cd674512f714a4f134d2a4e253c4ca99dad3a22434bbaab351114143818930a1894003ca29cc83b15a2905d1c64d658c635d3e28c5d22d209248d4cda6d95c94a223164b1dd11c59aa00c8504d8aa0028e1ed302d2209d815db06a6c56aca6d1726b245d16b044445b82ba53738699b55516a032181327937a80436c07045a0ab11296a8b6972ca58692b91c459c190cd60685519de92605954911c0c4a48ed872c260dc8280656e9f00dd61a509a8722d256e2b1d52784aaa72f30c88950af42ccec444a4e062482c6241216a9671560c8b1840750eb33826f6f5738d34508b442aaa1a1a222bcb89113346028940b98916304aa5d2b051624835b9cc5518c4dbb4523b5c1c9090de1562c6660ed169f1c89916b2580c4885c5a6802de4d51c28a605d428e152f1b212ee58caaf29916903365459845562769418415803212633278b0793504bb970a509a91764c28a1cb1a8bc61845941244b2b439121b442ad3ca08a3ab388190b12118d8054b4ac6028dc16285be521c8b459d3ce55d5e3a2d20223714c78e466eed120004898a341564840098ac26d0306a126b09276e494d4f30d7532f84f130290100212a41001280400a404010ca40b00040a4004452b33ba444499a15b2ab49b3c4bd01188a10b9005435c3adc600a9bd01cb52a32a64dcd415e621bcd22d210d67288af06710844b4cea06424c229240174c6e71084158f20774d2ab0d2f7758b52f6828b2c02900109922558684456464334569a8802313127183027b20a58b83a004984ba516597a9a6cb767419c459a306020889f0dd81844664030cd20ad65d68e50b285c5510840c0e521e81aeea0d5a196ea1a6dd8270a010029010042288866b54aecea696d918aeeca8a9206424c224610148706f350e16f413378851936d85714352d7828b4828820461291332abc2219d3a3133b5a2aca448118c1889e05c8355295a02ca9dc814b243b13c563d4658bde0a2d00000ac44422ee6b2d93176e80546d0c3208e480f6c064834e316316aa6d9350b94652af12b244d2c1bbb11322a9a988b4b0210b92190b5e058239d53c08014e0a2c4d2c9b5c455bac5b49c9126e943400f052426662a456822d01720a80a388c750d8f4ca6c06430e572b50f229314e56986534290100212a42001280400a404010ca40b00040a4004451d65da215088ccd5109e559995280c85c4c58eac300f192a32c009aa1ee55a886dd255e26f0b2a06516980520021222246aef50000559702e446c128b410821672c20c6b2ec424c2750b8e7969490ea53734990a530332cbc912599993aaa530c38b01a08b9caa1d4013184159286104e644d3d8a5b540e5d52a43b2b4e140200520200845189189154ccdea658d126a5ddc5408c586048e68321682415adf0d00552722def2adb1d610a2acd52884a1e0888d99155aea1dd26d651d6c5808c4c505482c320a4a299c2e17282e4e985530e24e6df1aa5d116904a4575397168445559822626701324316312695079b007482b3527cab6988bcac481a95acb47981dd52ea8d8995d2622122a4596408c44c84c822adda01de82051a02da6ca950f255ed6a67119526849484002482002481002194b0042c44a4932ac24b3bb199114559a22ce1c0138c0b0b81305a91cd4ba02a1ad054b3a09ddd4e40c5e4a3e59529d108aeeeccc4aec66a92aed006428426321516094ce6ec9017210b1653546f7242ad2950b428b2808c4133925494a8b38c9302d9b21ac4062500e3c2dcc500a0612dc9d33d2dbcd13b190a1b0ca169310664aae4976ccd043008c22aea614d8720e70ae6d00ca14553168382855369922f585052c088c04934b8005643b419911284a233c205d15a881860e29e2895d41cbb24c35d4bd241938d30cd180216224ccd20889521da4d1d15aea580c845595cf24b10c2824092862ae469a2e52dc615d2b2c9ce199e68c010b1128ad068550a666ab6ce5490eb60642d2e22778080c746ab4f018152c312f96524d6284f9530988b384820024810021177536382844433a96457a9198541603212186230a0473c3978605a4b8069abc11259bc95ab67bc7445a424080104a4664554224873b69968225a5876b170321613152bac063059920aba0291794a58cb9c78834bc7c7a845a62e19a69dc44e5e1cd12695554d004948c4d89501c06da8289965f14262b118ee62b2e2505e2d1a684911123ba2ac33325164451e3abca328118a188a9183c158394ac036304dbdc5348adca3d1dd40d4e5a2d218021622488961d98e91da90cda11655c08c5e10544c2c989ca02d8c271226855a2dce6b146f2a6eb1165885443b8a4a8977745964875a660132321231876b0a7490b76a9a076a8925b495c3251bc61c8549a1e626d0c89ea0928045c8d111801631a44e0c09700546ca4ec9548502daa5e10eaf1a5a9f01d91e70510200425290100212a41001280400a404010ca0520021291999aaa223bbac91252b42b2003c093004c118d5ba6192e52081cb98db4ade42934dd3425066353cc3a530124004262987088905c982c445000e515e1a949ece44e8b210840ece8961e590271e442d5a02da558250677496852a3338a745966450321421517b30cab734a9870bc0b7a29c182a69456c83192865459813288d199b2a2223c32d0914ba821913c2c8ca05d80a5651a90180c4b438d63cd35941e45bcb632ce06667090e4444c8ceaa22048342cf724d336106459406a6a0290d57375128e994e36aca71c5008014808021133335766684556469287757a111150321248ba1c0b893073068716a710a8259c4bc9926cab5b94ca45a4142105c0948888a22d125561928d9ddd59c71008c4c659481f240a20a901f215c4124d6e84eea30da52aeac6516802222a9457a666b8433375414023181915630c29b2687c30ab630ca987b587a5417ab859bc45960889254d68d95621d185da5c08c45184a01a262c96429602d41e72cda69cd286cdeb3129d1650333289a86222cb976c1110007342a59656012085432244a310a4103a879b57ba896c78bc675319a280400a40401240400a0840590c2b4cc3bc521113aa221b34b3a52011889930b96485814baba4805365d41b8a9c5cc2dd0a1dab4522d1120800920400904807f05007c8560085889422277124d2600043082c966644a12ef509040878a217584a6e2b659752f0cf28d752648d1820cc33c4511199a2114cbabb40a81188a32a393ad60310201bcc1a05dcb40d0d45acb598e5d343c71802162254bcc13932211ba2ab440a81d08b18b129d0484943d92883842bda4534bd5e2229e65a49248064ea8d0cc4e668a0502a2c28626175206d4b08720d8050f4a85314a56ee52ce9002492521000920800920400865248d1119da68888d9992a1c91d5554440c8644c4af2402119690096d8b041ed90e62a25eb2cdd67222de952a0c010b7128cea68d0a4666c8eaad08c064284e2261734b2e66972a14f41842ad12f7451632d97105588b2c22223ad4ab11112ccd1b3b0888118b9b0c118624d2015854ba450835e3acd29c5e43adcb5c362c4e04444e72b1422220ecb18000668556f0a6d202468c438028e16b48756731972cf50cf8b36d52ae138263339555a86798344422111670321926ab327c0543b050541714207b936c8ab8a79c6c9ab8c6459c0cccd1a9c888a995d544409050586616c92420cb01c0d4ea05ae55f212a6de971a2e9a4e3890400490200422666710a4c88eec9530b4af0222b36064248ce43207786d014d20209832f758ad84af70b9536f56908b4848100209b7445a878111333976a956992284465031272324630c0543a818b90a10267a59b46c7a5bb978c561ca84a8111113c19b2a23425dc62d5448b8a4b381189b8a9950486124109e504200b643db4a2b4d3addad633dca2d408d8d595e25155da21084451dd600c8588e4d06e680d68032053009c6e89e71a32e69a2d5eb2d526834477675754496281186640321123932565009458acb9104086b8723ca9c75a9aab86548e24100124080120500ee0600850a822ca58546377766a3a4554493740251192315079ca27c66504b765083b2974a83c194a8b139b6c84a2199a49c95289d9955aa66040d44508d1dab2c0d8a5209640826dcda05450e1f16306e1e9e24890800490200481203a81203942933bb4364a999115cba22c4c40a18128b0b8d125601b945a8241b9c064e350a3a9365b5ce5249dd1a500a8c532cee4852670b4ae80462628a22070f720593726e12e110f6cb54b8cc58914d1488b20239232b252cc9199bb0d2c0130c238c1a98251bcc80318c4db055a12e4bd628964595d3bcc9180216121000920800903006d028056a515e0a15d24c88a68cced9d959206c08c4651449ae02808aae8d800de329e17246de5af2b1195f25116908140028120022292492520800920400920200865250888d4caaf9466a6eb08c5732c2ee1042a724c655980868c00a93612e756f0391974c234b78d2e4314a9502aaacb459199a1a3b4d538bc0290a108d3856055a9acc1dc81d48425b2133c5dba4634310be31cd0aa8ad12e486666ca4f330ed42a40ec008b783522a7516625073429396d5048cf848b8f6d5008734245446869a93333c5725a111570321784211706b0943a3ccb410c08568a9789a52652979856ba469c1111169dccccd68884540c865598604f25c210de711804114ae256a1caa6ca19d4ada923090200490100422900005c9d62331113e1b25088a242dd0b996403adac0135bc92883020cd31a464b98cd3e4544b1a1250000010712ce22247706644814a6c2aea15688e02c8025663257314c4f314d2f0a7458d26520491120999b43dc31488a292839ac33d248851b015e2059e0d30aabc4d95d461c53b8b22c924a12020082611119e954caccdd16a260586aae4c8108588659032d410e291d6842c28dd8a2f2ca259e71c70ded64d69846666aaaccc848ae8c8b992b35554c81042e30247534d8616b20c72e19464e9196e96253250ed71638a94c22229d334999ca08ad93abc54201890c933883c4d01dab230a8484665c93d642bdd5321659c2a4d12ad54cf989088866644b2d10b7384cea064242e27846e14091461850892e0cf92b770d530cb976ca3348b542458c386785a333777545666b956a998a0321421213900b743537c7590a6098c9ab6a28b4cbc48682ca145aa30042c14202d889b43bb911321bc922290d548a81a08b1c2b254d90383d39254205e52c9b08b44dae15d5c2c92cc0686aef0908d8ca8885356aef50cd244ca064242632e40716610e8112eccf415258b788c2b774b13974388b5822a231b9146199b42c4acd08dabbd59bbab01908b210e58394d21b00120d6505ad464bd44ae34dc3c1ab65a3d80a0480b04a4434a68987268365b22289c51597c7280321a4113905c0a7466b682c0b40c3a5b97b7859652a389c71b46aa14200b44cb33ae088da1d1ba622cd2c415018913a348985025b1e458a035ac042bcd911cd63a11cbb2c3acd1802161208009028056665da484462e2da1c000d0888cd6432a19d04e808552c954408d5305262ada629d0ede80e59d8a608120021292492494840024810024808021949248888c6ceab266766ab45345039820842ec2ca1188e0868ca6b38140b7578430f36f504772f0255137074c2aab44149919b52a3cbd4458a904b032238c58d29dc2d1bc0e09ce150325a13c85e39535a01bcc088890c4eb06666b4512eaace06424ce22b469612866198f0b60c8f0b3752d0450b52f3942d6c9342a22b193b519b9c294a28c0b8190c30921c5e034a1865285c5204cd340b95bcd609abde3cb5a2cd08888ed110e6666b4ed30aa2d40642a52426b7801087068912a0114d4572f4cf62ead72ec4359293824c889264452666a8b0ca8ee2c0642f50a26f9441286c0e840f71742b28d519536c4b9116a27329341111241d2aaacc1b30a0118ba09c3cbaa10412926285d60259d348cbb40b53c5c8b1b546006664d2e0445271602085432e0c2a4b1488c646596862f6a2ad211592af116d214f0e7184810024808021146866acca902eab289516450d52f006244272f9740166a4c8c145638c08b95308cf913758eb832f08b4433b1a1c112a22ab2888cbb8210b1c1908ce5d0323048130ba85d24dc65e3d2d3e21ac54bac912020082524c666af2445109686ceb12d42ca760842f3024797900688e004b5612b562b4c6f896f95836b2c390cb4423329a9111c39a4ccc398d8290b20a13abce4835d03014d5c0609a54352be18cd62a1c09bc90eec4708886aa74c533030624a0c836e2492752134eae1609378ae16c70345979158c24c70aa53055559c924b8d1e392a18de2134852b3a8940a058354e5d5c81c42d81e13a363c32648b2a099194d066668aa84e8d888d58b742ccae31348c064232f04b50720686a00ead016b2f4990c2453562d0f79379569542554a663cc27b2244786759aa999a8b43043131217908ca0525642c0a925606381bc9b86a73c898471b565aa18202d44b3343ba222aac32113dbdc35b2019090989cb585232ab80213cad855c3b54d64c511c261d0aa2cd096008584840024808021947659847a2233374489abb8bb151506217364513b02063b94c09b12bc06947158a7ca2c6a82859ca74a430042c24040108d3bc432112ac1a3453a2adbc88190a09d493e04e39842b102bab863558a4cc359a5145d0b4a2cc1802160a10054459add548892221c956485de459c0d0690c4d0a7181a2940095e0316f2d0e9c66af260b18ee5996684a4200124080108a580216225253366457b2a444355368375780421921563902ba34065cb60aa08ba723b91c8a97bc91874c78759c30042d04a1aaaa3bb529c2133120290c18a0bac805b1d32bd3b483655bc1618ce2dc154c124d9a460886b0d2eeaa688eed14c60842a4642294014e8af08b2e0f12073650cd750cb274258c70d2060085889222a1387011170392700341969636850b44c5212ab572040a47a9863857995738b106a329030042c44abb999114a19a3b32a44288190c228b31d34d839c18013448155bca28d6254d9640de3aa4c9120400824888444000ce5c20ed9aa2d89c171292304d099440a5461c1448c966e61daa0e92519c2deea40e6850802812a2218cc89ee4cd61259515e92040c8485d848c17020e4eac99424286a6d5d93126eb1ad2ae1d5268c010b112666ee444a9346d2b490ac0642c2ae3084c1746f2e004b17041713482cb72d5568718a918421003894aa930c544f666e6ab11932c22c8f50ce80a4306842a788156a60a0503372074f6c994d979049436d52f92d58600858480802284013992538327324888bb66577444950871a1231650640b588ab9640470632c9ab79aca3c573219524981223334a5552674443236235799aa1c89832045178b174bcca6034400569c05a99623781b78ca69bc8a216ba2ae240401142008c89a9dc33214bbbcb2aa444233d20190a90d98b538581bdcc82dd4c30511a3e61542d609434e0aa4d1210008a1003a4551162d895c8a190e92646471d1820c4d46c99241f290a001aa5de42aa14c5ad0d5f2a2f32e494a704911292421ca5b222492aab1508d3d8e22984189b3cb5b81d06124491a88583ae42355b8b45e0a94d653c4d1560a10044248888d4d10d62191eee855851eec0a46259c4c99c02ca20a12e80252e54d071eab0d55e9a55b10e70902004508021233334b1108ee6f2accc90a8ce960642a42462d961412ed330ca010d6744f6877948e74a25882a93460085848400228400d993627b555348826a44465177c17024183213948cc05089a054784ba02a36c71963b9b7c5a926569a1244b4663539a3736595cc849915b74b796b80621271324c8ab80430650c9aa05ca9817b5278129c84736ab153b02404011420079220074ca22234a991199b52913de3c2c502108b3b4893c04d5a18219641581ab38d42c48d62cdcb3ad29cd1204008a1003891003664888a15e60c44465e964ccc02ed8a81e11500b062dd8858ae8c5182f2254e9f24269d14e52144e68492492494840024820024808021949244465b58779a33736692592815a1062143152304ab843056c70a4a803ab92178c62c95bb7ca1c968b75a6110d99a25e1554dd0888c6814864d45c16a6218169ada4a82c31f20ee468f1909e62cd305d1e58444455826b3533679722567504211a3812a0b4084345ac306b2705b689c17958a961b927a8b359a0444599e120000211da58908d42aee49cc7008d5840192945114c6e8e0b1e6619eeab22d0aa4d2684a448522293333668575661770421a942136b420843906a20633b7b57a98195ab88c5a8591b7569c24100124040108b199bca88aa2288d5ba2b3e3591401a15433995064498e4800a512480abb45e4c2db95b1532c65c8bd112020082519a9d330bba4b3a29c2a2b42314e38189092409e04de1d031d3844a58395c2b50e495d2e3dadc49622d20e673488c910aecad24e48ead00624a24462174d27080f08056d210d887570b82b752f83752a93019c1b33166152ca2bab2d0dd8d254120390a489c34b9e01a5b00635985b63d128c24aa14c55e43abcd52d409482002480802114eef2892b125666ccc8b096b4cf00642246a2c77580e608d8c1420ed5528f710568b953177852b08b404a2da912d199b3a222b0cc0390b488b993185021a5c99230045ac5d43acdd63454a90bc2a491202008265e4ccd0a16a1599915d9591e00c8485504dd82ce600da4829ea42254a91edb05f2e722906d52606080171244422200066ee405251758e92c274e6aa860ec304f62100b4c6c154a50f349237109392a98493025210009202008456295109f2d91dcccc95521a45a1c0c8486d4d80e6829f10e9d6c2c06625531ca9a1326e2af1a461168890100412a4c848666ee934acf70f02e208624b062490076a809986152f60cd303754c4a55974d12aeaf2c30400c091331b485817473835364647790a5221a5213c098376b008b977609a5134c2b9c5868a2a64c46981290800490400422d6d4ee8b1451106668b2ec2f928ca06428422ac73606d00e7412f84e1137442a9996d4b3949318d68b4848200209333566444925543872a6a657803215217163c0a935b64048bc90487ba51ca7b692ac898937549814202cc49c423bcc922aac1db140dbd52a01908a3133985d042cbdc485ab4e0591c0d33aa6561c8d26122cd088896accb146a66d04456ae22f552b8f0c06433064286580d686120c4290818b94f372eb1756d2f6af9154d5c249484002482002114c888aac72f86a676c445722b22a81042cf042604991686ad66419814792d6348ed6eb53519314f2a94411112999a23334ac2c088a8118d238a31bb1004132d31a8801ac5cba55244e5dcd445bccac9120800824cccd59126c9522959c55c5a240c85486108c1ee68e18f101e2dc25945eb2a25acb292e9ae55260508015120000886d270266cd57224428f2a144d0642f38e0ca068c8b64f6a997870255232d158f729186334482002284002916b65a22294523628596a74116039156378a1304b860a70297cca10458b19945cb882b4734a5298242001142005089d49a2b31b9145ba19caab8ac0130a0930a1e58305125431b804dc3e1a0dad3ace43e4944d2bcc1048027048024452512198dc88e4cd69509a1a1ee715e094288455e452c32c310cd94d18081d261aaf16a272f1c6a9ca26d8eb04924a4200124040108a48888ab8f2ec7670cec524a2a33008426c30641148c08686d60b4cb8134e4319759724f52390f72af406008590953339698244443a33255062112571804c688934b07b078904269351abab62651a57ca348e0888ae1d5844466596001550682e000cc64ef11885c51280989695da27225ecdd9a9ce154a4890100412666708c22eeaaf2d024530b6a06248e44c83538146ae063056e0d4d16b53629097932b4ed90b3024400709444466313158335b7a97ba699204127588261704094346b80b959603b15827aa1cb9c2735ac539a24040118200388d4d332be14319a3baca3265420190891a8c6185d3d1833bc844064cda8d1232bcc0db615aa22cc1210008a1001e4560085889466593474233354426799b850321187a1520cc0a63684760a29b086421597ba859b71a83b459630042cb0042c48a222bc1c999aa3cc28210ab0b90b205303a19ba1ca84905143c8dc351542b5c529c21202008a1001c91001a65998512cd611545da68cd0489418ca4845e8e6a001d952c2a31cc821652f232531ea2cd8495166090800450800c48800532a88eb8ccb476668c504e322c9206428e70a24721580870cd1200ed6f0a4295353196b5858f68b342491a99a334ca5323a2aa91c188b2d425903909238c2de54851a1b2c80d85ce3da13564641ab513c4be58b1d409100162525dcd4c60590d5a225eed089c0c4a592d0482c2a1cf0e22429b0822859095f25d56b2695ad966090400460800b230ce6aa51286668f64acb0230064348d6ca397500c60a81343203186d44f28b6e54f38f6928b2c4840022840051144a6867973555337242a881105214a563125b0604546394600ab9a97281bc28c3897bab977396241001142002d220028ca2a2333c113199aaba320ac28190bc8891a59cc05a1b2850d90452cb63dbc22b4e153d5cc2b4b0940c00140a00140900140a003215082004252881002129442003444003500801440803424003480801420803394816000814800889999e2b2495cd3a3c32dae0c0b330190a3891b85049bde1b15880d033cdad2424ac5112c24e2c4d3642d300a400424d0cde08891da191656f2b1ed40c8458ddb1a4e40d821208306809456ad5286609f22a6e95e5116701111c7c6bc8333598b000553b24a06547005942813876728011325bc63a9a6b79864a99ac45b319c280400a20401a12001a40400a1040194999d423922aaa32bb94a342a6334cb0190dd0c0bb4981da8383e4342854d1d965d493943658d24ae0a2d3140200510200d20200508200c84ccc888444001826d5706016a19659cc6a2cd0859cf0d809dc5672c09d326ea16311a14526a52c1a9029084800684200622924ee7470450ccd8a8d3308893154ca06424e2621284c0af96a52816c14b1734386b59718697230ed88b4460085889767225334622674518485023176435120a807272aa3790390b6b18541698b598bac6944590266a88eee049e320d1b1c4458814da5d149e02ee682a64b0052c1d922b0c615a995048d1d4c4a6089677815b668b7198b453a3354021365242a8c009697b60ab37b930187695547c328a414ca1479a22129ddd4d119960de9699d255c04c90c8465f2c2100599c2e4825a0da93172ea54f0adea3091668510200425480801420803114a80400849999b2a54c43322463baaab40e3cd1019090a53c039d01a5e5a3a84c0656590894b55e314c3b2dc0ca2d304446338d822325011466600016a5492e8cf4418b042a496a6c2e6171229730f4cc72914ed8003345008014408031133337744b8554599a4665174b603212187520699b087374a60c507a8129ac9b82bac61c6548459a240400a1040188a1a1ba92c1194a319bbbcb55a9b82408c4d10a535da2833298604bd2c38b1455c9a10e43e4d5a94e108400c258955e91d8d4ad2955e6659eae0d5808c50c608426f32032a11642c26a290728d8b1dd52d85ce59168049248cccda54958925a6f31552a2c71e29880c85c50871e0d40e6401729e416ea993262ca1d8611daf2922d16a0417aa678856694837997252567013243211509a8c16b0b08959830c3a46cb7c456a9b473ba2459a18cce115559d1de995110455e55880c86058861c802cde0e559029c06cda9ee6a70ad262966f091678884009888009222aaaef64488ce94d26730ed6ac0246682502e1360a8e0a50784979543136ad18f53946d4d2e8b341133ad23442aa524bb32b3bdcc9a9c0118a18910b58449538653840433ce3599a5acd52a5e0ce40a2d10222664440016a4ca394b0d712a98e69550a8062af002e64e41836024ed359710d29496d2ac7284d3c3333b9999112a1a9398ae538d9a2602108b44cc12001b23b3994831402ac560d8ce5d3d5a4ad641ad010240042524924919d9a2229155aac1b23e0e0d4ab543348190ad0939b38201ae24d92080634463dad45648d9cb954dc33aa5508aaa8cc8e2914e7704513798ae6206245502d387206ad6c0a1659596ee934cae9531843426f308b3c3199a222aab3a2a8ae4cc43bdd08820909319320cb81a0241a84b84c1cb6155c3d0e3adcd51642bcf0846a46ae6a4aaa88506cd3735446ee08e3630c30920f48a0c94e0d71814a38f536564738d874330a5441110888001999ccb593ce5be512a5c22d2d5a084ac409198c900cc1bb034dd3e3b22b2a13a5d36605004442220006733786aef96af340a8f08d44ca8274b00050439004326cb0d374f8e69788f560ca9523403199aa5524baa2d314533bb243925608861094e3c1d9000c1aacad1b84d80e35ad948b4525bca653439d3088886a6c46e6672b37110b353864eae084342e42d90096c86a00cb14f61126a2ed39575124e4c3794748255354642243444536b77b8399a47510521718263ba9c0c5467823700b811469acb9ac7859a2c8b693a20444cc0008b0c48c16a996861e42ada10c9021e485cd842e90961f25ad69b2c960410e614648333548471b647653cb5968229569787ab2031274611539c8a0340430c9ab08cac797ab8b6928ac5b62145aa1282400612924a21001a22001a20401a12001a10401949999bab2113ca23c32ca8c0b32350190a3890b5e6481a1a80150d85b52bde243cad465464d43ab4a2d1110200d09000d08200c64ccd111998a5195d48a5c64e0d41085d468609c0f0d9900189e0a02b0e55612ea6f29ee946724e68881006841006226aacccee528e8f4b7033430a6064228644c17196a92154e1392c0b07483692b14f16e479168b3042400309111222000332b3799587a78cb74625a15a403276101b620a0641356459ab8cc427b88c93587c839c100001cd455c088b649d1112adc2d29b8d1362410830a1b80be3d012a3a85ca1dc534e1dc32c9a45c9d11314a8e4f3066d6aa8cca910e0642c8244636c78146ad2e0d014af394350f64970f293588b242444435b2c62333869718519ba825103218a12b63a94074330709846c9a9817b552ba6758697a5cc4a01ddd55891899a1d0c61050c14c44d8a4950e801d96282e260e821a6850a5eee8b256d19e38498ccd55589dd11e9a26462ee0d0ae0428851c4994d26c28d1d400e51e54e9a32c6b2ca2b2649c5a3168848800d126666aa84cc88f4d242312c500e42902a2ae73781468a00636d6a756910534f4d3052ed48d2424400289393347424844456377119940a2151622513ca08034b50673631064598b879c796828ab749013bbbb3360cc2aaa233459129a19a1838961d089482bb03ac3265584011a4c5ad18b64a55c95c54aa500910014258ccd55212111219c99456240c85c85584d0a69c0d1581e6e80651aaee25709eea2f2295a40 []
private def s15 : State := ⟨[2184,2116,2082,1537,385,97,31],(readVec13 [0xa104c025012406803081600a4a085022809402908482240920288844222091028484212105050824410a0610288123041420910,0x2881420a08502248121090445022411088604282120c406103041810a40508282128092048423011408902a0148]),(selectMasks 0x3efb5f7bfeed7a5f0c00 initialPairs)⟩
private def t15 := readTree 66 0x10034a1200021080021040020840060a000609000609000205000a04800a0500028aa04000a02001a010029010049040009020019010027281a000018400016000014800016000814800814800dca2242c1639b2999a3b52acc38a101302a5495b21dc08e2c180ce5615259bdc54b42b84dcbe5b01bcf0999ae9220cd51189a8d9ea6c408c45d094dc2721902e1602468dc3159d20496ea4a6c6f09e8d1668555a67a243355452760321723141a3cc08530b69680b0962a57b8184b7279ba64a9458a12a0400012acc84495470688f2c6d13730f102a046282c4a76158c804ef41714781728d4a2324a711934aee3928b481accba2c3422a3c14b32bbd5288190a118993d581d5c8483b565cb8b212dc460d2e25c33cb622cd08eaf292a6aa96ef07490ccd4a204628642c4ec140b916b2f00174d27848d1153627922ee5568b344090010949421000c090019149dd91194a165554e8e6eda912272ef0d8881c849a0452e8801d550ea2d0010ef161e58b24ce6a07259eb060eb8668533978449958226c74b56579203212143176cb0a69038b02464a0989b1a6a35752cba781bc459e1600858484002480802480857a1867774a69579565478265b4180321423113720bc809750a85192a063a84bb74956aca639cb4598224894d98d1e191d59e845ecc08c62518549e8322c0a618285281e4e2916cc95daf2516d164882800112f29496eb11070ee52a98eacc32664c064248622ae79601314f0134308c19652cad578586f28d96a8b4441400189444595765352542333c7aa7bb183460431986127b02609459a173a0ac08854b26b8c9532b176b8ca5a2128410ae8420ae2332d6b08466a4a848e7050c8354a4c60a62f6c232958c0f2a1080f027214f16c95790a58e9846d3565442aabbd91a111a9a24cc0b95c9882a0c18b35424d380293ab24004bd1c595d4ba350de18b113cb0a6ae952c8868ace4b2cc7490c61042ea6248321940ea8f74ec0d2144b17712370c7832506a92c2504800025284800084100022950200048200248080248200021c498485562283375544698a6776a03214231170a205c3b85854092b706397ba9b8a164abca7c91645a224040104ba419991434cad33a24333a8ab019093a089da86524c1801234cc05bb52de5be5515b4c3a8d22cd06884aa474464466ef3530ad024608e2e2970d2f014840a6a0f36d41884a2d2270b9736d543316538410800c208001155567494838834322a97914a376605212317154b0650586484260a04b89b6a37b9c2ba997318ac69e20900044999ac494ae512991a21c34352db9c83a0928ba35584b0984384a45e448121e50abd315b164d2d8c1d00a0da91898ad154e4de99a62c695a09e0148521444e572c30d410c2a6ed81e09e9265231f2a5d8ac710e90a5a286677222443538b19a2302319158641a94067a28407bc780a523b9cb9615a9735488792142400009366555834754433325253986a7250a218741193a089064b53c6b0409cc92786675c1b2a89b7a1459e11125a15d4ccd5e4919d949c0c84985604d28c2ed0e622410286c92de549e9ad6b19e299e40 []
private def s14 : State := ⟨[2116,2082,1537,385,97,31],(readVec13 [0x540292821408a02500a421208902480a221108882440a121088842420a0a104882140c20510246083021420a084882421120888,0x24212088a044822110c08504241880c206083021480a20508282128092048423011408902a01480a104c025012406803201840b0,0xa205082821408920488]),(selectMasks 0x3eff5f7bfffd7a5f0c00 initialPairs)⟩
private def t14 := readTree 312 0x4c08000a08008a0800089000c888000890000888098e5282400081400281200281400042a1040084aa04000904004a0100290100490400084800690100284100684400084800084200084100084404cd2902a02609124000114002112002114000058006052006064000068000061000054000058000052000058002054002052002f2ea886726ea4eb0cccca8aa0c4226a0d38768cc06a390149015654f70292f0a429397358e544f31709440290010940a400026d1119a1de2c8cccd1d51990aaa540c85d450c029d90ecd971da81aa40a2d16472716e0aa605c86326ad66a8052000122222e52d6e000164f1548846148a4cb618a26c210076346937458f0d2854af128f8b314d2e50d138240c80982504a02609482901304a2241b31ba9bd199aabc94b10410a309d82435a184b2d2c822d04c11d3d8b4d390c5e14da893c563ad10aab2904466852cc6948a36e0c600ace3062a5642d254b47901529790ef28b4514ec91726e492c55564648b8aa12a0aa2a0631b44b9adcd0654586390355385c2328949b28a4c193a11a109894b00c80ac255568cd98a0cd9221d4ac40c845190ede40254f14e21968142cb21069e44b29e5e722919e491a6048888d050ca66674a4d52ae2064254e3146f612866921608e97232ed4b6504cf90ab90c30d4b2cb38199a43392a25344c288210a909b205d9bc1a2ba053c819648e42d338d4942bc9530c5b4c708260008250008250130ca2cabb3b3b19b1aa12120410ca98a01dc55a9c0649dd02d008b3922ce10b23d65bc34b13c4bcb08c6ea8a4aaa70c4680e42c6822b40e92eca1531164170032470ed476b8d259348756d11842100042080011520200508200c4548400250080148080219481600081480088a4a888cd5244af0666692af704c556ca08432a2407412e870d8650c196407172f498358d16f7122f4f4b962ad5c04900109538566547a9444373662859032118873b00a1634b63c46a06a547258c19b5291297bac57289b479c115925908914e4c9e96219845c0e0458c8a0ec3280d65c0a06e5d81e516caa1d527296b051a9f259280052002128a88ed1118e6666b2d5450f22cc0842a482d2609148700ab1406750d5256ec2af3642f97524d2378f74824446968882b33835462267a5719b0421511325309b0437c43825080a17c96a5b26a79cb978cc6b7a968a6044461a5e400025a320908d4292dd90e481cd58406ca94505d4cd2a4a1b0a61eea0ee532a2e258a01002901004228cccd1612d90951126d5d9845a22331c0c844a88df002cd1a0e0287325a01529e6def254ad65c6a69d6d952b0555373413417a45663288972a05122741656a8065a0759068bc80934b82a9137cb2b9c73b49a349c280400a40401240400a1040190a06800006100005800005200005800205200205204f73126b4eb04a92aaa888d4c4440643026258ce160b34896d800854d4a712f914ce2d30f794f2624a93c51ca32ac25b3cd2911432263c0190bb188c61202d3d850292495c01a5e3ccbb40e49e5d31cac2a4e09442002894a4200124100124080124101310a40a809825032026094b0042dc2501308a24a3632d42bc9999bad1349440b0190b20a9da004219b5654b85846244a90bdd10e2dcb3bce2d895d433d5180216e26222ecc88a91c8d6191116440d0455d8a5c2d420aada09242c24b0d95e468e7205c5328dd68d9a270c010b712829013049b32a29a4ba22a3199113284109b08a4004bc323a9dc90513d04e1b540dd0a2de3ce144d3e29acd0ae688b4ac886f24c4e08422ea629014a10e8c9272c12c16f2a4c314476f5025715136d51c22224a95d3a9999b5b3c44aa8b30190945089b2a04a19c025d2e04325bcb0e154ab95592e3dce3c4b55209111214a5a28cccd9c956645dd580c84a2454f310250c16e815d11c15ee1868b09a62ac69db2eea199e9044345778666394285455710a2129631520ab0846cb74705c6513a8c798192ab75438ba8939396103202609580216e12809844cd0d655a960888a11d1da8006581200c5ca4e28c9f04c5c08af0531626ad96e11e5a9916ead729678c010b71292eaa8cc46aa68644680a42830c2a14d7612aea92c500f603046d4f273159658f472f487200888dbcb500004bd4e1211add23c12361959ab080dc082a0289d24491bb24d63c3614cb41b84b088802b204008452491999abb94d2a22524b3abb333088819094411b06039a0b98d0325a40865abc4952c5d4e2e355cdace3a53088894b1126c66d0ceead0220842a46422e081686f73301566e20d52b0534acf94b730c54f6a7302333358265474649695967b180321247213c979034c03025ba408b86597ac15bac1a658768ca489a30042dc4b332513a29a3a9a1a8410931908ac0554b045283cdbab048a1ab951dbca1c4ca45324406666ab4850ee8f0b34222c8e0642ac8527736a06f8a715220214d84cb174936f12f08244d58c93422242c95435999db1243bbb8aa8490908a99864d821a3b31a382582cd358a94354e14bd464535bacf044442a8882b510f6b342266f004c6c66c82128805174588a215006b0374ed34b390eec2af9730b38442004c4400491481501304a06404c12960085b84a02611339345a82247756c768a42651032156832cb0b43c30702479a7201614b5c8949561ba898ab69ab57a030042dc4a222bd119c49a9a3a39b0290908909d840522cd341bb02485d5c1ca9632ba6563c33544ba49180216e24444c9c000c98ed56665e29d042a8d894150660525d602491182f08daa2def08de9a2462f14d6608333a96ba24444377598957703211286535700b3449b1079b497029ac8365a6281cca18b26a459a19555909dd90ccd559a9229dd40c84860858c242d4ce9e5da81601c61b124aa926e3126f3106d167040c80982560085b84a026114544353823a6336464c74110521671293708ba43cb002c1a8ab05236c8976b54978268957b949811202f30042dc8a224393349a9b9a298410908928c58354a42403b2048652dc9b5139d2cbdd59abd21c408888b4d1066732cea2a2c084246254ea1693086079140a70a18cb2364f6254d32ef14ccf2048400248100228400a28200a2140a4028252580216e0d00280c80286625a0cc4455f1c59eec001610ca428e150480cae450ed840caae086da1ea5165f2959f11581259e16800640141266e8c8ea8c888aecc4452a06422a62385606c6900b14d372414cf136b49136f2cf570f504a92c14a91929223bbd2d255e19b303a0c8c0b53383403e1cdc219a5b02a1465c8951a94e5ac295649cd10ea0c4458264af82230001669234710ca169378e44c88420642094f072d210eb4a795372cae6b343bd9c2331c34cd3a19aaa40e08128baa130ce401bc903bb1808528dc1d3624d465ca195d295c324e1802161210009208008a10036a08036a502a0260941480980a80ac0a40ac0d00360c80360c8098c4d98d20889515151a5d969a080c8451448272c192a260aa41d432e5cda06ea8d15f06289e5cef116788553964777833545956687440321126113207a6507b404ba97640b9358a62cba2989c8ac9b7549a0e29d9d55c8dde2c88965999500c8606504af01825cdae14981826c65e0e914ed2a24b16a906d5270812002129252100092040092020090900a50840a50820a50900a70840a70820a72524903402903202903082902c02902902903402983202983082982c029829029d158443393572596636455503211823608c7b460a3517906b0a7975214a89ab814b9a3c6a2798b459c019014818414816014814814819014c18414c16014c14814e099c1ba22935222bb3302108990a06195d1a482355835401bdb4e2c4d8ba8c2cdbc153acab4900c20a60b00a60a40a665d111662e1c889550cd1d20c558018c118e8729086d4c85cca07231d02a596a60272deae1a4a9ca7005805305205322aeaa866848c6888cb14b446c10426e229933900a8146d640c17384294772f14af3956430cd0f46b3c233426665559777243869956124b075138215a7b09b3709633590a05a42bc86a841cbc9a42b1c827464a4014814c4b2223acc51999b4134aa8190ab8a0d91aa04a19d282012d5c40cbb513b54c3648c14dd3bb490924222ccbb52999dc231114088b382109ab889d84e3a1d04a58109e504d2c363de42d5b313cc55ab62b5202222c4cac0001252b24648147166ae408d48a202117948782eaed24714d7132f9152ec4ae32811112419d2a223b3b388a81189c48aba801449215e4a1d0b585b53aa4c2c33d5d49b0bc5324a12040092020090840a50820a4a1004e88800ec5249088d4caaf346786eb0c8578d22ee1042a658c7952a08680a0a93720e70574c356f03835972d2e43148f5022223344929999cc3d14b2888190b932dcd1e33821a3004a3058d55bcc10bac42cd3e16428d22cd0a8ef2d484c6666b0cf68a8220642a50839675320e6e1014f0403518cb2e32ad78ac9792d054e9342a221b3bcd1b19adc444ab0ad48210b9120865ba54a1c059bc05504314ae589e32db453ab10e4c1cf10820a4a1004688803a6548400248080211492c010bb12922a23bb1ac513199aa4911438d82108b30905d04ba1c3ce41504c01dc9ab60d52e5a493c2ab5e53b9d108c6aca8c912b26664e4c0642ea2e26528016730a740f38d40d484e3164cb09775913516a92432aa3419c1221aa99113bd0290a348895d3004aa3a2a195003dd43ce5db43d09541bc1dce41cb180217625111954a5dd4ccda1926445428849604d0c02e5d0f15ee505e41086296e49ae9e8a19da2af14e60c010bb128894ca5472aa66d0f2e42c210428ac267968112874b9612d2417306e2c542f7914f85516f8ad3060085d891111827976000042a84934250a3823760a4b1651030c15a46521967438cba96728c98a2b794798111115a64a0cdcd66a09d4469dc0c85588c46cd80250e0112685e32a09ed732a196f1ee69a62c9527890100412c6cd268e2af0f2ed4ca8890ab6cb20624244e2c15160cf8958209708a06e5358a79513673479704aa948224002a2200d914a4200124080108a49244b46865995233337598228917610321746153c06904336cb92700ac4295817ab185abc8795a2ab8648a630042dc4999cdc9222b3ac51b3cc338190908b21b81256183c9da4c035e652c5893b454dac562e28d22cb0a8ab2c8f0c6666aecc488f322a4005480a370378a672f26c30922e994c4e4a1700d7519530e6d3422222c154b999abb3c5334c0099012a98309ca65a18c5a50cbd0a064bb29443139635485e2c43cd08cccb0eef2666729111482af406422456ce760d34c6608cf015350324a988b2396b16e3944b28b38244445957253335b686a711168032189231163c4804370b02a14a0992576a8c586a975b27c95b469c00ccc9e280888ee4c0410a9569c054ac6a150c98b0d2c691865cc21b01865a5e219e60e30902004128cdcd511489ae5558dd284612d5e00c85d9448f26180d6d000906829331aa2e6a2e59e1cf246b225d288222295a66813389500053742a098317004326423694c1903ba7185ca6a581b75769c58b859214200884a3c3395522277844638b5617a5913604218617230476034b5c92570709aca98541b96ac3bab8cb9ac85a408888e9110d555aa4ce05d8660090655871c81c260972cad0e81501e8e05a6c66dea18e1db14e6090200490100484100984200948801c48401c44801c44401c82816002414802419002418402428407019007c24807016007c184070148168148072caaa21999b9433343222a82108c90a480561a35b9a3e0331d85c13cd45c8e53d5c0e513cc59acb10cd26668a49488eb156e22b300642c50d434e6166c8086c163392124f02b6958aeb78eea53188b3825048000252a0400090400490100490400084800684100684400084800084100084404ca281501304a42480000d000c0c200c2280000b000c0c80000d00000c20000a80000b00000c809965d910cccdd89d955559198148460914024ed16d4d868c26328269ca052dc9a053266b1e89e62d8e700610000540000580003222232e73528000088990ae6434d6d8a65942ae20216814480e51712a6cf4d29707072eeb2c71093802a00002c000117333585b8682222347353b451c60460032a19ab32b15471a49b1280b37a96678c095a48975c68429e15a222ac95159999a3b22aa3bc3084908b141b04562a1862b592819854c5a350e0de14d448bd3dc4e2a5212a8acc4f26686aa5302ce0a4247428b60f410a66ecb0e0c6d69730344e49539718923974d328420803224027c2080019521000920200845245448663ca7563335559982a6bbc130421918439b04a043c65509b77b101a826b3c25a8c6279aca871265aa1d11961ec88cccd9a952460600c85c94510c322f10ce19a54082b225d056ada9e2e72e5e5895d6684a44852229333369857566177042169b4136c248043a0ba20633c75b7a98195ab8865ccb9157759c2404010499d9bbc088a35221dbb2abb4d13101893c0a61850c01a4b9c882d32e032495c14c53de4dad2d9432a51088800a888028454840024820024820261940a80982503202609580216e1280984511118da0d5ccdccd564ad8ae2850801d5cc4a91950c594146b2706a6acb021cb0ede25aa42f225a1a88c010b712928accee64caa66f0850c0a42c282270137508a8c60e9754137450cb384b75192e7784e6cf2822222d142c99cabb3db9328d0210b1c18886625c21cd054581955cd2bb410adb43cdb4e3d2cb2cd0a888a76cca66e68c4450222c806436a30e6e560108632d2c4201158eb4c972b5137878f54b2e8d3828400a89466e688a50c51288d0aac3774af340842e722e95340c6809180b736187164d2e3450b942b8f7850c6b441cc9bb14412222c2b2888b38210b98d39a2d4d81a0a00430c8544c12b3d59655b43dd92e1aca1210009202008a10018a080189100189080188900188880190520680520610520580520540520680530610530580530540530580b90540b9a2aaa68888c6c4eccc670a0a4224629005418ad6c87408f294156cf2390e53156f038e6b730c72c02a05d02a02982a05c999444666372633355542850621189175800a7b43436539505b0b2a694728abcb71aa7289b3494199968cdd49111155a261c4dd81085ca8c5ad00e619100d432acac06ea0e5f162ae5f221485a56670a0400090400490400084800684400084800048800a48400a8284900004500084500001600181900001a0000150000160000160008150008150132cb331aa22414123aa99c402108b9b2385d54b28321e00cdb038944a2d64a93c0dd495d561da9cb0aaca8951306e76d0c484342e0c428ae665661480a6a28d29400b353042f782c4f18d192f3750f34003 []
private def s13 : State := ⟨[2082,1537,385,97,31],(readVec13 [0x902480a221108882440a121088842420a0a1048822410a0610288123041810c04508282140891048424111208884422141090844,0x1810a40510284141094049024412108c04502240a8052028814209804a02480d006403101840b00540292821408a02500a421208,0xa20508282140892048824212088a044822211088604282120c40610304]),(selectMasks 0x3eff7f7bfffdfe5f0c00 initialPairs)⟩
private def t13 := readTree 3 0x805803 []
private def s12 : State := ⟨[1537,385,97,31],(readVec13 [0x82140c20510248113041810c046012841410a0450124412109044812241110884441214109084442120c10508244116043011804,0xa104c025012409103401900c406102c01500a40515042811404a014842411204901444221110488142421110848414142091044,0x2811240910484241114089044422110c08504242110c406103041810a40510284141094049024412108c04502241110540290144,0x1440a10504]),(selectMasks 0x3eff7ffbfffdfe7f8c00 initialPairs)⟩
private def t12 := readTree 40 0xc04000c02001c0100232904816d0442448a80801220803222000224000221000220800210800a11000a14000a12000a1200020a00120880120900120a00079824001824000814002811002812002814000448005444005441005604000602001601002501004504000502001f3408001404003402005202009208001204003202004a0200b088001090001084001082001042003044003050003e502880182880611052006051006064000068000062000061000054000058000052000051000058002054002051002052002052003f22220082880002900002840002820002420022440022500022480022480002280042220042240042280000b000de49100009200009080009040008840048880048a0004890004890000850008844008848008850000450010448013cc40c80020d000a0c800a0c80240c40b6a520a20050a201422845013044816c8a3b33447565528775896a672203211209b360395c469852404580acb2718a917ba536ca47c891b76a4cb8aaa062002c61002c60802c26002c25002c24802c46001045001044801061013060816c4482ac448014460014450017c999a019089394dc009b9834d58424d403412b5bca233ad40d8ad24db131a2aa3f00d001c0c401c0c4016650511c5e0614855dd641c8e18c18822d1e91ee7210c12481869672cf0861a6945668cae947196268354252758959a224334694b8036111306708cb29a23b2890279801534ab7c415b986a54ac766b457aa8a6108900288c00288a00288c00508a00508900508a02608902dc1188004184004182004148004144004142004128004124004122004118004114004112004122005128005124005f301a00381880388b32a2214299bcc2849089944831d2359ba005d2322982c943d0dd9448abd0b2c4e163d3d480904c00104a00104900104a002a14547a698722233335654a57713204031c296a437831b29418127007a58c6b905bc68aa5b896567abc4ba602480084da23ab28b1199a311122c01954489418852a1e53b5a01383caacb258c5242c9e389435b58bcd4b4e112776444930872caab4c2ec064228b2eb795608af60104ac41958c93062e272d94f062c5094e729540003 []
private def s11 : State := ⟨[2184,2084,6146,1537,385,97,31],(readVec13 [0x11808a04441500a4051028413009404881a00c406102c0145410a045012421208902444221110484842120a104882240c2050c10,0x5102841410a0449024212088a044822211088604282110c406103041810a405082821280920488242]),(selectMasks 0x1efb7f7bfeed7c1f8c00 initialPairs)⟩
private def t11 := readTree 471 0x284002094925050131044131048131030131028130a548104c0952100092080092040086524903404c03104c03084c19482882604a4924333457222746755756663440521491088a6035b96c624b02a0137c4398aba6bc98157ac8728a1c37a2046026045026089999b232aa113c228190ab09043d359acb18ba852104ada5643c8c4a3b5124d5c38c5d4c708886ee6aa46c6f2acd51628404a043083948aaecd8b632f362734d012cf1580473507808f1073023ab9999311243332ba53a0290a8c105c844bb31dde1180bc980ba45ad61d6322bd4c420d4dd1cd044446cc88a86ed38e8e6604a2630a13610e584c8d8860334802a6ed530af356ceb573103748d3019abbbc554a4ba31a31232ab0190990885c0541bcb9abd483ca84123565b215c50e24ad932de0a2cf091066e9348c4a46a89986b4636c0ae00372d5903068e35858d122c48af30092e4b44b75876ec4693c235377726245492686a54482134050309137ba3127a7824114c7bcba89056052c6aab68598bc9629c14cd111889a5518d9d2028855c449c02a30ee50f0ca00e420a1a569c5ad1d7069a56e1d1a4006209806109822ccccb305490e6667172ea444888a064302e366d8f2c07880c4e9404ad9695123135792b17592a374e8b4c03084c09491999c42b934b3ddcbcae13a20d0190b90a0518621dac34dbc05b24014a38dad44e5328e535cad10a2d106b2e8cc6b0888aca64440842ac3024010d72869344c7944e1746b0f22eb597236f50d57072422ab9921a4354a4c43b10882c0a0931b501e02d0bdd5840bd904b122e1a2bcd44e11cdd3c13cb0aaa48666488ed0d14d6c840a6227622f26410af20b607595018ce509536ad2e55928d4e528d2c24aaaaf0594d326667324ed6f088820642e4c3660934a6613014a8b300950f6384c58f174318f6c94d88b4c31a351112a41cc3a222d888190930abbdb02e049e384120cc1051b45cbadcd34561dca5d0a2cb0667938c48ec4cf4a8924b2e068282a30b679606c40e10c8f880d459230b630552f13596556cf30240c41300c2130465dee98889914cccd5d2511b046040c8486e0228151cc4def09041d481ab2e5e12695a695b21a2e6b1169806109812995c90cd1511108de960c4441a85c58a226c0e1d042408e86af02559f2c962e5d69a50cad650e6066635552357722774403211a48118006a9655b968520b949b73ca3cab248b378a92458a1999a265c90dccd4a1625111540c85c4dc4ead2818e4181a49190162d68704a1eaca1669ee6291670481a02601882608b2222dd545299112c31b99c5cb8a8318b489615005a124b1651c838255bac3620c9dc3e2de0bc3cadc25300c413025999a14ade4cccee9dc8912140c8485d04d1a5c18e8301add2241661d2aed606b322e54a9625166822227493781111946b980003451a0403681a375621052253b0cb5468793b4ab967a876c9ca87829c24100124080108a49206809806209806109832905104c0946666aeea444888a8d4cf0cac0642a324100f8696e6364e0989340cb314f4ca390d397514d03368f3c1112aab33223c39a1aa1a98130c48908182d14bad53b5862304345d1d2c4d8da3e439a4e0a2cb0e4acca88a666d472cec80482c2e5010078f76c7268e0e681575302aa4c35292a4b343710b243312222aa999a45aa4a28118b091384528340a39da8351b484bdd0c4d20c3b91d5ccac5a2c900c41300c2130468cce2e5d4889999660aa1d11140c8605cc5b11c0d8132d80924815a6a10662f2aa2e55d646e9d167806109812888e6a7446c46674a8d0222ac0e42c2e4d90134862b417483612a927971512b78cb6f056f93069382bbbb5b19c522112a4b32c42cc811898938904033944ae39845c348232e51ad20de35e524e55a22cf09dcde188892994d5e99926c46872140c8484e132402dd46ddf0984140a295a6ea5232630d69aa712d16903333a5852b7459792a664150321264871673ab303ac0a5b690a8149c5971821c9482b654459411999b2a1113ca235ad4a8888c430190ab392564059a481b8150c0b844dab2534ad5e42bcde433cda500000194ae70667250222448142d4eab04808a0616879562e6c518f2d76b4d302cf3250f0520214019a1201991492492a666758444833327264655674bbbb023171232085462cb00345b9b390a89a6c715a971c8c8578491ac45a81dea308e4cd10d919558da1200945d4485ae031ecc12c0d61e102b0a1e6aa4cb2f26d15a88650e68544593227253964b8857a3360421186210bc8740c8bb0283a96a06a57941b4a3c9a1735679c539a0889ddccccd196d655ea1992008c49610424df0819c86cde00d32f06d5aa6256e91aa4722529526822226a57a393567b69467444511023168731b4c9a205c2cb084a3410798a5b856c396b97a78b9c45a0142aabb199d231112cabd2bc23208811889c30e160529102401d24a00ddb3ac64d54bb5e5cb5bce422d102224c000496589928d0ac631540aaee6e212362c1161272a74904f52ace858d129096449201a221a9111c342c249d3d0a8da902309c8b3b81052414e5c100e45102b1cba65cd1ab3ae4535c8c2d00a9e90924da730895d116204445da008c4918d42e6628a8830250607201ce1b2ed69ce5ae5d159e8d168800009a8c57333789a1112240a26375653b0450309192461174229a78ba5968b672c1a98719215199c8cccd6088a1156d8445d512808c6325c6c0ead8970018d468e581a9f2612f2292dca2e6a5f116908240a282209882409881409842a4100124080108a49266668b87794c2c333795885ab244459032171a1a3600863c846784080a76247c355cb129259abc95b1a245ac230e66488991d98d11560a6840c84de114172ed2016500965e98832cde845272ae0e86f1e059a668444456a6b8636335727a275511103212539130bc09438944c0548a1062875b7a26bc679867ab8957a00444709c8e6c000265f0d94cc88906a0e161990851c4072642cf2d082d699cee5a1e9cb16ea965c0a805545362a9273393564548a788c1a6032126114cb7c0a538300948b508c782ba2b679b4597a7a16cb45a4122a2533bbc2b999aa944b130b3a8210c4a1885a04d21be2abcb059b00d5bcc0c945d1340dd155e29d00908ad14d06666a8f24ca2206422ae4836701348661734e00f230cb794b04c96d34e4cb68d2448100209492467072af6c5344888c6c72f0ee2ac0842a310581614688ad8cae0740d652f82a9379307794542f30c74423b219b912a9ab2b2a3bb0190aa4090d055cc181b592054a85923e4c654b3cab0c5c3e234806666ac90e848892d154ea2221642eb04a3725206898ec0746f4218b2d708f2cd59056ad13072c1999ab3944ca223b43aaac330190b8a310d85059a429ca42a4835153cdc38d5d14bb5e2d12b4b1777734885110e2ece49262a3040c8ae42a662198d741576813151208f04cb8ed8e7346c2a48473400000dbde4d111664cd888a2430525a91a9b40bb014a82148b0d3254c28b9cbc25d1bc63c291cc10301310281304524a4200124080108a49249244b436635732773335452226698a042181719c0a6043b65602a9c8650a93781cba8c27b4985791cba35a611dd1990a555a94ccdd4a20288490644212701ea98cec21d60c2290995c4f2d871624aadf0d658564338272a83a344655576a4032172161902c8b60b34825900a75a6b97c5bc4178a9b864a19459a1e15111da5e4ccd5d888a984440c85d4d50c922680e13128840ac06f1e5962b2e99e26e596b21a6704447a95223367963358822110421165650cabb340493928107321ca768b5987ab5b9ca764ca379a044461a24ee40002de9ce1ccc889428a10d92b1155c4242c944c6d896d9e60d3261e298b25d1ae8c6804c888a6a6444666e8c908ab53100e434cec378401687314411264b00e2a8d75336350f2a78ed62873c2442aa3151aa9b991b202909ca38883a54842c2be485e5400c11bb55dce311db314c5346088a92d2a5046666b0f18ccca22e144388e42f6055006996069664c211538caf715922d135952eaa74033323acb9429999cb2215bac44a630190c92089de40531c0484a45340493e52dd5be53a8de2ba31522d20922aac343bc19b99aa1213308b238290a14d090054c299d59b90861b05e42a3cd643dc4a535dcb633d008868aec44ee6e854d06cb0084242ca62176a328ef890f41240b072d575390ca4713196c6f2422aac333c9999aabac250881908b3920de0544a9c9b43386010d142a5cbca34255b94d5aa49120400825233335645247775c5697a2b111946884032125164ba007357c39071817280659bca98b492ca6b8b69ac54a8198da55dd489cddb2a2711116da00c8660c48502c299ded09e90188156272a613254dad706a2d527033334722246444ca7285876660321619155b8b9034a03420860a87a41b9c52b68795ca97ab459810a00cc4a492466672970aaf8eaa99512ccc2c834064224e4e0c1306ac874b2e16ec0b5724390997534c36549790a9444aca2213bd51a1a9a9b1302409a9090c0405ca5a3d3834bd3028d9bb141cade50db2d44b4806666cb32444ce910b50a822206436e8c4e1470072378536a84033308ad714f994c2f08b4ceb2c24aaa910f254c66758eb336282064231648c60552a61199610ed20b6c5428f950c98f2a8f56a92c42aa391219a2b1a2b1a03908c1a908d35bd2803d0144e04ddba2c4b55be34b5c519a4410aa6e646c86aa8c4480a426e8f2221214ca70eb04c08c40366f0d357531569134d50c11111d32b4caaa9c452498888120d3da4bd8104129560a84aca083a3451e5e33d218dc5b19acb067670822b29314e8a232eb044a06250b6c6c1808c7550f436e19420a4e931390ed7848c52b6e934246cca5252e886456c8ab10a2e06832462ec18194c4b156e90108a14e5276c3592f363570b84b2c1999a22b522234908aa819093cc2c3cc1b81a085dad0a502d094c35930a4b13b54b24406888aad306aa8ee54742208422ae4c63741308b0172ce00e434ca8791312d58e5156a71848100230401f114920620a112cc6b46446886aa4ee8d7954494ee0b02a2502f0136cb80ee5803294ec6ad739279675093665295049442aa19b43ba19bcaca9313b20190b0c10a6045ca9b9d5405db9502dce344a63496452bd8caa4a0cccae97150868c6d04a4b2e064263042204f34c92a0090ad0408e6d5374b389678f5356ea9281b9d4111221331ca5a93ba888a81a0d2bb435b0401b101e1248ca508ae54954255be443dcae294d0674b0f2c48eae6c8a910b0cf406426f2423800586f7076c8155712c56af894ca92d7835318a9304840023040151149240b00c00a20c00d00c00c40c00c20c0a52a25d9099158e5cd115548880c84e05d82e0169edd27142294840590ee69cda6cab2dae2865526806206006106023046a6c6888aef10d36642c0b22a2d085921404f4b0e094e96c026eb13477978ec64373449240308300911b54595a4455717633843620182ab68726709015b3ac0639a320285749a6cb978c48b19c439619989494910cce2d2d5569e040d061a849ecdc958f01a602a914266ca3051de6e168f2b2455e5844589766b326257954678895b40231142371cab8b0268006a8b03c95673a9b61825a1975c4a459a1132949199219d2da224b8d0bb8420928ac303b04b1d4ae1a581a485b160c3d4163d5e32c54b9cc08eecd084667456eaaa8c0642550822e760c0e78b3356b610d22d5164e4b53390938a91440c04c0949290800490400422924924922baa19a115b419c62ab3bb14c8190bd08ce5005a9d9aa93c82848be4a13455a35d463a44c3655a325106ab152448e888c666ac4ac064342d34d6f300a8a068402095782f057366b30f90f52c2f708b2c223ac32bacbb2a999b211101908b210d1049d22bc1c025a4900e3ab44d5a9c55bcd3d5b4c32cb046f312548890c8664ecaaa0742642a217356ae88a6941908a17584f0d6246d30ed79184eccf2c439cb9d5522aab2441633b4209900134830d48de2acc3d0a04258b9d922993c64b9d59b4e5aa2cd07086b52446c452890a6aed8208e262ccb6e1940844a904b812179166ec334387515735230eca53444ac5511135bc9399888b41984da4ba42186500a90d1b10981582adc3d4a333c4ad0db662b3b94d0b68f0d2c4446666aaf510962cc206430e248072540e670ab211650c038b73494f78a8d92c83752a9402222bb4cc551999acab4310383c89903a81209e0d3219b4e4d0dd248b13a855c2933c65bc665a924500ccc9152f2ea66678f0504aaa908c064254823794c02c6a60130acc1319648f52e557917394e978a8b44245559692a78333357526594774603212b481304a0853cb7ca670a706b695481218ba296c1ac89b65a01121169d88ccd915a096dc410846588c4c2ae690c310ea42d81d4a632a2dc549721ddae19648904004128ce12e31dde6a59d0d62195550586d900c84c844816b00de70e5e1422405e1aaf112a6cb22e68951aad52a00000c928368222396a11133750abb76a847106502093426152513a64b7948a79b4c81a7931296122002c4a49233334b7662852555a669484981770321819729a3a635306c6b056507cb24ac198cb8abc482417a945a219d0ccca14a961599d15a40c861c448424f01ea4daa12c1a822ac9591e6ce5126296df152403333769624244459878756650321718a21ca310343ba20c792b605b879c5a9476856859ba45960cccd5ca162915599e69191dc0c8589248424e00d4dda881ada5c2b15d22c629712c6ae269165833335982249447668776658540321827151bc391043a6b2a60c6082579b84c9a5ba8975c4b649819999249c914ccde551d5e46940c85c844a2cc2318cc198ac28172aa11c6d6611eea2e72a51166090400460800b229240b01400a21400d01400c214084d15e5619888a1e8cd1551a500c84d4486800b11d9ce99642ca42261aaf10e2dea6db152ac5d52680610a01264948c8f0932a6644d0aef006c2d8302b600f6733872c4f4ec0453568b7951484e8b50324928088ddd4b49800150c3c1991204e4ab942812da081d93209db2109ac853b4c2dd3d344339b8ca09ccd566492089a1915d5ac5e00d0504d9482ea70c9d4025eea52c1b0d0595e2aa26c9aa46096587335876244485a6295503216132141a930a3405bb450709528c687ab96c867b78254881554e0889118cd515a25a6a140c850845dc24a814ea11ca10150320e5ac4dda26a9ee5ac69965890800450800a229240b00140a20140d00140c20148621d6df19c888e98c99111d584d00d002d262f22b2c6050aa89c65ab0c166e95a0e549da6140966806100a124440c2d14e2235012c8e60a53807990892a4a4240702076a802750cf276f574ced2914e29242cac433b221b31ba291125381909ab108814842b2454da8421385bb1d4a0bdc49bcdd45e2a4a10b14e4448e666528ab0c834206c2926cea7740506144e4a10417434cf289122b968f3962d0b2c2c43c91132199c242cb50a308190b09bca9815bc1dc8514a3465024bc2d0b22dbd65a5bd62a4b10281390281308500c08500148540a04f09520800920400845249268773a52224859333888b7546c611103212491900a5b73c388c2b10b2077c964ab8647a6a5cb95ca64945aa24da61d5552a0e1114888944440c84dd99309c16c229d2254842b0726e8dc6e6a628f19972d251670ab9867222243739ba55468111034117365c50c20b35728925100814a9c879476aca9b8643ac6729c11111609a260ccce589dd6a994440c8649d86cd302d0cd43101e5d4516a1e26e8b072629a1972e95a8049511166dc9c8cccddd2562da584c82258028d871d0cc5c6a119b05314a2ac9e2a5572acac256916704448572293336579885603217532113ba20843904c02b56071869a75c946ac79865ab468e1d11a5c8d4d8e15091d582485a0c846c26a310c196acd014105e2ad461d8a96ae671e0d2381111838739a0000c9a7a622223340abb855662314710204145a2423138c6b9a9687bc3957ba59776a013a24352a9a91d29a2939130888d48210a49c385d84e218e23429081305363dce4c53dbd2dc1c4b51ad108aab524d06666b0548222c064282e52876d210a6380a13420ecd508af3094570f72d8f6eb244810020949248e8cdd6622118951da9889de658414856444c2c230d125ace0a43200d1f16e9ab11d6af189c612a5a804cee4486aaa8884ad6f244220c62c636715000ae925894ae2014f2cb5073716d952853702492803104f83404f82884f9947333262586564042168712318099570b34ab23057aa4589768496a15ab82537e1554888e0cdd2119d29449c24c452a0da808256149db0edc1c2dd92a46ca0725ac692614964855546283272224687731116405315891b4abc075270560871c09b39a876ca439a6b284a9324961599208cce48891b2a614505018c4551d5e80c1d8a6f2f0c226282619469c4b0f2e49d166ca2586766a3822743a358774959540321719261902bc63ca006279b906bc514875a853ba845c8445961cccd68888ad11258e14445a0e010861d19c51aee4c016680945c0a2a31eceea5669972269ad4e68902004508033229240c413a0d013a0c213a0a213a85ddd99a48a1108cca551915940d0644e2ac1e19cf1801c9069281e8c96e55b256a722f16c608966806109d05109d226c6c8aa548a8a70c84ce80642c4f022e17506a13152a174e0b79350d932c6f70993442a92003084e82884e9166639852575553476264403213872114ac0b65698a90747a9018ba3c56bc7c93b48a21549001442744b43243912a999ab2c3224a0190b8990898495b1e205d1402a3cc3ad5cd3e35432ba4d642a491472d68888aacc6e44456e2eca06427153024e137288114084eb960346ad0b92d96e7231596a930212049a12005114924a4200124080108a4924932222a93cc119111424b3999d408882188b4385d82e2152b3549886500c49a363dd2de644d3d943dac92d40914ece8668acca6a64ea540c424e8236010e72d0e7566e0b416a285751253188cb43389306b2c335bca11112219dc5322ae4b88190b09bad0138631abdc512b8403621c8b2a44a4c565a65d0ccace0d0a886c444c666ed0a92b42220642ceb295380f406291784a2185656cf3914e91516cb52772e913822322995559999aa3122c35b2be049090ba8c83e0421d2dc1d05dd3832e44944d15ba34e1b0c3e1a5009199d0c88954e665d9e98d8444c1085061d6432e95a44c00ca054825a91e2e7316e8a93219eb2cda787554926243446537793608218632113002bc5479ca9270ab01a4678598a969b8ac5a4458e11210da65e898ccd5088961955dc0c8685d8431e6c10e1af1249481e460d5b2eae86261329d626d1680490a8b64c44e66672caa94cf0e3280642b0e8260f61487973784ae14134d9173250c2b8d48ec3158c94411114199ba2225bc29888c01188d4b2b5a630392501201c8c844c33d5d42e3c5b62a9cbadc90911116aecd94cdce18888a06a55841086f245c092b010ce99e2ca8242e5d61b069d63161e6cf25598e88455582926333355885111403214162743072095318b6c201ca89a654c7b947a876aa96b579224080104a49233394b54222464446357331111770821857a20ac5034956b92510c071b4a8698b6ccb98a7639cab43a22aab1a4889d0cce299d6ac45900d45946092c2dca8f0c020a45f008e18552d91a26de6a1d52526033334542248444a578696510321926721670ab34803ba250b65914c78aab895c975a1b784594000019db25ac88ace70444cd42846a1e920d1940a5415c8c6d4c659ca111a68de12e69e250a50495550d088890e22651d72ac6dc0c84d9c5a22832561424209eda4805ea5a8d10ec6b131855dd2603333582555548977111403212178694a0b98350c3ba8016a0547cb962792a57486b468a198da5caa10d1622554dc188545cc90411aa5923152dc15640ee30a866e5cdaa2dc9e2281222483373c767c8c814445b5023a5a6b216b908277409038450457c1ab6519a1836979ba6419810a00cc4a49248cccd1149999d5a51a31718844500c8469d1e80ee0e4d0025b06a0806149aa6deeb1656e16d21e55280695335227283746556644403213517214090893c3aba254080b6ba47868b9ba8756791a54920d995548889cd529a2d0d101485a44dc6408219616a9cad0281869d0e5a2e5e228c531e50e483333a58624566487498554770321614a2197a08367c3b960509768b45a2b7c8a9bc58192b45962911888ccd5a65ee1aa1604455c08c545ac942d2092448240f064c1121eeb1962b1f2da1e5299e683555647a72234455956366370421387121cba9054a0802796207b4195368aab8c413b86a9659611e4560ccc695549e10c888599014d9e250440b2025714a68ec828329ae51deae329da0dad2486684666708d4e50888ab59222234a084344cace0b7306828100f8276604f1356d924f58b5250d6e7302222291129ac3b2c38ab88210ac89931cc205a1a505014b85d5d2b8cb43d35b61c4e31c61204008a1007c452978c73c666c8555a9322224744485910321918a1b5c0b0564a0a624524603c6b899b37378a9ba7c31b54a82161d8888aa8e4d911115986e440c84c565e2f09c2269002091a4311a6d4eb1e1cd6ea96d85d266873948666645b5782222a444550321b738112540695607016245c6094ac8bb97aa3bc89a387549824200114200748a49206809b06209b06109b05809b05109b52a654d0a888b6eec666444c8c0682f4a31215364e14770840ee1258ca837307194ca390d5236a53403104d83084d82c04d82884da12223563545556a67743302817641418902025b7aab079a3706849ab683c3b28561948358e018426c16026c14426cc91a142aa124ca9dc111b8883388aa434c82341cac005290d380db91d346355bbe25ad1c91c900b01360a213644da0e8a491148a21d1158580d04e461d6c26ae082a2a09010289b0d465ededa54daf1a4496486669a22215444725551298174103588631384c9b264b0667250450c713ab97ca897cab27a19249a0cce55111055a1cde645c8896200d09486059a02dce08330124a2902d85d66b2e9954e99c66de6689020045080214240053293bbb262aa3432199c29111528888dda0190c632181e5c839cbdd29081058cc32655ce43542dcb2d63caa540cccd0ab4486666b30e568890a06424352e2068d40c718d6ae880ed974324f17994b36536b4a9303c1bc912932b1b3a2222888e4a8190c11bd8e594a03b2003920b055d32cc64655b4c1bad5e4aa4d1210008a1003684801a652481a006c18406c8a47779645589639635422225b116032191843b0078b73a4ac52102b07c645ab783a9bc8696c518a54a00ccd90ad59d1116499d4c108569c846a42e60d02702dcdcc220595e8a7196161a6292d8e3806101b124444f135762222f6c7120006b9410ed468a394ca4384251616a6338d0e0692e8d13528e6c472c324b192ac43999a94b25088ba819089433a5bc005318665ab0c258d49abd9654a3cdc5652caa4c0818406c4aa886622224333384775811103211546b77b2c4083300827190b989a65459ba9ac6687a5456940ccd15d61d924889428849d51846680d40d924d80ac966a59e11e2a6e9222dcdd2082222976a111183ab000341a00986375819654214c4b620543a538697593b78aab78728a103400d893337445554544452222511170321398761200b9a34c3c65210860874569ab6ab9a78bb978549608889a62c4445b2a0000d0a82561cd950cad508712dc682e4e81e1b14e5a9e2615cd8628 []
private def s10 : State := ⟨[2184,2084,6146,1537,385,97,31],(readVec13 [0x11105402901440a104c025012206803101840b005150428114049084822409110884441212108482841220890308143041420910,0x1440a105042811240908482228112088844221810a08443101840c106042901420a084a02481220908460228]),(selectMasks 0x1efb7f7bfeed7c1f8c00 initialPairs)⟩
private def t10 := readTree 115 0x85013025003502800c252884006888006882006848006842006828098822098824098818098814098824006b292481a0260188260184260cc2aa1ca11493b3999bda245288888190c94305933a9ad5dd120863c80d641aa3b54e5c4bde3265342a2d300c41300c213044ccce2e5d4889999660aa1d11140c8605d0698c2cdb115b009248159f228662af2e3269d646e9d1678061098126666f844a9288456ead108a2206c22eb435072064816124f7880256f12cb12c956b794d2f4b049381999bcc12b123335bd3ca222aa8190b8c10d5a851b182302d24202e0bcd434938dd14c3de64c5a2cf09dcde588892314d5e99d2e44446a540c8498e12802f1d46722898417080d5a662d32b2dce15aa2d2516903333582824747654896648503216142710939c378ac7a806b6905c1b12ab58276a594b5a4594158dae08889528d21556c444629100c8618e5dc1a71916c01c94507080d5e9a312ea26e5ce2ab2e5168881809881409822941104d44404d40a04d1948cccd552092e9d1d5a9961444599a2500c865049d82c28d314f080646a582ae5e3272e2319ee9d62ac916a0663695775227376ca89c4445b6803219832110aba0677b4b7a406205389c498ac953625c1a8b459c0cccd1509d211116a89a1966600c8499e046a4c30d3181429a6e1e9d06ad6da4a4add61e6f1526081409a12968e22491c96ddcd9596a1059a9a9d00c8484d225b2e01f2001e4682e99c86f172e4e8b2d254d321168849c825333cc9787522051111500682179a49ba0367c46bb263163210c9a540877034ba9854039820882684a334794566722873549c51968aa8870321316275086037c93c601892b6085cab4ba8ca4b245b19a45a00888cc444024c2dd981e9b10d6988556252310848c244810412ae5e9a1e259ade95ce01e3881809812944200344400342400319493332a5ad3ac11499c3232b0c45ca081908b9911838631cdd5b846612d82d3a0c565ca0ce542b23cd22d2066691044ac8aaaf2d0f0ec2064264282d2e1586ab07452181734d8f36af7508d4f6884308b2800003263e3c1110bc54b088a1da855cd1a211882b81432a918c8ab23d4b53cb45c8c6239dd4134d00001265172e44470b622266e814302ad2cd8e8e0428064a2e4a8772b9514f2d1759077538652c424003094558897713318aa7753c683c2235940462cb1461a0b75a0879750b730256c2a2498acc19416b93835a222e0cd5c99c92de5e1b31196845a9c0c84c5094668020f0e642906131429f1ae4962f12e15e6da9168042409342400a229250901342524924a8d8d1609c8aa111e594d586045410851c60826e40d1d26ac9443014ceb2da5ea321b2d4e19ea6d4e80986464111134a973332220a3b2458655a0bc01c424713202c1a97b637489769a85c678169019598c94c9289dd66212c446201905498cdf1d8299ee02ac205320467154a710ead64ace528a260333375682456648748554990321174221a0308366799a8054a908cba61971b4b5a587b26569414de1a4889119196125652840c84984d5e8032e18dada8a010a8271605cde70655eaee8651650cc7cb91111998a87222600004435a1383647225062c9a0557120481536b94b389a87b69a4736409c0b215e44445de1e488800024cd2ace5618d9ac6909c8111c480d0061e696f15a5eae25968e0066052d14e2236e6712d0a84444a888ac0624ce63069814c6416e02c4960b98d72af34b91752f512a88b3c4b43abab99ac0891112a501893c1b09b085249904b028922602c5bd5bc4ba32d5d44a2c60927754a3229944466951b388165350428871231070974b466a208c9a605cb83169ab3c95ab571c939c114dd992158ee21c5450c248594c8492525c181ea81a0602d97224eaa54b2adedcc8d228133655564b48799172622a3108528c23144907034baca4592005968177a866b8367a91b319219991489254e1110445e1580c861cc94c72e9181c2824905a5ae522d6ade62166ab0dd1638848099129248896e266672ccd4f22b14444aca08656308e3000e8c973927041260594d0a3353570ead4a2f8ad380003891119ab3c2c909d26154a98bc3241a0303c55920984a4a8332dc58c9d3a93888450ea92844488ccd2eb0aef033020642426906ad016ad817584a0d6559758f2e759308734388b2829ba1c9114ac3c3332222a81909bc9408b5de04ba0041322e234b55d1abc9c558c53da2c71138e6664a9726e444a222a0008ad4411362149580d722cec6420506990af09926f51752e8a273029738832222957866444566148571bb03217a9315a42b0a086b0246c60cbc945a7cb78bc79398a1545a214a5d4611ed1a8599166accce14084c5c94e1ab0c1c1d1f2c24d26a32d0721aa4b049aea15525842400512933332a3bcbe21112d999ca220d2c0a0118e5cc09193d831030339a56053dca9c565d4e3ac54c58aa2d11670e44acace5671092222290c8e06a2c52b70954196e17205038c08334f98c75934ca64e9249300ab0a41999cd25cbab1111438ad021922b60bd5bc80a24c49b9001b94d342c656358c35e2d28cc084801a2524accce230a4955499a1dac4445d100e4661cd9429200ca2ad49c4141c6b2c9252561b2a5d932ac92703333478942444a581115503211792686a67083403408a1b051b49c7a5c7b956228a9548c0e4cdd9991ddd9489145445900c8490e062680c28deea6d8840821711e2e5566e9d5b1291648425243333485644411117602918672925ba7a3200b09341883b547a6c68c5795a9a67348e32c94cd9910ae646ddd44cd052c09a1c4956050e68115f00e5ea40f212ea9b21f2d5a8a4610e58 []
private def s9 : State := ⟨[2084,6146,1537,385,97,31],(readVec13 [0x6403101840b0054028a821408a024842411204888442220909084442120a104882240c2050c1060428414109104842241110850,0x24212088a044822211088604282110c406103041810a40510284141094049024412108c04502220a8052028814209804a02440d0,0xa205082821408920488]),(selectMasks 0x1eff7f7bfffd7c1f8c00 initialPairs)⟩
private def t9 := readTree 301 0x424000129810001410011410001120019110001120001110131ca814000129412000094a81000241001240801241000212001a10801a1100021200021080021100168a40a809825242480000d000c0c400c0c200c2280000b000c0a200c0c80000d00000c40000c20000a80000b00000a20000c8099e61120d8cd5895da58d9915702885c428af151a40d4f141c52602c4b2ad25ee58e9e3289e62ef069094e9006200006100005400005800005100052818801818401815001816001814401949999b2312a93c5b352c3a019090884c9a61b18343b2a03502d8b95c2d4aa394e5263cdc50bca42ce00c400c0c200c2280000b000c0a200ca51114cd895c95659d81085444c2128411610dae682a4d809d6270d9ca2e59eae0a6e9e18e400610000540000580000510004281840181500181600181440182901314a223a9ae1931c9a99bb23c0d90364d5948c21d8ab228c32b0854d63dc01011ace53bc5d4a38141a4f00c200c0a800c0b000c0a200c84888445151e2e51c91c096ac6cc0cd840a6a04a3145601a5951e0e6925d72dda2a51da8e524805400005800005100032902a00302c00302880305202621393355726429c445468673905215118ba26034c4060a43b4c073bc27198a1798ca6b275ab9ab8636a00150018160018144018ca22b199133ac33aaa9b049098a084d660238d1aab905c2183db1c4e52339464d35bc2cd1324a00a800c0b000c0a200c651158cd89894da1555dc0c84d106250a812004d6541f281e0ada4ea04609b26ad9f2d6ae55a504902880009491110d98d554dd4ccd5e19a896220410844842101d90e91ae715a019f00acd725eb1ca6ae26adc6a270acd6b005100612aaa6e72c5308ec8ca86640e42c823411336a1906ab44601046e329156c84d4f82ed57097346b300288030340000310000308002147758922223555734899a1720040616219a756ba7b5293153c3958c473468ca8bc309ab468489801440004a2222d3ab911a99bb1144b33438210ac18b1da05a1a483983935100c55cbac8c2d58ad65ce34d45bb5100a200025111215d9a895dcdae48da160d4108464c40f12ad1d022ef1a41e830cad971c56a4860b299625e8996880510001266674accd1250448aeee8cb48a26c0804024757264e78242cf54f621948b7312a90171728b92cf8af44240c80982504a0260949052026094228098251b1b3acbc223aa243b5311a8310a91854e581a244b50a1c80d8644b928dd13ad0e44be455a95be1a50066668a84af0aacaed22c40a4083251366b62860743070354d960e52e0ac9536cf5136ce8f241999a2232aab2ca5b4510190b0c384e05c1abaa1a5a9082d04e35b8c10d13649454b3ba56424b08f08cc866aacac6744ae520c4248233411860caec7566e06b363285570e98571516af530938eb344a433313b921a91aa1ab3a8c38218018e48b45cd3255bb0b50e2811cc238422d14d92c5dd16594d0acca8ea8f088e8666444ce06424322601386c90d66d924165412ead6350368f350b4eb197508b34319a3a9111234399c2a2254c88190a8b28615d21864b9c512484dd5c22b0be0b44d63d45ab4b8da3d0088912b2f6446666cb044d4acc2e064230827968148706188164ca402f72cb5192ad4f78f36b50f38cf4819c9c1392c1141132a223288b5384a0ba09a34985996503c02a09d865e432cbd3492c5d38d5ce53592d21210009204008a1002908400c85001b084000c524903400a03100a03080a19482880504a49141133c8888b2ccb4d5e61999852a3225d008e1481e43898138118d432bda6143b4aabc5d34d242d91d2044448882222ed30f76ace64b512c060876c42285882a063074eb39174f93080ad0f4cf412b2f3022221112b332bc2ab3d4c98218c0a904a01322a1309348435585e2c38d1d1cb9c5d3e3d0d9cbacd044448882222ceeb0f738c6534f2c06046824a4834a2806307570cf412b4f97080ad16f2cb6a9301c2cc2a42933bbb1999132aa01909088dd486583b4986213c3ad0539425c359d4b4525cab4d5a2a4f091066e934524a46a88d66ae638c0a00ec33559032683156504f636e8a10d47384a84b15672e0c653c1d2a3c1b49b1112299add3c38a3020000db0cc514b993cd0e138d531ae2449b43dac2a59664c5994f00c40280c2028459999660a921cccce2e5d488911140c8605c4ed1b2580c31809d01095adf2a25626af2562eb2546e9d52980610141292491911615dd5888b15d8d18e6420c4dc4a6e81c50a81c25d2b0a411b14e26c55a2f294ee699606d0a787783366994435652572503212614105b96b730369c60a97084a28bc3a248b8ba945897154921a2264951114dd5c9965c4c80ca102852e5231a445d619286dead580a14e701ceb1ee9816248359746635844456532220421511810280c7943492a637a260ac35879b85ab793b7a86ac96921155cc90d218892621da44416051c98e58eac1495c2ac20432c54492b0d15e686b24e6ade18a5855524333244768689c8642053113b1178328057c050639ac90a6a2849b746a72abc46972b4796124891116559a9cc95559ce4da71e848c1c08232c425150686d8dd4d0626158b128de6a2ea5e2f2e1b1168863a6925444878332657513503220478419ca8413175604518ca6b0729037b8a59abb926869222af2444501d86980010888e4165d615db2cd2c4b0d0c40a8e05a0a69ea1e59225a9140b188658b223544436597a852354660841576118a06302925ac9026a9409135bc7237ba1c3a8b678b2b96105100a09a56a672248333575685671380304021b299c53137b4281741986a5027b786bac56a4b994629414665c5049894908c21291a19cd8c42a019e5425d150c0c60972ac85e569ca06e49618481880501840508bc3399911242c9ccbc2dda3608b0819090ca580522bcd9c6495883c9031d2dc6431bd463b2d2e5325aa5300c2028253a3aa911229999b52bc34308190a138a1c9650399d005953605ccab2460a2e4c0c4dab0c3d2b4c0ccc6aaa46aee44ee880642369023000d34d6b72d0a4152972e7947516494a6f1524a914333344cb951b99a952c2222428190b89b8a1cb5831cde45c82305a8c29562938d4142cd3d264aa4e0903400a03100a11644459aa8a5322258637338b97150631671202c0ab42a942ca39043a0b158674c5cb8795b61c8795b74a601880504b33342bacd1999a93dc922428190c8ba0a1e45031b60052da5832c15a63dd10cc142cd3953c2a4d04444e926f0222328d73000068a341206d142e6ca428a4a476056a90cf2769572cf508d93950f6f3848400248200228200c28200ba12006a1200db1481501304a40d00360c80360c20360c8098852414809825211404c1268886ca44446cab4b0eef86660922c30f057648a80eb44603920e49278d7142ad359714d8eb035366f482221c41931129b2ab249b8a1034010cd0bda2bc240158acad0d9d3064b9ab4d639e51e44b82d4c08888c70444ac66b0eb2cc2e40ea0433496c91903024c089436b0d66f21206af570f934b526c73023b9c32115ab3329bac42922019098a085505c3b5c4bb14065a050aa149e3b12e3ccd9d32d0cc2a4f0908a02609447333625c2ba66579874032115410ab33846b399058a7b096279ab561a92751b88c72c84a549820602a44440118202a58102a51202a444406d4202a51102a20a2219991102108931ac01182a32185b9529cdbadb3d4c0bb54c0aa3dc54b4c3e00a214e42809902814c308098c0814c28809888814c248098a0814d25110ccc881c844d04a01e0d5018e4108d6a581adea06555e9a62c56d9ea2e5e887837356427263364a52264803b141510bc02c8323978620a280cb7a641591574a89bcb9497a5699e018406c4a4a5554e29988a2220d51489591300c845e870025a962cdee188249841f2551aad0deaf12f2610e5e95288659832274433352445620341516170a782b637308024c490ab9c518a79256ab9a85b298a69221e0a558d24889d910e964c490100c1a84642e094ade19062f064f1e159d294de2a65b28d55a58387392225444a687756a966035131a426a2bc0742080827694078c369b1515b983bc9a1c5b46981209404c129052026094699a6765822333354242546192040703189a893ba11352bb27136c450978056478acbac8c65a569e0c9d9955110d95e1d08940d059c4842ac2a4995ab215210826461cf2e94ee63272e9d604ae48755687343436634592270621315140aa09b56764c2b58420c1973cb8a7c3918ab9827894592164168445da1866c001e88925f1d4e0c8d0aac0452d504085a82e96618de62949a1a5ecf09825848ac8a4448b06732b4aed1606e2a34c4f04039464132e4a013716c8f063508ad6358d92868932c11a292a2ab191a19034890b0bc3cd4021a843cd026505c3118d3c8ba9365c5cb5a1c30903400d83080d914778362226556333778554691191032121840ab0a5739c77b2510c5209c364b8a689cbaba9c698a4b54a6018406c4911121b22a22249c2c518a8c0130a8c4bdc01559250648640e3d009ab45b3d5e1b39aa1bdd31a4d08888a7334e444526ab302f0ca086226e2c418934850a1452a00f6d0f923674790cf6d51970b8ad38206801b06401b06404c328eef4c8cab8c6666b30514b222220642c490076116e63592eb02036e0528acf7950d2b6492d584934a94c2479923354862225887536c14023137164b0c95892c20ab38008ba7ac56b9161a37964bc5a17459a0ac94d259199cd55c46008c50c85969c31c09ae26e9146422259d14e8630aea5e6ea1963090800490200448801860403348800d48401d48800548401b82920680520620520610520580520540520510520680530620530610530580530540530510530580a50540a50510a5f28888a6aa444c6c6b30ecd02a406102e98168b82ac842d24d42971478e1326556ef1734730e1572d3c02a03002883002a02982882982a052828852b144446368379733a38556629290421185120b407434a65b86903506a2b75cca81b993ab717289ab63a001442944a40a20a6250288300944a4366357377333545992621104211881c00bb54397656591059a02c387ab62bc6724abc7298ab63a2014418c1441481a0180144181099b222292ba2b451bb81908b328c804bc1a5ba522bd023d91d4349465c12c8dd931c4ad4700a20a62551625a61c8cccd191689dd80c8460946ac26f14e00dd815f1e810b21a5d2e5a506ea329ac952600510531288950a452acaa6c8c6ee26208422d06e6f60f28b3419654012f1876c30b44d395856b14936b13024951119b0a215ccd8d1551de0a665418858c44e42f1d0ee01421e4d2a428492df229ca26cb186aef2955298062060128c8aecb26aeaa68844530216430ec27960d208b52e89442041234af670c25166d7512758e872c0888c3bd1c000019443c999120d33ab32d920aa0808214d41e039534dc1d2cb9dcbd365e2c901cd0a44466cce8ad544c524ca622108226ea360760e55306f4d39480312e4b496b4d17293170876a534502000482002482000424003422000424000242002a420054148150130489200003400303080308a00002c00302880303200003400003080002a00002c00002880003202602a05202885279111100006586574c35773529bab873226971c8407a8021c710259684c3a63598ab4436995a643019e01442904a05100012c88eb4a510ce66670d2ea914342c0642cb220640b8866ead70a209741745128f8e5374d5916e97385094c0288000944448565995333668252675042187113b3a40b4340769087390821a7c6752b96c9a8521cba56981032026094128098251213198dd71dcccd56e4a58a8286081d5006a85710e4d9596684e5040b1ee0da25c82b2e2e5ca1ad929006400a128c90ac4450aaa686c8ec20a42c92267701528b8e0664e140f4f50d92363128b6c4f75318992822231adc914199b4bbc2ab4381908b120b85205a1c3acc4bd5904cd1b2e58b4c2bd658d513622cd1210009204008890030a0806689001a88803a89000a8880368481268480154524818828c4a068052064052062052061052058052051052068053064053062053061053058053051053c2888866664444caacccb30e06432301079808d746948412cc4e02f4b19736f342ab3570eb62f148b3c03202903102903082902c02902882903202983102983082982c029828829d10000111548671374cc4218aba473296c9010315a082b702b546ba3758369847596946a356594018414c16014c14414cca40c20a40b00a40a20a4650912096494cd55618e5d071c098019eae451472262850cc6d2c27299ca08daace8b1602d9d0e6006105205805205105232a8a66644ced50928e1042248a3204616b550686840ea610ad8f3512c2ec96f512d78ad1803082902c0290288291954633327275394446032121651a9877a03063440b6c08a182a57c958b9942b796185548c016014c14414c8aa3bb3311129999b42a3d4c5da40310a8b884964d39d9b018155d586622c0d3cdc2a4e55cc229b6123d209028829831051914828828c4a22231b2a9ab99a9bacd451130210db0c40320521a633cbad30485bc958e1564dc11ab8db9448d29d000a20a424cd92149155151dce2200c84508469d89c0d01a5f2c22ac22d4b25e925718e2ad6d8e5d224005105212888e6e4534eacac86ac084264c22b651528160e80e4741372ad4f030a73626d193570aed200288298922225544465697c733775110a4195816b008ab29325b2c431920768a59a7c69b1348673a8b5398014414c4a4a23414c29999a2923b2ab0190c09389bc85621d985055bae3034d4095ca436642dcb2dbcaa4c0818828c4a491111555a0cd8de14dd89c8a444430859cc6402f2516d16914c842901f18ee2a689da62ada325f2ad4e904487b6759757533a26420821631433a800c455963a154009b987261ba2b798628b1a92c74921110e59e1dcccd15894898580c86ac856c81e010de0d311c980285aa2e4655ea17245a9726d166022227858ba11117959a0000732a674854102b432102c331ba03c795a086a94675a895674896589a111113642dd0888b1c1d480026539842b84da3290a16010a500922bd49b45b29bdcd1acde430c4c0cc6e4890aef0ad24220a82c872652b61520e38f01492378a3476d64b14e59570864e514003 []
private def s8 : State := ⟨[2084,6146,1537,385,97,31],(readVec13 [0x6203081600a8051504281140490848224091108844412121088842414209104481840a1820c08508282122090844822210a0848,0x241114089044422110c08504221880c206083021480a20508282128092048824211808a04441500a4051028413009404881a00c8,0x1440a105042811240910484]),(selectMasks 0x1eff7f7bfffd7c1f8c00 initialPairs)⟩
private def t8 := readTree 468 0x10034a100088900a48900a665281809281409222a1082484a9080049040049020048480528440528420528480538440538420539292068052062052061052058052054052051052068053062053061053058053054053051053058092054092051092f28888a6aa444c6c6b30ecd030406122f82168b38aca48c24d42971478e1306556ef1734730e1568b3c02a04a82884a82a02982882982a049028849314445a6a795283333584222b78042195113cc0b6437b05a920308a95ab68782bc961687cb57146c63a001442484a40a20a62502884a8944a436635737b3335758826211042119612b4a60430c65c081ba805723cba965c97ba7c457298ab35a2014425c1441481a0254144255099b222292ba2b3c9bc82108c32884c64b9add2052d809bd3153c19425b94d365931c4a9c700a20a62555159a21c98ccd69de2905814850490ecc82254c1da581e8de006b11a6a6de69532ca86e71da600510531288952a4538caa6c8c6ee26208422d06e6016f28b5969654058f1872c30b4cf373058d14b36af30247445552ac28333a7467b87c1996810421716363500b439c543c890b09589276b1a19c7a82a6c8bb2a5a5aa04447099eec00024a6a5c908d72a09218d0db15c41c41456902c4ceb2491a2a5189e2ae5ce2e426890400490200484405284205284405384400562902a049028849114904c04904a04904884919c845666bb2797333375469a6280521914103b06bc3a6c3b970a78032a6984582179245a8c2a541b46a202502482442488b2b22b9abcbba21d1b31290210a98c8de059cb2301d1b0434ad9546143da5094c55b950cc3c4b012212425194d9708914cce1255dd98440c84619de1c0aac0c0e249c6b25ae916608aac55ab12d722529166848359922246623248558921103a1a74350ccbb980697925108a9b84a67c762c516b43ca7816429a01442484a64445788797333356226b811155042126541a074094383ab82103c0579b6ca62c8cb975a76ab9853a01111121bb52aaac9bc4c8a0118d8a0bb4e230412821428528623b449d9dd3545bd48c39b2c80889446c666e4f2a08428422ac2b3580c86149660a6110d2e5451732eb16d30c700221a435913c331b3acac55888aad0310da19ccd1003a3633e1208085a93cc5d5464893e29dd2c53a2d10925210009208008452492492555346622247364443c597982860521763189b00c54a6c42980a0819c14367ab97ab82a79b35ab1c34a4196615d10888cced1961dd84c80118c04e89f2cc5d0906609c6a6b2da142d66032b25ab215165822235b4477858866653542064149117ac0760282b62098b7a308b35a9c13549ac63ba92c85396191618c8898ccd5111998a1141c85d44466e82e80e610c9a0028b14f1ea61b1d6de52ce16ea51a684854336654a337b56244971950321927162b80ac03a3bb64900c98c84217a5495c7a8ca7b681549c11e528e08928ccd5995dc88580c86c52155aa722c00d809da5c0ae69145e186adf2252af206916684a8ef6c44b4c6666ab14e56c2a8124282f48792114e700a050d95606250d2ed78825296ad43390a73c08891453d80053b0cc922c9d9ba9c349222880940209084a543db145a9d3433cab85384608aab2d076f466e6a8cc5108e22c0a42e8502592010a66d960d477021952a8f054e937874f356d28d4024454769998b22225688853657a704315634102b489420792980c9b0acb376a6851bcca5bac761378a004444c9a280000eaa24cc89069cd5dd95506d18406f0328ec10a3095e6a594e18a62a61c824848888b8b10a46aab2c44c6cee263408435262eed8f3881189704e10174c2b31758530c75796c27246b440888dbcb500004bd4e1211add24bc1231959ab080dc082a0289d24491bb3614cb41d63c3849091510da221f18ccd61665e285d940c85491c66880210f1af22682812c6cd5a49ef216a6e858b1ed1a80222245578656649baa11450231436798ac20082626c30b168a451739bb97541b9a4387a859224100104a48e4e1d15995c895d8da65591105462c0c84e044ac2aacc250c1a52f090415f22a5b226aeadc95a31e95298000017b479a22289a5bc11143560a38533426217602b102ba1618647598a9b587478979345a549a0cccd995d309656991c6505eec0c8454a090232e8d418e9582e6c1a705e29a632ae5caa251d52600000897438a2221a5711133760ab95834451376020966291b1673a85279ba145c489a3c85249612201184a49246666d98516ce8eecb450cb288a220642e52280b9206f1879408f6922114cb7258f17537516cb430a94432a9ba1911ba1aaa3312382909a08c084ddc28352c933835d43d1cb5c13d64c1cd23cda3c806aab6f24888690ced4c902e2064264224b41334a08f812f768a20f6d4716c6f16958d14528b2c2333354227a74968878545110321a461299b3803970ab2050751669584caba74967ac8b624594111160894ce1d95ce01085184ca46424152ae12c81e0ec0615ce9a6e5a9d629b14e1033335a2968a6647a875554746032182142170b193635009a5c6850b74982b79cc8aba74b69549813d9baa2c24921ac53335d088a4281909a94b8854d03abb65c3086103164c21d5dce11ba565cc2a4e08888a4cf066732cea2a2c0843250246e7490086d79640b40b2d6b2314f8f314d14d6a71822aaccc11239b49abbdd34a42819098a4133045e283ca013d5abdc6341b8a958d61d365648a2cc1208008a1001a45205409612903404b03084b11b8422436437733355cb62442610591618b7950a283025a0b178740a9381c61b9a6ca7c642589b239e018425849111bdc2ca0889d4a94221830c001bac86535b108be132a3a90320bda4c29d5cbd451ce2194a08af66ca444866ed12f4aa8c064342e823318520618c0d15640d076f4930768b55304eb78a9282866bc22594272634456b75a103417165370aa89622b08240a24ba576819189b3c79c319586b961569c8910d1ea5155200c8485cc585801ad4d7220a41d160e29dad2ca66da8dea55218995683334844477566a378650231751211b00ba944674360997a68c2b545832aba8b729588696242001142006c8a49205809505409505109506801b06101b524ee4c6aa7288cd4eea9246740c82c436b18166ed40f8a410e870230497952d1375832752b784b3403080d8965737574423348564775a460321312411ab0a803c39b96a8479095826ac8ab5bc875b6c2549419588c9491cccd192d556645c0e0659f086ade018d4c182a4116e6e8905f225ae96ea2091d0a58338a8b9248266334447577a1203417211566c090365738b47090aba8529ca7b498c585a92126981205109506801b06101b326ae72444c891096eead94c064262942e17340b0d1764ec0481312694a2d45877338e2b48b2403080d891114928600098a46432508c83629170a725100535214b75239846a3b987b493ba64188088a8d6a51114e2dc5c5408c68d05a1b2098090900162502d5e69470d9e9a5eade255e283a87b75572377862225966654032138194106c0b975b6852606cb019783a45293aa41b4a89549820502484a52080092040090880a50840a50880a70840a6c524903402903102903082902a02902882903402983102983082982a029828829d1464433335276775556aa903216142093ca345403a15098a405a8671bc68b7972b8c67219a85798018814818414815014814414818814c18414c15014c14414e0999b2a2bb132c2a3318190b8a2084dd559ac02b2d90403c953cc940bd13ce2431a54db2c700c20a60a80a60a20a6644444e2255100000e6596b10829e98e1ec0ada04006244a110495659ce9f295ace925b0ed5d5260054053051053222222a6950ee0000b8e8f7666594c9530d6546b02057222046f640d52ea8c7890b30ec8b9126033424555b6b4733333658422291116c705217468128a00b5393b4b92100ba9457ca4c78ca8967396a8c3aa2014414c4aa22342c11999a2bbcab0210a89438bd504c2181da983b1c84b10a50cb5945d64943b33c7095556ccdd9e111119e26adcc4da41085a488711401d5114f21ecc00d869a2e461e6adca861a4ab0e28046653788743335596845103211522419a7b80630835b80708a7b946a47a19ba2c9c25654902408012108149120050ca49112d99a8d488ce8e170a65f05d662010846d96a4011b10ddaece5c0980e5c862b1e44a16872f21169ce9866625232484544767b33915106319ba218a78078644bc40b98309157ba3495c392a2a16575296111116a498cccd5d9da14466410859d4861e272c10cc10c804ea6ee5d9698aa169a26ed5c62658444456929ac73359828b1159770321756231c064ba43c80098147b0b3c65aa798a698b2ba5c489a112006c4a9040041292495a2a331911b9999baaaccc935b382909408a45604e01db2814b44a503e45d253944dad0e1db8d331d0088d2ec6aace66a88e452f220842f0c42b041580876e94a5001863374a677154d72d23174a7282acd331112199a3ba2a9438190a40b08d9c00329cb3d12c0052e3a5d4ca1545cb23c49dabc908888ed6a4c6666b0d170ee2206424b2e35300f008687280cf4820384b44acf77524d156b2ad2c22aac34cbb9999ad3322238b0190cc1120dd05d029b9aa8343a080c3a5d4354e5e13d9435324b0cccce64450666a8b6eb14882260c42f50b3788c112c6c14056992418e9502352eb96f6a273087343a2235a92c1a99a2a4bd4440883108a993ccd5804a1e1c52cc0055db23d0b428db9355e1339a4c08d5552188a6d8e11dea109991e96700c84e4469b2ae714021c0a99416b2124ef2dcd1e06d8ac6615280333354a2a444458971115503215a67628cb3803417a4a71006526b9584a9189729c6b948e124a42001240801212014a10814a12014e10814d8a492068052062052061052058052051052068053062053061053058053051053a2c88c666ae4b2aaaa68cc80643032e158178872e68990211614573502f9655944f316b2f744a93003102903082902c02902882903102983082982c029828829c13333444115545569762410068b027128935354851325c7261ab496a09a87bc996ab78738e018414c16014c14414cca999cbb552332221aa991928410bab08c04d851a5a3aa504a53810c9ae3de45d313c310c5ca9cc00b00a60a20a6459556d0c8e1d0d116216568441084c9c5825ee815246e228072a432a159c8d18f18f1ea5ca2d5a684908ed6cb2446666aa96d0954f320642a28f07559608606ca20d5980b24aed712351658f248e3128d40028829895545667426333756546408216721310380bc53a467379024a41928bab9828519aba79598e15a2233312959999a2c23b24bca88190a940b9ccdb02181b45904e05443da2d0e3952d2e0cbc3652350088a8d0cec666cea4503420a422f246804973087752106557414ad02f730ae2d52aed7869204810024210292240029949247465b5996863333c6c25827aa150321214913009cb4335cb9510c40a68257bab787268bc6a948745a2225595088a1111cdd4d59d810859c4c45c026f252d9e0942aac2a18de6caa294da6ce1254e48444966298863335424746565032172893103ab8a43065c70b870a15962bbc175a87945ba14596111115489d8ce0d9969705c5810844e0a24292e410d0d8c81e32c25d45aa5eaef2606ac959965884446622253333854a69ba96503215812173b027043368c24b00c6c5987a7b59b9715aa698469811200344a9080041292488886cc73664c666aaaceec50b6f2084236514e16818870cb92f00a142526cf759522f90a31539646b482aaa4993b31bba32c292b21a0510909c20d64d042b85b5863304bba411e4d8d14549aa43d9acb08aaa6c74708666b0cc448e8c0a43224e82400f16a757174c12540306a8f36d63392f0f4d0c72c0888b2a24daab5251b1d393a480c114539901884e0a8b3da1b85c834d65c641a3b12c522cb22cc0a888a6ecca6e668c4530222c8064254a30f9361508620c0c43450136b4c8f878f36b395370a93025774111333548a695cc72a25648a0132a2536b0901b78c1973c20b70a86974ca4c281a94568b9549e14d590ddda91114ce6aa501485485a08421dc151a571ce8282cee5230a61f186da308d23090200484205284205344809342903102903082902c02902882903102983082982c02982882982c04a02884a51444433331757955567a82a106089089bcc2454b322435536c1a9768610771a89678a091349201442504ac22b31ccb999b52a2c5bb35819089229085e05d29cc1d4c383c8363cc10bc52a5895b25622cb0d2b266844c8968acd304a6220842276aee14610f29726c53811410c42b38f51496b83706ccb2c48400228400522400524400521484600284440281a002c18402c1600281440281a002818402816024814424a8a2221999b0b0c3332cab91882843cc4919923031a952a52590db6453ca884bdd40bcd84324900a20140a20a60a21246525116159dccdcd199489410845618c42f02990dcd59a440e021caad6532aade1ca26ad6640565544a89833b76862421a170621145733b30a40535b4694a0059a98217bc68c179ba278c87961281809281409222a1082484a8820921294810490952100092080092040086520540920510922348938ccf0e58a6666af48493302a2d70064242d166d780866c00e832e1368a5956d18ae35304af4b537908b5c028849094c888af10f2e6666ac44d70222aa08424ca834098128707570420640af36d94d8f1972eb4ed5730a740222253c3b1999b94132a88819092d340a9d584219ca3582a048c3954d8e2bb96353cdc34a490a88ecd111787066ae4e8d0a2d54e12424a683401538866cb708c086c0378a4ef9172585237536f8ad4448200248100211481502481442488a3383957b62aa244463639787716504215184240b0a34856a65703a0cbc6b9c97b15b839ac2a179863a20000888445961b31d9c6ecd169a25164dc04c0a0a484ec0184e6a09d611aa519e9612eac64005109212a67128cc4ae8ecb6a7222370a0842a4e643614186cc912c6206e16b359158892f591971452ed301999abcbc942224b34388ab330190ba9228b5d049a401a480e5a3b13dd0c4d2e4b945d55ac534c09249466eed33314a90f744e52aaae2c31006424826d61812712f7920b0f12215848d6b46c985834d5788a8b501999c22ab11242aa34aa38b0cb0190ba1093d05cd1c061e283cd94845bb560cd5c655a28db422cd10ccc264f242666f50ce222888064890b24b742a0c6076ce0394128e4b14d22f516b34930f62d302445696887a33354a197967562522703127198613c904306548072c098ba6b4ab82c79a3ccb541a54a0199aa215e0cd08a1111215c0c8608594c525e80f2ad949029c26b26ec9167204de5ee9163866374cc811473a649876a22575b89603127412150bbc60c7a6c52001859394a7bc832a95bb9348a45a2148200248100248104919481502481442488a412812412212445de955609911990e90d52c8880c85205842e271da542a2c1f1096e5d68f2ae258d27098e065d5e680910921312ace4c48e8c666aab2ce064304826366416154a724ae009718f12d5162c9134ed28348b2022911199ca4cbc3b2229b8118c8aa0b3385104a93c1a54bcd85132da1c0d52c5b3c650a34800a21242488a0d24d0ccdad9d5e6946140905058a9c1ca248c62ee9c315821262e1531a71e94dae468d65838a082227127607111aa0033491c368955b495ba22644210301a4736865b30ca879b5986770961112dcb6663bbc24359cc4d2323b288118918a0ac56013d014e05383ce09dad1dc4ab25cc2d231da2d0110ead4a66a508c8ee92e2c2b0c04622a648641350a0f51416386e1336d5831693796858eca92c252100092080084524c8a974cf2c66444cd4668b291022220462d4b325811604b6d8e70166a308d6f5908f593184328b56ee94c42ad1ca111199cb2ba2240bb01a0c2b390b5d1029a98603d8124c5cac508d464be35a3dd33ccb088b6af2c66c4508aa8d510342804622864ee5992084c1012b02a61774c2f351736794af92d48b343333bc19a291145aabc9c4bd20128ab0988958623153b31a82401dda53c4a6454acd95524b9bcc12080082528886642257773397a86264b95975032124131539070386ac28a00729bb64aba459ccb7946bc51459e33326910a220dd9c5245ce041915c68d48adb08282acd0263225c6d691e18de6c98d450624000081629a822c0b911133350933672844b4a502650a25132a1367899864ab1b747869188e2292651550d8dc9ab221e9a5ed5de14808c590c455f2428825ac219f0c2e2892325b086cf292a6c55169049290800490400422924ccc8eeaaa444f8670cf6c90cf092a06430e26216b560c6f24b701440b990835327189725594c97228b48425219114a33339a22290c8190c0ad2bb665982b038124c54835bac0e0a55c95463dc8b234908c89570eea666704d30aaa2220642e48c33396012867940eace821173458550cb70cf8550a8b302223bb4bd1c111219a2a08ac3281188bc13095bb4821048498d5d03632c5c9add455e3a6429a2cd0444486b069154b6ecf32888ce0462702ae2ce8016554552e81612e270d750978caa62d0b38a9304820020949000022c5bd23888ba954499991130d1c2c8ca0e33380962c01b6341054e5d23ad9d9423da2d4814e0a6ab2c4ef0688aeacce2220842e70824681956a990a5612ec2152d772a6d5750f13846b1c0888cdb41d1995cbd80021428d01c239302152b09c8d2b81b9aa5c14dbc4b23cd5924344c8022228ea6d0aed29124448a026486cac6f722102e1726054514952ece92a56a95990d6af1c2224aa9b1bc42c115ddba2d0ab0e4a10118b1bc098505e242b41dd054605e152cbdb54e4bb490be222d2120800902806c455649912e2228891a60d5d5dc52ad808c44d9e59eaf214811501eb2142ce728c9c72722c64f1ad1168090800481802b22933ad29128a2a24b340c51135499a0391d49b98c5d84025301456309182cd35e264c62b8abc8a5a0cf0955a8ddce51121ad5e46461808c4c5098942e81d53221ec42d1c24da32a308e6a89ad651640111929300082873322509c9617a8b4b04b5106357a3c5126984baa64972876312820a09cd115999a8d5650e1c409065c6054c32c2899ea9141a1a4515ecea50aeca26a1ecd63881409212924948200248100211492444b666575ac353358762497919ab08218531239bcc0434600569b09638a7c1258ca97218ac7ba4154a4044461aa6240000da9cdccc89468a192d0b0ef15c42504160c14b1e61aa0d9eced265d1ae982584444862785333359287a55760b21826711bc4b0a4330c9a85306496822859a7a7916c5ab9539619dc520ccc555525a25dc88905418caa11e482cc225d721acf0816c186a066adaa71045d2d710668222209ba5011118b375c0005641a6a895733c04472121b8b2044c68a9360857a59736a7985909824080104a2221ac4c8bd19bd32dbb51144dc63018918b390e04ada1ca804a923a065e351c15bb4655d3cc0aa2d1093b2bc409d520cb4e2c4198893125d039934a92b858243ccc66540821851dd3148b3de2b20a12de0a50022230ec534444d52c0006e9140d2a6f0a996ae2410985403628cb3734c760ace66f12431c08892d6431115ab4d480021a40339505429a9cda4389613b98823d20544b5b0e62cda49ac320cc0a4080104a22bcab32c149b39a4422a3bbb4dbd01909d90e0dd50424b060343d9285195d45bc961d48aa3460a2d1146ceed32288ea6a832a45116244068462b0c3179520f4e6f2c40816557891394a774cb122ead30290400412e675084534b110cc94ee4aad3968ea0642482635799367120d04e16c18ef48ab4539706393628ca8b443325c48005cc53b221d111b88a32c60c1498c963d8b4012a8210a81a54dbd8561bc34d231b984c094810020949222a319114c999b42ba293088c30190c3b4a8e0558621b44938848424655b95d5aa4d61abe55a2ce02222d31700000d2f4e6644a349668e9245862ac20b6c0a77441451270ed0f930e8d52051c11112323baa2ab9dd508a30118a1acc0c2d16041283bb58b84ad9bd4325b245649cb0cb4702222c6d4e88a8b2f86450cc026568aeb048030f22980178491407752e6d272b74ead152d202aaa1a3453a19b2cada888d43bc01909b1510a4865ba9980548bbd8633e2645494dc2134dc2a4c09544b10e66450c8668b0af32c820462482ed0216f4d4581706127935368acb6e52d4b196e28b302666839555223c3b46226864445b74cb70321371b18b4700963959024728a0ca78a3c549a91b86b1ac45a62210dd992a8cda59d6119e51461c0c84c494907002ea0cf2da24290226add66f0972ac95c6552604924948400248100211492224aaac3b161999b43a924ba8b5d819093488d98556219ab6420584da3163ad55c64b90c563cd3422d208894cd1532c666a856e8caca0642e52702615930860d28e192e142a4d164a2eb70f48b162c92c222242b9332999b3c9542b2b8190a8d1c89ca58421d63584b303a0bd2c5c60dc2bd495449324b0c8cc8a51246666d6888ae33500c4252a22e18e0b0c66ad868156b5052f7895734e4371519287304810020933b3554aa2c2a45666755881717940621734192680093a356ca3800b7a96bc78cb1b94c725149845a01264a48831531393b5687aa22255970412c76494790084c285b082aca503196cbb37c5ab931b678539e04444cdef1c88ae2a4000e50680e99419a5051c484ed48c1210e9e5a2e961ed4a55e68a2387aa73b145333567471558222460312746aa868009a3c35b0a529b20749879b8c691b18645459614810020933788566597658979272aa9447510321321451b00cb38689862a09a0cc3b8246aa45cb97b41c6459e0cc4884001052620ed9df2528d4829219e8859728d30a242e151d6e0c59c2e6591c4a5a8cc650521000825442bda492b2219aac3b3143addd0819093a1c898054c1b5adcb0531582e2538d5b394e424648d22cf0444886b06a672494f08f2c05028e34a22e016c466997340cd12c6b699538ea5790d4f271c2ac999bc3933a3cd1235244aab019093b0a09e061a859c8395292c0234dd3dc45a65c4d0b2a4b0c8894a44aea6a66cd110e4ce2c33938c0842f26902168150870d651807618b38d4f52af956ea437346b4c24a4080104a4447666b727338375424a4aab53106212198859ab00643a6702a33ac0269b5c1b7b589c745189349e0888910e1955561ad0c451808c4de445e65480209691c3056e918e62a1ee0e69add1a11a383633577a2447453657691714860321957a8620b0a834153ab904a0998c2c96b8bc42518cb54961dd20da5288cd62959d15222ae40c84ed45886c3099cd0c25c2c921ea6f32e615aa196a705525864465589a238336ba45451a1780621a734921c00c7943599a503508b7ca768a82bc241b7c3596265115559cde8dce19ac909a062649681484691d8c2302d50d15b2c04d0420969b2a32ee5f1ca26adce90 []
private def s7 : State := ⟨[6146,1537,385,97,31],(readVec13 [0x9044812221108882424211108482841220890308144091820c086022841410a04488242120889044422110a084842220c1050824,0x1480a20508282128092048824211808a04482220a8052028814209804a024812206803201880c205802a01480a2a085022809210,0x2881420a085022481220908482228112088844221810a08484221880c20608302]),(selectMasks 0x1eff7ffbfffdfe1f8c00 initialPairs)⟩
private def t7 := readTree 63 0x242400042205b41409241400041205b5302800089000a88800ac08000a08008a04008a0800089000c88400c8880008900008840008880988840b6828131e6810002410012408012410001420015410016110002120002108001048015060015050016090001220015210017ca40a4028241480181440181900001a000018800018400015000016000014800014400019013018816c150248144248148017c8888020a20000a40000a10000a080008900288c00288a00288880289200003400303100303080308a00002c00379244000248000242000241000148004144004142004141004224000124004122004121004214000114004112004f301442484a05100a06400d06401b05100006404c5290288030520261140a2016228098451999a2ab1332142ccbc33aa019090c81d589c81ac44b60562d030e22d5bcd415e323aa3945c3a48da35202220362448423c62002c61002c60402c26002c25002c4840104600104500104440106101304502ac48406c46006c45006fca220118889cba2c02339040240c9cb02b194d2bc142dcd33ab539b932a5d3c022202e13002e0c80160a201684cccd1115c9d599d58108484a012290e41d0e4dc2e8ed82e958661c66a15994a9f26d60695a500510061288c666444eecb4eb08b48a40642a221061188ed2712e56148e41834b36d08cb396f72c78c9751375400288030943573843a43896b544577220921361960a8056ac74b2a70cb027684391ca193cab8554288bc96145a001440004a6664797297553333b682a996554103217413bc0986303c5b60a58a590427b1a8c2ca47b1987a29648c254aa01440284a5558766a9a3763644426103211154230580579c4a7964bb802cb93a81767c832b9c8a6972c549801440184a43c1c4ab3b1aa10328b21189550492384bdbd828ba940cb5d1e22b4a9dc41d0a59a44081880141a001419001419013018816d4a414400a1440284508a02608902d9146666888acaa4ceeb74cacf0406424320681074e68c96b1218b409184e33574ecb963232f9745112d8ad4c08905588900288c00288a002a128404c28205b4820adc008ac18800b18400b18200b09800b09400b09200b11800411400411200418404c18205bf3018802c4a1a229b913929c2bb24a8310a894005cb23dd4b0a11d024d018ad464bb39ae25c51b8c6365c3c4d06a86b06a8444ccc888f14a6a36406e0ce25374d43085234c084a3147780f360a6f318ed397493188b4408900288c00288a00288c00508a00508900508a02608902da2105549188004184004182004148004144004142004128004124004122004118004114004112004122005128005124005f31209400512c8ccea490f326667144cf14aa8a0642282741930c6c6134196b6d2a092f15642f6b438c50568f90f72a950199aaa44339229391c943a8db012000e50c49a61adb54189abc48513c232313ce2dcb565e2cba4d14aac8444c66e768aed6e1363040e069785302a72a3028540a46290d74eb2170ec934c0f92d794738003 []
private def s6 : State := ⟨[1537,385,97,31],(readVec13 [0x81840a20490226083021808c025082821408a0248824212089024482221108882428212108884241820a1048822c086023009802,0x9804a024812206803201880c205802a01480a2a0850228094029084822409202888442220910284842221090828284122089042,0x2481220908482228112088844221810a08484221880c206083021480a20508282128092048824211808a04482220a80520288142,0x2881420a08502]),(selectMasks 0x3eff7ffbfffdfe7f8c00 initialPairs)⟩
private def t6 := readTree 3 0x805803 []
private def s5 : State := ⟨[2184,2116,2082,6145,1537,385,97,31],(readVec13 [0xa4050826012809203401840b00525042811404a0148424112049014442211104881424210908282841220850308144091820a10,0x1440a105042811240908482228112088443021410906203081820c08520284141094049024211808a0448150]),(selectMasks 0x1efb5f7bfeed7a5f0000 initialPairs)⟩
private def t5 := readTree 621 0x1284002094940c00140a001409001195082004252881002129290100212948400248200250080148080221481600081480088a488e8cd2b10b566666f0a4cc552334206436e8206810c866d990d20d720934a42f70a578f44f0b5838b7355404900109758449333a573466a555291042167216c0bc0a83546835903b0898a27b1c4287a59b7119a4c69829552dd99d24cce2188895c5240c8521458c2701d4d6e218902c829e52eb056a5e2f0b28c5d25aa70848047841045052002328ac8d04512c6666eb2cd08eee0642e4a821641148746e84ce0ae80d15379730a352d439630b375382508209308207a45191169d8d58ccd598a649c4441085a15070901e50e4182246cee82b14ae1e559e2b2e628aad5ce7082404b84104a84104984103d426670a4c884ac46a8ea0682430c42156032651794c8ec9218b2f56e4b7308f4d2a70f71404c00104a00141402442081ea1533355454222233637024139186792a57b322a080b9b870c45369a154916a478a16488a241001280400a404010ca40b00040a400445223a1ad1949c4199a32dca088b305109933930404a1c5e24d883c030d1c4bad94d2e0e23ade53ab4500ce4b2466508aae6c8c22214826eb04741612cad2f06820b002994af368cf24371525507720424023c2082282900119000088b5453222cc848b33310a62764761c05802083a71324391529b65879a9a547bb9a6549413a3b49c88c919b53dc2aa8a201928b9312d5a0439b8540bae5e051c8da3496254340ca1cb45cb013000412800505009108207a84d8cd15949110cc1084d8949c5c256cd0122e9c24804561a6c58de2aa1a62569f8a010029010042292058002052002228896b8a4d0466746cc8f0f23323100842eca24138c0870ac6c134a7701704e3394eb78394f739496f148424023c2082282900119447458a6865333a6594111032147232939b9a431077a0148b40b8256c68ba6587a1a865b9920cccd609de65156d8a5d1851aa80c858a12072c268d5c0d5e42826a071ad149e9b14931d21872e6847588a9a697b222445568533767c40213413561282ac0982b04870b53c7a9b68a419c617a4a9b53ca01249246666b4f2578508896d2b8acccc2220642a8f048c012682e7810c950e20e4b5173924af5774cb93752348199c523a2912222bb4c2ab088190abb418cd8051a3659052a140844a93b5365bce52cbda44dcb088890a4c46b746ccaaf322e3100842ed5707388ca8090d60b3473007256358e2c54f84b8636f93400004bd31461110dcc0888999a2d1e4baab0a3240113a01589be01c1abcd5b53cc348ac55b644c02223386c50c467750f2000488ea341356480e82b02639784a0e6ae8d87452914d2f1654d36c733449ab5bbc342243c8dabb331112123018920a9988306522dd638314c610543a4dde0cd2c1bdcd22e450092a2d610b8b111242323ac44199d18109a54a8c8603a935c2b841c34983b0a4d5e5d33de523a934e4f048332d4e4e90ab30666c8804a76a24d0215522e72134a080f368ed6502d744b08c7718f1c19b4d2ac22ab33c520c20dc0190a151993dcd39a8d062b85a854b8cb261458cb3215bb24480a1e62e1860c5d2a69aaeec8855554810d618c4ca898251ec00709702d491e2872e6521d8e719f291e8011137c62b823344679000248951a0c37284691581317532a09057496c4238bb8976ab9a6cb94148080109520800940200520200865205800205200222904a00104900111777449a623832647685337260431851a95009b7a1487a380a3b0c6c72514625982b6c5962419b9a02480084ba3422ca292a999911220190a30a8c5e0401ad41b49504823bacb451d3de3b5c942548bc706eccc888aacaf064c4ed100682c2a424529740aad0e81030b2070f53726d97475936e739524424023c20822829001199764a11150416990005a223982a487523b730710494102318a36cb7894a6520cb56ba86c5921ee099554dc889dd18eda46a04090551cda52a6300819e942730ed6710a045daae22d4ee4e28660a0100290100422955d11e488e0e5222159caed994c4128615e48c1a8d4192309a024ed8725ed6ab062ae47085f10ea78792824335b8575463117760231785462106b098b8aa39109c0415374ab7863acb425a968e1441023099aab7719162284995567cc311236804538564720c12a0179b15c29271034ab8669b8a3354b8c86c3a01a15d6e10d2d99d28e26955452008c518c854ab01ac1d9ac285c296624b1d2311e4672a20af25852020042548400250080148080219481600081480088a3acbb442a53999aa213bae332a40190a10989dc8601c32643d005645dbcab51095a493d5e356448dd1108208a0a40044615190dcdd488995114cda408c6d84844802720b2628d2422cc2569ed9eae516dda9d16ae2484553a4976673359226584678603214217142c0a853c09a720bb6899b35718c9c5a68ba8b4ca698280400a4040108a3123122a999bd4cb1a24d4bbb8a8118bb0c094d0642d0482b5be1a00aa4e45bde55b63ac214559cf0a1e0888d991559ea2a526d6d1d5058c08c50c5c56c32a080a1d82f216c0724e9ad53262aa4ddb2b252886b5a78b332a4748466198816590231413253295c0aca7ac096736809b72651a498bc4b9b785961252100092080092040086524927957c822273334a39955566219104213a6160b70c5ab69a25809360549731ab88a497b148bc28b43a00462099c92a495459c649816ce1925603128071e16e6280500f0ae4e99c96dce89dac850e403632534476a5989222438805413861718067290a590428b27301534a6cbb6c5794287abc19221d26499554e4dd65511ed9980c850a0c44c0195cda6f1a8295181ee8a260a6af0add28716125848a09595d11a951d258ccc5840a45160acce880c9601c1ef1d0c29ad6872606721ad591c67225082404212687672c8b2b088440ac2462f042ea1605481152973054346af30cb86c68d36f4f044208224208219139557969a5a9a86c032495248111b0363565757804028218acb46321b677c93ab822119dc88958d0d5a619c9511a80c85204c44e429c0f1eeca142572a9a26dda9d32e2d650b1a6a604583647725733558226a46758a03214851140ab09837c5c720a926bab3c798189a6bc2b9a64b99a24100124080108999bbcd932224b41d3aaac8bb2a0c0190a10b412e05825b985be2522b84c56288954c5e55b44ce5350120400826e0d9dda24911ea22114ad21e65285540c85184c594272e81e2e542a10244e9b1e50a95f08edb170eca904888b1dd510d999d0a6251d605ed592008c514c69602a4981cb1242e582e1e32c694ee4f22a9272f1868884bb35875a8977c54965874a660132432123196c01cb90576a9a0b6a8924c534ab2c4576c78961e626d0c89ea0928045c8d111401a314a44e0c1b0059ecb0ec9988502d6a5e10eae56569f005660510200425290100212a41001280400a404010ca05200212951119d69d6208889558f1ddc6865808c60e450b2401d0ad6c106321e42ce31a964daacdaaf059ee27290677596842a3338a7547b6540321452611b30cab735ac890b9064927ca82ab95c3c876928c19421081021040f5220100cdab11199baa2243a92c90888218ab3c30c06554b22001a8cdb98154dc64a93b514de213c5d4a140200520200844e4cd995691dd95d1c9e15911856240c8508704e02aacc192549001e06dee5b10a6e8b2e2a6e9f162802222547aa938676b8497b5554149a65023146181360c0a2642ba056c854037ab899b714375b9cac879a4014800a08410280400a40401240400a0840598955bc1cc333c334c9daa223a4a8118a18928866385b24b4da05b02d514398ad641b955e142e0d4d104808305008120800920400904807f05007cc52111558a084b0003b5ab5493327c960326483921710536073117920b8569a9285a4abc486cb249821081084d4131a22c34bb9aab20118a98c210ce5120493c22b85a84cdb51b9be3345ad2340cc30d2f42228ad092000ea665166272d0801964a4348c2064574348ecb2f3148aaf8712af1424925210009208009204008652491511da20de5888896559a8ce69c4410c594506c91c2d0a83219c880c60f1d5ae69e6d6b15a632ce32e9033347455866489b277541110351496262903a0736aba5710c8017c45a92bb6498a17c328cb9416511aec888cce1da5295c984422c58e9144dcb2810f01025c0ac6661519f21a56ad9f216a0b26033335b49872222a64759515660241348761a68b703220c075307364ac69b98514a15abc99c8a9812200804a457b44224523337598a611120361276a51a3c00973977281080ac684523b94598c698ba64ba9614200f62200f22080f0c8c40020c10020c08020a400209400209200209080208c00248401e48201e48101e28401048401ec8101ec8201ef90431251412158378024600956770646729583938a64a5a97262241001240801089c8ce61911d5c44165d4ba212aac480b213b098c02854c63c95a06582a2192bb3b1de52390d4ab6550120400825248000151e2de904455e8a60ccc889868c1646507199c04b1600d8da08321ed16a6a72e91d4f2ca127000003798632227a9b3311150a194821842b55602c0b5a37ab15a38679497663749c9c868e088895d0d251115a1d5659808c5145d8c41a84092ca8d943241ace269d22ea31ed4ea1e638488020124444b4e86c8ed10b02228a12624e692630181052b7880254c4af35098c734f6974f8ad71c199cd3c1088dc4bd111100019930d614ab82a01bb18cde50135b50264a9c38ca455c2612a43cb09c889e0cd9511990ae615c554625159c08c50dee4ee728098080e16b102da29ec711469f2622469a9329048399275b77366a95845511685403214213126a009879bc7950708143b264a85cba9b67ac43b9820500e20500de0600824100124080120500ee060085cc293299930cb33553c89112523829a11c3a0bd404c35d31e505013c232cbdae5a48e29d8c90e5cd102407102406f024041210009204009024075024072e51de6114d998889d1d58e0d2054098550484cac329c8130d82dd8e6ae25f1686a17262972f26e26881803881803781402090800490400481803681402b7291915d5a168c88a18cced245a0408c6990654a41ed09db00eadce431b1606a6e2965d328a2f1e268454243372993ba22381705a1246713690c5b506bb32800b89684325175a4927c186c78a205000a0480088a4924940a017482002481002480802214a0500d04a2321ba91143b999c442d4d6388a8190ab248cd210421e044100b5e4a59b3d2b4565ad3db093acd5e51110406b0280684515119e5d60cccd96549d981084c49186c12e690c3228c1a300d4aa0549e6969c5a49d6e6248881035814034228888aaecd26a66ce4aaef20843450622412918860b5876121713054ceecb358d6e394b50d2440a017481002480802195985111b967374465aba5222168804325974a30a1b054c161c028781034c79b9a5b93582676acb39e24040104a81402e12940a01a0973335482229a4449635587a1604213761120b05934a4b82510a803869753c976abc87598ab6c9822080d60500d0880004c33b5999b45c1108525a9a12a89634019c825091c8bb63cbb42cd5b924c5233c4110206b02806844d4cd98a151119560c60188509c5c92682f0d019cc2e50c2a094669969e26ea045e5a2081402e12888eec34aac6a6b2f4444f10c1624e268c2797608d2e080e50a8e536b58319353158b072d5281999cac93b42a5235aac60d8b3645228190b248b95d1e01a1c80328a04b559346523d4d942e3d8e2bc5208cd911096e1d555d8dd24b06ac65aaf00c85062a5eb02c0d610d95280291589e2c64b205f25acae1b269081402e5080332268b08c44ce86cae892ceecac064290263041780b772f448e0e194d146b9536a691385943324265b1b11144199aca2ba3153dce252ab40190a630b8a8652e1834c905441054a2c5e5d34ba3d9ad4c5b8d4092c8c7456ac666aaaccc85935116f0c84064392822f0f34a0606ab4c30a14e48f7396492f94c5197915750281203112948200248080211498836222aa5333595846211197a4032145678170ab0c83c99201aa6709456375bc98452bcc67ab4a0240401049999ac9213323b2b4b5088abdb8190b22c409585d498498140e35283d4a2dbda4c6392e3453cb0a10064248889290da1555a60de8445111408c565d9a11c082096b326c420104ee69e2b1e4ed698d9ed65881403090400450802f3292a864452b11576692d8c26740e42690a32ece0561117652355861286ceb52d896af446a3928281202c12910d29a261c998d95488a25d454de5da0188669044d6d02a1181420b2cb010eae71f1e14eeda8e271ec69881402e50802d22222292666aab770af344e487002c46c84eac0e300372766054b58148b30d2d88f146e509532840a01048200240a01599975921118b8b5870003422233690c3a85741a02164b266102364c1498ab598a743b7a039579420480084a4924925210009204009202008652492a223331112b999ca2aa64213b508490a18bc1c05e021db2a8431d3084d2a3c5e4d5e53944d8dbce551121004d20404d20204ca1004d09004d08404d08204ce4444001a11940d2dc81a91468f08e32c841405e0a4de4a6d95d2a2591696e591ce2e18888026124e2e66aa527432f04c6a92c10a8694c22116116f5270eb892a148a46cf65878ce25654d3972844081309447455283765356427641910521396123a098ba4505c4b70308b8b96172a8b9a17438c76ac9411111da221ccccd69da61545a80c8594a4856f00210e0d12254022ab0ae5e99ec5d5ae5d886b260908029902029901029508029888029882029881029488029848029841029a30888a6ac4a66ea8c0842b06e432144d48607636130f2162a912ecd19514f6e4a2d90c4810024808021133335445116755ab648729247579a0312456281083603534ba1820604c7ab8c9c49b29c8a1cb9a67a024040104a466708aa444eec88d30b6c34eb3076084262cf1580578682a004ae6e615348c370ad9537384d5713940480814a84014c44014c41014c40814a44014c24014c20814c1111162359a233757604a836242430ca6713120a3108a95954726b8568cb98754b98429ab2e64e5c68f1c990c6ed0a2429611e04944af02a42eae40d81ae0f09d151e14da459504ca584923333655228475b469575a1c188a403214961620a8703b853920147a80c74596ab97ac1bc492867b9e0444620dae488826b0000dd2294094dcd52855c48a004901c19299e60da26ae5cdaada723850802988802988202988102948802984802984102972a888a6446a66688c10426cb0e4214ed6874e164d5336032a90cf56b232d0e637904499932214443cd5a213bb32abc81a2cc09a90bb059c5404253a8230e193cdc8d33962cd30de4b08911669e189551046326588ce14104e049a9c4241d14a516826ef0c2f1a094ddee31a9e71aa258508029888029882029881029488029848029841029726c86b0d06aaa8440a42c4828651310e8b2a15040e0e2f669342cd386d6f4d2f845b2a3913cd2aa999a2233e33d4dc23940290c90b18e195d02829d921d50263ce5c3454e324dc3d3c30cd409484002480802114cb2f5244470888a6caef85166c22e08426ad02f890020894604f637341346acf18b593178552c77940440814a44014c24014c20814a15846a22265647b11170038c010954b29b3c37201b621033a1a867594b8697c87a94858a24040104888911000199b4cbb82e54adb3c2050ab215a4c1389c14983909dc3dbcb2d32e4a850e2351dcb0a1005424954444cd258855da12ca1ca916004e98d49d24302546c5f0d9c26c222dd096b2f1a18e6a2992604a4200124080108a4999524e0b114ccd5aa264885c56c0c85590612af0298c269b242c0a5e711c562891e85da32cee1670445762876333595688171b09213541263ab4084380a026a380496751cba8b7c16259b978e205d15989eee907305554cc258d5a1e1082d8832ea61db14280c4e1e6864909d6904854e38488029848029841029324446ce8a6aab24e90c2c0482c86f263781404ab134b120190906c36f546c9136ec557144810020933318714726194366a845515940325912a8b7a08730683cb6a06b59426b8c91c41ca94772599614200a04a888633227b933584965457a48103214217612c0c68393ab265090a1a9b5764c49ba5cb4ab879612200a61200a61040a4ca222991129bc21aab1c0210bc0b1893b05aa051a492c05cd5d2b4c38cbdd433d4b42108400e253aa2b31143d99a1acd3cc2b08ccc55d148210b91a3086134029b5a9508184d2bc35e4e53e5aa38a54de4541202008a1004e45d921159665ccd99124aa1a1df00c8504960c6f30240e18152066941a89f2caf28d710926ade5849290800490100422915565aaaa20cccd6d4a1599851e600c85491e44c2b0254f2de898201e885d526f2d230a69b19c522804880264880252244448708a88934cca774a04628c2b302e04ed048c012d6f580b270f91634a78e29536b184808020956635311144777a468888229a603426b5251b809016770c168b412635a97c93b4a8c94359a29614200904a244416777aa26614897291254506354b32193c9078460c078aba70856b921433a9c8b5c61a5961220099220094891113b1bd22241b8888118d22b48aa844c392496200dd3039b454dd29e3b1bcc5411202008a10046462ee648892998dd155609f2459c0c85c50f169b24141a68095e14a41921c6e2d24f06a1cf11a5890800450801d22888a65264c6ab30d772ed570ee208432a2c742f00808ab0a174f4f01145262d738f0c5387499302488949210e52d9112495558a8469ec7114c20c6cd9e59c0e83092248d442c1d7211aadc5a2f054a6b29e26a05080221244446a6886b10c8f7742ac28f760522912ce26ce01651050974012972a6838f5586aaf4d2ad930481002284010915256238962b3a55222484473aa059723179814a0c05bc5792400871869b3416c8c2364bb1a696242001142006c8a65567b4468488aa2c6457a745103214213793a007c587a84c70950bc83295b12b19894cc3b69601a006d2200808999bbaaba22291528888190b92354289004c1a21b29084304d3ab645dc3ccdb3cd420924454666a72833335c562baa8979ba8792505213147c109906b43465c6033470a2798bb81ab8c51aa7289baa240801142007c8a4a519b313bbb2c4992da9b38c02109d0a64882a6023b1cb02dbd98312c50c1cd165344d93c4b1202008a1003c91003a6551916aca18cccd19591e6686900c8715048624029ed0ce4a2421c2d94a9f1d72dac66f1a29e5890200450801c48801b3244450af30622232f4b26660176c5406f08a818316ec42c574628c17912a74f92134e8a7290b2c24924924a420012410012404010ca48d11165c88958d5d519a22264c64c410867168a0009a116e5b0a282a421c550f1acef05db2dc45ea4ee9088401a888011228a88d12e4a66672a44cf0c0642c2a9026011568771496404920b34cf62af134d22f2ead952444080d4408089182223366845355262323a10541264719958069255060671ba0c4b82a1c7a43c89a978374b92241006642006640406542006621006622006620406522004610406649999a44d43a2323a8210b90b289004c51a1a2e2985b54d2c93b0d4293dbb53458cbc3120800920200844cccdd59089e511e19654607191a80c8591c44af0e40d0c200a86e43295ee521e95a2d6eb2a1d5a67890100412aaaad2e46846666c8f1192cc8e23640a4272f0d360a36a0b28190c314e0f4588d36794357198854f74419c1b33166152ca2bab2d0dd8d254120390b2489c4b9e01a5b00635985b63d128c24aa14c55e43abcd5208d551218dd8ed90ccc89e169e55e8e1410864859c4aa8316c10ee48142271da6b2d0d6a06da25a3105e906080171306e8cc84eab88eb04d6cb294e064290264277520780cb210d4a12252cf74f174499490f72b282466333222485586946a8637c71ba4560521314521a0b2b650379203b830cc8467a199cab79a875894ca418200604ac33b99531219d4a2c4232a408190a38b30904e041e3d5d03c24584d9328a663acdcd29cde4a06aa88865164485272cccb0f2f82b664a808c3274ec20ce16a589370c0b3141186af437449922f9075659502491111d5998a21609a4d48e9d4ae620dc10c59c4946412c31231a981e0a98168ee7321e6c5f2acd646b2905080171200017748528444d12b422266aed581870286a290e046364e20e065730d4ac94b370d38c92b2848080228400b1144766227a9533745846697840321421553103b0b4367a2860960b7a5891bac482c9859a1b9224100114200348bb52cc343a2c1a363b912dba50190a290b1891dc85428043dd014c35e28d2b564a621bcb5a4a0922282b63537c444752888631661b97a56043185719404b9c0246c23860c0a8acb615977539ab825a9a7ba6142005449999c29113a32235aab0cb8aa48190a43390c4d9501a29812bd25285d430ca3d64de3c5b4de4b1208008a1000a462940088a5cc96904469c01cf1a06c0e556d31a62e88198840c4189e6a16ea0e51cd31d315e5090800450801422ccc504aa866f52b2893022a4e0c82a462265200d2c716ea814796158930f6b719544eaf59128412009c12009114944866372239335a54268687b9c578250a21315791b0cb0c4346534602073986abc5a89cbc71aa7289ba812491999a3345c632222aa95cb88b2a3a4510190a1488b381e041a4b2a80d64a85bc132654bd5953c6544bdd3091001c24ddcd198ad559950deac506255018851e064c827280d5da2c1156e022c9c526aa70b0eea272a5890100460800e236aae8c4d14cc866728b892eca06428e304a386f74ad40652194136d14f69786290f372503528484002284007914a8acc646492668f72d10eed420a42d28a374e0156a72d70c1950c06252e9568439390e6b0328244008c240081144459337853746456092148136211b0a9a430973078a207528c665b78b95c465802404011420039220034ca252319192999ba3b2cc5d8c182109b0cbd2c605caa1b202de2d05c130bcb9345e5414be0c4a1210008a1001891000a6611116e8d98888919e5cc5ad51008c5214461cb2801d0a5aa5800d6a4d5e106def26e270d6ae584925210009208008451a11565e9ccdce999894905466201885d5068c2f02f10d15aa42cd24269c8632e09d9732e1e62b278904004124444aaae30308f6caa706ce8042716c6e82c84b2404b9734014c95072f942b19336918cf5242440058900002112423444bb68817169a503a2b68931650c90401b4cb5375473281a9c927683a7728694241001182002c89ab22ba414a22199b2c299a5839098cb310e5cd432401c0509405ad3cb63c91dd2e3d3dce491210008a1001445125ad9d5cd5d4ce090a620441886129d4c40ac0d1518d5024e682a5ca06f29b2e1dae62ea4890400450800b48800a32222288cf328cccb307068a8a0264cf45654b602f02c8e1739340c7908c4946af86a511357242503000502800502400502800c85420801094a2040084a510800d11000d40200510200d09000d20200508200ce51999c22594e162ac4b2523888b33c540190a2b39301851ae233c80a8e5b052a45cd924e5454d8b93e45d5402222c7494f2aab2d2c44466b60284b06e858060c2a2d4f50414a073718af12d496d0f2872f79305008014408034240034808014208032947118e8448acf3326718c8eac8cd0e0642842ae340b7121872500d72142b371876f4cd65948e94b794043399a2dc52d22143adb243c330190a10a98cd360551a6214805ba363d4e1d8d92bcd3acb0c4b140200510200d20200508200c84ccc888444001822d5705c169d961a4c695ecd09a4f0d80a645632c0a5322e9d5f119d4522a12c1aa8084800684200622a8cf1124959ae5e8e211d2e15dde26480c850985461ec0d99028211c19164e6b061cb26e96cb2854ef2901122333002601ab96928bb918374c82ac65097c41372063b75107b346ab988492a56542541896144080109520200508200c452a01002126666aa94f1168898cb2b56d22c336406428502f41870068ac28560f0028cb9324ad58d34f978f75134411118ce36088c9404519980005a9521cba33d062c10a925a9b0b985c48a5cc3d331ca453b604b140200510200c44cccd5ca219ad1a9a60445551c40c86c991e0a41e0c14ea14401a170a926a6df2e924551ade65890100284100622e4eca66a888b350e8f9090a930a04628636c430078f2d1476c0c817351232f95654af98a54293042100309822c6444333598853646581494b5a0231451721750ac206804769c3ba098a79bc186679ba4a32b9c124924aa6b064ed288d2957194222ece9624064284b26f40170a90b8d620a9816c558926e4d510752c3719344088dbd04e199cbdbe1110001c130d102c0a2418b389a84a5931cb013d2d9c3caa5baa4d05464b044474c9506672c108222001976a7560c48ee398b046052ea384a216d48713734ed08d0e81372c223a2bacd08b8943a4341d55e3110149a29930a94582084053c2408563a9d5cce35cbdab234964d110801311001244cccd1488922121e155d44465e80c85651aac81d80e54e881672184212f19e6ad1d672ada2865834264535737799a46557a6689a348202516412371988b0960056acb7561ab89a3479c24bc382c8b9e10990a158d4e22e652871de26d0980946c5189ce7028228e9e4420d1e552f2195ef309a469970e685a26847433868a5c64b115691b67b02719764253cbbc290a04c13a340c8659b1275a89872b938a9c20480084a4924924668768d64592aab0c8f22230eaca2e80643094e56ea7806b2140483980e2d70b3558d049166d5172cf48299bbca633234c3ac9112a34510189238a9c0853c1b1b80229330855c2a4e5bcd2d4a15e545cb098544ce9d1eedcd621a4c884a1a41509a6ad0c600205dce6de242c0b165a0691ab315912acd4a606227944557546637564387a02134915238100b2ac94a4690508b9a6731817bb46ab5288c088890c51650d121e8ccc7199610c09da9c6e595e01890872e80d8286612972d461e4ed6326ea2684235235735255544283669b9aa237704715b18618907a45064a706b8c0a51c7a9b2b239c6c3a1989e111154c889df1519d48ed4c62ad8e4108705a6145aa8131c1809e61c22ee4e8720daf09264edf2a70444a3a222b655849b23637551693204215917681900845ba4729055a70c7318bc36aa3298687cb9c123333564427554b4659c151666852470a21647b8198930c3b0ab40137c68bac2a278a5491bc278699e19cd1154a650d5599e2661da28108544e088c42a41911715a42415ae069ef2b229ee28dca4084200884200722000664442384c088cd88550e13456a266b0f0340e776483432af36c8cb9128c514a19318255518c66284bc1485644129b3a72570c6347a29319ba805cc0068470695782ab1a7b9423b6251439e0d8910462650a6b04e4c99a14115e694adcc541a19100071da442f28dca2d66b209a0e6e383a3547492674b4536c7771b4998751608214a16223cb96c340a0267b6c09b81ca59385a75b84589ca00cf0dd61a1e5114d8ae1d59a86c89f286d80c8610669508246cd010d81eaa031e44aca3295f2e722d5a6984a0900184a492884006888006881006848006841006526666ccd8228ec28ef08aec94c54206a424a93140618638cf236e08162b916544ead1374536b93153c440803424003420803193334446662946575229719383504219751a18703c3664006278280ac395584ba9bca7ba519c96220401a1040188c4a088999bbb33cc4d95932d280995c51218ab538360b81c5a3e284c15b555e24ae4124d2bca109000c24ccd110889951956a9165d06e99420850dda086a42cd8d1708c2c25ea5b056ed5e2462ea5f21a604a1040184b9c9aa93543223435e48a8babb210210d118a89a01059a2c4100bc1d063cdbb4ade5bcd4d345e4d108200c24ccd11949956159e5126c4828851e0c85daa6f0c128c1d060ec1872552c9d6a549a2e62883394777a2475588655a462a0321594128316b9037050785650b7891aa2b4969c6a43b28e0d4cd2508a9d1114e4c45e2532d4d941885161888701c30d2628806eae026d9d721ceb25aad619e67846667688cf74aad8d2884f9504aed24a06248b6e303917206a086c0940992b7058f516d2f5942c5134024400289393347424844456377119940a2135162251ca08034b50673631064598b879c796828ab8c1111155ee044cdad9549c9ce6a949e01048e049da6804250d16e028c6ac218b2e6e55db32628d95e78 []
private def s4 : State := ⟨[2184,2116,2082,6145,1537,385,97,31],(readVec13 [0xa104c025012406803081600a4a085022809402908482240920288844222091028484212105050824410a0610288123041420910,0x2881420a08502248121090445022411088604282120c406103041810a40508282128092048423011408902a0148]),(selectMasks 0x1efb5f7bfeed7a5f0000 initialPairs)⟩
private def t4 := readTree 58 0x801a509000108400108200104200305000304800304800102800502400502800145502000501000d00801480802482000481000c808013940d00000c20000b00000a40000b00040a40040a4006e53bb9992b1232131bb42a23909a05a854488cabd61c3c20cd2580953dac83165c45b4ae311d854c0e84a84a64a6aae68900ec2a8c264d52116a1074083372142acf70474f8c6956e57391143dc132aa9b9113ba31db48d408120aa39b4a544981033d284e61dace21408bb55c35ae5c9c50cc09502000097776665583346a754488868647874023145321309c572965a540c1309bc2b79aba961c2bac14cba8a0125995d489c5052e5559aa0d4dc048dd2a56071ad1e98242da189433210de48f28ec71e2a6ca5879a586827114846455aa83959301638672574c00911a8b82a0a05bc6b4732379c68a2b3145c9620480084a4a10800604800c8a494840024810024808021949dd8d21560a4cce5551119a6a1c40c851c9846f1c15cc0d59502c192a0aa5eea2e6a6e13260986a704448677583735a22876179042172315532c6094340a072699b08b4aa98b185ab6b681758e1555d0888ddcd6198ea0e441c86250c45980ae55c1d549806c110eae625228e269d21aae389020049010042288ac6d04aef76f0e4f333488300642842a6cb2150976c010d28e80373594784472d0a6ae3572c48080209794333574263697888a7a851442032145261158c0b93039608a16b0472ab5ca459b8a794267b98155484a25205aa62c511ceed9dd84150e308c49d9c01494a7284c0125ce172ea5b1e46ae0d229a685acbb15317814367774344225513450892b961362980a687b6a07427b05814cba5cb943ac531a8c9e20a00044a222be4b152a92119b3bb8c534e1a10218ba943309dc0022ada81bd13c05e24c0cd65d4d9cc10bb4f1050006250d08ca148c88a94cce2186ea988d9012069e455641981d09d720c2e62c04a51f29e590f29856f06782245547493a6a7823344b966b83c9b758605314719812ab9052a052039a940c671b75bc73c68ac4b168a612824000129424000420800113c4866234b35573336c749a4651a73a422082165b4115028bc5063920a5b90a78496c83b6c79a87ca79b1aa20840061040008a931343a44999ba9113228e5bb2281c093b0a09d184581e3ca1085b6544e2c3a2d4954a632d4dcd104800225511e0d6698d99648896161dadd90c10854dd0487092a51a02cc82821f21d6daa98ec66e68e5e327066644b5ca32246558489a577a5233869063141389712037c620459b073052b5812a79b48a1c8b4a9ca22219555cd0d518ccc9496de19e4965824872190452ea2ce1014c32e901ee9c9a324d706b269c9d8678 []
private def s3 : State := ⟨[2116,2082,6145,1537,385,97,31],(readVec13 [0x540292821408a02500a421208902480a221108882440a121088842420a0a104882140c20510246083021420a084882421120888,0x24212088a044822110c08504241880c206083021480a20508282128092048423011408902a01480a104c025012406803201840b0,0xa205082821408920488]),(selectMasks 0x1eff5f7bfffd7a5f0000 initialPairs)⟩
private def t3 := readTree 248 0x260400050400450400044800644400044800044404c72941200040a00140900140a000215082004255020004820025008014808024820004240034808014208034220004240004210004208004220266948150130489200008a00108900108a00002c00302900303200003400003080002a00002c00002900002c00102a0010290017975443393752758666654550921513b0093c467b351a806463a02a7c814b875a14c2c92ba8a2798b9e01480084a05205650405905200032a888d4cf24b066668b0ed044f4364072003935968762ca92346c64210b928f44b6d18f56d314500eb4422202a88c02d02900482902a82900348202842082540902a82900049188004184004182004181004142004141004124004121004118004112004842055841055848055844055448055f2086242642933020aef4080ec4700ca9476f0ed52b44b0d2c648b0d42488809288807a0c80986520a404c1288906cc6ea6f4666aaf252c4104268c36096ca8612cb4b208b4125870f62d34e43178f39624f1593c24ba332142b32999ba950490aa1889d5c560304b1b5843c51c8a15abe212cbd96248bac5149155591922e2a84a82a8a818c62d12eb7341951618e40d54e1708ca2526ca293064e846842724482026c1202a222024a2201ea16444559287335346484205214163103b01a43895a328768902c9467baa5728b9a757b69ca92026000825000a0a01211100f50a2a23b3b3a99b1aa121204109b29884c54da1d064e1d80d8534390ad490aa3c4e3c36293c49108400108200045480801420803115210009402005202008652058002052002229209800209400209200232aaca888f72f106670cec49248a0c42a633401698a706c7740b70b2192e43714c48f824cf758f914334404a0010490011149522234549237444999550281431316708ab03524c89607a5b563ba7a462b889ac7615c76a9621041082480088a23db3553a932a999911338490a8c39c1848da28319d102a04563db4c0ab4a5c93d0ddbd44a4b148d072444ae706c8ecaad0e2206a2c91441853614647724a218e0282acf17269139637490cf93538222023a220228290011985646322b763334a56668a79403216284190270ca393c126905c0ba4897517b5c876a1b48b547a9c11101251100f521012d2101210aba22d331ac199dc31112508c0390c0aa484e035219db5990816503dac4e52642bcd893e2d4dbc4e140200520200844cccdd21495999d59322615110455ea500c85085482ae40dda0d965031806e329ee64a2f2ae6a11def186aa8a010029010049010028410064281a000018400016000014800016000814800814813dcc43acbad52a32d2a223331110190a409881405c2b4a5d3204d905529c4be25cb8a9bd5b63c9894d088807a90809690809064e21dd11159d14cc88a19d80e45855448aa80a111ced0821022ed71a6a0e5c58e6ea6d5b2a484a2100144a521000920800920400920809885205404c1281901304a412809825224a3632d42bc9999bad1349440b0190ab209da004219b5654b85846244a90bdd10e2dcb3bce2d895d45307326446a90c4c8ac8ece6604e27223141178b2144b6b2008778d06e53428f0c3794ec950af52c2c9c53239c33231999113aad84909a0a895843d4b051d3906602ddcc3a8a532e4a4435a391d45cd08d06c68ab2ce66a88c4cf08320642a4e2b413619670696ad209814432b591792c42f50c592f5193822224a95d3a9999b5b3c44aa8b30610b1450e1ae04a1a401da2a0431dbcb0e154ab9558ad3dcb3c4d00a080b2a080b0c080aa65115199de628cccd5ee0a5c5a81485d92042d82610cda8dc982cd00aa1472e564a2f069d64a71ea7044404944403d48804b60405442eaee8a4a4ca6888774d46e2220942f06c379012ce84120542e54e0b2c7097874b650d350586b733822200ac810021149246666aee534a889492ceaecccc222064285104c180e682e6340c96902196af1254b17538b8d5736b3944222252c449b19b433bab4088210c29190b8205a1bdccc0559b88354ac14d2b3e52dcc3153dca0e88ca7324507469310caeae220642a842ed5601086e72810b2562178a8f42c7934d0b578c57530222023a22022b0202b994444752323b73695591110821476326608a9401ab725100b45938a7b53879a15938296ba901410165410161810154ca32b1391c13a11634bd5088829891a52a4e403b14863500d8dd43a91a44b59d61bb28cc5cbca088809288807a910096c080a8855111654c95cd9d1210444188525cc86e026c19b2a8a0401ee98950de61662cf16a7195ee4088400988800922902a0260940c809825209404c12902a00482c0048290048320048340048520263133334554264275876603217511280c6b3a3565690ba7019924b57a8c4289a7b9486a4788e01500241480241900241a00250a3b9999312ca1ab8210b8aa10c05543cd9acb051d4030c93245bb12bcdcb0e59ac4200a80120b00120c80120d001285154ccd0909d99641484e0448e01025598e9a41edce81c91462a528ade606a1199e103743263243589475554640751421121893b078b6ca056965a097342abc362b7cba89a698901ccd955091e1520d159a514640c8509c69b24030ee14ed1a41432885a6b22e6c905ea2e69e325844442587333552bb37a121860431c591866a00745854503ab3a90962b1a8721b98cc6729627961410165410161810154ca1aab511433a3b1aac18888490a91b9205e482b454a12880b854531a63dd49bc3658c4d6449088809288807a910096c080a886446255151ad5de284c58c88820c9165b080eec05c5d2904806c28ea616dda314d29a69a272e589080049020045080145040144281480504a481a00501900508ca9cd24913bc333999aaa924a50190a0bb0834059b651d92d053c82e549240dce25c312528c5bc64f00c80282488ab29a04c446d831c8cc16e50920212c1654845d8540e84814ea1da72acdd9e6930da1e6482952325244777a5a4abc33660741a918166706807c39b84334b605428cb912a3529cb5852ac96019005181015c8c02d60889320acc80045111cdb8a44339d91d00824a88118341d2c24b395d22a65395cb2bc90888092910096c080a8649548d1d298ccd514a159a00dc5085866c026d4f0d31082a2ad1e0966d855f2258a2b25ea24890800490400450801b50401b42902a0260941480980a80ac0a40ac0d00360c80360c8098c51c99991491cd61a92cccc88818c521d460326e9898014e468c826f1295e0645d232ae6e149f2e689369a9522243a48425558c110321941176bc6050ab7805bc82510c69483a74a873949a662b79601481581a006d810154c9b21c2aa9bbba1311c1288832898a39205504b3e435ac084da8231945cd4594d1bd8e4e254900d00360c8036910096c080a885d558d0d28cd0e52089504441884e15e040adc14ef2a508432824b1a1e6d6a4d1a1eef25aea50812002129252100092040092020090900a50840a50820a50900a70840a70820a72642009a40809a40409942009941009a12009a10809a10409912009911009a22009a20809a20409922009921009bcac2219c9ab92cb31b22aa8190a0c130453da3061a8bc835853cba90a544d5c0a5ce1d3513cc5cc108404d08204c89004c88804d08405308205290804d2040092020090840a50820a4a1004e88800fa5251199955cad8e8dd56109a84248504e0c226f010e99596040c15249ae9ca9e6d0ae9c729ca26e7084105250802344401d32a1040a522009a4200124040110a508204c89004c88804c651511dd8d62898ccd52488a1c6c1084c59842e825d0e1e720a82600ee4d5b06a972d249e155af29e78908051841051508026504026888026841026448026444026826666aeb50ca8ab0c1642a844837215306a616752f06134e84d82b094ccf4384c2f10c484014c80814a84013282013444014c2081322401322201341344457a786355546042163273120baa945b565a08890a91b7346289c6687187219b8621040a522009a404010c999aa22493b463ab341c888d3ac0210c9328950532181a30498db4d865c3ad3964d4423e43dacd4e089000a8880364524880264840269080049020044292240132220131151094cf2444c86666aaa8cd44e206428313196e00b0746aa4d20117832c8f7958f6295484c2eb3573c4840134810132840132820132155344482936663750621357164062ba0561455a097480b28a7319a279838391a2b8862420145420099410099420142220099120099110099c9999bacc32a222b430210b09120823dd49a0399c503045c294bd44b0d28ac34bd12bc412040a2a1004ca0804ca1009b10404c89004c88804ce4ce1d98909551195d4208544d8c6c22a6cd1180126a8c26a49461d0a6f054a1edf1ae20488026484026902004326666b28a44b4aaad0e90222ef560642b2c8e40f7406b92705820c0e30a953758d16e35128514c938244013242013284011194912009911009889999aaa93b9222235b4ab0ca8190a5c509033bd1a029e3d022044c4930d5b8c5b64d5b8cc62cb0a1004ca100a111004c89004c88804ca54d5650899d0d15981485e4d0c842a259501168981c06209a5cc668edee1aa1eae0850802650804d882026448026444026526668eae4eaaaa90c0642c288643007506b356a4c120d934e82d044d2eb7148f3504421004a4400e24200e22400e22200e290580090520090640090610090a101c06401f09201c05801f06101c88102605201c484026902004901004841009f2aa886666e50ccd0c88aa0842a32432175868c0c68e614c16f704f35973430f5037944f3172425048000252a0400090400490100490400084800684100684400084800084100084404ca22480000d000c0c200c2280000b000c0c80000d00000c20000a80000b0001110023108023102022910022908023e5d910cccdd89d955559198148506094024ed16d4d868c26328269ca052dc9a053266b1e89e62e6084100644804f84100032a1040652200464200124040110a841011448011444011328b686cc70e752666aaacc50e221242628499214e0870cab0c2008d764712f5964eb9579434e51373c48400cc8080ca84008a82008c44008c20808a24008a22008c1333348279244647504217651610a90a93438736a8530a5b92781285b74b692751b9862104065220046404010c9999bab5113da23cb2ba8c0b320190da3409264481a1860158a58352bdc54bcad462ce5d43ab4cd088800a88802845244008a42008c840024820024820262948900228880220c80986525080115040110a404c32e444667090e8cccd8b65460a824330e1930744c07790e0cc16496e4b2356e8b0352a83547372c502027284008a820089955833726294a34664052164315140b89750b360698a7b0a92461787295ac7ca9823a8824200464100454200454100450b332a2293923a99c0210ad98b084549832ba1bd30384e10ada4c55d13c0cac9541e43120809ca10022a08022a1009b108022890022888022e4cccdd1c9e111916141084d8645966ea1cd2d028a400d69a1d466c9d60a46b1a2dea2204880114840115080153248884a64ac4b0ee9747222266ee08c27139440eb208f9377002f5260ac5189576b518c6ca2d967382820062440062420062240062220062950801050401090801090101048801048401088801088101044801044401084801084101090800490100450800cf2aaa68888c6c4eccc670a0a4282463005418ad6c87408f294150cf239765314ef038e6b7312442400342200042400024400524200529124000114002114000058006064000068000054000058000058002054002488011484011a04000904004904000f222220000eced6f764f3900743268465000c37700923150a42c8e724b536cf4a86b38c8cb924003 []
private def s2 : State := ⟨[2082,6145,1537,385,97,31],(readVec13 [0x902480a221108882440a121088842420a0a1048822410a0610288123041810c04508282140891048424111208884422141090844,0x1810a40510284141094049024412108c04502240a8052028814209804a02480d006403101840b00540292821408a02500a421208,0xa20508282140892048824212088a044822211088604282120c40610304]),(selectMasks 0x1eff7f7bfffdfe5f0000 initialPairs)⟩
private def t2 := readTree 501 0x242400042205b22a05000109004508804581000141001140801141000112001910801911000112000110800111013110816f8a504800104404c45284800084200084100084200784205b5310802310402310202291002290802290402340800120800920400920200920800109000d08400d08200d088001e44900001a00181880181840184500001600181480181900001a0000188000184000150000160000148002220047ca428800029000028400028200028800c284052c4910000920000908000904000520010510010508010504010890000490010488010484010850000450010448013cc4240901410002250800d04812104212104412030800c31000c282008250008248008244008242008230008228008224008308033e60c1014c0903091284006282029822061821061184006188006182006128004124004122004121004118004114004112004184019f3210401908808d0a005a1040010c20818420808a24008a22008a2100883201722101842080ca44008a42008c84002482002480802221011a2400af9508209ca10022a08022a04022148068a51999a2233aa9392aa3cb3410510ac0c001e31ad235a2e01995c855b48bc64e3d5c10bd244b14bd58d00c10060c04060c0806044809910809c24200823000822800822400830809890811c90411ca10060a04060a08061e4cccc2485444aa421d0d820d8c05cd68110996a61e29d25949d15a49e151d85080305020305040309080269040269010265080115040115020119231000830400830200829000828800828200825000824400824200823000822800822400829004c28804c28204de6211002a14002a1200299062005068005064005488020482020484020052005484011482011908004904004902004502005508005504005f29284008a82008a8100885100285100a29484a001449001448401444801446001445001449013048816e08c40020c20020c10020c08020a40020a20020a100209400209200209100209080208c00208a002089002091002f9824211ec10040c04040c080404480988440f424200823000822800822400830800a90811c24200a22400a23000be4ccc1448d085d81640de5629c10e065804a515a294618925da129ca8e19d060802060202060402022404c88404e88204e11800411400411200418404c18205b48208d112005118005114005f2666608426285530cce69500ea0272460aa8f3430c56b52ed0248b0d2ecaec08c00d88a00d88900d89202622203bd01027284008a82008a81008c918800418400418100414800414400414200412800412400412100411800411400411200412801b12401b12101bf3044801446001445001642004641004640804542004541004540804648c40020c20020c10020a40020a20020a100209400209200209100208c00208a002089002091002894002892002f9891002290802290402340800120800920200920800109000d08200d08800109000108200091000e91009e90800be44900001a00181840184500001600181480181900001a0000184000150000160000148002220046210046204047cbaa21999ba93ac33332a2a8190a8884d99da3381ae540323054c93d40a664290a4dbc4e51513cc5cf091002290802290402340800120800920400920800109000d08400d08800109000108400090400e908014904015e44900001a00181880184500001600181480181900001a0000188000150000160000148002220046210046208047cbaa219b1dacbad331b222a8190a40c0054e235b9a3590435588293e40d4b8acdd6115cc1b3e13d4cf08500028480b845214008a12008a11008a84002282002282026314944202641202e41082e41102e42202640a02e2120104120264152020b8254840024820024810024808024820262940a805c25209403406405c06105c06404c4282841704a0a404c12908a0260948cccd1119d549c9551e19a48108705c20c258d551aad700d8aa01e9a0726e25ee84b2e93064a5eea28014404c11405c11205c324444cc8aa866e90a046282a61124e04a4ced4b30a74c0334978f16f3914290e3268d5371c0a202608a02e1122227465453334570231541308609a2c27b8750a13860c6a418b97b45891a49a76ba6b58e044817212014611014610414509999a2213332ab22b02109c0904e0559caa45d3381b2b80b93454dcad0bc3c5a6493d2c8c8024809908809d08209c655154888cccdd21da55068c201c858f0856b0ad08c64162c411e62adaad15da25a432691a1e5011805c11405c11205c90405090408c90108ba08064a02051a0404e923100083040083020082900082880082820082500082440082420082300082280082240082500b82420b82440b9e60a202650203b50083089202648084448084388a026500828d008274918800418400418200414800414400414100412800412400412200411800411400411200418404c90408a902089f3241021942015d8101864101364102164042124201924081464101390881350a01350a012a2200d220809a210047c8c40020c20020c10020c08020a40020a080209400209100209080208c00208a002089002484043481043480843799202090a10090a080902300902280902240902280992020a320209c85008684408684808710206910204d102023e46200106100106080106040105200105100104a0010490010488010460010450010448012420122410122408123cc848029428025222440b8a100aa2240b9210053204053208053202052a10052a08053110053104053108053102052910052908023e46200106100106080106040105200105040104a00104900104880104840104600104480104a01706080a4484173cc4220159020049010043292481a0170190170184170c9199b5522222aacb2ba9b2bb08888120ac1104a559c9d058260c22d00c563931db465bccbb45635abe4d308440a10820e484409510406911004d110022c4cccd5598911d95215d940dc50488424eacd0d6631ac2500a9d61a71e86e605d612d89f22a4842204d42804d42804a8880348820268840116248890c4664ee6cb128d34c0ae282442137348a758f86816e1082c4e6b74b9674ac3130d39752c481024480824284024480841c80841480832480827214021a11021a12021c4081a440813440808e9222234345345402514763170269242a7c89b0986a05a39186b5479a115837ca6588422040b92200992200461200b9088095482a040c80840b0401730201709402e09082e09102e08902e48101702a01748081728201744101744401744201779664655220b8a726340319a622594526035107a98751491a78145b838743197a24040a54200a54100a62200a62080a62100a62040a52200a52100461200a50a0096c9b31192aa91a3bab32183209b89444d8533a83582c4bcd008c1e5d2123e5524c1da152c8c8085002e84402e84802e6502a02609481901304a4128098252414809825111121b0888a1ab49dac29bb81650c4a0384594930ca0c03d2b881e232dd4e51aa435bc1d5b4bd64f00c210044809910809d10409d10209c42809890809c308098c08100288098a0810024809908809da51110cc18491484d580e1160280e1c928425c6629948a9da5461ade699edd87665554448223564353a50621413213070a697569b480b2049a9b3712868c4ba1958a7ab879402481fc4b23b452aa91141a1a1a18328a0b90983013d645cda81294d809b244bd34d9a0d3d4ac64d44902280980c20fc0c20fa64ccd55488a1d1225212180c8545e9c18840d594e70980a82f1ea1186e52de2a45a12e6966e4850802650402684802684402684102652acca72888844f2cc7060a4286e4301476c806cc48614e40958af03372af97174b231350f2003083e284008a82008c24008c22008c20808b1333222111165c0b050436a207720485134123461298a7148a6c7b596b50a978386b985a8e10881350a01350a012a2200d220809a21004589222139331299caa2423384b09c091c055ba183e2db0509b053292448e392ce5d4dac3d0ae4a085008684408684808710206910204d102022c49088d0d1cd1d999dd5560a41a87060e62415c9819e88172eb01468d272e24d286e091ecc656260508029504029888029882029884029881029488029484011848029428025a24444ac2222aecd2eeb06515208920782a4d6c58c2a07502716af4128f09794ae130d2f572041082e41102e40c02e2120102150440e825282202990800490200490100442a0881c44a504404c254110398948888c6d0aae746e66ab44d457102840a0e0328356878ca6b236d56a33565810e46ed385900d365530f4828403db0203bd0403c411028d0102729544373829766664550521619310ab270461354806863a02b9a547cc798a25b84a2798b8c24080d64200d64040d54200d14100d21200d61040d5ca2b199c5123d1b3aa0190a288884dc382d41add04b13c85343da92644b3591a4492353c61210023204023202022a10022a08023090023082022e5510cce6095d9991541084c584dac81e9180d560c1e026add6052489ea26d2af289e62e3050807260806150807a50807990207882205190804e42807742204a882035822026888011c24444c8a86d2b08a0462d0e62e172024b5056a12b34e0946ed78d14a91468c228d72f1028403b284030c8103ac8403ac8083aa8401728201741083482a034c11034c11013244008a11012e9222244388559865023183118072c402754a680a9654b7439c5a6b879a936479a51678820880a6408012404010ca822071126666aaa444cc88a92cb94a2f2350806428e30f2060c686b1658e04c1191436938e573548b8d63172d54848083aa84017282017410834c44034c11034c11013244008a11012c933334892265579564032164112770a4b390435280a9a0189c6765892a5764858ba678820880a508808a404010ca82207112666718af2f168a88cd75192acc222806428544f4c7206860d6f0c2c802f7304a958b72f94512a2b75394c48083aa84017410834c44034c11034c11013244008a11012c13334647742a5556920321765181583a135b0ac70689b7064928aa24968ab9424973b8802841c20881ce0880981841c20881ca0881c41501c20880a64080124040118200a18200ab0ba5ccb1d11aa999ac22b49110210cb88c0655ad99c841483da94e31ad58a3c55b653a342c20b64d10880990280b884804065288404c1294840024820024808024820262140a809825206404c12904a026094829013049b331d29112222caa3c431d3190290a38cc4de05b2b040153a52046641b538cbad1cde0b9659aa0cdd1140809c25554ccdc99192a915a18881485204c425cdb16a0c02a6e9881f29d2e606d916a62e70499f125012404c50406b11404c90406ba0104e52a8a6664848eccd2ae0c42ea862110126acc6f53616e614364952f1448ae31345024d5118502037a84013282013211021212021294993332224753657654082135461b0897a93a30b24010c299145b8a6568a795bc71a68b7902420046410046404045420045410046120046110046104046088880032a329342dc184d210da1184980bb05d40e18b9d3db212cc43ab5214ce4a42e3c610420dd108022461111a5a4894ccdd152d1a16841c850dc8682482d0cf170c2ac9841e5922d6961ea7161a4671e2e7050804850404812404c50406d11404c90406d90104e42804342204309404c88406d881011c2000064f276a86ee394c0486c3178ac0ee422f45080324a72970ccf306a96a51494b310410836442035a44014a42008a1102aa14012b14444857a59233536972968103214736136bc894370aba014a2405296a87b95c278b85c1596bc9810880564040108a4926664534224777333568b4a1a7189032142159a070b637c66207967a90ba9c1584538bac82cb14b58ca222200444a2221a9bb1b499abc433288210c14a90e5b5021842505b3b02d1bd4de298bc4953d8ce42bc910420dd10802245d110e5e1d995551a628d8c4108589c9c42f281154d2942e18c42e1c9b268ca56ae24658ea25090104e42804342204388806d88406d88101162a666a8a848488e66610426ace430f5506961252c0240cec2a731572835794b728d0f10442034a44013244008a1102ba11012a944453523538333484a1109213217266b7984309b0281a47a0b9a57c63a7b5896b154b868e20841b22101ad2200a52100450881550a00958a2221a9ba91329b4b43a882109b3c90c023d20254e3c08015c529b4c5bc4dd32e18ad1d948085002e84402e4502a02609481901304aa222c1cc5141199bd2162cb3b8888190a362c03dd021cdb0d2383900a5c2e33cd34c15d62b4c59c8dd210420dd1080224488891a5e94d59e2211150408c52558c420a00a492e9c12e9041ee6170da4d719ee9cf29ae4842804342204309404c88406d881011529088f0eb266444c8c8a8e05228cb063750a085841612606a3438ed6750e308d6b8cf578f20410836442035a44014a42008a1102aa14012b1444468728693339758a10321457621a369843350b051479405269ab78892b7aba5286a98e24200124040118200598201190a481841a84a481601a81501a88a4ca411d92b3344319b2a939023898a895004dcc641c5a854b11843a30c9aa650cbba6521655bcd0a10068a080680a80d46550d90889a19955524c14851c5cc6420a5d80d589028a02db2ade299e2516ace90e2462850801150401184801184101142ac888a66a46f50a4ce0842c2723100928d809546c02740d90a72e56a5136ef652f4b1143321baa114199b32c2222538190a0a908dd05831d1b3044b12382c4bd5be542cc4de4b92dd4a1102022258acd0d29290d09498a4de01684dae04654202d19d681a6ea60144c9a5f092a2dc8d44a1f24850802e50402e82106905406948801142205742202572712e8444cceaa6c88c0e4286262b8b34c6b017648124c08d370e30e78b54512e8d35114244014a42008a1102aa14012a133346455425445a222567903215781610990b34367a52708a60a145896b47382ba9c8a1b99224200124100118100f94101990a05404c12905202602a03304a02603202e03082e03202631366888292744452653657652037121a1a0b89c644800278bb4a099536b1a737a5129cc29853c49a20841a01841708ab31c4ba22119934212aab8320c1b908d004d31ac363c05a2b830c929dd6593c4dd48e24d490222cb2a8a8a8ac9290452e6c60346992d04102042b78e7560e84614e518d3734a8e70cf9757530410833a44014a42008a1102aa14012a92542325324773448886bb0761257a11780a907894c68b03ab8c326a5196b59c4453c32a99021101320501708a510809825290800490400490200490404c4281500b84a06404c12904a01a09482901304a3c39b1e34a32c99b2a22c39110190bc88856052b9d9a213d842903b422cd60adb40cd6245e4d5d34510c080a0c080cb4100c94040a340809ca51118ce61d5cd995e02c84c8544832a25180ede0119d0246254d8a9195ea26c968ea5e23012404c50406211404ca04051a0204e52222000cacaef1871842d5308e64682043620b50056e5530ac6f528d6b12e86b2c092b718484013481013482013284013282013424013422013394446338289a36657805214211170bc894603a384096b042a9536b7a527b69a257359788c2420046410046408045420045410046120046110045c88880032c32ddd9b290bd04098118e290c5825c0495394c2b4d1ba4bab2451b4ba22b5460a100aec080c2c0809aa080cb2100c92040a320809c84409a85009b11006910404d10802384888959514e51d5c1cc485e45c329a49c22d9021260084d5926e950e6ae2944d98ed220508055504061908029902029904029508029504029888029882029884029488029484011848029d24444aca72a88eae0e6246e82e0d2344f70173004085262b492d0a876d5146a2cd9151021100ac81002114924888914e44b26664516ead470a2208c24a2338d8128460804f72e6024b72c7158f50ad6d74eb0f7594002c031c81008a84008c24008c22008a95443335665766480421317723805984603b26301a706195a7482b915a84a9b28a984182018415018e40819019018d08814122018a2080d222009a220046491112229b29ab28118a0c318b810d92923bcd0644a041b23dcad343a9b4a555c4c1084409a85009b11006910404d108022a4d1115498a20d6119d5d410854c448c1ea812e152d826e2581a09ce685a870e55f2ada1e3850806190202e05402e50402e88202e88802e88402e48802648801184802ea24444886acaca8a0462c6a26300f504a08595216920ef270c82b2d152c82f0ed7104284014a82014c44014c41014c42014a44014a42008c24014c11111002225784b8789315ab965c44302a1690172903a82374589ba659768754b067b28a122002d21002c8a05404c1281901304a412809824cccd15088996965619a2612e900c850845e40c18d4d1948132e91c2a5a05ef32166adc631a5ea267805800b05400b06800b84802684402652888c670ef126caae0a426422421410e8d46b6f208d280f3146c568c51356a74af310c02c00582a005834005832005c24008c22008b1744363769766365550421584121c0b0946a353905835a0ba748129816937a28b27a98810881350a01362200d220809a21004549a222ac41331ab233ba8210a89990e0483a5c2a1405534480b539cd93d5ac1b8adcb63c60a10053110053104053108052910052908023090052e5911154a219cde118d4288508c48642f252a151e26c15f01e98c64a0da95f2d5a4da1e2890800490200460401660400b429240b00c00a80c00d00c00c80c085ca6154cc99990e11e95d48a411848c586801aa4cd6b0d42f18942e5d3206ad1e6a10a6e1ef20a6805406088203406406032caf152a86a666aa884440c4290242f64e18e614a609748412b4d122f14d26cb350f8c971c3231d113bbaaaa45324b0a0c0190a10c9a82904b2b5c41382bcc0459a0cd63465e49a5d55be4b0a1005ca0805d10405c0a805c91002309005cc651e0c8921155510ccc2484c8585d42a61940d1c8c2b2c0d2e9a45a1e569d0aa1b21ee284880294840118480293272d0ce8ae4888b644cac701242b022e7740e129517885008142d6ea7358d91664d4b6c6af244840024820022840052820052140a80982502c00502a00503400503200503202629b96888111ccc54154154254208a32367350a9cb8087b160c1c07b6745239ab5a4923672a921699a15e4d9691121d26d988894580c859608c40a82e511952d8210982dce62b056a0de6b25f2e9e504880298480292266d2c4a8f0888ae532b9100642a462e3800d268951693013140d52a364e4eb74d794cc6af24214008a12008a11008a4402ea14a0881744a88805d88205da0105c88105d84805d90105c84105d82805c82405c82105c82205c81805c81405c424020e292481a0170190170184170ca0a105c12909082e09102e08c02e08902e03402e83202e83082e82c02e82a02ec922805c22405c22105c22205c21805c21405c21205c0a805d0a205d0a405d0a105d09805d09205d09405d12805cf30448170190174184174160174150175491202e11082e11102e10c02e10a02e10902e05102e85202e85082e84c02e84902e84a02e89082e09102e08c02e790321413212030739956a67405608775a849b861541954826475826a02841742601742481742501744a01704841704881704601704481701a01741901741841741601741501778a22199910210990a08492d2021c339183c54ac2d5bb48d2bb4bab418b3c4abd01300ba1240ba1280ba0d00be0c20be0b00be0a80be0d00ba0c80ba0b00ba0a80bb65110ccc8880c8508584248dd298d568901e2410569e61ae961e465cda161ae5f006405c06105c2244448c872e86888b12f4aaec046283662a04104938b7940b974c06b172e294ed0e6c3130d8f533403082e093333985772626667ab8a79444850321415210c57930b43607c4a2450ca5719b886cb1b9a8c98abc2a0122221a9111ab2aaccbd4419888250990b3455b8211020a90184e0bb39cc5e54ae455e33cdc539dce1102034850086844086655548d1108d918dc16051948465d4a552c29a9201e0120499e4e84e9e6cd9caae4e10488026488011422057422025432b6d8c4445486ef2aa90222206428a6cee0594ae380124a31758157072d0696f329174c6d314934244014a42008a1102aa14012a12722aa855634468494337611110231657280cc9b2a2a57a53101b70b934568c397b846c9a4698bc9e22081762101762041761101761041760901720841720881720501710900828a46666b19244acc8ad4caf12302eee8e06430824ce181669367440282d0e12b7944b3519748b17374d38f4c244013244008a1102ba11012a1000096ca49a333679822213a207456c73b48035b1b102825812849a973c49a765b84a5699012200a52100450a0094c911129a21abbcbc535218b08120d48acb3001c13bc9625885ba01ac5e0c563ac4d31a1d2dc4a10300b90280b884804065250420bd1080bd0300bd0240bc852492333358754429a45a9676751116660321a812206c9034473b48101a06cbc5789a278bac9b5745c6ab9a20cccd2524921111559d99554288505888594c28d32801e1ac1d4e9ca619d062e62a72255ef250455847332297665259837871104317584266bca25690ba3900281cb9457a163a9b93ba47281b980cccd5a6491d19e2215144440c8559088680c20e5f2ea416494419d612b2ee299d1f1a92e9e504880264880114220574220254200006946e786668d24444375070caae52e8e0616202c512c0308b73566d2958508cf4a9320244014a42008a1102aa14012a13335752228644469635211109213718544008a34cab423101620bc8697a569b7ba7ca5968b94119995be4a111330d3a2222b41ac3810a98cc34348399213580a2e49d065ad1b8d363d8e422dd4c64f09100529080228440aa85004a85510dde4ce61516199980c8505c84901c2d0d8ea5d181642960669ced629a0aa166ca2082105e88405e81205e334a8eeed96666ec45270f573322a88046282cb032144ac0e4f880b661294d192a51562c4f958871574040c02f40902f114913bc44088999944a229d5a9932b1b820b1acb9205883cd4240855c1db05b4d13ae2e34a460b56591d009100529080228440aa85004a8489191dd0ea2194959105808c515ccd4721c0a024b1c2ad811eacd71866e56e68526ea230cc357488aaa6183b482518719306423725591906cab0ccb90aa8b5947368ca3726471653214961d6a521999e68e32ad119e1154440c8525c84cac3167018231969940562adcd0a6df0d2e2862e6082105e81805e22927778a833315556575a139c1226110432169484c00b78b8773a01759202ab5946196cab846a39bc29e122009922004508815d0880950a221b29c1b99a2a4ab013898a90940544a1d30043b4a3c84b930ab9d0dadd434a5d4309100529080228440aa85004a854cca91116250d4d4d19809c4dd88485a5ece5022901a72182e14c49e95e2f12a6d6a228bb648877881157b95a44436436012a6253239147b8701b8709c7048a2635b1296a5391a564c9620601720501708a4a2201762081762101761201761101754a48cce5598920add1114de61995445dc0c8594486b0300d218ed25410186a68ad95e1ee32a4a2af1e72ae90a333575824245536478748666032161422190c79350b6b6a05206a175ba39884cbac718979b898122009922004508815cc999caab23a12321abc2888190ab2110d40401a62dd848d3dc55cb53ab25bc4c9633ac9e44809100529080228440aa648888e115da94d6d91e4e98409059168c42ca2495cc0162e5724061aeb11d25b268c5e219ea5088205d88405d84405d32acc6668884e46928ceb0b2f0d52e064282a4432018c787708e14c4b40f152d716a38f75923189713c42402ec2202e91333777648222844b967bc6985654a580321461321b90734379c07a572c0a9a5b84614cb968ab95a5c8a421201744a48e98d109549e5e6152999216a5840c8521c9c602f1a71145422c25946aca1e530de9b2ef2930eea70488029422055230aa448891268706a6acc04e26ec4242c0f6a8055480d292c123074af71536eb1473911412c9b33ba390dd4ca0a13ad281b43b599188042be494b5085bc852b243e2512e422c098ca490ca6690f0d31044e88ec294f6064284a6265750a00701259520836a356d28ef8cb1975934d24003 []
private def s1 : State := ⟨[6145,1537,385,97,31],(readVec13 [0x828412208904281840a20490226083021808c025082821408a0248824212089024482221108882428212108884241820a1048822,0xa8052028814209804a024812206803201880c205802a01480a2a085022809402908482240920288844222091028484222109082,0x2881420a085022481220908482228112088844221810a08484221880c206083021480a20508282128092048824211808a0448222]),(selectMasks 0x1eff7ffbfffdfe7f8000 initialPairs)⟩
private def t1 := readTree 10 0x120880120900120a000209013208848a9501004504000502001501002441006444000448000442000441000421001422001428001424001424000414002f304200304400305000304800304800102800502200502400502800089000a88800a88200ac08000c04002c02005e414400c14403211004281000280800680400a404012410002408006404009404016110002120002108002104003c82900302880303200003400003100003080002a00002c00002900002880002c00102a001028801029001029001f9111004144000148000142000141000121001122001128001124001124000114002111002112002114000058006f2488000490000484000482000442002444002450002448002448000428004422004424004428000228008224009e6003 []
private def s0 : State := ⟨[1537,385,97,31],(readVec13 [0x8144092044c106043011804a1050428114049104842411204890444221110485042421110848304142091045810c046013005801,0x9404902440d006403101840b00540290145410a0450128052109044812405110884441220509084442121050508244112085030,0x2441210904450224111088443021410908443101840c106042901440a10504250124091048423011408904441500a40510284130,0x5102841410a04490]),(selectMasks 0x3eff7ffbfffdfe7f8c00 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 9 0 s0 := by
  have h18 : Valid 9 0 s18 := checked (dict := table) (targets := []) dictProof t18 s18 (by decide +kernel) (knownNil 9 0)
  have h17 : Valid 9 0 s17 := checked (dict := table) (targets := [s18]) dictProof t17 s17 (by decide +kernel) (knownCons h18 (knownNil 9 0))
  clear h18
  have h16 : Valid 9 0 s16 := checked (dict := table) (targets := []) dictProof t16 s16 (by decide +kernel) (knownNil 9 0)
  have h15 : Valid 9 0 s15 := checked (dict := table) (targets := [s16]) dictProof t15 s15 (by decide +kernel) (knownCons h16 (knownNil 9 0))
  clear h16
  have h14 : Valid 9 0 s14 := checked (dict := table) (targets := [s15]) dictProof t14 s14 (by decide +kernel) (knownCons h15 (knownNil 9 0))
  clear h15
  have h13 : Valid 9 0 s13 := checked (dict := table) (targets := [s14,s17]) dictProof t13 s13 (by decide +kernel) (knownCons h14 (knownCons h17 (knownNil 9 0)))
  clear h14 h17
  have h12 : Valid 9 0 s12 := checked (dict := table) (targets := [s13]) dictProof t12 s12 (by decide +kernel) (knownCons h13 (knownNil 9 0))
  clear h13
  have h11 : Valid 9 0 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil 9 0)
  have h10 : Valid 9 0 s10 := checked (dict := table) (targets := [s11]) dictProof t10 s10 (by decide +kernel) (knownCons h11 (knownNil 9 0))
  clear h11
  have h9 : Valid 9 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 9 0))
  clear h10
  have h8 : Valid 9 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 9 0))
  clear h9
  have h7 : Valid 9 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 9 0))
  clear h8
  have h6 : Valid 9 0 s6 := checked (dict := table) (targets := [s7,s12]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownCons h12 (knownNil 9 0)))
  clear h7 h12
  have h5 : Valid 9 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 9 0)
  have h4 : Valid 9 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 9 0))
  clear h5
  have h3 : Valid 9 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 9 0))
  clear h4
  have h2 : Valid 9 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 9 0))
  clear h3
  have h1 : Valid 9 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 9 0))
  clear h2
  have h0 : Valid 9 0 s0 := checked (dict := table) (targets := [s1,s6]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h6 (knownNil 9 0)))
  clear h1 h6
  exact h0
end SupportCertW13_H44H32a

open SupportCertW13_H44H32a in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H32a : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H44H32a.solveLeaf _ initialCheck_H44H32a SupportCertW13_H44H32a.v0 L hsize hlin hL3 hhas
