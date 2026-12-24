import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1` (`n = 13`, 1x5 + exact 2x4-hit share5 + 3disjU).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H44H141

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

end E19MaskW13_H44H141

namespace SupportCertW13_H44H141
open E19MaskW13_H44H141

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
  let o := m &&& 0
  let outU := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 802 then 38 else if m == 7168 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 802 || a == 7168 || decide (rank a < rank 7168)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 802) (hne : a ≠ 7168) :
    rank a < rank 7168 := by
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
  (s.fixed == [7168, 802, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 7168) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 802 || a == 7168 ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 802 a) || !(compatible 7168 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 802 p) || !(compatible 7168 p) || edges.testBit p))

set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 6 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 6 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ t ∈ L,
      b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ t.card = 3 ∧ b₂ ≠ b₃ ∧
      (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
      Disjoint b₁ (b₂ ∩ b₃) ∧ Disjoint t (b₁ ∪ b₂ ∪ b₃) ∧
      ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, t, htL, hb₁5, hb₂4, hb₃4, ht3, hb23,
    hb12, hb13, hb23i, hdisj1, hdt, hother3⟩ := hhas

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
  have hS6 : S 6 = univ \ (b₁ ∪ b₂ ∪ b₃) := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
    split_ifs with h1 h2 h3 h4 h5 h6
    · rw [h1]; simp [hu2_1]
    · rw [h2]; simp [hu3_1]
    · simp [h3]
    · rw [h4]; simp [hw2]
    · simp [h5]
    · simp [h6]
    · simp [h3, h5, h6]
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
  have ht_S : t = S 6 := by
    have hsub : t ⊆ S 6 := by
      rw [hS6]; intro x hxt; exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hdt hxt⟩
    exact eq_of_subset_of_card_le hsub (by omega)
  have hf0 : label g b₁ = 31 := by
    change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, map_union, hg 0, hg 1, hg 2]; decide
  have hf1 : label g b₂ = 225 := by
    change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, hg 0, hg 3, hg 4]; decide
  have hf2 : label g b₃ = 802 := by
    change encode (b₃.map g.toEmbedding) = 802; rw [hb3_S, map_union, map_union, hg 1, hg 3, hg 5]; decide
  have hf3 : label g t = 7168 := by
    change encode (t.map g.toEmbedding) = 7168; rw [ht_S, hg 6]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 802 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨802, mem_image.mpr ⟨b₃, mem_filter.mpr ⟨hb₃L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 7168 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨7168, mem_image.mpr ⟨t, mem_filter.mpr ⟨htL, by omega⟩, hf3⟩, rfl⟩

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
  have hm3 : 7168 ∈ big := by
    have hr : rank 7168 ∈ big.image rank := by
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
        · by_cases h3 : a = 7168
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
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

  have coversBig : ∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options := by
    intro a ha
    by_cases h0 : a = 31
    · exact Or.inl (by rw [hfix]; simp [h0])
    · by_cases h1 : a = 225
      · exact Or.inl (by rw [hfix]; simp [h1])
      · by_cases h2 : a = 802
        · exact Or.inl (by rw [hfix]; simp [h2])
        · by_cases h3 : a = 7168
          · exact Or.inl (by rw [hfix]; simp [h3])
          · refine Or.inr ?_
            obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
            have ha3 := hother_3 a ha h0 h1 h2
            have hc0 : compatible 31 a = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 225 a = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 802 a = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 7168 a = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover a ha_lt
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
    have hc1 : compatible 225 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 802 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 7168 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 802 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 7168 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H44H141

namespace SupportCertW13_H44H141
open SupportCertW13_H44H141.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcab9867542310cab9867542310cba8976543210cba8976543210cba9876542310cba9876542310cab7698543201cab7698543201cab7698534201cab7698534201cab9876534210cab9876534210cba6789542301cba6789542301cba8967542310cba8967542310cba6789543201cba6789543201cba8967543210cba8967543210cba9876534210cba9876534210bca9876543210bca9876543210cab9876543210cab9876543210cba7698534201cba7698534201cba9867542310cba9867542310cba7698543201cba7698543201,0xcab6798542301cab7689542301cab6798543201cab7689543201cba8976542310cba8976542310bca7698543201bca7698543201cab9867524310cab9867532410bac7698532401acb7698524301bac9876532410acb9876524310cab9876532410cab9876524310cab8976524310cab8976532410cab8976542310cab8976542310cba9867534210cba9867534210cab7698542301cab7698542301cab9876542310cab9876542310bca8976543210bca8976543210cab9867532410cab9867524310cba8976534210cba8976534210,0xcab9867543210cab9867543210cba7698542301cba7698542301cab7689543201cab6798543201]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s6 : State := ⟨[1060,7168,802,225,31],(readVec13 [0x4c02501220908482240512088844222090a084842221090608283401900c206083009600a8051028414049204882411140890442,0x9404902421208902480630114088844222091018484222109082828412208904281840a1500a405082821408a01]),(selectMasks 0x7effd83fffdbc730f80 initialPairs)⟩
private def t6 := readTree 543 0x2445000044800044200048800a44800c44200c44800ae515000316000012400012200012080015000ab14828004252485000084800084400084200088800a84800c84400c84200c84800b2522080221400221200221100221080240a00120a00225000326000022400022200022100022080025000af15400048c00008480008440008420008410004c00044a0004828000824000822000821000448004444004442004f311200011100011080011040010bbbb3a0434a0889d349aac01091ab9c858e2c55082845b11ca634d63a45ca29359b25e20bd64b084400c84200c444ccccc4888885c452291e1922691da414184e088ec64eb2b25a4919c2ad61d6e12a11c16db109d6c71e984210061290840011100148a48400512908401106001105001130003941001521003908401dc9a21221aa92a999988810844a2cada1c2b8098339c96455bb1235c4d2b538d312440bb4c70842008830008828008a0800a90801c84200ec4cccccd55555a690440849a00da14ead441d01591e4a2ae690adda1d2450d7261c69a2042100712894688ae44ca62ae6f26ec0420ea885250af412ed0131566d902862b74c394d06592c2b6724210800090922240636643753953853902114842386c20a68907a803765914aa3b7157a5b5279b465cb94124440051292484005129060011050011300039410015210039208039202039c999899a2a8aaa2221110090431c2a9b249301203ba48e3c55b0b9d4ac5b64dbd50c413a5480830008828008a0800a90801c90401c90101cc68ccccd59e619c915480485e80e024eb2d59d00d8906e269d89066e091b16114e1e56a2848200e44400722894688ae22ca64ae6f26ec0240b2899630af412eca131566d904864394c4734d1036c4f072422100389444344591162355237a3785012066345b1a579a0980ca42b387659327648ab71cb81b6a298941120001110001108000cc3c4318048b22223bb2aa809139a46005a4d2bbc22a84d309d960b1cd165b0dc1cd0b1ad481010cf14066662e82cead358908042486b19668b406c1296a02cf25758c2530ef1592a91922caf34303331d01111bcabcc224d5abb8108ca1b1393dd042052b203c1cae0d4e2d409dc265a959b25ccd048201e25280019300001120001108001104000a8003cb0003d0a00010880010840010a001908801908401892003c91003fca46882886aa2aa66664440241088acb48705604720cf43936f0c2b0ed4d6f3590c28f24751202a929c413188881084222d243a8b1c80b063c95b23d193c4dab4bda19951a8dd4004420322628001a30000211000210800210400228003ca8006609000208800208400209001a08801a08401a08804c890067c81082a1a133c934202a98c8342a0b8c9c3b40bb1a139cc4abc1b30490000488000482000652414002129242400512924280004240004220004210004440055293000011200011100011080011040014bbbb3a0434a0889d349aaa81091ab9c858e42d5082843591ca634d63a45ca41359c25e238d64b089000088800088400088200084ce04cd859a2491dc915580482614e69a6c1f195e0492ea4c492cdaa0a151ed0c716915e64044200044100042800042200042100052ce4ee6c5306cca222a892a0420a86f392ec3603408c566b4f13450ad7049726a8d1662f5924220800214000212000210800214a0800a2522080221400221200221100221080220c00220a002395052253333377021654123737789005b80a9b82416149a568b46879b2a3b81468011040110a0011090011088011084011060011050011cc911519999a881082a2193994d033c32c8b43d58d32bc4a3448a295b50c22bd0882008850008848008844008842008830008828008e5c089cccccd100859d054a4c9168020e42ac6165d849e1a95a2610d96e6119e84280004240004220004210004212444750ce70cf0cea888d0cc04226064d74418b73688112af8274d4f0b236eb5298a546f189300111110088880002a32c3dc2b5cb240bda51b992e0b00939c8b82db1d244c252cb2434ad312d61e04c520044444022220000a8ca8f8d0b6ca8c2f734ce65082a030e522e0b92769508cb753070a94c5678721594801111100888800032a32c24c4624ab249e3d5498942890610dce45b25bc2d1acb1bd4223b29dbc31825b54085000084400084200045001e44801e44201e49001e48801e48201f25e0445599995c9cea20d290d1240480dd451985e62821812af0e14a4aa4d2e4aeb14e06e55cb2e684828004252485000084800084400084200088800a84800c84400c84200c84800b241dd9e4cd8c6190619162d26200084914de0ea4301ed4c518a2a6e3064969986adcd15ef29a5526842200642100622cccc6a4446aa2a82e9152ace8900420f086ca48ac141368374f12702f73433746ae475678d1330210803096666352223515571944b846a7798021094736427560a04571cba983183a9b5c8cb49263b3c1589a19998d0888d105214615e29196699e2c08425d4d88992c242b21f256acd606e729c6b20d1ca4c612e8042800042200042100042800642200642100624800f24400f24100f920444728ec690ca8eca92c8c00422b0e64d2516015349074a36eecb742c91586ae4786a979241108030944420002522c000e28800e2210073292492492222222111111344435936946cb6948307509826112649ca0940c613847a5bc75c3ba5b876aa72868a53ba812020384a999473002435555666a465802113799c0055786a6b58a02348b1c74a26b87b4182934346a79412020111200111100111080111040110a00110880110840110600110500128c3a9543a9a1024830d34dc38a63c6231a845918b9d2c1182892b1829c8ba0444444aaaaa2cc9348666c930162082e4b6a4c72114ce0797508c32ef729518312e684b9107530189999909111245388ba13231ba3c8283289b413cd64b0c91ce3a5c35250658c2382d3593a2c0d5cf0ccc4cc6726670e8228ab4716a48e0421502d786ed0b20340ab9256794e84f4cf0a9728c597522913c1899999091114250b8c223421bbbc8283289a393dd64b0994c9462302dd240558bd243593e2d0dc4f08155554cccccd1e12251de91100a5808465ad50cd90319641f28d29e0a6d9e6e86230ae84969a2a5e8044444400568767a823368220511a7374050472acac6334586921bc6ac98b853b9128993b900088888044444000119d661aca1ed1466128dcca444a4118f2695c2115aad630ed9319d6d849f0ec1ea900222220111110000565478bc98593b1783ab342c1194016729a7705894a3b64b65a989656254c3605ba41222222211111133336684947cc947534056078a2c118239a0b630a1845ba7c9475c6b9ba58459c76483a40888889554d5599a1e8ce1d2181042da449515899e8202a4ab04d26dcedd5e324c51605ce6e50407677303333144185599548b021247a679b37a408503950148c2a6b6128ba8ac5937ab15694105004488404505006088406109111110888889999a222a1ba9a53c5b84303b49188919a5602502ab5c62bc3d4da4e2c35d094e3b24dd2044202625222100f12911080a0922222211111134443793846bb845506708592b115248ba0940c53a4697bc63ac73c69aa135887953a01280039208039202038b0006cc200508840518c3c342d39112b0a38a181083aa2c6115b559839849c8d235b4c38b21cd211e428a5e44094001c91001c90101c58001e51001e50101ec522b3312299990a20aa8188215931d9c32385ab6040d2cbc213c4acbd4539b4920d643044203504401f04201e850032442032a511090024808450d4cd280129d619a1d589626a5b04a6c549ea6258ddc04c000e48200e48080e34001728801422101424800f22100f826ee4ea71050b26262c8042068a6f910f26ce814169234cb6535624c952c850aa2d7910260007244007240407160009944009940409924009910807c166362577372511143430210654869476b1ba089c08328745a9a8932bac4329b513ac880a2003888401c8a49249000000088889aa39a31acae6632bb9b94c253960608bbcdb2bcc89a2c3155ac1dd321d135c058e159b55302222220000086c86a8ef116ec9730556ca43060320af38f2864acf75086a6ac944c037456995301111112a9aab1b3bbd1b1bd324c02083438952ac303b58495649a58c1ba4adc651a29448d9ce4c0cac8c6a4447082a2b090f1114954c04206ce6d045520b72159036e94728b936e3378a8e986c35738008888aaa1900001b3a2e6643db22cc5533c90e5a882bca03cc21b55a3141a9a43953190d901b5ce056a4440a6ceb0c948b206d3696eee06228b30534170e156524a649032c78c974cf588a74cf4d1938000000111110888b232c5c9b3c98de1c3d549a2816108e448c4035aa3cd1acbdb221ab55b811a5b2d0044203024d888959d1d4cc4d859266624e8cd92d008419614a71c8ec19e8260526ad1aeb1c522d72b09e1451f28822101312911080789444444406866eeeb12b00e910eb6b40822ad0651264e180e7551588c3728b373956c2ac478d2f79381440079404079100000024661483222457935a8a375210b66092245354783b61981ab749836079182978a0a2005ca0205ca2005088405092003c88403d8bbb932441320889b1aa810822c9a3cdc50c2d062c951b5943db11ad49b3a5a09e5c2051002c50102c51002650102649002644201ec5411554119984449091c0c4de24a56d9a041c296514a2d9e9e4d20ca89161a8509e1024100212920a001094924800000044444cccd91d96ceee2e4dd94a60a9c902c454c9525ce7241b15e855da291229b16041ac90dea9842200242100222ae4448006c8aaaecf270710a0422e91250004a6d8eb352156682c76eac952370c5468eb972421400121080111333333472264447175542675021049893cb23475074055aa12b698b6a1718ba9826b671a99210a0009088009084008cd2d3d319999888a2aa3c1a220010934ab5261d8b82284502a39c34bd132c44d963c9db0c4bca00444440222200008cea30d930b68af30946f8643236136652b4e116c2b1468c8acf56c42f8780ed3c19991980133a222442aabc429a3628108bb549c00222c54c25a8493b0d96498d3645d593e3d2b64e09000000088889999b232e64324c31cdb954922860881cdd2c9dc5b13c50abcd32232b9438211aa64e1204446c0cc68ea8e90d4e88042334b064f6c521140b34092d82708eaeb5626a5676d91182221a2001b42aabb1133aa50188ac494205052bd93ca95d1b0dc1cba353638c9d42b15c60442026250088888111100002a32b43334e5c998bc59d39a20b29481c13b0464295d3ccbb2a5cae5389249a82551050102649002644201e640000009998488890d2222669ea14cc4219809ed664a151685da0691d14cd01ac588d22848280042527727733c334444116554396974765a16b802109b2579374b014095c93ba8621ac83a68bc56239a851caa61109040c8c400019588d991116c5e269461c918d006a41dc194ca84ae14ea29a5609ac6416e50222220111100006465376427693b687ca9348521190c2908806359b1579ab446b35a721340a598088404c4aa0aa9b0bb9991a1324b5e444432249809033ad2ae3c1a03485d233de40c5490dce1c38ad4959a4e044200e4420004520a00a8948cced4c44444488a59a6112a55acb31da62091400dd8d04710a32d8a290669d42e26ce9b1d642e8d5f1da4a2b842101512444444888888acc334b26f12ccc20620f90a5088c4d2152c14826b6f2b4f037147664af0f638b340888888000001113232ce431224394dd39d49aa88202094d34dd40b1e495ac3de223b29c3841932e500442026250888888000001112a32c122bd94ae5d9451d49b30c000a15cbb15c429a4e3ce52a2d31bb80a49b93651044202844201e44000000d09104ccc94a511ae6eaa19544105024e1da4e188dae8609c5d7094811c5ca1630448800a252284005128b00038c10014a10038a020390a4140051292120028949222002894924200289491040110a001109001108801106001105001130003928003941001521003920803920203b0aa000229000228400228200228100228040226000225000224400224200224100224040222400222200222100279021043398275189604609957a14358661728453527631a47836546a109001108801106001105001128003941001521003920803920203a4a50009482002a42009241009240409250002244002242002241002240402224002222002221002220802214002794021143048032a760975956352984752934168265731875748966814100152100392080392020390a222201cb281998bb29115cd5010a2cce1c315c1923e0b4052b4c0ba862b413e08601aba48090401c90101c466651cc005cd555591a91960048a0e6700155e9a1ad6a804f22d09d184dedc6d0b22acd1e9a5048080e1294100144888888932d3941133219b382a03418c150949b0338618aa3d45ce45e2ca13a4bd4ad3921dc9090100889000888800888400888200885000884800884400883000882800944ccccc1dc808451550e1cc2a55a182641258a0694ae9c4d9e2e89161d91d03333235987255551114465798021064436a9c51740150b438297ab6c7c296a8b2a83976b8a1b980c4cccc8488892285c51e1922691e41418c4e08a6eb2584ab24d19c296e1d6e12a11c2d5b1d6c71e7831333321222248a11748286798b490506b1374293ac96152c93485a0b678670b54a7ba86c75a1c49e12490800a2521400221200221100220c00220a002250007282002a42007241007240407514044436066668a902113874ab692a05304675082a95b377352819b987ac12357848410a001109001108801106001105001141001521003920803920203a4a8113a19999a8a810cb2b21599c2bc0064053e4b20d8c232d3cb8d14c5b28a3bf090401c90101c455dc9d15999a8964a0c8c406026991e99855c2670c0d6a304916c8e62da0b28d051cace3048080e126666660102ecccaaa89230024556e874006d08ab38c811923564e30f725592f914ea8d71c199991acc392aa888a22cd301084a3a1b44e28858ab821c13cd35e3e1534c595a1c5352dc8080888880444440001515e716e2221da7128dccac46240564a619c1710ede9a2d952915e9ad88cd029e885045538022234874749666547021135395622cb80a6089a0489b53a7947a167a94b163b8c794101111100888880002a2a4a3e2a42a34c5d33990c0ac848994d3382a5b1be5232bc559c2d5b161d863d10a44444889288f2af2e668eaaa0c210a2456c8a4a74101972ed8703752830d74752f8c312e728249419998cccccd155521d226d101a89620084669d90cc11619ec1a72928ade5722ca685f2886c8f255f22984a000e48800e48200e48080e2c000f28800f28400f28080f82808888a0cccca4b25060242e92c94ac90a06e16c67258374f046f50b072374f4a5131012400789244410233310221271677746b89a8a461047939c23bc49b5681a75b705a681536825c00236b96091003c4920a2011899809110c0c1e22234d3d43282649a5939c4cdab0da9e31040b503bd32a8d813ac4b060800a50801c50101c6520a00289490900144a491100144a49210014491111119999b2b33bc52cb242db02083cc1299bb4bbb0649565a48ac2c255e0b40e25d21d0d35ace0000000c8628e648c68b2a2e731742ea40d12f72d8b4a08265196d16942668f8c45022654f240000003218a1b921b21e0bba545d0ba90394be5348d28231c60d91aa34594c1ca91b0a32bc9066664730e4aaaa22288c8f300420ce8a6cb2a20294087184f56d2e592d5165506f6d71437241129112222234c8d5b3c99d293a81882e4591a22c85cb83e344a938d50b1c4e3c50b1a2c0b54cc0ccccc6e444750a2ee8890af712c04207082c584d40f680943172ae79182b2757374aa726eb59302802223054538479479466666879c02113b65269528b0a58a0934a71cb4b579a387c4a916347cb9a0cccc8e61c9554445111a600841951d4ede54052810e309aade5cb25aa2caa0e6da872285556553333344448786ab84269a8a0210a971543354aca04938c1b29676298b578261b2731967a9c1488889111114556069a4e25d55a100c4218a8a51155021c1b286cddb24632cea5e5adccadec69a70480000008888844455d1485b1459dda662d298e0c0a48065dc6321590eea5e6e951932cd69af0d05668024800f128e4446cccc68828e2ad3688a04206af06594c48ace12b59172f22b4762f317515862d6b1c1220078922122041440133318184b3279a7a869502954237893b613046b52816a077a56514063b88e091001c4a49249249200000011111355534438256638957964a2730611752479459b90345a2b8c81bc277b368a6ca28bcaa0100444d014d111159d5ae5ddc048a0e585f29282dc12624162eb188d8e0aadd4ee054d51ae48333323598255551114465a960210846436b951780150a438c2a7b69729a8b27439b68ca17921ddd08d9988d25444611599a1e40840d14ddada644306142ae0a52950a28dc929e2d6acc5f2a58664623774234a511148555589680210395365c78a10c1ba09a4267983b89c727869454b314ba981108d10009e24d58da8e559a4e8084569211802a5ed9a616809214c5eccb2addeac55f22cdf258444564488888c66ceed3268b52ea0a2146d65508478e0f21930c2a6f1574963050ad722a2cf8730199991acc12aa888a22b4c01084a33a1d5ca8a00a83a1c6135cd3b94d459439db352e450022222088640000c6ec68c798f77735144ea42789216d232b6e1074cb6c84f866ad490a245016f3812222211ab091112b2c9b2da4ccb4518400cb8a1d1c9464a53dc92b58e3c5402b33a85e3d08e15d4f080cccc60666848944aaaf552f6f2c02432a90d5676920b406ca14e58313647196ee39738d04f2b3823554153661633332224688884944a55901206a5758c6435260230c8a198b441ba7c1ca79b7b89237aa2091004448911100a2200888c19db5c13cd3d432a815a248994c4adb4051b39bb26039b2aa0009c147091aa0aa9c23419999112333534cdcbaa280903a2c2b6449a9381185520d45e3c8cd5b250c63e5c91dbd1049001e24d99990dc890cc4dc55555a69c08412561196cacde819e01685e26e49284ea62e0ad04e6a4024400f12482880462602444303111388f37550ca60912784c8732aec2a16ce490e14ed6ab7802589202492656634722344145715947277996996a3302104b586729430740cac5619bc38912a831bc85a857386baa4199590dc890cc4d4654a6556e9680840e59d1a4ace25cc29a462b1d44ae105ee12a3190d6b2506462300423455547497ab688866602113a793600856a75b9542b7539aa81b24a9b18c7394bc96015998c0ccd0511456a0eda1d958084a0d1e5b0dd02412e916068ade44e561dc96a6a2056ea50144042130322021106636698b9311358b5a2c78046392141528895b6a763a59c0c9b747465207a9c0c94540000090508c4a1f1d51a6d54d1226a9d49855c25160d21e098e46af241d84b0ee9c0dac53278482802025393938b531da5dd494218b1b1262211192a882853c23b32592c0ca8dc4d63c9b258561abc8646531c154d408eec600ac68488a4b2b76ee8ecc0242f7126e0088c6b551330a570d4543886d83719272559281aa8a9c20c199991124b222b2ad4c4b300905a4d3aa429c90391d8520de3c34250c3e54bdb491e54f049000048800045241400212921200289485110518d4d59859cc9e720d731225d0881480e453195189e83202ee9cf2e62865e972c60adea5a04e9a6a042800042400022666466b0c4eaaa2228970cb204210c8874f12a218368086c59152f64f2c7158f36b38f42b24214000212000211000193333237754254a11154a455560210659835876a10c1ba0935426a98742b7869a2793b4681b940d51554e0888cc4d051e62e555d6a808425d196489cead8202a8d06a2de59c6a52052da0e4b1b1e7046aaaaaee44e6726c2888ed290c2c0420c866b38546900b7008ad96f03342cf735912579457175342222122bbb928ac899c355c81083419ba54be2d835281a48945d3609534c5a93a4b42dc6092490a00010880008999991a3ab12222088ab24adc4010832cb9e53c20db00a0652944d3b5b145ac92b9cd49d455cb084400024cccc8d5dd89554445111640842191d8d1ded4680602528a616da6292cb18dea0a6456284280001282444682ccd488222aceca0500873264cac48320300ab496e71390f56b9374ef4c63914214000211000113333237745245a1114a555602106597835476a10c1a809427ba6985298b424739b68168c092003c49a22221c1111989b8aabba4d01081cb43239159a3a84052d0cbc5bd32cd8d44b2b15c8d47048801e244808885011004442011a24ae69ea1954ca0d245c92256d82dd88c5202cd9de995430c7238482800425242400512924280004240004220004440054266646aec84a8aa222c8a8f15320420e90c74f2a382ca146c5296f508e53516a5167591873792c21400021100011333235746245511146a544902107486734795c1ca0a34527a8696a9b8526839b82391b8c10a0001090000899919ac313aaa888a25c32c81084323a1ac4ae0da021b16454bd93cb1c563d5acd1d0cc6085000084800084400064ccc8ddd509528445525d52a00840ea58ce9e28064326d589ee5210ad6a19c921ad5a06e385355547222341431364b4569575021049868542945070b9a317968ab61a3971b8a7682aa379415555524889051184cead19da6e008419e0cd489920242cd58729e62c6e629d321f2ab15d1a5052737652836636553469660aaa7458402115b483768a650580702739bc14a249bc34bc1992abca9c1228800e28080e2292492491111110888889a21bc9b6241b64a4282b85341608d124d04a06309c22db54b9cada2db1bc515c39db51090101c25819991c1dde656a04cccd64084965118e1ce432019eceab2d4852204a96c6eb15ed2069640333323598725551114475a5802107a643599c510b1640438c2a697b72ba8929834b6b8a1692199908dddd08e944461229e155540840e60da2dd5aa406c2a720965290ab0d899e13152cc532e602222225555551816733984a96770410b3932575728c0790c32184b67a96148baa6484b69a13b98139411122221a43888c3199d1b2aa828823e111aa2c3b00b05cdc3b495d6345bcd5e51cc2d0de4cd0666646b30e4aa22288b4b00420f4ce86b338a162c80871854d2f6e5751250c696d42f142032b3181999a0a28cac444d625aa81093db3b461e4203d01b49d092dc28d1258a5ce53b4c5a4bce0aaaaaa6666668890f0ced290534d1004215722a866ac90e1409370c34572ed6e8f2562c47434f193c011111008888800232366634ba2394c5d2bd99618a1010ccd2b8a3b2c559b2c18543b22c1986354e094582294eece88955386666644444ae8b00a0ec22270e52937150e316a46d988c172ca17926f4ac939482492488888891111115dd62561ceae1e40c421a58ad10ade1821c329470daadc54ea7296c4d319466a6048080e122cc8c534f24222e90aeb20700e4ac6cf522240d58a0af0729564876318926964296b10199991ac23922a888a43c401083a32b1c4c628858bb052592cbd33a549251cdb1548dc504444402222206a886d310ca53494f0c605022532f08f2cd074eb6eb5676ca80a3608b671c1111100888881a9a21cbb4214d5d40328130894ca3a5cc31bac25b0451bb9b2a9c009e2c70aa8a46ee8e469022290eef2b720420694c6aecf3900c350148512b6d93706495738c62b95241b33321b9112189b8aaaab4b5381083aa1a3291351bc03862d0bc4dcd2c0c5cd1c15a09cdc90084882064662000504667296a52f14ac2028726f8197334ac4cf88b630ed8ed50a48300b72414040709462666682848e4f0c50ccf4554c6ab8ccc93282a00f5127588aed3432e74308b964c56e18569018b173851758242aaaa82d0c8e64f46f05151937789820618924cb16d638cb42532e735690e18740e904f68a795341b33321b912189b8aabbb4b4281081ca45233d931ac8385ad13ccc298dd4c2c15218e54600444420aaa2000908aaa446937146c2ee24a8a4092d2e6c90c7431740f49076e210791424924924666666ae4442aa2ee88ecb2991112042114c878450af40ec168636eb538d1378b5428d73248d5138199919acb92aa888a23bcbb81083a4321baca8a00c0522b964c5359351acc34db1dd5c460666646eec854a222c94f2d1060420e8ca86d0f141637412ac4b5308f72b452870ca5303920199991c43b13a888a24c3d2aa81083b4a21d2c2d060ca02339644b55b63d5c131e29dc8dc80666626cccc334ee2444a97654920ae074310778c7416e5204d236b4919094b722f1248a98d281a22221c111189a8bac44423baa01081bb2b241139a38405d4b8acd428cd1d8dd32cc95b1dca066a666cca8cb135644489566f7160820b024a696d9364141252a32c6f908f0d6f3502ed43512c22aaaaa31112220b19b44b2c3c501083c099ab115a502b501e0c63d4db424be555ce391c8e4a02262228ccac8892b2aa48aae5277890460156d822b2d2990f24f446b7158a9560ef786114d314d380ac40c22b1118a1aa9d2119c08cacc220138433d341c90a4502a05c9e5932bd5e1cbcb65d55e63dcf090500084a48d8994e222cccc4451126625e89d59100842b151da61cd0246ac10e98ad64b298ee562f1dee1472703444437222313516556574695b021086759842243c087a0a36ba4568a9b1ab9638b99178e0d5554dc888c4d051a2215595100840da51cd60a8d181c2ea5066b21921c6e59ea0ae5ea385555567222663714496a8581902108674345228694070a43a5b1891b693a973a37b8ca8c1554d59998c89e20d2019a1d6a622500485692dcd5994a282081c2a44ed2c670ea72d1ef271258 []
private def s5 : State := ⟨[7168,802,225,31],(readVec13 [0x3081820c086012c01500a20508282140492048824212088a044822211088604282120a4051028412809204881900c406102a0148,0x828412208904281840a2048a805202841410a04500a6012809104842411202890444221110485042421110848304142090d00640,0x9404902421208902480630114088844222091018484222109082]),(selectMasks 0x7effdc3fffdfe730f80 initialPairs)⟩
private def t5 := readTree 424 0x1280011220011240010c80000c40000c20000a80010a20010a40010a40020a200db288500088480048a445000044800044400044200045000244400244800244200244800a44401b45109001990000960000124000122000121000120800150000c12a0003428000424000422000421000428001422001424001421001228003224003222003221003414002412001f3042002850008848008844008842009028005024002824008a40002980000890000888000884000882000940003e64800063000021200021100021080021040022800052800120a00020900020880020840020a0006088006090007cc2480002440002420002410004290a000109000108800108400092000c91000c90800c90400c8a000c89000c88800c88400d05000885000c84800fca4c000044800044400044200044100052eeece810d2822274d26aaaa0424af060e396b5420a0906c59296c8f251672d566918750d8923573821080220c00220a0022090021a0007a240002220002210002208004990400590200d24401a24101a488004484004482004480804448004444004442004441004428004424004422004f2a0042460a8cce334e1300833146ae728e50cb06e4a82d6b0c82ca68dc214000212000211000210800124001922001921001920801914001912001911001910801a0a00110a001909001f967724388249133616655593b99702105879873506a05639123a4bc12ab9634241abc78ac7b448b56a008840044a221000244005228a100144a2210032180032140032120032c000e30400528400e22100782888403d0900148a444201688800a45248400512922080221400221200221080220c00220a002209002260007250007282002a42007241007240407695400045200045080045040045020045008044c00044a0004488004484004482004480804448004444004442004f3109001108401106001105001104801128003941001521003920803920203a8a50009482002a42009241009240409250002244002242002241002240402224002222002221002220802214002795021240540368370967a58419826377312598467981398745165346c14100152100392080392020390bbbb3a0434a0889c31aaac010922bca858e4c550281c251935cb1c53a4dcb11dc1d32e238de4b049002890401c90101c660a00512080112020111200111100111080111040110a0011090011084011060011050011048010d00050b00053c999199800108a11c801cada32c33a03b9b1450ab2c3d5c33a8cda144d3c2a3d0a0800a490016482016662100160a002d2020111200111100111080111040110a0011090011084011060011050011048010d0002cb0002fc99991980010ba11c8044dd2328b3a01b213a8c48ab11c4bdc2b41abd530aa3d051001e6100164420166488406a0a003d1080111040110a0011090011084011060011050011048011280039220039208039202038b0003fc9999b99288890802218d0bc4bb15312a19352a4843dcc302bac9c3448abe432a40090800a6080284420166488406a1100160900891040110a0011090011084011060011050011048011280039410015210039202038b0008bcaaa9b2a221a010909ad5a03503c3c04833cbc150b198ac14d234dac2a318c9a3c0084200883000882800882400898001c91001c90401c90101c58002651002651001644201649002248802644201fe4d55490dddc904ccc40841916a1ed4d5c1aa420e4491a24ea46ea188725159caa118df23022100321800321400321200330400528400e22100772888403d0900148a444201688800a4511091128aa2c5430cb099a9aa2d99302383c92c2940849e01c28ba359d4d60a33c5a4d65b35165bd9cc530a0800a4900164820166400000121c55549108ccd225b284c80d655252614c1e2f1a85c9c6c9b2a1a9d09820c549ee4828800f28400f22100b320000004ae82a86444ac8d8e732f146c2062e13456d2c40a8f750271686b48eb6426b968308593024200294200f91080599000000254715432225466466997cac61069709228a96305471ab3847b38a518532351841238b980a20058a10058a02058a2004ca2002c88402c92004491004c88403e4d552503ca184218a8aa1b14c132854e4e431399355ab98b6202428db9a3d808983d80a5d48049004244200e4511080190c00190a001909001a14888403c4a490a008509008488402cca115111265a72292646333789b693054029193a32ab70680c321547c18ab4ba678956847815c37c42ba211200851080851100848840810bbbb3a044a0889c31aaad010921abc280e5d350283c351924db214dc49dd431bc2e20b4bc8088802244201644d888929a5d0ccd859555de1d408412049f288d6c1ac154da5e8e105a52adea2da6109e5245726042802142401e22100b32ecf0ef4c447228cc8b0b7568a04214e6f644b4a18cf20ac7239490770a323270c884d7070293302140109108059170776733333814914555a4c8502127497c3378c5005a85069412ca6b1396b86b24468bca158698109006088402c92003c91006088403d480000013ba0911129b2a631ade54d31882bb814a0dc9431044a529ab5423a1c2b89a0b58b95b4c044201649002248802644201e850000001a12091999293b24164bcc5d3a8864a01a30cc9b398141d3ad8c35232945d2b0bd0d92d4d0842008830008828008824008680018488016482016e4d10510e9e4cccc80481d18516a8d21808221cdec61a9646dd56499a2d664c9d600221003218003214003212003429110807896266347273444411a555497b4656a697102108956476430150c584293c8ab787ab3c91bac3a26893c18ba8109008488402c92003c91006088403d4813c1ad131aaaabca224cc801089c2304b02bcd2a22813d61c3db509c15b8d499341a2e5c8044201649002248802644201e841998e8088de615d51121e5a1408465d0db0928182ad2c1e0d6472a4b1629d6cd498d0e56f25022100012888400c86000d04800484800ca2002088401d8a44420168500028480028420028524100089000000111111355344387c9bc35874962a820c61405849479b9013bc8a72586735a7236a4613ba254aca612020204a06777703333914664585b5402128567b3340ac7605953091b428ca892a141a394796aa81959420a00320900312020111200111080111040110a00110900110840110600110500110480130999998001090aaa1801d33c2c33a044d3930a2c149b423b9a4d0bb2a380442016848002842002648888891111119996695de96e24c0c42844b111959c2258290a2cdd656a25d9cd6e60c9ea06da6a7042100112044444022222000acae990aceeec9731746a05222e404732e8e20a9914d67087496b14cc6e346c94b4411080190c001a09000909001910803a94888402d0a00050900050840050a3331308888a2251baaac28c43b2cd01184b93458ca34852862a0c98dc39955a615639b3e32dc59ba51044201684800284200264000000444454d519d0e61324ee60a96d081446d65ea4ddc262985218e94dd20998412c98ed6584210011280000008ccc4889595d10611d5aea268560812cdcacea6adc0964590e190521d6598c05c70c9a6028081622100b228848812eca042424662eb54c19368d3290e6e706e2402d48ca50b020265800479708224400524200d22914200294100691443000642800642400658001c60800a60401a50401c50101d05212002a1100691491100151080348a490800a90401a4524410044280044240044220044180044140044120044c000e4a000e50400550200d48200e48080ed2a80008a40008a10008a08008a04008a01008980008940008910008908008904008901008890008888008884009e621200221100220c00220a002209002250007282002a81006a41007240407514a001290400590200d4820124808124a0004488004484004482004480804448004444004442004441004428004f260422612e0e46ac11494d0a4e930c686c50e2ac93062ae4a9128acd8282002a81006a41007240407213515459194713331841a2b0680235b995357c080273184a62b9a1c6247b4617b89569a7482a9612020384a5040051280eee680cc68489250aaaac0242b2eb2d080d9414cea81258370744750329705476d50e6e96b3024040222400222200222100222080221400221200221100220c00220a00220900259333330672021145430c34a950908656879628154259873827619b27a876478141001492002c90802ccc42002c14005c11005a2400222200222100222080221400221200221100220c00220a0022090021a0005960005f9444424000215334900487935716a3069218765a6a87219514726a89a6bba57a0c0802c4909111189999a4508ba43cba5c3a4828209599c5563489c9490a3ac65d342385ab53b502db63ad46351090800a90401a50801e6010168611001610803609003d0a0011090011088011060011050011048011280039410015408035208039202038b0003fca3633339689402103437293aa8506907589857ab1461654278a4218c65727149580248003cb0006a41001640803491006948108219a91bc32c83c832448b3c122d1233a8c1c093239aca8a33048801e2408888804444400015151c5f12e32dda70e9cc9246c80a066619e415cda12e91ad5cea212e959968c1a96a021800321400321200330400530200d28200e28080e7290900150880348a488800a88401a45248400548200d228488889929990445254cccee91cc1d40c88e5a058272c0c8515aae0729319d62d5d232ea5e6a05726804808201280eece6666288830caab79500424e08f8a693606a062d65314903944d36ce31759326b4a92d2c1210100900000064314372436435b57498aa75204197b9695b5094387c12631b286a7843a1b26c1c26796141001492002c90802cca34444087653331765222889aac24487936b82132047c9605b16915b0a757691a0b1340329022100160a002e08802d1200111100111080111040110a00110900110880110600110500110480134c2a1539901a0a0d64c31b9b2ba83593c22394b0289483aa3409282b37050403c24000000444450d90d50de594ed9262a894821c4245726dc4118ca29d4d2149dae2d0e999ec8d2de7048400548200d28400f28080f4240444408cee8aa8d08d0a708c4062350e56ef2b204b740486d942ead094772f14698c327396cb341220078900000053251324432327566647b559a8a79106c5045b946790382a47b123b17c84832a6b6211c43ba0090801c4a30400512886000c85000c84800cca484800a252488800a2524840051292494100144a330b180489a222443aaac280911c30603252c5c4aa2a048dbd1618db4b99539dcd653b1e252cc0828008824008454080114020113000112800112200112100112020111200111100111080111040110a0011090011088011060013c9c20090188d2ab99304c3583ca21bcb2943124299433a28aa4a439b60824008254020113000112800112200112100112020111200111100111080111040110a0011090011088011060011050013c9b3b010819232a418b84abc054b490b9b2289c13aca5c0992a4324ab70980008940008910008908008901008890008888008884008882008850008848008844008830008828008824009e5554940840c8d52621c41925c295989e0e451d2494da0c5aa1ed90551c077716388139a642265559a49901203457988ac02c50589961ab34c136498b767c2a341b325b6981019998cccc511061d55622a200849a51a0cd196401541c5d0b2ea630689e6dc6e8f24f2971ee60244020128c2cc6002688890f0aab2b2e0244750d2008cb0f14a8a0826f9744ce3473722e56757868d6b2c282002924005921005990000005487555244433349976a31203b954913485a3048627ca1b718ab62c6728ba25b15892109007c4b3313351991c3a088aababcc2a01083c1b4d1dd0e00a84ab1c163a4d594a3453d1ada265c8a43cd084403c2581999a80cce05205d55552aa6e0084990da9cda82d414e540e104ae69c62e49d31f2e11f24561e7028080f129210014482cb4c99999a3422aa344555200109524cd19e063d2843d282345928bb0b945ce43e0b1b8db22cd105001f04401f04801e85000884800884400883000882800882400868001e61001e60801e60101fa5559494cccc084191094e8e45c1e02a1a52499605ede590c862a5685e119d824200f120222220868400006a6eaa86936ec73714ec429292108a32d4e026caf6515076b4ca64f88c385814f401220078912222217437111143436c74326668490806a5235761c962a9b91248370ac534b0578a6b375ab8b1aca2086000c85000c84800cca484800a252488800a241918e8088dd295d21d22664a59519808459e1a49a8242ad66c1e1692cf10e9e071609704d70cdd32e880000022221365344376765298498aa63410224904b7970136718a548b36a56587125cb135b79618998ddc9cea1444511222a125580842610da1da80502d1d8acde59720b2964ee6e9572cc5d6a6028080f12000002222286e86a86f2f8792ed2c54e8b6023120b35701284d6750a6b68d054e6c582c4870b30121007894144023130122215175cc3745669b8a7b904c39267926724182543a081ba565170836b40386598091003c4cb3c1a8111aaaab3a245d23bb3c30108c201ca13acd82e202b465c8d1bb4d418dc1535121ab654d04300064280064240066521100e894922100e89362661111133334445558891853725b0240b87681534c0a43505612769cba882b69aa1c97b9a77c3a9a4101dcd8198d052469569a292110084ad64ded910164159d4126070a8ec5eae0e8b1a25cc5aae5828080f120b3550b10724ca4a8890f680d402428ecb57141668a1129812c4f9566462f8ac43870e72a972c124007899086430114373376555517666880122573497163805a0a850a86b9277cb4296a1b94a9c438c598091003c4a02b318199a122292c43d44b22328090c2c9b51a2283c85d401ab160c3c95be3548d3be5d13c5cd04900004880004840006520a00110a00190900199484800a84401a45242800042400042200044400544200d529260000224000222000221000220800298799940016a8685767333301224390c0489b3778593a0156ab42c67518acbac1652b451c46b9611200011100011080011040010a4180044140044120043320800b20401a884038882038940008910008908008904008890008888008884008882008850008848008844009e5dc0840d0dca159660426924a5da114e6095c518dc50a9951a054da881400241400441200433090001088001084001082000940009050001048001044000890008888008884008882008850008848008844009e5c08490d01d58062615804e1895e525cd58620589cd50de6951904480004440004420004410004268884870e46666222aaaa0420eac8f14628a020a87144d6f38e5952d1656d2914ed1327720214000212000113332335862755511144448759021064635a89510c1b4043562c8a97b279b38a6729b589a4a169810a0001090001088000ccaa4c98023123522aa33d1135c8108b39c9004d2bc2e55b84a45628b9b3a4561d92631d8c41adcd048801e24d55554e4888c4cd85111226562a18084219d64894edd024110d5a06de6b072de98e231aea68b1c6a804140022140032120033290900150880348a485000084800084400088800a88401aa519991acc392aaa888a2224d3c181083a31c49a8e0a2822c449653db396534c5931bdc54b5a565cd0884000882000460a00020900020880011200111100111080111040110a0011090011088012050009050011048011120001110003cbaa1541901ca08d64c39b9b42a8359243a13cb02893542c820a282b37085000084800044cc8cd6189d55444511122964084191d8d6257071010d58b22a5ec9e68e2d9ca6d626ce85a48428000424000422000320000104ca8ca8444ca90e86830774ce240903205318e04ce6b5692b72c74e28d672eb462a52812200789555554922241446133384458a860210863752254b0903394681b79ac1c97a6b88c9ba6a3771a981221800321400321200330400528400e28080e28400572921200289491100144a492100144a485000884800884400883000882800882400898001c94001ca0800a90801c90401c90101d85500011480011420011410011408011402011300011280011220011210011208011202011120011110011104013c810a1899282c3043b8834c00b934aa1ab3c91c241ba2b15254b21b5084400883000882800882400894001ca0800a90801c90401c90101d2528004a4100152100492080492020492800112200112100112080112020111200111100111040110a0011090013ca8108189bc5232834a04b398a493ac0a293b41c132ba12a53c9c340a0800a90801c90401c90101c8640889269a9218e19d5554084550cae28a5d402941e1acdc52590de2a6de1ac4ccad25b164048200e48080e23510d0e666472c8222aaab240420ae91387142a02e0cb072c84f758c4716e47728c958f628b2824040709605666a0333514519588937402127356cb39a09808368a056172b4c1452b7a99ab44bc71a84961199919ab3942aa888a223ad301082321bc5e28a00a8321bbe154dc314531cbdc15d4ad4c48e4b110800b05001704401689000888800888200885000884800884400883000882800882400984cccd180084590c8e69da02c1d61500a61d1459d8a14526268e55d159c011111100000046453473986c9bbb985a2521c001893759ba70145382a768b436a3674c264b234a69e1200000011111143435437c6649237a6ba72501818097a5ca28014392c8b537c54b9274368962b3959e120203848199998442c4a888a224ac01092c539cb44821883a2184ad165b3ab5c13d4b55abd0a5b470a0800a60102860101666111112255a9595a4ccdc0840c68d256b20126dc0d1d58aadc618609e695d58a2c85ae28575855333333444769a6964492871902108755433b549a0704a349ca621b88126b768ca1b2a6176bca21555714cccccd111da5a9dad1cae861c08421a550cea51e41c1296e4698b2e1acab205e09508e871e1a9028080e12886000c85000c84800cca49249000000088889aa9a21c3a2dd9dcabcb1539185c082ca522cdc88192b3c52430b9539d342b659463a500000000ec8286486c86a2b926f37436a412f2ec34ceb0a0491246b6c76d05509424982691924199991acc12aa888a2232d4b010824321b3ca8a00a85239c6153db4b94d4591de3ab43d0c49000000044442ca886ec770ef2c7309428a20f24d26e96b2e050756cad054e26a3156a56296c72c0888888000023229a39bdc5bb334c2d12a10db00cd1abce380a29943d640359c215d31d9239d4c0444444aa8aa8c902953466ed50f60621913246aa4d61140d6a482d314f949836f2e862c6ec317340088888199900032bb2e2de4b3a9cdd53c210dc9c8190ca4380c2b5d232c3d1aa3b0120b1381acd0aaaaaa666668892ecccd888c5134e0420d2e2a866a8d01408c69382e55171394f055784f6331573819a999c81142b22b2b3854339abbb8108cc221e112cb8583d3d82d3218c634c60d55b4a15433ce4e043000642800642400664a0e2044445199f2e8e8905d0e4ccd6226588140e51a104da09f268ab051631ecc42d5edf01926e969e5aa0443000642800642400660800a8524240051292220028940000002222286c86a871046f9904694eb50561922cd174a55920286ad3964738e8ad7168f2ce324a344199919acb92aa888a22224c3810843a31a2ca8b00d85229b964c535954c1dbb452cb1cd3dc9066664710ce4ca2228e8f0cd2a60420ce886d5134182e80966c590b374e534ac58a750b572372c199919bba93ad088a2233babdc1c81082b221bd3dd400b06251ac15d64b11e4b5c2c12cd5b48e4d0022222064660004c4ec4d762f0c53094e8a83726204732b6f204d70eb47054d6acaf014a74819340088888219200019193a1224e3c5acd4539580a2a48430cdb3881e3153aa131d3dc2c1ab329a9bce0430006428006424006650911109ba3888999c24c325c164e62292503a84353943e09059b4851dc22e4d5b22b4d14dd428b39a89d306aaaa704442662c888908aeb2ac042090d66a8566d4101894a306cf356c34f30f92d25758f28003 []
private def s4 : State := ⟨[324,7168,802,225,31],(readVec13 [0x480a241110884441214109084241820a10486803201840c106043009600a205082809240910484241114089044221810a0848290,0x12809204842411204900c602221108880c242111084841414209104281840a2048a805202841410a04500a601220908]),(selectMasks 0x7eff9c3fffdea730f80 initialPairs)⟩
private def t4 := readTree 712 0xa200109488500084a444800a252445000044800044200048800a8516000012400012200012100012080029449000648800648400648200645000644800644200682800442800642400745090011084012050009050011048010d0000d300001120001110001108001104000b0000d0a0001090001084003caa000246000042400042200042100042080026000241400041200041080022400222200222100222080221400279848400648200645000644800644200682800442800642400705084012050009050011048011300001120001110001108001104000b0000d0a000109000108400092000c91000fcc6000042400042200042100042080026000241400041200041080022400222200222100222080221400221200279021230746071980546a354712538656932417816954983673a8546a09200009100009080009040010a21400321200322a0800a490016484016482016510006508006501006490006488006484006482006450006448006442006430007e5452d5d4c84218aa0aa1814b932d60ca4383de1355a9b25600a29b0dc01884d40c4b18321c490828008824008454200114100114080114020112200112100112020111200111100111080111040110a0011090011084011060013cb010898023cc3243d01ac34929a3a941a38b13b28a5492b1aa4b340428006424006451200011100011080011040010a000109000108400092000c91000c90800c90400c8a000c89000c88400d05000bcc2a552a02a18aa0aa1814b9431d64d4013db0da9848e5423c365851a0db80aa5303289c604840004820004500004420008522420032410032280032240032210032180032140032120038200000022226886ce6caead776f188f5055241682808f34ea35216712cb648d3068ea4e6c3026b646b8d4c12100192080191400191200191080190c00190a001909001c111111000034436736565b3b857c98a9a2281b041496890817356ab74267c3545397b0720512c3469e090800c90400c8a000c89000c88400d05000885000c84800e0888888000199b2bb2a3a63bdc32cd4154928b8099cb53a0549db43a10ab421ba135a8400e592a1e4f048200045000044800044200085182002894482006450006448006442006430006428006424006e5242002914005910805a22002a100000045514443338729918c6395aa760945304278341290387b12ac67b286ca12c54657181683b9e0c2002c90402c89002c88402d0b1b3123bba0c099aaaac810831a36539ac049c3aab2095cc521d0c14d953c4b92d20b5d470482006450006448006442006430006428006424006e51998d088d051c6556166895f1de2808414e1949e52c1a99519f066e0e86b2e250e09e64cb2cc532a80241003228003224003221003218003214003212003722222200004448ce8cb2ace49908c7307456824082472eeb372048cb1746ed0b942ae1502ca076f4d401140001120001108001949182002894450006448006442006430006428006424006c5248400522800b22100b444005420000008aa28846670e472368472b54f012aac086f2702d2090f62558cf8570d4248d826ca4247173c184005912005910805990000007573512225619659a8a46302170994229736b05746a81385a1b41835b241534276900c0802d2100148a002c88402d0800000432932888b2a59a41cd3d8859400cd2092c3c032a1d3c92cba193521ad9ba1348dc80450006448006442006430006428006424006c40cd4c111044599a1d59e19a9e29d700848e24d92940d2d9280e1f28a56de2cb16a566af126dec5f26882280032240032210032180032140032120036289d1dc84cc88a161998cce5a1e215005411c5cce24b01a09a9ad05ed3166b12a55ee5628e46e98b2e8030200b22400b22800b22100b4286848cccc2e266aaab004208b2694cf141672caac6257072f4e251484ed1097362eb1011400191200191080190c00190a001909001b11222214371114364359534a26668cb9080a36297691c72951ba1248a3057b34b05a875b4c67c8a4cba208a000c89000c88400d05000885000c84800d8a222221111374386384614bb643a6590507832b192769b9cb1a2934a80c578340c5a6485ca16745a8a010a0001090001084000c80000432932888b2a59dc1cd3da883c00cd209243c03249d3a92cba193521959ad135c509222100012924911080190c00190a001909001a148000000844488899d95065333191990de60e95031c5809ec65e4a409922ad4dd6e1ce920da8614728c96eaa830080b30080c22100b32888868e44ce270b346ece4e04212708f04a8eb2114148d378c742a32b0d664356ea4cc33752821080220c00220a0022090021a00051840051810051804051600051440051404051240051210051208057134444438953333021265745690b3870419039812a566172a8798a15a64985a38782088400c86000c85000c84800d0a911204ba19b1aacbb33349ac52ba66401089cc130291e5ad8501cc5d638a3a5d0ab4a3d44134a21be35304420064300064280064240068408888044400019d95326ed0a19159c8e60e951ca46300af25cc640596d2895a28dd1cd86a056acd015e9822100321800321400321200342808888044400015951d26151a159eeee68e91f0905a42c872026441612adcd915a8e1cd4989604f22de9030080a2c000a28800a28080a24800a24200a24100a7301106eee6222aa88884042cd4a716e08320940e90f5724cb24ca764f86b4568631531011080190c00190a001909001a1022220111000036354c148c946243bb4987a5762c1930b15a619902345a87b658b63a4783618542a72ba6124442006430006428006424006852000000222111167654b94ccc4614bb983a5470c5281b2791901648ab53757863a4367a28206a35b61a2088402c4800000088aa1ab2a191db21bc3cd21908588e4c341405a9a3d34924abd31abb58b8512352c90510014501014490014484014482014a4000002105d08cd50948d1a5e95dac1a601d618544252884d248eacb04ee0e0b105cd2a30221003218003214003212003420844aeeb30c68930cf47330ccaaab00422728c52ec0ae99540b305627077828c9518e64f4cb67953c11080190c00190a001909001a10056953322245456838aaa444353960121a9b40a34237728a035c71986b65b1c78b69495a3972c69e088400c86000c85000c84800d0802342528889a1a342c999bbbaa2ac010932c501d38abb8cc81a5b14e4532594e45265b9e3b52b1cf048400448200445110801a0a00110a001909001a14844444480088899d951ca11def18d0e60e94dc5d4248e42dca6449a2950151a29d022daa14700daf12884280024210022266666704d0e288aaac5092042134ea7584708168d6ae756522ce308d2284f512ced22b51c210801124005121005120805215022245645555933338660902117a84269605763a0b350a796798c4b8a4c19927834b5a390088400d05000885000c84800d088888811000033b2a13e3a5b22b5a9cc1d2a448b94828b90480b1d2592b451ba41b15409561a02bcf044200024cccecd0a31911dca28a21221d55d88a6a50d581441884e2b14d0a407028eca72d1a11e5b2c6571d6b22e6d1aac822100012b0908ae8e68f2198ddc4d0ccc49884455e9a52411422988e68af05c05c1e84d711e6e25a116d66b22cca6e15b2c822100321800321400321200324100252288c8826713154f2a4444448aa68862c010f4c8466a296f52b824e72a1730d614af864cb97750f33c1108000949222100321800321400321200342288888244ca6af0e73926f9890eb177224006d298a4b636c9135428f187416c6f194b2d44f164ad47734c11080190c00190a001909001a1022220111000676549187b246b4673983a54b521129059c73a901648ab2568a3747361a8c03b0479e088400c86000c85000c84800d08b1110c3a088b343cbbba3b2cb1e618298144a93a350e4035850941e4add23a5cd34c25a909d0e5cf044200643000642800642400684088880444000d8d530523251890ed261e95c58b064c2d69866408d16a1ed962d8e91e0d86141cae784aa8ab51749118f926cc2ccd2ea44555086e0240876cad1730406552d14826f6b2f8348372f86f914a57950110801a0a00110a001909001a1011110220005654362cc69517573987a47b631629074c62990158ba32458a363b852a84071b96122440051291420028949230400512886000c85000c84800cca42400512924440051292420028942222228aec88886644448d4b20a612433143884760680502ad2f7194f8b512d7074aed2ecd69853822222211338baccd199ab1501082b42549539849b9ba565a9b0c0b2c3d5e410dcb2a5b0be4ca0ae4446ac62aaa2e8888934804212d0490c4ad614eb886e2eb3671542d2771674ed2506336f281210058988400582800b44800444400444200444100442800442400441800441400441200434000b2c000b50400524800bf2a866c6004226a87240d306ae8e0ec14b0e42c85490ac32c5374b6690f4e818400589a7927733239541166584c6502104377c53a6ac0b198637952478ab293854528b194b681469940c0802c4b02b335199a8a28ac43a4db28109231b599e3d640043c04ab0a14dd0ca12bd5cd63a55b8ad44b060101624888889111065a9edf24cd0d941440d1c8e11498c22864c9adb15c625e05b26eb2d52a162ade66066666432241333155583bb57a89802108546b22a638a05975671793c4ab8c9b7a721a94acb413599e086000c85000c84800cca42400512eeca810c866a6230ca13332eaeed9540424690f20f47523614610b658d48d8b44916a8d62f31683877483bba9b1118b2b0a22d153dcc3b810822a1bd14c338502338ae35c49c8c2d5a9549c42498b5e4b043000642800642400665202222011100005757451b559647c4c3968a3432512b0c2a98199015b8467a37458b248761a63b370caa40110c8044400019d8dc5f0cf19a1668856d1c4dc18a1229c224d96898aa5d0d506e950ca42da58006543224333366757727898466021174850728036a95a3903695ab41876c45b921a8ab436ba98086000c85000c84800cca42400512908888800011112a2a4195ac4e2b22cbd51820c06094c1db14c812d9bc25322db3d41c3b0b8e1b2e1500aeee6a4462aa3288895152ce04210c46f4594a9214808ae326d70b92390d476d304e6e3692418040589772738283a951144488a86502109a637884ba40c1b44952c796b5392ca563b571863195790010d0804440000cdda15c88e66e1669cad9204a02459205c10d3159eea56acc986b16f0b01ce5821800321400321200332ae666233036aaced7482942caaa84cd14064092c630a6ad180f614ead1734e597491258258f73087592f5024886000c85000c84800cc100150a424005129244400513404446cc70e8b0f0e8d332f29540422ac0538d546c169217094af626ea970278906f8ca5278b1738000000110a1b22a39db3b9a4d2d313883994492d8bc821c352b8c2559b1a8a59304092c248022222200086c8686e13772e91454cf6a36c0730b01032926b4e4c6c94e52ae480d8048a7924000000088aa1aa2a191e2e23dcbb5419084d8dcd310c04ab39a45d23ac1b511aa3d8b94322ca00222228a4000088e68a8ce06870b34ce242d0a006506f008f2b6d4529476c764f34c34527752c10c00190a00190900199bb98b96632335597747763b134464290120465ab7613405ac7839bc1a826298c3ba6189515743257a0086000c85000c84800cca42400512022224440000a8a8e536af6a96b072d5465282e4c065013220b6c6e9508b6d14e6f024d8e68b0138203bab328a220999d45a1cd3810939832bdb1a51861838a5c14d2d095c4c0adcbb2b24c47043000642800642400665eab2ad0550c95150c62664d704445e02580b20ea671c41a2e2854d92f1c91689d8ecd916dc9284aa804922180032140032120033290911110800888ababa2cbb3215a59aacb451da931810ae04c04c892db3d421b9da5024063d3651a0d3d2060eee864862662aaaa456f5112042ccb28e5054700ae18a0f43316c26d56923949712c9876b2c33333219209998aaac194abac4401084ac234d129c385c62b18e59ba54d5cbb8a155cd6258bb4c0430006428006424006644444409000008c9da5d70860dd5059662a9d1ac4920064e424049f114dadd60a91908e962d94c1ae8021800321400321200332808888044000159610d1dd8c9894cd25eea05309c640e06992640949da8e16acc506d719e10d82167866664314233325555a956678501209a734691635b0c87536278ab9a198712a849b44258a90086000c85000c84800cc83bbbc2c2a4cab2a51cb2a1b59999910090a54c3cc549b03995d03ab260d44a28db463935c6121d5d00430006428006424006650a2220a98888b33bbbb9ada4a19331829044d3239a0b5c83083c0a9e54c15cac159959e54c56563cf06eec46aa66662928b0af52c2e0420cb088eab26f2097486c34518d372d4a43530f05759720124000122000121000194828004428006424006652120028914444415311112363666365a498722c05207964675412a80a106b129b3c78a385ca9b795cb387cb8a9a40d55554c884ccc51111c92222680841d19952494e942eb10dc5f2e98e606a5ed868a61ef27225841400221400321200332aaa8a044ec86ecec80ce552cf332a8804227290b450135481260ed479630ce79631484d78a76b193402491a5a221b33199de49413abbbc24c95109a1d28288148a3e34b990460b3e35a42e3d491d2c5ad5cb45320d94558043000642800642400664c0ccd11105985d555661a421a9dde180848d610e529d9d401314c0624b2ad9dacaa646e2b262c5d68021800321400321200332044440222000686ca92b664b04a88af30f4c26c5224809528192246af16d48d174e0a702f50d6f87401999a9a4c5220cbc91121293bbb4ca4241ab0288338919363a4c00d059e524b5bcc52e315c2e5365c0a5d5504840002510c00190a00190900199366265892933114447777774c5a14350210ac6b67a7634081844b39a2bc53825839ab189c5a2bc95a0105000885000c84800cc808888198001132a4ca5b0ba0d8c2499533b428c9e00c292d480b3da452a3d042591d3c1e3934c09142002894886000c85000c84800cc100150a424005129222002891111113623877559b466236644940250739164341750c589b1797b268a329c38a464b8acabac57b9e15c888d998c545d1112599dc084159cc9a99c9425e9120c572628ee462ad60726890f16d240000000111154545431431c47597ba8c2601912098369a80154876b3248537a263b5a72536a941109111999860c55554ccd521d42841e0890eda261432596cc66891ee285cee6ea18da5c564a58218003214003212003324c8cca86e44486872ea7072332e8d54a2005262c6b304f750b944a8393700c68c0f1390e2d8f65594010c00190a00190900199484800a250aa928b1308899393ddc5b2caa91a018434badb2a0e23a0cba29c60495591c5033cd360c3d4d5cd000e6a8888e622e6b5534cce04246c30a148c14d6309208e79652b076b390f4a84d0c2b182033322aa8a20999d4d049c3010941ac3b529b2318029a80cd3945a4095cd38dccdbd23c70910c00190a00190900199400000066a645130ec264667699770c29344eb006c3856352cb8030984f34aea8d948f0d718b24ed3c283331a91aaaba2424bbb53518108a34bc33c1329a0052053d1cc0e5d159c162cdb9aa5cc8043000642800642400664044440cc00089962658b05f21951a5ea970d1464c41508ace40991e28559ea0e0ad1ced3021a6021800321400321200332611106ea666c4888ef2ae9304a8ca024350d690ef06960078813739424ca4ad52f3627592b4d3022180032140032120033040054290900144a488800a244444458908d88c9dd250911d5414c2126851515ac1ea6dd84a8dae1e4e30a69ad4eb247231e58333333569551144442558021076846357a35901404736cb2879a95a2b821698947a8880cccccd48946451111d4aa240841d6118e98ad6429010de471e29ac66971e198b15e32e30455555422144133339a857750210876365822b4530a034517b9a8468179ab7ab96299168e086000c85000c84800cc922112d32aaa1d1cba9aae1d9a414b8804532092b5ae3cbcddb151cb08141a150648d20c5c54cc092488a00008840008a2c000024800024200024100042884800c48a3a221add8998a932c2c1aaaa4d325121c41839008a2cdb60a460345855a993cb561533ce463d9363adcc89d45a04240062529111534883233426473a48a6c6659857301205571a86135093a0ab4c269b782947ab784bc661948523cba81a0a502091ddce1a14ee9d9555a580844cd525c15ddada42820acf12a4a6ea0570a850e2921b26684120044c00004440004420004410002c000a42400042100024800a24200a24100a22800a22100ad294c52aaaa2226888042072e74aae832082c10f704d2c4750e4cb88e7054b2836d0412400012100012080019442400625248000000888444595d91c65dde598ed522968ce01d89850a0ac661a56acd1d6d2b25167189c0a70f12c690562223773514516947877449990210836327b74590649a5914a86168ba5415a3b82ab73a8c5961ddc99e48c4452115ad26da0e5408414ea9ef0e054204d5e58930ee8a1d9a52a2d09f1a85952583525559683333114462abb5735860210ab445bc8736013849a5829b676a42897c2918b57c16739a092002c90802c90402ca20028a020289200289080289040288a002888402a8a0222a33338a9d09ab381092381a4d32be303dc45095c48c594aa8b1d49a45b4d2e1c4042400624c889a5d84e8c5551255266a215aedd1d40840e520a660ec15d0c54eea1b1d2adb28571da09b25b05d69024200024100022100033706eeeb4d97770d15242622333130ce88eaca4080662e39925654b092a574a6f78d121952d40902ec78950d760120800114000110800194884800c4a4a222215ddb1c4d04d291e66650ccd5118084955a2730c250281eaec12c6895b0689af2b0dce1f25451a29802222201110004546474425672893a7513246168028a8017847b9536a9a4669b0514ba3075b960444444000088951599d4f22d4ae61d2a8d404c0084a18e4a2056d1da8e5169e599081e70f1ae66824100a22800a22100a320000002222868c6cae2c2aec8f127448c403220a8f14d16912756ae6c536ab36ef605446ea92c1090018932228444413315566756557b69a6786480210398b254923705546c18c9ba7376c8ba9147a269c831aca4084800c48819989110888002c4e6644b5c2592291cba553039e1328ca980cb482a6541a5d3c2c390b9431b40d852045000044200045c88888d918d67223244e2ccf21244695de29932811404c88d9b1cc5c21ec2cb2252ad5d6e51aa69721a9a4662aed8488840004a4849556cda5ccd0e69a04e68cca22088891e6c415031ed4e1e14ca4409c32da705ea52ad861a9d069721af09aac02120031291844d160d0910995e1e9dd9998d6216c04824e145e185226c1b02914a9ce4966e91c71a6e9cce4b2a8822100a1206626042400002ae908d92b99651354c69226853018e46a11136ea2eb6c4e744d642e8c0eb281090018946c4446aaa62662c8f31772eed4e929100420874856b44698a0d014a83930c2cf952f834d124b6f07744110805090331302120000154b822b33bb69879a66455322370b248508896a11475a9479a5176132614941221200312800000105088884e1e65e0c998972ed12596a0edc25118ac4d324215e8c462af15cc5a918421d4a2ce8822100a126864a6c4c223288aeeeef136cb0042066a886f8d43608374f37050cb52ac519324ead1235928109001893678422431331675555556a68444378021086492852634067cab71acb91a9b73596c925ca4c1b39c084800c49a9113331999aaa2333db549888c5a501083c4a5133118caa026453e2dbda4d652e45ccc13d09ace0442000251090018900000021112223548b2542295785bbc13976a45bc0231902b135c990457a633487a686a17184a684cba4084800c49a11103ca999a23b282bcb3332bdbd201089acc5100311de225351ba5c564bc50db64dc134aac5ce0442000262a0ca024de444d2551dde6508a911214cc940859aace1c00a051ad02b0e471698e2f1656f09e2d71f056aa84924951c222508b14d51cc2aaaa8a9a442199a1235b00903d422c8c2d1bd81d0634263495bc93db62d90c4dbe3c9e35904240062524b466e282902ab050c822834b1849540640f49062986b4f214c1730b96c52e5196cac7632f8f64d33c1b332191218998c2bbbc2ac44010839a923392b1c548485340d4ab8cdd2628b2395a1cc5c8000a486a486666aad0f12d6eaa0422eed28110186b4d33946ae54c8305742c588f9694a77202aa9ab31b1113c1a404a44a44430090baa31a832e141d041585d38a49b8d5b55ca3d64a165ca042400625248cacc66668288a2af26444b6f50aaa0421114ec47648ad2126148b83530ec2f7948e339664cf1493c1b9112aaa98a18b234ab3bb33010819aa212ab91b605bd3550c4bd8c4a55a0bdcc49441d48008684022200006642a36c9176ed14aa324822ce166e516e0704b49372c7446d528d2aa9920019898109000028a4261199e2abc4dd331289b11c02dc228244a3d358e4a93a10d3e3c8b5bca092212003129232b33199a122292bc9cccc88a42aab809045d334898a2bc985629655c3b1543e23d96518b1c22dd5010646664ab10ed288ab78c8a2604210cb2e788a902134924d6f94263348e5578ac77502cf20339112c1ab1b339a204445bcad30108caa01945c13523b005d4a0a9cd5b8d2b9da4e42b9e34a04240062520560c4d11108996e66595e95ecd5e004818f21e24e92c090eb196e6a05eb1ad46b09dcea495927021200312f4eee88b3252c6d0886286306aaa4460240f70d2e8912b744112c63174b862d5198c482f97458b381090018940222264a0000646d6d6773125898ad5094eb22436b218a8d52064918cae4730f6c879250e6e2134091012828808a01c432b8a224c3cd35a920142b8a5249c49bdb50135189d82cd39db09c608928c8b56b58aef306a2aaa6d066664488ed4024137188b570a64e0e40692370d54d03398e2d7034c5278f581240001210001144240062450511214c4ea8895954d5553312490e0c1c8045ad1667293020a2da94e1e9a6ced9e6adce0a5c6f1aa9021200312c6c8ca446a8a2268eb456c90d02cb0a04206f752c448ac02e1526b912f5731596882b94d078f9738233333349596448a8222229a865678841495705107cb1328963480ba162384bac7b745691965ab7c9ca472aa084800c908000896493152a2541a1b9ba2a21b3199b8902881430b9252b5184e3dbd994e4520adbc8c2b5cc565cc4e092a2429a63bb367823913433322721115766404501865a3bb2961808b0c635c4ab9757c49a9a7279c1876ca8084800c4a17323156b11186594565672882442573004ab5936b8c1487897c1524a90cb6b23909ab2a364ca9a1588895cdd4d58d1d1dc25a290084615d8cc9dcad6a4190026a12c4e2e46ad692312ada3054324458a355763918128843b1445356902701bc7248aab54096ab1c356874832ca996cab96c7196a00cccccc99ca8adee049048a2a2465569d0114049964ca320a42e56a0ee9d1b205ed92b11e5871d59e80488900144a445000044800044200048800a85160000124000122000120800214905000848a22220aa98888b333c661be6243b194a1bd829053262ab48a430358850b9e5c514c3dd614994c5ca9bc1d14dd90244444208822220660117778e7385290f34a8a56c8e43861063710138b48c720f6d4ec74c4ea8a634d482414002128504a0f8a703288875527549250aaab2ee042c68e54f140a88ea1407236d59105278c3636d93856ca279754082221019811100883331088de1ca43cd28aaa318c1420c9c405a1bd16483db53e54b039a294db4e0490000488000482000652414005129212002894922200289052223643847a545846949997aa021186529c6a036507b9b87a49b1348b7c13575aca23963c48b9c014888d98d1e155525a621e80845194ca1da82940daad1e26c68e69205dd7260919cd32e640111111000436435430525343879a602b153039858b0864796ba2c3267459a746170a294ba92000000044550d51950f1cb2dd65eaa048426c56598e46016da1288d1b14e288d0adc2ca0d1a500111114520000464743446c697839a751214858092805704673a5929463ab3bac6127a256709600000008884445959615265586d8e10ea89c82588460a6060194e92de55ad268dd31cdc14dd6f2683588289ca36335554406246577b680211450384bc53795830096ca21b4627ba1ba287b4c9a96c39c120a0010939894224133316655ab7aa3c3b955bc402108b659a2335064561b46a87c8c17b9a47124a2879487c5a20408881cc04441902cee445ddd4a296a4d9d0adc45e1a20190ca56e42ad4d7191024c8e57125024100022800022100032924a2aaaacd5466f311368c4ccd24ee92846a20608e4ad0cea69430b6383258116f56721885570f6d9490797541a1114aaaa989a2233bbbba4a335a81081a4413aaa11b0622b453db548b0d4d98d65c13d4c98db4e00222220488000466598844666b6b2f1534ca4c2468700b02708b0496d4f392ea0f752c388ea0d6f3c1b3332c5cd2245bc58493c32224bb2aa9981089ac2302a0231e3a81c4e5950bd953e493e0e515ccc1ad5310caab29773264cc9501373546ca48a68a60242f0e6b374b2500c1340e8b964d468319962c69596ec5914c1140001120001108001948c100144a482800a252424005120000002444222caeca52a702cecce77309464a02c4c03652f23720cf6b0946a715788e9195184698eb4822a2121999888aab3c3d5292cc010821bb2531ac8c05289d2315be4d4394c5a95e349c40e5b4b00444440222000cacaea8f24ad8ac7087543824ec370102521100ca7496f2ad69346e8792e72b6f3800000018a20998910be5a5c14bb9e45352922822a481b94164c409b492a64d8d33b0d4b85ab09bce0a6aaae6ce4446886d14f548829126aecae02410952b4e8a501885566ae32d78ce76335127962d9184d74c599bbcb4cb2d9ac311313318bc119a24ab80a01450bb48ad9e0523815b2e453dcabdc650d4a64c2412e53090500084a484800a244888850d44450d90d14d10a988e2e5e00169891cac6c265472a50f1e9618e1edb28232999ed4727005366044437155374885769502123467168468054a509a0371a29b673b9851a2b9b483b8e00888804440015151d15e0ec925a0daa84b049c61018564220151ace9e514eae59cf26dd89e501499516661314442a67a45984360530269219a69b14b04610a23a758cb35c8275b877288c79412221000129249211111146664444527964238472772ccc9b0350a681476714c9605b0a172cb3a9893ab52389b2a386852c9aa048888840004445d1a626649115c82296980cca581244a00dc22252ad95b1e96d5cd119ee4c56de70122222104411110309c39c8b7392448b5a63562cb4b2124083188036795ac9a37754c609a75706a9e129914223a508b2adba3224e12dc2e60d401081ab3922150e0288619c634d3dbadc1ccbd5b514c458cb5200eeeeaaaa2cc8286ad140d730eca04246b068f4b6ece00b262c965351453730948739702d892c2286664414a27258595444957873555662013028316447925c0686b9253b89c187cbac1a7ba4973b29aa41d1dd41a14888d11a81991dd556240484d14cdd81e4962910825a072ea06dab224e5ed96ca6a584c650688882cccf250e8aee66676576c8c0a2048326e86cd7181281744d4b02f3136a598352b055958f4800922011980001093431a223acbdc5654bb28a31a084e5c0844139cd0adcba9311aad91a3e34b09433c4429abd4a3b39999919b130aaa8c220108234dc1a2b528342da3894c65d195bb663d4951a60cbe5530f0aaa97866e64c9600d26acea450a8ac024270f36a18e654490148a2d2f6c30935396d6b15264953c1ac223d63d4cbabd00513a92b333221981089ac232002cb1aa4b1bd1448e5d165ac93dc5c1e564c4f04820042524140021228888826c2422eeaaec6eee9972508cc0640b8348f67828ca0ec0a307925775124d51372a750d655144441c4430bb3324a2ab08a2a12a9300901a2d9c0cbc329855366291bcc0bce13dca48dbda1564b1488898aa70676d700af10cc64448a8ae0242ed91290ac640c14136acf390e6375342ae8b5046f733c110800094488ea872d2667918c4c62cc8ab08886e624a002f428d12a4684f0f357875610c2f812b37034ad7707954c4aa2aca33b4189a303343299988a4a3c010951bde2b01c48828cdd3a65142b41654c5be1a2be3d5cf044200025112165c9d49aab09b89a1998931088abcb238228414b11bc95a8d03383c9ac23e55d3425e654bc58dc0b65509088888dccba5ab2d2a192ab331c44d181381b3c90ad4b5c0634a40a9b3c25592a6164d6559bdc24e0eb0a6af530e64c952ccc10a4ee02428b0866ac160eb4c4f2118334948386596d67285711c3babba151a244c5ca3192aa888a23181081ab54c3ce298830a65d432dd391d464b15c4c2d3dcb089100144a450800a252460800a2524140051290900144a491100144ba2aa89999bb3ba243143444253a12800a32c51a138c9421d95c50b584e33de4d00d49dcae0e3cb4f0888886aaaaccc230ea4ef2804206ae68eca90c3002a14d19652f46e54d12553731463375200199998112a4523a452da4b20108c2db9dc14b84b1b8549a452e0b3c324d28e315162a33dc904444446666caceb0a6aeee8cc082106d04f26c4ce16f4725196a8334a3093579579283350b2809111108000888aab834cc26339459d303994c029094844238ab5ba1cd4a55ab23dd35a1e0abcc08488888400044455d56195499d2662928d80c95c0a464c21c6215ace925e56ad9102ddb2cec65e6812222214401111766832766a49a57cb02344231680a7a69b7853805639398b547015b78c120a00289c7c9c66468b9b858544144351933332201207a65c46abb30a20378517cab9518a4796968218429738a218a0dd4a9d54d5992aa94221d9a4084514e4e2aa19581ac00a6f0dc52c9245ccae2711d296e50492395174444332356566466651997555012034781649635a08984a3519ba728627bac2ac98bc7c2ab9e0110c8044400019d845daee59a0e69485490461c1920a29c24da96da4e9d0d2dd4ec941d2400052435643333558666698a7550211746740660b358b9ac835729841b921a2b8a72c4c53a920a1a209cde48884ccd4cc62904514101a5c4a0deac859d456964d822cd22e5adc2aa7118a725017777639956645852648823522961300492377891862c1786ac54b93a082abcba50498a54bc96120a00289484800a25211111000022224343826b896cc37967aa503180c129c45729904675b38a3b6a4758640b85a5129a140888cccde21d9d8d1d65408450ed98a8d4a29400e241d26d86a1a55e906ee68a521e2822222335375785a5353847204106376923378710b8a96ba5bc461951c49ab898ac412a8c0011c8d154cccd11e162a65d100845d669821640d2daa8e410a16dc59d24860b2e62d58e24057283526655357740aaa78766690211458938a6705640b7560293c81b4b249a132b894cab394123040051290500144a4240051284444451eae4e61edc88888a565d9014c1a52049ca65832a5b2cd591e29d692f0e0e15146aace327000242388364654546755542402117385905984689b6b053b7ac19426a973ca8b173a7c68e026cccc895999ad11555a529cc0846a5220d48900d25d02eb2244ddd6ae720b1eb2d6ddb24083333315542884245559414773a012065b9635a588709a7b42cb16892417aca9cb6c37426a941919985de55562268c15e5110cdcd59580488d1c0581d14e22902256b04ade9a6cb31eeac50e62967836616a15333322444979978c5a247a7a012045cba695c34823046a71c958b1a7586bc72bc8179b39e1248505112d604ccc995954d5550d90890e8c1c806add15a98ca42ca26714e1e5b2da632871ee1c6a2c6b29042444442002222aeb7137792ec691274ce08056a042c410e310b26f74992ca68b46c8e6e28b280911110a00888bb3bbc344521d2e348593a210c1053c3482b9c43299a5b2cd809cb43014f0a6cb46664488c6ccc0f0ea4af2f602428b1480cc06b8596954f6632b0f63139059728cb05373c32bba80cb233421a18189dba52aabb3b00911c4d2298232bc5c051c8bad5e236495d0c95c64e35c4f04490b672777670702c8662b0222eacb24800ec28e4731639354d6246b08c12ef34a18b5918ecd793c12400012200011490500084a4240051292428000424000444005322222226a86666a8a8510b76440e0d35030d22656944e746b4816f2c8af20d71094ad30ed92422100022080021400019762663729775114455021035743659a67840140482a3c869b9285a782b159a31a8211040010a0001090000c999919ab92aa88a22b3810822bb09c4d4aa500a821b96344d595c39b4d364d4425c2085000084800044ccc8cd5c9554451259e2c08411d590ed28d468064115cb1a26aca8de62da4619a31620354555322331344987aa676690210936415a22536780709b4719b58aab684712bc84963c901945554c4c599861e64ccd5161581081e4d854e8d19702e2b1c6ca269b251e8ae892131c9ee5063666231272235377727786a63334262015098ab467182308c0b93651c94a7298ab54a1b59bc4599e1115110ce64dde8a98a55e8c92208885d1d4de81441a60525a62dca008432e9315dae19ed70e2b2ef24588eab8 []
private def s3 : State := ⟨[324,7168,802,225,31],(readVec13 [0x448222110888242821210848304142090d006403081820c086012c01440a10501248122090848222811208844302141090520288,0x250124090848224092018c04442211101848422210908282841220850308144091500a405082821408a014c02441210901]),(selectMasks 0x7eff9c3fffdea730f80 initialPairs)⟩
private def t3 := readTree 40 0x801a21200812924450000448000442000450010448010442010c66a2ddddea1964e9311111488c55462259dd895008418ed15cad9500e1c3262871a2d4d186b161cca6caa72c4eb26e022400022100022400822100842667709509334a8e444c46a66e3488b108840c20ea26490773440a819068b0cf358d36e42ad74d6f90334f95811080409488840004b92c19220ad3bb331a235adb8e62cac44dcb41908000c24a5b1e24b9e34192e540d84953ad15bcd4ac25bd36580442012442000466265e099dc520d5888d555461991d280840d20e494965e02980d1a25ec6adea546e9b128a558c6d280221000130272a38e2a243768068404412180ae4a706d52ec908ae50b3457571220e46ca9828ace649816e0c33748244440363975119670a668a99a88ab543b954777602125334683970814107ac09acb268564acb87392cb57b815cbb602621d5dd9a692adc890219215d8da6d94a80844ce12099c099641f2cc2632d68529a6d232694aacd2972a04ec2c90b04884aea68948e2eeb0a726d50ab3472d00240c6ec8b0f48b20e7006c433956b8372834571936d9545787702d2acd4623253c1c88a01b1c3ac333c448bb009121a9a8c618a05cbc805543d964322959be5b48ad5a533d509242554666e932422510b102362844f54b66c7104480c80ae350662525403521184b6d28f596ac92c7976ceb8b396f6c114000112000110800191111aaba697556b00003927bc98a9132632846751106a2005358b33169825b74b6ac409c482ac87954a40111966225dc4e6d55540dcc611d199d511808498ce115e0d1c1942b2da44ae9c5e8a56a26cd272da46eaa052e534f54d0866ea8888a4462aa312d8b316c0420c66f28b4490b20700b2e3970cb42d884f56944f7862d754110800096166c17b1c12133033206402090b293875aa445663974882929838107235460b62957b47b510ab9c26265111e2ecd6150911498d554465996725d808420cea5152a6d441842a609af28dd58adf09eb321c4e31eb0 []
private def s2 : State := ⟨[324,7168,802,225,31],(readVec13 [0x42821210848304142090d006403081820c086012c01440a105012481220908482228112088443021410905202881420940490190,0x90848224092018c04442211101848422210908282841220850308144091500a405082821408a014c024412109014482221108882,0x2501240]),(selectMasks 0x7eff9c3fffdea730f80 initialPairs)⟩
private def t2 := readTree 59 0x6400006200006200299400d2214002129114000112000110800122002912003110803112002b9444200682800442800642400658000049000048800048200105050011048011300001120001110001104000b0000d0a000109000108400092000c91000c90400c8a000c89000fcc6000042400042200042080026000241400041200041080022400222200222080221400221200221080240a0017902134390a8604a671957079758421632146583a6215a4258587b36a0920000910000904000cad554c1b3e33ab3d8393393222199aaac0108a1ad021d0229cc5a8339648dc3934c58e1454e4dc5233de54044200c2511080009a5657469167aa38377773b33b5529b868ba4041052157393c75a0a903651b684c296a4298bc7ac428321bc8ae088400c86000c85000c84800c88401c8840018b2120411bbb32aac3c42bb325b8108a19ca40035bdab64a82415d0992548dd4b3c99429d3ae4b089100144a450800a25221229942aa889b32bcab32345544c4dbc5010839b22e535ad0809835a1c13e4dd149c25e3c92e3e240d5cd600448ea8cccea6a6714d33294e949570ee0422cb604cf12ce07260ce8b15638b4966391564f2468a7974812200389941764a686494c3656633352452577801208a3576ba369709a0c7645281c791238ba319b54b284c9a0105000885000c84800c920000910001483bb1a4191a122ad44d2acc33c18090b263bd1c29bd005aa84a4158e4b14a0db1d4e41d24b164c12888ae4e2ad1554a6aac6cd28626ee5516042090e68aced6b213414e8278516ca43731984ad694703594c2445000044200045000c44200c84cdceaa6998851160ac88dd5254c622e971601c4190cc969e18ec12242316f20a45255f06ae8a499f2f105aeb82210002210062288c87312e2644f466c684aa4893250560c20ea628652b6692052156e50d8a2ed1579092b4d19630f544292a9c99e452263bbba2b122dab099943cb881084331abd993d2a025039e35148dc40cd5e5caa3448a455d509114000112000110800122002912003110803112002b945800004900004880004820008520a0010903331222111000541451945c45b4589a6a320318297173008299254cab67845bca86786735bc60478a218e214d54ddcd99149e65221540846114e28166de30181ec0ed89e852ea485258b12e690dda50248000244000241000320666cef0b16a8cb4eca22aed2ec6880024528e6742e300870188ceb94572ad5396515032d592b7094011080309937564781aa39376666343355527288ab4c70410526156a63ca5b0970c9129847ba78429bba2b38c812b9aa11220028955c9a2c234a676c441b6716388929586a57950130824b54a265a8c072085691873abc196b43aba1c79b374ac291e61621595ccd91941e4de865e5259808490d4c6982019b2c060ed5e0aa6f1e6cb12e329055e4e78 []
private def s1 : State := ⟨[324,7168,802,225,31],(readVec13 [0x42421090608284121a00c806103041810c025802881420a02490244121090445022411088604282120a405102841280920320188,0x904481240318088844222030908444212105050824410a0610288122a01480a10504281140298048824212028904442211104850,0x4a02481210]),(selectMasks 0x7eff9c3fffdea730f80 initialPairs)⟩
private def t1 := readTree 203 0x801a425000224800245109000894922280012240012210013292460400225222100321800341200121200332000153024002824008a40002640006610006a04002604006601006510006501006850002848002842002450006448007e64800054800114200124080054080114020112200112020120a00060900060840050a0011090011084011060013c810921b043b00caa0439ad2424a93b1a2b48bc98943539b298d3ab50610006608006604006601006510006501006490006484006482006450006448006442006430006428006424007e616aa9414c550550c0a5ca18e9a50602c9e9ae96026e9851d4420c52dc04e12c1590e20502001302003300803288003280803428001424001421001228003224003221003218003412001212003e2b10c828aca446eecee0240a670e2d4a5365480f313168d548c32ac6330862f568a54f1418040194400194040192400192100192080191400191200191080190c00190a001909001e10084366775115849679902124350960871961ab793085a2c43b487b65ab865c3a8341a58e0a2000ca0200d0a00050900050840048a000c89000c88400c86000d04800484800ec800002aa0a191c10dd93dcd3539a02aa0a4bc1c34c81c15d630b93c0a28b11aa38812b184809181000892522924acc57ba8884111ba77544439683017023921a1cc7685430824a36b8c695c7b36b945b51964a7b5aa0a0200c92000c90800c90400c8a000c89000c88400c86000c85000c84800e8800000a22191c13922bbcad5359083a821499cda49b432d38909b423dc0340388e241c5050100685000284800284200245000644800644200643000682400242400744008891614d8e5a11111008454e0c11c95a9ce6e2412e9b05d9e56ae0da46aa0a5d15a284604002252428001424001421001228003224003221003218003412001212003320001a266666642cc2aa88888b248a04210ec69058d120ad8e8e62aed357116334ce344b3465733572812400192100192080191400191200191080190c00190a001909001c95222365759184449896980210537429645a60a743598c7b13a158b677136898294b3ba8c10a00050900050840048a000c89000c88400c86000d04800484800e4c2911b40c2baa22224b2101081ac3923543d5ac3021ac9598d389cd30adb4bd59349e5460490006484006482006450006448006442006430006428006424007259488dc59855511112612808424d5c91c99e6d4e811606b26e18e85a1e6316a6caa0daa30224001221001228706673522b7738c00444a887672d5168d336042eae2612480274972e1073518cb82ad48d7158eac509596ad60110800894924844444732556492e000000162c9199708c8ea69d9041b0c5520cd96dc255caae11e6320a531806dc9a15caa82210032180032140032120034202222460004a50f07858ce83092c950b8c3872010f2a77202490ad4e704f4e26ad66548a54f2c11080190c00190a001909001a1011112300025284bb5b35153c4976a840418379096a54990125b7a863862a437c25728136109613aaabaa53d45b4b1b1991b8aa8b2222401081b3929e6552ca5b01a2c0cde3cc55895c65149c2238dc5104420064300064280064240068400d5d8450d0d5d99999d622408494c690199c62e626a818d61ed152e1e8cb250d69e462384911080190c00190a001909001a1110111ab9ba4a58230333445862097c6851362bba32465c12a4108793597485a496380c76c896088400c86000c85000c84800d0a12aa908b22199bbbc3aacd28108324c1abcd8e2181b292e3545cc0d5b9544a3513c524c70442006430006428006424006840d4cd985191966a199a55ea008494c690d9e42b2681e4c18496dd53205e0ad12ce2632e38221003218003214003212003420222240004650e50e44ef82b28b4c610624920cb47132024e8d50a7168ce994c256ea771c088888ad33415ba0000003255b3e642b41accd923883009b1a4399e0db12cd3ac32512cc158455143a52088c849170b15066172a58672d6c948d052042eae36990072a15566681134c42eb34ac304f8c87362aed4c24924912aaa2db99cdc5b613088b44c2aa1c3b90098123a8c8ca9ae152033a5c33e54941dd64e5c2354d5be1c55404300064280064240066619cd4548919a5ce66465d9d54c804810dd2245a495818eea2e5eea15c87150ea071932d50aa260218003214003212003328eeea2a848cc710c72cd0f0aa5402408702ec2ec8ae0c770927173944b34ae427537596b65133010c00190a00190900199011112400023268b4bcb7063844973a65571b4980312349914263a7c8562b8a0854a78a5026a98086000c85000c84800cca31112aa0a1b1c4553ad3c3ccb8810821a995295a4c035cc321b8c5364d24a8b89b5e2be5cc34c0442444e9296d998682888caaf535306ed202a07104492f68b47781849142ce672aed7302d6f4f8ad7154c2220222667c68657110111a55577c483063a9bc0452173a9583875132691024bc54a69b7894b0a2c468a4086000c85000c84800cc99999aa22112cb3b0ad443cc280905b3a41d39a390132525ac30d5cbca8dd431298dcc64c8074668732ef0aca4c44c8550ab62ee7696a0820c46265734aea158e4f2d6a918a3913587093773030d8f4c1e099dadad2e2cc910aaa99a323d3c0b34c1020309b99311c53465cb512a4885c643a055a450be4dcd3e54091120009108009144424448c8f50b1926828896eab2ccd507335002a0704492c594ac70ce190963394b42f67394cf6729796eb15601109115a3baac1c9a0a223cacb33541ccd00a81c13124d13ce1ab38345b8e251d0be5cad35e46255e5c530442002252996799885551ab3432225754143366a8a0210439592a8925460a3bc6176abcba7431b87a287c6451c6a40cc8ccc8451d195aaa26959d96d11640841a8c50e9e4c5ad5f0290952e61a2dd4aa5e12ca2607268792aaa4477b98563363355141477c7021063658a3c4597a598037c1289b8b4952b4642ba19b879a088888b20d4f2edc444446ee959120e0e4d5025019d9c84e2c4d922900631d66a2e69971cee56a4ad315eaa8492492491101110abbbc5d8e08808895aaac561521b4ca4010b1de3a9a5ba9e1895034c5b53aca5345a60d02a43854102aae382cc35235213321614e0640d0a68e44cb38b0cf91316c20a4c68f421668749619484562e93c2488a53393ac2d433bbb8ab33111a2009021a98bb2bbb4829649a50e45cc4d2b59455d98e565144cf0e94e8b66e630d5044d10ee8882aad240206ca684ae46956cb72594d019237134937839530f662b33c122222c189abb2b9431bddccd0c43190081b4523d5a1cd93414da2b38640d398ad48e5acd2a5c2bcf0a88628c4aa4ef072d333366e6ab1590d0e0240696293136a740eb2d18558d6e62574c294f50978c46eb4c24a6a4ab68cc932ee22222313550ab0ce60480e734a2f78d5012ac6f6918c534749658d8516265970f3441ab8bd19994cb4353330aaac1a3980903a51a3b509a904d5ae3965cc3418de2894c5a43b24c4b065244266688d2b50b54a492b10e602812ed62542c73969061472b0d456eb744e990c24af18f2c189088bdc62ab24b21335452cc3cc3a43b182812508b4b899ada9da265410634bc05145e3e49535d2bb530888088b1b1721f10440446966119098c1604ea6eddd8860e894d1d24c4b1c42256d1a96026182b01951c2a048880889ae116ad4440444aa9ddca0cda66c011485db0e969e0c4ec842253161926a159f181d22603573318854516111116446339b024095567231a884953a067163a794b978a2a6792bb588e0888899055559cd9d59dd466628c0412259509a890ed64e0d19e82e461eac8572a31e6ea381329117755646a47a266644c7758c149ca23050288116b746573435aa38c20964179b2cb0a682b9b958aa812466666595775158331555772b68844418b83020419a63737676c4289b452b109ca89c7ab081c5ab9a2bca8220889251ec55a98cd8cd5665d1e1e808418d6508de54ae40530e19ea2f2ad51eac708e9505a6a6822022214998815110111c45bca7605b4309357a96215a829548a3c71cb06a4256846b78b27798649e2ecaeae525545e5dccd8cd51dde261a0a215d808418d2ace22dd5d80670ea6309692dd851728a45b1306552b012400112910a0010949dddd9a221566650895d5051a5d8ea1a0a696808410cdca1a26128169e4d05cb2d51872ea86d970a4db0d72eac06733a9a865a48422575414366699a26b570210438132998664705a463a72cb9b97581cb57238c9154aba6222209965c6ae50895d50519d8da9ea659808410cd60a8a25d180690e15c6f2ad925f246de94e6d94ef298769955777184a442468115756388a27969b02104335948597719087b43b62ca81a69a265bc253c6381aba81998c508a5de16126c59d550dd206a55109804820d4daf119c9501f1aea1e46995086e6a5ee4ef28c96b2a0492492467470a4930d0342223364912b26caab34840e406c862af693160ca227912cf4589790b4cf0978e756b52d958120800114000110800199795887a74766044437361635860212543194a870a0801865473b625a9197bb82a463b93a9569808a00008840008ba124453ca9999a91b4b40bb54295010822b4a1e461ba028c1da535a964b8d3cdc310ab39e48d3ce11354cc910eab6a46a4822ccee6ed72f40420a6874b8d5302e0f0ae8853174330d664d384cb526836f4442220cc42d9999a89bc3b33bd5828bb5d48091523421bc81ab05849e25bb28d14bd6465c892d26345d2d30d0d1268c936ae644f6e26630a8b6a934c0420b08704b968874150ced234cf858ea3517297258e6e335482410890f1350d0a66c6aa22e8e8c0f56d6d2a042468a6874eb942a0c02b508ce5753916d052e6e9923379550043b432ba9c3a199baa0a4334ccdc3010921ad081cd05aa359d234394d65cb8ae45cc3e58aa564d08ccd5228826b92508f9788766f464af004206ca92c474f699018d1428f24b0762f6352a4b530b793c2491240001208001140001108002174443a8779635552577133146660210543845ba79736064756312ac89bc817b29a2a598193869809040008840008c2223c8d3b3ab91299bb8a3301082a1c2a1511b4383249b38cc55ac3c8d34d491c4a8dd4704500004420004655995d6569200890cde199d62c084518cd18b08c0c2819f295ea26c5214a6e1c6a61d16e2486968774443a5523324515766786a02105349163779645a0bac6a29b8358b721ab372961458a96180a8e4494cdcc0cc985dc8ab0311c612e2825598f259d5ee2d5e4c90145db28c4906532aac9466877aa8419665257486767396628175543402103543756a424b99a569417b9c8b1a3521b8a267a83c89ba421ece1632125a5a291cdad46d549898d1c04811d4de446155270ea71e189269ccae11972a85ae4caeb290 []
private def s0 : State := ⟨[7168,802,225,31],(readVec13 [0x3041810c025802a01440a105042809240910484241114089044422110c08504241480a2050825012409103201880c20540290144,0x82441120850308144091500a405082821408a014c02501220908482240512088844222090a084842221090608284121a00c80610,0x12809204842411204900c60228111088444122030908444212105050]),(selectMasks 0x7effdc3fffdfe730f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 6 0 s0 := by
  have h6 : Valid 6 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 6 0)
  have h5 : Valid 6 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 6 0))
  clear h6
  have h4 : Valid 6 0 s4 := checked (dict := table) (targets := []) dictProof t4 s4 (by decide +kernel) (knownNil 6 0)
  have h3 : Valid 6 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 6 0))
  clear h4
  have h2 : Valid 6 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 6 0))
  clear h3
  have h1 : Valid 6 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 6 0))
  clear h2
  have h0 : Valid 6 0 s0 := checked (dict := table) (targets := [s1,s5]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h5 (knownNil 6 0)))
  clear h1 h5
  exact h0
end SupportCertW13_H44H141

open SupportCertW13_H44H141 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H44H141 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H44H141.solveLeaf _ initialCheck_H44H141 SupportCertW13_H44H141.v0 L hsize hlin hL3 hhas
