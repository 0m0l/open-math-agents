import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2` (`n = 13`, two intersecting 5-blocks (all 5-blocks pairwise hitting)).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H2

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

end E19MaskW13_H2

namespace SupportCertW13_H2
open E19MaskW13_H2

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
  let o := m &&& 7680
  let out9 := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if c == 5 then 20 else if c == 4 then 12 + out9 else if c == 3 then 4 + out9 else c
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

private theorem b5h_encode :
    encode (univ.filter fun i : Fin 13 => i.val = 0 ∨ (5 ≤ i.val ∧ i.val < 9)) = 481 := by decide

def startPairOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [481, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 481) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 5 a != 0 || (strip 4 a != 0 && (a &&& 31) == 0) ||
        a == 31 || a == 481 || !(compatible 31 a) || !(compatible 481 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 481 p) || edges.testBit p))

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

private def maxRank481OK : Bool :=
  (List.range 8192).all fun a =>
    strip 5 a != 0 || a == 31 || !(compatible 31 a) || (strip 4 a != 0 && (a &&& 31) == 0) ||
      (decide (rank a ≤ rank 481) && (rank a != rank 481 || a == 481))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank481_bool : maxRank481OK = true := by decide +kernel

private theorem maxRank_481 (a : Nat) (ha : a < 8192) (h5 : strip 5 a = 0) (hne31 : a ≠ 31)
    (hc : compatible 31 a = true) (hhit : count a = 5 → a &&& 31 ≠ 0) :
    rank a ≤ rank 481 ∧ (rank a = rank 481 → a = 481) := by
  have h := maxRank481_bool
  simp only [maxRank481OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h a ha with (((h1 | h2) | h3) | ⟨h4, h0⟩) | ⟨hle, heq⟩
  · exact (h1 h5).elim
  · exact (hne31 h2).elim
  · rw [hc] at h3; exact Bool.noConfusion h3
  · have hle5 : count a ≤ 5 := (strip_zero 5 a).mp h5
    have hgt4 : ¬ count a ≤ 4 := fun hle4 => h4 ((strip_zero 4 a).mpr hle4)
    exact (hhit (by omega) h0).elim
  · exact ⟨hle, fun hr => heq.resolve_left (fun hne => hne hr)⟩

private theorem solveH4_2
    (s : State) (start : startPairOK s = true) (valid : Valid 4 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 4 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (cap : ∀ A ∈ L, A.card ≤ 5)
    (hall5hit : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁.card = 5 → b₂.card = 5 → (b₁ ∩ b₂).Nonempty)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 5 ∧ b₂.card = 5) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hb₁₂ne, hb₁5, hb₂5⟩ := hhas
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
  -- Build permutation g mapping b₁ ↦ {0..4} and b₂ ↦ {0,5,6,7,8}!
  obtain ⟨v0, hv0_inter⟩ := hall5hit b₁ hb₁L b₂ hb₂L hb₁5 hb₂5
  have hv0_1 : v0 ∈ b₁ := (mem_inter.mp hv0_inter).1
  have hv0_2 : v0 ∈ b₂ := (mem_inter.mp hv0_inter).2
  have hinter_eq : b₁ ∩ b₂ = {v0} := by
    have hle := lin b₁ hb₁L b₂ hb₂L hb₁₂ne
    have h1 : 1 ≤ (b₁ ∩ b₂).card := card_pos.mpr ⟨v0, hv0_inter⟩
    obtain ⟨w, hw⟩ := card_eq_one.mp (by omega : (b₁ ∩ b₂).card = 1)
    have hv0w : v0 = w := mem_singleton.mp (hw ▸ hv0_inter)
    exact hv0w ▸ hw
  let T0 : Block := univ.filter fun i : Fin 13 => i.val < 5
  let T2 : Block := univ.filter fun i : Fin 13 => i.val = 0 ∨ (5 ≤ i.val ∧ i.val < 9)
  let T0out : Block := T0.erase 0
  let T2out : Block := univ.filter fun i : Fin 13 => 5 ≤ i.val ∧ i.val < 9
  let S1out : Block := b₁.erase v0
  let S2out : Block := b₂.erase v0
  have h0T0 : (0 : Fin 13) ∈ T0 := by decide
  have hS1out_c : S1out.card = 4 := by rw [card_erase_of_mem hv0_1, hb₁5]
  have hS2out_c : S2out.card = 4 := by rw [card_erase_of_mem hv0_2, hb₂5]
  have hT0out_c : T0out.card = 4 := by decide
  have hT2out_c : T2out.card = 4 := by decide
  have hS12_disj : Disjoint S1out S2out := by
    refine disjoint_left.mpr fun x h1 h2 => ?_
    have hxin : x ∈ b₁ ∩ b₂ := mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩
    rw [hinter_eq] at hxin
    exact (mem_erase.mp h1).1 (mem_singleton.mp hxin)
  have hT02_disj : Disjoint T0out T2out := by decide
  have h0_not_T0out : (0 : Fin 13) ∉ T0out := notMem_erase _ _
  have h0_not_T2out : (0 : Fin 13) ∉ T2out := by decide
  let S_all := insert v0 (S1out ∪ S2out)
  let T_all := insert (0 : Fin 13) (T0out ∪ T2out)
  have hv0_notS : v0 ∉ S1out ∪ S2out := fun h => (mem_union.mp h).elim (notMem_erase _ _) (notMem_erase _ _)
  have h0_notT : (0 : Fin 13) ∉ T0out ∪ T2out := fun h => (mem_union.mp h).elim h0_not_T0out h0_not_T2out
  have hST_card : (univ \ S_all).card = (univ \ T_all).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_insert_of_notMem hv0_notS, card_insert_of_notMem h0_notT,
      card_union_of_disjoint hS12_disj, card_union_of_disjoint hT02_disj,
      hS1out_c, hS2out_c, hT0out_c, hT2out_c]
  let e1 : S1out ≃ T0out := Fintype.equivOfCardEq (by simp [hS1out_c, hT0out_c])
  let e2 : S2out ≃ T2out := Fintype.equivOfCardEq (by simp [hS2out_c, hT2out_c])
  let e3 : ↑(univ \ S_all) ≃ ↑(univ \ T_all) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hST_card])
  let gfun : Fin 13 → Fin 13 := fun x =>
    if h0 : x = v0 then 0
    else if h1 : x ∈ S1out then (e1 ⟨x, h1⟩).1
    else if h2 : x ∈ S2out then (e2 ⟨x, h2⟩).1
    else (e3 ⟨x, mem_sdiff.mpr ⟨mem_univ _, fun hm => by
      rcases mem_insert.mp hm with rfl | hu
      · exact h0 rfl
      · exact (mem_union.mp hu).elim h1 h2⟩⟩).1
  have hg_inj : Function.Injective gfun := by
    intro x y heq; dsimp only [gfun] at heq
    by_cases hx0 : x = v0 <;> by_cases hy0 : y = v0
    · exact hx0.trans hy0.symm
    · rw [dif_pos hx0, dif_neg hy0] at heq
      by_cases hy1 : y ∈ S1out
      · rw [dif_pos hy1] at heq; exact (h0_not_T0out (heq ▸ (e1 ⟨y, hy1⟩).2)).elim
      · rw [dif_neg hy1] at heq
        by_cases hy2 : y ∈ S2out
        · rw [dif_pos hy2] at heq; exact (h0_not_T2out (heq ▸ (e2 ⟨y, hy2⟩).2)).elim
        · rw [dif_neg hy2] at heq
          have h0T : (0 : Fin 13) ∈ T_all := mem_insert_self _ _
          rw [heq] at h0T; exact ((mem_sdiff.mp (e3 ⟨y, _⟩).2).2 h0T).elim
    · rw [dif_neg hx0, dif_pos hy0] at heq
      by_cases hx1 : x ∈ S1out
      · rw [dif_pos hx1] at heq; exact (h0_not_T0out (heq.symm ▸ (e1 ⟨x, hx1⟩).2)).elim
      · rw [dif_neg hx1] at heq
        by_cases hx2 : x ∈ S2out
        · rw [dif_pos hx2] at heq; exact (h0_not_T2out (heq.symm ▸ (e2 ⟨x, hx2⟩).2)).elim
        · rw [dif_neg hx2] at heq
          have h0T : (0 : Fin 13) ∈ T_all := mem_insert_self _ _
          rw [← heq] at h0T; exact ((mem_sdiff.mp (e3 ⟨x, _⟩).2).2 h0T).elim
    · rw [dif_neg hx0, dif_neg hy0] at heq
      by_cases hx1 : x ∈ S1out <;> by_cases hy1 : y ∈ S1out
      · rw [dif_pos hx1, dif_pos hy1] at heq; exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
      · rw [dif_pos hx1, dif_neg hy1] at heq
        by_cases hy2 : y ∈ S2out
        · rw [dif_pos hy2] at heq; exact (disjoint_left.mp hT02_disj (heq ▸ (e1 ⟨x, hx1⟩).2) (e2 ⟨y, hy2⟩).2).elim
        · rw [dif_neg hy2] at heq
          exact ((mem_sdiff.mp (e3 ⟨y, _⟩).2).2 (mem_insert_of_mem (mem_union_left _ (heq ▸ (e1 ⟨x, hx1⟩).2)))).elim
      · rw [dif_neg hx1, dif_pos hy1] at heq
        by_cases hx2 : x ∈ S2out
        · rw [dif_pos hx2] at heq; exact (disjoint_left.mp hT02_disj (heq.symm ▸ (e1 ⟨y, hy1⟩).2) (e2 ⟨x, hx2⟩).2).elim
        · rw [dif_neg hx2] at heq
          exact ((mem_sdiff.mp (e3 ⟨x, _⟩).2).2 (mem_insert_of_mem (mem_union_left _ (heq.symm ▸ (e1 ⟨y, hy1⟩).2)))).elim
      · rw [dif_neg hx1, dif_neg hy1] at heq
        by_cases hx2 : x ∈ S2out <;> by_cases hy2 : y ∈ S2out
        · rw [dif_pos hx2, dif_pos hy2] at heq; exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
        · rw [dif_pos hx2, dif_neg hy2] at heq
          exact ((mem_sdiff.mp (e3 ⟨y, _⟩).2).2 (mem_insert_of_mem (mem_union_right _ (heq ▸ (e2 ⟨x, hx2⟩).2)))).elim
        · rw [dif_neg hx2, dif_pos hy2] at heq
          exact ((mem_sdiff.mp (e3 ⟨x, _⟩).2).2 (mem_insert_of_mem (mem_union_right _ (heq.symm ▸ (e2 ⟨y, hy2⟩).2)))).elim
        · rw [dif_neg hx2, dif_neg hy2] at heq; exact congrArg Subtype.val (e3.injective (Subtype.ext heq))
  let g : Equiv.Perm (Fin 13) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
  have hb1_map : b₁.map g.toEmbedding = T0 := by
    ext y; simp only [mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; change gfun x ∈ T0
      by_cases hx0 : x = v0
      · simp [gfun, hx0, h0T0]
      · have hx1 : x ∈ S1out := mem_erase.mpr ⟨hx0, hx⟩
        simp only [gfun, dif_neg hx0, dif_pos hx1]; exact (mem_erase.mp (e1 ⟨x, hx1⟩).2).2
    · intro hy
      by_cases hy0 : y = 0
      · subst hy0; exact ⟨v0, hv0_1, by change gfun v0 = 0; simp [gfun]⟩
      · have hy' : y ∈ T0out := mem_erase.mpr ⟨hy0, hy⟩
        let x := e1.symm ⟨y, hy'⟩
        have hx0 : x.1 ≠ v0 := (mem_erase.mp x.2).1
        refine ⟨x.1, (mem_erase.mp x.2).2, ?_⟩
        change gfun x.1 = y; simp only [gfun, dif_neg hx0, dif_pos x.2]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy'⟩)
  have hb2_map : b₂.map g.toEmbedding = T2 := by
    ext y; simp only [mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; change gfun x ∈ T2
      by_cases hx0 : x = v0
      · subst hx0; simp only [gfun, dif_pos rfl]; decide
      · have hx2 : x ∈ S2out := mem_erase.mpr ⟨hx0, hx⟩
        have hx1 : x ∉ S1out := fun h => disjoint_left.mp hS12_disj h hx2
        simp only [gfun, dif_neg hx0, dif_neg hx1, dif_pos hx2]
        have hm := (e2 ⟨x, hx2⟩).2
        simp only [T2, T2out, mem_filter, mem_univ, true_and] at hm ⊢
        exact Or.inr hm
    · intro hy
      simp only [T2, mem_filter, mem_univ, true_and] at hy
      rcases hy with hy0 | hyout
      · have hyz : y = 0 := Fin.ext hy0
        exact ⟨v0, hv0_2, by change gfun v0 = y; simp [gfun, hyz]⟩
      · have hy' : y ∈ T2out := mem_filter.mpr ⟨mem_univ _, hyout⟩
        let x := e2.symm ⟨y, hy'⟩
        have hx0 : x.1 ≠ v0 := (mem_erase.mp x.2).1
        have hx1 : x.1 ∉ S1out := fun h => disjoint_left.mp hS12_disj h x.2
        refine ⟨x.1, (mem_erase.mp x.2).2, ?_⟩
        change gfun x.1 = y; simp only [gfun, dif_neg hx0, dif_neg hx1, dif_pos x.2]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, hy'⟩)
  have hlab1 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_map, b5_encode]
  have hlab2 : label g b₂ = 481 := by change encode (b₂.map g.toEmbedding) = 481; rw [hb2_map, b5h_encode]
  have h31_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hlab1⟩, rfl⟩
  have h481_in : rank 481 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨481, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hlab2⟩, rfl⟩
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
  obtain ⟨B0, hB0J, hB0_eq⟩ := mem_image.mp hfirst_mem
  have hB0L : B0 ∈ L := (mem_filter.mp hB0J).1
  have hB05 : B0.card = 5 := by
    have hc : count 31 = 5 := by decide
    have := congrArg count hB0_eq; simpa [label, count_encode, hc] using this
  have h5hit : ∀ a ∈ big, count a = 5 → a &&& 31 ≠ 0 := by
    intro a ha ha5
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    have hA5 : A.card = 5 := by simpa [label, count_encode] using ha5
    have hne : (A ∩ B0).Nonempty := hall5hit A (mem_filter.mp hAJ).1 B0 hB0L hA5 hB05
    have hnz := (inter_nonzero_iff (A.map e.toEmbedding) (B0.map e.toEmbedding)).mpr (by rw [← map_inter]; exact hne.map)
    have hB0' : encode (B0.map e.toEmbedding) = 31 := hB0_eq
    rw [hB0'] at hnz
    exact hnz
  have hcompat31 : ∀ a ∈ big, a ≠ 31 → compatible 31 a = true := by
    intro a ha hne
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    have hAne : B0 ≠ A := fun h => hne (h ▸ hB0_eq)
    have hfit := fit_label e (lin B0 hB0L A (mem_filter.mp hAJ).1 hAne)
    simpa only [hB0_eq] using hfit
  have hsecond_mem : 481 ∈ big := by
    have hrf_big : rank 481 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h481_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases ha31 : a = 31
      · exact hr'not (ha31 ▸ h31_in)
      · obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
        have hne : rank a ≠ rank 481 := fun h => habs (h ▸ hr')
        have := (maxRank_481 a ha_lt ((strip_zero _ _).mpr ha_le) ha31 (hcompat31 a ha ha31) (h5hit a ha)).1
        omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hrf_big
    by_cases ha31 : a = 31
    · subst ha31; exfalso; revert har; decide
    · obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
      exact (maxRank_481 a ha_lt ((strip_zero _ _).mpr ha_le) ha31 (hcompat31 a ha ha31) (h5hit a ha)).2 har ▸ ha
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
    · by_cases hsb : a = 481
      · exact Or.inl (by rw [hfix]; simp [hsb])
      · refine Or.inr ?_
        obtain ⟨ha_lt, ha3, ha5⟩ := hbig_bnd a ha
        have hc1 : compatible 31 a = true := M.bb _ hfirst_mem _ ha (Ne.symm hfa)
        have hc2 : compatible 481 a = true := M.bb _ hsecond_mem _ ha (Ne.symm hsb)
        have h := hcover a ha_lt
        simp only [ne_eq, strip_zero] at h
        rcases h with ((((((h | h) | ⟨hgt4, hdisj⟩) | h) | h) | h) | h) | h
        · omega
        · exact (h ha5).elim
        · exact (h5hit a ha (by omega) hdisj).elim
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
    have hc2 : compatible 481 (label e A) = true := M.bs _ hsecond_mem _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 481 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H2

namespace SupportCertW13_H2
open SupportCertW13_H2.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0x8765cba9432018765cba943201cb9a875643120cb9a8756431208765cba9432108765cba943210cba9875643120cba9875643120bca9876543210bca9876543210cba9876543120cba9876543120c432ba9187605c8764320ba951c876ba9543201c876ba9543201cba9867543210cba9867543210cb9a432187650cb9a432187650cb9a876543210cb9a876543210cba9876542310cba9876542310cba9432187650cba9432187650cab9876543210cab9876543210cba9786543210cba9786543210cba9876534210cba9876534210,0xcb9a876521430cb9a876521430cba9875634120cba9875634120cb9a865742310cb9a857642310cb9a867541320cb9a867542130cba9431287560cba9431287560cb9a876541320cb9a876542130cb9a865743210cb9a857643210cab9875643210cab9875643210cba9867534210cba9867534210cba9875642310cba9875642310cab9876542310cab9876542310cb9a876543120cb9a876543120cb9a875643210cb9a875643210cba9786534210cba9786534210cba9867542310cba9867542310cba9875643210cba9875643210,0xbca9432187650bca9432187650bca9876542310bca9876542310bc9a867542310bc9a867542310bc9a876542310bc9a876542310bc9a867543210bc9a867543210bc9a432187650bc9a432187650a9cb875643120a9cb875643120bc9a876543210bc9a876543210a9cb876543120a9cb876543120cab9431287560cab9431287560cab9875643120cab9875643120bca9867542310bca9867542310cab9867543210cab9867543210cb9a875642310cb9a875642310cb9a876542310cb9a876542310cb9a867542130cb9a867541320,0xcb9a765843210cb9a587643210cb9a857642310cb9a865742310cb9a857643210cb9a865743210a9cb875643210a9cb875643210bc9a875643120bc9a875643120bc9a876543120bc9a876543120bc9a875643210bc9a875643210a9cb876543210a9cb876543210bca9876543120bca9876543120cb9a658721430cb9a658721430cb9a865741320cb9a857642130cb9a432186750cb9a423187650cb9a423187650cb9a432186750cab9432187650cab9432187650cab9876543120cab9876543120cb9a786532410cb9a786524310,0xcab9876534210cab9876534210cb9a785631240cb9a785614230cb9a432176580cb9a143287650cba9865732410cba9857624310a9cb432187650a9cb432187650cb9a857634210cb9a865734210cba9875634210cba9875634210bc9a875642310bc9a875642310ba9c4321876509cba432187650cab9867543120cab98675431209cab421387650b9ac4321857609cab431287650b9ac4321875609cba432186750ba9c4231876509cba432187650ba9c432187650cb9a875641230cb9a875641230cb9a867532410cb9a867524310,0xca9b875642130c9ba875641320cb9a867521430cb9a867521430cab9786534210cab9786534210c9ba865741320ca9b857642130]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s19 : State := ⟨[1538,481,31],(readVec13 [0xa805202881420a0850228094019804a0248122090848224092016803201880c206083021808c015802a01480a205082821408a01,0x2841410920488242114089044421810a08483101840c10520288142094049024411808a0449900c406103041810c046013005801,0x88444122050908444212105050824411208503081440920449104842411204890444221110485042421110848304142091044510,0x1110]),(selectMasks 0x3eff79e3fffdfe678f00 initialPairs)⟩
private def t19 := readTree 676 0xc020084a50400050200422940802d40202d90000550001548001544001581000180801140801540201550000548001d4400434980413d20000ca0002c90002c88002d02000501002481002c80402ca0000c90003a90005a88005c82000481002794b0100030080108ac40001c20007c1001032851000050801048801c49000048801044804045000044801209420001220009210009220001210020a100291200011100209100290a0001090020890028c20000a20008a1000f94904402d21000111000510800510400511000110801108801d08401d090001088011048041044041050001048013cc42000422000c21000c20800c22000421002411003c10803c12000411002211005a10805c0a000409002209005f98822020250d990d550ddd0e65ed9aa608004094519e955a1dcb1ad8924e3055ce2706e9690e26e4ee8623066789b3bc73c563657365a6594441032108a7ba41c918642b4a656729a8b75c082a930652b7887492354a010c20000a20008a200009200389200029442800025228400024400124200124400022400722200722400072920a00009444433332222a95957895b86578100601c7a42313b4223a4b12a975bc6895b8a6c7875ca95867bc6483a61a5648888cccdaa2d15916500451c1ce32480c9a40e4aaad96a61ef0516ae1462e9ed1e195294a6889596656222244737984a841038501672972a6cb12196478a50b9c3a80c375b54a63bb4a73b459a092000490800452008888801d099112b3a9bd9b45ada119995313a083aa048a495c629e5e508bd19303d44b2d4c5bc0324da54b4561952050800048800248800028802685d5dd111aaaa658ca50c954c90c9040e1805f19ef05169ea26456cc09a170ca0172dca6ad92272e289290248001242001228007222007128021124013629331b22213a9cd913bb9c299432082c980cd5b3da21bb3a60e0d9062cd42c04d59a95631645cd4521500e86ec86ca86b0ab51136d62009440422eead0d0a4b795748737098c4f26d374f09524726eb282193a1952292a2dabb39cc8801b904c453ab0d0e2ac8b8a19354dc1d943512565c5cc3361a4a085200044a443002c42802c4512100b09449000248800248400265226662838735945377465546243102c90a91a67cb85177189b623405ac84c3ab232089b549ca7b853a0104405849c141a121929ca4baab2408023100d38c4de22c4ac4ca9a3155bc51ab963b55d9bb563591c9068486a4a65072d0c8f28a2068c4036e28cb6b3590b92c684136eb6610f458f5174ed2d4852412200092100091504c48930caf54aaa7106446920306ec18f624a08900a5348517358e32778cd432f726f6986c85342192393a9429baac54b0803a1904a51a28dbe0c0b8d2b944b1c15349544a35b29b5ac4509443a1d63331cc919a93a942a3a88392209504c1ce630b40ca31902dcbd53ab5e283ca2d41dde1b4e10ea90a8ea84539954c767130200b8640c34f78d34227050e8b36d91286ecf684a94d3664a928287a822333444246995285271005a6301a9bb412933144c982c75ab667b8789ca5679b5324920910998954cddd25204019cd486da8d1e1945604dc929661ae02502ea64de9e90a082140402140162352cc5244e88b084a714a70a64710802b4d216e62c9005418924b6f174d924368e2a78f706f7598d4544249124000921000913222444536535555428382942410087618a9625c1489bb91a732ba67890b9a607a3c5476ab7c239c09080044a5313b423124199ca222aab38831429048ad51e0ba18ad1e23043ce15cb583d493cd9d5c1a4a0310032255550d90c88d08ccca15915d44019c9c26a254ec58709845cca12a6f2e26a922515ae25ecca5024200114801922b36a8894cd0e66664444a8c820130ae03242a648846ad6750d95372f8d6b8f1549172f9087281240008a400991322244856575555423372824103976491a06259143bcb871620b3a98c0898b765467caac5294112100b11100b90c00b10a00b10a00ba934334857956468222367444559975100762021bc326113a94b65378c9ab4b879aa65b8c57ab89ca43a21222804c12746ad2cf2b1044446a6888d52c200f1483709264c2c62e84560d378b418f2b9174b4f9738e6530555534b2c64242246629c99b880321a93db10d20bb650da564ab845948193ac1cab91922c8046695684850eeea4446c6cc2008b1300a2d46f8384e38f6468d2b516d734a8ca6f128471c211400011200422889000088801048801485000084801044801461000051000450800451000050801048801c4900004880138a20800a22000221002211003a10803a120002110020910258890259420001220009210009220001210020a1002f988400084400184200184100184400084200482200782100782400082200442200b42100b484000444001442001f22042a068c5152ce2862b50512c6ae8128eb0c50ec0864b4ae906f472e022140001140051120051840001440011440006288900004a544477786662322436b49558ba20170331bc426a7b906704294a85cb3c321859aa8bc651598ac2ac4a2044812ca100006100acc91113a3db2b2ba42c998800a1c11d13c8bcb618a95822b44d02d4c233ce542a1d4355b3c70224096490002484002290042288042a4d554a49ce111114e0d440859ec29d51848c510914d6421a9dae0a7024de2a2a5edb194e38423000a22800a22400a659619d11c889dcd58d122d66c8d805c1606aa59f0118090e09d6c4a6b0c5966a2ca68eceb216710e78118005114005112005332a8ea8e44eef04d2b34712d6200686428c32f545252c4ef6b1580b6d08a0716c956c6b18eb2821840001440011440001240071240005288500004a450800048800248400248800044800e44400e448000e51dde560918cd8998d111c9544004aa6e1d86a519cd604d0cb16de94324e9a032e628aa326f2d0e70222007128f3887368d8c4450aab366664033510204ee46a0a58a60c92a2d14e7897533694ed630ce908e73429ad39113a511a2333314ac9a280881c33dd2a481304a4b139645a1d40ab9d658dbe52c1dbcc514e049000248400245000e44400e250042248042c5531161a08ca4c8cd099d1554048119eac50e6a2cc094315066299cc9ee6866dda25db2eaa10e6042900022524785310eb56b6c8852f4506aaac66c2042c8800b28af1263463064d3698f8cf5657144f2b518f6d9274425329999a143942a22354b9100b04c2c1be34019a10155a350cadbd48bb2896428dbce4da14a0428080428060469e092512a2c5f3062a8a58cc8160c864416c30d12882c9285d8f2559e12256d9c9a5cc591ce582c7b46769752333495866824bb3401109278aacc36065b356097c82435195a71482cb89ca23b549c15514ccc90added2699a8c8914d4e80582e6261cd5c80c809adeb065d2069931256b206a1f25970a7848450000491200009200289100290a00008a0028890028c20000a20008a10008a200009200389100389200008a00808900879444000424007421007424000414010411010414000114027112027284000244001242001244000144005142005f310800108800308200308800104800f04200f048000848016842017028000828016822016908000888002882003e44080c659d20e8960a5c44d15201e4d5a1d8150ca689da169a51d9691c01120101284480145200045080044a001c48801d4a112013129089013924000922000921000914003912003911003b948526523325322364554310004a871427c19ba35199bc236b978a879b6a326c7854a867ba2396044809c91000490800489001c88801d4aa11a123b13bb1aacca08004148895bc552bcbc9e22b45a9ca5d1b61a4dab953459c622c7022404e49000248400229002644400ea49948cc9495d91550d0c40011d06e0668cd6462d9ea08da9e26e49a8cadf19521aa6b0963811202911202724400124200122400722200712801311201382e7686ce6b5124aa4c82000c5065562ca2b52ad634ef8709268f314a94e51848d07368f180890028a100089100399649648476a32372b66958587935b41000322158138b8a3136aa5c694c5b425798b4ac97749bc2bc67a210c20000a20008a200009200389200029442800025228400024400124200124400022400722200722400073288a6d10c4e464685284e8aa20007635086ae35170e624ad28f8cb56e54d673890ead359718c4938111003899c67a73355843a8954a4bb2521092a81046c15879413c55b3042c98b6a307627b368a652cb7629a0a1000091000491000051004d0c2b2233bb4cb19219299219208103ad39b0d65a2c8bc548d9186455ad9182c654e323dcc64b24c02480262558a110d9d5de4c94d1610dd198c4002086ad8a505099e86732d52e5e0e994e2af2ac9cee61a714a784290002252464530acad7468854f10b2e6b64cce20004682f6498334c8313590caf4656912af977068aed7878d4b4412400092200090c02510a01ea132246535368554233262741000547187a25a6439196a1b32687ab96bc9878b54b7a8b93290109cd9e1d9d160d49996a5a29040020c96ec4a1aa48529907225d0d595e62f2e89e8ee531cca586873826767233456884a5539ab100034241a713592b9198bba647b23a985ba8a7279465c5c6298222319550dcde56ce916d894a59d0840c991c42a21d4706569cf2a4daad014aea6d0e1ae509eda0a7842280002240084489000088801048801485000084801044801461000051000450800451000050801048801c490000488010448043ca22000221002211003a1200021100220900820a00020900208901c1420001220009210009220001210020a1002f988400084400184200184400084200482200782400082200442200b81400081200441200b484000444001442001f2204062eb450832b48ce2b09247512ead280c704f0ec0a864ed06d526e021840001440011440001240071240005288500004a450800048800248400248800044800e44400e448000e61194d89095ce4d09d95dac40812e2b30c6cd28484e46f159c22ea525a2895d9c1661e2ce690e60248001242001148022222007432aa474892c6e4a8c6c6820c0e4f302a5144a3236ad4b2618d6f0680f974c77128f057085201420001220009220000a2009a1622388743445b457992610405351ba2c71872979618934806a5245073ba6ab968c2793629009200049080048a001c88801c4a008449004d8cb41bbab2992a12a119908284a13a3489e3d60a98b8c19305c23b2954c520435bdcb5cc1c8085200044a443002c42802c45d1954dce60ce91d1a5a09149ac4249c843158d4551aa8626cdd88322e81e9260eb22e6f152f1ce7021404021401622b2b55496568728f0eac6c204086f14ecb631536362a2a90046c48d316ce0652eb46648b1c243299ab29bd3321a19294d408193920852c52d9b38b8e4c0194a455e4bdb25e4c4d5b5e324a199676f0c64a4b94933092f4ab082060ec82c51852322f08b536f5076c6a9505780d46e52a864b34301002281002a8040299a04000a0200450202850082894000192000790203290400090200450200b50080b640001620007602032604000f29620000e10003d01019602000601002510019508019180413d20000d10003d1430800028800228400228800028400824400e2480002440090510a00010900211448800048400844400e448000444008a521000111000510800510400511000110801108801d08401d0900010880108880c88480c8a10000910004908007cb2a4b2a432a3b2a5102488194d45c153bc60d933881cd42a3509dba32c38c9d065989abb480648864aa6546514eb4c993890d0b542062e0c4e8e38b95630b7268130d8a4760af2914572d4d316f368d5022840002440012440002240072240005288886666444552b2aef2b70cb502004c0f828e7062484827752af78d12b174d8f14b972b0d578c693441222119994412d44bb255322b2c8800b380dba4519d4c41e59265abd1acb65c4a93e5d15acbb6124f08610000510004510000ca44280002511200009492100011100051080051040051100009100c88900c88500c90900009080c88480c8a10000910004908004910003ca11b211b213211b0812c0833d658c38cc9bdd2029cd5c121842d49922e3b43dae2cc245048400224950c90c94c9529e219555111c40859820dc632a572d06a4ae81e25948ee9d2825cce5ade1b11668533624254754874846a55393720142b60bc13420253a30835a19786b48a7bc96c7a971698a9b569c1d951d951d1d950888b272998ea204306d426cec860720a9a09d410ee69a0326d51a8e51e6a0c8d16802375234423627b499955a7486a69b71001540839591c45b818cb2473a9b63c2b6a7a26c8c28763ab54a40ca10c954c90c91d6a91121999d6b2204086e418dee85953245a28f2c1ea54a40d5eae0b19226df26d1698488480444a4444488866714b2ad16f14ed92f937421032a028e4788846795450f20b96d6c0f08b0d567356caed2a5481593a99ab2da3a2aaa39231b438821c31405492b098c8de0aa401d3b5cc5205d3cb94db456294c04444b4ea66896ee6c8691112b122002ec723504e96e507048a1396c0b357946cb9378d34ad6e5342274426623853865553374aa679910017420a8b451963c1a55249a68b732b76cc98a873bc99b329a1d951d51d1d90888b222ece841c5a6542d8e886060a6a1e410ea15930d5ecd1658e88d1638442802442402245111998888cccd5ea62f32ac9091804495e024e9181af0b1ce1e52ad456e5aac49e262b165d528e7055544432237a6a399856747a41004832218b95a1495259a3067a87648b90c76b3987662359228400c8c0209c8ac40001a04032c04000c020044284900004880108a284000244001242001244000242004142039214000212004122039184000144001142001144000142004e28cd0c8889a5e9595650d1d8c05802294d608916dd309a706a2d25871ea144e611a9e86de62c8de6833332222444666689501700472a36a223463439ac158b719b587ca8b1c75a969a55c648c115119dd8e20a0ee926a31a598ee49dd404400856509a9d219211aa61cd6ce2b16e4ab1ced4a6d4eadf0ea03933526682aaa5b547b467226253c767c95a0113480873520640a9a7819ca56b276b83c41bc495c278b9bca2b013b391d92423249adc151131b2a5c32c1a63808800bcba15de32154595ac54e1d44bb1aa62cb9d629d34ad415706ef050ccc6b68552b668ca52a9470e420022090af8d5092ced552ae77852a970547646e9734596cf344180413894b10000708001e8080cb0100030080114a1240001220042250800048800248400248800048400844400e44800044400824405030800028800228400228800028400824400fe53333111122aaabca2bca1c18089185436101305a9b522bcc55e48da1e450ca3d465d259bc3da9cd0ac684448ac750ec6a02a8043313840419350eac634f70c635168a6a8cf1349746f6c51421840001440011440003288900004aaaaa334c549a19911143e32439b808b1202ba9d931381e060cd3245d39ca45e0d645ccdbd325cd1d0049000248400229005828805684cccd15551a91108889600698a5c244d00948c28d299e2d66462daa1c5aada326dded0e304f6887246cc46670ea92aaaacd4e030c04836a86a120cc8e6522f1597251951834f74b256f946f343bbaaa994d1a4913334b3b3a808822190c33a82950329cba5c155cc651b5c4ca45d1c392c8099f10d2a29909cede655254e5598d0e2a888400496244a8d306aa5881d71a2e5c32d0e165ec9232e18dee9d6b8274a3a988256456356c98722342943011a017b5408ba9208c498762435756c93ab5ac3c63b2767a8a010a20000a100209100389200009100229424000422004222032284000244001242001244000242004222007224000222004122028184000144001142001f310800108800308400308800108400904400f04800104400884405090800088800288400288800088400884400fe4410840dce5d5a0864558924d961d582091ce1d810c961cd91625a043080002880022880006599a569d222254f109d09d0cc40284898da2728e0604df092e696c1e695081d16e4d9532d5a50332995569a8824692757841001473236351718b54cc0746a2bab89670a524683928ca58c14020144a60400012940202d90000588001d8400410a9040001294020a250000648001e4400410a540800025620000e10003e08008510012e02000502012d01012d00412d20000d10003d0800859430800028800228800024800e248000228020228000e522440002240072220072240002140102120102140007290800088800288200288800084800e84200e84800082802082202082800044804a44404a508000488002484003e555551110cccc88884182862d50c5094cc4908d15f022ea581b2a61ee6dda2a1f2ea595ca40212010124aa6488650e6cc68f154a8cc8b74f0a208440334b0c2958cecb6c3249672f91660f318151366b974f366b54228400024400124400022400722400052920a00009464c864c864c8649154eef2a2004a12d0f42a2f974ae362e76490b34486d3178d75887930cb88734242000222000a22000122012a155554444333222103066ba7152144352349215790ba68c089c6b7a97828b976427840890094492a9922194d191ccb3208013383d0ac8b232dd8e442141abd25c91d43544b9da3ad31a3c7090800088800288800084800e848000448062c4c954c910ca64c8408dd9c401461d294652ea10c921a568a0d51da6e9a2ae1d96a610155514441961768bc9b75a4bc7a32120802635849473695483519cb7a047bc60abac76c08a9a1509e10a400089400391492444800e44400e451200051100051040050a001d09001d08401c8a00c48900c48880c48600c48480c49200049100049080048a001fc91aa11aa11aa12a0810354adc58d38d60cb461b9201bb540124c3a9b5e4a364dd33c245044808c44408c44806244406243006242406248800248400244800e44400f44888a0e50d52290e19440d158069c8d2644ad5c68ae2c2964e26deac1da0d196a5da54a302220071288880c48600c48480c4920004908005491aa11aa14212a3c433348811bad3804c0d8b5e448d8b12d23c5999652a34bd25d39cb21ac90444062430062424062484002848889550e90e51ade5d44251da01cc4ab1566ec4a484d8256a2d2a820dd91cda15a08e28767583332228b53695b43a43748971060451a2979823b912c7b71830a45b60a76c9ca6254ba8c4835a208889515691f1cce91da6dae6a6ee0c41e15018a4b06d5ec46d4ac68c2325181ce1e5a8f0e5231a170e90446c846ce474848aaa896d1756ef12c2040c737982af4e82b42b30e540770d8055930d38e971592a68f48219992aaa33242e4bba195931080433cd5889ad3ab9cb1ac5a04531648645c955e14a3d3b214b0910c02490902491491200051100051040049200c49100c49080c48900c48880c48600c48480c4920004910004908004910127891aa11aa1aa12a08193b43a85d0e5640c8d0b49183dc1a1435ab4bc1a0349533a2c2048400224d148d49148dc9dd920e2a20424159a40a05f2ac5eac5e90d6e1250ee54e6b18a1b1edb14a48222243539548537c97b8baa8b61319000167239662c98a8a245c8973740acb5435b4870a4529608481244aaa9c123921a1a22432b5ac31cd08014b900bd2a40b8cdcdae531cc13639d25b6439a95635ca1cd064aa64884ec6ccceab4937556f970262e000250ac988b16e8b307734e847613572c6d4e12558c538602000502012d01012d00412a1588000384000e4508a00009430800028800228800024800e248000a514cf16252a9a49cca9494ca9999d1ece44090422cc5aa59c694f3190e8272e1482611ecb2e255a9ee11ed4eb863992322457aa5744367b58775964a6510301282a9a71219b53bc4078c65493b0c86ca468375ba68b9c7a810a40008940039149124000922000921000914003912003911003b1555289623332969743a65a50148021c7593c9350309bb8a21b746a61748674ac925ab78426396091000490800489001c88801d0a42a9bbcc332311a92bc108400995592b38b8b5b3a604321ac28524e24c1d491d5a5c9ac7044400e248ccc999a615552250d0d19e0400a9c9c50d64468ee2d988d29a1ef02a42dd725521e8af14e50a555476427833352256957648b1004983013532c42c119baa569782b7649ba689287bac6b852981d119e2ce2694950909e20ea25b2f0408d5d807116aed1845d21e80e4a0ae54e722959a70eac99d278a87a923935547427b36682a84439c2596910705614156b94a145ca028c3b768709c2a33b7528c8263bba98ac28080968020948a588000384000f82002065224800124200122800722200721801021201011802c11402c148001144001128007124007118010114010e26ca6ca72a88a4ee5124c8466200a41542f9762990c2e872264ad2f51929174c7152ea9538cf6c53808a02408a0160a200089200388a008294984662223332577ba6b4b67858104005197a31b675226313424a86c98a23599b7a488b597a5ca39e10a40008940039144a84c84d05486cc6ef36b8aeeb088c200470032ace22f95148ef9647570b2c9536d370748b3787704748124000914003894016193653254753527a6642332910200488196ab126c71398ab325b9a477c8ac497548b69b5439014cb461ab5add122ca62323dbd5b0810041bc54960c48d8e4d89a2bd1359b52dc5393229c391a2cd1770cce7894488466ca4aa0333440f0023686cc7706c94e854a0734b12e810a0e4cb0c5181b5abb9321a2d4c9441c2a3cbd1d35e2a2881000dc620d3ca0a44e54cd3b1a923a959b364159db29d65633d604b896710ece8e6e506a6498768c4d972200ac154590236b172390392ed5248e6850b87348ceca865316f50500412894b0100004ac40001c20007c10010328a1000091000491000089001c8900008500408500004500a061000051000451000049001c490000450040450003ca64864533364595a77746422106b2081813c971234a7a27369c0ba58460a589b738c5a2bc973549a10a509d494cdd5a610410c086e254c5e6955064d592881da2481aea1f1ae92a0d9b1ca28429000225000e451ac9bb22b1b123ca5119c2d32ba488031100dcbd0c52e09cd5659963dca42a433dc5bcb2e142659a50048800244800e25007265de199955510c90c90c8840c0a246e5d8559d696186e8d0aa2e8c32e6728c0a25d315d2305b87224873274a5699ab634334105306b18a521925b1692cb97a4698473b8aac528046739c7298108a0000957594967b2b42862538674858ca3734510203a985b61961bc1a4c6028ca76378039452c594bc4a3727b9a81224e24a251dcd98aa914d49590c84214066719f2a9ac6e8599ee810c96014c92f1ca7090ed61ee70464e484f072c90a566eaa975270d1344200ec02b52f968a22b751728f1526c845086d9726a58d4e735174c01848536090a890dd5134a92a1c38cda0011c55c2b5534c29a0093aa1b3cdaa1e53934a58d1b4c0af4c739326e650c68e8a6a9564e468c4200a4990b235437230c9970204970e6d20a4ed74d94f90eb753950620000e10003d10018e02000502018d01018980413d20000d10003b08023d0200030801630801428041471430800028800228800024800e248000a5221400012912200011200391100391200021484000444001441001444000424007421007424000224031222031414000214031212031284000244001242001f288886666444420a02c1282466824468e470ed374b8eb79512d50aed330ed74b4e908111003897277c2c589a9996886365c3531020174ba79cbc81791c788604ab522534ab6584230365a432459a155592666218c8dc95c95c965d184090cc0614e6245aa246ac9c32d29aca81cd31f2e196a2d2995e786a8b6a832443322455777a835472b011676190b250057b47b5a6c893425ab3c988c92a3384c6959a2a211420001220009220001120039120002949965556433332732962532b1020168a4971559bc319ab4389a76c7206ca842b870c845aba3498222194de51d8949910e0e9dd4402458ae860a6e520b21680ee9d524c1972dd2ad9cee94b0d25042900022524764f8aaa64cac8444b2af74d4876ee2106281236958a56f52f046a81136d0e0c72592d08d6f58694a54821221919bb2de3b4c8d1be55dcc002d2280925c19ca4451c3b14d091be28b50bc92bb095ca30cc04888506e46c6668cb5516ac93702004ae402e86b34d22d502518ce973135874d6aef70b39386934194ca2aa9c333211b9211a2924288180bd53ccb0dadc4c0e41904524b81d954e3b5b243d5dab14d0a8aa8cf110e4506ccf266c6b48e8d42008265442a47178b0ceb12e959680d912152d64e77358772b40620000e10003e08008510012d04012d01012d00412d20000d10003d0800830801230401230201230041271429000225000e23002065109012094430020428020424020650a001d09001d08401d0600410500410440408a00948900948880949200049100049080048a001c89001c88801fcc24000c21000c20800c14003c11003c10803c0c00840900840880820c01220a012208812224000a22000a20800f91032042581949381184667157608543297352a3a7658a062745a676c08500948480948500c48480c491000490800489001c88801c850040848042899991122ac3da32acb80a0d60099a2812842b95c11a5cc354391cb4dd3b23cb545b5414609124000922000914003912003a124c88c7bba99779a455468610230516057b88a17b536961a9c4237b8936244629c4a583324596091000489001c8d55cccc2bab2bb445d34e0811821a0852c4cc3d40e148bb2a145b6195312bad3a31992a4704e65284e8488ad0af0c6ac8c20a4d0617503352e2796238e50e08ca6b972f7948c7536b2492822120241288880b84a424007421007228031224031222031214031212031248001244001242001228007224007222007d309000308400308200305000f04400f04200e89004888804888204882804882204889000288800288200285000fe4410c09084c9861e9a55e0661d8150e0d15a996091e81cc956a5da0224046222046224031222031214031212031244001242001224007222007a2444b28c868ee7020a80c630c4e832434cae734a15152c64b40af70872d0ef647004cab211aa2a1a2994331d542c0818391584ca0db0bd5308e31c5d2b9c14a5a35bad394c43a2cb096c94d26ac4ee4664891072eb6c200a5481036e7946e2695030856b13592ad7912ed356a4ec473428040589520800025250082894000192000732950200009588000384000f44006380800140806340406260104f48000344000f2508a00009430800028800228800024800e248000a5194a994299221952d3b4cce5b445b33e50819200bcd40c4b620cc5c9a9025e391d2ba5e505bab2b653c342a57064aa648864e6550834eb28b77954c006d002ca2f08f58f95726925702a4a6f9729522f0553633043401199922213b92cd65c3dab4a52ccb45a188151e0841e3ca3c9ba0d09340252dadd343cb2e5c5842cb3162d5085200044a001c8a3295328532443a5cbca7a6988879c6ba1023460179c8a8ac141acb32b04967275b49a07652586b796534a80c954c910c9cea22196e56ea9db0400916005961ed0721f06cd4a6991cacd29aa5da0da68a5d4e68323352882445a9b6ac9735985aa68710204b61073bc189a3431a5294c726874cb7569295a7b66834a0310000581010b0100028100c68080c4c0209d8a1140001264aa648864ec22f918d1716cee294acb920469402a33498f33936650a96d450616c8ae0c250d6f46314af54322212999441c3a2b9b3494a2b32288010b980a44e1d45b4411d3b22dd4e12de5ab53dbd492cd9d4f140406260104e45620000e10003ca00229949329bbba5421412192a9333455ce5a1c18810380cac8bbadb5328e52151b64ade24399244e3451a5cdc1ad402662442aa2ecb726ce74ed139756801094e086a584cb6a592626f350c5718ae2d374c32f511863384abb33ca9abd5265a3925c1d3e1cb081030245e558b0d4d10c0ca9963db9c3624c159ba329c11a2cf0f48ac8444f286d67306ab30ac8f2ac2008264114502324e4b578e6952ad18d5136ace695712d6f874012132adcc9ab152b23a33b9ac9330802098426538c49ad40bb262d494d5a9213439d4d9b3c5395ce060104e252c40001c20007910044c040004284500004e139c9b12e15a34d2d25c2b3cbd2c123188039a00d0dc1d422d8cdd62392db412d6349b9b62b94e424615d504ca492510526c874e6aeecb492f0c204106638a83296a30a8d64616f194e58d5319480f4d7953693c239cd429231b13214139a59d14b3082b8b00bc55ce4542dc9354b82192962b9a4a61e31da55d4c4e0966a95152ceae6ae52c7446ac5642090204f72f4d5623713968e40a6d14124ca68698b90a7295938280414094a8100004ac40001a40031c04000a04031a02031300827a4000172845000049a1e42bac33e49121dcbb2a2b1b5b93a11808c0054992b2db62912c4d93a6530c521bc8e54a5e3451a5e54d6088896aaae78a44755312a6d0f04e4a6022e80cd2841041092556358a6ce30e79678d35796ec71196544304021e02000502018d01018980413a93466a457222438438358657375698014100296287a5bca28419376b135b96a857b923b5ac97c69a9e28080c4c0209c8d4435b293a39a39a39d36644d64c9b43288100884c5b63564e5bc2a3dd141bb142d11adca21cad5992a53060104e2517115915cce1c896a29e26d099e4a24400041518c824dc44a2f05f116ca9da56b21a52ee9cda30e6a2ceaa850082812950200009588000384000f44006380800140806340406260104f48000344000f250c20000a20008a200009200389200029488900004a42000222000a20800a22000212003a10803a12000112018911018942000122000921000922000112003911003f94444333322221050216043873142241387ab59c675bc6a89a6985798a76b593480088801c49199922213a88c3ad1cdac83132540098d82281b9d93b454a2b14bde4d2c092d40cbc598c80c4c8651064ea66a8cb13156e20042a812c70f0d823166a49374e48b34ed779279294e54e6d28522211999342dca433b9dc2529b32080514a8ba2e09c2dc38901e324c0655bb5c3cb62c9355e1c94f1880002c0808580800140806340406260104ec515a10dccddd895a94d6a21ce689d0058500a59c2cc22ae11854a5ec6ae5491af29cd7162e4aa27278a020313008272294d98ca664446893109670c48a74d44eea20e0372e257989047042b21086ced4b7874af28c152b79175350180413894b0100004ac40001c20007234e8706c4c5284b50aeaf8d08a6970620406337936c7436c293458ea9130a06ec550f441892eaad594032c399ca2292caa3251ab91c08031a10b20d1ab0be0521cb944854295bbc2cc394b555c4c808c6c528a6ad08e6ece90724a200e42a143711753302af314864af6486d3886ca6549752d202120a03130b04938d82928a841d245a9d5cbcd3c43dca31a810d32a19083e0508d903cb6480c10048c08048c0104865620000e10003d10018d04018d01018980413d20000d10003c16b524534564caa27c73624772338b8423b10651089ba71a7381687ca60c94235458cb94096a2523b9879acac310000581010a8200c68080c4c0209d49c932ab491a214cabd9ad953994a084308240a5bacd0dcd2b28519423b2d9c4bc2119031d3bd4dce0a01016252524000f2200204710000708001f04004288009682009680809680209690000688001e840042480076420076410076402076500007ca424803a29000228800225000e24800e230020228020e51200051040050a001d08401d0600410440408a00948880949200049080048a001c88801c8600408480404a0077c92a192a192a192a1882905d04bb0c60d38e58c5e12a1c3b4aa64d3a1db4d1a55c33193c6022804422804228800224800e228020a48ccca22091115565d6a6aa2ce4c40099005cd216051921454dca4d96ee69f0ab2e5da69edb1ac8e782555244423332883cb746baa6c9a757888102086107534145c334158932ba87695b9aca769bc9cb76a62b4ac2420076410076402074cac40001c20007a20031a08031a02031300827a40001a2000782899552eedcccca12198e2690a48c8b1254401d442145cee864db2ed9f260914dab1e130a992661329ea6daa837ab6444255365277aa3257464c35100981a09c6144178576ab6b4c35287532ac2b83bc823984a29e28200c68080c4c0209cc9b349baaba13442b3c22543a9435508801ca15320aa8a440ae1853394de55b990414dbdb4d39c59cd0120803b20103a45620000e10003e08008510012d01012d00412d20000d10003d08008497774443332223a3a4a39582878ba999810650061724141273b7227b439564ca96c5898cb6a8ab5c9583aa828080968020948aaa99991114d21c94b3abdba4d388888430020ad9e1c6111daa894b2c644a353cbc5a53cd235b391d0120103a252588000384000f82002144004b41004b40404b40104b48000344000f420021450a400089400388c00819491200051040050a001d08401d0600410440408a00948880949200049080048a001c88801c860040848043892192192192188211830d4b0cdd4465d38cd9201c3b2de2d262b3c183acb2b9340042404a42406248400244400e424020a49908d09529216158409d00e618ec4c5b05a62894a125eaade6c3256101e8d9e94e10284254264243736389567510024330187915ac861ab79623b467585b9aab9745a68b9b259016255e5488cedcda19ad091d1042164245a8871cc84a30ce9542af1ce2ca01aa6e51eeb130ca58a08025a02025a008253291270e5174464c8c4972c54964aa6a206e0c2b3562f8d76353740cf0924a74e90b887384ca91531940501012d0041291842955642753432334799b4c111110608301a7c925a756786a5c2a6847569b8b34a943b92879259c28020944a349585b266234759a24572c511110100ab67136c8c3648739b98390ac7245572a2b645c48a2a89b9e150e1d0c950c990c841d601aa5c6c672886e5da862c1950c90d64c9d0950ef26200 []
private def s18 : State := ⟨[481,31],(readVec13 [0x91048424112049014805a00c806203081820c086023009802b005402901440a105042811404a013801a00c806203081820c08602,0x1440a1050425012409104842301140890445900c406103041810c046013005801a805202881420a085022809402a00cc02501240,0x4442211104850424211108483041420910445102841410a044902441210904450224111088443021410908443101840c10604290,0x111088444122050908444212105050824411208503081440920449104842411204890]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t18 := readTree 124 0x11a000098200198100198080198200018100218080539601003604000602004502005501005500805540001340002320002310002504000304002302002301002300802f320400b20200b20100b280003208007204007202007208001204009202014a02016a01016c80002c08006c04007e710000690000a88000a84000b01000281000a80800a80400a80200a90000681000e80800e80400e810002808013ca11400011200411100a3242400822400a22200a308000288002284002282002288000284008248006228006248000244008242014224007e4848008844008a1000091000490800490400491000090801089000c85000c89000088801048801484800c850003ca08805a42000222000a21000a20800a2200012200112100112080121200011200111100111080120a00010a0017988400084400184200184100184400084200482400381400382400082200482100a81200381400081200481100af310c20000a20008a10008a20000a10020920018920000910024144240064280004240086514200012200092100092080092200012100211200190a00191200011100251484000444001442001441001444000244002242002241002424000224002222002221002414000214002212002f3108001088003084003082003088001084009048007028007048001044008844017024007028001024008824017e6212001a0a001a1200020a00711080120a00010a0011090011420001220009208009220000a200710a001f12222333365765476654410880931a726433426a12b2167a085b9580bac97495b7a7569a48b54980a1000091000490400491000089001c88401c89000049005048804e4a4140001290840504a4440014420014410014440004240074220074210074240008310800108800308400308200308800104800f04400f04200f048000848016844016842017028000828016908001e440c8e1465ad25689d2584984a01cd9141ce19691681ce1028a15ed29c042200b42100b41800b41400b448001442001441001148053422007421007a34d2688864204670e80b3630884344c2334c06af30d50f2b2ec4b060b8c8b44efc40a00020a005a42000222000a21000a22000122019112019414444333322210255a9316741233248214b46905ba78078ba5698b06797a8658698211200051080051040050a001d08801d08401c8a0055084050884056492aa9222119990843b48d3aa2a18a1c518ab59381b2a4d105bc4014b501354bb45cc308610000510004510000ca4448006428006448000428018424006428000c512100092080092200019444001442001441001444000244002242002241002424000224002221002414000214002212002284000244001f3108001088003084003082003088000888017048007028007048000848017024007028000828016824016908001e440c8481d855e2514e24ee2682d9525c9a9009e16e1cd92925894c951c02420012410012289080089040088a000889000888400886000885000884800a09113999ab32a221aaa0813a8d5dc992b09b4310a44aa03454bcb81c50544db38254dc61248082406c4840044820044500044480044420044300044280044240052612000e0a000e06000d12002e09000e05000d0a002d09002e04800d06002d05002d04802d12000d0a000d06000fc8819192b0823c34dc8a1c8d41bc232d432293829b249052b95a2b4042400625109010094884800892000490800490400509b2c123a13412a1114999aabc8832504e0c1190da1de529d894bd23643583c4ab44be43852de521cf042404a8240a4424004484002482002a51108ccddca9561de299644119886420e91cc4f1dd06ca941a0c20a9656a26f0996e69ad16482120021880352410013288480944b112a2231ab39ca192b138814c1850c5b11dd2408ba3d314ac3d59a84d5da62ab03cc4e11c904820a24240a048209e45004a42404aa4888955d110ce0415dd18682508a1454a1146e241ce8298e60eda5e6298d9ce9f841801e41201e41201f21200224200124100124101e14801d8266664444c8eb4aca908e20ce8a1262506a4848275762f570d2d00f52ad57308e137112cb202444803644800045142000122000920800922000217577444b8c6aa32843255324321089b0361747b1c458a617a98302695cc29057b628a6b429ca9a53a006200709040048b9112223c2bb2a299419219200cb1a84bd8912e424845035b909b54c1a3d5e0c4bd1c5b2e322cc049000248200229003428803284c88911e8d4e155508ccc909805d91c32244894290d416a2cc861dae45ae72ae61e925a319cd260284000244001244000144013424a4486668aea68e8a4aa646420d08e17032448346b398d2286c1174ea416cf314f6d1734d46930244240222512400191400190c00191400891200190a00190c00610a006109001c933334b74668822742a85999a76b10452190ac83261b316928634a50b67c0745ab247a8975a8cb5bc3a2089004485000c85003084800d0a442804a42404a428004424004504022a48888ccd556da4e66a1d0051da026e94ca420e1550ac9e85af04d1e2586ad163069d919ca40214025212025214002212002424ae6670893326c8eca20ac4e82d79144627828a735121694a114ed6ea40d2f0544a71010a012a0900190a0011090012134535724285772644610a32469ab0871797412a98136589c450ab35082a6b3856c248812444803624dd11958dea6498891ce15619731041d88c0862ad0b05b285666ce1c15329da2ad15e26cc262b258e8022404e22401b226666aaa8ce48b04904a48ae0312cd01234e474e0b219766e82d584b5892316ec4936f0c69242449009a250d29d55e9cd5dc8ccd515980609260085a4d1c2d4eef319d6858a6cea486e1a91ca5a61164818803f134652b2ef462222c8a8af00d568c410684242f034f3714a0c726e84ad6f280a64d6a7100c400c895a9438343623332725241096557602871353188a196b32406987a4c897b4457ab6928808ccd19955209120dd4d8d89e041e095006a6ccd18597166c50ec0a1ea181ea69ee72269f252584430018428018424006428024424022a49200089080089040088a000889000888400886000885000884800892000c8a000c86000c8a004489000c85000fcc24001c14001c0c001a24005c12001c0a001a14005a12005c09001a0c005a0a005a0900594200114100114080179105432419710b53a629b78366789545046273a578202a47328b6681499b542a434aaaa211b91bb3dbca08231910843ca9ae520adce531d5e44bb525d846413dcd131c4e0926b44a8c8aea88864650e20f064ad0122092a349782d6a74f30850cf36f8c5470ec4b18003 []
private def s17 : State := ⟨[2562,1537,481,31],(readVec13 [0x12809204882301140893201880c206083021808c026006a01480a205082821408a02500a60128092048824212089023401900c40,0x482224111088442821210888304142090a20508282140892048824212088a0448222110886042821210886203081820a40510284,0x2221108882440a121088842420a0a1048822410a0610288124089220908]),(selectMasks 0x3cff79e3fffdfe578c00 initialPairs)⟩
private def t17 := readTree 638 0xc80002c4000ec200206548200048100211528000324000f220020652a04000a0200422a90000688001e840040ca580800180400845620000e10003e0800819430800028800228400228800028400824400e248000244008224020228000224009652284000244001242001241001244000242004222007221007224000222004212010211010214000212004e2921000111000510800511000110801108801d090001088011048041050001048012cb2a532a4b2a432a3858a8811543ccd404651b84d339a094c2a359389a32c18b95a61909cc80a4aae4ee8888666cecaca206056310a942e296872e6a80d7914524ad4f37140d27125714cd32c10880809450800048800248200248800044800e44200e448000e4c928c924c920c9599d616666e8428981d06986656da2571460ec9229f0a8c162dd0edf2ac31d91b28022100712954e8aaa866444a6510d4ce6ac621488e30135230b04274456a8f78a72c06d9736c04f0f8d370d93c22840002440012420012440002420042220072240002220048290500010480108a48400044400144200144400044200442200742400042200482aaaa888866664442084d36f4a26e862a68422a70196d4f2f61952d00d13974f92f0d11431ac21a231c112ba4a8829b104c0d609253dda490a34d03c299a84233ca9b4e3c5953b460aaaa88886666450f0f0e2040ed3094a46236a66a284b700ed5380f9752d0f3165592c4c7202284000244001244000326494649264a6492d8aab54eee2124d00f6342af2a36b4d0ea68412d784608d13698775370e8d134119cc3412c923a44229bb5aa88311a100d51c58c09dbe3dc12482b9b2e4b5232dd64cbd364ca0861000051000451000049001c4900014a4428000252450800048800248400248200248800044800e44400e44200e4480012509e509e8c8cd09a8da0e1666cc40c941506472ea064e619ae91582b1e48dd15ae1f09aeac2151e1e802220072210072248446666b34a8ccd6f10f7354ae820c0e420704d027025586c56ae9957128b7395378b4d72ea90e940110803893255324432a3294786594545b96881042a701a857b1468ba169bc3425ac9725309ab66389b067c87ca2122840002440012420012440004264b064ae64a652ccd7134ef5882e20002690d38f694cf728c744ae19058a61136a5573174cb4b341210008988837776665532a5959ab9a210402834bc18716768615587a90c2b349a742b05a94b3b262394092649288cc91555d9aa52a0e841099941c6257045a4f154eca82ce1e524829ee2d1e2a0ddae5844a6a4868506ece8ef16b4cc9372f4ca82105240274af2c82f92ca2d8480791579615306a9758f90d6773504a3cd441923b1ab13b4c1cc19a2083229280d5c918c0a161d3654062b95a3062dbcdd631c5badcd0914200012200092100092200011200391100391200039242235553466345894245b9521043781a79286154c86b12b635b0a689403679ca8903ba0ba77a9a088801c4921a129a91b94abaa432521d5b88213c300cc22d4ab60bd2c89201c3db5183c59e15cc5b54b5cc0690ea4aa64c652ac86690ea48cc206490e1758f234a6c322a2e681651584b808f130d74d93757342148001129221801621401621101632912100b0922725444b3358a46a3627276455531070ba918c2a534ba135c81257084369069bc3726c98ab879c6ca2090400449111199aa22b54cb3dbb3a2500929c2c49814d59d22065102bc0a355b0bada5b448b3c5cbe4a0451686690e8ca6e8b0a646ccec2060ea4335448a26acf82b7086112f74108f2d05759378d3933010a00b10880b113333222264859948948ba7ccc67b1045698013736c121538b2a26907a554ab6748957a90ab74bc9c08440584a253524342378747b66598a466779510824b201395b6a4671685812ac04b93a7c83509ac7b89acbc9e088a55111e5d915cccd118dac05229a14064c96810c0a2d89d18616a6eb1f05e25ce8969a4049cccc8ae9ee5511aa5960ad9260de042de5481860e948970462971ecc127291825e2ca311a6e930e78333322224a554a6bc6599878701b1a746892030522c03b3597b84ac1a8b46461c95a958679208ccd111098a1d58c88cd6695840a31de00524c6510ac6a6288d41e2dad429a56d9dae55f24827227993685446bba8c56aa343c8b74b5cb1060324109a2b319328c742136a8957ac958674c85cb56a7b4aa108a00008900211430800028800228400228800028400824400e248000244009052214000212004229142000122000921000920800922000121002111003910803912000111002514327432643255558996761060a04171ac691556b957437298ab32846b7c2b3a87c492ba838c96088401c49199ca2ac2422a4bbb33ab9c0821093039a3c2b8dc30d1d59814ae2544a965dc365484db5261cc0a8aad8f64846ec8a90b065344e02840d032af618806514ae33586cf68a4d50734d238f67712875382326b3268524485549b66c8c9777531043120a975c1847c461b532b08a59203a498b6c8ab7b695aca7a214d69c88a1208d1a589ee4d14049429ae25702099022cd1c86a6f0d0558e5e0531ce72a1daa50450800048800248400248800048400844400e44800044400905a1648888cccd1ed6615980584104de880cb2c0da09595ed2a622569d2f16292df26719d2a4821442133217669447bca39b0561a28055467b349070432b17a83c18b23a9762a971986a839210c20000a20008a2000194910a00009469370444e8d9156ed324aaa86884620c6b003970a2568a33524f85470ac8e60d57920f4c6d0f39545441c9b9142d24293bbc222b21d0839b290089935139de4c154205cb2c85c2b2545ce522be4dd4a0a51108ccd554dd499620da12a104140489e59286cda8562ce711cc9a82f1e6a141adea09e5ad2605444236327328455699947102713650b9431635717c4268054a7b0a28968acb2ab988a8c0d4e496ec9120922a9db09d0dd594064c322858d02ae9012d50a306d9e566e08d9dd5a45e720a3270346a726784a377c28669594aa23108055601c179278a1b6738c4a352b4bc9523864bc32a8b99a9a20e1e931494998dee09168d61929b168805d00e466e1ac29e16c32245b08dd0950e1d2966cb29ca4db290430800028800228800024800e248000a52214000129228400024400124200124100124400022400722200722100722400092888866744444caecb0cb220c02b06e84266858548320cb512f6cb572f196e15132f746cb7241110039108039123332565469667387455b831042192a083691581b953c297053480a749b67ba48b68a747b92088401c4909990a210be5b99cb5d34db82e155c022983421d83b19928bd4248d9523cc30bcc2cb50cc4a046ee4aaa868b32c914f0acce86214624500cf2c8ac38983254f0b726656108f41194775729373012b2c99c92223c32911e5231a5d42c08158e384c2c0c9958a1c392a33e5d5e0534b82b45651bb1525009142000122000921000922000112003911003912000394444333a222265765865910701589384213342b2a41065c897a650a978bb76a897ba35b8e088801c49a121a929bbcbb24422ab388480a1905424a8ac0dbad196353c5d59bb491db4e4c53364604288426642f77688f338f940a83525006a96c06136f384b8e70c230a4f46cc54f30d50d1c21480011292555332a2daedd95e28cccc88895256041b0a5c04d6ccb18844e69016b261e52295add1a2a9e2d91e690333328445ac456276864992857710b0124603935914713c875ac6429b6ba28ca658cbb792799624ccda21d5ea29def154918920922ac41c0524c268e9461c5eced0a25b2d2a18958ae709196a70e704861000051000450800451000049001c48801c4900004500404480404500028a48a1000091000490800490400491000089001c88801c88401c8900008500408480408440408500034993193193292a4a3a2a1881904d20cadd40e3ad8a8c49a13c5cb132053e1b462d3b03cc545ca04240204220204519d0cd155215961e94e1e658c4140880686688ee456ae20ed14dac9eae119e60f299f11d8a65268211010128a1000091000490400491000089001c88401c890001c993193a929cca3a2a1c50839012350bd2bc8da8cc4c09a584d339502429b1db3d9b45245c8044200e2491c998cc9154d0d9cd5d040c818aa2c6e59a468e854649ac1521d0d69e1215e41e12a32387772a68558b58296ca9436438437105432019756c6781567b1a78043b29cb9328ac690a524c9ba4ba004480404a14800114200112800712200742926cceea151e261d921daa959108af26c4200940f05688c5295885e85216df2a62da5d2db25cef0ca59b2a04584a723343656267377888244106402519c8b7171833a47bc47b035265609abab29536a299898050800448801c8d53b124bdbca34229ac41acd2b3111082019c03e50c1160d8934515a9cb64a2b45cadbd23d621cadd00861000051000451000049001c4900014a44280002519a15d0e915d5da98da4ca20f125c9d441808c065962e2a4461f2e6918ea4af16c91f0e2e925d72e8b12a05885973445777663a84664aa389107524201a876116a84a82695840923a90cb3553b77b2c93b49a0d19514888d1d6a6dad9ec98d90d0428c1e462254856588851688ec25ea3118c2dea16a25a2ddd27042900022515ccda1a1592b2165c998c929164c9cc42009082ec69a4f10686724618a91d6d632e5ea2dd8dd6ea4e9048a7a1bc5c7cba66325528637632409a23145016405b7b8b57c641837ab59281a9642961387249a10c20000a20008a10008a20000a100209100389200009100208900808a000089002594890800490400491000090801088801c88401c890000888010848040844040850000848013090881c242000222000a21000a22000221002211003a1200021100220900820a00020900208901c142000122000f9884000844001842001841001844000842004822007821007824000822004812010811010814000812004212038f2206040231528e70cd2eaa8d08ea477126c92b44f504eca8734e864d81088080943574366439843896a588777c68b7a9c65104b2203a19b26817c761b1940a385bc3650c92a54cab98c72a5ac112200012100211100391200011100229484000444001442001444000442004422007424000422004122038414000412004112038284000244001242001f2ccccaaaa888866620a6454f2c82ea2c88c622ad16144f92e19752501905752f730f0c10a2109990c10b332ccde1e1c1e42383152c80aa33d9cc3c3d3a490589aa50990422db5e2d44d35cf0861000051000451000049001c4900014a4428000252450800048800248400248200248800044800e44400e44200e4480012555551290ce0d9da18e58e5925c4200885716d2505d4d2c5a8c269e2cb2582ca29e0d9eb2e689e2702220072210072266668888ceecaaaecaf2b30f573420a044427269828306f48b68cb4e57900f50d34c17910d25753811080389636645554374375aa3675656744881050282b196a4c5b82a8119a037a29cb36079cb2c4b7738a9c9e10d650d990d50dd9a16ae69e69de166442c08880e259c5865c5d9f05270e8ae0e914b22d52a2f2ae16884aab2cd6c84448e4f048933454c8666ec204a730370a296c86252a78c854190f60f875760d0f4e139154832c4b25a1a9b4a3baccc354212900b0921bd5be385a1c018486340d2293ab15658d145e49d14b091420001220009210009220001120039110039120003943574358936643888767554a9106022503ab8a1871b6128194ab3629c3c4726ab5bc9a47c9b96088801c49aa29b249a39b34b2d3adacbd10828112401c2b0dc8de3d88c1a64b955b49e53a6543cd1434a0cccd3328666aa8eb0eb4f6e950402a24736194c07326c0724acf63891442f4965190a54916b2c21480011292218016214016211016328e8cd19e11f12959116d5a61dd61e8c841009a246cd1f194c44ed5f11aa6f0a03166c9e420aa18a72e88337844457a5666a569563872a91070228314931944c1abc67b560a2798095a2c756b83b8249408500588440588a22a1d9bb2cc53b32aa3d1d41cce082815910de234098cb4c25483d4c341855bad39263b195acc042202c259918d614d1ced69eed95960cea90a441a48a1c4019cc56eb1c6e50d6125cb30ca5196e26d30aa27036493545347365a7886595c2a7c9cb810502b240389b1c58c171b1c356427a9649ab74687a9a8269e1224201622201722101721801621401621101621401772cccc888666aaa93271574690a4034244f20f0d2608ac6d2a18f4285027145750af9736550f2810880b0956376385345889477aa3222b59c107026844061712aa754a19c5398b76b9235849c83bc6a92199988891115491d20a89225654d40494ce1dc18582e8ae9271728860e5d270ea455e2a0f2e504b10000708001f0080ab0100030080114a11400011200422851000050801048801c49000048801149420001220009210009208009220001210021110039108039120001110020910150890150c20000a20008a1000f92225888ab99a764764764764104310572ac88931912c8267a59cb3460a3b5cc460b53aa75289329c10890150c20000a20008a200021b55546c3a7333392a8262a242256885910341607253284b81a1cc5b650c987720a46989ab7c43a67b985a810ccd61c889e48c8d0d0922aa6ee5d900484159970de8282ca1ee6ce6116985226d6085b1df151a26a88430800028800228800024800e248000a52450800048800248400248200248800044800e44400e44200e44800125e6648949ccce92a5215095804c51c31a68b08e80c8259d612e58c51e9722d6c5a32961af21e5822200722100722866695508d051132a6b56aeec208c244e1270f5526362f48500ac6eb78ce809396d15258a592c11080389b2ba43645353432562724766751020854199b3614a1b576c027ac896340825a97896a389b7cb980a100009100049080049100005100a84900a98aaaaba221d4a1b911233218818143c50ac89212b1b28ba4e35c55183c4de03dd1cb5c4dac8085200044aa5552c69a74444883c9c63b235a6a59104218307b543c28a1418aac507b69c6b9727302698c69b735a21555d2eed18e10888d8e299218c42d45e4a5cd468ac946b2d0c1a61f021b1d20250db1e58aa50a45c9892873335764657666223543018a09b4b93a3609c2205816b79c4518a781a574c32b74629a121140001290c20000a20008a10008a2000092003891003892000394384a645b6272353259995883262210a47019869b6c81192c864350a789c2673a5443cb7ab073a52ba2048801c4aa3159bb2d331dcc3c943c9c4aa9a08338812620e59350b9d954e402a55c4bd59cc1aa33011aa544f0a6ca84a934732d05684887546c4f6f6c21002e6b9148e526322e92a4178ed0164a6d19738d78d14b594825d64d2bd219194123443aaa9b19a4c32d881388549dac0e0ac3e1ddb13825ac91b64c54bb2650124b43540861000051000451000049001c49000149e4dad223c5b9ace510aa90a21099834940d8305aa59a0229e51e10c3d4e30c3ac93d4c534c38924f088ca64ec54cc7390f270f251296a20ce3064b483966d43877613184af520f5712a94c0648b6930211400011200422888801c88401c8900008880104880a84480a861000051000450800451000050801048801c4900004880138a22000221002211003a1200021100209101c20a00020900208901c1420001220009210009208009220001210027988400084400184200184100184400084200482200782100782400082200442202a41202a484000444001442001f22060248862b2d25130e2ceeb0c4693060ae8c40ec48a70b2ce46d01b19aaaabe3a3d31b21a1c15d5ca224c343c508180912a18daab20bdc4b024c15d63184bd614c3d65c64935570861000051000451000049001c4900014a48a1000091000490800490400491000089001c88801c88401c8900024c3b243b1c3b15154cca61b5881b8ae05e548d4e148dadc3101aa3be2b1251b422d9832192c9044400e44200e44cd8d155519d51198d6962a224410049c9e0d2055a6e44e116ca9e302f1ea5a408e9da4ad24822100712c70ea8aac948a86cc6b2b472ee2080246512e962acf542f4c75851728a0477300f136d2509281420001220009210009220000a201509201531636675554345473635675610301229a96481534b41a87508ba29362798ba07ba9882c38c15118cccb332ec931a2a3261ce61ca5d150419c6649692f04c6af2acde241518832295a01c99580c916904b0100004ac40001c20007c100103290a200009200389100389200008a00808900808a0003928400024400124100124400022400722100722400021401021101021400011403a11203a184000144001142001f2848e4f050646a66a8956caf02164a02286f0e987186870932a416d58574ad12ed952f74136acd33808900809422407429000228400225000e24400ea508901d89489200049100049040048a001c89001c88401d89ab1aca2b9d153b2311994882003c093548cb6509c4d4b192e43a5aa165b3adc5261a13adaca048800248200244800e44200e8656728961dc8884451d580e6ae180d24840841c5c9d88d6d22951eda64e16921592c5a23024800124100114803b2210074254acd090462662442c2a125568a08ea60cc4608d66ae43270af52f5722e951028e4c311812200092080091200391080389401d88901db145345a4879b26378325610842350163b91a7cb15a99a430726524c9867a8b4c08672b98c04480e850800448801ccd2933b44591a1a9123abbcba49b1a08280190c229bc3150c4ddd0caa564624dbb3cb45611e5ac9b4f0861000051000451000049001c4900014a442800024c98c9949cc991e1155319265e62a14cc43091c2e4626ed60684e3244d09a9d6cb181eae2b2598171ea0ea012403b12c8847246eae704eaa9326cb10820e008542284b32b19734aac4734ce96716ed99570e774d9173014200012200092200011200391200009201d3198952536a324764334584710324560179a51539b65c91b3470b62827048ab96278a387b99010a4000894908914d251daccc9589ca9a69d5f20c409021a06c8e4459e65f1a8d0982e165c1216f16af2e8e16a680244277256a3674558835846761092343291047b175a818cbc230a5476806bbc9aa68359ca920ddcd60e996510aaa5a215927042149c8c1c5d06a052eaf260e68149d94c1a6da316c991324846c8d4646b04ee88d8cb992468e8a20c0052a30e8f834845973426c850ec7516b750b92a6f1733042431baba1912ba21aabb48820031910c541589c89264d39cab5a2d3b43cc56322db440908a000094851000049001c48801c490001094200012200092080092200011200391080391200009201d09101d10a00008a01d08901d0c20000a20008a1000f94339584666263238251090017a36a183646513354a27598b52487b9a4287a9259a747b8c048801c4ba21554b3cd11da41912b29bc5cbb1082002a8da51355ac8c3c0ca1d395b41b4bde1aa13e4dc319b5012c96f74a9354888ca64a64c65064d2cb0208410ee634b769434323440792acee640d0b7912a8cf913974c21133bad4a1b11a91c2465ce2b31d24b53c0090882b99304badd56305411ba32ce1c5ca5e3a414e2c5a5cd50861000051000451000049001c4900014a34a55a32c2d329dc9999911088aa3384a40901e51bdb90b90c3a5ae4354b2a05d4c18ce034c2d16500af2af0b5069534ee4cc4886650f0c20a00c642826d474836e72b6590d28eb1735896c4f314b85342484a001c49001c48801c460040450040448041892400092200092080091400391200391080390c00810a00810880808c01d08a01d08901d0a40008a20008a1000f9454535457676742610432057a19298c1841a19384706ba32653b2c60839a58c2676a8804500ec4480ec4500e84480e851000450800449001c48801c4500404480428ac241bc2b231b32b9239188300110dcd608cd1bdc2d64b3daa1bc5e21b3a592c11aca64470224020249918d630a6a8e150b1d0cda65689514c42001daeea5c468e5466b106319c90d7209214ec9da922ca5a9024845a8323aa534275375679675bb32581040069871cab9a12ab9131b876c2354789c4a36bc45862cb9a6121140001244800042802042202042800022807422407430800028800228400228800024800e24400e248000228020224021e511000109001d08801d0900010500410480410500004500e04480e0a1000091000490400491000089001c88401fcc42000422000c20800c22000412003c10803c1200040a00840880840a00010a01c10881c242000222000a21000f9103002116a874756a698352484652937534298768a32499743286804480404a11203a1480011420011280071220075284480ec4ab22b39dcae419a2232b3bcba4911c08580148c09d63a10cb4153b2c4d5e1932e3d5ca9465e2a1d450022407822407048800248200244800e44200e250076224077051d6ce19d94d99554d04100089c645a2a1585916ea2ce10a9e6ace1ce50ad4c9e521011203a14200112200732cccaf2f06686a86c6c90e44b1348e206004a434ca42351717870d68f0b2877394c965358952b73421840001440011440001240071240005290e12aa4d92f15dedad630e58a1d65d11d440c0098545ee6af05a90b0e915e98a60e5709a2d2a31e60ecaa028400024400124400022400722400012403a62e2f63282c6321240480ec10a03948464f30d248ed1530c0a39568620ca864f66ceb747182551b9294443911a22c3ca34dadd3931a3084003298e51488a5cdc6451cbd321a93cb5ae59d493ae32520960200060100211588000384000f820020650a20000a100209100389200009100208900808a00008900241284000244001242001244000242004222007224000222004212010214000212004112028184000144001142001f3112eef4ccaaa864864864864212062d70e2cf50ad2aeb0e24987734c0685597384093714ad968b3821840001440011440001240071240005288500004a4322aa3ba4a93195a942939cb3651c082b918260e4d29b0b8d35d0a2d93ce44918455e5583645c4b1cd3049000248400245000e44400e250058248058c65a0ddd594c9509508cc84158a501d244f1eb054c5c60c982e11d94aa629021adee56e63042900022519bb52b2b264a149923aab32444cb881b11380d9e3465c08d4c2d31052a43a4d9562a639dd39ccc4f152eb0a8964a6486464173716c2f452060274ac8a94c8cad16502138e2f30e770158f2193204ad5991b299b3b44c55c1213ab2081903b2a0c51d8dbd14e0d4cc3a532824491b1642be21bacb084500004480108a1440001420041220071240001220045250800048800248400248800048400844400e448000444008244050428000424008224050308000288002284003e4c84c84c86ea59995550172604191e15ad115ad18ca1ee68480c69e6c5c0a6a0d61c9ce3088852734cc4523a99aa523779bcb35210406168a8ca17618cb7c73a9b652409b352469402357452b7a210c20000a20008a200009200389200029469858a59b22393747b3527463623019610a8272a0830bc768c4521bca9593c6748915c4b8a243a9e120eaa9b130e2ee25d8dd89d1d90c422949486c56e6ae4726b181f10d6431a14dd80c9090e25e604851000049001c48801c490000450040448040450001c94200012200092100092200011200391100391200010a00810900810a00008a0140890140c20000a20008a1000f945456543823232521034206719a681cb6a71971843028795528076434539baba86ab88044804049c85aba92962538a20998bd8c9b83a4328e31044aa5a41d11c4d5ca90b1823dd306393e2d854818cd00eae692f668a944a84d64748d92d10c68e20a10c4f4a37037593583702ea566c9208cf4658130792a6534c21140001120042244800044400842402042800042400822405030800028800228400228800028400824400e248000244008224021e511000110801108801d0900010880110480410500010480104480e0a1000091000490800491000090801088801fcc42000422000c21000c22000421002411003c1200041100240900840a000409002209014242000222000a21000f9103402115687a5768395394268594327406892759720384629686810c20000a20008a2000092003892000294428000252b51b39d91b2c1944b435c23992aa608338225460b90caddb48cd89824a93d34604a515641b95d2e50050800048800248800028807284d9d51d59592218d9250c4114088de4e246186866286d509ee6a10d428addc170ade62024800124200122800722200712802c12402c62eec8670ac874acca6886206e050512e3886d2348243280b65518b41712caf257178b10219abb24d3b329a41a9c9539264392ca881b81210c1b508c4de55dcb21904ac5382c2632bde4e534500c2007148000344000ec0405f408001404008c4005ec2005105620000e10003e01017e0200060100229430800028800228400228800028400824400e24800024400905221202f214000212004328a1000091000490800490400491000090801088801c88401c8900008880128a4bdc3399111999aa22bb2e3081908545895420d93a64ba283b54dce582b543b4ac65d1ae4c22d4e044200e251420001220009208009220002179775533646264264332641060128a9713b371c635ab02c4ab8996028a47b49c85c459a825940904004499952cd2bd3293bca44420829a190309ac08be5a443aca535e13e04b54db122d03b14c54709142000122000920800922000112003910803912000394443777355538cc82ba29821040166a74c1574c951b75983c26ab820b9a63092ab83265472396088401c4adc5a1111c312234a9291c9a0094033bd0da05135bb05da9464a1d09ab4c428b9ce29d23cd4a1066644c4a96cc47486e47692ea024a14d2306d944817613707628eb282b134f8c4eb314f08f930228400024400124200124400024200422200722400022200482ef0eccccb2aa86486486490421002744ee2acd78eac3726805351607694b31648712f497158b3033331abba2491a14a2991c3b9a88358a154030be3c8c233c015d41ac91d05ac65a1cd2cae563cc08610000510004510000ca488480bc8500008a22402f21402f2240003270d64aaa708a4c8898f95132d2462186240e36b28a9528eb68797144cf1460596d300ce790ed45534010a0178958475ccb932223334475a6c79104a1750218263b382969354b0a78667b94a459ba870c632a89608480bc495b193ab9442a3199acabbb522d588190a104c18e4398cc4dd92a53c34de023553832c254de3654e0798ea4cc649108b36ef4ccb2890cb020e57242079122d6948e3460d84b724ca17347094f50e78b39403acba1cb22c1c42954919332241bb5084a61a810bc208e45c4d5a1b012dd290359bccd5e3b5d3653d0091199abc2a54421c9d9a9162adcb3bb26508180c13009badc65d5b9429a31564a2e54b3a534ddb4a13cd530c97724a68a4668cf312c4aa946c036210ef50166b33758ed0d834486a9391442d2e48b464eb2c1e4b5cbc3b29a9a5a53c43222aa939980d0ab12104e34542382d989934c1a3dc4da893d4dd61323cf090c20000a20008a10008a2000092003891003892000394910a000093634445ab272753278588653a9222107680143a81493bb3241c729cb65a975068abb54c69c09a7528a21125ed59889666eacd98d10ddc414060805159f251991e59ecf0aa16dcf22a6e894ce254aa8e5843a637522262a547445968938301710821bac5b7a05203a9b2a8465734896b7c37c9c98465939821d21ce1c8a7130eec9ae6a50d0431a9545f2996d246452ee301c994dc20a54f2c0c99c10c9a26012200713356eee8666b16d2490a48cc50a490b2ea206024c14c638e2d46f32e98512b6cb0957908e7570b7395894c218400014400114400032ef4aa8cd90975151864aa651064e64cc208027202f2acad18caeed306596951446937956e8534997654863d4dcc22bd542211b314291a91d2a8821893b04e5b458c360a3cd102bdb281bc5d21cd2ce241b4e0c0407148000344000f420020c40055408000c0806ec040510560200009588000384000f820020650c20000a20008a200009200389200008a00808a00039442206e2514200012200092100092080092200011200391100391080391200010a00810900810880810a00069424727828323533544ab657810725019438174a38634314b9520b6ac2b5a68978bac79a09b566c9c084804084404089b1bb3d5ad212211c91b944dca2d20818138c31a4bbcd0db8ccc601232e45b1ad46505ab1a145ab62d10914200012200092100092200011200391100391200039b87b416a65a326325324327095a340917601456064c7578b3724a81a239875692a81bc51b2896088801c4ab13bba4231a51249ac5aabb08231990509538bcdd43d8dba1b0294c322c1ca85c315cad4e4a0acc484b0ea884e6aa6465486ee204070d216d1224a2ce2834ea750972c859275178f1379354d3021480011280072288440dc4a444206e252248001244001242001241001228007224007222007221007828ac6a6eaf34550c8c48650208a4610e34766d22e63382d24a09516a80e4d172f4b44d1697328122000921000920800912003911003910803b1a6486b5ba73332224756015a18602143028240379763a54b796479a59b85a4b95382988c088801c88401c8c0addbd6421111a21b1abd1b04a51b2810a91dba3053122841bca28e4b8c4dd0c3e43158b44a08ce8aa86944c6512b12e70ca6ee214904412234b2b8e36af4f6841706d2718d7469758d8ed0573434da45d2d9b93a151935d1d31b2a4085a8210bcb3d0c536530c9de042a1c9063ae1c2a4dc24be144f09224800124400124200122800722400722200762666445092d2d72c6ae53420c810a2e0784246952426d513794ea88d2b6f708b8f4f0cb11c122000921000912003911003a155542633734632546361030984210a591b48713b57cb368a9a4672968a572c2688786088801c4bc3b2b0899199221293db4049d58ab820b9d032038ab1bc95a2c565342c930c5121de4460cac6450ae646ea8a485086f020408ead214d7224a36e343065728f14a906d38f5371274d20221103712b54972cceea7284474d518c86acb2e862160685003530224b4d6ef858c6a936738f14d78b12851964f484dd444324bb925131dd9a21abac0834819128853a44238a0cbdce1ab5152de314349a9e5be44b084500004a1840001440011440001240071240005288440dc4a2140001288840dc4b423d91da3192222aab55cbd1991082380ac410e121ae290e14d05b39c58549e33cdbc5324ab4555d004c6ed6eaaeea52d1688866620b4085022e975863306ecea1250d4c15924b76d1345668b872452b22944d911199ab2bccdb63a5081200c183149918c5aa0aa4bb55c62b523cc35d63bac651e3cd136c654918a88652cd6ee46ac8a4210ea3214c8e352d70c3493160a68560a745396590e79086f934655cd1e339b2ac559222133b92a934c42081c823882ba0cabe40acae513421dd1b4de1534599459b53e53085200044a001c8a2110371296b15f228da0d9e995111d0ce2488a4414249ac44d0928c4d0b281b2a6e1ea421d719e2d726c9e1ae8029748736759b58b56b44433322201915cb810034c423a34202576caa75986b7869a76a985ba9629a894ad4e1a61ea1e5488ccd1104195d21c068c84acd049332141dae5425b2a62e996124e7258778494ab9448876662536253257683104021530a741a48b1b6795269ca3b2c9a35b798638ac2c59c121480011440011280071240071180101140106288440dc4b329c5cd52db39bc1423942392a29308183900b2c88dd659ab4c32e39252c1c51ce5ca5b5653e1ca26520504e4a8eeb154d66c86c86c820a0c64134e372378358e9624c712b78c5950a48b12790eb69280a200089200388a0081969cb5aa689a4882555244427776661032037107154c74554714568b2693acb892893abca89bc32c9e131a98da56a6e2b0c9998955491109dd5dc40c81e04105a625516106d1db09d4eea8f26a62f0f22e8e49aa0 []
private def s16 : State := ⟨[2562,1537,481,31],(readVec13 [0x11808a0449900c406103041810c046013003500a405102841410a04501280530094049024412109044811a00c806203081820c08,0x442214109084441820a10485102841410a044902441210904450224111088443021410908443101840c105202881420940490244,0x111088444122050908444212105050824411208503081440920449104842411120888]),(selectMasks 0x3cff79e3fffdfe578c00 initialPairs)⟩
private def t16 := readTree 201 0x60400060200422801a904000902004229520000c820034810035020005010024900034880034a0000c90003c94b10000701001b00801b0100030080114a11400011200422851000050801048801c490000488011494200012200092100092080092200012100209200308a0031120001110020910030890030c20000a20008a1000f93444396922223868869757839016a20174b0297ab2c4084389154aba1bc65376953a8bcb37c65549e10890030c20000a20008a200021444806822800c44800064c918c918c98c919de2d6912a5562005081c5e2dd402e2652e94d886b1648c5a572d25a2b18f1ea1728824800124200124100118403314403311400662486a486a4a4872eeeccd220e70874102f96ec3963225681152a8a553660b314a4d70ec51c1111222199c2d4cd44bcdde435aabe528818134083918a2329aa58c4de2d3b2d63da564c39cd3643b2520861000051000451000049001c4900014a48a1000091000490800490400491000089001c88801c88401c8900024a222199991112aac32bb2cb28828138bc25191a0d91a0ad58343ce035e4c3d4ab5d45c3cd3364c044400e44200e44888958cd51159e2191e699d6904194a0c66ca28cec4928694325d2cdb011e4196e5dc3226e0e602210071244446666a8ca8c8f48ab316cb4c208070e31254a66a254436a94d712e9814f7120d38d30f74f7341420001220009210009220000a20030920033144443333222555765a65865105238718749133b24241590b67a8c06cb879aa50b9cba866c9210a400089467264444c8ed0f0930f5156cb48d892620ec36aa14784256862538d160eb9500c8f294b386f1536b674819c191153232d4b2a32cd3a5bc4883411ba80c98de1618a1e34b8525c2b0244bae44d515a5bcb04444888666b5370ad8f3314cf4b94c21604cb020e46289866e96b537894cf1270b4f732d8b0ec938242280002521840001440011420011440001240071220071240007265264ea4a6550f2acc954c8b10866620e4280d37423516ac730a7881134e4128eb1658acf34d8f696748091003893443593b36b59674288825b94aa57810631220a49811abc78a8430285647673a5cc07465b76952cba010c20000a20008a20001932752532a3289566874587433349610a2145061a8b5631ab69c3c20978a2094587bc6a78b79c4b39e08dc951949954dae551122a0c8d44188421e6a29045211cf1099c166e9a08e6eda8d41eea6f258474ec8b88f8f78d0b30b304666576c68cea2180844115702a26e277538e526cb498eb1328d50af452d775504a29929ba9c3544239199bcba1334d0859082c532318943e0cb41a904d25dd064badb12a3dd4e1ce0861000051000451000049001c4900014994195b929922bb234233352bba1998841082cb0db4de38bc1e61b202d5c1205bad49544a644ad51d0046ca690846894ad29110ef646aa8a02c602e534d5000cf10eb652628b4c78372b536c84f572e534211400011200422851000050801048801c490000488011494200012200092100092080092200012100209200308a0031120001110020910030890030c20000a20008a1000f94327432643254328666c8177790825a1076a9697a5796974b23851a304518bc23c4518b80cba19a10890030c20000a20008a20002144943333555a666b7a97c8762586a486910301227c43511c4554b64a867b9c207cb2a988a09b7b8c2a9a60dca90a19e99ca8d991e24d226eec888c0584156866da421ec2cb11a9f0d215e550e0b2a0e6b1590e80430800028800228800024800e248000a52a1caa1e2a1b2a35534c5bbbc643cb551110859896044d40bc510b95528235ce1a298635c9a2b5cb39645d5050800048800248400248800028800c24800cc555551110ccdd999e19e19e040e4488a694ed12d445159d82ca6a21f028a6c21a6aef0ea3842900022520d598d90d51d5e1955664a1a49292ddc41404a0824726d9506a5ed0cb1e2e9eb224cd29af14eb20a887534594634654788a95576663932a2104b1227880a861b63152c60c7935cb2a9340b9a45978a9824400184aa40001904006a04000a020044296020006010021158800022508a000089002114308000288002284002288000284008a5cd0c88aa2d29db0d4d221695591edaa7006049640c1488ec20f0c51a9e6e2d6b191e5286f1e5ab2609daea8233358576cc257343484544a876227250131006a93b4859a82c473692cb86417589b17b95ab762a946a4096951d11ae499d4e719ce4cd499a0ae8a56805c50e20140d10d8322da86c965c58aa1d329ef25672e28b2eb046954893b6b8342225396987677a355568c0142007acb2395572b49317c8613ba64c8916c8a473158babaaa16b11e56a22695d0888d2199e26a250ccd9b00548006f189c958ce8d96b2e11e692065f2e692d5e04e6d1aeb04228000224008450c20000a20008a10008a20000a1002292c2865756c79a6932358573439a8c9b6201570341093b53a052a26a9c7b48c8b16274716a48cbbc84a9a62b0a6a26994db0eee5684444c94c91931c24a2d1809c546d45dc698c13249808f21514d22a4dad2328054443b3a78a6a64554392c7b268623a55a9b01480022946b3356c7567421598b81c7ab3919a78ba197c3a80955292324d20c94cac91eea3258921dddad998d984140441965e9161dd9da0f24ad6b0a4d2a2ef2250e4ef28aead84a90000641001a40801a8100028080114a580800180400845620000e1000391430800028800228400228800028400824400e248000244009052284000244001242001241001244000242004222007221007224000222004a2889666664444ecb0caeca02f28032860476484166cf97314aeca353174a2d0f390d748ea5241108038932443255327c6748b99ba97701415a801460854707963c62ba5823ab584c6a37928296a39294148e508d158d922666ee992ea9404d5c086242e9242dae54b059e0c8c7121d4e94a19329f19f260430800028800228800064e22309c8ea59994e55d15550e591d8070494ac2196ca282420d51cb2e2b0524dec52e9f119ef0daa8023332472569a98c3a6865ba9b844012b7a761039607c360c25b1483c54879b42ab588159429698225dca51a2a89d11150e0cdd96d8d9551f20048640e9e91980d42af06609ea5dace3086d6092716f28a316a849964450f094d1368716e6ef46ccad0a88ae2046a213843242e916d8794a8d36b460d0f3971447417298cf5415b51d64b12b35cc3c9c3c943a12a608338c01add60d35e0dd61c4922ba43829954a29301922ba4e0861000051000450800451000050801048801c4900004880120a44440082511000110801108801d0900010880104880e0a1000091000490800490400491000090801088801c88401c890003cc42000422000c21000c20800c22000421002411003c10803c1200041100211101c11081c242000222000a21000f9013140216897508647023564278a7358426986253497975a3264088401c4b199a4a232c2c29b3cd3bb9b00a8a0115183da3853d1b48c11dd4c59232e0e34dc5cd142c8088a870712cac6d4a8f7114e52e02920e4628d5668c019534a304f6c3246b78b0f93655458b28218400014400114400032ad566c6f288e6e8b0d706904444cf40363304a16f0474408153834a8d6d6f26b14309538eb386d381999b332aac32a4a33da95513c9480b082143c1d5831d0598a3cc5e1530e4c5ba2ce392454ca0960200009588000384000e453aba61b331c32936221ad215c3c12ca539188300c053dd48cdbb240dac91a65643d291db5e4511621accbd50e8d6b5091444868a73124ae4d670ca0282046f8e52008f9134344c76b886330aced70ad6b5872f382a8194ca0992918088e3ab1e0003495423d8b52cd63b0829241359e3c23c995b0c3aa1cc0219584e06a8857296c4676b1304ee6d0eaa4d202834030f210810b6af356ce784b6d5284d4846f38474ccf382c685445ba49b737836a7362987cc556882b1040510281a5471896c254b3c689637a92bcc9ba427329a6a619e24cd290d11596e0d609ac964ca180529ec49d9280d43102704a0e6e9e1449aa66e8d6e1d8a604b10000701001b00801b0100030080114a1240001220042250800048800248400248800048400824800c44800044400824400c30800028800228400228800028400824400fe6221de55550c90c90c841805098672de1695e06d0ca9a700d25ae8a880de5ad72ccd62097ca3a875556948b368228364473105071422c514a12b5a9063c978b7908a3bc638b4925c3bc9820a5e520aa9d159cdad5210dd216cd840a4680f2e45ead45e1a59520ec9418ca12701ca92b08d9670428800028400824400e248000244008a50900010880104880e0a10000910004908004910000908010490018890000888010488018610000510004508007cc42000422000c21000c22000421002412003412000411002211014242000222000a21000a2200022100221200379103451023182587987164065923a96485327732064587692601969c8d14de25a5189eea0d20dd5005a9406c9a0a4a433025c6a0d52d5a05d28eb2d0db2cca50a040006040376020283298080e290000688001ccac0400012b10000708001c8a11400012861000051000451000049001c4900014c939952929953333a3d9ca299e2c4a55308390a400b1d33c8a9d6631d204e5c102dc23ce15c4ad33dc25ad504b4888cd0b04e8730684738b76f52e4a0282c70035700916cd811327584b6eb26f4492d8556f84a6eb4821480011280072286e86ca6c9972d110aee58cf2aaa4888210144c21162b70af2e838984752ae65935676d952c6e51749481bc1d64a9aaad4a4242322111119980a8834390c2a16310061d9dc64b5233dcc3d2dcacdbb521cd105524ec590f379486aa86cc86f30cab4cf2204026a032b738cb2388c699174e486cf1724f9516914e476d54543dccbc54c4b39b331aaa9a2223a52c25881009902e308c2b4ba2b4bd9a56314dbd41cc59564395e521d40c0407025620000e020036020001945842845836672a744aa7a5259396268671045103916abca514cba47863b9250b79283bc73296029bc78a82254a2499626111d15a98d4e594d4408050ded904519eadaa240c959ed6a4b0e5eb0a6309eeae60 []
private def s15 : State := ⟨[2562,1537,481,31],(readVec13 [0x1140893201880c206083021808c026006a01480a205082821408a02500a60128092048824212089023401900c406103041810c04,0x42821210888304142090a20508282140892048824212088a0448222110886042821210886203081820a405102841280920488230,0x2221108882440a121088842420a0a1048822410a06102881240892209084822241110884]),(selectMasks 0x3cff79e3fffdfe578c00 initialPairs)⟩
private def t15 := readTree 210 0x801a520800025520000d10003c880074900075020004820074810074a0000c90003c88008514b0100004ac40001c20007c1000e3290a200009200389100389200008a00808900808a0003928400024400124100124400022400722100722400011400e11200e21400012400e12200e184000144001142001f264aa64886532651110eead28212460e2b16e8e31230912b878568cb457472ac960d94f4196ecd53808900809422402829000228400225000e24400ea48d108e648e209559ed6b2162d21d25904280d841d197257063255644a10e6e9cca1eaeca99f28add8d92a01120141420011220073266684444aaaee91308f4b36a86f0a2040cc83526562582ea70f5990ad3716128e17953086ed52cb3c2184000144001144000124007124000528c954ca64ca20c92251aa715df162951ae04240d841d61ea5c722d0516cf14992a4a60edb2a92decb299d8ab028400024400124400022400722400012401462431042ee42cc42cd70e97275642800870ce0f06cc70ab256a292f03459608f72a14a932b2021480011246cc46aa50e4699195996ab488376cf0138462c212c0b6ac810968ae52c6f03470435768f4f342714f4821b39aaa5ba19565cac514bcc4333085a1ba900d3628ab65cc48b2385629da13c64213cdd19414d0908a000094851000049001c48801c490001094200012200092080092200011200391080391200009200a09100a10a00008a00a08900a0c20000a20008a1000f944443333222275658510690178429334122341249a50768b05ba8769a5689768ba755b8c048801c491d3aaabb33131a3934c4459dbe22180d288124d5822a40341ab0bde11d49e3b4d5bc149be4d2144d012aaa8f113554caf6664e64d70c64d4c8e20a082406b0e30a37479533871496f7258cf08d9564d7299854c661dc2cc92b3ad3dcc3331a51a39e223e15082992480e53248d3360d5c49dab9528215c183e5c5e413ad3550861000051000451000049001c49000149bbbc2224511312ca19c493325c94480e4081a8bdd223b01603bc3149aa5d1c294de4ad35ce1ad35500cccd50aa46664852788eee48b486820d40f0b22ca2ea2f86d755300684a059307956f69138491342484a001c49001c48801c460040450040448041892400092200092080091400391200391080388c00708a0070890070940070920070910070a40008a20008a1000f92432432432438765103420987b516a1919aba1872340876562ab894a985630657b5c88045003844803845005044805051000450800449001c48801c45004044804288998910aabb5b9b34aad1023c254821ab01029ab163918dc5398d964c48c355b5cd38c0c7022402025554e4924aa488e1ca6f2ad8edd09cd1841681a201705c569120c6c52af248d9e51d66ce298ae19cdd290222669b77b857893763c5394378484bc610230451a2a6162cb7196c6ab83457c9708a52398a05b9485ba6121440001240071220071240001140101120101140007250800048800248200248800044800e44200e44800022801c22401c42800024801c24401c308000288002284003e59d9a55551110cccd5e19595841640a05a90d50ed0c48c5d25680a1ec1ae9ca26de2a4a8b1ee2601120101284480505200045080044a001c48801d4a11200e122488246624aa30f71388eaeb3174660d84d520c96a6790aae610082854f38a437095234f64e33517401220009208009120039108038940070890073155554444333368969686108072720151434b35351463a96b7896b82abca829762a9888044805050800448801cca2229999b333bab4b4cb53c13e3a4883029128d2618989231a3a5db4d464485ad04955c2e45954d0861000051000451000049001c4900014a4428000250e150d968d9d0d725de22e9998ae152441d0cb02e05885f29e246585014f0aacd5026ca99e6d6ae30a9012400e1268ca6ece694a6af0aad28e509020a6044d303794ea834c2f620916f452941052d378b453712814200012200092200011200391200009200a31676695554444335786565610530272816b485a14413b34957028ab06ba7298ba32a9788c0d294d1d4d98d16e1a729dda488a2a32dd8410d489422ad8464a9b06470d201da6900e2def1d16a61ee90a0400090400e90200e32a90000688001c8a580800025620000e10003914861000051000450800451000049001c48801c490001ca9d5299145c4144a13d2b34bd39da994882183b0d630923c40ab2c291e5ca51b90455e22bdcb04a365cdd4024400e248d115555aac8d19f1a8daac9caac89cc426005261171d504ec5711ae80a5e01ace1e9a720f099ce5ea90430800028800228800064c998c954c92ae6f2e5912620556acc81d8de84419531520101630e6ca9b04acdc6a5a6311ea460a0a8834445662aa367268635248957452310650782914ab16b8a491a57403a28065839b793c2937b8c9a08ac9d22a61d2690d5cd90dace19995561dc408c0564855a08571da0e5029e2c30e612eb12e68a99ee51aea899942a82824a63453b53473457774685951023015698a779168175790c3b24a640cb9828bc6ac56ab23ba812184000144001142001144000124007122007124000728710e6cca4aa8f14c5154a4f246886a4218603370f52ca28a2916d90608ed274b6d2594578e805972f480910038927249666333a343473b7952868b4888501321059a2c96602a3b06c94b1a5678347bab45c791847a5a010c20000a20008a20001943774b995356585696792836674b34b10530128a7c1a91675977c463b98a235402ac86b250b8c2a9e112d0db0d555d619708ca5e59e4dd841428490a11ca990546f10d41daa2c2ce5a1ee0a5e2e9a584ac66a911056966c784874d2af0d472e98ee8e8036a240e738100d348d0b723065426b855172f58a96e8539596031a32caac2b95a9a9193a24c553bd31a3400a8b10536102821ca258dcd43e1ca8b1954244d963e5c1d52120401c252a40001a20007a100103292c40001c20007c100103290a40008a100089400389100388c008089008314912400092200092080091400391200391080390c00810a008108808492362362442367755384a10a20017a794951b4b578ab12986ca34c2b4893958676387955690091000490400489001c88401c850040844041892a922119b320c9ab3842145180aa39a1831ac833a94bb0d310aa4c8dd3945cb8d3d440422020249dc9108cda1950d95d6e0d50418800865d2f121c4dc69a4c969e4d32cda2d6a5a2b2166d6a5077723526528668733594247481052043a17621319a93c78b6254098bacab789c95b64086ab496050800448801c448040c92a922119b363e2e4399c330aa56604b95d2082a1821b5982335614a8bdb95ac0c8d4393cc0d5c34f110f6cb74e5986878ae6b54932710cccb4620e0493230d42d125430c54d7814a86e784eb61788f68a58775012aa3b1ddc6429a13ba5c9d4b5cdb251b3c0829000c2d3dba8d5bd0e44c33921ab5e121e34992349e4554d50d8d6d458b97488866644422374a2b8a60f2d11206284846026484026eb750cecb374cf4328eb1752a94828863b59a4cc653a623a35aa3992887775737b74106042718ba1bc98a18cc8799a0b53243c465b0792656bc542b20ddcd90d54e922d51d155988a2aa1ee16d8410c00885c5a9a89d72865acd2616d9d4e25f2272ee0926a9048e0c9dc9551eaf31954a961a66d26b21af044441c8c104df25e60d725984816d2a1d49acea32d28a429921a2b878737409383116229aa221100435b87460a5612352121502594368797043873986a9b80461c960d55220a66252c9d64e8a55ad5332899948420c005946ae325e5f0691e2e8d09655ace2c90e9e9c992e90546a64d084c4f864cb2906d590ecc88662322204a00e368aeae8d3028978653158ad596725953707730cf955812da51dc624459553b3a39b94991da2988402b0490dd0c515348c50abce35a1ba294d9c4a33b2a19500950200009548000344000f420020652c0400012b10000708001f040040ca18400014400114400012400712400011401011400072914200012200092080092200011200391080391200010a00810880810a0005132932632752548474543103260b49871175aa51b51893427a89620a4c9635b87c0b67a89900844040492211992a93b3a4b53653b180a0ad400a45c9a382d83b9a934c2d9d315bcd1c24c1534dce490650c4e75264b6a8a8ad32c71020e64880b0e2cf16343163346b408c4e480b66ed5391394d752c21480011280072289a151c8ccae59611d0d50c9a164c430ac268606ade0a8de06f1c90d9d6e9015aeb25a3011a564e702652332792765934546498510a20487ab5139381793511b05467a8974269bab63c86a8c8e0c94c909cd9ee6d299a5544e90821cf2a444141b11941d0d950e2de68ae06b11d462a46ca4a50a783bb22269897443845573643a578654b610230951a2b1b15c2bcaab3c40687909367a48c28749876c6aaa2b08ae2629524e1ce5cd54d129a1919d8408c15d90624ac62c944711c18f29526c0a72ad1ca1f2a6ce290430800028800228800024800e248000228020228000e6aa5ced0e70d8d959195cd54910a209d842826086ad52e10546332ae41498dd20d80b26ddf29270a9da909746765729436425b72aa4835832384a10709385016a86a1b2bc1a169c2a3457728c945c6b43b598a012c0400012b10000708001c8c93991b15ab53a993a33a2aa445b44b9c208104a8c4e1d1d28d8c3da02a45e311386349d45d1a53b4e52540892751112d46206204208452d7958af02e0c48a64b648a68a602ed37546196d235904e930c0393412b34413ad1bb9ac9a223252b2308103389acb8b5ad40a4e4051a13ad834614d45964d951ca4b0e39625634f493840c40c80e6152946c42f0b96212714d2d2f0990d036a54e8602c0a864f78e58a65294825328e6e4eec8c6c4cb886b65514926576222220ea0d03379574735364b9360eb90864c08b866508ec5095915814ba4b9331b4b1aaa2a2a2998810230460c39bd0de0c0b29b255c952cc15d953a194bc29c806538255572d42764604020ac6e4e2e0f092aec8113593516b17544d0eca864218eca62a392403927402580800025620000e10003e08007194546354c675232b22986848a28767473105a097816b8b13ca91bcba10c872539529076433ac6c96524a4260d5c99225c95e19595a4d290d0c4094d806106ce6df2e8662994261c9418de8acb26a8a1d2a605cc2543753a36293584838281079b6407a1c12ab912ab691876054323896b4475a257c38902dc64deb24f28866c0c0805d58d898582125d1582e2b2562e0ae8ade1241944e9d950c8405e4c8d4680 []
private def s14 : State := ⟨[1537,481,31],(readVec13 [0xa805202881420a0850228094029804a0248122090848224092026803201880c206083021808c025802a01480a205082821408a02,0x224111088443021410908443101840c106042901440a1050425012409104842301140890445900c406103041810c046013005801,0x8244112085030814409204491048424112048904442211104850424211108483041420910445102841410a044902441210904450,0x111088444122050908444212105050]),(selectMasks 0x3eff79e3fffdfe7f8c00 initialPairs)⟩
private def t14 := readTree 242 0x94040284a80805b20000b02001b01001b00801b02000301002281002a80802aa0000a82001a81001a80801a8200028100279a40001a04003a02003a01003a04000a0200490200590100594000190400390200390100390400090200490100af29620000e02001e01001e00801e020006010026008053942220142444401461000051000450800450400451000050801049000c45000c49000048801048402844800c450000448013c94200012200092100092080092200012100211200190a00191200011100209100290900190a000109002089002f948220142504402d21000111000510800510400511000110801109000d05000d09000108801108402904800d050001048013cc42000422000c21000c20800c22000421002412001c0a001c12000411002410805409001c0a00040900240880579866664cd0ef6e48890f6ae904028d4072260b6d786e4c08f4490d538a31784b536e2b953114528ab340218400014400114200114400014200412400312400012200482884800c850000848010ca284000244001242001241001244000242004224003214003224000222004a2904800d050001048010ca222199991112cc3463b42cb42884b00d3a211d9ca111d8d092b044bd64c28563dc2b565cbdbc2d635d208d4466648aaa8cb074892520254e0372d701868a0b3870694d0af64c522f7594972d042e70cf9341420001220009208009220000a200710a001b125224333458456374c5255929328102770961a2719358ba93b1c430867ca52a486b9640a988c4ba67ba40a1000091000490400491000089001c88401c89000049005048804e4a4140001290840504a4440014420014410014440004240074220074210074240008310800108800308400308200308800104800f04400f04200f048000848016844016842017028000828016908001e4410c918408da454e1ea5d4566159c8d1c0e1509a1e6990ac125ae9b04220074210072246664aaa8884eaf2c20b0c5136267428a8748ed624d00b366e13169404f12124cf4d9142b219121ab22b3bbb4a881c114054a0bd910bdd0bd9ada6434d34a8541a20362c1b4d3e4708e6494648aa48b6aece7322046e413114eac3438ab22e2860d537166130c7690d4495970d928218400014400114400032911200190a00191200010a00610900190a000314508000488002484002482002488000a494890ccd161158d1114954e64ca040e9c05e589260d586a4ac710eade3254a01aaddb2ea622c31d9ea90242001241001228dd50e90de0de4aeedddd55511841c924085b16f069d456a514ca0271ade0d8ab0c209924e9a2ea7058ba879974227c35c95b46a6104533206118b3aa969b8267457bc35704688c594b74062a3294084800c4a2120201266a690cc844964888aa72d72476b0e4028aec13550680ccb804c78e83794f13163359662a50330f74f94c12100092080092080f0a400ea1483003c82403c82403e64cccc888991d69595211c4299d1424c64d490904e8ac5eae1a5a01ea55b2e611c26e22e305372444232596438855104397620918719ba4851a5b530c783a269b738a2c04676b861222401b224000228a100009100049040049100010babba225c63551942192a9921908244d81b0bbd8e22c530bd4c18134ae61482bdb14535a14e54d4e0310038482002462151998c88e48cdca169951840e10906e4320c59a04aa310c826df165969edc165169ce6ae5024800124100114801a14401942920c020a0a0209144423333626596b522ba10345271948745813219b3a860ba9587560a890bc72a07697c8c10501044aa2919993923b1ab2881323b104a4528d59ac0dc8bd84a425cbd453449401bd36410ccc4aab284868a68d3620a6f06500e20c374ac3153887450f9768f46924568b30f50c1420001220009220000a2009a125224333457534745255323210268470b819241a359cc69143608ba7520b6798a7b68b9a6a941221201112892000c8a000c86000c8a004489000c85000c86003085003084800e4a1112452cab4b199994392392ad08125305c8e118a98aaa3329a104d5c3cd3c65bda4c653c34de34f044802242800642801842400685212249dc9291b2c3911351cc1d00933a28b845a2d00132d2564b0dbc14c1db9c4e2ddb8cc1b24c0d04c88aab3468a6b0484ea20ac648e212f8562942a518ec6152f2950c74ad2f061136d1823555696472472444278963263975c5b1069a380a185547167429b1b42503a8c7628ca9c6bb80ac3caa22665a15610931d132a72d4cd4c411cc9885c31a5205686ac9630c291ed0d5da2e09c25acca48449000645000643000645002244800642800643001842801842400642802442402365214008a12001a0a001a0c00620a006209001a0a009209008c184800382800381800344800b82400381400342800b42400b81200341800b41400b41200b448003428003418003f220ca864ae82097304274a4356f0ac74c4ae8126d4ec60e8530c83c322211119a1bcc2c08439b290cb505a0a391421d05e534ba854c43cab4a9dd2d4208b4e66e8ce8eee888464c712b374c208b0465203744f068a25916ed7134874cb2a16d51396d8b342422200a30800028800228400228200228800028400824400e24200e248000244008224020222020228000224009e4a10000910004908004904004910000908010508014504014890000888010488014484014850000848010448017ca4440004420044220074240004220044120104140004120048310800108800308400308800108400904400f048001044008844017028001024008824016908000888002884003e4408050c6695e24d9e2959e5099e610d69580c92148211d8e2996490dc05295274243374648510402891391ba7b19453b3655a02768924a7689ba50836263a746c8e04440404a11100518400014400114100114400012400712100712400082844404c8500008a450800048800248400248200248800044800e44400e44200e44800125d196188c94ce4d09d95da804c5242af0eca128095302895a05eea4e5d90af19c5661960e5ee260248001242001241001148022222007221007632aa474892c6e4a8c6c682080e4f302a5144a3236ad4b2618d6f0680f974c7712c68f0571201420001220009208009220000a2009910803b16aab9b772254354354541040821a59a8c2b78176a217c5906a83840cb93643765392ba329009200049080049040048a001c88801c88401c4a008449004c44404e4cb41bbab2992a12a119908284a13a3489e3d60a98b8c19305c23b2954c520435c1bdcadcc8024200e250888028a40008a0800994844406486005885005844404d0a52b3324a4199baa544a93ab94d084139081dd1bcb3d8be3589a510462cc2a5ce0452a4e231dd634f042808022203242802c22202685d5c950cd5909a65a1e0a8c05c5890166dc28ca4c0e2e3298661551a29d284af256dd098e4011101313554b316f66ac88d2e64884664a212447020d14a96a86282d9566410f2c18f30cb36eeb951277300888028a080091422207e48402c44402e44202e43002c42802c22202642802f0555670a091ddc9246210c982a8ec441d55e1b19ce59a148d2f2908ea4404a522404d1ef2381110131244ac8e868eaf34c8c6644b02080e71342245072d24f5797680ca70f748d0b78f74b2d271c21840001440011420011440001420041220071240001220048288500008480108a450800048800248400248200248800048400844400e44200e44800044400945e61999554d0d0c90c90ca68840c1edea06f1986555a84e44902dea310cb261ea09029e6d972f167022100712a8caed2e74c4450668c8aef675202824a4174847387412c6170a8d8f166ea317394ce30939571133c1420001220009210009220001210020a1009b1525847a273277342a26346541020a598695c1842c1b1c15b360478a923679a8c74a06398b6cb98048804c4a28400024400124100124400022400722100722400072e8cb0c464a672684ecaed40262497121865708144b2814ac30f75272d8856ece2b30b0795728110803892625885456899a7684874541063a3270b229518a19a131c08473b69675b34c50a6487299b9210c20000a20008a200019488500004a555423889aa37862869674346672ba7410903215cb5a6141b589ca48967a3cb26740c23b78093ca295bca80a100009100049080049100008500f88480f58aab22353cbb1921929919208102ca1b43ad48a28d8c48e118343d5b95064b4325bc55d5cc80ccc6aaf0e8af5290a8a69726ef5820a4d242016d530b2e302d78eb448771498f6691658707592d3824448000256655e16d9e18c8921a15110ccc41425c85d064d0a08e8ea72d6281e719d822b2d6932e2d88a66014401912cad2f5326eb288875448421104aec208cc294e86256752640eb16052b715318a6cf79141420001220009220000a2009a125243345753945253632103047621a682b7135b98691430a6897524097a8b48aa6a7881221201112aaf4e8d2d06676a8f2ea48978d250a420e49242178a68351274b026164d1892cf1374eb58d76c798d444521a1919299b9342c9514aca2085842b338ca3190e12dc20d9ac843b2148563a63c1cd3ad4a1538c75173114d334f8c66e52ed088420aac86420f690783273166814eb7144d8af3856cb4e844938211400011200411100a3242400822400a22200a308000288002284002282002288000284008248006228006248000244008242014224007e504402844809ca1000091000490800490400491000090801089000c85000c89000088801048801484800c850003ca08805a42000222000a21000a20800a22000221002212001a0a001a12000211002210805209001a0a0002090027988400084400184200184100184400084200482400381400382400082200482100a81200381400081200481100af220640220f1568ead37146a48d4f064934d2e865108ca526ea68530ece0218400014400114200114400014200412400312400012200482884800c850000848010ca284000244001242001241001244000242004224003214003224000222004a2904800d050001048010ca32d232b9999a32bbbc5554aaa00b910341d39e3d581ae5485260b594c30a4945e2a10ce458dac4b50088800288200288800084800e84200e84800024804e24404f0621000211000610800610400611000209001e08801e08401e09000089009c88409c88809e05000085009d210003c884199200b543ac8b24493b09218345282c91bb23aca1dabd49234050800048800248200248800028801c428006c61ddecccd99a524d5a51510d64d5804c8895e85c12cd180292602cc7209e916a0a6f3196a2c66f2a28028400024400124100124400022400722100722400012401412201392eeeed474a96ad06b112b286ccc6a038529340ee0d75210acf596c76285150a27388562b46428657940218400014400114400032911200190a00191200010a00610900190a000314508000488002484002482002488000a4da8d51115a1d9d155d8d990e90e04109484324d70519e206dee95202ea498caa31e6e0ea701e4aea8024200124100122a666b50ccceee88c874e6ae70d02064a84217268e298cc34f68a76112540b53712cb7450f8573341090018955554333487463444867a3b937782bbb60132829019c547030b58b5a543c19862167c2a67a89c7a26c9a61222401b224000228aaa6c6756e8d278cb188a68a714cee20644d7812eb23670e2e24348b005758c699457318f2092d51441240009208008a400d0a200ca1444359665357755533b47466104282380a1945c66317c1b65720b89a70a29ca89b347a2b900a1000091000491000051004d09b19aa222b2b22aab1b321a188194c390cd39ad92340bd40aa05c4e531d04bd94851043d4809109008894490006450006430006450022448006428006430018428018424007254ccd661999ded1110e9cd5ce1a040c9608672cd2c5299849d914f022ea416a6e2c15e4a9c0a266822401121400321400c21200342ccce6668892aaa9136d26c6853202c5714f020ecb26768941403255172764f0a958e4ecb0592c32222acb43b19c99a3322ba4ddde152900a144bb886521c02b60599e3248bc5144b62d5c155092cbd00892000c8a000c86000c8a004489000c85000c86003085003084800c850048848046caa1bb9c51c2cb432aaa3a19988193b2130850b3bacd22c9a44d35e2b8495dc1265184514c80b968668ef4a8e98f4c6ad14cac46402e53046916c328078ae04108c372eb394778e5234d70b2c003 []
private def s13 : State := ⟨[481,31],(readVec13 [0x9014805a00c806203081820c086023009802b005402901440a105042811404a013801a00c806203081820c08602300f003401600,0x12409104842301140890445900c406103041810c046013005801a805202881420a085022809402a00cc025012409104842411204,0x424211108483041420910445102841410a044902441210904450224111088443021410908443101840c106042901440a10504250,0x1110884441220509084442121050508244112085030814409204491048424112048904442211104850]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t13 := readTree 4 0xd00005b0000270000b32805803 []
private def s12 : State := ⟨[481,31],(readVec13 [0x6112c41610b045812a41510a845412941490a4452128c1450a245111c40e107043811a40d106843411940c9064432118c0c50624,0xa114c426113049814a42511284941494249124492148c24512249113441a10d046813241910c846413141890c4462130c1850c24,0x7006443211904c816243111884c416143091844c2160c3051824c115442a11504a815242911484a415142891444a2150c2851424,0x9014805a00c806203081820c086023009802b005402901440a105042811404a013801a00c806203081820c08602300f003401600,0x12409104842301140890445900c406103041810c046013005801a805202881420a085022809402a00cc025012409104842411204,0x424211108483041420910445102841410a044902441210904450224111088443021410908443101840c106042901440a10504250,0x1110884441220509084442121050508244112085030814409204491048424112048904442211104850]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t12 := readTree 423 0xc84028c4800cc50000c48010c44029499080128a00018a0011890011888011c20001a20009a10009a08009a20001a100219200198a00199200019100279614000612004512005511005584000544001542001541001544000344002342002341002524000324002322002f3224009222014a22016d08000c88002c84002c82002c88000c84008c48006c28006c48000c44008a4400ac24007e644801644401661000251000650800650400651000250801249000e45000e49000248801248402a44800e450003cd08801542000522000d21000d20800d22000521002512001d0a001d12000511002491002d09001d0a00050900279c84000c44001c42001c41001c44000a44002a42002a41002c24000a24002a22002a21002c14000a14002a12002f2801a520400b20200b20100b2800032080072040072020072080012040092020154710000690000a88000a84000b01000281000a80800a80400a80200a90000681000e80800e80400e810002808013ca11200411100a2222400a22200a308000288002284002282002288000284008248006228006248000244008242014224006228001e4844008a1000091000490800490400491000090801089000c85000c89000088801048801484800c850000848013ca42000222000a21000a20800a2200012200112100112080121200011200111100111080120a00010a001109001795555444433332222104ba156324257312525139a0b8c6780c976ab7cb0a986076cba9863789410c20000a20008a10008a20000a10020920018920000910024144240064280004240086514200012200092100092080092200012100211200190a00191200011100251484000444001442001441001444000244002242002241002424000224002222002221002414000214002212002f2aaaa88886666444202d536ae488ca6648a2751618d4f2f96152d012d1974f80f250c8651c212001a0a001a1200020a00711080120a00010a0011090011420001220009208009220000a200710a001f12222333366644478647510175a8919a33b426244320795c8ba70cb85a9c60b98b405a85c36940a1000091000490400491000089001c88401c89000049005048804e4a41400012888866664444b4caf2cb16cb12214ec0e284706984462962ad014f734a0d72f130af5912b974d84740224000a21000a20800a14003a11003a1080391400aa1080a11080ac925552444233321038769175461485a3145b20948375a02978820a960a276965898210c20000a20008a2000194889000c85000c89000085003084800c8500018a24400124200124100124400042908000888002884002882002888000488004484004482004848000448004442004828000428004424004508001e555551110ccc88840dda1c544911d48d04952e83259e2b241e2da4228ec0a9a61a6d6202420012410012289080089040088a000889000888400886000885000884800a09111199aaaa2231cd38813b30bc160a1c0aa4a2983c4b655d9843cd483ac485d2435a1c6089000685000683000682406c48400448200445000444800444200443000442800442400585555110ccc888409d9d9c6150504cd5098ee421d422e6928c1e6242a189a951f02120031288480804a2444777325628335542224a6499a9510873601a439172c9ca7b1245c6b8a5b0c8989ba6c3c08a69724a408480086200d4904004c922992192192bbb3c44aaaa080b41b8438be5d42cad5a11864db5210535adb49d144e362149083003c82403c82403e42400448400248200248203c29003b04cccc888955115a1166504099dd9e44ef28a44d4d06d41e26011aac2961ae9025e1b0d6304889006c8900008a284000244001241001244000428aaa94d28448e4750e6eea7046032d70030b4e14e0a58cf6858736b56682d138c385307794684f380c400e120800912337285265965554666384a7109872401a35b6861c1a972a0b873462098b4ba954c739bc329409200049040045200685100650aa221151a9ab999924aaa123880b49335c21d392be640daa48343d052c4bd05b1904dd4e194a050800048800248800028802684c910c954c8c996e5221d151440a25d8205187162da8668d14229ec940de6d9aeb2ce5df0d250488480444a24800322800321800322801122400321400321800c21400c2120039292f6ccc90644466654894cead100334ae143860cc8a6e458694f7138b2c2b08f17593638512b6853c11200890a00190a006109001a1555522233344423a43b9292398a015768607956802b039b48b417a8129b7aa31c7981ca6467239a08ccd1a915526d1115dce8ae09e1619e0425aca8060d3071cd4da452c28965ee1dab1b1668a26f1d90e90445002244800642800643001842801842400642802442402304a10008a08008a040089200089080089040088a000889000888400886000885000884800892000c8a000c86000fcaaaa221999110814c3b588289a2c1ca11ad3cdac4254db4b051bb834513439be0eee888464c68b4e66e8ce912b374c200b0465234e5086a43970cf7134694cb216ad15396cb8693448040289540800140400845620000d20001510001508001602000502001501001500401520000d10003d0800859430800028800228400228800028400824400e248000244008224020228000224009652211002284000244001242001241001244000242004222007221007224000222004212010211010214000212004f2908000888002884002882002888000488004484004482004848000448004444004442004828000428004424005e50c90c90c90c8408186a5866ea232e9c66d00e559e0e131d658900e1d94def1695e1220211010128844008a1000091000490400491000089001c88401c8900020bbbb334acc5192299249924190809285bab60ce5cc53d3b419252de6121cc2d9a0456505bb2231acf044200e256e0ee9691088921555e5e1aa50c4009e072085e54919cd2c5629a4ef01a8de6a6db12ad1b0dcd6278450800048800248400248800048400844400e44800044400905ddd555ada2290c950ca50ca10c84049825d61865f1a16a1d4d082ea730c129ae6890e632eb2dd18de886436536869352554249b3ab288a8510024217451cb4c18a49856b8397ca02b6a5373697accb97a738a210c20000a20008a200009200389200029488500004a48a1000091000490800490400491000089001c88801c88401c8900024a42000222000a21000a20800a2200012200112100112080121200011200111100111080120a00010a00110880179423423423421020598751b619a1ba7a364076a85927436598340876639b8758b482088801c88401c8abcd54dda99111322ab3cb451d218803228c3965d290dc9140ab1e43a4824b59cbb56455a41ba1bad0044200e251e25691594c954d110ca4ca2a58a0404a5c0dd72e5098669a110d42b21d4a0e6daada2a819f2f1ed288b554346a9833439222674874bb6798710526301536842a161bcb287c0b95a3407c8a9987abc69c57a43a612442200449000248400248200245000e44400e44200ee55566662a1090e490e090d8840099dd866b260561a46c508e9adf0d2e1a80c9eae92dd4f160e5821100224200124100122200722100753993550caf0748d2e86a8c20046843794e35236d94f68d306a06ea512ec50a86caf064a91c110803893487765b924572353267276641002453a1816a738c5919b02cb348ab6849a65ba7a9b48c8239609d8a209114d6ad15dd96988d924400eea26f2c621e4505c4899e8d255d4a6cc2898f311a6a1526848a1000091000490800491000089001c88801c890001caaaa225b564109b109a909a10bcd0b003ab2622e45a2be3c909c3054094d03191c05d4dd41c304d044400e259d8a1490a0488850d04dc5721ea685c180d891692f11c318854c1e12165c0e4c616e4d96e0926065a64435254333989978c26425701a17b608c3204903bc29667c84532581b97aca18b57247b349a10a4000894910c00b10a00b10880b19489080584ab31a52daa1111daaaa39b5654a2180811c0bb125d2e30234c12dc0d1cb254e3ddb8c4e1dbc5644aa510482002255551d992099109949e48cce4400a52069506cd45a720d508ea26dc18a5eade8e99ee32610e503745853236229a43349746567610807521a4251536c71b59340987ba80479629bca8ab689b329808500588440588bc53dcb991412d22231aba9b5aa900cb45200e1024a28234163d0c9ddb9c34d0bb61ae5949add14e042202c254ca5e419d12a9a3b9b4cb1935235388031240aca8bdbc89cdbe533c1262e55905b2451d4292141acf17726ec66266624442e2e4d331542ac800b67088531125062f840ad4a0f28ececb6818c21202223329ae5599d14c4bb3daabcd3c5108213c180a1a8b4d9cbe40e5d0411cdab9652b04c15325be32d10912100b11100b91080b90c00b10a00b10880b10a00bb95c57a9b447964365a657352b83100298b8159b1a19bac4ba976238635a7206784253487632459808440584bd24c3b2b292b95492361a1ab4a88011c2118d298c0b3252dbb5c4d4bd9812a5e644d5bdc3acb0444a686ec70d16f953357296951620b48ec4025182af492d02e6130ad695266d6b188f8b247130620000e02003601003602000502001501001500401394228000224008450a20000a100209100389200009100229284000244001242001241001244000242004124006114006224000222004122006112006184000144001142001f2b0a88d554642c642a64286431814380ac988b7348eb36462f316c65210ecb2264ed0901752f6e473c21120061840001440011440004288900d0450018890000cb543e62288889922193192c2b91c348515b848e23a0ca34c8b1a85c652939d3421a9453401ad38ba2d1049000248400248200230806628806622800cc69e595a08ccc91dc9492244008d1868e199c4e1647092d64dc121d6a60ae96b122d919d6385a469bb2879233255487a5666a84397501082a710b63638b53a672a15c84389a4c97c4b5c1947bc6b2a410c20000a20008a2000092003892000294914200012200092100092080092200011200391100391080391200049536a76a96287824442555266010b48158c40495c5836a261b8432a1c379b6739cb92a37c835298088801c88401c8b33254bc12112c1b29b2a34ada08029b90b145140de48d3acc1a55821bd4c1d2cdb65ba45bb14c044200e251591669c8888cccd519519ea59840409e230ace4da864a91425e2ad52b22de6c1b1925ee0dd526828400024400124200124400014400612400663285490e8e70ae72b274a4440226a8cc11791240e045468d3916346acf798b44d2f57168f124214800113591332ae6e886a4a6506f444b2914ed4c20042c8d08572a8362d4076f58b06f18d6e54b79672f1893874c43a4a32cd92c152123c51b19e3bd2c08010c9a9bc98c8bb24603d459541362215d32d4ade35b23ce14010042560200009588000384000f82001c6521440001240071220071240001140101120101140007250800048800248200248800044800e44200e44800022801c22401c42800024801c24401c308000288002284003e4ce5e951085988554851084cc22b080da51950d50c10c168b2165da06ca9da645f2ea06ea5c5d5a701120101284480505200045080044a001c48801d4a11200e12928acd6471046ee46884ab95710cae2018683318aaf02c830eb204a6f53646f57944d379256d470c8f4812200092080091200391080389400708900731895544324432883277551002b761745a584147153503987aa2c968a36c9293ba6cc6248c044805050800448801ccab5c539942193a12a1ca2bbd454db080122c0b438dbd4d2dbd08192e3194dc64dd31921cab44b61cf0861000051000451000049001c4900014a669a579832953bbb82887254ca45643643100326461a8ab81b81c17b9342bc5a0234c578c97a56729cc675ac0a1000091000491000089001c8900004900518b23ad242192a992219441908011cb0b28d2a4c5458c381924bada139c34d53db4dd3cb22c80cd112f4466748ee4d64908b26ac746ad94200852eac7030e242d9837247694ae08b73595696d395072eb50242280002521440001240071220071240004250800048800248200248800044800e44200e448000248028244028428000228028224028308000288002284003e5995610c910ca20c99c4009c59065612e9ec55acc91e6280a6a1d0d8d6a4a4e996cd59e30122007125096c75486d847104aa8f4d30f6ec8202612434aeb950f1395470048cb60f0c76ad284f6858d8a73401aa513b235b9bd925193a32cb4db6512180c3082ab385384bd4e3c0dd1a12da3091c4ce415ac11a4ad5d30d132a650664b544d72c8a69148f50ee6cb020084e426af3562639020558c6a96a90ec938d6b3178ed5937543463ad229bcac42333313991a95c15b44da9880120e49e0e41dd309d5a4534ab829243e495d3d5ba4a9dcbd6084480544a1180101140101120103245000e44800e44200e23001c22801c22401c25001c24801c24401c29000228800228400225000e24800e24400fe51200051080051040050a001d08801d08401d060039044039048038860055044050844054920004910004904007caa190843386490db0ad0a10a9a43b02a194b993414a1ab183d44ca29b8022801c22401c22802822402828800228400224800e24400e2280202240214565d664c892a999a9da1504050c0a268c4a29a8a69a5e194d318914f011e16c1d4e09ed6382435263aa39549325546936a86bbcb2371016084965aca95b5a817b798b243560427ac7820c8742ab79a61620000d20001510001508001602000502001501001500801520000d02001d01001d00801d02000501002500805794308000288002284002282002288000284008248006228006248000244008242014224006228000224008222015e51088050921100228400024400124200124100124400024200422400321400322400022200422100a212003214000212004f2908000888002884002882002888000488004484004482004848000448004444004442004828000428004424005e5999955551110cccc40ca85909559050558d59263028ade1c32ea49c2e720a80aae25f25e40450800048800248400248800048400844800644800044400905209001a0a000209002195555444433336877928762c79210b22015341453a34c59136709ab8c8970c6ab729c68baa87b96a5a0121000111000510400511000109001d08401d0900008900c48880624b3332aaaa222198809394832a1aa1b234a8a38659544de1054bc544db9c1d495bac208a10000910004910000ca1bba1cb41b52adc3291113ba9a308494200bd90c8e3c3d2a5a1834ae51e30455cdb1d4632a65cd1d012b286c86a86ad8666b524d6888c202450e1526d5136f782927810ea54ac0530d4b64e8ed1950734218400014400114200114400014200412400312400012200482884800c850000848010ca284000244001242001241001244000242004224003214003224000222004a2908000888002884002882002888000488004484004482004848000448004444004442004828000428004424005e550c950c950c950dc26a042605e1e99db0589d4d0326c514c986acc092ae24916f26da28214003128884009050000850008848008a100009100049040049100020999991112a32a3e2e64ad20bc0450c809e131561c19491aca03b0d22848dbb3b2a0db22cbd5b4c048200226a5e89cc960910c8896125d0d99004594e8328920e022691808e2f159d5ce6e06b16e6d1da72ca6848a1000091000490400491000089001c88401c890001cd5ad4cc395e211a11122b31a99a280c34b80d131cb0161c81d125ac63b5aa0bd3444a2dd20ae3c3950044200e2511119998888ce4a1e88de956894d406d61e4212181902494cd9e946722c49ee164728ee9c4ef30a78756a4c69b56453244325532a329baa1068b7802741cc5a1b1718430298c65230b7496a38b937a994a010c20000a20008a2000194889000c85000c89000085003084800c8500018a24400124200124100124400042908000888002884002882002888000488004484004482004848000448004442004828000428004424004508001e599d95555110ccc40c9da85914545211c8d5a6dc20b2a02b09ee5e026880a2a4da6102420012410012352f44e64b04886444b092e86cc8022ca741944907611368c047196ace2f72b0f4b91368ed3985341090018948ce150989ddee0a4a9658d669519ed3042258e804cac4871decade964192332552da115da54c32130e88228003128444eea75133106e48a4cc468212d48a60250c2f710cf2265408cb74877396614ad8eb345244c4cd5dd9361b2a1b2a1a9b2664108022bba0acd60db8e34e43b45d1129c4d1a314501d39411cc0911200d9120001145080004880024820024880008515590e5d21920c9cd8996496a8410a4c8294e06586b06c6921432e5e09ae4df2dea1942deace602410011287484b97724c24442c62862990f42a0600e8512ad10a4d042a612d468eb534f69862d532924199c3adabcb22ba2111141b3ad25080d5ac3011a5929498e64bc04aa532384c55d3641be34d9cc0ea4a8c870cec68cca510a8a871642012472f42ad0291751362ead87254c94f6586574e1926e930244240222512400191400190c00191400891200190a00190c00610a006109001c9ab7a27325824432225849743664011653a09a24038689a460238bc567b739581ac5b9c4769bb29a089004485000c85003084800d092323b3aaac31199c24c3b3a52c0801d4918ca1a8bd8ad15ad4316243b55cb23dd1035c4e624b094aad8644494711132eaceac6ed15132029166a420b0e1936413388b026d4f4c3966f5686f8d484b40222801122400321400321800c21400c21200321401221201182508004504004502004490004484004482004450004448004442004430004428004424004490006450006430007e59995611d0ccc40c9611e85a155c9058d924218a9d68a6011e68a082a4e6de0899a447225865a2584b8c34767655010b6a9321306442c245597c6a9b83acb765b3c81ab37896160200060100211588000384000f820020652184000144001142001141001144000142004122007121007124000122004112010111010114000112004e28a1000091000490800491000090801088801c890000888010848040850000848012ca878666555b9a432543294328432100421856a69855816c75104379acb93b27ca8324cb79aa3cb7667a21ddd9a4a08d6d50d50d50c4029085e4b1a3049c6f1d81612ea4d52ce8a26cd61a69161d98e4886a86b27486b35573772348939c4a9551005321a571b712985ac978b63ca24638b497a0689c4ac246bcba804440404a1840001440011410011440001240071210071240007288500004a450800048800248400248800044800e44400e448000e65a62212acd88d608d648d6491040149de60522b05063052b0969ed8d8e4adeb014f12e4e99d59270222007128ef98c94662444286826e2acb04134b68c0e4ad08f64e06c08331456e2b37512630cb226b1507343ada5532c29922192a9939933b25880983c4da6552dc3520b491acba5c291833ca604b3944e5414e0eae96c9508486850704e6e4b938b96200654c2e950d0e30e332a8476d4b0124b758692b75972c6d140090803894290002282002455d8dea725c8cf09a71edc951110e15b1a8402ca0a14d0685511c452e49aace31d625a82dda731a2d4ea6a014100112d0f152e506646d2caaa888d28a9084a2148064e2a7634c66a368f370d4500b374f0852d914572f93c21840001440011420011440001420041220071240001220048288500008480108a28400024400124200124400024200422200722400022200482eeeaab72d114864a8652865086420264c0eb70338f314b0eb8860d57286054d97449730d9596ecf3c35512a33c4429bb91a4a9c29b4cba88049910d3c8dcc53c6458b2b9e12501e312da632da4e235524f1353756a4e744888caa6d146cee692a40210c50328eb6b2e17888e6d4248b9502c7857946c4e77133744218400014400114400032910a000094448000252c24b9645c11139322ab25321d4a19808534d8a959ca9e1c901adb0a5463c248b3ad13c256465bdbd00e897506b526aaa8ee8d244472202c48ec08b716e434aa4ee940730d4c19307737472c7709243d3a34a22c921a141c12939b352880193518ba365c60c2e38a14dad64049532c9a42dd4bdb3cb088eb0ad0ce46664d2d4ea492c7462106544a0862aad4234922c4612f710f9572f60d28b0998f301cc1db226394a53aa411992b4b93408092a2980d5e341521d6319302bcc3a834dc5524663cdda4d0cb308d4ce96666aeeb0845489076786eb62006504c326830f7739842ca7974f2112b4e94d18b9528d54824224064228000224008650c20000a20008a10008a08008a20000a100209100389080389200009100251827397aab92396666484454a54253974901041569ab068aa4366ccb51832791472c8b7c9532b8a3cb727baa048401c492aa539cd35541441a24c4a11ac2c65e1a100bc0832d485c02ca53530ad921bd340b959bde2192c9b15cdd5090c20000a20008a08008a200009200389080389200039a7a978b365245324ab268683955447c81004212a51c8a515c49a03c869b7728a963bc473b696bc837ba4048401c4ac93bb9a2a3514341b4a9921cdc552ba08053099450e3c48a3e5015b2a1c4a1de2db4152e5bac95bd00c590e75356aaa893450e670ac4acead250e200a82878a7469635832d6b9304e10d64f356c512f4f84754c21840001440011420011440001420041220071240001220048288500008480108999e3655a108290821081a232d54dcc3c10489aa66251c1ca9893b5ad038904b5aa80bb5a13d4b36501314eec88a6488651064ecacb314200462e588e2f0968e3966ad3519056ad3461274cad792b92c52d3b1cc423629111a513b2d49396441a30089203ad65819524d063995c2e30a39ab44dbc34a5cc349d2084440c44a184000144001142001141001144000124007122007121007124000114010112010111010114000d28c968f4aed4f3164a647270a6aced288203240350b72ac6ad906968f2059158410d4eb67854f89712c955008900808880811254a3b626946b8685327a43397598bb47953101807259abab39185ac3b609724359678cb60c248c64527acac1218400014400114200114400012400712200712400072e6d0a7268d14b88ee96e52652a53054201484b718314362f792340864ecb06a52c95726af0d358c6d4409100389263955917412a191c0350260a0c72938bba106464584a8578a8375107236495372a4196329c72699e1de5663190cd15d2192d4a588d494a22994400d0a5dcc6a9ec6c686de514a18e82493161a58e1ae32b290 []
private def s11 : State := ⟨[1570,481,31],(readVec13 [0xc02600b003500a405102821408a0250066012809204842411204900b401900c406083021808c015802a01480a105042811403c00,0x441214109084442120c10508242881420a0849024412108a04482220c406103041480a205082501240913201880c206083021808,0x2221108882440a121088842420a0a1048822410a06102881224412109044812241110884]),(selectMasks 0x3eff7983fffdfe670f00 initialPairs)⟩
private def t11 := readTree 561 0x34000144a4c08006c04006c08000c04008a0400aa0100aa80002a08006a04006a08000a040096690000681000e80800e81000280801240801640201650000641000e40800e41000240801140802d40202d900007ca4b10000701000f00800f00400f0100030080118a1240001220042250800048800248400248800048400844800644800044400824400a308000288002284002288000284008248007e5209001a0a0002090021949080008880028840028820028880008840088480068280068480008440094621000211000610800610400611000210801209000e05000e09000208801108802e04800e05000204801104802fcc41400312a846a846a86a8f332ee204c1472832f70f83634e2a4814d068a06d45056b1347196ed4af2021bba1b321aaa1ccd3ad3350c0101209b8b633892b65da45d28161dc202bd51c5c84515cce3acc08610000510004510000ca224003224000228a100009100049080049100010a3a3382768c9bb7552543446376310250411935c4245bc7bba86907a2ca3076948726bc99b86a5836a008888cccd925a91d91da960051e41c630acc0c82a68a9931662dd1d86256c616eda9614e4a4818802d24200123132d44c6886aa84668ef64a8cc025061739526a14f2960ac68e30ad2256f50429794cb512f0c7341240009210008a40108a2010a139b522226564446664b334a5880179318cc006a223067248649137859b57acb71c5a5a89ba9239a124490006450006450022448006855d8d18d1cd1d95111ddc898ccd440a5642e04526b1e2886cd218166e9c2ae25ab0ad4da294b0d270224030224003230450888d4eeea92f66e84a86602d6b221074526096544e18a2d44c95912a634d12f7876c85281199922132bbccc39c39b9db25358092d4502d89ca0206623d91bc5b5289324c0d5b33acdc61a4d0892000c8a000c8a004489000c8900494bb39112aaa2212a34a51219400b39c04bd0ba8132ad42409de4bc10d34b4d1de5a4c19d92491576ad2eeb46a4a6468c8e534f020a8c6043156b0c76f270a941734f8c8520f82c9259685202424800024a1000091000490800491000051001450801489000049001448801461000051000450800451000049001c48801fcd553e65da9343944941943084a188855a33cd2dd32160429cb6243812a1b13e1caa91dbcabc4b024400e24c9a261d9ecd549dee590e1d599512504080e856896f21d846d2e1d940caa65022b1e26c8da68f1325a9043080002880022880006622b25ecaae59995564a29d0d50e10c408d8402e1971d60561d86e91cb24e5cd2e8b25c92926f1318e884048ba6ba0b8a337c76c2332624b5199071024483553637575a12cb8960c496b8742ba608c2739a109200009100211284000244001242001244000242004142005224000222004122005184000144001142001144000142004122007f270a6ea44470ac8d130b46f4e204036d94ce2f0c8430f2e6b21758914a6936ca615389796c846b34218400014400114400032ac9454b6b68524f2cf2f906ee6aa8820467020b84e348b834938ae73178d7214c5068136d150cf6c9445ba9492419b312c3a2d11c51a1aa00b8b5b051db484c204a9e1298a53c3d0c24a9653de346592cd0849000048801089420001220009210009220001210021120019120001110020910028c20000a20008a10008a20000a1002092001f9482400682800082400865de5d4ccd1191618d51aa518d60048806b1ee80e61d1e6ec14edb28a61584af2993164a1c5a328d2783266325532443255144b861978a01c076594546c4859932760ab123a1806b832b1a71ab0039410c20000a20008a2000193633544b7c756845956366438a37b7a892b91042501ab357146c77861a54b0c82963928acb80a9279c2ba36ae1995d2a124d268d1125a556cddca15edf08418a0c06f1924626cd705d0dc0b2a242a0ae98d4b329d6d16985008051298100004a50080b64000162000732a4100004a50082894000192000732950200009548000344000e4525808000252c40001c2000722861000051000451000049001c4900014a450800048800248400248800044800e44400e448000e520a00009474682223a3685c238537244013601ab4c0a254034c95982619ab7a39c7b86c8597a618759b249a0ddd0d990d550e999566881cc40509d895962d4adacee905e624c2ea28224512246a1d4638222007124448eaaaf08666ae7706a6b51282048d23964d74b68343874eb41192d812f080f2d1687936c46b38228400024400124400032aaab134c4448893506e935134206ce024eb88568a2428971340c78f34166ed15658d0f966ad130122214312b1a9dc423cc9b328812b9850ca449c388ca1b15852a43a903d5db4d31d2dbd2349085200044a44456aaaae6c926ce8667130ed113682040834b04906a682d63349014d2f60f74d86f358d738f5846b441111222231accb2c9accd41d3d0833dc00a4135a2138b0ce2d039dd281b45d46299ce43bd91cb0444b2888cc6708c6ac6f2ec8eae2040a7431643748542d2772e108b740cf173138b86b14f8c7301accc125151ab1133a4acbddbb1a208141a80d5c958c09d2a359c86342bb24e12bde563423b9c24e0849000049311aa3bc263b42953ca2a199b2c4b2c0810085d1420bd0dc9e1c3b4d2e5a12e343ccc5b529a64dde3a5312532a8886f1050b2ecc86ca6c8cea20463015530368f0338c7680ea54e065370d44ead8b4768ed38218400014400114400012400712400053110b266a488c7698f874d44c84caaa02620f370818790090b3262f484c344d6f938d34e4a4f6d4b65443d942a123cb32c4cc951ad1b322328813998dd58ca24b0c92381e32dc0642d390542db543e623c4e02aa2882662f1925056454af6892f399560d034064b84880f86a81282cae73562d276aed5124c574f0f87502184000144001144000124007124000529142000122000921000922000112003911003912000392162152142183384b5660942a0736357506a4580862b914875192b84a791a73bb3671358e088801c4b91ba9b33c1c14b2d322a08102183e5c28ac8c30b8db9a5e12d4b21641c4d1235c5631c6066d1048a8b244d2cf6ea8a8204946036650306f83153880af3596ae81536d8c50f72eac7203348ac0c8a9454cd9a11a91a1325384864009b42bbca622bdb8992a55e291d5a4b0c195b55340cd0861000051000451000049001c4900014b9bba1aac9b321c2a23342bd2e44de4d43a0810100d3a30ab63b5a60ca2c1d14d9e4a95bd61dd1459e452a560eccce4ab716e88b30c5094b3574c66986c02426a0f4c158b66175298ea326c503316551852f730986a94c24b1000070100ab0040ab0100010ac331111ccdd52429b2cb2a9cbb3a9a323809083dd3548103cce4e0b622c59c28d9b3a5a651c6239c21545504670e8ae5474eea88a732ce6ad020482d007682832af139014c472a14f646eca551750cb52f7301112a33a4a3abb3b423429c22c9c2881009cd10d5b158dc5c03649ad3a382b1cd4c651ace2453b4e108cc524f0b6e528c8e54eb4876caa966c602420714d34048b153610f2cb78724268d0b8e7492378eb8f4c555119bb43b1c313b9a21c23b42ca632dda92292a8810028cd4b89bc50a55e5b9e4232cc1e29535964a435ce5d1bdc092c04000129620000e1000391450800048800248800044800e44800024805030800028800228800024800e24800165ecdf0dd8d11556aaa2218c409009e694716a04611505f0c0a6db025ec98e1894ed926254e48223478686774635599345846574102803a1b26c995b11975b635074a874986aa2b930ba4c235980d6ad1ed649248ddce17130da12ac409405a6ae05e861ee1ee528d4994a8190e5da0d810d4a25e6827725a6485664b452383856c9935641028917b76a9a41789b12580c36702ca35484673c0b933a4c9e296a2ce9d5d1cdd1196e258ed6840a1ca807126244d066b2e9c149ae31d960cc9918150e58d258450800048800248800044800e44800024805030800028800228800024800e248001649a21d91a5d8a490c4080d6849e0e05d1f056a0256e98d18825690d2616cea6d1a08398766935229753656544102c043b521c7129aa81ba60543897956874ab23b37c6488811420001220009220001120039120000920140c20000a20008a2000092003892000596668773538553453a98473102042b161977a16367a9c85ab24975309a284cb260489b538e2091e4de9e4ddc954a0d15a9961040a418ed51e445612c5311c9422a5a698ae2b19682ce0de50a4000160402fa0400062002c6200285008286292c40001c0402fc0102fc040004397759330eea6aac8c68e68908a6f5192ca6204024c36a8f2cf6f2f5861125560914c658b854d073516917958243c94b193aac241aa9a21bba33b08152855892ccaa0c898b41823dd49d4159045b4db3d261b44d1330ee54a654b7171686a86c86eccb0204028032eacf8d2ced370864b94b669505873054974b870f3c211434cce599d1ac59232d23339bc9c22b40090838811b3cdbd3564d2cda3145d1e2c239c5e2a2e423a9d4148000344000ec80048c10048c08048c01048c5249620000e1000391429000225000e4511101709449000248800248400245000e44800e44400ec49e15549991cd90c9cd50e04080eae4597146259686608c1e5a1312c9e9ce926c121ef2d92482440012420012240072220074310ea4f26a2444222aa8e0d148e147042042172a22ea8c7532d5166d8a696ec927704714111bccab2a331bc44da4d22a28812818c01338cc0d35c252ca1c3d5e2c939e533d21de59324a09734d3868a4d44a8d12d1106ec8820460ae2175030276708b285794ece6b3792ec5538a8e56a934393c35a3535412599a21aa9bbac3081482c8bd208a2bba63a59b2c149c314d18155c5844e5631cd10f8cf92f47277168c84aa48846714a03224a2086b676800878ce4b15394f30d6ed530584cb579073c41c2c3449cdca3aaaa22199bbb8813010820ae2da1b298d3cbd35e4c3155c3dd14bc1e24d324b0ad330d0e504a566caf6cf08e6ac82040683593752b03427379040eac86cf0972d894ae7784f3134214800112800722968ed5050f330e517356cc6aa6886ee20460a208ea3429308ed8cf27584b7125947714c5276cb8c9402ada4cbb553c23c142bc34922de5881b01940ae48cd2e0ce15e38324c39b523d91a630212d24b0a0101625482000094a90000641001a81000250001a48001a40201a500005ca4b10000701001b00401b0100010a12400012c8886a66d0f2caf46f44f12a716d3268c024a8356961261690018d42eb850a4e26d52f053752f90a4d915012aa94d244219e354b3bb2243acda288101b0b5ace0d38c41a9304a2bd01454a639d94a459d3dd1cf05664e94e6ab3270e8f06ccca6ad220482130331490c352b44e0c87176af490f572466d96ac4af3415329aa1b21b12b24c3ac3241cb2548813884c55b9ad58bd0e24e013459c04a95bb1a49563ad9d2cf146aa45698708e6f1106eeb28886ad2c6b3420402d22a48e4f5116e80b73478c7218cb576d92549578ce95049000348040311a33374c58486563793745746a959828249231101210021368bcbc38a7349a5bc476a5289b97a2559c8a6bc4ae24020184a548000320800d4080006525808000255998a48d51209214e2a4e91724d95cdc408185c1886c85192561ea6cf26a1cd72ef29d4e2d29eb2d28847352859239a8685333497710204160a21b2137c75c6a49b885942a9576848a3b5b5738c09608e2920ede9d11d18d8d96440814583051ae866709e6cd62961f2cc922a71ce90dca1240858364446594697873847793a465301215021807a47057b6a9b42c358b9632ab62a39a93b6879819558a1908a4d10dd2d69216561daa840804c294aea12845d8ded16631a26948df212e4dda6d9e6824488836256456357a439b43277257701218097407b8b0aca1cb694536517a3298234b639aa9589c1820091810092402018c93bd4a14a19c4c3b33ca552c5b2b43292a8888121828bc51d3465898904b22e5cbe12a482dc32659d6533d50a01016252548000344000f24004321004320804320104328000324000f05249620000e10003914ae6ec888b132b06545058e90d74e926a6204c6034f596832b294392a4068d6f0134d67718f56ad1856af501222119993315434a425a66539cb58a851380aa1d898b4b59d39245b504dc034283cdbacc54e214e048890b0a726508f4ac8cb6e686c6204a02f4902eb723506d72a048d52744f00d344ed96f38713343335219993bbbda3133c242a9aa29d0814828c35c89d5bb8ad5c503a14ca962404215d5364c61b5cf1254e4d067170d2c928aaca6a88204e61835036e37472a96930c64f01394c4190d28aed6a4f32c1b91b4c311b2313cac2ba9a3a424881022858de548bc450e241caa313d31bdce13461acd5d1cacd04aaa50f0488872f8e93726d296a70686ae20540c20b8d10b6291596256f348a72774ecf92c7152f8d174c484010c82010c80410993777342438825787978a55468966646b66111020356172a948569b81370c894a0acb259642cbc5ba3ac73aa2410086402084893213194cd33a51db5cd259b9ca29ca9a88888140028dbc9bd5e4e4550dae21c12c4a3b652b9e3242c133d51201042251ab4ad9921add4e2c3443bab252bcbbcbb88898811a038b5c65e3b6435c09b05212e1454ad4a15a051cd14c570928b0e86c6c6874ed4ea44425442040ac652f82b03308d83686174eb3792eb56c0d16f728728264000160400360200360400060200452a50000641000e40800e4100024080114a5480003408007404007408001404008a52c40001c04003c02003c01003c04000c0200462861000051000450800451000050801049000c4900004880120a28400024400124200124400024200422400322400022200482904800d050001048010ca484000444001442001441001444000442004424003414003424000422004a2ca92ca90ca8eca8420c03053747144ee57172ce8a1346a863012e8ad2e611439666b1020a00189542354235435479997710236098a19b7871cba1715204a68345306a2824589a34cb7658c10ddd0d990d550e669d699a86010804c9c7199c855af2d22ad40b0ed2015eaa0ee4228ae6565045080004880024880006523661999913aacbb92b212b25320811a80cc639d18e5950ac5b50244e32064d45c925bd3ac4dd24e086ee86cc86a87114ef2cd624190a0422f0cacf70acf687456a1264a81539472109537271c1b161921b51b3aaaab33113a2438811a44a88e2d25b2d14ba1865bd44853ce59405e525c4bc34c08610000510004510000ca22400322400022444486aa86e86cb289534cb76b2ed58ef021920250496eb4e4f71508a62d816728b40d8c7816f226d56b504342139b922b19915b5533cba21ba48092b280c541383b0464da13e49a52b60cdc18dace25d29cb4f092222193b431c291b9c34155cd4acbd3288121a8865a18c145b5a2c99285d63c54b3dd043b63ad64c9d1091110c98dcd608cce1609da595e440aa5d8286d0f04a105318cac1669d6e26141ee9b26964e50444437363552333252567851024798691ca43a17b6a5132705896076a209885cabb3880c9d0990d50cb2d22ceaaa15e1b31ee441a1d404a9f21a696a65d21c1acd502d8acd96a050cad6684861000051000450800451000049001c48801c490001cdcb92ad3344b164bcac42d21aa1c21b8815980e0b2c2cc0b43cc512a1de53c81a13e5c853123a655a352024400e250a40008a100091247643696436782855aa3587594b102403a152981189a85bca6b0c37494256b767ac239c73abc9a05080044aaaa5b33e4b41ba215992131a80ce53c009282522b322bd891cdd49935440bc919bc5d43c808610000510004510000ca4434aa52a1911c23c51c655a9a1bb00930c84e41284b9d1033da40dcb3a9ad8ba56461329b5e5e4f04aa48708d0eeeb2652c90d0ae74820500a7236af0356e256f854128a6d08d75392c69270d892c2184000144001142001144000142004122007124000122004828a1000091000490800491000090801088801c89000088801209c29ba9111c2b2344c2d1bd3881580e35138bc5a10b3cb9a84dd62451aa4db29d04e25e3422cb0c4b04f0468ae734d6eced0c6aa2048092397302f4a62b4910f60c9264c0e7374a4d5789874f2c21840001440011440003389755048e706d28d2516d26aa8eed2204e0634d62b14ae2b16f996d2684a8d205787121448e75313c2c1211c9b33a1ba913a5b41b2b3a8813021dd3d48e244896309bb02dd44a3c2d1581acdd4624b09602000094b10000708001c8a430800028800228400228800024800e24400e248000e58e18a1151948f1652e4aaaa221cd52d840981c687290a5452a26e18ac1e8f1426cd19ed64dd216df2729812200713326b06ece84aaa4cee5106c68eb170ca2048063552a316f22d1886e4c08b744cf51938c9566174987443221b9b2c32cc3bdc2a9155c1a9e33da9a38813048a523d59ab0c10c9b4e42a3d2c481bde61525864d14540b327106e4cee4aaa8d4a6f516a90e8d28c204682012e310b83157064d6af284d68758f4d7258d9567534c2430800028800228400228800024800e24400e248000e49cd9189555a66089d19115e50e8408e0426e4518a695284ab0160dc1ae1d24f168ddaacde31a6012200712cb34a956044406660ab917248962f5210c26246846c36a540aed672a8f120f9512ced2918928341941cbe213ba33329435bc99b5ba8811a8a00538c9348e29da5433ce41655aba4e599c2d5a44d1359176aceace8ce6cf186a9328877754a20500543570912376294998ce1264b8c6b30ea5506c0a866d48464d4d1ba2abb3911234d629dc54b2a46230811a00dc2bc9398895bac4a3052e1d30265c3cb5c1d1e2b4d409620000e02001e01001e00801e0200060100231424800024400844a1000091000490800491000090801089000c8900008880104880a061000051000450800451000050801049000fcc43c22224b3dd33b1335943aaaad19881218cac320a3a9da8c61903e1dcd3103de54bc604d1586549d108610000510004510000ca224003224000228a100009100049080049100010ab332122293ac4119432aab54b1b881219884b120a2c3bd0c5ab3dce4511e03da483dd4e5459ccd031005a484002468888ccd11d9994dd89d88d88dc0529560264a02cd012f1b289c56e244df2561c5269c656a4824800124200114802c14402b42b6eb32f848574266624442e2a90c142b40d0a70524a6735042ec96076a208ec978138f3492412aa93513ba2244c22ba2d22d9b4d5bb4388131c98842c60d65bd0a592b03c9d0144e331d5be4a1c5d10909200009284000244001242001244000224007222007224000124028122028184000144001142001144000124007122007f2f446728ccf4a86a4ea46a4208d003788c26f94d37830ea410c93440b30f6a56946a65311c0910038947769868634aa2239578868a943753510265041b7a81124729cab6cb04a37380695732ba98593b9c1898e960a61e64c9a295d15621d9e8d50d040b101845a61d61e65ef2e0b014e909412d8de72ceceb1288424800024400844a1000091000490800491000090801088801c8900008880104880a061000051000450800451000050801048801fcb90dc8aa8a18cd01501a04d04315e32d161c5c22a9c3c384b0b9524d085ba1883b2192ae4c90cad36e6a694e50a6ae4e529268cf0d525602ac42950d1812618196806e834516a4cf37515226f97134430101409540800025520000d10003914b0100004a588000384000e450c20000a20008a20000920038920002948a1000091000490800491000089001c88801c890001ccbc9d46221b22d1a2b3111122c8853a85c4896530921308c9a2835d3b29dbcc650439dc1de2924d044400e2609a4a554d1dcddb0e0a51aa915040940c5c19d46706d65d28d93228acada560e2ddb2d2a329a6073a73483a7366665555227448b9a8102394b0116544561625547930ba8c307c98baa2b8a789c2c9c212188e6de8999955549dce269cd1ee629840900c54218c49462df28dc9329a6d21ee726f2a10ea7131a9826a578372b89a4a965643853b43b76549810230190ab178a61ac463c4b25987538642a7b8259b95c6c7a610c20000a20008a20000920038920002955758ef8872b092b052b06444754e820ae032d5846f74254379208c6f10b936c8716e8d2c0846b1381449c3b453b331ccab92aaa208142a1884b28bca350c83c511b4c5b86511d213e29da5b471990c5350f454e908f2c6cc6aa88ac2056ea76294c228b54c80e70ac5241136e6051351972a6f301bb3aad44321994b239a2cd2bd59cb5bc0812a040e42089cda95c4dda061b3d34961abad14b3b5c216520861000051000451000049001c4900014c61629a6553dc3a995cbc25ca4a9b0812030e4d5b1448b8b454a58641ab6023931abd1a942d25bce129084e8aef056acb2c7146aa88cc2048066c16f4224b9943424a6d316e937158d853078f2af2c2580800025621dadf191dc88959215922ea71b1691a5c444408c0c409ef2cb228725da114e6a516e99ce126ad514e729eb86378a27426657a576587b3994a4610235901145986b18bc9a204673847ca637a8324ba35c2c9618e96dc91ca6551951a4ed161a1d5e0408d042b1ec685aee6620a4190edd020d4a9b1628e8f09e68492c40001c200072310a9552caaacf064446cf06eb48f74b37020486c130a344353458234ec166a92e099070f36c967893914c14a9a12aac33324b9a2a1a33abb38811c00d4ac0db0d4e35bc1812d24a515c3a5c91d061c634b132b4cc4ece48884aab116f5294ac90204606212ea308f2ca2ee5686b59394d16d9673571946493419d314312a1233cca431d2a4ba8811b380e4488ad64a35a3ac5239b05cc510241a9cbdd15c9195960880660440ca54530cb0d694e2722b0268eae68d250e4f80493476c11752a152d0cb6172c25208000254a0000c90003914a8100004aa40001a20007229602000094b10000708001c8a430800028800228400228800024800e24400e248000e5142000122000922000112003912000293888655532443772478475a7841026301c82c559b1459871384796ba240963abb0a2c697ba6a59a051104ccc61c5a4de56269ab19c0a10640950c2cd5022ce7069a61d2d885e16ca995de569a8e58122007126888504ceeeb9564a933070c6e8ec6c8204e0a320979252a2e638cb0d4699304f47750d726cb157714413bb929a94a349a99ca4c5c2d263e1da43c00930a8463984acb0241db92d5a3e34960b25d1dd20e55b52d40ed0a97728786950f16a68ced0690b4b34e024d2420f419718ab66096c26534cb148f938e468ca3727574c5164c12ac3bbbc1cb2131ac4d2e3c3199a220092881dd5a02a39bd024628bc930b5cc562e535cc31ce5a355145357290f4d10d84f2aace936ce70a6ca2048062050af62f10562b753876c8f4d8528ca69592a98f874823b93265253472678c39985756347948643102540a1b217c1ba5c9b493b04876a2a50683c7c968ba978ca60aa98d51d0e4a1916160d59265d59040a5c0c6284dd6e85ea67116c09b28e02d509b10ae5dae2604b0100004a588000224dccc88a2a521e599ae92d61e4d52951f218408c1440c984985d2596ad16271e6ad1ce312eb1a2f261f2aa0982754395c85b24a34911132532460870ca0b6a196b4615273948b85b237a435287973419129622a5aceedc91ca9e60ea61565111998048c514182d6d812da1f04e4a84a1e8e6ca254dde1297166892938756a62785b773948546546710230140917882a159695c64a38b56c923253b74a6b73b4961d5254a150899d9d9de261e58ccd12040940e86c858868e530c1ae9e5615d826f292eb224d2d9268333aaa58896b574574664cb856ac6b95772a292710230421381aa13986a79c04c6b857509b3864c2b5b74c9c6b212c04000129620000e10003914861000051000450800451000049001c48801c490001ca2bbb1335119a2c9343d52ca399b1a2b8815840e3c0d35489cdb4e239c942d91e0323c5a62c5024de51024400e24955499989dd112ed1610d2619d5e98d4409c0e4616e45a86dda930a60194dc09eb0eb0e62e520ee78430800028800228800064d5dcd698898d66da9266de2de5a21684094d1021c870661c87270ec1a51695e81b0d2a099a92e270255527726644463454584536789b6102a03391859a17c167c4b25806a9702b78aa86994b3a940e0a295125dcd2489da8d216e5f1a8d90e00494582e2c1d0a01d1e25ac4eb146a4d15ac9aa54f255ea8829552688744489a36372a494678b3657753c1024031058c1831742b92c45ba76ab53968cba69c3ca7b6a626ee4a921e5a8da09ed619d2699ced4d9440900d42c61c61ee0ac5b26d4e991f18926b150a8ea4f1e803584774bc3567458797a965686222a3b835104632091bc2721cc9a161370a958b5a6348bca08b59a92a412a0400012a90000449999c254c5b52a91153b53dc2b5e64e3b380042080a5ca811ac1491b98364558b2a4a38d4b65d425928b3e43d59144aa66c848d0ecb36aed16ed0b540144e02462920a8710120794d02ea562b78c8f2d724690f67569405d54ccdb9122e3d422b3b53caa52088aa08118318d1464bda40bcdab039d435cd3a42b159821c2925009620000e02015600815602000214a2c489948586322a7637687679455b3331024013b291591535c5c47a0869b067cab4976bc8a63caba21a995115d1ce616125d9e5154e20409804c98615246169e961c10ca65cdad26e898c2de8e4086a22246b7374737359646b594388102a013582142ba88b41076b53a96370945a76a59bb949412548000344000e4524b10000708001c8991bd5294bb23a912a332434b229d44dab8811800c1be0d10dcb5e34ba34d42dc54a1a9241be22de45bd30846eeeb28cc532ae8a6b2a94d0d02046002c4ce2f2376f6f054c872b4b18472b486c71749512c43a439c391d55db2613491219964a5082b830de530d594ca8d44b81e2544aa1bbc12b1832192c4d06654eb332cc4af150866eaeac82046008c72362d38e271910e56caeb48572ac4951694b6f2401828202251d8b3d939216259b8d44ae0148b53dac33bb64410293218bdcaa18a498d30d5d1cb0b55110ac8ce8aa8ce9330d536cf4a2524e2046006543970a2f0372a8f52d66c9144ec846b88e7738b44444bb354aa12a13a32b543bc4aa8888a08118018c4b3bde333c2d316545a2a1d4dda149e2a59d12cf0956921a6ee609108cc9dd98e528d5d9262844448409401c552330ee6dda8da48edd22a32696e0d9d31a6972b026160676241505352c1b0727170b8946a359b4c8a8bc8c3acb4365210757102a6732400319212a0400012a90000688001c8a580800026d6dd68e6716530899516126930de61e19ae844408c1062f186886e56d99f21025ce952a0f1eca68c19ce096b857532658979256367839864a471023a9407b41318aa5171c50348726b06293268489ab6b5922908e1a95932f0a61d1cdc9514d6441a970245ac8ae860c66c6b1c0d2e5a01d0c961a8a611e2583593773864854564b64758a7586a922a22b1023041298b171967c8a364078a9043b5a9ccb256bac3c6a40a565a5c99d1a11551b15a215dac4444a4408c10c6df22a2de15ede812a4d5ad82b0a548e26d0eb12804b0100004a588000384000e459995e0e70d1e1089296a55e16d25cd4d244098c285af0609a8a862f0e42dd52116ce1e68b19f0165e88295674678635298476587846534a10270831931b42a1b9ba68742539748063a5ab23095c6920a216655e9ede8b0c8d919192728e1c409140c61eb2606e8f0541a4aa118816cde8de591972e58847b2565758265864647397938102490a341bcb81a5b711a9503872665a2842ca3c07368e18985819d0ac6828e4a4700c8c4c21519e4d6d2a2ae3226df21a94dc0850d94841c49001c648 []
private def s10 : State := ⟨[1570,481,31],(readVec13 [0x94049024212089024805a00c806203041810c04600ac01500a405082821408a01e006803221908c82640b121888c42620b0a1848,0x248122090845022411106203081820a405102841280920489900c406103041810c046013005801a805202881410a045012803300,0x8844412205090844421210505082441120850308144091220908482240912088844222090a084842221090608284121440a10504,0x1110]),(selectMasks 0x3eff7983fffdfe670f00 initialPairs)⟩
private def t10 := readTree 85 0x642000622000e21000e20800e22000621002612001e0a001e1200061100251400d2a40001a04003a02003a04000a0200460200b60080b640001604003602003604000602004c2861000051000450800451000050801049000c4900004880120a28400024400124200124400024200422400322400022200482904800d050001048010c91110888aa1b2a1a2826281e4bdc3d0412588955b58948ae349bd022983b4d182c4a3b41d483b11cf0ceee444488a8d30b34b26d2026082ee4085490864f2c3390f6b4b6278d0ad3471136d476a5283333cc5d913a561991cc1355a3dbaa2a081298831c0d8b992363a5285ce455a3e42c8124d2bb5641e345308610000510004510000ca224003224000228a100009100049080049100010b4ccb115b1ac1a13a91b99a224ba80b0554490191a4aa124b50e5abc1ba8c55e0abe45d8d643b194f0484002269112896255e5e5a652212a92ed440830d85260461e29dee916cb0da5e1894940da94ded8c916604549254d84eb686aaa9110d52446e802c073172a10d0b2ed64334e690b428ce6982f75956686e4b38514aa12a42335e5dcd51b1bc308103a9b8d5b08d3433421843c92939c5ccaa52a1bc9922c80b2ca690734728444ecb6c88d4a86732ea802410e30a474573681946d6294f122d0b68b4d8f46f18f3874c30040589540800025520000d10003914861000051000450800451000049001c48801c490001ca28400024400124400022400722400052aaaa444e88886671472c7147142042f2a588568a8a2c6950c172f91418ed3615316ce0d58d8a73449999112a3bb45ad55ba2c2bc188103489d3890d4b91d9ca83c1a343e5b262a454ac325d4a34b024400e24d218c895ddcd249da2662a155d1966104080cc6c6a4a6c5ea66ce16c91a9141db316291951b2eb21a882324677483453c7bbac8a95a9963586786510204bb2b1c7231157c15a94768b390a8524a59643a8c96a3a81c9dd4aa6118d559daa28d1195d1a54cee2440840dd46ada0eb1ae0f2d14a4a6819e12a6d170322530a5ea02552669b9478885976274975636934435a102130584b6a1492c88c20a37564976c53b098a737ab4ab8ca61520000d02001d01001d0200050100229430800028800228400228800028400824800624800024400905142000122000921000922000121002112001912000111002414824006828000824008644444000150d950f1557188f262de2908541806d5ac42415da4d28919cca268ca9d2619ce68a0668215521442133214483b8758967a20054c9439c39a492681057a1b623058816a7b61ba07090114200012200092200019758493bb25a958622367778834440120561720bb74a284c49631c5ba51a693cb895ac3a3489639a004440940d00c9555864c708710a1e6ae91856116612161004dc9a68f0a5ac9c0ed9c18ca46504308000288002288000651120019120001145080004880024840024880008440cc4088418416eeece63089511a9e68110ecb08ead88e105e015a7025c5960d472619f21164a68242001128446932ee690acccc4ee4aa706a2042886c4c2f2eaeb3668416b15352179015916a6159187281a2491112a9b454552419a33cab3ce00a05c98a50111adae511a40b4dbb43ad4c0e3b2cb5bc39cd09224800322800322801122400342644aeea732690cccc4884eeab0820426a6c4cf2e932e36a64169513411788139570b5197892811200189aa3a5746b9cc8b28ca97765496102035348a8c15a117c196b72365942832067449563248e208e59e5a590dd998891d1615129c4080e0d4499054a2c5159f2e28e7229ce42dea516ea92483887a5225734926424a7ba55478a64012139659860048206b57a1b39394b7842b7a65ca3b64961218400014400114200114400012400712200712400072ccc84864e6a464ae6d13334f6908b508204380c5728d38f22d566f014b784690f58a8796b120b1509440910038962b7779b8c533326295cc54b69353474102a748218c72511ca3405346a98c0b96ab07869b8a94539e2d260a1528d095592a99dde6648d0d8ea108414602ed45e2b269e5e4c1a891712cc20b18f1cb1a6c98e90 []
private def s9 : State := ⟨[1570,481,31],(readVec13 [0x9024805a00c806203041810c04600ac01500a405082821408a01e006803221908c82640b121888c42620b0a1848c22610b061828,0x22411106203081820a405102841280920489900c406103041810c046013005801a805202881410a0450128033009404902421208,0x844421210505082441120850308144091220908482240912088844222090a084842221090608284121440a105042481220908450,0x11108844412205090]),(selectMasks 0x3eff7983fffdfe670f00 initialPairs)⟩
private def t9 := readTree 16 0x609001e0a00060900219400d25400015040035040003348000340800740800120800b20100b280003208007208000a08016a01016c80002c08006c08000a0800aa0100be54d65df2ae6616a19f32499d1a2916da040cac05d6469c592b31021dae4ca9880d52e250d5a8b2d0d4a90500805124664eeccec738e886b752b26d5111302e88820204b10286c82f2ad96d8560ae752135857613479569144d95829400019040039040006040296400016040036040007291ab0e50e19d552325a5ee9d08af221a445cc4148c4015e4a54a206c521d8f2e8e91dae7292d9eaf10e32a071a7043551c2032441ba054351360cb28976a298a86343568b3b724951c054321076b40c19c2b09c0d10d54dd691a5dd261a1aa268c6cd85420408ac18055d946dd72a0e62892f1e248db12e564e99f2a80 []
private def s8 : State := ⟨[1570,481,31],(readVec13 [0xa485222909450a2451126213089824a425112849284922488d106843411920c886423141890c445882c21608a905442a114a0a48,0x6203041810c04600ac01500a405082821408a01e006803221908c82640b121888c42620b0a1848c22610b061828c125442a11504,0x1820a405102841280920489900c406103041810c046013005801a805202881410a04501280330094049024212089024805a00c80,0x82441120850308144091220908482240912088844222090a084842221090608284121440a1050424812209084502241110620308,0x111088444122050908444212105050]),(selectMasks 0x3eff7983fffdfe670f00 initialPairs)⟩
private def t8 := readTree 52 0x54400054200452400352400052200453248001244008a44016d08000c88002c84002c88000c84008c48006c48000c44008a4400ab08000a88002a84003e6a1000291000690800691000290801289000e89000288801248801661000251000650800651000250801249000fca0069282000094c08000a0800aa0100aa80002a4000ea690000650001648001681000241001640201650000648001d48002e41000141002d40202d900005500015480017ca85b399c7773a58593674966ab457564842210321cabba219564715289b073ca034c58ab0697840c266489aa10c20000a20008a200019555366a876384446379749752810329ba15514a641cab23690b8c7037b2a890c5908274962941954e326e525daa2a11d6559840c90a85c166046e6e981d6d8c926010ddcea1891d0c963060400050400550080532a8100014100a14020a250000590009e41000141002d40202d9000064c5411633ae54a431b22abd5a3b2a1d08d88118884c11a95ad2db6503a4d844e31ba245b963cb1a2c5d11208000a08016a0101665211a18cded56998a61c9d6a5168145840c90545159db0ee7282d4a21c28926e2ce71c24aacde2685008051292804144a0000c90003b10013b04013a80405b20000b10003c14c72c6eb4af68870ea9132568f50a4c2380206402c936b5692aa782d412f0567784e89718cf85510b59484ba3429a1c1acaa2b31413920819303d8a54340be0b241d94a3add4a2864d503da9c92c60c1004ea0101644e20d54da6da1d655899ea2cad1101045840c90506195d69b194e682e0b02e49e9eea62409d1ce267850080b12d0a66aeeaf3552504c534f1688888222c2064a0830764770ef8d6c9950a054d36a1386a8f352cf93c260400012a50000648001d88009e41000181009d90000588001dca540800025520000d10003914857a54b638a39937662674b82898726b555103249501a67a91cb18543c297ab3026847c0acb95cb86caa819521e4d5ce98e225611d18a1495ca404c9006ade424116244c9da2e8e5895d2e862d92e9972e60493a27172144193463c260a30690b4851bc08597b8847979ab6150432752a6c367324a02b319980b1662111ae56c91ca8dd199a2e2b114dd4e4048dab2c24e2019d2a00ac56a5f049cf2ad545325c551a9090400060402723270868c70ecd532e5518ce48aaad52a960a22c206502a32d48938b976700f45876144e90d396f0164af3502799666734a53c98484796acb88722685555111010324051968b6cb848a27b40a39cb5ca34c9376a752bc2aa04c7072a8c9ac08180d24e89e1e82e145025acea25c922629c58150c9ded016898d5da6cb248 []
private def s7 : State := ⟨[1570,481,31],(readVec13 [0xa4452128a1448a224c426113049484a225092509244911a20d086823241910c846283121888b105842c11520a885422941490a44,0x6083021808c015802a01480a105042811403c00d006443211904c816243111884c416143091844c2160c3051824a885422a09490,0x1480a205082501240913201880c206083021808c02600b003500a405102821408a0250066012809204842411204900b401900c40,0x822410a06102881224412109044812241110884441214109084442120c10508242881420a0849024412108a04482220c40610304,0x2221108882440a121088842420a0a1048]),(selectMasks 0x3eff7983fffdfe670f00 initialPairs)⟩
private def t7 := readTree 91 0x20069a10001910005910000ca98400094400194400032a89000e8900008ac84000c44001c41001c44000a44025c14003c14000a24025a84000a44001a42001a44000c2926400016040036040003294a0000c82001c820001949620000e02001e00801e02000502012d01012d00412d20000d02001d01001d0200059329934553776268847a695567298495b74103201b8986c5a817461390a52bc2390b4c5ac7b4c4a68bca6a828080968020948aa0202612c65110e92a8ea6cc90d248eceaa22206403544b170c8b82b72840c6f508f2647734c814f372b134442132bac2a133a2a3b30819018cc4b08c3b3d2d1024ac22b9c95c9a3b05125345c2140104a252c040001295115cc88d5ce1ea29a0ed19e8e53104409624010b0469ac86996de0d325e166f28e890dda61b25e781031021066aa93562a3b5698b740298143a7927ab7b19456832048123565616b85950c38e0a0d5d9c9d95958e151191c408e82461c6a461dad29d9408e6125a88e49710d6ae1d6203794959537a4b84622465754103286502198ba21c11c9b05387650697438b34a78a9768c12c40001c04003c01003c04000424764caaacf2cf0acc73096b12e5570a8e8206480344d38a6433834c810af72f90073570d75990f68ed481929b3c41cca93b53d2cb2ba3240811a04595d08d4c40e09b02495b9d3592cdc32522bb62c910946472d24b06d4ce52c9108aa8b42064e163462e6312d4b92c4b16f44f2094b760d896f08d2c2688c57696555599b48b7b2a487ac33a303111251032431685b979489ca16420ac87872a3b50c690c4bab795ae222095aae9cd54ddd91d98a2961120666440c8126e15845eacc5f28dd2c95922a70b0256ec099296784b10000701000f00400f01000281009680809690000681000e80800e8100028992a9922193193b65acd2e5253bb5ab265c0c85081adc3a43dcac21ad8b6201489a053394b5b1053be52140404a25e208c9a594cd51dd2a915a1d960445840c900660cac9da285619281d626b1a508d26de416aede68222aaa5885bb3543647b475796495000439013276012586a62880c7547cb938b39145c6ac9197b48aa2101110088843043be4424c2ae323390a82a90a0221081d1dcb2a195428c2d5d5203e34d90c623acb9de331e23cdbc5c04eee6889534536926a8b4ecb6cf0e22cd0905020640a30f9428b73437448a1679134d078186cb91257735025280003208007208000652c40001c04003c01003c04000a04025a02025a40001a04003a02003a04000a28610000510004510000c992a99221939944ccd5c625e5aaca430d038832cda232bd34a1d09402611e0bdc04154bb9045d9ce046664aa48e491149766af3698b10c3404e20c6ceab6d4726528314a095210b0372ef881367285010128913312215166863bb5cc535b22360000748a2a043672279c867c14c9a3b591860360b89519ac909a12aac9cd1e11a3c25413993e3c19360c9118822b05c28cd4d28e0b652381b5c18449625d94bc35923d00202020215872ce56f5114cf2a86413086b7046b6d0ae28414f2c028d9264f152cee31012ac443d9234c99bb653dab32c222c6000b09488192500acdc41b0bc20932a54e5d83922ce1d3dd63b1ad409620000e02001e00801e02000502012d01012d20000d02001d01001d02000512228a777944336456a5985b9ba84564968012375b026b77230453091c64a78156b98ca61a49893baa0280809449193c3b2b542219b4bc3a5d2b2c888c88192a00923db99558d63062c255bb54c1631c22d4b64b09a15cd58d488dde1122d29d92669d8645ac40c950061ca6506ea0a9a114def0ef029a5729142cb270832597255376a952764854741032b604812aa8199a1c2a405736508436797346b58412c44393bab4ad213a44ab4cbb19b55cba2402b00918845863d1a4a502965cc5334a8b95e23565da1ae1e45561677046f0a6a4cd4f48ad16d328b4f0cf2a20640975222d72a2c246e0c9907718ea94f894b12597854060c001d14012917852a331221715aa573b0000062121306489903162a370a63621547b895ab074085254931b8759a0e20d98e910a9ca1deea666a10555565adda41915554410c95ae10658662b0e009eb19c2b2f16d080b2ddecf2c0a88025c18003a28025688024a280036480246286a9f1ec9895618556f1aa40e10064665de1dcd004825e894d6f0ce5e13241a9ab006f218992c61689a9057398674427568566392751043203461a11aa1973058268795379842852b649868211d5d1652d9222eda66a1a1e1269d9309c400d1d11d11d04148eb01ee706986051aa09d4ee5b0940daa4288c960ed8 []
private def s6 : State := ⟨[481,31],(readVec13 [0xe207083821c08e02700b803b00d406903441a10d046813405a01b805a02c81620b085822c09602b00bc01d00e407103841c10e04,0x5822c09520a885422a094a0a485222909460a285122888e207083821c08d206883421a08ca06483221908c60628312188ba01c80,0x9824c0a5212889424a0a4a1248922490a4612289124889a20d086823409920c8864232098a0c486223109860c286123089620b08,0xc82640b121888c42620b0a1848c22610b061828c12608aa21508a82540a921488a42520a8a1448a22510a861428a12508a621308,0x6403101840c106043011804c015802a01480a205082821408a025009c00d006403101840c106043011807801a00b003803221908,0x11808a0448222c806203081820c086023009802c00d402901440a105042811404a0150066012809204882421208902480a402d00,0x41820a10488222881420a085022481220908482228112088844221810a08484221880c206083021480a205082821280920488242,0x88844222091028484222109082828412208904281840a2049022488242120890244822211088824282121088842]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t6 := readTree 6 0x1c0400dc10001c08011c040290d810015808015804015a0000d82001d81001d80801d82000581002580805380805b80405ba0000b82001b81001f9e40001e04003e02003e01003e04000e02004d02005d01005d00805d40001b40002b20002b10002d04000b04002f2805803 []
private def s5 : State := ⟨[481,31],(readVec13 [0xe107043811c04e017007601a80d206883421a08d02680b403700b405902c41610b045812c056017803a01c80e207083821c08e02,0x5812a41510a845412941490a4452128c1450a245111c40e107043811a40d106843411940c9064432118c0c506243117403901c40,0x9814a42511284941494249124492148c24512249113441a10d046813241910c846413141890c4462130c1850c246112c41610b04,0xc816243111884c416143091844c2160c3051824c115442a11504a815242911484a415142891444a2150c2851424a114c42611304,0x6203081820c086023009802b005402901440a105042811404a013801a00c806203081820c08602300f0034016007006443211904,0x1140890445900c406103041810c046013005801a805202881420a085022809402a00cc0250124091048424112049014805a00c80,0x41420910445102841410a044902441210904450224111088443021410908443101840c106042901440a105042501240910484230,0x11108844412205090844421210505082441120850308144092044910484241120489044422111048504242111084830]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t5 := readTree 170 0x10035248001244009224021228001224008a691000290801250801689000288801248801685000284801244801661000251000650800651000250801248801fce42000622000e21000e2200052200152100161200051200151100160a00050a001509001542000522000d21000f94a4100024080108a9008059400019200079100104388000348000544000542000580800140800540400540100548000328000b24000b22000b40800140400920400be509200009100208900808a00008900229244000242004142005224000222004122005214000212004112005184000144001142001144000142004122007f2908000888002884002888000488004484004848000448004444004828000428004424004508000488002484003e5952995259521951c2d0842a61e42a20f29e8259d4c4a616e589c4d2194c5caf0c84d48638430800028800228800024800e248000a510a000094889001c88801c890000ca42000222000a21000a2200012200112100121200011200111100120a00010a001142000122000921000922000794236423a423842910251076a81a91b87b698a436058a72438759630496cbc753567388110808888808d06008888800886000885000892000490800452008888801e8921a921a91a9243bbb0812b5480bd4b8e5dc0c489029c32522c6499a05c4ab53db1ba45084800082802682800042800450800048800248800028802704cccc8889555121e15d94411daa44c868ace54c90481e9a632dc32e1aa6d7121a9f1a54e38248001242001228007222007128021124013622a902a8e2a8c345458cce66a1638e065058cec14c741522a9270ecb0945296af317264928472c2148001128a9dd2a209548cd50d5cf256e19a488d1c402a1865d18604ad72ce30965a10dead71e40d2f2725a92ca8ea0553527992342648633577a46858a102469108581993b147a6c2a80469b7b2430c65bb7ac3a9359a11111998888ccd89ed59e6ec8dcd4d6840226a2452855930850f19d96e242dca2a9ce56ee269d4e0a80a04000a0200490200590080542b10000690000a88000b01000281000a80800a80200a90000688001e4a1840001440011420011440001420041220071240001220048288500008480108a24400024200422200722400022200452908000888002884002888000488004484004848000448004444004828000428004424004508000488002484003e51110cccc88884145810498c850a50d0e5e02996e01ea56d9edb16a26a259d4e4a087544722233325349369693284810715094b1a216b3a2ca7609248569805a748369c7a65b8b8349a28998e1e1495516115d24d95ce6a1840a5005b2c60699671ecd241ca189410ed9f0ee1e9272cee94e80239b234453a4aa86cb6425686a57949b777851031270ba6741abab12c2490c853364985cb8079c5c59766924b0301000281000a80800a8020090ac400011376f6d53506c584f8cf9692eca7526a6ac91290200429638b4562b7706e990d3519286a4c0c70f34984e6ab24f642392a395cc3332193c52c52194acd2b808831ad033c85358dac211e54c29da15c539261cc31242cdd0120100a2550200009588000348000544000542000580800140800540100548000344000f420021450c20000a20008a200009200389200008a00808a000394891000089001c88801c890000850040848040850001ca42000222000a21000a2200012200112100121200011200111100120a00010a001109001142000122000921000f9324324324324102061a1569a6b8b7c798130a475962309876543c8ab49c5a5743820848040492211992a93c3c2bb4b9d262a360095400a4181adc2c823d290e3da31b38d4de3ab1a4b545c5c9ce064c6eea506529528b086e8cf0d2c62054a16d436f123035238e68c0e4b04c090a76f3798b57297874021480011280072292551bbcccc432a9a4923b4bc59b3145080118ad2ce3d30cb8ac5e633d219282415e4d5c1a59ab13423d20e4e84c64ccccc8b06af316e708200a6432ed5370e34e3992150a864b0952596694c736916a52c13291993bc2a31a43a2aa3b2d1d080214c8de4498ae3ad8c5121d3cb604535cd9be2d345d121cc0e96a8a8c64f2b0c72b0ac6d2446e882012e54364c2ac54c31968112f86927578af077458f5308a73c60200050200150040119588000384000e4518d16d26309cc9d8962ed5aa632ccd5a61dea84109c0f06ecf0468dc6922c165894831a251ea196726a16a48ec8359a278524934a23465285493562779810041698617186977bb45c3a29094852362a73b5cab838b7aa228020084a588000384000f82002064ac9c949072856c5284dd6525c3255d28e42e18b04230ddee2962e51f2085d950c1ac150e990c15ac328e686b847382a489377259423288524636267610059178ab871aa571c90b674325a6c43b923b4a659b3c6b8a01d28ce8ee121d95e0d5160948c908401a49e46c6e2a86e4da85e194d0c919ef16a51d711a6149e68540800140400845620000d20001510001508001602000502001501001520000d10003d0800851430800028800228400228800028400824400e2480002440082240202280002240096512200012100211100391200011100210900810a00010900241484000444001442001444000244002242002424000224002222002414000214002212002284000244001242001f2a86ca874a870a86e206420cf433639184cf174a4e9314c80b04f386a810ce5585728d1451d539aa91a439dc34c3593a435a4d2a881c908548aadd0c52ddad3c635c921b40213e3043e261234e3530861000051000451000049001c4900014a21400012911200391100391200019484000444001442001444000244002242002424000224002222002414000214002284000244001242001244000f2a68ca694a68ea702064c20d50f3038f7430e4a4812ed468ea4d1280b96556528ad08111003892536253623625747899955bba871024640914cb891ca517132360a7c85637ac3a084769b84c5980c954ca98c98c9b319111ea2ea5544091e01d70621144572470dd82a6e08c1a5eae9af19ee524e68263625352434285b5414a8a6c7b8c6092aba01657454064a508629c38b71739b183c91869a713739e10a400089488600588500588a29c115dd1cb2b23b19adc4ba4cbc288162308434891b4ce0b4dd062a3dc2bc5a51c512bbd621d1cf042802c24cccc88895561a525962a15d9e84011d9064e4848c6d48dadea2db215d26822da92a11e5d6483c44322a3569659947c8852646751007a43b8492127181899135c6a47bc6b50367b5689272a9608c88dde1a51129aaed5265da6a551e84214c9840aac5eca9c52720df16cf29a15826152570d88e70c04000a04002a0200232b10000708001c8a11400011200422861000051000450800451000050801048801c4900004880120a21a392acb1dc3919cab22b932db44946008c05205e29a5ca506262b543958bc4a935193b54e45cd39d9d4086678d116444eca897514c8b46c46a90ac022e132655109204106590748ace34b6ed92acf65952e8b974c39441921a94aa334aba5ba439ab5241cbcdad6081309843289cd428c6562303dd1141a4adbd385a4dd6349dd7084900004880104480604500004480114a4bdb49d2aab21cbc21b1113db243b41880128da8d5590ca96453da31ccbd41a5b0434b9d2612a1e45106b55050f2a4867346eec4ad2a6944f0201282d50e3063556e12ce684ad528a51778a528ed664d1382c0400012b10000708001f040040ca430800028800228400228800024800e24400e24800022802022402022800144da4991d9e2229108e54e18d8deeae50840294652052721e052189c2ae4c9518df2ea56cc9eb2f14a9da98112010124884c65985434c2e82e636721696cec1890a52e6091366951871513842ae608c2b74c162d920a12cf834c393195a9641526532c23ba5bcb4a9c4bc322c0814a183558dc0a0b9dd0e1a053b2c15c862d34ae361bca9d560aef0d0b94c506aae92c536f190870954e6c936200482f7430b75522d8aa728c4f409064d93970e4673965475c1c243b941aa1555d9925494a9ba33cb4213a0802b4d0e5d950bd0c0dad044b1a2913b1de3a2ce1c4a9b33d50b21000311000711000291000b09000289000aa1000291000691000289001e890002ca540800025620000d20001510001602000502001500401520000d10003c1c38499a3664685c279857473632889a5b465710021b86799c3aab81310895c42b35ab427c95ab4527647ac3ae301000281000a802008c9bbc2423351aa1c219c5123ac9ab23a8d080135b8d4c50dc0baca161b3d81cac2154bdae294d3615c51140100425216d5ce5aa5cc90e52c8e25d1da1ac444c4149861adee8e28a72c54c190a1e4292d4315d00b1d2628e905808000265995551124f18ee8968c9d31e6dda1e61a2e06c44008c5b0956c5115b115eb0e5ae00de2e8a5e924e28a6e1ec0586757792388a4264859a647736893100234891ac2b118a41c0a4b76937328b535bac7c92665981a1dca9ca58d8959e9656a214511110400c92c4e5e46306300ad5a8e5528d991d6162e526e0a58 []
private def s4 : State := ⟨[481,31],(readVec13 [0xe087023809c02e00ec03501a40d106843411a04d016806e01680b205882c21608b02580ac02f007403901c40e107043811c04e01,0x5482a21508a825282921488a4251828a1448a223881c20e087023481a20d086823281920c8864231818a0c48622e807203881c20,0x9484a22509282928492248924291848a24492226883421a08d026483221908c826283121888c4261830a1848c225882c21608b02,0xc486223109882c286123089842c1860a3049822a885422a09502a485222909482a285122889442a1850a28494229884c22609302,0x6103041810c046013005600a805202881420a0850228094027003401900c406103041810c04601e006802c00e00c886423209902,0x112088b201880c206083021808c02600b003500a405102841410a0450128054019804a024812209084822409202900b401900c40,0x4122088a20508282140892048824212088a0448222110886042821210886203081820c085202881420a084a02481220908460228,0x2221108882440a121088842420a0a1048822410a0610288124089220908482240912088844222090a08484222109060828]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t4 := readTree 231 0x801a91200491100a2322400b22200b308001288003284003282003288001284009248007228007248001244009242015224007228001e684400aa1000291000690800690400691000290801289000e85000e89000288801248801684800e850002848013ce42000622000e21000e20800e2200052200152100152080161200051200151100151080160a00050a00150900179520200b2800032080072040072020072080012040092020150710000690000a88000a84000b01000281000a80800a80400a90000681000e80800e80400e810002808012408017ca11200411100a2222400a22200a308000288002284002282002288000284008248006228006248000244008242014224006228001e4844008a1000091000490800490400491000090801089000c85000c89000088801048801484800c850000848013ca42000222000a21000a20800a2200012200112100112080121200011200111100111080120a00010a001109001796666555544442222102ba163455467415625149730cba88c0a93b770cba98308bc7a3938e10c20000a20008a10008a20000a10020920018920000910024144240064280004240086514200012200092100092080092200012100211200190a00191200011100251484000444001442001441001444000244002242002241002424000224002222002221002414000214002212002f2ccc8aaa866684442047436c72aac6262ac4ed2098f517196152e817490f388a0514f10212001a0a001a1200020a00711080120a00010a0011090011420001220009208009220000a200710a001f132335264524526464673102770983451a1cb1c3b815b06a7892a85739465089a49ac8b78e0a1000091000490400491000089001c88401c89000049005048804e4923992bc92bb152b4aa422199d3b08142845a28d0a61b1a0d093d0434dab03e45cbcb5d44d39de64f08610000510004510000ca4448006428006448000428018424006428000c512200092100092080092200021484000444001442001441001444000244002242002241002424000224002221002414000214002212002284000f2ccc68886aaa44420487234ca8282d0a8e4cb16192f46076f1539612eb06f144cf041210009208009188732a29bb9c745554874673686102433045851c291b1c135947065abc6792a789ba2370a68698084800c4a212020128ef2b512584906aaa688932ecd14cb820546620ceb43482e5296c86f70b5990164d0165932ed97074020c00f20900f20900f90900112100092080092080f0a400ec156852222673344448363102855994a543123141a31076a8b609b7886b79a7b09acb861222401b224000228a100009100049040049100010915522aaa41a42ba21994ab32d00c13984d9201a9d01b135a28cb453c520bdce094b60bc4dbcb03100384820024590d15565e089d5e5218d4d14409d18c2851ee95a70c4865301aea1d6e1a4e30a240aaee3824800124100114801a1440194226662444282b3952994d6a70e05528c0ec736a486f4f2636a0518cb8293102ca8c116b71c1420001220009220000a2009a18538244427254666535743431029875196861a4561a9b824037ab653b0987a30290ab7c8e1221201112892000c8a000c86000c8a004489000c85000c86003085003084800e4cdc2911199a22311bd5dd4a2aab00c4b383d598215a1a1229cd58b43e0ce143460d4ba8d3b634c044802242800642801842400685659622088a5ccccde5199215da8409a9504d14e0624499716832de66b1ee1ec1308126adee5084498a722253375965b67c6736644b55012a9c81064a60a042c554867139ac37ab89c5237819b3b9e111400891200190a00190c00610a00610900190a009109008c1284002282002281002248002242002241002228002224002221002218002214002212002248003228003218003f2f4acca866444204ca8722162cd4670e4948eb172ec112b47092ea084f50ec4c95511b1421ac32c4e44a1ba22aa8091a3db382cd3d021e2e5c48b3930c1da0ae1945b4d5ca0a8100028080108ac40001a40002a20002a10002c04000a04002a02002a40001a20007a10010a2861000051000450800451000050801048801c490000488010448040450000448012ca442200450800048800248400248200248800048400844400e44200e448000444008424020422020428000424009e521000111000510800510400511000091000890800890400909000089000888800888400905000085000884800bcaa12a12a12a1081030d4b0cdd4465d38cda8261b3c2402b9cb122cc3b1abde1d1c104220202510880114200012200092080092200011200391080391200041442203082800045c916994914995551250ccc408dec1d46590c44e9e05162c18a6882721dad26ae31daae266484480014420014410014280074220074210072280152240152210159328b08a68a4204086cf230f12626e302d6a094ec492a4d4a06c528c744b4ec11080389b994aa372887689762965974aa41036521c98acac157b82a1b907543687043b06b284073254598114200012200092100092200012100211100391200011100241482800082400845192352b14b12ab33223a41988139841b48d20989a5d8a343cade515863c2cabd0214c4c6564a0908000888002884002888000884008484030c4ccc89d59d5a040810d04d9e094e6a0604d60291a5d9ed66129c29950a4aa5e822201812652c4ec4ac50ccaaa882048e7412ca2e296a8262ad14072f64174e7316d891537511101113b5bcc44323c2a2ab2419bcad30815218090a9dae42d0c1abb024d5e4a385365a3b64d45991ce0861000051000451000049001c4900014a4428000252450800048800248400248200248800044800e44400e44200e4480012521000111000510800510400511000091000890800890400909000089000888800888400905000085000884400bc9923921923108101c8d8b3d2cb2bd8b5c1d02c3ca103a29c4a32cc521d5b2c3e044400e44200e44a656d4eb221da25d8a5965d2aed040dc884262c570612f2294a5c290dadd168e9a10dc18c951a6822100712d2e44572b286aa870e8d486ed112a2046c6082b1650350c2a3568e0d39126094af752f6f64d5993845c95163362a1ab21ac39aa1b43cb658811ba00d8bd1430b3dacd622844d5d182164c229cdc36393d009e22a49955cd0cd599a11e62a6951119c04864c2e0f00d9216c0d29e06e558a51cae886af1e615caf2888972226665354635463743687a91020845c391ba2b1c6711953048a97a53c8bb0c79a627a4941228400024400124200124400022400722200722400072c6f104c89268b168b2c6a668a204ad0183139027686312ec8a158e46a0e5537734e58d6e5528111003896827b27a993555366648437675102348314851bb6c15469b735068ba07ca4228079a09a2c922ca6911ca891dd58d990d50cd95440a15e006df05195d8732290c209e48c29a26cea6d6a6d6504290002252443002c42802c42202c668a10a516c99110cded9e59615ef21998409ce00e05644db1646e911a42a31c941ea71eae4af0d6a1a88214016211016225284ca4b2eaec8869072ad150d6e20470e6028f0308f9568e25419312a06d4a7356ccb752572c10880b09999c228376747555864b63385369a70124ac4019780250759abcc631248761ab34cb67a95823a9a0ccc889151e945ad46de4a96731aa9ee012984c04e308ae8d8e231294259c5d42d2546d1e59e4a6704890805888805c88405c86005885005884405885005dc91121a9aa20b2db124c9d1c1d5b8654308090c3c3cbc931baa3654a401ad1b2d60aa5940cc9042202c248894d0d8de4d31a956af192a6e004a919cc048d4158116de1ab225605d0e5aea2e521ca6408b89a252965367374384574486a910247653018641a7678b612407ab358bca53c2b9a92cc92310000701001b00801b01000281000a8080098a11400011200422851000050801048801c490000488011494200012200092100092080092200012100209200308a0031120001110020910030890030c20000a20008a1000f9a896662223477395934563458012370c76b69802609864315a7b954318a7b154c9b8a1b54a2b9815ce88ae1262e8d5519b25ed9e29b124d4d5e0c0490244c2b09642d8f2a518561ca256dce931ee11ac49f21ab8430800028800228800024800e248000a52a98a92a9753334644867856a6766b55534012109b4360305858cbca51c2b37968a7c4281ab27a9c72b6a6088401c492492c94199da33bab2a343534288101aa0a1b0d38e3a9c9204bc5d4365d2cbb045c4d9d15ca050800048800248400248800028800c24800cc6a19e24a2555551110ccd998408d1dc594c6d0554d18232e9ca61c326aca422caa4b23230c29657aa5867983346798734946aba8555601280431c04a43a0ab5ab43156825872cb7619b27cb2963a4160200009588000384000f82001c6521440001240071220071240001140101120101140007250800048800248200248800044800e44200e44800022801c22401c42800024801c24401c308000288002284003e4ce6e15b086188554851084cc1e49c0da81140d50e98ed44b2d6612c49d21a6065ae9c6ea62a581120101284480505200045080044a001c48801d49134c4dcbcca999a3a32c31c23559aab8813825148da1d88a2d18cda985343c84355c32be13624152d1022402828400224400e65de9124851084cc5549d8ce959eed02260a981d032cd40d6d5d3086ea50615a605a6adaa5c84660430800028800228800024800e248000a73266949d0e2dcdd50d990d5a9da92d65a3040a0e4325c65c705a5ec62918162c90c18ad5ea0b172d0a9aa0572922a344465663a935756843849467571023098874a1163b6a1c1b234057b8b56c9ab2c508ba974a212114000132510c8ac886c6eb30f27096ac74878eef574c90204603482f06b59342eb6a8138c4a078569593650cf91256f6014bbc41cc453331a23a2d229caba5b3dcb50812009dc50bb45c20d329a0154e502c95de3c92ade1b91d2104af68cacf38886a6692ead14d08d706a6e8204c0334d22e8356758792810ae44ac77891196410e52a74c2112015128460040450040448040c91400391200391080388c00708a0070890070940070920070910070a40008a20008a1000894003892003891003f944800144200144100142800742200742100741800e41100e41200e218015411014211015248001244001241001f24444204a810832ec62c2f032a6470cb294c8eb30e070ad00c86e6d408a00708900708a00a08900a0a20008a100089200389100388a008089008512684564574368677368351025403c17b17a9835178194026a94a825509b7263829438810c945485a870c4c0c8128114199a8d4ae1e72c12172a6e15b162a19c4190c9504cae5e5a8c4aa6c68054480014440084721000311000710800711000291000a90800b09000289000a88800aa1000291000690800691000290801289000fcac40001a40002a20002c04000a04002a02002a40001a04003a02003a04000a02004b2861000051000450800451000050801049000c4900004880120a212003214000212004328a1000091000490800490400491000090801089000c85000c8900008880128a42000222000a21000a20800a2200012200112100112080121200011200111100111080120a00010a00110900179666555333103291615457213645a6840ba92770b82a9402ac947857368476085000c4a453cd591b9bc22233342aa44a98811b8b29c8ba0b5b22d845622c94865c19554815b50592e4b0888929d65ed150e8e62221d98e99558c048d00492020d72e011f2d86516a44edeb19d5b2eb1ea49a78a74a94a2866665575337448789102354165631b5168354a08792bc08cb792a470b3992cc9010c20000a20008a200019c692482a47b8556537897a435a73776c69851023401cba1b579516c823084ab9a73064cb8a59628b2c97a81a9224ada61d69d251660d516d98e21ddd8408d5006856f299d22de14c1acaacc09b26310c9e70a9680580800025620000e100039127bc4c3458945936667456b863745a69a7a88845910230a91ba193886a1c1506c2b47c4907a5259c27bbc8726b209ca8d155e626d20e21dae591599d9152168048c431602a41122e8a944de72c595cf0a2a70ddb2ac92888275945c67365a36438879ab9a69477458102350cb1aa18713a88b953482769c2b54a09cb2604924a02c9e50e650e211dd8da231e6eaada9db258554155544090d4662aa2c5e187100ede480d18a72ec1f169b095ab8 []
private def s3 : State := ⟨[481,31],(readVec13 [0xe00ec03501a40d106843411a04d016806e01680b205882c21608b02580ac02f007403901c40e107043811c04e01f007843c11e04,0x5282921488a4251828a1448a223881c20e087023481a20d086823281920c8864231818a0c48622e807203881c20e087023809c02,0x928492248924291848a24492226883421a08d026483221908c826283121888c4261830a1848c225882c21608b025482a21508a82,0xc286123089842c1860a3049822a885422a09502a485222909482a285122889442a1850a28494229884c226093029484a22509282,0x6013005600a805202881420a0850228094027003401900c406103041810c04601e006802c00e00c886423209902c486223109882,0xc206083021808c02600b003500a405102841410a0450128054019804a024812209084822409202900b401900c406103041810c04,0x282140892048824212088a0448222110886042821210886203081820c085202881420a084a02481220908460228112088b201880,0x882440a121088842420a0a1048822410a0610288124089220908482240912088844222090a084842221090608284122088a20508,0x2221108]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t3 := readTree 40 0x78200078100278080519400d08a0000890020888051921200411200511100518400014400114200114100114400014200412400311400312400012200412100a112003f242400442200450800048800248400248200248800048400844800642800644800044400824400a424006428001e504402d21000111000510800510400511000091000890800890400909000089000888800888400905000085000bcc42000422000c21000c20800c22000421002412001c0a001c12000411002410805409001c0a000409002408805798861000051000450800451000050801049000c4900004880120a212003214000212004328a1000091000490800490400491000090801089000c85000c8900008880128a42000222000a21000a20800a2200012200112100112080121200011200111100111080120a00010a0011090017988400084400184200184100184400084200482400381400382400082200442200b81200381400081200441200bf2202448f0a72c84b330c0a68cf14c04b30e70e8064caec0a86730ed4212001a0a001a1200020a00711080120a00010a0011090011420001220009208009220000a200710a001f122223533657654866544100882631321791213269c58ba75a7c983b479bac759a648b438e0a1000091000490400491000089001c88401c89000049005048804e49aaad13249449912112cbc2a19aa008b4a90484de49b0381aa3b5641255c1be43a535e43da55b11cf08610000510004510000ca4448006428006448000428018424006428000c48d9e21a166d5188d1256d59da5e2cd65280408dd2e2149e5a12316504b28c5db0e8ad8572eae864f2b1d2a821200312a6f68ce4b250e44528d4aeef794c87106020c8b649195132f718b66348d23146d8e32d665238b5464b4862e123224ddc19a43292aba33a1abd13d440804936458a28c58c0d43d31dc9324ba961bdc9933d61d4a1d4088ccd65f299511e5d0ea8ca0dac95951b11e29ec400960dd446b30850694d18ae62d9e6b271a0ad926de214d2c04430018428018424006428024424022a49200089080089040088a000889000888400886000885000884800892000c8a000c86000c8a004489000c85000fcc24001c14001c0c001a24005c12001c0a001a14005a12005c09001a0c005a0a005a090059420011410011408017910054329412156971393586a44725865263877638428a465e1125e09d94cdd8d18d0961e2e6a5944010d4893060684b0e1d26e971e29a699724dec96e4da50 []
private def s2 : State := ⟨[481,31],(readVec13 [0xd806a03481a20d086823409a02d00dc02d01640b105842c11604b015805e00e807203881c20e087023809c03e00f087823c09e02,0x5242911484a3051428914447103841c10e046903441a10d046503241910c846303141890c45d00e407103841c10e047013805c01,0x92449124852309144892444d106843411a04c906443211904c506243111884c306143091844b105842c11604a905442a11504a50,0xc246113085830c146093045510a845412a05490a445212905450a245112885430a1450928453109844c126052909444a12505250,0x600ac01500a405102841410a045012804e006803201880c206083021808c03c00d005801c01910c846413205890c446213105850,0xc106043011804c016006a01480a205082821408a02500a803300940490244121090448124052016803201880c206083021808c02,0x2811240910484241114089044422110c08504242110c406103041810a40510284141094049024412108c04502241116403101840,0x8814242111084841414209104482140c205102481124412109044812241110884441214109084442120c10508244111440a10504,0x4442211104]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t2 := readTree 12 0x100342280002240084489000088801048801485000084801044801461000051000450800451000050801048801c490000488010448043ca2200012200112100121200011200111100120a00010a0011090011420001220009210009220001210020a1002f988400084400184200184400084200482200782400082200442200b81400081200441200b484000444001442001f3110a0000920078c20000a20008a20000920038920003968724a9392345375b4a6856273485281004139aa1369ab1bc124cb6758352984765287b6b9c7c9a2a02665e0b2d8ea99e0912f150d50d4d509c4029a6a0685ac51ce45ad4c9f21711e0ad4d8a2e49d0c9678 []
private def s1 : State := ⟨[481,31],(readVec13 [0xd115c42e11704b815a42d11684b415942c91644b2158c2c51624b113c41e10f047813a41d10e847413941c90e4472138c1c50e24,0xf00f443a11d04e817243911c84e417143891c44e2170c3851c24e116c43611b04d816a43511a84d416943491a44d2168c3451a24,0xd806a03481a20d086823409a02d00dc02d01640b105842c11604b015805e00e807203881c20e087023809c03e00f087823c09e02,0x5242911484a3051428914447103841c10e046903441a10d046503241910c846303141890c45d00e407103841c10e047013805c01,0x92449124852309144892444d106843411a04c906443211904c506243111884c306143091844b105842c11604a905442a11504a50,0xc246113085830c146093045510a845412a05490a445212905450a245112885430a1450928453109844c126052909444a12505250,0x600ac01500a405102841410a045012804e006803201880c206083021808c03c00d005801c01910c846413205890c446213105850,0xc106043011804c016006a01480a205082821408a02500a803300940490244121090448124052016803201880c206083021808c02,0x2811240910484241114089044422110c08504242110c406103041810a40510284141094049024412108c04502241116403101840,0x8814242111084841414209104482140c205102481124412109044812241110884441214109084442120c10508244111440a10504,0x4442211104]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t1 := readTree 33 0xe28000e24008e2201466c48012c44029c4402de10001d10005d08005d04005d10001d08011c9000dc5000dc90001c88011c84029c4800fcd890015888015c20005a2000da1000da0800da20005a1002592001d8a001d92000591002590805589001d8a00079d11005d84000d44001d42001d41001d44000b44002b42002b41002d24000b24002b22002b21002d14000b14002f3d08001c88003c84003c82003c88001c84009c48007c28007c48001c44009a4400bc24007c28001c24009a2400be500342280002240082220146484801044801444401461000051000450800450400451000050801049000c45000c49000048801048402844800fc90900110880114200012200092100092080092200012100211200190a00191200011100209100290900190a0007941100b484000444001442001441001444000244002242002241002424000224002222002221002414000214002f3108001088003084003082003088001084009048007028007048001044009042015024007028001024009022015e6221200321400021200412200d184000144001142001144000142004124003124000122004c28a1000091000490800490400491000090801089000c85000c8900008880128a42000222000a21000a20800a2200012200112100112080121200011200111100111080120a00010a0011090017988400084400184200184100184400084200482400381400382400082200442200b81200381400081200441200bf24206cf0464ac52e88a4268a10cf02728ea0a8c26112ec2a80c4212001a0a001a1200012200691080120a00010a0011090011420001220009208009220000a200710a001f10000213321421542bb57a98760b3637a070a6a02671458312b958345127484921658610c20000a20008a2000194889000c85000c89000085003084800c8500018d3333c6654d999a259cc51b39cbaaacabc0094232286022ab006354d8e3c14b8d94650dcc52a0d395d104240062448a815551dcec6df02dd08cc9c4f0289625831094e1628dce228c95c411a6c431ade518690986e70655934ba348344a4486667779a63359a5b80125975430760c07cc0315a68294a91c2b8138b9b12a8a00d111ee62a329a95550e532d1d8ee1d6a95996618840de114988ea31b0a5d144c26e9c6cc2c603186f1e42a8 []
private def s0 : State := ⟨[481,31],(readVec13 [0xb885c22e09702b485a22d09682b285922c89642b1858a2c496227883c21e08f027483a21d08e827283921c88e4271838a1c48e22,0xe887423a09d02e487223909c82e287123889c42e1870a3849c22d886c23609b02d486a23509a82d286923489a42d1868a3449a22,0xd406903441a10d046813405a01b805a02c81620b085822c09602b00bc01d00e407103841c10e047013807c01e10f047813c05e01,0x5222909460a285122888e207083821c08d206883421a08ca06483221908c60628312188ba01c80e207083821c08e02700b803b00,0x922490a4612289124889a20d086823409920c8864232098a0c486223109860c286123089620b085822c09520a885422a094a0a48,0xc22610b061828c12608aa21508a82540a921488a42520a8a1448a22510a861428a12508a6213089824c0a5212889424a0a4a1248,0x5802a01480a205082821408a025009c00d006403101840c106043011807801a00b003803221908c82640b121888c42620b0a1848,0xc086023009802c00d402901440a105042811404a0150066012809204882421208902480a402d006403101840c106043011804c01,0x2481220908482228112088844221810a08484221880c206083021480a20508282128092048824211808a0448222c806203081820,0x8484222109082828412208904281840a204902248824212089024482221108882428212108884241820a10488222881420a08502,0x8884422209102]),(selectMasks 0x3fff79e3fffdfe7f8f00 initialPairs)⟩
private def t0 := readTree 49 0x1003544800144400924400b3080012880032840032880012840092480072480012440096721000311000710800711000291000a90800b09000289000a88800aa1000291000690800691000290801289000fca52080072040072080012040088710000690000a88000b01000281000a80800a80200a90000681000e80800e810002808012408016402016500007ca224000222004122005184000144001142001144000142004124003124000122004b2908000888002884002888000488004484004848000448004444004508000488002484002488000484008448007e621000211000610800610400611000210801209000e05000e09000208801240802204800e050002048012402027cc4448006448000288010308000288002288000c488890d550e10db19222ad428dadc64005c9e1561ca2cad0c071a54c691a54190e6a2ac1a490e6097396852256a35467739576493851024310b94b187c2b1c604a5b38a9876b3a962558a748a69624020144aa0400012b10000690000a88000b01000281000a80200a90000688001e092211b92bb4bb5c321adcc4a9aa433e51a288140620ce5e2889b4b1405bd264b4051addd1a63bacd54bb54188000380800d808001408005401004a4d8c891e915d8dd95d1a14e1194e20408064ee4486a6a21d829166e81ed8d25e0acd2e93162de60a0080212544852e1760ce1959872c892742f63210a4ca316f28f71308e640ca862e942c60a073434d9786213c2c40001a40002a20002c04000a04002a02002a40001a04003a02003a04000a02004b2861000051000450800451000050801049000c4900004880120a22400022200422908000888002884002888000488004484004848000448004444004508000488002484002488000484008448007e50ca10c990c950c841e841e871b2e55a06500ca56d8d4919ea08d0161ea2ea49600222a345597a676467368455874102831b2719587bcb1694c0538a709a8453094baca396a6920888e56e51e116d669d196e250ccd9e19d004aa440811a60c20e9917061da96c7251e2e95db0eeb32e88a58466227457379b893aa9578c69657cb4b1614510230187b66b1a2a6b94930a58c50c8974a8c4253bc37c4ae1642000622000e22000522001542000522000d22000394b10000690000b01000281000a80200a90000681000e8100020934953dc2b3c542499bcab52aa4a081180c89d3c58e4592502cbb44aa3513d83b2241b29a34a1401004265c6194d96595220e9d291c894804c09ce30669e09195c24ead1aac541071eae1add9628298266754745a8b7635937a869541100102340b45a6a7c9172b9865a3573b942c60c89a8b437980260e225e5959cdd885548410d6492eca8a80698d1e185c11c580da94dd261e8 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 4 0 s0 := by
  have h19 : Valid 4 0 s19 := checked (dict := table) (targets := []) dictProof t19 s19 (by decide +kernel) (knownNil 4 0)
  have h18 : Valid 4 0 s18 := checked (dict := table) (targets := [s19]) dictProof t18 s18 (by decide +kernel) (knownCons h19 (knownNil 4 0))
  clear h19
  have h17 : Valid 4 0 s17 := checked (dict := table) (targets := []) dictProof t17 s17 (by decide +kernel) (knownNil 4 0)
  have h16 : Valid 4 0 s16 := checked (dict := table) (targets := [s17]) dictProof t16 s16 (by decide +kernel) (knownCons h17 (knownNil 4 0))
  clear h17
  have h15 : Valid 4 0 s15 := checked (dict := table) (targets := [s16]) dictProof t15 s15 (by decide +kernel) (knownCons h16 (knownNil 4 0))
  clear h16
  have h14 : Valid 4 0 s14 := checked (dict := table) (targets := [s15]) dictProof t14 s14 (by decide +kernel) (knownCons h15 (knownNil 4 0))
  clear h15
  have h13 : Valid 4 0 s13 := checked (dict := table) (targets := [s14,s18]) dictProof t13 s13 (by decide +kernel) (knownCons h14 (knownCons h18 (knownNil 4 0)))
  clear h14 h18
  have h12 : Valid 4 0 s12 := checked (dict := table) (targets := [s13]) dictProof t12 s12 (by decide +kernel) (knownCons h13 (knownNil 4 0))
  clear h13
  have h11 : Valid 4 0 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil 4 0)
  have h10 : Valid 4 0 s10 := checked (dict := table) (targets := [s11]) dictProof t10 s10 (by decide +kernel) (knownCons h11 (knownNil 4 0))
  clear h11
  have h9 : Valid 4 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 4 0))
  clear h10
  have h8 : Valid 4 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 4 0))
  clear h9
  have h7 : Valid 4 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 4 0))
  clear h8
  have h6 : Valid 4 0 s6 := checked (dict := table) (targets := [s7,s12]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownCons h12 (knownNil 4 0)))
  clear h7 h12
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
end SupportCertW13_H2

open SupportCertW13_H2 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H2 : startPairOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hle5 hall5hit hhas
  exact SupportCertW13_H2.solveH4_2 _ initialCheck_H2 SupportCertW13_H2.v0 L hsize hlin hL3 hle5 hall5hit hhas
