import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2` (`n = 13`, unique 6-block with disjoint 4-block).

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
  let c' := if c == 4 && (m &&& 63) == 0 then 5 else c
  c' * 8192 + (8191 - m)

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

private theorem secondB_encode :
    encode (univ.filter fun i : Fin 13 => 6 ≤ i.val ∧ i.val < 10) = 960 := by decide

def startPairOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [960, 63]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 960) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 4 a != 0 || a == 960 || !(compatible 63 a) || !(compatible 960 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 63 p) || !(compatible 960 p) || edges.testBit p))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank_63 :
    ∀ a < 8192, strip 6 a = 0 → rank a ≤ rank 63 ∧ (rank a = rank 63 → a = 63) := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank_960 :
    ∀ a < 8192, strip 4 a = 0 → rank a ≤ rank 960 ∧ (rank a = rank 960 → a = 960) := by
  decide +kernel

private theorem solveH2
    (s : State) (start : startPairOK s = true) (valid : Valid 4 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (cap : ∀ A ∈ L, A.card ≤ 6)
    (hL3 : 4 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, b₁.card = 6 ∧ (∀ b₂ ∈ L, b₂ ≠ b₁ → b₂.card ≤ 4) ∧
      ∃ b₂ ∈ L, b₂.card = 4 ∧ Disjoint b₁ b₂) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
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
  have hbig_bnd : ∀ a ∈ big, a < 8192 ∧ 3 ≤ count a ∧ count a ≤ 6 := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    exact ⟨encode_bound _, by simpa [label, count_encode] using (mem_filter.mp hA).2,
      by simpa [label, count_encode] using cap A (mem_filter.mp hA).1⟩
  obtain ⟨b₁, hb₁L, hb₁6, hall4, b₂, hb₂L, hb₂4, hb₁₂disj⟩ := hhas
  have hfirst_mem : 63 ∈ big := by
    have hA0J : b₁ ∈ J := mem_filter.mpr ⟨hb₁L, by omega⟩
    let S0 : Block := b₁.map e.toEmbedding
    let T0 : Block := univ.filter fun i : Fin 13 => i.val < 6
    have hS0c : S0.card = 6 := by simpa [S0] using hb₁6
    have hT0c : T0.card = 6 := by decide
    let e1 : S0 ≃ T0 := Fintype.equivOfCardEq (by simp [hS0c, hT0c])
    have hc1 : (univ \ S0).card = (univ \ T0).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), hS0c, hT0c]
    let e2 : ↑(univ \ S0) ≃ ↑(univ \ T0) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc1])
    let gfun : Fin 13 → Fin 13 := fun x =>
      if hx : x ∈ S0 then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1
    have hg_inj : Function.Injective gfun := by
      intro x y heq; dsimp only [gfun] at heq
      by_cases hx : x ∈ S0 <;> by_cases hy : y ∈ S0
      · rw [dif_pos hx, dif_pos hy] at heq; exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
      · rw [dif_pos hx, dif_neg hy] at heq
        exact ((mem_sdiff.mp (e2 ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).2).2 (heq ▸ (e1 ⟨x, hx⟩).2)).elim
      · rw [dif_neg hx, dif_pos hy] at heq
        exact ((mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2 (heq.symm ▸ (e1 ⟨y, hy⟩).2)).elim
      · rw [dif_neg hx, dif_neg hy] at heq; exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
    let g : Equiv.Perm (Fin 13) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
    have hS0_map : S0.map g.toEmbedding = T0 := by
      ext y; simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; change gfun x ∈ T0; simp [gfun, hx]
      · intro hy; let x := e1.symm ⟨y, hy⟩
        refine ⟨x.1, x.2, ?_⟩; change gfun x.1 = y; simp only [gfun, dif_pos x.2]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
    have hlab_eq : label (e.trans g) b₁ = 63 := by
      change encode (b₁.map (e.trans g).toEmbedding) = 63
      have hmap : b₁.map (e.trans g).toEmbedding = S0.map g.toEmbedding := by rw [map_map]; rfl
      rw [hmap, hS0_map, firstB_encode]
    have hrf_in : rank 63 ∈ (J.image (label (e.trans g))).image rank :=
      mem_image.mpr ⟨63, mem_image.mpr ⟨b₁, hA0J, hlab_eq⟩, rfl⟩
    have hrf_big : rank 63 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', _, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best (e.trans g) (mem_univ _)) hrf_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
      have hne : rank a ≠ rank 63 := fun h => habs (h ▸ hr')
      have := (maxRank_63 a ha_lt ((strip_zero _ _).mpr ha_le)).1
      omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hrf_big
    obtain ⟨ha_lt, _, ha_le⟩ := hbig_bnd a ha
    exact (maxRank_63 a ha_lt ((strip_zero _ _).mpr ha_le)).2 har ▸ ha
  have hb₁_eq : label e b₁ = 63 := by
    obtain ⟨A, hAJ, hA63⟩ := mem_image.mp hfirst_mem
    have hA6 : A.card = 6 := by
      have hc : count 63 = 6 := by decide
      have := congrArg count hA63; simpa [label, count_encode, hc] using this
    by_cases hEq : A = b₁
    · exact hEq ▸ hA63
    · have := hall4 A (mem_filter.mp hAJ).1 hEq; omega
  have hother4 : ∀ a ∈ big, a ≠ 63 → count a ≤ 4 := by
    intro a ha hne
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    have hAne : A ≠ b₁ := fun h => hne (h ▸ hb₁_eq)
    simpa [label, count_encode] using hall4 A (mem_filter.mp hAJ).1 hAne
  have hsecond_mem : 960 ∈ big := by
    have hA1J : b₁ ∈ J := mem_filter.mpr ⟨hb₁L, by omega⟩
    have hA2J : b₂ ∈ J := mem_filter.mpr ⟨hb₂L, by omega⟩
    let T0 : Block := univ.filter fun i : Fin 13 => i.val < 6
    let T2 : Block := univ.filter fun i : Fin 13 => 6 ≤ i.val ∧ i.val < 10
    let S2 : Block := b₂.map e.toEmbedding
    have hb₁_map : b₁.map e.toEmbedding = T0 := encode_injective (hb₁_eq.trans firstB_encode.symm)
    have hS2_disj : Disjoint T0 S2 := by
      rw [← hb₁_map]
      exact Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨u, hu1, rfl⟩ := mem_map.mp h1
        obtain ⟨v, hv2, heq⟩ := mem_map.mp h2
        exact Finset.disjoint_left.mp hb₁₂disj hu1 (e.injective heq ▸ hv2)
    have hS2c : S2.card = 4 := by simpa [S2] using hb₂4
    have hT2c : T2.card = 4 := by decide
    have hT0T2 : Disjoint T0 T2 := by decide
    have hS2sub : S2 ⊆ univ \ T0 := Finset.subset_sdiff.mpr ⟨subset_univ _, hS2_disj.symm⟩
    have hT2sub : T2 ⊆ univ \ T0 := Finset.subset_sdiff.mpr ⟨subset_univ _, hT0T2.symm⟩
    let U := univ \ T0
    let e1 : S2 ≃ T2 := Fintype.equivOfCardEq (by simp [hS2c, hT2c])
    have hc1 : (U \ S2).card = (U \ T2).card := by
      rw [card_sdiff_of_subset hS2sub, card_sdiff_of_subset hT2sub, hS2c, hT2c]
    let e2 : ↑(U \ S2) ≃ ↑(U \ T2) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc1])
    let gfun : Fin 13 → Fin 13 := fun x =>
      if hx0 : x ∈ T0 then x
      else if hx2 : x ∈ S2 then (e1 ⟨x, hx2⟩).1
      else (e2 ⟨x, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hx0⟩, hx2⟩⟩).1
    have hg_inj : Function.Injective gfun := by
      intro x y heq; dsimp only [gfun] at heq
      by_cases hx0 : x ∈ T0 <;> by_cases hy0 : y ∈ T0
      · rw [dif_pos hx0, dif_pos hy0] at heq; exact heq
      · rw [dif_pos hx0, dif_neg hy0] at heq
        by_cases hy2 : y ∈ S2
        · rw [dif_pos hy2] at heq; exact (Finset.disjoint_left.mp hT0T2 (heq ▸ hx0) (e1 ⟨y, hy2⟩).2).elim
        · rw [dif_neg hy2] at heq
          exact ((mem_sdiff.mp (mem_sdiff.mp (e2 ⟨y, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hy0⟩, hy2⟩⟩).2).1).2 (heq ▸ hx0)).elim
      · rw [dif_neg hx0, dif_pos hy0] at heq
        by_cases hx2 : x ∈ S2
        · rw [dif_pos hx2] at heq; exact (Finset.disjoint_left.mp hT0T2 (heq.symm ▸ hy0) (e1 ⟨x, hx2⟩).2).elim
        · rw [dif_neg hx2] at heq
          exact ((mem_sdiff.mp (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hx0⟩, hx2⟩⟩).2).1).2 (heq.symm ▸ hy0)).elim
      · rw [dif_neg hx0, dif_neg hy0] at heq
        by_cases hx2 : x ∈ S2 <;> by_cases hy2 : y ∈ S2
        · rw [dif_pos hx2, dif_pos hy2] at heq; exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
        · rw [dif_pos hx2, dif_neg hy2] at heq
          exact ((mem_sdiff.mp (e2 ⟨y, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hy0⟩, hy2⟩⟩).2).2 (heq ▸ (e1 ⟨x, hx2⟩).2)).elim
        · rw [dif_neg hx2, dif_pos hy2] at heq
          exact ((mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hx0⟩, hx2⟩⟩).2).2 (heq.symm ▸ (e1 ⟨y, hy2⟩).2)).elim
        · rw [dif_neg hx2, dif_neg hy2] at heq; exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
    let g : Equiv.Perm (Fin 13) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
    have hT0_fix : T0.map g.toEmbedding = T0 := by
      ext y; simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; change gfun x ∈ T0; simp [gfun, hx]
      · intro hy; exact ⟨y, hy, by change gfun y = y; simp [gfun, hy]⟩
    have hS2_map : S2.map g.toEmbedding = T2 := by
      ext y; simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx0 : x ∉ T0 := fun h => Finset.disjoint_left.mp hS2_disj h hx
        change gfun x ∈ T2; simp [gfun, hx0, hx]
      · intro hy; let x := e1.symm ⟨y, hy⟩
        have hx0 : x.1 ∉ T0 := fun h => Finset.disjoint_left.mp hS2_disj h x.2
        refine ⟨x.1, x.2, ?_⟩; change gfun x.1 = y; simp only [gfun, dif_neg hx0, dif_pos x.2]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
    have hlab1 : label (e.trans g) b₁ = 63 := by
      change encode (b₁.map (e.trans g).toEmbedding) = 63
      have hmap : b₁.map (e.trans g).toEmbedding = (b₁.map e.toEmbedding).map g.toEmbedding := by rw [map_map]; rfl
      rw [hmap, hb₁_map, hT0_fix, firstB_encode]
    have hlab2 : label (e.trans g) b₂ = 960 := by
      change encode (b₂.map (e.trans g).toEmbedding) = 960
      have hmap : b₂.map (e.trans g).toEmbedding = S2.map g.toEmbedding := by rw [map_map]; rfl
      rw [hmap, hS2_map, secondB_encode]
    have h63_in : rank 63 ∈ (J.image (label (e.trans g))).image rank :=
      mem_image.mpr ⟨63, mem_image.mpr ⟨b₁, hA1J, hlab1⟩, rfl⟩
    have h960_in : rank 960 ∈ (J.image (label (e.trans g))).image rank :=
      mem_image.mpr ⟨960, mem_image.mpr ⟨b₂, hA2J, hlab2⟩, rfl⟩
    have h960_big : rank 960 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best (e.trans g) (mem_univ _)) h960_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases ha63 : a = 63
      · exact hr'not (ha63 ▸ h63_in)
      · obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
        have ha4 := hother4 a ha ha63
        have hne : rank a ≠ rank 960 := fun h => habs (h ▸ hr')
        have := (maxRank_960 a ha_lt ((strip_zero _ _).mpr ha4)).1
        omega
    obtain ⟨a, ha, har⟩ := mem_image.mp h960_big
    by_cases ha63 : a = 63
    · subst ha63; exfalso; revert har; decide
    · obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
      have ha4 := hother4 a ha ha63
      exact (maxRank_960 a ha_lt ((strip_zero _ _).mpr ha4)).2 har ▸ ha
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
    by_cases hfa : a = 63
    · exact Or.inl (by rw [hfix]; simp [hfa])
    · by_cases hsb : a = 960
      · exact Or.inl (by rw [hfix]; simp [hsb])
      · refine Or.inr ?_
        obtain ⟨ha_lt, ha3, _⟩ := hbig_bnd a ha
        have ha4 := hother4 a ha hfa
        have hc1 : compatible 63 a = true := M.bb _ hfirst_mem _ ha (Ne.symm hfa)
        have hc2 : compatible 960 a = true := M.bb _ hsecond_mem _ ha (Ne.symm hsb)
        have h := hcover a ha_lt
        simp only [ne_eq, strip_zero] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · omega
        · exact (h ha4).elim
        · exact (hsb h).elim
        · rw [hc1] at h; exact Bool.noConfusion h
        · rw [hc2] at h; exact Bool.noConfusion h
        · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc1 : compatible 63 (label e A) = true := M.bs _ hfirst_mem _ ha
    have hc2 : compatible 960 (label e A) = true := M.bs _ hsecond_mem _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 63 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 960 (encode (A.map e.toEmbedding)) = true at hc2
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
private def table : Array Nat := #[0xcab9786543120cab9786543120cab9876543120cab9876543120cba8796542130cba7986541320cba9786543120cba9786543120cba8976542310cba8976542310bca9867543201bca9867543201cba9867543210cba9867543210cba9786543210cba9786543210cba9876543201cba9876543201cab9786543210cab9786543210987cba6543210987cba6543210cba8976543210cba8976543210cba9876543120cba9876543120cba9876453210cba9876453210cba9876534210cba9876534210cba9876542310cba9876542310,0xcab9876540321cab9876542103cab8769543210cab6987543210cab9768543210cab9687543210bca9786543120bca9786543120cab9867542310cab9867542310cab8967543210cab8967543210cba9867543201cba9867543201bca8697542031bca7968541302bca8967542301bca8967542301bca8796542130bca7986541320cba7698541032cba7698541032cba9768543102cba9687543021bca9786543210bca9786543210cab9867543120cab9867543120bca9876543210bca9876543210cab9867543210cab9867543210,0xbac9768543120acb9687543120bca9867534201bca9867534201bca9876435210bca9876354210bca9876534210bca9876534210bac7896521403acb7896520431bca9768543102bca9687543021bca9687543021bca9768543102bca9678543012bca9678543012cab8967542013cab8967540312cab9876520431cab9876521403cab8796540321cab7986542103cab8769542310cab6987542310bac7968541023acb8697540132bac9876510432acb9876521043bac8769540321acb6987542103bac8769541320acb6987542130,0xbac8769541032acb6987541032bac8769542031acb6987541302acb9768543012bac9687543012bac9786542103acb9786540321bac9867541032acb9867541032cab9786543021cab9786543102cab9786543201cab9786543201bac9687543120acb9768543120acb9768543210bac9687543210bac9876521043acb9876510432cab9867534012cab9867534012bac9768542031acb9687541302bac9768542130acb9687541320bac9768543021acb9687543102cab9867543012cab9867543012cab9876543201cab9876543201,0xcab9768543120cab9687543120bac9786543102acb9786543021bac9687542013acb9768540312bac9678542130acb9678541320bac7698543120acb7698543120bac9687543012acb9768543012acb7968540312bac8697542013acb7968543012bac8697543012bac8697543012acb7968543012bac9687541032acb9768541032bac8679543021acb6978543102bac8679543120acb6978543120abc9678543120abc9678543120bac7698543210acb7698543210bac8796542103acb7986540321bac9786521043acb9786510432,0xbca8976432510bca8976254310bca9876432510bca9876254310cab9786541032cab9786541032bac9687521043acb9768510432cab9786534012cab9786534012bca8976542310bca8976542310bca8976532410bca8976524310cab9786543012cab9786543012acb9768543021bac9687543102cab9768543021cab9687543102cab9786543102cab9786543021bac9786532104acb9786504321bca9876325410bca9876325410bac9786432105acb9786054321cab9876541032cab9876541032cba9867542301cba9867542301,0xcab9867543201cab9867543201bca9876542310bca9876542310cab7698541032cab7698541032abc7698521043abc7698510432abc7689541032abc6798541032abc7698541032abc7698541032cab7698543120cab7698543120cab7698543210cab7698543210bca9867532401bca9867524301bca8967543201bca8967543201acb9768510423bac9687520143]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s6 : State := ⟨[1154,1089,960,63],(readVec13 [0x6083021808a205082821408a02500a48122090848224092028a0448222110888143021410908444211880c206083021480a20508,0xc00d802a01420a0850228092209084822409202900c482221108882440a2030a0848422210908183041420910448213801a00c20,0x3801a00c806203081820c086023009802]),(selectMasks 0x3fec61fffbf9fc6d0dc0 initialPairs)⟩
private def t6 := readTree 833 0x18400118200098100014100214400114200094100039491200091100051080010880650840650a00090900050880020a4808191294200094100054080012080112040112020112200092100052080024a60800260400160200032920802920202920402a12000a11000610800108802908402a0a000a090006088001108029102029a000138d40002340005504001502000d01000301005484001482000c81000441002440802440402444001442000c4100079220222222220651293b1010ac5347984ba16873549476583a5649378ab8978a74984120402a12000a11000610800108802908402a0a000a09000608800110802910202acd04001502000d01000301005484001482000c81000281005280405280805444001442000c410002410052404057922222122200134520a4b89b70398746a631598416782395a69378b7365486757e108802908402a0a000a090005110029108029102029cc84001482000c42002441002440802440402444001442000a42005241005240405240805424001422000a12005795410005408002448888888880004d048256225d8d41d18e9612a596de9d50e18eadd062da6d9d26003033333301542139805098a2965b247aa186754476984a367b7526764827612040112020108a5080025040012298200098100048a48080a48100a84800284400142400a42200a42100a82800282400144400a44200a44080ac2920205d20405e22000a2100050a52100052080024408888a488cccccc010448c05162522e95da1245d629ae66c9e9959e6a29ad4f0d9d620700017a080026080176040174240444440628224b1209560cf0a68c326d2eb086e4b12d054f4d0b48aece8380030d04001502000b02030a1354333330362213710a09a584c842167b7854129654871b456a87929758761c001a68200098201a58101a642000942016541018520205d20405e4981999998210909ac40481534d2a33c0c8bad34251dba33cd5b932bb0c2bb09010149020150900050880028480148440148420150500050480028880148840148810158524040ba4080bc44001442000a14a42000a4100048999999991111020a88194a9d40142a0d3b3a32c8c0cd3c35a39cadb934b54393f1410004c1002ec0802e64888889c0c504109e8a601c54d91e15a1e690d6059a8964e459612559c0a08002a0400160406132aaaa6aa80642402b48f2c14c2691524ed230870af2430ed084cef2d48e4504001304034b02034c8400128402ca82030a4040ba4080bc133333304212513800a097567182a2147568493864367179265689756e120202920402a1200090a002909002908802908402a0a000912002911002910802910202b08002aaab0999b1233308881c3a101b528844b8dbcc1251323c54a63ab6548ad45c9498d1480a0a00091200291100291080291020298200098c84001444005c42005c40805c40405c4400141403441083424040524080542400121400521200521100521080579033333377777400212137093895867b568421c4521682a39448675a6459195648011400291200291100291080291020294c48005c44005c42005c40805c40405c180344140344108342404052408052180052140052120052110052108057940444557550132321459a8067207598236346a9c6498b4687a6375187957612508002504001502000329820009810005808000ca84800284400184200042200a42100a82800282400182200044200a44080aa29444001442000c410001949484001482000c810001954100054080034040006488888888a800d044adea60325441cd952a1a95261d50de2d91a469d62d964eda003333333014251305ab2309629176b488654ab774689a57945a48769a26741504001502000910222222003411120ab2958776437865a68954a1356784943298a9475596760ccc8c0855118c1ce6022256885d184914da96469d9e855c619299db0700017a08002a04001a02000604017522022222068a442d1217340aeeb6904d346c8e4694ead28c4af14631032e838002cd04001502000d0100030202ca9034333330032213a05856c1b48956a72784a165671295826794819a476476242000a41000508819541005d4101654aa08002a040012260666666008a2427480a4d310ec330ae4ad02e5454f30c3366acf6d528f4f0199991800922d1823ab343cc52490a891c4ba289a333d4948b3c592b70e00015410005408003404000c04015210005208003204000a04014a0201544c0cccccc104884e1821c28655ed6618992855e16909a5c9e56a1a4e9195d884800284400184200042200a42100a82800282400182200044200a44080aa29444001442000c410001949484001482000c8100019222222204446045113248025990b781563a67583115a9786649a3787869a32a7e00444c6098c0d509d4660029d096919e5a721148ec59ca1ac62aa0959245d8a08002a04001a0200060401742044244a02708ec4b012090f2906ad824ac6e6a292d56d26e8a653524e0504001502000d0100030202ca15555535403612015b470691792618a289a67467349288357a92a4287472242000a41000508819541005d4101654999999b2902b89209d00484333dc210a8cb43912c0ba4c99453c4b221b3a1410005408003404000c04015210005208003204000a04014a0201524cccccc1048944e0029e41c5a5609a50a15d5261c58a1c65958e11a5b884800284400142400a42200a42100a82800282400144400a44200a44080aa29288800288400122911911100ccceaa89c0509c50e8c1622982e5e194b2194a5c495a5e0b10d5d668e6da20333333777601422153703400897b6529481584a62246785aa837689a65976242000908819d10819940805d4201654998199cb102189209d4b05c480b438a9493ac4d3542b92b9b53a934252ba12100052080028440caa0802ea080b2a511d11900ccc0904c850e542141e8a5e9a06c59d661a1451e58ee2cdd6a19e090800290400150400a50200a50100a520008884ed202684301653006d4ee6b530cd186ae52b4c650aed294b228aec282800282400144400a44200a44080a608002604001732100052080030880c90840c90810c91100051080030480c90420c90440c9090005088002848014844014842015e40ccccce16665c010484e42294ca19f18921d696d9d06d188561f11a5255884e60082800244800a44400a44200a44080a532100050900c90880c90840c90810c91100050500c90480c90420c90440c9090004850014848014844014842015e501111dddd40508c851e40999e02d8e256b165a0c8d2a556920ea0d58569d85050005048003044000884014881014c10004c08002c040010642000a41000640800210818e10218e22000a21000620800208818e08418e12000a11000610800108802908402bc8199999bbbd3a0009109b84d89b413db42d24d2cc33a62314ac24ad40b422a9cc01050005048002888014884014881014a642000a41000611018e10818e10218e22000a21000609018e08818e08418e12000a11000509002908802908402bc888888221201329bc8a00bd404d52bc4b19341aa3d91cb3ab289c1c22a4bb08420322521082aa240012220009949420009410005210011204011202011220009210005ca608002604001229084045a000108a42100a8280028240013294240014220009149290800290400188400488200488100488080488800288400182466666668c2444404682640cf632eb61512ac2935028cb0ca952f7530eeb56c990b510441002440802440402195210004250880888c14811aa18cb4283e05b91d2434d121abb43d0aadc89b53a424b543d020222206acc48312e0820b0b464d0ec654ae92ea83122f690464cf2dc021bbd40020d60bd0138b4a159ab210b1c3aa91b3c4a1ab4c29ac491b8110200910100845484001482000915410005408002440cccccce0004884ec205d651a56589e10a1651d99d16068ea5e919691895e01111110263342196a001085754386986593474567187997854324756e08048885804d150ca1db30029c4e518a1a6d5cd2149e68a16dcda52159c8880804129484001482000915707877433330312217352a4b00c9c481296867941ab16894569b57354a96857e1405546100498cc9629f2c025c62548d248d19e99d1612d94b21590de1c8101111286014964518b209503727c4853943627565a73427a883a3a86274125210005208002452a08002a0400122044444400642224112d556e9092c2b0eca6f1286e8b34caf64d568ca70aec1999180992229803d433ccb5093a289242b3b21c153c92c0acb2b53606664660264894600ed0af32d50a48e24912caac28f0566b032d4a54dc0808891100b19a18923510052b2ca43d43ac9b25bb143c2ca4c3a9492b9020222244402a6c6a25054e0088eac693112e8ca6c68eb1330f36c4f504e801999ad30803c5139d0118a4ba2b58ba142ca310b214c0a8e31aca9c2b3a1500008e0002f410004c1002ec0802f210005110009104009102009101009110004a1002ea0802ea0102ea0202fe488888880d44548dc211a402916285da1a85650d9e09e568a6991c525d9d0a8000468000aa08002a0400160400a90800290400188400488100488080488800288400148400a48080a48100af2066666660024426e08d2c30b4b2c48f0508f2cb6ea248c71514ae9294b0ec42400122201b22200521080521a8000470005aa0800260805a60405a90800288800488200488100488080488800248404050405a50105a42103cf2066666a6008242612ec4c8f0e56a308d30c824b4772a90b52b9247430acec210808894842015050005048002652848002844001229251100051080024524a42000a41000488211a22011c080bb32a403e3cc515a349a9d5a31458ca9b90d1a2ae411b49453f0c28ac28602a5004d374f060336c4a8950ace4ec9266e8b4b8e6d44708e4199999b2902a09389d400484325bc10a8ca53b12c30a39a323514bc9343a0c824c824a046ee06d318f120970ea62276a94c54c26a8b4c298cb4a902e808888931a828a13a0cc8038411d34c232e42119a43934ad8b1d411b344ba08404444cccd11081914a544d20029e1da68969895e60ded05a305c92a0e55c8df8387155501864042a59ac30b87694297183266375962378124535676c108088889999a22102a319309a4004bc3acdd352bb4c12b4db940e21251ccd3c1c0074ec32a802ec81055735861302e6a4af0684c8c6a5124ce248a6ac8dc22022224434453550692151245900a7936a718347c895a61897368b23874871348000a049854211d8d0e270011c9e8594da7114486e19c956c84d646899b8494840014820009101111103333021846513074738987a465a5287464256897691a52a53993a780e1c51140499024a92630c2e0d589d9e4c9619d215458dc4914d5d1b00111122201452354127006784756939863475358694a18369278a826e20984985404d1010e255c29c8e995e1a710c946e09cd96e09b189e55b8a08002608017604017908002488017484017480817481017888002508017504017500817501017d222222806a440a321094ec6aec4904c7490e6ce32f12a312ac9684ecdc504001502000b02005484001482000a82005280405280805444001442000a4200524040524080569333333904122013698b7504752186268197551472683a889567a46597011100290840288d0400130402d30202d48400124402d24202d24082d210815c4400124202028202d28082d21081e42400122201b7933333370042211307658955482716286947579a344386a6a457a91267010840444a484201505000445250900042524948400144400244200244100244080244040244400139404444433333015221435802047961672859c5a79688ba34b896aa765393a787e22100122080122040122020110b00ab40a08213419b4c55e005b892cb9b4d39092b3ca3928abe11d218aba110400910200910100864111110ccce6009444850e0120165a59e962c95865eacd2e1d1a9d4e1cdae9e8881004880804229809958444a0114860d861c31829ca4e95da4d31d491644ded96e46290ca1e005111220154433412b0280665a13798896547352778578692972636c2202010480498911121a2009a2b28123d103e44c3ad1b1a0db2cd4c13b4e1c5310dc233e06110422226666410a6929026e02c16f2ceb4854a492ecb4e42d164a54cb3922fc4220314480024420024410024408024404022480312440312420312404312408315902212077015246527098834b9a5146837329635b42697c31a657483a672242000a22001220801220401220201222000942005d41005d40205d40405e89aaaab202220129890aa1844d04b9438b59c38b1d4d24532c3da4bb35b8a3c121000511000910800910200910100911000491001490801490101490201544e22190808804d085608c22942a6dd90e54655d0d9ead91da5b249d2d589d882405989000488400488200488100488080448405349005348805348105348085344405344801744800a42100af20444240ee02c6e8a4e07312b354a28d0764e8c6d6e4d05882cb489146ae848400144400244100244080244040244400124202028202d28082d21081e42400122201b22200521080571660666587a3401623126a87c7900a94523783294a57a834b526189545b3487a1420008c201752040112020110a60800212a0841750840448a42100a828002229288800284805d84085d84405d84205d84800262948082ec8042e915210004240cccccc888898010484c821d5e520715d225ad2195e68ed95aa4d65a91d6458a002221204440165355249070b748961873583497a83626a9281a2343748a7404444410910094dcd4520282dd2249d960c9651daa99e45b0c56590da129d81011122222015345412a283006859768ab97456836934776a95a8742372762102176110176108174c892a98808891111482a1c2228c9030163cbc2531d29b1454bb33d1cd34389db8c41090102e90202f1100049010c10810ba84209b0840bae4444445010d14d4095d918529424321e49a1e8cd62d924b06adcc48e9521da4df842104748106188800248106048080a48100a6222222280868a6a04b086c28ea12172f3058ce6654ca914ce339024b48d0d6e6fc48082ec1202ca4082ca4042cc2802ec2042ea40829a40429a22029a2400ba2400521080561202212033339016474523803a798b9518674674a3ab56265b291a253497857a2084175084044885d09222223333093d389199992a84bac29823381a2dc9540e538c5e144db8cd2e58b39a162344d10420ba84202245242100a1222222c4eaeccacc84444466660e70ac82ec405460157308b912374a385137509726a88f72d2848082ec8042ea4082fa4042fc2402ec2042ec2202ea1082922802f22800ba2800521080561205427632065473119a2807c0a68793894536b572394515c1284b31270240417640217520416520216614017610217520414d20214d11014d12005d12002908402b08222219c19c0130a890a1d824834432bd1ccad2bb4a14d23d3ab1b98c2ba0a10004a080026080ac9010088530400130200091484202225210805414001412000994a22000a21000611016108415e10816212000a110005ca52010b02548400148200091033333344465400122134017a97788c68925765b28495496a1bb3569ab32985680044444189808e95145a02431da249e0d509d4da68ec51a905ccd8525d61d0055555444440023121540976a243b613987a382176976a31885b764784b9780444441091009955d45252c31c225a0d69c8e9dad289da24d8e460c6610dd842105784205822a2200084a480817122222280868c6c04ad06a294c12188f24f0b466b74ce8f192d44a265630ce92f838000bd0400130400bb0200ba17530321122197b0605c8583264736481754958648975649a46640c4017240216d20205d42005d0d14b8cc0495a0a1dd0010bb2cab1a38c23ab1ab13c1ab1341be228b60c4ccc846eee4442466660c316eace04746b41318a835429172b0b722992e42849370f14210815c4400142402c21082ba1081e42400122201b2220052108054952010b024404444110d28c099dcd4524195e22a94a258cd2a5960ad065b054cac661e91f0a80058c08002a08058a0205870005aa0800260805a60405a8200068244320c8f02e68b06ed26e50ca94ad22d2a64ab0492c021080889065a43333399991485884657742220a7912803980732675c1b45c1b786ab4561cba6c2135492bc9c10840444a484201505000445230528345263233134244452081aa67863404c0c751ba7962b97134b596298cb1193a965790108415e108160893b891c42911109982bd42323c104981852a30cdce0d5b2391ad9b8b408ca313f02cc426ee2222266640cb26e88ce21061412b4570950492b6b304eca306452e870024042cc2802c42202c21082ba40429a22029a2400ba2400521080549371230151333087265448a306097c19b5432ac235972a1589716a92b4167610840ae22000a12016108415d0840f21200091100d911002908402a49bc41080889999841ab0ca40982013dcab93255232b94d29ac3d4b4915320bd0a100049100089020089010089100045100a29010a050809f053040010950420a2842022d00008654240014140284120282108054140012951040a11010a31010a06548400144400244200244100244080244040244400139033333364ccc80052213c068a47971b571648a4152869b253839a556417297868022100122080122040122020110901090199c80b222a91b81ad43c4b523c2c4d1950b23b5c150c931a5b9cbb08024c8444454d5409cd1900555e861e26092e98e9a152692dcda70e0ae587185f8099435500987371950425162c245316b13624587961a63426938a56c20901410840288a4210541200128a4444466666ccc80a98e220466d0d52f30a2e956d4654e9911563284f6cb930d1424042989c80004a80051a04051a02051a80004680053610053608053884004882004881004880804881051880851481053f200086244320b08ee6550ca70c328c2b0eb268c8f2ca6c42ac0410828a108089150900050500a10480a0842015050004a48cc4c26da88888491110500c49a54c09d11e26e19e96e1d58658ee9eb225452a2d6a6da3882405042100a2213462e4c2222304d06813064e8a0e319092d44b6792c244a768d6f8b4a8ec76b4d08410828a10808914a0c01420a01420901410840290a8820508808518808503294480024440024420024410024408024404023140444567660123321465703099875a62892ab54c8947b4857a6285183767622200122100122080122040122020114c29c310329a108cd43805b8324a9a2bc134a1b939a8ad9209d092351108009104009102009101008851110cccc8145d84850c818c242a545da2d0da2891d22496268a15d8dc025625312221205673144a92700c075ba67318936a384691b82468a1493276108414a0a0142090141084029091b891a31111099998338a42abc148186035d3952448a4b8d3542bcdaa40d1924010480a0842014449198c02964888891110dc1ac56dc580a51289e84d6e62a0959e4e62c4e30d5ce05d22049120009110005108000ca4a10004a08002a0400090400890100891000490800290400105304001302000b01000194d0000825414001412000c11000194a12000a110006108000ca4a42000a41000640800220801220401220201222000a2100062080024aa08002a04001a0200032044a44444820064240c96e352b8d5306e8b30a2c6f0f72628e74cb126a96950d001011111038c5211c880815a4343d229abb241c9b2c48a29b493b2d4a9b3a11020091010084548400148200091541000540800245111111101a0b893ac5045480209abb42cb3a451b44aa0a4b39321518b2ba02222204a8670248a0e00b0d2e68d46b12e8ce72b122f4c42d2ec90d80808881a92120b4b84084c29b924335c2ba1532b8a9c0bbd31924b360202224a0268468312d9600ee54e6ad0a76ec48ac47294b0cd0f3048ae044040209521000520800320400065504001502000d0100019034333332001321309218a64b598a756b867a9547c45286675981a4a56427804044440984d48526c1e4221a9d20d5e560d91160da5d9e9058c951db8101111286014725418a354005728b736996327456798a239c23693b689741290800290400190200032a82000a810006808000c981989980092321d2824c343cb5ba94c09439ad2d5b3923e094b2942c9d3b020222042c66835300ca130c86f34af6470a8a508e6cb430e4a8ec8d808088943009baa28c5c01e04b92533accb2b91a3149aa43a4131a3513390202222646602b4e8a27080d60512ad0f64472ea8cd2f4508f4850b2766cec248204a12a42000a41000621001220401220201222000a210005caa08002a0400122404424410062ce854814f0b332f87142a26ad650d162ea8d8a24648b68cef00808881389a10cc50281c33aa1c34cbb2a1c230bab2bd0d4b1924ab6121000461008d102009101008864a6409548184cda560b11ee8610dc5a9da84e12dd5214225d19404d15c89080029040013040433020424220222084802768ac2900d54af12af0654472e8cae4cb0733864c64f690e824040509a8000468000aa08002a04001a0200060200a90800290400190200088200488100488800288400188200048200af2222222204ae682d30074c0a0a94e6d1350ae686e52914e494b2c4910d2e822100509490409d09000508800265290800290400188400488100488080488800288400172a82000a810004881999999cb802090982cb43c94230d92cbac50a1315b20bad1bb2a55d3ac33d020222204a8684352c01230aae7492cd70ea72906e30e6d4eb0648ecdc484001144011c40802440402211611216a303254541b0694870ba3982677231546a85217c21887995a6774242000a410004c100ca2020110cdcce4012e2903098a4aa15c39b93558e43d33cc2d9c538b228231a809aa3c1210005110009102009101009110004504044510044508045044044441dc808d1d945d412e5aa2098d2548e561d261b06b1cc4c6d2e159d850500050480030440006528480028440018420003292888002884001882000329290800290400190200032a82000a810006808000c92111110802109900ad325ad4dbc2b4c2b39dc3b4a51bb41c8d1a2dd40b3b00442440286b0a52048cf7122e6ad82c6f0468ead50d1287484e6cb2dc30a130a100a9b81b4e53c280cdaa1325c31b914322d1d394a2c35194239022222266660652e0c26a24094f284ad124c8f0ab0f284d0d4f2a82870ceec088889199810b20209bac81b4291d4bd13c5a2ac24b3d3d4322cd8ab1c3a084044448889110c15048d84920025e1d668da95da60d5a6dea123084e9269c99f80111333014532561340067897564298624754589726a17382897386c11011111221a229aa8309528922c8043c34e3899a45cbad3b0c1cb0bd1cc449ba2c10022224444030d2ea8244006f0a86d352c6e90a68b30ecd1346a91456e01833230888899999021b63ab09c805bcadc6155123c2ca41354ac562cb91508dc4109208128493bb2144311109199839a402bc15299850dca32ca8a355b4bc28a649c08d925b0c42121000520800260808660408484e189218800d505e42d4d32a1f25509a9e08d4a69d05965a0448ec49b8a08002a04001a0200060200a90800290400190200050200a50080a88800288400188200048200a48080ae204245002c48e65080b50ed2950a78346ac5672c8eaac2e69136ca52dc221005091444440a8611111222227760a7589540172270a6c85398a35b9665b9783b13423469368b90128280028240012292848002844001229252100052080031080091040091020091010091100051080030511111108888805cc850ad429da4020e9a5d5ea0d5a5a25cd68eae116305a609f8882004881004880804324f108466440cb06230641360f814ce2a932ace835290aea9064ca4946e4ec440802440402115210005208002451d11900ccc0850c850e54021e94a5e9862c59d625a14525cd922dead8d5d89871b4006143230c69a5a95b871623472835158142467627125436a22020104a521000520800245211190088804d084d0a5402229ecde19669d8d661a5690ed49ed186dc99d89871440065433204a758b95c813927a72861369178617426125436a044444888011e8d500ae085a61e24d15a5d9610cd15a61dc8469498db8208851111222220526a4481270130b79654a73a376b49598a6346981b387c387e1241026892477324882221244403678557820a490a0a6195bc9135a6bc9621687191463b714842420008c20130c1012cc101090819b5280a190a11db013843d23ab4c0caba132c1cd421b2cc2b4ab5092081284a90800290400188400488100488080488800288400172888888666660428642874172e0c112ca2f4e2ad530d0e2b53308b164aec6f04840011840234408024404022115110220241834312970680654781938953467a6475a51769a25736c242000a410004c1010cc081090bb1c3b19095a282a44b8e58e0b2528399d4228314a81b243381b931b7121000520800310800910400910200911000510800290801490401490101544808895ddd80490c4c9d5c24221314e1aa6d258d62a58d1d626898689915d844400a12924101e42400111000985222233333666405462110236763b7c9751a48849a71bba483ab9274915a8c9882240012208012204012202010a400d8a200d8a200d0a200ce0a022401039a1089a4c1b032c92bc98b55892bd2a3294c235c3c5093612100051100091020091010091100045100765080685080670440444808815048cd04a1d8262961e90d9d650da11658ac5db1e58c9dc044200a1226aa8aa014902222266646e8e10572eca03466c2e1512d64896a4f3504c93572a24b538e8d2828400128200098201d240402214c10004c080024525050005048002452509000508800245251100051080024524a42000a410004881b19999111110009909900cba4353e432ca55baa30c52a33c4acc39cdd42529400222220c4c0470caa2d4e812e1124b0e68476c8b2982cf4e682634914d2e822222182aa8190a90a2b0385cd343d3094b8c934514c53b09aa5421c22bbb02222220848804ac8aa2921618e71250ed464f4692d50ec6b2c630e26d0e8f001113199998010a089181ba42d4dcb2ba443aa4b534212b8bcb42d412b1bb09000498a21a31b00baa1282332dd3dc4b8c1951c16234e452154b9a94b8d1343e04042482802b286ac48f21610f166aed22b0486cd48472d0a4474ec8dc02ba111004c0d0b41010aab1e3a431ada1ab8b4b2394b9a45391a1361210005208003088092901091084090a440444441091009591d45240ef1e228a18d5c969d0da69d5acd8c66a0da611e840012542222284880c7166a0288b52e312ec70a450b8f294cf646ac514e6e3925000342a1111004c0d0e41010b33bd4a9da35aa339c4a1ba8d1bc2a11a1380c2cc826eee2222266460c50eaace0368746130a4975452b09736e2919246472950f310248083d12a22000a2100048a422222280868a6a04ae68c294a12170f2514e6c6ad70934c507378e25830ed34fc380023d04001502000b02023a1511120214748319560030a6978a537a2563448679a5a1612345668028508888015898da8815205dd6e05d0c60dd15925cd46248660ce49b890800230804630404530404442404241020286a6a850c11356f28a6cf432e8a4cf65078c4ce474aecdc484001482000982021981021212311722220147854812003569654893a7ab347657a184399a296267270120202848049d0888889111131b041b0a280912a34dbcc59bd29b2bd24d3c5a9a4533da4de5144088801425244403d82203c84800232a0881062200088a111111404345350275466148506097992a786337ba48552c34ac8312b18395a7e044444088808d18d0c494181e1d66dd1a1e2518d4a8565a1684652295c031004030803f30803e28202b42022228ae0046c9463208f505172a64c842d2aad02f8f2a304ac6ae8dc18801b18401b18201b18101594801b14401a144019b9101102220736234312a06485857936484b195972a168591791958426e2420008c200ecc100ecc200ae220008a200eca100d0a100ce0880888111009a12a189504bc33aa41bb4bc4a1ab1ac495b3b2d4b1243808840142405551540292044444ccc8dd1c248ea1941c4d4c5eeb2618910add5a225892af10499e5aae25009a54222227757148a884333336656097a213027803669b4ac51a89b5145716b4cb58ca1c34c2689e125050004252460a3068a2c62664682848a20d2e8e50c7209016eb951722356870b6b591396845534cea5200aa909bbb088889999032cba422b88518184b21455d614dc228935b91c22949bdc1032c4012c22222666640c648f0b4026e620f36a48f0ca931448b537483152590a90424040509144127751111122205942363471702b0095836abac398b6849735a2646878617e11200284802294a391111231aa3403b0d0988394dc8512450e1ab4295b45aa42b619a42b9d4c308880142401158a915c8888914d91601cc606c41c8f28209262b0d55e4629209a592e8da5a96e62844200a13354b52ecb2a720ea620ca65020ec8951258e458c06296aa34d720758ed6e22940772914284001282000a8100018100ea14c10004c08002c04000652828002824001822000329444001442000c4100042101cc2041cc24001422000c2100041520107225484001482000c810001902222223333340021312309757a681c691548b564879a48695749786358b25a980044444149408d25d05616c31c224dda290929cd96898d21da44e8c55a15d0111111042440265a451490b0c738928356726a4783a87639565378a9381b7821020e44b0b3309bbb8888899983429ba33e0901d804a529465425a94c29524dd4b8912429d4309444001442000c41000191362661011113233304365b561930708c7984a5722ab6938a75928b84a57294b1884242000a410004c100e141005d088888999981229cb2898033c24bc14a5341323caa2cd343bd598940ab80e0006f810005808003804000c0406ee00015410005408003404000c04015210005208003204000a04015c40018c8c865c0c4a22a1d25945196269d965e85150589cd158044200a12ac6ccce0aaaeee8553086660a8d022cb4e120677485183325037591234496f66c496e58f2028280028240018220003288888666676b7642d1104caee212d4b7087700e00c258f14a52f56352ac3852c34a584682872c221005094392037238268392634207698515a7804403b85c64965ab1227b9a51ca48b6c11ba86128280028240012289551402d24888488ccc4e1204255edcd409a8ca01ee45e9912a15ac64592eb06d499a12b0e501945009451111122222032b6836a012a21079c86745476895a5b74689895743547841110028480529bd299919c2924a9034094a0839c4c04dd3128a3a8da53cbb561909c2a3db5d430884014240252899d1c88889918e1201e5586041cacd820a4ec56911e9606e94526ce498e2958e2850800250400148400448080448800248400128201f28201d8298200098100048a680004129424001422000c12018c11018c14001412000b14a2020c44a9080029040018840048820048810048808048880028840018246666664444440826a264ef60212c172d0b4f4c8af1328a30ec9134714cb0d65004410024408024404021918382111139023759481b9c00807345b968a62735476a315467a64a2a5147824020c62020108a908002904001222022220848802ac64a292096d8f12f064ac4b4f06950ec724c6af3074490f0043b9998044a0b53981910a2c4a8bb10b24294ab418cbaa339521ab608520a044445091018914d60412e7201e5d8c968a6a11ce99d4ca5969e0f069c5f80111333300718627130364845895462aa24875667295849a51235136e20880c44a84800212984d9904dddc44444ccc818929559c05e4e542630aad28ad52632284a292e4a1d2ce1e289080023080333040333020334220220848026b44ca29209678f0ac4e724d4a90f0f249306ca6d0f0cdc44800244100244080244040214801b44041a94401a144019c11011102220534674312a0488365976a8b8b17225791693b179c9524670128480028440012292892aa9893bb8888891102b43d22be0c010584a51b5c55a3449c31dd24c90b219cba145121000520800260806510100884404444088804d1c9144a825cda1a24dd69d9520e4d6291dada4a51499c890800290400130402f304021424622e444402c90a8a24006acf0c9126f556690caf4308733452d52e4e04840014440024408024404024440011410111440111420114144044450550637132145897a05282613977613928a9b74b813c469285722210005210029202028ce40002540018e04001602000d02018d40002340005504001502000b02005484001482000c4200244080244400179000521321970678564453126734128568269143947a538396021554d1111232204d9ddc4dae8c888815f1049521c1c09aea71c6d8f262ab05ae4e56e984a0e690a7849424001414018c12018c11018c1400129243a8243552222123444140a19576a52084c0073ba6914b173689957386b983142897568e20900c60880c48805212b3111112aa9a38344b89883128a953d42589cb3c594be4245d499a4249bac210440622589dc402a559958488884cc1ed164d1c1a08ad8eb22514668516e2a055ee8e30c50e4a28347570095933234442495680724a2117038a4b3a968c1355961ab8658c97462b98c6518c1420009410005408001208011220009210005208000a080420a608002604001602000329a000104a84800284400184200082201082800282400182200072a2020644a90800290400190200088200488100488080488800288400188200092a82000a810006808000c901109104018b3c15a053c2ccd2ce0b3a09ab3a123540acbd9aa0b1a5315bc00662602e6c8870124ea1134e28ca424ae926b52d049664ca4b4d12d84408024404021120222053593a02487a12590413c78967c43135b8619a16b7438a7654656587a04d899844444c8ccc1219695840eeb0c1e6115ec8a5daa0e9e6096e115e4a9306608509000508800245440418096136661377711111333062875567c19030b094a25c8a85b2948245ab9a941223447888242000a410004c100bcc100850888889999812b1ba309802443cbc932a44123cab2b4d243ad598928cb81210005110009102009101009110004504044510044508045055040010902221000132685620a83574995763481b4a65271b84967b334549a6c1c10119484c8625d800dd308d586c98d68d45d5049da61625805090005088003084001044021050005048003044000e48c4cc246ac84888945551424d6918c095d5e26f229845cace12a611edaf11a05d0f1aae3825550a8622222333337760845a1715029337a891b46861b4a964ba197b2453469956881284800284400182401082201082800282400162a202064489aaa89c430888889999812d43a2c0c818583d13b4da5b13d24b54a3c5cd42b11a2434506aa271226626410ad2488b2740160f0f4c42950482ec2cf2a64d6ea24a6ef0411008096135613535662111113507ba8424786091c003ac85625b4a3269716bab4839422c8860919580296088889110d1d5c21af04c580ad11c9ea246cd565e858e284d66da48d5a5ea30 []
private def s5 : State := ⟨[1154,1089,960,63],(readVec13 [0x6043011440a105042811404a0149024412109044812405140890444221110286042821210888423101840c106042901440a10504,0xb005402841410a045012441210904481240520189044422111048814406141090844421210306082841220890427003401840c10,0x7003401900c406103041810c046013005801]),(selectMasks 0x3fec61fffbf9fc6d0dc0 initialPairs)⟩
private def t5 := readTree 456 0x10034610004608002452108060949100049080028880188840188810188900048880028480328440328420328500048480038528080628040c914a10004a080024530400130200091509000508800284801484401484201505000504800288801488401488101545c0002a82000a81000581002a42000a41000541002940802940202940402a22000a21000521002920202920402bc8808888888881321895c02b53cac5a4b29b993d43249c3a2d53a44e34b9a29cd4010880028480148440148420150500050480028880148840148810152682000a81000581002a42000a41000541002940802940202940402a22000a21000521002920202920402a12000bc99989999980922b1b8404c52091ab54a2c3c93358a13a954b3ac93c5bc22bc0842015050004890014888014884014881014c642000942002941002940802940202940402a22000922002921002920202920402a1200090a002909002908802bcb3333433181100a298b14903e25a80abc24d4233a9cd5cc1e4a13db9c11d293bf091100291080291020298200090a81005280405280805444001244005242005240405240805424001214005212005211005210805414001224005795210004248cc0ccccc8888105944ca181e46c2ad521a5e91d46190e96671ca21e8955a61e0061002c60802c226660666608c42426b4052d0e10292cea915268eb514eca52cae36af02e42220052210052204051950200a50080a50100a49000a48800a48400a48080a48100a43000a42800a42400a42200a42100a45000a44800af2aa0aaaa888460c6e224a8414f30136d2e6306b1490d26ae7484c924235084f4260800260400123110005108002908014901014902015090005088002848014844014842015050005048002888014884014881015e5480806095210005208002455040015020009122222222200345112b609a5971068349a7537a8464987615845697a6483787a040444440dd90886a429426190e165e9acde09105d655da09e1094d85c0333033336205741213a5097890a61948a2268a4714b2635b624789a646176282000a810005810028c9998199982290909d384ac300b243d092db414b9522b3c3c4ab4c1a3d391110004910014908014901014902015090004850014848014844014842015050004890014888014884014881015e41989958444a51640d492ad864021d21c8deda26b0dc95119e456728ac6168e46004220194210192292200091200311080311020311200094a4a0201825284001094c100042541080621080891484401484201505000465288800284800c84400c84200c84080c8480026288cccccccc488845044091584c80565e9a02d1e165a9a1e5150f22a6e9e21ed2565ac62810111114240265335149600b748a28973525a368497156684973a74971a761c000b98400b98200b94400b94200b94080b94020b94040b92400ba1100321080321020330909111103c189d1238849ca83429a0ca3158ad3414b422c5ab23d22b380e00015410004c10015210004a10014a04014a01014a0201511000491001490101490201584cccccccc1450884c160665812a1d04a55d8922a1e9e9a60a6dd992a1dc842100a12e00058c20058c10058a20058a10059202018a02058a010590a00190880190840190810188a0058890014844015e40ccccccc0108484c19e165610a9d1856629d90e629ac95d5c51a8589dc882100c42101122908802908402a0a0008c9a2220a55b11110919989aaa80092cba01192d3d44b5be5b44b8d32455c5d318a9a34e2b4490c20058c10058a20058a10059202018a02058a010590a00190880190840190810188a0058890014844014842015e4cccccc01084984c1e561ca5d18550ca2514dd9a151d6851a86095a882100c4210112292110052108051134555150b63233134241482609137b8503ac40877b9a7612243c56285a9cb46165a4a268b9220a00b54400b54200b64040314040b54020b61200321100321080321020311400b514002908802908402b8819999802a391089d0434bc349a512ba49a29b53d0a33210c12cc0b60a20058a10059202018a02058a010590a00190880190840190810188a0058890014844014842015a598199960d009944c85aa101e024c5e5216a5124558ad4de5ce9169cc5c8504201884202245242200a42100a2208aaa2a166c444248682906c1224e6ca10488516f6f2742c74a84caf753578832b15590cf24414016c80806280816a80416c24006422006421006420406228016a2800521100521080561111111043039254251470870863b194a68513a527986b2697482546a7024040314040b14020b21400321100321080321020311400b112002908802908402ac82aaaaad1a1a00130990a83d2b4151cc3123d9ba4c38cb3c2420cd38ca1bb1042018842022448cccc059d9dd484889051120425e2aa14c1c891022c4e984dc91a4d5e46d4aa51956ea1a404844022842022c10004652110052108054140011903554550a4b1111133323646092368a5011537627a9728b44687ba5b945c8c37a2169b6489214020b12400b12200a10840a10880a11400b112002908802908402a4a2022249191a832b8908a5348448512c398cbe5921da2c2c51bb59b9c513b08440228420224401914cce66516220959dd14442920486c0e420de45a96dcb2898d6e990521f0cad95e26e405042018842022c1000465211005210805414001190344444095b1111133323656091365240714316a898a5b2756278bab8a477b38229876a5c9221400321100321080321020311400b112002908802908402a0880888911222201a2c3c28932002bcc9bad4324b15518cb35495c13b498dbc1042018842022440194c889a654da20d19dd504429a451ec0a4209c45a52de0e93096e854d632dcea2c92724044200c44080c2242444442cca222222666672b08eef4088aaa80d0f7344c02a66e0f295196b724b8b950519269519368cf5958249108051120009110004ca48800248400122925080025040012298200098100048a4a0a000a0900048a4a1080aa12000a110004ca51100051080024524a42000a4100048aa08002a0400122044a44444200846241432e98b6d2ed4271072b4ceecb128768c2a68b506cef40911111051a0dd12883239b03439ac8aa4b9c31acb94d42a4133ca40b8044024442a028e666531811408e2d4924ab36e86cecb24970b2c574acf0e8282aaaa9110120998a9320051bb54c18b5cc3db50c0d324b922a3abdd4c3b066666666ca40a8e242740d935120cf68430b124e82430e8d28b14d0f72c4f00088888999800a1350981c2a4ac24b13c5593ac32142a33cb539ab8cb993b09011111104a323018b2a890434bb3d44bd2c0a209d3c32162cd18a39d92dc24be02022226e028c448a32b0121506f64a8ce90c64ad470ed68e6e46ecadc01109198010b425118242c9b3ca28c558b9422ba8b1c51a8ab131bb60e00051410005408002c08051210005208002a08050a01050a0405124cccccccc1450884e140681da6a5e1098a19ea511e49861a921d9525e9c844402884202a22a2200084a40444444128c8c06c422240ad2ef1513702a8e8c7530a9516546ae876caf892f813cca8199030a1d249944e3b40d83b2d5d2b0ba238c2b29c0a80a9a3700442466004e30944608b26ccf28d0a362c490af06b314e68a2cae2d808088c4251d80a39d490c1584aa329d2313cb3a9c2b3953ab41e23b141ba0e00053410005408002c08053210005208002a08052a01052a04053110005108002888052881050884053c4848888815cc528920424dd81e95922596921cd4d9e50660a4aa2cd85c070000aa08002a0400160400a90800290400150400a50200a50080a88800288400148400a48080ad2424444408e63344902126ca0f4ad026c74af02a8c72f12f0cb0f564ae0242014a2200511490805088805509000465444001094900888888851b9813b2228813c2c549d2ca3419bc32d4b0dca34e3c14ba5d1abe02022226e06854ea832b400508716ceb2ed0a9256c42f2c2c2a46ed4dc22022223183290990a4c104384b0dba9c1ad4138b3aca2d9c3d3d498b8004442466004830944608d26ecd2a350f62e48acf06b31526aaecae2dc28201589011111083330234575410238697b8674a5931986a978394a6865125b697412100a11100a88880888c42ddbc81a315310c1d84ca29952b23cbb50c2d38d3a42a0abb144bc108800290803888401465c0007282000a81000581007242000a41000541007140807140207222000a21000511007110807110207212000bc8199999980231109843ad4bc4b50922baa3c09310ca33adb220c534a8b9094140014120009113333338ab666624111115555400672a53061956787c9a24a24879bb8974a294b182364ba589612100a51100288a33bbad491111221a3303b22c88b81203651c4d8acc1a8dd139cac5a499c32d5c1c209080388840144682000a81000581007242000a41000541007140807140207222000a21000511007110807110207212000a110007c9999998022b108983cac3b41520bacbc1231244bb2d14a1c5328935092828002128495515429044444488889919825a1e8d40588ad81ea25d0ed254daa2d61d23108ced65e0ee5090800250800a50400a50200a50080a88800248800a48400a48080a9220222444062ea488254a010d2ae7690cf528cb07242ad2e490c270edc244014a2400511247775092222244349605641c31702674aa091586b38a4b26978a89a343185b3918412100a51100288a48402844402a84800232a2200084a4022222206525407528eca2608ef50b24b6c90530cae91754784cc2490b2cf01110912a80bb1aa49900443bc348bd1a5093249932a32d44d9caa35044424ae024c6a8c84a100e711226ce962e4a86f2b2cb4f528712d02820158910111223330681573541239020576a5894867a1b148a42998a64a736e12100a11100a88930b3008911082bb249a1b013cb820d134c1dac135d14c1b8ad442a18b91210004a10038a08038a04038a01039110004890038888038884038881039090004910038908038884015c44044448880d9469144a980225d14e5a1dce152a4e1d84ad19ca25149c04c100042520133333094a7472611111545558409276b8305731756894bac264285ac7ac2b3bc18a2c369b4a9a12100a5110028883331329d119199b922c100338cb8b021cb9c550da4a9142b589c61ce2a3a542d8d4c40a04038a0103911000489003888803888403888103909000491003890803888401564002848cc4dc40916b1540d9e21e6290994604de5299259c66cd904ae8d9d8006b411169924858246577433330a2361570190837c36a5792b5b184a4b96b28152c7483cb9404444444ccce56a6d9622195c9d9689110126e8dc4d24225c018972e1d58a1eb29718a6c8c5072e88f2904c10004c08002452828002824001228051091028a5c9dcc44445899816dce61019c471aa28e2e7089d1a24e6d68a32d6468d1950e5088800288400148400a48080a4220c4cc2222848860d24694ac3080138f2750ae44ad2e8756ae4710ea347628f8242014a2200511000a29172111142348205396866074184781a3b296c25a7834b59149c3a234a5b784222000a21000511007110807110207212000a11000521007110802a480048d110928a9823a9933015acbac1cbd40b18e25312d233c8c4639dc214bd00122c882e2ec50305062667234c0af1274408e1186952b974c436a68f172d88cf15658eb65282494200084a6080021250888890444cb1030ca36caeee6666004c72f48570600f26c2af194ac34f13389635962a3896b275402bbb09992a92a8c5c8c5150a212034a3d2439ac80502410dd4e5b9189352bb5c61ce189a2dca042ee64444cacc7712630222888900ed4aad4e48c0020970734b9122c6af87157125224736852c0059a911131b32b9ba88888a1a242044ab0cb81530b8925c1cd629a655bb43d9d5494a62b6124c0016744444e6ee9068c23222a6aa9214eb6c2a052e3024b694d2786ed6a9127169512c498ec513022100a09488404e91000445250800212982000848aaaaaa4088c4441233b9235d21999980b2cc928bc183801b524e395e1354a4e55ad33e595c25e1c5009248519942e84444450d0920e018e5609d80651021ee88dd64e269299ed64e9089696ca1e2844202812014a2e6222224440a52c6c880e2504f150ac873274ec74f28b284ed50326f011ba02911111999b3202b3a5408b813518359449ca3d42c8b2529cdc48a4bc0bf04ccc6148444450906aa6130c2e2a2c050f00b4922f6684e86d6af470934a72b49044bb1d4b5a994b290b2988413a290a544a0380361dcd0ab559a8e1c64b1558db9a410884014240298889110d2160d9d424e1105c40923209e8e545ad468ca56f1a5a8e9d95eca0000b614424555517277782613233c0b6384a7045597383b2c619a2a4599126869a71a891835496191998de44cc4cd10511e96c884ae0194aa4dda70c10009c6d7262962dc7050a1d50e316caa626031002630802530802432c6c8c6ee2662666a2ab14964424140c852eb0ce072aa0519568335692a3047482f913576514f30249100049080024525080025040012298200098100048a4a0a000a0900048a509000508800244c48cccc6210444444888880d6a630e005889c1e91ed966e9a55d116de2596099526d29a3841244417711111222204358973470162250936ab85ab953688a9125366878a76982144954c5dcc444448888149a1f115ec640802590ea2e926d8e0e2925d988e28e9861056066675577247a9483330541328165b7a0073a98124b94281ba39b672c643c819b2881244081c848002844001329444001442000914888088895515d1c19ead0c4965c402a261b104d1ce8566984e6e20e4996cd1e84444449530517631214908b890652318752a67383782a9642769326c0044454d4020a5e108541058e6e5d890e08dd159d9260c968d55c5a850402312222224446660c6b046a8248700010ad2f492d48b0ef3430ed62f2a48e038000e504001502000b0200e484001482000a8200e28040e410444440012431214906758856892373572a96a2317653a798356612100711020708a888002130c10f0226c4cc0e84c72a902ac801744f2a76e2648ad92a25571334642e8188011184010984010197045040423516321789081a42a3756b62753b56796725c631621c0002a82000a81000581002a42000a41000541002940202a22000a21000521002920202b0a02222029908990a2cc03b43b511c49ac34bd4930bd44d9d3a1330aaaaa888cd026ceee6e444575020872c4e0a8cf64163950734712379143738c24a6b9299432843b332226440943ba939999dca88310c1a4b2401bd1858ae494495a8e52bdd20db95655ca2ca02cf64822288884ccac516a46666b00326f952e208cc6070a57935714b2e4b968d30b4f04874d30004a511113a3b9c241b0888aa2a9e3054a8d928163c438ac9d35a6243ca9b5325ce1de4189363cd0a1000461003e60803c65091109dc4884888ccce246e28542d411aa5da11cca40c2a06e9966561872c71cc96cd96eea15e6850800250400130401d32982000981000489ac431999aaaa894db0bbb122220045293e241ca8203a4db5609590b54e30c5bd4d388c9961cb08ccc2e1555545ddd88885110214c9d2c4c1491c92e25ab0629a46f2ae58e5d9a9071e20035235252223568356a0481a921410728b9a3691c755a672936ab87983746b7c124400124200091494200094100048a6080026040012292848002844001824019822019828002824001628248888310a222222444440874f0c9002a4520f4f36a6d74d26eaa76ed12d66a46d73151c41100c89000a392732222253458307ab6611078251528a49b1633b46895c54a29785443969b861424001422000914c24cca2eea2222244440d7306e8ce0344561308758b526a970a95726f8e308e70b0838000e504001502000b0200e484001482000a8200e28100e41183331035842643b1a845726097a5902768a597624873902356412100704800448bb8888999844a913aa0398b218c2d4b124a412d3531b8db8b5492a3c099998555622050dddd0eea4488816189c81961e00ad0e6b068c6e5326f284d0559cd0b0dee4803a4374364612222139407856b625076259319ba86a8b531447189a39c28a419b82125090005050033048033044033050004a449110620444444888881928e0d5205c0801e9ace5d6e995e4cee12566a0991662a10824019822019222ccc1422223070480e64890aac032d0094f64a726f032696c4e54b12744b2f441100c89246360a322222434473096518a7160214407a98351b3b9576486285a4396a5788000248e08c8ccd49515c9c21d5a904420d654de5ad06889d2a44e9ae521cd05daea084c100042559986554a6450e2090ddc86e88415a9e25d9524201c2f04a90e88ec710a24f04e1a51b0eae50333065647716b5b164586459023941798307bb089641c9a7437ca52c38a251b2a818a8a0025288889d1cde120d844455154e2c2a55cb180a1c604564eb2d191dad4f2ad2718eca0e2594a6850800230801b30401a322accc2222aaaa695268eef644440860cb0f256c34a040e5493187727750990d347718286e496334242200b42100c2290a00084a84001244005a42005a40805a40405a4400122400622200622100622040622400121400ca21005a1100ca1080cf94844014842015050004890014888014884014881014c100050682000982002a42000942002940802940202940402a22000922002921002920202920402a1200090a002909002bc88888088888812b21895b53cac40193cb5249c22bb53c24e329ba2c51da39cbe08a0014890014888014884014881014a54400294200294080294020294040292400292200292100292020292040290c00290a002909002908802908402bc819999989b80aa1341b82c5c9525b0c22911cb3acbd43623c8d12b23cb43b088401684403284203264044444444989555491112eea5ccccd5eeed71b1002b1e0818d6d32d0c965e9a30660ea6d5a692321aa5de18cac84910802c4a4420144480022280444444450c888890d5550dd9d0e196292b1980269d9c420a959ca90d6326cd31e6d626f09ae5726e2f0ea2b850800244801544081548080b4298200084a4a0a00084a4948400142400ac2040ac2200ac2100ac4400141400ac1200ac1100ac2400151033333317006542213c068927515976487485261a93b6187493894517021020561100561080560c0056090056088055880888d100109b19208212bd45339ac242b8b1a8cba12acb34c21b4121000489003108102a88103108402b11000505002b04802b04402b240ccccc9c014c50484ec1611e4959e251d21a548e9891e255a45c9a88880028280158240158220154222222446666048e6d0aa2526006f290f4cb4eb128c826c82d2304ad2e024040bc4400141400aa4040521111112233302384597512034037987a5648697a45416a56786b12866e1120028480b32b388d091139a8040993ca3058a1413e21c4ac2b0d1d8ad3e154249aba3e104402c8880144411dc9de89090d188d60802145a605c0d29a3296c64c88515da925a28cdd16e6860844200a12804888ab4ed02222444092642f468b00a25746f370cf3470d72b0372d8b0c46f00004151aa92ab3333b893a20901c22bba081ab33aa44e0955dcd460da95c34cd451a0cc5088402825249000b48400b48080b3280cc4ccc484999049dd062904954018e2694c2da1da945d1724c9ea620a992d1ca66d5272de500012635525598196712644120a7459398035c9474b12368167b17c852b3c8a7b6a43b8a121002d20202c880093222a92ac0cb389319890249ab44d023a9cb9d90c340d158e5ab9245d55bb5b9d45088102a90101644a0889050596105690d9d04d8e80962ddd64a72029c10da9e6c6ae24ee9866a170ed0d863801111115433333222225476548a8a47b4555007169621033b257a548c79b47a6b898cab3b8195c69a8ca60044444550cdccc88889519d519ddad6d16802866260408ec8ee151e9a7115a62ada9f0df10ca9b272e90 []
private def s4 : State := ⟨[1089,960,63],(readVec13 [0x49024412109044812405140890444221110488143021410908444211880c206083021808a405102841410a044a02481220908482,0x900c482221108882440a2030a08484222109082840c1820a10488224109c00d006403081820c086023009440a105042811404a01,0xe006803201880c206083021808c02600b003600a805202841410a0450128052209084822409202]),(selectMasks 0x3fee61fffbf9fc7f0dc0 initialPairs)⟩
private def t4 := readTree 194 0x2308002304001302000301003281004288002284001282000281003241008248002244001242000241003e290a000909000508800108400d0a48820062542000941000540800140400d20401120201122000921000520800120400d104021102021120009110005108003ca608002604001602000601003429084045a00011900020cc42000c41000440801c20804420404424001422000c21000420801a20808a20408c14001412000c11000410801f9a80004a40008640011a08002a04001a02000a01003601011908002904001902000901003881004880804888002f20444444444400642168ec754328b350cae313668cef0922ac6ecb3158ca3072b70e910240808a40408c24001422000c21000420801a20808a20408c14001412000c11000410801a10808e9a08002a04001a02000a01003601011908002904001902000901003881004880804888002884001882000881003f2666666266444a20648d0d72f6552e02c8b48312d28b742e2f520710ad4e8010e9508221008a20808a20408c14001412000c11000211008a10808c1908002904001902000882004881004880804888002884001882000842008841008840808848002844001842000f288888888866666660042810f4ed2cb0a792e4b4374c2531516a24e24b30ec5957336d831c284001282000a81000241002240402244001242000a4100014081ea20404514c10004c08002c0400065440435220409c24001422000c21000411035220408c14001412000c11000211008a10808b40002695210005208003204001104009102009101009110005108003104001248cc0ccccc888888881044ca1d406698c2ed9e962692e61d6692195e1d46e591af0d719ea40881004880804236000d54800d58100058080034080d54020d4e00038d00039410005408002c08038c04039210005208002a0802de4000446811c95a65a0d1625cc8e1c50949ce151ac9951a90dd64c9db088086a44081384800284400184200082206a440811828002824001822000422011421011c2a4021a910205a22000a2100062080014a22220211111010888a8198a10ab9aa5955b1cc3b3cd65c44de3d3035423cbc4b0cc310c71410005408002c08038c04039210005208002a0802ca0403888102d252b0006aa4006ac08002c04001a0406aa0106a620422630e08b412084d306e6c42ea84b0d28728f0ad26b0af08ccc520035604001602000d0203550083529023103179860824568374325196924375168475578646579462302000b0100068101aa8041a90bc01889084b8245a31abc11a2b41392c8b3a5412b33ca2a9c4a3311010d48810270900050880030480d50440d48810230500050480028480228440228420238519181998888088a222221112813398a2b162aa52041cbd8bce5b544d43de335414c491bd8c4bcc1210005208002a0802d102009101008a5011110cccccc0844850e980d254261e56e99e28659495a61ead0d9e15169da1f8508002504001502000501003481004488002484001482000481003281010a2982000981000580800180400d0a848002844001842000841003821010828002824001822000821003421011680004b29484001482000c81000480801c40802440402444001442000c41000440801d11222222221111111106372105a94ba3208b5789a4a967845948375a834c59776543896bc90242000a410006408000c040ca2020114aa08002a04001a020003222022228806a4428f51720d1206b2d0e56d44ea8a878d2ef44a96c6d2310e2f83d554882a3151dbcc08b40a901bc21ac213b24bb291b422b82299011b81208003204001202006a0202686c0004290004302000b01000700800300400e804041c0004da0004e82000a81000680800280400d80404e42000bc800190d03918cb4aa44314ab8bad41a3324bc0aa8c32191da2933a361090005088003084001082007042021050005048003044001042006842023452888002884001882000881003429484001482000c81000480801a12222222344444410531241538a2b4c809567607ac987b983565a67b899786ab3042861504001502000d01000195555540021315025849a829684717683a299a1623464791837a956345720cc4c0491d14c18a0021a6091d6850d95dd4624999e0d08d5a654da8a40010c08002c04001c02000c01003a01010880816a08002a04001a02000a01003602016c200642209126ac494f0c52b2ae914d0ca6e82f24ac70c744a2e8cc484001482000c8100018081928100b295410005408003404000655555545000c48d4066916a191cc6261a5d086698a0ddce1aa51ee188915d8926a51054173a9c7891263254784b63527580423678964046530236c282000a81000680800280400d80404e42000a41000640800240400d40404e8aaaaaa99201b100ad148a583ca43138c0ba534bd1c349344ba0d1b2d3c25bc1090005088003084001044021042021050005048003044000844022842023452521000520800320400110400910200910100911000510800310400124cd0cccc880888804c84c9aa14182526e1d652a9d522da569d1a21925e95ee8c872e1890800290400124106588100488080453298ce40444027027852ae11608514a8c6e2d268eae694ad76d0934ce50b64f4484001482000c810001808194404022940444433333302512143a8036940a8597ba679b68516715a8956a1978b632947e242000a41000640800140804d40404d4a2222208088881b41120c82aa0540b53c594d4c13b2ab1d44bb9cdb291b0a53bf0a10004a08002a0400090400890100891000490800290400088401088101089000488800288400048203e482021e5304001302000b01000194d00008c8001045414001412000c1100019508106025484001482000c81000441002440802440402444001442000c41000421004420804420404424001422000c2100079424444444422222220c70420b6e93874a16ec91354692f1729186eb0d26a8ec5578eb1571c1999999a00190982b212cd0c5cd13a32c4d0baa3c310a4b3acc10dd4e2433bd1210005208003108009102009101009110005108002602047082011081011452221a21331b3010b0a34bd8405d601bac0a552b89c4c891abc652c9ac4d19453ac1088888604822481134d72ae12e6c30ab4c6f30ec2b0730b66cf48642ace4484001482000c81000441002440802444001442000c4100012081c141019514a82000a810006808000c81111111b801089021be3b4dc4a4530a9b50ac3a51b0aa3acdc21b42cd12a1be1636d420a885673030292ee6b2cf04c50ea72b4052c6e8cb00ca64064e00888888189118d44b4c00282ba513439c1322a313ac4b2ca55baa0a5bb91208003108009102009101009110005108003088011082011081011090005088002908038904038901039c72000131000229000c302000b0100068100c28040c2a00012900021a0007282000a81000581007180807242000bc800190c5020a9ca3394ab9c0b3a3409a918bb2a54b122c4bd5b12c360a0a000a090006088000ca84083012a12000a110006108000ca88083012a42000a41000640800220801220401220201222000a2100062080024a54100054080034040006488888884410c40861a829d9ed58e5e2a52e0d65e14c690d66e18cb16551da9f0a0103012a888840c64284a7536f67012e352eb0d430d2e26a0d128ce2a80286ae0199999980a1009b2402d3d1434ba2cb92b45c32b954a0b94ab5a1acd413a12100052080024820cb102009101008a40d1540888808c585482e315e0e25195d2685cd65c58e129d51a90e2589d05e890800290400190200030102f304021529504001502000d01000194b02000b010007008000c9001188844922b9d3cb4512b4529ba2bc8b24231b940dab24a1ab400264042e084a912a62f08c930c6ea70cae4926caecb126f2cc4088880b101a0c4ab84213b29abc311a11baa344b19422b09bc2c9351394600a8482136d06b0cae650255082ec6e832c4cea86f2ac2246d40088880a949a0c01c02cb2b94a45392b1a11b22c3bb44a11b3d23b36121000520800310800910200910100911000510800260204710106050205f45031a33008888190a930854be541ca143b25b394ad13aa44c1b4a2c25b4b8aa3e004424402a70e85204ae0d12ce6a9626ac846a294ced269112548d06dc484001482000c81000441002440802444001442000c4100012081c141019514a82000a810006808000caa92aa088128832883b5c663941a2c9cbc30a53121c3c21d4bb4a5d19cbbb0a154e12248654a6020ad12e284722c46aef6684cb0cf4890ec2d50d850354c0489a1952380833b64128a28b9a144dab1c1429893b2c3143b710880029080389040389010388682000a81000581007180807242000a41000621001220401220201222000a21000511007110807110207212000bc999999cb802108984ac3d2c3250c93ac93a5314320babdb11a1d34d3142bb09414001412000915081060252908002904001884004882004881004880804888002884001844008842008841008840808848002844001e2aaaaaaa444444802642a54d32110e00e75092c28c6f7170e86d26f7488b8c6d37490c484001444002441002440802440402444001124026c210044208044204045135555222220634115238080a95067493a17a614386b7924a725a85b7924187a242000a41000621001220401220201222000a210004c0408e1040221020228a02222399999812890a1b9848244b43b0d2c930cabc5ac50b3ac1ad43254b39bf12100052080031080091040091020091100051080026040464820705040654411110960a88050c4d0a42d60259e1cd89645b0e9d68a54ed99e4a2dd1a161df04808161304402d21000511000910400910200910100911000509001108401108201108101109000491002c90802c90402de50da1988808804c8558901cee2a426159d2aea550ddd0da1e56d05aa5716289f090800290400188400488100488080488800288400184400884100884080884800284400148401c48201c48081cf2880888c660666a0286248734d0a40f4e50b2d43370e4b50e4cb3786b3968d6f5104003 []
private def s3 : State := ⟨[960,63],(readVec13 [0x42221090826203081820c086023009480a205082821408a024a0248122090848224091808a04482221108883c20e087023809c02,0x820b801a00c806203081820c086023009802a205082821408a02500a48122090848224092028a04482221108882440a1810a0848,0xa805202881420a085022809402a00c882421208902480a4031208884422209102880c282121088842420a1030608284122089042,0xe006803201880c206083021808c02600b003600]),(selectMasks 0x3fee71fffbf9fc7f0fe0 initialPairs)⟩
private def t3 := readTree 25 0x1c10005c08003c04001c02007c0100ea511080191040391288002284001282000281003280807240808248002244001242000241003240807220809228002224001222000f288200650200c50100c85000484800284400084200644200c44100c610004608002604000602006502008501009e542000941000540800140400d20401120201122000921000520800120400c904018902019120009110005108003ca6080026040016020006010036008075299000198800248c20803420403424001422000c21000420801c20403c10404c14001412000c11000410801c10403a2080534000279a04001a02000a01003a0080760100a908002904001902000901003881004880804888002884001882000881003f390000948000d50000d44000d81000580800380400180200740200d40100d500009480011440012c80015410005e6440801c20803420403424001422000c21000420801c20403a10805414001412000c11000410801c10403a2080579a08002a04001a02000a01003a0080760100a908002904001902000901003881004880804888002884001882000f2b20001290001aa0001b02000b01000700800300400e80401a80201aa00012900022ccc08002c04001c02000c01003a01006a0080662ca00420c6eae887590252b36d02a9146b256f3450c29134c6e42a86ece4420801c10804c10404c14001412000c11000410801a2040522080549908002904001902000901003881004880804888002884001882000881003841006840806848002844001842000f2666066666444044444022656ad4e930a04719752c8f528b6cc9518eab30ec942cf97509318f2c003 []
private def s2 : State := ⟨[960,63],(readVec13 [0xa42520a903460a285122889442a20b881c20e087023809c02d206883421a08d02680b281920c886423209902c606283121888c42,0xc886423209902c80e283121888c42620b103860c286123089842c20d882c21608b02580ac03520a885422a09502a80d282921488,0x3009480a205082821408a024a0248122090848224091808a04482221108883c20e087023809c02e00e883421a08d02680b403920,0x6023009802a205082821408a02500a48122090848224092028a04482221108882440a1810a084842221090826203081820c08602,0xa00c882421208902480a4031208884422209102880c282121088842420a1030608284122089042820b801a00c806203081820c08,0xe006803201880c206083021808c02600b003600a805202881420a085022809402]),(selectMasks 0x3fee71fffbf9fc7f0fe0 initialPairs)⟩
private def t2 := readTree 37 0x648002644001642000641003640807620809628002624001622000621003620807b344200744100ec82014e10004e08002e04000e02006d02008d01008d10004d08002d04000d02006c8200cc8100de6a2000aa10006a08002a0400ea0201e90202292000a91000690800290400e90201e8820268a000a890006888003ce20801d40803540403614001612000e11000610801d10803510403584001582000d81000580801d4080254040279d08002d04001d02000d01003c81004c80804c88002c84001c82000c81003a41006a40806c48002c44001c42000f2801a288002284001282000281003241008248002244001242000241003221009228002224001222000221003e289000488800288400088200650200c85000484800284400084200644200c610004608002604000602006502009e60a000a09000608800208400d08404542000941000540800140400d20401122000921000520800120400c90401bcc84001482000c81000480801c40802444001442000c41000440801c20803424001422000c21000420801c10804f988c20008c10004c08000a08010a20008a10004a08000908020920008910004908002ca428002424001422000329222000a2100011828002824001822000422011508002504001502000482004481004488002484001482000442008441008448002f3210005208003204001104009102009110005108003104001084011082011090005088003084000884022882023e40048914ca295d5a68dd186258c51de2458d19d2248d0d9465e29a048400128401244100833102024882027090005088003048024882023050005048002848022844022a10004a08002908008902008910005e5dddc4ea800985d92a5e265ce16988550e45a18c611492094c54c9160d1d028201013090005088003084001044021050005048003044000844022a10004a08002a04000904008910004908002904001e508d9a08d60044c9832301d0250d5ed8899ee550d5a2a5d50a9ce25525a15e050800250400148400448100448800248400144400844100844800244400124400e24200ec26a8ee6ad0c4a8446a81230ce18d804ec068b1634a73650e9064f63094272a294d5851023080023040012840042880022840015290d110888895595dd9e255acd29a8d31cd1400661248a9d71ca8da26c4d3062ad94dc6625b16a1ef06acb2a867577622224444335b8b9a533a576001b947bc2344236a5278195a81b6576a91883ca91864b329a10d111ce294da5c88ad5554919a2220e8ce98006de516299608deea4b18eb190659f286246f271c489522a0 []
private def s1 : State := ⟨[960,63],(readVec13 [0xa285122889442a20b881c20e087023809c02d206883421a08d02680b281920c886423209902c606283121888c42620f803a01c80,0xc80e283121888c42620b103860c286123089842c20d882c21608b02580ac03520a885422a09502a80d282921488a42520a903460,0x2821408a024a0248122090848224091808a04482221108883c20e087023809c02e00e883421a08d02680b403920c886423209902,0x5082821408a02500a48122090848224092028a04482221108882440a1810a084842221090826203081820c086023009480a20508,0x902480a4031208884422209102880c282121088842420a1030608284122089042820b801a00c806203081820c086023009802a20,0xe006803201880c206083021808c02600b003600a805202881420a085022809402a00c882421208]),(selectMasks 0x3fee71fffbf9fc7f0fe0 initialPairs)⟩
private def t1 := readTree 273 0x3a0001390001b880024ca006ac2000ac10006c08002c0400ea04012a2000aa10006a08002a0400e90402292000a91000690800290400f8e84001682000e81000680801e40802644001642000e41000640801d20803624001622000e21000620801d40803794610004608002604000602006502008510004508002504000502006482010490004488002484000482007c542000941000540800140400d20401122000921000520800120400c90401912000911000510800110400ca0401bca82800282400182200082100342942080189908002904001902000901003881004880804888002884001882000881003841006840806848002844001842000f266666666444444440826573140c3601308f74b0f6cb38ed4b316cb230f4a8f42d098eb1842040309521000520800320400110400910100911000510800310400105504001502000d0100019333333000211307a984a039a72416552469876b8157449587a6865b32b64780ccccc08608d6402241925d05698595d26196105e52284c8d9d5e98db888080412c6ee86886cc0422ae8c154092070ea8d30a5234724a27152d66f70ec850eaf4290800290400190200090100388100488800288400188200088100392ca888886666666082486d60a1270152f02a5314e4370e4352ce4d314a34a4ed0ad0829bbb21a222aaa83090ba283d86281a414d3c4d091dc93418d34153c9d5ca11a4009484001482000c81000441002440402444001442000c41000421003420403424001422000c210006944044443303333051243a279860ba8729a167681bc96598127195627834bc65c738421020184a908002904001884004880804888002884001622e9490d150204a490336ce27276af2d54a850ed206cb4f0ea86c0648086af0440402091aa09932092875a94100745c543621b3624156873a8362471536681a701484001482000c81000441002444001442000c4100039505555404444061325497204a85863b217738a19269713a81268739a9c54387c05ddc199888824950dd88401d62a5160c64d506a22a4d45185ca90d89e19d84610004608002604000504008510004508002504000e5224001222000a2100019494200094100054080012080112040112200092100052080020a505000504800304400065284800284400184200032929080029040019020008820048810048808048880028840018820009288888888666666002480cf50acf2b8d1742574e530d51224ae24b0ed326a3053670844080244040211402444829628603155498c0840a729a5174a531762637a2856b719179683b927e22020104a02222111110888818a2a10cb1003c4dabc3551cabc3341d4abbd5c34ab591e21410808888822222444440a4e68252c200d12e791754b26f0cd0b526ef570d26a7742e30c21366461377411111333306852671c9320008524a9b9ba854249658a7ab315a729457438c111110444599881c8d4d0582042021e54a8e69cd4a1cd6a2e593244965aac5e84a42000a41000640800220801220401222000a2100062080020aaaaaaa80222202099283490c501d9c8b43d341b89493c1b543b5954ba54b3dbf1102008261555608885d81450d14a3001a4059e4e29d0ee0599e4c6909698e4c9e109e044444111112222062435412051080753b8a99a637586378a9b86a9375971a47c128480028440012292908002904001884004881004880804888002884001728808888666660a244875372c00f0542f2ceb2c430d0a434e6994c34f06b166f844080244040211607743336605122173680370985a921492514a8b4267a64834c7635a947422020104cc4414a223b2881959c248c588d632bc99528314b93d2c34a31ba822812a3c0a0aaaa2222ccc40e4668a2d00ca1306e85532f07448f5726902990a4952362f823077210113323892045665713ab013c894562b942658a679b2897c32b8a14c718002664620c9024c9d5a6100601f190c856d1894c4a9c5165922854da11c02577170089122125513083546702b75920846ab31984361a16a5472ab6723c4a69c8612848002844001842000329484001482000c81000441002440402444001442000c41000413303333555554041323576017909a2698179a782b684a1b29482a6755bc62a57e22020104a0d2cde435c3081939d65a0948c1029b3a42bd23134a3d1ab84ab32c012a3c0a0aaaa2222244440c4a68a2570200f074936f34c6f08c8f5072ed726910e582fc123b8904489109220a029d31b810224de42b51c8cb29c0d0d3c3125e3394392cd3420a42000a41000640800220801222000a210006208001ca02222282aaa830a1922c938542c1b590bbc1d0c933c89d40b1439cce29a3c00ccc350e444124ca86d440300b226a8f10ea8274f286b0292c2e6e50ce4284001282000982007a4080221504201e254140014120009149444001442000c22007c21007c20407c24001422000b903333356222255155402144325036078a97a8164869ab17157689bc89a3b27964b3588210803e10203c8c1a3481a4888891a030912c488283cb9ad25bc255ba993c58cd31c235e41954a40108101e245995849dd44444488881a4cd19c480ac025216ace290d66d61a51ea9c69d214e1ca189a764933333976592222042511a390b20c0854176b7b68591681a9755728643c6738880da12802124ccc4c884991981c495680c98ad82256906d1ea59630d2265e2886d4d1ee62383441400917a31333212261668076255403a42c609785ab112368597b589acab2948b3894c921420009410005408000c080190a50500050480030440006528a3bb19a199a2aaa924431088883dc4b9a80c00e02195ab44d635925934d26343d6495609409cd082848ce324e2ccac304a12a8668ec1701402d196472e654a2534690eb194c254f11910282aabb2223bb91b331c5498210b8aa3c03503409c96551c8c5e4dc5091a2dcb9629b5ac7085109100249e844444c8ccd899821b1d50054cc5826adf148a51a8ddee316a6a14a5ed2292650128961027761111283607384549710b0ac2593c648bc29563a465286754b32951821420009410005210011204011220009210004a10038a0801a0a82100e12a0a000a0900048a509000508800245288100e12a42000a41000621001220801220401220201222000a2100060aaaaaa91111202099295044b8403b498d409b3c4d5c389b4a2b59b24d11db2be110400910200910100864cd4c088844085510c85c0221f19215e6d4d1da09a84d9e4d6a1852558dd08808041288882222244440648ec8240e20a1174af2d526cb0ee6b30d52d68ab027522f41c42108888999990231cac09848803cb9355ad2a3cb1253ac14b2d1415c30d8bf06c6ccb50946aaa244442084632d4b604121136eac28e32750ae58d6d0e6e95122d6b1009c4240054a308888999990211bac00d41d8bd4bda934b293dd22db4d4362c4963b29d46080288c51c9c44445090d2081e19581c52d066298c966c9f2190ed660668ec8e56915b0e301555500786111133330932724501853217a9648b8942a674b3716a4b596784a6800914d4028e24888890d111cdd815f20540a912c9ea5ae04cc6da922304da6a545d99e5a06a48461000460800245248800248400144400c44200c4480024440016294040304a50800250400122a0840304a828002824001229288800288400184400c84200c84080c848002844001729480806095210005208002451111111088880c5590982d5c6428de259654dea1a1a545e9ca6a2e049cea09f0202222360315412aa0970883974516648719552647568797368445a2701011090ccc1450850cc21e81b19ca461d5a44aa49619d2e58de28950d9c8555555433303124253801089076819a4627984aa7642189a76243576677421080321020308a88800212888888222aaaa60e46cc82a104b00ed3714752ec6502952b078332e42c7348f8088899911203924ab099062983b2d244c0d924bb0c422b1cbc1aa4c0b81081018244999585dd44444488881e4d919c6808302520ed6a0d16a6d62a518ec869d214d94a1836626641111323337274087655613907010a8459b22a863458524a9b9c7214ba19cb881583b3bac2234429b4a9911021188ba458041530abdc1c9b0d2dcbe13524daae13b1d60c609444001095055551112222062733451290081746398a96a7438a48258749163a14b57600845569e00a6a118c568110e48c591e0b1c5c6d61da56a159ccc5a81111543222532977861520685468790a370846941b0209a46340916c0c9545542468c4ccc8489859a01d8d1140e8881a65e12af05158e8aa1e6d05f20a6d5a2d724850420182488888424ed8d856220550d111cdc29a1e4818a012de6b2cd44d452da6d584ab22544dd2d725e600067488736a45611599345071622208a01b9863514ab754382639ab449b13ac9593c88143d55922224ac94b2c0c32b93b2d9018d4b5248463803293dc62c98bdc59ae10d124638a49dd24d08aa6aa126e444448688c6ccc0f442c2a04a84c12f631467294d0ae30753757093312a31822100609000000165811111122222654765b43469b46cca93308192217b64b578956739a8a475047ab235b8798b0a800000009d9488888844445d96aed50d90ed6b1e6612c424ac44a2dd4d932993160dd4e9f2d9280de1b2b0c2b0488401625284001244005a42005a40805a4400122400622200622100622400149504401704201845414001094a10802c4a90800288800b88400b88100b88080b88800284800c84400c84200c84080c848002b2cccd0cc6440428a6c0f520b282ae950708cae738e82b642f07702d5276e84220064210064204061910111125554902384761259065894638a789a153a549a783672b3446717421020304a2066461122229a40184235612905a7975a834a39478541b26b638c53937697a210203449999a208820b19291a0c2804bab514413ab54bcc0ab51239b4b9b40444444466c8cae8ea068c30246c0ece114b72828ae3531236ad46f0ab350f38fc22366566a22223333757047156160203b7ca14589b89362591a29a138849754a9882155155511d9058005c8c8d42622592d4688e9b1d45ed21cec598a8d0b1c84ce0eeea88cca71047524a084ed22e8d512114396a7326a5436562caa83879166f970c402a2ab2323b20828b99192cc183d314548a25a89338e41b3b5a14e54dba08880188840184400000088444455dcdd59196a50e1d66cb2290c0869c5ad50e25da965824a28519e60d5b1e0d026848000000cc44445c8889da21dad52d219726961880c70862de52da8991e96e29d0c54c121e8e54c27000002219111a7376656a95434a8b2ca5671021876ba435897938a4c15084c03279683048e00000886444699995556a610de2cb100d94086996e921e4da4de12860865d314d81d0c2305a10005a08003a04001904009910005908003904000e518400118200098100014100214400114200094100039489000488800288400065250400150200048200448100448800248400148200073210005208003204001104009101009110005108003104000904014902015050005048003044000884014a10005e4cccccc1084d640829c26159c8611c5a95c5215a5960865d9e4d2a0db848100412200022222a86ea86447700d320314d150ae85672864d4ae68ae4d440a96a838f3850c282800282400182200044200a5080025040015020007332a850a910ea8420ce713014e160c68384ab44762882d94a44c372e6e22468f8414001412000a220052210052165485487542106238398b70006142c535719b244a6197525a17a117347200000088c884444550dd17325e4a1aa4c0a04662159d0ead1cd6ae4eda9149d2700ad459ec25046100046080024500cccca4896a9ea25ad2d1118661555c0c854c90281721b06e5e45ec991a6a1ec6dda2a2b155d327833333327772955494466541114987500216907651a429a87b5985bc4a87a6ba51284a836cb39618d9a51d54951e0445219400c85945996521e8c91e4caa1e148e69d15aa506a1c608 []
private def s0 : State := ⟨[960,63],(readVec13 [0xa2451128854417103841c10e047013805a40d106843411a04d016503241910c8464132058c0c506243111884c41f007403901c40,0xc506243111884c4162070c1850c246113085841b105842c11604b015806a41510a845412a05501a505242911484a4152068c1450,0x2811404940490244121090448123011408904442211107841c10e047013805c01d106843411a04d016807241910c846413205901,0x5042811404a0149024412109044812405140890444221110488143021410908444212104c406103041810c046012901440a10504,0x90148062411108844412205101850424211108484142060c105082441120850417003401900c406103041810c046013005440a10,0x1c00d006403101840c106043011804c016006c01500a405102841410a0450128054019104842411204]),(selectMasks 0x3fee71fffbf9fc7f0fe0 initialPairs)⟩
private def t0 := readTree 18 0x1003450200650100e48101049000448800248400048200648100f0512000911000510800110400ca04014a02014c20008c10004c08000c0400ca04010a02010a20008a10004a08003cc20801980802980402a84001282000a81000280801a40802240402244001242000a4100024080192080312040379908002904001902000901003881004880804888002884001882000881003501005500805848002844001842000f31224001222000a21000220801940802984001182000981000180801940802144001142000941000140801f14534444222282cccc8888e28666660a0648c274c4f6b195374f251951972e4b28f1748b02d2f0d8f740444001442000c41000440801a80802c24001422000c21000420801980802a84001282000a81000280801980803791111110024517841a189527369635a78389625453746897469823637701184001182000981000192224227674391111a93baa18828c7327005692a778179c381566945caba3b654942cba8386cb4341b7a4060e1c88c88511111999928444cc8cc0165ea18850c52f1a2668571eccb2629d9e6e2a4945e2d4e70 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem v0 : Valid 4 0 s0 := by
  have h6 : Valid 4 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 4 0)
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hle6 hhas
  exact SupportCertW13_H2.solveH2 _ initialCheck_H2 SupportCertW13_H2.v0 L hsize hlin hle6 hL3 hhas
