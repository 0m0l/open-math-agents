import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1` (`n = 13`, max|b| = 6 with second block >= 5).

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
  (digit t (m % 16) + digit t ((m >>> 4) % 16) + digit t ((m >>> 8) % 16) + digit t ((m >>> 12) % 16)) * 8192 + (8191 - m)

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

def startFixedOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [63]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 63) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 6 a != 0 || a == 63 || !(compatible 63 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 63 p) || edges.testBit p))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank_63 :
    ∀ a < 8192, strip 6 a = 0 → rank a ≤ rank 63 ∧ (rank a = rank 63 → a = 63) := by
  decide +kernel

private theorem solveH1
    (s : State) (start : startFixedOK s = true) (valid : Valid 4 2 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (cap : ∀ A ∈ L, A.card ≤ 6)
    (hL3 : 4 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, b₁.card = 6 ∧ ∃ b₂ ∈ L, b₂ ≠ b₁ ∧ 5 ≤ b₂.card) :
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
  obtain ⟨b₁, hb₁L, hb₁6, b₂, hb₂L, hb₂ne, hb₂5⟩ := hhas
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
  have hge5_card : 2 ≤ (big.filter fun a => isGe5 a = true).card := by
    have hsub : ({label e b₁, label e b₂} : Finset Nat) ⊆ big.filter fun a => isGe5 a = true := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hb₁L, by omega⟩), (isGe5_iff _).mpr (by simpa [label, count_encode] using (by omega : 5 ≤ b₁.card))⟩
      · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hb₂L, by omega⟩), (isGe5_iff _).mpr (by simpa [label, count_encode] using hb₂5)⟩
    have hne : label e b₁ ≠ label e b₂ := fun h => hb₂ne (hlabel_inj h).symm
    exact (card_pair hne).symm ▸ card_le_card hsub
  let M : Model 4 2 := {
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
    ge5Card := hge5_card }
  simp only [startFixedOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
    bits_mem, Nat.shiftLeft_eq, one_mul] at start
  obtain ⟨⟨⟨⟨hfix, hordered⟩, hbound⟩, hcover⟩, hpairs⟩ := start
  have coversBig : ∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options := by
    intro a ha
    by_cases hfa : a = 63
    · exact Or.inl (by rw [hfix]; simp [hfa])
    · refine Or.inr ?_
      obtain ⟨ha_lt, ha3, ha6⟩ := hbig_bnd a ha
      have hcompat : compatible 63 a = true := M.bb _ hfirst_mem _ ha (Ne.symm hfa)
      have h := hcover a ha_lt
      simp only [ne_eq, strip_zero] at h
      rcases h with (((h | h) | h) | h) | h
      · omega
      · exact (h ha6).elim
      · exact (hfa h).elim
      · rw [hcompat] at h; exact Bool.noConfusion h
      · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hcompat : compatible 63 (label e A) = true := M.bs _ hfirst_mem _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 63 (encode (A.map e.toEmbedding)) = true at hcompat
    rw [hij'] at hcompat
    rcases hp with h | h
    · rw [hcompat] at h; exact Bool.noConfusion h
    · change encode _ ∈ s.pairs; rw [hij']; exact h
  obtain ⟨c, hc⟩ := valid M (by rw [hfix]; simp only [List.mem_singleton, forall_eq]; exact hfirst_mem)
    coversBig coversSmall (sorted_of_ordered _ hordered) (by rw [hfix]; simpa [bound] using hbound)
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
private def table : Array Nat := #[0xcab9786543210cab9786543210cab9876543210cab9876543210cba9876543201cba9876543201bca9867543120bca9867543120cb54321a98760cb54321a98760bca9876543120bca9876543120bca9867543210bca9867543210cba9867543210cba9867543210cba9876543120cba9876543120bca9876543210bca9876543210cb9a876543210cb9a876543210cba8976543210cba8976543210cba9786543210cba9786543210cba9876453210cba9876453210cba9876534210cba9876534210cba9876542310cba9876542310,0xbac9876521430acb9876521430bac9768541320acb9687542130bac9768542310acb9687542310abc9867542310abc9867542310cab9876541320cab9876542130cab9768543210cab9687543210cba9867453120cba9867453120cab8796325140cab7986315420cba9768542130cba9687541320cba9867543120cba9867543120cba8976534210cba8976534210cba9786542310cba9786542310cab9876543120cab9876543120cab9867543210cab9867543210cab9786542310cab9786542310cab9876542310cab9876542310,0xbac9687541230acb9768541230bac9678542310acb9678542310bac7698543210acb7698543210bac9786542130acb9786541320acb7968514230bac8697531240acb7968541230bac8697541230acb9786541320bac9786542130abc9768542310abc9687542310cab9786541320cab9786542130cab9786543120cab9786543120bac9687542310acb9768542310bac8697543210acb7968543210acb9768543210bac9687543210cab9867541230cab9867541230bac9876532140acb9876514320bac9786521430acb9786521430,0xabc7698521430abc7698521430bca8967543120bca8967543120cab7698542310cab7698542310cab7698543210cab7698543210cab9786521430cab9786521430bca8976534210bca8976534210cab9786541230cab9786541230acb9768541320bac9687542130bca9876534210bca9876534210cab9768541320cab9687542130cab9786542130cab9786541320bac9786432150acb9786154320cab9876521430cab9876521430cba9867534120cba9867534120cab9768542310cab9687542310bac9687521430acb9768521430,0xbca9867543201bca9867543201bca9786543102bca9786543021bca9876541032bca9876541032cba9867542301cba9867542301bca9768543120bca9687543120cba9867543201cba9867543201bca9876543021bca9876543102bca9768543210bca9687543210bca8796542310bca7986542310bca8796543210bca7986543210bca9786532410bca9786524310bca9786542310bca9786542310cab9867543120cab9867543120bac9867532140acb9867514320]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s4 : State := ⟨[961,63],(readVec13 [0x6843411a04ca06483221908c826303141890c446217883c21e08f02780ba41d10e847413a05ca0e487223909c82e307143891c44,0xc306143091844c215882c21608b02580aa41510a845412a054a0a485222909482a305142891444a213881c20e087023809a40d10,0x24212088c04502241110885e00e807203881c20e087023809c02e00e883421a08d02680b241910c8464132058a0c486223109882,0x5082821408a024902441210904481228112088844222090c085042421110846203081820c086022901440a105042811280920488,0xa00c882421208902480a24111088444122050a0848422210908283041420910448213801a00c806203081820c086023009802a20,0xe006803201880c206083021808c02600b003600a805202881420a085022809402]),(selectMasks 0x3fee71fffbf9fc7f0e00 initialPairs)⟩
private def t4 := readTree 701 0x38a000b89000788800388401d0f84001782000f81000741002740802744001742000f41000721001f20801f24001722000f21000720803f10804794d10004d08002d04000c84006c82006c90004c88002c84000c8200ec42010c50004c48002c44000c4200fc692000a91000690800190801990401a8a000a890006888001888019884019c20009c10005c08001a08011a04013ce14001612000e11000610803d10807584001582000d81000541002540802544001542000d41000521001d20801f9d08002d04001d02000c82004c81004c88002c84001c82000c42003c41003c48002c44001c42000c41007c21008f29704001702000f01000700803a15d00009c80007c4001065124001122000921000120803910804114001112000911000110803c942800242400142200042100722100e308002304001302000282004281004288002284001282000242003241003f2a10004a08002a0400090400890200891000490800290400088400688200689000488800288400088200e842011e5260800260400160200060100742a12000a11000610800110801910401a0a000a090006088001088019084019a0001190000d8800234d02000d01000301003300803300403484001482000c81000441002440802444001442000c41000421001c20801f9c80004c40003c20008a2000ec08002c04001c02000c01007a0100ea0080ea80004a40003640006620006a08002f3210400e12000a11000610800110801910401a0a000a09000608800108801908401acd04001502000d01000301003300803300403484001482000c81000441002440802444001442000c41000421001f922222221244401024b76a8505a396837b4897563a7319b68649a3851a289765b382110401a0a000a0900060880010880190840198b00403484001482000c81000441002440802444001442000c41000421001c20801c24001422000c210002210037922202222244404444011248b77966a5042b5a9387a693b75978653a13ba89635ab85838c20a000a0900060880010880190840194c84001482000c81000441002440802444001442000c41000421001c20801c24001422000c2100022100322080379444444444000011111012407cb68a5632a9c7859a3b576398ab62785935827b89c352638e1184001182000981000141002144001142000941000121001924001122000921000594850004848002844000652508002504001502000482004481004488002484001482000442003441003448002444001442000d29304001302000b0100019510400108400708200709000508800308400088400c88200d05000504800304400084400cd00008c80007c6a0001290000d90001a82000a81000680800180801980201a42000a41000640800220801220401222000a210007c811111111110299085a3b1d50b24ac4b5a3c3d8a1b6329bc09aa48bc3d44dcdc40109000508800308400088400c88200d05000504800304400084400d2682000a81000680800180801980201a42000a41000640800220801220401222000a21000620800120801920401bc921999989aa00901ae11a2cd85cd3b42644d3b62bc34d12338c1548b21ad643e088200d05000504800284800c84400ca580201a42000a41000621001220801220401222000a21000611000e10800e10400e12000a11000511001910801bca2222220900034b80d2a0559de11cc2833dc491cb611abbd0ac3143b548c32b91a42105000504800304400084400c8642000a41000640800220801220401222000a21000620800210800e10400e12000a11000610800110801910401bca21a2222200008888099203b4b2b9da105d4193ad4b5c2bcc29535c3d299328d4c6430a10004a0800290800890200891000490800260405488200705260800260400122a20410510407612000a11000609010510401a0a000a090005090019088019a00012ca90800290400188400488200488100488800288400172244444444222222220c88420af29306a1750c6f6b2cf4b070b4872ee5172c774f7471044080209b00041a40041c08002a08041a02041a00841700042680042a0800260804260404260084290800224203f882004f22024454200c966b292e912ac6c6e490aeca712af0d0a6c8714c8440820a2080ec24001422000c12020a20803414001412000a12003211003515202082882089110005108002854840014820009133333134444444012203408657364b789265a5726899617a588953719a4b2a57e290010702000a820106808106802106210116820009820115810115802116880a119382354ac0230ab990a91b238cab9b44a2ac3931cbaf1410004c10084c08084c0108521000448407e49007e48807f04cccccd10048808d01658d5e61491da105d9659e2505a8e285961e61b888104144101d848002828041824041441006828002428006424006422006a2948400144400244200244100244080244400131330333344444440122134b68a70930485792a618625795a967795636a7852957e221010d80210d44010e210012208012204011898199a220091091a4b82b4184d3394ac22d39ac1cb0cb3a3c2a3354370c0108521000448407f104009102008a4c0cccd11110048848d2981164c1de18a964569e5a2611a15cd6619e29dd088104144101d848002844001824041441006828002824001424006422006a2a42000a41000621001220801220401222000a210005ca541000540800245111105140004cc90142a15ae298e249d965c58e89c50e4a09e2a5a5c971d8a0204112000d002c462093048ea06aec46a9370a46c8ed30548ed182b072d03a22222009118a33a1c004504ab993440b13a994ac31bcab2b54bdb6121000448407f1040091020088404444110900994d450215e5c62649da0d492e4d9da8e52a058ce9d219c8508002504001502000482004488002484001482000282012829304001302000b0100019509000508800308400104402505000504800304400084400cd0000925290800290400190200088200488100488800288400188200082244444444222222220cf0420b309526417486f0b32b46f6906d6a94eca8730d576e91048400148200098100f440802214444444303333012324366978a0c509a156788592b67715892678a431b4a2b7c2410006408000c10074cd80009520009604001602000e0100050100950040938000eb4000ed04001502000d0100030200eb0040ec8400179001432a08342b68a597519426619837a46378521276543597564212000a11000610800208804a0a000a09000608800108801a0a5110005108003104000650111110ccccccc88888051490ca615800ee31e69a9d5a26e5869e1606559e86cde9a2090800290400130201e30401e4288888866666602a40486f30d2114a2cf052c4b0f502e52ac6d48e366af4ec504001502000d0100030200eb0040ec84001482000c8100018200ec966666143501430263a27590a97a84258914a73758b342182956754b670212000a11000609004a08804a0a000a09000509001908801a0a4a42000a41000621001220801220401222000a210005ca4644444000c850132140239b62a470c8b657285a7396576a839987651543977c11110d00548491e414241da05e14daacd89d2658e095e9a0ca0d95a890800224203f882004881004420442408828026ae6480649356b6f0b346c32d0a4f588f10a4c8d4f2d0e448400148200098100f440802214044443333330172124378035640aa586b7996a57828762a95a5319459276180207642000a410004c08074c1007548111110221a00ac331201d4c3943c8bb5299a0bab4d2dc39b091ca22d4ba109000508800308400104402505000504800304400084400d05290800290400190200088200488100488800288400188200082a82000a810006808000ca4484441330143243c960a57080957862a679a2532617985a182746b58574302000b0100070080028080490aa280a1902c84421bc8c394ab33aa1419b0baa110c9b3c533db20266666204a80642b0e326d0f2d048aa0e8d134d0ea48468ce8d36d448400148200098100f4408022101111044240265351404a7b718a92768352983467a85769369184381672242000a410006408000c100750a22222500888809a9320d04ba059539ab544cb4391aac31cbdc4ba99311bb0a10004a08002908008902008910004908002888006882006890004888002488026484025852608002604001229a0001190000c8a82800282400122a10404c4a908002904001884004882004881004888002884001844003842003841003848002844001c2244444444222222220d88420af49506b2146a8f132c966eb12c6a8ee5136d137578710484001444002441002440802444001124017c21001c20801c14444444333313012324359068a0b70789526b678259a6ba941a87451763a2c7c242000a41000621001220801222000a210004a08070a1007208888888911111102dbd09024c1d4b3841a33dd3a29b4c329da44ab55893c4c53f111000910400910200911000509000708400708200709000448403f0820264840396720001310000e90004f02000a82004e80804e80204ea0001290000da000b28200098200b18100b18020b242000bc800a19504433bab321091d4ab248941ada9a4aca5418a93cbd320a0a000a0900048a84101312a12000a1100048a88101312a42000a41000621001220801220401222000a210005ca46e66a864442402640650c8f12c182b490d342ec8ab6d26e94f6a698b45730f4500409893333340132013864759605982476287a64591652849a34a782a726a0d1555404c82970d411e6da09e691e508e189c619245914e0589d9a890800224203f882004881004426222c44444028a102406a8cf2b4f12876e68b0d22ea49126d44ce6d12e448400148200098100e98200ea101111032333021465130877a89a946b7523549a6428965779581a3465b74242000a2200122080122040122200089200be20404ca080760a2220a19999980a10121bc533c852b143ccb0a9439acdb43b520d5a9ac93b121000520800310800910400911000510800250403850803904cccccd111105004d008d1e49aa028961da655dae0a0594a5c6694dae55e9e024201c13410004c10058c08058c0105921000511000910400910200911000450403f10202648403b09000448403f082027e48888891405900ca825161d9cc5a6161a4d15c4969e61d885e0d2d4db84a0a00084a841013129484001444002442002441002440802444001424001c22001c21001c20801c240015922222224647844015312490a689590016783a485b347635a82c2756a4673b737e2240012210012208012204010a4010211000e10800e10400e081109022220093999202352c5cabc0c9ab4a95a343a4c51b10d2cb4b3b9121000511000910400910200911000449005f08400708200705111110cccd4c048c490e5c2025901d609a6861a895d691699e1a614e89dd890800288800488400488200488800228801c28201c28401c82044240882880252664808b4d16caf1346ac2b4f286c4f09166a4ed734ee8412010b00410c48002442002441002440802428001c22001c21001c20801928010924010c2080992400e7102225274610124332170948069cc7846351a675a2586b53979583486b7218020b242000a22001220801220401222000a12000e10800e10400e12000890807e10404c9080734a20223219819a80a18921c9443c82b5413acb0d3b142de1add3235ad13cd3c0a0a000a0900048a84101312a46eeeea462222aaaaa444446660292ce2b7258060e1695912d350c978d16939518e69426d0930484001482000c4200244100244400144200094100e14200e410111104434202b455140917a67c892875363695847a873b652a631349674242000a22001220801220401222000a12000e10800e10400e12000890807e10404c9080730aa82b2d4808880a19128d3c4c304aba1c9433539a128da1d263539d93b43b08c20008c10004a10010a20008a100054a489000488800284802c84402c850004848002c524080b094a10004a08002908008904008902008910004908002e5260800260400122920401a12000a11000511001910401a0a000a090005090019088019a000128d40002340003504001502000b02003300403484001482000c42002441002440802444001442000a4200324100379022222222220453210a38917586746a93188546a93349756aca581b91677b67c211000511001910401a0a000a090005090019088019cd04001502000b02003300403484001482000a82003281003280803444001442000a420032410032408034240017955455155300136250b786c04c76938429b143761a5693889247a89722347620a00090a00190900190880190b004034840014440024420024410024408024440012440032420032410032408034240012240032220032208037944441444200180132540a76b97305c189357686a9352682977a5689b2862347c2090005090019088018cc84001482000c42002441002440802444001442000a42003241003240803424001422000a2200322080341400179444414444001860135240a39b67205b19468a787b253968a53727a8969572637e12080112040108800000000088888911112a65aa452a43d3361c4b1db80b154d954c929c3d65a42d9bd4229e3aa60b26409dbd70928400128200091498200098100048a8480028440014440064410068280028240014240064220068294440014420009149484001482000911222222221111110684a21058942370ba63785493a4587846379575a316b1b958005011110cccc0509c90c54165ac2a89e1965e1a8a56611ce4de1a18ed95d070003ea08002a0400160403e60083e52aaaaa8a024664a2f0014d741128c4e66534e8c94c704e2a8e912d0d838001d504001502000b0401d30041d291222222201344a210320679655874a69469753837869548b53789a56e24200090900fd4100f94200e9098199c19a0a200a9211a3c8402cb5094d3425c329b90d9a3d33ac6133ad3b0e00019410005408002c08018c01019210005208002a08018a040192411111110048cc900619d296618a95e0d6a4d89ce6095d9e94659ed5b88480028440014440064410068280028240014240064220068281989994444450910dc9c248d1d851c02206ce616b0a958dd2a6d608e70694e856d218a08002a0400160400c60080c90800290400150400c50200c8288888802a66c481094b20c52af06b026c4e630eac4e8c24ef24cc4240012240032220032208034140012140032120032110034120555542388422222333301a781582b5300379a6974cbb76ac94987566c4981344ab88212000a11000511001910401a0a000a09000509001908801a0902b33311c4391111199980b2c4b41601d81add0a2ce3db8a54e3a542dccd3e209a24408045c444000002d90a9952594a19510b1ee0e040aeab26a31d9144c9ad6610d44ae514e40840e5a704220061321000509007b08807b08207b11000505007b04407b04807b09000489000c88800c88200d05000485000c84800de44444411090098d5a05029e6124289e194c8d5299ec4dd59d610c655b849088019820009810004cc84001482000c2201e42081e444001442000c1201e41101e424001422000a22003220803414001412000a1200379222222205535501673525a08748098a1b683434c9657b61794312a4296797810880184c8400142401e42201e42081e44400141401e41201e41101e424001224003222003220803414001214003212003794044477775014332147a6806730c623958b5a8629245869451595896e10880184c84001482000c2201e42081e444001442000c1201e41101e424001422000a22003220803414001412000a12003791111104424025367914017a8490a2785632584396b86395761439756e10880584a422035448002229284001244002241002240802244001291111111110000008bbb4a7ca48764333c376695a22106b9ca3990387562b475428ac68ac354760483bc2abac0c400ed208011204010c88888888000005bdda455243b2199cad4ac1390855e4d1c81c2b93523b558b2409aa338231de11dcf0a1000461006c9020086526080021290880184a42200c82800222944400142401ca1101c42201cc24001291344444301119333330126724183040b2b5b97258676589ab8c645a746a58795a8210880e21100e489111120a222aa9c8b2b98012428809cbcb543982352955b9435a1bcc242cbc034223346aaaec90666032ca442a94607800f052d48cf649311729870cae936efc24081d42801ca1101c24081ba2801ba24006211006391222223011833301546842173090b59956a4873a526a28576727a46384c761088018499999911115d302dc32bbb288ce02250994c1b90dad4203563205ab29b88392b10c203c6084400c255044c029cd555548889111298064a1ac414909502e9da26cd8e25dc668e5d2298dce623042200612eeeeb0022310c6b56cb32ca440265314e30120f28546d698b6ca8758c9846748a2530918248002241002240802148019a40819144018b149411019a11003340002195060065050064844018648d55454888888ccccdd19dc0551e14a8d01c0c22e46a19119ee5a17265a2886da4ab1e3042203482803242200c3234623346aaaed0866603288c42b14a06160ed8a6e5290d84f1056ca9664b38efc411019a1100311ba155b4244b2817928173330ca6574054bc3930a216578289b18956016432780416378a20880cd08801888043a3288a1333312aaa919900c3cd180b2d2b49d143ab4d9a3d93c245c9a38a54a1645104406684400c459c444028a589999c9ddd111404d625041a9dcd9168a0e6f0ad51a46d4e2d28ad6608e28491200091100048a4a10004a08002908008902008910004908002c52608002604001229a000104a8280028240012294240014220009149484001482000c42002441002440802444001442000b912222222211111106843210597489350ab5378996ba574876439578b64ba1ba380220801220401088111109052ca20091a990221b5bbe453e4329ac8bc3545ca33510d2a44b43c1102008254840014820009150555515033330124325380a6b769496b248782a4679741892651c753a79780011108cc8055da180c6616969e5ed5a08619e4aae48d0eb08d88d1b02303333222226461096545329680630a7918c745457a168a745b811b2c718b17e1242017895210005110009104009102009110004a40d4cccd11110048d08d0209d69a29da24a95a469d60654d86e6dda126d5d83100308820048810043202489350042758a96122a68e744c8e2acf128a4e2ced0d072b138d4484001184017182016992021205150167c3425803a7b4796478a315963249c425625a588b36c2a00011a0003282000a81000581003180203242000a41000621001220801222000a210005210031204033881111110212d190841b38d3adb20ac1d2c39b0ca1ab0ba4c454b4bb6088801825242016424001114a42000a2200122080122040122200094a55055552444401234354879080a67a376298c61238719a52b861a374926760000444050c8c81a5d611d650e495d9ee0c91605a6a919960ca998310020882004881004320a642529002648ec5612ad0f469786aece30854a84d8e62c48b134d848400118400f440802195055515044401234325490a8b7688213679736982a6a24961c53497b702240012208012204010a4007ca20078a200758881111028c809e2a190b0252dbcb621c2bd13b445b19394c3aa349c370a0a000a0900048aa08889ac441aaaaa91111222200cd400c2b9121054bd9e35d34e39cb5d39e324bd9c31e24908880182524201642400111301118222233334440145b751234040a9685b7aa56b897217346827c6528937c0c4007cc2007cc1007ca4007ca20078a2007588a130a2811b5bcc328848624131a8cd98a2d3a09a2952b239c32064666260092e8cacc4444492b492a0276ec60d4453141690b8ed52830af8af5911262b690f7530282800282400122948c44454a2195555488888ccc04e61c616c0830e8252e9f1af1259e9a69d22dd0e9a25124090800290400188400488200488800288400148400c48100c8202222066460430aec2614b0d533452ea8c468d2aeb0d2f48e288768dc22200609000a912377222233338801947850723a3258ba5b9c649416a5bc6472658168474821420008c2009d204010ca4c10004252505000425250900042525110004248d11110c088a4ccccc085a850a0c102c6d6e5c5619d962a6eb19521d19d62a56a08000962311233330156454017389b7b89a467521a523a82465786c42823c76242000a1200ad2040aa1100a9089111110888882c321d10824491c8429b23cbb21cc532da13abd30cd3b90442444aa8aae8e6326c0804aef4343112c106948b38c0f5004c7652cac76f001b31005091999a2200ab4aab021c3a5dc50cabc151a338c3123d14e14393e3e034aaab48230f2c68888024f664a2d4809600e530d673064f4cb88ca47370d0f900240806091194533333364627419b730013267a76b89c40825468ca50a95422b5a825807c11200304888c9a911112221b31bb8c29d8009223033be4c55a81bc521434ad52c993d22d4c1088801825444001224014a20814a2201442400129222222251545646319604502596181b769a30487437c058ca3a7230b7487a7a0c4007cc2007cc1007ca4007ca20078a200758909118aa98906282012c0a54a344b8321d4abb339b1c3db1a9bdb40aeee8114290cc6d1672aaaa444036d144e0d6aa051728d4742729182f6686af274488d91c33ab9802c9aa33511112a442a480b5450b831394405aa5c1cd25ab1ca1938e3d5ca19c9470006c2e46ce6d33244446d106aa028b0960f2b04104a7358d6ecf346976254d48e356ae91c28400128200098200d19498200098100048a505000504800245288800288400184402684102684800284400162c8ccc2c6a6626888840284a6c60956b8f01370e59504eb536334ce6572c50b4f3044208130900a5822222333395019724402336598b7a148756571a684c693564a17289a7a1288800288400122444444808888cac612ac862492c1016ef3478ea2b63506d50e2b66762f034f4484001184012982012195154516461470b3205621738a3789a23046a07859c562825690b681c0008f02000b01000581008d80208dc0003282000a81000581003180203242000a4100054100334880aa1a19400a01cbd34bc52929339cc4a933c2293b42c088801824446960ccccd1112559d449e30004d925651ee8ada0155c829a0e5ed1a9ca0e10208333330a4b76466622228488545013587230628805a19b4c74567b9ab419a7c9a315276c8e002ad59ddd59991a6610cccc8880608c901d9ce40d8aa056f12c6a15322695d2d869d66e386375700a59656662222333385801249487062327308a1b95c45a6789b9b14c5ab831a748e1420009220011204011220008a2006ca100698a4c1000425340002094a12000a0a008a09008a0a00090a51020442548400144400244200244100244080244400131144444433111301243241889020950b567839a6725987a6b49a66a578c75782210012208012204010c801b138891809cba200abc5cb449da49328d293543192a43613a956371202045102008444044440c8ce8815224984d4218dde2931e1889ad24dd6a45865cca92a5d011924332335255165430013657a58789c702842a09357a98426b7b4248b7620900844888c9a911112221b331b8c22900093238324bcc5a81d5c35241d5ad5b9d4a92e3c10942400109494840014440024410024408024440012919011153033301524321389b40a6486a52797296458b85678a72365c7720c40082208012204010c80922455810a4c1b25840b1aad13a0b2a948a4ba39c4b2b9e39b3121000461003d102008640ccccc251410adc848c1a1460de528985505e95a319e5a9c55661a890800230801d30401d32cccccaaaa2840a460ca65023432094e7109264e0e0a8e6f2af30d044800244100244080214800f94400f14400eb155051540440176243254368909a871a236a87542b67341b23596b6a12040304e4000234000e60400130400e30040e540002340006504001304006300406484001444002441002444001244006790016324329a0574867412936563182548291655347855801e4d58445599a0dd110de4c8880649a2805891289d2256ce6cde16adea5616cc6c9172e38a573465114666835555379329201ba682a16c05070279348ba9ba47b9743829315264b88e19ddcda04459994e2214e6cc888051e509c5a0202c0a6cd2972f16528eb1e55498c6899238508002504001484004488002484001284012629304001302000914d0000825424001422000c12009414001412000a9236646622222233333747750164a76293b070308b1a48954589b679815ab416958cac58c0446960ccccd111255a5d449a4c004dd182529e8a2c195649ee2b165cd960a322d210688830ab936666622922444555018ca5480625245a17b39cbc1a7399723cab17574a3968e0c8ccc0115d1599888889161160068de44c1a08a9ae5166e2995229dae311cea545cddae386275700b5a65666222223338580134a98706322c738b19a5c454689a7ab1945c97314848e11840010948440282524400122400a22200a22080a22400121400b21200b21100b214001494a04028a0202c4528400109498200084a44400644100682800242800642400642200662e0000d410004c1000cc0100d210004a1000ca0800ca0400ca0200d11000491000c90400c90200d09000489000de4808888888880e5508c44219ed9d5529a5e24daa1072961aa506d21d462dde044100682800242800642400642200653410004c1000cc0100d210004a1000ca0800ca0400ca0200d11000491000c90400c90200d09000489000c88800de59958d9998050c818531ec814a1e514cc59d50a28de690a1de54e26d5c042800642400642200632c0100ca2000ca1000ca0800ca0400ca0200c92000c91000c90400c90200c8a000c89000c88800c88200c86000de4ccccccccc504995c0c4165a5ea4518a941ca291609182dd81161d26921d042400642200623210004a1000ca0800ca0400ca0200d11000491000c90400c90200d09000489000c88800c88200d05000485000de411105111006404994d2c320e1499c6519e9659d48e1e8a0e2de6a94d9c9d82222722210000754b764a7659765456831b99206b8a89a80753214b64bca53a1c4c109346501b79c165e5de59dd42832a1ca98b2a0b2a188943cb05c0d14a3914b2a38562d5cb98238851c5e08d5831ce111000491000c90400c90200d09000489000c88800c88200d05000485000c84800c84400d851011111544cccc051888d14c19de02ac5da24a946249a5a95ca5e9614f1d8424016422016229140051110051104050c891011111188d19999cdba4b422aabbbdcb300c5b210b9b05982acde245334ae144d63be454a562bd42530a02032844030888028882028840444444000198d9aa61d4d50d2566f09d9c842da6ad152854e24d084e1c1628941ce010952504922200ba240011149100042400000000044448888a1ed21d921d911925a2296ce70050a2aea8a615e5acdd970e518ef055c51cf04ecaa000000001111222227547b647869a7c569a38b430172699b287a48635a6450653c15b04b7813829a111005c4800000008889111155329ba9c3cc1c553cdb520a00994bd14c1c5abb25ab183b18ab642da0c2294e000000002222666664444ca8cb348d6ad2ed350f2a240367444774d08af96ad178e92810e893962f8744000000008889111121aaa1ca1cd3a2ca1b5d3db40c00a94d295d239c3629a4b5ac49a8b45cbe0b6150090900550880508a490015502014482015481015450014448014444014441014430016444015424016422016c2921400321200321100319610006600806510006504006502006501006490006488006482006481006450006448006444006441006430006f2444440444446094a252d6a68c7422112e8af4cb1928ec90e32aed0316ee821200321100311600806510006504006502006501006490006488006482006481006450006448006444006441006430006428006f2a444a444402ca8424128f49260cf35190c6f6c70b4ec68270af166d821100309510006504006502006501006490006488006482006481006450006448006444006441006430006428006424006f28666706664048ac626080372d6ad84ea8314e2cb230f8ec90e4b154dc28100a24100aa4080aa2400a22200a22080a22200aa1200b21100b49485001884801884401885000c84800c84400cc4511111090459999dd5e0091cd4d0419de62c2ca694dac66a065570c6096a0e69a0842800c42400c42200c42800642400642200662aaaaaa4288892725002a70468a2912112174ce4748cecf34542ed04c74eef000000888921234422aa9999a4b2abbbb33544a00db45183ac3ab1de254e5944c63934dad593d2496161d308c20008c10004c08000a08010a04010a20008a10004a0800090800c90400c92000891000490800090401f8a84001282000a81000241002240802244001242000a41000221001a20801a24001222000a2100022080392080779908002904001902000882004881004888002884001882000842003841003848002844001842000442006441006f311840011820009810001410021440011420009410003955755a443b8983333632222277540106532425876914abc18cb69a75bc9a63196847ba8742b3980445866b30e92c00001aeecca710c9e158441dec1e5a914caa24d0b12a08e5af19521148c84258444800244400045088000888038c20008c10004c08000a08010a20008a10004a0800090800c9200089100049080008880208a000bca11003284001282000a81000241002244001242000a41000221001a24001222000a21000211004214001212000f9908002904001902000882004888002884001882000842003848002844001842000442006828002824001822000f31184001182000942002144001142000922001924001122000c1974b973a1111cc5a543bbbc0000a976824b616b0106c99a7254378a54328794325ac325017b0139c0ae299998a65d20d5dcd662950c8a6d1c0454c1d981251c88e272af16ade12252b0e2af309a558a70451000450800250400048400648200649000448800248400048200e44201045000444800244400044200fc512000911000510800110401d0840210a000909000508800108401c884038c20008c10004c08000a08010a04013cc14001412000c11000211003210803284001282000a81000241002240802244001242000a41000221001a20801f9908002904001902000882004881004888002884001882000842003841003848002844001842000442006441006f311840011820009810001410021440011420009410001210019240011220009210005948500048480028440006555954dce8d119121da68e6e19a599cdddc04a941cd411d412066af09cc4a26da6d3216722e88c630ae90508002504001484004481004488002484001444003441003448002444001244013242012c2cccecaaaaa88888666024ecc8aa08860143136e53630e550f85356e7450347130031b532aa2abda44e24c22a21b199bcacc32dd9cd440093b32029c04c80c25d395b0995622e4b9550be5c515e580aa08012a2000aa10006a0800290800e92000a9100069080020e84001682000e81000641002644001642000e41000621001e24001622000e21000521007584001582000d810007945040085100045080025040004840064900044880024840010542000941000540800120801122000921000520800110800d120009110005108000908038c20008c10004c08003ca828002824001822000329484001482000c81000441002440802444001442000c41000421001c20801c24001422000c210006900011116333333330120387475a2c84cb59476ba76958a9b286598652475a6964984210400c4d1888cd1aaaabb4219980910ad28184e383a45934b3a4d45c35924bc09b22629cdb430cacc2cc88882886666aaaa0264c8720a0e8a1158f724f7259142550d6950572f8b12f118252100052080031080091020091100051080030880070820070900050880034554155551011110048d519cca601aa8da5ca2606d8de05e8e5914a9c62d1ea5f084100312c266e42444a8022c693064d0e36c4aa11492e8a12f51356034624018a2f92f44443b454d3b1dbb4bb0902a450cacd88c11a5a833ae021c315e1aa512031d021c008c20008c10004a10010a20008a100054a448002444001229284001282000a42002241002244001242000b14a0a000a0900048a5090005088002451b0333331a22221999991110093b21a3128042db8c52cd4abde448dac53c55ca0cba3dc470c0cc2cc88828444402466c84e16c08b0b52f66e716b3434e70a930a8f0d52af81b32b3111111999babb80c4a311a0381b850dcc2a2d0c4b3cab59415228ad14da410ca22234888888ccc6aaa6026a428d60a0d81304f9750f65538e5512766924caf52f0c4bd55504bc283298b298b2894322544953a116328e049a89dc83de3d19c0608a5b81dc5022329566ee8ee66670910c8cc24b002e6d3060cf254b60891612ad4048b738ec5752b6d1c284001184008a410021994111500a8759879622264444333301268109a324403a6b578c879ba5671295bc4576c3753c961420009410004c1003cc9a19998053cc33b33511122222aaa80d9c1832a12a02d094e43bd344de4b8d5e45920e1ac164b0a1000491000890400891000451002050801ec4c8cccc02d69d9599888a4911216200649cc1a109a122d466b1d459ee328ed526f12868d5d3258461000424ccccc4cc2a59ddd5c88a11112a6d5a99a6932a0049d4c1d909d02e946e7226ae315860a4d526f231adae2a830333333168854a7542224a7957aa666b55012cb9318a0625bac579b4748ac91c7659b2846386849e00000c12aaa664916cac88444550f0d68d00280321e5828848622115f2acd50edb0acd17019e6c1d94458aa8 []
private def s3 : State := ⟨[961,63],(readVec13 [0x6823409940c906443211904c606283121888c42f107843c11e04f017483a21d08e82740b941c90e447213905c60e287123889c42,0xc286123089842b105842c11604b015482a21508a82540a941490a445212905460a2851228894427103841c10e047013481a20d08,0x24111808a0448222110bc01d00e407103841c10e047013805c01d106843411a04d016483221908c82640b141890c446213105860,0x50428114049204882421208902450224111088444121810a08484222108c406103041810c045202881420a085022501240910484,0x91048424112049014482221108882440a141090844421210506082841220890427003401900c406103041810c046013005440a10,0x1c00d006403101840c106043011804c016006c01500a405102841410a045012805401]),(selectMasks 0x3fee71fffbf9fc7f0e00 initialPairs)⟩
private def t3 := readTree 8 0x20068a0800090800c9200089100049080014a41002244001242000a41000221001a24001222000a21000121007184001182000981000141002144001142000f9908002904001902000882004888002884001882000842003848002844001842000442006508002504001502000f31d0d06444a72ecec0000a924650c9619d2e441415e29908e5c48db2920cade269881c6c4240 []
private def s2 : State := ⟨[63],(readVec13 [0xce0df02f41790bc45e12f05781bb05d42e91744ba15d06dc16d0b645b12d856c1af05742b915c4ae157067c13d09e44f127853c1,0xea175079c1cd0e647313985cc1de06e83721b88dc26e0b703b60da86d23689b42da0eb835a1ac8d626b0b5839e0ce867233899c2,0xfc07d03e41f10f847c13e05f01f607a83d21e88f427a0bd03e60f287923c89e42f20f703b41d90ec47613b05d81eb07543a91d44,0x4e09f00f407903c41e10f047813b01d40e907443a11d04dc06d03641b10d846c12f01740b905c42e117047c03d01e40f107843c1,0x6a135059c0cd06643311984cc15e02e81720b885c22e09702b605a82d21688b425a0ab815a0ac85622b095829e04e827213889c2,0x7c03d01e40f107843c11e04f017603a81d20e887423a09d02e607283921c88e42720b701b40d906c43611b04d816b03541a90d44,0xaa0d3829a14c8a62530a9833c09d04e427113849c14e066c13509a44d126853419704b425912c49614b063c11d08e447123851c1,0xba05c82e21708b825c0ae036c0b505a42d11684b415a06cc1650b245912c85641ae05682b21588ac2560ab03560aa85522a89542,0xd506a43511a84d416a074c1a50d246913485a41ce06683321988cc2660b303960ca86523289942ca0e3831a18c8c62630b183780,0xf017807b01d40e907443a11d04e817407981ca0e487223909c82e40f1838a1c48e22710b883b80da06c83621b08d826c0b603ac0,0x1e00e807203881c20e087023601a80d206883421a08b805a02c81620b085821e00e807203881c20e0fc03d01e40f107843c11e04,0x3601a80d206883421a08d026603281920c886423209700b405902c41610b045812b01540a905442a115049c04d026413109844c1,0x5282921488a42520a7013409904c426113049814b025412909444a125051c08d046423111848c13c01d00e407103841c10e04701,0x6823409a02cc06503241910c8464132058c0c506243111884c415c02d01640b105842c11604b015602a81520a885422a09502a60,0x8d046423111848c146062c11508a4451228514187043421910c48614305e00e807203881c20e087023809c02d806a03481a20d08,0xa445212905481a305142891444a2151067013409904c426113049814c065812a09484a22509282940c9824a1248922490a4831c0,0xc506243111884c4162070c1850c246113085841b805a02c81620b085822c09602b00d602a81520a885422a09502a80d302941490,0x6403101840c1f007403901c40e107043811c04e017007601a80d206883421a08d02680b403980ca06483221908c82640b2038c0,0x1840c106043011600a805202881420a08502260128092048824212087003401900c406103041810b005402901440a105041c00d0,0x3201880c206083021808c025802a01480a205082821408a024c0250124091048424112048c045022411108844411c00d00640310,0x5802a01480a205082821408a02500a6012809204882421208902480a301140890444221110488143021410908444212104e00680,0x900c6022811208884422209102880c302141090844421210508183041420910448214105c00d006403101840c106043011804c01,0x1c00d006403101840c106043011804c016006c01500a405102841410a0450128054019804a024812209084822409202]),(selectMasks 0x3ffffffffbf9fc7f0fe0 initialPairs)⟩
private def t2 := readTree 90 0x27a000a7900067880017880197840197820198db1001db0801db0401db40015b2000db1000571002570802570402574001572000d710004f1002cf0802cf0402f9ce4001ce2000ce1007ce080dae080e7e0006bc8002bc4001bc20007c20067c10067c0806ba8002ba4001ba2000f3b42011b41011b50005b48003b44001ac4007ac2007ac1007ad0005ac8003ac40019c40099c20099c10099d0005e7a8800398800f98400f98200f9a000b990007988003588017584017582016f8003b72000b71000770800370401fcf94001792000f910007510027508027504026f0002f64001762000f610006e1002ee0802ee0402f54001752000f9fa0008f60003f88002f84001f82000f42003f41003f40803ee0004f48002f44001f42000ec2004ec1004ec0804f28b88010b84010b82010ba0008b90004b880007880147840147820147a000879000478800078401c78203789e40011e20009e10001e08039d08041d04041d40011d20009d10001b10019b08019b04019b40011b20009b10007949c80029c40009c200e9c101a5c101ca56840216820216a000969000568800158800d58400d58200d5a00095900055880013880113840113820113a000bcb51000331001b30801b30401b34001332000b310002b1002ab0802ab04029f00072e40012e2000ae10002e0803f97280027240017220006a20046a10046a08045e00056c80026c40016c20005c20055c10055c08056a80026a4001f2f40010ec0006f10004f08002f04000e84006e82006e81006dc0008e90004e88002e84000d84008d82008d81009e658800e58400e58200e5a000a5900065880023880123840123820123a000a39000638800138801938401938201bcd32000d310004b1002cb0802cb0402af00034e40014e2000ce10002e10032e08032e04034d40014d2000cd100079aa08049e0005ac8002ac4001ac20009c20059c10059c0805aa8002aa4001aa2000a62003a61003a60803a68002f36840076820076810075c0009690005688003684001584009582009581009650005648003644001544009542009e728800318800f18400f18200f1a000b19000718800318401f182036982039f0001ad8000ee2000ae10006e08003ce94001692000e91000651002650802650402570007664001662000e61000660803e50804650404654001652000f9da0008d60003d88002d84001d82000d42003d41003d40803ce0004d48002d44001d42000cc2004cc1004cc0804f3c82007c81007ac000bc90005c88003c84001a8400ba8200ba8100bc50005c48003c44001a4400ba4200ba4100be7d0000fb00013a80013c2000bc10007c08003a08013a04013a0201370001798000fa2000ba10007a0800390800fcc588400788200788100789000588800388400188200f84201184101185000584800384400184200f84101bc782000b81000780800340801740401740201742000b41000740800320801320401320201322000b210007208003ca44200344100344080344800244400144200044100742100842080842800242400142200042100742080de2c10004c08002c04000a0400aa0200aa0100aa10004a08002a04000904008902008901008910004908002904001e610800e10400e10200e12000a11000610800110801910401910201a0a000a09000608800108801908401908201bcd04001502000d01000481002c80802c80402c84001482000c81000441002440802440402444001442000c4100079111101111110217b6a594880c795364b63845aa564739945387632896a72347a95841224001222000a21000220803a1608002604001602000502005501005508002504001502000482004481004488002484001482000442003441003f2a0a000a09000608800208401d0a508400708200708100709000508800308400108200ee682000a81000680800240801640401640201642000a41000640800220801220401220201222000a210006208003c91111111101895ad24b8804530dcabb4ad4234a42bd2c0ba34a1bb0ac1c4b23e141000540800340400120400b20100b21000520800320400110400910100911000510800310400090409b081007e408888880c449015e626ace1915e1451da4e9c551992685d58a291d6589d0a08002a04001a02000902005901005908002904001902000882004881004888002884001882000881007481009f2aa866666064265960974152f0d633082ecb0e2d248ed242b0c30e492c8aec424001422000c21000220823a20804a9a08002a04001a02000902005900805908002904001902000882004880804888002884001882000842003840803f2666066660842714f2d1216e502caac34e504ae330d432c4ae964a68cb42ec2608002604001602000502005508002504001502000482004488002484001482000b29424001422000c21000411024410824414001412000c1100041510109025504001502000d01000481002c80802c80402c84001482000c81000441002440802440402444001442000c4100079022222204132706798ac84a3715163a587b9813564569173518a23956274220401220201088011a11a3311a028b88343e54494d0b239b5d389258c9932cb522e591d3c21be0aa62a8e2eed2328c070e4af72190065508ca3596c494c8503693142a4c58a32e90441082409504209909000508800264000c9149156491a609180d84416e6a15cdd86890a696d9d306de161f255a630aa1c5228a0800290800590100590080590800288800488100488080488800248804b88084a484049c2440440930c6506a2214ea70c32c30ea6b2c4e8f522f52a48ce64d02509000508800308400066adea8ca54e7220c85d4c841a712a622dc0186d508d50b24c4d5271c899d28545ec72a1238a08002a04001904005900805908002904001884004880804888002884001484047482046c28808880a264292d040ef426c50d26250eb04e2c6b4c68f307148ed4504001502000d01000481002c84001482000c81000441002444001442000c41000241004e15555555004321036a2918a26473794162868743914713286a789876c1304001302000a82002a84001282000a944444aaa32ac9b329658286573765b3201c974a890870637c9b852b83c7b156c2939a842c74a165b4a20001d84445f12ede94e9d9525d950d520b298c062ea61c96a46d9d26cc56c329282e4e5b008d50270491000490800290400088400688200689000488800288400088200f2612000a110006108001108019104019820009810005808001408015404015420009410005408001208011204013cd04001502000d01000481002c80802c84001482000c81000441002440802444001442000c41000421001c20801f9886f3086ed16444486ea4ab533366866002d2ad2474904ae2c6982d0ef8d5168af563910392764b33c003 []
private def s1 : State := ⟨[63],(readVec13 [0x7c23e09f02f607a83d21e88f427a0bb81da0ec87623b09d82de06e83721b88dc26e0af817a0bc85e22f097827e03e81f20f887c2,0xbc45e12f05781bb05d42e91744ba15d06dc16d0b645b12d856c1af05742b915c4ae157067c13d09e44f127853c17e03e81f20f88,0xe647313985cc1de06e83721b88dc26e0b703b60da86d23689b42da0eb835a1ac8d626b0b5839e0ce867233899c2ce0df02f41790,0xf847c13e05f01f607a83d21e88f427a0bd03e60f287923c89e42f20f703b41d90ec47613b05d81eb07543a91d44ea175079c1cd0,0x3c41e10f047813b01d40e907443a11d04dc06d03641b10d846c12f01740b905c42e117047c03d01e40f107843c1fc07d03e41f10,0x6643311984cc15e02e81720b885c22e09702b605a82d21688b425a0ab815a0ac85622b095829e04e827213889c24e09f00f40790,0x7843c11e04f017603a81d20e887423a09d02e607283921c88e42720b701b40d906c43611b04d816b03541a90d446a135059c0cd0,0xa62530a9833c09d04e427113849c14e066c13509a44d126853419704b425912c49614b063c11d08e447123851c17c03d01e40f10,0xb825c0ae036c0b505a42d11684b415a06cc1650b245912c85641ae05682b21588ac2560ab03560aa85522a89542aa0d3829a14c8,0xd416a074c1a50d246913485a41ce06683321988cc2660b303960ca86523289942ca0e3831a18c8c62630b183780ba05c82e21708,0xe907443a11d04e817407981ca0e487223909c82e40f1838a1c48e22710b883b80da06c83621b08d826c0b603ac0d506a43511a84,0x1c20e087023601a80d206883421a08b805a02c81620b085821e00e807203881c20e0fc03d01e40f107843c11e04f017807b01d40,0x3421a08d026603281920c886423209700b405902c41610b045812b01540a905442a115049c04d026413109844c11e00e80720388,0x520a7013409904c426113049814b025412909444a125051c08d046423111848c13c01d00e407103841c10e047013601a80d20688,0x6503241910c8464132058c0c506243111884c415c02d01640b105842c11604b015602a81520a885422a09502a605282921488a42,0x8c146062c11508a4451228514187043421910c48614305e00e807203881c20e087023809c02d806a03481a20d086823409a02cc0,0xa305142891444a2151067013409904c426113049814c065812a09484a22509282940c9824a1248922490a4831c08d04642311184,0xc4162070c1850c246113085841b805a02c81620b085822c09602b00d602a81520a885422a09502a80d302941490a445212905481,0xf007403901c40e107043811c04e017007601a80d206883421a08d02680b403980ca06483221908c82640b2038c0c506243111884,0x1600a805202881420a08502260128092048824212087003401900c406103041810b005402901440a105041c00d006403101840c1,0x3021808c025802a01480a205082821408a024c0250124091048424112048c045022411108844411c00d006403101840c10604301,0x5082821408a02500a6012809204882421208902480a301140890444221110488143021410908444212104e006803201880c20608,0x8884422209102880c302141090844421210508183041420910448214105c00d006403101840c106043011804c015802a01480a20,0xd006403101840c106043011804c016006c01500a405102841410a0450128054019804a024812209084822409202900c602281120,0x1c00]),(selectMasks 0x3ffffffffbf9fc7f0fe0 initialPairs)⟩
private def t1 := readTree 11 0x3e80023e40013e20003e10073e080d52dc4008dc2008dc1008dd0004dc8002dc4000bc400abc200abc100abd0004bc8002bc4000bc200ebc101a7c101de5f20009f10005f08001f0401de84021e82021ea0009e90005e88001d8800dd8400dd8200dda0009d90005d88003ca006a0a000a09000608800208401e0820354c41002440802440402444001442000c41000421001c20801c20401c24001422000c21000420803c1080441040479c08002c04001c02000c01007c0080da0080ea08002a04001a02000902005901005900805908002904001902000f32648420c861cc9c18d8414c842d2a61d950c04ab0d96a1c0a1f2a4c69a56081e96585659f248 []
private def s0 : State := ⟨[63],(readVec13 [0x7c13e05ec0f507a43d11e84f417703b41d90ec47613b05bc0dd06e43711b84dc15f02f41790bc45e12f04fc07d03e41f10f847c1,0xbc25e0af03760ba85d22e89742ba0db82da16c8b625b0ad835e0ae85722b895c2ae0cf827a13c89e24f0a782fc07d03e41f10f84,0xe62730b983bc0dd06e43711b84dc16e076c1b50da46d13685b41d706b43591ac4d616b073c19d0ce467133859c1be05e82f21788,0xf827c0be03ec0f507a43d11e84f417a07cc1e50f247913c85e41ee07683b21d88ec2760bb03d60ea87523a89d42ea0f3839a1cc8,0x3c21e08f027603a81d20e887423a09b80da06c83621b08d825e02e81720b885c22e08f807a03c81e20f08783f80fa07c83e21f08,0x6623309982bc05d02e41710b845c12e056c0b505a42d11684b415702b41590ac45612b053c09d04e427113849c13e01e80f20788,0x7823c09e02ec07503a41d10e847413a05cc0e507243911c84e416e03681b20d886c23609b02d606a83521a88d426a0b3819a0cc8,0xa6153067813a09c84e227093829c0cd826a13489a24d0a6832e09684b225892c2960c7823a11c88e2470a382f807a03c81e20f08,0xb815c06d816a0b485a22d09682b40d982ca1648b22590ac835c0ad05642b11584ac15606ac1550aa45512a85541a7053429914c4,0xd40e9834a1a48d22690b4839c0cd06643311984cc166072c1950ca46513285941c7063431918c4c616306f01740b905c42e11704,0xe887423a09d02e80f303941c90e447213905c81e307143891c44e217107701b40d906c43611b04d816c07581aa0d486a23509a82,0x1c10e046c03501a40d106843411700b405902c41610b043c01d00e407103841c1f807a03c81e20f087823c09e02f00f603a81d20,0x3411a04cc06503241910c846412e01680b205882c21608b025602a81520a885422a093809a04c826213089823c01d00e40710384,0x4e026813209884c226093029604a825212889424a0a3811a08c846223091827803a01c80e207083821c08e026c03501a40d10684,0x6483221908c82640b1818a0c486223109882b805a02c81620b085822c09602ac05502a41510a845412a054c0a505242911484a41,0x8c0c5822a11488a2450a2830e086843221890c2860bc01d00e407103841c10e047013805b00d406903441a10d046813405980ca0,0xa285122889442a20ce026813209884c22609302980cb025412909444a12505281930494249124492149063811a08c84622309182,0xc40e1830a1848c22610b083700b405902c41610b045812c05601ac05502a41510a845412a05501a605282921488a42520a903460,0xe807203881c20e087023809c02e00ec03501a40d106843411a04d016807301940c906443211904c8164071818a0c486223109882,0x1500a405102841410a044c025012409104842410e006803201880c206083021600a805202881420a083801a00c80620308183e00,0x3011804b005402901440a1050428114049804a0248122090848224091808a044822211088823801a00c806203081820c086022c0,0x5042811404a014c0250124091048424112049014602281120888442220910286042821210888424209c00d006403101840c10604,0x88444122051018604282121088842420a1030608284122089042820b801a00c806203081820c086023009802b005402901440a10,0xc806203081820c086023009802c00d802a01480a205082821408a02500a803300940490244121090448124052018c04502241110,0x3801a00]),(selectMasks 0x3ffffffffbf9fc7f0fe0 initialPairs)⟩
private def t0 := readTree 36 0x400d624001622000e21000620803e10804614001612000e11000610803c9e08002e04001e02000d02005d01005d08002d04001d02000c82004c81004c88002c84001c82000c42003c41003f290a000909000508800108401d0a84001282000a81000241002240802244001242000a41000221001a20801a24001222000a21000220803a1080479848002844001842000442006441006828002824001822000422006421006608002604001602000502005501005f341000540800340400120400b20200b210005208003204001104009102009110005108003104001084007082007e48888488888840ad28e6e1459e0e5a95a960dd165920dc1e1518cc1d952131e84c10004c08002c04000a0400aa10004a08002a04000904008910004908002904000884006890004888002884001e5411005c14001412000c110002150900050880030840006682000a81000680800240801640401642000a41000640800220801220401222000a21000620800210800e10400fc99989999988119534ac58a53c2a1343493a2bab2144c823b2c02c49e239141000540800320800b20200b21000520800310800910200911000510800290801908200784ccccccc4088e6205ea45951ca2541891e11ca56999d60c1518e91a84420091341000540800320800b20200b210005208003108009102009110005108003088007082007090005088002888015e51105111040c92966a1c598a0e55d64a0dd8c1d8a160d5a418951edb04c10004c08002a0800aa10004a08002908008910004908003055543d503b5adcb1acbb1ac221a3b190add5cca41213e05d2c31e458498c023e2a64809b83034b0222000eccccaaaa88886666210840c6ac8a7725914f45912f7156e592a6d2f564f70c0000010a221899990bd90c510c3e6444b2dd0249a5d490daa3d09559aa42be5bc5283394029cb091080004a21003304001302000b01000281002a84001282000a81000241002244001242000a41000221001a24001222000f9a08002a04001a02000902005908002904001902000882004888002884001882000842003848002844001842000f319d159d14ccd59d2666221d18408c6644ee99cae951c2e90941689add6309b0e622a18 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem v0 : Valid 4 2 s0 := by
  have h4 : Valid 4 2 s4 := checked (dict := table) (targets := []) dictProof t4 s4 (by decide +kernel) (knownNil 4 2)
  have h3 : Valid 4 2 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 4 2))
  clear h4
  have h2 : Valid 4 2 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 4 2))
  clear h3
  have h1 : Valid 4 2 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 4 2))
  clear h2
  have h0 : Valid 4 2 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 4 2))
  clear h1
  exact h0
end SupportCertW13_H1

open SupportCertW13_H1 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H1 : startFixedOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hle6 hhas
  exact SupportCertW13_H1.solveH1 _ initialCheck_H1 SupportCertW13_H1.v0 L hsize hlin hle6 hL3 hhas
