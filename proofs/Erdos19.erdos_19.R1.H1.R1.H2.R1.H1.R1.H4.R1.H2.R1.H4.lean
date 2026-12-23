import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Step H4 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1: a complete linear space on 11 points, a 5-point line `b`, all other lines of at most 4 points and one of them of 4 points, every point of `b` on at most two 3-point lines and one on exactly two, and some 3-point line missing `b`, has a proper colouring of its
intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. `E19C`: class-restricted catalogs. A
class is cut out by a part closed under subfamilies, checked on every candidate (`E19C.okD`), and a
part closed under adding lines, reached by witness lines added first in a fixed role order
(`E19C.pre_chain`). Here: at most two 3-point lines through a point of `b`, checked on every candidate; witness lines: a 4-point line, two 3-point lines through one point of `b`, and one missing `b`. Each catalog row is checked by the kernel (`decide +kernel`); the
covering hypothesis is not used.
-/

-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)


open Finset

namespace E19Catalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

/-- Following one transition per large support reaches a relabeling of the entire family. -/
theorem reaches_large_family {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n)))
    (large : ∀ B ∈ J, 3 ≤ B.card)
    (linear : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = J.image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := initial
    exact ⟨i, Equiv.refl _, by simpa using hi⟩
  | @insert B J hBJ ih =>
    have sub : J ⊆ insert B J := Finset.subset_insert _ _
    obtain ⟨i,e,hi⟩ := ih (fun U hU => large U (sub hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      exact linear B (Finset.mem_insert_self ..) V (sub hV) (fun h => hBJ (h ▸ hV))
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- Certified coverage and proper colorings of the catalog states imply a proper coloring
of all intersecting supports in every linear family of supports of size at least two. -/
theorem color_of_catalog {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := H.filter (fun A => 3 ≤ A.card)
  obtain ⟨i,e,hi⟩ := reaches_large_family states initial step J
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun A hA B hB => linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog

open Finset
namespace E19Mask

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
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]

theorem power_of_two_iff {n : ℕ} (A : Finset (Fin n)) :
    (encode A).isPowerOfTwo ↔ A.card = 1 := by
  constructor
  · rintro ⟨k,hk⟩
    rw [← count_encode,hk,count,Nat.bitIndices_two_pow]
    rfl
  · intro h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact ⟨i.val,by simp [encode]⟩

theorem two_le_iff {n : ℕ} (A : Finset (Fin n)) :
    2 ≤ A.card ↔ (encode A &&& (encode A - 1)) ≠ 0 := by
  by_cases hz : encode A = 0
  · have he := (encode_eq_zero A).mp hz
    simp [he,encode]
  · rw [ne_eq,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz,power_of_two_iff]
    have ha : A.card ≠ 0 := fun h => hz ((encode_eq_zero A).mpr (card_eq_zero.mp h))
    omega

theorem two_le_inter_iff {n : ℕ} (A B : Finset (Fin n)) :
    2 ≤ (A ∩ B).card ↔
      ((encode A &&& encode B) &&& ((encode A &&& encode B) - 1)) ≠ 0 := by
  rw [two_le_iff,encode_inter]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

theorem equiv_of_range_image {n : ℕ} (pos : ℕ → ℕ)
    (h : (range n).image pos = range n) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos i.val = (e i).val := by
  have bound (i : Fin n) : pos i.val < n := mem_range.mp
    (h ▸ mem_image_of_mem pos (mem_range.mpr i.isLt) : pos i.val ∈ range n)
  let f (i : Fin n) : Fin n := ⟨pos i.val,bound i⟩
  have surj : Function.Surjective f := by
    intro j
    have hj : j.val ∈ (range n).image pos := h.symm ▸ mem_range.mpr j.isLt
    obtain ⟨i,hi,eq⟩ := mem_image.mp hj
    exact ⟨⟨i,mem_range.mp hi⟩,Fin.ext eq⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,fun _ => rfl⟩

end E19Mask

open Finset
namespace E19Mask

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k+1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨i,hi,h1,h2⟩|hk)
        · exact ⟨i,by omega,h1,h2⟩
        · exact ⟨k,by omega,h,hk⟩
      · rintro ⟨i,hi,h1,h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact Or.inl ⟨i,hi,h1,h2⟩
        · exact Or.inr h2
    · rw [if_neg h,ih]
      constructor
      · rintro ⟨i,hi,h1,h2⟩
        exact ⟨i,by omega,h1,h2⟩
      · rintro ⟨i,hi,h1,h2⟩
        have ne : i ≠ k := fun eq => h (eq ▸ h1)
        exact ⟨i,by omega,h1,h2⟩

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have bits (A : Finset (Fin n)) :
      (A.fold (fun a b : ℕ => a ||| b) 0 (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
      simp
  rw [testFast,permute,bits]
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  · rintro ⟨i,hi,h2⟩
    exact ⟨i.val,i.isLt,(mem_filter.mp hi).2,h2⟩

def clear (m : ℕ) : ℕ := m &&& (m-1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega

theorem clear_twice_test (m : ℕ) : (clear (clear m) != 0) = decide (3 ≤ count m) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,decide_eq_true_eq,ne_eq,← count_zero_iff,count_clear,count_clear]
  omega

end E19Mask

namespace E19Cert

structure Row where
  blocks : List Nat
  groups : List (List Nat)
  extensions : List (Nat × Nat × Nat)
deriving Inhabited

def state (n : ℕ) (row : Row) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (E19Mask.decode n)

def bounded (n : ℕ) (row : Row) : Bool := row.blocks.all (· < 2^n)

def pos (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19Mask.count (b &&& u) ≤ 1)

def candidates (n : ℕ) (row : Row) : List Nat :=
  (List.range (2^n)).filter (fun b => 3 ≤ E19Mask.count b && fits row.blocks b)

def entryOK (n : ℕ) (rows : Array Row) (row : Row) (t : Nat × Nat × Nat) : Bool :=
  let (b,j,w) := t
  match rows[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permute n (pos w))
    permOK n w && mapped.all dst.blocks.contains && dst.blocks.all mapped.contains

def transitionsOK (n : ℕ) (rows : Array Row) (row : Row) : Bool :=
  row.extensions.map Prod.fst == candidates n row && row.extensions.all (entryOK n rows row)

end E19Cert

open Finset

namespace E19Cert

def colorOK (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits row.blocks pair) || assigned pair)

theorem row_colored {n : ℕ} (hn : 0 < n) (row : Row) (hb : bounded n row = true)
    (hc : colorOK n row = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19Catalog.eligible (state n row) A →
      E19Catalog.eligible (state n row) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,blocks⟩,pairs⟩ := hc
  have bound : ∀ u ∈ row.blocks, u < 2^n := by
    simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : E19Catalog.eligible (state n row) A) :
      ∃ g ∈ row.groups, E19Mask.encode A ∈ g := by
    have casted : (row.groups.any fun g => g.contains (E19Mask.encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [E19Mask.encode_decode (bound u inList)]
        exact blocks u inList
      · obtain ⟨i,j,lt,eq⟩ := (E19Mask.pair_mask_iff A).mp hpair
        have fit : fits row.blocks (E19Mask.encode A) = true := by
          simp only [fits,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : E19Mask.decode n u ∈ state n row :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq,fit] at checked
        simpa using checked
    simpa only [List.any_eq_true,List.contains_iff_mem] using casted
  let atColor (A : Finset (Fin n)) (i : Fin n) :=
    ∃ h : i.val < row.groups.length, E19Mask.encode A ∈ row.groups[i.val]'h
  have colorExists (A) (hA : E19Catalog.eligible (state n row) A) : ∃ i, atColor A i := by
    obtain ⟨g,hg,ha⟩ := covered A hA
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj.trans_le size⟩,hj,eq ▸ ha⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : E19Catalog.eligible (state n row) A then (colorExists A h).choose else ⟨0,hn⟩
  have assigned (A) (h : E19Catalog.eligible (state n row) A) : atColor A (c A) := by
    simpa only [c,dif_pos h] using (colorExists A h).choose_spec
  refine ⟨c,?_⟩
  intro A B a b ne meet eq
  obtain ⟨ha,haMem⟩ := assigned A a
  have bh : atColor B (c A) := eq ▸ assigned B b
  obtain ⟨_,hbMem⟩ := bh
  have pair := clean _ (List.getElem_mem ha) _ haMem _ hbMem
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (E19Mask.encode_injective h)) ((E19Mask.inter_nonzero_iff A B).mpr meet)

end E19Cert

open Finset
namespace E19Cert

private theorem witness_equiv {n w : ℕ} (ok : permOK n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  simp only [permOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  let f (i : Fin n) : Fin n := ⟨pos w i.val,(ok _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : pos w i.val = pos w j.val := congrArg Fin.val he
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).resolve_right (fun h => h eq))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun _ => rfl⟩

private theorem row_step {n : ℕ} (rows : Array Row) (i : Fin rows.size)
    (hb : bounded n rows[i] = true) (ok : transitionsOK n rows rows[i] = true)
    (B : Finset (Fin n)) (large : 3 ≤ B.card)
    (linear : ∀ U ∈ state n rows[i], (B ∩ U).card ≤ 1) :
    ∃ (j : Fin rows.size) (e : Fin n ≃ Fin n),
      state n rows[j] = (insert B (state n rows[i])).image (Finset.map e.toEmbedding) := by
  classical
  let row := rows[i]
  have boundedB (u) (hu : u ∈ row.blocks) : u < 2^n := by
    exact of_decide_eq_true (List.all_eq_true.mp hb u hu)
  have fitsB : fits row.blocks (E19Mask.encode B) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have member : E19Mask.decode n u ∈ state n row :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have cards := linear _ member
    rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (boundedB u hu)] at cards
    exact decide_eq_true cards
  have cand : E19Mask.encode B ∈ candidates n row := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (E19Mask.encode_lt B),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa only [E19Mask.count_encode] using large),fitsB⟩⟩
  obtain ⟨entries,valid⟩ := Bool.and_eq_true_iff.mp ok
  change (row.extensions.map Prod.fst == candidates n row) = true at entries
  rw [← beq_iff_eq.mp entries] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  change entryOK n rows row (E19Mask.encode B,j,w) = true at check
  dsimp only [entryOK] at check
  split at check
  · contradiction
  · rename_i dst hd
    obtain ⟨hj,hdst⟩ := Array.getElem?_eq_some_iff.mp hd
    let idx : Fin rows.size := ⟨j,hj⟩
    have di : rows[idx] = dst := hdst
    obtain ⟨a,backward⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨pw,forward⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨e,hpos⟩ := witness_equiv pw
    refine ⟨idx,e,?_⟩
    rw [di]
    have decoder (u : ℕ) (hu : u ∈ E19Mask.encode B :: row.blocks) :
        E19Mask.decode n (E19Mask.permute n (pos w) u) = (E19Mask.decode n u).map e.toEmbedding := by
      have hlt : u < 2^n := (List.mem_cons.mp hu).elim
        (fun h => h ▸ E19Mask.encode_lt B) (boundedB u)
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode hlt] at eq
      rw [← eq,E19Mask.decode_encode]
    have seteq : insert B (state n row) =
        (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) := by
      simp [state,E19Mask.decode_encode]
    change state n dst = (insert B (state n row)).image (Finset.map e.toEmbedding)
    rw [seteq]
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      have hm' := List.contains_iff_mem.mp (List.all_eq_true.mp backward m (List.mem_toFinset.mp hm))
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm'
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := List.contains_iff_mem.mp
        (List.all_eq_true.mp forward _ (List.mem_map_of_mem hu'))
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

end E19Cert

namespace E19Cert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

def quickCandidates (n : ℕ) (row : Row) : List ℕ :=
  (List.range (1 <<< n)).filter (fun b =>
    E19Mask.clear (E19Mask.clear b) != 0 && quickFits row.blocks b)

def quickEntry (n : ℕ) (blocks : Array (List ℕ)) (row : Row) (t : ℕ × ℕ × ℕ) : Bool :=
  let (b,j,w) := t
  match blocks[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permuteFast n (pos w))
    permOK n w && mapped.all dst.contains && dst.all mapped.contains

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

def quick (n : ℕ) (blocks : Array (List ℕ)) (row : Row) : Bool :=
  let bound := row.blocks.all (· < (1 <<< n))
  let transitions := row.extensions.map Prod.fst == quickCandidates n row &&
    row.extensions.all (quickEntry n blocks row)
  (bound && transitions) && quickColor n row

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

private theorem quickCandidates_eq (n : ℕ) (row : Row) : quickCandidates n row = candidates n row := by
  simp only [quickCandidates,candidates,Nat.shiftLeft_eq,one_mul,E19Mask.clear_twice_test,quickFits_eq]

private theorem quickEntry_eq (n : ℕ) (rows : Array Row) (row : Row) (t : ℕ × ℕ × ℕ) :
    quickEntry n (rows.map Row.blocks) row t = entryOK n rows row t := by
  rcases t with ⟨b,j,w⟩
  have perm : E19Mask.permuteFast n (pos w) = E19Mask.permute n (pos w) :=
    funext (E19Mask.permuteFast_eq n (pos w))
  simp only [quickEntry,entryOK,Array.getElem?_map]
  cases h : rows[j]? <;> simp only [Option.map_none,Option.map_some,perm]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

theorem quick_eq (n : ℕ) (rows : Array Row) (blocks : Array (List ℕ)) (row : Row)
    (h : blocks = rows.map Row.blocks) :
    quick n blocks row = ((bounded n row && transitionsOK n rows row) && colorOK n row) := by
  subst blocks
  have agree : quickEntry n (rows.map Row.blocks) row = entryOK n rows row :=
    funext (quickEntry_eq n rows row)
  simp only [quick,bounded,transitionsOK,quickCandidates_eq,agree,quickColor_eq,Nat.shiftLeft_eq,one_mul]

end E19Cert

namespace E19Catalog

/-- Adding lines of size `3..M` one at a time to a reached family of at least two lines. -/
theorem reaches_from {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 2 ≤ (states i).card → 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (F0 : Finset (Finset (Fin n))) (h2 : 2 ≤ F0.card)
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have card2 : 2 ≤ (states i).card := by
      rw [hi, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact h2.trans (Finset.card_le_card Finset.subset_union_left)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) card2 sizeB smallB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- From the start transition of a line `b0` and one transition from a one-line state. -/
theorem reaches_two {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (K L1 H1 : ℕ)
    (start : ∀ B : Finset (Fin n), B.card = K → ∃ (j : ι) (e : Fin n ≃ Fin n),
      states j = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding))
    (step1 : ∀ (i : ι) (B : Finset (Fin n)), (states i).card ≤ 1 → L1 ≤ B.card → B.card ≤ H1 →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (b0 b1 : Finset (Fin n)) (h0 : b0.card = K) (l1 : L1 ≤ b1.card) (u1 : b1.card ≤ H1)
    (lin : (b1 ∩ b0).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = ({b0, b1} : Finset _).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨i,e,hi⟩ := start b0 h0
  have card1 : (states i).card ≤ 1 := by
    rw [hi, Finset.image_singleton, Finset.card_singleton]
  have fits : ∀ U ∈ states i, (b1.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    rw [hi, Finset.image_singleton, Finset.mem_singleton] at hU
    rw [hU, ← Finset.map_inter, Finset.card_map]
    exact lin
  obtain ⟨j,g,hj⟩ := step1 i (b1.map e.toEmbedding) card1 (by simpa using l1) (by simpa using u1) fits
  refine ⟨j, e.trans g, ?_⟩
  rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.pair_comm]
  simp only [Function.comp_def, Finset.map_map]
  rfl

/-- A reached relabeling of all large lines, with coloured states, colours the family. -/
theorem color_of_reached {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (reached : ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (H.filter (fun A => 3 ≤ A.card)).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨i,e,hi⟩ := reached
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog


namespace E19Mask

theorem count_mono {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    count a ≤ count b := by
  have ha := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := a))
  have hb := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := b))
  rw [count, count, ← ha, ← hb]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
  exact h j hj

end E19Mask

namespace E19B

open E19Cert

/-- Certificate rows stored in a Braun tree, so that row `k` is found in logarithmic time. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Row → Tree → Tree

def Tree.get : Tree → ℕ → Option Row
  | .leaf, _ => none
  | .node l v r, k =>
    if k == 0 then some v else if k % 2 == 1 then l.get (k / 2) else r.get (k / 2 - 1)

def Tree.all (p : Row → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.all p && p v && r.all p

theorem Tree.all_get {p : Row → Bool} :
    ∀ {T : Tree} {k : ℕ} {r : Row}, T.all p = true → T.get k = some r → p r = true
  | .leaf, _, _, _, h => by simp [Tree.get] at h
  | .node l v r', k, r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.get] at h
    split at h
    · cases h; exact ha.1.2
    · split at h
      · exact Tree.all_get ha.1.1 h
      · exact Tree.all_get ha.2 h

theorem Tree.all_node_of {p : Row → Bool} {l r : Tree} {v : Row} (hl : l.all p = true)
    (hv : p v = true) (hr : r.all p = true) : (Tree.node l v r).all p = true := by
  simp [Tree.all, hl, hv, hr]

/-- All masks below `2^i` (with `cur` on top) whose lines fit the blocks, by pruned search. -/
def gen (blocks : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | i+1, cur =>
    gen blocks i cur ++
      (if quickFits blocks (cur ||| (1 <<< i)) then gen blocks i (cur ||| (1 <<< i)) else [])

def clearN : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => clearN k (E19Mask.clear m)

/-- `lo ≤ |b| ≤ hi` for `1 ≤ lo`, by clearing low bits. -/
def isIn (lo hi b : ℕ) : Bool := clearN (lo-1) b != 0 && clearN hi b == 0

/-- Candidate lines of a row: sizes `L1..H1` from a one-line row, sizes `3..M` otherwise. -/
def cands (n L1 H1 M : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => if blocks.length ≤ 1 then isIn L1 H1 b else isIn 3 M b)

def bits (L : List ℕ) : ℕ := L.foldr (fun m acc => acc ||| (1 <<< m)) 0

def permFull (n w : ℕ) : Bool :=
  E19Mask.permuteFast n (pos w) ((1 <<< n) - 1) == (1 <<< n) - 1

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def rowQ (n L1 H1 M : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == cands n L1 H1 M row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

def startQ (n K : ℕ) (T : Tree) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryQ n T [])

theorem count_clearN (k m : ℕ) : E19Mask.count (clearN k m) = E19Mask.count m - k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [clearN, ih, E19Mask.count_clear]
    omega

theorem clearN_zero (k m : ℕ) : (clearN k m == 0) = decide (E19Mask.count m ≤ k) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem isIn_iff {lo hi b : ℕ} (hlo : 1 ≤ lo) :
    isIn lo hi b = true ↔ lo ≤ E19Mask.count b ∧ E19Mask.count b ≤ hi := by
  rw [isIn, clearN_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem testBit_bits (L : List ℕ) (m : ℕ) : (bits L).testBit m = true ↔ m ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons a L ih =>
    simp only [bits, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

theorem witness_full {n w : ℕ} (ok : permFull n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  have eq : E19Mask.permuteFast n (pos w) (2^n - 1) = 2^n - 1 := by
    simpa [permFull, Nat.shiftLeft_eq] using ok
  have key (j : ℕ) : (∃ i < n, pos w i = j) ↔ j < n := by
    have h := E19Mask.testFast n (pos w) (2^n-1) j
    rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    rw [h]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,by rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi,he⟩
    · rintro ⟨i,hi,_,he⟩
      exact ⟨i,hi,he⟩
  have bound (i : Fin n) : pos w i.val < n := (key _).mp ⟨i, i.isLt, rfl⟩
  let f (i : Fin n) : Fin n := ⟨pos w i.val, bound i⟩
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,he⟩ := (key j.val).mpr j.isLt
    exact ⟨⟨i,hi⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩, fun _ => rfl⟩

theorem quickFits_mono {blocks : List ℕ} {a b : ℕ} (hb : quickFits blocks b = true)
    (h : ∀ j, a.testBit j = true → b.testBit j = true) : quickFits blocks a = true := by
  rw [quickFits_eq] at hb ⊢
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  intro u hu
  refine le_trans (E19Mask.count_mono ?_) (hb u hu)
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj ⊢
  exact ⟨h j hj.1, hj.2⟩

theorem mem_gen (blocks : List ℕ) (i : ℕ) : ∀ (cur m : ℕ), (∀ j < i, cur.testBit j = false) →
    m < 2^i → quickFits blocks (cur ||| m) = true → cur ||| m ∈ gen blocks i cur := by
  induction i with
  | zero =>
    intro cur m _ hm _
    have : m = 0 := by simpa using hm
    subst this
    simp [gen]
  | succ i ih =>
    intro cur m hc hm hf
    have hr : m % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have high (j : ℕ) (hj : i < j) : m.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj))
    simp only [gen, List.mem_append]
    by_cases hbit : m.testBit i = true
    · right
      have eq : cur ||| m = (cur ||| 1 <<< i) ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h, h.ne']
        · simp [hbit]
        · simp [Nat.lt_asymm h, h.ne, high j h]
      have hf' : quickFits blocks (cur ||| 1 <<< i) = true := by
        refine quickFits_mono hf ?_
        intro j hj
        rw [eq, Nat.testBit_or, hj, Bool.true_or]
      rw [if_pos hf', eq]
      refine ih _ _ ?_ hr (eq ▸ hf)
      intro j hj
      simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, hc j (by omega)]
      simp [hj.ne']
    · left
      have eq : cur ||| m = cur ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h]
        · simp [hbit]
        · simp [Nat.lt_asymm h, high j h]
      rw [eq]
      exact ih _ _ (fun j hj => hc j (by omega)) hr (eq ▸ hf)

theorem mem_gen_zero {blocks : List ℕ} {n m : ℕ} (hm : m < 2^n) (hf : quickFits blocks m = true) :
    m ∈ gen blocks n 0 := by
  have h := mem_gen blocks n 0 m (fun j _ => Nat.zero_testBit j) hm (by rwa [Nat.zero_or])
  rwa [Nat.zero_or] at h

/-- The rows stored in the tree. -/
def InTree (T : Tree) := {r : Row // ∃ k, T.get k = some r}

theorem entry_sound {n : ℕ} {T : Tree} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryQ n T blocks (b,j,w) = true) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n), state n d.val =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryQ at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨⟨dst,j,hd⟩,e,?_⟩
    have decoder (u : ℕ) (hu : u ∈ b :: blocks) :
        E19Mask.decode n (E19Mask.permuteFast n (pos w) u) =
          (E19Mask.decode n u).map e.toEmbedding := by
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode (hb u hu)] at eq
      rw [E19Mask.permuteFast_eq, ← eq, E19Mask.decode_encode]
    change dst.blocks.toFinset.image (E19Mask.decode n) = _
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

theorem fits_of_linear {n : ℕ} {blocks : List ℕ} (bound : ∀ u ∈ blocks, u < 2^n)
    (B : Finset (Fin n))
    (linear : ∀ U ∈ (blocks.toFinset.image (E19Mask.decode n)), (B ∩ U).card ≤ 1) :
    quickFits blocks (E19Mask.encode B) = true := by
  rw [quickFits_eq]
  apply List.all_eq_true.mpr
  intro u hu
  have cards := linear _ (mem_image_of_mem _ (List.mem_toFinset.mpr hu))
  rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cards
  exact decide_eq_true cards


theorem state_card {n : ℕ} {row : Row} (nd : row.blocks.Nodup)
    (bound : ∀ u ∈ row.blocks, u < 2^n) : (state n row).card = row.blocks.length := by
  rw [state, Finset.card_image_of_injOn, List.toFinset_card_of_nodup nd]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [← E19Mask.encode_decode (bound a ha), ← E19Mask.encode_decode (bound b hb)]
  exact congrArg E19Mask.encode h

theorem tree_step {n L1 H1 M : ℕ} {T : Tree} (hL1 : 1 ≤ L1)
    (hall : T.all (rowQ n L1 H1 M T) = true) (i : InTree T) (B : Finset (Fin n))
    (sel : if (state n i.val).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have card := state_card (of_decide_eq_true nd) bound
  have fitsB := fits_of_linear bound B linear
  have cand : E19Mask.encode B ∈ cands n L1 H1 M row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    show (if row.blocks.length ≤ 1 then isIn L1 H1 (E19Mask.encode B)
      else isIn 3 M (E19Mask.encode B)) = true
    change (if (state n row).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M) at sel
    rw [card] at sel
    split_ifs at sel ⊢
    · rw [isIn_iff hL1, E19Mask.count_encode]; exact sel
    · rw [isIn_iff (by norm_num), E19Mask.count_encode]; exact sel
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [state, E19Mask.decode_encode]

theorem tree_start {n K : ℕ} {T : Tree} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startQ n K T ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ [E19Mask.encode B], u < 2^n := fun u hu =>
    (List.mem_singleton.mp hu) ▸ E19Mask.encode_lt B
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [E19Mask.decode_encode]

/-- Colouring from a checked bounded catalog. The family has a line `A0` of size `K`; its other
large lines have size at most `M`; either it has no other large line, or it has one, `A1`, of
size `L1..H1` (the first line added after `A0`). -/
theorem solve2 {n K L1 H1 M : ℕ} (hn : 0 < n) (hK : 3 ≤ K) (hL1 : 3 ≤ L1) (T : Tree)
    (ext : List (ℕ × ℕ × ℕ))
    (hall : T.all (rowQ n L1 H1 M T) = true) (hstart : startQ n K T ext = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin n)) (hA0 : A0 ∈ H) (cA0 : A0.card = K)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ M)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ L1 ≤ A1.card ∧ A1.card ≤ H1) ∨
      (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have start := fun B hB => tree_start (T := T) (by omega) hstart B hB
  have colored : ∀ i : InTree T, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
    intro ⟨row,k,hk⟩
    have q := Tree.all_get hall hk
    simp only [rowQ, Bool.and_eq_true] at q
    obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
    refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
    simpa [bounded, Nat.shiftLeft_eq] using hb
  apply E19Catalog.color_of_reached (fun i : InTree T => state n i.val) colored H size linear
  have mem0 : A0 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA0, by omega⟩
  rcases first with ⟨A1, hA1, ne, l1, u1⟩ | none
  · have mem1 : A1 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA1, by omega⟩
    have two := E19Catalog.reaches_two (fun i : InTree T => state n i.val) K L1 H1 start
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_pos c]; exact ⟨l,u⟩) f)
      A0 A1 cA0 l1 u1 (linear A1 hA1 A0 hA0 ne)
    let R := ((H.filter (fun A => 3 ≤ A.card)).erase A0).erase A1
    have eq : ({A0, A1} : Finset (Finset (Fin n))) ∪ R = H.filter (fun A => 3 ≤ A.card) := by
      ext A
      simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ((rfl|rfl)|⟨_,_,h⟩)
        · exact mem0
        · exact mem1
        · exact h
      · intro h
        by_cases h0 : A = A0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : A = A1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨h1, h0, h⟩
    rw [← eq]
    refine E19Catalog.reaches_from (fun i : InTree T => state n i.val) M
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_neg (by omega)]; exact ⟨l,u⟩) f)
      {A0, A1} (Finset.card_pair ne.symm).ge two R ?_ ?_ ?_ ?_
    · intro B hB
      simp only [R, Finset.mem_erase] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h|h)
      · exact hB.2.1 h
      · exact hB.1 h
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact hB.2.2.2
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact rest B hB.2.2.1 hB.2.1 hB.2.2.2
    · rw [eq]
      intro A hA B hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
  · have eq : H.filter (fun A => 3 ≤ A.card) = {A0} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hA, h3⟩
        by_contra h
        have := none A hA h
        omega
      · rintro rfl
        exact ⟨hA0, by omega⟩
    rw [eq]
    exact start A0 cA0

/- Packed certificate rows: a row is one natural number (see the generator notes). -/

def takeN (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, y => y % (1 <<< w) :: takeN w k (y >>> w)

def pairsOf (n : ℕ) (blocks : List ℕ) : List ℕ :=
  (List.range n).flatMap fun j => ((List.range j).filter fun i =>
    quickFits blocks ((1 <<< i) ||| (1 <<< j))).map fun i => (1 <<< i) ||| (1 <<< j)

def addAt (a : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, g :: gs => (a :: g) :: gs
  | k+1, g :: gs => g :: addAt a k gs

def assign : List ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | [], _, gs => gs
  | a :: as, x, gs => assign as (x >>> 4) (addAt a (x % 16) gs)

def digitSum : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, k+1 => w % 16 + digitSum (w >>> 4) k

def fullW (n w : ℕ) : ℕ := w ||| ((n * (n-1) / 2 - digitSum w (n-1)) <<< (4*(n-1)))

def exts (n jb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k+1, y => (y % (1 <<< n), (y >>> n) % (1 <<< jb),
      fullW n ((y >>> (n+jb)) % (1 <<< (4*(n-1))))) :: exts n jb k (y >>> (5*n + jb - 4))

def unpackAux (n jb nb ne y : ℕ) : Row :=
  ⟨takeN n nb y,
    assign (takeN n nb y ++ pairsOf n (takeN n nb y)) ((y >>> (n*nb)) >>> (ne*(5*n+jb-4)))
      (List.replicate n []),
    exts n jb ne (y >>> (n*nb))⟩

def unpack (n jb x : ℕ) : Row := unpackAux n jb (x % 32) ((x >>> 5) % 256) (x >>> 13)

end E19B

namespace E19C

open E19Cert E19B

/- Class-restricted catalogs. A leaf class is `D ∧ Up`: `D` (bounds on the number of 3-lines
through a point of a `K`-line, and on the number of 3-lines missing a `K`-line) is closed under
taking subfamilies and relabelings; `Up` is reached by a short chain of witness lines added first
(prefix rows, kept in role order). Main rows need transitions only for candidates whose addition
keeps `D`. -/

def badS (n K s : ℕ) (L : List ℕ) : Bool :=
  (List.range n).any fun x =>
    (L.any fun a => isIn K K a && a.testBit x) &&
      decide (s < (L.filter fun a => isIn 3 3 a && a.testBit x).length)

def badF (K f : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (f < (L.filter fun a => isIn 3 3 a && (a &&& A) == 0).length)

def badT (n K t : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (t < ((List.range n).filter fun x => A.testBit x &&
      decide (2 ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length)).length)

def okD (n K s f t : ℕ) (L : List ℕ) : Bool := !badS n K s L && !badF K f L && !badT n K t L

def candsD (n K M s f t : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => isIn 3 M b && okD n K s f t (b :: blocks))

def rowD (n K M s f t : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == candsD n K M s f t row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

/-- The downward closed part of a leaf class. -/
def Dset {n : ℕ} (K s f t : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ x : Fin n, (∃ A ∈ S, A.card = K ∧ x ∈ A) →
    (S.filter fun a => a.card = 3 ∧ x ∈ a).card ≤ s) ∧
  (∀ A ∈ S, A.card = K → (S.filter fun a => a.card = 3 ∧ Disjoint a A).card ≤ f) ∧
  (∀ A ∈ S, A.card = K →
    (A.filter fun x => 2 ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).card ≤ t)

theorem Dset_mono {n K s f t : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T)
    (hT : Dset K s f t T) : Dset K s f t S :=
  ⟨fun x ⟨A, hA, hc, hx⟩ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.1 x ⟨A, h hA, hc, hx⟩),
    fun A hA hc => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.2.1 A (h hA) hc),
    fun A hA hc => le_trans (Finset.card_le_card (fun _x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2
        (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩))
      (hT.2.2 A (h hA) hc)⟩

theorem filt_map_le {n : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ x ∈ a).card ≤
      (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).card := by
  classical
  refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).image
    (Finset.map e.toEmbedding)) ?_) Finset.card_image_le
  intro B hB
  obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
  rw [Finset.card_map, Finset.mem_map_equiv] at hB2
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)

theorem Dset_map {n K s f t : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n)
    (hS : Dset K s f t S) : Dset K s f t (S.image (Finset.map e.toEmbedding)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨A', hA', hc, hx⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.mem_map_equiv] at hx
    rw [Finset.card_map] at hc
    exact (filt_map_le e x).trans (hS.1 _ ⟨A, hA, hc, hx⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ Disjoint a A).image
      (Finset.map e.toEmbedding)) ?_) (Finset.card_image_le.trans (hS.2.1 A hA hc))
    intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
    rw [Finset.card_map, Finset.disjoint_map] at hB2
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (A.filter fun x =>
      2 ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).map e.toEmbedding) ?_)
      ((Finset.card_map _).trans_le (hS.2.2 A hA hc))
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    rw [Finset.mem_map_equiv] at hy1 ⊢
    exact Finset.mem_filter.mpr ⟨hy1, le_trans hy2 (filt_map_le e y)⟩

theorem length_filter {n : ℕ} {L : List ℕ} (nd : L.Nodup) (bound : ∀ u ∈ L, u < 2^n)
    (p : ℕ → Bool) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hp : ∀ a ∈ L, p a = true ↔ P (E19Mask.decode n a)) :
    (L.filter p).length = ((L.toFinset.image (E19Mask.decode n)).filter P).card := by
  classical
  have eq : (L.toFinset.image (E19Mask.decode n)).filter P =
      (L.filter p).toFinset.image (E19Mask.decode n) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hP⟩
      exact ⟨a, ⟨ha, (hp a ha).mpr hP⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (hp a ha).mp hpa⟩
  rw [eq, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (nd.filter p)]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
  rw [← E19Mask.encode_decode (bound a ha.1), ← E19Mask.encode_decode (bound b hb.1), h]

theorem disj_enc {n : ℕ} (U V : Finset (Fin n)) :
    ((E19Mask.encode U &&& E19Mask.encode V) == 0) = true ↔ Disjoint U V := by
  rw [beq_iff_eq, ← E19Mask.encode_inter, E19Mask.encode_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

theorem length_range_filter {n : ℕ} (A : Finset (Fin n)) (pb : ℕ → Bool) (q : Fin n → Prop)
    [DecidablePred q] (hq : ∀ x : Fin n, pb x.val = true ↔ q x) :
    ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).length =
      (A.filter q).card := by
  classical
  have nd : ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup nd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hy, hA, hp⟩
    refine ⟨⟨y, hy⟩, ⟨?_, ?_⟩, rfl⟩
    · exact (E19Mask.testBit_encode A ⟨y, hy⟩).mp hA
    · exact (hq ⟨y, hy⟩).mp hp
  · rintro ⟨x, ⟨hxA, hqx⟩, rfl⟩
    exact ⟨x.isLt, (E19Mask.testBit_encode A x).mpr hxA, (hq x).mpr hqx⟩

theorem okD_of_Dset {n K s f t : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n)
    (hD : Dset K s f t (L.toFinset.image (E19Mask.decode n))) : okD n K s f t L = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have h1 : badS n K s L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badS, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
    obtain ⟨x, hxn, ⟨a, ha, hka, hxa⟩, hlt⟩ := h
    let xf : Fin n := ⟨x, hxn⟩
    have tb (u) : u.testBit x = true ↔ xf ∈ E19Mask.decode n u := by
      simp [E19Mask.decode, xf]
    have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x)
      (fun A => A.card = 3 ∧ xf ∈ A)
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
    have := hD.1 xf ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha),
      (cd K hK a ha).mp hka, (tb a).mp hxa⟩
    omega
  have h2 : badF K f L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badF, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have dj (u) (hu : u ∈ L) : ((u &&& A) == 0) = true ↔
        Disjoint (E19Mask.decode n u) (E19Mask.decode n A) := by
      have := disj_enc (E19Mask.decode n u) (E19Mask.decode n A)
      rwa [dec u hu, dec A hA] at this
    have len := length_filter nd bound (fun a => isIn 3 3 a && (a &&& A) == 0)
      (fun B => B.card = 3 ∧ Disjoint B (E19Mask.decode n A))
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, dj u hu])
    have := hD.2.1 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  have h3 : badT n K t L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badT, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have tb (u) (x : Fin n) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
      simp [E19Mask.decode]
    have cnt (x : Fin n) : (L.filter fun a => isIn 3 3 a && a.testBit x.val).length =
        ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card :=
      length_filter nd bound _ _ (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u x])
    have len := length_range_filter (E19Mask.decode n A)
      (fun x => decide (2 ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length))
      (fun x => 2 ≤ ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card)
      (fun x => by rw [decide_eq_true_eq, cnt x])
    rw [dec A hA] at len
    have := hD.2.2 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  simp [okD, h1, h2, h3]

theorem tree_stepD {n K M s f t : ℕ} {T : Tree} (hK : 1 ≤ K)
    (hall : T.all (rowD n K M s f t T) = true) (i : InTree T) (B : Finset (Fin n))
    (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1)
    (hD : Dset K s f t (insert B (state n i.val))) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have fitsB := fits_of_linear bound B linear
  have notin : E19Mask.encode B ∉ row.blocks := by
    intro h
    have hm : B ∈ state n row := by
      have := Finset.mem_image_of_mem (E19Mask.decode n) (List.mem_toFinset.mpr h)
      rwa [E19Mask.decode_encode] at this
    have := linear B hm
    rw [Finset.inter_self] at this
    omega
  have nd' : (E19Mask.encode B :: row.blocks).Nodup :=
    List.nodup_cons.mpr ⟨notin, of_decide_eq_true nd⟩
  have bound' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  have hst : (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) =
      insert B (state n row) := by
    simp [state, E19Mask.decode_encode, Finset.image_insert]
  have okB : okD n K s f t (E19Mask.encode B :: row.blocks) = true :=
    okD_of_Dset hK nd' bound' (by rw [hst]; exact hD)
  have cand : E19Mask.encode B ∈ candsD n K M s f t row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode]
    exact ⟨⟨s3, sM⟩, okB⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨d,e,hd⟩ := entry_sound bound' check
  refine ⟨d,e,?_⟩
  rw [hd, hst]

/-- Adding lines of size `3..M` that keep `D`, from a reached family. -/
theorem reaches_fromD {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M K s f t : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) → Dset K s f t (insert B (states i)) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (Fall : Finset (Finset (Fin n))) (hD : Dset K s f t Fall)
    (F0 : Finset (Finset (Fin n)))
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0) (sub : F0 ∪ J ⊆ Fall)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub' : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (sub'.trans sub)
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub' hU) V (sub' hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub' hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    have dB : Dset K s f t (insert (B.map e.toEmbedding) (states i)) := by
      rw [hi, ← Finset.image_insert]
      apply Dset_map
      apply Dset_mono _ hD
      intro A hA
      apply sub
      rcases Finset.mem_insert.mp hA with rfl|h
      · exact memB
      · exact sub' h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB smallB fits dB
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/- Prefix rows: witness lines added first, in role order. Role 0 is the `K`-line. -/

/-- Witness kinds (role 0 is the `K`-line `k`): `4` a 4-point line; otherwise a 3-point line which
`0` meets `k` in one point, `2` misses `k`, `3` meets `k` in one point lying on no earlier 3-point
witness line, and `10 + r` meets `k` where the line of role `r` does. -/
def pred (code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  match bl with
  | [] => false
  | k :: rest =>
    if code = 4 then isIn 4 4 c
    else isIn 3 3 c &&
      (if code = 0 then isIn 1 1 (c &&& k)
       else if code = 2 then (c &&& k) == 0
       else if code = 3 then isIn 1 1 (c &&& k) &&
         rest.all (fun w => !isIn 3 3 w || ((c &&& k) &&& w) == 0)
       else match (k :: rest)[code - 10]? with
         | some w => (c &&& k) == (w &&& k)
         | none => false)

def spred {n : ℕ} (code : ℕ) (Ws : List (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  match Ws with
  | [] => False
  | K :: rest =>
    if code = 4 then B.card = 4
    else B.card = 3 ∧
      (if code = 0 then (B ∩ K).card = 1
       else if code = 2 then Disjoint B K
       else if code = 3 then (B ∩ K).card = 1 ∧ ∀ W ∈ rest, W.card = 3 → Disjoint (B ∩ K) W
       else match (K :: rest)[code - 10]? with
         | some W => B ∩ K = W ∩ K
         | none => False)

theorem pred_of_spred {n : ℕ} (e : Fin n ≃ Fin n) (code : ℕ) (Ws : List (Finset (Fin n)))
    (B : Finset (Fin n)) (h : spred code Ws B) :
    pred code (Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
      (E19Mask.encode (B.map e.toEmbedding)) = true := by
  have c3 : ∀ k : ℕ, 1 ≤ k → (isIn k k (E19Mask.encode (B.map e.toEmbedding)) = true ↔ B.card = k) :=
    fun k hk => by rw [isIn_iff hk, E19Mask.count_encode, Finset.card_map]; omega
  have one (K : Finset (Fin n)) : isIn 1 1 (E19Mask.encode (B.map e.toEmbedding) &&&
      E19Mask.encode (K.map e.toEmbedding)) = true ↔ (B ∩ K).card = 1 := by
    rw [← E19Mask.encode_inter, isIn_iff (le_refl 1), E19Mask.count_encode,
      ← Finset.map_inter, Finset.card_map]
    omega
  match Ws, h with
  | [], h => exact h.elim
  | K :: rest, h =>
    simp only [List.map_cons, pred]
    simp only [spred] at h
    by_cases h4 : code = 4
    · rw [if_pos h4] at h ⊢
      exact (c3 4 (by norm_num)).mpr h
    rw [if_neg h4] at h ⊢
    obtain ⟨hc, h⟩ := h
    rw [Bool.and_eq_true]
    refine ⟨(c3 3 (by norm_num)).mpr hc, ?_⟩
    by_cases h0 : code = 0
    · rw [if_pos h0] at h ⊢
      exact (one K).mpr h
    rw [if_neg h0] at h ⊢
    by_cases h2 : code = 2
    · rw [if_pos h2] at h ⊢
      rw [disj_enc, Finset.disjoint_map]
      exact h
    rw [if_neg h2] at h ⊢
    by_cases h3 : code = 3
    · rw [if_pos h3] at h ⊢
      rw [Bool.and_eq_true, one K, List.all_eq_true]
      refine ⟨h.1, ?_⟩
      intro w hw
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hw
      rw [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hW3 : W.card = 3
      · right
        rw [← E19Mask.encode_inter, disj_enc, ← Finset.map_inter, Finset.disjoint_map]
        exact h.2 W hW hW3
      · left
        rw [Bool.eq_false_iff]
        intro hi
        rw [isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map] at hi
        omega
    rw [if_neg h3] at h ⊢
    rw [show (E19Mask.encode (K.map e.toEmbedding) ::
        List.map (fun A => E19Mask.encode (A.map e.toEmbedding)) rest) =
        (K :: rest).map (fun A => E19Mask.encode (A.map e.toEmbedding)) from rfl,
      List.getElem?_map]
    revert h
    cases (K :: rest)[code - 10]? with
    | none => intro h; exact h.elim
    | some W =>
      intro h
      simp only [Option.map_some]
      rw [beq_iff_eq, ← E19Mask.encode_inter, ← E19Mask.encode_inter, ← Finset.map_inter,
        ← Finset.map_inter, h]

def precands (n M code : ℕ) (bl : List ℕ) : List ℕ :=
  (gen bl n 0).filter (fun c => isIn 3 M c && pred code bl c)

def preEntry (n : ℕ) (pre : List Row) (bl : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      (bl ++ [t.1]).map (E19Mask.permuteFast n (pos t.2.2)) == dst.blocks

def preQ (n M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst ==
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks) &&
    row.extensions.all (fun t => if row.blocks.length < P then preEntry n pre row.blocks t
      else entryQ n T row.blocks t)

def startP (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (preEntry n pre [])

theorem preEntry_sound {n : ℕ} {pre : List Row} {bl : List ℕ} {c j w : ℕ}
    (h : preEntry n pre bl (c,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n,
      dst.blocks = (bl ++ [c]).map (E19Mask.permuteFast n (pos w)) ∧
      ∀ i : Fin n, pos w i.val = (e i).val := by
  unfold preEntry at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw, heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e, hpos⟩ := witness_full pw
    exact ⟨dst, List.mem_of_getElem? hd, e, (beq_iff_eq.mp heq).symm, hpos⟩

theorem perm_enc {n w : ℕ} {e : Fin n ≃ Fin n} (hpos : ∀ i : Fin n, pos w i.val = (e i).val)
    (A : Finset (Fin n)) :
    E19Mask.permuteFast n (pos w) (E19Mask.encode A) = E19Mask.encode (A.map e.toEmbedding) := by
  rw [E19Mask.permuteFast_eq, E19Mask.encode_map A e (pos w) hpos]

theorem pre_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startP n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = [B].map fun A => E19Mask.encode (A.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨dst, hdst, e, hd, hpos⟩ := preEntry_sound check
  refine ⟨dst, hdst, e, ?_⟩
  rw [hd]
  simp [perm_enc hpos]

theorem pre_step {n M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (preQ n M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (Ws : List (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hbl : row.blocks = Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ Ws, (B ∩ U).card ≤ 1)
    (hp : spred (codes.getD (Ws.length - 1) 0) Ws B) :
    (Ws.length < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      row'.blocks = (Ws ++ [B]).map fun A => E19Mask.encode (A.map e'.toEmbedding)) ∧
    (P ≤ Ws.length → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (Ws ++ [B]).toFinset.image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [preQ, Bool.and_eq_true] at q
  obtain ⟨⟨hb,keys⟩,valid⟩ := q
  have hlen : row.blocks.length = Ws.length := by rw [hbl, List.length_map]
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have lin' : ∀ U ∈ row.blocks.toFinset.image (E19Mask.decode n),
      (B.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
    rw [List.mem_toFinset, hbl, List.mem_map] at hu
    obtain ⟨A, hA, rfl⟩ := hu
    rw [E19Mask.decode_encode, ← Finset.map_inter, Finset.card_map]
    exact linear A hA
  have fitsB := fits_of_linear bound (B.map e.toEmbedding) lin'
  have cand : E19Mask.encode (B.map e.toEmbedding) ∈
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map, hlen]
    refine ⟨⟨s3, sM⟩, ?_⟩
    rw [hbl]
    exact pred_of_spred e _ Ws B hp
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode (B.map e.toEmbedding) at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd, hpos⟩ := preEntry_sound check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hbl]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      perm_enc hpos, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    have bound' : ∀ u ∈ E19Mask.encode (B.map e.toEmbedding) :: row.blocks, u < 2^n :=
      fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    have hset : (E19Mask.encode (B.map e.toEmbedding) :: row.blocks).toFinset.image
        (E19Mask.decode n) = (Ws ++ [B]).toFinset.image (Finset.map e.toEmbedding) := by
      rw [hbl]
      ext X
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_cons, List.mem_map,
        List.mem_append, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨a, (rfl | ⟨A, hA, rfl⟩), rfl⟩
        · exact ⟨B, Or.inr rfl, (E19Mask.decode_encode _).symm⟩
        · exact ⟨A, Or.inl hA, (E19Mask.decode_encode _).symm⟩
      · rintro ⟨A, (hA | rfl), rfl⟩
        · exact ⟨_, Or.inr ⟨A, hA, rfl⟩, E19Mask.decode_encode _⟩
        · exact ⟨_, Or.inl rfl, E19Mask.decode_encode _⟩
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

theorem not_mem_take {α : Type*} {ws : List α} (nd : ws.Nodup) (k : ℕ) (hk : k < ws.length) :
    ws[k] ∉ ws.take k := by
  intro h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at he
  have hi' : i < k := by simp at hi; omega
  have := (nd.getElem_inj_iff (i := i) (j := k) (hi := by omega) (hj := hk)).mp he
  omega

theorem take_succ_eq {α : Type*} (ws : List α) (k : ℕ) (hk : k < ws.length) :
    ws.take k ++ [ws[k]] = ws.take (k+1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

/-- Following the witness chain from the start line `b`. -/
theorem pre_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (preQ n M P codes pre T) = true)
    (hstart : startP n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = (b :: ws.take k).map fun A => E19Mask.encode (A.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using pre_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hbl⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have l1 : (b :: ws.take k).length - 1 = k := by simp; omega
      have := (pre_step hall row hrow (b :: ws.take k) e hbl ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear k hk')
        (by rw [l1]; exact hp k hk')).1 (by simp; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      refine ⟨row', hrow', e', ?_⟩
      rw [hb', List.cons_append, take_succ_eq ws k hk']
  obtain ⟨row, hrow, e, hbl⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have l1 : (b :: ws.take (P-1)).length - 1 = P - 1 := by simp; omega
  have := (pre_step hall row hrow (b :: ws.take (P-1)) e hbl ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear _ hk')
    (by rw [l1]; exact hp _ hk')).2 (by simp; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, List.cons_append, take_succ_eq ws _ hk', show P - 1 + 1 = ws.length by omega,
    List.take_length]

theorem colored_of {n K M s f t : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowD n K M s f t T) = true) (i : InTree T) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
  refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
  simpa [bounded, Nat.shiftLeft_eq] using hb

/-- Final assembly, from a reached state `F0` (the start line and the witness lines). -/
theorem finish {n K M s f t : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree}
    (hall : T.all (rowD n K M s f t T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n))
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t (H.filter fun A => 3 ≤ A.card))
    (F0 : Finset (Finset (Fin n))) (hbF : b ∈ F0) (F0H : F0 ⊆ H.filter fun A => 3 ≤ A.card)
    (base : ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = F0.image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have reached := reaches_fromD (fun d : InTree T => state n d.val) M K s f t
    (fun i B s3 sM lin hDi => tree_stepD hK hall i B s3 sM lin hDi) F hD F0 base (F \ F0)
    (fun B hB => (Finset.mem_sdiff.mp hB).2)
    (Finset.union_subset F0H Finset.sdiff_subset)
    (fun B hB => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).2)
    (fun B hB => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp h1
      exact rest B h1 (fun h => h2 (h ▸ hbF)) h3)
    (fun A hA B hB => by
      rw [Finset.union_sdiff_of_subset F0H] at hA hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  rw [Finset.union_sdiff_of_subset F0H] at reached
  exact E19Catalog.color_of_reached (fun d : InTree T => state n d.val)
    (colored_of hn hall) H size linear reached

/-- A leaf with a witness chain `ws` after the start line `b`. -/
theorem solveW {n K M P s f t : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (preQ n M P codes pre T) = true) (hstart : startP n K pre ext = true)
    (hall : T.all (rowD n K M s f t T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := pre_chain hK hpre hstart b hb ws hlen hP
    (fun B hB => ⟨ws3 B hB, rest B (wsH B hB) (fun h => bnot (h ▸ hB)) (ws3 B hB)⟩)
    (fun k hk U hU => by
      have mk := List.getElem_mem hk
      rcases List.mem_cons.mp hU with rfl | hU
      · exact linear _ (wsH _ mk) _ hbH (fun h => bnot (h ▸ mk))
      · exact linear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
          (fun h => not_mem_take wnd k hk (h ▸ hU)))
    hp
  refine finish hn hK hall H size linear b rest hD (b :: ws).toFinset
    (List.mem_toFinset.mpr (List.mem_cons_self ..)) ?_ base
  intro A hA
  rcases List.mem_cons.mp (List.mem_toFinset.mp hA) with rfl | hA
  · exact Finset.mem_filter.mpr ⟨hbH, by omega⟩
  · exact Finset.mem_filter.mpr ⟨wsH A hA, ws3 A hA⟩

/-- A leaf without witness lines. -/
theorem solveD {n K M s f t : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hstart : startQ n K T ext = true) (hall : T.all (rowD n K M s f t T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t (H.filter fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  refine finish hn hK hall H size linear b rest hD {b} (Finset.mem_singleton_self _) ?_
    (tree_start hK hstart b hb)
  intro A hA
  rw [Finset.mem_singleton.mp hA]
  exact Finset.mem_filter.mpr ⟨hbH, by omega⟩

theorem card_le_big {n : ℕ} (hn : n ≤ 12) (S : Finset (Finset (Fin n))) : S.card ≤ 4096 := by
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_finset, Fintype.card_fin] at h1
  have h2 : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- The downward part of a leaf class, from bounds on the counts in a family with one `K`-line. -/
theorem Dset_of {n K s f t : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (only : ∀ A ∈ L, 3 ≤ A.card → A.card = K → A = b)
    (hs : ∀ x ∈ b, ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) →
      S.card ≤ s)
    (hf : ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ Disjoint a b ∧ a.card = 3) →
      S.card ≤ f)
    (ht : ∀ T : Finset (Fin n), (∀ x ∈ T, x ∈ b ∧ ∃ S : Finset (Finset (Fin n)), 2 ≤ S.card ∧
      ∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) → T.card ≤ t) :
    Dset K s f t (L.filter fun A => 3 ≤ A.card) := by
  classical
  refine ⟨fun x ⟨A, hA, hc, hx⟩ => ?_, fun A hA hc => ?_, fun A hA hc => ?_⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hs x hx _ fun a ha => ?_
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hf _ fun a ha => ?_
    obtain ⟨haF, hc3, hda⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hda, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine ht _ fun x hx => ?_
    obtain ⟨hxb, h2⟩ := Finset.mem_filter.mp hx
    refine ⟨hxb, _, h2, fun a ha => ?_⟩
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩

theorem card_le_n {n : ℕ} (hn : n ≤ 4096) (T : Finset (Fin n)) : T.card ≤ 4096 :=
  (Finset.card_le_univ T).trans (by rw [Fintype.card_fin]; exact hn)

end E19C

private abbrev b4N := E19B.Tree.node

private abbrev b4Z := E19B.Tree.leaf

private abbrev b4U := E19B.unpack 11 11

set_option maxRecDepth 100000 in
private def b4TLLLLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x52465375645165724134231200a876543021a83412619d500c4aa2b089a675340219c24a229d94c10866d124c4322228290488608a08e003e089) b4Z)
 (b4U 0xae60a80eacc2ae2c4ca842486486112cea840630da21543b2a190842648952cea84063079214d3b2a1810c3f30534eca860250f8c0cd3b2a1810b3124588682488610a40a80e003e0c8) b4Z)
 (b4U 0x3b1932b02a0b8a8abb22b0921a1184c3b290218ae3a0930eca86420af12844bb2a18902c748530eca84620b94c44c3b2a19082e12a112eca84260b80a444bb2a10982e22898a248441602a10910e003e0e8) (b4N (b4N b4Z
 (b4U 0x1b2a22aa331a98891892920054b2b9892057fc0912cae2468159240d48844c0541250450610980e003e04a) b4Z)
 (b4U 0xd9814915c54995158490d048c261d950c84266282987654321092291261d950c84258a42c5124220b01308540910e003e069) b4Z))
 (b4U 0x18d0c1d056015049d8d8955845488d022595cc490109e0898756421303f4a422595cc8500eea8889657312403a0a122595cc85007ea5089657321401e49226195cc850117a28986573124045c8922595d084c1151908975632140450622a2482860c04910e003e147) (b4N (b4N (b4N b4Z
 (b4U 0xc42ecaa246c68a26a684480130eca864215792452291114180a82448640a20e003e02a) b4Z)
 (b4U 0x6ca46ac84ca8a2a464282860114eca864211cf00cc3b2a1900b6130352242430644a21280e003e048) b4Z)
 (b4U 0x6caac84cea82c8e4686e8242640114aec82604de701452bb20990379c0350aec28604eca81542bb0a1903b2a0330eca68240ebd214c3b29a0813af48312eca68240eb0a144bb29a0813ac28321224430648a40c40e003e108) (b4N (b4N b4Z
 (b4U 0x456451463346534121322008967543120b0e50700d0490514214322510910c80e003e02b) b4Z)
 (b4U 0x6437605472517366512235134098657241309012226195cc85026448198765432109fa62261d950c84287982a8908980a844a08a0980e003e089) b4Z)))
 (b4U 0x1d494d19d91cd54518de049944d0880261d94d0840a0428987654312025708aa19d50c480b0a429867532410204892619d508c4078a2289765423102ac61229d95048c0aa1828a765342102624a2299d4c90407c12489675423101ec48b80c90888a20a80e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x140d515919c985890d084c48d4261d9508c06a82449876541302ab290629d9508c42ae144c1140642450644a40c40e003e069) b4Z)
 (b4U 0xc8e6204aac2ea246ec4286a68112cae84260d8a2244b2b98a1036388312aec864211cca24c2bb21890474285a0a943014908c0c80e003e088) b4Z)
 (b4U 0xce8a2a6eca86a4a8e28c2684640130cea84620d83284c33aa1188363c852b14c86042d63204d2b380a192f9c2114ace20846d37014c2bb218902b18a112aec64280afa214c3b29a1083144a130eca86420c29244c3b2a190832648530cea82460d9d184c33a8992036645162210b01508510910e003e188) (b4N (b4N b4Z
 (b4U 0x322a32b1b1091aa118a8a19004c3b2a190857385130cea8246160ca0e01a0924221322508940c40e003e04a) b4Z)
 (b4U 0x18114c0d94d595858d449088c502255d9048c25c4509856713240923106259d508c427e230d1108980a44320508920e003e069) b4Z))
 (b4U 0x91d94d94dd185d98c95491c4904c02a5d950c4090be04a97654301242f80a2559c8c500f948489567234103e520a2559c490c0fec8189657231404c51122595c8d0413144289657124304e510661d9508c4121224987654213048488a61d9508c4141144987654213050450a94301510940c80e003e187) (b4N (b4N (b4N b4Z
 (b4U 0xa6a0a84cc62c4828442866a130eca684215d4a252292112180a844848c0c40e003e02a) b4Z)
 (b4U 0x1415c0d95049dc58590508cd0942a159cd084251a2298765342108f460a619d50c84243142e0321228428520920920e003e069) b4Z)
 (b4U 0xa8a8c4e08c708e2c6e84264264a130eca86240dc5a23cb541009a3e468112eca20846bad844c33a9a010ac960950eca64820eb522543b2a190839a48352eca84620c44a254bb2a1098322285486424485048c0c80e003e108) (b4N b4Z
 (b4U 0xd9518914d9059d0d448d4904026959c0850e82510895764123098d142615d8d08428b44889675321409b28c2259d4508c290a28d0908580a42310510910e003e0a9) b4Z))))
 (b4U 0xc0a6e8508a4e8ca70c46e2c84ca22640130eca8604215f224c3b2a1900857c850ad520286436720453ab0a0190adc0914eac286042b701542b3890218afa0950ace248062be8144bb2a11880d688912eca8426035a214c3b2a18810c888312eca8642034a1244bb2a18900d284550eca684201b924543b2a190806a48950eca862401a921453b2a190809c30914eca86240270c1488642a40a80e003e226) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x11d54dd189451949904c890c402259d4d0842a71488967543210a7650a25d94d08425e928c4522228301520910c20e003e069) b4Z)
 (b4U 0x6aa0e80a8c4a8ce24a8c4286246112cea8462109e2854bb29218845a48552eca46820f2112453b2a1900c4630380691488610a40a20e003e088) b4Z)
 (b4U 0x32b98b2aa313a091bb228911a1804c2bb209182f18a130ace64280b8a20cc33a91a0832d45130eca68420c94a84c3b2a190831f28562211301520910920e003e0a8) (b4N (b4N b4Z
 (b4U 0xa86aecc428caa8484a262640130eca846215f8c24c3b2a1081d7b30330cea86205604a0e01a1120a22430644a21280e003e06a) b4Z)
 (b4U 0x191495914d50d158844cc849002615d9048c25ec50985672314093b106619d48d04277228b1108980a90488508920e003e069) b4Z))
 (b4U 0x742855013604536475716651132432098765432102bd942166990c0493264098567024314338426159cc4900f645098567321403f3106259d4d084093a908967543210354a0a25d94d084131a5089765432104c492225d950c84130a42987653421048a4c2c4422602890a20e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x1a9aba30a8a33098a29192100701921112142884a0890c10e003e00a) b4Z)
 (b4U 0x6545366251625145131322443008a657324108f64926959c8c5023d922e0321218242450640a40e003e049) b4Z)
 (b4U 0x309b9010b8ab3a32b129aa1a19084c3b2a1810bb784930eca86402ede114c3b2a19083d360930eca86240f4d814c3b2a18813d1603a02a0248460640940e103e0a8) (b4N b4Z
 (b4U 0x162706465171353624325132409876543120a4720a619d5084c25b2429867542103a38906259d504c8259942c1140622430648a40c40e003e089) b4Z)))
 (b4U 0x18d1d951149d8c9d54d1c50c48c4802a1d950c408e660489657143202d522225d58850c087c84897654312038e89225d950c840e1222987653421032662261d950c840c318498675143202404c261d9504c80bd128987654312022e492a1421602a41240e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x506504536464163424312132509876532401aa0a12a1d950480ea4a81c1140648444644940c40e003e049) b4Z)
 (b4U 0xec808ac0a86ae624cc64a24a4268130eca86043163024c3b2a19082af44930eca68421074c24c33aa190841d28948a48448602a21280e003e088) b4Z)
 (b4U 0xe806c0a46a4cca2c4a4268268112eca42860d81414c3b2a1908383261942c24216028a0a10e003e048) (b4N (b4N b4Z
 (b4U 0x195590545184c51488d0c80380c848850a141248460640a20e003e00b) b4Z)
 (b4U 0x148599518590c4d95d010cc54882259d50c842880a2d0150210b024e0620920c103e029) b4Z))
 (b4U 0x1c5158c914095c519d44d990c0c850825e195084c14a3109786524130528c221e594c85014ab0298765243104c84c261d9508c413212898765432104f048a61d9490c412207098765423104881a320580842a90a08c203e107) (b4N (b4N (b4N b4Z
 (b4U 0x302a2a11b130b1a0990992a0048488308990a90490620a80e003e00a) b4Z)
 (b4U 0x53564456257361524142213300987654321097e90a61d950c8425e944a45242243015088c0c40e003e049) b4Z)
 (b4U 0x31abab1a3a931a391aa08910a1804d2bb09920411c0912aec2468102a2244ab39892040c88330eca86420d5d424c33a9920841046164211301490508920e003e0a8) (b4N b4Z
 (b4U 0x60473054472626563112233154098567312409eb106259d490c4293a28d2108980a44304520920e003e049) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLLLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x180d500955185188d90490c48d426995d0c806a4e088975614230a9922261d94d084292a48a8508580a84460640940e003e069) b4Z)
 (b4U 0x282a28839b30bbb1291ab0a1191a04c33a9218845249130cea62841145214c3b2990a044f30530eca64209134c0cc3b29a10842629112cea64281034a144b3a990823f728330eca68420e34944c3b2a10982e324588688488888c11480e003e128) b4Z)
 (b4U 0x6cc0a482cae2ae4ca8ac2486846130eca86420bad414c3b2a19082bb4a130eca86240add224c3b2a18902cc48530eca86420bfca84c3b2a10982fb2918a248441602610910e003e0c8) (b4N (b4N b4Z
 (b4U 0x22b1a2b10a2b1a8912989a004c3ab118a055e91130cae264815b240d44844c0542250450608980e003e04a) b4Z)
 (b4U 0x605425786315626575134231240a9657241039c182225d590c48249490987562431092f22225d584d0826dc8498765432109b264261d950c8426e184a8508580a824888c0940e003e0c9) b4Z))
 (b4U 0x453267165654731572874361324200986574312047f8926195d0c8411fe226578a0143249d882a5d950c084d8604a97654320136180a2559cc8500a3484895673241028d20a2559c850c0c848198765241302b509261d9490c40ad42298765143202e70866195d08c4126a24986574213049a88a61d5908c411d984987564213047660aa4301510940980e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0x8aca62a828268a246846a40112eca862415854462492110580a42304510940e003e02a) b4Z)
 (b4U 0x32a1b2902a1b093a321b1890a1284d32b9890236cc0552ace24608f7e814c33aa189032c48512eca64820eb8c244bb29a0903a630522222430642a40a40e003e0a8) b4Z)
 (b4U 0x31aa3a10229b2ab8939a8909b120452bb21810bb4c0914aec86204cdf014c3ab21900bc2a84b0d5220486f06a0543b2a1900ad4a0530eca64820ec6224c3b29a1083a188530eca68402e5e20cc3b2a189032228522218321520920c20e003e128) (b4N b4Z
 (b4U 0x647543651356422541232413008a76540123a3d42261d950c8428ba889876543210a2ca0a61d950c8426da48c4924220b01308508980e003e089) b4Z)))
 (b4U 0x643737645456127852543461223100987652431035d641669e04090cd6d808a567203413594422595cc490082490896572134020b21261d58c8500b54819876534210356a4261d950c840d528498765342103528c261d950c840d4190987653421034e62324422602508920e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1411540dd949c58c994508c8c502a1d95048c2aaa50a876513420a9691229d94c5082ac9448976510234a8450629d58c50828d924c4342242442604a20c80e003e0a9) b4Z)
 (b4U 0x1b2ba113ab20b192a11a89a8a10054bb2a1900bd6c0530aec82640de6444c2bb2118837a90530aec84620e9e40c4b2b9920836d88512cae42680f1a20cc33aa091846a28549180a844908c0c80e003e0e8) b4Z)
 (b4U 0x32082922b09b8a292292989a304d2b38a101b53c0550eca86240dcd41543b2a1900b7250350642430648920c80e003e068) (b4N (b4N b4Z
 (b4U 0x6aa8c682ac6ac4884c2264a0130eca628415e212602a0322228328520910c10e003e02a) b4Z)
 (b4U 0x565452673156131457124332400a87653214096888a25d94904c252142897564321097649225d588c5023d922e0320a28428520910c40e003e089) b4Z))
 (b4U 0x5264375368247651573256441312008a7654320149f80a29d950c84127e01a95761420334340aa55d8508c0d0d0198675412304d090a619d50480d3424198765432102fe62225d95084c0bc18289765421032f0606259d5084c145942896754210351650642448860c91480e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x24e8ca8ac26a8c486ca26440152cea684215aca4604a0310a18322510940c20e003e02a) b4Z)
 (b4U 0x563753476372167154143254200987562431096889225d948d04253144986752413094e50a25d948d0423e124e0321224422510940c80e003e089) b4Z)
 (b4U 0xe6a0a24c0a8a2cc2a8ce42486846112cea40682fc70444b3a901a0bf0c0530eca86420fbd2844bb2a10983ee49130eca86420c211844bb2a10982b645112eca86240b2d114c3b2a11883ec31149248441602a10a10e003e108) (b4N b4Z
 (b4U 0x173556461256168234253123409875643120a4d08a61d9504c825ca229876541302a3088625d590c48257122c1140642450688a40c40e003e089) b4Z))))
 (b4U 0x2a6c8eae468c4ce8c46c2a648260130eca862043a6c44c3b2a09810e9b08b14d20428639ec054bab08211856a1152eac2804615a824c3b2a190809891130eca84620262424c3b2a108189a90334eca8642015cc44d3b2a118805730934eca84260160c14c3b2a19008e525130eca84602394926228a0d05480e003e1a6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x10d9551884d988d19448c855002a595d0c40aa86049875623410aad21261d950c84275244a8508580a90450620980e003e069) b4Z)
 (b4U 0x3b19832282a32b13891ab092909a04c3b29a10843949130eca86420fb5214c3b29a1082df45112eca86421028a444bb2a190841f28948a44450602a10c80e003e0a8) b4Z)
 (b4U 0xa4c08ac06aee8aa4ee86c2684642130eca48620afe124c32ba19082a184550cae86240b65114c3b2921882c630914eca86420a90c14533aa18902e6285c0648448510910980e003e0c8) (b4N (b4N b4Z
 (b4U 0x293a32a1b0b129a218a9099004c3b2a180957a50312cea642815dca1608a0320a22430648940c40e003e04a) b4Z)
 (b4U 0x91595519cd9191c544cc490802a195c4c9027c60898657132409092226195c850c268c84896572314098920661d94d08427b984aa108980a824888c0940e003e0a9) b4Z))
 (b4U 0xc09d415d18114d9505d1958c5084c8261d9508c40db650759a6431024fd902a159c08d050d61089576312403bb1426159c850c0fd44489576321403c9106259d4d08409aa9089765342104f894225d950c8413d24898765243104944c2c4422602890a10e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x6a8accac28464a24c466280112eca862415b94462292110580a44304520920e003e02a) b4Z)
 (b4U 0x275605341755436541362413209876534210904612619d50c84241144a4524224301510941120e003e049) b4Z)
 (b4U 0x32a18a302a3c0b13b39a891299a0543ab118a03c4c1150eac46280dab024c3ab109a02f790912cae24680d2e40c4b3a992083dc45112cea86420f75124c33aa190839c24954211301520908c40e003e0e8) (b4N b4Z
 (b4U 0x356546745614534374121322008a576142309ff806a5d945008e8b504a87652431096f406259d50c0866c14190514214322510910c80e003e089) b4Z)))
 (b4U 0xd9d5011541a109d8cdc94558488c502a159c40d08fb510a8567103423ff412255d8c4900f5c5089576213403f5112255d8c8500f6c41897653421040c94225d950c8409099089675432102b261261d9490c410293098765423104084a344422602890a10e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x91d8d4d51855d918c51448c802615d90c4827e4849857643210a4b20661d5890c4279c41a44c0544244460640a40e003e069) b4Z)
 (b4U 0x3012281b828a1b13208b209a119284d2b38189245aa2114ace06249186844c2bb2190840b8a130aec642810922144b3a990a03fa46130eca84620ef0c84c3b2a11883c6311a1210b01490510910e003e0e8) b4Z)
 (b4U 0x2823b0a332298aa0aba1a990919004532b8901a398c0914cae46280ceb00d4b3aa0109b8ba1150eca86240b4680cc33a9a10839789130cea86402e5a20d43b2a118833530320a18322510940a20e003e0e8) (b4N (b4N b4Z
 (b4U 0x4d5485951591914850cc803015089030c190a90490608a20e003e00b) b4Z)
 (b4U 0x1d41501150998d05d8cc85048d4225d94d08068a444a876534102964a06299d50c4827b142c0540648428648940c40e003e069) b4Z))
 (b4U 0x18955cd895d0c4c5dd918c50810c8542a1d950c8414d984a87654312053660aa1d950c4094d9819867543210536512619d50c4814d9429867543102536507904888a0a41240e003e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x3012aa2a2ba89230a189199004533a9890256ec0514eca4628158700c908890a1922884a0608a08e003e04a) b4Z)
 (b4U 0x47535647156724625123241300987654321098262261d950c8425b984a4524224301504911180e003e049) b4Z)
 (b4U 0xe0c8a4c6a6c8a286c468a6228440114aec864030af01452bb2190842ac0352eca8204709282543b2a118841ca0330eca62840c8e124c3b2a09183ac84530eca80642c6a10cc3b2a118840028322228328520910c10e003e108) (b4N b4Z
 (b4U 0x19595159059cd508d44d0c84802a19d5004ca9fe089867540213a7d80a25d95048c249228897654321096088a61d9508c429d188a4924220b01508940a10e003e0a9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLLL : E19B.Tree :=
  b4N b4TLLLLL (b4U 0x3932b1a3b91a43289ab38a092a40a19004c3b2a190808984930eca86240226114c33a9a10808e49150cea84620211225433aa109808448550eac6842023114543ab2118808044950eac842602011144bb2a118806430912eca84260190c144b3a9a10804d29112cea846200fca244b3aa109803f28512eac6842012c9444bab2118803c24912eac842600f091701911141480e003e206) b4TLLLLR

set_option maxRecDepth 100000 in
private def b4TLLLRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1514d8859185850d5848d08d402259d5008c6a450898765431209c44c261d9508c4256928c4924220b01490608a20e003e069) b4Z)
 (b4U 0x6cea286eac2c4e28a8c4682a4460130cea64281115214c3b29a10839445150eca24680bf1114c3b29a10844431112eca6428110cc144bb2a1081c4230330eca84260fe0a14c3b2a1081bf728380698484890c11480e003e108) b4Z)
 (b4U 0xacc8a8ac6eac6e642a482484260130cea68420bd5244c33aa19082ef48530eca86420b6ca44c3b2a19082d228948a44450602a11180e003e088) (b4N (b4N b4Z
 (b4U 0x28b32a20ba29ab120b1129980543b2a0118d7b48330eca82407588a0e02a51212283045108c0c10e003e04a) b4Z)
 (b4U 0x624640543671366521531322408a576230419b9812a59d500c4a6dd0889765430219b452225d94c050a6c14290510618321510940c20e003e089) b4Z))
 (b4U 0x346541536785625327561471224300987654231035d94261d9508c40d3644859a74320147b9022959c08d0509e108a5672034141d8122559cc4901144508957621430455112615d8c850119c419876534210264a4261d950c84099a8498765342103be94261d950c840e924898765432103e891261d94d08412523098765432104928a2c4422602508920e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0x2ab1ab20ab098b20921a11900543ab1a10855f44514cea84621580a1701905122182844a0620920e003e04a) b4Z)
 (b4U 0xc0a4ae868c6aca26c8e4c6282440134cae26480f7700d4ab39018a3c3a1152ace62840da680cc33aa188139a48312eca84620c8cc244bb2a1081b1230320a22430644a20a80e003e0c8) b4Z)
 (b4U 0xc02ae6c0c8e2a62a6ca6e8642448112eca68240ef64144bb29a100bba90330cea86240ef6214c33aa1900bba88352cea46820e352254b3a8a1902e348534eca64820e34c24d3b2a09902e330582288424642a40a40e003e108) (b4N (b4N b4Z
 (b4U 0xca84828a4482a62a6640180a80c908890a1922814a0608a40e003e00c) b4Z)
 (b4U 0x11c1181504dc5598545488cc9022559d08c427cc22a9576432109f290a29d9490c427c982e0321228288460520920e003e069) b4Z)))
 (b4U 0x75401563286543654356741313242009a57610243303822695d884c10936029876542301314c89e5a284810cc432098657410322cec1225d5908c047db02a87564231031ea12a1d95048c0c7282a87654120331aa06a1d590c840bea28a8657423102ea88aa195d08c04b7a218a6574213024848aa0c90848940c40e003e1a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x150194115c8dd8508d8c50884d42a1d950c842a3a428976543201aa852225d9504c0aa5941c0348a42450608a20c80e003e069) b4Z)
 (b4U 0xa8c6a8e4ca468cc62e6a2462480130eca46820e0f224abd410a01c6dc8114ace0824711b02452b382109c4fc0530aec682410862444abb18a1040c88930eca26840ed9424c33a8a19036750530cea28640fe9284c33a89a1042c48964210b01450508920e003e148) b4Z)
 (b4U 0x302a181aaa3b918ba29ba091218b02b53ca018936eb0112cae24860a8e424c32b990a02cc90330cea86420db4c84c33aa190836c30594211301510520920e003e0a8) (b4N (b4N b4Z
 (b4U 0x2baaa329930b192118a0a19005433aa189058229152eca82605614a0e01a0922221322508940c80e003e04a) b4Z)
 (b4U 0x191cd5c15085d91959448d5084c261d950c8428358857a96041239fd602a595d0c80649d08897561423093b22261d58490c27dc8489765342109d462225d950c8426c982c8508580a90450510980e003e0e9) b4Z))
 (b4U 0x115d89950dd8d51594510c9c4c488026995c4c8112ce029a657132404b3806a559c4090d39508a9567213044c540aa559c84d013150198765342105110a261d950c48143422987654310250d086a19d50c48100a42a86754310240290629d95048c0ea1828a765412033a860648444648a20a80e003e187) (b4N (b4N (b4N b4Z
 (b4U 0x8028eac22c6ec86a2646844a150eca268055d922453b2a19085722a150eca468035a0a2601a45212243085048c0c08e003e06a) b4Z)
 (b4U 0x191185d559448c50d84d4c8900225d94810c6566029876542130956a2225d950c48255250987654321095292261d950c84254242a5124220b01448608a20e003e0a9) b4Z)
 (b4U 0x6cea4aec8aaec2a6868c2468420130eac48620e4a444c3ab109a02ff90530cea64820f1d444c33a91a083c050512eca84260cc11844bb2920983a945191210b01320520910e003e0c8) (b4N b4Z
 (b4U 0x34655265534625361123421400985763214099910a259d4508c279a28d2108580a44308520910e003e049) b4Z))))
 (b4U 0x42b1a38229302a09b89a8933b3a891920543b2a18900e5a8950eca86420396a12bcd300a190e2a8152cae280640de8254b2b8a181037a0512aec6842012a2444abb2190803b88912aec862400ee214c33aa18900e570930cea86420395c143d4b00a190e270112ace280640dd8244ab38a18103760552eac684201294454bab2190803b50952eac862400ed414d3b2a11880d230934eca84260348c14d3b2a18810c430314cea84620348a24533aa10980d228514cea86204310a0e21920940940e003e2c6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1c1501159904c99d88c48d0c8542a19d50c806a9a418a76543210ab060a259d50c84266928c4540648444608a20a80e003e069) b4Z)
 (b4U 0x3aa281a302a2b313892b1891909a04c3b2a1908457c0930eca86421075244c3b2a190841b48930eca86240fa9214c3b29a1082d445130eca86420a9d1244bb29a10843729148a44450602a40c20e003e0e8) b4Z)
 (b4U 0xc08a60ae6eaaec2e6cc6a24844280ad50e84062d06c044b2b8a1182d291130cae64280ade40c4bb29218833745130cea68420d00c84c33a9a10833f30594211301508520920e003e0c8) (b4N (b4N b4Z
 (b4U 0x8ca6a84ac4c8622442686a0112cae246815f240d44844c0548242450620980e003e02a) b4Z)
 (b4U 0x35754476516536634412132200a87653041298d422a59d4500ca47d0498675403219ac512259d5040ca7794290314211321508920c80e003e089) b4Z))
 (b4U 0x745634743765376152844521232100896573014241142261d5908c40ef28898756432103dca0a61d590c8412623089756421304628a261d5908c413698898756432104d661261d590c840b6150897564312021852322490842c04910e003e127) (b4N (b4N (b4N b4Z
 (b4U 0x1a2b2b10a890b9b0a29119a00543b28a11855f44512eca462815749170192110a142844a0620a20e003e04a) b4Z)
 (b4U 0x1894114d949899c49904d084d14261d950c84241248987654321090090a25d94d08423f148a4522228301520890c20e003e069) b4Z)
 (b4U 0x2b1a231baa8933932aa18911a0804532b909a03dea1112eac26480bca4444b2b90a182f490930cae26480e4640cc33aa19083dd51130cea68420f714244bb291a0839e45194211301320508920e003e0e8) (b4N b4Z
 (b4U 0xd158c995d914dd904490494c02a595d0480e93602897562314095b20a61d950c84292182a9108580a844a08a0980e003e069) b4Z)))
 (b4U 0x372674661547235761453561432200a8567103243ab442a159c04c90ead08a8567104233b1412255d90c480e7c50895763412039f1226159cc9040ebc4489765241303a694225d95084c0e9a488967542130228642259d4904c08a18889675321402e661261d9490c40ed93098765423103b64a341421602890a10e003e1a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x437652543656213541314225009857634120a4f212615d8d0842754819875643120a4f11261d590c84275441a44c0548248448620a80e003e089) b4Z)
 (b4U 0x13b02a1a8b2b8b0aa1b389a1219044bb290218c45a1130eca86420fd1444c3b2a19084154a130eca8624101d244c3b2a189043a48930eca86420e44984c3b2a18902fb25188a48441602610a10e003e0e8) b4Z)
 (b4U 0xea8a0c820a826ec2ace6a2466448112cea80264cef0444b3aa081938dc0512cea82640e314444b3aa189038b50912cea86420e294144b3aa099038949112cea86240e21224c33aa099033231149240c506028c0a10e003e108) (b4N (b4N b4Z
 (b4U 0x665345415435541321322009876541032b0e50b0450492110611321508940c40e003e02b) b4Z)
 (b4U 0x10d59499584dc91550490c48c02259d50c84288e8865a7932041a21a026995cc900684e08897564213091324261d58904c250c8898765342109e6a2261d950c8426e282a8508580a44460610940e003e0e9) b4Z))
 (b4U 0xc8599cd05c8d55051895d41084c1da6150c4814bb04769854321052ec0b20580842ac0b40c103e047) (b4N (b4N (b4N b4Z
 (b4U 0x2831b22a2b28a1a8a109199004d3b29a09057dc0352cea826055c2814908890a1922824a0620a08e003e04a) b4Z)
 (b4U 0x634074045516162623125235340a86751304299381261d95048c264284987654231094054261d950c84244144a5124220b01490888c10e003e089) b4Z)
 (b4U 0x302b8a2923298aab0a193190a1900452bb091a0410c0352cea8420705681543b2a1098406a0330eca84260e8e114c3b2a1018b1584330cea84261010a14d33aa0811bff28321224324504940c80e003e0e8) (b4N b4Z
 (b4U 0x14c1194919499c51590c54848c261d95084c26aa509867524130a3c92225d94904c29198898765210439c060625d95084c2821508976514230a5e52261d948410e96941c0340a48444850c91410e003e0e9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLLRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6571432451615236423154320090910990a884a0640a40e003e009) b4Z)
 (b4U 0x283a023b1ab0b3a92923192089184c3b2a1081b8684350cea8604312d215433aa1009c5648330eca846030f8c244bb2a1009c3230330cea8460316ca244b3aa1009c5c283812814888a0ca1480e003e0e8) b4Z)
 (b4U 0x30292012b9b2b19132b0a89a0992054b2b90821b18c0530eac48620c4e4444bab109a02bb90530eca42860c5d124c33a9920831431151210b01520920910e003e0a8) (b4N (b4N b4Z
 (b4U 0x8cac8aa286cc68264648240114eca840276028462492110580a88308508980e003e02a) b4Z)
 (b4U 0x45263567763243541134125200a9657041239cb82261d58904c24d48889756132409c520a61d94d048271982aa108580a844848c0940e003e089) b4Z))
 (b4U 0x355064204556421467265124313089765124302be94225d9508c40d024298765421304ae8c2259d4490c12b224986751423039464344544842c04910e003e0a7) (b4N (b4N (b4N b4Z
 (b4U 0x1b2ab10a321229892a1891804c3b2a091856a31130eca842615a4c252292110580a824888a0a80e003e04a) b4Z)
 (b4U 0x842cc6264a8c2c84a8a0684261902c0421602ac0b40c203e008) b4Z)
 (b4U 0x32b829229b1930a12310989a284d2b39081a359c0950eca86402f3542543b2a18903cc50550a48428642940c40e003e068) (b4N b4Z
 (b4U 0x654420543565717351321362408a57634021a43812295d8d04827ee01a87653412096b40661d950c4827794192110a14322510940c20e003e089) b4Z)))
 (b4U 0x1194cdc951994d05948dc8450c02a159c4c090db504897654320137109269d9508c40dd1848a7654310237260720c88644a40a80e003e087) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x556376575447214523412321300a876534201aa092261d950c4829a242a8765342019748a229d94d0806aa148c0948a44450602a40c20e003e089) b4Z)
 (b4U 0xae0ca08ac68268c46c428624a112eca62480f51244c33a89a103d4321a12a14216028c0940e003e048) b4Z)
 (b4U 0x31a29b20ab2412b93a0989129a004c3b29a10837db20b14f206842df2c0452b38921837ba2112cae62480a9a484c32b990a02ea90312cea46820ce14844b3a91a0835450512eca46820de8c844bb291a0837930592211301448510940e003e128) (b4N (b4N b4Z
 (b4U 0x13132a3091ab2a1a9a089a1004c3b2a0190d7684330eca8640360ca0e02a0922228328520910c10e003e04a) b4Z)
 (b4U 0x537453652352636411224143009856732140943106619d4c904286230b2108980a84490508920e003e049) b4Z))
 (b4U 0x9d15591ccd949590dd855084c904022959c04d091351098576431204db1426159cc90413ac4498765341204e094261d950c48139a4498765342103d48c261d950c840ff222986753214038e64344421602508920e003e107) (b4N (b4N (b4N b4Z
 (b4U 0x4c2c6a24c8a8ac2868a4640150eca802475bf0254bb2a0091d66c0512eca842615e52252892110580a88460610a10e003e06a) b4Z)
 (b4U 0x1480dc1515909598d44d090c8422559d08c425dc22a86754321090e90a29d948d04243982e0324222288460520920e003e069) b4Z)
 (b4U 0xa4ae8e82ca26a82ca4ce2866440112cea80264ff68444b3aa08193fda0912cea82640ff92444b3aa18903fe48930cea8264100cc44c33aa189040330930cea82640ae8944c33aa18902ba24988a40c50602a40a10e003e108) (b4N b4Z
 (b4U 0x159090594dd854d0584cc949002619d50c84285e9095a6841023a61a02a595cc490257610a96573124099d8126195cc85025e49098657231409af20661d950c84294290a9108980a42450610980e003e0e9) b4Z))))
 (b4U 0x1c150980515d18d94d5c449584cc890261d950c8409d648657a914302273902255d8c41089c60889576321401fb142255d88c5007944889567132401ef106619d4d08409ba48986754231026c912259d4c90409aa28896753421026889261d9490c409993098765324102644a2c2422602a40a10e003e187) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x34553467231466425152243100a876543201aa941225d94d0842a71448967543210a6650a61d950c8423f124c4524224301508940c40e003e089) b4Z)
 (b4U 0xc6e8a4a8ca68aa68ec422624480130eca864211a7123ac3500921c68c4134eac84620c030244ab3a09903e091112ace84620d1e40cc33a909a03ab85130cea48260c7e124c33a8a11831c84330eac8462119d124c3ab2118846644550980a90490610980e003e148) b4Z)
 (b4U 0x2a31aa323293212298bb091099804c3ab120982df91130cae46280b0a40c4b3a9a10835a44930cea48620c7c984c33a9920835725151211301520920c10e003e0a8) (b4N (b4N b4Z
 (b4U 0x1289b3b0ab22b210aa1a1910054b3a81a0958428912cea60285610a1453b291a0856624934eca6428159891621a1120a28310508920c08e003e08a) b4Z)
 (b4U 0x7453563583613464512421230065a87302149fda026195cc850245c8198765432109faa1261d950c8427e282a8908980a50450620980e003e089) b4Z))
 (b4U 0x543721765548861653436741234200a975643102445842a5d590c0490a604a97564310242980a61d58c90411ac84987563214046b20a61d950c840c9250987652431030a91261d94904c0c2a4289675124304e48c2259d4c850137a2489675324104de88a619d48c500e992498675234103a648aa4421602a20c80e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x2a2b2a30a1a9a10991a0b10052292112180a824888c0c20e003e00a) b4Z)
 (b4U 0x18dc194151914559158490c848c225d9504c8245a84987654312092254261d9508c4247948c5124220b01484608920e003e069) b4Z)
 (b4U 0xa4c24ac68aa0c6e22c88a8062644130eca68420f90684c3b2a19083db19112eca86420f8c60bb4c2989203e5161a02a0421650910c206203e088) (b4N b4Z
 (b4U 0x1850d8dc45151ccd915408908c4261d950c482963049876543210a56c09da6150c84294b01d0150210a48460640940e203e069) b4Z)))
 (b4U 0x194c11541c59189c5c5510958490c8c2619d508c4108444a876543210424a12a1d94d040906281897654321043a64225d948d0410f984897652314043c60a699d4c90050c1449a6754213042850a695d90c804ca130a87562341025249311501910c21280e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x146642354656326531025311240e4120a28288488640a40e003e009) b4Z)
 (b4U 0x31aaa2a41b910b2b1b1aa0909900453b2a1900c6fc0550eca68402bd6814c3b2992083b130930eca68240e84c14c33aa189032428522222430642a41240e003e0a8) b4Z)
 (b4U 0x280b13b2329a28a32292b1a0919005433a898212e8a0952eca42806b32814c33a98a103a688930cea82640e9620c4bb2a109834a30522218321508908a80e003e0a8) (b4N (b4N b4Z
 (b4U 0x534661625524254131342009867543021b0e50700d0490514214322520910c40e003e02b) b4Z)
 (b4U 0x49cd15c5115a059d50d48588c261d590c80672c21a875621430a0e892a1d5840c92482218a75612430a0e49229d5804c9248121c1144241444684a40c40e003e0a9) b4Z))
 (b4U 0x392bab0328a31209b8ba309a1912844b3aa00992c3a1130eca84620af1444c3b2a19082be50530eca84620aecc44c3b2a19082ba30912eca84260b08a444bb2a09182c128989248441602940910e003e0e8) (b4N (b4N (b4N b4Z
 (b4U 0xa8ecaa4c6c8aa2244268860152cae428615fb084c32ba091855e92112cae462815c240d48844c0541244450610980e003e06a) b4Z)
 (b4U 0x5615656451672374512424330098765432109a980a61d950c84268a4898765431209a090a25d94d04825f148a49222283015088c0c10e003e089) b4Z)
 (b4U 0x3b202a0a311c0b32a11ab09911a8054b3aa1081c21a0512eca208470d58444b3a8a011c2860950eca846210b4a244bb2a109843028534cea82065000a0c4bb29a10833625152eca84620c64924d3b2990a032224588642448504940c80e003e128) (b4N b4Z
 (b4U 0x995c5194c59451890d054cc8802619d5008c6a1241a876512430a3889261d950c84261a218976512430a8861229d940d04a9b181c114c241444604a40a40e003e0a9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLLR : E19B.Tree :=
  b4N b4TLLLRL (b4U 0x201bb0292480bb2a94232a3a0bb09191844abb010a187ca2112aec402861f28444abb1082187ca0930cea864202ce184c33a9a1080b385130cea648202ce124c3ab121880674a130eac8462019d244c3ab2190806748912cae842602dd1844b2b920980b745112cae428602dd1244b2ba109805e32112cae48260178c444b2b90a1805e30930eac48620324a84c3ab211880c929130eac86420324a2682882c04910e003e246) b4TLLLRR

set_option maxRecDepth 100000 in
private def b4TLLL : E19B.Tree :=
  b4N b4TLLLL (b4U 0x3a1ab2813a0328a3140b8a3aa328919184c33a92188062b2130cea8462018ac42cd3c1081a061b0112aec042861828844abb100a1860a1130eca864200d2484c3b29a10803491130cea864201064144bab190a004652112eac462801194444bab190a004950530eac486200f9284c3ab2118803e49130eac864201312144bab2109805f32112eac4826017cc444bab109a005e30930eac48620174a84c3ab2118805d29130eac86420170a2624882c04910e003e286) b4TLLLR

set_option maxRecDepth 100000 in
private def b4TLLRLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6250570541466343621343221508a67540132a8f42261d950c842a2a889876543210a8ca0a25d950c4824b928c4924220b014a0610a10e003e089) b4Z)
 (b4U 0x33a82b8932a1b38a29a31099219004d2bb20981441c0530cea820650f1824c3b2a1180c1b60550eca48620ec512543b2a190832844550eca864210f4a244bb2a189042d28548642450520920c40e003e0e8) b4Z)
 (b4U 0x3a0b2bb42a09b239293389192180543ab21180af0c0530eca86240bbd214c3b2a19082de31130eca86420b4cc14c3b2a19082ee28549248448602a11180e003e0a8) (b4N (b4N b4Z
 (b4U 0xa2aac82c6c82a64c64828640150eca84621588c0e01a1120a18322510940a20e003e02a) b4Z)
 (b4U 0x5016736445155465364212332008a765410239af812a1d94c050a45508a86752410395340a619d4c410a6c4429030c190a82490640a20e003e089) b4Z))
 (b4U 0x3650548159642751436524731243200a967541032467412a1d9508c05145028976540132466c22619d50c80514302987654231040061261d950c840f198298765432013ac606a19d50c84100148a8675423103c650aa19d508c04eb141987653421025c4a2a19d4c904097124987654321024448b10c888a0a41220e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x322ab098b091a28a9992210062492112180a884a0610910e003e00a) b4Z)
 (b4U 0x68c4aec84aca46c2486a262a840134cea86421133024c2bb2189043390930aec864210b240cc3ab2099044189130eac8462103e20cc33a9920846f44948980a884a0640a20e003e0c8) b4Z)
 (b4U 0x80aec0a8aceec626acac624644280ad52e80642efac04d32b82091bbda1130eac64820e32424c3ab190a02e190512cea24860ed9124c33a992083bc32194210b01510510910e003e0c8) (b4N (b4N b4Z
 (b4U 0x34516653652645112332409867542130b1108b00d0491114194290488604a10e003e02b) b4Z)
 (b4U 0x1900d498c955849884d04d50225d94d048288a82ca161210b01450508980e003e029) b4Z)))
 (b4U 0x195c51518c114a1d9d8854dcc848d02295d84900cba6028a576124302e9806a15d8410c8b9d08a8576214032b540aa15d8850c0ad50198765431202e520a61d950c408b948198675413202e290a619d504c08b8a418a765432102e0522259d5084c0b794289675421032de50622430648a20c80e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x543602417117656574134252630a876520413a6c90629d95048c2ad9508a7654123095c4c229d94c508284124c5140641444604a40c40e003e089) b4Z)
 (b4U 0x382b219282a2a313b0ab2098a11184c2bb218903b390930aec86420cc240c4b2b90a1833f89112cae46280f7e2244b2b891a03c088330cea8642119ca44c33a9920846f28948980a884a0890c80e003e0e8) b4Z)
 (b4U 0x32ba123029a32b09bb9289899120452bb12180b67c0530eca84620d86a22cc530190a35fa8152cea82046d32824c3b2a099032488930eca82460cb2214c3b2a099030788350eca86420cd8a44c3b2a118834a28922218321508940c10e003e128) (b4N (b4N b4Z
 (b4U 0x238a3a8932a1b1389299a130054bb2a1810d6226112eca6840358894621a0521224304504940c08e003e04a) b4Z)
 (b4U 0x41519d0c590dc518cd5084894261d58850c25ca84a876540321920a0625d948d04281944c1140641424644940c40e003e069) b4Z))
 (b4U 0x1958d14d5194985d1148c50c840229d950c08529e048a765432014a780aa1d5908c4133224a8756421304cc88a25d9508c40e6984897654213039a60a90c888a0d21480e003e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x2b0b2a0a1a289b220919a910054bb281a0956830952eca064295bcc0e08a6120a22302520884a40e003e04a) b4Z)
 (b4U 0x360152577311743346412632450a87654321094aa0a61d95048c24c2428a6754321094452225d9504c0a4f141c0348a424506088a0c80e003e089) b4Z)
 (b4U 0xab1822b10a322bbb410a1a909184c3ab210983e684550eac86420e51184c3ab209902fc44512eca84620f3cc844bb290a1837530530eca42806ddcc0c4bab211883c426112eac42680d0c9144bab109823ba243806824888a0d21420e003e128) (b4N b4Z
 (b4U 0x537452656354261461243213009a56702413a5d442255d908c426445089675412309c68c2259d4508c279228d0508580a44308520910e003e089) b4Z))))
 (b4U 0x3b41339a421bb291c28a9322290990804c33a92188097b2130cea8462025ec42cd341081a0e0b0112cae042861ee8844b2b900a187ba1130eca8642029e484c3b29a1080a791130eca864202a64144b3a8a1900a652112cea826402994444b3aa19080ab50512eca642802791844bb2918a009e45130cea2864035cc84c33aa09900d731130cea86240324c24c3b28a19005d2a130eca82640174a4644842c04910e003e246) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1918dcd94c5095499048c95040261d950c842a62508976541230aac91261d950c8428c930c5124220b01504610a10e003e069) b4Z)
 (b4U 0xc4a6ca0a86c88e2c48e6862244a130eca4862118a214c3b292180c6188312eca46820ef61154b3aa11884264a150eca82641035214d3b2a189044f30581284490642a20a20e003e0c8) b4Z)
 (b4U 0xe6aca88ac6ea2e26ca8262486440130eca82640af6125433aa18902bd45130eca82640b14c25433aa18902c5291c0644450520910910e003e088) (b4N (b4N b4Z
 (b4U 0xe4ac8a8c2a686848624a2640130eca648215d1224c3b2a1081d8148312eca648215cca2608a0321221430644a40c40e003e06a) b4Z)
 (b4U 0x6052756453513542464131322008a576240319e5812295d8904c278e01a8765431209a3406619d4d00867794190512218322510940c20e003e089) b4Z))
 (b4U 0x203640615705427544157621153423098765342102c194261d950c840b0648659a7432014d59026159c0508d0f610985671042343d822a159c40c911160289576431203a3142255d8d0480e8c488967524130304a42259d5084c0c12888967543120320a0a25d94904c134a5089765421304d292261d9490c4123130987654231048c4a2c2421602890a10e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0x329abb20aa0b0b109aa2119004c3b289a1055f28530eac682415749170190514214290490890c20e003e04a) b4Z)
 (b4U 0x656535462461545231322143009867534210904922619d50c84240a42a4522228301520890a20e003e049) b4Z)
 (b4U 0x8ace408a02c6ce2a6e42c26644a8130cea68420d4ec82b54ba0190bdbb0134cae06482dc2884d32b899203caa1112cae62480bba4844b2b9892030890312eca84620f5d184c33aa19083d532191211301510508920e003e108) (b4N b4Z
 (b4U 0x1815095194d855890d8c4850c802295d8508c286601a876534210983406259d4d08426d14190511214322510940c80e003e069) b4Z)))
 (b4U 0x191810d4149149985d498c84c4d026159c4108cd030898567210342bcc12a5d950c804cba28a97654230131489269d9508c40e71848a7654310239a60720d22910a40a80e003e0c7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x3563275847131654161245423009875643210946612a15d8d0482519429865734210968492a159d0c4825a122e0320a24430520911140e003e089) b4Z)
 (b4U 0x32a19b2232939b10a3a2891298804c2b3990a043b88312cea486210b9144c3b2a19083df305a4211301488520920e003e068) b4Z)
 (b4U 0xc46eaca808a6e83086cc6286442a130eca84620e16c42cd3400992380b0134ace08246de28444bab0a1182c291130eac64820ad6424c3ab190a034c90530eca26840d1d4244bb289a1036750512eca26840c3cc844bb28a19033031194210b01450508920e003e148) (b4N (b4N b4Z
 (b4U 0xd494950550c5090d44c80314490882c0541244308540910e003e00b) b4Z)
 (b4U 0x6561423514525122145343008967542130a228c2619d4490c289a24d0551210b01490620910e003e049) b4Z))
 (b4U 0x55cd1949511448d89d94904cc0261d950c8414ce219586a4023153188229d9500c84cb6088a7654132029b8066195d0c0849e4229865742103277086a159d0c8049e224a856742013276886c2450684a40940e003e107) (b4N (b4N (b4N b4Z
 (b4U 0x1b2a1322b2920a89289a118054b2b90209d7bc2130eac842615b248548842c0541244450610980e003e04a) b4Z)
 (b4U 0x1591580545d04d1cd9050c8c894261d94d084256248986752143093c91225d94108c663981896753142098a512259d4c085261941c4344242442604a40940e003e0a9) b4Z)
 (b4U 0x8ac06aca30e42c82a4c682468460152eca8204704a824c33aa0109c0c61134cea6824104ca44c3b2a19083ff28314eca68420c44944d3b298a1034a24988644450520910c10e003e0c8) (b4N b4Z
 (b4U 0x499d8d09580d59511410c48c48225d94c4902988b0c8160210b285085106086203e029) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLRLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x45172356514157243631243200a967514203a9940a25d95084c276c2292111190a82490620a80e003e049) b4Z)
 (b4U 0x80e8a20ec8ce26e4c4ac6264a468130cea68043165244c33aa1018c5348530eca86421154c24c3b2a190843429130eca86420faca24c3b2a19082dc251892814888a0c05480e003e0c8) b4Z)
 (b4U 0x31a82b8a232910bab0a1b0a1191804d2b3891a030bc0312cea80426ae9844c33aa19082a960350eca86024c3140c4b3aa189030d29152cea64280c18a15433aa1810b0228349244450488888c80e003e0e8) (b4N (b4N b4Z
 (b4U 0x2b191a92a090909aa31a00648b2108580a84460510940e003e00a) b4Z)
 (b4U 0x65156654415635372134324200a8675401239c980a25d95048c271248a5124220b015088c0a10e003e049) b4Z))
 (b4U 0x15185dc5598a00519594dd508d0c4819e6144810d20424679851240348108a5e1950c8412a28497865431204a8a0a5e1950c40929281968753421033e3225e1950c840ae8c497865431202ba30b205806208a0b08b003e107) (b4N (b4N (b4N b4Z
 (b4U 0x182aa32338b2322a0a9189118543b2a109856748334eca62841594a2602a4322228308520890c10e003e04a) b4Z)
 (b4U 0xc8a68e40a86a24cae6ac6242c48134cae42806cff0154ab389201b3fa0530cea48620ec5224c33aa189032848512eca84620ec4c244bb29a09032830522228424642a40a40e003e0c8) b4Z)
 (b4U 0xc6a88caae464aca8e62c2462480150eac84206f2f0244bab092182eb90912cea46280f1d1244b3a91a083c344530cea42860c98944c33a918a031424950a10b01510940c80e003e0c8) (b4N b4Z
 (b4U 0x550542662565373614312132409865742310a3f08a61d950c8068d981a8657342109ec4a26195d04c0a72121c0341244450684a41120e003e089) b4Z)))
 (b4U 0x159c90114185d0dc54d59449c4cc890261d9508c409d58856a970432136f6022959cc8104ca510895673024129742261d588c500844888965713240261206259d4c9040d9a28897653421036262225d94c9040d798498765243103544c261d94c9040d5928987653421034649322422602a40a10e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x651756486321542634135224300a876542310aa8612a1d950c8069a9819867542301a64506619d508c0651124c4342248444604a21280e003e089) b4Z)
 (b4U 0x21ab13b21b109b91a2891aa08044ab39209837d90912ace26840f4a40c4bab2118846924988aa4301510940c80e003e068) b4Z)
 (b4U 0x12bb2a300ab8a1a3438a18a19912844bab11a00af984930eac84620b8e1154bab12180ac345150eac46802d3912453b2a1900b7530314eac68402cc494453ab21900b0e24390688488604a40a20e003e0e8) (b4N (b4N b4Z
 (b4U 0x230a3b0932a329189b1121a8054bb2a098158428312eca6824159494621a0920a24302508940c80e003e04a) b4Z)
 (b4U 0x11414484d958948484d0d590225d9490c4285a28d09522113014a0608920e003e029) b4Z))
 (b4U 0x6354737520543764671243712142509a57620143323822695d8c4810a3e0298765423102775096629c0490d48d40a87561340236340a619d50c84147c48897654321051d10a25d950c80545c419876541320286a0a259d508c40be14489765423102ee50a42430642940c40e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x3b029a39189b3b2290a18a1284c3b29a09057430530cea862415e0a1602a0322222430648a41240e003e04a) b4Z)
 (b4U 0x54561475166731345132342200a87564231097380a61d950c4825ba42a49242243015088c0c10e003e049) b4Z)
 (b4U 0x84acca2e6a648aca28c22684640134aec02864fa3084d2bb02091bf7c0914ace06428fc3014c2bb219083ec8a130aec64280ffa214c3b2a190830552130eca86420c29424c3b2a190839850530cea82460fe9184c33a892183fb44962210b01490510910e003e148) (b4N b4Z
 (b4U 0x763126756724562535413432107698543021a5309261d950c40a96422d0150182248460640940e103e049) b4Z))))
 (b4U 0x7340347660514571376216251252340897563124021342261d94c85008428898675421301fa942619d4c85007da48897653214020e62225d94c490083184896753214020a542259d4c850082148896753124020651312490884c04910e003e127) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6023403456413465631525134209865724130a9d2222595c48d02a6481a8908980a90450608980e003e049) b4Z)
 (b4U 0x230b229c3ab290a2992b09912180453b2a0811c53c1112eca8204714b0144b3aa099040c51112cea86240fd94244b3aa190842950530cea84621049244c33aa19083fe48912cea82640af11444b3aa19082be44549240c50602640a10e003e128) b4Z)
 (b4U 0x212b0aa33ab2a1ab38b9099912004c33aa1908359ca0caf5286204d6320452b3811a0adcc2112ace62480a822844ab3990a02be88330eca68420d5d284c3b2a190835649130eca64820d55184c3b291a0835445162211301508508920e003e128) (b4N (b4N b4Z
 (b4U 0x21a32ab0921b12892918a1804d3b2a1890582c0930eca864215791252291114180a82490640a20e003e04a) b4Z)
 (b4U 0x4475453671653166141253322009857623410968912615d88c50246a42987562413090e60a2559c90c427c924e03212244225208a0a80e003e089) b4Z))
 (b4U 0x47468731476552673526145132230089657301424154222595cc41090550498756432103aea422595d04c80e7a88896574312039ea122595d0c4811aa28896574132046a89261d590c8413a19098657413204d66226195d0c4813598498756432102d25426195d04c8087148986574312021c51321481860c04910e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x30b29b0b1a28b292a118a19004c33a98a1057388934eca824615c8c0e01a0522218328508908a80e003e04a) b4Z)
 (b4U 0x159194d9d4554504d1c48d08c80225d94c904243c24a87653214091c90a29d588c50242922e0320a28290450620a20e003e069) b4Z)
 (b4U 0xc84a82ecaa6c8a6e24ac2664480130cea68420d77224ab5408211be5c8134cae24680bb3044d32b899202cdc0912ace24860b62224c2b39892033288330eca86420e71284c3b2a19083ab48930cea64820f5d1844b3a921883e045164211301504520920e003e148) (b4N b4Z
 (b4U 0x148d941158dc5951945090c4c826195c8c5025c4888965712340a3320661d950c84293988a8908980a904848a0980e003e069) b4Z)))
 (b4U 0x14158d181145dd144499dd5884c908c261d94c904108284987653210441ea06619d50c80507250986753241041a912619d4c841106241897653241041661225d94c8501051828967543201412542259d4c904104144896753214040e50a259d50c804b6930895763241022049311501921121840e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1518c898d9058c8854510d422559c8d04288c81c9148980a84460620a80e003e029) b4Z)
 (b4U 0x329a3391329b3a138a1a891aa0804d2b380921c5fa2130aec8642108e2844b3a9892040f46112cea428610bd124c3b29a1083c0321a2210b01484510910e003e0a8) b4Z)
 (b4U 0xc048a0a2ae66ce2c4ac2a2684648152cae40286e7f0454b2b90821b9fc0912eac28640b2e4444bab09a102cb90930eca46280e75144c3b2909a039d44930cea64820e60c44c33a9a10839830954210b01520908910e003e108) (b4N (b4N b4Z
 (b4U 0x603664163672541231342509876543120b1050700d0492110a14322508940c40e003e02b) b4Z)
 (b4U 0x56624524246135213154300a45212243415048c0c80e003e009) b4Z))
 (b4U 0x2b3a3302a1a3a9abb12a0a199108543ab1a0902a145150aec84260ab5114c33aa11882a428912cea82640a7c924d3ab190a02a8245c0621430508940c40e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0x6ca8ac8c284ac8248462a60112eac4826158e44542842c0548244450610980e003e02a) b4Z)
 (b4U 0x4665405463275163515331224098765432109a5812619d4d048268a42a45222283015208a0a20e003e049) b4Z)
 (b4U 0x3193a02a029a2b1bb0aa30a91a09044ab38a11841b89130ace6428108e20c4b3a91a0842e49112cea468210cd2144b3a91a083b3305a4211301448510940e003e0a8) (b4N b4Z
 (b4U 0x18d5519c485d19c8d454890cc0261d950c8069c5028967534120a7850a61d94d084241922c4922228301520920c20e003e069) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLRL : E19B.Tree :=
  b4N b4TLLRLL (b4U 0x43b032a09c9923b28aa3c20b29b891900453b2a1810885c0914eca86402217014c2b3a18108ba70930ace864022e9c13cd43082190b970130cae864202c9a44c32ba18108b168930cae864022c5a13c35480a190b068112eca208641058444bb28a01903360912eca286040cd81543b2a11880b650950eca842602d941543b2a18810b450350cea864202a9244c33aa19080a848930cea862402a1214c33aa18810a548330eac846200e0c24c3ab2109803830530aec86420128a44c2bb2118804728930aec8426011ca1521911141180e003e306) b4TLLRLR

set_option maxRecDepth 100000 in
private def b4TLLRRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x626542656124343561353241008976520143a9542261d950c842a2a509876543210a2e4c225d950c84265128c4924220b01510610a10e003e089) b4Z)
 (b4U 0x2833a82a31a9b30b911baa09190a04c33a9a10844c49130eca8426111521543ab1a10839345112eca8420713cc0cc3b2a19084362a130eca68421044a444b3a9908240928380691488888c11480e003e0e8) b4Z)
 (b4U 0x2a309992bb0a2bb209ba891a29005433a92081afcc0512eca86420bed414c3b2a09902e731130eca86420b80c14c3b2a19082c12a130eca86420b20a44c3b2a19082b428549248441602911140e003e0e8) (b4N (b4N b4Z
 (b4U 0x29891a120a9090a2299a80650b1108980a82450510980e003e00a) b4Z)
 (b4U 0x532651654534611621442323009a56713240931812615d9084c25e45089576124309071126159cc85024e441b1108980a90490508920e003e089) b4Z))
 (b4U 0x18d184d5e15185cd8914d4984908c022595c4810d07610896572104341d8222595c4c900f229089657312403c8a222595cc8500eba8489756132401ee94225d58c49007ba4889756132404988c225d58c49012622889756321404968926195c4c901199909865731240466622a2482842c04910e003e187) (b4N (b4N (b4N b4Z
 (b4U 0x329822a9b89b1a3092189212844bb2a09185634a130eca864215852152292110580a84450620a20e003e04a) b4Z)
 (b4U 0xc0a80a866ea4e8cc4286e264248a134cae26840f5700d4ab39009a3c6a1152ace62480db680cc33a992083ac48930cea86204e9520c4bb2a1081b0730321221430644a20a80e003e0c8) b4Z)
 (b4U 0xa80a6e068ac270c2ee28c286444a130cea48620e39224c33aa18902d648530eca86240b391144bb2a118838e30912eca68240b58c144b3a9a0902ce245c0644450848a40a40e003e0c8) (b4N b4Z
 (b4U 0x370545611761265471453242308a67540213a07422299d50084e8e50498765432109f492261d9508c428d188c4524220b01508508980e003e089) b4Z)))
 (b4U 0x1880d9d58114d1d9cd15499c4d0884225d94d0840a0444897653412028110aa1d950c840cc284a876543120330a0a61d590c84081224987564312020488a25d94d08407f14489765341201fc50a25d590c84097924897564312025e48b80c90850940c40e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0xc14c1d19d898555c8d054884d02a1d9504c826aa22a876541230a7e60a61d9508c069f181a867541230ab050aa19d50c806ab941c034a242450608a41240e003e0a9) b4Z)
 (b4U 0xe8c6aa8c2e86e242ac4624a4860112cea802651128444b3aa0819444a0930eca84620fd9444c3b2a19083f650930eca84621054c44c3b2a190841530912eca86240b049444bb2a09902c124988a48441602940a10e003e108) b4Z)
 (b4U 0x3b2882b02a23933b1b1a09099a12844b2ba189034e84552eac68420dbd4454bab2190837050950cae86402da9124d3b2a18812cd303806a2490604940940e003e0a8) (b4N (b4N b4Z
 (b4U 0x4aa4ec642c8a8c628a668420130eca86421614a0e21a0922228308520910c10e003e02a) b4Z)
 (b4U 0xd011590455cc498944988d4d02299d500c4a845088967540132a0f41261d9508c427d28898765423109c462261d950c8427a184c4524220b01488508980e003e0a9) b4Z))
 (b4U 0x63153762542761457051635440213209786514320514a425e19504c81452889786543120514a1261d9490c413e8b098765423104fa2a261d950c8413e8a4987652431049c1c261d9508c4127068987654321049c19320580842c88a08c203e127) (b4N (b4N (b4N b4Z
 (b4U 0x2b2b130b231a9a0991a28900453b2a0099577a1130eca864215912462492110580a82308540910e003e04a) b4Z)
 (b4U 0x454655161654275371262334008a7652043196742225d950c48255a88987654312096054261d950c84257948c4524220b01488608920e003e089) b4Z)
 (b4U 0x8299323a8ba3233ba28a1a909184c32b990a03e784530eca86420e41484c3ab2091830150530eac84620f28c84c3ab10a1833e30530eac42806ee8c0c4b2ba118839f26112cae42860c38914c32b90a01b10243806824888a0d21120e003e128) (b4N b4Z
 (b4U 0x141515899498c5cd58d04848d02259d50c806974418a765324019a4512259d5084c272142c0542242430642920c80e003e069) b4Z))))
 (b4U 0xc0a48068a6a8e4aec2d04c6a26428114eca8064225304453b2a1810894c0930eca8642030a444c3b2a11880c290930eca8420630e40d433aa19008ba45150cea846022e9124d3b2a190806331134eca8462018cc25228a0d05480e003e126) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x181d4c1095d909915c448c5490c2a595d0c806abe04a965743201a9f80a25d58c4902a048298765432109e491261d950c48274a42a9108580a90450610980e003e0a9) b4Z)
 (b4U 0xac8ee8ad064264a2ce2862864a40130cae68421191114c3b29218835030930eca86240ae4c14c33aa118835028930cea68240ae4a14c3b2a18902ad245c0648448848a21280e003e0c8) b4Z)
 (b4U 0xa08eac0c684ca8c650e6a26844a2130cea84620d19224c2b3990a02b244512eca84620b90c244bb2a10982b930512cae68420ccc9444ab3990a02bd245c0648442848a20a80e003e0c8) (b4N (b4N b4Z
 (b4U 0x2a0b38b22a331aa9812921188680a8108581248460640940e203e00a) b4Z)
 (b4U 0x1418919914d450d549104c4c8802295d8850c27be01a9675420139e9412a1d9508c426850189675342109d8512259d4d00867394190512218322508940c40e003e0a9) b4Z))
 (b4U 0x158de1c04981509951055d95c48d08c261d94d0840d06509876543210341922166990c8053c640985670214343b8426159c8050d0ee0889576432103dd142255d8d0840f74488967524310308a42259d508c40c228889765243104e694225d9508c4139a4889765432104e491261d9490c412413098765423104904a2c2421602888a10e003e1c7) (b4N (b4N (b4N b4Z
 (b4U 0xc8a026ac2c2eea62648a4468114eca402875cb0444bb2a11885704a130eca864215b92452492110580a84444620a10e003e06a) b4Z)
 (b4U 0x1585955d1858dc8d144d0d0880261d94d084242248897653412090652261d950c8423f944a4522228301504890c80e003e069) b4Z)
 (b4U 0x2bb1202283a1b0a9ab329099910a02b54ba0190be4b0134cae06482f2e8444b2b892182f390912cae62480c4e40cc33aa19083dd32194211301510508920e003e0a8) (b4N b4Z
 (b4U 0x543645642452646131223135009a5761243099b8222559cc85027dc419867532410a508c2619d48d04293a28b2108980a82488520920e003e089) b4Z)))
 (b4U 0x635740450134762372716765122354098567204313ed442255d9048c0f645098567321403dd10625d94d0840faa5089765432103e890a25d950c8408f99089675432102fc60a61d94d0840f993098765432103e44a344422602890a20e003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x55189c59c558d11954c09508c42619d4d084295a909876543210a02a11a5e14850c286a81c8160210b02450520980e203e069) b4Z)
 (b4U 0x31aa03a982a0bb1b13121892118a844b3a901a0c48a1130eca8642102d444c3b2a190842250530eca8642100d284c3b2a18903ee49130eca86420e3c984c3b2a18902fd25189248441602610a10e003e0e8) b4Z)
 (b4U 0xc4ac0a680a2264e2c4ec8286486a112cea80264e528444b3aa0819394a0930eca84620e2d444c3b2a190838b50930eca84620d2d244c3b2a190834b48930eca84620e44c44c3b2a190839130988a48441602508980e003e108) (b4N (b4N b4Z
 (b4U 0x11405844c90d854d8c9109431150491114180a90488608940e003e00b) b4Z)
 (b4U 0x9585d450d591cc599010c8c548261d94d084285230d0150210b024906a06086403e029) b4Z))
 (b4U 0x11c5d48d1d4d0949994cc85940c84502a19d50c8414ea44a86754312053a90aa19d50c4094ea418a7653421053a61229d94d04814e9828a7653410253a607904888a0a40a40e003e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x33aaa29aa0b1a2899099120049089108990a844a0620a20e003e00a) b4Z)
 (b4U 0x45572465251637564132341200987654321093294225d95048c245a44987654321099854225d95048c264148c5124220b01504610910e003e089) b4Z)
 (b4U 0x339a81a382a11b3b099328a9109a04c3b2a190841ec0930cea68421075244c33aa189041c48530eca86420bcd144c3b2a19082a344948a44450602a40a20e003e0a8) (b4N b4Z
 (b4U 0x159cd59c4985451508c50c890c02619d4d08069c248a867542130a6a90a25d94d084260128c4940a44450602a40a20e003e069) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLRRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x2756305446165736415321432098765342109708a261d950c842a7148a4522228301520910c20e003e049) b4Z)
 (b4U 0x322bab29b2b1320c3a92190892184c3b29a100c3f89130eca8640300a20cc3ab1a100bd085150eca4680315d2254bb29920844f48514eca4860311ca44d3b291a00c4a28984281484642a20c80e003e0e8) b4Z)
 (b4U 0xea802a70ac86ca88266ea264c440112cea20846add844c3b28a0192e260950eca64820ca142543b2a118832750312cea68240c74a454b3a990a0322285486444444a0888c80e003e0c8) (b4N (b4N b4Z
 (b4U 0x2ba32b2321b98b21890991284c3ab2099058184334eac684215c494602a0922228341520890c10e003e04a) b4Z)
 (b4U 0x653620543647162631241342508a576340219d5812619d50c4827414292112211321510940c20e003e049) b4Z))
 (b4U 0xd9415a1d0519485984dd148c5088c026959c4c81124e029a5671324049380661d950c840deb448976542301378d0a25d9508c40de341786a90124349cd02259d5040c925b04987654230145cc0a61d9508c4117301a8765324103f6912a1d95084c0f3a42a8765421033ce906a1d58c9040cca24a8756421302a288aa1d590840ca8a218a765423103b251225d9504c80eb14289765413023ac506944848a0a20c80e003e247) (b4N (b4N (b4N b4Z
 (b4U 0x302282a0b0a38b20a11919928701921112142884a0610910e003e00a) b4Z)
 (b4U 0x4c2e6c6ec4aa8c844ea2686a4220114eca684211e0a1453b29a100c78283c8248448510940c20e003e048) b4Z)
 (b4U 0x1b23b1b00a8b993ac0a93092a11a044bb2a1018acd84550eac86420e351254bb2a1018ad544534eca86042f40c14d3b2a18093cf30334eac86042ea8914d3ab2180939f24390682488610a40a80e003e0e8) (b4N b4Z
 (b4U 0x189118150d95d8594854c4c8902295d904c8291601a967541023961412a1d9508c424050198765432109d851261d950c4827394192110a14322508940c40e003e0a9) b4Z)))
 (b4U 0x450542703574165516176281323240987654321038308a61d94d0840ce28898765432102c2a0aa19d4d08407f228a8765324102d089261d9508c407e2228967532410338512259d508c40b09428a675342102d04a229d94c90407f12489675432101f848b80c84890940c80e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x506205453751663254312132409876543120a0908aa1d95048c29a282a876541203a7ca06259d5084c2a9142c1140648444648940c40e003e089) b4Z)
 (b4U 0xc2ea88530e66c2a2c86aa842460114eca8642119b00d4b3aa0091afea1150eca86420aba80cc3b2a118839b30930eca86204c10c0cc33a9a10832029130cea84620eb0a24c33aa188131a28324221424644a21280e003e108) b4Z)
 (b4U 0x22b18ab323b92891b3228911a1804c32b990a02e890330eca46820de9144c33a9a10835730552211301520910920e003e068) (b4N (b4N b4Z
 (b4U 0x2281b8ab2a212b1ab08a11184c3b29920857e84912eca8026560ca0e01a1120a28322510910c80e003e04a) b4Z)
 (b4U 0x6165346521471354264253123009875642301984a1261d9504c0a52a818a67532401980512299d50c4824c142c0540644424650940c80e003e089) b4Z))
 (b4U 0x115c99950cdd94d15c59109c4c48802695d88410cd56049a5762140335580a61d950c480cbd44987654321032f50965aa010c854ad40a875614032291412a1d5850c08a4502897653421051f11225d94d048147c428976534102511106a1d950c840e0284a876543120380a0a25d94d08408e144897653412023850a48428642940c40e003e1c7) (b4N (b4N (b4N b4Z
 (b4U 0x2b232a093299a289a19289004533aa180957aa1130eca864215e54162492110580a48308508980e003e04a) b4Z)
 (b4U 0x10d819415188d58499454884cd02619d50c84260a42a45222283015088c0a40e003e029) b4Z)
 (b4U 0x3011abab022ba1330a2c28a1910984d2b38190a402a2134ace08427016844c2bb219083ee8a130aec6824100e2444abb18a103ef88912cea46820fe92844b3a89a103fb48912cea46820c3cc844b3a8a19039d311a0a10b01450508920e003e128) (b4N b4Z
 (b4U 0x14d84d598940984511500848d4c1da614c4902980b0d0150210b284886106406203e029) b4Z))))
 (b4U 0x2149d81504cd19451d9cd85c84d08942695d84c81099602987654321029ec9261d9508c04a73227986a01243298c822595d040c87bb0489756423011e4c0aa1d950c480a9282a8765431022a2a0661d5908c408ca24987564132022c88a61d5904c0889a218a6573421025c4a22595cc9040a21248a6574123024448aa0c84860920c80e003e1c7) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x454362646514553461235231008976541320aaca1261d950c4827a930c5124220b01484608a20e003e049) b4Z)
 (b4U 0xc8ea46ac2a28a2e6c8c42846640130eac846211d32444bab21188473c84caf50082471cb204d3b2a1188394c1134eca86420be3014c2bb1218836590530aec48620d9a40cc32b909a035689130cae46820cea214c32b891a039888330cea864211b9244c3b2a189046c48549180a84460620a80e003e188) b4Z)
 (b4U 0xa6a48ca848ca2864a4282660134ace62048d83024c3b2a109836150550a44430642940c20e003e048) (b4N (b4N b4Z
 (b4U 0x6e8aca2c4ac4a6248462860130cea864215d51452292112180a82488610a80e003e02a) b4Z)
 (b4U 0x605401766416372473153432250a86754230191890629d950c842801828967534210a04522299d508c4281942c4540648444608a20980e003e089) b4Z))
 (b4U 0x4736554658732471643452621132008a7654320150580a29d950c84141601a9675401324e9422a1d950c8052d502a8765432104b5406619d4d08413b42898675431204b708a619d50c4092dc2198765432103f662261d9508c40f798298765423013de606a19d50c840ea142a8675432013a850642450648a41240e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x22b231a8989220b0b2991a1004c32b91a0855f44512cea6482157ca170190512218288488640920e003e04a) b4Z)
 (b4U 0x6250460546423614361343212509876543210932a0a25d95084c24d148c5124220b014a0610910e003e049) b4Z)
 (b4U 0x2e4a8c6a2cac82a464682680134ace28406d77014c3ab1a1083cc51130eac86240dc5414c3ab2188137250350642428648940c80e003e088) (b4N b4Z
 (b4U 0x1465546364061571453021224307689542130a022c1da614904c2958a8d0150210b244906086206203e049) b4Z)))
 (b4U 0x149819140d9d4d9d1c619cd50c50848261d950c80504c509876542310411112a1d94c904113244a87653214044a90aa1d58c9040e4224a976524301436612a1d949040d10981987654321043a54261d950c8410f944a87654310244650700d22910c21480e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1a933238a8a1309892a219900701921122122884a0610910e003e00a) b4Z)
 (b4U 0xc06e80a608ac46a4a62ac244c268134aec064831768844abb190a03ed8a130ace6248100e20c4b3aa118841046112cea486210c5144c3b2a190835a321a1211301484520920e003e0c8) b4Z)
 (b4U 0xe4ca808208ae62c6ce2ca266a448150cae42680eab024c3ab109a02db90912cae26480e3240cc3b2921883a845152211301520908920e003e088) (b4N (b4N b4Z
 (b4U 0x958c50c99195914484d08030450490310a18321508940c40e003e00b) b4Z)
 (b4U 0x1654665451364748233245123008975643201a2b0a261d590c40a6722189765342109844a225d590c48280122c0540642450688a20c80e003e089) b4Z))
 (b4U 0x3b232a3028a0bab92892b091919a044bab219082d5a0912eca86420b50c444bb2a18902d330512cea86420b48a244b3aa18902d128588a48448602a10980e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0xca88068a2cacca6264a46248112cea80265596824c3b2a118857931130eca864215f0c262892110580a82488508980e003e06a) b4Z)
 (b4U 0x544537656356124561232143008976543120990a2225d950c8424d250987654231095a92261d950c84247a42c4924220b01304510940e003e089) b4Z)
 (b4U 0xa0ce84ce8ca62cc4a4a686228640114aec826050c701452bb20990431c0350eca864030e281543b2a1908438a0330eca68240c82114c3b29a08132084312cea86241004a144b3aa188140128321228324520920c40e003e108) (b4N b4Z
 (b4U 0x425656357154326541342132009a65743201a7d8226995d0c8069a6028975614230a8d22261d58c49029cc829876534210a4292261d950c4826ca42a8908580a84460640940e003e0c9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLLRR : E19B.Tree :=
  b4N b4TLLRRL (b4U 0x13b28b21b9a43b28bb4210c291a189004c3b2a181089ac4930eca8640226b114c3b2a190809ac42eb0d48642034710453b2a1810891c0914eca8640224701453b2a1908091c0330eca8604230e924c3b2a19008c3a4530eca8642030e90ab4bd219080d0a4152ace2408613a8254ab38920184ea0552ace2486013a80cc3ab211880cf84930eac8426033e114c3ab210818cf84350eac8462029512543ab210980a544550eac8420629510c4bb2a118806530912eca84260194c144bb2a108186530312eac846203189244bab210980c624512eac8420631890c888a0d21480e003e346) b4TLLRRR

set_option maxRecDepth 100000 in
private def b4TLLR : E19B.Tree :=
  b4N b4TLLRL (b4U 0x2380ab12ba4029b0ac3a132930b990a184532ba100987d92114cae480261f6444532b9082187c90514ace8402618228452b39200986089114cae840261ee184532b9200987b85114cae420861ea114d32ba100987752134cae480261dd4454bab10a0187950952cae624081d51854b2b8990207545152cae428061e1124d3ab2100987332134eac480261ccc4601a08d08908e003e206) b4TLLRR

set_option maxRecDepth 100000 in
private def b4TLL : E19B.Tree :=
  b4N b4TLLL (b4U 0x159e091cd954c921d9885c51d8514e04c802619d50c84007c48986754231001f112619d5084c007c4298657432100290a26195d08c400a424986574213002908aa1d950c84007a88a87654231001ea12a1d95084c007a82a8567432100288a2a159d08c400a224a85674213002888a29d950c840049888a7654231001261229d95084c0049829a67543210012522699d508c40049449a6754213001250a61d950c84014128987654231005049261d95084c014122e03241280e003e2a5) b4TLLR

set_option maxRecDepth 100000 in
private def b4TLRLLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x119c48d9959145c90d4c490c802299d4d084299e01a967514023a8d412a19d490c429dd0189765423109d909261d950c04a6b42192110991284490620a80e003e0a9) b4Z)
 (b4U 0x2a1abb13b22a8ab1a193099209004d2bb09218440c0312eca208470898444b3a8a011c3a60930eca4682106980d43b29a10832b45150eca84620ebd12543b2a1900b2744350cea84621004a254bb2a0091c0028348a42448504940c80e003e128) b4Z)
 (b4U 0xe6aac4c0a28ae22c4ee8a2486846112eac60284bb2844c3b2a19082be4a112eca84620ac5244c3b2a11882eb31130eca86420ba8c24c3b2a19082e92a112eca86420ba0a444bb2a11882e728989248441602a08910e003e108) (b4N (b4N b4Z
 (b4U 0x92b32b0aa3219381a211a908640b0108581284450520980e203e00a) b4Z)
 (b4U 0x1505426162376157343521324098675243109ab12261d950c84267190a87654231098e60661d95084c259950a867514230930522a19d4084d24a141c0341241430644a21220e003e0c9) b4Z))
 (b4U 0x754560438105416723275156132234089657301424218222595cc410907e0298756432103daa422595d04c80ef28889657431203a2a122595d0c840f728298756432102ce9422595d04c807fa48896574321020290a6195d0c4811b228986574123046a89261d590c841199909865741320458622a2481860c04910e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x2a3232a09b2a990991a8a10052292112180a824a0890c20e003e00a) b4Z)
 (b4U 0x6c4a6ac8c24ca6c824a82860114eca864031d301453b2a1908474c0330eca86420d90c14c3b2a1900b6430349244450690a11180e003e088) b4Z)
 (b4U 0x6ceaac2e8ae688ce26a22464480130cea84620ee3284ab541081a3b7c8134cae02684b5708452b388121b8dc0930aec86240b1e284c3b29a1083a24a130eca86420e61244c3b2989203b646130eca26480ed5144c33a909a03b444962210b01504510910e003e148) (b4N (b4N b4Z
 (b4U 0x504664614463451321322508976530142b1050b0250890510618321520920c20e003e02b) b4Z)
 (b4U 0x18d91558d451d0c918890544c80225d94d004a8ac81a86754302199a90a299d50c80681144c0940a28428642a40c40e003e069) b4Z)))
 (b4U 0x1d90150d981450549cd9c5c944c88d0225d944810cb6d1089765210432db422259d44c900982908967531240260a2225d944c900b3a5089765312402ce922619d44c900b619098675312402d8622619d4c8500b598498765132402d454261d94c4900b514898765321402d251312481884c04910e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6032504356536534611421543209a65732140ab982261d588c502a74889865712340aa320661d94d08427e248a8908980a82460640940e003e089) b4Z)
 (b4U 0xac86604aca26ce446c4282a68112cae42680d662444b2b899203b888330aec682411c4a44c2bb21908469289a12913014a08a0c80e003e088) b4Z)
 (b4U 0xc4aea8a8ec62a826eac242866440130eca86240b12244c3b2a10982dd88550eac82640b1112543ab209182dd44530eca86420b98a4543b2a118833428930eac86420cd094543ab211882e6249c0642430510940c10e003e108) (b4N (b4N b4Z
 (b4U 0x2922b2228b231909a1928900543b2a1881585a1112eca826415b09462292110580a884a0610a10e003e04a) b4Z)
 (b4U 0x1c48de0d1490d5994d901448c48261d9484d027f0a4c8160210b305105106086203e029) b4Z))
 (b4U 0x164562735543670357161354023142079685143204c8a41e5a1504c813228879685432104f0a0a5e19450c8122150978654132048852261d94c8501428b0987652314050a2a320580842c906086203e0e7) (b4N (b4N (b4N b4Z
 (b4U 0x1b2ab210a31b2a0a9120998052292112180a824888c0c40e003e00a) b4Z)
 (b4U 0x42561657174263754135342200a86754310294b80a61d950c8424d282987654123094062261d950c8424e182a4924220b014888a0a80e003e089) b4Z)
 (b4U 0x804af0a0c686c88eca8ce2a46642130eca86420b3d444c3b2a10982ed50530eca86420b65144c33aa118833344912cea84620b3ca244b3aa09182ed28512eca86420ccc9444b3aa11882d9249c0642448844940c80e003e108) (b4N b4Z
 (b4U 0x64513674650261155403215243089675421309fc2c225d94850c2948a4c8160210b285045106086203e049) b4Z))))
 (b4U 0xce062a0a866b084c2a4e6eae2868424c114eca8604221b02453b2a1900886c0530cae862402ea924c32ba19080baa44b30f40286437e90543b28a019040a0950eca28604102814c32ba11880de84930cae8426037a114c32ba18810cd84330eac684202a9444c3b2a19080a150930eca86240285414c3ab219080db31130eac84620368c24c3ab210980da30530cae864201149444b2ba118803624912cae842600d891490890d05180e003e266) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x456475255146326351323124008967540321aab812299d500c4aa9e029876543210a74a2261d950c842a8a82897654312091289225d950c84255222a5124220b014a0610a10e003e0c9) b4Z)
 (b4U 0x3022a3102b1b4298b9b229908aa104c3b2a189041988530eca8640301620cc3ab2189037884552eca468211252254bb289a1044648534eca64821124a24d3b298a1044628582288484642a40c40e003e0e8) b4Z)
 (b4U 0x4a8ceac08a68e6ea828a266424c150ace42680cc7024c2bb189202f38a130aec42680aaa2244ab3899202e188330cea48620cbd144c3b29a10832a2a162211301520908920e003e0c8) (b4N (b4N b4Z
 (b4U 0x23a9b2b0aa11aa0921a8918054b2b9a081574c0530eac264815ba41544842c0542250450620980e003e04a) b4Z)
 (b4U 0x60352465435431246514213520089765234109d6512619d4904c27694290912211321510940c80e003e049) b4Z))
 (b4U 0x159cd1150a0d9d58d0e0551c4848c0229d950c8051be0298765432104cd49261d950c84132d225987a012434c9482a595d040c886d04a8756423011e940a61d5908c413042498756423104bd08a61d5908c052dc21a875643210380622a1d5908c409698298657342102f84a2a195cc90408c924a87564132023048a48448682a11180e003e1c7) (b4N (b4N (b4N b4Z
 (b4U 0x6cca6aa42c8c8628a824640130eca864215a94452892110580a44444608a80e003e02a) b4Z)
 (b4U 0x1518994d1d85484c5184d094c802255d90c8423e14489675421308f650a2595d084c23d122e0320a28428490890c80e003e069) b4Z)
 (b4U 0x6c8aa8e6ca4ce84c6a2c2442860114cae62480f5a8444b2b918a02ef91130cae26480e3e40cc33aa19083d551112eca84620ec91844bb291a083a845191211301320508920e003e0c8) (b4N b4Z
 (b4U 0x194dc8150dd04c8d185084d8942295d8d008692e0492110a14321510940c20e003e029) b4Z)))
 (b4U 0x6752145467465071466374520323120897651043232b0a1a5e144810cc4424697851240331108a5e19508c40e4a849786542130392a0a5e1950840ce2281968754321033e2a21a5d508c40ae8a486975421302ba28b205806108c0b08d003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x206403565365153265413122409876543201a5b086619d4850c2aba44a867530412a9490629d940c50aa1181c1144242442644a40a40e003e089) b4Z)
 (b4U 0x281320228319aa3aa30b289918a10452b3901a0c60a2112aec6248106e2844ab3990a043c88312cea64821105184c3b2a190833f321a2211301488508920e003e0a8) b4Z)
 (b4U 0xcae10806eaccaca90a48e2644682130eca84260bb611543b29a1082dd45150eca84620d1912543b2a118837428930cea64280dd8a144bb29a10833425152eca84620acc9254bb2a10982c0245c0642448504940c80e003e108) (b4N (b4N b4Z
 (b4U 0x150d158594d048d4508c80291490882c0542242450620a20e003e00b) b4Z)
 (b4U 0x14c9950954514c885050cc026959c8d00688e02a9121218321510940c10e003e029) b4Z))
 (b4U 0x2165370726346583752447654013210769854032152b0a261d950c08549424987654320152508a619d508c40d6a24986754213035a88a25d9508c40d6924897654213035a48b40540610940c80e103e0e7) (b4N (b4N (b4N b4Z
 (b4U 0xa4ca6c82aa6c4a826248640150cea286415b280c828890c191281490620a80e003e02a) b4Z)
 (b4U 0x18d4190115855519590508c848c2259d500c4a62d04987654321095490a61d9508c4262188c5124220b01508540910e003e069) b4Z)
 (b4U 0x2ba018b91b228aa8a3922899231004d2bb21900c0fc0530cea8042702184543b2a18903a145150eca84260e991154bb2a190841329148644450520910c10e003e0a8) (b4N b4Z
 (b4U 0x588ddd1d4d59189515048cc841da25490c0698c22c8160181290448540940e103e029) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRLLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x564575466243516253213431200a867543210a9a90a29d950480ea5981c0348a48444608a20a80e003e049) b4Z)
 (b4U 0xacea8cae686a8e426684c6248420130cea86403161244c3b2a1900c5648930eca86402bd9144c3b2a189045730512cea684210d0a44c3b2a189041e28580a924888a0c05480e003e0c8) b4Z)
 (b4U 0xa8cea64a8ec2a2eac682e2864460130eca64280be9214c3ab192082dd44930eac64280b591144bb29a1082ed29112eca64280b90a144bab1a0902cf25112eac64820b109244bab190a02b9245c0641444860a20c80e003e108) (b4N (b4N b4Z
 (b4U 0x1a92229298928922a19880682a9108580a44450610980e003e00a) b4Z)
 (b4U 0x6017527436156545323412342009a76514023933812259d50c08670c419050c190a90490620a20e003e049) b4Z))
 (b4U 0x64725316354671457668327125430098765431204a789261d950c84129e229587a421034a5882a5d950c408d2604a97654301234980a2559c8c500abc8489567234102af20a2559c490c0cec81987654312029309261d950c840a4c22987654321032508661d5908c4127a24987564213049e88a25d5908c411c124897564213047048aa4301510940c80e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0xc60a8aca28cca824a648246130eca8642158d4162892110580a44308540910e003e02a) b4Z)
 (b4U 0x932a2ba9b0a9a0128b1198210a304c33a9218835f26112eca48620db83844bb2a19083c90c5902c0421604aa0a20c103e068) b4Z)
 (b4U 0xae90c06a04e2c6aa4cc6a2484628130cea48620d82c82b53ca1810bc9b0134cae02846f228844bab210982e892130eac64280ba64144bb29892036746130cea68420f1cc84c33aa19083c631192210b01508510910e003e108) (b4N b4Z
 (b4U 0x656573452352164261432143008a67540213a3f42261d950c8428d28898765432109c492261d950c8427a244c4524220b01308508980e003e089) b4Z)))
 (b4U 0x1d915159590dd890d490c55c4884c02a1d94c4900d9608987562314020f2222595c4c900b648189765423103508a225d950c840d0a24987654321036262261d9490c40bf13098765423102f64a2a2422602a41210e003e107) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x3510264776317676431542324509876513240aaa60aa1d944c9029b181a867531420aaa512619d4c50829b1419867513420958492a1d94c490256122c4342248442620a11240e003e0c9) b4Z)
 (b4U 0xaba211b3b2981bb2a9a28118a09043cb28a11836e5210f2ca86240f25424c3b2a1188475161902c04216505046106403e068) b4Z)
 (b4U 0x30baa292c398aa1ba393190a1900452b3891a0351c0330eca86240dca914c3b2a1890371a42aed1402648dae905432ba1900ac1a0550eac84260aae80cc3ab2109832084530eac82064c5610c4bab1a10834925134eac84260c349144bab21009b02243212243445048c0c80e003e168) (b4N (b4N b4Z
 (b4U 0x31b8122b0ab32920a11a89218453b2980a1586c0912eca8624158d1252892110580a824a0610a10e003e04a) b4Z)
 (b4U 0x951945959cc4d50544cc91080225d94d084285e9095a8624103a15a02a595c84d0252e1089657321409072422595c84d025f484896573214092b20661d950c84277290a9108980a44450608980e003e0e9) b4Z))
 (b4U 0x2634710162351634772576545043210987654302151909261d950c805464229876543210519086619d508c40d2a24986754213034a88a619d50840cd2a21897654231034a49225d95084c0d2922897654210334a48740540610940c80e803e127) (b4N (b4N (b4N b4Z
 (b4U 0x8ea8ca2cc648ca26a682440150eca862415e30152491114180a844908c0c10e003e02a) b4Z)
 (b4U 0x536061054651165564124342230a87654312096d80a619d50c8425aa48a49222283015088c0a10e003e049) b4Z)
 (b4U 0x4ac8aa8e2c8c2a624c6a2686440112cea40682fe28444b3a901a0bf7a0930eca86420fd92844bb2a10983f549130eca84620fd0c44c3b2a190838b26112eca86240b809444bb2a10982e724988a48441602a10a10e003e108) (b4N b4Z
 (b4U 0x5647136174645752362053432109876543102a5708a61d950c48295c21d0150182248460640940e403e049) b4Z))))
 (b4U 0x3a1319b3a0ba99229b4329190ba8090a044bb2a11880ec88912eca842603b22144bb2a10818ec88350eca684203ad24543b2a19080ea48950eca862403a921543b2a18810ea48314eca864203b4c2453b2a18900ed30514eca862043b4c0f20910a40a80e003e146) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x57635465624234615122133400a965732140ab58126195c84d029dc848965712340a8d20661d950c84277244a9108980a90450608980e003e089) b4Z)
 (b4U 0xa8c6ea4ac686e2a884ca2468240112cea4860311b0244bb2a109843b50912eca84620fb94144bb2a091834c46130eca84620b25124c3b2a091842831148a48441602920a20e003e0c8) b4Z)
 (b4U 0xa408a08a6c28e26cec24286644a130eca68420d42424c3b29a10834f90550cae86240ccd114533aa189033428530aec48620b5c924d2b3a189029f245c0624430510910c80e003e0c8) (b4N (b4N b4Z
 (b4U 0x9329b12a3322b281a0a10990680a81085912443083045407003e00a) b4Z)
 (b4U 0x5052564165632753643121324098765432109f120aa19d508c4269244a86754310298a90629d9508c427b144c1140628424644a40c40e003e089) b4Z))
 (b4U 0xdd0994d59105495d948c8504c0229d950c0851f6049857642301500912619d5080c53fa429867543210276512c1448860c85480e003e087) (b4N (b4N (b4N b4Z
 (b4U 0x229bb12b232a93091a90a18062892110580a42308540910e003e00a) b4Z)
 (b4U 0x14d459d14d84d590d4490c90802259d480d06466049876542130914a2261d95048c245a84897654321091294261d950c84244248a5124220b01444608a20e003e0a9) b4Z)
 (b4U 0x31a3ab202a13a92b30b9891099a0543ab118a03c8c1112cae24680d3240c4b3a992083df45112cea86420f55124c33a91a083ab26151211301520908c40e003e0a8) (b4N b4Z
 (b4U 0x191508114d9d4498d44c84d8902295d850c0a7e602a87652430197140a61d9490c427814290914214321510910c80e003e069) b4Z)))
 (b4U 0x70251354864625511732536446123009a5671320440980a6959c4c90102601a9567102433fb422a559c84c10f9502a9567213403e540661d94d0840bfc28987654312023b08a61d950c4088ec21a87654213040290aa1d950840d00a4189765432103f652225d9504c80f794289765413023de50642450648a20c80e003e1a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1194d558d59095048504c8c02615d90c84295481c4551180a884a0640940e003e029) b4Z)
 (b4U 0x3a0a812329c382b08aa229b10a1184c3b29a1083be4a0f12ca86420f2520bb44aa109846d161a02a04216506086206203e068) b4Z)
 (b4U 0xa0ce42ceca86a2882a6a46824640114cae28640e7300d433a898212e7a0952eca42806b2e81543b290a182a2a0330cea62840e6e224c33aa0190b9a88312eca84260d24c1453b2a081933530322218328508908a80e003e108) (b4N (b4N b4Z
 (b4U 0x450346614463152343212508a76543012b1050710d0490514181288488640940e003e02b) b4Z)
 (b4U 0x52534562145235143214300a4320a243425088c0c80e003e009) b4Z))
 (b4U 0x2182a02b123090b2b98b0a9191a04c3b2a09902a184912cea86240a94a454b3a990a02a428552ace68240a78944c3ab2118829f249c0644450488888c80e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0xa8c6ca46c48aa2244268860130cae642815ba40d48844c0548244450610980e003e02a) b4Z)
 (b4U 0x57406405452316572616221334098675432109a090a61d950c8425e988a45242243015088c0a20e003e049) b4Z)
 (b4U 0xa06c4e8cc8a62c68a4cea8226440114aec860430bf02452bb2188142ec0550eca68403076814c3b2a11883ae84930eca68420c6e11453b29a09043028522228321520920c20e003e0c8) (b4N b4Z
 (b4U 0x5045106576312632641243324509867540231a6c90629d94c50829f9848a675432109664c229d94c50826f124c5140641444604a40a40e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRLL : E19B.Tree :=
  b4N b4TLRLLL (b4U 0x131baa280b4382a12b43138a0ab8a19184c33a9a108062c6130cea8642018b1442cbd219008b9c4112aec042861df0844abb100a1877c1112aec420681e7014c33aa190808186130cea68420206144c32ba109804652130cae48260119444c32b990a004950530eac48620299284c3ab211880a649130eac8642028d224c3ab219080ab48530cae842602e1184c32b920980b845130cae426802dd124c3ab121880882a130eac84620220a4584882c04910e003e286) b4TLRLLR

set_option maxRecDepth 100000 in
private def b4TLRLRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0xc1d81909459195d1485508c84c225d94490c2a49848976503412a9060629d94850c272124c4344241444604a40a40e003e069) b4Z)
 (b4U 0x282a30231ab12a8b3bb1218a110984c3b2a1180c4c48930eca8420712d20cc3b2a1900b0044912eca84603128c244bb2a109844930512cea8460309ca244b3aa109842628580a90c888a0c21480e003e0e8) b4Z)
 (b4U 0xcc02a08ca628eaca8ec26826a464130eac86402be1424c32b9a100af645150ace84602bc1124c3ab218902f930512cae68420b70944c2b3a18902d524580aa2488860c05280e003e0c8) (b4N (b4N b4Z
 (b4U 0x302b21b12b8992b2099109aa0543b2a091857a48330eca86421594a4602a43212283045108c0c10e003e04a) b4Z)
 (b4U 0x18150c05d5cd94498544908d8d02a559c508c26f60498576124308fb1126159cc850254c41b2108980a884a0520920e003e069) b4Z))
 (b4U 0x1595cd0d51ca1985450a058dc50c8802619d50c84115a489867532410468912619d5048c114a4298756432104688a26195d084c116a2289756423102dc61225d59048c0889828967534210316522259d4c9040a0144896754123025650a61d590c840a0128896574123027c48b80c888a1091480e003e187) (b4N (b4N (b4N b4Z
 (b4U 0xa8aa6cc828a86a246864240152cea60483596824c3b2a118856431130eca8642158cc262892110580a82488540910e003e06a) b4Z)
 (b4U 0x3829292323299329b0a2b8a1899004d32b89a1035ac0352ace24860d7a80cc33aa190832049130cea84620e8d224c33aa1081b1548312eca84620e64c244bb2a1081b0c30322221424644a40a80e003e0e8) b4Z)
 (b4U 0xc8c2e04a4ca2acae244268668112eca62480ee11444bb2a190834444530cea26840ee0984c33a9a090344249912c1421602a40a40e003e088) (b4N b4Z
 (b4U 0x464656516157315341323242008a75640132a3741225d950c842732429876541320a3452261d950c4828c944c5124220b01508608980e003e089) b4Z)))
 (b4U 0x7653805416052275165461471232430987654312032da2261d9504c80cb68485a970432132ba02a5d950480cca608a97654210332981225d5850c8080c88897561342020321261d950c840c9a889876542310326a1261d95084c0c928289765214303228a225d94904c0c8a24897652431032088a619d4850c09f928986752413027e492a1421602940c80e003e1e7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x356436576267144532145223100a876541230aa690a25d9504c82a49428976541302a7c50625d9504c8249922c4342242450608a20c80e003e089) b4Z)
 (b4U 0x8c6aa28cea64c84eac2e2446680130eca84620f8b284c3b2a11883d9c88eb34c426091cb20452b3811a0c55c2134ace264811130244ab3989203f28a112ace24860fce224c2b3990a03fe88330cea46820d45484c3b291a0835450930cea46821041284c33a91a0843148962211301450508920e003e188) b4Z)
 (b4U 0x3029a238832918a3a8ba989129a30543ab21098370c0930eac42860a9a424c32b990a02c890312cea68420db5124c33a9a10830924952211301510940c80e003e0a8) (b4N (b4N b4Z
 (b4U 0x3038229b30a3121a8a1989128602a4322228308520910c10e003e00a) b4Z)
 (b4U 0x1814dc4911449c5990d0854cc802299d45080e506028a765241308ff806a5d94d04825f50189675321409d910a25d950c40a70c419090c1922884a0608a40e003e0a9) b4Z))
 (b4U 0x1810d541c9015098d4c59d94c48c85022959c04d0912d108a5671034244b422615d90c48135c5098576341204d71226159cc90413a44498765341204de94261d950c48137a4898765431204e491261d94d0840eda3098765432103b68a2619d5084c0e3190986752413038c62341421602508920e003e187) (b4N (b4N (b4N b4Z
 (b4U 0x3b02298b2b0931a1928a992044bb2a109856d30514eca82065588c0e01a0922218328508908a80e003e04a) b4Z)
 (b4U 0x54562035736175526123413240897654231095ea0a61d95084c254184a4524220b014888a0a40e003e049) b4Z)
 (b4U 0x3930a3432a3a32a39aa12989190833c4a88121bc1850d2f0a24086f261233cc2891823be84530cea84620f4c924c33aa1908380245902c03085088c0a80e103e0a8) (b4N b4Z
 (b4U 0x54981194d195919094c108448c261d9490c4288230d0150210b024886a06086203e029) b4Z))))
 (b4U 0x624f0a30a6ecf128ca4e864d0ca8046210cf2a208642e614433ca8a0190b98490cf2a286042e6114bc32a19080e05112f0ca84620381424bc32a10980e05052f0ca8420634140cb3c2a19080614912cf0a84620185224b3c2a1098061484f12ca8642024c543c4b2a1188093148f12ca8426024c517009808c0c816103e1a6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x455547361462536251232341009867541032aa942261d9508c42a61889876543210a8c61225d9508c424e928c4924220b01504940a10e003e089) b4Z)
 (b4U 0x2a2bab141ba309a0aa8b38a1191804c32b990a046344530eca84620be8c24c3b2a10982d630530cea68240b3ca44c33aa118834f28930cae68420b64944c2b3990a02a1245c0648442848a21280e003e0e8) b4Z)
 (b4U 0xa86ece108c264e868ce2264a84a112eca84620b564844bb2a1900ab890350cae84620ced18453ab11a0834230914eac46820d0cc14d32b9218833e24590a84424602a20a80e003e0c8) (b4N (b4N b4Z
 (b4U 0x1b0a239ab21b22aa810910a18680a81085912503103045806803e00a) b4Z)
 (b4U 0x53602605454661565212431423098675301429ed82225d9504c827aa4889765431209e891261d9508c4273188a4924220b015048c0a10e003e089) b4Z))
 (b4U 0x67654374376535715264246123210089657120434134422595c8410d04d0889657132403daa422595cc4900f6a8889756132404648c225d58c49011922898657132404ea6426195cc49013a98898657321404e861261d584c90086950987563124021a52322482842c04910e003e167) (b4N (b4N (b4N b4Z
 (b4U 0xa82c48ac82aac4246a86640152cea408635bf0152892110580a48448608a20e003e02a) b4Z)
 (b4U 0x645051025631612346123342450897654321090662261d950c4823e982a4924224301508888a80e003e049) b4Z)
 (b4U 0x2a31b2a22b411b8a9222891198804c3b2a11883e2b10b34f006284f86c0452b3899203d0a1112cae26480b7e4444b2b891a02d490930cae64280e2640cc3b291a083e050912eca46820e78c844bb2921883b331194211301450508920e003e128) (b4N b4Z
 (b4U 0x45365572762154354124321300897561423096322261d950c84292988a8508580a844a08a0980e003e049) b4Z)))
 (b4U 0x5638704540671256815475611432230a8567103243c5442a159c4108cf2d0489576431203b91426159cc9040f244489765241303c0942259d4c85008b99089675321402f461261d9490c40f513098765423103d24a344421602890a10e003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x3456524622456412141353008956741320a1d2222559d08c4283481c4950980a90490610980e003e049) b4Z)
 (b4U 0x202b3822833929b1b289b09190aa04d2b38189245ea2134aec08427186844c2bb219083f48a112cea824610391844b3a8921842b44930eca84620ee4c84c3b2a11883c3311a0a10b01490510910e003e0e8) b4Z)
 (b4U 0x8cac86e2cac48e26aa482644860114aec80264e4284452bb20819390a0912cea82640c214444b3aa189030850930cea84620e21244c33aa190838848930cea82640e3cc44c33aa189038f30988a40c50602508980e003e108) (b4N (b4N b4Z
 (b4U 0xd958589190c4950c494c0294490882c0544242448608a80e003e00b) b4Z)
 (b4U 0x53464651243261165122354300985673214095f106259d508c4278a30d0908980a48310540920e003e049) b4Z))
 (b4U 0x4152536435143261243251400987654213053248b10d888a0d11480e003e027) (b4N (b4N (b4N b4Z
 (b4U 0x2ba31aa1b2a1b0892092918054b2ba0099576c0512eac628415f642548842c0548244450608980e003e04a) b4Z)
 (b4U 0x547052036156526365123431240896754013299b42261d9508c4244a48987654231099862261d950c84265984c4924220b01504540910e003e089) b4Z)
 (b4U 0x33a92b21231a3291a3898a190a804d2b381892414a2134ace08247062844c2bb219084078a130aec682410562444b3a8a19040e4a112cea26840c5cc844b3a8a1903a7311a1210b01450508920e003e0e8) (b4N b4Z
 (b4U 0x435451675112663241252433009876543210a6541225d950c8429994889765341209784a225d950c8423f924c4522228301520910c10e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRLRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x30466355671355362541213240a876531240a9290a29d944c902a4942c1144241444642a40c40e003e049) b4Z)
 (b4U 0x32a02a302a1328ba99b93109989204c3b2a189043688550eca6802518124543b2a1900c5c48952eca86420dbd14453b2a188144a30380692488604a40a80e003e0a8) b4Z)
 (b4U 0xe8a0a68c6ae4c24ac8a862642480134ace24806c7f014c33a9a100aaa60550eca86240c8541543b2a1900b2050352cea68420c78a24533aa190831d28548644450490890c80e003e0c8) (b4N (b4N b4Z
 (b4U 0xe88acca2c6a6a8264648240130eca864215f12262892110580a82308508980e003e02a) b4Z)
 (b4U 0x7450163564166545361234232009a765140239cd812259d50480e55302a8765321409d090aa1d950c04a73a41a4320a28290450620a20e003e089) b4Z))
 (b4U 0x377146556271345432236215340089765143202c094225d9504c80b024898765312404ac8c261d944c9012b22898765213404b0892619d4508c0e2990986754123038a62341544842c04910e003e0e7) (b4N (b4N (b4N b4Z
 (b4U 0x4aaca8c4a62c8a268684240112eca846215b0a462892110580a824a0610910e003e02a) b4Z)
 (b4U 0x284a6aa6268442a64a28801886c2450684a40940e003e008) b4Z)
 (b4U 0x30ba29b23a938a922bb1918a1180452bb20981354c0514aec82640d5300cc3b2a1900bcca4530eca86420f3290abb4508121bc5a4150eac86402b7a81543ab219082dea0330eac68240e8e114c3ab1a0813a384330eac86240c18914c3ab21881306243212283445208a0c40e003e168) (b4N b4Z
 (b4U 0x5064264563356515421231432008a57614320a1f806a1d94d08425fd0189765234109d8512259d4d08427094190910a14322510940c80e003e089) b4Z)))
 (b4U 0x4546571380652715367716212323409a5761230436780a61d9508c40ddb289876543201370c89e5a288410cdbb2098657304211f2c2225d58500c880b0489756243011e0c0a61d58c9040e0284987564231037ea0a61d5908c04df281a8756432102f88a2a195d048c0bba22a8657412032e288629d590c84097128896574231024848aa0c88848940c80e003e1e7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x4551076441773243251325234609876543012a70606619d4d004a9c141c4341244450604a41240e003e049) b4Z)
 (b4U 0x3013a02282a31b91b28ab099909204d2bb01920c5ca2114aec2648116e8444abb189203ea8a112ace62480fbe20c4b3aa118844046130eca86420cf4c84c3b2a1908368311a1211301490508920e003e0e8) b4Z)
 (b4U 0xca4e60ae08ac82e6ca2ac2846864150cae40682e07084c3ab189202a392112cae64280ba640cc3b29920837e46130eca46820de5144c33a9a10833932152211301504910920e003e0c8) (b4N (b4N b4Z
 (b4U 0xae48ac8a62cc846862426a40134eca68421618a4602a0922228321520910c10e003e02a) b4Z)
 (b4U 0x118148cd8958499448d0d4502619d48d04287228d2152211301488608920e003e029) b4Z))
 (b4U 0x54dd5c8d09940dc991a154d81084c425e19450c8148a909786541320522a2261d9490c413f0b098765423104fc2a261d9490c412887098765423104a21a320580842c90a08c203e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x8ca6eac2aa868a248642460152cae8420759f044c3ab0a11856991112eac268415e642542842c0541244460640940e003e06a) b4Z)
 (b4U 0x4567467531472165131352342009875623140946a0a619d490c423e144895762314090a50a2595c90c425d924e03212244224a08a0c80e003e089) b4Z)
 (b4U 0x468ec6f02caa2c28a86428a6440150eca86402fce81543b2a19083f3a0330eca68402fcd814c3b29a1083f360334cea86241010a14d33aa188140428330eca86240c34914c3b2a188130d24389248448510940c20e003e108) (b4N b4Z
 (b4U 0x1154598d8914d88484cd11402259d48d04285a90c9161211301448508940e003e029) b4Z))))
 (b4U 0x1880919d8150d951491dd58c4d0c842619d50c840a0448897654321027d10a61d95048c0a0a82a8657432101fc8a2a195d08c407c224a8756432101e688a259d508c4098944897654231021450a2595d08c40979248a7564312024a48b80c84860940c40e003e147) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x18d415015191885188c49084cd42619d50c842a7144a4524224301508940c40e003e029) b4Z)
 (b4U 0x329b922a2b9a939b0b2289a109002c4d31809246da8134eac84620e4e8444ab3a099035591112ace84620eda40c4b2b990a032a88912cae42680c5220c4b3aa190846c28588980a90490610980e003e0e8) b4Z)
 (b4U 0x8e2480c6e26ac48c2caa8a0642640ed30a68420d7d283b4c2a190835c49112cea48620d49184c3b2a1908358445a02a04216026a06106403e088) (b4N (b4N b4Z
 (b4U 0x6aa8ca2ac4648c248462860134cea284616130144bb2a091857946130eca864215b91152492110580a84490620a10e003e06a) b4Z)
 (b4U 0x456316364373164651242523009a57612340a058222559cc850244c4198675324109fe8c2619d48d0427e228b2108980a84484520920e003e089) b4Z))
 (b4U 0x57317254316285536748367404213209678524310310c4259e1508c40c4308987654321032ac0659e1490c413899096785423104e262259e150c8413518498675432104f0606259d490c41200b089675423104802a340540842990910c203e127) (b4N (b4N (b4N b4Z
 (b4U 0x9ab238ba11ba9a2132899280602a0322228348520890c10e003e00a) b4Z)
 (b4U 0x347535746151461763145232200987653421091a892619d50c48247142e0324224422510940c20e003e049) b4Z)
 (b4U 0x488a6cac4682a46ca2a64280134ace26804f6b01543ab2109837344548642450688a20c80e003e048) (b4N b4Z
 (b4U 0x536405457644766511232214309a57612403a5b412615d908c428d4508967542130a488c2259d4904c274a28d0508580a44320520910e003e089) b4Z)))
 (b4U 0x15cc19d81d448515dc5919490508c8c2619d490c4107c44986752413041f10aa1d9508c4107a84a87654213041ea0a29d94c9041119848a7653214044660a29d950840d111819a67523410446512699d48c501119429a6752410344450629d950c840c39248a7654312030e48b10d08920c41240e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x541426634536556312062132140e4121228290490620a20e003e009) b4Z)
 (b4U 0xaccac8a66a8c84a824262460114eca864211c700cc3b2a18813c230348a44450688a41140e003e048) b4Z)
 (b4U 0xc6a68ca08a4c8c24ec86284246a150aec80642ea6844c3b2992083a648912eca68240e90a444bb2992083a128921221430642a20c80e003e088) (b4N (b4N b4Z
 (b4U 0x24551662354135324412009a67530241b0f42312490882c0541248308508980e003e02b) b4Z)
 (b4U 0x35463654782475361122145300a965742031a2b8126195c84d0240c84896571234099720661d950c8427f984a9108980a824a08a0980e003e089) b4Z))
 (b4U 0x2a0ab13a9ba1b38b2229091a19004c2bb1a0092cdc0912eca84260b314244bb2a11882cb50512eca82640b29284c3b2a19082c948930eca86240b21214c3b2a10982c730948a484416028a0a40e003e0e8) (b4N (b4N (b4N b4Z
 (b4U 0x22b12b2090b220b0a91a199004c32b98a1056044512cea26841580a170190514214288488640920e003e04a) b4Z)
 (b4U 0x36015475147372162441262335098765431209a8a0a619d4d084269248a87654321099e90a259d4d084251148c0948a444506028c0c20e003e089) b4Z)
 (b4U 0x392828b182a2b0b0aa1bb09a121904c3b2980a1436c1130eca864210f12844bb2a118843b49112eca864210e9224c3b2a190832946112eca84620add144c3b2a118843531149248441602a08a10e003e0e8) (b4N b4Z
 (b4U 0x15d0d159451cc9d550488c58c02a595d084c29fe089875624130a772222595cc8502a048198765342109fa92261d950c84291242a8908980a84460640940e003e0a9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRLR : E19B.Tree :=
  b4N b4TLRLRL (b4U 0x4009abb2229323498ac31baa1439099004c3b2a1810858c8930eca86402163214c3b2a1908058c830ad520286432f20453ab0a0190acc0914eac286042b301453ab0a1900acc0350ace240862ba82542b3892018aea0550ace248602ba80c4b3aa11880c888912cea842603222144b3aa10818c888312eca846203121244bb2a10980c484512eca8420631210d43b2a190806848950eca862401a121543b2a188106848314eca8642026cc2453b2a189009b30514eca8620426cc0c88650a40a80e003e2c6) b4TLRLRR

set_option maxRecDepth 100000 in
private def b4TLRL : E19B.Tree :=
  b4N b4TLRLL (b4U 0xc08a61084a0a6e82caa62e2ec4624648112eca8462016e2244bb2a109805b88512eca8642016a1244bb2a189005a84550eca6842013524543b2a190803f48950eca862400fd2154bb2a190804b45152eca864201211254bb2a189004844514eca86420190c2453b2a189006430514eac8642010894453ab2190803524914eac862400d491701910a40a80e003e1e6) b4TLRLR

set_option maxRecDepth 100000 in
private def b4TLRRLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x141c95918d9cc48d590c485490261d950c80670421a876531420a7c912a1d94408d29ea418a76513420a7c51229d94048d29e941c1144242442644a40c40e003e0a9) b4Z)
 (b4U 0x8a6e08aca84e86ec428c244662a114ace264810fe8444ab38992043989112ace24861076224c2b3990a042588312cea468211052244b3a9218837e311a4211301450508920e003e0c8) b4Z)
 (b4U 0x33a2b32a39a11b89b2920a9109804c3b29a010af6c0930eca68420bd5224c3b29a0902f448530eca86420b50c24c3b29a1082f328948a48448602a21180e003e0a8) (b4N (b4N b4Z
 (b4U 0x2a092a122890909a9b1a00648b2108580a82460510940e003e00a) b4Z)
 (b4U 0x14d185954dd45191944908c8c02695d81048e61e049a5670321492980a615d90c8426bc50895761234092b10a619d4850c26ca24b1108580a90490510910e003e0a9) b4Z))
 (b4U 0x405736256051714577261475132423098567431204836115aa5c410c920580986574321047f5226195d0c4811f544578a60143247b502a5d950c804b6d08a9756430212134122559cc85009ec84895672143027f2062595c850c099c48896572314024d1122595c490c0c0c41897654231047861225d950c4811d9828967543210474522619d50c8411c944986754312047050b11301510940980e003e227) (b4N (b4N (b4N b4Z
 (b4U 0xaca6ac82a2a82c6286448640130eca2486157d2170191114211290448610a40e003e02a) b4Z)
 (b4U 0xae26ae84686acec8ec6aa04822640f0d2a248611c14834bc2918a04685090f2ca428611c0a44b43a990a0468289902c04216443045407003e088) b4Z)
 (b4U 0xc0a6e0a2a902caca8ec282468446150eac24608eeb02543ab0918233ec0512eac28460e224444bab109a02e590512cea46280efd1244b3a9a1083bc44530cea62480e60944c33a9a10830524554210b01520920c20e003e108) (b4N (b4N b4Z
 (b4U 0x98d91455499054d108c480310d0491114184290488608a08e003e00b) b4Z)
 (b4U 0x3402553516652621254331409876514320a0ca22619d450c8288a82ca161210b01448508940e003e049) b4Z)))
 (b4U 0x70136568525643654314752724132008a576210432fd812295d88500cbf602a8576120432b3412a15d84900cacd02897653421030121225d94d0480c048289765341022ff20661d94d0840be24498765341202f890a25d94d0840be94489765341202fa50a28428642a40c40e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x81140d9d9d1459158d44d084c82a19d4850c28fa249876514230a84606a19d5048c2ad950a867531420a9a512619d4c9042a4141c034a242442604a41240e003e0a9) b4Z)
 (b4U 0xac86c8ae6a648ae4c26c2442680130eca68420df72442cd3a1809468c8114ace2486112b0444ab38a11841f89130ace642810d620cc33a9218833751112cea46820f81414c33a91a083f94a130cea486210b9244c33a91a0844148564211301448510940e003e148) b4Z)
 (b4U 0xace08cc0a86ea864c6c8e2684a42130cea86420ab611543b2a19082ad44550eca86420a94c14c33aa19082a5285c0644450520920920e003e088) (b4N (b4N b4Z
 (b4U 0x132ab08b231b210a2a1911804c33aa1009d85a1112eca826415a89462492110580a884a0610a10e003e04a) b4Z)
 (b4U 0x19519509545114850c84cc02295d90c80683602a4322228348520890c10e003e029) b4Z))
 (b4U 0x70516246353546651761452334122009a57620143321822695d8c4810a36029a5763124028d80661d950c8049e54298765432102795056629c0490d45540a87561340235f40aa1d584d080d7d01986754321051112225d950c48143c42897654310250f10661d95048c0a12829876541203284a0625d9508c40b894289765423012e250642430648940c40e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0x302822b21b0a31a20919891285433aa118857648312eca842615c4c1608a4321228304520888a40e003e04a) b4Z)
 (b4U 0x465035054166141763123423250a87654213093688a69d94904c253142e0320a28290490620920e003e049) b4Z)
 (b4U 0x2b38b1a91b210a2a31109a1a804c33a9892034452130cea82460d8d414c3b29a10838346130eca86420e11124c3b2a19083d2445922c2421602508940e003e0a8) (b4N b4Z
 (b4U 0x1256051643574565263042412309876524310a1a8c261d9508c4286a28d0150210b024886906086203e049) b4Z))))
 (b4U 0x30392282a19ac233ab3938b2b19098920453b2a18108c0c0914eca864023030154ab3890218dda0952ace24806376814c3b2a19080de84930eca8624037a114c33aa19080bd49130eca864202f1224c3b2a18900bc48512eca846201c8c244bb2a109807230512cea68420370a444b3aa11880d528912cea84260354a14888a0c85480e003e1c6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x19c81501d518c5990c84d0c8494229d95004caacd048976543210aa290a61d950c48266124c5124220b01508608a80e003e069) b4Z)
 (b4U 0xa0c608ac4a8eea2c8c4a8624246130eca48260f9e11543b29a10844b49150eca682411212144bb28921840230530eca24807014c0c4bb29218845b29112eca24861168a14c3b289201c61283806824888a0cc1420e003e108) b4Z)
 (b4U 0x8a8cac0a68e2882c2ec6264464a130aec82460cce11543ab1a1082b245150aec64820b391254bb2a099033430912cea68240acca454b3a990a02c0285c0644444504940980e003e0c8) (b4N (b4N b4Z
 (b4U 0x2a319ab219b2a30920929180542842c0542250450620980e003e00a) b4Z)
 (b4U 0x356416472562614651223543009856732140951106619d4c904278a30b2108980a88488520920e003e049) b4Z))
 (b4U 0x5435716748562125673164313242008a7654320147180a29d950c8411c60198765432014ccd0a61d950c84133341796a8102434d4d02259d5004c8b4b089876543201206c0a61d950c84081b01a8675432104d090aa19d50c80534241a875643210332622a1d5908c40c6982a87564230131a606a19d5084c089142a86754210322450692490890a11180e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0xb322b109bb2a99192a0a118044bb29a09056d29112eca842075a0a0e01a0920a14322508940c80e003e04a) b4Z)
 (b4U 0x3754605456624634714523321098765431208f708aa1d94d04823da22e03242242884a0608920e003e049) b4Z)
 (b4U 0x62cea8e20e26a8c8648ca04864a20cf30a42608f6e1133cc2909a03db84330eca84260f60914c3b2a1081bd8243902c03045208a0a80e403e088) (b4N b4Z
 (b4U 0x158950dd185515918904c4c8802a1d94c104a65508a96752401395b412619d500c866d14490310a18321508920c80e003e069) b4Z)))
 (b4U 0xc05d959d5150985d50d0e1c90848c0261d950c804e6e22987654321039b885d65a908c40e26209a5671320434580a6959c4c900d1601987654321037b4a261d950c804dcd2298765432103734855e5a90c840d2d20a95671024333b422a559c84c10abd02a9567213402af40625d590c840bfc2898756431202f108a61d590c408bc421a87564213037c88aa1d590840cdf22189765432103324a225d9504c80c6922897654130231a48642450688a20c80e003e287) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x9499611cc58c854518550d0c80261d94d08424f982985762341093e50a6195d08c424f922e0322222430520921120e003e069) b4Z)
 (b4U 0x22ab29a31233128a990989a00543ab21900bcd31148a48448682a11180e003e028) b4Z)
 (b4U 0x8a4c0c86aace8c6ae2ea2646284112aec62480bd62844abb10a182af88930ace26480bfe20cc3b29a10836c4a130eca86420cfd2244b3aa118837e461a2211301320508920e003e0c8) (b4N (b4N b4Z
 (b4U 0x41351665463461234523200a976534102b0e9070152190914182288460608a40e003e02b) b4Z)
 (b4U 0xd19558549d855185c488d10c02619d4d08428969065a7934012a15a02a595c850c28461098657412308ff2426195cc850255c8198765432109e2a4261d950c8427ba82a9108980a44450610980e003e0e9) b4Z))
 (b4U 0x1851614c149099cdd198508c50d4261d950c8414cd8456a870123452f602a559c500c89d504897563420132f22225d5908c04a7484897564312029f20a29d9508c40dc1848a7654310237660710c50684a40940e003e107) (b4N (b4N (b4N b4Z
 (b4U 0x2312b98a131bb1aaa309099004c3b291a0857b48912eca648215eca2608a2120621424642a40c40e003e04a) b4Z)
 (b4U 0x1d11585954499cd0d84d4c9080225d948050e63d08987654321092a94225d950c84255a42987654321098854225d950c84263148c4924220b01510610910e003e0a9) b4Z)
 (b4U 0x399023813228b1322ba328aa190984c3b28a19040988550eca8264102521453b2a190841930514eca86403060c0c53b2a190831824588684490620a20a20e003e0a8) (b4N b4Z
 (b4U 0x5163517646146535252044332109876543210a60c09da6150c84298b01d0150210a44450610980e203e049) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRRLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x18d8d519515c49498c494904c02299d500c4aa6d089876543210a82a2225d950c4824d128c4524220b014a0610a10e003e069) b4Z)
 (b4U 0xa02c06c08ae42e28cc4a84682a46112cea846211762244bb2a190835b84952cea84602fad22543b2a18903fd48534eca84621154c2453b2a188144430380681488650a40a80e003e0c8) b4Z)
 (b4U 0xa02c4e8cca86ca862aac48626440114ace40268c53045433aa0811b13a0930eca84620c4a40cc33aa118831128910a18321508940c40e003e088) (b4N (b4N b4Z
 (b4U 0x232aa328b3991a311a0a899004c3b29a08157f48312eca682415dca1602a0321224430648a40c40e003e04a) b4Z)
 (b4U 0x18151d4994d855198d0c4848d002a19d5004ca4d50898675432109be52261d94c09067094290311211321510940c80e003e069) b4Z))
 (b4U 0x5e0dc8d1500d5a05195855600904c819e61450c80a63106798541320298c219e6150c840cab0297865143204a25425e19504c8128948978654312049c512619d450c811e930986754132047a4a320580842a906086203e107) (b4N (b4N (b4N b4Z
 (b4U 0x29aa8b0b0b231a8a12119900453b2a0811d68a1112eca826415a4a462492110580a884a0610910e003e04a) b4Z)
 (b4U 0xe2c64e8ca6c68a0a4ca860842642130cea42860f8c544c33a920983e314912eca42860f8c3444bb2920983e30c9a02a0421644940c80c103e088) b4Z)
 (b4U 0x13a8b2a2a0b80a339b2a9182109903b4c2921883c9320ed30a84620f24c43b4c2a19083c530912cea48620d605844b3aa1188358151a02a0421602990910c203e0a8) (b4N b4Z
 (b4U 0x505056435626731256413221340a867542310a3c90a61d950c806849819876534210a04522a1d9504c0a8e941c0348a42450608a21180e003e089) b4Z)))
 (b4U 0x6531271654627073655744530432120697852104336f091a5e148500cdbc22978654321035aa125e1950c480d6a82978654310234aa065e19508c40da0a4978654213036828b205806208a0b08d003e0e7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6654157651372524631324234009876543201a7092261d950c482992428a76543201ab452229d590c80661128c4940a44450602a40c20e003e089) b4Z)
 (b4U 0xc68aaac8a68a64c6824262840112ace26480f5240cc3b2a1890471251892a1301510940c80e003e048) b4Z)
 (b4U 0x4e6e8cc02a28e8af02ca828a6446130eac46820d361244bb289a102b884550eac64820d351254bb298a102b844514eca86420de0c1453b2a1900b7730314eac86240c6091453ab21900b1024390684490620a20a20e003e108) (b4N (b4N b4Z
 (b4U 0x8a064cce2ca4eca2a4686428130eca84621618a24533aa0091d8328330eca846215c492621a1120a28302508920c80e003e06a) b4Z)
 (b4U 0x45625465456736125133212400958a613402a219022559c8c5023f4488956712340933106619d50c84287a44b0908980a90450508980e003e089) b4Z))
 (b4U 0x1cd499950cda1545cd15d09904488026995c4c8112e602a9567102434e7422a559c84c1131d02987653421051f0a261d950c48146c22a86754312040490a25d94c9040f89848a765412303c260a48444642a20a80e003e107) (b4N (b4N (b4N b4Z
 (b4U 0x2923b1a2b30a9a3a2899099004c3b2a118857330930eca8420759cc0cc33aa118857728930cea862055d8a0e01a1124221424644a21280e003e08a) b4Z)
 (b4U 0x158055951d049d9c491048c8cd42a1d590c8065d288a876542130972a0aa195d0c8425b222c0950a48428602940c20e003e069) b4Z)
 (b4U 0x39303a3028b8aa8b19b290a19912044b3a992083f788512cea46208fa220d4b3a92180bfd49150eca28604fc520c53b2a188140230314eca68402e7c94453b2a188130e24389288488604a40a20e003e0e8) (b4N b4Z
 (b4U 0x18150811558d0d189844cc885142295d84c90297d0898567132409b7106259d508c4294230d0908980a48304540920e003e069) b4Z))))
 (b4U 0x530354760452764734576521242310987654321022320a619d504c808524298657324101fc892a1d590c4807e2228a76543210204522259d5084c0801428a756342101f44a22595cc90407c1248a657421301ec48b80c44860a20c80e003e127) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6450347554612662741232134508a76520143aab81261d950c842a8a508976541230a8092261d9504c82ab24498765432109cc8c261d9504c8245a24a5124220b01504610a10e003e0c9) b4Z)
 (b4U 0x8ca6c2ece8a284e2ac482464860112eca468031370444bb292180c4ec0512eca842610912844bb2a091842249112eca8642102d2144bb2a109838846112eca82460ba91444bb2a19082e544530eca82460ff8a84c3b2a11883ec28549248441602a10c40e003e148) b4Z)
 (b4U 0xca844caa8ce6426a8c8a26684200b152e82604d7ec044b2b8a1182db91112cae24860aaa424c32b989202bb90312cea48620d55144c33a9a10835e32194211301504520920e003e0c8) (b4N (b4N b4Z
 (b4U 0x8a28ec62ac8c4a624c6684a0134eca628415b492622a0322228308520910c10e003e02a) b4Z)
 (b4U 0x159005cd951859d4d5c48d08c80269d9440c9255e089a67514230911806259d50804e7d304a8675314209de912a59d4c409273a41a4521228282460604a40e003e0a9) b4Z))
 (b4U 0x1d594d1c4dd9515c94990d844c890022595cc050905d0898756432103c8a422595d04c80ee28889657432103f2a0a2595d084c11b22898756432104ea6426195d04c813698898657431204ce61261d590c840b5150986574132021e52322481860c04910e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x6a20a8a22acac82846c8446150eca682415d30152492112180a884888c0c10e003e02a) b4Z)
 (b4U 0x635746045614557546124321230896754012392741261d950c84244a82987654231092462261d950c84248984c5124220b01488540910e003e089) b4Z)
 (b4U 0x1a038812aa133288b110a9a21844bb2a190835d52130eca68420f88984c3b2a19083d9251922c2422602890a10e003e068) (b4N b4Z
 (b4U 0x435616454767635311232524009876543210a0d90a55aa0c409295e40a965743201a31812a595d0c8065ce02985762314095310a619d50c48292242b1108580a90450510980e003e0c9) b4Z)))
 (b4U 0x7465637065141568164274521322430987654321041f11261d94c810509442a87653412041c922a1d94900c506a428a7654312043660a29d950c4090b181a8765342103fe52261d950c480f114298765431023aa506a1d58d0840cd92898756431202a648b10d10910c11480e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x185490c99dd519d55140d04848c21e594850c288288c8160210b242823085806803e029) b4Z)
 (b4U 0x3b3b2299b2a129b8a93a09910a0044bb2a009944ca1112cea826410214444b3aa190843c50530cea84621095244c33aa09902ff25189240c50602640a10e003e0a8) b4Z)
 (b4U 0xe02ac4a88a6cc2aca8e646824640114cae24068e8b0254b3aa0109b8ca1130cea68420e86244c33aa19083a088320a18321510940a20e003e088) (b4N (b4N b4Z
 (b4U 0x1155948598d04c8c5091402914888a0c0542242450640a20e003e00b) b4Z)
 (b4U 0x184d5d59050959d0a05094c48c0261d58d08427c428a8756134209a8892a1d580904e63a21897562431094a4a225d588d04284124c2140641444684a20c80e003e0a9) b4Z))
 (b4U 0xea80ca28c4824ae26ec6a26464a8130aec48602ae30244bb2a10982b750912eca84620ad94144bb2a09182b54a130eca86240ad1214c3b2a09182b131148a484416028a0a20e003e0c8) (b4N (b4N (b4N b4Z
 (b4U 0x8c08a8c62c4e4c24a46a268130eca864215f14162892110580a44308508980e003e02a) b4Z)
 (b4U 0xdd4d5d19c998c5490548850c0261d94d08425c184a4522228301520911140e003e029) b4Z)
 (b4U 0x6ae882c6ec4ca642c8ca244a860114ace2486109f044c2b3990a042888330eca86420c95444c3b2a19083ab50530cea648210a9184c33a91a0842e45164211301488520920e003e0c8) (b4N b4Z
 (b4U 0x541376245741554621235432008967530142a87812299d5008c69b6028976541320a80a1225d9504c827d230987654321095289261d950c84244222a5124220b01490608a20e003e0c9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRRL : E19B.Tree :=
  b4N b4TLRRLL (b4U 0x1c3b12c82b3c02a09ab20b2b9b209219044bb2a0990094c9112eca862402532232bd4021908c1c8134cea826401d3044d33aa1890074c0930ace4286027e444c2b39209809f90930ace286402ae40c4b2b90a1806b89112cae482601ae2244b2b8a19006d88330cea86420301244c33aa11880c048930cea842602fd214c3ab2190808645130eac846202191244bb2a19080be31112eca846202f8c2522602a40a80e003e246) b4TLRRLR

set_option maxRecDepth 100000 in
private def b4TLRRRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x15949d19558d0548d19048cc4802619d5008c6a5241a876512430a3a89225d94490c2a5984c1148641444604a40a40e003e069) b4Z)
 (b4U 0x2b2a32a0bc09aa390b129892199004c3b290a01c5148330eca68421128c44c3b2a109844330512cea864210d8a84c3b2a10983f128512eac86420b34984c3b29a10834e25188a80c84890c11480e003e0e8) b4Z)
 (b4U 0x22832922b2093b2b9b1a8991892044b3aa0091b00a1130eca84620b85444c3b2a19082e950530eca84620ad5244c3b2a19082ca48530eca84620bfcc44c3b2a19082fe30989248441602540910e003e0e8) (b4N (b4N b4Z
 (b4U 0x130ab0a329ab09aa019a90920680a81085812484486a06086203e00a) b4Z)
 (b4U 0xc9d5105945988550c5148cc802a1d94d048241d019876543120906c06699d50c40a6f941c45242242884a0608920e003e069) b4Z))
 (b4U 0x98c151d51a4c6109858dcc94550c802a1d950c08515504a87654320145540a619d50c085153049867543201454c0aa1d950c840f3184a8765431203cc60aa1d950c408ec98198675432103cc512619d50c480f314298675431023b250661d950c840a2124987654312028848b10c888a0a41240e003e187) (b4N (b4N (b4N b4Z
 (b4U 0x8ac8ae6c6a282ca2a6484640130eca42861580a170191114211290490890c20e003e02a) b4Z)
 (b4U 0x8aca6c8a6e46c8284e8a26424c0152ace20648f02844c33aa11883b048912eca84620e84c244bb2a109831b30524221424642a20a80e003e088) b4Z)
 (b4U 0x1abb0aa23b28baa18b9b21099100452bb21900bb5c0514aec86420ce300cc3b2a1908345a42b2d1424068eee9054bab20811b88a0950eac84620b4e80cc3ab189203af84530eac80642e8210c4bab20109b0324322228348520890c10e003e128) (b4N b4Z
 (b4U 0x1595180545d104dcd1850c8c8942a19d504c82562428a75641230a3660a29d590480e8c1818a67542310a3a50a299d508c068e141c4342248444608a20980e003e0a9) b4Z)))
 (b4U 0x1480d5d0114dd8dd15a1c99450c884261d950c840c5c24987654312031708aa19d50c840ce244a86754312033890a619d4d08407d22498675341201f488a29d94d0840ce1848a7653412033860a25d950c8407d12489765431201f448b80c888a0a40a40e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x543656711476122453142325300a876513420a8891261d94048d29b2418a76531420aae51225d94408d2a51418a75631420a3049225d94408d263921c6142242442604a20c80e003e0c9) b4Z)
 (b4U 0x8c6e4aaac8a6ce628ac42624840152eca86402f7b014c2bb2190837f90530aec86420e7640c4b2b9892036889112cae68420da62144b2b918a03c388330eca864211b8a44c33aa109846c28549180a884888c0c80e003e108) b4Z)
 (b4U 0xa88a2ca46a26842e4a4266c80112cea86420d89124c3b2a1188362251a22a2422602940c80e003e048) (b4N (b4N b4Z
 (b4U 0x8ccca86248aa4c646a228640134cea82407614a0e01a0920a24322508940c80e003e02a) b4Z)
 (b4U 0x915d805451dc5495185158c88c2a1d9504c82462428976541230a1260a25d950480e839818a765423109c850a29d9508c066e941c4342242450608a20980e003e0a9) b4Z))
 (b4U 0x60747543457326651463236531212008a7654320148580a29d950c84121601a9567142032c940aa559c508c0b250198675342104ec922619d5084c12da4298675421034b690625d94d0840bf988897654213023a60a25d950840c8e9818967534210510522259d5084c143142896754210350c50642450850c91480e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x20282b311bb0b1290a9a099205433aa190857748534eca68205594c0e01a45212283045208a0a40e003e04a) b4Z)
 (b4U 0x5601263757162571543142542309875643210964a22a1d5908c4257282a86574213096688a2595d0840e56121c0350a42428608940c80e003e089) b4Z)
 (b4U 0xcac88ac64c82aa4c62864620152ace20684f4a8454ab390a01b7da0512eca86420f309444bb2a099034524588642450688a20c80e003e088) (b4N b4Z
 (b4U 0x16453515523514234123400a45212283415208a0c40e003e009) b4Z))))
 (b4U 0x2a6cc8a46ac88e2a4650e8a48260130eca864023a7114c3b2a19080e9c432b0d4846203a310453b2a1900896c0514eca8642025b00cc3ab201908b284930eac820642c6114c3ab208118b184350aec860422c914542bb200990b144550aec802462c510cc3b2a10980e324530eca8420638c90d888a0d11480e003e1a6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x564054263754154536123321400a976514023aa3412259d50480ea8b029a675234109e049229d94c850278122c4320a28288488640a40e003e089) b4Z)
 (b4U 0xc0a8a04c68eec88aca6ce2648462130eac62841191124c33aa109846344530eca84620b74c24c33a9a0902ed29130cea64280d18a14c3ab1a09033325130aec84620b38924c2bb210982b2245c0641444860a21280e003e108) b4Z)
 (b4U 0x22a9a3b23b1aa28b3a3989909100452bb21900b47c0530eca86420d15a43c3548099234168112cea80246ad584543b2a189031b49150eca84260ca121543b2a189030448314eca68420c74a44d3b298a1033628948644450520890c10e003e128) (b4N (b4N b4Z
 (b4U 0x6c0a668cc8268ca8264244a130cea648215d9224c33a990a058048512eca46281604c1608a2121220c22642a40a40e003e06a) b4Z)
 (b4U 0x5643545672362456112213430098657214309a12126195cc85026348198765432109e261261d950c84277182a9108980a904888a0980e003e089) b4Z))
 (b4U 0x1c0d5810d94151891098d84dc4884d42a5d58c49010d608987562314045f2222595c4c90126481987654321026e922259d4c90413e22889675342104f6892619d490c40fa13098675324103be4a2a2422602a40c10e003e107) (b4N (b4N (b4N b4Z
 (b4U 0x2a21b31bb0aa13891a90a18062892110580a44304520920e003e00a) b4Z)
 (b4U 0x70566053435742565412634321098765431208f660a619d4d04823d942e0324224422510940920e003e049) b4Z)
 (b4U 0x3b109b231abab139a229aa09910833c4a90821be3848cf30a42608f92114c3b2a10983e1245902c03045208a0a80e103e068) (b4N b4Z
 (b4U 0x56254064374153752143132260a97654102399941225d94904c27814290514214321520910c40e003e049) b4Z)))
 (b4U 0x547260537046834566157156132432098567210433ff4426159c4810cffd0889576432103f3142255d8d0840fcc4889765243103f094225d9508c40fc248897654321024064225d94d08409018898765243103fc4c261d9508c40ff12898765432103fa49342421602888a10e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1537256356673576450421423109867534210a58a41a5e14850c288281c8160210b02450520980e403e049) b4Z)
 (b4U 0xaeca6e86cae6284ca4c82464820130eca8642108d414c3b2a19084164a130eca862410ed224c3b2a19083922618a248441602610a10e003e088) b4Z)
 (b4U 0xcc02a0ac86ea2426ecc4a8264468130eca84602e55424c3b2a1081b9450350aec84602e4d22542bb21081b9048312eca84602d38c244bb2a109834d30512cea84602ceca244b3aa109838d28580a90c888a0c21180e003e108) (b4N (b4N b4Z
 (b4U 0x4c958591594d914850cc803015019090c1922884a0608a40e003e00b) b4Z)
 (b4U 0x60543035774523137412243516089576124309031126159cc850256c41d2108980a48310540920e003e049) b4Z))
 (b4U 0x6277563235761542546632154311200a87653241053a912a1d95084c14e242a87654210353890625d950c8414e9488a7654231053651225d9504c814d1428976541302534507904848a0a20c80e003e0e7) (b4N (b4N (b4N b4Z
 (b4U 0x29b22b132a92b1a090919a004908850a190a844a0620a20e003e00a) b4Z)
 (b4U 0x1558990d5c54549cc584d090c80261d5890c4251a24987562413091a88a25d948c50253942897562341090e49261d58904c242922e0320a22428510940c80e003e0a9) b4Z)
 (b4U 0x3aa2812302a1ba8b3931a8919892044b3aa0099427c1112cea8206509b0144b3aa099042549112cea862410912244b3aa09902e145112cea86420ba5114c33aa099042131149240c50602a40a10e003e0e8) (b4N b4Z
 (b4U 0x19d415014c98591890c4c884d14261d94d08425fa289876543210a78522619d50c8429d944a4522228301508908c80e003e069) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRRRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x674045054261656253152213340a876534201aa181261d950c84241224a4522228301520920c20e003e049) b4Z)
 (b4U 0xc680ea08a4eceac2a4c84286246112cea846210822254bb2a190845f48952eca8624116d2154bb2a190834244934eca8462115cc2453b2a188144930380691488610a40a80e003e0c8) b4Z)
 (b4U 0xc02668ea4a8ca2c2e8c6e8a42460114aec26480cbf00d42bb20118b2ea1150aec82460cb680cc3b29920832b48930eca84206c9d20c4bb29a10832029112eca64820c8ca244bb2a1081b1a28320a28424644a20c80e003e108) (b4N (b4N b4Z
 (b4U 0xc6a68cca828a8c68a2424640130cea8642160220e04a1120a18321510940a20e003e02a) b4Z)
 (b4U 0x1d959c8150d89058d184c90c4942259d50480e4eb029a765241309d650a29d94d08066b141c4320a28290490620920e003e069) b4Z))
 (b4U 0xd90959cc51946099c94d05c5490c0261d950c8412c69089675342104ada12259d4d04812b68285a69321044a5a02a595d0840d10610a96573210442d812a595cc80510b602897564132049724261d58c904118484987563214046120a259d4490c0fea9089675321403d2a12259d4c9040f4a82897651243033a94225d94c8500b124489765324102c490a619d48c50123184986752341048c60aa44216028a0980e003e247) (b4N (b4N (b4N b4Z
 (b4U 0xc6e0a88c2e4a8ca248624ac6130eca864215a54452892110580a42448608a80e003e02a) b4Z)
 (b4U 0x1a328a32a1932ba9b2990810990a05433aa118847928912eca862411dca144bb2a1881477283c8242450520920c40e003e068) b4Z)
 (b4U 0x2ba1a138b299433a3289891a92004c3b2921883d2b2130eca84620f4ac42cd340811a3d1b0134ace02486f3e884d2b388121bcfa1112eac82460b224844bab0a1182c891112cea42680ed54844b3a891a03b551112eca42680e9cc844bb2891a03a731191210b01444508920e003e168) (b4N b4Z
 (b4U 0x11949558dcc58995504d08c4802a595d0840e91e02897561423096122225d588c50257c829876543210a4262261d950c84290182a8908580a844a08a0980e003e0a9) b4Z)))
 (b4U 0x3465062545641826737557312321409876524310395641669e040c90e4d808a5670134239144225d59048c086490987563241021b21261d58c8500b64829876534120306a4261d950c480c22849876543120322a0a61d94d0840b1a30987654321033c88a61d95084c0e3990987652314038c62324421602508920e003e1a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x999c9195894c5114d90c544c802619d50c806ad2489867543102a9a90625d950c482a3982c0540644444648a40a80e003e069) b4Z)
 (b4U 0x2a2b3a29bb0c2930b12189191a004c33aa19082f545130eca864210e4c44c33aa190841b28948a48448602a11280e003e068) b4Z)
 (b4U 0xc2a4e0290a2cec6e8c8a68a44620d2f0a24086d621244b3a9a08133c84512eca82460e018144bb2a0901b7c603902c0290450510980e103e088) (b4N (b4N b4Z
 (b4U 0x95518504c588595090cc80380c848a10a144242460608a20e003e00b) b4Z)
 (b4U 0x5616524514622632144335008976542310a1c8c2619d48d04285a28d0952211301484640920e003e049) b4Z))
 (b4U 0x1d51a018d141908d9449d95cc488c5022959c80d050e51089567312404bb142255d8850c12fc4498576321404eb10661d94d08412e25098765432104c291261d94d084102a3098765432102ca64344422602508920e003e107) (b4N (b4N (b4N b4Z
 (b4U 0xa0328ab289bb12a318991204c3b2a1180d7a90312cea86403598a0e04a1110a18322510940c20e003e04a) b4Z)
 (b4U 0x159494dd1854859c55050c8d0802a1d58c850251a22896753421094e512259d48c50247142987654321090e49225d588c50243122e0320a24430508940c40e003e0a9) b4Z)
 (b4U 0x23182a280b3bb08933192892919a04c33a9a10840a49112eca86421018c144b3a9a1082db25188a44450602a40a20e003e068) (b4N b4Z
 (b4U 0xd89591550d95854c850c890402295d84c9029750889576213409a31126159c4c90271441d2108980a48304540920e003e069) b4Z))))
 (b4U 0x1cd15994c18515ca05091cdc44890d4261d94d0840af59059a78104232bb6026159c810c4ae51098657312401e12426195cc850080c81896753421024ca42259d50c84099a8289765432102b664225d94d0840ad18889765432102b260a61d94d0840ac13098765432102ae4a324422602890a20e003e187) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1409cd98951485514d85050cc802299d490c06a7602a876542301a9d40a61d950c84275c2292112190a844a0620a20e003e069) b4Z)
 (b4U 0x4e2aa648c82cf0ca28aca06824460cf12a28460d49883b4c2a18903586092ed0a246811d4c84bb42909a0472311a02a04214d0488608a403e088) b4Z)
 (b4U 0x302a1a8389ab3a9b8928b092131a04c33a9a108362c890b34e80624d4b20452b38a11834ec0912aec24860a82224c2b3990a02c788330eca86420c25284c3b2a190832548930eca86420ca9214c33a9920836546164211301510520920e003e128) (b4N (b4N b4Z
 (b4U 0x1828233128b1932a0a91099a0543b2a0091d7a46134eca24807610a2601a5120a28302508920c08e003e04a) b4Z)
 (b4U 0x437604556745676151232214308a57623140a09422255d9048c25ac509856713240925106259d508c427fa30d0908980a48320508920e003e089) b4Z))
 (b4U 0x158c9d50921d8c559d8cd09d044c80229d950c085426048a7654320150980aa19d50c0852fd04a8675432014bf40a61d950c8413042498765431204c108a61d94d0840f898498765341203e260a619d50c840f894498675431203e250a48448642a21280e003e147) (b4N (b4N (b4N b4Z
 (b4U 0xca40a8a6cc42c6828662448a130eca684215d52152292112180a84460620a20e003e02a) b4Z)
 (b4U 0x667443675156165514124332200985672413093e88a619d50c4824d942e0320a28428520920920e003e049) b4Z)
 (b4U 0xe88a4cc624c8ac6a24a62680134ace24608f67014d2b3891a03d9c0350eac82460dc911543ab20901b724434a242450688a20c80e003e088) (b4N b4Z
 (b4U 0x503545643676136344312122508976534210a5b10661d5884d028da828a7653241098a51225d948c5028e942c1144242422642940c40e003e089) b4Z)))
 (b4U 0x62705166054312751527673241323409867542310417112a1d9508c4113284a876542130448a0aa15d908c04e622489765431023fe64229d9490c04f118489765241033ca606a59d508c050c144a96754210344650700d22910c21280e003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x2b093289a32aa10a1229918052292112180a82448610a80e003e00a) b4Z)
 (b4U 0x8a2c8c6ea64ca2c02cae8406286412d0ea28460d71484b43aa091835c51130eca648211c8384c3b291a084720d1902c0421644504610a403e088) b4Z)
 (b4U 0x300993ba32a1b2a3899ab2a099100452b390982339c0552eca82064e2a825433aa1180ad2a0530eca68420ec6424c3b29a1083b090530eca68402ebe40d433aa190833628512218321520910c40e003e0e8) (b4N (b4N b4Z
 (b4U 0x45435451543132523142009a76534120b1141311490882c0542248310508980e003e02b) b4Z)
 (b4U 0x1519148c914d858884cc51402259d4c904287282ca162211301448510980e003e029) b4Z))
 (b4U 0xe6aecac0a284e2286cec8284466a130eca86240b72824c3b2a19082d848912eca68420b7cc244bb29a0902de30512cea68420b6ca244b3a9a0902da28588a44450602a40940e003e0c8) (b4N (b4N (b4N b4Z
 (b4U 0xa8c6cac8286c8a248642460130cae6428158640d44844c0542250450620980e003e02a) b4Z)
 (b4U 0x543574661564265241232413008976543120994a2225d9504c8263284897654321092e94261d9508c4257a48c4524220b01304510940e003e089) b4Z)
 (b4U 0x48ce6e8ca6648acae842264a280134ace024870fa884d2b388121c3ea1130aec864210ea284c2bb1a10843a89112cea426810ad2844b3a891a042b49112cea42680cb8c844b3a891a032e311a1210b01444508920e003e108) (b4N b4Z
 (b4U 0x560510641267316243213434250a867541230a8e90a619d50c8424c2228a76541230a6460a29d950480ea2181c034a248444608a20a80e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TLRRR : E19B.Tree :=
  b4N b4TLRRRL (b4U 0x3b22b29bc18bb2a93222b911b089920044abb010a187da2112aec402861f6844c33aa19080b586130cea684202d6144c3ab121880694a130eac846201a5244c3ab2190806d48512cae642802e11844b2b918a00b845112cae6428017cc844b2b918a005f31130eac4862035ca84c3ab211880d729130eac86420338a2684882c04910e003e1c6) b4TLRRRR

set_option maxRecDepth 100000 in
private def b4TLRR : E19B.Tree :=
  b4N b4TLRRL (b4U 0x29b932381b4082a30abc21ab0ab0a11904c3b29a108097d2130eca8642025f444c3b2a1908099d04eb4d24206824f404532b9081a075c2114cae240681d7044532b90821878c0530eca864201fa484c3b29a10807e91130eca8642022e4144b3a8a19006952112cea826401a54444b3aa189006750912cea864201b54144bb28a19003e4a112eca826400f92444bb2a190804c48530eca84260279184c3b29209809e45130eca42680275124c33a8a19008832130cea82640220c4544842c04910e003e2c6) b4TLRRR

set_option maxRecDepth 100000 in
private def b4TLR : E19B.Tree :=
  b4N b4TLRL (b4U 0x874314327617326548765654245127021309867543210065122619d508c4019444986754213006510a619d50840c19441a876543210064a22a1d9508c4019284a876542130064a0aa1d950840c192818a7654321006262229d9508c40189848a7654213006260a29d950840c189819a67543210062522699d508c40189449a6754213006250a699d50840c18941e41241280e003e205) b4TLRR

set_option maxRecDepth 100000 in
private def b4TL : E19B.Tree :=
  b4N b4TLL (b4U 0x1419061c9d0d8c91d95505c9d0594e0c480261d9504c8017e28987654312005f89261d950c84017e227586a4321005d88229d9500c84066088a7654302101981229d950c80406602987654310205b62261d9504c0816d84987654103205b609629a410c841658098765413200574a261d950c48015d2498765432100574895a6290c84014d20a96571043200d422a595c500c803504a96571430200d40a61d950c84012488987654231004921261d95084c01248298765421030372066159d0c8400f428985674231003d0926159d084c00f4229856742103031086a195d0c84009a28a865742310026892a195d084c009a229a7654321001062269d9508c40041849a7654213001060a61d950c84013128987654231004c49261d95084c0131228a0d05480e003e465) b4TLR

set_option maxRecDepth 100000 in
private def b4TRLLLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x5027637454156535464112332009a67532104a8180a29d94c49029ce01a876540321a75422619d50c80677c2898675412309b108a619d50480e73c2190914192290490608a08e003e0c9) b4Z)
 (b4U 0x8ca0a62b0e4c2e8ca4e682468460150eca864030de814c33aa081942960930eca8460307d814d3b29218843d28914eca6824104ca1453b29a100c0128314eca68420c78924c3b2a189031d24588642450520920c40e003e108) b4Z)
 (b4U 0x31aa3b31aa3b89a8a0b2b8a1119004c33a9a1082e489150ace82640b3912543ab189202bd44512eca86240b40944d3b2989202b0245c0641430510940a20e003e0a8) (b4N (b4N b4Z
 (b4U 0xb32a3889b9231a9a109a1284c3b29a10857f89112eca82605598a0e01a0920a18322520910c40e003e04a) b4Z)
 (b4U 0x141415908d95c499d4d048cc4902a1d950c8426aa42987653241096461261d950c80649981987654231099a51261d950840e62941c0348a44450610a41120e003e0a9) b4Z))
 (b4U 0x1501a01498d1d159d8d14d9c4c8904261d5908c4115c24987564231045308aa19d50c84116a42a875643210330622a1d5908c4096182a8765423101fc512a19d5084c07994298657342102624a2a195cc90407d124a8756413201ec48b80c90890a11180e003e147) (b4N (b4N (b4N b4Z
 (b4U 0xc6ace88c24846a24a426860130cea68421578a452291114180a90484890c20e003e02a) b4Z)
 (b4U 0x26ca6ac82c864c82a4a82460148642450684a21180e003e008) b4Z)
 (b4U 0xc8aac8408a6ceec24e6a2642648114aec82604dfb01542bb0a1813b3a0530eca68420ec5224c3b29a0903b048512eca68420eb8a244bb29a0903ad28521224430642a40c40e003e0c8) (b4N (b4N b4Z
 (b4U 0x19590550d950d4d0484c88030250890310a18321520920c20e003e00b) b4Z)
 (b4U 0x7613263562646355354124321076895301429fd0a1a61d44c09288424d0150184244460640910e103e049) b4Z)))
 (b4U 0x1c1491591810d495cdc95c4984c84d02a19d4c4900b3608987564213020b24261d588c5007a488896571324021b206259d508c40b2a2889675432102c889261d950c840a4190987654321025062261d9490c40ac93098675423102424a2a2422602a09280e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x37542645546364531123152400a965731240ab7842a595cc4902a96049865741230a672426195c8c5029d48198765432109fe94261d950c8427ba44a9108980a82450610980e003e0c9) b4Z)
 (b4U 0x8c24ec4a6268c4cea2e8a0a6826412ed0a24860cf1884b3c2909a03b760930eca86420d6180cbb428921846d4a12ed0a428611ad244c3b2a1908470483a02a04214446a06106403e0c8) b4Z)
 (b4U 0x2a02b1032ba0b138b0a1b8a1919284c33aa18902dd48530eac84620afd124c33a9a0902a144512eca64820d40c244bb29a0902fa30512ace46820afc9244b3a9a0902b2245c0644444860a40a40e003e0e8) (b4N (b4N b4Z
 (b4U 0xa886c4a82aa8c4246a64280134cea2846160e824c3b2a190857d26112eca846215849262292110580a84490620a10e003e06a) b4Z)
 (b4U 0x18114c0dd5cd95859d449088c502255d9048c25bc50985673214091f106259d508c427ea30d1108980a44320520920e003e069) b4Z))
 (b4U 0x6057423035054574316787651214320a9765431024398122559c8c500f9c8489567124303fd2062595c850c130c4889657231404c71122595c490c139c419876543210486892619d50c84142148987654321050651291301510940c80e003e127) (b4N (b4N (b4N b4Z
 (b4U 0xc020a86c2c24c68a2866844a150cea864215b4a1602a49242243014888c0c40e003e02a) b4Z)
 (b4U 0x1908150150585945d4854c8cc90261d58d084243424987563412093708aa1d94d048252242e0322228290450608a20e003e069) b4Z)
 (b4U 0x22a2b9b032932bb0929b891891a0452bb209813e0c0530eca86420f31a24c3b2a1900bcd684f0d5204286f8da044b3aa08192ca60930eca84602a9d81543b291a083ae48950eca86420e9921543b2a1900b9b48352eca84620c78a24c3b2a1890319285486424505208a0c40e003e168) (b4N b4Z
 (b4U 0x150d91595cd0d858d448c890402615d8d08428cc488967514230a4a8a2259d4490c275224d2108580a42310510910e003e069) b4Z))))
 (b4U 0x3b1aa3021ab028993cc0a3ab92889121844abb01920874a2112aec604821d2844c33aa19080a086130cea68420282144c33aa19080a984330eac486201bd284c3ab2118806f49112cae864202891844b2b9a1080a245112cae86420100c844b2b9a10804031130eac48620374a84c3ab211880dd29130eac86420330a2684884c04910e003e1c6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x4054607417512332561236325409867534201aa8922619d50c40aa9a418a76543210aa460a259d50c84281128c4540644444608a40a80e003e089) b4Z)
 (b4U 0x28ea48ee6c246d0a8ca4664c2a80130eca86241062214c3b2a188141888330eac86240dde114c3ab2188137784352eca268411092154bb289a0144248334eca62841108a14d3b298a0144228382288484648a40c40e003e108) b4Z)
 (b4U 0x2b1bb22822b22b92328b8a19091854ab3900a1b31c1130aec86420ca62844abb121882b789130cea46280cc1144c33a909a032e44930eca48620c98a84c3b2a118831c29161210b01520908910e003e0e8) (b4N (b4N b4Z
 (b4U 0x2311ab0ab231920aa190918054b2ba0819581c0512eac286415c244544842c0542250450608980e003e04a) b4Z)
 (b4U 0x6054526573614254363121432008a576142309dd806a1d94d08424250198675243109d8512259d4d08426b14190512212322510940c80e003e089) b4Z))
 (b4U 0x753064355036471265264475142213089657312404234222595cc8500fd29089657321403d6a222595cc850113a2889657421304be64225d58c85012e98889756312404b46122595d084c08295089657321401e852322482860c04910e003e127) (b4N (b4N (b4N b4Z
 (b4U 0x32b0a9092a0b9b0a12191a8054b3a98120d6dc1130eca864215b14452492110580a44444608a80e003e04a) b4Z)
 (b4U 0x18945591c8d9d04d9054cd0880261d950c8423f18889765432108fa60a259d50c8423f942c4524224301508940920e003e069) b4Z)
 (b4U 0x23831812a9b10ab1b110aa09a044bb2992083b852130eca68420f50984c3b2a19083d2251922c2421602888a10e003e068) (b4N b4Z
 (b4U 0x365645746154365434121322008a57641023a49812a5d9500c4a8bd0890310a18321520920c20e003e049) b4Z)))
 (b4U 0x14dd805419095d4c558c60c9d048c90261d590c804b6c309876542310221092a1d9508c40e4284a876542130386a0aa159cc9004e6224a85674213039688a25d950c408cd9908a765243012a661225d949040caa981a9567432013284c229d950c84094924a96572310430e48700d42910c21280e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x20370541566454526534112230a867534021ab890a29d950c806ae184c0940a44450642a40a40e003e049) b4Z)
 (b4U 0xce68a8b0e64a6c2c4a682842460114eca8640319f015433aa1900aafa0530eca48620eb8c24c3b2a189031b30530cea84620eb8a24c33a9a09031b28524224424642a21280e003e0c8) b4Z)
 (b4U 0x8a0c204aa6c42ca62442c8a68112eca84260d114844bb2a109836350530eca68420e14984c3b2a1908384251922c2421602890a10e003e088) (b4N (b4N b4Z
 (b4U 0x941519159894550c8d0c84380c828890a142242460640a40e003e00b) b4Z)
 (b4U 0x194108d8c918588c4914d054261d9448d0288a24d2151210b01490620910e003e029) b4Z))
 (b4U 0x316527537672452754763546401231086795104324f10a19e2544810d38c2467895124034e308a619d50c840e4a44986754312039290a25d9508c412a12489765421304a848b405406108c0c80e103e0e7) (b4N (b4N (b4N b4Z
 (b4U 0x33a29b2a3a10a9a2a099099004c3b291a0856748930eca462815e92144bb29920856728912eca642815e8a1608a2121220c22642a40c40e003e08a) b4Z)
 (b4U 0x19140501145958c54d84c8d48902619d4810c661e02987654321093854261d9508c4254948a4924220b014888a0c10e003e069) b4Z)
 (b4U 0x21b29b3a92923b1b2aa0892091804d2bb02091c0dc0914ace06429027014c2bb190a041288530eca86420c51424c3b2a19083a250530cea64281039184c33a8921840f44964210b01490510910e003e0e8) (b4N b4Z
 (b4U 0x19d091194c9c4d51144cd48840261d950c8428758857a8604123a63602a595cc850259508896572314097b2222595c48d02734818976534210a4e62225d950c84291184c8908980a90450508980e003e0e9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLLLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x35763465265625441122154300a965721340a9b84261d58c49029e4908965732140a8b20661d950c84286250a9108980a84450608980e003e089) b4Z)
 (b4U 0xa0a8820ecaec2c4e6684c246864a150cea4860314d244c33a90a01c5048330eca84261138c14c3b2a19084202a130eca6842109ca444b3a990a03f828512eac86420bb0984c3b29a10833b25188a80c88888c11480e003e108) b4Z)
 (b4U 0xac02a0ac84ea62ca62c4e8246648130eac48620c0144543ab211882fc50550cae86420c05114c3b2a19082cd32130eac68420b0cc44c3b2a1081ab830330ace86420bb09844b2b990822e3243806a1484850c11280e003e108) (b4N (b4N b4Z
 (b4U 0x310aab3229ab1b2a019890920680a81085812484486c06086203e00a) b4Z)
 (b4U 0x41094dd9d49c5958d50c84c90261d950c40a7048198765324109ba912a1d94500ca4a24189765234109ba51229d95040ca4a141c1144221424644a40c40e003e0a9) b4Z))
 (b4U 0x5608324672054754226541571314230986574321047d89195e28050c928e20a9765430213658122559cc8500a3c84895672143032320661d94850c0acc2898765241302b709261d9450c80bd42198657423104a08926195d0c48127a229875643210478612a1301510940980e003e167) (b4N (b4N (b4N b4Z
 (b4U 0xa266c882ce8aac68264ac440134eca68205588a4601a4920a283025088a0c08e003e02a) b4Z)
 (b4U 0xc0a88a4e8ca6e2aca486e6242640130eca86420c85444c3b2a10983a450512cea84620c84a244b3aa09183a428521224422642940c80e003e088) b4Z)
 (b4U 0x3212b81b02889bb213b2089a119284c33a92188363b2130cea84620d8ec42b53ca1810bc5b0134cae02846f12884d32b88211bc4a1112eac84260b9e4844bab120982e791112eca82460d991844bb28a11836645130cea68420f0cc84c33aa19083c331190a10b01508510910e003e168) (b4N b4Z
 (b4U 0x541590849958dd8c50d484c90261d5904c828f4229875641230a0060a61d950c8068c18198657412309bc48a6195d04c0a6e921c0341244450690a41120e003e0a9) b4Z)))
 (b4U 0x6024505154736167437676511323420a876531240361822a1d94c8500d8604987562314020d22261d5884d008348489657132402d720625d9508c40d3a28897654321034e89261d950c840d7988987654231035e61261d9508c40ba12898765432102e8492a8422602a41210e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6516574836215463421253342009876512430aa6612a1d9484d02a99829876521430a86606619d50c8429b9419876513420918492a1d94c490246122c4342248442620a21220e003e0c9) b4Z)
 (b4U 0x1ab3a12bb2b228a1b11b898921004c2bb2189037e90930aec86420ea640c4b2b9892036c89112cae46280f1e20cc3b2a190846f29148980a884888c0c80e003e0a8) b4Z)
 (b4U 0x2a3a102ba18b3289b093899299204c3ab209182cf84550eca64820d3d2254bb2a11882a428934eca64280b00a144bab1a1082e625152eac84620b14924d3ab210982a5245c06424485048c0c80e003e0e8) (b4N (b4N b4Z
 (b4U 0x29822b128b3192a1098a91a0604a0522228321520920c20e003e00a) b4Z)
 (b4U 0x19195951cc5450d849c514cc8802a1d94c904246a22987654231091c50a61d94c90423d922e0321228428520910c40e003e069) b4Z))
 (b4U 0x567143731506518728564436024231067895120434d50919e2544900d3542267895124304d5086619d50c840e2244986754312038890a619d50c408e224189765423104a449225d95084c12912289765421034a4487405406108c0c80e803e127) (b4N (b4N (b4N b4Z
 (b4U 0x86a8ace264a84c24c482660130cea684215d4a452291114180a824888c0c20e003e02a) b4Z)
 (b4U 0x6353655641655143161422423008a657324109364926959c8c5024d922e0321218242450620a80e003e049) b4Z)
 (b4U 0x86e0a8c0e2aae2e2cc64a24a4668130eca86420fae814c33a9a1083f349130cea86240fc92144bb2a18903ed30512cea68420b689444b3aa19082a924589244450602a40a20e003e0c8) (b4N b4Z
 (b4U 0x537547546264682714213123509875643210a4708a61d5908c065d2249876541302a3688629d5908c4259124c1140642450684a40c40e003e089) b4Z))))
 (b4U 0x338ab41ba39322b1a920212baa18190883cc328a1900df4a0f30ca8264037d243cc32a18900df4892ed0a2864037cc84bb42a09900df3112ed0a8624037cc24c33a8a1900c116130cea82640304544c33aa18900c114912eca286403043844bb2a09900c10d112eca8624030432680a81085910c103e186) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x544635762166472541322153009876523041aacc12619d4c9006ab302a9675432109d0892a5d94d048274222a4320a22290490620a80e003e089) b4Z)
 (b4U 0xa82ec64aecc86e8268a42468a40112cea4680310b0444b3a92180c43c0512eca824610e94444bb2a190840750512eca84260d2d184c3b2a19082c845130eca82460ad1114c3b2a11883f530549248441602910a40e003e108) b4Z)
 (b4U 0xe6ca0c420a82e8c2ac4ae2486846112cea80264d3b0444b3aa081934dc0530eca84620c4d444c3b2a190830850930eca86420ca54144bb2a099034c49112eca86240d2d224c3b2a1188332311492484416028c0a10e003e108) (b4N (b4N b4Z
 (b4U 0xab19330a9a312a82129a1188680a8108581244450610980e203e00a) b4Z)
 (b4U 0x53765054216764557143421230897562413092322225d58850c27ac8498765432109d462261d950c84279984a8508580a904888a0980e003e089) b4Z))
 (b4U 0x168427304365306571714654523142087965143202725421e59504c809c94889675143204fc342259d504c813f0c889675431204fa311a5e1490c411e8b0697854231047a2a320580842c914086203e0e7) (b4N (b4N (b4N b4Z
 (b4U 0x31a31a8b2b92918921298a004533aa0099573a1130eca846215c14462492110580a42308540910e003e04a) b4Z)
 (b4U 0x635653564514613537124243200a95672431090a892699d48c50243142e0311218282490640940e003e049) b4Z)
 (b4U 0xba282b1a09322932338992a09184c32ba11883de84950eac84602be142543ab2188139450330eac84620da8c24c3ab210983c430512cae84602e08924c32ba109839f24580a80c888a0d21180e003e0e8) (b4N b4Z
 (b4U 0x46254675345154432135132200a976514023a3341225d95084c27414290514214321510910c80e003e049) b4Z)))
 (b4U 0x11941945ca1950c515c510c9848cc8026995c4c8110360289675104323dcc2261d94500c8fcb0498765243013d8c0a619d4d084101a48986754321040490a619d50c80500a41a8765342102388a2a19d4c9040bea24986754231023688a25d94c90410018489765423103ee60a90c88888a40a80e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x14622653346725446505314132079865124309fcc41e259484d0294b04d0150210a414446a06106403e049) b4Z)
 (b4U 0xc0e4a0a80a868c486cc26286424a114ace0624918a844c2bb190a042588512cea248610b1124c3b2a11883c7311a4210b01490510910e003e088) b4Z)
 (b4U 0xca40ae828ac6e6cc2aa482864640134ace42608d5b014d2b3909a0356c0330cea86402b69814c33aa19082da60350eca68240e6541543b29a08139950350cea86420d24a15433aa1900b49283492484484888c0c40e003e108) (b4N (b4N b4Z
 (b4U 0x35651546543142423312008a67542031b1141314490882c0542242310540910e003e02b) b4Z)
 (b4U 0x710540654211346763326412350987654210395ca06259d50c4826f142c0540642430648920c80e003e049) b4Z))
 (b4U 0x3a99bab028a1b88b93312092121a84c3b2a19082a04a112eca68420a9cc444bb2a19082a630512cea86420a8ca844b3a9a1082a228588a48448602a10920e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0xc0a4a8a8e82aa4c286246640134eca2480758f014888890c190a90490610a10e003e02a) b4Z)
 (b4U 0xc55158dd44990d1d8509944c80261d94c90426118498765432019726066195d04c0a67921c0340a44450690a41120e003e069) b4Z)
 (b4U 0x102bb1b2b2298b11ab1922089a100452bb21900c2cc0552eca82047096824c3b298a1032484930eca82460eb6114d3b29a10842d29122228321520910c10e003e0a8) (b4N b4Z
 (b4U 0x915995c504d854c990514cc8802619d4c050a9ba418976512430a7c61225d940d04a9e9818a765214309ba49225d950c8424a121c5144241444604a40a40e003e0a9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLLL : E19B.Tree :=
  b4N b4TRLLLL (b4U 0x2814180a1b4382a21ab329b8bb28a11904c33a9a108056c6130cea8642015b1432c3d219008b0c4112ace420861db0844ab389021876c1130cea864201fe184c33a9a10807f85130cea8642022e10cc3ab2190803752130eac684200dd444c3ab121880af4a130eac846202bd244c3ab219080ae48930cae864202b5184c32b9a1080ad45130cae648202b1124c3ab121880872a130eac8462021ca4584884c04910e003e246) b4TRLLLR

set_option maxRecDepth 100000 in
private def b4TRLLRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6750540454166364321343212509867540213a9380a25d950c84258a22a5124220b01508940a10e003e049) b4Z)
 (b4U 0xa80cac08ea6e46ec2486c628442a130eca84261121214c3b29a10839545130eca6842111cc444bb2a1081c4630312cea86421080a84c3b2a1081c0d28380691484890c11480e003e0c8) b4Z)
 (b4U 0xe68ec8c0a282e66c42c4a24a4a68112eca86420be6824c33a9a1082d849112eca86240bdcc144b3a9a1082f329112cea86420bc4a244b3aa18902ee28588a44450602a10980e003e0c8) (b4N (b4N b4Z
 (b4U 0x9a328bb138abb11aa0a29184c3b2a190857e89152eca840275c8a0e01a0920a18322508940c40e003e04a) b4Z)
 (b4U 0x637021054146156652124354230a8675401329bd822a19d50048e6ee0289765412309b692261d9508c426b988a4924220b015088c0a10e003e089) b4Z))
 (b4U 0x7035445026815625747161561232430987654231039594261d9508c40e2e44958a6432014819022959c0490d096108a567102344198122959c40c9107e0298576431204591426159cc904119c449876534120254a4261d950c480c0a84987654312027ea0a61d94d0480f025098765431203a692261d950c480fc244987653421048e8c261d950c84123228987654321049088ac4421602508920e003e227) (b4N (b4N (b4N b4Z
 (b4U 0x328b1aa2b0a1a2891a2919004d33a98920562c0930eca824615854252892110580a48444608a20e003e04a) b4Z)
 (b4U 0xce48c6aea86c28ca264ca682440134cae62408da3014d32b98920368c0352ace24608f728154ab3891a03dca0330cea86240cad214c33aa188132b48312eca68240e6cc144bb29a08139b30322222430648a40a40e003e108) b4Z)
 (b4U 0xa9b1a2ab1ab218bb38ba021091184c3b2921883be1a130eca84620eec6444bb2a19083c1182ed12a84260cf0583b4c290a183b7149a02a0421650910c106203e0a8) (b4N (b4N b4Z
 (b4U 0xaac8828a6c82a42466401806814908890a1922824a0620a08e003e00c) b4Z)
 (b4U 0x19151c5585590dcd504c8c9080229d9500c4a805088a75640132a3141225d95048c26ba489876541320a2e52261d950c4828b144c4524220b01508608980e003e0a9) b4Z)))
 (b4U 0x6476473535476514514771361322200986754321031712225d950c84095c429875632410318a12a1d95048c096282a8756432102d08a2a195d08c408022289675324102d0512299d5084c07e1428a6574213024a48b80c90848940c40e003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x141414d189959c5cd4904c884d02a19d4850c28f224a876531420a8e61261d948d0429e981a867541320aa4542619d5048c2a5141c034a241444604a41240e003e0a9) b4Z)
 (b4U 0xc8ae8a4ecac46a286e6a2462480130eca84620f53284c3b2a11883d2c892b14c864031c3204d2b3809a1457c2114ace20487127024c2bb219084288a112aec648210a62244b3a909a034752130cea42860ed1424c33a909a040f4a130cea24680fed244c33a90a1842f48962210b01444508920e003e188) b4Z)
 (b4U 0xc0a680a86eac4648cc8e2244268a150eac62480dbf044c3ab118a02a791112cae26480b2a40c4b3a9920836c45112cea68420da1124c33a9920832a25151211301504940c80e003e0c8) (b4N (b4N b4Z
 (b4U 0xa4668c288caa68c8264ac240150eca820475ed18601a4920a28302508920c08e003e02a) b4Z)
 (b4U 0x18dd1404d55c599cd84490948d02619d4d048282e9095a7841203a03a026995c48d02486109a6572143098f80a61d5908c424e49089756314209f521261d950c84274a90a9108580a44450608980e003e0e9) b4Z))
 (b4U 0x20674554674653526714453213132009a657132044f780a6995c4c9013de01a9567123044f540aa559c48d013d501987654312051308a61d950c40944c2198675342103f6922619d50c840f3a4298675432013ce90625d9508c40ed18289765423013b460644444648a40a80e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x2a1323ab289b1209928a19004c3b2a099056c2a130eca86421584a252292110580a844848a0c40e003e04a) b4Z)
 (b4U 0x1505894dd1cd85914848d14c802a19d49040e57602897654231095aa0a61d9508c4254982a4924220b014888a0a40e003e069) b4Z)
 (b4U 0xa6ca0a8c46ca6ae2f04c8624248130eac68240f9e11543ab2190839546150eac48620c011444bb2a11883d032130eca42806de0c0c4bab211883c826112eac48620d089444bab091823bd243806824888a0d09420e003e108) (b4N b4Z
 (b4U 0x1418d951895d4c5499084c48d0261d950c48297c42a876541302a12a0629d94c904266944c1140642430644940c40e003e069) b4Z))))
 (b4U 0x201bb02313b02a1baa1ab1431ab89190844abb1a10804b89112aec864200f22244abb2189003c88530ace864200e6124c2b3a189003984552eac6842012d4454bab2190803c50952eac862400f1415432ba190803944950cae862400e5114d3b2a118805a30934eca84260168c14533aa118805a28914cea84260168a1701920940940e003e1c6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x19051d8d515848c99448c94d002259d4c0906a9e049876542130a72a2261d95048c2ab28489765432109f68c261d950c84254224a5124220b01484608a20e003e0a9) b4Z)
 (b4U 0x21a89a33ac213328b9928a911a004c3b2a1180c53a0930eca864210dcc44c3b2a19083f230530cea8642107ca24c33aa19083e928530cea86420b60944c3b2a19082a024988a48448602a11280e003e0e8) b4Z)
 (b4U 0x6ce82ac8ac2ac6aeec6a2468440150eac46280d0b044c3ab210982d492112cae24680ad640c4b3aa118833f45112cea86420cf5124c33a91a0833926151211301504940c40e003e0c8) (b4N (b4N b4Z
 (b4U 0x1b22b2bb21a9188918a2920054b2ba0918577c0912cae246815e640d48844c0548242450610980e003e04a) b4Z)
 (b4U 0x15195119cd51854d144c84c8802a59d50804e48d0498765432109d6512259d48c5027814292112211321508940c40e003e069) b4Z))
 (b4U 0x5435467645872572731664313212008a7654320147380a61d950c80532b42796a8102434e2d02259d5004c8b53089876543201208c0aa19d50c84137242a8675432014d8906a1d590c840cd188a87564231031c60aa1d9508c408e144a86754213022a50a90c90890a11180e003e167) (b4N (b4N (b4N b4Z
 (b4U 0xa828cc8ca24a482464a6680130eca842615b94452892110580a42448608a20e003e02a) b4Z)
 (b4U 0x2704705665423664513523421098567321408f908aa15d88d0423e244e0321228282450520980e003e049) b4Z)
 (b4U 0xac8668aceae4c24a86ca2448620112cae42860bd6424c32b8992039290330cea68420f7d4244bb2a11883b346192211301320508920e003e088) (b4N b4Z
 (b4U 0x95919519cd190d5444cc490802a195c4c9029360898657132409832222595c8c5028bc81aa108980a844848c0940e003e069) b4Z)))
 (b4U 0x7237681544765516531524313422009a657132043a580a6995c4c900e960189675410323aec12259d508c04e830289675423103a0c06a19d50c480ed242a8675431023b4906619d4c9040b8224986754231022688a619d508c0489a2189765423103b261229d95048c0eb1828a765412033ac60694490888a20a80e003e1a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x35613275621661437740215423086795234109fcc221da5450c8298b02d0150210a70302490610a803e049) b4Z)
 (b4U 0x31aaa22c3992b1b10aa30a109180453b2a190846ac0352cea80426e3e845433aa18902efa0330eca86024c1cc0cc33a9a0903a329130cea64280ebca14c33aa18093a028320a22430648a21280e003e0e8) b4Z)
 (b4U 0xc6aacea6e8ca2826ee28c2846440130eca68420e3a424c3b29a10834690550cea68420ccd115433aa190833428530aec84620e1c924d2b39a0902d0245c0624430520910c40e003e0c8) (b4N (b4N b4Z
 (b4U 0x4d5850598d150c85088d430150890309190a90490608a80e003e00b) b4Z)
 (b4U 0x645345663562541651223413009a57604231a29442255d8c8502404509856731240961106259d508c427ba30d0908980a48310508920e003e089) b4Z))
 (b4U 0x119cc8585d94d189d154d941084c261d950c8054c4229876543210531087405406209a0d20d003e047) (b4N (b4N (b4N b4Z
 (b4U 0xa06c4ca82aa84ca428286640134eca248075f3014888a109190a90490610a10e003e02a) b4Z)
 (b4U 0x651565645461263251242343009876541230994a1261d9508c4250950a4924220b01490888c10e003e049) b4Z)
 (b4U 0xc0a84ea48ca6eaca4e48c6228640152cea8420705a814c3b2a10983a484530eca6482104ca24c33a990a041728521224321504940c80e003e088) (b4N b4Z
 (b4U 0x3751646512645123644152233009867543120a68942a19d50c84267a30a87653421096c8a225d94d084299188c0948a48448602a08a20e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLLRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x8d098d950559c98d5151844c80261d950c40a72c21a876510324a9090629d9404c92a4141c1144241444644a40c40e003e069) b4Z)
 (b4U 0x8328290228ba1a33b11a219099284c33a92180c5f89130cea2680517a20c4bb2921883cb85150eca864030792854b3a9920840948581281490642a20a20e003e0a8) b4Z)
 (b4U 0x32a00a9bab21b09b2a29a091a11004d32b89021b1cc0912cea80426b85845433a9a10831b49150cea86420c6920cc3b2a091831930548644450520888a20e003e0a8) (b4N (b4N b4Z
 (b4U 0xaab20b29bbb09a1a90991204c3ab20190d8084330eac806255bc90e02a0922228348520890c10e003e04a) b4Z)
 (b4U 0xc09194d855cd4958d50484c90261d950c48272c8198765321409c890a25d948c50272142c1144222422642a40c40e003e069) b4Z))
 (b4U 0x635446275325623653142141300a95671302435d41261d950c840dd184987654312037860a25d58d0840cb928897564321029c493114888a0d05480e003e0a7) (b4N (b4N (b4N b4Z
 (b4U 0x2b0a32b89b10a9310a19aa1004533aa091856b28550cea806435a0a0e01a5121228304490888c80e003e04a) b4Z)
 (b4U 0x4c826c2a6484cca8a8a0684261a02a04216209a0d20d003e008) b4Z)
 (b4U 0x3aa2b1b213a8aa0938ab1891a11804c3ab1a0902ed84550eca46820d4122543b2a19082fa48514eca64820b18a24c3b2a18902b328552eac48620b18924c3ab218902a4245c06424505208a0c40e003e0e8) (b4N b4Z
 (b4U 0x10d594595cd59451844908c8c02a55d804d0a5b610a957601342a39812615d908c4255c509867532140a408c2619d448d0290a24b1108580a82490510910e003e0a9) b4Z)))
 (b4U 0x571463246551647563242314300a85671204336b412a159c4900cdad02897654231037709225d95084c0ddc229a7654231037861269d95084c0de1828a7654310237a60720c88650a40a80e003e0e7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x665365746452317352312521400a876543012aa0606a19d4d004aa8141c0349248448604a21280e003e049) b4Z)
 (b4U 0xeac28ac486c2a8644242c6a80112eca46280e112244bb291a0838448530cea64280e10c24c33a99208384305a42a44216028a0980e003e088) b4Z)
 (b4U 0x32392b2b82a41b9093213099218a82c53c81a10b80b0112cae28460a9e444c32b990a02eb90312eca46820cdd4444b3a91a0835550512eca46820dfcc844bb291a0837e30594211301448510940e003e0e8) (b4N (b4N b4Z
 (b4U 0x2983230b12922b11a08aa1184c3b2a190857785150cea82641610a0e01a0920a28322520910c40e003e04a) b4Z)
 (b4U 0x1246137663527445655032413206789534210a209419e2550c84286a48d0150210b014446a06106403e049) b4Z))
 (b4U 0x1409990dcc91d9559054dd89050c480229d950c80528602a95761240335140a61d950c8413ba4898675421304dc90a61d9508c40c018489765421302f260a61d950c84147948896754123051c50a44444860c85480e003e107) (b4N (b4N (b4N b4Z
 (b4U 0x2831a32a2b0a9aa0a109911804d33a8a118579c0352cea82407592814908890a1922824a0604a40e003e04a) b4Z)
 (b4U 0x764460514251136635132375240987654321094541225d94d08425e984897653412097860a619d50c8425f142c4522228301520910940e003e089) b4Z)
 (b4U 0xe4608cc0a2e2882cacae428a6446130eca28640fc2214c3b28a1813f088350eca82640fc121543b2a09813f048314eca86241014c1453b2a188140530314eca86240c4091453b2a188131024389284490620a20a20e003e108) (b4N b4Z
 (b4U 0x15d058d85d4d89519908114cc842619d490c4298421c8160181290448540940e203e029) b4Z))))
 (b4U 0x64505318726543614352514713242009a5762014327f822695d8c48109ee029876543210278c9261d9508c049db229768a01243272c826195d040c8983048975642301210c0aa1d59048c0a1a82a875641302284a06a195d0c8408e228a865742310234892a1d590c8408aa22a8756432012248862595d08c40971248a7564312024848aa0c84860940c40e003e1e7) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x19594d5905988cc950490904c02a1d94d0806ad602987654312090888a61d94d048299942a4924224301508940c40e003e069) b4Z)
 (b4U 0xc86e4aa2c8624ae6cac82684a40130eca864211a6a12c4d31809246ba8134eac84620e42844d3ab211882f0a0512ace82640d524444ab3a118833890512ace84620ed640c4b2b9920830988512cae42680c2a20c4b3aa190846a28589180a90490610980e003e148) b4Z)
 (b4U 0x644acc02aea2428aeace28c6846130eca86024b724444bb2a1900ac390950cea86204b712454b3aa1810ac348514eca84026d6cc0cd33aa1081b5b28388681450608a40940e003e0c8) (b4N (b4N b4Z
 (b4U 0x228abb38a9b21b109a911a200624a0322228302520920c20e003e00a) b4Z)
 (b4U 0x43751645564573631123252400856a931024a03902a559d048c2806049856732140915106619d50c8427fa42b1108980a90450510980e003e089) b4Z))
 (b4U 0x18d1c85d955a14c558d1cd1848d0802a5d590c40911e08a97564310243181261d58c90411b484987653421032692261d9508c40c324489675214304e68a2259d48c5013822489675234104d288a619d4490c0fc13098675321403c0492a1421602a40c40e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x11a82a32b18b2a0a290a199052292112180a884888c0c20e003e00a) b4Z)
 (b4U 0x3601564514756457144152322309875621430926a1261d58c104a48281987560421392888625d590c84246130c1150641424604940c40e003e089) b4Z)
 (b4U 0xc84a8c6ca6c82aa484262680130eac64820f35424c3ab2118837350550a44424642940c80e003e048) (b4N b4Z
 (b4U 0x5402554624162461234331509867513240a548a2619d448d0283224d2151210b01484620910e003e049) b4Z)))
 (b4U 0x1c8d5819055cdda1d055d58c4d4908261d9490c4106444987652413041910aa1d9508c4106244a87654213041890a29d950c841109848a7654312044260a29d950c4091018198765432103ca51261d950c480f294298765431023b050661d590c840aa92498756431202aa48b10d08920c41440e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x543132356646526541021541230e41212212884a0640a40e003e009) b4Z)
 (b4U 0xeac2c468aa4e6ceac868e084226410d2ea48620f0588434baa11883c161112eca486211c03844bb2a11884700d1902c0421548504910c203e088) b4Z)
 (b4U 0x60caaec8c84ea286e4a868242460114aec26480ea300d42bb20118ba7a1150aec82460dea80cc3b2a1081ba548312eca68420e8ca444bb2a1081ba028320a22430644a20c80e003e0c8) (b4N (b4N b4Z
 (b4U 0x1959144d899154d0484d08030250190512218322510940c20e003e00b) b4Z)
 (b4U 0x148d995d199521c5510c48548c261d590c48270421a875621430a12892a1d58c490249a228a75612430a1249229d584c90249922c1144241444682a40c40e003e0a9) b4Z))
 (b4U 0x31a33a9ab2389328a0a1b8a9219004c33aa19082c488550cae86420afd125432ba19082bd44550eca68420b00c1452b3a189029e245c0644430520920a20e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0xcae0a8c2a6e4c6a86a242648130eca648215e1224c3b2a1081d7648312eca648215f8a2608a0320a28424644a40c40e003e06a) b4Z)
 (b4U 0x601035746515716647513424320a8675432019a692261d950c8066a1819867543201980522a1d950c40a5b141c0349244450604a11180e003e089) b4Z)
 (b4U 0xa068c804ecaca4e8ca2ae2462486134aec0268507b08452b388121c26c0930aec864210d6284c3b2a190831c52130eca86420c99424c33a9892042c46130cea264810ad144c33a909a042f44962210b01484510910e003e108) (b4N b4Z
 (b4U 0x410740543177656253612335240a8765341209928a2a1d94490c281a248976512430a6a61225d9410c86a1981c034c241444604a40a40e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLLR : E19B.Tree :=
  b4N b4TRLLRL (b4U 0x283093b9a311a3b28b29ac12a38a18900453b2a181088fc0914eca8640223f01453b2a190808fc0330cae860422ca924c32ba19008b2a4530cae864202ca90acbc500a190cba4150eca2806414282543b28a181050a0550eca2864014280cc32ba11880ca84930cae8426032a114c32ba10818ca84330eac846202d1424c3ab210980b450530eac842062d140cc3ab211880c530930eac84260314c14c3ab210818c530312cae8462010c9244b2ba109804324512cae8420610c90c888a0d21180e003e2c6) b4TRLLRR

set_option maxRecDepth 100000 in
private def b4TRLL : E19B.Tree :=
  b4N b4TRLLL (b4U 0x30229c34a101ab8a0b29b38b92c0919204c3b2a1890063a4930eca8642018e912bcb521908061a4150ace2408614a82542b389201852a0512eca864201661244bb2a189005984530eca86420161944c3b2a189005764930eca8642015d9143cb52190805564130ace20864131844c2b39082183d60930ace428060f58154bb2a190804a45152eca8642011d1254bb2a189004744514eca86420198c2453b2a189006630514eca86204194c0c53ab1a10804525114eac8642011092453ab2189004424514eac8620410c90e41910a40a80e003e306) b4TRLLR

set_option maxRecDepth 100000 in
private def b4TRLRLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1159ccc994d1450c98485508c0229d950c8429e601a876534210a7940661d950c8066fc2190910991290490620a80e003e069) b4Z)
 (b4U 0x8ca6c8e6ac48ac64ea2e2446280134ace064830ca88452b38992043ea1112ace624810722844ab38992043889130ace6428109220c4b3a921884404a112cea46820cbcc844b3a92188379311a1211301450508920e003e108) b4Z)
 (b4U 0x2b2a3aa31bb11b9b0a920a1109804c33aa19082f248530eca86420b7cc44c3b2a19082f128948a48448602a11180e003e068) (b4N (b4N b4Z
 (b4U 0x6ca8aeac8c6286c862a42440130eca846215d1424c3b2a188156750312cea846215fca2608a0324221424644940c40e003e06a) b4Z)
 (b4U 0x625750543641622631341342508a576430219b3812a59d500c4a4950889765430219ac52261d95040ca6c14292110611321510940c20e003e089) b4Z))
 (b4U 0x75365473524861546151342812432009867532410469092619d504c8114c22a8765342104688a2a1d950c48114a22987654231033861261d950c840aa182a867543210338522a19d508c40aa142987653421025e4a2a19d4c904097924987654321024648b80c888a0a41220e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x8ca8ec62ac46c82a6682440130eca68421578a252292112180a824a0890c40e003e02a) b4Z)
 (b4U 0x4a8e6c6e8ac624c8c48a24a2860134cea86241163024c2bb1a09042e90930aec684210be40cc3ab2189042e88930eac864210be20cc3b2a190846744948980a90490620a80e003e0c8) b4Z)
 (b4U 0x321ab83a02a0bb2b2a22b891910984c33a921883b8b20ad50e86402f06c04d32b80921b42a2112eac84620b8a484c3ab1920838a90930eca62480d1d1844bb290a183b444930cea48620f00c84c33aa11883bf31192210b01504510910e003e128) (b4N (b4N b4Z
 (b4U 0x66552415723421544133200a876540231b0e88b00d2491114184290488604a10e003e02b) b4Z)
 (b4U 0x4551663642541212164335009876513420a0aa4261d944d08289a82c9161210b01448508940e003e049) b4Z)))
 (b4U 0xd8151d591c1149855cd898d44848d02295d84900cbde02a8576104322f5422a15d88500cadd0298765431202f320a61d950c804bc48198675413202ee90a29d950c840bb14889675421302ea50a22430642a20c80e003e107) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x415766541274354326315224300a876541230a9a90aa1d95048c252a228976541320a6a50a25d9504c0aa2141c034a242450608a20c80e003e089) b4Z)
 (b4U 0x320aa91b381b38a2b0aaa0118a1904bc329a0903416212f0ca86240f05824bc32a18903e360530cea486211a09844bb2a1908470245902c04215505046106403e0a8) b4Z)
 (b4U 0x1084e68c0a8262aee646ec26c4a48150eca86402ab2814c33aa1900aac60550eca86420c58c1543b2a1900b0d30330cea86420c58a14c33aa1900b0d28388644450520920920e003e0c8) (b4N (b4N b4Z
 (b4U 0x3932b88b0a19b120a291a29005433aa1180d8528334eca826055a090e22a0922228308520910c10e003e04a) b4Z)
 (b4U 0x3401526316522162154353408976542130a0c8c2619d4850c282a24d0551210b01490640910e003e049) b4Z))
 (b4U 0x30674147654652126571343752123009a5761320426980a695d84c9009a601987654320137750a61d950c840ddd41576a901243515502a1d5850c089b502a87561432026d406619d5084c144c42986754210351310661d58d0840cca8898756432102a2a0a61d590c804a8a818a675342102e0522299d5048c0899428a6754120322650642428648940c80e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0x22aa328a9b22b20991920900453b2a1009d76a1130eca846215c12162492110580a88308540910e003e04a) b4Z)
 (b4U 0x325654367156137136142534200987653421094689261d588c5024fa22986754312094850a61d950c4823d122e0320a24430510940c20e003e089) b4Z)
 (b4U 0xace2842a0ca2ac8ae684c06846420d2f0a24086f161233cc2891823bb844cf30a24680eee10cc33aa11883d124930cea86420df0914c33aa1900b7c243902c03085088c0a80e803e0c8) (b4N b4Z
 (b4U 0x603557462176132564253123409876543120a5d10aa1d95048c26a282a876541302a0ea0625d9508c4264942c1140642430648940c40e003e089) b4Z))))
 (b4U 0xa0ce49086c648ecaa8cc4e2a86e26240130eca86240263124c3b2a1908098c44eb0d48642038710453b2a1810892c0914eca8640224b014c3b2a18900c2a4930eca8642030a912b4bd219080e0a4152ace2408613e8254ab38920184fa0530eac86420362124c3ab218900d884530eac8620432a10cc3ab219080aa45150eac846202a112543ab210980a844512eca84620198c244bb2a109806630512eac6842036c9444bab211880d424912eac84260350914888a0d05480e003e2a6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x195590958548d94d184d0c9040229d9500c4aac5088a76540132aaf41225d95048c29d24898765413209884a261d950c48265924c4524220b01508608a80e003e0a9) b4Z)
 (b4U 0x10298213b320bb2923b2a1a889184c3b2990a03e684550cea862411152144bb2a118843e32112eca42861050c14c3b290a01c1830312eca24861178a144b3a90982461283806824888a0ca1420e003e0e8) b4Z)
 (b4U 0x8a8caca2e70a2882ca682644640152cea82406cca8144b3a88211ab161112eca48026b1d8254bb2a099033630952eca80642cd4c0c4b3a9a09031929134cea84260c88a14533aa189030328388644444504940980e003e108) (b4N (b4N b4Z
 (b4U 0x8c6a6aac6c8a8224824a460152cae8026560301548842c0542250450608980e003e02a) b4Z)
 (b4U 0x642640543651636521531322408a576240319e7812619d50c4827814290512218321510940c20e003e049) b4Z))
 (b4U 0x1c990158c1590455d9cd2055c4d08c822595cc050903d08896573104240f41261d5908c40e8a8898756432103a2a1261d590c84125a3089756431204608a225d5904c811822498756423104ce62261d590c8413398498756432102d654225d590c48085948897564132021651321490842c04910e003e187) (b4N (b4N (b4N b4Z
 (b4U 0xe84cce8282ae2a42486a6640130cea6248157d1170191111218290490610a10e003e02a) b4Z)
 (b4U 0x981518d5d9851c48c4d08d0942a5d948d0423d224a8756421308f688a69d58904c23e122e0320a18290490620a20e003e069) b4Z)
 (b4U 0xbb282ba1b0a12b340a1192a09184c3ab21081bd684330eca86042e41114c3b2a18092f044330eca84602f3cc244bb2a1009b7b30312eac84602f289244bab21009b70243812814888a0d21480e003e0e8) (b4N b4Z
 (b4U 0x1811c9d194d8d4994d144850c80225d948c5027694290511214321510940c80e003e029) b4Z)))
 (b4U 0x14d9a14d1195c855c54dc48d05088c0261d590c840b7428987564312022308aa1d94c9040ce244a8765421302c290aa1d58c9040cc224a8756421302a088a25d950c840ce1488a765423102ac51225d9504c80aa14289765432103304a229d58c9040c6124897654132025848b80c848a0a20c80e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x470253467654537468136224310a85763421091a512615d90c48246942a85674321091a4926159cd048246922e0321224430504941140e003e089) b4Z)
 (b4U 0xab22293393a9a28232b398108990434ba920983416210d2ea86240f8d814c33a9a1084680e1902c0421550504920c203e068) b4Z)
 (b4U 0xce8a8ac6eac48a4e642c2646280114ace62480e1a8444abb189202f48a112aec46280aba244c2b3899202fe88330eca68420da1284c3b2a190833d49112cea84620de51844b3a91a0832f451a1211301320508920e003e108) (b4N (b4N b4Z
 (b4U 0x56341645534123542312008a67541230b0f42312490882c0541248308540910e003e02b) b4Z)
 (b4U 0x132654123654512541433008a57624301a2780a295d890c4289601a49222283485088c0c10e003e049) b4Z))
 (b4U 0x76131634750752627456354304223107896542130530ca1e2595048c14c324a97654210352cc8261d950c841493089876542310524c1261d95084c146302769854321052ac059e254850c0dba28678952413036e891da614850c0db928769852413036e49340540842940c80e203e167) (b4N (b4N (b4N b4Z
 (b4U 0x480a62caa6c4caa82626448130eca846215ee40e04a1110a18321510940c20e003e02a) b4Z)
 (b4U 0x1d95150dd854591c54c50c8c880261d94d08425a224987654312093e88a61d950c48243122e0324221428510940c20e003e069) b4Z)
 (b4U 0x1b32a0abb21328abb2118a11198044b3aa0099411a1112cea82641049244c33aa099041631130cea86241054c24c33aa09902bb25189240c50602a40a10e003e0a8) (b4N b4Z
 (b4U 0x356165324606255445402123130d0150210b304886106406203e009) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLRLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0xd994d159048dd55099094448c0261d94d084293428a876502413a9490625d9490c42a6948c2140641444644a20c80e003e069) b4Z)
 (b4U 0x82b03903a28bb39a91ab219099204c33aa118845b8a130cea6284116a2144bb2a11883ca86112eca62840cfa11543b2a09183e848552cea46802fc120cd3b2a189044e30581280c88650a40a20e003e0e8) b4Z)
 (b4U 0xea48c0c20a6c26e4ac2ca2684648152cae42068c3b0254b2b90821b10c0530eac84620c224844bab10a182b690912eac24680aea414c3b290a1830f44930cea46820c28c84c33aa190830530952210b01510940910e003e108) (b4N (b4N b4Z
 (b4U 0x3aa2a332130aa1b118a2899004c33aa188157e48312eca682415ccc1602a0322222430648a40a40e003e04a) b4Z)
 (b4U 0x14d19895589590d504490c48c02a559c050ca72602895763214093310a619d4c490271a30b2108580a84490510910e003e069) b4Z))
 (b4U 0x753402506442651566542123413089567213402bd2222559c508c0d048198765432104aaa2261d95084c129a8289675431204824a312542602940c80e003e0a7) (b4N (b4N (b4N b4Z
 (b4U 0x1808323288b2b22a8a11a1118543b298210d6750950cea60249598a0e10a5120a22302490884c80e003e04a) b4Z)
 (b4U 0x8a308e6ace02aea26cc680642448112cea42860f045444b3a918a034114930eca24860f04384c3b2990a03410c9902c0421644a40a40c103e088) b4Z)
 (b4U 0x300ab9302a3a891b389ab2190992044bab219083cb90912eac86204f2a40cc32ba1900bc884930cae86204f1210d432ba1180af944952cae86240d3511453b2a1180aec30982281450682a40940e003e0e8) (b4N b4Z
 (b4U 0x8041590c5599cc559144d090c82a1d9504c828fa42a876541230a1060a61d950c80683981a876541320a0650aa1d9504c0a8e141c034a242450608a21180e003e0a9) b4Z)))
 (b4U 0x1591805411cd551c5d498a05cc4890c26159d0c80484c2898657420312db08aa1d950c048d6288a876540312348a12a159d0c804d9228a85674230136089229d950c084ae1888a7654102333660661d950c840a5928a87654201332848700d44920c09280e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x713765475142762564512324300a876524130a9e92261d950c4826a230a8756241309728a229d9490c429a948c0948a44450602a08c20e003e089) b4Z)
 (b4U 0xec82ace0ea8ac4a8e6a846286420d2f0a240871c21244b3a9a08146d84530cea68420f4ca444bb2a0990380285902c03045208a0980e103e088) b4Z)
 (b4U 0x32a39329ba30ab0a40a29099219004c3b298a102c484930eca82460d3e11543b2a18902e445150eca84260be9114d3b29a10837429114eca68420a90944d3b298a102e6249c0644450520910c10e003e0e8) (b4N (b4N b4Z
 (b4U 0xacca8e64a28c64824866a420112cea86205608a0e21a0521228304520920c40e003e02a) b4Z)
 (b4U 0x452614656546735121332524009876543210a1d912562984d00a86e40a9657321409858126159c84d023ec44895671234092d106619d50c84286244b1108980a90450508980e003e0c9) b4Z))
 (b4U 0x11589d950d8dd550dcc510984c48802695d84c810d5e02987654231029d5095e29900c8549540a875640321327422a1d5904c08a5502986754312051d10a619d50c80543c41a87654312037ea0a25d9508c408d144896754312022a50a42430642920c80e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x180b2a0b1b90b3a28921219a8543b2a189057849150eca864215b4a4602a49222283015088c0c10e003e04a) b4Z)
 (b4U 0x1d15901519589c495848c84cd02a1d950c8065d604987654321097091261d950c4825aa42a45242243015108c0c20e003e069) b4Z)
 (b4U 0x3a282930b2a1ab0aa3b19099219004d2bb21900bfbc0534aec86420fe700cc33aa0109bef61130eca86420fa980d43b2a189039745150eca84260e6d11543b2a1810b0444352eca86241004a45433aa1900c0028349244450520910c10e003e128) (b4N b4Z
 (b4U 0x1514d94d1885151484d04c80261d94508c295288ca161210b01444508940e003e029) b4Z))))
 (b4U 0x7350762460514451715264651243230895763014222142261d9508c407fa889876543210202a0a61d950c8407ba5089765421301ea92225d95084c07ca42987654231021e62261d950c84087184987654321021a54225d95084c086148897654123021651312490882c04910e003e167) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x405450746712636325132523140a867543021aa890a29d950c806ad184c4940a44450602a40a40e003e049) b4Z)
 (b4U 0x2bb22b241b90b120a8a9b0a1919004c32b9920846544930aec6824118d114c3b29920838e30930eca68240b90c14c33aa18902c428530cea68420afc924c33a9a0902bd245c0644444860a41240e003e0e8) b4Z)
 (b4U 0x31aa383a80a93b0b1a18b091a12284c33a9a10835db20b152e82604d72c04d32b811a0b5ba2112cae62480aa64844b2b8a1182da91130cae62480aea40c4bb2a118835146112cea48620d51144c33a9a10835a32191211301504520920e003e128) (b4N (b4N b4Z
 (b4U 0x1828322b31091b2a0929099a0543b2a189057445134cea68421608a4602a4922228301520910c10e003e04a) b4Z)
 (b4U 0x654035045161647413123423250987564213090f08aa19d508c4252244a96752413091c90a29d9490c427c924e0321228288460608a40e003e089) b4Z))
 (b4U 0x6512754247835561671354243132008a7654320147780a29d950c8411de019875642310503522a1d5908c413fd42a8756423014ff50565ea00850d3ed40a9675401322d7422a1d950c80483502a87654321020d406619d50c8413b44898765431204d910a61d950c40936441987654321028460a61d950c804a1181a8675432102e052261d950c480b794298765431022de50642430648a21280e003e227) (b4N (b4N (b4N b4Z
 (b4U 0xcacae68c628ac282a6484640150cae2648157c9170191110a18290490890c20e003e02a) b4Z)
 (b4U 0x150d8414c595c58d9448d148902619d50c80648602897654321091ea0a61d9504c8244188a4924220b014888a0a10e003e069) b4Z)
 (b4U 0x38931830a0ab3a9a312a2a1199084c33a92180be584530eca86420f85814c3b2a1900bd8603902c0290448540940e103e068) (b4N b4Z
 (b4U 0x634254657134536621532124009867543120a55a11d6a18c085294e80a96574310297581261d58850c2544849876543210a4aa1261d950c48290a82a8508580a50450620980e003e0c9) b4Z)))
 (b4U 0x46705746053447515862624731221309867543201423122619d5080c504c42a876543012438a22a1d9500c490ba84a8567432012cc8a229d950c084fb1888a765410233fe606699d50c8050c9489a6754210343a50700d24920c09280e003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6534122513625462153443009857624310a2520a615d890c4289c81c4952180a884a0610980e003e049) b4Z)
 (b4U 0xc860e86c0a84ec2acac462a44268112eca8026512e8444bb2a081944ba0912cea82640fbd4444b3aa18903ef50930cea84621091244c33aa190842448930cea82640bf8944c33aa18902fe24988a40c50602640a10e003e108) b4Z)
 (b4U 0x212b38308229bb0b9b30a899a912054b2b901a0b82c1150cae42680e7f024c3ab118a02d191130eac42680b6a4244b2b8992038b90330eca48620e79144c33aa190839c31154211301520908920e003e0e8) (b4N (b4N b4Z
 (b4U 0x15195198c4d510c5484c88030250192110a14322510940c20e003e00b) b4Z)
 (b4U 0x427635054161481327136422350896754231094f092a5d94904c253a229a6752341094849229d94c850252122e0320a28288488640a40e003e089) b4Z))
 (b4U 0x322a33029a139b89b3128a9109a04c33aa19082af49130eca86420ab9214c3b2a19082a730930eca86420aa8a44c3b2a19082a328948a44450602a41120e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0x1a022a329b892b092918b1a04533aa018957ea1130eca846215f54462292110580a44308508980e003e04a) b4Z)
 (b4U 0x18d5951ccc9c85891451c850c02a1d94d084269e02987653421096a60a619d4d084268942a4922228301520911140e003e069) b4Z)
 (b4U 0x6ca8a86eca84e64ca2ac2442860114ace046830d30844abb1892041f8a112ace642810a620cc3b2a190831f52130cea648210cd184c33a91a0843145162211301488508920e003e0c8) (b4N b4Z
 (b4U 0x1cd81481955859509d4490d048c225d948050ea15089876543210a8294261d9508c42a02449876543210a344c225d950c84264128c4524220b01510610a10e003e0a9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLRL : E19B.Tree :=
  b4N b4TRLRLL (b4U 0xcb0ca86ea4690ec286eec28a29024640130ace84620226124c2b3a109808984530eac84620209424c3ab2109808250530cea68420231244c33aa190808048930cea86240201214c3ab2118803930930eac842600e4c14c2bb2190804b29130aec84620120a24c2bb2109804828512cae864201089444b2ba118803524912cae842600d491701911141180e003e1e6) b4TRLRLR

set_option maxRecDepth 100000 in
private def b4TRLRRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x159595c915058c98d04c8c90402619d50084ea5d049876542310a8a62225d950c48250924c5124220b01508940a10e003e069) b4Z)
 (b4U 0x6ac826ceb08c4ec28a68428a4460130eca62841141214c3b29a10844931130eca64281118c14c3b29908244230330eca84261024a14c3b2a1081bf028330eca68420d349444bab190a02b824588688484890c11480e003e108) b4Z)
 (b4U 0x2a29ba2b9b09b3a3129309190a0044bb2a19082fd50530eca82640ba0c44c3b2a18902e230930eca86420b08a84c3b2a19082c929148a48441602911140e003e0a8) (b4N (b4N b4Z
 (b4U 0xac86ca4c848a6224426a680130cae264815aa40d48844c0542250450608980e003e02a) b4Z)
 (b4U 0x605454526352641653132132400a86754023192f42225d950c8426f94898765304219ac51261d94c09066d14290910611321510940c80e003e089) b4Z))
 (b4U 0x1d4d9161518dc88544d1d458c508c80261d590c8411a424987564312046908aa1d94d08411a244a87653412046890a61d950c840c6184987654312031860aa1d94d08407c144a8765341201f050a61d590c8407c12498756431201f048b80c888a0a41140e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x8ac02628ec2886c2a648464a152eca84621594c254bb2a1180d6230314cea86241598a0e21a1120a22302510940980e003e06a) b4Z)
 (b4U 0x26c8c62a024c4a8ec6a860a484620cf12a46280f6d1233c4a91a083db444ed30a46280f6c923b4c291a083db245a02a0421610940c80e803e088) b4Z)
 (b4U 0xec68ecc68ae2ae2a62a8c2846440130eac64820e3a124c3ab1a1082e484550eca46820e3922543b2a19082e448530eca86240b00a1543ab1a0902c0245c06444505208a0c20e003e0c8) (b4N b4Z
 (b4U 0x5460540466516535361323212408a67540213a3b41261d9508c428b988c5124220b01508508980e003e049) b4Z)))
 (b4U 0x7463557206514268714751571234230987652431034164261d9508c40d058859a682103433f6026159c8410ccdd10985671204333742225d59084c07cc9089756241301f3222259d490c40c0a908967542310302a2225d950c840bd19089765342102f462225d94c9040b9984987652431033c4c261d9508c40cf128987654321033a49322421602888a10e003e1e7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1c1500d599c9905890d04c884d4261d94d0842ae1889876542301a92606a19d50c806ac941c0348a42450608a41240e003e069) b4Z)
 (b4U 0xca8acace862c6e4a864a2484620112cea8026511e844c3b2a118840c51130eca864210a5414c3b2a118841631130eca8642100cc244bb2a18902c225189248441602940a10e003e0c8) b4Z)
 (b4U 0x3290ab230a2823a89a293182109903b4c29a10836e320ed30a86420dacc44c3b29a108352161a02a04216029a0920c203e068) (b4N (b4N b4Z
 (b4U 0x322a9b38a9319209191a208062892110580a824a0610a10e003e00a) b4Z)
 (b4U 0x740455647631625261252313408967540132a1341261d950c8427da8298765423109b662261d950c8427a984c5124220b01488508980e003e089) b4Z))
 (b4U 0x60435503640542736627315712213408a5672034142f4422959c08d050bd0889567312404b51422559c4c9012d44898576321404e910661d94d08412ca5098765432104b292261d94d08410223098765432104088a261d950c840b219098765342102c862342422602508920e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x8aa4ca4ac62ca8264682840130eca8642158d2262892110580a82308540910e003e02a) b4Z)
 (b4U 0x54436462376165427123521300987654312096254261d950c84256948c5124220b01488608920e003e049) b4Z)
 (b4U 0x2b298212b2413a31b389a18909284c32b9a0813e684330eca68402e4d444c3ab121883cb31130eac42860ef4c144b2ba1180b3126112cae48602ea8944c32b90a1831824580a82490890d05120e003e0e8) (b4N b4Z
 (b4U 0x95914c9544c9504d084d002295d904c0a87602a43212283445208a0c40e003e029) b4Z))))
 (b4U 0x10e24ac02470e4ce8862aea6cca4806240ed30a28640389883b4c2a09900e2610ed30a86240389824c3b2a10980e756130eca4826039d544c3b290a180e75490b2ec64208399503cb428a1900d9520f2d0a82640365443cb42a18900d9508f2d0a8642032d41343ca8a1900b0460d0f2a826402c114343caa18900b044912cea286402545844b3aa099009515112cea8624025452640b01084b10c103e226) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x180d141095905c991d448d4490c2a595d0c806ace049875614230aa322261d950c84279a44a8508580a90450610980e003e069) b4Z)
 (b4U 0x6a2a8c70eaac62c46a4c2484860112cea206491470244b3a8811a450c0530eca86420fb1444c3b2a190843550530eca86421085284c3b2a18903f549130eca862410a1224c3b2a190833246130eca86240ac5124c3b2a18902c74454a248441602610a10e003e148) b4Z)
 (b4U 0xea60a880a6c2cc62e82c6284644a130eac62480d1a11543b2a18902b949150eca84260b5921453b29a1082c529134eca62840cd0a2453ab1a1082b3251c0644450520890c10e003e0c8) (b4N (b4N b4Z
 (b4U 0xa319aa32b2321a8290921188680a8108581248460640940e403e00a) b4Z)
 (b4U 0x189114150d9458d94854c4c8902a59d50804e7ad0489675342109da512259d48c5027414290512218321508940c40e003e069) b4Z))
 (b4U 0x645754617536521246371361223400a97563124042b822a5d58c85010ae04987562314045d22261d5884d0117484896571324049720661d94d08409b248987653241026c912259d4c90413d22889675342104f4892619d4c9040e912898675342103a4492a8422602a40c10e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x8ac026a2e2ca6ea2a6484648150eca804635c8c0cc33a9920857128934cea864215bca0e21a1121221302510940980e003e06a) b4Z)
 (b4U 0x56451764164632435134325200987654312090660a619d4d048241942c4524224301510940920e003e049) b4Z)
 (b4U 0xa8ac0ac68a8cc4b0ec246428246130eac86204f7a10d43ab1a0092f645130eca86042e4d114c3b2a1180bd030912eac68024dbc9444bab211883cb249812814888a0d05480e003e0c8) (b4N b4Z
 (b4U 0x562546743714352564131322008a57641230a51806a5d950408e65d04a876542310903406619d50c4826c14190514214322520910c40e003e089) b4Z)))
 (b4U 0x8540674314632765441323561322500a9567102433f1422a559c84c10fad0289675410323dac12259d508c04f5b02a8675431203ee90a29d9508c40f89848a765412303e060a29d950480cf79818a765342102f84a2299d4c90408d124896754231023048b10c90888a20a80e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1519c8d945195890d450c488c02a5d950c8428fe0898576241309ef212615d8904c271c819875641320a1f12261d5904c8290441a44c0541244460620a80e003e0a9) b4Z)
 (b4U 0x232aa3b4291aa0a2939b18909180453b2a190846cc0352cea80426e4684543b2a19082f2a0330eca84620cacc24c3b2a188131230330cea68420e64a44c33aa188139628320a22430644a21280e003e0e8) b4Z)
 (b4U 0xc6a80ac60a82ce6c4684c248426a112cea80264e56844c3b2a118838c51130eca86420e29414c3b2a118834c49130eca84620e48c44c3b2a190838f30989248441602508980e003e0c8) (b4N (b4N b4Z
 (b4U 0x90d509050d454d0548c80292490882c0544244444608a80e003e00b) b4Z)
 (b4U 0x60543026434626163412542315089576123409051126159cc490258c41d2108980a48310508920e003e049) b4Z))
 (b4U 0x10d9a0c50d5909d4dd94d9484084850261d94d08414ea889876543210538a0a61d950c8054e281896753241053a512259d508c414e142896754230153850790484890940c80e003e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x3831a2a93230a1b0a90919a00453b291a08575c0350cea6482157a80c908850a1912844a0620a20e003e04a) b4Z)
 (b4U 0x1180558ddcc5c9849d4854d0c902a1d590c84267282986573421099a8a2a195d048c264a228a756342109444a22595d0840e46121c0350a44424608940c80e003e0a9) b4Z)
 (b4U 0x2b20323982a3138b292b9899109a04c33aa190841b4a130cea68421069214c3b2a19082f146130eca68420b491444bb29a10841f31148a48448602a10a20e003e0a8) (b4N b4Z
 (b4U 0x99591c55444d88d144d0c9080225d948050e9b6048976510234a6f80a61d950c8429d2509876542310a7291261d950c8426ba30987654231091489261d9508c4255a22a5124220b01510610a10e003e0e9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLRRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x19cd955d054919949048c904c02a1d9508c42a7e0298765342109a28a261d950c48240a22a4924224301508940c10e003e069) b4Z)
 (b4U 0x2b3a301aa2ba10abaa13190a0918543b2a180945849150cea86043131214c3b2a1180c3f30912cea68241180a44c33aa1180c5f289812814888a0c85480e003e0a8) b4Z)
 (b4U 0x28310ba332a18a28aa3291a0919004532b9890232ac0550eca82064ca682543b2a1180af1a0530cea86420cb2214c33aa1900b2b88330eca48620c78c2453b29a10831930522218321520910a40e003e0e8) (b4N (b4N b4Z
 (b4U 0xa833a0b0b2231a2990919284c33aa1900d8188352eca806255c8c0e04a1120a18322510940a20e003e04a) b4Z)
 (b4U 0x6043504574656545611232124309a5761024398b812615d90c8427345098675231409d28a2619d484d0275224b1108580a90484510910e003e089) b4Z))
 (b4U 0x14d80de0919194949585d0a0c5084c026959c4c811256029876543210372d1225d9508c04dd342786a9012434a2d02259d5040c926304987654230145ec0aa1d94c9040fe244a8765421303d090aa1d950840ced241a875632410334892a1d59084c0a9222897654321040052229d9508c40f314489765413203c650a90c848a0a20c80e003e1c7) (b4N (b4N (b4N b4Z
 (b4U 0xca802a62acc2c6a2648644a8152cea840635a30152492110580a44450608a80e003e02a) b4Z)
 (b4U 0x233a38b3a129b2a1a930a190a9080543b2a118847728930cea642811e0a14d3b2a0811c76283c8242448504940c80e003e068) b4Z)
 (b4U 0x3aa313b22b98a8aa40a91899219004c3b29a1082cf84550eca48620e3912543b2a19082d644550cea84620f38a244bb2a189037428530eca86420b18924c3b2a18902c5245c0642450520920c40e003e0e8) (b4N b4Z
 (b4U 0x18150c0498d894595844914c8d02a55d8c850264e08a957632140967812255d8490c25f44489567132409f5106619d490c4291228b2108980a824a0520920e003e0a9) b4Z)))
 (b4U 0x190d5d809141444a0dd1d98c448c914261d9490c40e2d90987654231038b621669e040c90e25808a567013423874422959c40d08e1d08897564123021724225d58508c085c8898756321402d720a61d94d0480c12909876543120304a2261d950c480c828298765342102c48c261d950c840b1228987654321033a88a61d95084c0e1190987652413038462322421602508920e003e207) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1015015194d8848d94c85448d0261d94d08428a4289867542103ab690625d950c4829f982c0540648444648a20a80e003e069) b4Z)
 (b4U 0xc08a408a08e6c4aa6cca22664248114aec2648117e8444abb091a041d88912ace6248102220cc3b2a190836c311a4211301490508920e003e088) b4Z)
 (b4U 0x84eac8c02ae286acce27026a4684112eca86042bb211543ab1a0092dc45150eac86402ced12453b2a188137b30314eac68420e0494453ab2188138224390682488604a40a80e003e0c8) (b4N (b4N b4Z
 (b4U 0xa0a0a86cc42c84642866284a112eca68205618a0e01a4521224304510940c80e003e02a) b4Z)
 (b4U 0x1652274614361735560433152208967524310a142c2259d50c842868a2d0150210b024d0620920c103e049) b4Z))
 (b4U 0xc1499dd951950cc5594d0dc904488026995c8410d30e049a657214034c380aa559c4810d30d04a9567124034c340a61d950c84149c24987654312052708aa19d50c84101a44a86754312040690a29d94d0841019848a7653412040660a44450642a40a40e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x86ac4ac2648a8c248a62460152cae248075eb0444bab2189056492130eac482615aa44542842c0541244460610940e003e06a) b4Z)
 (b4U 0x1d90d8054dc5c855c98508c94d0261d950c482512428a7564320198461225d94d084260144c4940a44450602a40940e003e069) b4Z)
 (b4U 0x430a33aaa3a0b29b3a9909a1910044b3a901a0c09c0530eca864210212844bb2a109840749130eca86420c4d1844bb2a18902cc4454a248441602a10a10e003e0a8) (b4N b4Z
 (b4U 0x6045305472766713651223351408a56712340a29442255d8c49026845098567312409e9106259d4c904291230d1108980a44304520920e003e089) b4Z))))
 (b4U 0x7526054303467745356462571342210986754312027d10aa1d950c480a828298756423101f489261d5904c8078a2289765423101f0512259d50c480799428a6573421025e4a22595cc9040a29248a6574123024648b80c84860920c80e003e127) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x18940d41185955d518c4d0904c82619d4c050aae60889765413209228a261d9508c42a8988a4924220b01504940a10e003e069) b4Z)
 (b4U 0x102bb2182baa931bb0b928a0999204c3b2a1188473c88caf50028471d7204d3b2a1908395c0930aec48620d9e40cc32b909a033989130cae46280d5e224c32b899203a288330cea846211bd224c3b2a099046a48548980a88460610a80e003e128) b4Z)
 (b4U 0xc24a6ca82ca26a84e4862860134ace60284d8f044d2b3a0901b62c0550eac82640d85414c3ab2098136450350642430648940c40e003e088) (b4N (b4N b4Z
 (b4U 0x23232992289b12899109aa0052291114180a84484640a40e003e00a) b4Z)
 (b4U 0x1623164567337675260542342109876543120a02c11da6150c8427f301c8160210a82450520980e403e049) b4Z))
 (b4U 0x3652754452876652316524314132008a7654320150780aa59d5040c93ad04a8765423014bb40a619d4c90413bc2498675413204bd08a61d9508c40fe18498765432103e060aa19d50c84101948a8675423103c250a44450642a41220e003e127) (b4N (b4N (b4N b4Z
 (b4U 0xce2c8a24c686ac26a6a4840112eca682415af0152492112180a84460620a10e003e02a) b4Z)
 (b4U 0x763560541571251475124346230986754021393d41261d9508c424a988897654213093852225d950c4824e944c5124220b01508940910e003e089) b4Z)
 (b4U 0x3231a3292912a298b1098a18054ab3899023e2a0514eac68420f3094453ab2109837124589244450682a40c20e003e068) (b4N b4Z
 (b4U 0x453656356431563641242231008a56710324a5b412615d908c428bc50985761234098910a259d5084c290230d1108580a44320520910e003e089) b4Z)))
 (b4U 0x20dc194541099d905c595095d048c8c2619d508c4105444986754213041510aa1d9508c4112a84a87654213044aa0aa15d8c9040e5a24a85763214039688a29d9490c04ea9848a765240313aa60a25d949040cec181a967532410428512a59d4c85010a142a96753210444450700d30910c21280e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6ca4ac82a2a6428248c86640150eca624815752170192112211284460620a20e003e02a) b4Z)
 (b4U 0x2019302a02b3291932b108a9189a044abb0921843988930ace6248105a20c4b3a92188433451a4211301484520920e003e068) b4Z)
 (b4U 0x22b13a28329b8a2a192389899130452b3891823abc0552eca28064ba6825433a92180aa3a0530eca68420eba424c3b29a1083ad90530eca68402eb240c533aa189033628512218321510910c80e003e0e8) (b4N (b4N b4Z
 (b4U 0x950d454950c4d148d0480314490882c0541244308508980e003e00b) b4Z)
 (b4U 0x6574136114645652572053432106987513024a1b092619d4c490280c21d0150184244460640910e803e049) b4Z))
 (b4U 0x2282a033a98a3a0b389a09919128543b2992082d650912cea68240b14a44d33aa10982c028530ace68420ac0944c3ab192082d0249c06444444a0888c80e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0xc086a6aac6e6ce224824a468112cae2468158e40d44844c0541250450620980e003e02a) b4Z)
 (b4U 0x540d91c549c5598d515884c90261d950c84257190987653241094a612a1d94c5082481819876542130992542a1d940490e61941c0342241430644a21220e003e0a9) b4Z)
 (b4U 0x2832139323298ab3913a2988a1900452bb20981433c0550eca864030e6814c3b29a10832184512eca648210f4a244b3aa190841328521228321520920c40e003e0a8) (b4N b4Z
 (b4U 0x1811481154d848d91184cc850942a595cc8502a3e089875632140a672426195c904c29e4888965723140a8320661d94d084287a48a8908980a84460608940e003e0a9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRLRR : E19B.Tree :=
  b4N b4TRLRRL (b4U 0x203ab1343aa2b993328b921aa1c188900453b2a18108bfc0914eca864022ff01453b2a19080bfc0352ace240863328254ab3892018cca0552ace2486033280cc3b2a11880cd84930eca84260336114c3b2a10818cd84330eca846202ed224c3b2a10980bb48530eca842062ed20c4bb2a118807130912eca842601c4c144bb2a108187130312cea8462031ca244b3aa10980c728512cea8420631ca0c888a0ca1480e003e246) b4TRLRRR

set_option maxRecDepth 100000 in
private def b4TRLR : E19B.Tree :=
  b4N b4TRLRL (b4U 0x3a341298289b02a30ab9b2ba4188921904c3b2a1890096d1130eca8264025b4232d3c02190895d0130eca84620253144c3b2a1908094c492af148420624f104d3b2a0990054c1134eca862401530244ab390a1803d91112ace482600f64244ab38a19004c90330eca826400ea144c3b2a189003a84930eca8642012610cc3b2a190809251130eca84620249424c3b2a109809150530ace86420241144c2b3a118809044930ace8426023d1144b2ba190808525112cae8462021492542602940c80e003e2c6) b4TRLRR

set_option maxRecDepth 100000 in
private def b4TRL : E19B.Tree :=
  b4N b4TRLL (b4U 0x27835646543536874432716583627112008a7654032102b82229d950c0840ae048a7654320102b80aa1d9500c8415d48a876543021057512a1d950c80415d42596a804321061502a559c410c810508a956714032041412a559c50c0810502986754321004b122619d508c4012c44986754213004b10a619d50840c0e44198756432100430a261d5908c4010c24987564213004308aa1d950c8400b288a87654231002ca12a1d95084c00b282897654321004462225d9508c4011184897654213004460a699d50c840051489a67542310014512699d5084c005142920c85280e003e345) b4TRLR

set_option maxRecDepth 100000 in
private def b4TRRLLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x155cc1155dc4988d95084c48d0261d94d084291c28a876513420a68912a1d940850ea12418976524310a8e52225d948d0429f944c2140642442644a20c80e003e0a9) b4Z)
 (b4U 0xa88ac4ecea68a2a886c42642640112eca2084708d8444b3a8a011c3b60950eca68420cb114543b2a11883b044950cea8264104ca24c3b2990a043028548642448504940c80e003e0c8) b4Z)
 (b4U 0xa408e0aec66acc8ae8c42864642130aec64820afe124c32ba19082b284550eca68420bb5415433aa19082e628514eac68420b5c924d2bb1a0902b0245c06484484888c0c40e003e0c8) (b4N (b4N b4Z
 (b4U 0x30302a319320a39a8a19891285433aa190857f48530eca68403594c0e01a45212243045208a0a80e003e04a) b4Z)
 (b4U 0x1c105954dd1458554d0c85088c02299d504c0a4e602a97654013292b422619d4c09066b44290309190a90490608a80e003e069) b4Z))
 (b4U 0x560540568472615137671521233240986754321046912261d950c48116c42a865742310468892a1d5904c8116a22987654321028260aa19d50c8408114898675423102d051261d950c48080142a8657432102d04a26195d08c4081124a87564132020048b80c84860a21280e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x322a32a2893131892909a18052291114180a90490890c20e003e00a) b4Z)
 (b4U 0x32b9922b22a8ba1b1a310990a1004d33aa118844bc1134cea8642115b014c2bb2099043191130aec846210aa414c2bb2118842b90330eac86420fe6214c3ab219083fb88330cea684211b9144c33aa189046644549180a844a0640a40e003e128) b4Z)
 (b4U 0x39a3022ab88a432b2328891912184c33a91a08344b20ad52e80642eeec04d32b82109b43a2134cae08426eea8444bab209902e092130eac64820e2e4244bb2a091834846112cea24860ed5124c33a992083b932190a10b01510510910e003e128) (b4N (b4N b4Z
 (b4U 0xc159859190d485150c54c8300d2492110981284490620a80e003e00b) b4Z)
 (b4U 0x558c115855d885cd908d448d02619d504c0a64a418a76543201980522259d5084c281942c0540622430648a20c80e003e069) b4Z)))
 (b4U 0x18949591d51d8d4504d9e049850cc80261d950c840b748498765431202dd20a61d950c84098a44987654312026290a61d58d0840b422498756341202d088a25d950c840b414489765431202d050a25d58d084098924897563412026248b80c48860a20c80e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x5534147617746375321342265009876501324a8690625d948104ea41418976531420a0e49225d948104e48121c6142241444604a20c80e003e089) b4Z)
 (b4U 0x1a3ab12aba30a9b9329a09a0910054bb2a1900b86c0530aec82640eca444c2bb2118832d90530aec84620cba40c4b2b909a03dc89112cae48620d022144b2b899203bf88330cea684211b8a44c33aa109846628549180a844a08a0c80e003e128) b4Z)
 (b4U 0xc0a2e48a68aca2ce284ae8626440114aec48602d9b01452bb12188365c0330eac84620d92a4543ab21188361a82b314c04628d72a054b3aa0091b4ba1150eca86420bde80cc3b2a189032389130eca84260cae214c3b2a1810b1288330eca86420d24a4543b2a1081b3528321218324510940c10e003e188) (b4N (b4N b4Z
 (b4U 0x40a08aac2c64c6a826a62448150eca0682560512453b281209d8528952cea6028560ca1601a6121224308504940c08e003e06a) b4Z)
 (b4U 0x4605403763263714733512124509876543210a0910a61d94c90065d284a876541203926a0629d9508c4281144c1140648424644940c40e003e089) b4Z))
 (b4U 0x11548dcd5195894918c5084c500229d950c0852ae0498765430124f28a2a1d5908c0532a24987654321039c612914888a0d05480e003e087) (b4N (b4N (b4N b4Z
 (b4U 0x28a8ce24c686eca64ca28460152eac862055ac90e01a05212243445108c0c80e003e02a) b4Z)
 (b4U 0x18d194114499d5d194550c488c261d950c8424ba82987654123094262261d95084c24e984a4524220b014888a0a80e003e069) b4Z)
 (b4U 0xa6e88cea4ac64e8caa622462480114cae68042f9a824c3ab1218839191130eac26840bee424c33a992083c351130cea68420ee54244bb2a109832e46112eca48260e9d1444bb2909a031744990a10b01320520910e003e108) (b4N b4Z
 (b4U 0x15919511549105484c48cc02295d90c08695604a43222283425208a0c20e003e029) b4Z))))
 (b4U 0x602b0e4c8caeca8662a6cae6c4882440150eca8604218f22543b2a1900863c84ead520286437f20453ab0a0190a2c0914eac2860428b01542b3882190aba1150ace4208627e82542b390a0189fa0530eca68420372244c3b2a19080d588930eca86240356214c3b2a18810c788312eca8642036e1444bb2a19080da84912eca8624036a11543b2a190807048950eca862401c1214d3b2a190808a30934eca86240228c1490642a20a80e003e266) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1d18d0d94c5095589048c95040229d94c050aa95089876543210a8c94225d95048c29ca489876543210a2c4c225d95048c263128c4924220b01504610a10e003e0a9) b4Z)
 (b4U 0x4c26ea08ce262ea88a6e86a244c112cea628411862144b3a98a0146188312eca62840eea1144bb298a013ba84350eca28640fdd21543b28a1813f748334eca68241134c14d3b29a08144d30381288488650a40a20e003e108) b4Z)
 (b4U 0x106aea8c0a82682e26ce6c248644a150eca84026af2824c33aa0109abc61130eca82640c74c24d3b2a099030230350cea86240c74a44533aa189030228388644450520910910e003e0c8) (b4N (b4N b4Z
 (b4U 0xc0a864ace2ca4ca248a62468152cae842615cf044c32b9209857591112cae642815f640d44844c0542242460640940e003e06a) b4Z)
 (b4U 0x6045274554746152641312332008a76532041917812299d48500e5460298765431209e110a61d94d004a77c419110c190a90490608a20e003e089) b4Z))
 (b4U 0x1c114c114d811491c98d1c4d84884d4269d58c85010ee109a7563124043382261d588c50113c88986571324046520661d950c840a42509876534210250922259d490c4130a3089675324104b88a2259d4d08412ca24986753241040c4a2a2422602a08c80e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x12300ab9089ab9b0a1b1a91204c3b2a190856b30514cea682415b4a1622a0922228301520910940e003e04a) b4Z)
 (b4U 0x653051045614621326124234350986754321090094261d94d08423f988a4524224301504890a20e003e049) b4Z)
 (b4U 0x33a1aa30ab1942392a0a89119a004c3b291a083dab2130eca84620f66c42cd3c018a13d8b0134ace06482dee88452b3899203cfa1112cae62480b4e4844b2b899202de91130cae64280e2240c4bb2921883d752112eca46820ea0c844bb2921883b231191211301450508920e003e168) (b4N b4Z
 (b4U 0x14d198d558d590d504490848c02a55d804d0a8ee049867532140a488c2619d448d0292a24b2108580a82490510910e003e069) b4Z)))
 (b4U 0x471063502536725362156215434098576342102bea42615d90c840b02849857643210340a0a615d9084c0c4a50985671324032c90a615d8d0840e5190985764321038a62314544902c04910e003e0e7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x503206416445626454321152309867521430ab291225d9448d02ac982c1144242442642a40a40e003e049) b4Z)
 (b4U 0xc06a80a608a468e2ecc86244862a114ace248611728844abb2091841a8a130ace642810ea20c4b3a992083f946130eca86420d00c84c3b2a19083dc305a2211301488520920e003e0c8) b4Z)
 (b4U 0xc486ec82ac870a46a82c2a64480130eca46820e0ec84c3b2a1188384b10b34d002648df2c04d2b381892375a2134ace08246dde8444bab209182b492112eac28460b06444c3ab190a034b90512eca28640d214844bb28a19036650512eca46820c5cc844bb28a19032e31191210b01450508920e003e188) (b4N (b4N b4Z
 (b4U 0x104d5059154d1848d148c80300d2290914182282460604a40e003e00b) b4Z)
 (b4U 0x1915848d04d4849884cd15002619d490c4289228d09522113014a0640920e003e029) b4Z))
 (b4U 0x1725406571734531675462633042120987654231052eac261d9490c414baa8978562103452ca819e25490c4148a906789542310522a219e2550c8414528489765243102988c225d9508c40a6228897654321032a88a619d490c409c8b098675423102722a320580842c04b20c203e167) (b4N (b4N (b4N b4Z
 (b4U 0xc48ca8ac42668a268642a40114cea862055ee8462292110580a48308508980e003e02a) b4Z)
 (b4U 0x1585941519d04d90d84c8d0894261d95048c263284987654231093a54261d9508c4254148a4924220b014848a0c10e003e069) b4Z)
 (b4U 0xea60ae20ca8ec28c446c8284466a112cea648210362154b3a92180c1149114eca86403050c0c53b29a100baa25188688488604a40a20e003e088) (b4N b4Z
 (b4U 0x11949958c514c89448cd1040261d9490c4287288ca161211301448508940e003e029) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRLLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x656573456452134261232134008a76540132a9780a25d95048c2a0a488976543210a9890a25d950c8424ca22a5124220b01508608a80e003e089) b4Z)
 (b4U 0x2b238ab39c32a3a1094298a1191804c3b291a00c5348912eca8462115cc844bb2a118845430512cea64821078a244b3aa11883e828512eca84620be49844bab192082d524988a844848a0c05440e003e0e8) b4Z)
 (b4U 0x3028b922b2a1b20a8a1931a099100452b39009a30ac1114ace62480c2700d433aa0811b08a0950cea82640bba80cc3b2a1180b0790330cea84620c18a244b3aa1900b0328310a18322508940c40e003e0e8) (b4N (b4N b4Z
 (b4U 0x320b1929a0891099a2aa00648b2108980a84460510940e003e00a) b4Z)
 (b4U 0x14185d8d9154455899108c4d0802295d89004e71e04a9675403219c542225d950c0867094890310a18321510940c20e003e069) b4Z))
 (b4U 0x180c9d140d5d95d90e1951a044850c8261d950c8412ae249587a421034a9882a5d950c408d660489567231402b12122559c490c0cf48198765413202910a261d950c480a5424987654321032708661d590c84128224987564312049a88a61d590c8411d1288975642310472492a1301510940c80e003e187) (b4N (b4N (b4N b4Z
 (b4U 0x22ab1a8a32321a891a1189004533aa1809567a1130eca864215914162492110580a48308540910e003e04a) b4Z)
 (b4U 0xca26c8a604ca4c86aca8608424620cf12a46280f91123b4c2918a03e4249a02a0421610940c80e203e048) b4Z)
 (b4U 0x6ca8c82a4cc426a8e826246a480150eac84026f2b02543ab21081bcac0512eac24860baa4244bab091a02ea90512cea46280f191244b3a91a083c644530cea46280c28924c33a91a0830a24552210b01510940c80e003e108) (b4N b4Z
 (b4U 0x454573657351625241232143009876543210a32a0a61d950c8427aa44c5124220b01308508980e003e049) b4Z)))
 (b4U 0x1cd519914185149c61589dd44488cd0261d9490c40db590987654321036b611669e040d08da580a8567103422b9442a159c40d08cdd0498657312401f72426195c850c07ec8489756321402cf206259d4d0840d9a9089765432102f664225d94d0840ba18889765432102fc61261d9490c40d493098765423103444a324422602890a10e003e1c7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x11595205c49058d588c4d488d00261d950c842a59829876543201a88606a19d508c42a5942a867542301a8850661d950c8424f122c4341244450610a41220e003e0a9) b4Z)
 (b4U 0x338a29b0b20ba932b9a22902a190844b3a9a08146b84512cea682411ae10cc33a9a1083d129112eca82640df0a144bb2a098137c283902c03045208a0980e403e0a8) b4Z)
 (b4U 0xc6e8a8486aea886a2c4e2426a40130eca86420dce912bb450099236ea4150cae86402b0a814c3ab2091832184530eac82460c3210c4bab1a10834a25152eac84620c74924d3ab21098316245212243415048c0c80e003e108) (b4N (b4N b4Z
 (b4U 0xac8ca8c2846648c468226a40130eca864215fe14543b29a09058229114cea82047610a0e01a0920a28322510910c80e003e06a) b4Z)
 (b4U 0x1944c9594985d850d55008c508c1da6150c84285190d0150210b014e0490610a803e029) b4Z))
 (b4U 0x30571665744652152136743742123009a5761230426b80a61d950c840dc542576a902143523502a1d5850c089bd02987654213052110a25d950c80544c419875632410334a1261d5908c40a92828a67543210232522299d4c9040bb1448a6754213022c50a44424642940c80e003e167) (b4N (b4N (b4N b4Z
 (b4U 0xe0a0c8c642caa6c82a662448150cea684215e121604a45222283015208a0a20e003e02a) b4Z)
 (b4U 0x6740140541265616251322533409867543210970922619d50c8425ba42a45222283015088c0a20e003e049) b4Z)
 (b4U 0xac84ca82ea46a86c228c2664840114ace04682faf084d2bb099203fdc0912aec62480fa62844abb091a03f388912ace62480fda20cc3b2a190830b52130eca86420d59424c33aa11883fc46162211301490508920e003e108) (b4N b4Z
 (b4U 0x15958c8d9085150884d04d402259d48c50283290c9161210b01444508940e003e029) b4Z))))
 (b4U 0x8ecea6484ce82a6ecb0a626c42e06428130cea684203bd245433aa11880ee48950cea842603b9215433aa10818ee48312eca846203b4c244bb2a10980ed30512eca842063b4c0c4b3a9a1080eb29112cea846203a8a244b3aa10980ea28512cea842063a8a0f20911141480e003e166) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x504663461472526543241125309876534210a2b0a261d950c40aa92418976534210ab452225d950c482ac142c0540642450648a20c80e003e089) b4Z)
 (b4U 0xea40c6a8a8e28cecee8a62684264112cea8026512b0444b3aa0819449c0530eca84621021444c3b2a19083ef50930eca864210f14144bb2a09902b545112eca86420b29114c3b2a118842131149248441602940a10e003e108) b4Z)
 (b4U 0x13aa0aa33aa2b3b1ab20899921004c33a9a108353c88ead5082406d4b204d2b3899202c3c0912aec26480b622444abb092182ac88912ace62480af220cc3b29a10830b4a130eca68420c7d224c33a9920835146164211301510508920e003e128) (b4N (b4N b4Z
 (b4U 0x1b32b88b22899320a2912198054bb2a189058229130eca864215ac94622a0922228301520910c10e003e04a) b4Z)
 (b4U 0x7466045145716316351323225408a67540123959812299d50084e4660298765432109aea2261d950c8427328289765412309f492225d950c4827da44a5124220b01460610a10e003e0c9) b4Z))
 (b4U 0x1754264563451726135723413008a7654302147f81229d950c8051fe02a8576432014fe912a15d90c0853fa429857643102502906619d508c409e144986754213027850ac0c48860ca1480e003e0e7) (b4N (b4N (b4N b4Z
 (b4U 0x28121b32bb28ab918a128a118543b29a10857348512eca682055c4a0e01a45212243045108c0c80e003e04a) b4Z)
 (b4U 0x159d1915cd450c54558490cc8802a19d5084c246a42897653421090e6122559c904c243122e0320a28428520890a40e003e069) b4Z)
 (b4U 0x2ba282b1a2b1212b3238990a09184c32ba19083d684950eac86204e5540cc3ab210983c830512cae68024e04944c32ba10983aa24580a80c888a0d11180e003e0a8) (b4N b4Z
 (b4U 0x34675546724627415122134300a865732140a2b8126195c84d025bc848965712340a2d20661d950c84294184a9108980a904848a0980e003e089) b4Z)))
 (b4U 0x1d80d15590c1149598c5d5c984848d026959c4c81102e02a9567102433fd422a559c84c10f9d0298765342103010a261d950c8408f422a876532410406912a1d95084c10124289765432103f852225d9508c40f894489765413203e050a42450642a20c80e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x5126562434576171560341242308796521430a1aa221e594c850285284c8160210b222823085806803e049) b4Z)
 (b4U 0xa6e8a904caa6c90c2e862464820134ace0248716e884d2b388121c5ba1130aec8642108a284c2bb1a10842289112cea62480fed1844b3a899203fb45130eca68420efcc84c3b2a19083bf311a1210b01484510910e003e108) b4Z)
 (b4U 0xc68ac8e08a4cae26cc4624a2468114aec26840e7b00d42bb20190b9da1150aec82640dfe80cc3b29920839b48930eca84206e6920c4bb29a10839929112eca64820e5ca244bb2a1081b9628321221430644a20c80e003e108) (b4N (b4N b4Z
 (b4U 0x666151541534142354232009a67531420b105131150890314180a84490608980e003e02b) b4Z)
 (b4U 0x548d18489914c490c550c026959c48d0285e01a4920a243425088c0c80e003e029) b4Z))
 (b4U 0x3a93aa3028a1b8b09221b0a1991284c33aa19082ac49130cea86420a812244bb2a19082ab30512cea68420aa8a444b3aa18902a928588a44450602a40920e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0x23ab1229b12a3089289a118054b2b98a01578c0530eac4268158641548842c0548244450610980e003e04a) b4Z)
 (b4U 0x4353476567132642512524130098765432109a0612619d50c8425f948a4522228301504911180e003e049) b4Z)
 (b4U 0x31ba9b2aa3131a29238b09120980452b389218432a2112ace6248106a284c2b3990a042288312cea468210a92844b3a91a0843148512cea46820cb4c844b3a91a083b2305a2211301448510940e003e0e8) (b4N b4Z
 (b4U 0x36564715611542365152243300a876542310a6b41225d950c8429d944987654321097c4a225d950c8423e924c4524224301508940c10e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRLL : E19B.Tree :=
  b4N b4TRRLLL (b4U 0x8e8270ecace8a66ae2c490ac4824640112eca804261cf0444bb2a1009873c0912aec826402d54444abb218900b550912aec864202cd4144bab0a1900a94a112eac8264029d2444bab218900a748912eac864202912144b3a8a19004146112eca826400d11444bb2a189003444930aec82640204c44c2bb2189008130930eac2864022ca84c3ab2099007e29130eac862401f8a2522921105808e003e226) b4TRRLLR

set_option maxRecDepth 100000 in
private def b4TRRLRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1915519cc8d18548d854890c40225d950c8429e142c4522228301520920c20e003e029) b4Z)
 (b4U 0x28328821b28a33390a399209191a84c33a9a10844b49130cea6428112121543ab1a10839045150eca26480c051144bb2990a044e30512eca84207134c0cc3b29a1083fd29112cea64280fc4a144b3a990823f028380698488888c11480e003e128) b4Z)
 (b4U 0xce4acc0a68ea68ea6ace2488642130cea62840bea22542bb218902d945112eca84260b98c1543b29a10829e25130cea84620ac0924c3ab210982a8245c0644430508908a80e003e0c8) (b4N (b4N b4Z
 (b4U 0x310aa8aa3231b0b01a1218a90680a81085812504506c06086403e00a) b4Z)
 (b4U 0x18d14499588c5151584914c8c02a559c050ca67e10a9567014329bb80a615d908c4245450895763214092d10a619d5048c26e230b1108580a84490510910e003e0a9) b4Z))
 (b4U 0x11941950cdc609451451d0c984c89802a559c4090d24508a95672130448b40a61d950c840e6b44897654230139cd09e1aa40490d223408967541032464c1225d9508c0513b02a876532410400912a1d95084c0fba42897654321040652229d94c9040f894489765413203c250a25d9504c08ea14189765432103804a229d94c9040c7924897654132025a48b10c848a0a20c80e003e207) (b4N (b4N (b4N b4Z
 (b4U 0x228b1a8b22b1a2891a291900543b28a019566c0512eca824615912852492110580a84450620a10e003e04a) b4Z)
 (b4U 0x2930b1ab20b9b200ab122a01909904c33a9218835c26130cea84620d709444bb29218836b0e112eca84620dac3444bb2a19083c50c5902c0421604a90a20c103e0a8) b4Z)
 (b4U 0x32382922a12b0b292b109899a04d2b3898123b8c0930eac68402f0944543b2a109834550550a48428642940c20e003e068) (b4N b4Z
 (b4U 0x6350570541656456741423212308967530142a0542261d9508c427da489876542310a3262261d950c8428b184c4924220b01504508980e003e089) b4Z)))
 (b4U 0x52606184373465145537752613422009a57621043267812695d88500c99e02987654302132ec9261d950c804cbb227986a1043232ac8225d58d00847eb0489756342011fac0aa1d950c840cd284a876543120334a0aa1d950c408cca8198756432102ec89261d590c480bb22298756431022e088625d590c84097124897564312025c48aa0c90850940c40e003e1e7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x5465064563172673241243321509876542103aaa90625d94d0842ae1488a76543210a7e50a25d94d084259128c4540642450608a20c80e003e089) b4Z)
 (b4U 0x2a31b21baa91a2bb10ab09109a004c3b291a083dac88eb34c426091d7204d2b389920447c0912ace264810de2444ab38921840a88930ace6428104a20cc3b291a0835550930cea48620ff1284c33a91a0843348964211301450508920e003e128) b4Z)
 (b4U 0x2a1b0b1a2b138921bb1a891229804c32b990a02c990312cea68420da5124c33a9920832525151211301510940c80e003e068) (b4N (b4N b4Z
 (b4U 0x113322a89299aa3289a1a0900543b289a0158044912cea26805614a2601a4521224308504940c08e003e04a) b4Z)
 (b4U 0x1815d0c9515490594d84850cc802299d45080e50e0289675321409db10a25d950c8066d4419090c190a884a0608a40e003e069) b4Z))
 (b4U 0x141c9d90cc91d9595054d909c50c480229d950c80526e028a7654321049b806a55d84900cd3d02a95761243034f40661d950c8413b24898675421304d890a619d50840d3624189765421302e460a25d950840cb91819876543210510522259d5084c143942896754210350e50644444860c91480e003e187) (b4N (b4N (b4N b4Z
 (b4U 0xa8468ca2a8cc48264a82640130eca826415a8a852492110580a844848a0c40e003e02a) b4Z)
 (b4U 0x45053526137665652123421340896753014296542261d9508c4255288987654231096262261d950c84258184c4924220b01484540910e003e089) b4Z)
 (b4U 0xa8a0c64ac62e4ac4ca2468628130cea82460ee1444c33aa091836050530eca86420e15124c3b2a19083d4445942c2421602508940e003e088) (b4N b4Z
 (b4U 0x105456212767313563452123408967543210a5f10a61d95084c267282896754213099e50a259d50840e6e941c0342242430648920c80e003e089) b4Z))))
 (b4U 0x3982a0b302293a28ab213b1090a19844b2b918a006248912cae468201892144b3a90a1809945112cea4628025d1244b3a91a0809744530ace64280188c24c2b39920806230530eca24860264984c3b2990a009724930eca6482025c91690a91085808e003e146) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x57434565246623561122133400a965741230ab18126195cc85029cc8198765432109e291261d950c84294242a9108980a90450610980e003e089) b4Z)
 (b4U 0x86a2ca906e46c28a46c82a44860130eca68403166824c3b29a10840a30930eca68240fccc14c33aa190840a28930cea86240fcca14c3b2a19082ac24988a48448602a21280e003e0c8) b4Z)
 (b4U 0x4c6a2a8ecea8eea6cc622864840130cea46820d13214abd410821b3cc8114ace06248b8f024d32b82109ab8c0530aec68420cca2444abb189202bc88530eca68420c15284c3b29a10831c48530cea64280d211844b3a8921834744964210b01510510910e003e148) (b4N (b4N b4Z
 (b4U 0x3232aa1228a190aa189900642b0908580a90450520980e003e00a) b4Z)
 (b4U 0x6054307556373255161242163409a567132409ed812255d8490c23f4448956731240955106619d4c90427ba30b2108980a88484520920e003e089) b4Z))
 (b4U 0x98d5d515219cd09945ccc98504c80229d950c0851d6048a7654320147580a61d590c4093cd4498756430124f35096629c410c93c540a87654302120b412a1d950c80482d0298765432104ef11261d950c4813bc4298765431024ed10661d950c840c7984987654312031e60a61d950c8408d144987654312023450a44430642a41240e003e1c7) (b4N (b4N (b4N b4Z
 (b4U 0x32aab22309aa1a89919209004c33aa0118d71a0930eca864215c0c462892110580a84484540910e003e04a) b4Z)
 (b4U 0x56645054642371364134312250986754321090890a25d94d08423f184a4522228301520890a40e003e049) b4Z)
 (b4U 0xae4c808a0e86c2aa6cca42664428130cea68420d66c82b543a1810be3b0134cae04862dbe8844b2b989202f192112cae64280ca640cc3b2992083e046130cea68420f7cc84c33aa19083dc31192211301508508920e003e108) (b4N b4Z
 (b4U 0x502546564173626344312132509876543210a4d20a619d50840e8ea41c1140622430644a40c40e003e049) b4Z)))
 (b4U 0x52606487233654652415652314312009a657132043bf80a259d5040c8f230489675423013bac0aa19d50c480f4242a8675431023ce906619d4c9040bb224986754231022c88a25d9508c40f31848a765412303c660a90c90888a20a80e003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x189d0d4d51cd90559c505488c02a59d50c4828f60898576231409b920661d5904c828644898756423109ff10a61d5904c8292441a48c0541244460620a80e003e0a9) b4Z)
 (b4U 0xbb20212b1c2030a930aa1a9092184c3b29a1083bb4a130eca86420eed243c4b2a19083c5482ed12a842611ac583b44a9209846b151a02a04216486086206203e0a8) b4Z)
 (b4U 0xa8a8ec6c8a82e46ca4a82644260114aec80264e4e8444b3aa099031351112cea86420ca5414c33aa118838949130cea82640e48c44c33aa189039130989240c50602508980e003e0c8) (b4N (b4N b4Z
 (b4U 0x118c944954d048d5048d00294490882c0544244444608a80e003e00b) b4Z)
 (b4U 0x40d5591d459c491d88d14508c2619d50c8428a4489876543102a10a0625d9508c4259942c0540642430648940c40e003e069) b4Z))
 (b4U 0x6177462567254543532521763241100a86754312053890aa19d50c4094e241897654231053661229d95048c14d1828a7654120353460790490888a20a80e003e0a7) (b4N (b4N (b4N b4Z
 (b4U 0x6ac8cac8ac682624624a480112eac428615f242542842c0548244450620980e003e02a) b4Z)
 (b4U 0x11d1895c5844dd95d04c8d5080229d94c050a67508987654321092c94225d95048c245248987654321099654225d95048c265148c4924220b01504610910e003e0a9) b4Z)
 (b4U 0x30291b2282a1b21209b9b0a1910a84d2b382091c19a1130aec6824105a2444abb18a1040888912cea2684103d2244b3a8a1903a9311a4210b01450508920e003e0a8) (b4N b4Z
 (b4U 0x6540340546576165231232153409876543210a6980a61d94d08425aa28987654312090088a619d4d048299948a4922228301520910c10e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRLRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x18cd9595d84c950958490904c0261d950c8425ba3098765342109a08a261d950c8429d950a4524224301504910c20e003e069) b4Z)
 (b4U 0x80ea08a0a884c6ec2c486462264a130eca864031762254b3aa1900c3449150eca8624104521453b2a188144730380681488648a40a80e003e088) b4Z)
 (b4U 0xc02a4ee8a8c662cca848c8624640114cae42086c9b024532b99082325c0550eca68402bce814c33aa190832488530cea86402c8e20cc3b2a190832230522218321520920a20e003e0c8) (b4N (b4N b4Z
 (b4U 0x3182a2ab30aa328a1190a118453b2a1081d81a1130eca846215f52262292110580a88308508980e003e04a) b4Z)
 (b4U 0x180d514d5194591518d0484c8802295d90408e74e04a976540312989422619d5040ca7394290314211321520920c20e003e069) b4Z))
 (b4U 0x316726543716425313542541300a95671304234d412a559c4d008d3502897654231037261225d95084c0dc982897654210337a60625d5908c40a7924897564213029e48b10c888a0d21480e003e0e7) (b4N (b4N (b4N b4Z
 (b4U 0x84aac86e4266a82ca628440130eca824615b0c452492110580a824888a0a80e003e02a) b4Z)
 (b4U 0x6ceae464ecaa884cec46284a6220134eca684211dca4543b2a1180c76283c8244450520910c10e003e048) b4Z)
 (b4U 0xa0ce286c8ca4acac8a26e4628460114aec82604d57014c3b2a19083cda44aed1420486f2690543ab21900adfa0530eac68240e92114c3ab1a100b9984330eac46820c78924c3ab21890311245212283415208a0c40e003e108) (b4N b4Z
 (b4U 0x56254046375715542143132260a876530421991422a59d4900c657d0498675403219c251225d94c050a7794290510618321508920c80e003e089) b4Z)))
 (b4U 0x1141950d01949850c59dc50848c8d4261d95084c0e0c429875632410330a1261d5908c40a8282a8756432102628a2a195d048c0852228a675432101f4522299d4c9040811448a675421301e250a29d590c84097928896574231024a48b80c88848940c80e003e147) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x141cc1198959454c99084c48d0261d94d048297c28a876504231a7aa06259d48d042ac144c2140642442644920c80e003e069) b4Z)
 (b4U 0xca60a8086ecc2ee6cc648284462a130cea8640315b014c33aa19082f445130cea86240ab9114c3b2a190843831130eca86421070c14c33aa19083ea28549248448602a11280e003e0c8) b4Z)
 (b4U 0xa6c8c820a84ec2c6ee2a2446a68150cae42860e0b044c3ab0a1182a291130cae64280b9e40cc3b291a0837f45130cea86420ce8c44c33a9a10835630554211301520910920e003e0c8) (b4N (b4N b4Z
 (b4U 0xac08e2cc6ac6a864822a864114eca86403608a0e01a0521224324510940c80e003e02a) b4Z)
 (b4U 0x45374656246265163122331500895764213097f1422559cc85024bc418967542310a188c2259d490c4277228d0908980a42320520920e003e089) b4Z))
 (b4U 0x18d51cd1c8150d961d449cd84858902695d84090cc26089a5762130424f80a61d9508c40c5542586a903421529502a1d584d00894502986754321052712225d950c84146c42897654320150d10661d94c9040c7a84a87654123025aa0a259d4c9040be9448a6754213023650a48424642940c40e003e187) (b4N (b4N (b4N b4Z
 (b4U 0xc04aa6c8c8a2a46268248640150cea284615aa80c848850c191281490620a80e003e02a) b4Z)
 (b4U 0x8d4581518c5c5995055090cc82619d50c84260602986754312097e90a25d94d04825f182a49222283015088c0a40e003e069) b4Z)
 (b4U 0xc0ae284a8a6caeca28ec46428640114aec24860ff300d4b3aa1081c03a0550eca82460fb680cc3b2a091839984530eca80462c3210cc3b298a1040128912eca82461010a154bb2a00993ff28321224328504940c80e003e108) (b4N b4Z
 (b4U 0x464652632553124213314500ca161211301450508980e003e009) b4Z))))
 (b4U 0x6053410547763276374664311223450987654321029ba2216a5c10c48a66809a7654123029782225d58904c07848898657321401f320661d950c840a52889876542310292a1261d950c840a4282897653241028e8a225d94d0840a3224986753241027a4a2a2422602940c80e003e167) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x453656326454153421234215008a67520143ab742261d95084c2a028898765431209e84c261d950c84247928c4924220b01484608a20e003e089) b4Z)
 (b4U 0x1a3392aa32b29389b29a098921004c3ab21890471c88cb34e208651c3204d3b29a0902f6c0930aec86240cde424c2bb219083b490330cae64280c96224c32b90a1832688330eca864211bd224c3b2a189046e48548980a88460640a40e003e128) b4Z)
 (b4U 0x22828931ab109b2bb0909a1aa044bb2a190835d44930cea48620d64984c33aa1188353251922c2422602a40a10e003e068) (b4N (b4N b4Z
 (b4U 0x312829a8b321b210a1a109928543b2a1809583c0930cea842076130144bb2a109856444912eca864215c11152892110580a884a0610a10e003e08a) b4Z)
 (b4U 0x180d14145518c5191844908c8d42a55d84d08281e089856732140911106619d48d0427ea28b2108980a844a0520920e003e069) b4Z))
 (b4U 0x191c14919d0c55885cc99494c4d0229d950c08520e0498576340124f2922615d90c84132a4498576431204cc90a619d50c840cb9489867543210314512c1450850c85480e003e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x6ca8c684ec2a846842a264a0130eca684035d220e04a0522218321520920c20e003e02a) b4Z)
 (b4U 0x634076051651261653125433240896754031293142261d950c8424aa88987654321092ca0a25d95084c24b948c4924220b014a0610910e003e089) b4Z)
 (b4U 0x2a2b29322921309a31098a180453ab1a100bcd25188a44450682a40c20e003e028) (b4N b4Z
 (b4U 0x41cd15c591c5951590d48488c2619d50c40a96c419875621430a30a12a1d94c104a63a818976523410a3851229d94c410a61941c1144241424644940c40e003e0a9) b4Z)))
 (b4U 0x109c18541e1918c60d459cd14c54908261d9508c4103c44987654213040f10aa1d94c904112244a87653214044890aa1d58c9040e1a24a87563214038688aa5d9490c050b184a97652403142c60aa1d949040d10181987654321043c51261d950c4810f142a87653410244450700d30910c21480e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x4aecca82a62428c28a648640130eac8642157511701909122182884a0608920e003e02a) b4Z)
 (b4U 0xc8e6ca68eac46a4a26a82448620114ace246811768844abb189204068a112aec248610e2224c2b39892041588312cea64820ff1184c3b2a190835e321a2211301484520920e003e0c8) b4Z)
 (b4U 0x2a1b2bb029093b3298b3892191a054b2b900a1baac1112eac28640b32444c3b2918a03a945130eca42680e9d124c33a992083a231151210b01520908910e003e0a8) (b4N (b4N b4Z
 (b4U 0x656345314452541631322008976530142b0e50b0450490510618321508940c40e003e02b) b4Z)
 (b4U 0x54366745264323451122154300986573214099520661d950c84286182a9108980a844a08a0980e003e049) b4Z))
 (b4U 0x1b02a0212bb13a2b339a8a1191884c33a9a1082ce84550eca86240b3d414533aa19082c628914cea86420b14a154ab39a1082a8245c0644450490890c80e003e0a8) (b4N (b4N (b4N b4Z
 (b4U 0xcea80268c2c2c86264a4684a112cea8062558a844c33aa1188572a0930eca864215f4c462292110580a84490508980e003e06a) b4Z)
 (b4U 0x256434576151477126145332200a87654213094688a61d950c8425394498756432108f849225d588c5023d122e0324221428508940c40e003e089) b4Z)
 (b4U 0x21b0340b82a133b28b9298a9119a044b3a9a090434c0930cea864210e5224c33aa189043848530eca86420aa91244bb29a10843730948a44450602a40a40e003e0a8) (b4N b4Z
 (b4U 0x6035402554612436641243123509a65721430a7b8226995c48d02a16049875641230a7524225d5850c82a2c889876534120a4092261d950c8426e244a8508580a82460610940e003e0c9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRLR : E19B.Tree :=
  b4N b4TRRLRL (b4U 0x1343ab1ba0a3b2a1b43929b2908a11804c33a92188099b2130cea84620266c44c33aa1908099b08b34d042068342c044b2b810a187aa2112cae402861ea8444b2b9082187aa0930eca86420292484c3b29a1080a491130eca648202924244b3a8a1900a352112cea8264028d4444b3aa18900a350912eca842602751844bb29209809d45112eca42860275124c33a8a1900ce32130cea82640338c44c33aa18900ce30930eca28640170a84c3b2a099005c29130eca86240170a2642842c04910e003e2c6) b4TRRLRR

set_option maxRecDepth 100000 in
private def b4TRRL : E19B.Tree :=
  b4N b4TRRLL (b4U 0x21bb28322931389c38a0923a29b091a80542b38902186fa0950ace248061be8144b3aa118807088912cea842601c2214c2b38821906d61130ace420861ad824c2b390a0186b60552cea864201b924543b2a190806c48950eca862401b121453b2a190807230914eca862401c8c1453b2a188107130334eca8642011494453b2a190803624914eca862400d891621910a40a80e003e206) b4TRRLR

set_option maxRecDepth 100000 in
private def b4TRRRLL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6561556451126542312424330098765342109828a2619d4d08429e148a4522228301504910c80e003e049) b4Z)
 (b4U 0xa6e868ecaae48a4c6a2c2442860114ace24681083044d2bb09920436c0912aec248610de224c2b39892042188330eca86420ca9444c3b2a190833950930cea64821101184c33a9218844145164211301484520920e003e108) b4Z)
 (b4U 0xc6a0a206c8a2c6ec42c8e248486a130eca86402be3014c33a9a1082f449130eca86240bc9214c3b2a19082f730530eca86420b68a44c3b2a19082d128549244450602a11180e003e0c8) (b4N (b4N b4Z
 (b4U 0x22928a2aa121091a1a9880642b1108580a90450510980e003e00a) b4Z)
 (b4U 0x7016524536715642633412342009a7651402392d81229d9490c423ee01a876543120979406259d50c04a6d4419050c191290490620a20e003e089) b4Z))
 (b4U 0x62453780150546531364136513422709865743210483891961e8050c922620a9675430212cd8122559c850c0d5488895672314024f2122559c490c0c248198765214302fd0a2619d4904c08fc2498675143202410866195d08c4121a24986574312048488a61d58d08411d188987654321046e612a1301520920980e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x408c0a8cac84ca828a646642150cae6284157d11701921112142884a0608920e003e02a) b4Z)
 (b4U 0x302a02a19a3933aba8b9b099093204d32b89a1033dc0352ace20648efe8454ab390a18340a0330cea84620ebd224c33aa188132748312eca84620e5cc244bb2a1081b0430324221424644a20a80e003e0e8) b4Z)
 (b4U 0x6ca88aca8ce8aa6862ce2462440150eac42608ef70244bab0a11838991112cea46280f011244b3a9a1083b944530cea28460c70984c33a989203a225150a10b01520920c20e003e0c8) (b4N (b4N b4Z
 (b4U 0x19558518d890c4d510c8840310d0490514181288488640a40e003e00b) b4Z)
 (b4U 0x4505436157274662432415123098675342109a6922619d50840e6aa418976534201a2a62261d95084c27c1828967534201a28522619d5084c282142c0540642450850c91480e003e0c9) b4Z)))
 (b4U 0x75643045160547641874165712322309867543210313a1196a5c810c4c4680a86572310430f8222959d0804c94e0498657413202cf24225d58490c07fc84987653241030ca1261d94c8500c2a8289765214303088a225d948c500c1a24897652341030488a619d4490c0c09309867532140254492a1421602940c40e003e1a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x14d91519cc91c58c9584d089440261d9508c42a9a508976520413a7a50625d94c508284924c4342241444604a20c80e003e069) b4Z)
 (b4U 0x3139b20abab9a11a8bb08a9912004c3b2a1188385ca130eca84620e13224abd410a01c6bc8134ace0268515308452b382091c42c0914ace08427137014c2bb219083f58a112aec62840fda224c33a91a0834852130eca26840ed5424c33a89a1036650530cea46821039284c33a89a1042b48962210b01450508920e003e1a8) b4Z)
 (b4U 0xa68c8acc824e82c682ca2446a60130cea68420d8ac82b53ca018936bb0134cae08462daa8844b2b990a02a292130cae64280b2e40c4bb2a118836546130cea86420da4c84c33aa190836830591211301510520920e003e108) (b4N (b4N b4Z
 (b4U 0x312ab20a9aa11b09a1a1108044bb2a0118d82a1112eca846215a49462492110580a824a0610a10e003e04a) b4Z)
 (b4U 0x405405463165131367156232240a87562314091a88a25d95084c24714298765432109f249225d58c85024d922e0320a28428510910c80e003e089) b4Z))
 (b4U 0x1459c9950d90dcc55cd514990c48802695d84c810d1e029a5761324034780661d950c804a7d42987654321029f5055e29900c8546540a875640321325422a1d5904c08a4d02a875641320293406619d50c48145c429867543102517106a1d950c480df282a87654310237ca06259d50c48089142896754310222450642430648920c80e003e1c7) (b4N (b4N (b4N b4Z
 (b4U 0x31a9320b1b2a1a8921a092804c3b2a09905692a130eca864215b8a152492110580a84490888c40e003e04a) b4Z)
 (b4U 0x14998d559054499c4d050c90c80225d94c90423e422a97653421090a88a69d9490c4253942e0321228290490620920e003e069) b4Z)
 (b4U 0x1a32bab122a8931b21b2091a10804532b99020be7a0930eac84620e3e484c3ab18a102fd90930eac24680bfa414c33a91a083c652130cea86420ef1424c33a992083bf50512eca84260e751844bb2909a030f44992210b01310540910e003e128) (b4N b4Z
 (b4U 0x357456247342613461234251009a56702413a5f442255d908c4265450985763214099710a259d4c49026e230d1108580a44308520910e003e089) b4Z))))
 (b4U 0x300aa43921bab2a1a9a3b2938b19891004c3b2a18108e5c4930eca86402397113ac35201908e4c4114eca8064212704453b2a081903ac0914eca826040eb014c3b2a19008e3b0930eca8604238ec12b54380a190e2b0152ace2806414e8254ab38a181053a0512eac6842036e4444bab219080d490912eac862403524144bab218810c690330cae8642034e124c32ba18900d384530cae8620431610d42b3a190803844950ace862400e111453b2a118805930914eca84260164c1450682a40940e003e2c6) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x5054502661756326531432321409867543120aaa90a29d95048c2ac9828a76541203aae606259d50c84262922c4342248444608a20a80e003e089) b4Z)
 (b4U 0x2ba9b0212ba1a3189b2121890928543b29a10844c49112eca846210fcc84c3b290a01c1930312eca4862117ca444b3a90982462283806824888a0c89420e003e0a8) b4Z)
 (b4U 0x22b1a8b9b2a1b9b8b2328921118042b549018a33cc8114ace24860cef044c2b3990a02b188330eca86420ce9284c3b2a190833948530eca64820ce1184c33a91a0833745164211301508520920e003e0e8) (b4N (b4N b4Z
 (b4U 0xc4a8ca82a6e4a6886a242640130eca8420760120e08a0320a22430644a40c40e003e02a) b4Z)
 (b4U 0x467552654253561461243123009a576013429a5842615d904c8245c5098675312409e68c2619d44c90279228b1108580a84484510910e003e089) b4Z))
 (b4U 0x475365028704572461645645123123098765423102bf9419669d0c80538e40985670142343f842a159c4108d11e0289576431203bd1426159cc9040f6c448967524130306a42259d50c480c8a8289765241304e094225d95084c137a48987652431048e4c2c4421602890a10e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x2a1333989231b8a8a191aa900701921122112844a0620a20e003e00a) b4Z)
 (b4U 0x54126654164375632132354200987654321090294261d950c8423e950a4524224301504890c20e003e049) b4Z)
 (b4U 0x2a32a3891aa13188931099aa004c33aa118835352130eca68420f69184c3b2a19083d9449922c2422602508940e003e068) (b4N b4Z
 (b4U 0x62545054364613462143132250a96754102396341261d950c8427694492110a14321508940c40e003e049) b4Z)))
 (b4U 0x194d1cd91411499558dd88604848d0225d9508c40e76227596a423103938826959c4c810d4e0289765423103794a225d9508c40dd5225796a4321035b482a559c4090ccf508a9567213042b140a25d590c840c042898756432102f308a61d590c804b9421a875632410380892a1d59084c0dfa2289765432103344a225d5908c40c7924897654132031c48a42450682a20c80e003e207) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x42753635635641543141522300a9765432109ab822615d90c4829148498576432109b320661d59048c2774489875642130a5111261d59048c274c41a44c0548242448620a80e003e0c9) b4Z)
 (b4U 0x321202a1b11932a8b1098a9a0453b2a1900c69c0550eac86420f30c4543ab2118834530549248448682a11180e003e068) b4Z)
 (b4U 0x282a2ba1b293923b0b22992089184c2b3a190838684950aec86402bd924542bb21081b0048330aec86420dbca44c2bb2109834228530ace86042e04944c2b3a109833124580a80c888a0e11180e003e0e8) (b4N (b4N b4Z
 (b4U 0x14616156653543212352409867531042b0f10b045049030c190a82488640a40e003e02b) b4Z)
 (b4U 0x195d058951cd499d04490d48c02619d4d084289e909876543210a23a09969e48c10686e809a65723401a0f8426995cc90066a602987564213094124261d588c5024448298765432109e4a4261d950c84271a82a9108580a44450610980e003e129) b4Z))
 (b4U 0x4612715371632837452642530534210987654321052c4a261d9508c414b124987654213052c48b105808a0d01480e103e067) (b4N (b4N (b4N b4Z
 (b4U 0xc6a08acacac28ca284624486114eca602855c70244bb2a091857d49112eca862415f12252892110580a82460610a10e003e06a) b4Z)
 (b4U 0x37426045626456357142533210896753214094f10aa1d5908c423d224a97652413090c88a29d5890c425d924e03212182884a0608a40e003e089) b4Z)
 (b4U 0x132029b1c3aa11a0aa2930a9a1080543b2a1900c0aa0530eca6840302981453b29a10841728514eca86403010a0cc3b2a189031624588648448510940c20e003e0a8) (b4N b4Z
 (b4U 0x360257664147655474351212309876542130a3e94225d95084c29319089765241309f062261d948410e729818976542130a5c542259d4480d296941c0340a42448860c91410e003e0c9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRRLR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x14d1955d158589908c4908cc40261d950c842a6282c5124220b014a0610a10e003e029) b4Z)
 (b4U 0x28eca8eca6e2e906446ca64a2480130eca684030fa244c3b2a188141488330eac68402f3e144c3ab2188137584352eca6482113521543b29188245448314eca48603110a44d3b28a18144328384281484648a20c80e003e108) b4Z)
 (b4U 0x48c2e8a8ea6ca842c6a826a6440112cea80426aed84543b2a190831550312cea86240c58a454b3a990a031128548644450488888c80e003e088) (b4N (b4N b4Z
 (b4U 0x3232128b2a19b20991aa0900453b2980a157fa1130eca864215e52462492110580a82308508980e003e04a) b4Z)
 (b4U 0x1d4990c150cc8550dd050d48498229d950c4826f941c43242242884a0608920e003e029) b4Z))
 (b4U 0x1cd9591c14945990a0495084d50c261d950c840a6c22987654321032d08661d5904c811fa24987564213047c88a255d90c4811f928895764123047c48b44544602940c80e003e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x1198b28923b2b18a2a291900543b2a009956ba1112eca846215a8a462492110580a824a0610910e003e04a) b4Z)
 (b4U 0x624a8a2c2caee6ca48a8608c64421882c0450680a40940e103e008) b4Z)
 (b4U 0xc82c60a4a2c6c4ec4a4268a68112cea64280d8d1244b3a9920836044530eca62480d8c944c3b29a108360245a22a2421602940c80e003e088) (b4N b4Z
 (b4U 0x1915d0114d95458d944c84c8902295d9040ca90604a976540321a3542225d94c050a7394290510618321520920c20e003e069) b4Z)))
 (b4U 0x3470146025462154266752153430985763421036ca42615d90c840daa849857643210274942615d8d0840d7190985764321034c62314544904c04910e003e0a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x705503477367616352412521340a8765342019a68a261d950c8069a181a867534210ab4522a19d508c06a7941c0349244450604a41220e003e089) b4Z)
 (b4U 0x23322ab11b0a1aa11190a98a0044bb291a0838548530cea62480f48c44c33aa1908383305a42a24216028a0980e003e068) b4Z)
 (b4U 0xce68ca6ae8c2a28c2e65028a6440130eca48620d42124c3b2a19082b984550eca84620d4112543b29a1082b944514eca68420dd8a14c3b2a18902a5245c0648448510940c20e003e0c8) (b4N (b4N b4Z
 (b4U 0xa848cca2a86ca8246a62840112eca824615f11852292110580a84490620a20e003e02a) b4Z)
 (b4U 0x534676154632611541225343009a56702431981842615d8c49023fc509856732140941106619d4c904287a30b1108980a84490508920e003e089) b4Z))
 (b4U 0x20764557464653417256436231132009a567132044f980aa595c48c113e502987654321052108a61d94d0840fe28898765432103d0a0a259d4c9040fe14489675423103d050a42448642940c80e003e0e7) (b4N (b4N (b4N b4Z
 (b4U 0xc0a88a64c482c6a2642648a0150cea284615a680c9088509191281490620a80e003e02a) b4Z)
 (b4U 0x1521994d1d588519c4c50c8d480261d950c84253144896752314094850a25d94d084242924e0324224422508940c40e003e069) b4Z)
 (b4U 0x23282932c389aba2899230992190054bb2a0811bfea0950eca84620fca80cc33aa0109bf661130eca86420fa580cd33a9a10840129150cea84602ffca0c53b29a10830625134eca62840d24924d3b2a098130224388a44450520910c10e003e128) (b4N b4Z
 (b4U 0x6573576446137242533251412009876542103a3c90661d950c8428a9889876542130a4c60a619d5048c297942c0540642448860c91480e003e089) b4Z))))
 (b4U 0x1580d1d91cc1149855cd49d584848d022959c4900c90e02a856710432241422a159c8500c8fd02987654312023d20a61d950c8048ec819867532410238912a1d950c4808da428a76534210232522259d4c90408d1448a6754213023050a28424642a20c80e003e147) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x5546764572413662532134312009867543210ab8922a19d508c42ada4298675432109ec8a229d9508c06aa981c0348a44444608a40a80e003e089) b4Z)
 (b4U 0xa826ecaacec28c4ea4e82464860112eca4860313f0244bb2a09184254a112eca8426108d2244bb2a11883f448512eca82460e251844bb2a10982eb44930eca84261048a84c3b2a091843529148a48441602a20c20e003e108) b4Z)
 (b4U 0x33a1a8b232a90b228b9b09121980543ab118a035bc0930eac84260b7a484c3ab109a02ab90930cae64280b0640c4b3aa190835e44930cea46820d58984c33aa190830b24952211301510940c10e003e0e8) (b4N (b4N b4Z
 (b4U 0xa82aec24a6c6c4824686a480114eca2480760ca2543b2a1900d7226114eca468215bc92621a0521224308504940c08e003e06a) b4Z)
 (b4U 0x119414d9d1551058d9048c48c802299d45080e44e0289675410239f6c12a19d508c4278244a9675241309d090aa5d94d004a6c241a4321228288460608a40e003e0a9) b4Z))
 (b4U 0x3562754748625562371625314132008a7654320147980a61d9508c053fd44987564230150150965ea00490d3f540a9675410322d9412a1d9508c0483d0298675423104ef11261d9504c813744298765413024d110661d950c840a198298675432102fa522a19d508c40bb14498765413202ea50a44430642a11280e003e1a7) (b4N (b4N (b4N b4Z
 (b4U 0x2e0a826cac26ca86a424648130cea684215d224604a0320a18322510940a20e003e02a) b4Z)
 (b4U 0x195c0d41451845190d848d08c942259d4900c64a5088976541320914a1261d950c48249150c4524220b01490608920e003e069) b4Z)
 (b4U 0x1a02b0292312ab0b2110a98a184c3b2a19083da261942c24226028a0a10e003e028) (b4N b4Z
 (b4U 0x56434655645736153123212400956a831024a59902a595d0c8068de048957614230955122619d50c48290242b0508580a90450510980e003e089) b4Z)))
 (b4U 0x427866075147145145346531362320987654312041d22261d95004c909c82a86754132041c912a19d5040c909a429a7654013243460a69d950048d0a9818a6754103243450a299d50408d0a941987654213027048b10d048a0c21480e003e127) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x561426654356316245342152100e41242242844a0604a10e003e009) b4Z)
 (b4U 0xceaa8a90e46c84a2c86e2642640114eca864031bb01453b2a190846ec0350eca68402bd281543b29a1082f4a0330eca68240e5cc14c3b29a08139730330cea86240c8ca14c33aa188132328322222430648a41240e003e108) b4Z)
 (b4U 0x29301b23a329b0aa9321a8a1891004d2b390982357c0530cea86402b6d81543b29a1083a450550eca68402e8d40d433aa190834a285486484484888c0c40e003e0a8) (b4N (b4N b4Z
 (b4U 0x404561436643534121322509867541032b1050b0250890314211321520920c20e003e02b) b4Z)
 (b4U 0x54326457466562758132542310a97654321091c892a59d4d0482472229a7653421091c492699d50c48247122e03212212884a0640a40e003e089) b4Z))
 (b4U 0xec8c6aa6c8e26ea28a28c2468440130eca82640aca125433a9a1082b949130eca82460accc154abb218902b0251c0644450520888a20e003e088) (b4N (b4N (b4N b4Z
 (b4U 0x28282a0b19231b390a198a128543b29a10857e50514cea864035c4a0e01a45212243044a08a0c80e003e04a) b4Z)
 (b4U 0x18141590d8d5c859d49048c84d02a1d94d080669a44a87653401297460661d950c40a69141c0349244450604a41140e003e069) b4Z)
 (b4U 0x33a03a302a389992b9329899128a04c3b2a1810c2088550eca680250d124543b2a1900c2748914eca862050c8c0cd3b2a189038125188682488604a40a80e003e0a8) (b4N b4Z
 (b4U 0x95115c59585848d184d0c94802619d50084e9ad089867540213a8941261d9508c42a098889765431209384a225d950c48250124c4524220b01508940a10e003e0a9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRRL : E19B.Tree :=
  b4N b4TRRRLL (b4U 0xa84ce86b0a8d0e684ca2e66c5026420114eca860422fb02453b2a19008bec0530eca8642030da44c3b2a18108c268930eca86402309a13c35480a190c168112aec208642a58444abb0a0190a060912aec2860428181543b2a19080bd49150cea846202f1225433aa10980bc48550cea862042ed20d43b29a1080aa45150eac8462028512543ab210980a144512eca84620228c244bb2a109808a30530eca864201b8a444b3aa118806c28912cea842601b0a1521911141480e003e2a6) b4TRRRLR

set_option maxRecDepth 100000 in
private def b4TRRRRL : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0xdd1498d55190d9584490548c026995c48d02a46109a65721430a9580a25d59048c2a0c909876543210a4894261d950c48271a42a9108580a84450608980e003e0a9) b4Z)
 (b4U 0x2ba2aa340bb0909b2a99209a11180543b2a190845348930eca862411492144bb2a1180c4730912eca84207110c0c4b3aa1180c1128912cea84206ff4a0c4bb2a1180ac3249886814888a0c21480e003e0e8) b4Z)
 (b4U 0xca6048ca0a2e2c26ec68e248684a114eca60284c06844c3b2a19082e551130eca86420ba9414c3b2a19082ba4a130eca86240ad9244c3b2a18902cb48530eca86420bf8a84c3b2a10982fd29189248441602610910e003e108) (b4N (b4N b4Z
 (b4U 0x2992a289229909221a9880644b1108980a90450508980e003e00a) b4Z)
 (b4U 0x16530641657321256425312340987652341099e912a19d4c810661a418a7652413093052225d948d0426f144c2140621424644a20c80e003e089) b4Z))
 (b4U 0x18c91948d611d8521458608dc550c802619d50c84115c24986754312045708aa1d950c84115a24a87654312045688aa1d950c840ab184a8765431202ac60a619d50c840ab14498675431202ac50a61d950c840a2924987654312028a48b80c888a0a41240e003e147) (b4N (b4N (b4N b4Z
 (b4U 0x6a8e0a8c8ca6c8e2a8446642130cea246815811170191114212290490610a10e003e02a) b4Z)
 (b4U 0x302bab9a29b91b20932328990920054ab39009a3c7a1130cea64820eb52244bb2a109832430521221430642a20a80e003e068) b4Z)
 (b4U 0x6ace4a8ca8e8a46ae6282826440114aec86402edb012cb450901a3bea4152eac82046e26824c3ab189203b084530eac82640e5a10c53ab1a10831925122228341520890c10e003e0c8) (b4N b4Z
 (b4U 0x19591914dc54551c4d850c8c8802a1d588d0425a222987652431094850a61d948d0424d922e0321228428510910c80e003e069) b4Z)))
 (b4U 0x1158d58d205948e1d9c9505c4890c0261d9490c40d3590987654231034d621669e04090cd2d808a567203413494422959c08d04d250889657312402072422595c4c90081c8898756321402d320661d94d0840d1a909876543210346a2261d94d0840d123098765432103448a261d950c840d0990987653421034262322422602508920e003e1c7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x564506151637214723123432450a876531420a6491261d948050e9ba418a76541320aa454229d94c5082ac1448a7654132099c4c229d94c508280124c5140642442604a40c40e003e0c9) b4Z)
 (b4U 0xa3aa139ab9a828b3b2a30118a19043cb28a11836b5210f2ca82460dad4443cb2a18903c550930eca846211c8584c3b292188472151902c04216445046106403e0a8) b4Z)
 (b4U 0x32282921ab190b221310989a28543b2a118837150550a44430642910c80e003e028) (b4N (b4N b4Z
 (b4U 0x1a2a3290a2a3118a9118a18052291114180a90488610a40e003e00a) b4Z)
 (b4U 0x575660157316124723124332450a87654230195890629d950c8428418289765342109ec52229d950c8426f142c4540642450608a20980e003e089) b4Z))
 (b4U 0x50247307540376354467551613214208a567013424494422959c40d091250898576431204cf142615d8d048133c4898765341204d294261d950c48134a4898765342103d28c261d950c840f4a2898765432103fa88a619d4c8500e1190986752314038462342421602508920e003e167) (b4N (b4N (b4N b4Z
 (b4U 0x4ae8c2ac2a6ac48ac626448130eca684215de244d3b29a10856b29130eca82407598a0e01a0920a18322510910c80e003e06a) b4Z)
 (b4U 0x15950d1d9459d05545850c88c802a15d9084c25a242987654321090a61225d94904c24d982e0322228422520890a40e003e069) b4Z)
 (b4U 0x32a02a1aa2b393318a909891a04d2b3898123d4c0930eca86402f09144c3b2a11883cd44948a44450682a40c20e003e068) (b4N b4Z
 (b4U 0x11898d559190561c4c854c90c80225d94c904253422a87654321094c88a69d9490c4253122e0321228290490620a20e003e069) b4Z))))
 (b4U 0x426eca20a50c6ca8f06e9048eca80642130eca80642392144c3b2a18108e484930eca86402392113c4b2a10818e8650f12ca824063a1923c4b2a08118e864552eca86420399904c3b2a19080e161130eca84620385824c3b2a10980e160530eca8420634580cbb42a19080554512ed0a84620155124bb42a1098055444f30ca86420154943cc32a1188055248f30ca8426015491680a80940c80e103e226) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x6045305353155362761242163409865732140aad20661d950c84293a42a8908980a90450620980e003e049) b4Z)
 (b4U 0x32233a8ab1a88b9311a289191a0044bb2a1908455c0530eca684210e1244c3b2a189040648530eca68420b79144c3b2a18902ab44512eca86420fcca444bb2a18903e928549244450602a10c80e003e0e8) b4Z)
 (b4U 0xa4e08a830c6e2caa4c6a82684640150eca28064afa82543b292180aa0a0530eca68402b6181453b291a0831e30914eca86420c44c1453b2a1900b0630314cea86240d28a14533aa188134928388648448510910980e003e108) (b4N (b4N b4Z
 (b4U 0x1302a318a311b229a09099284c3b2a118857850930eca862055ed40e08a0320a22430644940c40e003e04a) b4Z)
 (b4U 0x191cd4108951dd918448c4914c2a595d0480e7c60289756214309e921225d5848d0247c8298765432109e461261d950c84274982a9108580a904888a0980e003e0a9) b4Z))
 (b4U 0x140c9c19c601510d5855d19c4508cc8261d94d0840dae50987654321036b921d66990c4093ee40a85670234142b842a159c80d050ae0889576312403a1142255d84c900e844889576321403af106259d4d08409a2908967543210268a2225d94d08413da5089765432104f692261d9490c412493098765423104924a2c2422602890a10e003e1c7) (b4N (b4N (b4N b4Z
 (b4U 0x2ac6ea2e2a84ca6ac828446112eca824075bca0e01a1120a18322510910c80e003e02a) b4Z)
 (b4U 0x995814d15cc595d9050c850c8261d950c842401849867543210908522619d50c84240944a4522228301520909120e003e069) b4Z)
 (b4U 0xc88c4eaa6ac26a448a2466820130cea84620d65444c3b2a19083e2449942c2422602508940e003e048) (b4N b4Z
 (b4U 0x1499159d0d1544c95850c4c8802295d904c0a93e02a87653240190540a61d9508c427414290914214321520910c40e003e069) b4Z)))
 (b4U 0x52604673283654652715254314312009a657210433e98126995c8500cfa60298765430213f4c1261d950c804fd302a8675432103f8912a19d50c480fe242a8675431023f6906619d4d08408ca24986753412023288a29d94d0841001848a7653412040060a90c888a0a40a40e003e167) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x10dd498d499505d90c50548c802a5d950c80669e0298576432109fb20a615d90c84290c8198756243109e310a61d5890c4279441a48c0544244460640a40e003e0a9) b4Z)
 (b4U 0xc8aa8a8f06428cac46ca6242460152cea80426e4a844c3b2a118832c30930cea68240e90a44c33a990a03b028520a22430642a21280e003e088) b4Z)
 (b4U 0xacae48a8e6c2a826e2e4c2846640130eca68420d41224c3b29a09034f48530eac86420e39124c3ab2189034644512eca68420e38a244bb29a09034628512eac86420d409244bab2189034f245c0642448860a20c80e003e108) (b4N (b4N b4Z
 (b4U 0x1519145d550848d504cc80292490882c0542248444620a10e003e00b) b4Z)
 (b4U 0x236163475362546543045211320d0150210b024906c06086403e009) b4Z))
 (b4U 0x1490d1989d50c5d4dd9558c4804c850261d9508c414e984987654321053460a61d950c8054d181a86754321053a522a19d508c414d142a867542301534507904888a0a41220e003e0c7) (b4N (b4N (b4N b4Z
 (b4U 0x29ba2b31921a8b09189222804c3ab109a057590930cae264815a640d48844c0548244450608980e003e04a) b4Z)
 (b4U 0x457016054712165536163352240a86754312099f80a61d950c8425e188a49242243015088c0a10e003e049) b4Z)
 (b4U 0x3aa02a0831a3ab0931b1289191aa04c3b2980a1420a1130eca864210a52844bb2a118842849130eca8462108cc44c3b2a190842230930eca86420e289844bb2a19082e225189248441602a08a10e003e0e8) (b4N b4Z
 (b4U 0x634656515161234271252334008967540231a7b42225d9504c829ca8498765431209b64c261d9508c4257928c4524220b01490608a20e003e089) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRRRR : E19B.Tree :=
 (b4N (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x15814c15d8911c5188d04c884d42a19d50c806a8248a867542130a9e90a61d950c84269228c0948a44450602a40a20e003e069) b4Z)
 (b4U 0x86c0e208a24ce8a24ac842a6846130eca82640fe22154bb29218845e48552eca46820f111254bb289a1034344534eca24861150c1453b2a1900c4230380698488610a40a20e003e0c8) b4Z)
 (b4U 0xc6ac86a08a4c8286eec4248246a150aec80642cc2844c3b29920832848930eca64280cb12144bb29a10832129112eca64820c6ca244bb2990a032428521228422642a20c80e003e0c8) (b4N (b4N b4Z
 (b4U 0xa48ecac82ac686c86a242640130eca648215fcc24c3b2a188158030330cea842075e8a0e01a1120a22430644a41240e003e06a) b4Z)
 (b4U 0x5017366245155625344213423009a765342018fd80aa1d948d0065ed0289765423109db10a25d9508c067644192109190a84490620a80e003e089) b4Z))
 (b4U 0x736250643545776185354767142132098765341204ada2261d950c8412be8485a69231044a9a02a595c9040d10e08a96572310443781261d5904c8119490897561432049922261d58c904118c8489675214303fca22259d48c500f528489675234103b6a0a25d94850c0cf24889765231402c6912619d4490c124190986753214048e612a14216028c0940e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0x32b00ab898a33218a119a11284d3b2a099056830314cea862415a0a0e21a0922228308520910910e003e04a) b4Z)
 (b4U 0x54026064652654436132453210a9576432108f491269d58d04823d182e0321221290450520980e003e049) b4Z)
 (b4U 0x321baa930228b934322ab091a10984c3b2921883d4b20b34d020468f4ec04d2b380921bd0a2112eac82460b26484c3ab192082ca90912cea42680ed94844bb2909a03b450912eca42680ea4c844bb2891a039d31192210b01444508920e003e128) (b4N b4Z
 (b4U 0x95910115cd84d59944cd484902a195c8c50291e08986573124096b2426195c8c5025fc888965723140a3520661d950c84291190a8908980a844848c0940e003e0a9) b4Z)))
 (b4U 0x6573405105427612765417461234230a876543012397812a1d950c408e5e0289657413202d324225d58490c087484897561234021d20a25d950c480e3224897654321038c88a61d950c840c9190987653421030a61261d94d0480c298298765143202e64c261d950c4808a124987654321022848aa4421602a21280e003e1a7) (b4N (b4N (b4N (b4N b4Z
 (b4U 0x1c15014d8855189194c944490c261d94d0482974289876512340a9ea0aa1d94108c6a4281c2140642442648920c80e003e069) b4Z)
 (b4U 0x329aa29421b89b322b1aa090918054b3aa0091affa1130eca84620e98c24c3b2a109832830530cea68240c84a44c33aa11883ad28924221424642a21280e003e0a8) b4Z)
 (b4U 0x6e08c0a48ca4a2cc4a4286286112eca68420d65414c3b2a190837d261942c4422602890a20e003e048) (b4N (b4N b4Z
 (b4U 0x14914c4954d050cd4489002914888a0c0541248448640a20e003e00b) b4Z)
 (b4U 0x453656255421654631243321008957641230983142255d8850c2424448956732140935106259d508c4287a30d1108980a42320520920e003e089) b4Z))
 (b4U 0x18114150d95d0c9d4c985d4d84c8490229d950c80521e02a9567124032cb40a619d50c8413024898675324104ee912619d5048c12f242897653241030061225d95084c08f1828967534210526522259d4c904147944896754123051a50a44450848c85480e003e147) (b4N (b4N (b4N b4Z
 (b4U 0xc2a6ae28ac428ac48a626840130cea846035bca0e01a0910a18322508940c40e003e02a) b4Z)
 (b4U 0xdc595518599c8c91449090cc02a1d58d080661602987654312098290a61d950c8425e142a49242243015088c0c40e003e069) b4Z)
 (b4U 0x2302a0b213ac309b11ba899192a044b3a901a0c0da0930eca86421031284c3b2a118840b31130eca86420e309844bb2a10982e82498a248441602a10a10e003e0a8) (b4N b4Z
 (b4U 0x11598d51cd159c8494cc8550480261d950c84269a489867542103a3e90661d95084c2919829876543210a28522619d5084c297142c0540644444860c91480e003e0a9) b4Z))))
 (b4U 0x726355840614548167745571143223098765243102bf64261d950c840b058458a69103242bb602a159c40c90a9d10a8567104232ab41225d59048c07ac9098756324101ef21225d58c8500984828967524130254a42259d50c4809fa82897654213022e64225d948c5008a188896753214024061261d9490c40b193098765423102c44a324421602890a10e003e1e7) (b4N (b4N (b4N (b4N (b4N b4Z
 (b4U 0x36653564162734462542511230098765431209f108a61d9504c82a7a429876541302aae90625d950c482ad942c1140642450648a40c40e003e089) b4Z)
 (b4U 0xc8a6604aca2e64a6c44282a68112cae62480d8220cc33aa1188473289a12913014908c0c80e003e048) b4Z)
 (b4U 0x21b3a2b9a9330a0ab38a1099292004c33a9920834f48930aec84620a85124c2b3990a02ce44512eca84260b10c144bab1a1082d925112aec84620af49244ab3a10982ad245c0642442860a20a80e003e0e8) (b4N (b4N b4Z
 (b4U 0x302032b1ba0a31928a1989128543b2a1018d6744330eca86403610a0e02a4922228308520910c10e003e04a) b4Z)
 (b4U 0x7164756354161426345432132008967534210a0912261d948d04280284897652341096c512299d5080c64a141c0344241424644940c40e003e089) b4Z))
 (b4U 0x56274355463723621477365124310098765432104a752261d950c4812ad44576a90421350b502a5d950c80504d08a9765430214234122559c8c50122c8489567124304912062595c850c0fa44889657231403eb1122595c490c0fc4418976543210508522259d508c4141944896754312050450a25d94d08411d128897564231046e49311301510940c80e003e1e7) (b4N (b4N (b4N b4Z
 (b4U 0x232a8b308b131a0a99922100453b29a09056da0912cea864215d4a262292112180a844a0608940e003e04a) b4Z)
 (b4U 0x95545d18498d591944d0d08802a1d95004ca51508987654231093262261d950c8424b184897654231094252225d950c84250144c4924220b01504940910e003e0a9) b4Z)
 (b4U 0x2a28b3901a328a2b9a12899219304d2bb092183d7c0330eca86240dc9a24c3b2a1908373682f2d5040268f6da044bb288211aea61130cea68042b21824c3b291a082a660350eca64820eb122543b2a1900ba548352eca84620c18a2543b2a188130328348a424485048c0c80e003e168) (b4N b4Z
 (b4U 0xc558d5918c18d551510084884c1da614904c2960a8d0150210b304906086206203e029) b4Z)))
 (b4U 0x189c5411ce015191618d1c5584d08c822595cc050906e08896573104241980a61d5908c40ee288987564321039ea1261d590c840fca82987564321026094261d590c4807aa4898756421301f290a61d590c8411923098756431204628a261d59048c1182249875642310458622a2490842c04910e003e187) (b4N (b4N (b4N (b4N b4Z
 (b4U 0xc8a8ca642ca68c2a6684240112cea86421578a162292112180a844a0620920e003e02a) b4Z)
 (b4U 0xce8206c8a46e28e0a628a4a628c412d0ea28460d7d484c3b2992084750e1902c0421650504610a403e048) b4Z)
 (b4U 0xc6ae802808a4e2ce4aca2244a668152cae20864e07084c3ab189202d292112cae64280e2a40cc3b2992083b346130eca46820ec9144c33a9a1083ab32152211301508908920e003e0c8) (b4N (b4N b4Z
 (b4U 0x535661265654245131342008967534021b1050700d0490512218322508940c40e003e02b) b4Z)
 (b4U 0x158d15d50509894d14488d04c026195c904c241488896571234099920661d950c8427e188a8908980a824a08a0980e003e069) b4Z))
 (b4U 0xa4ac8c0a862ae2cae42626c4648130cea86420b76215433a9a1082d944552eca46820b18c2453b29a1082b330552cea46820b5c9254ab3a19082b0245c0644430520910a40e003e0c8) (b4N (b4N (b4N b4Z
 (b4U 0x2310b2a1b12a32a1828920990640b01085922822903045407003e00a) b4Z)
 (b4U 0x1955d89145d8d59d144c8d04802299d50048e6ad089876543210988a2261d950c84265a82987654321092492261d950c84258242c4924220b01308540910e003e0a9) b4Z)
 (b4U 0xc048aac608a6ace2ec8ac2648624134ace024870fe884c2bb2190843b8a112aec648210f22244b3a909a042c4a112cea426810bd2244b3a909a0330321a2210b01444508920e003e0c8) (b4N b4Z
 (b4U 0x621574651536542361343242008a76540132a6582229d95004caa26028976541230a8a92225d950c842a3242897654123092a8a225d950c8424b222a4924220b01508608a80e003e0c9) b4Z)))))

set_option maxRecDepth 100000 in
private def b4TRRRR : E19B.Tree :=
  b4N b4TRRRRL (b4U 0xa0e42cc6e8468eca2a6ec84a2c886240114eca8604224302453b2a1900890c0530cae862402c6924c32ba19080b1a44b2f140286436690543b28a019051a0950eca28604146814c32ba11880d884930cae84260362114c32ba18810cf84330eac864202d9424c3ab218900b650530eac8462034cc24c3ab210980d330512cae684201149444b2ba118804424912cae84260110914888a0d05180e003e226) b4TRRRRR

set_option maxRecDepth 100000 in
private def b4TRRR : E19B.Tree :=
  b4N b4TRRRL (b4U 0x29302329c13c8b2198ab8ab29a10a190054ab389021887a0952ace2480621e814c3b2a190809a69130eca86042261a24c3b2a1900898684f0d5202864255a044abb0821908b61112aec280641fd8244abb0a18107f60530cea68420235245433aa118808348950cea8426020d2144bb2a118809c30912eca84260270c144bb2a108189b30312cea684201b8a444b3aa118806a28912cea842601a8a144b3aa108186828312eac684201289444bab2118803b24912eac842600ec91621911141480e003e2c6) b4TRRRR

set_option maxRecDepth 100000 in
private def b4TRR : E19B.Tree :=
  b4N b4TRRL (b4U 0x39a2b381a28328a132c089bab138911a04c33a92188056b2130cea8462015ac42cd3c10821855b0112aec064821528844abb18120854a1130eca864200ce484c3b29a10803391130eca8642010640cc3ab2190805352130eac6842014d444c3ab121880524a130eac846201492444bab2190805132112eac68420144c444bab1920805030930eac4862013ca84c3ab2118804f29130eac86420138a2624884c04910e003e246) b4TRRR

set_option maxRecDepth 100000 in
private def b4TR : E19B.Tree :=
  b4N b4TRL (b4U 0x2119c8114d899c4d165d85455cd208c4c802a1d9500c8417d48a87654302105f512a1d950c80417d42597a804321059502a559c410c808508a956714032021412a559c50c0808502986754321001d122619d508c4007444986754213001d10a619d500c8417b88986754302105ee12619d50c80417b8269a7804321058e022595c410c8083088965714032020c122595c50c0808302a87654321001ca22a1d9508c4007284a87654213001ca0a29d950c8400f9888a7654231003e61229d95084c00f9828a76542103032606699d50c8400f9489a6754231003e512699d5084c00f9429a6754210303250661d950c84013928987654231004e49261d95084c013922c43241280e003e3e5) b4TRR

set_option maxRecDepth 100000 in
private def b4T : E19B.Tree :=
  b4N b4TL (b4U 0x1ca110c61d959cd2148e05949119484c80261d95084c0156909876524130055a2261d94850c01568495a6732104053a02a5d9490c4005e10a976542310017822a5d950c84005e04987564321002524261d58d0840094889875632410025212255d850c800ea90895764132003aa22255d90c4800ea84895764321002ea0a25d5850c8003a50897564132000e92225d590c48003a4489765143200468c225d9504c8011a28897654312004689225d950c8400d2229857614320022642615d904c8008988985764312002261261d9450c8006930987654132001a4a261d950c48006924a85085808e003e365) b4TR

set_option maxRecDepth 100000 in
private def b4pre : List E19Cert.Row :=
  [⟨[31],[],[(225,1,11649936536080),(226,1,11649936536065),(228,1,11649936535585),(232,1,11649936524065),(240,1,11649936278305),(353,1,11645910004240),(354,1,11645910004225),(356,1,11645910003745),(360,1,11645909992225),(368,1,11645909746465),(417,1,11645406687760),(418,1,11645406687745),(420,1,11645406687265),(424,1,11645406675745),(432,1,11645406429985),(449,1,11645359501840),(450,1,11645359501825),(452,1,11645359501345),(456,1,11645359489825),(464,1,11645359244065),(480,2,11649936536080),(609,1,11517060985360),(610,1,11517060985345),(612,1,11517060984865),(616,1,11517060973345),(624,1,11517060727585),(673,1,11516557668880),(674,1,11516557668865),(676,1,11516557668385),(680,1,11516557656865),(688,1,11516557411105),(705,1,11516510482960),(706,1,11516510482945),(708,1,11516510482465),(712,1,11516510470945),(720,1,11516510225185),(736,2,11585512026640),(801,1,11504478073360),(802,1,11504478073345),(804,1,11504478072865),(808,1,11504478061345),(816,1,11504477815585),(833,1,11504430887440),(834,1,11504430887425),(836,1,11504430886945),(840,1,11504430875425),(848,1,11504430629665),(864,2,11577458962960),(897,1,11503424254480),(898,1,11503424254465),(900,1,11503424253985),(904,1,11503424242465),(912,1,11503423996705),(928,2,11576703988240),(960,2,11576641073680),(1121,1,8424684532240),(1122,1,8424684532225),(1124,1,8424684531745),(1128,1,8424684520225),(1136,1,8424684274465),(1185,1,8424181215760),(1186,1,8424181215745),(1188,1,8424181215265),(1192,1,8424181203745),(1200,1,8424180957985),(1217,1,8424134029840),(1218,1,8424134029825),(1220,1,8424134029345),(1224,1,8424134017825),(1232,1,8424133772065),(1248,2,9523927724560),(1313,1,8412101620240),(1314,1,8412101620225),(1316,1,8412101619745),(1320,1,8412101608225),(1328,1,8412101362465),(1345,1,8412054434320),(1346,1,8412054434305),(1348,1,8412054433825),(1352,1,8412054422305),(1360,1,8412054176545),(1376,2,9515874660880),(1409,1,8411047801360),(1410,1,8411047801345),(1412,1,8411047800865),(1416,1,8411047789345),(1424,1,8411047543585),(1440,2,9515119686160),(1472,2,9515056771600),(1569,1,8154403582480),(1570,1,8154403582465),(1572,1,8154403581985),(1576,1,8154403570465),(1584,1,8154403324705),(1601,1,8154356396560),(1602,1,8154356396545),(1604,1,8154356396065),(1608,1,8154356384545),(1616,1,8154356138785),(1632,2,9322601132560),(1665,1,8153349763600),(1666,1,8153349763585),(1668,1,8153349763105),(1672,1,8153349751585),(1680,1,8153349505825),(1696,2,9321846157840),(1728,2,9321783243280),(1793,1,8133217104400),(1794,1,8133217104385),(1796,1,8133217103905),(1800,1,8133217092385),(1808,1,8133216846625),(1824,2,9305740030480),(1856,2,9305677115920),(1920,2,9304418824720)]⟩,
   ⟨[31,225],[],[(290,3,11649936536080),(292,3,11649936535840),(296,3,11649936528160),(304,3,11649936343840),(322,3,11649920807440),(324,3,11649920807200),(328,3,11649920799520),(336,3,11649920615200),(386,3,11649417490960),(388,3,11649417490720),(392,3,11649417483040),(400,3,11649417298720),(546,3,11585512026640),(548,3,11585512026400),(552,3,11585512018720),(560,3,11585511834400),(578,3,11585496298000),(580,3,11585496297760),(584,3,11585496290080),(592,3,11585496105760),(642,3,11584992981520),(644,3,11584992981280),(648,3,11584992973600),(656,3,11584992789280),(769,4,11649936536080),(770,5,11649936536080),(772,5,11649936535840),(776,5,11649936528160),(784,5,11649936343840),(1058,3,9523927724560),(1060,3,9523927724320),(1064,3,9523927716640),(1072,3,9523927532320),(1090,3,9523911995920),(1092,3,9523911995680),(1096,3,9523911988000),(1104,3,9523911803680),(1154,3,9523408679440),(1156,3,9523408679200),(1160,3,9523408671520),(1168,3,9523408487200),(1281,4,10619144385040),(1282,5,10619144385040),(1284,5,10619144384800),(1288,5,10619144377120),(1296,5,10619144192800),(1537,4,10490295366160),(1538,5,10490295366160),(1540,5,10490295365920),(1544,5,10490295358240),(1552,5,10490295173920)]⟩,
   ⟨[31,480],[],[(545,6,11649936536080),(546,6,11649936536065),(548,6,11649936535585),(552,6,11649936524065),(560,6,11649936278305),(577,6,11649920807440),(578,6,11649920807425),(580,6,11649920806945),(584,6,11649920795425),(592,6,11649920549665),(641,6,11649417490960),(642,6,11649417490945),(644,6,11649417490465),(648,6,11649417478945),(656,6,11649417233185),(769,6,11637337895440),(770,6,11637337895425),(772,6,11637337894945),(776,6,11637337883425),(784,6,11637337637665),(1057,6,10619144385040),(1058,6,10619144385025),(1060,6,10619144384545),(1064,6,10619144373025),(1072,6,10619144127265),(1089,6,10619128656400),(1090,6,10619128656385),(1092,6,10619128655905),(1096,6,10619128644385),(1104,6,10619128398625),(1153,6,10618625339920),(1154,6,10618625339905),(1156,6,10618625339425),(1160,6,10618625327905),(1168,6,10618625082145),(1281,6,10606545744400),(1282,6,10606545744385),(1284,6,10606545743905),(1288,6,10606545732385),(1296,6,10606545486625),(1537,7,11649936536080),(1538,7,11649936536065),(1540,7,11649936535585),(1544,7,11649936524065),(1552,7,11649936278305)]⟩,
   ⟨[31,225,290],[],[(578,8,11649936536080),(642,8,11649684877840),(1090,8,10619144385040),(1154,8,10618892726800),(1538,9,11649936536080)]⟩,
   ⟨[31,225,769],[],[]⟩,
   ⟨[31,225,770],[],[(1058,10,11649936536080),(1090,10,11649920807440),(1154,10,11649417490960)]⟩,
   ⟨[31,480,545],[],[(1089,11,11649936536080),(1153,11,11649684877840),(1281,11,11641631814160)]⟩,
   ⟨[31,480,1537],[],[]⟩,
   ⟨[31,225,290,578],[],[(896,2,9304418754880),(1344,1,6217075466560),(1408,0,8338287112705),(1568,1,6023849124160),(1664,0,8080620532225),(1792,3,6006689177920)]⟩,
   ⟨[31,225,290,1538],[],[(832,4,11504163430720),(896,4,11503408456000),(1344,4,8411786977600),(1408,4,8411032002880)]⟩,
   ⟨[31,225,770,1058],[],[(1344,4,7316570317120),(1408,4,7315815342400),(1600,4,7123296788800),(1664,4,7122541814080)]⟩,
   ⟨[31,480,545,1089],[],[(1664,5,8144777584900),(1792,5,8132697989380)]⟩]

set_option maxRecDepth 100000 in
private def b4start : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b4T : b4T.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
  have hb4TLLLLL : b4TLLLLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLLLR : b4TLLLLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLLL : b4TLLLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLLLL
    exact E19B.Tree.all_node_of hb4TLLLLL (by decide +kernel) hb4TLLLLR
  have hb4TLLLRL : b4TLLLRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLLRR : b4TLLLRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLLR : b4TLLLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLLLR
    exact E19B.Tree.all_node_of hb4TLLLRL (by decide +kernel) hb4TLLLRR
  have hb4TLLL : b4TLLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLLL
    exact E19B.Tree.all_node_of hb4TLLLL (by decide +kernel) hb4TLLLR
  have hb4TLLRLL : b4TLLRLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLRLR : b4TLLRLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLRL : b4TLLRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLLRL
    exact E19B.Tree.all_node_of hb4TLLRLL (by decide +kernel) hb4TLLRLR
  have hb4TLLRRL : b4TLLRRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLRRR : b4TLLRRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLLRR : b4TLLRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLLRR
    exact E19B.Tree.all_node_of hb4TLLRRL (by decide +kernel) hb4TLLRRR
  have hb4TLLR : b4TLLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLLR
    exact E19B.Tree.all_node_of hb4TLLRL (by decide +kernel) hb4TLLRR
  have hb4TLL : b4TLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLL
    exact E19B.Tree.all_node_of hb4TLLL (by decide +kernel) hb4TLLR
  have hb4TLRLLL : b4TLRLLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRLLR : b4TLRLLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRLL : b4TLRLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLRLL
    exact E19B.Tree.all_node_of hb4TLRLLL (by decide +kernel) hb4TLRLLR
  have hb4TLRLRL : b4TLRLRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRLRR : b4TLRLRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRLR : b4TLRLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLRLR
    exact E19B.Tree.all_node_of hb4TLRLRL (by decide +kernel) hb4TLRLRR
  have hb4TLRL : b4TLRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLRL
    exact E19B.Tree.all_node_of hb4TLRLL (by decide +kernel) hb4TLRLR
  have hb4TLRRLL : b4TLRRLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRRLR : b4TLRRLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRRL : b4TLRRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLRRL
    exact E19B.Tree.all_node_of hb4TLRRLL (by decide +kernel) hb4TLRRLR
  have hb4TLRRRL : b4TLRRRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRRRR : b4TLRRRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TLRRR : b4TLRRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLRRR
    exact E19B.Tree.all_node_of hb4TLRRRL (by decide +kernel) hb4TLRRRR
  have hb4TLRR : b4TLRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLRR
    exact E19B.Tree.all_node_of hb4TLRRL (by decide +kernel) hb4TLRRR
  have hb4TLR : b4TLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TLR
    exact E19B.Tree.all_node_of hb4TLRL (by decide +kernel) hb4TLRR
  have hb4TL : b4TL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TL
    exact E19B.Tree.all_node_of hb4TLL (by decide +kernel) hb4TLR
  have hb4TRLLLL : b4TRLLLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLLLR : b4TRLLLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLLL : b4TRLLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRLLL
    exact E19B.Tree.all_node_of hb4TRLLLL (by decide +kernel) hb4TRLLLR
  have hb4TRLLRL : b4TRLLRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLLRR : b4TRLLRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLLR : b4TRLLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRLLR
    exact E19B.Tree.all_node_of hb4TRLLRL (by decide +kernel) hb4TRLLRR
  have hb4TRLL : b4TRLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRLL
    exact E19B.Tree.all_node_of hb4TRLLL (by decide +kernel) hb4TRLLR
  have hb4TRLRLL : b4TRLRLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLRLR : b4TRLRLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLRL : b4TRLRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRLRL
    exact E19B.Tree.all_node_of hb4TRLRLL (by decide +kernel) hb4TRLRLR
  have hb4TRLRRL : b4TRLRRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLRRR : b4TRLRRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRLRR : b4TRLRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRLRR
    exact E19B.Tree.all_node_of hb4TRLRRL (by decide +kernel) hb4TRLRRR
  have hb4TRLR : b4TRLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRLR
    exact E19B.Tree.all_node_of hb4TRLRL (by decide +kernel) hb4TRLRR
  have hb4TRL : b4TRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRL
    exact E19B.Tree.all_node_of hb4TRLL (by decide +kernel) hb4TRLR
  have hb4TRRLLL : b4TRRLLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRLLR : b4TRRLLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRLL : b4TRRLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRRLL
    exact E19B.Tree.all_node_of hb4TRRLLL (by decide +kernel) hb4TRRLLR
  have hb4TRRLRL : b4TRRLRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRLRR : b4TRRLRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRLR : b4TRRLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRRLR
    exact E19B.Tree.all_node_of hb4TRRLRL (by decide +kernel) hb4TRRLRR
  have hb4TRRL : b4TRRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRRL
    exact E19B.Tree.all_node_of hb4TRRLL (by decide +kernel) hb4TRRLR
  have hb4TRRRLL : b4TRRRLL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRRLR : b4TRRRLR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRRL : b4TRRRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRRRL
    exact E19B.Tree.all_node_of hb4TRRRLL (by decide +kernel) hb4TRRRLR
  have hb4TRRRRL : b4TRRRRL.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRRRR : b4TRRRRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by decide +kernel
  have hb4TRRRR : b4TRRRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRRRR
    exact E19B.Tree.all_node_of hb4TRRRRL (by decide +kernel) hb4TRRRRR
  have hb4TRRR : b4TRRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRRR
    exact E19B.Tree.all_node_of hb4TRRRL (by decide +kernel) hb4TRRRR
  have hb4TRR : b4TRR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TRR
    exact E19B.Tree.all_node_of hb4TRRL (by decide +kernel) hb4TRRR
  have hb4TR : b4TR.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4TR
    exact E19B.Tree.all_node_of hb4TRL (by decide +kernel) hb4TRR
  have hb4T : b4T.all (E19C.rowD 11 5 4 2 4096 4096 b4T) = true := by
    unfold b4T
    exact E19B.Tree.all_node_of hb4TL (by decide +kernel) hb4TR
  exact hb4T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b4pre : b4pre.all (E19C.preQ 11 4 4 [4,0,12,2] b4pre b4T) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b4start : E19C.startP 11 5 b4pre b4start = true := by
  decide +kernel


private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

private theorem ne_of_point {n : ℕ} {b l l' : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (h' : l' ∩ b = {y'}) (hy : y ≠ y') : l ≠ l' := by
  rintro rfl
  exact hy (Finset.singleton_injective (h.symm.trans h'))

private theorem not_on {n : ℕ} {b l : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (hy : y' ≠ y) (hb : y' ∈ b) : y' ∉ l := by
  intro hl
  have : y' ∈ l ∩ b := Finset.mem_inter.mpr ⟨hl, hb⟩
  rw [h, Finset.mem_singleton] at this
  exact hy this

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hex hf
  classical
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 5 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have big : ∀ S : Finset (Finset (Fin 11)), S.card ≤ 4096 := E19C.card_le_big (by norm_num)
  obtain ⟨x, hx, hx2⟩ := hex
  obtain ⟨l1, h1, l2, h2, ne12⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (L.filter fun a => x ∈ a ∧ a.card = 3).card)
  obtain ⟨g, hg⟩ := Finset.card_pos.mp
    (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
  obtain ⟨hgL, dg, cg⟩ := Finset.mem_filter.mp hg
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have bg : b ≠ g := fun h => by subst h; omega
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have qg : q ≠ g := fun h => by subst h; omega
  have l1g : l1 ≠ g := fun h => by subst h; exact Finset.disjoint_left.mp dg xl1 hx
  have l2g : l2 ≠ g := fun h => by subst h; exact Finset.disjoint_left.mp dg xl2 hx
  have i1 := inter_single hlin hl1 hb bl1.symm xl1 hx
  have i2 := inter_single hlin hl2 hb bl2.symm xl2 hx
  have hD : E19C.Dset 5 2 4096 4096 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S _ => big S) (fun T _ => E19C.card_le_n (by norm_num) T)
  refine E19C.solveW (by norm_num) (by norm_num) chk_b4pre chk_b4start chk_b4T L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, g] rfl (by norm_num) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  · simp [List.nodup_cons, qb.symm, bl1, bl2, bg, ql1, ql2, qg, ne12, l1g, l2g]
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show q.card = 4
      exact cq
    | 1, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [i1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 2, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [i1, i2]; exact ⟨cl2, rfl⟩
    | 3, _ =>
      show g.card = 3 ∧ Disjoint g b
      exact ⟨cg, dg⟩
