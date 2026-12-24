import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1: a complete linear space on 11 points, a 5-point line `b`, all other lines of at most 4 points and one of them of 4 points, every point of `b` on at most two 3-point lines and one on exactly two, no 3-point line missing `b`, and at most two points of `b` on two 3-point lines, has a proper colouring of its
intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. `E19C`: class-restricted catalogs. A
class is cut out by a part closed under subfamilies, checked on every candidate (`E19C.okD`), and a
part closed under adding lines, reached by witness lines added first in a fixed role order
(`E19C.pre_chain`). Here: at most two 3-point lines through a point of `b`, none missing `b`, at most two points of `b` on two 3-point lines, checked on every candidate; witness lines: a 4-point line and two 3-point lines through one point of `b`. Each catalog row is checked by the kernel (`decide +kernel`); the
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

private abbrev b2N := E19B.Tree.node

private abbrev b2Z := E19B.Tree.leaf

private abbrev b2U := E19B.unpack 11 11

set_option maxRecDepth 100000 in
private def b2TLLLLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x40c6c8a0288caa48a62a846620f12ca86421a024143b4a9a1086cc88584282428644a20a80e103e048) b2Z)
 (b2U 0x6024076302361754754346251534210987653412091f10a61d58d048247c22a87654312091e90aa1d590c48247a229a76543120a0e60aa1d950c4827f142a8756431209fc48b02510910c21480e103e0e7) (b2N b2Z
 (b2U 0x560516605475643436413232210c1144241421608a40a40e403e009) b2Z))
 (b2U 0x159c51499a10cc189dd1514cc90448229d950c841e65028a765432017974065e194d08413acc2879563412079520a1e558d0409e4c81698753421079110aa5d950c481a8b028a756342104e248a1e9950c841420c276a584312066c28b08428510984c215003e147) (b2N (b2N b2Z
 (b2U 0x28390132838a931b232a189a2190854b3aa1810f1249152cea84063cc121543b29a0906ba45150eca64281b19114d432a1009f2230334eca86025a78944d3b2a1009ddf24380681488608a40a80e403e0e8) b2Z)
 (b2U 0xb3aa80a1b203a9b29aa19a13110843cab1a09064190382282450520888c416103e028) (b2N b2Z
 (b2U 0x1958095415cc515cc904d090c842259d50c04bb9aa2c0940a40c48610940c816103e029) b2Z)))
 (b2U 0x23392bb2a1c2312b9b128a21a88989004b2c3a1908219c052cb0e8640286700cb42ba11882189052d0ae8460286240cabb4211882178492ceb08462085a114b3ac21180a1684350cea86420861815433aa1900a186034eb0c8642085d2453b42a19082164854ed0a8640285920d088a0a11181e003e186) (b2N (b2N (b2N b2Z
 (b2U 0x33922bb300aba9aa1a1389a11908543b2a189071c60380a84490510910a80e103e028) b2Z)
 (b2U 0x328a2b0bba2828b31a2991a1909053cb2a09815be5092d4ea820656f14153b4aa09905c0488d30ea86403600c4344ba98120d74304b14ec82641648522bd432091855814541240c426208a0b08d003e0e8) (b2N b2Z
 (b2U 0x202514653524633514412308967534012ed712261d94c9043b3b04c0340a42430510988d095003e049) b2Z))
 (b2U 0x465371556306256343542143210987654321095781261d950c48255602987654320195321261d950c40a54481987653420155b091e9a150c8424e944a96754320190031284450620a21309a203e0e7) (b2N (b2N b2Z
 (b2U 0x720170265263614523441350c0548648448620b051218803e009) b2Z)
 (b2U 0x1321280b1ab3a3a2b2899a0904c3b2a1900e8dc032f0ac86421a2e144c3ab219085e6842f30ac64821734923c4ab1a1085b215140a42450610a41311c103e0a8) b2Z)))
 (b2U 0xca28ec8e8cae6a8301024a84ec462640ed30a864206c67054bb2a190094498552eca8642050e60d4b3aa118098b944f12ca862406c2413c4b2a19009af90334eca8640262e3143b4aa09901b08850ed2a846026be20cc3b2a19080c9845530ca864206b94454bb2a18901a750534d0a846206b8a24d33aa09901a728550cea8462066c74453b2a190819b1c930eca8640264471344d2a19081701910d52a846205c06254c3aa1908161185530ea8640255860bcd329a1080941512f4ca648203b4524c3b2a1908093144f2d4a684203b4344bb52992080940c912cea8462024c31604a10c852819003e366) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x383292013298a92a9a18a092183b4c29a1086f59110d2ea84207bd240bb44a9a1085cb850ed30a6482166e1254b42992086f360980a882904c2688a40c403e0a8) b2Z)
 (b2U 0x132018b2a382a33299b2a98921084bc32a1081d4f8832ecb0862054fe144bc2b190825508434f0ac8260555142434ba992085491890f4ac862054d8545342ba099054814980a824904908c0c096203e0e8) (b2N b2Z
 (b2U 0x60516465175463743435232210c0322221430620920c20e103e009) b2Z))
 (b2U 0x1815015099d51021c4d58994c4c8c84261d590c841a94c2978654321085520a5e1950c8061448189675341206d910a295d90c482163028967534201802a9261d94d0842012a2a78654312079ea0a9e1950c805dc281a856734120466889da614d0481530c267958341205d228b04504860940c416103e187) (b2N (b2N b2Z
 (b2U 0x670612356540547245523143120c03422414506208a0d08c403e009) b2Z)
 (b2U 0x23088312b022ac339b12291a18904c3b29a010e6ba0330cea8604387e20cbc329a0906694c34ed0a862059a120d3b2c218816554434d2ea6802594460cc3ab21810d2c0c381244430610a08d215003e0e8) (b2N b2Z
 (b2U 0x154213145544253032452310e41212212884a0640a40e103e009) b2Z)))
 (b2U 0x181500d915d155cd105da14dc4c884825da14d08419a4489768543210667106a15d908c4196b04987654321064c98a615d8c50817fa44a7685321405de90a9da15040c95e241a8567421304988899e254c9041350c46789542130494309a165cd04819106867598321405e018b08502848a20d095003e187) (b2N (b2N (b2N b2Z
 (b2U 0x408c402aac868cecaea628624130eca62841cce224c3ab18a106cf84914eca64821caca243d32a190873619180a84490620a11309a203e088) b2Z)
 (b2U 0x8320328813a3b2a93239929a189053c32a11886024894d0ae684036d5145342ba1180d7a4494f0ac86043814c44c3b2990826043032f0ca6480380c624bc32990825da18380682448620a08b10b003e0e8) (b2N b2Z
 (b2U 0x66724065775536354534213210c0340a44430608a41240e103e009) b2Z))
 (b2U 0x1d5950195c94da05d09a091504cc84261d9508c42794a497865413209e121261d9500c8676c81987564231075509261d9508c420a9c2987654231096e68aa5d94c85024e1829a76541023890606259d4c4902739428a765421306a848a59e14d08424f0c8a6875324108ca31261d95084c22f8c297865431206542a29e19504c81a88a4987653214078c28b015088a0c114826103e207) (b2N (b2N b2Z
 (b2U 0x70561547453645736413232210c0322228422608920c816103e009) b2Z)
 (b2U 0xac0a880aec26aca84c642468642130aec62805ac9224bb2c20190e4744930ace82407ac510c4bb2a1018dd630512eca84207a70c0c4b3a99020eac28512cae64083a989144b2b9900a6aa24380a82441860c21480e803e108) b2Z))))
 (b2U 0x28bb22a203410bb841ab231aa11199084c3b2a19080f5c0930eca862403d7014c2bb1a1008f4b0930aec680423d2c14c2bb1a0810f3b0330eac864203ca824c3ab218900f2a0530eac862043c680cbc329a1080f29092f0ca682403ca414bc329a0810f19032f0ac862403c0e24bc2b219080f038530eca682403c0d24c3b29a1080f034530eca864203bcc24c3b2a18900ef30530eca862043b8c0cc33aa19080c228930cea86240308a14c32b9a1080ed24930cae682403b4914b43aa19080ed1892d0ea862403b4614b42b9a1080c21492d0ae6824030851448860c214826103e346) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x1309811a3328a2a29a92084c3b2a19086d7c0530eca86403b5b00c53b2a190867424542248464608aa1281c103e068) b2Z)
 (b2U 0x5542532167532446351268334120108765943210a4f085e196508c42921248756941230a34489e19650084e8b9217685943210a482a215da5084c28d0a27685942013a2e285d9624d08428d0687568932410a34191d9625084c2898627658942103a2218701508909141e023003e167) (b2N b2Z
 (b2U 0x64016540573653642514332210c0320a24430610910c816103e009) b2Z))
 (b2U 0x852056743536483175475721432210987654321068930a61d950c48204c829876543102811206259d4d048202442a8756342106a8c0a259d50c806012a2a876543120798a0aa1d950c409da28198567432104f0889da614d0481438c267958341205ac28b02510850940c416103e167) (b2N (b2N b2Z
 (b2U 0xc6e80a8e62a4ce6cc24eaa244628130eca68241d1a144b3c299020f428454f0ca62805d191253b429810a74244344242441610a41211e003e088) b2Z)
 (b2U 0x8c8a280eca0ace826e6c8264a46412f0ca6824194ce0bd4b29a108652302d4f0a68241944a0b3d429a1085f918388682482890c214807003e088) (b2N b2Z
 (b2U 0x1581585d8c95509d0c904cd048261d950c843bb1a1c0340a44450610a413114403e029) b2Z)))
 (b2U 0x1c59501d9449160d84995d0d0c8c84261d590c8055ae0198765342105652225e1950c40958c81987564312053e71261d590c4814d1c19876543210556685ea158c90414b1847a86542013526605e5618c5081449447958641302502505e55a100c8554121879653421049e3221a5d4c9041300c487965421034923061e558d0841380a887956421034d228681450848c214826203e207) (b2N (b2N (b2N b2Z
 (b2U 0xa02c06ca6e08ce650eca4486284214ed0a86241bf65253c329a10870d9430f2ca86421cbe40cbc32a1900e2d84350eca86205cb580d43b2a188154d4430d4ea68025b6860c3cb29a010d6314380a84450510910c816203e108) b2Z)
 (b2U 0xc24a2c46048a2a86ca688642130eca860257a300cbc32a19085e791130eca8620579a40c533aa18095e42832f0ca684216ac644bc32a1081d9a18341221430610a41321a203e0c8) (b2N b2Z
 (b2U 0x15206156173476435453232140c0340a28428610a413118403e009) b2Z))
 (b2U 0x6053051576406344254634212310876954321098110a59e150840e66c41986574213071f08a619d5048c25bb0278965412309a4609da254c9042540c476895412308d230b04504920a852816803e0e7) (b2N (b2N b2Z
 (b2U 0x1d94145911958dc5cd10d48c4882619d4d0843ab962c2120a20c28610a852219003e029) b2Z)
 (b2U 0xa0ca2ace260a2e848ce644862684150eac86043a7580d3c329a010e9d50314eca68205824a0c53ab218815fc2430f4ca682057f060c3d2b21881609143812844908c49211818203e0c8) b2Z)))
 (b2U 0xeac460a4e2c6c8aea92c50906e826420f12ca86420802423c4b2a1890200904f12ca86420776223c4b2a18901dd884f12ac86420776123c4ab218901dd84530eac86240659a24c3ab2190819668530eca86240659924c3b2a190819664534eca864207fd824d3b2a18901ff60534eca862047f980d4bb2a190817348952eca862405cd2154bab2190817344952eac862405cd114d3b29a10817328934eca682405cca14d3ab1a10817324934eac682405cc91608a20a40c40e103e2a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x1b923382a1a28b9ac39328a1189053b429a1086ed9450d2ea68241c2a40c3cb29a100ee630382282450604a41308c803e068) b2Z)
 (b2U 0xace8e20ca80a2c68ea8c62486644130eca864215e0e0bd432a1810d80302f4d0a86421634a0b3d42a190858c183886814888a0c114806803e088) (b2N b2Z
 (b2U 0x185841d501199d0d0c90c94c5482619d50c843ac162c0522220c30620a852418403e029) b2Z))
 (b2U 0x559d008d51c861d9158c90d4c42619d50c8422c44898675431208a510a9e595084c22d2827a9654132088a609ea59508c06231817a895432108a8321e1a9504c821d0c27869541302876305e6994d08413b0a8a79564312047628b10d10908c212816403e147) (b2N (b2N b2Z
 (b2U 0x57115605674536346324423210a05212242904828a0980e203e009) b2Z)
 (b2U 0x820468c4a2ce2ac48ca428660f12ac8620550a10d4c32a188154248334eca86205508a0c3d2b21881542143822884c2644a40c406403e088) (b2N b2Z
 (b2U 0x18928312a23320aa1909860290312218304510984d115003e00a) b2Z)))
 (b2U 0x5061106740525483487263754323210987654320170f8065e1950c805c3481987654321054299261d950c84151261a8576423106109125da15084c170a4197568423106ec8926159d04c09652218a576432106a0521e56190480d94941968754231050c3125a1d50c409158c198576342106781a2615d908c4129864985764310248e18682442860c41441a203e1e7) (b2N (b2N (b2N b2Z
 (b2U 0x232883b20238b311b91ab899291a0354c2a190873f3c130eca86421a24e0cbc32a18906e03032ed0a68241b80a0d43b2a18907071c930cea86421c1c714b43aa19086f6183886824888a0c094824803e0e8) b2Z)
 (b2U 0x322981332389a93ab2a18992a1084c3ab1a090623a0384242448604a20980e103e028) (b2N b2Z
 (b2U 0x19580540c5951c5d908514cd08822a5950c807b80e1c4540644450610a412218203e029) b2Z))
 (b2U 0x5607230275601642545434131230a97654320170730a5e19508c0660c847986541320979209e619508c0667481786954132099110a619d508c0600c24896754132064d08aa5d950c84276302987654132087e30b04510520984d414403e127) (b2N (b2N b2Z
 (b2U 0x15076064554432745436213210c0340a28428610a40c20e103e009) b2Z)
 (b2U 0x3212228b4182b3ba2a13a89990904c3b29a010ec2a032f0ca682419a4d24bd2b21900eab30381244430610a093095003e068) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLLLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xa0a80c48caa68cec462864642188a844848a0c41441c103e008) b2Z)
 (b2U 0x1950c19419449d518d15c8d04c90842619d4c9041f8424a87653421091ea22a1d950c841892288a76541320a0861225d95048c27f1829a675312409f850a6159cc904287124a965731240a1a48b01508920c41220e103e107) (b2N b2Z
 (b2U 0x54672032647715543142353120c0544244441610a40d086403e009) b2Z))
 (b2U 0x14058c194119e0c995189d50d08c48429a1d4d0805d2d22a68753421074b4866195d0c481f7d0298657431027df4065d5a0d0481f642297568341027d90869a1d50c481f4282a6875431027d0a0695e18d0481c5242a578634102714906a1d58d0841f1182a8756342017c4606a15d8d0841f3142a8576342017cc506a195cd08414c122a865734201530487024888a0c21180e403e207) (b2N (b2N b2Z
 (b2U 0xc0680a8c62e4aca462c6aa24462812f0ca86241d0224543ab2098174044944242421610a41211e003e048) b2Z)
 (b2U 0x82a3ab32ba80b91a321191b1a1084c3b2a190864bc0340a44430608a412416103e028) (b2N b2Z
 (b2U 0x180985558d1d191cd54c490c842259d50c04bba2a2c0340a42448610940c816103e029) b2Z)))
 (b2U 0x752610357746051458642463413232087965342104b520aa5d94d08412cac2a9765342104b0b069e5950c8412ba82a7965432014aca0661d950c8052aa62a8975342104a890aa25d4d080529a41a7958342104a4889e9a150c8412894296a75432104a030a5a9d50c805278c17589a4312045018b045218a0c40c40a403e1a7) (b2N (b2N (b2N b2Z
 (b2U 0xc06c80ac64e8c8c64ea8a864242180a84490888c41440e103e008) b2Z)
 (b2U 0x303aa82303438a9a9229a099192084c3b2a0811dc888350eac864037598444bb29a09057129134cea6048358ca144bb2a0901d8128312cae680256b8944532b980a159624580a824884a0884c80e403e0e8) (b2N b2Z
 (b2U 0x8408d8915194d158c50c8425e1950c843b6c818965734102eca4865e1590c40ba88a1c0940a24430610a41311c403e069) b2Z))
 (b2U 0x195811d4cd4185d1d4991d48c508c84261d9508c425aa84986754132091e912619d5048c25324298657314206248926159cc4901f8222897654321096a622259d50c48247948896754213094c50a2595cd04818912889567321407e048b04504905141880e103e147) (b2N (b2N b2Z
 (b2U 0x66057540571336642145332210c0520628428620920c216103e009) b2Z)
 (b2U 0x2b0a8229aa2a31932211891884abb420109e9484330ace86241a31843cac32190867c290ecb126842178034432bca09185f20c5812814888a0b05181a403e0a8) b2Z)))
 (b2U 0x3b131a8a1ab90a332ba122918219084c33a9a1081cc49150cea846206dd225433aa10981b748512eca84620704c244bb2a10981c130512cea68420718a444b3aa11881ad28912cea842606b4a1720911141480e103e106) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2131283233992a1b2a899a0904c3b29a1085ea85112cea84621bd4a2434ba9a1086fc19144242442610a41309a203e068) b2Z)
 (b2U 0x3288a33921b832a4331a9a1299084c3b2a1900d70c0312cea864035be80c4b3aa189054c5432f4ca860255b940cb3ac2188156d442ed34a860435b060ab4bc1a100d2a14320a24424610940c816203e0e8) (b2N b2Z
 (b2U 0x10176425631658654523434210c0344242448604a41141a103e009) b2Z))
 (b2U 0x170431636564535427817925423210986574120386508661d9504c82172a4987654123085aa8661d9508c42062849786540213718a06619d50c48212a689867541320836992619d5048c20d26197685342108189225da1508c41bd24497685421036e89066159cd0841f622898567324107aa8926195d0840de922189567342107504a22595d0840d58121789563142080a2921e5590084db58a187596342108061a21d658c9041fc064875964210365e18701504911141881c203e2a7) (b2N (b2N b2Z
 (b2U 0x50571634574652524213436210c03442414484888c0c40e103e009) b2Z)
 (b2U 0xb29011abb08289b12229189a04bac3190a057f48512eac628419b0c2434ab992085331490d2ae642815e051342cba18905a80d0d0b2e826415d43233acc209185420c5812814c1860c854415003e0e8) (b2N b2Z
 (b2U 0x191020b28abb2b2118a298610a0522232304544904940d003e00a) b2Z)))
 (b2U 0x106754306276574368715543324512098765432106c190a29d590c805afe418a756432016bd88a61d950c841aee0298765432016b98065e1950c8416ec42978654320158f1065e1590c84118422a8765432105ba90aa1d950c80563a41a87564321046088a2a5950c8411e94279a654321047a30a84490620a20d086403e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x283182280aab1322a18a1119884bb42a180973a8830f2ca86241b2a1444b3aa118871e28984281484642920c80e203e068) b2Z)
 (b2U 0x208c0ca0ac2e8ace6c86446a6842150cae6804384d145342ba109861644514eca62805814c24d33a980a15c728512cae8264180c924532b99020d6e24542241430602a41220e103e0c8) (b2N b2Z
 (b2U 0x26615546657342531443120c0940a44450610a41309c403e009) b2Z))
 (b2U 0x62705446256573612743154321089756423109ed18625d95084c212c42897654320183510625d590c8060e421986574130270a886259d508c060894489675423017005062559d08c41b386498576421036c418702508920c41641a203e127) (b2N (b2N b2Z
 (b2U 0x26547547015346762145332210c0520628428608920c816103e009) b2Z)
 (b2U 0x212b42a01a2baa3122b3b899910854bb29a1086bb603822824505048c0c40e103e028) b2Z))))
 (b2U 0xe02c602ecaeca8ac4eca87092648464212cf0a8640254e314b3c2a19081538c32ed0a8624053e214bb42a188114f8832ecb084260536114bb2c2108194d8432f0ca86402525914bc32a190814964330cea84260505814c33aa108194160330eca846204e1544c3b2a118093354530eca846204cd50cbc329a1081275114d0ea84260391415343aa10818e45032ecb08642043d1452bc3210981074454af0c8420641d10c4ab3a091813d24512ace824064f490cac33a190811e1510b2ce842604505142cb3a10819141430cb2e684203c43442b4ba109809c0c50ad2e8420627030e04a11241281c403e366) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xaac20a8a886ace64c8462642130eca84207a5610cc32b98a105f544930cae62481a891144b3a990a06d128512aec84621978323cac3210986ca0c5822824828a0c41609a803e0c8) b2Z)
 (b2U 0xc02a02ea4a6cca48ce6904868624130eca864214cf10cb3c29a108540c032f0ac864214f210d32c39a10853544344244442608a40e086803e088) (b2N b2Z
 (b2U 0x64504565516643735132234120c2142222302502640b08a803e009) b2Z))
 (b2U 0x6025654360514652472431432310876954210383510659d610c8060bc21a87563240174c89219e550c842050c895876342017fe2a304510908e052816203e0a7) (b2N (b2N b2Z
 (b2U 0x418d41885195d4d4989510c4c82619d50c483a74a4c1140a28304520988940c103e029) b2Z)
 (b2U 0x3082a1ab8b3b182a0c3219a29091044bb2a11885a260912eca842615a98144bb2a190865c2c4f2d0a648218fca23cb42990a062e284f2cb0684039549434bac190a0588244ed30a6482197c623b2cc19020d600c584280c82848a852419003e128) (b2N b2Z
 (b2U 0x50246051634657463142335210c0340a44450610a40a20e203e009) b2Z)))
 (b2U 0x1d8150c0d589e19d45191590c490c48225d950c4817e50287965342105f720a1e594d08057d481798564321054f08a61d94d08412f2c2a7965432105f2a0a9e5950c8057c281a89653421047490a9e560d08417ba2286a75431205aa30b04450620620b08a403e147) (b2N (b2N (b2N b2Z
 (b2U 0xa08eaaec280e4cac6c46a4862624152eca86043c692454b3aa1018f2e48550eca6824190d14543b2990a066144534eca84063cd4d0cd432a1009f3430334eac86025770944d3b2a1009ddd243134ca84261b68613d4b2a0091ee21834f0ac842617f8513cc2b1900a60b143806814888c8c114815003e188) b2Z)
 (b2U 0xca8068caeace4308d0ae284646212f0ac864037a4e13c4b2a10985df30512eca8426173ca143cb29a1085721910f2ca846215a46243cb2a10985901850f2ac684216bc5443cab211885a114941240c50844c214826103e108) (b2N b2Z
 (b2U 0x57402667551843264143252310c0944244442610a05181a203e009) b2Z))
 (b2U 0x514450812647653478147266233120987654321097518619e5504c0a74c4187965430216af0869e194d08427328897865431029c0a0625d95084c264a688796541230996991e6195084c25da61a7685432108fc92299e1508c4240a44a8675412038c0906a1d58d048144a28a785631420734892a1d590840d40a216a7854132088e512299d50084e1a941768954321072a1a1da25508c414186476895412034fe18701508908c40d10d003e267) (b2N (b2N b2Z
 (b2U 0x141584d5914dc95c98850d0c842619d50c807adaa2c0321221428610940c816103e029) b2Z)
 (b2U 0x32a282330438b139aa298991920843cab1a0906609032f0ac6804368210cc3b2a189059e68352eca68421a9980d43b29a1085fd48350eca864216f8a0cd32b9a010e3924382282450520888c40e403e0e8) b2Z)))
 (b2U 0x3832a1a28313b9b2a413418b2a189189053b2c211808d09852b0ec86420486444ac3b218900d69050ad2e864208322142b4ba1900a028830acf2864204fa114b3ac211808d068550aec8642048584542bb218900d66054cb2e8642083121532cba1900a024834caf2864204f9115433aa11880af28934cea824602a0a14b43aa11880af1890d4ea824602a061604a20a40d086803e206) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x19312809ab2311a32a8a218904c3b2a1881715c0344244444610a41311a103e028) b2Z)
 (b2U 0x23ab328389820938a31b28929a1904c3b29a1085a83832cf0a6842169cd13d4329a0905a6302d4f0a68043694a0bb5429a010da418388682488884c214807003e0a8) (b2N b2Z
 (b2U 0x1080951804d89551854d048c261d950c483af3087698543120eb6321da615084c3a98c2c0340a42428520990d095003e069) b2Z))
 (b2U 0x40576257816704635445623413322107a9654321087f88a5da15084c23e60298765432108f78059ea1504c823d48496875314204590921e594c490153c22789654123086eca269e150c4823cb08a9765423108f0c06a19d4d04816da28a9765321405e488a69a150c841531289a785324104d449288448520910c10e103e1a7) (b2N (b2N b2Z
 (b2U 0x1c5414c591949c59d8c8d5104c82619d50c843a9962c0522220c24610a852819003e029) b2Z)
 (b2U 0xa0a8ec2ac4e8c486cea66284462112eca68205a0a20c3cb2a1890681648f12ca862419f190c4bb29a0816236030f2ca6802590d40cc3ab2188154f442f2d0a862054e0a0c4bab218095f824380a88484850940c40e203e108) (b2N b2Z
 (b2U 0x1b282930b228922a19098610a1120a20b04510988d095003e00a) b2Z)))
 (b2U 0x7605144570543547264265633223110a87654312074580a29d94d0841d0d028a765342017414061e9590c841d0c8287a5643201741205a9e150c8419e9426a7584321072c4899ea14d0841cb0c267a583421067a28a24430610a413098403e127) (b2N (b2N (b2N b2Z
 (b2U 0x6a0a84ecc68e2e68eca482a4642130eac862057da10cc3b29a1086d03892f0ca86241b44e0cc3b29a1087313492f0ca86241cc8d0cc3b2a180970c30330eca68025bb0a0cc3ab1a0096602432f0ca86025c7c60cbc2b2180963d143812844828a0c414426203e148) b2Z)
 (b2U 0x31aa832180b393b12a298921920854bb29a10863060382288444520888c40e103e028) (b2N b2Z
 (b2U 0xc8195c8591d4d199148c50c1ea1950c04bb89819a68543102ee250661d950c843a9121c1141248462604a91280c803e069) b2Z))
 (b2U 0x15148815cd99d1550590c4c904c261d950c40a78e0198765432108207062a5950c482681829a7654310297a605e9a54d0842681448a6753401297a50629d950c409f99219876543102906306844908c4c415224803e107) (b2N (b2N b2Z
 (b2U 0x1819c551d518d51cc944d0c8842619d50c807aaaa2c0322221430610910c816103e029) b2Z)
 (b2U 0xac0a2a08ce4c68a86a4c8246642130eac68403b2240d433a9a100ec048350cae684038a110cc3ab218815df30312cea68025b10a0c4b2b9a0096c624380a82448860c21480e203e0c8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLLL : E19B.Tree :=
  b2N b2TLLLLL (b2U 0x60194d1d501a1c8e5e15189c5a150c8c48261d950c8043e64498765430210f990a69d590c4083de419a756431020f589269d590c0483d62298765432100eb82261d950c84037e0498765431200df80a61d950c4083360178a65432010f3311e29950c0843ccc287965432100492221e5950c8400e484879654312003920a15e990c84037444857a6431200dd10a15e990c40832c418576a4321005109215da90c480144229a865432010f2d126a1950c0843cb42a976543210048c22a5d950c8400e304a976543120038c0a5d6990c84037244975a6431200dc90a5d6990c40832a419756a432100508925d5a90c48014222897a64321003651225e990c4800d942579a6432100363115e6990c4800d8c2a20a40d086803e425) b2TLLLLR

set_option maxRecDepth 100000 in
private def b2TLLLRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2b82b2093232b92b1b9a1a09118843cb29a100ecd88312eca6820588180c4bb29a09067a5430f2ca68025ae940cbc2b218815b6442ed30a8620573c60c3cab2180960214380a88484850940c416203e0e8) b2Z)
 (b2U 0x195d8150115d84c9594cd1c8490c842619d500c862cc41985764231077f086a1d94d048251a88a8765430218e6a06a1d590c481f7228a8756430127ae88625d94c4902819828a76541023a00606a59d4c8502811429a67541023a0250629d95084c2859229876543201a1448701508920c11280e403e187) (b2N b2Z
 (b2U 0x18544151c18c9cd9914914cc5082619d50c843a8962c0524220c28620a852418403e029) b2Z))
 (b2U 0x1c14d81450dd549199ce095d1084c8425619cc9041ee484958674130271120655da104c09ef421958674312053ad06a19d4d0841eab08a8576432017a4c069d6190c805ed24198675423107405125d61908c4148941968754231079631295e1908c41e20c1965874321079c18701510890a41121a203e187) (b2N (b2N b2Z
 (b2U 0x86f0a064048ca6ec4e8acca42862182288484604a40c40e103e008) b2Z)
 (b2U 0x3022a38b3039c1222921b109a9908543ab1a010e4460381288488504940940e103e028) (b2N b2Z
 (b2U 0x4645027673273452163354107a96543210ee2605e9a54d0843b8941c4341248448604a21280e203e049) b2Z)))
 (b2U 0x133aa21bb2b1bb2109abb3aa10899080354ac219009b7c84d52b0864206df20b54c2a19009b7c44d530a864206df10cc3b2a1908226c0530eca8640289b00cbc32992082228892f0ca8264086a214bc32a098121a8832f0ac6482088a124bc2b2099021a8452f0ac8260486a10d43b29a10822249150eca8624086921543b2a188121a48350eac6842088914543ab2189021a44550eac8620486910d08920c41421e003e246) (b2N (b2N (b2N b2Z
 (b2U 0x3b301b82a1938b3a2b2a189a912084bc32a19086bd8514f0ac84603ac9123c4b2992087223090f2ca84261c80c14bc329a09071c1910d2ea64281c5c614bc2b1a100e3c1512f0ac84603b10524bc2b2109863114580a88481888c214816103e128) b2Z)
 (b2U 0x806e0e2aca8cae84e48c62a44662130eca6842174300cbd329a0815c750320a24430608940c416103e048) (b2N b2Z
 (b2U 0x11602374562548435562343210c0344244444610a41111a103e009) b2Z))
 (b2U 0x19cc118dc894145908d0d45094c42a5d9508c425bb02a986542301952a12a5d9504c0a4b281a9765324016fc8921aa54d0842400c869a85324108da31304504944940c816103e0c7) (b2N (b2N b2Z
 (b2U 0x501406163545371554263423120a21222223085048c0d206103e009) b2Z)
 (b2U 0x220c80a4a86e90e4cca6a864642130eca860437ad32542bb209906474892ead084603a191244b3a9a010e7629112cea64083980a14b43a992085cf1892d0ea642814e0614b2c39a010e670d12cb0e648215e8324b2c3990a05640c580a82441860c41441a103e148) b2Z)))
 (b2U 0x20caca6a06f0830e4caec6884f084624130cea846026f6314c33aa11881bd8c30ed2a826407522143b4aa09811d488330cae8426052a114c32ba108194a84330cea842606f9814c33aa10819be60330eca846204e0e24c3b2a118093738530eca846204dce0bcc32992081c4308f30ca842606a0c13cc32a10819a830330eca84620680b24c3b2a11809982c530eca84620660b0bc34a9920817d288f0d2a8246059ca13c34aa090196728312aec648204789244ab3a09180d324512ace8240634c90bb44aa118815b188ed12a82460564613b44aa09019591830cb2e648203ec32432cba09180df0c50cb2e8240637c30e04a112415425003e3a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2ab388839b02a2bb1213992099a105433aa189070064352cea86025bfd80d43b2a180956f4434ed0a86241bf4b15433aa18906fc2c352d0a68421be4a0c53b2a1810dc02430d2ea68025b6460cbb429a10856c0c380a844a48a0a212219003e128) b2Z)
 (b2U 0xc2a2eca80a4aec46c8e6864642812d0ea64821593024c32ba1180d608492f0ca6208558d41433d2a0118d62484d52ea86043574c42c4bb1892055714540a40c506208a0b08c403e0c8) (b2N b2Z
 (b2U 0x40102545687563463531243210c0944244422610a052816103e009) b2Z))
 (b2U 0x94d540d908d85495104c8501e25950c086184827896534201820621a29d50840dc198179568340128004a3045108c2d09520d003e087) (b2N (b2N b2Z
 (b2U 0xc595805549c5919d0914d048c2619d50c483a94a4c1140a28304520988908c803e029) b2Z)
 (b2U 0x8ce40c6c40a2c64aa82a64862112eca802659be40c533a9892066d604ed30a84621530623b4c2a10985aa18581284422550940c816103e088) (b2N b2Z
 (b2U 0x50613665416545643243151320c0944244422610a05281e003e009) b2Z)))
 (b2U 0x18645019c9d6150e18d5d18d508c4821e59504c81ac48187695413206af10661d9504c81a52a4896754123068ca869e158d048183288a7865423105f0a1261d590c8056ba81a7586341204ee9229da1508c412b2449857643201478906a195d04c819ba249765843120646885ea158d0841a81888975643021588605da56108c419e0a4769584210351c28701504850c40b10d003e207) (b2N (b2N (b2N b2Z
 (b2U 0x6c2ca208a2ca48c8e84a64260d0f2a86241ce22444b3aa1810f3a882f30ca684219fa144b43a9920871d48980a88484610a84b10d003e088) b2Z)
 (b2U 0x30288a3c101b3b2322ab1a11a98904bb42a1908551c4330eca8640383f00cc3b2a1900d3d8434cf0a8602583520cc3b2a1809534442f2d0a6802551ca0bb4c2a180954718344244442610a40d106403e0e8) (b2N b2Z
 (b2U 0x407602471675657563154323210c0540642448860c41440e103e009) b2Z))
 (b2U 0x8c441511c8d9561a49d9d0d950c842a1d950c80661c62a8765432109871865e1950c4823844297865431028e11065e1590c481bd42297856431026f50865e1950c80661a629786543210986986a1d950c48238242a8765431028e0906a1d590c481bd222a8756431026f488661d950c4826e14298765431029b85069e1950c4826e0c2a7865431029b830661d950c481ae06298765431026b818702508920c41441a403e247) (b2N (b2N b2Z
 (b2U 0x36110620655726465542343210c0940648282490540940e403e009) b2Z)
 (b2U 0x20caace2a8e0c8e86c6a8864462412f0ac62841ada424b42ba09906b48492d0ae824618b6115342ba18906994514f2ac86241a9cc44bc3299200e9618980688448608a08b08b003e0c8) b2Z))))
 (b2U 0x2b00939a82b20a38b22913b1a1909844b3aa188113a94512cea862404ea50c3cb2a10189399050f2ca840264e640bc34aa1188138888f0d2a840624de213c34aa100993788330cae846204da124c32ba189012e84530cae862044ba10b43caa1018935284d0f2a840264d4a0acb43a1810934244b2d0e860244d090b2cc3a1810899144cb30e8602426450e10a10e11340d003e206) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x28329939b38aaa3293a18a1921084c33aa18816cd8910f2ca860439ed9244bb299200ec360930eac68205721144bb2c19208584448f2d0a8460387ca23cb42a1081def28312cae846038709244b2ba1009e3a24380681484860940c40e203e128) b2Z)
 (b2U 0x1d8c951d9d9194d90c85cc854550c8025e1950c48291c429786543102a471065e1590c48291c229785643102a47086a1d950c48291a42a876543102a46906a1d590c48291a22a875643102a4688702508920c41441e003e107) (b2N b2Z
 (b2U 0x640153720644675256521343210a2122220c22610a41221a403e009) b2Z))
 (b2U 0x5cd810589514dcd591e2549508c842a1d94d080608c62a876534210823186619d50c482064429867543102819106615d8d0481ee42298576341027b9086619d50c80608aa29867543210822a86a1d94d048206282a876534102818a06a1d590c481ee222a8756431027b888629d950c481fa1228a765431027e8486a1d94d0841318a2a8765342014c6286619d50c8413186298675432014c618702508920c41241c403e247) (b2N (b2N b2Z
 (b2U 0x1aa3439b2ba10b11a092b122898804bc32a118874d50930eac80265d25414bb42a190874d49130aec82065d25214bb2c1a0817494512ead062805d25124bb2c21098744445806814888890c1881e003e0e8) b2Z)
 (b2U 0x293032b2928a3b2320a1990983cc32a189065d910f30ca8604396e40cc33a9a10865e8912ed0a842616752144bb2990a065730584282422610a90b08d003e0a8) (b2N b2Z
 (b2U 0x610554603647467452432521310c0340a48448608a212816103e009) b2Z)))
 (b2U 0x704305614760542435358437126321098765432105a980661d950c84169c8198576412305a090a9d6190408d65a4198567413205a08929d5a10480d65a21897653241051a61225d58c8501469828a7654210347c606255d9048c16494279586403215745062559d04c8164924795684023157448688444844c21480e803e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x60ca046eac486acac842a88620f30ca86421cacc13543aa19086fc28588a824888a0c21480e103e048) b2Z)
 (b2U 0x28b23883b203391a329a2191a89044bb2a19085efa0330eca86421624d1354ba9a1085d530322221430610a413094403e068) (b2N b2Z
 (b2U 0x657160120155423634432354210c09406412884a0640940e103e009) b2Z))
 (b2U 0x505485061415467376282647132423098675314209be9125e195084c26da426a985431209c278261d950c841c69c17a965432109c06061e595084c2589646987542310932511a5e1508c061a9417a856324104e449225d95048c22d0e898765423108e838a1a9d4d04823e8c867a854213090830a1a5d5080c6200c187965431205102a1e2995048c1958a2978653421063e1a261d9508c412f864987654213048a18b10d029091418429003e267) (b2N (b2N b2Z
 (b2U 0x11650572437264526544331078a6543021e9e605a1e550c087ad141c4340a48444510940940e203e049) b2Z)
 (b2U 0xca8a0ce42c08e686aa84824664212f0ca68403a8f00cc3ab2189068e3832f0ca68421a2cd0bcc32a188169e30312eca6820587ca0c4bab1a08169b2430f2ca86205a6860c3cab2188160614340a42450850c414426203e108) b2Z)))
 (b2U 0x84aece0c30aa0c868706cee6a862442130eca846207ae4244bb2a09901e090512eca8260478240bc34aa09901d9884f0d2a8260476620c4b3a9920820384912cea826408061144b3aa098120184314cea84602675914533aa118819d64352eca864208198154bb2a1900a0660352cea826406112154b3aa098118448352aec648204351254b3aa09900b244552cea826042c910cd3b2a190815830534eca86402560c0cd3ab218900a724534eac8620429c90e08a20a40a20e803e2a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2809b0b81a8b922b2b91a312219084c3b2a1908710c0344241448608a21280e103e028) b2Z)
 (b2U 0xa08e80e2c08aaec6a886e4266424130cea8642166700c34baa189059850340a484486208a0b08c403e048) (b2N b2Z
 (b2U 0x56054057314545462146323210c0940a444414908c0c80e203e009) b2Z))
 (b2U 0x106505674064851534727236243321098765423108e988661d950c40a39e0198765342107d50a261d590c409e8c21a8765423108aa91299e150480e25241a87564231077889261d59004c970a217a965432018cc605a61d508c423594469785423018b8505ea158c9041e59248a756432015b8486814848a0c21480e203e1a7) (b2N (b2N b2Z
 (b2U 0x14546177530416653543231220c2122220c22610a852219003e009) b2Z)
 (b2U 0x1031b2102a322aa0ab28a189183cc32a188167e9032ed0a68241a06214bb429a08168088330cea8620573120bcc329a08154430381284430620a88b20c803e0a8) (b2N b2Z
 (b2U 0x1310831aa3319a8a228918601a0524214310508988d094803e00a) b2Z)))
 (b2U 0x730740524635345652671423210a8765432106faa2229d9508c05ab12479856432104b22a29e558c9041a10a479586342104f41a311508920c41221c103e0a7) (b2N (b2N (b2N b2Z
 (b2U 0x281332c2282a2409b9bb10a1990904d3b29a0907288c930cea86421bca20d433a9a0906ff48380a88488608a40d094803e068) b2Z)
 (b2U 0x829b3b221b12c11bb3a21a910884bc32a190862a9114ed0a842618992153b2c2118862644930eac84621760c24c3b2a10985d83052d0ea68421864644b43a990a06211852d0ae68241864544b42b9920862114980688444844c214816103e128) (b2N b2Z
 (b2U 0x250564601554534736143632210c0342248442608a20a80e403e009) b2Z))
 (b2U 0x11595141d905811c9cd5588cc488c4261d950c40a77601987563421074f0a25e1950c80558c2198765432106fe70661d950c842491a17a96543201a00605a61d508c423f14469785423018c0505ea158c90418212479865423015b24861a9d4d0482298c886975420318703061e5950c481da0a878a564012375c286814848a0c214826203e1c7) (b2N (b2N b2Z
 (b2U 0x19498d41849510c50d50c4825e158d0483b1e018967543102eae5061a5d50c40baa8c1a1121221430620a21321a203e069) b2Z)
 (b2U 0x2313822b00aa2a211b1a89a9910854bb2a18906c5603812884485108c0c10e103e028) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLLRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x132a011a28b3ab2130a9a11884c32ba11886a160912eac86421b30c4433aca19085ea151822814848a0b091816103e068) b2Z)
 (b2U 0x195195d0d458d1c90c9518c4c48840261d58d08428de029875634201a3780661d950c8428d4829876543201a35206619d4d08428b2429867534201a2c9065d9610c4828ca229765843102a3288684450848c41441e003e107) (b2N b2Z
 (b2U 0x50506521763542634142334210c0344242448604a21180e203e009) b2Z))
 (b2U 0x59d4c195c5d9011618d1d14d0c884821e5950c841fe48887965431207f72061da550c841fc4488769543120663106259d50c48193aa197856314207c8a1261d5908c05e3a819758631420734912615d908c0540a41a76584102364688625d5904c81d81848975641230576605da560d0841ca8a876958421034cc28701510848c20b10d003e1c7) (b2N (b2N b2Z
 (b2U 0x39b02a1ba3230ab92290b128a09184b43aa10987464852d0ea84027d0920cb3ac192087464492ceb084261d05114b42ba1009f4044340641444860c21481e003e0a8) b2Z)
 (b2U 0xac0e20caae68468f0c8a8426642130eca860437d1324bb42a11886484894ed0a6408392921542b3a1180e4d44912cea680438d0a444b3a99020e3d2852d0ea648216fc624b43a990a05ee1852caf06804376c344b2c3992085500c980682450844c41441a103e148) (b2N b2Z
 (b2U 0x680261506367547543512343210c0344241448610a40a20e103e009) b2Z)))
 (b2U 0x5407160642770635544564353213210a87653412053380aa1d94d04094c6018a7653421052f40a29d94d08054b50187a564321052b20a9da14d084133a42a675843210490889e9a150c4814a1427a6584312050048a24430610a40c20e103e127) (b2N (b2N (b2N b2Z
 (b2U 0x8c4204aa4c8c866aca62864212f0ca82605cb240cc3b2992086a084930eca826057d210d433a98a1072a28950cea80625c84a0cc3b2a18816f418382281450620a11311a803e0c8) b2Z)
 (b2U 0x3009082302bb1aba29b122a19190854bab1a1085df60380a884844a08a0c40e103e028) (b2N b2Z
 (b2U 0x656045501473576453134232210c09406444424a08a0c80e103e009) b2Z))
 (b2U 0x81181959094104d9518d04d48c4259e150480e62c418796534210984621da2550c842378c8768953241095231304504920a852816203e087) (b2N (b2N b2Z
 (b2U 0x50625380451736526143243210c21422414414888a0c816203e009) b2Z)
 (b2U 0x28b0338900a92aa292121a1988543ab21900e58c03512ac6842195d415342b9a10859b44550a44430620920c20e103e068) b2Z)))
 (b2U 0xea2848e102aaea690c2c4884ecc6642152eca864024d66154bb2a190813598330eca86402622514c3b2a19081889430f2ca842607da4143cb2a10819f69032ed0a842606be214bb42a10819af88330eca8426032e114c3b2a10818cb84352eca864206f98154bb2a19009be60330cea846207d55444b3aa11881f254512cea846027c950d4c32a19081ed51152eca8624079d4154bb2a18811e750352eca864203c51454bb2a189009f44552eca8620427d10b4d429a10815a191530ea864205546154c3aa1900955183134ca864203dc544c3b2a19080f614530eca864023d850e04a10940c816403e366) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2a3398132b21c338aba10a1929084c3b2a1900e1884330eca86241c2130d33c2a180970648330eca86025a1910cc3b2a18096eb2832f0ca68025bac60cc3b2a188160f0c381288488884c21481a203e0e8) b2Z)
 (b2U 0xca40ca66c8cab026ee64286482412ed0a864215ea20d433aa190857048380a84490510890d095003e048) (b2N b2Z
 (b2U 0x9188150559511944cd048c25e1950c807b2c81c0542218304520984d10c803e029) b2Z))
 (b2U 0x14159c518145c91d44d1a1c8c90c4c8225d9508c4224aa1a786543021890a065a1d5084c223a42987654103286a9065e158c4901a8222a87564201358888661d950c482231a4987654321088a685e6194c9042221847a86542310886605ea194c9042209448a7653124087a50a29d9500c4a199417a8564231058649229d59084c1d81228a756431025764861e55904c81cf8a48795640213516287025109051a1840d003e247) (b2N (b2N b2Z
 (b2U 0x65750712673543514342461320c03442442844a07049406203e009) b2Z)
 (b2U 0xb2a20138ab11b40ba3a9aa1091844bb2a180957e61112eca840636cd8144bb2a1018e6f2d112eca840639b8b0bcb42a1809619290f2d0a82065908a13cb42a0811e1a28312eac86205714943cc2b21081e55242ed30a820656b0613b4c2a0811d6f182ecb3086043950343b2cc20811dc40c380682488844a912819003e1a8) (b2N b2Z
 (b2U 0x3312812b0b20a29a1909860890310a18310508984d114803e00a) b2Z)))
 (b2U 0x64530675256247618543357132412087965342106e320a1e594d0805b7c8187695342106d910a259d50c805b3aa498765342106c6a8a5e158d08416fa829785634201592a065d618d084119a42a76584312063a88a25d590c84181982769583412047228b04504860c40b08c803e167) (b2N (b2N (b2N b2Z
 (b2U 0xaa0c86e0a84ec28e86ae268442612f0ca68241a0a144c3b2a1900f3a54930eca86043ce551434baa11887175090d2ea84261c5941433caa1180eec4892d0ea846214f9124b3c2a1018d97444d12ea84261cb8c13c4b29a100ddb150cf30a846216645233cc2a109853f14584282481884c20b08d003e188) b2Z)
 (b2U 0x602c08c40a4c8ae8e66caa84622412d0ae8426186a1153c32a118861c4894d0ae684216d9145342ba118857b4494f0ac86043878c44bc3299200e1d18980682448620a08b08b003e0c8) (b2N b2Z
 (b2U 0x8c08d9148550514d4904229d95084c3b4922c0542248464608aa1281c103e029) b2Z))
 (b2U 0x560735465352747143453143221089756423019ecb225e1590c84262288a7865431209a8a0aa1d94d080655a48a8765432018b6906a1d58d08060922889765423019e251261d950c842488c8987654231093a31302508921189881a103e127) (b2N (b2N b2Z
 (b2U 0x12054545637736436645231210c0342228422620a20c216103e009) b2Z)
 (b2U 0x2a823302b8921aa319320a1199084c3b29a1086bd91150cae64803ac51244bb29920869e30912eac64281764c144b3a990a06bb28512cae64821ae49244b2b990a06b624580a80c44860c21480e103e0e8) b2Z))))
 (b2U 0x338289828ba3933209ac2a1b1b92119084c3b2a1890183c4930eca8642060f114c3b2a1908182c0930eca8624060b014c3b2a1881181c0330cea86420602224c33aa189018088530cea684202de124c33a9a0900b784530cea860425fd524c33aa190097f5454f0ca864205f94253c32a189017e5054f0ca862045f540d43b29a10810244950eca6824040911453b2a190817b30914eca862405ecc1543b29a10817c18950eca682405f06154bb29a1080ae14952eca682402b851508920c412416103e2c6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x101a8bb282a0ab92b2321a09184b3c2a11886eac090d2ea68421ba644434baa1081ee89032f0ca6842162614434ba9920853a84944221308520984d10c403e0a8) b2Z)
 (b2U 0x30a0b1abb93823132a9a299211884c3b2a190854dc0330eca86241531514bd329a08154b50322221424610940c816103e068) (b2N b2Z
 (b2U 0x510564605475436243234613210c0340a44430610a40a20e203e009) b2Z))
 (b2U 0x6025064526453427573161342310987654320184918a19e5508c4211c42986574312082f08a6195d0c40a114219867542130842c0a255d8d08060092889567421306c848a1965cd084151868865974213054418b04504920a91281c103e127) (b2N (b2N b2Z
 (b2U 0x213156504251466454321308967534210ea14219e694c1087a78c490510618304510988d095003e049) b2Z)
 (b2U 0x8ec220c4a4c08ad0e66a8a64862412ed0a8604387220cbb2c21810d408434ed0a8620599920d3b2c218815c544352eca680254c4a0d3cb29a0095a618381288488610a08d207003e0c8) (b2N b2Z
 (b2U 0x50160643552534312424310c0542248444648a20a80e103e009) b2Z)))
 (b2U 0x1418d0185c149d90da0d48d51048c84261d950c4818d60298765432016338065e1950c4818c482987654321055a98a619d50c8418624298675432016109065d5a0d08418a22289675432105da50a5e194d0481250c2985763412045c18a88448848c21481a103e147) (b2N (b2N (b2N b2Z
 (b2U 0x201b0b298132a9a232a90a19084c3b2a189073391130eca86421cb240cc3b2a190868c8512cf0a86421c34644b3c2a118871d18980a82450610a41309a203e0a8) b2Z)
 (b2U 0xa02c082ceea8c6e28aac6486642412ed0a648037e3024bc329a1085838510ed4a602857dd214c3b298821587444f4d0a860255b0a433cd299020d7318540a48441620a20d086403e0c8) (b2N b2Z
 (b2U 0x716012056134525634534243210c0320a28428608920c80e103e009) b2Z))
 (b2U 0xc545914dd04999194950c090c84261d9508c427418498765432109b460aa19d50c84274148a8675423109b450b904888a0a41220e103e087) (b2N (b2N b2Z
 (b2U 0x18048984c549510cd155048c25e194d0807aec81c0541218308520984d10c803e029) b2Z)
 (b2U 0x293303aa8389aa3122318a1991084bc2b1a00958f8512f0ac6402973e10d43b2989026a848314cea68205874a4453b2988215d528552cae6824186c944d3ab19020e3924580a824505108c0c08e403e0e8) b2Z)))
 (b2U 0xc08a086caea86c0ce430a86e8a42464212cf0a8426070e214bb2c210980ec8452f0ca84602515c14c3b2a189018a60530eca84620661544c3b2a11809975452f0ca68420849445343aa109820f5054d0ea8420681940d2c3b1a1081104512d0ea862402e91143cb2992081e2308f30ca8426076cc13b44a9a1081ee190ed12a84620774623b44aa10981dc1850b2ce684208345442cb3992082111490b2ce8426082c51604a112412816103e266) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x32821b821b8b2a13b19328a9921084c3b2a11886c750930cea86421b1d244c2b3a19086bd45130cae84621af51244bb2a09906c830912eca84261930c144b3aa18906c829112cea82461930a144b2ba18906be25112ace82641af89244b2ba109862a24580a80c888890c1880e103e168) b2Z)
 (b2U 0x2ac0ac26e04a8ac4d0e6486862414f0ac862416e23153c2b218905b78c32ed0a8604358620cbb2c21810db684350eac680436cd80d432b9a0095af4430f2ac6824169050cc3b2a1810d570c381288488504940e212803e108) (b2N b2Z
 (b2U 0x1081945519c8d195cd4c490c48261d950c843ae9a1c0340a42428610a413115003e029) b2Z))
 (b2U 0x181cc1585d50c91a1515dcd19084c8425da1508c424d44198675324107d1092619d508c058bc21986754123092eaa2619d50c48249aa1a78654321091ca22a1d950c80645a81a8756432107aa8a2a1d590c40973a218a7654132093661229d950084e4298197865342108fc3229e19504c0a3c0c197856342105f02a29e158c5081f00a4a7865403125d628701508920c412216203e207) (b2N (b2N b2Z
 (b2U 0x10146575646757483543223120c0542248441510910e113003e009) b2Z)
 (b2U 0xc02802a4c6e8c902acc6aa468642130eca86421a1f00d3c32a190861648344244444610a41111a103e048) b2Z))
 (b2U 0x1815c494dc11c5d059590d4990c84c8229d950c841da5028a765432017694066a1590c8053b4c29a856432104ed3061e558d0481d9c828795634102767205a61d4d0841d94426987534201765106a5d950c481a8302a9765431026a0c0629d58d0481381228a756341024e04861e9950c481418c287a6543102506305da9610c4819a8a276a584310266a28708428510990c215003e207) (b2N (b2N (b2N b2Z
 (b2U 0x40840c62a48aa86ca82264130eac86241a491144bb2a0990692285812844908c2c41641a403e048) b2Z)
 (b2U 0xcae880e2a0a8c8aa6e6c8462642412cf0a684038eb00d3b42a189063948340a44450608a40d086803e048) (b2N b2Z
 (b2U 0x567064570613544732314225130c0344244442610a413218403e009) b2Z))
 (b2U 0x51678265150164873454763432321089675412039d310625d950c085ac4219786543120992ca21e595084c265321a876534210a04c2261d950c40a80b01a6785432108d69229da1508c424fa44a6875412038b89069e158d0481e4a28a8756314207c88929e1590840de3a217896540132890605e6158d0481cf128897654312051e48701504910a40a80e203e1e7) (b2N (b2N b2Z
 (b2U 0x605460124734326736312542510c0944211290490620a08e403e009) b2Z)
 (b2U 0xa0c68ac0a6cae86c6886242441822884c2848c854814803e008) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLLR : E19B.Tree :=
  b2N b2TLLLRL (b2U 0x5d95091cd0a1d9505d9d948d950c4c84029a5610c08427d44a69584320109f50a9a5610c84027d41a69854302109f4929a6150c80427d22a69854321009f48625d950c84044d04897654312011340a25d950c40844d01967854231010b11259e15084c042c42967854210310b10659d6108c4042c24967584213010b08a59d610840c42c217986534210110621ea19508c40439847a8654213010e609ea1950840c439818a67534210106522a1d950c84040144a87654312010050aa1d950c408401418a657342101064a2a1d590c84040124a87564312010048aa1d590c40840121c11241882e003e365) b2TLLLRR

set_option maxRecDepth 100000 in
private def b2TLLL : E19B.Tree :=
  b2N b2TLLLL (b2U 0x1d909415109d4da0d61c592596108cc48425e1950c80424cc4978654302109330a5e1590c80424ca4978564302109328a1e5950c8403248487965431200c920a1e5950c40831c8197685423100851125da15084c02144297658423100850925d961084c021422a9765423100c4c12a5d95084c031302a7865431020c27229e1950c408301c4a7865430120c070a9e1590c408309a8a7856431020c06929e1590c048301a27a965432100be621e25950c8402f18478965431200bc609e25950c4082e9819a765342100a852261d950c8402814498765431200a050a69d58d08402a12898756432100a049261d590c48028122879654321006e3229e1950c8401b0c4a78654312006c30a1e5590c8401b8a8a78564321006c2929e1590c4801b0a2c114414826103e465) b2TLLLR

set_option maxRecDepth 100000 in
private def b2TLLRLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x206a2ec84ca88af064ac8a462460f0d2a86205b3620c4bb29a0815f060312eca86421b2cb244bb2a19086cc2c2f2d0a86205ae0a0bcc2b1a081561242ed30a8620573860c32cba188153c0c382281484860a892818803e108) b2Z)
 (b2U 0x18151141c9819c555090dd1cc4c8c84225d94d0481b7c8289765341026df206619d50c48214442986754310285110661d950c841ff32298765432017fcc8669d590c48285b029a75643102a16c06615d90c481dc2429857643102770906a195cd048164a22a86573410259288629d94d0481821828a765341026086062559cd084183122895673420160c48704504860a40a40e403e207) (b2N b2Z
 (b2U 0x31650616512476465254433210c0524222301510540940e103e009) b2Z))
 (b2U 0x506106374350762475246453432121098756432017af80661d58d0841e9c8898756432017a3206a19d4c9041de244a85764320159e9066159d04c09dea217a8563241074061229d950c049499817958631420792511e561904c09e3941795684032179a48681450848c21480e203e167) (b2N (b2N b2Z
 (b2U 0x68ec0ac2c0a864c8a4ec642a6842130eca68403b9e20cc3b2a1900ea684350eca68043c7120d43b29a08163c442f52ca68241c30c0cd3b2a1810dd924380a88488608a40a40e403e0c8) b2Z)
 (b2U 0x30a332813c238ac3b29a299218904bc2b21810e4390330eac86241730e253cb2a190860b30381284450620a09308a803e068) (b2N b2Z
 (b2U 0x454670236153541253342109785643021ec70a261d94c9007b79448796534021ee63221a5d4c9043b90c4c0944240c42610a41309a203e089) b2Z)))
 (b2U 0x3b2a139b2a40b91b2a11b3aa10989080354c2a18109c6c48d530a8640271b11354c2a19081c6c4330eca8642088f024c3b2a1890223c0530eca8620488f00cc33aa190822288930cea8624088a214c33aa188122288330cea8642085e124c33aa189021784530cea8620485e10d43b29a10822250950eca6824088941543b29a08122250350eca6842085d12543b29a09021744550eca6820485d10d08920c41241e003e246) (b2N (b2N (b2N b2Z
 (b2U 0xa64e40a8ecca2ae6c28462861152ea86403c64c0b53ca9a10871928542248461620a89240c403e048) b2Z)
 (b2U 0xc0e2208ea0a470eca6ac88a4642812d0ea8620572300cbb2c218815c48430d4ea8624171d40c33d2a19085c6482d50ea86025574c0ab4bc1a100d59143422414446208a0b10d003e0c8) (b2N b2Z
 (b2U 0x711652663505498324534242310c0340a44450620a11241c103e009) b2Z))
 (b2U 0x5059408c95d219951d0c94d0c42619d50c84257444a78653421094ea129e194d040a522817a96543201922611ea5950c4824a9829a675342018da3129e194d04822a0c2a9765342104aa29311508920c412416103e107) (b2N (b2N b2Z
 (b2U 0x11563704776356436523424120a1120a20c30620a20d086403e009) b2Z)
 (b2U 0x464a06a286a4a88a22684130eca86403a4b00c533aa118867224942248462620aa1221c103e048) b2Z)))
 (b2U 0xea6ac80ac2e4682ed01082ce64a28464130cea864206ba224c33aa18901ae88550eca684206b942543b29a0901ae504d530a86420718f04c3b2a181092a38930eca864024a8e14c3b2a190812938350cea6804260cd25433a9a100983344f52ca86420714c23d4b2a18901c5304f52ca86204710c0cc3b2a18109832c930eca8640260cb14534a9a1081c528914d2a68240714a14534a9a0811c428314eca8642044c92453b2a189011324530eca86042654724c3b2a19009951c514eca8642059462453b2a189016518514eca8620456860d4bb29a10808f14952eca6824023c5144b3aa190808f0c912cea8624023c31621a112418824803e3a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x30292aa338338a229a9b92099909044bb2a1810ef289112cea84261bae214c3b29a010e0885130eca64083a96114d3ab1a100e9d250f34ca62481be46144d32990826e2182f12ca8026587851544b2a0811e0b14384280c84604a213215003e128) b2Z)
 (b2U 0x32a03390a3b09aa129aa2a1919084c3ab2190855638530eca86241558d23cc32a188155330344244444844c214826103e068) (b2N b2Z
 (b2U 0x1555d84c09d9591914904cd048261d950c843b01a1c0340a44430608a413114803e029) b2Z))
 (b2U 0x180170524265352676512344310978654321081d22261d950c481c6c82a76854231081c912a19d504c81c6a428a765432106b448a9e5950c8053c8a8789654230173829229d9508c41370a2a8695432017381a21da5508c053c8649a675432104dc18b10d048a0c21481c103e167) (b2N (b2N b2Z
 (b2U 0x125106225654366345421309786530421ea3112a5d94c500ba7144c03422183105089a0d08c203e049) b2Z)
 (b2U 0x300aaa838a3a990b1c32a12198a104bc2b2190866ca8312eca862419ae80cc3b2a18906078832f0ca862419a8b24d33aa189060928381248428620a852418203e0a8) (b2N b2Z
 (b2U 0x70576214664254561315242130c0340a44430620a11241e003e009) b2Z)))
 (b2U 0x191c959cc9500c9d459504d084c2619d50840da3d01968754210368d2061da55048c1a2c42a857632401688c121a6950c8052a8c8859a6423014ea31304424520984d115003e0c7) (b2N (b2N (b2N b2Z
 (b2U 0x4068462a08c8ceaa6cac28624130eca86421c56214c3ab2190868a84514eca86241c98a143d329a09072618581288488610a41309a403e088) b2Z)
 (b2U 0x813282bb223389b392a3a29990904c3ab1a010e08a0330cae860437b610cc3ab21890544382f34ca68403814c0d433a9a0095b02832d4ea680434c460cbd2b21810d5c14384242448604a213213003e0e8) (b2N b2Z
 (b2U 0x46012056345753624512343210c0340a48428620a10a40e103e009) b2Z))
 (b2U 0x14c195201514a059dd8cd1d44d08842259d50c48216ac8987654321098aaa261d9508c42632a4978653421091ea225e194c50825aa84978654102389aa06619d50c48256a4898657341206348a26195cc9041f4a2479865324109e0611e6195048c27598287965341209ca3221a5d4c49026c8c287956342107fa2a21e558c9042150a4879563124066828b015089211118816103e207) (b2N (b2N b2Z
 (b2U 0x16265170564435326543324210903112143024908c0c80e203e009) b2Z)
 (b2U 0xc02aa0e26e62ac6cc88ca8648442130cea68421ad300c4bb2a19086b4a0322228422608a40a40e103e048) b2Z))))
 (b2U 0xa82ed08cc702a8e08a6ec28c6a64424130eca8642046ea14bc32a190091aa832f0ac864204669144abb21188118a0512aec8460245e80c3acb211881168892eb0c84620456214bac3211809148832ead06482044e124bab4211880be8454af0c684204492452bc3219080bd4852eb0c86420444e13d432a09180bc304f0d2a86420428a4452cb209900fe28514b2c826043d8a0bc2b49a1080ed25114ad28264024c914b3d2a11880ed188eb52c8624024461610910c115087003e2a6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2ba282a1b28b23211892199084c3b2a1009ed884330ace648217b1123cb42a10986d1284f2b0c846219e83244abb190a067c0c580a82490890c41609a803e0a8) b2Z)
 (b2U 0x14d9815189dd50d0dd5cd188508c842619d50c842944429867543201a51106615d8d04828dc229857634102a37086a1d94d084294282a876534201a50a06a1d590c4828da22a875643102a3688702508920c41241e003e107) (b2N b2Z
 (b2U 0x65026054762634346435213210c1140641430608a40a40e103e009) b2Z))
 (b2U 0xdd4999d450090dd85149094c4c2195e4d0085aac2286579340126ab08695a5cd0085aaa42a5697340126aa90661d950c4819d18298765431026746069d5a0d04813c922a7568341024f248655e18d04813c8c295786341024f230704544920c415206803e147) (b2N (b2N b2Z
 (b2U 0x281a318bb2a2a31b3aa09218a8904c3ab218817448432ed0a68403d3120d3c2b2188174544380a88488888c21481e003e068) b2Z)
 (b2U 0xb2ba830822b3aa439a9a219118904b43aa0091e568832d0ae8024795610d433a9a010e2c4914cf0a842618e9215432b9a010d614514ceb0842615dd114c3b299020e522852f4ca682415746443cb29809258018381284482602a40d207003e128) (b2N b2Z
 (b2U 0x40d195591891159508c84c42a19d50c807b9241c0542250c50620a20c216203e029) b2Z)))
 (b2U 0x418d494191e1d0d9860d11d5148c4825e15908c415b5419857632410569412615d908c4158501975864231056b106615d90c481521c8985764312053a70a5e1590c84131188a8765423104b461261d95084c127182985764312055c58aa19d50c8414a948976854123052050a9d6190c8414594198657423104e44925d961084c135922a68754321051032299e15048c13f0c2965874123055418b01490850c4150a4403e247) (b2N (b2N (b2N b2Z
 (b2U 0xa0ac80c8ae26ca84ec462486642130eac86205af610d433aa18097014834f0ca6840391d10cbc329a00972430330eca68025cbca0cc3ab1a00963724381281490890c41440e203e0c8) b2Z)
 (b2U 0x3212929b00aa2133389aa18904c3b2a19085ecc0530eca682417aa414c3b29a0815e790312cea86241674a14bc329a09058918544222428610a41309a403e0a8) (b2N b2Z
 (b2U 0x5065427437615277464153232109876543021eda70a5e158d0087b61a2c0541240c48860c414426103e049) b2Z))
 (b2U 0x1814c15950d818c54915904908c421da5508c426344287695413029ab10661d590c481c9c2298675421308b6c0a1e594d080668188789654213098e60a19e550c842540c8768954213092430b04510908a852816403e107) (b2N (b2N b2Z
 (b2U 0x120620654561256542314330c1141260c30642a412118803e009) b2Z)
 (b2U 0x3290aa9302a1321b198a219084c3b2a18906a1c0530eca86205a8300cbc32a189068b904f2d0a682419a4a14bc32a189059b18541224430610a41321a103e0a8) b2Z)))
 (b2U 0xa04e0ec2a68ea6af0c5048cf06886242130eca8624070a214c3b2a18811c288330eac8624070a114c3ab218811c284330eca86420689644c3b2a11881a158530eca8460268560cc3ab219081a255130eac84620685514c3ab211809a15432f0ca864207f94453c32a10981fc5054f0ca842067f140cc3b2a190818149130eca862405dd214c3b2a188117748330eac86420605144c3ab2189017744530eac862045dd10c4bb2a09181f930512eca824067e4c0cbc32a19081eb1910f2ca842607806143cb2a10819e01832f0ac864207ac5443cab210981e01450f2ac8420678050e04a112418816403e366) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2b012bab20228b1a2b99321908990453b29a100f0c303822814908c2c414214803e028) b2Z)
 (b2U 0xb1032081aaa212b3ac1aa1918904bc2b21810d919032d0ae6804364210cc3ab2189058b4c34ed0a8604362120d432b9a010d8644352cae6804363090cab3c218095450c381284450620a20e20a203e0e8) (b2N b2Z
 (b2U 0x620260515624641542314330c0944250c48682a211818203e009) b2Z))
 (b2U 0x157804756760512463547632432321098765432108d180661d94d08418842898675421308ce90a61d9508c41eca249785631240618889e699508c423198489675312408bc50a29d58c9041e79248a7563214078a48a88482888c21480e103e127) (b2N (b2N b2Z
 (b2U 0x501704606575263543342132410a0924224310510888a08e403e009) b2Z)
 (b2U 0xc064ce804c28aa48a62a86426112eca862059f240cbb429a09067a88584282428610a88b08d003e048) (b2N b2Z
 (b2U 0x2811aa31ab0a0a921a1908601a0524224424620a21311c403e00a) b2Z)))
 (b2U 0x6780527404341565473265311320a87654320171d80661d950c841c1aa8a8765432106f2a22a1d950c841b9a82a87564321055a8a2a1d590c80520a219a756324016a4491e2958d08052a8a898a654230167c292844908c4c41221c103e127) (b2N (b2N (b2N b2Z
 (b2U 0xac08ae20a8e64ca8e6c44286642112cea6820599210bc4b29a09073d648cf12a86241cdd90cc3b2a18817096032ed0a86205c6920cc33a9a081550442f30ca68205b70c0c4bb2a188156424380a88488888a40a40e203e108) b2Z)
 (b2U 0x6a82ce08506ac64e8ea6a824642130eca864218a700cc3b2a188162748344244442848c21481a103e048) (b2N b2Z
 (b2U 0x2061102365464353455421309786541230eb7089e5a14c4903b8942c1140622310504984d40d003e049) b2Z))
 (b2U 0x19514190dc1950594910d44c884c2a2594c90425ea84a876542301990a06a5a14c904261244a9675423109a490aa59d508c05b1a249a7653420193a62304504944c40b08d003e0c7) (b2N (b2N b2Z
 (b2U 0x440d5589184d15490d0c8425e1590c087b0c81c0544222428610a41309a203e029) b2Z)
 (b2U 0x2b1283a300b9aa392b1a0a19910854bb2a18906c3603812884485208a0c10e103e028) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLRLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xa4c0a6c4a28ac84a626884260f30ca86241b32443cc32a1810e7f9032ed0a68421b2a2444bb2990a066930580a82430610a90b08d003e088) b2Z)
 (b2U 0x519595cc408d0d4858c950501ea5950c842001887a965431026d0605661a90c085a59227896a4320169629310d44920c416106803e087) (b2N b2Z
 (b2U 0x710460346726465725524313210a0524224421620a21220e203e009) b2Z))
 (b2U 0x601553784510754348637536432122098765432107ef30a61d950c841fb4c179865342107f3209e6194d0805fc48197685432107f310a5da150c805fc441a7685431204fc909ea194d04813f18298765432107e4389da6150c481e18c2769854310275a305da5610c481290a267598341204a418b04510848c854814803e1a7) (b2N (b2N b2Z
 (b2U 0x2aa3b19a8a13309a1b29219090804c3b2a1908744c0330eca86025d0520cc3ab2188174144344244444844c21481e003e068) b2Z)
 (b2U 0xc02a0a6a6c4ac6e90cc8a8644822130eca8640393700cbb42a1810e1388344244424610a09281a103e048) (b2N b2Z
 (b2U 0x10584050918d58cd48950c421a5d50c087ba481c0541224321510940c80e203e029) b2Z)))
 (b2U 0x1841d15d161181451194dd4d8c848c8261d9508c41374c178a5642130503205a25d5084c14044268975421304ff1069e5950c8413f2889a675314204a2512699d5048c12f94286a75342104fa3225a9d508c413e0c486a75423104f63061659cd084132868578693241048819302508642940c80a203e187) (b2N (b2N (b2N b2Z
 (b2U 0x68c20e684ca6caa8ca42864212f0ca84261ca640cc3ab190a06a284550cea64281ca0a14b3c2a189071919181284450620a09309a403e088) b2Z)
 (b2U 0xc04aa0c20ce464ca48a688266482130eca8420772a20d43b299200dd96094f0ac684037614444bb29920856e28912eca84207614a0c4b2b982095a924980a844844a0884c80e203e0c8) (b2N b2Z
 (b2U 0x651647746582437434531232109785634102ed89925e158d004bb6a62c0340a42448860c41441a103e049) b2Z))
 (b2U 0x1d5005409591c95950cd1884cd04225d9508c425b444a87653421094e9222a59508c425f9827a96534201952521ea5950c842279427a956342018144a311510910c11480e103e0c7) (b2N (b2N b2Z
 (b2U 0x61440615646745514523321320c0341228282490704940b003e009) b2Z)
 (b2U 0xc60a88c6a0c62aea4824a846210caf282065a5610cc32ba09905ec608f30ac68241978c444bab1920867e308ed0b2682417c8543b42c98a1068e14982288482888b051816203e0c8) b2Z)))
 (b2U 0x32b9202329baa3a328418aa11b89909054bb2a19008dd9852f0ca846207164244bb2a11881ab90550eca864025d2313c34aa09901ea884f0d2a826047a620cc33aa118811f84912cea826404561154bb2a19081ba60530eca864027793154b42a11881e848552d0a8460279d20d4abb192080f244952aec82640275114b43aa1908170191152ca82460584614bb42a19080b10d134cea846202a031608a20a40d094403e246) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x293b02329bb2a03a0bab18a19189053b42a18907058c32cf0a68421c1220cbb42a1900ea484350cea86043bfd80d433aa18095704430cf4a86403be460d33c29a09056e0c380a84490510910d215003e0e8) b2Z)
 (b2U 0xc062802ea0a4c30ec88a68a4642612d0ea684035eb00cc32ba1900d768430d4ea680255c540d3b4aa1881579482d14ea680255d0c0b44baa188152914342241450620890b10c803e0c8) (b2N b2Z
 (b2U 0x101662505242451234543130c4341241450610a40e086803e009) b2Z))
 (b2U 0x1041627546253026554735243310967854231084caa259e1508c060eaa2a687543210822a229a1d5048c1c0282a687542301708a065a1d50c80618262a67854312082a90a99e150c80610241a57863421074a8a2961d9048c14ea2296857432106922a25619d0c481928a2965874312069a18b02521921121881c403e1a7) (b2N (b2N b2Z
 (b2U 0x40623207156654534163254310c2142221421608a20c80e403e009) b2Z)
 (b2U 0x23088312ab4239b13baa29921908543b29a10867898312eca860259de40cc33aa18815b388330cea862419cd52543b29a10866d54352eac8640388140d432b9a100df044352eca864214bc60c4b2b9a08155b14380a82428610940c816203e128) (b2N b2Z
 (b2U 0x1092011aa299a8a2a109860290312212308520984d115003e00a) b2Z)))
 (b2U 0x1c54159c514990dc10a05d4cd0884c2615d90c841a44c189765430126db2065da14d0841b7c4897685431026dd106255d90408da730198765432106d299261d950c841b226198576324105e69129da150480d6e24198567423104ac8929d9610c4091e22167895423104c0311da2550840d158c1685973421066a1a19d66108c4163864685974210356e18701504860a20d115003e207) (b2N (b2N (b2N b2Z
 (b2U 0x103213a8822aa319bb298a18904bc32a18907318912f0ca86025c4620cbc2b218906d08512f0ac86025a1610c53b29a09072a29114eca84027c84a0c3d32a18096f818380a82490620a21321a203e0e8) b2Z)
 (b2U 0xeaa02c8068eaca8c4ee4a248646212cf0a64281855214b3c2990826104832ceb064821855124b3ac1900a610442f12ca6482174cc23c4ab190a05d330512eca84063830a144bb2a1009dfd28312eac846038309244bab21081dfd24344240c44844c21480e803e148) (b2N b2Z
 (b2U 0x220635643245613554120c0541254450610a41309c203e009) b2Z))
 (b2U 0x2410136246614537546354210967584302184d08a59d610c40a0ec21a76584320184c8929d9610c04a0ea2198765421036d018704544920c41611a803e0a7) (b2N (b2N b2Z
 (b2U 0x655053640517625623213443120c0342228422620a213218403e009) b2Z)
 (b2U 0x28ace6ec0864ac6ae4e8a846242130eca86403af700cbc329a00964648330eac8602584d10bcc32a18815d830312eca682058d4a0c4bab1a08162d24340a48444850c41440e203e0c8) b2Z))))
 (b2U 0x41009bab3a0b2ab21b41ba2c13a189103c34aa0990157884f0d2a8260455e20cd33aa190095f64534cea8642057d90d4bb2a190815e60552eca8640257980cc3b2a190095d4c530eca8642057530d4b42a099015c48552d0a8260457120d4abb209900f944552aec826043e510cd3b2a190815b31134eca86240564c14d3b2a188115930334eca864203ec944d3b2a18900a624534eca8620429890d34ba9a10815a191152ca8246055461454b2a09019551834eb0c684203dc344d33aa11880a50c534cea8460229430e08a212914814403e306) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x10b2b381a0aa0bb2b9b2229918904b3c2a1009edd9510f2ca86241b72444b43aa18905ed8512d0ea8426167e114c3b2a19086db348f14ca60843b68c25434a989206d928530cea8460369092543b2a1018d302452f0ca86421824544bc32a098158214984280c44610a09308d003e168) b2Z)
 (b2U 0x93b38aaa41b029221ab229990904c32ba189053884330eac862415113253b2c2190853e44384242448604a20e093003e068) (b2N b2Z
 (b2U 0x643061753054654543523142120c0340a48448620a20d086403e009) b2Z))
 (b2U 0xc9989014d0d9145c9d954504c8261d950c8420ec62967854312083510a59e150840e0dc41986574213082d08a619d5048c20ab0289567412306d448a1965d08c41c0864865974213053618b04504920a85281c803e107) (b2N (b2N b2Z
 (b2U 0x606142603252615235454130c4344244442608a40e086803e009) b2Z)
 (b2U 0x2982a33b00baa2a1bb1a0a19110843cb2a1900e5c64512eca846219058244bb2a10986306050f2ca84603981424c3ab21098564444f2d0a64821684a23cb42990a0569284f2cb0684039589434bac190a063324584280c82848920c80e103e128) (b2N b2Z
 (b2U 0x62015564364465531243120c0940a44450610a41309a403e009) b2Z)))
 (b2U 0x415980d1d8085d0d1dd14d58c91484261d950c84187601a85764213061a90a9d5a0c904186224986573214061688a29d5904c814c9848a5764312060e5222995cd08417c92879568314205ec49281444860c41440e103e107) (b2N (b2N (b2N b2Z
 (b2U 0x8acaea90a02c468eec464266824114eca86421cd8d13d4b29a09073430380a88488608a413094803e048) b2Z)
 (b2U 0x6a8ac02e4068ce684cea82a4642130eac862417a8e23c4ab218815d630342241450848c414426103e048) (b2N b2Z
 (b2U 0x1411818990d2049d4d8514c8c8425e158d040bb1a64c0542242441860c41441a103e029) b2Z))
 (b2U 0x6053064594686341532723751243210a7865432109a91925e194c508256c4497865413208a31065e158c508206c2498765423109a89a2a1d94d048256a48a8765431208a2906a1d58d048206a28a8765423109ce51261d95048c26c14297865432109ce3229e195084c26c0c298765341206701a29e194c50819c064987654213063a18b01508920c41421a103e1e7) (b2N (b2N b2Z
 (b2U 0x8110265052463575675342431209876543120ebc99261d950c843aea62c0340a42428610a40d095003e049) b2Z)
 (b2U 0xc0a4ad08ea60a82e4c86a286462412f0ac86043aaa40cb42b9a010ea88434f0ca6842199520d342b9a100dc84434f2ca86421878c0d343aa18095a918381284450620a08b10a803e0c8) b2Z)))
 (b2U 0x283a022b9b3b18a2c29341a23390919084bb42a18901d688530cae8624053a114bc32a118092f7052f0ca84602651914c33aa109821060530eca8620481d80cbc329a1081825114d0ea842605ad41542b3a19081104512d0ea862404211144bb2992081ec308f30ca842607a8c143b4aa11881ee288f0d2a824607a0a14c2bb2118820d24912ace8246083091604a11241280e103e206) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xaa6cea0ce626cc8484ea2486842130eca68241b1e14543b2a1018f0648550eac84063ac51143cb2a1180f0c30912cea64821c24a244b3a990a071228530eac8462188c924c3ab21018eba24581280c828a0c21480e103e108) b2Z)
 (b2U 0xc28ac28ec8a0e42e4a8646a642812d0ea864036d700cbb2c219085608430f4ca684036b940c3b529a100db0482d34ea68403698c0ab4c3a1881558143422414506088c0b10c803e0c8) (b2N b2Z
 (b2U 0x125125263746546435421309876543210ed330661d950c04baec818967543102ebb106a5d950c843a70c1c0940a14308520988d215003e089) b2Z))
 (b2U 0x516635477023588645386474321210897653421092188a61d950c84247e02987654320191d80661d590c48173422976853412091a90a61d58d048185a227a96534210918609e9a150c4823e1428a756431205de48a84490888c41440e103e127) (b2N (b2N b2Z
 (b2U 0x601534016455671743432512230c2140a10b08544910c80c803e009) b2Z)
 (b2U 0x4c84ac8a02c690a6e26a6824130eca86403a1700cbc2b218905f285130eac8642155610bcc32992085e5248f12ac684215f4543c4ab2118866a14944241444610a41311c103e0c8) (b2N b2Z
 (b2U 0x8a03291a9a1922a92188602a0322222308548940c816203e00a) b2Z)))
 (b2U 0x1d59c19c4d149814c99448d104c261d950c481d5e0298765431027578065e194d0481a098297865341026826065da150c481ce14297685431027385065619cd0481ce0a2958673410273828655a1d0c481a0862956874310268218692490890c416222803e147) (b2N (b2N (b2N b2Z
 (b2U 0x24c20e4a0ae6ac8a6ca684826130eca86421b58e14c3b2a19086d738352eca84261ca8c154bb2a1018f0e30312cea82461ca8a144b3aa0118f0e28314eca842619cc914c3b2a1900e7124330eca84261bbc614b43aa1900eee18380a844908c8c115425003e148) b2Z)
 (b2U 0x3038b02a21ba1c29a939b1aa0910853c329a10857d9430f2ac684218de40cbc2b1a100e3584352eca684218d180d43b29a100d4d4834f0ca862417dc60cb52ba188153614380a88448520890c416203e0e8) (b2N b2Z
 (b2U 0x8dc95809505514d44d1048c21a9d50c807b80c1c2148641448608a213115003e029) b2Z))
 (b2U 0x94059c05494158d8514d0d1084c25e1950480e654817968542130995109e26950c806368c887a95423108da31302508520984d115003e087) (b2N (b2N b2Z
 (b2U 0x210264526356565314432109785634021ec9222259d4c9043b01449786534210ea63225e194c9043aa8c4c0540628424610a41309a203e089) b2Z)
 (b2U 0xa2ce02a8a0c48ca88a846642612f0ca8620597a40bcb429a09065e88582288424520984d114803e048) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLRL : E19B.Tree :=
  b2N b2TLLRLL (b2U 0x1604d15c80dc9905941d94588dd084c25e19508c4026e04978654213009b80a5e1950840c26e0167958403210630919e561008c418c226795840213063086a5e1500c8418a44a97854023106290aa5e150084c18a4179a654231009a611e6995084c02698279a654210309a60669a1500c84189449a6854023106250a69a150084c1894176a5840321062291da961008c4188a276a584021306228661d9508c403d86498765421300f618a61d950840c3d861a213219429003e2a5) b2TLLRLR

set_option maxRecDepth 100000 in
private def b2TLLRRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x4c84ace60c28aae862a6862412f0ca86421b47014c3b29a0816d0c0330eac86421782114c3ab21900de7842f30ca86241678913c4ab1a09058a14542242450620a21321c103e0c8) b2Z)
 (b2U 0x101598c151c105c98d5189cd84c89442619d4d0841fec48a856732410a1ac122995d004ca84301985763142078a912615d8c490177a42a8567421305d888a25d5904c81f39848a567431207ca4a308502848a20a80e103e107) (b2N b2Z
 (b2U 0x564710470263756645234153120c05412484615028a0c415003e009) b2Z))
 (b2U 0x704506514546453728637745213321098765432107d380a61d950c805f4601978654312071320a61d950c841d1a64987654321074898a5d618d0481eca42975863420177c9065d5a0d08417022289675432107be50a5e1950c481350c298576341204ce18a82448860c21481a103e167) (b2N (b2N b2Z
 (b2U 0xa2c0caec0e648ac688a44862642130eca8602591240c4b3aa188164588352aec8604383920d42b39a010eac44334eac8640388cc0c532b9a100ebb24381281428610a40a80e203e0c8) b2Z)
 (b2U 0x3b1a80b281b13a3229932892219084c3b2a1908648c0344244422610a41220e103e028) (b2N b2Z
 (b2U 0x626014503754765742541332210c0344241448608940c416103e009) b2Z)))
 (b2U 0x8655670165376714027455431234320986754132047b112619d5048c1154429a76543210468705e6959084c11e181a7956413204765a1aa5d4d04811d1486a97532140472509aa5d50c4811c1416a9583412045e4a2269d504c811b8c489a754132046c3062a59d0c8411486856a793142046a19310d10910c11280a203e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x20a6c08a68ace4e8ec46864a42212f0ac86241afa144bb42990a07254854f0ac82641b01124bc3298120e4a444f12ca64803c90c2434ba9a10871b1912f0ac682418ec544bc2b211886c314980688482888c214816103e108) b2Z)
 (b2U 0x2b00a20438a98bb133b1211a09a9053c2b209815d350914cea60285748a144bab21900dc625150cae8246170091434ba992085b01890d4ea640836546143d2b218815821514d0ae826415e45243cab20118d6214580a824908c29211818103e128) (b2N b2Z
 (b2U 0x105414d09994d90944d0c8425e158d004bb6601a0920a24430620a21311a103e029) b2Z))
 (b2U 0x740152655743682644652314310976854231095d1129e594d08425b288a796542301962a05ea5950c8425d18267895342019063229a25508c42400c476a954321087e30a1e5590c841428a8a79564231072e29311508920c112816103e127) (b2N (b2N b2Z
 (b2U 0x98c811855950d5450d048c25e1950c807ab481c0542218310510984d10c403e029) b2Z)
 (b2U 0x6082c0a4a86cc6a8e470a842642130eca86241a41324bab421900e1744380a82448860c21481c103e048) b2Z)))
 (b2U 0x40cee0c68aea68ac46ad032e48a28642130eca8642075e314c33aa10981d688530cea8640275220cc32ba109815084530eca8640273d644c3b2a11881ce5852f0ca684207214453c32a10981b350512eac864026853444bab219009994c550cea68420609244c3b2a189016b48530eca8620457920d432b9a10812845130eac862403951144b3aa11881bb28912eca826406e8a14c3b2a19081c519130eca846206b06243cb2a09181ab18530aec86420484344c2bb211880d70c930aec8426035831604a11241881a103e2e6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x338a83aa813b1ba2a1aa3211899084bc329a0816468512ed0a6402989610d33c298120e1544530eca62085bc0c1543b2988126e13032ed0a86241b88a44c33aa180963925130eca840637ec914c3b2a1009e2b24341248442620a21208e403e128) b2Z)
 (b2U 0x6c28ec2a906a0a6c28caa846424130eac624095aa80cc32ba0901d698434f0ca84603585225342ba1900d664514f2ac8640356c545343a990825580c380a48448620a04e112403e0c8) (b2N b2Z
 (b2U 0x610576402546473746423531210c0340a44430608a412416103e009) b2Z))
 (b2U 0x50653748736521453462746142321097658420138630865da15084c1c9b819786541230844d225e19504c820cb4198657431207dcc226195d0804debb019685742013784a065961d0c481e0a4896587410235a490661d59084c214182987564210384e6065d6190c8420414898576421307f850a615d90480dfd941786593412074e4a1e15a4c850159122875694102356248701504911141180e403e227) (b2N (b2N b2Z
 (b2U 0x65240610653564534314253210c0944244290490504910e403e009) b2Z)
 (b2U 0x3108189298a9a2321a92a084c32ba0981674a0350eca684219c9845433aa1890670605812514485828c0c816403e068) (b2N b2Z
 (b2U 0x360557363546171546214541320c0340a44450620a11241e003e009) b2Z)))
 (b2U 0x61575062154473186752463432321098756432106b73065e1950480dacc8189675410236af10661d950c841a9b08a97654132069cc06619d5048c1a62a4896754123068ea865e158d084182288a7865324105f4a129e1950480d6ca81a86574132067e8929d5a10408d5422176985432104e0321da61508c41278c4769854210346c3059e56108c419a8a4679584210364228701504850940c816203e227) (b2N (b2N (b2N b2Z
 (b2U 0x312830a929b3122a1a1891a0844bb2a1180f3c88312eca802479ba10d43b2a109872a60550eca84027c3980b44baa0118ee418381284482550940c816403e0a8) b2Z)
 (b2U 0x20caceae4aa0c62c68a84846684212f0ca8042784a20d432b9a010e1045114eca6280582cc2534ba9a0815ba1912f4ca6402952460c352ba189054b1510f2ac84603754524b52b980925bc14342241430602a412216203e108) (b2N b2Z
 (b2U 0x808d15584990d944d1048c261d950c843b54419876534102ec4c05da6150c40baf8c1c0542242430510990d115003e069) b2Z))
 (b2U 0x27645042536264735374154321097856431026fb086a1d590c409bea218a965430126fa505e69950c049be8c198765431026c018722508920c41441a203e0a7) (b2N (b2N b2Z
 (b2U 0x811994541894cd8c54c5108225d950c807afd0190512218304542940c416203e029) b2Z)
 (b2U 0x32a03289b22b39b92ba1109a190844bab1a108677a0330eac684036be10cbc2b1a1085b15834f2ca68421ae940d3c329a100eb84830d2ea8640372460d3cab1a10860114380a424506208a0c416203e0e8) b2Z))))
 (b2U 0xaec2d0602e4a08a6ca84902ec688462410ed2a8642052e2143b4aa190094b8830ecb28642052a1143b2ca190094a84312eca846203a5a144bb2a11808e968330aec842604ed814c2bb2108193b6030f2ca864204d96443cb2a118812e5850f2ca846024b960cac3b1a1081205112b0ec8426045d414ac3b210819175030ad2e864204352442b4ba10981034850ad2e8420640d20c2b3ca19080f14510acf28426027d1142b3ca108189f442d0b2e842603f0a1342cba10818fc282cb12e864203ec6432c4ba10980a6184cb12e8420629860e04a11240d207003e326) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x24cc02ea68caae488cf0a866424150cea824619d6544c3ab2189059191130eac842617464144b2b9a010ec285130eca842619d532542bb2099059148950aec824617452154ab398210ec244952eac684036905454b2b98a105f914912ace682417e43444abb19200da40c980682450610a40e092203e188) b2Z)
 (b2U 0x204c08ecaa90ce2686ea48a66442130eca648214e30244bb2a1180d375454f2ca642814d9414c3b298a105354492acf0840634d1113b4d29a010d30190af30c862414b45432cc3a091852914520621430610940c216103e108) (b2N b2Z
 (b2U 0x567106705634564534432123210a0324221310508920940e103e009) b2Z))
 (b2U 0x1449d945919c188d9514cd1084c225d94c90420150498765423016d54065a1d504c0a09c8187695324017ff11259e1508c41b2c42857a63420167c32304430508984d115003e0c7) (b2N (b2N b2Z
 (b2U 0x51032025311524432164530c0940a60b215205205407003e009) b2Z)
 (b2U 0x280b3083b23aa341a912991a18a104bc2b21908663a8312eca6824198a80cc3b29a09065f8832f0ca86241960b24d33aa18905fc28381248428610a852818203e0a8) (b2N b2Z
 (b2U 0x660526035425635452331410c0942251450604a20c816103e009) b2Z)))
 (b2U 0x16576153054653278253743342241098765432105cf8065e1950c8417348897865432105cb2069da15084c170242a7658423105c089225d94c904148184897563214052060a1a5d4d08416a8c886975321405b630a1a55cd04816a8a886957324105b629288444844c214816103e167) (b2N (b2N (b2N b2Z
 (b2U 0x28322b1a81230aa2a3091a19084bc32a188173290381284450620a21309a203e028) b2Z)
 (b2U 0x2b10ab29013229a3198a219084c3b2a1900df3c0330eca682417ca443cb42992085cc2892d0ea6824153064434ba9920858918940a28424610a41311a103e0a8) (b2N b2Z
 (b2U 0x257646054031475346314251320c0342241304510988a80b003e009) b2Z))
 (b2U 0x645705473652583084135726312124087695432109c510661d94d0482024288a765421309bac0a5e1950c842679626a8753214094450a29d950804e1c1418a765342106804a1ea158c49013212268975423109083121da54c90411c86487695321404e818b08504904a852419003e167) (b2N (b2N b2Z
 (b2U 0x1805cc50808c555150d5084c261d950c04bae6018967543102eb9405daa550c843ad0c190910a14308520990d115003e069) b2Z)
 (b2U 0x240a26cc48a0c46a28a46882612f0ca864039b0c0cbb429a100e632832b0ce8640398c50cab439a100e6c0c381291490890c416122803e088) b2Z)))
 (b2U 0xc0a80c8e2aa86c0690e4a86ac4e6424212cf0a8426070a214b3c2a10819c28832ecb0842603ae114bb2c210818eb8432f0ca84602519c14bc32a118814670330eca86240625814c3b2a188118960330eca84620681544c3b2a118099f54530eca8462067d50cbc329a1082095114d0ea84260821415343aa1081a085034b0ec6842043d144b43aa18900b94452d0ea862042e510bcc32a10981d9304f30ca84206764c0bb44a9a1081ed190ed12a84260768613b44aa10819da1830b2ce6842080c5442cb3a10982011450b2ce8420680450e04a112412816403e326) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x8310238ab022ab3a3391aa19189053b42a19087138c32cf0a68403c4a20cbb42a1900eb484350cea86403c3d80d433aa1900d724430cf4a86403bc460d33c29a1085710c380a84490510910d115003e0e8) b2Z)
 (b2U 0x82b2b2a0233aab21c389a19099104c3ab219085a39430f2ac6824168a40cbc2b1a09059f84330eca86241678724bd2b1a100d9514382282450682a411118803e0a8) (b2N b2Z
 (b2U 0x44115518d5cda1909914cc848261d950c843b3a62c0340a48428620a10d094803e029) b2Z))
 (b2U 0x567450627520463412683527132431097685413208e7106619d4c9041f6c24a8765432108e2a22a1d950c481eea289a675312408c650a5e194d0842360c897685421308bc30a619d50c481e506897685321405be18b01508920c41221a103e127) (b2N (b2N b2Z
 (b2U 0x120240516524145562314330c1144250c42682a411218803e009) b2Z)
 (b2U 0x3082a0ab3923b041ba9b21a29091844bb2a1180d9160912eca864039f4b244bb2a1900e792c2f2d0a648038d8a23cb429908262228312cae680257149434bac21188541248d30ae8420762090bb4c299082607182ecb30648035d8323b2cc1908253c0c380681484860a892419003e168) (b2N b2Z
 (b2U 0x9b101aaa2a2a109a1098602a0924220c28510990d115003e00a) b2Z)))
 (b2U 0x50645717352053452386643342121096578432017290865a1d50c481c9344978654312071ed066195d08c41c53049856742103636c06619d504c81c92c8987654132071eb065a15d0c841c52889586741203636a065961d0c84188a4895687423106229125961d0840d7424197586423106de512615d90840d9914195786432106de322561d90480d990c186579432105641a2159e508c4159064765894210348418701508909141181a203e267) (b2N (b2N (b2N b2Z
 (b2U 0xeacc068aee06246a88ca462844a2130eca86241a28e14c3b2a190870834930eca86241c54d14c3b2a18816f730380a88488888c214826103e088) b2Z)
 (b2U 0xca2a0c6c86eaa90eca868642442130eac624098c280cc32ba0901e2e8434f0ca846038b1225342ba1900d99451350ac864038bcc454bb2980925bc28380a48448620a04920e203e0c8) (b2N b2Z
 (b2U 0x50462564357142736142335120c0344244442610a40d114403e009) b2Z))
 (b2U 0x149d9c054c0dd15d94d1d18904c884261d950c48271c4298765431029c710625d94d0481fe42289765341027f908661d950c8426832298765432019a0c8661d950c482813029876543102a04c0661d94d04823f24298765341028fc90661d94d04817c22298765341025f0885e29950c8422218278a654320188860629d94d0841469228a7653420151a48702510910a40a40e403e207) (b2N (b2N b2Z
 (b2U 0x11408d095c5599058d50c842259d4d0843af1488967532410eb25125e194c9043a80c4c0940621430620a21309a203e069) b2Z)
 (b2U 0x2a3389982313bb312ba98a1929084c3b2a19086c8c0341241448860c41440e103e028) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLRRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x102a2309b32a1b992b2a098904c3ab21900ed48432ed0a80247a4520c4b2b990a068f24512ace8204778890cbac321009e7d0c381284490884c41541c403e0a8) b2Z)
 (b2U 0x1815009d0c9c54d94d89d8c54c854501aa6150c8066f6226a985432109bd88661d950c84291e029876543201a4780661d590c48289c229875643102a270865da14d0842912429768534201a449069e1590c4828aa22a785643102a2a88688488888c21481e003e147) (b2N b2Z
 (b2U 0x657201460545362436143325210a0922228302520904940e203e009) b2Z))
 (b2U 0x195d591814d010d518d50cc4884825d5a0c9041fbc24a5786342017ee921e15a4d0841ce928967a54231073a31308542910c115087003e087) (b2N (b2N b2Z
 (b2U 0x2b02a38b2a1bba28ab21921898904c3ab1a0907499032ed0a68205d2120cc32ba189074744380a88444850c21481e003e068) b2Z)
 (b2U 0x3aa838c2a0232a11b3bb2a10999084c3b29a09065091130eca860437cd324bac320190e4a48930cea6428192d214c2b398a1064f44912cea6408390ca14b43a9a09054d1912d0ea648216f4624b43a990a05ef1852cb0e68421708344b2c3a118854f0c980682450844c21481a103e168) (b2N b2Z
 (b2U 0x714056063426654523254313210c0540642448610a40a80e103e009) b2Z)))
 (b2U 0x357211505264728317356443210987564312055d80a61d94c900556d0498765423015594065e19508c0555c8178596432014bc522a5a14c90052a944857a64320150a32228428620a11309a203e0e7) (b2N (b2N (b2N b2Z
 (b2U 0xa0ac8cea280ae4a6c48c64862624152eca68043cb520d43b29a08163444334eca68241ca8d14d3b29a090728342f52ca68241c90c0cd3ab21810dd8243152ca68025b9460cbd2b2180962f14380a884888c8c114814803e108) b2Z)
 (b2U 0x42c2ac460c8a2a68ca868642130eca8604378b00bcb42a18905b729141221430620a21321a103e048) (b2N b2Z
 (b2U 0x60516544653765743413232210c0320a28428610910c816103e009) b2Z))
 (b2U 0x14588055c05948d91550cc910c42619d50c4822d442a796541320998a0aa61950480e65a81a86954132099490aa5a150480e64a41a96754132068a88a29d950c842521888a765421308e860b04521920c10a80e403e107) (b2N (b2N b2Z
 (b2U 0x40999494094519114d0c84c261d950c807ac60190512218310510988d094403e029) b2Z)
 (b2U 0xac4c8eaa8ea80a46c6302686424130cae68241a6a10d3b2c1a10869744381244450620a08e092803e048) b2Z)))
 (b2U 0x60c2aec80a300acb02e8d0686e448624130eca8642078e514bc32a19081f89052f0ca864027da40cc33aa11881b088530eca84260322114c3b2a11809f054930eca864207c55153c32992081ec50950eca846207a941543b2a11809e650350cea64820715225433aa11881a948550eca6482048512543b2a0990118445350ca684205ecc4453b2a19081623052f4ac8642025c543cd2b211880ef14930eca8642025851608a08c40b08d003e266) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xc8a806884cec2aa68246a642130eca86241c22444c3b2a190870390330eca862417b2145433a992086fb2892cf0a68421c14644b3c2a11886ea18981288442610a41309a203e0c8) b2Z)
 (b2U 0xac2ec24aa8ca60e28c644866824130cea8642161300cc2b3a1900d838430d2ea8624160940c33d2a1890581482d2f4a86025600a0ab453a1900d460c3422484426208a0d10c403e0c8) (b2N b2Z
 (b2U 0x80998591549151504cc48c1da6150c04bb34489876532410ecac11da614c9043ab8c4c0340a48424510988d095003e069) b2Z))
 (b2U 0x1805cde1040c9195605d8d8910c9484261d950c8062c62298765432108b188661d950c4822be0298765431028af80661d950c48168c2298765431025a308661d950c8062b26298765432108ac98699e150c4822aa42a6785431028aa90661d950c481bb22298765431026ec885e5a14d04821e942796853410287a505da6150c4821e8c2769854310287a30661d950c48163862987654310258e18688488888c21481a403e247) (b2N (b2N b2Z
 (b2U 0x567170163570764235423513420c0540648310542920940c403e009) b2Z)
 (b2U 0x2024c6e4a08ecca8aca846862150eac684219e18454bab2190867560330cae824619d16253c329a1085cd5114f0ca648216294253b429920866948930cea8460379120c3cb2992085a718980a824a18908c0c816203e108) (b2N b2Z
 (b2U 0x132301932299a8a2a109860290311214308520984d115003e00a) b2Z)))
 (b2U 0x761505146356054426578219423231098765432106eb88661d950c841ba60197856431206310a261d590c84166c2198765432106e698a5da14c8501b9242a78564231062a8925e158c490189a22a87564312059488625d58c9041551248a756321404fc48a1e9590c8412d0a887956413206862925e194d048141068987654213045e18a88482888c21481c103e1e7) (b2N (b2N (b2N b2Z
 (b2U 0x1ab083a9818ba9323baa30922a118354c2a190873e3c130eca86421a10e0cc3b2a19086d93032f0ca68241c08b24c33a9a100edf28350eca86421c08715343aa1810edf183886814888a0c414224803e0e8) b2Z)
 (b2U 0x20c80ca46ca62e46a8e86a648e42130cea6842188b00c4bb2a1908621a0320a24430610a40a20e103e048) (b2N b2Z
 (b2U 0x362602725166451453421309786543021edf2225e1950c483a84289786532140eaf089e5a14c8503b7142c2140622308504984d20d003e089) b2Z))
 (b2U 0x76404547056257165343462213312069875341209cb121e25950c841b8c28897654312097c691e6194c90427e1847a865432109f2605ea194c90422f14489765312408f8509ea15908c416f9248a75642130602489e25950c8414b8a8789654132053229302510904c21308d003e167) (b2N (b2N b2Z
 (b2U 0x60461350536745624541323210c05412444414908c0c816203e009) b2Z)
 (b2U 0x2ab0ba32923284193aa1a18919084c3b2a19086c1c0330eca86421781324c3b2a18816ae48342242442860c41441a103e068) b2Z))))
 (b2U 0xaa9b3a413021bb9212b1ab91a0884c3b2a1908190c0930eca8620463b00cb53aa11809875092d4ea8624062141533c2a190097f4914ed2a846205d12253b4aa10981754854cf0a864023c114533c2a118089b448f50ca8462062cc23d342a1908183290f2d0a864205e4a2522911141880e103e186) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xe6c448c0a2ce2a6a8a48286612ed0a84261bbf014c3b2a19086eec02d2f4a80427b90a0c3cd2a1009ee4182d314a842616ac3134c52a109854a0c344252448650a412218203e0c8) b2Z)
 (b2U 0xb182b9300aa3aa31192a2198853cab209185525034d2ae862415311453cab21810d4a44314eac86421544944d3ab1920853224950644430604910c80e203e0a8) (b2N b2Z
 (b2U 0x14026054675653436534213210c0341244422610a40a80e103e009) b2Z))
 (b2U 0x14184581d4811591e0d4d091d08cc4821e5950c84214488879654321084f2061da550c84201c4887695432106db10661d950c8420f2a48967543120826a865e19504c81f0284987564132079aa065da1504c819fa4498576413205509065d96104c819ba24a86574302164688625d59048c1db18176958342105062a19e560c90412d8a4769584210345a28701504860c20b10d003e207) (b2N (b2N b2Z
 (b2U 0x19814550150dd0d909054cc8842619d50c807a8aa2c0324221428620920c216103e029) b2Z)
 (b2U 0x8caa4c0a408a68cca662482641822a1490620a84c206803e008) (b2N b2Z
 (b2U 0x203105245525435314421309678542130ee6909a61d50480fb9981c0942241441620aa0b20d003e049) b2Z)))
 (b2U 0x16057405637835754541363423421208a7564231063d90661d95084c18ee02987654321063980661d9504c8178444987654132056f10661d5904c812ec24a7865431205e09229e1950c4815ba41a7856431204ba8a1ea59504c812894489a65431204a232284490620a10d086203e167) (b2N (b2N (b2N b2Z
 (b2U 0xa04c0e60ca4ac84a6c286486212cf0a82461bf1213d432a099072b30981281488650a40a80e103e048) b2Z)
 (b2U 0xc02ea0cae828e2a6ea6c8864462412f0ac60285802414b42ba00995bb8452d0ae8024759e10cd42b18a015fe30950cea62049574a0cd3ab201895f924952eac640295b090cbc3298120dfc18584284444604a05340b003e108) (b2N b2Z
 (b2U 0x760256063745634745452313210c0344241428608a40a40e103e009) b2Z))
 (b2U 0x19cd5501499d421c4cd9118c9048c842619d50c80678ca298765432109e120a61d950c80677c81987563412056908a61d950c842089c4987654321082470a61d950c842551a4987654321095668aa5d94d048231982a976534102888606259d50c4826c1428a7653412065a48a61d950c482420c298765432105f828b025088a0c414426103e1c7) (b2N (b2N b2Z
 (b2U 0x615501470434761365453231220c2122220c22608a852419003e009) b2Z)
 (b2U 0xe6c0a8a4e08c30686a46c284a642150cea82641abd225432ba09816864494ecb062049abd10c4bab21018dd330512eca64029a74c0cb43a99200ea81892d0ea64083830614b42b99200ea41492d0ae640837f4514b42b9900a6a914380a82441860c414416803e148) b2Z)))
 (b2U 0x389b322928131830a2a0b12a109984bc32a1908123c112f0ca86240367014bc32a18810d9c030aed4860423361142bb5218090cd8432eb4c86042335214bad3218090cd482f34ca8642048cc43cd32a18900d9304f34ca86204364c0bcc53218108cd284f314c86024334a0ac4b5218108cd144b12d48602433450d10988c914806803e1c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2bb338ab8229aa24311a209991084b43a98a107189092f0ca826414ee124bc32989205ef8452d0ea80247ba1945433a9a09071761150eca8624188914543b2990a063544550eca8640375094543b2a0190d9624980688448520910c10e103e128) b2Z)
 (b2U 0xa02c20c8e8c0c46e8a8ae86464a2112cea648216ee8253cb2a09185ba504cf12a864035cc643b54aa109858c184b14ce8624155c542b54398a1059214920628422610910c816103e0c8) (b2N b2Z
 (b2U 0x2606274015546365134412307698543102ed5121da615084c3aa8c2c0340a42430510990d095003e049) b2Z))
 (b2U 0x141894e151c58c191d51dd4d90c844821e5950c8424ab248796543201922c8aa1d950c84244b02a87654320190cc0659e150c8423d242a8765341205da88a5e1950c8064e9a27896543120938609e25950c40a4d9817a86534210520489e2594d04824c8c278965341205e228b045109091854814803e187) (b2N (b2N b2Z
 (b2U 0x635016602476254543415232310c0340a44450490890c80e103e009) b2Z)
 (b2U 0xa06e846ce8aac8722c902864a42130eac8624186210d3c2b21900e8644380a88488888c21481c103e048) b2Z))
 (b2U 0x1d9454185209414dd851c950d0c8c84261d950c481e0e02987654310278380661d94d0481e0482987653410278120661d950c80551a6298765432105469869da14d0481de242a7685341027789066159d0c841dca229856743201772885e56190c841d814279586432017605065e194d0481300c297865341024c03066159cd04812d86298567341024b618688444850c21481a403e207) (b2N (b2N (b2N b2Z
 (b2U 0x33a98130b821a321bb29a209299084c3b2a091871788530eca82641aee124c3b2a091864184550eca68421cc124543b29a10863845150eca84621b0d124d3b29a0815d625180688488604a40a20e103e0e8) b2Z)
 (b2U 0x31aa80b18313ab322a29a091920854bb29a09063b60380a88448520890c40e103e028) (b2N b2Z
 (b2U 0x141951558588d4d04c908d042a5d94d0843b7a41c2141250c48610a08c816203e029) b2Z))
 (b2U 0x180c95d518a00d8508d1d89d5054c8425e194c50827844497856314209e109261d590c8425f9c2987654321097e689e6995048c2839827a86543120a0a606a1d9508c424e144987654123091250aa1d5908c424e124987564123091248a5e1950c842598c8a7865421308c630a5e1590c842598a8a7856421308c628b01508920c414226103e1c7) (b2N (b2N b2Z
 (b2U 0x106546760135464356423532210a0324224310508908940e103e009) b2Z)
 (b2U 0x2832a39a338ab99ab1ba09a111084c33aa18096c989112eca64083b158143cb299020ea550530eac68025a5d143cb42a1018e9b284f2d0a840276f4a0bcb2c1900a62c24380682490844940c40e403e0e8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLLRR : E19B.Tree :=
  b2N b2TLLRRL (b2U 0xec02a60a4c2870a86aea8e6e4d084264130eca8642033a914c3b2a19080cda4312cae862403328144b2ba19008cba0330eca8642032a514bc2b209180c99050ecb2862403221143b2ca19008c784352eca86420319845433aa18900c560530cae84620310b24c32ba11880c32c534aec84620308a24d2bb2091809a284f2cb4864202c4944532ca11880af24952cb0826402a09154b2c209810a4242ed2b468420248544352ca118808f1494d2b08264022c514b2bd211880c10c8ecb12864202f031604890b051819003e2e6) b2TLLRRR

set_option maxRecDepth 100000 in
private def b2TLLR : E19B.Tree :=
  b2N b2TLLRL (b2U 0x5601748075134664253741885346722312096875431200ab2925a1d50c8402aca287965432100e72121e5950c48039c8287965431020d92061da550c84024444876954312009110a5d96108c4016424976584213005908a259d50c40813384896754301204ce0aa1d950c8402db04a8765431200b6c0a61d950c804392a498765430210e4a8a9a1d508c4038a84a6875421300e2a0a9e1950c40834281a6785432100b091299e150c4802c242a5876423100dc892961d9084c037222789653421006e621aa5d508c401a1846a9754213006860a169d90c840110a886957432100422921a55d0c480108a2c11440b08d003e385) b2TLLRR

set_option maxRecDepth 100000 in
private def b2TLL : E19B.Tree :=
  b2N b2TLLL (b2U 0x115c598114e09194d451e1cd8591e48c4821e5950c480194a4879654321006528a1e5950c84018ca187965432100612121e5950c48018482879654310205f2061e5950c48017464879654321005d18a1da550c84016c44876954312005b10a1d9650c84016424876594312005908a1d9650c40815c219876543201054a9261d950c084152a2a687542310052a129a1d5084c014a82a587642310050892961d9084c014222896754310204e6a225d950c804131a4897654302104c689e2594d0840129886a9754231003a611aa5d5084c00e98279658342100484a1e59610c8401192479658431200464899e5610c840110a875a6842310042291d69a1084c0108a275a684310204028595e610c8400f8687569843210032191d5a610c4800c862c11441a08d003e465) b2TLLR

set_option maxRecDepth 100000 in
private def b2TLRLLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xcae404c8a04a8c62a66282864130eca864219ca60c4bb29a100e7a90330cea68241b2e214c33a9a0816cc88330eac862059e180bb4c29a0815cb18381288428544940c416403e0c8) b2Z)
 (b2U 0x60546703450578154365273613224107986543102665206619d4d0841fe448986754320166710661d950c84194321a856732410a12c1269d590408e84301985763142075e912615d90048d5e241a76584210357488625d5904c81f318479856403125fc6062959d0c481f21287a5684132060048708502848a20a80e203e1a7) (b2N b2Z
 (b2U 0x506167260355254534432143210a0522228304520904940e203e009) b2Z))
 (b2U 0x601550713753358126476247423241098765432107a58065e1950c841e8c81a8675421307a090a9d960c9041e8224a8657421306ee889ea19504c81d1184869754213079030a5e158c9041e40a4869573214078628a81444860c414416103e127) (b2N (b2N b2Z
 (b2U 0x328b8132a823239aa239b2190990844b3aa099071c88930eca8462191612543b29a09071249152cea84063cbd21543b29a0906b945150eca64281b1511453ab2180969c25180681488608a40a80e103e0e8) b2Z)
 (b2U 0x30a1833ba330a9baa2a1a99120904bc2b1a09064090384282448604a20b08b003e028) (b2N b2Z
 (b2U 0x360560571357647642142524310c0344242448604a21280e203e009) b2Z)))
 (b2U 0x3a3122b0b9a9232389c21ab1a918900843b4aa19082208850ed2a8640288220c3b2ca190821f8450ecb28640287e10c2b4ba118821c4890cb2e8246086121432cba0901a18482b0d2e86420870a4342cba1098218284d0b2e84206860a0b2c4b9a108217190ad12e6482085c6232c4ba1098215184cb12e8420685460e08a09241d007003e1c6) (b2N (b2N (b2N b2Z
 (b2U 0x11b2bb0b021baa399a32a0a9910843cb2a190871f9032f0ca864036f610cc3b29a10871d64352eca86205c7180d43b2a188161a44352d0a68421b88a0c53b2a1810dbe24380a84450510910c80e203e0e8) b2Z)
 (b2U 0xca2c0a2a8ca868eae290864462412f0ac62841706424b42ba09905bf8492d0ae824616f611533ac219085c245152eac86241634944d32b980a156c2452cf0a8462164c3253b42989205590c580688448608a08e08b003e108) (b2N b2Z
 (b2U 0x1c808d440d499119504d048c261d950c843b5c419876534102ec0c05da6150c40ba80c1c0541248428510990d115003e069) b2Z))
 (b2U 0x188c1185948c9e1155d214dd504c842619d50c482564429867543102959106619d4d04818cc229867534102633086619d50c806552a29867543210954a869e1950c48252a82a78654310294aa06a1d950c481eaa22a8765431027aa88625d950c48243182897654310290c60661d950c482508c29876543102942306a1d94d08417a8a2a8765342015ea28702508920c412416403e207) (b2N (b2N b2Z
 (b2U 0x607505166453725463314243210c0940641290490540940e403e009) b2Z)
 (b2U 0x1230ab390322a9a23289a19084c3ab1a090690c0530eac68205a3f00cc3b2a190868e904f2d0a8624195ca14bc32a189053a18541224430620a21321a103e0a8) b2Z)))
 (b2U 0x2982b0b8b84322ab439221b2193a1189054c32a19081c17412ed0a86402549c14bb42a19081517032cf0a8460270191543b2a10981bf60550eca862046f980cc33aa11881bd55130cea864026f15153c32a19081bb5114d0ea842606e9415343aa10819b950350eac864203d5145343aa10980a34452cf0a8642054ce24b3c2a11809543852ed0a86420638d24bb42a19009903450f2ca648205ecc23cc32a1098162304f30ca8420655cc0c3b4aa11881ae288f0d2a8246069ca14c2bb211880c624912ace82460314913b44a9a1081ae190ed12a84620698623b44aa10981a51850b2ce684203185442cb3992081121490b2ce842602f451604a1124230a5003e3c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x204caead0808ca286e6c486a6424130eca68241bce90c4bb29a010ef2a0330cea680436ee10cc3b29a0906f5342f50ca68025bc4c0cd33a9a010d792432d14a68241b7c60cb53aa189057314382242450604a413214803e108) b2Z)
 (b2U 0x2891281aa30bb92a9b1a218904c3b2a190855691130eca8640355640c4b3aa11885442890f2ca6824153064434ba9920853a18944221424610a41309a203e0a8) (b2N b2Z
 (b2U 0x55016047554364635413232210c0344241428610a40a20e103e009) b2Z))
 (b2U 0x165675154664730542823944233210a8675413208412a2a19d508c420aca1978654321081922261d950c049c648198756432107d10a261d590c805ef421987654312084099261d950c8420aa61a768542310818912a19d500c49c6241a8576423107d0892a15d908c05ef22198765432018564869e1950c4813b8a8978654132073429261d950c085360a1a7685431207341a25da1504c813b864a8675403214d8187015048a0c21481c203e267) (b2N (b2N b2Z
 (b2U 0x520241036765546384641353210c0544244441610a40e106403e009) b2Z)
 (b2U 0x264cc48ca206a428aa482866130eca682059b300cd3ac1a081653242cf50a6820594c60ac54ba188152e0c342251450684a211818403e088) (b2N b2Z
 (b2U 0x640547125367263561513232140a2122220c22610a41221e003e009) b2Z)))
 (b2U 0x471655721657204586373543241320987653421067750a61d94d08059d541987563421067348a25d950c4819c502897654310266f405e6194d08416b442798653420157d105e6158d084117c22a896534210454909ea1950c8419b1427a8654320166a505ea1590c8414112298a65432104de30b08488610a84c207003e1a7) (b2N (b2N (b2N b2Z
 (b2U 0xc640488eca24caa86a2862460d12ea68403ce220cbc329a08165d8430f4ca86205cd940bcb429a0816f528381284490620988d20c803e088) b2Z)
 (b2U 0x312b022a80b9a33122a18a19910843cab21009e089032f0ac8602581a1444b3aa189057129112cea6048352ca144bb2a1009dae28334eac68241804944d32b988215fb24580a82450510884c80e403e0e8) (b2N b2Z
 (b2U 0x18519495191cca15cd50c48c8425e158d040bb0a64c0342242442860c41441a103e029) b2Z))
 (b2U 0x1636531445126575363240422310a8765324109d0912a1d95084c270a4289765432109d052229d9508c426f14489765413209b450b904848a0a20c80e103e0a7) (b2N (b2N b2Z
 (b2U 0x760641565458134374543232120c0344244422608a40d094803e009) b2Z)
 (b2U 0x2bab2429229b02b10b218a1919084c3b29a0816b390330eca862417b130d3b429a0096b148330ace86421abd10c4b3a9a0816a52832d0ea8620563c60cc2bb1a0095840c381288442850c21481a203e0e8) b2Z))))
 (b2U 0x6ca90ac82ee8106c48d06eaa842446212cb0e86420423014b2c3a1900907c032d0ae8264041a414b3ac192081058492ceb082640382114abb42190089868550cea8642041181542bb219009036034eb0c864204092453b42a190810148530eca86420400c15434aa11880ef288f4b0c86240258a153ab4a11880ff248f4ad0842603f8915088a0a11180e103e1e6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x30292ab1212b9b389b09a219084c33aa10986d795130eca86241b46444c3ab219086a185130eac864037a210c4bb2992086782492f0ac684216e4544bc2b1920859d14981281450610a41311c103e0e8) b2Z)
 (b2U 0x101d98151d50d189d5d8990d448cc8425961cd048292c429658734102a4b106559e10c48292c229567843102a4b086a1d94d048292b02a876534102a4ac069e1590c48292a82a785643102a4aa0702510910941141e003e107) (b2N b2Z
 (b2U 0x10247456373565746542313210c0320a24430610910c80e103e009) b2Z))
 (b2U 0x1c1140d949d49ce1059d591d44c90481e2594d084204c82789653420180f205e1a54d08420344289675342016c6a8a61d590c841e52829875643201766a06615d90c841452429865734210670889e6158d08416d18276958341204e828b02508860c40b08c803e147) (b2N (b2N b2Z
 (b2U 0xa0ac8a6cc8ac82ae6c824826264130eac68403d26144bb4299020f4b4852f0ac60483d1d114bc2b21009f4a44381288482882c21481e003e088) b2Z)
 (b2U 0xcae220af008aac8ec66e86484624130eca86421952144bb429920862b4892ed0a642818e5214b3c2a0190d5f44930aec842615b5113cb42990a0651284cf30a684216346433cc29920855b18941241441610a40d087003e108) (b2N b2Z
 (b2U 0x54099814d09990d148cc5042a5d94c9007bb244a976543201ece8a2a5d94c9007ab224c0344251448604a40c216103e069) b2Z)))
 (b2U 0x572606723456106521354231340965874320156d80661d950c805549819756a432104f24a1e95a104c0937121857a6423104f231256a190c409370c18569a432014b01a1d96a508c052c064965874320149a186824a28a0d094423003e127) (b2N (b2N (b2N b2Z
 (b2U 0x1b9302081b22b9aa3932aa0918904bb42a1900f2e8832cf0a684035a610cb43aa190871e5434f0ca68403cc140d343aa1900e2e4434f2ca68403bc0c0cbc32a1810d4b14380a84490620920b10c403e0e8) b2Z)
 (b2U 0x20928a91812b0b223b1aa19084c3b2a18095ebc0330eca862057a640bcb42a18905b8290f4d0a82047670a0c34baa1009d3718341221430620a21321a203e0a8) (b2N b2Z
 (b2U 0x25023562416475153443210c0940a24430610a41311a103e009) b2Z))
 (b2U 0xd9414415958d150dd909084c842619d50c80617c4198756421309ab08a2595d0c40a6042198657423019548926195d08c0649a2189756421039a86065e15908c42680a4879564120399e28704504920c416116803e107) (b2N (b2N b2Z
 (b2U 0x1d8145500d15d9118904d4c8842619d50c807ac2a2c0322221430620920c216103e029) b2Z)
 (b2U 0x3009028b230338a229a12a299190853cab1a10869e50380a884844a08a0c416103e028) b2Z)))
 (b2U 0xa4e064eac8ac20c86ae8ce6a8622412f0ac84062762414bc2b210099d890350eac8624074591543ab218811d164352eca864206898254bb2a189019a60552eca8620466980d343aa10189494854d0ea8402652520d342ba101899c4454d0ae8402667110d43ab2181097524550eac860245d490d3c2b218109df1454f0ac8602477c50e08a21191481c803e1e6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xeac4ac028a06ea8ceec488266424112eca68241c2e80bd4329a0096f930382242450604a413094803e048) b2Z)
 (b2U 0x80c40e2aca8ce6ae86c84a266424130cea6842164300cbb529a08158148322221430610a40d094403e048) (b2N b2Z
 (b2U 0xd01944d59d11d9d0d5048c848261d950c843b29a1c0340a44430620a113114803e029) b2Z))
 (b2U 0x6506454716163570764257314332206a785431208c34225ea1504c8230a848a795412308c0505a9e54d0841439286a785324107324919ea55084c2300c197a85342107322a21ea54c9041438a4698a54213060418b10c90888c412418203e127) (b2N (b2N b2Z
 (b2U 0x10164574354566738524332120c0340a48448620910e08a803e009) b2Z)
 (b2U 0x4ca02a8a6a4c86ee882646c20f12ca862419ee40c3b4aa189067a8910ed2a864219e620cc33a9920858a48980a82430642a20a80e203e088) (b2N b2Z
 (b2U 0x3031232a99ab29920a1908604a0524224421620a21311c403e00a) b2Z)))
 (b2U 0x7035065145623564482677354123210987563421071780a61d58d0805c5601987654321071320a61d950c841c0a6498765432106fc98a5d618d04817124297586342015a09065d5a10c8418aa22895764321065450a5e1950c481160c2985674312049018a82448860c41441a103e167) (b2N (b2N (b2N b2Z
 (b2U 0x2ac2ca062c48a8ca4686446a2150eca84621cf8a24c33a990a073f285c8242448504940c80e103e048) b2Z)
 (b2U 0xa02e08c0a8ec4a48e66ac684264212f0ca8042789620d342ba109862744514eca62805878c24d33a980a15c928512cae82641874924532b9882157124542241430602a41220e803e0c8) (b2N b2Z
 (b2U 0x26551660455377634134342210a1120a28301510910c80e103e009) b2Z))
 (b2U 0x19500d15d98851d19d0e0dd44c8944261d94d0482154289876543210978c8a29d95084c27f30289765420319f0c061e59508c4246284a785631420480892a1d58c490149222798654213094450a29d94d0841f09287a856312405ec48b08504904920c80e103e147) (b2N (b2N b2Z
 (b2U 0x260254526536635314432109875634021ec32225e194d0843ad8c8c0540622430610a41309a203e049) b2Z)
 (b2U 0x303a30290298ba29a2b12091a19084c3b29a010ec4a0381244430610a08a80e103e028) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRLLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x48c40a68c2a8cace6a268624130cea86403b4a514bc32a19086cf90530eca68403b4240cc3ab1a0905e384530cae68241968914c3ab2189058b14581284450620a21309c403e0c8) b2Z)
 (b2U 0x645607512307545625433463124210897653421066920a619d50c8419a44298765432017e4c8a61d950c84286b029876543201a12c069da150c4817fa42a765834120602889ea194d04817f9827a5684312060248b04510848a40a40e103e127) (b2N b2Z
 (b2U 0x610156254627368135354243210a0524224421620a21221c103e009) b2Z))
 (b2U 0x61257516264024565454433213098765324107e741261d9508c0593501968754130264f20659e14c9041f9444967854231065110aa15d8d0805f8b08857a64320172e32308428508984d115003e0e7) (b2N (b2N b2Z
 (b2U 0xa68aecc8486ac42aac26628424012cf0a64281d09214b3c2990827404832ceb064821d09124b3ac1900a74044344240c44844c21481e003e088) b2Z)
 (b2U 0x2c0a8a0e64c6ce684a8668a4242130eac6820593240cc2bb2190864a4832ecb06820592d10cc3b29a08155430312cea682058c4a0c4b2b9a08164024380a88448848c21480e203e0c8) (b2N b2Z
 (b2U 0x610545263165435234342109785643021ec30a21e594d0087ba0c8c0544240c44610a41309a203e049) b2Z)))
 (b2U 0x456107652605745457236318321432098765423104dcc86a5d94c490136b02a9765430124d8c069e5950c84135a88a9856431204d48a2a615d0c48134a2187a56431204d0592699d4c50812e9449a675412304a450a6995cc5081339249a657413204cc48699d650c841328686875a3142048819302508982940c80a203e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x608a4ec08c4a2cac862a8462612f4ca68421ca141533c29a100f05483812844908c4c40d08c803e048) b2Z)
 (b2U 0x132b018a821baa33a231a09929084c3b2a1081db68832ecb08620561a144c3ab1908257b8434f0ac8260575d4244bab21900dc925180a824904908c0c08e203e0a8) (b2N b2Z
 (b2U 0x909d5004d95950d458cd048261d94d0087b6c289785634201eba2a25e15908c07b28a4c0541240c50610a41309c203e069) b2Z))
 (b2U 0x8c05d804c0555918954d15090c4225d95084c25dc82986754123097710aa5d950c84253a889a6754231094e51302508644940c80e103e087) (b2N (b2N b2Z
 (b2U 0x501455d0d6058d189914cc848261d950c843ab262c0340a44430610a40d094403e029) b2Z)
 (b2U 0x3100a2a31021b2992a298a11884c2b3a118869060912eac86421974c444bab21188680308ed0b286421558543b42c992085ea14982281490888b091816103e0a8) b2Z)))
 (b2U 0x3ab0338a9a810bb1a30c2a1c32a118a1043cb2a190818c90512cea864207915244b3aa11809e3545530ca6482078942543b2a11881db50550eca8460276540d4b3a992081ac48950cea846206912154bb2992080d744952eca82640301114c33aa11881e435130cea8640278cd14d4329a1081e231114eca8642076cc1453b2a19009d930334cea684206b0a44533aa19081a428534eca6842035c944d3b2a18900c0245314ca6842025c5444d329920809714930eca8642023051608a09185880d003e2c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2a3c2ab1822940bb31a28a1191884c3b29a0906b385130eca86403c0d3153b4299020f014852f0ca60483abd114c33aa11886dc28930cea84261bc8a14b43a9a1086ff1910d2ea64803bb0624bb429a100e650d12cf0a648037e0324b3c299020e020c581288482882c21481a103e168) b2Z)
 (b2U 0xae6a6c02ea0a24ea288c628c6484130eca862415d4e0bd4b2a1810d74302d2f0a860255b0a0bb4529a010d7318388681490890c414406403e088) (b2N b2Z
 (b2U 0x605140621415754276243531320c0540628310508984940c803e009) b2Z))
 (b2U 0x5099814501509d88d84d548d0c4255da0d0805d5a28976854213056c88a25d9508c4207184798654123071a609e5a14d08420714879685423106f8511e5a15084c1ba94286957324106aa2921a55d084c1a78a297586432106aa1a21965cc9041fb064975864132065c18b02521911141882c103e187) (b2N (b2N b2Z
 (b2U 0x1153062574325642453643106897534021ea4605a1e550c087a9141c4340a48448510940920e203e049) b2Z)
 (b2U 0x2b82a0309aab3a123929a12188990543ab1a010e776034f0ac862416dce24c52b1a009605303812884888c2a092812803e068) (b2N b2Z
 (b2U 0x1092812a29a320aa1909860290314214310510984d114403e00a) b2Z)))
 (b2U 0x21736641524064556645543213089657413206d540a2595d08c05b4d0195876423106d128a5a15d08c05b3c8487956423106c520a5a15d04c09b348187659413206cb08aa159d048c1a6b028675a4123046228b04450520984e412403e127) (b2N (b2N (b2N b2Z
 (b2U 0xa0c406c04ae24c88a6268842612ed0a86421cf6244c3b2a190873a882f30ca86241a06143cc32a180965b84330cea86043b6d20bc532a1081f3530384282482610a90b10d003e0c8) b2Z)
 (b2U 0x8a2bb3b229b834213a9aa1919084c3b2a1881618c0330eca8642155930cc3b2a188161648330eac8602585110c4bb2a18815672830f2ca6820559c60cc3b2a188153d0c344244442848c21481a203e0e8) (b2N b2Z
 (b2U 0xd4c999d14dc55054910c84261d94d040bb1c21c0541244450610a41321c103e029) b2Z))
 (b2U 0x9808d4558d1908d154c504825a15d0840e18421a7865423019eea129e1950840e7b281a79654301270630704544920c41311a803e087) (b2N (b2N b2Z
 (b2U 0x941055d0d2058d949914cc848261d950c843b0262c0340a44430608a40d094803e029) b2Z)
 (b2U 0xab20b8210bb29bb1a2baa1199084b43aa10986b04852ceb064821ac1124b3ac21098616444f12ac84603a7cc244bb2a10986b828512eac84621adc9244bab210986b424540641444860c21480e103e0e8) b2Z))))
 (b2U 0x2e80ac204ea6ca4ae48e28c4686210ed2a864205462243b4aa189015188530cea8462050d824c33aa10981436052f0ca684204a5445343aa11880e65094d0ea84260399413d2c3211880cd248f4b0c842603349133cac1a081123150af4d084602468522bd342101891a144aed30682043cc342c34ba11808a10c8b0d2e8406228431621a11241281c103e1e6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x1822b3839a1438b31ab2b8a29190844abb21009e9559112cae84027b55544c32ba01896d85492f0ca68421af5444bc2b192086c750930cea86421acd244bb2c218906184512ecb064821acd1244bb2a09906a330912eca824617d8c14bc32a18906cd1912f0ca82461a08614bc2b218906c91512f0ac82641b38524bc2b2091866414580a844818890c18816103e1e8) b2Z)
 (b2U 0xa92b0b80a31b121a9219a28853cb299208544509512ca8426150d40d3cb2a190853a4914d0ea846034dd20cd33aa1908532291486444446048c0c80e203e0a8) (b2N b2Z
 (b2U 0x15067046534743653435212210c1140648422620a10a40e103e009) b2Z))
 (b2U 0x85418c590d885495114c85021e595080c60ec828697542103828a07045108c2d08d20d003e047) (b2N (b2N b2Z
 (b2U 0x105450312462765654263413520c2140641308542910c806803e009) b2Z)
 (b2U 0x102ec880ac20a6aec24c68a6842640f0d2a860439922444bb299020e6260512eca8604396cb0bcb42a1018e3e284f2d0a840278b4a0bcb2c1900a561242ed30a8406367c613b4c2a1009d671830cb2e6802595034432cba1009d830c380682490844a912818803e148) (b2N b2Z
 (b2U 0xc4d941495910d949050c84261d590c843b24219876543012ee45065e194d004bbb0c1c0944241448610a41311a403e069) b2Z)))
 (b2U 0x1d851458095d5d911da0950cc90c84261d94d084142d42897563412060f40a25d58d0409835017986534210473109a615cd084174c229a7563421060ac0a69d58d080582301a796543120606a0aa6158d0841532229a7654312060450b044904a0610940e103e147) (b2N (b2N (b2N b2Z
 (b2U 0x8138b182b12b2a29a2921a1884bc32a1900f3550350eca86421c7924543b2a11887194894cf0a82461bd120d43b2a190865845150eca8462173512453b2a190870229180a90c888a0c40c20e203e0e8) b2Z)
 (b2U 0xca8ac084e0ce6268a8a4284664212f0ac86403798e13cc32a1018dde30512eca682415c0a444bb2a109858f28512eac684216b49443cb2a11885bf1890f2ca842617406143cab211885ee14941240c50844c414426103e108) (b2N b2Z
 (b2U 0x40505671436462543125334210c0341248448604a21180e203e009) b2Z))
 (b2U 0x5915085d144d991950d480c8c84261d94d08427428898765432109c2a0a259d4c90427414489675423109c250b90484890940c80e103e087) (b2N (b2N b2Z
 (b2U 0x261101424635563542543108796543210ebb2065a1d50c843adc41c0541214321510940c80e203e049) b2Z)
 (b2U 0x2a33b022b22838a2a19ab099118904bc2b18a106a69092d0ae82641a92125342ba18816974514f0ca68205a9cc44c3b29908262f3032f0ca64803a60624bc329908259818380688448608a08b10b003e0e8) b2Z)))
 (b2U 0x3828933010baa028ba1aa932339a1990844bb2a18901f890530cea826407e2214c3b2a190820e84530eca864206459154bb2a190821060552eca8640282980d4bb29a10817e51152eca864205a14154bb2a190810e45152eac86240411114d33a9920817e28934cea846205a0a14d33aa118810e24934aec8264041091604a10940c80e103e1c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x31a02b023bb19c0b2a2b90aa119084bb42a1900f0648380a88488888c21481a103e028) b2Z)
 (b2U 0x280b883b129823ab292b39a1219084c3b2a19085afc0330eca862416a9514b53aa18905ae50321221428610940c816103e068) (b2N b2Z
 (b2U 0x488058dd9590590d509054c261d950c843b41c18a76540123ea8606699d50408faa1419876542130eb430a61d950840fa90c1c0342248464608aa12812203e0a9) b2Z))
 (b2U 0x141c40d1d81498dd5120dd1950c8484225d950c84244621978654320190f80661d950c841e9c2898756431025cb08661d950c48225a41a87564231077c89261d950c481662217a9654231090c611e69950c842429818a7653421090252229d950480e3d9418a756432105f44a229d5904c81f11248a756402135dc48681490888c41440e203e1c7) (b2N (b2N b2Z
 (b2U 0x61710630765425543543243210c05412482884a0520908e203e009) b2Z)
 (b2U 0xc8a610ce0c2e4c4a86a6826a448210f2ca86241a019244bb29a08160e60380a88484850940c40e103e048) (b2N b2Z
 (b2U 0x302921b12a3198a3289218601a09209882884c4684a40d003e00a) b2Z)))
 (b2U 0x1459501d45891da0c609590d0c8c84261d590c481d4602987564310275180661d58d0481d3c82987563410274f20661d590c805d19c2987564321074670661d94d0805c09a2987653421070268629d58d0481d01828a75634102740606255d8d0841cd14289576342017345062595d0c8419f922896574320167e4865e194d0481600c297865341025803065e1590c481cc0a2978564310273028682450850c214826403e247) (b2N (b2N (b2N b2Z
 (b2U 0x328232b9b29238aaa1a09910984c3b2a19086d238952eca86403becc0c4b3a9a1086fb285812844908c2c415124803e068) b2Z)
 (b2U 0x2a832030b9aa133b21b9292188990543b2a1900e346034f0ca684215f0d153cab1a10860430380a844908c2a211215003e068) (b2N b2Z
 (b2U 0x456707102653464763123352410a0920a28301520920c40e103e009) b2Z))
 (b2U 0x15005d81d414d85099550cc9084c225d950480e66481986754213099910aa19d4c904248a448a7653420192262304504620a88b08d003e087) (b2N (b2N b2Z
 (b2U 0x124526150253761562414330c1140a50c50682a111818803e009) b2Z)
 (b2U 0x303138a12838aa2ab22a11998854b2b9a10865a6054f0ca8640367940d432b9a10859d445822884c2848940c416103e068) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRLL : E19B.Tree :=
  b2N b2TLRLLL (b2U 0x37564717042630681241765275321430a7856412300fca8a9e1590480c3f2a1a79654231008ca129e595084c022a82a79654210308aa069e561040c817222a79584102305c885ea195084c03f1c27a865421030fc705ea5590c840231887a9564123008a609ea5590480c229817a9854013205c509ea6150048c1714198765432010fa38a61d950c8403e8e176a854231004e3119ea15048c0130c267a854120304c3059e9610c840138a876a584213004c289da9610840c130a198765421300f218a61d950840c3c861c914924831003e305) b2TLRLLR

set_option maxRecDepth 100000 in
private def b2TLRLRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2b828b192b1a93aa1a3b2189120843cb29a0096aa50380a88484850940c416103e028) b2Z)
 (b2U 0x1418415d180dc95d4d0d9d908d084842619d50c4825a4429867543102969106619d4d048188c229867534102623086a1d94d04825a282a876534102968a06a1d950c48188a22a87654310262288625d950c4827d18289765431029f4606a59d4d04827d142a9675341029f450629d950c482849228a76543102a1248702508920c41240e403e1c7) (b2N b2Z
 (b2U 0x601530152476167653234451320c2120622302510984a812803e009) b2Z))
 (b2U 0x15c10581189c118d5514d89d4c84c842a1d58d0481f1e02a8756341027c580661d58d08419f52289756431207c340a25d590c409f050198657432105b708a9e5950c481efa82a687543210458909aa1d50c841911427a8564321052848a444506108c0c20e103e147) (b2N (b2N b2Z
 (b2U 0x6ac0ca8c0e2e6ac84a8628464a2130eca860437fe40c4b3a9a010dff88352aec6840390520d42b3a1900e4044334eac86403904c0c532b9a100e4024382288424604a40a40e203e0c8) b2Z)
 (b2U 0x30b81aa021bb12a1ab32ba99209084c33aa1018e124852ecb064803919124c32ba1018e13444f30ac84621774c244bb29a09064229112eca842618fca144bab1a09061925112eac846218d89244bab2109862e24540641444860c41440e103e128) (b2N b2Z
 (b2U 0x50461054626647362214335210c0344244442608a40a40e103e009) b2Z)))
 (b2U 0xaecec06a86ceac8484e6aec84628642130cea84260896214c33aa1081a2588330cae84260896114c32ba1081a258432f0ca6842089d4453c32a10982265054f0ca8420689940d433a9a10822349130eca86240879214c3b2a188121e48350cae6842088d144c3ab2189021e44530eac8620487910e04a11241881e003e1a6) (b2N (b2N (b2N b2Z
 (b2U 0x2831b02a33209bb9a31b92091a890453b29a100f2430382281490620a113094803e028) b2Z)
 (b2U 0x93b040bab2a2ba12431aa1918904bc2b21810dd19032d0ae6804374210cc3ab218905cc4c34f0ca6824171520d33ac1a0095ca44352cae6802557090cc3b29a010d580c381284450620a08e20a803e0e8) (b2N b2Z
 (b2U 0x166250325267314246335410c4341244450604a41241c103e009) b2Z))
 (b2U 0x63711065764043682743752642532109768542310959112619d500c4a4d4419857642310715092619d508c058dc219867541320970aa2619d508c425baa1a786543210968a22a1d950c04a59281a8756432107d88a2a1d590c4098b2218a7654012395e6065a1d4d0842408c8a67853241093e3125a1d50c8063d8c1978654312060c2a29e19504c81f20a4a87654302160028701508920c112816203e227) (b2N (b2N b2Z
 (b2U 0x1808dd45415094d05150c48c2259d50c807aad0191110a18308520984d114403e029) b2Z)
 (b2U 0xec20ca90a808e6ca4ee8c468a642130eca86241a4f00cc3b2a190868e4c930eca86421a2d314c3b2a188161548341241448860c41441a103e088) b2Z)))
 (b2U 0xc6e0a4802acc4e70aa68ea8684262130eac8620470210d3cab219009d85094f2ac8602475d40cc3b2a19081d135130eca86402734d0bcd2b21881196310f30ac86042678c13cc2b2188119330312eac8620460c94453ab210819792432f4ca680244986453cb2a18090e31832f4ac682045fc544bc2b2190095d1492f0ac862045a450e08a892418826203e1e6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x182b21381312b0a21a8aa118984bd329a0906fb5114f0ca86241bd52453c32a10986e948550eca86025b6d20d3c32a18905444514f0ca84261675113d432a1098700285842844828c8c10d08d003e0e8) b2Z)
 (b2U 0xa02c0e82ca8ea28ca70c66846442130eca648215a30244b3a9a108567a114f2ca84261595414ac3398210d5f448ed52a84261570612c4b3a189055915120628422620920c216103e0c8) (b2N b2Z
 (b2U 0x50105454637436263431262510c0544244444610a051816203e009) b2Z))
 (b2U 0x15c98195158d90105d498d04c4c8261d950c84218462967854132085b10a59e150480e17441986574312072108a619d4d084208b08986754213071cc0a6159d0c80600928895674213064c48a1965cd0841d1868865974213055818b02510910a85281c403e147) (b2N (b2N b2Z
 (b2U 0x65110260765246543342453210c1140a28290482610940e203e009) b2Z)
 (b2U 0xb013a89228b22b31b9a9221884c3ab2189066d60550cae684039cd80cc3b2a19086725454f0ac682416c54153b2c218905b74454ecb0862056e110cb42ba1890532145812884c1850940c416403e0e8) (b2N b2Z
 (b2U 0x605471642675426541345122130c0942240c50844c41441e003e009) b2Z)))
 (b2U 0x501602585463418757214467432132098765432106b53065e1950c049abc8179685403126af1069e194d04812d28897856321404e4a09e9a14c50812d14479586312404e450a25d950c481a28e8986754132068a391da2550c8416a8c867985423105aa311da615084c1810c2769854210357a3059e5610c481410a86795841320640291d96610c48190068765984132050419302508844c852819003e227) (b2N (b2N (b2N b2Z
 (b2U 0x103b01883122b2a2a1a98a10984c3b2a190873b882f30ca804279be10cc33aa09186fd48530cea80643b8d20bc532a0811efe30381284482620aa0b20d003e0a8) b2Z)
 (b2U 0xace4c0a8e08c26c84aae62866442130eac6824183a80cc32ba1810e0c84350cea864217e120d432ba1900d3e442f34ca6840382cc0d433a9a00954928384242448604a20980e203e0c8) (b2N b2Z
 (b2U 0x530647067413665345135422210c0940644450844a40a40e103e009) b2Z))
 (b2U 0x734237462561034561983652143078956430218b1089e25590c40a39421a9856432018b0892a61590c04a392219a756432018b049269d590c04a3912187a56430218b028a1e9590c40a390a198765431026bc18704510988d094818803e127) (b2N (b2N b2Z
 (b2U 0x53650620615452734142343210c0940648282490540940e103e009) b2Z)
 (b2U 0xce28c024a4c0e828a668aa64862412f0ac86043ae640cb42b9a010eb78434f0ca6824199920d342b9a010dca4434f2ca86421814c0d343aa18095ae18381284450620a08b20a803e0c8) b2Z))))
 (b2U 0x8ac0a2e808a2eea684e8c2d07246264130eca864205021154bb2a190814464552eca8642050d90d4bb2a190814260552eca8640250580cd33aa118813555134cea864204b15154c32a190812551152eca862403894154bab2190810b45152eac864204191154bab219008fc44352eca864204d4b254bb2a118812c2c534d0a84620494a24d33aa09900e228534aec8462042c924d2bb2118810624534aec846023f090c54ab21908092151512ac846203b4524c3b2a190809114514b2c864203b434542cb211880920c912cea8462024431604a113052819003e326) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x3b28339081a33aa2b122ba099190844bb29a1086ce8910f2ca864039fd9144bb299020ec46050f2ca64803b09424c3ab1a1085ca4512ceb0648214fd124bb2c190a0586444f2d0a84261818a144b2ba1018e0224580682482860940c40e103e128) b2Z)
 (b2U 0xc02ea4e0a26a68aac8e4c8648246134eac682414bb20cc3ab2190852dc02aed50684214b220cb3d42189052c48341218282450684a80c803e088) (b2N b2Z
 (b2U 0x51424663543758763654123210c0344244442848c21481a103e009) b2Z))
 (b2U 0x501440dd5909149985cc94d0c42619d50c84207444986754312081d10aa1d94d084207284a87653412081ca0a29d950c841fb1248a765431207ec48a29d950c8412c0a48a765431204b028a699d4d08412c0649a675341204b018b10d08920c41241c103e147) (b2N (b2N b2Z
 (b2U 0x603120166575451456542341320c0342248288448684a806203e009) b2Z)
 (b2U 0x3a8aa8338a20b3b29a41a19118904bc2b1a010e609112d0ae8624197e14543ab2180959c389134ac628418bcc24533a99200d7428912cea82461948a14d32b98a1055b2492d4ea684217006453c3299200d6218981280c50610a41308a203e128) (b2N b2Z
 (b2U 0x8594815914cd9150c4d08425e1590c087b6c289876542301eea5125a1d4d004bb98c8c0540642450610a41309a203e069) b2Z)))
 (b2U 0xc191d50085c0d15d8dc8d50c85584829e194c49016fe02a7865430125bd806619d504c816ec4498675412305ad10a6195cc50812e42497a56432105b8a069e1590c4816da2898a65413204a031288488608940b08a203e107) (b2N (b2N (b2N b2Z
 (b2U 0x2b192ab180ab1a1a38a1218904bc32a1881733c0342242450620a21311a103e028) b2Z)
 (b2U 0x2c4a0c40a2a6c4c82a482866130eca842617c7014d42b9a0905a8250d14ea628416a0623543aa190852b0d1134ac628414ac324c3b2a109855a0c541250c50682a211818203e0c8) (b2N b2Z
 (b2U 0x620465507413746326143532210c0522220c30608920c80e403e009) b2Z))
 (b2U 0x1065706154752545436832742433120987654321088b1a21da550c84272c4898675431209c9105e25950c8420342889765432109a498a5a1d5084c250242987654103286c9065e158c49013c2227a865324108f4512259d4c49022f942768953421067a1a19e25508c412406467895421304b818b02510904c20d08d003e1a7) (b2N (b2N b2Z
 (b2U 0x63550230165265543142643210c0340a28290490610940e203e009) b2Z)
 (b2U 0x32a03b0aa2a3b1b1913990a299083cc32a188169c30341241448860c214826103e028) b2Z)))
 (b2U 0xa10e240ca48f06b08c8a28c66c2460f12ca8406268e413c4b2a10099a39030ed2a846206822243b4aa10189988850ed2a8402666220c3b2ca18900e98450ecb2862043a610d43b2a10189e460550eca8402679180d33c2a10189884854cf0a8402662120b54baa101895d304d52ea84026574c0e08a20a90b40d003e1a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x30a0a8323390a19aa11a9a1084c3b2a1900f11c0330eca68241782143c4b2a190870d19144241444610a41311a103e068) b2Z)
 (b2U 0xa02c08e2ca8ea26ca8c6e8646442130eca648216830244b3a9a10859fa1112eca864036695153cb2990a05985052cf0a648215b5124ab3c20819587444af30c8624164c542bcb42091855814520621430620920c216103e108) (b2N b2Z
 (b2U 0x98c815055518d5450d048c25e1950c807b3c81c0544214304520984d10c803e029) b2Z))
 (b2U 0x76302546237061523445341231509a765432108ecc0a69d950c806379889a765432018d260669d950c8054e128a6975342018da32304510944a413094403e0a7) (b2N (b2N b2Z
 (b2U 0x60641547465353573514232210c0322228422620920c216103e009) b2Z)
 (b2U 0xc02402a46a4e8c628c8a66428130eca864219c260cc3b2a188167f90312cea68241a062444b3aa180967988312aec860259d580bb4c2a180953718380a82430510990d115003e0c8) (b2N b2Z
 (b2U 0x1119a128ab28a0a9920604a0530614308520988d215003e00a) b2Z)))
 (b2U 0x6524730265547662454134112306789541203727105a1d6504c81c94226875941203723085661d8c9041b3984589674210364e605619e4c9005c092458679412035564855a25d08c05518c4568974120348230702508920d095407003e127) (b2N (b2N (b2N b2Z
 (b2U 0xc2c80a2e0a2e8ac6c8e64468a6420f12ca84027cf1943cb42a009973b64530eca86421c71844c3b2a109871b6052ed0a86421bfd244c33aa19085c845130cea82461a5d113cc32a118872d308f30ca82461c3cc144bb2a190869925112eca826417089244bb2a09185ca24581280c88884a40a80e103e188) b2Z)
 (b2U 0xce8aa0e288ca08ac6ea68642462412d0ea864218b300d33c2a189062b48342241450608a40d086803e048) (b2N b2Z
 (b2U 0x36262502654654541432130c2120a24308508988d095003e009) b2Z))
 (b2U 0x75273016504754636544326431212097865341209e912261d950c0867144178965432108110a21e5950c805fdc21987654312098ea869e1950c08680a81968754213090290a61d95040ca30241978563124060c88aa1d590804d6ba217986543201886605e25950c841cf0a8879564021351828702510904c20b20d003e1a7) (b2N (b2N b2Z
 (b2U 0x225013465265466135431208967534210eb6522259d508c43ac144a0521220c30620a21311a103e049) b2Z)
 (b2U 0xcaa02cc8e08a68e6504ca8426642130eca86241a85324bac31a100eb248380a82448860c21481a103e048) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRLRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xa8ca0a6cac82a64c8246846210acf286205b5610c4bab192086ca3090ceb28462178052433aca091868b145812814888a0b051816803e088) b2Z)
 (b2U 0x115981511d4c591d5185d8d484cc4825619cc90428dc849586740312a3120655da100c4a8f421a857634210a36c22a15d90c04a8c301a758643012a3c90701510890a41121e003e0c7) (b2N b2Z
 (b2U 0x16024564377576435534213210c0321224422610940c80e103e009) b2Z))
 (b2U 0x145809409d511855519c610c84cc215da508c41f8c24867594320164b0869d5a50c805f8a28a76594231064a88aa15a4c9005cb924a9658432104d0489d61a4d0841cb8a876958423014d028708508984d054207003e107) (b2N (b2N b2Z
 (b2U 0x302182a29b0b13192b2988a9118a04c3b2a1908748c032d0ea86403d1a20d342b9a010f4644340a44430608a41241e003e068) b2Z)
 (b2U 0x1a030829329a1c392aa32a0919084bc32a1900e5090330eac864217d530cc2bb219086494832ead06840393910c4b3a9a0816322832d0ea862055a460cc2b39a08153f0c380a88448848c21481a203e0e8) (b2N b2Z
 (b2U 0x184c419c955150d50890cc421e594d0843bac81c0544224321508940c40e203e029) b2Z)))
 (b2U 0x261475157360254671465343210987564312054980a61d58c904151d04987564132054540a61d5904c0950d01978564132054120a5e15904c094fc8179658423104ec4929d965048c134122a57684132053c28a28428620a11309c803e127) (b2N (b2N (b2N b2Z
 (b2U 0xae8aca0c28064cea8c4ea4682264152eca86241cb580d3b42a18907053494ed0a86421c4cd14d432a19086f030380a844908c2a212215003e088) b2Z)
 (b2U 0x2ba280b2031baa12b1319099a108543ab1a010dde603812884884a08a0c10e103e028) (b2N b2Z
 (b2U 0x50651456374556436413232210c03412444424a08a0c80e103e009) b2Z))
 (b2U 0x357015054435646352674213210987564123098d08a6195d08c0655a248a765432019886225e1590c806610a8789564231097a29304504920c416116103e0a7) (b2N (b2N b2Z
 (b2U 0x650561754540436435423132120c0340a444506208a0d08c403e009) b2Z)
 (b2U 0xa2cca20ec80ce6aa84a64686824112eca68421a6e80bd4b29a100e9630320a24430620a213094403e048) b2Z)))
 (b2U 0xce8a028c80e46d04caa48c8a4266210ed2a8462070222344baa188114770930eca684206558444bb2a190819260912eca8620467580cbc32a190818b508d34ea8460278cc234d3aa18901e4304d0f2a680247bca43d34aa11881de288f4d2a8426077ca12d3c32190091c250d4f0a8460244492622a21221280e103e1a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x32b02a2823b0a329911ba899211884c33aa081970648530eca62049c0520cc3b2988216b144530eca6204985d10c3cb2a1180efa30912cea84621b9ca244b3a99020f0428530eac84621838924c3ab21018eaa24581280c828a0c21480e803e128) b2Z)
 (b2U 0x6a0a40c8c8ca848a684226641822884c2642a40a40a403e008) (b2N b2Z
 (b2U 0x2051125764146646435321309876540132ecb20a259d50408fb2c41c1141218310502990d414203e049) b2Z))
 (b2U 0x675150174036465281676453423231098765432108a588661d950c40a28e0198765342107810a261d950c40966c2198765432108a099261d950c84227a61a768532410898912a1d950c8062524197865314207728925e19508c05652218967531420882511e5a150480e1994187a653412088e3221e5950408e1e0c1978653421066a1a261d9508c415f064978654310256e18688484884c21481a203e227) (b2N (b2N b2Z
 (b2U 0x61360144675435514524231320c03212283025107049806803e009) b2Z)
 (b2U 0x220ce6aa0c8e8468c8a484a646210f2ca840639b99244bb2a0190e3c60912eca804639118143cb2a1810e345110f2ca840639dd414bc2b21900ddb45130eac846039a1123cb42a0990570288f2d0a842616b4a144bab21180e6524980684484844940c80e103e148) (b2N b2Z
 (b2U 0x132ab0a132a28a1a18918601a2120a14308520988d094403e00a) b2Z)))
 (b2U 0x134266547105327156245243130865794310269f08695a5d0c409a7a417a96543210674622a1d5908c41af984a87564120363c606a595cc90052c124a8657412034684861a5d4c90052c0c4968754120346830702542920c415106803e127) (b2N (b2N (b2N b2Z
 (b2U 0x31281b8b381b21a2a2392a0a9910844b3a9a10873864930eca86241ce1914c3b2a18816de60382288484884a40a40e103e068) b2Z)
 (b2U 0xca220caa0c6eca84ca68846648210f2ac82461882414bc2b2099061f84950eca864218652444b3aa1180d6e28912eca804636a4a14d3ab19200e1b24980684450508888c80e103e0c8) (b2N b2Z
 (b2U 0x25107505613647764213454322089a6543120edc591ea594d0843b70e2c4340a44450620a112418103e049) b2Z))
 (b2U 0x181501194191c919c514dc8d484cc481a25d50c84271c4889765432019af105e25950c841b7c2887965432016650869e1950c08657a8189765432109a269225d950c842691a179865324109f4611e619508c067c9817a86532410872511aa1d50840e1a1417a8564231059249229d590c4095d121789654321052c2a1e259504c814c0a4879564021347e28702510904c21310d003e207) (b2N (b2N b2Z
 (b2U 0x55061063565246453413223410c0344224422608a40c40e103e009) b2Z)
 (b2U 0x383282a011ab3a2b23aba211899084c3b2a19086c0c0344241448608a41140e103e028) b2Z))))
 (b2U 0x832831ba8c29a02b92b3a1ba132119084bb42a190098e8c52ed0a8642063a30c3b4aa189018d8850ed2a8620463620cbb2c2109816d8452ecb0842065b610d433aa109818960550cea8420662580d343aa19081815114d0ea842605dd415343aa10819775032cf0a6842043d1452bc3210980b94454af0c842062e510c3b4aa10981842850ed2a84206610a0c33caa190817d1910cf2a842605c461433caa10819711830cb2e684204343442b4ba10980b20c50ad2e842062c830e04a11241281a403e2c6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x321302a2a3b0a3219b9289a991085433aa19086eaa4312cea86241b9e80cc33a9a010dfd8434ed2a68421bb120d3b429a100d68442f50ca68025b88c0cd33a9a010d4824382242450604a40a40e203e0e8) b2Z)
 (b2U 0xca68ae2ce8a04caeca86428642612d0ea8642153f00c3d329a100d49503422484426088c0b08c803e048) (b2N b2Z
 (b2U 0x657107506355454346432123210a0320a28310508920940e103e009) b2Z))
 (b2U 0x6025546530654125427431432310976854132084710a1da5504c0a12c41967584231083308a59d610c80611421956874231054888a19e550c842058c876895421306fe30a561d90c805ff0a885967421306c228b04510908e052816403e127) (b2N (b2N b2Z
 (b2U 0x65120565466537543342143210c0522228310482610940e203e009) b2Z)
 (b2U 0xc6c4aa2c4c68b02e884a62860d0eb2684034ca10d3c2c9a108532444f4cb08640369c90cb52c219085a7145822a1490620b04c206803e088) (b2N b2Z
 (b2U 0x604604514255431254321308679534120ed50a219e550804fb9241c2140641444610a90b10d003e049) b2Z)))
 (b2U 0x2004c1945cd852091591d5cd1148c8425a15cc90418cc84968574130262f20659d6104c098dc21958674312055cd06a19d4d084188b08a85764320161cc069d6190c8058b24198765432105f46229e15908c417998498765432105dc606619d508c414b144975864231047e506a195d0c8418212897568432105fc48701510890a41120e203e1c7) (b2N (b2N (b2N b2Z
 (b2U 0x28312b2901230a9b2989a219084c3b2a189073291130eac86421a42145433a992087362892f0ca68421bf0644bc32992086e918981281450610a41311a103e0a8) b2Z)
 (b2U 0xb2b82ba3203a8b39ab1a1a1191084c33a9a1085fdc114cf2a80265655214bb529908256248330cae682057e9145342ba0109d87442f52ca840637f0c1452bb21081d5f24320628422608a40a40e403e0e8) (b2N b2Z
 (b2U 0x46012056425354463513234210c0340a44430608a40a40e103e009) b2Z))
 (b2U 0x1d8c54051c9959d01218dd4c9148c48261d950c8427646197685413209db106619d4c5081d44249857640312561086619d5048c1c21c2986754123070a70629d9504c827318489765412309b860a29d950084e6b181986754123092e58a619d5048c24c1619a6753124090c50a699d50084e3114189576314206a6492a595cc4901fa12289576420316584865da15084c2208c2a7865413028803065da14c850161862976854032158418701508920c415424403e287) (b2N (b2N b2Z
 (b2U 0x1098c9008c5955054d5084c261d950c807ae441c0920a14308520988d095003e029) b2Z)
 (b2U 0xc02a0a2e6ca4e902c6ca48644862130eca86205abf00cbb2c21810e1184350eca86421ab920c4bb29a0905952830d2ea6840360860cc3b2a19085870c344244444610a09181a403e0c8) b2Z)))
 (b2U 0x328b22b902ba283b41b20aa110a19853c2b218092135432f4b068024471444bd2c210188d15052f4b08402634140cac35218090ca442f50ca8620484ce0bcd429a08111c310f350a84602344c23cd42a10818d0302b314c86204328a0b454ba1018934184d152e840264ac60c353ca11809341490d4f2842064ac50e44a452418806803e1c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xe4a0a2ca8cea6a8e904c8626424130eca68241bd53253b4a9a10871748382242450604a40d094803e048) b2Z)
 (b2U 0x28064a204aae4c2c6a4628860d30ea8640357a20cd3b2a1900db46032d4b0682056a050ac53c9a08155a0c3842914885848a0c215003e088) (b2N b2Z
 (b2U 0x9808c5414d51919504d048c261d9508c43ab304c0340a42430520988d094803e029) b2Z))
 (b2U 0x54150995145e0d498d1890cd8421e594c90424848487965423019112062a5950c8064e9888a9654231092860a6a1d4c9006400c489a654231086e30a1e5590c8419f0a898a56423104bc29311510890c114816103e107) (b2N (b2N b2Z
 (b2U 0x601530157564621563432215430c0924211310542920c414103e009) b2Z)
 (b2U 0xa4c4e026e8aa846c8826a624130eca86205a2b00cc3ab21900d5684344244444610a41311c103e048) b2Z))
 (b2U 0x18145c05514991a1c4d5890d50c8c84261d950c085dde019786543201775206a19d5084c1dca42976854231059c9069d960c9041dca24a8657412306ec88a9d9610048d652217a8654132073e611ea19500c4945981869754213076430a5e1950804d628c197856324107642921a55cc8501d68a2978564210357228681444860c414416803e1c7) (b2N (b2N (b2N b2Z
 (b2U 0xc02a0ac40c8aaca86e6488642642112cea82641c262244b3aa091871688530eca6284188e124c3b29892064084552cea68205b9d24543b29a08160e45114eac6842177c944d3ab19200dde24984280c88604a10a80e103e108) b2Z)
 (b2U 0x3029180b02a33b121aa31a09a9108543b2a1900e3c60380a84490510890a80e103e028) (b2N b2Z
 (b2U 0x501637606255747542423142310a0920a28301520920c40e403e009) b2Z))
 (b2U 0x15cd5d01a04da151d4990dc9084c8425e194d048277c4897865430129d51065e158d048277c2897856430129d508661d590c842699c298756432109a870661d950c842699a298765432109a8685e6995084c2831827a96542013a0a606a1d950c8424d948987654213090c50aa1d950c40a42941a8756432109364a261d59084c243122a87564310290a4869e195048c2220c297865413028843069e159048c2220a2978564130288428701504920c414426403e287) (b2N (b2N b2Z
 (b2U 0x106450613487654365253431220c0540624310508984940d003e009) b2Z)
 (b2U 0xaca6a0e688cad02e6a6882642440d2f0a68241b2620bcb42a18816a428382281490848a852818803e048) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRLR : E19B.Tree :=
  b2N b2TLRLRL (b2U 0xab9b2a1b03a2c02b39420b9ab1210984b2c3a19080a3c0530eca8642028aa14bc2b211808a1a8330cea84620282814c2bb2118089fa032eb0c8462027a224bb42a118809d8852eb0c8460227220cbac32190809b38530eca86420268c14bac3219080992d12eb0c86420260b13c34aa190809729114b2c82460258a1452cb20981095282f0ad268420250944d2b4209180932452cf4a84620248623ad4321098091184ead126842024034532cc1920808f0c92cb0e8642023831488860c1150a5003e2c6) b2TLRLRR

set_option maxRecDepth 100000 in
private def b2TLRL : E19B.Tree :=
  b2N b2TLRLL (b2U 0x15d88404dd95921e0d5825c8d195090c8425e1950c840234c4978654312008d30a5e1950c408234c197865423100952125e195084c025482978654210309520661d590c84030c6498756431200c318a61d590c40830c6197685423100d91125da15084c03644297685421030d91065d96108c4017c24976584213005f08a5d9610840c17c21a87654321008cd12a1d950c48023342a87654310208cd06a1d9508c4025304a876542130094c0aa1d950840c25301a7856432100c29929e1590c48030a62a7856431020c298699e1508c4036244a6785421300d890a99e150840c36241a67584231005e89299d61084c017a22a67584210305e88661d950c8402914498765431200a450a61d950c40829141a7865432100a43129e1950c480290c2a7865431020a430661d9508c403306498765421300cc18a61d950840c33061c11441481a803e4e5) b2TLRLR

set_option maxRecDepth 100000 in
private def b2TLRRLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2ea8a4c802c4ed02668a68a42460ed12a86025b3a20c3cb29a0095d1502f2d0a860257b4a0c3cb2a18906811c50f2ca86241a0070bb4c2a18096b71830f2ac8602550050c2b4ba18815600c380a88484850c912818803e108) b2Z)
 (b2U 0x181514c1d1819c8550d9490d44c8904225d950c08614c819768534210811122619d50c409b844198765431206cac86255d90408e8630198576402135829069d9610c4095fa2189756312407c460a25d59004c9e71817a568432107924a1e95a1048c17a9228a567412305bc48701504860a20a80e403e187) (b2N b2Z
 (b2U 0x427660450513563645135234210c0541248281450620a80e403e009) b2Z))
 (b2U 0x1c14d41058149d4d9a10c8dd1048c84261d950c481eee0298765432017b980661d94d0481edc82987654321053898a5da14d0481ec24297586432017789066159d0c841e8222795864321078c50a5e194d0481308c298567341204b818a88444850c21481a103e147) (b2N (b2N b2Z
 (b2U 0xa4ce08c4c082a64e8eca6268a64212f0ca60843c92223cc32989207228852f0ac60843c92123cc2b18920722845512ca62085be921544ab188216fa44514eca68421cd0a4454b299200f0c28914eac68421cd094454ab19200f0c24982280c90620a10c10e103e148) b2Z)
 (b2U 0x300a832b82b9a2b2129321218990844bab1a108645a0380a424506208a0c40e103e028) (b2N b2Z
 (b2U 0xd94c05490d9590508950c421a5d50c087b9c81c0940a24321510940c80e203e029) b2Z)))
 (b2U 0x8ca8e50a48cea8264ca686eca2624021530ca864027063154c32a19081c18c30ed2a864208962143b4aa1900a258832ecb08426087e114bb2c21081a1f8430ed2a84620888a23c34aa091821d284f0d2a82406874a0bb44a9a108222190ed12a8462086c623b44aa109821a184ed12a8420686860c32cb9a10821c0d10ad2e8462085c32432cba10982160c50cb2e8420685830e04a11241d025003e226) (b2N (b2N (b2N b2Z
 (b2U 0xaea8cc0a2048eaac6ce684862624150eca68421c7d24543b29a10863d45150eca84621b09124d3b2a1180f21343350ca84207c80c0cd3b2a18815d825134eac6420975c90c4d32989026e11834f0ac64821aac52453b2a0901e0a143806884888c4c094814403e148) b2Z)
 (b2U 0x2a0129bb0ab2ab312091a218854bab21900dcd6034f2ac6842173141544ab9a1085cb445842a1488490610980e103e068) (b2N b2Z
 (b2U 0x7266540513654235134341209876543021ec90a261d5908c07b11249785634201ea82a25e15908c07b38a4c0544240c44610a41309c203e089) b2Z))
 (b2U 0x195d10145c189161514dd0dd84c8c8425e1950c8065960198756432107d70a25e194c904246a44a8765412308ce90a5e15908c4187a24a8756412305c488a299d4d04823f9487a6854213094450a25d950c481829288a756412307ce48a824828a0c41440e103e147) (b2N (b2N b2Z
 (b2U 0x206116730765465534543243210c0940641290490540940e103e009) b2Z)
 (b2U 0x382129b12b122b3a0b0a9a19084c3b29920869084930eac846037ae10c4bab1a10865a25114eac846219b4924bc2b1a10854415182281450620a11311c103e0a8) b2Z)))
 (b2U 0xeacca08e48e04a6c2e68470a24862130eac8620455210d3c32a18811d05834f0ca8462073d4253c32a18811ce50330eca8642073530d433aa181093948550cea860244bd20d3b2c219009374494ecb0860244c910d34baa18091261914f2ca8602437460d33ac1a00911c0d14ceb08602434030e08a89241881a203e1a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x182312b8212930aa298aa1189853c32a09186fc48550eca80625b9120d3c32a09185b9444f50ca82641bcca23d432a09186ed285812884828d0c20d08d003e0a8) b2Z)
 (b2U 0xaea6a062cec0e2682aac82846484130eca86421578e0bcc32a1810d5d302d4f0a86241570a0bb542a190855b183886844828a0c114806803e088) (b2N b2Z
 (b2U 0x510652407557346435436213210c0340a42428610a40a80e103e009) b2Z))
 (b2U 0x2065645053176565474231432310867954210385b1065d9610c805c8c21a78654230174c891e1a550c841bc94878695324108145122559cd0841f912889567423017fe49304510908e05280e203e0e7) (b2N (b2N b2Z
 (b2U 0x102350140647255476645323210c0324214248460610a10e103e009) b2Z)
 (b2U 0x132009b23a91a2b2a289921883c4b2a118866f9030ed2a826419ba20cc33aa09905b148930cea824615f52144bb2a09905b230982281424642a40a80e803e0a8) (b2N b2Z
 (b2U 0x70516365465314635251443120c0344244444610a41111e003e009) b2Z)))
 (b2U 0x19181c541855cd5921509d448c8508c261d950c481a7b218a5674103269cc0625d95084c1a6a6498576324104b49126159d08c4178a24a765843102588886615d90c841a41a28a75631240686609e95a10c841819287a568412305f848a2959d048c16112186957324104be2921a55cc8501150a268597342104de1a19d66108c411e86468597421304a218b015049830c14415003e207) (b2N (b2N (b2N b2Z
 (b2U 0x180a0291a32ab2231aa09190844bb299208733308f30ca84261c54c1434ba990a073818580a84490888c415416103e068) b2Z)
 (b2U 0xc024a0e828ae2cc6c68c4a866442130cea684038330453b4a9892058248530cea6824170d145342ba00995344454ceb06042961d10bd4b29900a609302f4d0a820655b4913d432a1009d3524320a20c30608a40a40e403e108) (b2N b2Z
 (b2U 0x650613604347374435413252210c0340a44430620a10a40e103e009) b2Z))
 (b2U 0x726460735365575841743261432120987654321092318a5da150c8427ac4286795342019e91061e594d0481fcc2297865431209cea09e61950c8426126297865341208d890a5e194d040a29a4197865341204ae889e5a150c8423094276895341204a818b02508920c40d08c803e167) (b2N (b2N b2Z
 (b2U 0x10514354626458371645332120c0541244441520920e113003e009) b2Z)
 (b2U 0x31aa8321838b3ab2a2298a11910854bb29a1086b660382282450520888c40e103e028) b2Z))))
 (b2U 0x389b2bb0aa0291ab42b21bc9242119084c3b2a189012ac4930eca864204ab114c3b2a1908129c4330eca864204a3024c3b2a1890128c0530eca8620449f00d43b29a0901268c950eca6842049a314c33aa190812588930cea86240496214c2bb1a10810584930aec68240416114c2bb1a0810fb84330cea86240499524c33aa190812654550eca6842049542543b29a09012550550eac8642041512543ab2189010544550eac862043ed10c53b2a190811224914eca862404489154bb29a10809014952eca682402405144b3aa19080900c912cea8624024031508920c41241c103e346) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x40c88ca6cac82ec46a286624130eca86421b5610cc33a989206d04852ed0a80247a3520c4ab3a0811deb2432eb0c64281a04314bac320811e790c381281490890c41541c403e0c8) b2Z)
 (b2U 0x5305764653457652477436214232109865742103a4f08661d9504c82942849786540123a4ca065da14d0482942489768542310a469125da150048e90a419856734210a4a8a26195cc90428da249865740213a3088701504911141881e003e127) (b2N b2Z
 (b2U 0x610540547263456653253431210a0520624430620a212216103e009) b2Z))
 (b2U 0x1805405d51949d19590e6090d0c8c84261d950c84207e22987654321081d88661d950c48206e02987654320181980661d590c841edc22987564320178108661d950c84205a64987654321081498a5a1d4d0481b9242a8756431207a088aa1d590c409dca2179865432104d6489e2594d0481310a297865341204ba18a844848a0c41441c103e1c7) (b2N (b2N b2Z
 (b2U 0x3b02a2b0ab39b9a2a0ab120998904c3b2a1900f4d90330cea68205d2920cc32b9a08174344380a82448860c21481e003e068) b2Z)
 (b2U 0x8213b092828b32a2a2a119988543b29a10865a61150cea8026596580d3c329a1086585114ed0a8462195d224bb42a188159c48380a884a18908c0c216203e0a8) (b2N b2Z
 (b2U 0x610545606423674753423532110c0340a44450620a11241a103e009) b2Z)))
 (b2U 0x5047161076203767542455632343120a7956413204778869e194c490164e02a786543012591806619d504c8163c44986754123057d10a5da1500c855bc4198657314204b709261d5900c8516c2197a564231058ca069e159084c162a2179a56421305886066299504c81278c498a654032146c30688488608940b40a203e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x206c808aec66a4acec84a486242130eca86403afa10d433aa1900f104834f0ac6802592510cbc329a08172230330eca68205cc0a0cc3ab1a08163824380a82490890c41440e203e0c8) b2Z)
 (b2U 0xc042802aec8062eca8ca4a686442112cea648217b6824c33aa11885375454f2ca624817694153c32a0118dc3444cf52a68043690643452b9a090529150ad4f06284156052434ba9892054514520621430610910c816103e108) (b2N b2Z
 (b2U 0x565605405714436643413232120c1140a40c30620a113094803e009) b2Z))
 (b2U 0x161905814dc191d5145c9cc94508c8c25da14c85026da4269a85421309b478261d950c841ba9c198765431208a4691e699508c426c1847a965432109ac6061e5950c8424416289675312408f4509a9e1508c42199417a8653142055449229d58c850135922897654123089c3a21e994d08424f0c878a65413028783061e9590c841310a878a65413206862925e194d048137868987654213045418b10d109051118429003e247) (b2N (b2N b2Z
 (b2U 0x84d1014545d94dd915908c4c82619d50c483ad4a4c0340a28304520988940c803e029) b2Z)
 (b2U 0xc0462046ac4a8a686ca288642130eac68241a8a814c3b29a100ea0a032f0ca86241a32414bc2b21900e8f9032ed0a862419a8a14b3c2a189065818581228428620a21309a403e0c8) b2Z)))
 (b2U 0xa0c26e2a0ce4e0708cec88a684a8464214d0ea846024d2915343aa1188134a4312eac842608128144bab21081a04a032f0ac8624032e414bc2b218810cb9032ecb08624031e114bb2c218810c78432d0ae84602311a14b42ba11880c468352eca8642080d845433aa189020260550cea8620480980d3c329a10811e5114d0ea8624034d415343aa18810d35034ed0a862404ed2153b42a188113b48352aec824603e0a154abb209018f8282f4ad2684203dc9454b2c209900a524552cb08260429490e048908c0c80e403e2e6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2ab23b818b02323293a919209989054b3aa190870f6034f0ca68421c34b154b429a1086f128380a844a18a0a212219003e068) b2Z)
 (b2U 0x208ceac0ea88aa8a2cec86446246114eac8624165320cc3ab21908593c02aed506842164a20cb3d42189059248341218282450684a40d003e088) (b2N b2Z
 (b2U 0x56457507314245365146332210c0940a44441520920980e203e009) b2Z))
 (b2U 0x62517537645573407434376431221098765432108db289e2594d08423648278965342018d7206259d4d084236c6287695432108d910a1da550c80635c41769854321078708a9da550c84232a427a965342108ca609a29d4d0481280a2867a5431204a018b04510642a40a40c403e167) (b2N (b2N b2Z
 (b2U 0x56760516515345643342423210c1124222301504540940e103e009) b2Z)
 (b2U 0x4c60c8c28a488aca62a846620f12ca864219fe40c3b4aa190867e8910ed2a862419f620c4bb29920866a30981281430642a20a80e203e088) (b2N b2Z
 (b2U 0x110b2a12a2a3289a18918601a0522218310508988d094803e00a) b2Z)))
 (b2U 0x6350456052367454368217914232109867532410717092615d908c41c3c21986754123070aaa2a1d950c841bda88a8756431206348a2a1d590c4816922198567314206a8492a195cc49019692297856342104ae2a29e158c5081a00a4a78563124049828a619d50c48145068976853214046618b01508920c41221c103e1a7) (b2N (b2N (b2N b2Z
 (b2U 0xe4a06c2ee0c68a8c68a4c826a442112eca86241cdd9144bb2a18096e760382282490884940c40e103e048) b2Z)
 (b2U 0x26ace80c8e46a850aec6a68424212ed0a64281895214bb2c19208625448f30ca6482175cc23cc2b190a05d730512eca68241868a444bb2a109862228512eac684218689444bab2118862224940648444844c41440e103e108) (b2N b2Z
 (b2U 0x118558d8091551d8c948c508c422a5950c807b8622a0322228308520910c10e103e029) b2Z))
 (b2U 0xd5951815c85015cd8d5d189048c8425e1950c04a76e01987654321074f0a25e1950c80557c2197865431207047065e1950c4824b1a179a65431209fe606299d4d0842359486978532410942512259d508c062e94189765432107964a1e6194c5081f31247a856402137884859e615080c61f0c17896543120582286814848a0c414426203e1c7) (b2N (b2N b2Z
 (b2U 0x236506125466541452433108795634210ec52065a15cd0843a8421c1140a283415088c0c40e203e049) b2Z)
 (b2U 0x323ab02a2820ba3229b1a899191084c3ab21810ec6a0381244450620a08940e103e028) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRRLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x6c440a682ace64acea288624130eca86421b4e544c3b2a18906cf91130eca86421a4640cc3b2a19086a285130eac864216dc544c3ab2118865714980a82450610a41309c203e0c8) b2Z)
 (b2U 0x6455476314635244631653232121009876543210a2980661d950c84289c889876543210a232065da14c850289242a758641023a209065d960c904289224a756841203a2088688444844c21481e003e0e7) (b2N b2Z
 (b2U 0x650518530265736642241343210a0520624430620a21221a403e009) b2Z))
 (b2U 0x506405446372608137432475312215079865431027f7206619d4d0841fcc48a8567324107eac11ea194c5081f3984798564031275c6062959d0c481cd92867895324107323119e255084c13e0c286957321405d228b08502848a213095003e127) (b2N (b2N b2Z
 (b2U 0x302182a09331a9b28b299289190a04c3b2a1908745c0330eac86241d0610d3c32a190874148344244444610a41111e003e068) b2Z)
 (b2U 0xc0a802b08aaec6e84cac84626842130eca8642193f00d3b429a100e1248344242448604a41141a103e048) (b2N b2Z
 (b2U 0x22013465256435561343120c0944244442610a41309a403e009) b2Z)))
 (b2U 0x19d4510161c5d4c5955090d8c984c821e5950c80547c817698542130507109da615040c93fc41769584103251d0865e9950c84146a88a795640231518a069a6150c48129a48a7985421304b690a9a615080c523a41a6958431204e68a29a561080c5332217a9564203151660702508620590680a203e187) (b2N (b2N (b2N b2Z
 (b2U 0x10329238318a922b219aa089184bd329a09072b5052f4ca68403ca940d33c29a09071348550eca862415f1113cb429a0906f3285812844908c2c40d20c803e0a8) b2Z)
 (b2U 0xcc02ae0a264a2eca8c8c68462648152eac6842177580d3cb29a1085dc50380a884848c29411418803e048) (b2N b2Z
 (b2U 0x1945d510c158d5090944cc8426195cc4903b22229865741203eda886259d50840fb19417958631240ecc18a195e50480fb5861c0940a40c50850c41641a403e0a9) b2Z))
 (b2U 0x6150742035766455244562431310896753421096d112a5d950c8425b2848a76543201984611ea5950c086609829a6753420198451229a54d0086609428a765432017e449311508920c41240e103e0e7) (b2N (b2N b2Z
 (b2U 0x601460515466174753523412320c1124221310544904c212803e009) b2Z)
 (b2U 0xc28a82cec8a0e826c8a646a642412d0ea86205a5f00cbb2c218816548430d2ea86421a5940c33caa1900dfc482d14ea86205948c0abd3421881593143412414486208a0b10d003e0c8) b2Z)))
 (b2U 0x2aa8c0250e02c8cea4a6a866486210f2ca864206f2424b3c2a188113168950eca84620645824c33aa188119b6034d0ea846027cd4253c32a10189f25054ed0a864207c52253b42a10189f04854d0ea8640230d123cb429a108183290f2d0a864205b0a2608a45140c80e103e166) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xa3b03282b23891ba39a91a9121884c3b2a1908707c4330eca86421c1b00cb43aa1810e278434cf0a8640385910cbc32a19086e63032ed0a68421b98a0cc3b2a190860d24341248448604a21280e203e0e8) b2Z)
 (b2U 0x20b011831b13a92a2a291a08983c532a1900d7d903314ca684215f14143d32a189054c18582291450620984c40a403e068) (b2N b2Z
 (b2U 0x160461654760457385524332120c0541244441620920e10b003e009) b2Z))
 (b2U 0x1d4589d54118414d851c9cd10cc48825da15084c21ee0298765432108798065e19508c421dd28a786542310875485a9e150c4821cd088976542310871406619d4d04816042889765321404c108a259d5080c524c21798654213086e58629e55048c21b1416a785342107644a1a9e150c8055c92167a954213086a305a6295084c138062698a54103246c18648444620a912418203e207) (b2N (b2N b2Z
 (b2U 0x89419184c914d454d0d0482259d508c43a81448697534210ea63221a5d508c43a88c4a2120a20c24610a41311a103e069) b2Z)
 (b2U 0x2c4a084ae2c02a8c466a48286150cea862416d12144bab1a0905f1304ed2b0862415785133acc1a0905330c5812884c1850c854814803e088) (b2N b2Z
 (b2U 0x3892812aa1a320aa1909860290312218308508984d115003e00a) b2Z)))
 (b2U 0x119c440d9c9d600d61950d1954c904821e5950c841b848187695432106d710661d950c841b32a489675431206c4a8661d5904c817aa8497856410235bca06615d904c8131a4497586410234649069d960d04819ba2897658324106b88929d9610480d8e2217985641203584605da560c9041298a4769584210347028701504860c40b10c803e1c7) (b2N (b2N (b2N b2Z
 (b2U 0xaca2ea80ac6a8486c8426642130cae86421a5610cc33a989207314852ed0a80247ca520bcc32a0811f03302f30ca62481cf4613b4c2a1081f3a18381281490890c415416403e0c8) b2Z)
 (b2U 0xc02ae0a86ae8c4ce4a86c6842462130cea8624186b00c4bb2a1908619a0321224422610a40a80e103e048) (b2N b2Z
 (b2U 0x18511594c091558d490c4c8425da14c4903b0a429768531204ed89065d618c8503b5862c0940a48448842c41541c403e069) b2Z))
 (b2U 0x81cd8514dd891e0d0961d59504c84261d590c806194218967541230836b12619d5048c20e2c1896754123099aa92259d5084c262aa1978653241094aa125e1950084e3aa8197685342109589225da1508c423824497685421038d49066159cd0841c522898657324107b88926195d0480dc422179865402139da6065e19508c427a0c476985412039c8305e2558c5082040a487956402136e0287015049111418816203e247) (b2N (b2N b2Z
 (b2U 0x61570627566446534423153210c0321228310490608940e103e009) b2Z)
 (b2U 0x2086c6cacb08e44a8ec6a86442212f0ca86205afa40cc33aa190864d4834ecb08620593910cc3b29a0815d73032d0ea862058b860cb42ba188163614380a88448848c214816203e0c8) b2Z))))
 (b2U 0x300ac12a339b2a0431922993b2a19208843b4aa190816e8850ed2a864025b620c3b2ca190816e8450ecb2864025b610c2b4ba118810c4890cb2e824602d52142b3ca118810c4490caf2824602d5112c34ba190810c290d0b2e842602d4a12c33ca190810c250d0af2842602d49132c4b9a108102190ad12e648204086232c4ba10980ab184cb0f268420408542b43c99208102148cb0f2842602ac51608a09241c087003e246) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x480c2a06e2ccf02a8e8a4a86246414d0ea864036b114543b2a0901ee434950eca82407b8cd0d3cb2982096e2309314ca82407b84c0bc34a9a100ee02910ed4a84027b7ca0d433aa1900d8d25150eca846037e492543b2a1081d5c2432f0ca806257185253c32a0901dfc143806884888c4c09220d003e188) b2Z)
 (b2U 0xa20ec8c8a86c0e2c46eac6424a68130eca864214ae60c3cab21908546902f0b2c6824151a20bb54aa1908545183812813215205205407003e088) (b2N b2Z
 (b2U 0x10246654377575764542313210c0322221430610910c80e103e009) b2Z))
 (b2U 0x185d48559480950d9d4d0d10c84261d950c48210e029876543102841806619d508c420fca8a86754231082928a5e1950c84205c8898765431206ff20a61d590c841d1c28987564321053508a61d590c8054fc218a756421306b648a61d590c8413b0a879a56431204d028a82450610a41321c103e187) (b2N (b2N b2Z
 (b2U 0x601201576764513527345324210903112143024908c0c816103e009) b2Z)
 (b2U 0x3b08ab3a022b393a99a31aa118904b3c29a1085a7c432cf0a8602599700cc3b2a1900dc48434cf0a6802586d20cb2bc21900d35442f2d0a68025694a0bb5429a00953018341244442610a40d107003e0e8) (b2N b2Z
 (b2U 0x418949518c98dd0d49104c42a19d50c843bb248a976532401eea912a5d94d0807b2a28a976532401ec0892a5d94d0807b70c8c0342251450604a40c216103e0a9) b2Z)))
 (b2U 0x1459a151c1511a1c8cd5dcd4c90844261d950c8418b60197865432106212225e1950c84184c81a76853214062a90aa195d08c418a2249765841230626889ea194c90414a98487965342106043221a5d5084c17e8c297856341205aa2a21a55cc9041790a486957321405d428a81444860c214816103e187) (b2N (b2N (b2N b2Z
 (b2U 0xa08ac0a4c2ea8c68e6ac28646421812844828a0c41440e103e008) b2Z)
 (b2U 0x102a8c0e240ae62ca8648c8a4664212f0ca864217da444c3ab219085f338530eca862417a0d24c3b2a19085e134512eac64821770c244bb2990a05d830512cea642817c0a144b2b992085d124912cae64281704914b43a9a1085ac1912d0ea6428167c614b42b9a10856f1512d0ae64821638524b42b990a056714580a80c44860c214826103e1c8) (b2N b2Z
 (b2U 0x36061535467654473541232120c1140641430620a113094803e009) b2Z))
 (b2U 0x4617520240173146572563521430789563420181d0a1e25590c409bac21a98653420181c922a61950c409baa419a7653240181c51269d9504c09ba94187a563240181c2921e95904c09ba8a179a65432106741a25e19508c419d064987654320163c18702510984c894818803e167) (b2N (b2N b2Z
 (b2U 0x20654741654362356135432210c05406484484888c0c40e103e009) b2Z)
 (b2U 0xa0848eacc8a0e82a4686a26c462412f0ac62085ab2414b42ba00996a98454d0ea86403995245342ba1900e6745152eca84603aacc253c329a1085851912f0ca648214d86253c32989205c918581284450604a04b08b003e108) b2Z)))
 (b2U 0x3831a2a281339b2c22b130bc2a189189053b2c1a01091c9894ecb068402472614ac3b219080d79092b0ec8624035e414abc32190820d8892af0c86240836214abc3218812038832acf0864204fe124ab3c2189013f8452ceb068042471a24b3ac1a10091c68550aec8642035d82542bb218900d76054eb0c864208352253ac32189020d4854eb0c8620480d20d32bc2190813f4494caf0862404fd114bb42a19080b12892ed0a862402c4a1533c2a19080b11894cf0a862402c461608a20a40d086803e2c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x1020b03122bb3a12b2b9a8a199084c3b29a0816c885130cea62805c51224c3b29908271048330eac84603afd124c3b29908262844330eca84603c48a24c3ab21180eb924980a80c848a0c21480e203e0e8) b2Z)
 (b2U 0xb281b809abb122b12211a8a183c52b21900db1903314ac684216dd4143d2b218905aa145822a1430620984c20c803e068) (b2N b2Z
 (b2U 0x8059c918dd5c558d511484c2619d5048c3b44a49875643210ec122261d5908c43ab4848965732401ecf092a5d58c1087a78a4c0340a28304520988e092803e0a9) b2Z))
 (b2U 0x191d494985410d9508d5cc5048c2259d5048c24c502896754120392f405e5a1508c424b4428967532410747092259d504c8156422a78654231092aa129e195048c24a282978654123087e30b04490620984d414403e107) (b2N (b2N b2Z
 (b2U 0x606162502425154235443130c4341248448620a20e086203e009) b2Z)
 (b2U 0x80aa13012a9b13398929a1a084bb42990a0684484f30ca648217c492453b2990a05a3244f14ac864215fc543c4b2a099066c1492f0ca862416a0344c3b2a10985330c588688482888c21481c103e0e8) (b2N b2Z
 (b2U 0x309011aa2299aa0a29098601a0522228304520988d094803e00a) b2Z)))
 (b2U 0x180554601d4911618dd4d989108cc842615d8d0841d6582985763420175760661d950c481d550298765432017514065e158d0481d548297856342017512065e1590c841d29c4a56874320174c70a61d94d0841d29a4a65783420174c68aa1d950c841d1182a87654320173e606619d4d0841a1942986574321065648a5a1d4d0841958c2968574321068628b02448860c214826103e207) (b2N (b2N (b2N b2Z
 (b2U 0x2b3200b981a2b993293a310a1a9084c3b2a1881704603812814888a0a40a40e103e028) b2Z)
 (b2U 0xc2e60ecac4c6e8e8aa86a64822412f0ac860438e240cb42b9a010e368434ed0a860438cd20d432b9a010d3f443314ac68043810c0d3c329a10854b18381284450620a20b20a203e0c8) (b2N b2Z
 (b2U 0x52632502615463134452130c2120a24304510988d095003e009) b2Z))
 (b2U 0x1c4099405dc8148d9514d8d1084c2a5d950c8060fcc2a97654321083f30625d950c84265c828976543201997206619d508c4265c42986754230199710661d950c841a64229876543201699086a5d950c84279b02a9765432019e6c06a61d50c8421d8c2a98754320187630704504520990d415003e187) (b2N (b2N b2Z
 (b2U 0x1904d581c951551948c50c84261d950c087b2481c0544222428610a41309c203e029) b2Z)
 (b2U 0xa6cea0a8c8a6c0ac9026e8624244150ace86421a9510c532b9a1086a5243822884c1848c094814803e048) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRRL : E19B.Tree :=
  b2N b2TLRRLL (b2U 0x74126413652673514765543462703210986754321009f122619d508c4027c44986754213009f10aa1d950c84027a88a87654231009ea12a1d95084c027a828a765432100b862229d9508c402e1848a765421300b860a699d50c8402e1489a675423100b8512699d5084c02e142e41241280e103e185) b2TLRRLR

set_option maxRecDepth 100000 in
private def b2TLRRRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x282b242922b9ab23b10c8a1919084c3ab218906b38432f0ca86241b4531543ab21900eaf443812844828a0c41441c103e068) b2Z)
 (b2U 0x65450621780763652543534312421089765341206e320a619d50c4821544298765342107fec8a29d590c482873028a65743201a16c06615d90c841e7a42a8657341205be88a29d94d048182982895673421060e48b04504860a40a40e103e127) (b2N b2Z
 (b2U 0x642707160544523635135324210a0924224302510940908e203e009) b2Z))
 (b2U 0x1c054194d0d41d8951909d14d0c8484261d590c481f760298756431027dd80661d94d0481f548298765341027d5206a19d4d048168242a8675341025a0906a195cd0481df222a86573410277c88629d58d04814b1828a7563410252c606255d8d0841f214289576342017c85062595d0c841f012289657432017c048682450850c21480e403e1c7) (b2N (b2N b2Z
 (b2U 0xaec0c8a60aeceac68a866842442182288424604a40a40e103e008) b2Z)
 (b2U 0x28b31a91832bb2ba32a1a190a1084c3ab21900e4ac0344244424610a09280e103e028) (b2N b2Z
 (b2U 0x10984114908d94cc54950c425e194d004bba481c0544222321520920c40e203e029) b2Z)))
 (b2U 0x516540762156341788257544323210987654321048722261d950c84121481987564321048270a61d950c481209a4897653241048061225d58c8501201827a8654310247c606255d9048c11994289567413204664921e594d04811b8c8869753214045830a1e558d08411b8a8869573241045829288444844c214826103e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x380b2b202a231abb13942192909884c3b2a1908727c0340a48448608a212816103e028) b2Z)
 (b2U 0xa08ec06806e2cc6a848ca2644a82112eac8642175a80c3cb2a19085d390350eca6804359120d3c2b1a09059744350eca864216f0a0cd32b9a0095d524382228422608a40c40e403e0c8) (b2N b2Z
 (b2U 0x988054d59d1519d504cd048261d94d0087b64289875642301ec04925e158d0807af0a8c0540642450610a41309c203e069) b2Z))
 (b2U 0x141d4d91c0d94518d49991c8508c8426195d0840e3bc219786540213960a06619d50c84251a48976854210390e9066159cd0841f7228986574210361488625d9508c425a1847986540213964606259d50c84252948896754231091c511e5a150840e4594189567342107de4a22559cc904188924896574210361c48702502911141880e203e1c7) (b2N (b2N b2Z
 (b2U 0x67140163544567375243513220c0540642310542920940d003e009) b2Z)
 (b2U 0x202aa4c0468a4cec6248a6682130cea62841a25224bc32a1098684484f50ac648216d09243cb2a18905b4150f12ca6248198c514c3b2a18906530d130eca846215e0324c3b2a109855e0c5886814848a0c21481c103e108) b2Z)))
 (b2U 0x309b92020ab193284320ab992921884c32ba101895184530cae8402654610d343aa10189514854d0ea8402654520d43ab219081ca31150eac842606d4c1543ab210819b530314cae680424a49444bab218108e624512eac8602439890cb53a9a0109291914f2ca860423986153cb2a18090e618330eca8642048c344c3b2a10980d90c530eca8420636430e08a89241882a403e206) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xca0a2ce806caa84ca846e8246462130cea82065c05214bc2b18120e4744530eca82047ac910bc4b2a1180ef7308f12ca64209be8c0c4b3a99200ede28930eca64083b9ca14c3ab211885ff24930eac84063a98914c3ab21009eac24381288482882c21480e803e148) b2Z)
 (b2U 0xc2c4c48ca2048a2a8a462866130eca842615af014d3ac2118855e248cf50a86421578644b2c3a109855a0c544250c44682a411418203e088) (b2N b2Z
 (b2U 0x610603526558473346543224110c0544244424610a05281a203e009) b2Z))
 (b2U 0x14d41d84195d20918c9510d9048c8425d9610c40a194219768542310720e065e1950c4820c344978654312082cd066195d08c41f7b0498657412037b4c065a15d0c841f428896857412037bca065961d0c8418ca4896587423107b89125961d0480d7224198756421038526065d61908c420394498576421037f45061d5a508c41d3924785694210355e48701508909141180e203e207) (b2N (b2N b2Z
 (b2U 0x14185559950dd491c8850d0c842619d50c807a9aa2c0322221424610940c816103e029) b2Z)
 (b2U 0x8091b39282ba2bb2a2a11a188542b3a1180e7560312eca826419c15453c2b1a10866a5114ecb08642162d1453b2c211885cc4494ecb08420750d10cbc2b2190853215180a844c1860940c216203e0e8) (b2N b2Z
 (b2U 0x605467176572544162342152130c0341241448860c21481e003e009) b2Z)))
 (b2U 0x158558805180991948cc54c9050c25e159048c1ad482a8675342106aac22a19d50c841a7b02a957642301682512a55d9048c1549427596a342014f22a25a168c90412c0a48695a4132046828a595e8c90059d064756a84123064818b02521890b051819003e147) (b2N (b2N (b2N b2Z
 (b2U 0x18308291b22ab221b2a0919084c32ba19086948432ed0a80247cb120bcc32a1098731304f30ca82047c44c0bb4c2a1081f3918381284490884c415416403e0a8) b2Z)
 (b2U 0xc2802ae6ac0e850ce2ca884a6462130eca86421555314b3c299200e124892cf0a6408384d214b3ac190a061144512eca846217b4a244bb2a10985bb2850f2ca684215bc6443cb2a11886071892f0ca68241710344bc32a109853c0c544241441848c21481a103e148) (b2N b2Z
 (b2U 0x158109c0dd849115914514c8c841a61d50c087b5322c0940644442860a40a40e103e029) b2Z))
 (b2U 0x19194c94150c5154d84c908429e5590c8427b284a79654302182032304544920c41309a203e047) (b2N (b2N b2Z
 (b2U 0x236106425654575142433108796534210ec12065a1d4d0843afc41c0544214321508940c40e203e049) b2Z)
 (b2U 0x300a0233822a1bab392b1a91988904bc2b188216bb9052d0ae82065ae2114b42ba0811e358434d0ea86205999245342ba18816684514f0ca684216046453c32989205c718581284450604a04b20b003e0e8) b2Z))))
 (b2U 0xc02aca708c6a0e84c2ea86a70528462412ed0a8642054a314bb42a19081518c30ed2a864205422143b4aa190094f8832ecb084260532114bb2c2188114a8432caf0864203d5144abc3218900a34452f0ca84620518b24bc32a11881452c50ed2a84620494a23c34aa09180e228530aec846204749244ab3a09180d22452f0ca846204e4744bc32a11881301c92f0ca846204bc713b44a9a108125190ed12a84620370623b44aa10980db1850b2ce684204745442cb3992081131490b2ce842602f851432cb9a10810c0d10ad2e8462040832432cba10981010c50cb2e842063e430e04a11241c0a5003e366) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x1012a0b2a2b21b399229898904bb42a118868a48930cea64281b3d2144ab3989206a12452eb0c62841974324bac3189206cc0c5822824828a0c41509c803e0a8) b2Z)
 (b2U 0x280b03093b9ab298a292a121a18904b43a9920853ec0930cae864214f6144bb2c2118853c8490f2ca640834e54134d3a990a0531304ad50e684214a8542b4bc2091852c14544240c426108c0b08c403e0e8) (b2N b2Z
 (b2U 0x16043536473576654543212210c0322228422610910c80e103e009) b2Z))
 (b2U 0x189d4d94190c091945195104c84c19e2550c40a0b441687594132082d089619e508c05d2124568974321074832308508908d095087003e087) (b2N (b2N b2Z
 (b2U 0x61560214756732514324451320c0341228282490704980a803e009) b2Z)
 (b2U 0x2032839b2b1a8bc2a1b228992110854b2ba190865a98512eca8624180240d4bab21900e6050384284424604920c816103e068) (b2N b2Z
 (b2U 0x402615435765757465312432109876543201ee8a9261d950c087b9aa2c0341244442610940c816103e049) b2Z)))
 (b2U 0x506713107645036754634543423221098765421305df80a61d950c8057760187956324105db2121e558c49013e422a9765342105d8c22a5d5908c0575b01a9765321405d490a6a19508c41339449a758432105d24a288448520890c10e103e127) (b2N (b2N (b2N b2Z
 (b2U 0xa0ac8ac508a6c82ece48286464212f0ca86241cc9314b3c2a1810f01483812844828a0c41441a103e048) b2Z)
 (b2U 0x8c62aac60c4ac688642a8642130eac864037d700cbc32a18905f290544224424610a41311a103e048) (b2N b2Z
 (b2U 0x15991d4c105d921c99048cd448261d950c843b11a1c0344241428608a413114803e029) b2Z))
 (b2U 0x6150165303126544325364322510a8675431209c290a25d9508c426f1848a765412309b460b90490888a20a80e103e067) (b2N (b2N b2Z
 (b2U 0x15589d4d81d05490d44d090c842619d50c807ae2a2c0920621428610940c816103e029) b2Z)
 (b2U 0xc0a2e02a8c8e2a4e8cac48464662130cea68421a9300c4bb2a19086a4a030cf2a6802570120d3ab41a010d6d442d12ea86025700c0bd32c21810d6d24322228422608a40a40e403e0c8) b2Z)))
 (b2U 0xa0c208c4aea04e6c6e8ec466e8a68422112cea842606362144b3aa108198d88312cae842606361144b2ba108198d84350eca864207f9444c3b2a18901fc50530eca862047f140d433a9a10820949130eca86240821214c3b2a188120848350cae68420825144c3ab2189020844530eac8620482110c4bb2a09181fa30512eca824067e8c0c4bb2a099020628512eca82604818a0c4bab2099020624512eac8260481890e04a11241880e403e266) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2c60480ac2cc4eaa86a8426680ed14a86403c4e20cc3529a10870d485822884a2642a40a40c403e048) b2Z)
 (b2U 0x2b93022a32aa1b92b8b409a118904b42ba18905a08432f0ac86241675325342ba1900d9744384282448604a20e08b003e068) (b2N b2Z
 (b2U 0x980951491c4d958d45050c82a19d4d0807af241c0544250c486088c0c416203e029) b2Z))
 (b2U 0x17602144652574326351786532431087659432018ef0866195d08c41f6304986574120362cc065a15d0c841f6288968574210362ca065961d0c841eaa4895687423107aa9125961d0840d73a4187659423107d44921d9650480d8492186759432107d42a219d650840d848a185679432107a61a2195e508c41e986486579421035ca18701508909141181c203e1e7) (b2N (b2N b2Z
 (b2U 0x107606275361547325234453120a05206143044908c0b08d003e009) b2Z)
 (b2U 0x102c6460ea20a8ae2c48c6a8642840f0d2a86403a0a2444bb299200e6b60912eca864039ecb244bb2a1900e7f2c2f2d0a84603884a23cb42a1081e3528312cae846035009244b2ba1009d77242ed30a8420763860c32cb9a0815c40d0ecb306480360c323b2cc21081d3d0c380681484860a892818803e188) (b2N b2Z
 (b2U 0x9b2812a9ab229320a1908604a0320a24430620a21311c403e00a) b2Z)))
 (b2U 0x617454807514457385674653231220987653412065780a61d950c841ced42978564320173950625d590c481cdd028975643102735406619d50c841ccc4298675432017311069e158d0805cb9626a8753412072c509aa1d4d0805ca9416a7583412064048a5ea150c4818f8c2597a8341204ca18a44430620a852418403e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x6a08b0c6c4e28ae6e86c82a4462130eca68205a8e144c3b2a188169138930eca86205cb0d243cb2a1180f2230912eca64803bc8a24c3ab21180e082490f2ca68205c3c64434ba99200f0a1890d2ea64209cb860cbc2b1a0096771512f0ac84603ad4524bc2b21009e6114381280c828a0c214826203e188) b2Z)
 (b2U 0x6aea8ae2ce0c6aa8c6c88246424130eca682418ca80c3cab1a10862f30384244424610a093095003e048) (b2N b2Z
 (b2U 0x10d4998109dd158d84d5048c21a9d50c807b88c1c2148641448610a113115003e029) b2Z))
 (b2U 0x99d519c150811c5548d5cd84d0c84261d950c48277e0298765431029df8065e194d048159422978653410256508661d950c806059c2987654321081670661d950c806541a29876543210950685ea594d0842819827a96534201a06605aa1d50c4821c9426a87543102872505e61950c841d7922798654320175e485e25950c482408c27896543102902305e2594d04817d0a278965341025f4286844848a0c414426403e247) (b2N (b2N b2Z
 (b2U 0x49411d95518dd059c90d94c4882619d50c843a8162c2120a20c28608a852419003e029) b2Z)
 (b2U 0x2b0299b292c0b3aba2318a1912084bc32a19086c790380a82448860c214816103e028) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRRRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x101931aa322b12a30a98a104c33aa09186d3605822824908c4a85281c803e028) b2Z)
 (b2U 0x1d4d98150d195585c95191c4890448c1aa6150c48270e219876543102a4d80661d590c482924289875643102a2f086619d4c5082912449786542130a4090a59e150480e8fa419875642310a328925e159084c2892229875640132a20886814848a0c21481e003e147) (b2N b2Z
 (b2U 0x106306120567652435524433210c0524222301510540940e203e009) b2Z))
 (b2U 0x1805549a11441509de190d94d0c84c82259d4d0841ab4c289675342106ab30625d94d048203482897653410280b2065da150c8420244297685432018071065da150c481552428a7653412051060a61d950c805ff0e498765342017fe3899e2550c481e40c26789543102764305da5610c481178a2675983412048c18b04504860c854814803e1c7) (b2N (b2N b2Z
 (b2U 0x302182a2b11b0b1928a9b0a9190a04c3b2a190874ac032ed0a68403d0a20d33ac1a010f4244340a48428620a11241e003e068) b2Z)
 (b2U 0xc0a80acf0a6e8aa826c68246842412ed0a680437e220d33c29a100df848382282490620a08d086803e048) (b2N b2Z
 (b2U 0xd184190955191544890cc421e594d0843bb481c0544224321520910c40e203e029) b2Z)))
 (b2U 0x115d50151c9a1d84d5188d944c8c84261d590c48158c819876543120544691ea194c50814c9847a86540312518606295d90c4813c1488a657342104ae4a1e55a0c508132124879653214054c30a1e558c9041438a487956321404fa28a81444860c414426103e147) (b2N (b2N (b2N b2Z
 (b2U 0xa0ae86c0a84ac2868a268442612f4ca68421c8d41533c2a1900eea483822824908c4c40d08c803e048) b2Z)
 (b2U 0xc042204a6a4c8c62a8a868642130eca6428178e814c3b2a10985e2a032f0ca8426178640cbb42990a05b128581224430620a09309a403e088) (b2N b2Z
 (b2U 0x655605305741235624214343120c0340a28428610a413218403e009) b2Z))
 (b2U 0x546507230512572645431234310986754213089d10a9e1950c48269282a7865431029a2a06a59d50c80668248a86754312099e90aa19d50c40a67241a8765342017fc8a2a1d950c481942229a7654213096260b08521910c10a80e403e127) (b2N (b2N b2Z
 (b2U 0x15894941498519050d0c84c261d94d0807abc41c2120a14308508988d095003e029) b2Z)
 (b2U 0xc68aae86ac08acc682846244150a44430620a852418403e008) b2Z)))
 (b2U 0x2a01bb02430832ba1aa4192bb190911884c3ab2190099ec8530eac8642067b20cc3b2a190099ec4530eca8642067b10d43b2a19081fac0550eca864027eb00cc3b2a099015888530eca8260456220cc3ab2099015884530eac8260456210d43b2a190817d49150eca862405c521543b2a188117148350eac864205f514543ab2189017144550eac862045c510c54b2a19081f9305152ca864027e4c0bd4b29a1081ed290f52ca86240768a13d4b2a18811da282f52ac684207b4943d4ab218901da244f52ac8620476890d10910c11480e403e306) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x46cd082a8e6a0a68ce8aa826424130eca62481c2a814c33a98a1061f84930cea824616421153b429a10863f4514ed0a64821ae1124bb42a09185ae0c580648448620a08d094403e0c8) b2Z)
 (b2U 0x20ca0c8aee8aa6ca830684866424130eca862415d710cc3b2a1908588c032f0ac6842160e10d3c2b1a00958744340a48448620a20e086403e088) (b2N b2Z
 (b2U 0x620621403525453351441230c0542248424510984d115003e009) b2Z))
 (b2U 0x7630425624706142454735123130796854123089310a69d950c4822db029a765432108ac62269d950c482279829a765431028a060669d950c841519289a76543120482489e2994d08422a0c89a7654312086e30b04510948a413094403e127) (b2N (b2N b2Z
 (b2U 0x506151056563674543421332420c1141251450604a04c806803e009) b2Z)
 (b2U 0xc0ae0625084ec6a8268ca864ca2412f0ca8642183e20d43b2a190860f48380a84490620a20d086403e048) (b2N b2Z
 (b2U 0x1293031a2bb23209aa0918601a0521214308520988d095003e00a) b2Z)))
 (b2U 0x1499d09594d1c0591d50c4d04c82619d50c409c060197685423106ff10a615d908c41bf4249857642301545086299d508c05a21247a6853420150a1a284490620a89221c103e0c7) (b2N (b2N (b2N b2Z
 (b2U 0x46cc0a8a68cb028e8ec628a6424130eca68403bae20d43b2a1900eeb48380a84490620a20d094403e048) b2Z)
 (b2U 0xace86024e8ae06aceaa86642c824130eca8640389300cbb42a1810e0d48344244442610a40d086403e048) (b2N b2Z
 (b2U 0x122450655761634562414330876a540132edc50a59e950408fb70c1a678542130e9e18a5da150480fa7861c2140652448650a092219003e089) b2Z))
 (b2U 0x67345064537751625348732142231098765432109d780a61d590c48121c2298765432016f270a61d950c8422b1a498765432018de689e69950c8427f18279a65432019fa605a5e14d08423e14279865342105de4899e6150c8423e0c278965432105de28a88488888c214826103e167) (b2N (b2N b2Z
 (b2U 0x10642543567765457543231210c0340a28428610a40c216103e009) b2Z)
 (b2U 0x2832a313a3ab2c0b939a0a1919084bac321810eb148381288442850c21481a103e028) b2Z))))
 (b2U 0xb8391b2a29bb3a92a1bb1a2118884c32ba101898e84530cae8402663a10d3c32a11881a25094f0ca862406854153c32a18811a150350cea86042519215433aa18091464834ecb0864206811253b2c2181099f4454ecb08602467d10c53ab2101899e30514eac84026678c0cd32ba101899d24534cae8402667490e08a89241880e803e1c6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x10b22820b3b2389ac3a9a9a118904c33aa18906ef9492f0ca68421bb650c34ba9a1086eb9032d0ea6840359e10cbc329a1086e93430f4ca86025b98c0d3b4aa18816e028330eca8642151c90d3c329a10856214382281450608a41310c803e128) b2Z)
 (b2U 0x282322838b09b143b232a09399a904c3b2a18905423832ed0a86421544d13d4b2a188154e302d4f0a6804351ca0b3d42a1810d4718388688488884c214806403e0a8) (b2N b2Z
 (b2U 0x195d58580c9550c918904cd048261d950c843ab1a1c0340a44430610a413114403e029) b2Z))
 (b2U 0x18144150559c9021d4dc94d18d0884c225d95084c1a6cc179865430128532065da14d084202c4898675431026d7106255d90408e15b0198765432106d268a61d950c481b51a17a865312407c4609ea1950048de71817a568432105124a1e95a1048c1319228a567412304644859e255084c1600c2679854201354a3061a55cc85015f0a2869574301257028701504860a213215003e207) (b2N (b2N b2Z
 (b2U 0x11652737606467545524343120a2122220c22610a40d086403e009) b2Z)
 (b2U 0xac6ae82c08a84ce4aec6428642612d0ea864039a300c34ba9a09060350340a424486108c0b08d003e048) (b2N b2Z
 (b2U 0x140d9501498514c48d1084c261d950c843b34219876543102edec05da614d004bba8c1c2142242442510990d115003e069) b2Z)))
 (b2U 0x1d405d91c0c59961098d614dcc850902259d5084c197321a95673241065ac126995d040c996301897564231064a98a615d8c50813f244a85763214049c90aa159d084c176a22a76584210357688629d58c5081959848a567431206544a1e95a104c8194921869573214048a289a165cd04818f86867598321404a218b085029830914415003e1c7) (b2N (b2N (b2N b2Z
 (b2U 0x29b0322b30aa922318921198843cb29a09073788584284484544920c816103e028) b2Z)
 (b2U 0xc2aee02a608eca4c4eca6864486210d2ea608435e5424b53aa0109db050330eac8260570d124c2bb208195fa444d0f2a604835e4a134bd2a0091db028312eac826057e89244abb208195c324520a22421610940c80e803e108) (b2N b2Z
 (b2U 0x64704271635653574154233210c0540648444850c41440e103e009) b2Z))
 (b2U 0x1024124865704573655735324310a8675413209e4c0a619d504c0a79b01986754321084c722619d50c842121c27896543210948621e25950c4823a182796853421092a521e5a15084c232142796854210388c50625d58d0841a49288976542130690489da6150c8422c0c876985421308a430b045049431414826403e1a7) (b2N (b2N b2Z
 (b2U 0x35061540346743456415232210c0322228422610910c816103e009) b2Z)
 (b2U 0x30a2a332039922b392a1a91899084b3ac209906b08492ecb08046391a11533c2a18816ae49114eca684216b8a444b3a99200e9628952cae68421a60944d3ab19200da924940644450604a11180e103e0e8) b2Z)))
 (b2U 0xab02a10231ba991329a319208853cb2a11809d15094f2ca8426073541543aca0099147444f52ac86402744c43d4ab209181cd30514f2a8206451ca1648a49241880e103e0c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2b0bb0320939b03b21a2b91a0a990433caa190871a88330cea68421c6471433d2a1900ee218380a84490642a212215003e068) b2Z)
 (b2U 0x80ac0ec2aa8ca84eea48c2464662130eca684216ff00c34ba9a0095be50324224422608940c416103e048) (b2N b2Z
 (b2U 0x10814d5005989515854d048c1da614c8503a88c2c0340a42430520990d094803e029) b2Z))
 (b2U 0x419419cd010dc594d89dd50890d484261d94d080652622987653421094988661d950c48251e02987654310294780661d590c481e9c2298756431027a7086a19d50c48226242a8675431028989069e194d048184222a786534102610885e69950c8424d98279a6543201936605e6194d04824f942798653410293e505e61950c4817992279865431025e648682490890c41440e403e207) (b2N (b2N b2Z
 (b2U 0x6025146324253454132365108796543210ea92065a1d50c843a9c41c0542212321510940c80e203e049) b2Z)
 (b2U 0xa0860648ca6a8ce4ac2864a42188a88488888c21481c103e008) b2Z))
 (b2U 0x180d0151d188c1148dc619914548c8425619cd0481e0c88958674301270f20655da10c049e14219586741320548d06a15d900c49ddb01a75864031277e906619d50c841cf148a76854123051a50a5d6190c84146141968754321076832259e15048c1d78c2a57864321075c3065961d084c1dc062965874321076e18701510888a41141a403e1c7) (b2N (b2N (b2N b2Z
 (b2U 0x60b0042c08c68eea8ce6a824a642130eca68403c5a20cc3b29a100e3084350eca86403c5920d43b2a1900e30443152ca86241bdcc0cd3ab21810d5324380a84490620a20a20e203e0c8) b2Z)
 (b2U 0x28d00ae4c0ca2ec6a8e86a646842130cea864218ff00c4bb29a10863ea0320a24430620a20a20e103e048) (b2N b2Z
 (b2U 0x180944099495114cd055084c25a1d50c483b9c819786543102ea7086259d50c40bb7141c0940a24310510988d20d003e069) b2Z))
 (b2U 0x4056063503516754267574321234210987654231094d11261d5908c4253424a87653412096a922a1d58d04825aa28a876541230a0e60aa1d9508c428214498765412309f850aa1d5908c428212498756412309f848b01508920c41420e103e127) (b2N (b2N b2Z
 (b2U 0x650546407513556634143232210c2122220c22608920c80e403e009) b2Z)
 (b2U 0x21832a3a038b23b9b2298a99110844bb29a0816a660382281490848940c40e103e028) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TLRRR : E19B.Tree :=
  b2N b2TLRRRL (b2U 0x10acc02e6ae0a2886caaec8ce65286244112cea6482031a1244b3aa09900bd84552eca8642039d9154bb2a19080e664352eca864203958154bb2a19008e460352eca8642038d3154b42a11880e248552aec846203851254abb211880e044552aec8460237d10d4bb2a19080de35152eca86420374d14d3b2a19080dc31134eca8642036cc14d3ab219080b725134eac864202a8914d3ab219008a62432f4ac6842023c54454ab192080c2149152ac8264023851542bb219080940d134cea8462022831608a213054814403e2e6) b2TLRRRR

set_option maxRecDepth 100000 in
private def b2TLRR : E19B.Tree :=
  b2N b2TLRRL (b2U 0x1c095199c0e1115c9590cc609a51d944c8425e1950c80422cc4978654302108b30a5e19508c4025c84978654213009720a61d590c8043046498756430210c118a5da1508c4039c4497685421300e710a5da150840c3544197658423100610925d961084c018422a87654320108ad12a1d950c08422b42a876542310096c12a1d95084c025b02a7856432010c09929e1590c08430262a6785423100e691299e15084c039a42a6785421030d490699d6108c4018224a67584213006088aa59d50c8402a14898765432100a651261d950c4802994286975432100a83229e1950c840298c4a7865431200a630a61d950c8403a86898765423100de19261d95084c037862c11441481a103e3e5) b2TLRRR

set_option maxRecDepth 100000 in
private def b2TLR : E19B.Tree :=
  b2N b2TLRL (b2U 0x2751653884316576274013879452643210796854321009f58261d950c80427544987654302109d50a61d950c40826d41987564320109949261d590c08426522897654321009741225d950c48025d0289765431020954069e1590c40824c64a78564301209318a59e1508c4024444967854213009110a59e150840c23c41967584231005b09259d61084c016c22a7685423100829129da15084c020a42a78564310208c7229e1590c408229c4a78564301208a709e6194d0840221887a86542310080611ea195084c020182a78564310207a5a29e1590c4081e164a78564301207858a299d4d08401b948a876543210068512a1d950c4801a142a8765431020665062995cd084012928a87564321003a492a1d590c4800e92296a75342100863225e1950c8401f0c4978654312007c30a61d950c84012068987654231003819261d95084c00e062c11241882a103e505) b2TLRR

set_option maxRecDepth 100000 in
private def b2TL : E19B.Tree :=
  b2N b2TLL (b2U 0xa8cf026d0e864a0650ec8a86ec4b06a8422112eac826400432444bab21890010c8912eac864200432144bb2a0990010c5112eca862400431244bb2a1908010c4550eca8642003b04543b2a118800ec0950eca8426003b01543b2a108180ac0330eac82640042a44c3ab21890010a8930eac86420042a14c3b2a0990010a5130eca86240042924c3b2a1908010a4514eca8642003a84453b2a118800ea0914eca8426003a81453b2a108180aa02ed12a86420012243b44aa1188004888ed12a84260012213b42ca1908004850ed0b284620012123b42ca1098004845512ca8642001d44544b2a1188007509512ca8426001d4154b42a190800c49152d0a846200312254b42a109800c48552cb0864200311454b2c2118800c44952cb08426003111454b2a1908007311152ca8462001cc2454b2a109800730534d0a86420030a44d342a118800c28934d0a84260030a14d32c2190800c25134cb084620030924d32c2109800c245241880e103e584) b2TLR

set_option maxRecDepth 100000 in
private def b2TRLLLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x48c0a64c682a6ca26a842810ead2680439ca1152bb49a100e72449822a2490620b08d086803e048) b2Z)
 (b2U 0x1c0a14109c59915ce248dd4d9144c84261d950c48275c4298756431209d708a61d590c842619c4a78654320198870a61d950c842619a4a785643201988689e25950c842839827896543201a0c60661d950c48246142987564312091848a5e194d0482460c2978563412091828b02510910c214826103e187) (b2N b2Z
 (b2U 0x65064564571543735413232120c1144240c22608a413094803e009) b2Z))
 (b2U 0x4052670751646753542657431332210987654213079f80a61d950c805e760196857413204c30925e159048c143c22a98564031279ac06a19d50c48179248a97654213079090a6a19508c419e9449a8574132066c492844505088c0c10e103e127) (b2N (b2N b2Z
 (b2U 0x30aa02b02b23b1b2a39191a099084c3b2a118871b88930eca8460391212543b29a00970449150eca68205aa9144d432a1018f2430514eac68241a78944d3b2a1018dde24580a80c88608a40a80e103e0e8) b2Z)
 (b2U 0x2b0bb0091bb03389a2aa19a12a0904bc2b1a010e419112d0ae860438fe145343a980a163a48550cea620498cd20d43ab188125664432d4ea684216f864434baa0109d6318381280c50610a40b20a203e0e8) (b2N b2Z
 (b2U 0x9595c15c8c518d0c515048c1daa14d0807b70c1c0948641448610a413115003e029) b2Z)))
 (b2U 0xae2c0a46ee0a864ca88c4ae28c4846220cf12a846026b59133c4aa11881ad64352eca864208798154bb2a1900a1e60352d0a846208752154b42a1180a1d48352aec648208711254abb2099021644552aec8260485910cd3b2a190821b31134eca86420868c14d3b2a1900a1a30334eac6842085c944d3ab2189021524534eac8620485490e08a213814814403e1e6) (b2N (b2N (b2N b2Z
 (b2U 0x2ca0a80a46e2c4ac68648c2860d50ea86403c7a80c534a9a10871d28584251448610984c80c403e048) b2Z)
 (b2U 0xc08a0ea28ec886aca8ace426642412d0ea8642170b00c34baa19085ba503412444426208a0b08d003e048) (b2N b2Z
 (b2U 0x620521603525446341541230c0541248428510984d115003e009) b2Z))
 (b2U 0x419415d1949d9d5c50e10d890c8c84261d950c84257622987654312095b80a61d950c80656601978653421063108a61d950c84254264987654321095298a59e150c48233a429678543201898906a1d950c48189a226a875431208f4509e25950c4824f0c297865341205e018a844848a0c41441a103e187) (b2N (b2N b2Z
 (b2U 0x506150516653471463234413220c0940a40b08544940c806803e009) b2Z)
 (b2U 0x80c446aca2cea8c8e4a26862412f0ca84261a3640cc3ab190a068c84550cae842619b4914c3ab218905cc15181284450620a09309c403e088) b2Z)))
 (b2U 0x2c10a68d0eb08c0a6a26e524e684864212ed0a864206df30453ab211809b6c8514eac846026d720c53ab211809b4c4530eca864206cf014c3b2a19009b2c03152ca8642067a32454b2a19009938c52f0ca64820602224bc32a09901648852f0ca8460256620cbc2b192081258492f0ac8264036e113cd32a118819e4d0f34ca8460264d31543b29a10818049150eca8624059121543b2a190095948350eac6842049514543ab218900db445152ca648206b8a2454b2a09901a5284f34ca684206b8643cd32a18901a518512eca684203043453cb2992080c10c930eca864202ec31508920c41421a103e366) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xcad0208e28ce60e8c4e6a82a664414ed0a6840397d1453b4299200dce44912eca68421b7cc43cc32990826f63034d0ea82407bd070d344aa0901ef01834f0ca8640356c545343aa1180e511494d0ea8240763050cbb42a0901db00c380691490890c414114403e148) b2Z)
 (b2U 0x2bb301ab2830ba2922a18992118843cb2a190855490382228422608a40c416103e028) (b2N b2Z
 (b2U 0x15026065446346573435213210c1140641430620a10a40e103e009) b2Z))
 (b2U 0x440126770615754356248436531232098765432106b4c8661d95084c216302a976543210856c06255d9048c1adaa8a7865341204c4a225e158c850144282a8657432107be8a29d5a10084ddb22198756421306b6591e9a14c508131144795863124051050a2959d08c41ef9247a6584201376c4859e5610c481378a8679584132063e291d96610c4818f86876598413204de193025089830892819003e227) (b2N (b2N b2Z
 (b2U 0x10162455267356348534234120c0340a48448510910e093003e009) b2Z)
 (b2U 0xa8cc0a4ca08a9062ea4c2468624130cea8624181a20d3b42a1900e6748381244430610a08d095003e048) (b2N b2Z
 (b2U 0x640545263616251653153232140a0524224421620a21221e003e009) b2Z)))
 (b2U 0x57161062574650876354352442331208796543210669221e25950c48199481876954321066112261d950c48193aa29875641320602a125e195048c1762829875641230574a06615d904c8136a44976854123049890a5d960c49018ea227985631420654611da560d0841400a8679583214049028b08502848c20b08d003e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x2aa332900aa1b22398a1919084c33a99208732488f30ca84261cccc1434baa109873718580a844848a0c415416103e068) b2Z)
 (b2U 0x3830a28ab3a0239b29b392a1990904c33a9a100e07c0312eca8640381a80cc3b2a190853a342f52ca6840380cc0ad433a19085fa242cf52a684037e460c2cb39a08152c14320a24430610a413114403e0e8) (b2N b2Z
 (b2U 0x50104567246725643412335210c0344241448608a41140e103e009) b2Z))
 (b2U 0x502550164286437654435421331096875324019e2a129e195048c2762829687542310860721e25950c84248188789654231096c611e25950c80627181896754321095c521da614d08424e8c8769854132089230a1e558d0841f88a887965324106a4293045229211118826103e167) (b2N (b2N b2Z
 (b2U 0x601530145676741453432512230c1124211304542940c414103e009) b2Z)
 (b2U 0x2ce2a804a8c6a30e468c8a64642130eca86403acf00cc3b2a19085e74c930eca864217a930cc3b2a18816b04832f0ac6820584510c4bb29a08159f2830f2ca8620563860cc3b2a18815830c342242442860c41441a203e108) b2Z))))
 (b2U 0xeca28a90ce8e10c42c6a70c8a46446212cb0e864203f7014b2c3a19008fdc032d0ae862403f2414b42ba18810fc9032ceb0684203ee144b3ac218900df8452ceb08620437e10cabb4211808996852aed084620265a0d433aa11880fa60550cea846023e980d3b42a11880f94854ed0a846023e520cc3b2a19080f830530eca864023e0c0d434aa19080ee290f4b0c82460254a13d2c3209018952834ead2864203dc943d2b4209180f6244f4ad0824063d890d048a0a21180e403e2a6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xb108133122a9a9ba29a219084c33aa10986d695150cea84261b4e50cbc329a1086d091130eca86205a3640cc3ab219086a085130eac8620578610cc3b2a1009e7524330eac862416e054543ab21810d9c14381281450610a41311c403e128) b2Z)
 (b2U 0x14159d0d4d8518dd5c50d518904c4825d9610c80693c219865742310a4ac126195d0804e8f3019685743210a4aa225a15d0084e8f2819568743210a369225961d08c428da449658742103a2890701508909141181e003e107) (b2N b2Z
 (b2U 0x26061535647654472541332120c1140641430608a413094803e009) b2Z))
 (b2U 0x1c0500d85c9498da105d9515d4c90481e2594d0842044827896534201811205e1a54d084202c42786953420180b10661d950c841b3aa298765432016cea8661d590c841e4a829875643201792a06615d90c84144a4298576432015129066195cd08419ba22986573420166e885e6158d0841619827985634201586605da560d0481398a276958341024e628702508860c40b20c803e207) (b2N (b2N b2Z
 (b2U 0xc48e0a8a4cce46c2e2c6a26a62480d530a86421cfb10cc3b2a190874bc0330cea86421d0210d343a9a09074044340a44450620a11241e003e088) b2Z)
 (b2U 0x2aec08cea08aea8a702c6648462412f0ca6824194f10cb43aa1810e55c0330eac8642195210cb3ac21900dfa44341241448610a40e087003e088) (b2N b2Z
 (b2U 0x50461654765347623314225310c0342248442620a20c20e103e009) b2Z)))
 (b2U 0x473540427658751363654361253210978564321056722261d590c48157c819876543120540691ea194c90414b9847a8564301251e605e55a0c50814512487965341204e23221a5d5084c1350c287956342104a02a21a55cc9041308a4869573214049428a81444860c214826103e167) (b2N (b2N (b2N b2Z
 (b2U 0xa4ce0ac8a6e028cca8e6c2866442150cea86241bf25243cb2a190873090380a84450510910c816103e048) b2Z)
 (b2U 0xac44aca6028ce4aa6268862412f0ca864217aa444bc32a1900de99030f2ca682416a864434baa118859b18941221430610a41309a203e088) (b2N b2Z
 (b2U 0x84095499190cd94c510c84261d58d0843b64818967534102ece5065e1950c40bac0c1c0940a24430610a41311a403e069) b2Z))
 (b2U 0x194945c0991590d0990d50c48c4259e1508c426ac4296785423019ab10661d59084c1c94229875642103725086619d5084c25c3029867542103970c05e2595048c26898278965412039a2605da255084c2280c276895421038a030704504920a912816803e147) (b2N (b2N b2Z
 (b2U 0x41059518c5d51619d50c8c8842619d4d0807abaa2c2120621428610910c816103e029) b2Z)
 (b2U 0xac4c0a28aace688c684e862464212f0ca684219a220cbc2b1a100e9984352eac68421a7d80d3c32a1900e9e5030f4ca86205a6060c3d2b1a08160314380a884844a08a0c416203e0c8) b2Z)))
 (b2U 0x8e40aec60c8a64aca68c8e22648212f0ac8420675e40d43ab218091cd64352eca846206858254bb2a10099996034d0ea8602452120d342ba18109a34454d0ae8602465110d4b2ba188117f25150eac860245d090c3cab218901ef1514f0ac8602477850e08a21191481c203e166) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x10b2830832238b2a1bb2a29918904b3c29892070b8852cf0a82641a6e124b3c2a09185d08454d0ea864219091453cb2982096f93092f0ca8062571c5253c32a0118e9614580688488604910b08d003e0e8) b2Z)
 (b2U 0x8313023aaa01bac3893b2a1990904c33a9a100d8fc0312eca8640363a80cc3b2a19085894c32ed4a6820561520cac339a010d87442cf34a6840363460abb54218815460c322221430610a40d114403e0e8) (b2N b2Z
 (b2U 0x54519d41d19d0d8d514c8c848261d950c843ac9a1c0344241428610a413114403e029) b2Z))
 (b2U 0x55d8d6141d900d584dc90dd08c50825da15084c22fe029876542310875491a9e1504c822f50489765432108bb406619d4c50816c42489765312404c308a29e55084c22e1416a785342105fa4a1a9e14c9041e4124698a5421304e218a48448620a852218203e147) (b2N (b2N b2Z
 (b2U 0x811067405445667335235432120a0322221430620a10d106803e009) b2Z)
 (b2U 0xcae064ac408c6c8a862648a24190a84490620a20d086403e008) (b2N b2Z
 (b2U 0x110a1b12b2b1a8a228918601a0522218304520988d094803e00a) b2Z)))
 (b2U 0x1405841d9011d58d0a191cd948d0c84261d950c841c46019876543210536992a15d908c4186244976854213059e9065d5a104c81bba24a75683214062688a295d90c841a8948968754231050e312615d8d04819e86898576423104a819282442860c41441a103e147) (b2N (b2N (b2N b2Z
 (b2U 0xc082042ca8caa702eec68a648624134eca84063cd6324c33aa099072d88930eca846216ce12453b2a0190efe4d114eca82605c39315433a9a09071a49152cea84063c7d21543b29a0905d145150eca6428198911454b2a11886e0189152ca84261b6461543b2a19086520d112eca8064360032453b2a0118d5d0c580681488608a40d095003e1c8) b2Z)
 (b2U 0xc0a402aca4aece68506a88626842130eca8642189b00d433a9a10862548342242450604a41141a103e048) (b2N b2Z
 (b2U 0x25031650614617765215434322079a6534120ee2592269950c843b8962c4342241450620a112418103e049) b2Z))
 (b2U 0x605305463772156485346375142231097685431029af10661d94d084214428987654310266708661d950c84267324987654321099ec8629d9508c427eb0489765423019f6c061e595080c621281a87563142051a89261d5900c851f221798654231094251229d950840e3c1418a765341207c04a1ea158c50817a9248a756420135d648708502908920c80e203e1e7) (b2N (b2N b2Z
 (b2U 0x1054d5814851950994d0c8425e158d040bb0e01a1121221430620a21321a103e029) b2Z)
 (b2U 0xa0c2c0ae0ce868a6a88e48462642130eca68043b0e80cc33aa1810e218834ed0a8620576d20d3b2c21881656443512ca86205aacc0cc32b9a08153924381244430610a08a80e403e0c8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLLLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x189a820928aa9a2a110a184c3b2a18816d2c0342248462620a91241c103e028) b2Z)
 (b2U 0x526605460217553442546731433210987653421094d22261d590c841f8428a86753241094c912a15d908c41f8224a976531240a0860a259d4c8502821428a76542130a1c48b015048a0c21480e103e0e7) (b2N b2Z
 (b2U 0x650517520655643362321443210a0524224421620a21221a403e009) b2Z))
 (b2U 0x5064604507462184535426351233210976583421074d48a6195d0c481f850298657432017dd4065d5a0d0481f6c22a6875431207d2a0a95e18d0481c5a42a8756342107c660aa15d8d0841f3942a86573421053248b024888a0c21180e103e127) (b2N (b2N b2Z
 (b2U 0x301a02a329b10a9319b0a8a9118a04bc32a0109f4288350cae68043d01145342ba109874144542241430602a41221e003e068) b2Z)
 (b2U 0x329b23823391aa1b3bc2a99209084c3b2a189064cc0342241444860c41440e103e028) (b2N b2Z
 (b2U 0x64670524654357623532413210c0344241448608a21280e103e009) b2Z)))
 (b2U 0x5016277387016454624548354321320a9765342014b348aa5d94d08412c52189765431204c940a25d950c40931d0187965342104c5209e61590c84130c2279856432014c10869e560d08412fa2298765342014bc589e9a150c8412e9428a756342104b848a29d58d08052d9215689a4312046a18b04450620b04c40a403e1a7) (b2N (b2N (b2N b2Z
 (b2U 0xa048ace028468ca6ac24866a212f0ca86421c99415343aa19086e948584291488888c20c80e103e048) b2Z)
 (b2U 0xc02a6e08a6468ceca8cae8644a22112eac6842176280c3cb2a19085d790382228422608a413098803e048) (b2N b2Z
 (b2U 0x265652064563153135443210c0940a24430610a41311c103e009) b2Z))
 (b2U 0x5054672601545242636531234310a687543210972a0a99e150c80655a48a67854231093090a5d5a10c841d3228987653241096c612259d4d084253948986753241092051302522911141880e103e0e7) (b2N (b2N b2Z
 (b2U 0x70416543654765752514332210c0320a28428620920c216103e009) b2Z)
 (b2U 0x280aa29b2b39aa31221099188432bca009969484330cae8642178d844c2b3a11885f560912eac682419e8c43b42c9a10868b15180a88484890b051816203e0a8) b2Z)))
 (b2U 0x1baa3022a329bb2b894243921c10989054bb2a19008e398530eca86420576524c3b2a1908169944f12ca8462078a423cc32a09901e1904f30ca8460278240bc34aa09901a488512eca648204fe1244b3aa09900bf84552eca864206e1814c3b2a19081df35130eca86420778d14d3b2a19081dd31134eca86420770c14d3b2a19009da30334eac68420278944d3ab2189008d2450f4ca684205f0643d4b2a099016f1852f4ac684202b8543cd2b19208109148f52ca826402b451608a20a413094403e2c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xc48a4e8c0c248aea62a66824130eca86025c0f00cc3b29a1085e785130eca8620555610bcb42a0901edb282ed30a68421bf464434baa1180ee818344242442610a41321a203e0c8) b2Z)
 (b2U 0xa02c206ce8a0ace4a4c868644862130eca862415cb00cbd32a1810d7150320a24424610940c816103e048) (b2N b2Z
 (b2U 0x1005995014ca1d4d5914904cc8425e1590c04bb2262c0340a48448848c41441a103e029) b2Z))
 (b2U 0x507435636585345462917621423210986574231086308625d9504c8217aa4987654132081aa12259d50c48211a6889675413208389925da14d048206a4897685423106f69126159cd0841f6a2898657324107ac8926195d0084ddda2189567341207544a22595cc85015a122789563142080c2921e558c4901b60a287596342108081a21d658c9041fc864875963214066018b01504911141881c103e227) (b2N (b2N b2Z
 (b2U 0x50561653272645364413232410c0342241450490890c80e103e009) b2Z)
 (b2U 0xa0ca22cae6a0ec508ea684862864150eac680259d980d432b9a0815ac4434f0ac862416e0e2543ab1a1085b9383314ac68025878c0d433aa18905d22830d2ea8642157460c3cab1a108530143812884888c4a092812803e108) (b2N b2Z
 (b2U 0x1292812a0a18a32a1909861090310a14304510984d115003e00a) b2Z)))
 (b2U 0x21467615245065376654354213089657423016c94061e558c9041b1c8496857413026c52061d96508c41b0c2295867342014bc2a304450520984e112403e0a7) (b2N (b2N (b2N b2Z
 (b2U 0x29b328832aa2a1321a09119883c4b29a10873d884cf12a86403cde20c3cb2a1900e5e84330cea86205c6520bd432a18816fb30381288488644a40a40e403e0a8) b2Z)
 (b2U 0xc0a80a204ae8ca68cac6e2466842130eca8642185f00cb42b9a09061584350cea8642184920bd4b2a19085fe30312cea68403594a0d4bab2190853924344242448604a21180e203e0c8) (b2N b2Z
 (b2U 0x998d55855109cd450d0c4825e1950c843b0c219875643012eb24865e158d004bab0a1c0944241448610a41311c403e069) b2Z))
 (b2U 0x2460532546516473461354210967584302184908a9d9610c8061222498765432108001a304544920c41611a103e067) (b2N (b2N b2Z
 (b2U 0x26517543045745462416332210c0320a28428608920c816103e009) b2Z)
 (b2U 0xc02802ac4a8ac7024ea8c64a8642130eca86403af300d43b2a19086b048344244444610a09181a103e048) b2Z))))
 (b2U 0x10a8c06a8e08a64c90a6ec292ec2464212cf0a84620552314bb42a18901508852ecb08426053a114bb2c2188114b8432f0ca84602521914c33aa109814260530eca846204dd544c3b2a11809325452f0ca684204a1445343aa10980e55052ecb0864204411452bc3210981084454af0c862043f510cc2b3a118813f24912ace824604f8914ac33a190811f1512b0ce846204585242cb3a10981151450cb2e684203c83442b4ba118809e0c90cb2e8426027431604a11241281c103e2a6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x101922b19a8aa9328a18a104c3b29a100ed261150cea84261a49814c2b3a1900e72251812884888c4a85281c403e068) b2Z)
 (b2U 0x20ac08c4ec6eae8a90e26846a624130eca8624150b10cc3b2a1900d41c0330eac864214f610d3c2b21810d3444344244442610a40e086403e088) (b2N b2Z
 (b2U 0x53016043647645563413252210c0344244422610a40a20e103e009) b2Z))
 (b2U 0xc98104dd915cc9509d955048c425da150c4820e442876954310283710659d6108c420b4229675842301831086559e0c9041d2a24956874231053a889da255084c1c10c285967412306ca28b04510908e052816803e107) (b2N (b2N b2Z
 (b2U 0x1841d818c55d91518c914c48d08261d950c483a7aa4c2141244462604904940d003e029) b2Z)
 (b2U 0x3a02a1ab9333982a0c23198a9092034bc29a108664882f30ca68241978b13cb42a18815fd28382288482848a852818803e068) (b2N b2Z
 (b2U 0x740216605435546453512334210c0340a44450610a40a20e103e009) b2Z)))
 (b2U 0x1d8cd585e1c0858184cd5150d1449082a5d94c490180b02a976543012600c069e5950c8417fa8897a56402315fca06a61590c4817ea289a675314205e0512699d5048c17b9429a657314204904925e9950c8413e8c896a7542310494313025088c2940c80a203e147) (b2N (b2N (b2N b2Z
 (b2U 0xeae0ca0a8a4ec2c6886ac268446212f0ac86205b1e1453c32a1009f014834f0ac8402785d10c3cb2a1180f343092f0ca68205c6c64434ba99200f161890d2ea64209cc060cbc2b1a0096441512f0ac84603900524bc2b21009ec614381280c828a0c214816203e148) b2Z)
 (b2U 0x38aa28389018b2c231a3b231299084c3ab219085f438530eca862417acd24c3b2a19085e234512eca64821774c244bab210985d730512cea684216cca444b3a990a05a228512cae682415f89444b2b9920859124912cae642815a8914b43a990a05ed1852d0ae64821738524b42b990a05bb14580a80c44860c414426103e1a8) (b2N b2Z
 (b2U 0x670450524635876643453232110a1120a20c30620a21221a103e009) b2Z))
 (b2U 0xd85d181460158d9461d11cc8914c4825da150c84274c41a7865341209cea2261d950c84265268987654123099898a9da150c4823fa48a67854213090490aa19d50408e1f241a8756342105148a29e158c4901cda227a68541320932511a9e15048c232942768954321072c1a1da25504c8140064768954123050818b02508904c40d08d003e1c7) (b2N (b2N b2Z
 (b2U 0x260150156523741756341542320c1140a50c50520904c212803e009) b2Z)
 (b2U 0x2b38a8a03ab03b229bba1a19118904bc2b1a010ea59032d0ae8604367e10cbc2b2189059d382f52ac86025a9cc0cd33a9a09058028334cae8602563490cb43a9a08159518384282448604a21320b003e0e8) b2Z)))
 (b2U 0xc8ae680e2aca0e70c84a684a6c42642130eca846207b24244bb2a11881e1904f0d2a8264076e2144b3a9920820d84912cea8264082e114533aa118819264552eca8642083d8154bb2a1900a0860352cea846206152154abb1920810e44952aec826402cd114d3b29a10817331134eca8642058cc14d3ab1a1080b425134eac862402b091608a20a40a20e103e1e6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x382a0b122b1a1bc1391b32a099084c3b2a188162984330eca86241c5530cbb429a100f1448330eca86403a1d10cc3b2a188170a2832f0ca68205c2860cc3b2a18096240c380a88488888c21481a203e0e8) b2Z)
 (b2U 0xa02c0c2e4a6cae62af0e88468642130eca862056b700c4b3aa1900daca0312eca862416ad5244b3aa18905aa5432d4ea864216a540cac3b2190855f442ed52a8642169460ab543a188155914320a22428610940c816203e108) (b2N b2Z
 (b2U 0x40c4909590d558d1085422559d040cbb4301c0541260c30510990d115003e029) b2Z))
 (b2U 0x564171035766207645424752343120897654321090940a259d50c80641ca2879654321090520a1e5950c80640c8179865432104f908a699d50c806402a2a7965432108fea0a9e5950c8063f281a8695342108fa90a9a614d08413ea2286a75432105aa28b04450620620b08c403e167) (b2N (b2N b2Z
 (b2U 0x60526364671365732152443210c0520624424610940c816103e009) b2Z)
 (b2U 0xa608caec02e48ce866ca28644a210f2ca860439f59244bb2a1180e3860930eac846035e9123cb4299200d90288f2d0a642094eca0c4b2b9a009666250d2eb0846218909234c2ba1081e3324380681484860920c80e203e108) (b2N b2Z
 (b2U 0x1b132092baa20aa9891a0601a11209882884c4684a20d003e00a) b2Z)))
 (b2U 0x1894dc54148d5d198d0d8510c842995e10c805d3604987654312074b80a61d94d0805d250498765341027474065e194d0805bf48497865341027032069d6190c8059f144a57864320172e31228428620a21309a203e107) (b2N (b2N (b2N b2Z
 (b2U 0x1a8390a322c33b29a39b228919084bc32a19086cf3892f0ca86421cccd24c3b2a18096fa303812844828a0c414426103e068) b2Z)
 (b2U 0xac8e60e24ea60a8ca8a864628c24130eca864218cf00cb3d29a0815f748340a48448620a20d086403e048) (b2N b2Z
 (b2U 0x601547503624542756423132510a0322228308504910c80e103e009) b2Z))
 (b2U 0x6502740360255416425631342130789654312099720a5e1950c8065dc81986754320199510661d950c805a3421a86754320188a90629d94c90064a9848a765413028c860702508620aa0b10d003e0e7) (b2N (b2N b2Z
 (b2U 0x941055194e059d90990d4c848261d950c843b1262c0344241428608a40d094803e029) b2Z)
 (b2U 0xac06ee08c4668a8a6e4c8246a42180a82448860c21480e103e008) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLLL : E19B.Tree :=
  b2N b2TRLLLL (b2U 0x15c59010c9e1980d1549098d59148c44261d950c4803ee4898765413200fb91261d590c0841e608987564032107981261d590408c1ee019867543210077122619d508c401dc4497a56430120c0a225e95900c483028497a56410320c2a0aa1e550c04839248a8795403120e4912a1e55040c834a42a8759430120548a2a1d6500c48152247a95643021092621ea55900c84249848a675432100b2522299d508c402c944a45241880e103e265) b2TRLLLR

set_option maxRecDepth 100000 in
private def b2TRLLRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2382b21931b0b93a2a1b89a912084b43aa1810ece88312eca6802582180c4bb29a09067e5430f2ca68025ae540cbc2b218095b5442ed30a8602574060c3cab2180961c14380a88484850940c416403e0e8) b2Z)
 (b2U 0x14598150190dd4d48d1c9d8cc9048425da1508c425944198675324107df092615d904c0987421a87653421091ca22a1d950c80634281a8756432106228a2a1d590c409742218a76541320a0661229d950084e7c181a9675413029f25062559cc9042859248956743021a1048701508920c41220e203e187) (b2N b2Z
 (b2U 0x25465730716654542415332120c1140a40c30608a413094803e009) b2Z))
 (b2U 0x180d41518d9d41509a05d15cc508c8425619cc5081eec84a8576342107acc229d6190c841eba4198675423107425129da15084c149142968754231079831259e15084c1e28c2965874213079e18b01510890a41121a103e107) (b2N (b2N b2Z
 (b2U 0xe0c26caec0a886aeca46886a2442130eca80247b1a40c4b3aa08196c588550ace80427a9910cd3ab1a010e3131114cae860438c0944532ba1018eb624582282430620a08a08e403e0c8) b2Z)
 (b2U 0xa08c0c20a4ecb08c6a8a66248642130eca8620591f00cbb42a1810e1088350eac8642191910bc4ab1a100e2f3034f0ca6824158c60c34ab9a100d3614344244424610a092816203e0c8) (b2N b2Z
 (b2U 0x64013645245563241353120c0544244444610a41309a403e009) b2Z)))
 (b2U 0xeca4286ecac6e8acac426ea284864200d52b08604273322354ac219009ccc84d52b08642073320b54c2a18109ccc48d530a8640273311354c2a19081ccc4330eca8642089f024c3b2a1890227c0530eca8620489f00cbc32a190821b8892f0ca8624086e214bc32a188121b8832f0ac8642086e124bc2b2189021b8452f0ac8620486e10d43b2a190821b48950eca8624086d21543b2a188121b48350eac8642086d12543ab2189021b44550eac8620486d10d08920c41441e003e2a6) (b2N (b2N (b2N b2Z
 (b2U 0x2046c8e0a84aca8a8ca48626212f0ca64821c8d424bc32a1180f2150350eca86421c75245343aa10986e848350eca8642162914543b2a118866a44980a90c90888c40c40e203e0c8) b2Z)
 (b2U 0x2b00ab29883a9ac12393b10a1a1904c3b2a19085b45834f2ca6842174540d3c329a1085ce48350eca8642173471434baa1900dc618380a90c848a0c411418803e0a8) (b2N b2Z
 (b2U 0x511686402375432469436225310c0341244450604a41241c103e009) b2Z))
 (b2U 0x6720647521502545345363411320976854213097510aa5d950c4825cb02a976543102970c06a61950c84254288a976543120924a0aa5d94d0841c0a28a97654312055688a29e54d08422a0c8a79854213086e30b02508942940c816403e127) (b2N (b2N b2Z
 (b2U 0x70426546735542638514331210c0340a48448620a20e086403e009) b2Z)
 (b2U 0xc0c2ae848a6cac650e868a24642130eca86043789325433aa1180e494892ead082641a1d1253ab419020e4d44512cea680439dca44b43a992085d01892cb0e680439a0344b2c39920857b0c980682442860c41441a103e108) b2Z)))
 (b2U 0x832ba9a018b2c2b13b1c23a3a92118904c33aa19081bc8c50ed2a8642075a2143b4aa19009d588330cae86240532114c33aa18901bf60530eca846204cce24c3b2a1188132384f30ca64820714c23cc32a10981a930530eca8462067cb24c3b2a11881972c4f0d2a648205f8a23c34aa1098168284f0d2a84206570a0c4abb1920811f24912ace82460350913b44a9a108180190ed12a84620598623b44aa10981641850cb2e8642038434432cb992081050c90cb2e8246038031604a1124150a5003e2c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x182b28329b2b90aba211b90a2189044bb2a0190eff88930eca826419da12453b2a0190efe343350ca84027be8c0cd3b2a1009e9d243152ca62841b98623d4b2989206da184f52ca80247bc460bcc32a0190ea714930eca624817f8513cc2b1900a60514380681488608a413415003e168) b2Z)
 (b2U 0xa08e06e2c06aa8aec8c6e4628424130cea8642159b00c33caa189056548340a484486208a0d08c403e048) (b2N b2Z
 (b2U 0x310520463754476653456213210c0344244422610a41220e103e009) b2Z))
 (b2U 0x2576045326565065474161432310867954210385f1066195d0c841c9c229867532410824c12615d90c841f992889576423108044921965cd084156868865973241074819304510908a85281c203e0e7) (b2N (b2N b2Z
 (b2U 0x65160355265254634432124310c0924211310490620a08e403e009) b2Z)
 (b2U 0x80a93391829b3122a22919a0844b3aa081967160330cae864219c16253c32a118857d5094ed0a648215f1225433aa1081d524830d2ea8642169c64434baa118855118980a824a18a08a0c816203e0e8) (b2N b2Z
 (b2U 0x60564512654626541315224130c0340a44430608a41241e003e009) b2Z)))
 (b2U 0x19c54419d5149811ce14d914890cc4821e59504c81acc81987654123068ca8a9e158d084183a88a7865421305f2a0a61d590c0855fa81a7586342104f09229da15084c12ba42a865741230670889ea158d0481a89887a865423105e2611da56108c414a0a4769584123067a28b02502850c40b08d003e187) (b2N (b2N (b2N b2Z
 (b2U 0x62c82c08ea2c4aa8ca4864260f2d0a68241ce22444b3aa1810f39882f30ca682419ea143c532a118872330981288482610a84b10d003e088) b2Z)
 (b2U 0xa04cc8aec0e82e6a84ac62866442150cea62085809215343aa0091e0f4834f0ac6204961110c54ab18210e0a30934cea64821520a2543b2a0901d6e28381240c50610a40910e803e0c8) (b2N b2Z
 (b2U 0x604160475253452563514323210c0341241448860c41440e103e009) b2Z))
 (b2U 0x632504686235626971473451543210978564321098918a5e1950c48238c4297865432018af1065e1590c481bdc22a87564321098898aa1d950c48238a42a8765432018ae906a1d590c481bda2298765431209ba50a9e1950c4826e8c298765431206ba18b02508920c41441a103e167) (b2N (b2N b2Z
 (b2U 0x50457537415672456163432210c09406414484a08a0c80e103e009) b2Z)
 (b2U 0xc02aa0e24ca26e8a6cc484868642130cea86421ae300c4bb29a1086b7a0320a24430608a20a80e103e048) b2Z))))
 (b2U 0x8ac02ae8a82e70e86c10c84ca442664130eac82460502814bc32a19008ce6852f0ca86420335a0d4b3aa190813f61150cea862404f9815433aa188113d60330eca864023296153cb2a190811d5114d0ea862403494153b4aa190813c4854ed2a864024ed20d433aa11881342c950cea846204acb154ac32118810928934d0a82460400a14d342a09810f828314ad286420250944532ca118809024952cb08264022891534c2a11880c21894d30a8264026861532c4a11880c10c92cb4e862402f0316049431211819003e2e6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2208ce6c0ea48ae684eca846462130cea86403a0a20c3cb2a18906cb6490f2ca68241b2990c4bb29a0816bb6030f2ca68025ab540cc3ab1a08153e442f2d0a862057b8a0bcc2b1a08162c24382281484860940c40e203e108) b2Z)
 (b2U 0xa802cea48ec2ac6e4ca864286a4130aec864214adc0d4abb2190852a6032d4f0684214a540b4d43a1890529303812814614a04a0640b003e088) (b2N b2Z
 (b2U 0x60502564745643436432513210c0344241448608a21180e103e009) b2Z))
 (b2U 0x563604565245733645982171423210a87653420182518a619d50c84206c4298576342107bb08a615d8d0805e0c219867543201824a8aa1d94d084206a82a8756432107ba88aa1d590c805e0a218a765431207ea48aa1d94d0841320a298675432104c818b02508920c41241c103e167) (b2N (b2N b2Z
 (b2U 0x282b2313a2b3229b39a10a1919084c3b2a1900f498432d0ea68025d2d20d43b2a1900f47443812844828a0c41441e003e068) b2Z)
 (b2U 0x12b032b0aa92322b20a1919883c4b2a190865b902f0d2a8624197a2443b4aa190865c88330aec648216792244bb2a118865830984281424642a20a80e203e0a8) (b2N b2Z
 (b2U 0x54058c15899150d148c8d042a1d950c04bb9a41c0542250c50608a20c816203e029) b2Z)))
 (b2U 0x95194dd9409cc05d5a1150d0c448829e194c49016d602a8965423105b2a069e1590c4816c22879a56421305ae605ea594d04812a1487a965321404e8509aa560d04816b12889a65423105aa312884888c2c11280a203e107) (b2N (b2N (b2N b2Z
 (b2U 0x3298a9ab0312a32a1920a19084bc32a1908732c0530eca68205cc700cbc329a1085f2844f30ca86241ba8a13c4b29a09071d18542242450620a21321a103e0a8) b2Z)
 (b2U 0x2c4e8c2ea8a804acd06aa68462412f0ac620857c2414b42ba08195ee8452d0ae820477be10d3c2b20811de44d14d0ea86205715245342ba18815db45152cae6420969490d43b29a010d460d12f0ca84063564314c33aa1009d2a0c381284450604a04e20b003e148) (b2N b2Z
 (b2U 0x620574507144336672154332210c0320a28428608920c80e403e009) b2Z))
 (b2U 0x4194159d0414958d219d49d090cc48261d950c4822346898765431208c91865da14d048271c4898675430129c5105e25950c84202c2887965432016630869e1950c0867028189765432109a298a25d950c4825f261968754213093e90a61d95040ca2e24197856312404ee88aa1d590804d1e221896753214087a50a259d50c0861994176895341206781a19e255084c12d862768954201348e18702510904c20d20d003e247) (b2N (b2N b2Z
 (b2U 0x105145203672615265434130c4341248442620a20e086803e009) b2Z)
 (b2U 0x2a2e0c488ae70cac68e48a4664212f0ca86205a8e40cc3b2a190868f38930eca86421a40e0cc3b2a19086a034930eca86421a84d0cc3ab2180969f30312cea682059aca0c4b2b9a0816622432d0ea8620597c60cb42ba188160714381281448860c214826203e148) b2Z)))
 (b2U 0x38289b3b02a0818b2a92229a3391219084c3b2a18901f690530eca862047da40c4b3aa10981f788512cea842067de20cc3b2a189020484530eca8620481210d43b2a190099b64550eca8642066d90d4bb2a190820760552eca8640281d80d4b3aa118815c48552cea8460257120d4abb209900fa44552aec826043e910cd3b29a10817d31134eca8624059cc14d3b2a188116730334eca86420434944d3b2a189010324534eca8620440c90e08a08a40a80e403e286) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xa062c0ca68ec886ae8c482644a2130eca68241932144c33aa109871048530eca84621b01124bc3298120e49444f12ca64803c30c24c3b2a109870928530eac84621aec924c3ab210986b624580688482888c21480e103e108) b2Z)
 (b2U 0xa80a92b0bb2b122a121a1988453ab2190859ea10f52ca64821674c244d32a189059c302f52ca8642166ca43d4b2a118859a28388648444604a20980e203e0a8) (b2N b2Z
 (b2U 0x66041043753645562514323210c05412444414908c0c80e203e009) b2Z))
 (b2U 0x1949d41c5180a1d54d9091d8c50cc84261d950c0863ae0198765342107d70a261d94c904233a4498675312408dc90a61d94c90417122498756421307b0889a61d5084c2361427a8563214079848a824828a0c21480e103e107) (b2N (b2N b2Z
 (b2U 0x10416547514663763534232210c2120624422610910c816103e009) b2Z)
 (b2U 0xa26c248682a4ca86ca42810caf2864039c210d2b3ca1908670445812a1490620b04d206803e048) (b2N b2Z
 (b2U 0x9923210aa329a930a0601a1124232304550940e092203e00a) b2Z)))
 (b2U 0x18a1d94c15180995055950c5084c19e25508c05c8441786594132071f0896259d08c05b198458679324016fc4915a25d0c841568c8568974231053831302508920d095087003e0c7) (b2N (b2N (b2N b2Z
 (b2U 0xb290b2b09a2b21aa10192190844bb2a189073e285c8242450520920c40e103e028) b2Z)
 (b2U 0x302a331039ab9ab1a1a31a2909084c3b29a10862a91130aec842618a1214c2b3a118862844930eca84621764c24c3ab210985d930512cea6428188ca144b2b9920862324980688444844c21480e103e0e8) (b2N b2Z
 (b2U 0xc98494099159515050c84c261d94c0907b95029876531420eab09261d95048c3a8c22c1120628310504984d414403e069) b2Z))
 (b2U 0x1159519c051415c910d5cc98c488c4261d590c481d4c287a96543210a02605a61d508c423f9447a8563241060a4921a9d4d0482360c8679853214094430a1e5950c481e60a878965312407ce28a814848a0c214826103e107) (b2N (b2N b2Z
 (b2U 0x250234526615361534432109875634021ec7222259d4c9043b11449786534210eb83225e19508c43ab8c4c0940621430610a41309a203e089) b2Z)
 (b2U 0xaeac30a88a6c0ca46c84842664212f0ca86403a4e40cc3b2a18906a04c930eac86421a8930cbac31a0816c04832ead06840389910c4b3a9a0096c22832d0ea8620568460cc2b39a0815990c380a82448860c21481a203e108) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLLRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x1320812a22b19b132a98a11884b2bc20118ed584330cae86421a81844c32ba1081de160312eac842079fcc0c33aca1081de9143812814888a0b091816403e0a8) b2Z)
 (b2U 0x1c0d18150dd851d891c95505944884c261d950c0868f6019785643210a3522261d950c8068bc819768532140a3a90a5d61900c868e2419865732410a328925d961048c28b222a856743201a2088681444860c21481e003e107) (b2N b2Z
 (b2U 0x605402483647251356154323210c0944244441844c21481a103e009) b2Z))
 (b2U 0x59d4c1855e11819d510dd14d0c884821e5950c841fec8887965431207f52061da550c841fcc4897856314207caa1261d5908c05d8a81975863142073691225d5904c81e318479865412305da609da560d0481cb0a876958321404ce28b01510848c20b08d003e147) (b2N (b2N b2Z
 (b2U 0x1b02a30abb21a39aa09b120a9890542bb209907474892ead082605d151253ab41881274744380a82441860c41441e003e068) b2Z)
 (b2U 0x3aa028b2b201a94339b2a120999084c3b2a1890650c0330eca864217c9324c3b2a188161048341248448844c41441a103e068) (b2N b2Z
 (b2U 0x18105959514d1dd8c950c4c848261d950c843b9262c0344241448610a40d094403e029) b2Z)))
 (b2U 0x651271557230624541633443210987564312053b80a61d58c90054e50498756413025374065e15904c094d481a9568324014ea49228428620a11309c203e0a7) (b2N (b2N (b2N b2Z
 (b2U 0x804ca06eac4ec28a8c2a68642130eca64821a86125433a9a10872629150cea64821caca24bc329a1086f519182281450620a11311a103e088) b2Z)
 (b2U 0x8ec80c2e0ac6a88a4c6aa26644212cf0a8604366620cbb2c1a010d6684350eac6804377d80d3c32a1810ddd50314eca86025768a0c53ab1a0095ba243812884884a08a0c10e403e0c8) (b2N b2Z
 (b2U 0x51650616513576764342423210c0522222301520540940e103e009) b2Z))
 (b2U 0x652015572663477424534312310967854132098d10a61d590c481c8c229867542130972c09e6194d080660988789654213097c609da2550c8422b0c8768954213089e30b04504920a912816103e0e7) (b2N (b2N b2Z
 (b2U 0x36550366515364645142423210c2122222301504540940e103e009) b2Z)
 (b2U 0x38aab032a0b28a3a99ba1a1190904c33aa1900e5fc0312eca68403a6a80cc3b2a190859b342f52ca68403a60c0ad43b1a0095fa242cf52a6840394460c2cb3a188159214320a24430620a213114403e0e8) b2Z)))
 (b2U 0x3a8a33a80b22c31ba0c212a33911990854bb2a190092c98530eca8642061e5143cb2a09181f89050f2ca846027de40cbb42a10981b088530eca842603321154bb2a19081bf60530eca846027c9524c33aa11809f3545530ca846207b94254bb2a09901e8505530ca8460279540d4bb2a11880f244952eac82640281114b542a190817c190d350a648205946254c3aa19081601852f4ac864204285444d32a11880ff14930eca846203f851608a08940c816103e286) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x20a8468c4a90ea2c6e4a86c6214cf0a86241c1d2144b3aa18906ed284d2f0a68403bbca0c34ba9a0906ed184cf30a86403bbc60cbb42a18905510c588688488888c21481a403e0c8) b2Z)
 (b2U 0xc82ce404c2a0e26a48a6428860ed2b0864215e21154b429a090575485152ca864215fcc13b4c52190852b0c5822884c1642a40a40a403e088) (b2N b2Z
 (b2U 0x261101625654545432433108796534210ecb2065a1d4d0843ac441c0544214321510940c20e203e049) b2Z))
 (b2U 0x4057067510534765446272451232310897654123089d88661d950c04a26e0198756431025a7086619d5048c226242a87654203189690661d9504c81df224978563124061088aa1d59080c56622179a6542310888611ea5950c84221181896753124087250a25d95008c61a1418a7563142077049229d58c8501d79228a7564203157848688482888c21480e803e1e7) (b2N (b2N b2Z
 (b2U 0x62160137357675514543241320c03442243085087045806203e009) b2Z)
 (b2U 0x220ca8ea0e84acc6886a6c8446210f2ca804639bd9444bb2a180963b61112eca840639158143cb2a009967650530eac8620599d143cb42a1809572290f2d0a820656bca13cb42a0811d4d28312eac86205998943cc2b21081e5624380682488844940c80e403e148) (b2N b2Z
 (b2U 0x1092812aa2a2a09a1909860290312218310510984d114403e00a) b2Z)))
 (b2U 0x136740451652635412875243130876594320169108699d650c841a422298765432106d0691ea5950c8419c988a8765423016bc6126195d08c412a92478569423014764869a15d08c052a8a4a58694231047628b02542920c416086803e127) (b2N (b2N (b2N b2Z
 (b2U 0xc8460acac6eb0e284e6826a8424134eca86241bee3244b3a9a100eec88314eca68421c8d315433aa18906dc48382281490620a10d094803e088) b2Z)
 (b2U 0xa2cca20ec80ce6aa64a84866824112eca8642187e80bd4b29a100e1d30320a24430610a413094403e048) (b2N b2Z
 (b2U 0x6456453601435241245332109765831204ec6885e5a14c8503b19428657941230ed4189a165d0840fb5061c0540648444850c41641a403e089) b2Z))
 (b2U 0x98108dd94d5c508dd1d5950c448261d950c8427bac898765432109ecb0aa1d950c84261a88a78654213097ea0a9e1950c40a69a81a876534210954922a1d950c4823b242a8756342108228a2a1d590c481c722289765413209d850a61d950c8424a8c8987654312092830b02508921185881a403e187) (b2N (b2N b2Z
 (b2U 0x10265665437345674452331210c0344221428608a40c416103e009) b2Z)
 (b2U 0x2bb32a1202b3b3b9b1aa1a1099084c3b2a19086bfc0340a44430608a41240e103e028) b2Z))))
 (b2U 0x108c208aec0ca8eaec248e87064a462640f30ca842606324154bb2a190818b64552eca864206298154bb2a190098960352d0a846206012254b3aa099017648552cea648203851254b3aa11880b844530cea84620620d44c33aa1900987345350ca86420618c44d432a1890185305350ca86402610c0cd3b2a190810c25134eac862402d49153cc29a108170190f530a648205f06254c3aa190816f185512ac684202c454454b29920810a14912eca864202c051608a091854815003e2a6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x13232ba2a21b038aa3b18a9990904c3b2989206eba0530cea6084381a124c33aa0118d8f8454ed0a64803aa512533caa0109ee11832ed0a824616a4314bb42a0901d490c380648448620a08d414403e0e8) b2Z)
 (b2U 0xc268c2aee8c04c2eaa864a86426130cae684214f2144353a980a154b504d30ea846214c4c2344baa009954e304b14ec682414b0544352b9892054514544240c42610890b08d003e0c8) (b2N b2Z
 (b2U 0x53012056346475634613245210c0340a44430610a40a20e103e009) b2Z))
 (b2U 0x818405d9c954d5d185cd14d08c4261d950c80613462987654321084d18659e1508c4212c42967854230184b1066195d084c20c4229865742103831086619d5084c2103029867542103840c062559d084c1b492289567421036d24861965d084c150862865974210354218704504920a91281c803e187) (b2N (b2N b2Z
 (b2U 0x811955195c4cd1d88514cc8842619d50c807a82a2c2120621428608920c816103e029) b2Z)
 (b2U 0x8ceac0a4ac408b062e6e8264862412ed0a8604380a20d3b42a1900e6548381288488610a08d087003e048) (b2N b2Z
 (b2U 0x20130452552345513424310c1144241444648a40a40e103e009) b2Z)))
 (b2U 0x1056467857455436016287252343210987654321063780661d94d08418c48898765431205569925da1504c8186a44986753214061e90aa15d90c08565a41985673142062a891e5618c490181942968753412046e3221a5d4c90413e0c4869753214054e30a615d8d084140068985764231047219282450844c21481a103e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x312081323291b2a29a98a19084bc329a10873191130eca86205ca640cc3ab2190868f85130eca862057ce10d433aa180973528330eca68421bf4644bc32a09816e818381281450610a41311a403e0e8) b2Z)
 (b2U 0x28b2b0a3a32832b8b239921990904c3b29a100d608512f0ca648215da124bb42990a05fb4854cf0a840637e9113cb42992085f9288ed30a68421570643b4c2990a058c18540a48441610a10d087003e0e8) (b2N b2Z
 (b2U 0x10261651373545764542343210c0322221430608920c80e103e009) b2Z))
 (b2U 0x15c1140d195d960c49d518dc8c90448261d950c842762a8a8765432109d6a22a1d950c84275281a8765432105688a2a1d950c841c71c2a8765431208b6692a1d950c8423b1a28a7654132096661229d95048c2461828a76540213884606699d4c49026c1429856732410858492a5d59048c19692297865342109323225da15084c23d0c297856342105e22a29e158c5081ef8a4a7856312405da28b015089211858824403e247) (b2N (b2N b2Z
 (b2U 0x588408d9595118d155084c25e194d040baf4819786534012eb7106a5d94d0843a7941c0541218308520990d10c803e069) b2Z)
 (b2U 0x2b1303aa8438aa2133218a19910843cab1a1086ad9032f0ac684034e210cc3b2a19085e568352eca68241ab180d43b29a09060c48314eca68025750a0cd3ab1a100e2b243822814505088c0c40e203e0e8) b2Z)))
 (b2U 0x231b3812282138b2a1ab1939b28a91884c33aa190818f88530cae8642063e11543b2a11881ff50930eca826407f5415433a9920821248930eca8264083d215432b9920821244930eac8264083d11453b2a19081ff31112eca862407f4c14533a9a10821229112eca8624083ca14532b9a10821225112eac8624083c91608a09241880e103e1c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x38b029331a2baa2a2341211899085343aa0901ef4a4530eca62481c5a814c33a98a1062184930cea824618da1153b429a1085a14514ed0a648217b91244bb29a1086e531130cea864034e4944c33aa10985d524580648448620a08a20e103e128) b2Z)
 (b2U 0x2b3901ab29ba9021b420a8a1a1090543ab1a1085b98c52ecb0862416d610d432b9a1085ad44381288488504940e092803e068) (b2N b2Z
 (b2U 0x206325465753516514413320a867534120ed32926195d0c807b1421c05442243045828c0c416203e049) b2Z))
 (b2U 0x1418c1855d15914ca10dc9d4d084c842619d4c9041f4c249867541230930aa29e1950c84247a88a87654321090ea06a1d950c841eb2288a7654132093861225d94c49024618297865342108fe3225da15084c23c8c297856342105f22a29e158c5081f08a4a7856312405d828b01508920c412216103e187) (b2N (b2N b2Z
 (b2U 0x101605246225651235443130c4340a44450608a40e086803e009) b2Z)
 (b2U 0xc28a2c0a84c70a9228e66a44862130eca86421a2710cc3b2a1908688c032cf0a8604385210d343aa1900e1444341244450604a41241c103e088) b2Z))
 (b2U 0x415d89821d541c4d5091d0d90cc884261d95084c1dc602987654320176f805e259500c49db48196857431204c10a25e159084c1434229785643021457086a1d950c4814f341a98564301276ac06a5d95048c1d9242a86754023158a9066a1950c4819e1489a8654302151c5066a15d0c4819a9289a85743021642486824505108c0c10e403e1c7) (b2N (b2N (b2N b2Z
 (b2U 0x322b82b0b02a3aaa1b91b1099a1084c3b2a09906ac84950eca68421cbd24543b29a10863745150eca84621b11124d3b29908272030334eac86205764944d3ab1908255424380688488604a40a20e203e0e8) b2Z)
 (b2U 0xce40c26a68eccea688eaa268442130cea8640354220cc3ab2190863a84350eca862058ed80d433aa18816194834f2ac68403828c0d432b9a100dd524380a84490510890a80e203e0c8) (b2N b2Z
 (b2U 0x505242461257436142363510a976543201ee4922a5d950c807aca28a976542301ec4892a5d94d0807b80c8c2142251444604a04c816103e089) b2Z))
 (b2U 0x19461409c598051d50d5d1cd90c8c84261d9508c425db24a876531420a08c1261d9500c4a7fb01a6785413208d89129da15048c250242a785632410794892a1d58c8501f2a2278a653412093862225d58d08414b928798563241074249304502908a40a80e103e147) (b2N (b2N b2Z
 (b2U 0x10461671454536563532432210c2140a40c48510910980e203e009) b2Z)
 (b2U 0xbb18831a22b3439aa1ba29909103c34aa18816c988312eca6820570580c4bb2a190865d2c2f2d0a86205ad0a0c4bab21809577242ed30a862056ec60c32cba18815760c382281490848a892818803e0e8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLLR : E19B.Tree :=
  b2N b2TRLLRL (b2U 0x5042677605436425367474352527361321097865423101132125e195084c044c8297865421031132065da1508c4043444976854213010d10a5da150840c43441976584231010d0925d961084c043422976584210310d086a1d9508c4044b04a876542130112c0aa1d950840c44b01a67854231010c91299e15084c043242a67854210310c90699d6108c4043224a67584213010c88a99d610840c43221c11441481e003e245) b2TRLLRR

set_option maxRecDepth 100000 in
private def b2TRLL : E19B.Tree :=
  b2N b2TRLLL (b2U 0x6501748075143642573751864347622312096875430210ad2925a1d50c8042b4a296875432100ad2861e5950c8403548487965431200d520a1e5950c40835481876954321008f1121da550c48023c42876954310208f1065d96108c4015c24976584213005708a5d9610840c15c21897654321004ee1225d950c48013b82897654310204ee06a1d9508c402d304a8765421300b4c0aa1d950840c2d30198765432100d2a9261d950c48034aa298765431020d2a869a5d508c4034284a6975421300d0a0a9a5d50840c34281a6785423100ae91299e15084c02ba42a6785421030ae906961d908c4032a24a5876421300ca88a961d90840c32a216a97542310066611aa5d5084c0199826a975421030666061a55d08c40100a4869574213004028a1a55d0840c100a1c11440b40d003e485) b2TRLLR

set_option maxRecDepth 100000 in
private def b2TRLRLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2b1aa03a932a2c09b9232091891834bc29a0906ce88312eca68421b28b23cb42a18096a928382281484860a852818803e068) b2Z)
 (b2U 0x61510657450763426347452243321089765431026b3206619d50048dac441896754123068ac8661d9508c4285b04a976543120a14c065d618c5081da244985764012358c9069d9610840ddaa217a865342105e6621e6158c9041e598489756431025b86062995d0c481f01287a5684012379a48704502848a40a80e203e1a7) (b2N b2Z
 (b2U 0x57406455571364732132236140c2140a22308502640b08a803e009) b2Z))
 (b2U 0x401560517502714734453645623321098765432107b580661d58d0481ea48898576321407b290a6195cc9041ec2249765841230618889ea194c9041d0984795683142079449281444860c21480e103e0e7) (b2N (b2N b2Z
 (b2U 0xea4c042ec0a8846ace8c68266a42180a88488608a40a40e103e008) b2Z)
 (b2U 0x30aa8132a3b1b2233ba921909908543b2a19085cda4312eac6842191280cc3ab1a100e428434f2ca6842190d40d3c329a100dee48312cea862058aca0d4bab1a10854924380a424506208a0c40e203e0e8) (b2N b2Z
 (b2U 0x620416605435647523514332210c0540644450608a40a40e403e009) b2Z)))
 (b2U 0x238830baa3a29b1a12a3099abb11901083b4c2a19009b1644ed30a864206c590d4bb2a190822460552eca8640289180d4c32a190822251152eca862408754154bb2a188121d50352eca864208711454bab2189021844552eac8620486110cd342a118822228934cea82640874a14d33aa098121d28334cea84620870924d2bb2099021824534aec8260486090e04a113812819003e206) (b2N (b2N (b2N b2Z
 (b2U 0x2b8b208131b83b232b29a121a98904bc32a1900f1f9032cf0a86421c78d13c4b2a19086e130380a84450620a21308c403e068) b2Z)
 (b2U 0xc0a60ea284ce6ecaa6c8a824642812d0ea8642172b00c353aa19085c9503422424426208a0b08d003e048) (b2N b2Z
 (b2U 0x116324620651753245353410c4340a44450620a11241c103e009) b2Z))
 (b2U 0x605104573035762546457326432121089765423109638865e1950c04a5860198756432107d50a261d590c40984c21a876542310898912619d50048e25a41a8756423105a08925e15900c4965a2179a654312095e606299d4d08423f1487a68542310942512259d508c063c14189765432106084a229d5904c81f31247a856402135fc486814848a0c41440e203e1e7) (b2N (b2N b2Z
 (b2U 0x50642564471635632123435120c03422414506208a0b10c403e009) b2Z)
 (b2U 0xa10811b922bb31aa2b1a19084c33aa09186929432f0ca82605a4640cc3b29920868f84930eac8260578a10cc3ab1920867324930eac8604396490cc3ab20118d4314382281450620a11311c803e0e8) b2Z)))
 (b2U 0x642ecc8a2f048a6c032e48e6caa864212ed0a86420733304c3b2a19009cbc8930eca8604272f21453ab218811cac8314eac8620472712453ab218091c9c4530eca86420723024c3b2a18901c8c0530eca8620471f00d44b2a18109968c9512ca8640265a314bc32a19081668892f0ca8624059a214bc32a188115b8832f0ac86420372124bc2b218900dc844f30ca86042659323cc32a19009964c550eca8642059922543b2a189016648550eca8620456d20d43ab219080dc44950eac8624037111454b2a19081a6289152ca86240698a13cd32a19081a6188f34ca86240698614c3b2a19080cf0c930eca8624033c31508920c41441a103e3a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2a81302b2323a8a39b9b12190899054bb29a010edc48350eca8604380110cd3b2a18906fb34314eca68403be8c0c53b29a100dd3243152ca68025b8460c3d2b2180960a143822814908c8c414214803e0e8) b2Z)
 (b2U 0xcae26ac0ea284caed0a6844266812f0ac8624156aa0c4bab21908559a02caf506842156220bcb541a09055728321218302542940c406803e088) (b2N b2Z
 (b2U 0x610645607327534425245313210c0340a42428610a40a80e203e009) b2Z))
 (b2U 0x15985591cd158091545c908cc8425e1950c84207c88a76854231081e9125e9950c8053d0a8879564231073a2929d6590c841ce868876a5423014f4193115048a0c21481c103e0c7) (b2N (b2N b2Z
 (b2U 0x1498c940998514c4d11484c261d950c807a8441c2120a14304510988d095003e029) b2Z)
 (b2U 0x18229339200ab2a1318a9219884d32ba190866d6054f0ac684036c940d432b9a1085b9445812884c2850940c416103e068) (b2N b2Z
 (b2U 0x547664152661342635354212100c0344244444844c21481e003e009) b2Z)))
 (b2U 0x1181c8404dd95c94d145514d084c225d950c481a3d029876543102699406615d908c41a5cc2879654312068d20a5a1d50840da5481967854321068b10aa15d8c9041a4b04a867541320690c0a1a5d4c90413b0c4857a64123047630b04424520984d415003e147) (b2N (b2N (b2N b2Z
 (b2U 0x281a3009b22aa1b92a1218a89053c2b21881708443812884888c4c21481c103e028) b2Z)
 (b2U 0x80c2a046ce2c30ee8a8ac4a6862412d0ae840635be114bc2b211885523834f0ac8604382cc44c3b29900a60a30330cea60285600a14c33a9881253128334cae86205690944d3ab180a154724530cae602495cc90cbc329900a60918380682448620a09320b003e148) (b2N b2Z
 (b2U 0x54267601354365746142353210c0340a48428620a10a40e203e009) b2Z))
 (b2U 0x9841d184cdd5198615214dd50c848261d950c8064ac62987654321092b1865da150c4827a44297685431029e91061e594d0481fc42287965341027f10865e1950c4827328297865431029cca0661d950c84260a6298765432019829865e194d048235a4297865341028d69065e194d04812b22297865341024ac885e5a150c842209427968543201882505da254d04812986276895341024a618702508920c40d20c803e247) (b2N (b2N b2Z
 (b2U 0x11756464507274336365423120a0922220c22610a40d087003e009) b2Z)
 (b2U 0x383081b282a1b2a32a21b219091084c3ab18a0162e84930eac62409ad210d3cb2a18816b55114f0ca64209a6d20cd32ba188169825180a484486088c0c08e203e0a8) b2Z))))
 (b2U 0xb023a82902bc11b1a32b8a429b1920904c3b2a1900924a8930eca86042492a14c3b2a1881123a8330eac8640248a924c3ab21810922a4512aec864204868244abb21890121a0512aec8620448280c3acb1a10811f8890eb2c6824047e2143acb1a08111e8832ead086420476124bab42189011d8454af0c864203192252bc3218900c64852ed0a68240470e24bb429a10811c38530eca68420304c24c3b29a0900c13052eb0c684203fca24bac31a0900ff2852eb0c682043dca0cc2b3a190809424930ace86240250914b3c29a1080921892cf0a6824024861608920c415086803e346) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x4c6a06a4684a28a28a6482130eca82605b5d80c4abb1a108672251822824908c2a91281c203e048) b2Z)
 (b2U 0x119d815152118d5d149d4c9848cc8425e1950c482944889876543021a4d20661d590c84292c289875643210a3d0869da1504c8294244a867540321a4c906a15d908c4292a24a857642310a3c887015048a0c21481e003e107) (b2N b2Z
 (b2U 0x643012475036657543532164120c0544244441610a40d106403e009) b2Z))
 (b2U 0x47026035725463364645312412086579341026ad08695a5cd0049ab24198765431026766065d5a0d04093d121a5786340124f430704544920c415106803e0a7) (b2N (b2N b2Z
 (b2U 0x3b302a1b38b3ab92a2309210a90984c3b2a190874dc032f0ca86025d0920cc3ab1a08174244341241448860c21481e003e068) b2Z)
 (b2U 0xca2ac404a02cc828a486426860f12ac6482194e1254c329a10865349134eca628415e0a24d4329892055e2850f4ac682415e0543c52b190a055e14580a844c1642a10c807003e0c8) (b2N b2Z
 (b2U 0x16457505642432736243531210c0342241450620a20c216203e009) b2Z)))
 (b2U 0x574617515076207566345434313220a78653124058780a9e1950c04961601a896543201582a069e1590c48160228a79564302154a886629590c481189c179a564213057e605ea594d0481299487a965321404e6509ea5950c0851c1416a9583412057c4a1aa561080c55c12198a654130257a306884888c8c11280a203e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x20a8048eac48c6aa6c46a8262150cea68241c09213cc32a1890728304f30ca86205ca8c0c53b29a09070d284d4f0a86403bf4a0c53b2a189057d245886824888a0c21480e403e0c8) b2Z)
 (b2U 0x40c8a0ea6a48c2c86e26a8642130eca642817b2814c3b2a09185eba032f0ca824617a240cbac32099059e2892ed0a624816c8a14abc3209905e518981224430620a09309a803e0c8) (b2N b2Z
 (b2U 0x650456507143546653143232210c0322228422608920c80e403e009) b2Z))
 (b2U 0x19161501d18a150c559209d484cc48225d9508c4224c6879685342109b3122259d50c8426bc4178965432106d90a25a1d5084c24f24279865324109b061261d950c482639649876543210990589ea194c90423c9448a675321408f8509a5e15048c21a1417a8564231046649229d59084c13692267895341205281a19e25508c4133864678954213045c18b02510904c21508d003e207) (b2N (b2N b2Z
 (b2U 0x18049580c551451dcd914c84d08261d950c843a7c64c2140a44304544904940d003e029) b2Z)
 (b2U 0x4a62aa460a8cc686ac288642130eac86403a8b00cbc32a189068e90541224430610a41311a103e048) b2Z)))
 (b2U 0xec46e08ac0a8cb042ea4870c6426842130eca8624070e214c3ab218901c384530eca86402669644c3b2a118819958530eac86402669544c3ab211881995452f0ca864207fd4453c32a10981fd5054f0ca862047e940cc3b2a190818249130eca862405e1214c3ab2190818245130eac862405e1113cc32a118820030912eca826407ecc14bc32a19081ec1912f0ca846207886243cb2a09181e11852f0ac864207b0544bc2b211881e21490f2ac8246078451604a112418816103e2a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x404ae2c0c62aca88e66a8284612f4ca82641c3940d33c29920870d48950eca648216dd123cb42a11886ed28980a884848c2c20d10d003e088) b2Z)
 (b2U 0xac40c8a0a6a88c4b026e286462412d0ae6824163e10d432b9a010d8444381284450620a20e08a203e048) (b2N b2Z
 (b2U 0x1015c99c1585914d8d04d508c8421da550c04bb3322c1140641450848a40a40e103e029) b2Z))
 (b2U 0x561860147056456518722743423231098765432108d580661d94d0481edc2898765432108d298a9da14c490233a42978654213089490661d9504c818aa2497865312407a088a259d4c49023094287a65342108ca3225e194d04819b06898765421305ac18a88482888c21481a103e167) (b2N (b2N b2Z
 (b2U 0x11064057623525643532432410c2140644442490890c80e103e009) b2Z)
 (b2U 0x283102929b0a391aa2a09989204c3b2a188167b902f2d0a682419f22433c4aa118858918980a82430510984d115003e068) (b2N b2Z
 (b2U 0x9b2829232b229218a1908604a2120a20c28610a41311c403e00a) b2Z)))
 (b2U 0x631601524654733467781944523210a87654321071d1865da1508c41c64419867532410715092615d908c05c44219867541230708aa2619d50c481c02a1a8765432106f4a22a1d950c805ba281a8756432106328a2a1d590c8057222198567324106a64926159d0c4819612197856342104ac2a29e158c50819f8a4a786540312496286619d50c48144868976854032146418701508920c41221c203e227) (b2N (b2N (b2N b2Z
 (b2U 0x3a1a83b202a138b1bb2a189a910a04bc329a0906cd85112cea86205ce552434baa11887305092d0ea648216d512344baa118870a308d12ea84261c60c143cb29a010e68150ed30a84621618523b4c2a109856614580a88481888c20b08d003e128) b2Z)
 (b2U 0x88230292b9a239341b2aa1919084c3b2a19086299114ed0a628418a1224c2b39892062644512cea64821880a24b43a9a0905721912d0ea6482187c624b2c39a0905ca0d180688442848c21481a103e0e8) (b2N b2Z
 (b2U 0x1894c108958514c4d15084c25e195084c3ae4228967543120ee0522259d5084c3b8942c1140622310504984d20d003e069) b2Z))
 (b2U 0x6525032670757645146454311230986754312097510a9e194d080668288a87654312098ea0aa19d4d080660a48a96754312097c90aa59d50c80668a41a8765342016ce8a2a59d50c84193a229a7654321089260b02508942c40b20d003e127) (b2N (b2N b2Z
 (b2U 0x120165456241653564234130a876532410ec4c12a1d950c807aaa48a876542301ebe9121e594d004bad0c8c03422424625048c0d095003e089) b2Z)
 (b2U 0x2ceac0a2a0e8c8e8a6a688646442130eac86043b1680cc32b9a010e3e8434f0ca6824195920d432b9a010dc2443512ac862057f8c0cc33aa188159628381244450620a08940e403e0c8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLRLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x10918098aa192a21aaa0904c3b2a1900ed3c0341254450610a41311c103e028) b2Z)
 (b2U 0x484d090c055094d0d9484311548920c41621a103e007) (b2N b2Z
 (b2U 0x610516737655638142524343210a2122220c22610a41221c203e009) b2Z))
 (b2U 0x41581514dd85019e0d8ddd14d08848225d5908c4192cc179865431027f5206619d4d0841fc448986754320165f106a159cc9041fa3048a75640123658c0661d950c841931a17a865314207cc611e615900c49e21818a567431207344a1e95a104c813612167895324107303119e6150840d3d8c1769584210357028708502848a213115003e1c7) (b2N (b2N b2Z
 (b2U 0x3302a338aa313a12b0921a0a90984c3b2a19087449112ed0a64281d0d214bb2c1920874344980688444844c21481e003e068) b2Z)
 (b2U 0xc0a402ac4aa4c70e48ca88626842130eca8642193b00d343a9a100e4648341244450604a41141a103e048) (b2N b2Z
 (b2U 0x34503564746657632625413210c0341244450604a41240e103e009) b2Z)))
 (b2U 0x506712765461785408135542432132097865342104f550a9e194d08053cd41897564312051540a25d590c40944d0187a6534210511209a61d50c84143c42698754320150d106a25d4d084122a42a78563420150a58a299d4d0481421428a67534201506505e9960d0481411225a7894321048818b04430620a84c20c803e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x1011b2382a0ab2a2a329a089184bd329a1087265112f4ca84621c8540d33c29a10871e49150eca6842162d14543b2a118866944980a844908c2c40d10c403e0a8) b2Z)
 (b2U 0xe026c082a08a824e4aec64a8642612cf0a8604376f00c34ba9a1085da503412444426108c0b08d003e048) (b2N b2Z
 (b2U 0x140525447366355431232109865741203ed8885e5a15084c3b21428967542103ec2505e5618c4813b5061c0942240c50844c41641a403e089) b2Z))
 (b2U 0x81581d1498c05199514d050c8c4259e150480e604419867532410956c1261d94d08065e988867954321095232304510908a852816203e087) (b2N (b2N b2Z
 (b2U 0x16062265101552423133440c05306143214a0610a40b003e009) b2Z)
 (b2U 0x1b00bac22829323b9921b218a91084c33aa018969558930cea80265a51614c32ba180969555130cae82065a51514bc2b1a09064c5112f0ca62841931424bc32990a062a5052ed0a62841a4d224bb42989206504852ecb068241a4d144bb2c190a0650444f30ac684217d8c43cc32992085f63090d2ea62841a0862434ba989206641850d2ae68241a0854434ab990a0664145806814908910918816103e228) b2Z)))
 (b2U 0x2b9b22a03b2129a438b232ac118919084c3b2a19081bbc0930eca862406ef014c33aa18811ef94930cea860247be514c3b2a19081ee90930eca862407ba414c3b2a18811ed90330eca8642027a124c3b2a189009e84530eca86042498e24c3b2a190092638530eca862405fcd24c3b2a190817f344f52ca684207b0c23d4b29a0901ec304f52ca682047acc0bd342a19081ac288f4d0a862406b0a1453b2a190811624914eca862404589144bb2a190817018912eca862405c06144bb2a19080af14912eca862402bc515088a0c414426103e306) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x983232392ba12ab192a099883543aa18906fca04d4f0a86205bf680cbc529a090700484d530a86241c14c13d432a190854c24589244450610a40a20e103e0a8) b2Z)
 (b2U 0xc06e0ea284ce8e2ca8ac68a4642612d0ea684215ef00c353a9a010d6e50342241450620890b08c803e048) (b2N b2Z
 (b2U 0x611054704554776346324523120a0920a20c28610a40d087003e009) b2Z))
 (b2U 0x56042575402535246761312433109678543201848a929a1d508c0609284a68754321070aa0a99e1508c4210a42985673241074c892961d90840d5222196857432107e22a25a15d08c41a20a495687432106a41a304522921111881c103e127) (b2N (b2N b2Z
 (b2U 0x14062056354635624542313210c0342228422620a20c20e103e009) b2Z)
 (b2U 0x233aa813281c30ba922a30992190844bb2a1900e7690314cea684219b55154bab2189060850381281428610940c816103e068) (b2N b2Z
 (b2U 0x130a9b312319a0aaa0918601a0522212308520988d095003e00a) b2Z)))
 (b2U 0x605406574342385441278376132215097685342106e31225da150c805b844198765431206d4992615d8c90417a244a76854130258c9066159d08c412ba2467895423104c23119e255084c1160c2685973421066c1a19d66108c416e86468597421305e018b01504860a20d095003e167) (b2N (b2N (b2N b2Z
 (b2U 0xca8aac4e8ac286a862648642130eca68421cca244bc32a1810f0388330eac68421b4614453b29a09072829114eca64281c8ca143d32a10986fb18580a82490620a21321a103e0c8) b2Z)
 (b2U 0x282b0bb02a11b2a29ba3209199084c2bb2091861748530ace8264185d124c3ab192085d630930eca64281758c144bb2a1081d5330312cea64281838a144b3a990825ff28312cae648218389244b2b9900a5ff24380688444844c21480e803e128) (b2N b2Z
 (b2U 0x510266336545646541232109765831240eda889e5a14c8413b6941c0942248442842c41641a403e049) b2Z))
 (b2U 0x5605374053435871526764214232109875643102863086259d5084c212ac89867542130846b06259d5084c26aaa8896754123098ca865e194d084251a8897865412038e6a065da150c8422ba4897685412038a29066195cd0841e0a28986574210370e88625d9508c427798479865421039dc6061a5d4d08427a0c886975324109c6311da6150480e710c1789563421080e2a21e558c9041b78a487956412036dc287025089051418816203e267) (b2N (b2N b2Z
 (b2U 0x61540266547632534324153210c0524222310490604940e203e009) b2Z)
 (b2U 0x2b2b8a3202b929b92b218a1919084c3b2a19086bec0341248448844c41440e103e028) b2Z))))
 (b2U 0xec40ace28c42ae08a6824d06b0e682460f0d2a8264058a214d33aa118816c64552eca864205ad8154bb2a190096a60330eca864025a53154b42a099016848552d0a8460259d20d4abb1920810c44952aec82640405114d3b2a190816631134eca86420590c14d3b2a190810525134eca862402a891534ba9a108165191152ca826405806153ac31a1080ff0d134cea846202a431608a212854814403e226) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xce4a0c8c82ead08ae4a6286644214cf0a82605b6e914c33a980a16dea0530eca820658321153c32992086dc5094f0ca864216811453c32a118853844912cea86403b68a44c33aa190853625130cea84621660924c33aa10985da24584244444602908c80e103e148) b2Z)
 (b2U 0xa019012a8ab18b122990a21833cac1a09053385134cea84621508a24d33aa09185332854d2ae682414b8342c53c98a1052b0c9812884c1642940c40a203e0a8) (b2N b2Z
 (b2U 0x1541855149d94ddc8c8c510c48261d950c843aa1a1c0340a44424610a413115003e029) b2Z))
 (b2U 0x18495d58589008d5950d8d1084c2619d4c900600d0498765413206c940a61d9504c09b4d01a86754230169730a1e59508c4209c82968754130283d2061da5508c05ff44496785413206c310aa19d504c81adb02857a64123053c30b04430508984d415003e147) (b2N (b2N b2Z
 (b2U 0x102667406347537154435523120a2122221308520890d106103e009) b2Z)
 (b2U 0xca8e06ac0ac2ecaa8686c268444210f2ca864219759144bb29a0095ff60382288482848940c40e103e048) (b2N b2Z
 (b2U 0x14576043652657632254313210c0342241450620a20c20e103e009) b2Z)))
 (b2U 0x1585c0dd90098d6150d95115d0c8484261d58d084189602987653420162380661d590c84188482986753421061a90a5d9610c48187a22798654312048060a259d4d084176142795683421060248a84450848c41440e103e107) (b2N (b2N (b2N b2Z
 (b2U 0xa0ac20c8ae48c6e8ce468264642130eac8640393210cb43a9a08172548350eac8602592910cc3b2a188173430330eca68205c5ca0cc3ab1a08164124380a844848a0c41440e203e0c8) b2Z)
 (b2U 0x39aa832139820b43b2a1ba09299084c3b29a1085f690330eca864217d4e14c3b2a19085ec34930eca8642178cd14c3ab1a0815d330380a88444850c214826103e0a8) (b2N b2Z
 (b2U 0x10416651475345736543232210c0322228422608920c80e103e009) b2Z))
 (b2U 0x1d914989900558d160524cd4850c1e2558d08425742878956432018a5086a6158d080657228a9856432108a488a69d58c9006571249a756423108a448a1e958c9042570a487a56423018a4285e69950c8419c868978654231067219302510984d054818803e147) (b2N (b2N b2Z
 (b2U 0x120410243562615325451430c0548642450620b051418803e009) b2Z)
 (b2U 0x3a30293a9b2398c3a2b10a92190844bab1a090676a0330eac680436b610cbc2b1a0905b25834f2ca68421aa940d3c329a1086a94830d2ea8640371c60d3cab1a09061b14380a424506208a0c416403e0e8) b2Z)))
 (b2U 0x38318ab081aba1c39ab23ab42a1a1109053ab4211809119852b0ec84620302414abc3192082118892af0c8462082e214abc321180a018832acf06482045a124abb4211880bf8452aed086402445a1542bb219080c06054eb0c684208452453ac32190820b4854eb0c8640280520d32bc1a1081164514ead0864202fd114bad31920810a288f4b2c862402c0a142bd31a10810a1910b52c826402c061610a10a10d087003e246) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x82301238b121b2ab191aa2988543b2a1908707490f30ca86205c38c0c53b2a1908713290d4f0a82461b8ca0c53b2a19085b1251886814888a0c11480e203e0a8) b2Z)
 (b2U 0xc2628caea8c0e4cc4a8648a642612d0ea864216db00c3d329a100da9503422414506088c0b08c803e048) (b2N b2Z
 (b2U 0x1014324256356534521409876542130ed2c0aa5d950c843b4301c1141260c22520990d415003e049) b2Z))
 (b2U 0x4357637625046716565412421308967543102927405e5a1508c424944289675324107490929e19508c0648a84a79654321090632304490620984d114403e0a7) (b2N (b2N b2Z
 (b2U 0x406203265574267645513412310c0541248310510688a406103e009) b2Z)
 (b2U 0x3b300a42b32a213aa891caa1191884bc2b2190865085130eca86403a15314bb42990a06834854f0ac8462193d124bc2b18120e4d44530eac846217c0924c3ab210985c12452f0ac682415f8544bc2b2118866b1492ed0a68403714344b3c2990a05400c580688482888c21481c103e168) (b2N b2Z
 (b2U 0x10902a11aa19a0aa92188602a0922220b08548940c816203e00a) b2Z)))
 (b2U 0x475404526463505626531233120987654310275980661d58d0409a1181985764310273a50659d60d0409ce8a1965784310268418692490890c416122803e0a7) (b2N (b2N (b2N b2Z
 (b2U 0x1031ba0b22b99aaa3a9328a1910844b3a9a100ec9842cf12a68241ce190cc3b2a18817126032ed0a86205c2d20cc33a9a08157b442f30ca68205bc8c0c4bb2a188157a24380a824888a0a40a40e203e0e8) b2Z)
 (b2U 0x232bb03a1a300b93a12a18919928843cab1a10863890380a88448520890c416103e028) (b2N b2Z
 (b2U 0x15084098951518d8c55084c25e194c5083afc249786531240eb1089e5a14c4903b8142c1140628310504984d40c403e069) b2Z))
 (b2U 0x9c5900c59c905515950d4d084c261d950c84264c829876543201993206259d508c4264c42896754230199310661d950c841a54229876543201695086a19d50c48223242a86754310288c90629d9504c82231828a7654130288c60702508620aa0b20d003e147) (b2N (b2N b2Z
 (b2U 0x8415958910d8d94c510c842259d4d0843aa1488967532410eac5125e194c9043af8c4c0540628424620a21309a203e069) b2Z)
 (b2U 0xa06ce082cea68ac8730c28624a44134cae8642196930d4abb1a100da248350ace86403ad510d4ab39a10865a34334eac86403688c0c532b9a100eb524350cae8620563050c52b39a08158c0c3822884c2848c094814803e108) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLRL : E19B.Tree :=
  b2N b2TRLRLL (b2U 0x5217037512564764301635472643210879654213009d20a1e5950840c27481976584103206508a5d9610408c19421a97654213009cc0aa5d950840c27301a67584103206488a99d610408c192216a98540132064509aa6150048c1914179a8540132064309e6a150048c190c198765421300f818a61d950840c3e061c91441481a403e1c5) b2TRLRLR

set_option maxRecDepth 100000 in
private def b2TRLRRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x202c8ca48caa68d0e526a864642130eac86403b0610cc3b29a0906d04c92f0ca86241b3d30cb43a9a08168348350eac86025af110cc3ab1a0815a22432f0ac8620564450cbc329a0815880c380a844848a0c41441c203e108) b2Z)
 (b2U 0x405643076506127653426345132251097685342108131222559d040ca8530198576324105f69126159d08c417ca2489756312407c6609e95a10c841e51287a568412305ec48b01504860a20a80e103e0e7) (b2N b2Z
 (b2U 0x26045547614363526154332210c2120a20c28608920c80e403e009) b2Z))
 (b2U 0x601570543837425637635476423211098756432107db80a61d590c805f660197856431207d720a5e1590c805f5481a8675431205c090aa195cd04818aa228a7563412052a60a5e194d04816d8c297856431205fa28a82450850c214816103e127) (b2N (b2N b2Z
 (b2U 0xc4aa0c2c08aa86c48a868266442130eac862418e2444c3ab210986b990512cae68043b1214542bb2099063848950aec82461ae52154ab398210ec444980682450610a40910e103e0c8) b2Z)
 (b2U 0x282380b029232b929b21a989219084c3ab21900e49c0344244424610a092816103e028) (b2N b2Z
 (b2U 0x65567205166377423413232140c0342241450620a213118403e009) b2Z)))
 (b2U 0x1518195cd1019d4859d491cd08c44c825e99508c4120284a79564203147ea069e61504c811d244a79854123045c90a9e56104c811ca2479a6543210480621ea559008c51f9817a98543120474521ea615084c1171427a958431204724a3045048c2c40680a203e147) (b2N (b2N (b2N b2Z
 (b2U 0x6c48c02aa8e7068ee4aca826424114eca86421c98d13d4b29a09072030380a88488610a413094403e048) b2Z)
 (b2U 0x4cae0a8c02a86cae68ac2684642130eca840276d620cbb2c2188158485130eac640295ea10c533a980a15d428512eac8640371c945432ba09185be24580a824904908c0c08e403e0c8) (b2N b2Z
 (b2U 0x10414d09594d919484d0c8425e1590c087b6481c0541228428610a41309a203e029) b2Z))
 (b2U 0x145d916011d5941848d91d4c8c9048c1e25950c4825d3248a76531420966c1225d9500c4a57b017986541320974aa21e994d048259a88879654301295ea0661d58d08414aa28978563241052a891a9e1504c823e9447a6854123093c509ea158c9041819248a756321406544899ea150c4823e8c876a854213093c309e2958d0841818a887a563124065428b015089091852819003e207) (b2N (b2N b2Z
 (b2U 0x507141062476854256243531320c1140628310504984940c403e009) b2Z)
 (b2U 0x30b00ac231232b9a49a38a1a911884bc2b2188169385130eca86025a45324c3b2a190868d4c330cea62805a21224bc32a1081e8348350eac648039391253c2b1908262644330eac84603744924bc2b1a0815b31512f0ac8420798850cc33a9a0096550d12cf0a648215dc324b43aa1081d610c380a80c848a0c21481c203e1a8) b2Z)))
 (b2U 0x9b021023a8b129c2b211cbaa921884bb2c218109bd8452ecb0842066f210d33ac219009bd4494ceb0840266f110cc3b2a19081d335130eca86420740d0d43b2a18901c931150eca840266d0c0c532b9a08118325114cae8604257c914532ba108196c2432d4ae6802460c544b52ba190095f1492d4ae840265b050cc3b2a19081220d130eca8420636030e08a89241882c203e206) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x3a2b028b829b22922bb11899121884c3b2a1908702c4330eca86421c0700cb43a9a09061084350cea8642184d10cc3b2a19086da30350cea68403b94a0cd33aa1810df724344242448604a21280e203e0e8) b2Z)
 (b2U 0x6acace8a8ea6028d08a62846424130cea862415a220d3b42a190856448384244424610a08d095003e048) (b2N b2Z
 (b2U 0x506150624746634473413253210c0342242442860c41440e103e009) b2Z))
 (b2U 0x1594cc16109d951d0959e04d048c4821d9650c482194219865742310754c1261d9504c81c79a2987564123080860a61d9504c820c964987654132082c58a5d61908c420314498576412307f2509e15a4c9041f592478569321407a8489e19650480ddd12186759431207122a219d65048c1ed8a286579431206301a1d9624c5081ed86476589412305c618b0150890914160a3003e207) (b2N (b2N b2Z
 (b2U 0x99450d814d895050d48d042619d50c087a9e0191111211308548940c816103e029) b2Z)
 (b2U 0x3b09009bb0192a28aa2a1a10984c3b2a190867498330eca802659ba40c4b3aa081966e88330eca842619cd8154bb2a1908671602ed30a842616ac613b4c2a1081d4a18382282422520990d415003e0e8) (b2N b2Z
 (b2U 0x560465412775627641324115230c0341244450604a41241e003e009) b2Z)))
 (b2U 0x18054059d514d411ce091914890cc8425e195040c9ac48198765432106a8c2261d95048c1a3aa2978563412060aa229e194c85017da82a786540132582a06a195d048c1a022276985432104e2321da61508c411b8c476985421304a03099e56108c41910a4679584213066c28b02502850940c816103e187) (b2N (b2N (b2N b2Z
 (b2U 0x81300982931232a9a29a210983b44aa188173b8830f4ca82461ca14134c3aa0990705289812814886209a0d08d003e068) b2Z)
 (b2U 0x328ab0b900b2aa3b1aa1992219084c3ab21881613851530ac82065810c13c4b2a0811e0a30352eca684036f8a444bb2a0091dd428312eac864215209454b2ba1018dda24541248442620a21108e403e0e8) (b2N b2Z
 (b2U 0x260626401554635513441230c0542242430510984d115003e009) b2Z))
 (b2U 0xc985150dd944899949d0c150c842a1d950c8426f184a8765431209bc60a619d50c8426f14498675431209bc50b904888a0a41240e103e087) (b2N (b2N b2Z
 (b2U 0x8d88190559515d450d048c25e1950c807b0481c0542218310508984d10c803e029) b2Z)
 (b2U 0x32a2833b9a0339b1292a109a190853cb29a1086b950380a424506208a0c416103e028) b2Z))))
 (b2U 0xea8cd060a84e08a68a4d0c2a68e2462410ed2a8462053a2143b4aa118094d8830ecb2846205321144bb2a11880e868530aec842604f1813c4ab2190092e5910f2ca846204b5614ac3b1a1081215112b0ec842604614142b4ba190810e4910cb2e8426041121432cba10818fa4830acf2864203c914432bca10980a0444d0b2e8462042ca2342cba1098106284cb12e864204146432c4ba11880b7188cb12e842602a861604a11240d087003e266) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x80e48c08aca868ea4b026a624264114cea682419e1525432b9a100ead44350eca684219e0b1452b39a010ead24380a824c1850c212819003e088) b2Z)
 (b2U 0x203103a8b2a321ab9a321289990904c33a9a10853bc0330eca864214e931533ca9a010d3948320a24430610a40d094403e068) (b2N b2Z
 (b2U 0x611056045463765437425332120c0340a48448620910b08a803e009) b2Z))
 (b2U 0x59c8c95c4c11598d4c91510c48261d9508c060ae0198765423108292925e19508c4205484987654132070520a61d5908c41d24249875642301541085e2994d0805cb8a898a65324014ea29284450608a41311c103e107) (b2N (b2N b2Z
 (b2U 0x67360212575435514524431320c03222283085087049806203e009) b2Z)
 (b2U 0x30208309a9a8a43bab39a2992110844bb2a009966190530cea8204798a20cc33aa1180e5955152eac680258c9445432ba180956a45150cae8402770510d4bb29a00955c19152cae862055cc5444bab2081965114581284430620908c096403e128) (b2N b2Z
 (b2U 0x1051580954d8d9148c4d08425e1590c087b64289687534012ee83221a5d4c9043bb0c4c0541240c50610a41309a203e069) b2Z)))
 (b2U 0x1855d055815885d50d890dd50c8c84261d950c8417460198765342105cd222615d9084c17124298567423105c489225d94c904149184897563214052460a255d9048c16f94289567413205be49288444844c21480e103e107) (b2N (b2N (b2N b2Z
 (b2U 0x408c24acac8d08e6e64aa86264212f0ca6820594210cc3b29a0907314c92f0ca86241ccd30cb3c2a188171048350eca8602593510cc3b29a0817182832f0ca86205cb860cbc329a0816330c380a844848a0c41441a203e108) b2Z)
 (b2U 0xac42aa4c0c4886c6a6288642130eca864037d300bcb42a190857c290f2d0a6482162ca243cb2992085cb18940a28424620a21311a103e088) (b2N b2Z
 (b2U 0x520546601554346723143632210c0344241428608a40a40e403e009) b2Z))
 (b2U 0x20150148d9c0dd51d904d518c48d048261d950c8424ec6296785431209cb10a19e54d080671c41879653412066108a9e1950c8426c28279865432019a09921e5950c8065ea6297685432108bc90a5da150c8061ca41a786534120498889e6194d04823e942768953412047418b04504920c40d08c803e187) (b2N (b2N b2Z
 (b2U 0x7151036805327644752453413209867543120eb8592619d50c843ad962c0521220c28610a852819003e049) b2Z)
 (b2U 0xaa08ac48ca60e4ca6c8246624181291490890c4160a2803e008) b2Z)))
 (b2U 0x340881bb2a283c1b2939ba42292119084bb42a18901d58852ed0a8620475620cc32ba189014d84530cae8620453610cbc32a11809307052f0ca846204c1c0cbc32a190099c6452f0ca8642067190cc33aa109820a60530cea8420682980cbc329a1081815114d0ea842605a9415343aa108196a50350ace8642043d144b43aa18901074452d0ea8620441d10bcc32a10981e6304f30ca84206798c0c3b4aa10981e52850ed2a84206794a0c4ab3a091820524512ace8240681490e04a11241280e403e2c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x12b28323c3a2a0b2abb18a19189043b4aa190871288380a84490510910d095003e028) b2Z)
 (b2U 0xa2cc02a8aea868aecf02864462412f0ac6804368a444b42ba1810da185150eac8602567130d343a980a157748550cea6204962120d43ab188125994434ed0a68025648344bb42a1009d570c381280c50610a40e20a203e108) (b2N b2Z
 (b2U 0x120240153625164352414530c0944250c48682a411418203e009) b2Z))
 (b2U 0x5059408d18961dc9514c94d0c42619d508c4239444a7865423018e8a05ea5950c84232182a9685423108da3121da55084c21d0c2a9756423104ea29311510910c112816103e0c7) (b2N (b2N b2Z
 (b2U 0x560515016481753563243134220c0542248464608940908c803e009) b2Z)
 (b2U 0x80a8a84ce8e4ec306c6a62a42460d2f0a68241a0a20c4bb29a09067e2c912eca682419e8b13cb42a180960c28380a88484850a852818803e088) (b2N b2Z
 (b2U 0x812a2b1b2b1a9920a1908604a0520624430620a21311c403e00a) b2Z)))
 (b2U 0x195814dd094dd1d941c5a150c508c8425a1d5084c1c8b449865742310716c12619d5048c1c8ac89685743210716a2255a1d0c8418924896587423106249125961d0840d6a24197586423106e25125d619048c19a14295786432106e232255e19084c19a0c276589342105661a1d5a24c904159864765894213048618b01508909141181a103e1c7) (b2N (b2N (b2N b2Z
 (b2U 0xca08c46ea2c8ce4e8a8a62246130eca86421a48e154bb2a099073630952eca82461c98c154bb2a09186f830312cea82461c8ca1452bb2099067824914cea82461968914bb42989206f318580a844908c2c415424403e108) b2Z)
 (b2U 0x30a8329a9b23b3aa1ba2a19091084c3b29a090631a0384244424610a08a80e103e028) (b2N b2Z
 (b2U 0xd41590c85d995d90c8550d048261d950c843b91a1c0344241448610a413114403e029) b2Z))
 (b2U 0x67436015705746565437432213421089765342109cb10a25d94d0481fec22798654321097ac8a61d950c482823029876543102a06c0661d94d04823fa4298765341205f2889e29950c842319828a7653421052448b02510910a40a40e103e127) (b2N (b2N b2Z
 (b2U 0x1140d90995855d048d50c8425e1590c807b1c81c0544222428610a41309a403e029) b2Z)
 (b2U 0x20c686caa8cf0484cea6a86442212f0ca86205b2240d433a9a08164f48350cae8620589910cc3ab218815dd3032d0ea862058fc60cb42ba188162214380a82448860c214816203e0c8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLRRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x6c0280a8a68ac64ecaa482642130eac84207b5610cc2b398a105e344930ace62481a31113cac32099067e0c982282490884c41609a803e088) b2Z)
 (b2U 0x1c0d58150d19d5891d1455c4849084c261d590c84292e029875643201a4b80661d590c842924829875643201a49206619d4d0482892429867534102a249066195cd04828ea229865734102a3a88682450850c21481e003e107) (b2N b2Z
 (b2U 0x466012503472645653513243210c0340a48448510910980e103e009) b2Z))
 (b2U 0x5203760656246745655141432130986574320180541225d590c04a00d0195876342018012925a15d0c805b1c8487956340126cf20659d610c805ffc2496758340217fd08aa195cd0805a9304a57684320150a29308448510984e113003e127) (b2N (b2N b2Z
 (b2U 0xc0a80a8c4aac26ce24ac6264642812ecb082065d1a114b3ac20091f468434ed0a86421d1924533c2a1180f4648942242450604a05181e003e088) b2Z)
 (b2U 0xc48604cca6eca4a90a86a268242130eca826418ce224c3ab209905888494f0ca862418cd2453c2b2189058845130eca846035d0a253c32a1900d7419180684490620a10d086203e0c8) (b2N b2Z
 (b2U 0x710647704652564235254313210c0940644442610a40a80e103e009) b2Z)))
 (b2U 0x61354420761037185536547542321098756432015618065e1950c40957c81987564312054271261d590c4814d9c19876543210558685ea158c50814c1847a85640312522606299d4d08412b14879586314204c6512255d908c41259418a567431204ee4a1e55a10408d36121879653241050c3121e5950c4093d8c1879564310254a28681450848c414426203e1e7) (b2N (b2N (b2N b2Z
 (b2U 0xacae8a02c08ce468aec464862624134eca68421cacd13d4b29a09072230380a884888c2c114814803e048) b2Z)
 (b2U 0xc282a6ca0a4882ca84a68642130eca8640378f00cc3b29a0905e090544222428610a41311a103e048) (b2N b2Z
 (b2U 0x60562601354543426152343210c0540624430608a20c80e403e009) b2Z))
 (b2U 0x651516043645616257544232310876954231098b10a1da5504c0a66c41987564213072108a619d4d08425530898675421308ecc09e2595084c264182768954123092c30b02510910a852816403e0e7) (b2N (b2N b2Z
 (b2U 0x101620252554654534243130a786534120eb2a229e1950c087ac248c03422484646088c0d08c203e049) b2Z)
 (b2U 0xca4e04c0a2ac84c288462866130eca6820598f00cd42b9a100e53242d14ea8640394c60acd439a0815940c342251450684a411418403e088) b2Z)))
 (b2U 0xca286824cec862a8aea686c404642112eca846206c62244bb2a10981b188550eca6842071924543b2a19081ad48950eca862406b521453b2a19081c130914eca86240704c1720910a40a80e103e0e6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xa0c208ca04a8e68ceec4a4866224150eca82407b8e314bb42989207098852cf0a826418fa124b3c2a09186b78454d0ea864216bd143c3529a100ee62914ed0a86025604344bb42a1018e1d0c580688488604910d08d003e108) b2Z)
 (b2U 0xc8ea0a2e470aa80c8eac44628624130cea8642161b00c33d2a1890585483422484426208a0d08c403e048) (b2N b2Z
 (b2U 0x602456516426545143312309876542310eb2c11da614c9043ac0c4c0344241424520988d094803e049) b2Z))
 (b2U 0x1cd9581450115cd89dd4e11885088c4225d9504c822d62198765430128b380661d590c409dd4219876531420898912619d5048c22aa42968754013289490661d94c508168224987653124077888a61d5900c4967a217a96543120890605a61d5084c229942697854203186c505ea158c8501da1228a7564203158c486824828a0c21480e803e1c7) (b2N (b2N b2Z
 (b2U 0x47151026574654672253431320c1140621310508984940d003e009) b2Z)
 (b2U 0xace44062e8a0ce6d08a86862ca4212f0ca8642189220cbc2b2190854184350eca8642189120d43ab2190854144350eca86241538a0cbc32a189054e18380a84490620a20d106403e0c8) (b2N b2Z
 (b2U 0x11920118aaa0aa1aa109860490310a14308520984d115003e00a) b2Z)))
 (b2U 0x601501734237654354697458432521098765432106fb88a61d950c841be62198765432106f780a61d950c805bd60198756432105c708a61d590c80568c2198765432106f298a5da14d0841bc242a7856431206ee88a9e1590c805bb221897563421049c48a1e5590c841270a2987654312046018a88488888c21481c103e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x206408a2af08b068c4ec6c8a6424134eca86421c9a30cc3b29a100f0a88330eca684035aa10c53b29a1087264c350eca86403c2920d43b2a1900d6a442f52ca86403bd860d43b2a1810d4e0c380a84490620a20d114403e108) b2Z)
 (b2U 0xc0a8cae204a8eaec866ca624486212f0ac846215ca1254bb2a109862360550eca862418852444b3a9920858528934eac84603834924d32ba1018e1b245806844425088c0c80e103e0c8) (b2N b2Z
 (b2U 0x8151950c5d9d5d908514cc884225d950c807b7aa2c1144240c42608940c416103e029) b2Z))
 (b2U 0x14d9515805cc0991d5cdd0d90488c4261d58d084159c28987654312089e691e699508c427e1847a965432109f6606259d4c49023c942798653142079e49229d58c85017f92287a65342109403221e9590c8417a0a878965413207c629288482888c214826103e147) (b2N (b2N b2Z
 (b2U 0x10462545637625876543231210c0340a24430608a40c416103e009) b2Z)
 (b2U 0x18320b129b2a23ac129baa0919084c3b29a0816c190330eca8642178d30cbb429a0816bf48330ace86421af110c4b3a9a0816b52832d0ea8620564060cc2bb1a0815860c380a88444850c21481a203e0e8) b2Z))))
 (b2U 0x2b0839b12b01aa2a12b1a13b2118884c32ba10819908434f0ca846206694253c32a188119950350cea8602451520d3b2c219009984494ecb08602465d10d43ab2188119631114eac8420664cc0c532b9a08119525134cae8420664890e08a89241880e203e146) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x82b28233ab1c290bb91b12198a104bc32a11886eea5130cea68241bb2844c3b2a1810e0785130eca6408363a114c33aa0811ee82c2f2d0a82047b94a0cc3b2a1900dd225130eca8024765490d34c2a0091edf1832ed0a84261694314bb42a1081d2f0c380648444620a912418203e168) b2Z)
 (b2U 0xb2b00ab392a29939ba411a218904b42ba109854d8452f0ac846215493253c32a11885404894ceb06842153d14533ac2118855044934cae864034c09454b2b98120d472452cf0a648214b4324c33aa09185460c580682448620a08e08b003e128) (b2N b2Z
 (b2U 0x710562604572436463435213210c0340a44424610a40a80e203e009) b2Z))
 (b2U 0x19d1500959c115605cd50d9d048cc4821e5950c8421548887965431208532061da550c842024489876543210826a925e19504c81f0a84987564132076aa065da1504c81a02449765841320670891e6195048c1ef98276958341205082a19e560c90412e0a4769583214045c28b01504860c20b08d003e187) (b2N (b2N b2Z
 (b2U 0x11574604673563226245332140a1124220c22620a10d086803e009) b2Z)
 (b2U 0xc0e220ae808aaec48e86c48a642612d0ea8602599f00cc32ba1900e548430d2ea6842187540c33ca9a100e09482d12ea68403948c0abd342188152d143412414486108c0b10d003e0c8) (b2N b2Z
 (b2U 0x206152052455345431421309867542130ee8c0a25d950480fba301c0942240c425209a0d215003e049) b2Z)))
 (b2U 0x647155741604546517385363223120798654132064990661d950c40991e01987654213064510a61d95084c190c41987564213064108a9e194d084174a48a8765324105ee912a1d950c8415c241a78563421048c8a2a1d58c9041292247a9654231063e51226994d0481228c879a65321404be30a84484604a40d087003e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x40c60e802a4c8aca8628a466210f2ca68421b321453c32a118872650984282482644920c80e103e048) b2Z)
 (b2U 0x312a8231033893329aa189a1920843cab21009e009032f0ac860255a21454bb2a09185ff60534eca8640358ca4453b2a1081d9628312eac864217dc944d3ab21018dfb24584282442510884c80e403e0e8) (b2N b2Z
 (b2U 0x10172554636182654532443210c0544244444610a05181a203e009) b2Z))
 (b2U 0x302453624870614526543512431098765421309e4c0a619d508c420e9c4789654231094e611e61950c8062d1817968532410922511e5a15084c2229428975632410688491da614d0842570c876985423108e4313025089451414826103e127) (b2N (b2N b2Z
 (b2U 0x65450460613564453132324210c1141248250444620a08e403e009) b2Z)
 (b2U 0xc0a80a20c8ea44c86aec62646842130eca86421ac700cb42b9a010eae8434d0ea86403ac120c53b29a100ea730314cea68403614a0cd32ba1810d8124341248448604a21180e203e0c8) b2Z)))
 (b2U 0x33aa2029381bb322921aaa189189043cb2a19081249110f2ca8620436a40bac35218090ce84352eca864204918454bb2a18810da60330ad48602433910c4bd3218810ce282af34c8620433860e44a20a40d106803e106) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x8e48ecae8c02c6a8ca4626a462412ed0a68241ba552534ba9a10871650382282490604940b08c803e048) b2Z)
 (b2U 0xa2c8a20ec80ce6ac88a68646424112eca864216f680bc532a18095bc30322228422610a413094403e048) (b2N b2Z
 (b2U 0x1414d94d4855190490d084c1a1e54d0807b5441c0544242428610990d08d003e029) b2Z))
 (b2U 0x15c185008d9c15d14d9518dd48d044825e1950c8422a6248a675432018db88aa1d94d084251602a87653420194380625d94d0842404a27896543210941209e25950c8064fc8197865432105d508aa1a54d08424f242a768534210494889ea5950c8424c98278a654312046e28a84450620a20b08c403e187) (b2N (b2N b2Z
 (b2U 0x99080d855518d0c555048c25e194d0807aa481c0544212308520984d10c803e029) b2Z)
 (b2U 0xc0a2e480c4c84a2a864a86c6212ed0a68421a25213cc329a09056b244f12ca862415ac514c3b2a19085420c588688488888c21481c103e088) b2Z))
 (b2U 0x18519055dd14114ca1505cd88d4c84261d950c805e1601978654321078122261d950c409c3481987654321053e99261d950c84150261a76853241077c9125d61908c05dea419756841320772892a159d0c08567221795864023176c5065a1d4d0841380c886975423107303125a1d50c409348c1985763421072a1a2615d908c413986498576431024cc18682442860c21481a203e207) (b2N (b2N (b2N b2Z
 (b2U 0xca8a4cec02a8a68ea6e82648642182281490620a10a40e103e008) b2Z)
 (b2U 0x2b8b38901b383b232a32a121a98904bc2b21810e3d90330eac8624162ce24c52b1a09060a30381284450620a21308a203e068) (b2N b2Z
 (b2U 0x36232402356564154542130c0920a24308520988d095003e009) b2Z))
 (b2U 0x5061065304357647763227454231210987654231094b1125e19504c0a45c41987564231094b0925e15904c0a45c21a876534210968922a1d950c40a34241a8756342109688a2a1d590c40a342218976543102a0a606a1d9508c4281144a8765413029f6506a1d5908c4281124a8756413029f648701508920c41420e203e1a7) (b2N (b2N b2Z
 (b2U 0x601520156473152653324451320c1120622302520984a812803e009) b2Z)
 (b2U 0x2b029ba183a8b3aa32318a1911084c33aa1900e64882f12ca6824197990c4bb29a0816b66030f2ca6820580140cbc2b1a009597442f2d0a862056fca0c4bab2180963a24382281490848940c40e203e0e8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRLRR : E19B.Tree :=
  b2N b2TRLRRL (b2U 0x832a3ab14301ab923b29b8c2a19920904c3b2a19080daa8530eca86402366a0cc3ab219080d8a4512aec8642035e8444abb219080d6a0512aec8640235680c32cba19080d48850cb2e8640234e20c32bca19080d28454ad2e86420315214bb42a11880d13892ed0a84620340e13d4b29a1080c1310f30ca6482033cc23d432a09180bb30530cea846202b8a24533aa09180a928514cea82406294a0cc32ba118809024914cae82460228915343aa118808f1892d4ea8246022c61604920c415086803e2c6) b2TRLRRR

set_option maxRecDepth 100000 in
private def b2TRLR : E19B.Tree :=
  b2N b2TRLRL (b2U 0x19cc55840dd4a20dd54d91d50e1099084821e5950c4802cca487965432100b3289e25950c8403bc8478965431200ef209e25950c40835c817869543210085111e1a550c48021442976584231003d0925d961084c00f4228967543102054e12259d50c048153829a765423100a2c1269d95084c028b0289675431020d2aa2259d50c408392a489675430120e4a8a1e594d08403b288a6975423100e0a129a5d5084c038282a6975421030cea0619e54d08402a248a6795423100a091299e55084c028242a7658342100ea8a29d96108c403a224a7658421300e8889ea1950c8401c1847a8654312007060a1699cd0840110a86895743210034291a255d0c4800d0a2c21420b08d003e3e5) b2TRLRR

set_option maxRecDepth 100000 in
private def b2TRL : E19B.Tree :=
  b2N b2TRLL (b2U 0x167485784350542645638017436352231207689543120077291da2550c8401dca287965432100752121e5950c4801d4828796543102073205da6150c4801dc64769854321007718a1da550c8401d444876954312007510a1da550c4081cc41876594231006b0921d965084c01ac22a697542310070a129a5d5084c01c282a67954231007091299e55084c01c24268a754321006e621aa5d508c401b1846a9754213006c609a1e950c8401b9486a7954231006c511a9e55084c01b14276985342100442a1d69a108c400d0a475a6842130034289da254d084011068756a842310034191d5aa1084c00d062c11441908d003e385) b2TRLR

set_option maxRecDepth 100000 in
private def b2TRRLLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2ce602a8c0ca848ac684a4662112eca86205b2a40cc33a9a10867e88584282428544920c816103e048) b2Z)
 (b2U 0x115c195d05519c98d1c94dd8c488c4225d950c04a13c81976853421080f122619d50c805b744198765432106c2c86295d90408e8530198576324105f4912615d904c096ca4198567423105f08929d9610c4096ba21897564012376e605e95a10c841d99288a5674123059048701504860a20a80e203e187) (b2N b2Z
 (b2U 0x50462657142376365134253210c0340a48448510910980e203e009) b2Z))
 (b2U 0x601570543537248637645536432211098756342107ad80a61d94d0805eae0197865341207a920a5e158d0805e9c81986753421062690a9d960d04818a222798654312052060a5e1950c481750c297856431205e428a84450848c414416103e127) (b2N (b2N b2Z
 (b2U 0x8ae4042aa0e84e6ace8c6c266842130eca86403c2620cc3b2a1900eb684352cea68205c6d20d43b29a100e3b442f52ca68241be8c0cd3ab1a010dd624380a88488608a40a40e203e0c8) b2Z)
 (b2U 0xa2c8c4b006c8ecea48ae6842642130eca8624190b00c4b3aa1908642a0320a22428610940c80e103e048) (b2N b2Z
 (b2U 0x5120576436256432143354108a96534210edc605e9a54d0843b8141c4344242448604a21280e203e049) b2Z)))
 (b2U 0x6eca8eca86a650a8628e2c64ca24420130eca86420887024c3b2a1890221c0530eca8620488700cab439a10821c8892ad0e68240872214ab439a08121c8832caf086420872124b2bc2189021c8452caf08620487210d43ab1a10821c60950eac6824087181543ab1a08121c6034f0ca864208714253c32a189021c5054f0ca8620487140d10910941141e003e1e6) (b2N (b2N (b2N b2Z
 (b2U 0x11b2832018b3aa31a3b28a2991085433aa190871b60380a84450510910c80e103e028) b2Z)
 (b2U 0x2c4ca2e808a8c46ace706a84624130eca684216a310cb3c2a1810dc5c0330eac8642171210cb2bc21900dc344341244442610a40e087003e088) (b2N b2Z
 (b2U 0x3056276075132546431453242108769543102ed4c91e2594d004bb5b22c1140641444860a40a40e103e049) b2Z))
 (b2U 0x675405605265871354373241423210986754321095b10a619d4d08418d4229867543201956a8a9e1950c48253282a786543201946a06a1d590c481eb222897654312091260a61d950c482510c2a8765342105ec28b02508920c412416103e127) (b2N (b2N b2Z
 (b2U 0x603130515417372756524461320c2121224301504990a812803e009) b2Z)
 (b2U 0x21312ab2009aa13b18a99a0904c3b2a1810e91c032f0ac86421a3a144bc2b218905e9842f12ac682416c4543c4ab190a065814540a42450610a41321c103e0a8) b2Z)))
 (b2U 0xc0e80a8e08a66824d0b082ec6e464a2412cf0a8462070231433caa11881c38850cf2a8460270a20cbb2c210980ea8452d0ea684206ed445343aa10981b85052f0ca86420524e24bc32a1188148384f12ca648206b0c23cc32a10981a43050ed2a84620600a23c34aa09181762852f0ca8462068c744bc32a190819c1c92f0ca84620650713b44a9a108186190ed12a648205cc623b44aa1098163184ed12a8420656060c2cbb1a10813f1510b2ec648204585242cb3a10980bf1450ad2e6842042c3442b4b992080b70c90ad2e824602d831604a1124190a5003e326) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x232ac2b22838b3a1b1939099a0904c3b2a09186ec88530eca82641ab6124c3b2a091866084514eca80463be0d0cd3b2a1081ef730334eac6420974c90bcd3298120ee5184f34ca60429bc060cc3b298a106ab14914eca804638bc51453b2a0109e0414380688488604a413414403e168) b2Z)
 (b2U 0x2a8ac026e0f04248aa688c64462130eac86403554e14c3b2a1810d55348f12ca64821550c23c4ab190a055430512eca842614e0a144bab211885382490f2ca682415346443cb2a109853b1850f2ac684215345443cab2118853b14944240c44844c214826103e148) (b2N b2Z
 (b2U 0x14072534675762465534213210c0321221428610940c80e103e009) b2Z))
 (b2U 0x456764574534560264518291233210a8675413208432a25e1950c48206c8898756432107d30a261d590c841e142198765431208429929da1504c8206a44a8576423107d2892a15d908c41e12218a7654213085848a9e1950c4813c0a8978654132073629261d94c4901368a2a7685431207361a25da1504c813c064a8675321404da18b015048a0c21481c103e1e7) (b2N (b2N b2Z
 (b2U 0x603102456225641253464130c4344244444610a40e086203e009) b2Z)
 (b2U 0xa4c8a8cca60a6848c2866244150a44430610a852818403e008) (b2N b2Z
 (b2U 0x640546721567261635135232140a0520624430620a21221e003e009) b2Z)))
 (b2U 0x617525440715053753686424331220987653412068780a61d950c841a1542978564320168350625d950c481a0502897654310267f406619d50c8416c44298675432015811069e158d08059f1626a8754312067a509aa1d50c8059e1416a8574321064048a629d50c8418f8c2597a84312045218a44430610a852818403e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x311b0a82313292229a0a919884c3b2a188173888382288484642a40a40e203e028) b2Z)
 (b2U 0x30a33238aa8390b39aa1a991a0904c32b9a0906078512f0ac8402750ce2454ab18a1060430934cea648215e4a2434baa1900d741910d4ea80625538624b43aa10985a61852f4ac684034bc544bd2b18a1058c14981240c50610a413092203e128) (b2N b2Z
 (b2U 0x214145cc85d91d5d90914cd048261d950c843b39a1c0340a48428620a113114803e029) b2Z))
 (b2U 0x5073561674547382643725643122109875641203729086259d5084c2172c8986754213085eb0661d950c48266aa898765413209aaa92259d5048c2602a1978653421091ca225e194c90425a28497865412038d0a06619d50c8425624897685420139349066195cd08418ca2898657324107d08926195d0840d8ba2179865324109de611e61950480e7518197865432109c6321da6150480e6b8c187956342107f82a21e558c9042140a48795641203666287015089211118816203e2a7) (b2N (b2N b2Z
 (b2U 0x655071706435446435413232210c03422414444a08a0c80e103e009) b2Z)
 (b2U 0x283b23292a39a409b92b0a1199084bc32a19086b391130eca860437a13253b4299200eb24892ead080643abd1244b3a99020ead2852d0ea682416b4644b43a9920869a1892d0ea64281680614b2c39a0906970d12cb0e846216d4324b2bc19020d970c580a82441860c21481a103e168) b2Z))))
 (b2U 0x32a3c3b18a901c0abab2229c3b1921084c33aa1908110c0930cea86240443014c33aa188110fc034cf0a680423c292533c29a1008f0a4530cae8642043a824c32ba189010ea0530cae8620443680cbab41a10810c8492ead068240432115343aa19080e15094d0ea8624038541533c2a190810b4894cf0a8624042d214c3b2a190810a30930eca86240428c14c33aa190810928930cea86240424a14c2b3a190809724930ace8624025c91490890c21180e103e286) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x4e8c0468ca82a648a2a6846212acf082461b6210cc32ba1081de860312eac86421b2cc444bab20901e7b3030ceb28642179c543b42ca1081de6143822814848a0b091816403e0c8) b2Z)
 (b2U 0x11958dd519050d9508d9d448c848401a6a14d08067462269a85342109d188661d950c482946029876543102a5180661d950c4828d4229876543102a350865a1d4d0482902429687534102a40906a1d950c4828b222a876543102a2c886844848a0c41441e003e147) (b2N b2Z
 (b2U 0x710562604355424436435213210c0324221428620920c20e103e009) b2Z))
 (b2U 0x58c1481d50508d9921895094c4c21d5a4d0085a4c22875693410268908695da4d0805a4a24a57693401268888661d950c842001a1987654310267260661968d00853b12298567431024ea485da168d08053b0a4a5867430124ea28704544920c416106803e147) (b2N (b2N b2Z
 (b2U 0x6c88caa8628486ceca424a226400d530a86421cff10cc3b2a190874cc032cf0a86043d0610d343aa1900f4144341244450604a41241e003e088) b2Z)
 (b2U 0xeac8a028c08a8cac6e68c642462412d0ea8604395b00d3b429a1085fb48341241448610a40d087003e048) (b2N b2Z
 (b2U 0x10476565473547632543231210c0342241450620a20c216103e009) b2Z)))
 (b2U 0x18d14c159019509d154d849084c21d5a50c8413d128a5796423014f4311d5a690c8052c868865a9423104b2192a1488860c1150a5003e087) (b2N (b2N (b2N b2Z
 (b2U 0x13222bb32180abaa239b0a99189053c329a100f2f50380a84490620920b08c403e028) b2Z)
 (b2U 0x23112b2980ab3922189aa18904bc32a1900de690312cea684216e4a44b43aa11885cb18941221430620a21309a203e068) (b2N b2Z
 (b2U 0x9858941950d950d4d050c84261d94d0087b6c81c0541228428610a41309c203e029) b2Z))
 (b2U 0x98c104094d1d90dd9d51504c842259d508c4217442896754230185d10661d590c84266c22987564320199b0866195d04c824ba22986574130292e88625d59048c26998289756412039a66061e559084c2670a2879564210399c28702508920c416416403e147) (b2N (b2N b2Z
 (b2U 0x19005955d0dd86195150c8c848261d950c843aca62c0344241428610a40d094403e029) b2Z)
 (b2U 0xac02aa0e264a2ce8ec86e8462648150eac86043a7d80d3c329a010e9f503812844908c29211818203e048) b2Z)))
 (b2U 0x2c2931cb20293829b8a43931b4221908844bab219081d858912eac8640275d6144bb2a19081d854912eca8640275d51543b2a11882005094f0ca824607ed4153c32a09811f950350eca648206ed224c3b2a09901b848550eac648206ed124c3ab209901b844530eac84620760e44c3ab211809d738530eca84620760d44c3b2a11809d734514eca86420800c43d432a10981fb304f50ca862047e4c0c53b29a1081bb29112eca862406e0a1453ab1a1081bb25112eac862406e0914bc32a190817b190f30ca846205ec6243cb2a109817a1852f0ac864205ec543cc2b2118817b1490f2ac842605e851608a0924230b1003e386) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xe70c8c0a20a68ec6ace84a826424112eca82641c2e2244b3aa091870a88530eca62841882124c3b2989206b584514eac68421774944d3ab19200e9f248f34ca64281bc4613c4b2a081960514584280c88604a113095003e108) b2Z)
 (b2U 0x30092ba18228baa3140b1a29899104bc32a190857f9430f2ac6842164640cbc2b1a10858e84330eac86421628714b52ba188158214380a88448682a411218803e0a8) (b2N b2Z
 (b2U 0x21981054115144dd4d950c8c848261d950c843b2a62c0340a44430620a10d094803e029) b2Z))
 (b2U 0x15d5218d80d49c1054d9189d490c44829e1950c4823328196875421308ca90a5e158c4901a8a2298765431208c8691e6194c9042319847a865432108c4605ea194c9042309448a765321408be509ea15908c416d1248a7564213078c489e25950c8414a8a8879564132074429302510905185840d003e187) (b2N (b2N b2Z
 (b2U 0x360410156571475463542132320c2142242462504920a812103e009) b2Z)
 (b2U 0x42608ac48a28c8aa6ca864260f30ca860439e640c4bb2a109858b30580a82430620a90b08c803e048) (b2N b2Z
 (b2U 0x192ab0b122330a2a18918601a2120a14304520988d094803e00a) b2Z)))
 (b2U 0x5016017648546455362973423242310987654321071b88661d950c805c660197856432107130a261d590c841c3421987654321070499261d950c841bfa6298675314206f09125e195084c1b9242a8756324106288929e158c850170222987564013259c885ea158c90414412487965431204e42a21e558c4901958a297865342106401a261d9508c4129064987654213048c18a814848a0c21481c103e227) (b2N (b2N (b2N b2Z
 (b2U 0x282a338ba9922b3229b39a091098434baa19086ce85112cea86025ce951434baa1018f2f5050cf2a84603c7d224b43a9920854f4492d0ea642816d911344baa1018eeb3050f2ca6840399c543b4c2a1018d8414580688484884c20b08d003e128) b2Z)
 (b2U 0x302980a831a93a9239a328a1219084c3b2a1908628c0344241448608a21180e103e028) (b2N b2Z
 (b2U 0x46154656032542376253312410a0920a28301520920c416203e009) b2Z))
 (b2U 0x19e15409c59c0d919550ce150c49084261d950c8426cc42897653412066908a1e5950c80660b249876543201984c8aa1d950c8427e302a8765432019f4c0659e150c8423ca42a8765341205d8889e25950c482599827a8653421048048b04510908a40a40e103e147) (b2N (b2N b2Z
 (b2U 0x1098d48095d51991584d0c842259d4d0843ae948c0540622430620a21309a203e029) b2Z)
 (b2U 0x2b13038a039aaa12b321a099910843cab218906c29032f0ac860434ee10cc3ab2189066a68352eca86241b1180d43b2a1810e2248314cea86043768a0d4bab21810dfb243812884485208a0c10e403e0e8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRLLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xc08aac6ea4e88ae286246864212f0ca86205b4640cc3ab1a0905ec84581284450620a21309c203e048) b2Z)
 (b2U 0x6053047550261763454373561423210986754321096b10a615d8d048189422a87653421096aa0aa1d590c4818922289765431209f860aa59d4d04827e1428a76543120a1a48b02508920c41240e103e0e7) (b2N b2Z
 (b2U 0x16454027366553574524313210a0520624430620a21220e203e009) b2Z))
 (b2U 0x1581c4d515c6014dcd51a05190c4888261d950c805fbb2298765432107ecc8661d950c841fab0298765432017e8c0625d94d0805f8a62a7685431204d690a9d960d0481e3222a765834102760886619d50c805f89a27a865341204d6609e95a10c481e31227a56843102760485da5610c4812f8a267598341204be18b045109830914814803e1c7) (b2N (b2N b2Z
 (b2U 0x302282a3b12b0b291a89b099190a04c3b2a1908743c0330cea86421d0a20d342b9a09074244340a44430620a11241e003e068) b2Z)
 (b2U 0xc8602c0a46cea86ec88aea246842180a88444850c21480e103e008) (b2N b2Z
 (b2U 0x20416054653457362514332210c0340a44450608a40a40e103e009) b2Z)))
 (b2U 0x15851d49c5d919141e08d50cc850c82a1d590c8053d54298756432014f350625d590c4813c50289756431024ef405ea1950c8413b464a7856342014eb189a61d50c8413a44269875432014e7105a615d0c841234229a756432104e4c0a299d4d0481389428a675342014e05065aa150c481378c2589a73412048818b08488542920c213003e1c7) (b2N (b2N (b2N b2Z
 (b2U 0xca62a04c6eaca8a868426842130eca86403ca700cc3b29a09068e850f30ca64821c64a23c4b29a10870519140a42450610a41311a103e088) b2Z)
 (b2U 0x302a301a82b8932a922318992118844bb29a1085d9a0382228422608a40c40e103e028) (b2N b2Z
 (b2U 0x880d054d495159044d082615d8c5083b4924c0542248461620aa1221c203e029) b2Z))
 (b2U 0x614406172056625253347523341098675423109211129e1950c8425f282a76854321097a922a19d50c8425e242a8765432107fe8a308522910c10a80e103e0a7) (b2N (b2N b2Z
 (b2U 0x64160147674545514523231320c03242243085087049806203e009) b2Z)
 (b2U 0x1030a13b32b9aa122a28991884ab3c20118e9584330ace86421a3d844c32ba1081df360312eac86421a04c444bab21081e5b302ed0b26842179c543b42ca1081d5514381281490890b091816403e0e8) b2Z)))
 (b2U 0xa0c24e0a6e2ca8ec868d0630ae486424152eca8640237a6154bb2a19080de9832f0ca846207124244bb2a09901aa90512eca826046aa40d43b2a19009758c550eca864205d630bc34aa09901e6884f0d2a8260479a20cc33aa118811e84912cea826404521144b3aa098111484352eca864206e58154bb2a19009b960330eca8640277d314c3b2a19081df4c352cea826407952154b3aa09811e548352aec648203c51254b3aa099009c44552cea8260427110c54b2a0918156185152ca8240655860cd33aa11880a40c534cea8460229030e08a20a40d414403e326) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x330aba3012ac0919a3129a1a0853b429920870248912cea84621bcca23cc32a08196dd2830d2ea68421c00643c4b2a08196ee1832ed0a8642169c3443b4a992085320c988688484884c21481a203e0e8) b2Z)
 (b2U 0xc02a02ea6ea6a6ca90c684868424130eca864215e310cb3c29a100d77c032f0ac864215da10d42b39a09056d44340a44450608a40e086803e088) (b2N b2Z
 (b2U 0x137640615074576465542231320c0341248302510684a806803e009) b2Z))
 (b2U 0x565340653053654624327412321095768342107588a225d9508c4207984796853421081e521e5a1508c41be94486957324106ac2925d6190c841ab06886597324107ee19302522911141882c103e0e7) (b2N (b2N b2Z
 (b2U 0x58855808d15918d151484c261d95008c7a9c4296a7541302e9e3129e594c410ba90c2c03222123025209a0d095003e069) b2Z)
 (b2U 0xa0a4c6e4a0c28ca8a62846862152aec684219e18144b2b9a100e725894f0ac8640379540d433a9a108544485822824a28a08c0c416103e088) (b2N b2Z
 (b2U 0x900931a9b229ab120a9a0608a0924231302548940908c803e00a) b2Z)))
 (b2U 0x5901518c8de0515949e10d4d48490261d950c481a7cc179865430216db2065da14d0841b644897685432016d7106615d8c904131244798653124068660a61d950c481b28e498765432106c23899e25508c41790c467895421305b63099e2550c409628c186957324104a42921a55cc8501178a268597342105041a19d66108c411806468597421304ba18b01504860c854415003e207) (b2N (b2N (b2N b2Z
 (b2U 0xc46c8a04cc2a48a862a864260f2d0a86241cde244c3b2a180973988312eca862419f2144b43a992086ea48984282482610a84b10d003e088) b2Z)
 (b2U 0x283b23291a32ac0ba3120a1199084c3b2a19086189114ed0a6408385d2144b3a9920860028912cea64281820a14b43a9a0905701912d0ea648215a0624b43a990a06061852cb0e68421720344b2c39920853e0c981288441844c21481a103e128) (b2N b2Z
 (b2U 0x330452615534514221430c0942248461620a89241c403e009) b2Z))
 (b2U 0x40c914411d8cd51d9d895950c84261d950c8067bc6298765432109ef18625d9508c420dc42897654230183710661d590c8420dc2298756432018370866195d04c81c22229865741302708886259d50c481c21428967543102708506615d9084c1b306298576421036cc18702508920c41641a403e187) (b2N (b2N b2Z
 (b2U 0x601420515464721536523416320c0524222310548920c092803e009) b2Z)
 (b2U 0x8338ab1a10b3c329ba2aa1191885433aa1018ebc4854ecb064803af1125432ba109868744512eca64803a7cc24b43a990a06b71852d0ae64821ae0524b42b990a06b414580681444860c414416103e0e8) b2Z))))
 (b2U 0xc8c068e086a8ae468acec4a2464210ed2a8642054a224c33aa11881446092f0ca684204a9445343aa11880e7508f4b0c846023389233cac1a010924150cf2b08642046c522bb4c1a0108f40d0ceb308642028832622a11241281c103e126) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x680ce2e6a08a4d0ca64aea824642112aec82407a51624c32ba09816d454930ace80265b55514bc2b192086be5092f0ac64281b21414c33aa189069349130cea82641b05224c32ba18906504512ecb0826418a5124bb2c189206c1444f30ac64281a8cc1434ba992086ce1890d2ae64821b2452434ab990a06cd145806824888850c18816103e1c8) b2Z)
 (b2U 0x24cae2ca90860c848ac68a66424130cae680434ee144bc2b21009d434c350cea62085501215343aa0091d414834f0ac620494fd10d34ab9a08152f1514cf0a680254b0344abc31900a5290c381240c50610a40e212203e108) (b2N b2Z
 (b2U 0x34057153467463674541232120c1140648422620a113094803e009) b2Z))
 (b2U 0x637506465435302541745124231086795421038391066195d084c20cc2298567342018044a21965cd08414e06886597423106fc19304504920a85281c203e0a7) (b2N (b2N b2Z
 (b2U 0x6620713156425344253534108697534012e9ea0619e54d0087a7241c0548644450460610a40e203e049) b2Z)
 (b2U 0xa06ae2ca880eacca6c68862444210f2ca682419922444bb299020e6160512eca8604396d5243cb2992086315090f2ca64281901414bc2b1a0905c24512ceb064821599123b4c2a1188568188ed30a8426168061434aba1180df814980682490844940c416103e148) (b2N b2Z
 (b2U 0x65652054153653132443210c0541244450610a41321a103e009) b2Z)))
 (b2U 0x19450dd941d4d8950e159d910c8484261d590c8058560198756432016132069d618c90418424498576401235989065d96108c4165a218a76541320530611ea15900c491f9818a675342105f0521e5618c50817a94489576423105d65062959d0c48183128795684102360048681450848c41440e203e187) (b2N (b2N (b2N b2Z
 (b2U 0x282b0822a923b1a3bb1a218911884bc2b21900ec885130eca64803c9d2253c32a0901f1048330eac8460392d1253c2b20901e284430d2ea68403c7064434ba9900a72f1832f0ac68205914544bc2b21081ec514380a80c848a0c214816203e128) b2Z)
 (b2U 0x3aa03b289229bb132ba1a09919084bc2b1a100df6c032f0ac6824179ce24bc2b1a0905e038330eca862417c8d0bcc32a18815d930312eca682056f4a0c4bab1a0815ef2430f2ca862055a060c3cab218815a014340a48448848c414426203e128) (b2N b2Z
 (b2U 0x650575061452623345123434210c0344242448604a41140e203e009) b2Z))
 (b2U 0x361401665483729517367455243210a7865432109a71929e19508c425fc6197865324109591125e19504c0a3544197856324108190925e15904c09ba42198765423109a69a261d950c8425fa61a876534210958922a1d950c40a35241a8756342108188a2a1d590c409ba221a8765423109cc512a1d9504c0a6b14197865432109cc3225e1950c40a6b0c1987653412066e1a29e194c50819b864987654320163818701508920c41421a203e267) (b2N (b2N b2Z
 (b2U 0x526301524263541432543108796543210ebd2065a1d50c843ae441c0940a14321510940c80e203e049) b2Z)
 (b2U 0xc0e680ea2ea2c8cae486c8a44662130cea86403aa700c4bb29a1086a8a034cf2a6840374920d432ba188155f442f34ca68205718c0bd42b1a00953524320a24430608a20a80e403e0c8) b2Z)))
 (b2U 0xa0c6e88cea60eac8c2a8486a244260f12ca86042672413c4b2a10099949030ed2a8460267e2243b4aa10819978830ecb2862043a210d43b2a18811e36034cf0a8620461d20b44ba9a00917f310d52ea840265a4c0e08a20a90b10d003e126) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x1ab3992b3a0143a21a9328a1884bb42a1900f07482d50ea86421bb4a13453a9a1086ed18588a88488888c21481a103e068) b2Z)
 (b2U 0xea2cac062aca68e4b02e44868264130eca864216d290c4bab1a1085b3a0330eac684216b210cbc2b1a0905b22c92f0ac684216c4b154bab1a1085b024380a42450620b051418803e0c8) (b2N b2Z
 (b2U 0x80c8d49450d104d455082a195cd0807b4b01c0944260c28544940c416403e029) b2Z))
 (b2U 0x5064063170537625463454271324210978654312091780661d590c841ea428967853241091491261d58c508186a24a8756412307b2889ea595084c2449828a7653412090452229d590c4817d9288a756412307c648a82490884c41440e103e127) (b2N (b2N b2Z
 (b2U 0x11672366035754452542343210c0321224422610940c816103e009) b2Z)
 (b2U 0xc2e802ae4a86ea8cd26506a48462130eca86421a1310cc3b2a1908683c0330cea8642184610d343a9a09061144340a44450620a11241c103e088) (b2N b2Z
 (b2U 0x30a8292329a2920a19098601a2120a24308520988d094403e00a) b2Z)))
 (b2U 0x457540457268763155266431323210987564321075580a61d590c841d4c82978654320174f20661d590c805d21c298765342016fc68a29d58d0481d09828a7563410273c606255d8d0841cd942896574321068048a5e194d04816c0c2978564312073228a82450850c214826103e167) (b2N (b2N (b2N b2Z
 (b2U 0x1932811b828a3192b2289221884c3b2a19086d338512eca82461cacc144bb2a09186fe30352cea82461ca0a154b3a9892066d2454ed0a62841c006253b42989206ed18580a824a88a0c214826103e0e8) b2Z)
 (b2U 0x802c0ac4e8cea6eca868ea642642130cea684218db00c4bb2a1908635a0322221430610a40a20e103e048) (b2N b2Z
 (b2U 0x726045505714633642143532210c0544240c48608940c416103e009) b2Z))
 (b2U 0x5809d4145c8151948d590d090c42a5d950c8420a4c1789654312099320a1e5950c40a5dc81976854320199910661d950c805a3c21a9765432019e4c065a9d508c062a0c4a98754320187430702508550940c816203e107) (b2N (b2N b2Z
 (b2U 0x105558811990cd0c8550c8425e1590c40bb2601a0924224422620a21321a103e029) b2Z)
 (b2U 0x40cec2a0a8c8aa488a82646620f12ca6840397640c3b4aa1900e5d88382288424642a40a40e203e048) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRLL : E19B.Tree :=
  b2N b2TRRLLL (b2U 0x6871305470365245619534176254213097865432100fd88a5e1950c8043f621978654213009980a5e1950840c2660176859403210ad091da165040c82ac2276859410230ab086a19650c0842b228a8659401320aa88aa19650048c2aa2179a65432100fc689e69950c8043f1a179a6542130098609e69950840c261818a759430210ac4a229d65004c82a9228a759401230aa4859e96500c842b0a467a59410320aa2899e9650408c2a8a198765421300f418a61d950840c3d061a21321a229003e2c5) b2TRRLLR

set_option maxRecDepth 100000 in
private def b2TRRLRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x4c64aac602a8ece6828a862412f0ca86205b3f00cc3ab21900dea84342242450620a21311c103e048) b2Z)
 (b2U 0x761036554076373425665424231210987653421094b22261d950c04a3ac8198756432107df0a261d590c409ed421a86753241094a912a19d500c4a3aa41a8576423107de892a15d904c09ed2219a765401239fe606299d50408e7f9419876543201a18487015048a0c21480e203e167) (b2N b2Z
 (b2U 0x607155467042734632432231150c2140622308504984c80a803e009) b2Z))
 (b2U 0x101d45818d5cd5d915121d90cc848842a1d58d0481f3e02a8756341027cd80661d58d0841cbd2289765341207cb40a25d94d0409f250198657342105fb08a9e5590c48195282a6875432104d4909a9e150c481911427a8564321050048a484486108c0c20e103e147) (b2N (b2N b2Z
 (b2U 0xa08c0ac2c0a848ae6cc864266842130aec82461aaa21543ab2189063751150eac84261ae94154b2b9a010ec345114eca802478f0c0cd33aa1009e3b28380684490608940910e403e0c8) b2Z)
 (b2U 0xac08e8042ecc6ee866ca2648a4214ead06284191d1244bb2992085df30912eac84261550c144b3a9a10864529112cea64281904a144b2b9a09063b25112cae648218e09244b2b990a063024580a80c44860c41440e103e108) (b2N b2Z
 (b2U 0x235014504646737653645132120c0344244442610a40d094403e009) b2Z)))
 (b2U 0x47015601267673545624847323531209a765432104698869e194c490119e02a786543012465806629590c48118c649867541320461112619d5048c117c42986573142045d0926195d04c8116c21a7856431204588a29a15d0c48115a216a958341204544a2a1d650c8411486875a693142045019288488608940e08a203e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x380aa2b02a2b2131bab9b11a190884c3b2a1908725c0340a44450620a11241a103e028) b2Z)
 (b2U 0xac40ca80caa88ca5062e286462412d0ae6824173e10d33ac1a1085c844381284450620a08e08a803e048) (b2N b2Z
 (b2U 0x262013645644375451363120c0944244442610a41309c403e009) b2Z))
 (b2U 0x456467575450612834675231233210976854132095b112615d908c41c5c249867541320972aa29e1950c4825aa88a876543021960a06a1d590c841f6a28897653124096660a5a1d4d0842410c8a67853241094031261d95084c23e0c2978654312060e2a29e19504c81f28a4a87653124060228b01508920c112816103e1a7) (b2N (b2N b2Z
 (b2U 0x6023154657624365142433108796534210ead2065a1d4d0843aac41c0544214321520910c40e203e049) b2Z)
 (b2U 0xcc02ac8e6ac8ae868f048a42642130eac68205a4e40cc3b2a189068f4c930eac86421a3130cbac31a100e4f4832ead0862058a110c4b2b9a0096612432d0ae862054ec50cc2b39a0815660c380a82448860c21481c203e108) b2Z)))
 (b2U 0xc420862ece6ac4a850b226b08ea8642130eca86402762314c3b2a19081d88c330cea84260756214c33aa10819d588330cae8426053e114c32ba108194f84330eca864207496444bab211881cf58512eac8460273d60cbc329a1081c75114f0ca842606c94153c32a10819b250312eac846206893444bab2118819a4c512eac8460266930d433a9a10818149130eca862405a9214c3b2a188116a48350cae6842049d144c3ab218900e444530eac8620439110c4bb2a09901b928512eca826046e4a0cc3b2a19081c41910f2ca842606a86143cb2a10819aa18330aec86420480344c2bb210980d50c530aec8420635430e04a11241881a403e3a6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x323a80ab2902329ba3b11990a19084bc3298a016ae84950eca68241ac114533c299020e124452ed0a82641bc4a2533c2a18816f91912ed0a8604386c34533c2a0190e010c942248442620a11209a103e0e8) b2Z)
 (b2U 0xa0c60e82ca86ac8caeca68246424130cea684215a700d33c2a180956348322228422610a40d094403e048) (b2N b2Z
 (b2U 0x50104267364576654413252310c0544244444610a05180e203e009) b2Z))
 (b2U 0x17360618432645345278375452312087659420318630866195d0c481d4308986574201356ac06619d50c481c91a2986754213072268661d59084c20198298756421036da60661d95084c211168987654312083058a61d95084c20b961975864321080a522615d9084c1fc1429857641203662505e15a4d0481f512878659321407a6489e19650804de89218675942130780289da1650408dc30a176589341207801a1d9625084c168862765894201359a187015049111416223003e2a7) (b2N (b2N b2Z
 (b2U 0x10254652023153663435214076a9543210ea4321daa550084fa70c190910a10b08520990d115003e049) b2Z)
 (b2U 0x2048ae20468cac84acca684260f30ca804639be40cbb42a1018e6f88330cea642816e1214bb42a1810d5248312eca624816e0c13cc32a0190d5230381284422620aa0b20d003e0c8) (b2N b2Z
 (b2U 0x40557246126451524315642130c0340a48428620a11241e003e009) b2Z)))
 (b2U 0x185409494521d58194d84cc9050c22559d0c805add01a9576432016a4c22a59d508c41a6b029876543210696592a5a14c90059f144a96854231053c509e5968d0841429288a659324104bc491e55a108c05189219567a32410672193024a2890b051819003e147) (b2N (b2N (b2N b2Z
 (b2U 0x28130298292930a2a189a210983cb42a1009f3c882d30ea82641c4ca234c3a9892070d285812844826209a0d08d003e068) b2Z)
 (b2U 0xc02802a4c6aced08e2a68a468642130eac826418461253c32a188161049152eca64821700a244bb2a08195d22854f2ca864215e464434baa10986091854ad0e6840370c344b2bc192085350c942248441620a11111a103e108) (b2N b2Z
 (b2U 0x1418d519485514c48d1084c19e2550c807b5c41c0544242428520990d094803e029) b2Z))
 (b2U 0xc5c08d9081455c4d091d994850c1e25590c085be42278956430126f9086a61950c085be242a9865430126f890669d950c085be1429a765430126f85061e9590c085be0a287a56430126f828661d950c481af86298765431026be18704510988c914818803e147) (b2N (b2N b2Z
 (b2U 0x60741537466526465513432210c03412414484a08a0c80e103e009) b2Z)
 (b2U 0x23b2b0292b900b3a1a9aa099218904bc2b21810eba90381284450620a08b08a803e028) b2Z))))
 (b2U 0x2aec4aec6ea2ae80c8ae48c684260f12ca86042526413c4b2a100994890330eca8642051e30bc34aa1180946888f0d2a8420651620cbb2c210980e98452ecb0842063a210b44ba9a081126310d14ea8420638cc0b4c2ba188111c250b30ce8620444490ab44ba18810f00d0ad12e8620426c30e08a20d09520d003e1a6) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0xe880c2e604ace8ac86ea8a24646210f2ca86241b319244bb29a0816ac60382281484860940c40e103e048) b2Z)
 (b2U 0x2831032b8a09933ba2a3389219a904c3b2a19085333830ed2a684214c8d13d432a1890531302d2f0a860434c0a0b3d42a1810d2f18388688488884c114806803e0a8) (b2N b2Z
 (b2U 0x53603624757245734453621210c0342248444844c41440e103e009) b2Z))
 (b2U 0x634565720536654373241423210986754321081f112a1d94d084207a848a765432017ee49229d950c8052c8a49a675342014b219311508920c41241c103e0a7) (b2N (b2N b2Z
 (b2U 0x61720717656536514524341320c03412483024907045407003e009) b2Z)
 (b2U 0x280b2883b21342bb1aaa191a1a0904c3ab21810e61a032f0ac8624195ce24bd329a100dfe30381244450620a093092803e068) (b2N b2Z
 (b2U 0x4819480d995150d148cc5042a1d950c843ba241a976543012ea8886a61950c04bb80c1c0542252450608a20c816203e069) b2Z)))
 (b2U 0x701640615025345651678624423321098765432105c980661d950c84171c88a7685314205c49129d6190480d70a4198567312405c088a255d904c816d14496875342104a03221a5d4c90416c0c498576341205081a288442848c21481a103e127) (b2N (b2N (b2N b2Z
 (b2U 0x201b0b298312a9a1a3290a19084bc32a190873390530eca68403cc640cc3ab1a0905f584550cea68241c8ca14b3c2a189071e18581284450620a21309a403e0a8) b2Z)
 (b2U 0x30092883a2bb2242b19b121a989104bc2b219085f1a8312eca684217c280cc3b29a1085ed8832f0ac86421794b14d3b29a0815d228382241430608a852818803e0a8) (b2N b2Z
 (b2U 0x24617605453736542514332210c0340a44430608a40a40e403e009) b2Z))
 (b2U 0x19041504a0d8d5d1da155e0cd484901e619508c424a46187695432019c910661d94d084201c28987654310265f08629d9508c426e30489765423019acc065e1950c482671649786543210978585aa1d4c9042509448a765421038ba50629d94d04819f9287a856314204c649229d590804d2592187a65420138803061da54c904139864876954310247018708502908a892419003e207) (b2N (b2N b2Z
 (b2U 0x8544d18058954d0d9490c42619d50c087ade0190511214308548940c816103e029) b2Z)
 (b2U 0xaa8c0ae46b0c2ee8a84c8246642130eac68421a8e40cc3ab2190868c38530eac86421a88d14c3ab2188169d30380a82448860c214826103e088) b2Z)))
 (b2U 0xc0e80ca86f0e62a8c84b0a68ec42464212ed0a82460752214bb42a09019d488330cae8426052e114c32ba108194b8432f0ca846024e5c14bc32a11881397032f0ca8460268d914bc32a11881a364350cea8426081d815433aa1081a076034d0ea84260579415343aa108195e5032d0ea842603f5114b43aa10818fd44312eca648207acc23cc32a10981e9304f30ca842067a4c0c3b4aa11881ed288f0d2a8246079ca13c34aa09019e728330aec8462080c9244ab3a091820224512ace8240680890e04a11241280e803e2e6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x18320c2b323a3a99139aaa1091884c3b29a0906c185130eca86403c453153b429892071048530eca8264193d124bc3298120ebc44530cea84261c2ca14b43a9a10870f1912ed0a68403998344b3c2990a061c0c580688482888c21481a103e128) b2Z)
 (b2U 0x20313038aaa0329a2bb2118a990904c33aa19085a1c0330eca8642166d31533ca9a010d9648320a24430620a20d094403e068) (b2N b2Z
 (b2U 0x263105425546355142433108796543210ecf2065a1d50c843a8c41c0544214321520920c20e203e049) b2Z))
 (b2U 0x1064036105665375748367425324210a8765432108ed1865da1508c423ac4198675324107d9092615d904c09e9421a8765432108e0a22a1d950c80635281a8765432107b88a2a1d950c40972221a9675413028c45065e194d0842358c8a7865413028ba306619d50c481e486897685403215bc18701508920c41221a203e1a7) (b2N (b2N b2Z
 (b2U 0x130541547335768746645232120c0344244422610a40d094403e009) b2Z)
 (b2U 0x3012032b1292389b228a9990a044b3a9a10868089112cea862059f620b3c4aa118853a18981281430510988d095003e068) (b2N b2Z
 (b2U 0x9aa0292a1aa918a21098602a1121220c30510990d115003e00a) b2Z)))
 (b2U 0x505476532547363284617583421120865794321072908655a1d0c8415a248965874231056891259e15084c1c9964967854321072058a5d61908c41b61449758641230660509e15a4c9041c4924785693214063048a5da15048c1c98e8976854231072038a55e190c841b60c89578642130660309d61a4d0841c48a87586931240630289d5a24d0841880687658932410620191d9624c85017306276589421035a618701508909141c0a3003e267) (b2N (b2N (b2N b2Z
 (b2U 0x6a068eace4c82a8ceac682a4462130eca684217da144c3b2a190868538530eca86241c0cd24c3b2a1908711344f12ca64821cd0c23c4b2990a072030512eca64281b70a14c3ab21180ead24930eac842618009143cb29a09072d1910d2ea64281c60614bc2b1a100e341512f0ac84603b08524bc2b2109863214580a88481888c214826103e1c8) b2Z)
 (b2U 0xa02c08ec6ec86a6aa8e6a8642442130cea684218bb00c4bb2a190862da0322228422610a40a20e103e048) (b2N b2Z
 (b2U 0x194d41449590d5050890cc421e594d0843b9481c1140a28321520910c40e203e029) b2Z))
 (b2U 0x101580d855dd494d919e108dc8c504825e194d08427ac4878965432108130a29e1950c48280281968754213090490a5e158c490183a227986532410912611e25950c841d08a8879563142053229302510904c20b08d003e107) (b2N (b2N b2Z
 (b2U 0x22563501624576143543120a1121221430620a21309a203e009) b2Z)
 (b2U 0x28a6ec60ce48caac48e6a864242130eca86403b1f00cc3b2a18096124832f0ac6820589510bcc32a18815dc30312eca682058f8a0c4bab1a08162124340a42448860c41440e203e0c8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRLRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x10132a3b2a0ab339928a198904bb42a11886cf48912cae62481a40914bac318a106800c982282490884c41509c803e068) b2Z)
 (b2U 0x46553764452453473175126312120069a85421309b588661d950c04a90e019875634210a350a261d590c40a88c219768532140a4090a61d950c0868fa419785642310a3a8925e158c49028b2229875643021a1e88688482888c21481e003e127) (b2N b2Z
 (b2U 0x16042563747526453534213210c0322221424610940c80e103e009) b2Z))
 (b2U 0x517052467250516451264432133095768324017ed092159e50480d97421a7586342017ec9229965d0840d972417a956432016486069da54c9041ce1447a596421034dc50619d64d0841ce0a885a69412034dc28708508984c894207003e127) (b2N (b2N b2Z
 (b2U 0x2b23a9a8a29b3a191ab09a0910804c3b2a1881749c032f0ca68025d0120cc3ab2180974644342241450848c41441e003e068) b2Z)
 (b2U 0x2a32bba92b1a04309aa10a1199084c33aa190864748381288448844c21481a103e028) (b2N b2Z
 (b2U 0x811855d90e194d5c9504cc884225d94d0807baaa2c0340a48448608940c416103e029) b2Z)))
 (b2U 0x1d410589441d9195cd49e1d50c8c508261d95048c1556029785642310553505e61590c04954501986754132054f112259d4c490153442896754132054b1069e15904c814f1686a87543120528521aa1d50c481471416a857431205044a2629d504c81378c48a9653412046a1a1629d908c4114064987654213048818a44430608a852818203e1c7) (b2N (b2N (b2N b2Z
 (b2U 0x282b0b22bb211a42ba1b219091884c3b29a100e9385130eca86025cb1324c3b2a19087294c330cea84603c9d224bc32a1081f2548330eca82605939124c3b2a0901e2644330cea84603c68a24b43a9a100f2d1910d2ea64029c7c60cc33a9a0096560d12cf0a648218e8324b43aa1081e2c0c380a80c848a0c21481a203e1a8) b2Z)
 (b2U 0x10b0ab3903228aa1b29a219084c3b2a1810de1c032f0ca86421782444b43a9a1085aa19141221430610a41321a103e068) (b2N b2Z
 (b2U 0x65476547061345632143532210c0520628428610910c816103e009) b2Z))
 (b2U 0x263041025345643757645413210896754320185b10661d590c40a62c219865741302930885e615908c0661984897564130297e60625d5908c42608a4879564120397828702508920c416416203e0e7) (b2N (b2N b2Z
 (b2U 0x1026562502661454534321309876543201eaf822259d508c43abd0490510618310508988d094803e049) b2Z)
 (b2U 0x28ba80b2a322a3b1bc18a19190904c3ab21810e62a0330cae68043a6e10cbc2b218906574c34f0ca6824195520d3b2c1a0096994434d2ae680257e450cc3b29a010d920c381244450620a08e212803e0e8) b2Z)))
 (b2U 0x6e2ca204aeca90cf06890e90a684624130eca86402792514c3b2a19081e49432f0ca862407de414bc32a18811f790330cea862406be214c33aa18811af88330eca8426031e114c3b2a10818c784330eca864207d15444b3aa11881f054512cea846027c150d3c329a1081eb51150eca864207a541543b2a19009e950350cea68420711245433aa19081a848550cea864026a120d43b29a10812045150eca8624045d11543b2a188111744314eca8462055cc1453b2a1180957302f34ac864203b8544c3b2a190809514530eca8640225450e04a10c40b20d003e326) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x80a8c4e0a246ec8ac624a668212f0ca84603bf940d43b2a11887054894cf0a86241b9120d43b2a11885b244912eca68421c08a444b3aa118870728982290c848a0c08c80e203e0c8) b2Z)
 (b2U 0x1b00a883a9bab1b214233a10a99204bc32a190857f68352eca682415f980d43b29a10856f4834f0ca684215f4b1543b2a189057928380a884a1890a411218803e0a8) (b2N b2Z
 (b2U 0x1009995589d8515144d04cc82619d50c807acc41c0544214308542940c216203e029) b2Z))
 (b2U 0x58dd6009951c19d11c555d89084cc82a5a150c8062a4a2a9685432108a9285e2594d084229c8278965342018a72066a194d08062a4629a865342108a91861da550c84229c4287695432018a7105da6150c841d6c22769854320175b0869da550c84223a42a76954320188e905ea594d0842239827a9653420188e605a29d4d0481278a268a753410249e28619e950c48127862867a54310249e18704510648a40a40c403e247) (b2N (b2N b2Z
 (b2U 0x61260620154251325134430a05286283415088c0c406803e009) b2Z)
 (b2U 0x2064c4eac28026ac48a846286150eca682415fd444bc2b190a05b450514cea628415fca23cac3189205b4284cf2b0682416a054344ab992086531490cb2e6842194c343b2cc18a105a80c9812844c1844c852819003e108) (b2N b2Z
 (b2U 0x93010a132b1b1a928a218601a0924231302548940940c803e00a) b2Z)))
 (b2U 0x19d59490189c0d9514d4d1048c481ea5950c8419d98879865324106c0612a595cc90052c92486975324104b231302542920c415086803e087) (b2N (b2N (b2N b2Z
 (b2U 0x30909a98aa32a3311a01aa11084d3b29a10873e291c8244450520910c10e103e028) b2Z)
 (b2U 0xe04ca0c28a8cea6a4ea688266424130eac6824188280bcd329a100e1e30384242448604a213093003e048) (b2N b2Z
 (b2U 0x109d4594190dd1c98c54cd088422a594d0843b7621a2121224302510940c08e203e029) b2Z))
 (b2U 0xc5950118dc58945e1cdd2155088c4261d950c8067560197856432105650a261d590c4092142198765432106e670661d950c482281a498765432108d2685e699508c427d1847a965432109f0605ea1950c40a1a1417986532410770491e61950c4815e12187a653421093e321e259504c0a3d8c187a56432105e62a1e259504c81f10a478965403125dc28688482888c214826203e207) (b2N (b2N b2Z
 (b2U 0x31650166514262564254433210c2120a22301510540940e103e009) b2Z)
 (b2U 0xa0a2c8e0ca4c6aa864c88246642130eac68241afa444c2bb190a06c048530cae64821afd124bab420118e4944530eac84621a78c244b2b99200eba24980681444860c21480e103e0c8) b2Z))))
 (b2U 0x8ceae08ac6ca68a8c402e70e64a2464212ed0a864206423143b4aa091818f8852ed0a8640263620cbb2c2109816e84550cea84260629815343aa19081825114d0ea842605e1414b3c29a1081104514af0c842602e91143b4aa11881862890ed2a82460614a1433caa190817e1910cf2a846205cc62433caa09181721850cb2e684204383442b4ba11880b40c90cb2e842602cc31604a11241281a103e226) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x231300a923230b9ba929a0a985343a989206edc0512f4a80427b8ca0b4c52a10985aa0c54a248444620a852418203e068) b2Z)
 (b2U 0xc06a0ea28acec84e4aa86428642612d0ea6842154300d3cb2a188154850342248442620890b08c803e048) (b2N b2Z
 (b2U 0x575061604735745364413223210c0542248441510910980e203e009) b2Z))
 (b2U 0x21306153456256245453214087965423108492121e595084c21348287a6543201828a121e5950c40a0fa81a587642310696893045108c2d08d40d003e0a7) (b2N (b2N b2Z
 (b2U 0x1808c549409590d10550c84c261d94d0807a8e0190512218308520988d094403e029) b2Z)
 (b2U 0x6cac4ca2046c2884a84a62860f30ac864034ce10d44b2a1900d33482f50ac864036a090cc532a1900da8183822a1490620a88c206803e088) (b2N b2Z
 (b2U 0x505402571635431432321407986543120ed70a1a25d50840fbb181c2141241441610a90b10d003e049) b2Z)))
 (b2U 0x194d1d9540dc5a091d4c9d50490c8425a15cc50818d484a857634210624c22a15d90c8418530198765432105f66229e15908c417a18498765421305de60a619d508c414b944a76854213048050aa195d0c84182928a7658412305fe48b01510890a41120e103e147) (b2N (b2N (b2N b2Z
 (b2U 0x101321b83a0aab223aa9a089184bd329a1087365112f4ca84621cd540d33c29a1087194914cf0a64821c7522543b29a1085cc45150eca6482195d123cb42a118870028980a844848c2c40d10d003e0e8) b2Z)
 (b2U 0xac8e80acc8a028e6ca8e6264462412f0ac620857fe414b42ba00995fd8454f0ca864037e1245342ba19085644514ceb08460365d1254bb2a1180dfe3092f0ca68421594644bc32989205ba18584284444604a04b08b003e108) (b2N b2Z
 (b2U 0x54072051624365643143235210c0340a44430608a40a40e203e009) b2Z))
 (b2U 0x15a0d5581c90118d20c5d48dd048c4825da1504c82774419867532410755092619d50c481c01c28a765413209ce61225d95048c26e982986754312092658a699d4c4902449429a67540312886506255d8c9041aa124a9657312407ea48a5e194d08423e8c897685421308c230a619d50c4818186897685321405b418b01508920c4150a4403e1c7) (b2N (b2N b2Z
 (b2U 0x51660156515347643342423210c1120a22301520540940e103e009) b2Z)
 (b2U 0x2aa3b0ab03a1b123929b0a1911884b43aa1018e154852d0ea84207ab920cb3ac19200eae4492d0ae84063841114b3ac21081e27442f12ac84621a74c244bb2a1009ea928312eac84603aa09244bab21081ea424340a40c44860c21480e803e128) b2Z)))
 (b2U 0x289b3122b02b9a3a8aa0c392109984bc32a1908213c432f0ca8642048b044bc32a18810d8c030ecb4840623121143b2d210098c38432ceb484602311124b3ad210818c3442f34ca8642084cd0bcd32a1908122310f34ca86204360c0b4c2d211808c4248d30b48420630c90bc4ad210188c4144f12b48402630c50d10988d094806803e1c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xac0a4aec0d086a82e8e648246624130eca68241bcd3253b4a9a10871848350cea86421ba8714b4529a0906e518382290c848a0c094814803e088) b2Z)
 (b2U 0xc468ca88ea08acc4aa262464184261428642a20c215003e008) (b2N b2Z
 (b2U 0x140d89558d85150508d084c2259d50c40bb5441c1141241430520990d094803e029) b2Z))
 (b2U 0x11441d91da04c098dd951d50cc944901e259508c424a3228a76532140918c0a25d95080c642b017986542130928a921e994c904246284879654230190aa069e158c508148224a875631240520889ea194c8502421428a765342107be4a1ea158c49017e12278a65324109083121e994d0481ef8a878a56314205f8293085049051852419003e1c7) (b2N (b2N b2Z
 (b2U 0x34067061874552543152432310c0540644450490890c80e103e009) b2Z)
 (b2U 0x80a19a923b39aa4134aaa1931084c3ab21900e2984330eca86241a2930cbb429a100e884834f0ac86205a1d10cc3ab2188156a2432f0ac682055a850cc3b2a18095410c380a88488888c21481c203e0e8) b2Z))
 (b2U 0x1c19541059409d860dd18dd5108cc84261d950c085dfe019876543210775206615d8c4901df242a86754021377a9066159d04c81de224976584123061088aa159d0c80570a217a8653241073c61229d590804d47981795864032176a505e55a0c5081d9924795684130276248681444860c21480e803e187) (b2N (b2N (b2N b2Z
 (b2U 0xce2a04c08caa8c86e6a48642642112cea68403c5e20cc3b2a1900e3184350eca86241b7920d43b2a18905ff44314eca68403cd0c0c53b29a100d5424382281490620a10a40e203e0c8) b2Z)
 (b2U 0x33983289ab392b3a2a1ba091920843cab1a10863d9032f0ac684037be10cc3ab2190858a68352eca684218f180d43b29a100e1a48350eca86241520a0d4b2ba188163924380a88448520890c40e203e0e8) (b2N b2Z
 (b2U 0x655503605612647423214343120c0342241450620a213218403e009) b2Z))
 (b2U 0x1c15818d4195cc551508dcd0848d084261d950c48251c48978654301290f10661d590c48251c28978564301290f086a1d9504c8226a41a87564132089a886a1d95084c2831829876542031a0a606a1d950c8428194898765421309f450aa1d950c40a7c141a875643210a064a261d59084c27d122a8756431029f048701504920c41440e403e1c7) (b2N (b2N b2Z
 (b2U 0x5167160476137655323434221090311214302520920980e203e009) b2Z)
 (b2U 0x2a8339898233aa232a9a2099110844bb29a1086c989112eca64083b198143cb2992086325090f2ca64281ad5414c3ab1a1086994512ceb064821665123cb42a109869a28580682490844940c40e103e0e8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRLR : E19B.Tree :=
  b2N b2TRRLRL (b2U 0xac6e8e82ac6ac8ec8610ac4a844246212cb0e864202eb014b2c3a19008b9c032b0ce826402e2414abb4192080b78492aed0826402da114abb42190089b68550cea864202d58153ac3219080b44914ed0a864202cd2153ac3219008b24834eb2c6482025ca23d2cb2109808c2850cf4a684202c4644ad43209180b0184ecb30684202bc3452b44992080ae0c92cb0e864202b4315088a0a11181a103e226) b2TRRLRR

set_option maxRecDepth 100000 in
private def b2TRRL : E19B.Tree :=
  b2N b2TRRLL (b2U 0x19c2150151d85d9610ca616090dcc98c48425e19508c4031c8497865421300c720a5e1950840c31c8197685423100d71125da15084c035c4297685421030d71065d96108c4035c2497658421300d708a5d9610840c35c21a87654321007ad12a1d950c4801eb42a87654310207ad06a1d590c8401eb24a87564312007ac8aa1d590c4081eb21a8765423100dac12a1d95084c036b02a8765421030dac0699e1508c401ca44a67854213007290a99e150840c1ca41a67584231007289299d61084c01ca22a67584210307288669d9508c402e9849a765421300ba60a69d950840c2e98198765432100ce51261d950c4803394298765431020ce50661d590c8403392498756431200ce48a61d590c40833921c11441480e803e425) b2TRRLR

set_option maxRecDepth 100000 in
private def b2TRRRLL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2baa293203291c30bbaa1a09091833cc29a1086cd882f12ca862419f0713b4c2a18096a818380a88484850c852818803e068) b2Z)
 (b2U 0x60540658502176437853734513242109768541320961106619d4c5081f74249857640312615086a1d950c08626a81a8756431025a888629d9504c828118489765412309fa60a29d950084e7d9819a675312409f450a699d50084e7c9419857631420a16492a595cc4902849229857642130a1048701508920c41220e803e1a7) (b2N b2Z
 (b2U 0x34675545071336247164532210c0520624430610910c816103e009) b2Z))
 (b2U 0x105604567657547378134265423321098765432107bd8065e1950c841edc8898765432105349929da14c5081eca44a76854321077a9065d5a104c81e8224985673124062888a5a1d4d0481388c88697542310732312615d8d0481cb06898576423104e819282442860c21481a103e167) (b2N (b2N b2Z
 (b2U 0x8ce660e20ac8ae4ac6e84a2448620f12ca86043bde20bc4ab21810ef784352eca86403c8120d4bab21900f2044334eca68403c80a0cd3ab1a100f2024382288484604a40c40e203e0c8) b2Z)
 (b2U 0xc04e0c26e68acc48eaa68a26844212ed0a860438b220cc32ba1810d4f84350eac6804391580d432b9a009642443314ac6802582cc0d433aa18905d428381288488504940940e403e0c8) (b2N b2Z
 (b2U 0x640560517423657342135224310c0341248448604a21280e203e009) b2Z)))
 (b2U 0x302a021b3aba1b2b13baa1aa3b10919084bb42a18902258852ed0a8620489620cbb2c210982208452ecb08420688210cc33aa109822460530cea8420689180cbc329a1082235114d0ea84260879415343aa1081a1e50330eac684208851452bc3210982194454af0c8420686510e04a11241281e003e186) (b2N (b2N (b2N b2Z
 (b2U 0x3021182b0a31ba9ab939a298a109044b3a9a100f1888330eca864038ca10c53b29a10872334314eca68403c88c0c53b29a100dd7242f52ca68205bc060c3d2b2188160414382281490620a113114803e0e8) b2Z)
 (b2U 0x81b023b2aa32b8923b39a29119884c3b29a100dcfc0312cea8640373a80cc3b2a19085cb5432f4ca6820572540d3c2b1a0095c3442cf52a6840356c60ab4c39a08155714320a24430608940c416203e0e8) (b2N b2Z
 (b2U 0x70523674551864463152343210c0344244442610a41121a203e009) b2Z))
 (b2U 0x1065067540652175475373424323210897653421096d88a61d950c4825ae02987654320196980661d590c48188422968753412091490aa1d950c48186a227a96534210966609aa1d50c4823c94279865432105fe48a844848a0c41440e103e127) (b2N (b2N b2Z
 (b2U 0x475012356064754265621343120c03422414506208a0b08c403e009) b2Z)
 (b2U 0xc2208f08ac08a6d0e4eac64a846212f0ca862417a5324c3b2a19085e64c52d0ea84603919224b43aa10986254852ceb084603851124b42ba109861144512eca84621738a243cb29a0905ac1910f2ca8426197c614bc329a1086540d12f0ca846215d8324bc32a1018d600c540a42441860c21481a103e188) b2Z)))
 (b2U 0x3898213b0ba1b1280b2baa1b2921884c3ab2101895384530eac8402654e10d3c32a18901d35854f0ca8620474d60d3c32a11881d25094f2ac8624073d4153cab218811cf50330eca86420745314c3b2a19009d14c350cea860424c1215433aa18091304834ecb0864204e11253b2c218109334454ecb0860244cd10d3cb2a18108de1854f2ca8602437860d33ac218108d10c54ceb08602434430e08a89241881a803e246) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xb8831281b292b22319aa120984bd32a01896fe50350eca82641bf522543b2a00996e348350eca648216e11253c32a188155244312eca62841bbca234c3aa1018edd28380a884848d0c20d10d003e0e8) b2Z)
 (b2U 0xc02a02ea4a4ce6ac8c8708466824130eca8642157b10cb43aa1908561c032f0ac8640358210d3b2c1a100d5f44342241450608a40e086803e088) (b2N b2Z
 (b2U 0x610740454376265756253431210a1120a20c30620a212216203e009) b2Z))
 (b2U 0x1809558418d511895090dd04c8c4259e150c48217c42867954310285d10659d6108c41c7c2297658423017250865961d08c41d2a24956874231055c889e1a54c90420594478695412306e650a2559cc9005ff124895674123065048b04510908e05280e803e147) (b2N (b2N b2Z
 (b2U 0x67105160625263417254341320c03412413104907045407003e009) b2Z)
 (b2U 0x80c4ac6064a2cc48a82a684260f30ca804639ba40cbb42a09185b948512eca628415f0c244bb2989205b730581284422620aa0b08d003e088) (b2N b2Z
 (b2U 0x640542616355621536513232140a1120a20c30620a21221e003e009) b2Z)))
 (b2U 0x505172845716052774638463431232089675342016acc8a259d4d0841aab219a657431206a8c0a6995d0c805a9b01897653421069299225d94d0805a2262a85764321055490aa195cd04816d222a865734102586886615d90c805a91a28a765341204e460a2559cd0841a892289567342016a0485da5610c481150a2675983412048a18b045049830c14814803e1e7) (b2N (b2N (b2N b2Z
 (b2U 0xc02a08aca68a8486c842664212ed0a84621cc9223cc32a10987083052f0ca64821cdc624bc32a109873818580a82490890c415416103e088) b2Z)
 (b2U 0x302a0392a2b8b3a1b29318991a1084bc2b21810d7085152eca824618398144b3a9a10858129114eca642094e4a0d4b2ba188160d25134cae802658049144b2b9810a5f7243806824425108c0c80e403e0e8) (b2N b2Z
 (b2U 0x55476601554436563143232210c0340a44430620a10a40e203e009) b2Z))
 (b2U 0x1895944d15904cd9510c9410c8842a19d50c84274244a8675431209d090a29d94d0842741848a765341209d060b904888a0a40a40e103e087) (b2N (b2N b2Z
 (b2U 0x660150156374172456345124320c0940648462504920a812803e009) b2Z)
 (b2U 0xc064aac90e6082e648c6a82a462412f0ac68241ad640bd4329a1086a730384282448604a21308b003e048) b2Z))))
 (b2U 0xa6ec4a6cea6848a0c8248ac824260f12ca840624ce413c4b2a100993290312eca864204c630c3b4aa11809308890ed2a842064be20cbb2c2109812e84530ace860244b610b44baa188112c302b30ce862044ac90ab3cc1a0810f00d0cb12e8620426030e10a10d09520d003e166) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x818a99323b28a332299208543b2a09906d360530eca82605b5980c4ab3a1098670245822824908c2a91281c803e068) b2Z)
 (b2U 0x194d81511598dd4dd09d0c94490c8425e194c5082944449786541320a431065e158c5082944249785641320a43086a1d94d048294248a876543120a42906a1d58d048294228a875643120a4288701508920c41421e003e107) (b2N b2Z
 (b2U 0x60172536565428534542134210c0342242450604a41141a103e009) b2Z))
 (b2U 0x625742553605144667431343120987654320182581261d950c40a08e01986754312082129261d950c84205484987654312081720a61d58d08414e424987563410254708629d950c805f892489765342014bc29284450620a21311c103e127) (b2N (b2N b2Z
 (b2U 0x3b302a2bb2b0ba1aa1a8b11a089904c3ab2180974d85130cea62085d31214bc32a1009f4b48330eac84063d21114bc2b21009f4344381280c828a0c21481e003e0a8) b2Z)
 (b2U 0x4ace0aca40c8a2c8a82866426112cea684219762444b3aa1900e5c88312eca846219698233c4a9920859b18984281424510988d095003e088) (b2N b2Z
 (b2U 0x505422416625376142363510c2142251444604a20c816103e009) b2Z)))
 (b2U 0x1d8554118499c114e1d850d590c8c84261d950c4096960198765432105a322261d950c80566c8198765432104829869da14c904168244a75864120359e9069d5a10408d672218957641320586511e5619008c55d941968753421049e3221a5d4c9041600c49687543102492306615d8d084141868985764310245a18688442848c21481a203e1c7) (b2N (b2N (b2N b2Z
 (b2U 0xaa8ece0a2c8a64c8ec642486642180a82490890c41440e103e008) b2Z)
 (b2U 0x301a0238aaa3122ba2bb1892919884c3b29a1085eec0312cea6842172d51534baa1900dd450324221428608940c416103e068) (b2N b2Z
 (b2U 0x54576601554536643143232210c0344244422608a40a40e403e009) b2Z))
 (b2U 0x584601237856714074363754143252097685342109be909aa6150c8426f1e098765432016fa70a61d950c841be1c198765432108b069261d950c806391a279a65432109ba609e69950c8066e1818796534201920589a9e14d04822f9426a7853420187a505ea194d04812712289765432019203899ea150c4822f8c267a854320187a305e29950c481270a2987654312047a18b10d109111118429003e227) (b2N (b2N b2Z
 (b2U 0x67154021756156543452613320c0540648310542910c406803e009) b2Z)
 (b2U 0xac0a4a80a26c4a8c46246868214ad0e68421a8521532bc21908690445812c1450850c214816103e048) b2Z)))
 (b2U 0x1b38aa88339021b3293bc2a2a1a1189053b2c211808d19854ecb08462034660cac3b219081209112b0ec86240356414ac3b218810d59030ad2e864208162142b4ba1900a058830acf2864204f61142b3ca190093d8432ceb084602345a14b3ac211880d168350aec8642048184542bb218900d560550aec8620435580d32cba19082054854cb2e8640281520d32bca190813d4454caf2864024f510cd33aa09180a428534cea82406290a0c353aa09180a41850d4ea8240629060e04a20a40d206803e2c6) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xc0a2aec2a0a42c6a884e64688624112eca84621c3e224c3b2a1180e7784914eca82641c38d14d432a1018f0c30514eca68241770944d3b2a1018e9f245134ca84603b98623d4b2a00996f9184f12ac64821a9c523cc2b19020e1e14580a80c88608a413095003e148) b2Z)
 (b2U 0x832829b3b9b230a9bab991a210904b3c299200d97c092ecb08642160e144bb2c211885768490f2ca640836594143b4a99020d95484b14ec68421564542b4bc2091859214540a40c506108c0b08c403e0e8) (b2N b2Z
 (b2U 0x766041503746245635514332210c0541244441520920980e203e009) b2Z))
 (b2U 0x26364517472537072383765541321098765432108e588a61d950c84238e0298765432018e180661d950c48171c2298765432108de98a5da14d08423724297685432018aa90661d950c841bba2279685342108be509da6150c8422f8c298765431205ba18a88488888c21481a103e167) (b2N (b2N b2Z
 (b2U 0x43016063465754563521342120c0340a444506208a0b08c403e009) b2Z)
 (b2U 0x2048ae20c6a8cc848aca684260f30ca860439f640cbb42a1900e7d88330cea8260550d20c4bb2a081954330380a82430620a90b10c803e088) (b2N b2Z
 (b2U 0x2a2282128aa092a199098610a1121221421510990d115003e00a) b2Z)))
 (b2U 0x5005408d9d091c994dc494d0c425da1508c41c6c42a8765432106f8a22a1d950c841baa828a765423106aa49229d950c8419712279856432104b02a2a2594c9005a08a4a89654123049a289e9618d08053c8688a6754231046818b10d08920c41221c103e147) (b2N (b2N (b2N b2Z
 (b2U 0x8130230aab2342399ab92a1990904d3b29a09072a8c934eca68421cae30cc33aa1900f0b88330eca8640370610c53b2a19087364c350cea68205c3d20d43b29a100d7e443152ca68025b7c60d43b2a19085740c380a88488608a40d114803e128) b2Z)
 (b2U 0x2ab0b983a91b2a11b3a189a121084c3b2a190862ac0342248444844c41440e103e028) (b2N b2Z
 (b2U 0x1099584d811551d88d44d0c8841e69950c843b8e21a2121224308504940c096203e029) b2Z))
 (b2U 0x56116057405247655437236243312086975432109e912261d950c40a72441789654321080f0a21e5950c805fd4219876543210990a869e1950c0867fa81987654103287c906a1d590804d5fa21798653241090c611e619508c063118178965432107402a21e558c50814c0a4879564021352228702510904c20b10d003e1a7) (b2N (b2N b2Z
 (b2U 0x225016653245634135341208967542310ebe5121a5d4d0843ae0c8a0521220c30610a41311a103e049) b2Z)
 (b2U 0x1aba830a03b1aa39b322a091910843cab1a0906619032f0ac6804368610cc3ab2189065868352eca86241b1980d43b2a1810e3f48314cea680436e8a0d4b2ba18095fb243812884485108c0c10e403e0e8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRRLR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x13038b122829a1b32a298a11884ab3c20901ed484330ace86241a8984433aca091868e145812814888a0b051816403e068) b2Z)
 (b2U 0x70326054346174655724521651421309876543021a318065e1950c8428bc81a857642130a2c90a5da1508c4288241a756832410a2c8925d5a1048c28aa229765841023a1e88681444860c41441e003e0e7) (b2N b2Z
 (b2U 0x14162466350714356543232510a2122220c22610a41221a103e009) b2Z))
 (b2U 0x405603762554506718736543132421098765432107e330a5e1950c841fec8297865432017f9206259d4d084198442987653421065ac0a619d50c805f9aa2a78654312078aa0a9e1950c409d7a81a7568341204da889da614d04813e8c267958341205ee28b04510848940c416103e167) (b2N (b2N b2Z
 (b2U 0x302a021930a9b8a9b3192990a89204c3b2a1881747c032ed0a86043d0220d43ab2190874644344244424610a09281e003e068) b2Z)
 (b2U 0x20ca2a8c84c2f0c6ae68864a46212f0ca862419324453b42990a064f48550cae84621939124bb2c20118e4d44530eca84621770c24b43a9a1086421912d0ea642818f8614b42b9a10861a1512d0ae648218d4524b42b990a062d14580681444860c214816103e148) (b2N b2Z
 (b2U 0x60516045674547632415332210c0344244442610a40a20e103e009) b2Z)))
 (b2U 0x19d45040e15d51dd194911948d84c821e5950c80549c81769854213050910a5e99508c4149284a795642031522a069a61504c812a244a7985412304b890a9a56104c813a22479a654321052062304504620584680a203e107) (b2N (b2N (b2N b2Z
 (b2U 0xc4e2aa4c0c48c6ea68626842130eca86043cb300cc3b29a09068b850f12ca68241c4c643c4b2990a071e18540a42450610a41321a103e088) b2Z)
 (b2U 0xc0a4a0c20ce68ac8a684a826464212f0ca6842176e20cc3ab1a0815c284352eac6842177980d3c2b21900ddc50314eca86205660a0c53ab1a08156524380a884844a08a0c40e203e0c8) (b2N b2Z
 (b2U 0x61440635466775453532123210c0522222301520540940e203e009) b2Z))
 (b2U 0x23467013564257634645512431087a5643201989211e25950c48261c8278965432018df111e25950c4822b44278956432016f3092a1d94d0842482448a7654321092051304510644a40c40e103e0e7) (b2N (b2N b2Z
 (b2U 0x61440764655665543523123210c0524224310482610940e203e009) b2Z)
 (b2U 0xc0ea0ea28ac86ec44aac8426642812d0ea86421a6700c34baa189069850340a424486208a0b08d003e048) b2Z)))
 (b2U 0xb3b100aa402a092a31aa9b99218843cb2a11881bd9090f2ca842606f6414b3c2a189013a6892cf0a864204e9a14d3b2a118819b60934eca8426066d81534baa19009f25094d2ea860427c9415343aa18811f55034cf2a864027c122533caa18109f04854ed0a842067d120d343aa19080c44494d0ea86240311113cb42a118815f288f2d0a8426057ca1608a43140c80e803e206) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xca484c260c8e48a86826a624130eca86421c23014c3b2a189055684512cea86241ba4a1434ba9a0906e918544244444610a41309a403e088) b2Z)
 (b2U 0xb138230bb32283ac1a292a19189053c329a10857c8c32ed0a864035ee20cc3ab2190857784350eca862055f980d433aa18815724834f2ca680255cc60cc3b2a1900d290c380a84490510890d115003e0e8) (b2N b2Z
 (b2U 0x655016647037445345421332120c0541244441620920b10b003e009) b2Z))
 (b2U 0x5807457146137650847645214332206a7854312088342225d9508c422050197a8541320882a129e5950c8422028179a654231087e58629e55048c21f1416a7953421050c4a1a9e14c9041cc1246a795423014f64862a5950c8421f8e167a954213087c3065ea14d0841cc0a887a953241050c2921ea550c8053d8a1698a54213057a18711490888c412418203e1e7) (b2N (b2N b2Z
 (b2U 0x22503541662553153443120a2122221424610a41309a203e009) b2Z)
 (b2U 0xa8ca0a6a8c40a6c48c48262641812884c2850c854814803e008) (b2N b2Z
 (b2U 0x138a3192b1a9a8a228918601a0522218308520988d094403e00a) b2Z)))
 (b2U 0x15c5840991d0dc21d8cd51cd4c9144821e5950c481b748198765432106c4a9261d5904c817b2849785641023590a06615d904c8132244a7658341206708a25d960c9041aea2489756412305f8609da560c90412a0a4769583214047428b01504860c40b08c803e147) (b2N (b2N (b2N b2Z
 (b2U 0x28188120a9b2238b431bab211a8904d3b2a1180f218c530eca82461c62214c3b2a09905f084930eca8246168a11453b2a0118ef84d150eca68421cb924543b29a10859145150eca846219ad123cd3298120edf18552eca864216983444bb2a09185310c580688488604a40d094403e168) b2Z)
 (b2U 0xe8aca02c408ace4e86ac6462682412cf0a6842187300cb3c2a1810e1b48344244442608a40d086803e048) (b2N b2Z
 (b2U 0x8408d1994551914d4904261d950c807b4121c0542248464608aa1281c203e029) b2Z))
 (b2U 0x5057634753648153724536214232108967541320834b1261d9508c42602a4978653241094ca125e1950048e2ca81976853412095a9225da1508c4238a4498567342107168a26195cc5081eea2489765412309e060a1a5d4c90427a8c496875421309ca309e2558c5082048a487956312406e228b015049111418816103e1a7) (b2N (b2N b2Z
 (b2U 0x50645601763734542142332510c0342221430608a20c80e403e009) b2Z)
 (b2U 0x2832a29ba140b3b29aba0a1191884bc32a19086bd90380a88444850c214816103e028) b2Z))))
 (b2U 0x23a81b0b883b243a99331a932a118a103c4b2a118817b908f30ca826405ea414d3b2a118817964552eca864205e18154bb2a190097760352d0a846205d92154b3a9920810b44952cea846202d911543b2a190817535150eca864205d0d14d432a1908173311350ca862405c8c14d432a190097130334eac68420408944d3ab218900ab2452f4ca684205c06444d32a091816f1852f4ac684202bc54454b299208109149134ac824602b451608a211854814403e286) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2b1382b232bb2838a39218a191890543b2a0901ee48c52ed0a82461b9e214b3c2a09186a88454d0ea860256b5143c34aa18816e62910ed4a84027b94a0d3b42a18095850d12ed0a8406380c314bb42a1009d650c380688488604910d20d003e128) b2Z)
 (b2U 0xc0a2a026e8c0ce426a48a8464862112eca86025529514b53aa0190d495090d2ea60285521414c3ab20918535444ed52a8604351c643b54aa0190d2f188ad2f068421518542b543a091852c14520621424610940c816103e108) (b2N b2Z
 (b2U 0x710462605435457635534213210c0320a28428620920c20e103e009) b2Z))
 (b2U 0x18048dd905cc091514549914c84c19e255048c2114426789541203845105a1d65084c2114226875942103845085661d9084c20f182598764210383c605619e5048c14f922586794120353e4855a25d084c14f8c2568974210353e30708504910d215207003e147) (b2N (b2N b2Z
 (b2U 0x36720616514567645524433210c2121224301504540940e103e009) b2Z)
 (b2U 0xeca4a028c08ace468eea6682462412cf0a8604399b00d33c29a010e0148341244442610a40d087003e048) (b2N b2Z
 (b2U 0x550262013264453142334510c2141251448604a20c816103e009) b2Z)))
 (b2U 0x1405841d901159d5160c9c99090cc84261d950c8418be0198765431205589925da1508c4185a44a75863214061a90a9da1504c0966241a856742310626892299d4d04817894879586312405f850a5a1d508c413e8c4968754213054c30a615d8d08414a068985764231047419282450844c41441a103e187) (b2N (b2N (b2N b2Z
 (b2U 0xc04ac6e02a4aca88c6248686212f0ca86421cd9415343aa19086f548584291484890c20c80e103e048) b2Z)
 (b2U 0x2408ea4ac260e4cac2a648286150eac864215fcc44bc32a118857f30930eca842615acc15432ba11885b42494ead08426168c914b43aa19085b41912af0c8246168c614b2c3a10985f10c580a884a1888d054822803e108) (b2N b2Z
 (b2U 0x650561406575543346413232210c0344244422608a40a40e103e009) b2Z))
 (b2U 0x1d8dd5194d590150c88d189044c81e2558d084207c28a98653420181e92269d94c90060794487a563241081e291e69950c8419d868978654231067619302510984c854818803e0c7) (b2N (b2N b2Z
 (b2U 0x50516645376372625214343210c0340a484484888c0c40e103e009) b2Z)
 (b2U 0x320a0b03a122bb193a9a11aa98904bc2b188216ad9052d0ae8026573a114b42ba0091d8e8434f0ac82047790e24d42b209816ab30934cea60825698a24533a9809265228334eac60825944924d3ab189025a52432f0ca648216086253c32989205c618581284450604a05340b003e168) b2Z)))
 (b2U 0xec062a06a8c60aec4ecaa868c4e84242130eca86240657124c3b2a1908195c4530eca8642084b024c3b2a1890212c0530eca8620482700cc33aa190818688930cea8624061a214c33aa19080b484930cea862402d211543b29a10818650950eca6824061941543b29a1080b444950eca682402d111453b2a19081e230914eca86240788c14d33a9a1081e228934cea68240788a1453b2a190821124914eca8624084491508920c41240e103e266) (b2N (b2N (b2N (b2N b2Z
 (b2U 0xc2820c684ac2aca68a468642130eca86241c56444c3b2a190871190330eca8642178e144b3c29a10871319180a88444610a41309a203e088) b2Z)
 (b2U 0x42e6a26064aca8c8a8ca842612f0ca682416e7014c3b2a1900db8c02f12ca682416ca414b43a9a1085aa8852f0ca684036ae20bd4b29a0905a728541218308520990d08c803e0c8) (b2N b2Z
 (b2U 0x1955418c09d854d1914850d0c48261d950c843af1a1c0341241428610a413115003e029) b2Z))
 (b2U 0x5617107648560643752625473242310987654320193580661d94d0481c4c28987654321092c99261d950c84249262986754231091a9125e195084c245242a67854130289690661d9504c818a22498765412305c0889a61d508c423e94486a7534120932321da614c8502420c297865342106441a261d9508c417b86498765421305d218a814848a0c21481a103e1e7) (b2N (b2N b2Z
 (b2U 0x711046504564575264234532130a1120a20c30620a10d086803e009) b2Z)
 (b2U 0xc0280a246e8acd02ea8a6a468642130eca86421a1b00cc3ab219086148434f0ca8624189d20c533aa18095622830d4ea6802558860cc3b2a19085340c344244442610a41121a203e0c8) (b2N b2Z
 (b2U 0xb10218ab1a9a92229098601a0522228308520988d094403e00a) b2Z)))
 (b2U 0x76154650471474176635453322312087a56431204d1305e2959084c1d8c81789654213072b109e2595080c53fc416795841032643086a5d94c4901d8302a976543012652c069e5950c841d7a8897a564023175ca06a61590c481cc228a8956420314d28861e994d0841d68c896a7543210572307025084a0640b20a203e1a7) (b2N (b2N (b2N b2Z
 (b2U 0x182182a12a9a0aa28a110984c3ab219086d2451812844908c2c41611a403e028) b2Z)
 (b2U 0x233a983139280b1b2a2a1899228904bc2b21810e3790381284450620a20b08a203e028) (b2N b2Z
 (b2U 0x565671134707645724146335220c4342248444620a212118103e009) b2Z))
 (b2U 0x61564057105714566374372234321098765423019d310625d950c805acc217986541320996c921e595048c266321a876531420a06c1261d9504c0a80301a6785413208a69129a1d50048e1b241a7856324107668929e1590084dd8a2178a6534120936621e25950c40a33181897563421052c4a1e6158c9041d0124897654321052648704502908a40a80e203e1e7) (b2N (b2N b2Z
 (b2U 0x1414919d91c551ccd9d04c94c84261d94d0087b21c29785634201ec66925e158d0087b09a2c0542240c44860c414426103e069) b2Z)
 (b2U 0x204e0ac8c2aa2c8ce4a84626614eb0c8624168d213d42b1a0905a3304ed2b0862415e05133acc1a0905780c5822884c1848c854814803e088) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRRL : E19B.Tree :=
  b2N b2TRRRLL (b2U 0x1d14d9d19498c5d0a0d15908cd5d8448042a5a150c0842e4a4a9685432010b928aa5a150c8402e4a1879654321010d2121e5950c48043482879654310210d2061da550c84042c44876954312010b10a1da550c40842c4187659423101030921d965084c040c2287659421031030869a1d508c4042284a687542130108a0a9a1d50840c422817896534210106621aa5d508c40401846a97542130100609aa5d50840c4018187956342101042a1d69a108c403f8a475a68421300fe289d69a10840c3f8a1c11441b00d003e2e5) b2TRRRLR

set_option maxRecDepth 100000 in
private def b2TRRRRL : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x20ca06cca4ac48e8264a8686212d0ea68241a11213cc2b219085a32450f2ca682415fc514bc329a1085750c5886844848a0c41441c103e088) b2Z)
 (b2U 0x1805441895d419d114d89114d0c8c84261d95084c287302a976543210a18c069e194d04817a2889785632140798a0aa195d0c841f0a287a685314205e8511e5618c4901e61428a567423107c249302508844940c80e103e107) (b2N b2Z
 (b2U 0x26015054636543624415332210c1140641430608a40a40e403e009) b2Z))
 (b2U 0x1c15018c54d4189d51989114c4c9084261d590c841f860298756432017df80661d94d0841f5c82a8675342105c490aa195cd0841eca228a7563412052e60a255d8d0841f294289657432107c248a82450850c21480e103e107) (b2N (b2N b2Z
 (b2U 0xa02c0c4a80ae68cac48a68642642180a82428610940c80e103e008) b2Z)
 (b2U 0xb02a203b191bb2a19b11a9209085433aa1018e4a4854ecb064803925124c32b990a064844512eca64803778c244b3a9a100e4429112cae684038f09444b2b99200e3724980681444860c41440e103e0e8) (b2N b2Z
 (b2U 0x4818480d995150d148cd5042a59d50c40bba248a976543021eba8a2a61950c087b88c8c0342252450608a08c816103e069) b2Z)))
 (b2U 0x537165407164735614585434231220987654213049d80a5e15908c4126d41897653241049941225d590c80525d01897653124049510a259d5048c124c417a86543210490521aa1d50c841239416a7584231048c4925ea150c841228c8965874213048818a48428620a852218203e167) (b2N (b2N (b2N b2Z
 (b2U 0xa06c20a86ec8ec86eca482644a2130eac862058aa10cbb429a08172748330eac6820592110cc3b2a188172030330eca68205c58a0cc3ab1a08163024380a84490888c41440e203e0c8) b2Z)
 (b2U 0xc2a2cea8e8c0c84468a6468642a130cae864217121443cb298210dd45090f2ca624817554143b4a982095d2488d30ea64281698c12bcc321890546150ad4f06284155c5232d3c2091852914541240c426108c0b08d003e108) (b2N b2Z
 (b2U 0x185408d59058d51490d0c8425e158d040bb6e01a0920a24430620a21321a103e029) b2Z))
 (b2U 0x501c8d8190d499548cd9148d04429a1d50c4825ba82a687543201970a0699e150c84255248a67854123092690a99e1508c064ba41a67854321074a8a295e19048c157222987654312096260a259d4d084252148986754213091050b02521911141880e403e147) (b2N (b2N b2Z
 (b2U 0x1c59418500d985cc951508cc5082619d50c843aa962c0522220c30610a852219003e029) b2Z)
 (b2U 0x3012b321ab8a2a2193a09a9890543b2a190869295130eca86241a2a444c3b2a190868590330eca864217d6144c2b3a118867824930eac864215f0544c3ab2118866914980a88444610a41309c203e0e8) b2Z)))
 (b2U 0x312b1b82b1a229302939a1b92099084c32ba10819528434d0ea8402654920bcc329a1081cb31150eac840266d8c0c532b9a08112a25112eac8620439c90cb53a9a00912a1914f2ca8602439c60cc3b2a19081240d130eca8420636830e08a89241882a203e146) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2b8312a33892929aa1891a1a084bc32a11886fb5092f0ca86403be140d43b29a1086ea4914cf0a82641b6d20d43ab1a10859e45150eac648217951244b3aa190870229184290c88888c08c80e203e0e8) b2Z)
 (b2U 0x20c6aa0c8ee86c306886a8a4624412f0ac862415aea0c4bb29a09056aa0330eca6824159e20d4b3aa1810d6228382248424620a852118803e088) (b2N b2Z
 (b2U 0x40146525637658547523134210c0341244450604a41141a103e009) b2Z))
 (b2U 0x505436762315784736755461423210978654213082ed126195d08c41f8304986574201377ec065a15d0c841f4a8896587431206349225961d04c81eea44987564123085460a5d61908c420494498576412307fa509e196508c41d4924875694123056648b01508909141180e103e167) (b2N (b2N b2Z
 (b2U 0x63220415675457534514632310c0944244308520690a086203e009) b2Z)
 (b2U 0xca2aa0c24630ecc8aa8e4866824130cea846219c6544c3ab2189063d91130eac8426190e4144b2b9a010e6b85130eca842619d4e0cd3b2a0091e3430314cea840275f8a0d43b2a1900d6c19130eca84261694614c3b2a1081d4718352eac682054c0544d32b9881258d14380682450610a413212203e188) (b2N b2Z
 (b2U 0x211018b20ab29b2928a218608a0924231302548940940c103e00a) b2Z)))
 (b2U 0x6150456137054354726122431320a8675342016acc22695d908c41a114475a69342014f42a25a168c90412c8a49657a3241067619302522890b051819003e0a7) (b2N (b2N (b2N b2Z
 (b2U 0x303902380b1292a2a18aa119884bb42a19087398830f2ca68241b2e1443cb2a180965c8434f0ca84207be140b4c3aa1018ef428384281484648920c80e203e0a8) b2Z)
 (b2U 0x9bb03281329bb43a091a2129a1084bc32a0109e1588350cae68043845145342ba109861444534cea60285718a1534ba9a0095fc1912f4ca640296c060d3b429a08155f0d150aec640835b4314bb42980925fa0c342241430602a41221a403e128) (b2N b2Z
 (b2U 0x191d49945cd50d1c985094cc841a61d50c087b5b22c0940641450850a40a40e103e029) b2Z))
 (b2U 0x140d915c115d984dd094dc490c84261d950480e11c41897564213084708a6195d08c06092248967543210824522615d8d0841b186889567324016c619304504920c41611a103e0c7) (b2N (b2N b2Z
 (b2U 0x18544151c1149d8dd588d50c5082619d50c843af962c0522220c30608a852419003e029) b2Z)
 (b2U 0xc4acae2068aea848cae8826644212f0ac62805642124bc2b189025d084350eca682058d924543b2990826b748314cea6280580ca254b2b9920860124980a844505088c0c08e203e0c8) b2Z))))
 (b2U 0xab10bac22b9202b1b2321b9a11884b3c2a1188154c092cf0a8620454f00bcc32a190094764950eca846204b182543b2a1890135604f30ca864024e9543cc32a19009315494f0ca86420499445343aa11880dd5094d0ea8426037941543ab1a1008f04514f0ca846022611253c32a108189944314aec84602328922bcb41a010922150af4d08460246452508921189281c103e206) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x10232b0b2b1aa2391aa18989044bb2a1180e948432ed0a82461b41214bb42a0091e8548312ace64281a809144ab3a0811df42432eb0c64281b2c314bac320811e5c0c3812844828a0c41541c403e0e8) b2Z)
 (b2U 0xcae8a024ee6a0c86a848c4268624130cea864214ff00c34baa1890536503422484426208a0b08c403e048) (b2N b2Z
 (b2U 0x10436654375475376534212210c0322228422620920c20e103e009) b2Z))
 (b2U 0x75263560254054346246143112306789543102833105a1d6504c820c422687594120382f0856259d0840e099815867942301746491619e50840d4d121568974120354030708508908d095407003e0e7) (b2N (b2N b2Z
 (b2U 0x31420251504123425135340a0530614321508940a40b003e009) b2Z)
 (b2U 0x20e4a4c0c82ac2848ca846266130aec8426198d2144bab1a10856b31112eca6428168cc13b4ac1a090575150ed2b08264194c52342cb9a10855e0d1822884c1844c854814403e0c8) (b2N b2Z
 (b2U 0xc1055518cdd95d9499144c848261d950c843bb262c0340a44450610a40d094403e029) b2Z)))
 (b2U 0x419d51e18c189d184d95d50cc90548261d950c8412ad2289765431205ed40a25d950c4097ad0187965342105e920a1e594d080579c8179856432105e508a9e5950c84178a827a685432105e050a29d58d08411712287a654321046e30b04450620984c40a403e147) (b2N (b2N (b2N b2Z
 (b2U 0x338a931812b0ac22a192a1a1884b3c2a1900f02482d50ea68421bcca13453aa190870018588a844848a0c41441a103e068) b2Z)
 (b2U 0xc048204a6a48cacc68a628642130eca642817d6814c3ab210985f4a032f0ac842617ce40cbb2c2189058a2512ecb0642815f4914b3ac218905cd15181224430620a09309c403e0c8) (b2N b2Z
 (b2U 0x650156530264573562241343210a1120a20c30620a21221a403e009) b2Z))
 (b2U 0x575451026706714486355372143232096875341209b6909a6a14d0842741e0987654320181e70a61d950c842071c1987654320195c689ea594d0842739827a965342019cc6065e1950c84252164978654320194e589aa1d50c482309426a87543102882505e61950c8413f122897653420196c389e25950c482328c2789654310288e305e2594d04812d0a297865341204a218b10d089091418828803e227) (b2N (b2N b2Z
 (b2U 0x65250170464552543413263210c0340a28290490610940e103e009) b2Z)
 (b2U 0xc8eac0a8a0e288e86cca62646442130eac62409a9210d3cb2a18096a55114f0ca64029a6920c533a99020e2b28534cae86205a58945432ba09185bc24580a484486088c0c08e403e0c8) b2Z)))
 (b2U 0x8e02ac20cae80aec70c688a448c4664214d0ea846024ae914c3ab2091820ea0530cae8460281280cbc2b219080cc9052ecb086420322114b42ba11808c368552eca86420835845433aa189020c60550cea8620481580d3c329a10811f5114d0ea862403514153b42a189013c48534cea84620424a254abb20990100284f4ad2684203fc944532ca11880ae24952cb0826402a4916048908c0c80e103e226) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x133a2b32813a1239b9b29aa099084c3b2a1908714c0341244450604a41240e103e028) b2Z)
 (b2U 0x30a8132b12880b229221909a1853cab211885a350934cea684215d4a44d33aa1098578284d0eb268241568345342b98a105940c9822824c1642940c80a203e0a8) (b2N b2Z
 (b2U 0x981885814d15951504d048c261d950c843aeb089876542310ea8c11da6150c843ae0c8c0340a42428520988d095003e069) b2Z))
 (b2U 0x155809d1c9915d0c98d451a04c90c425d9610c8423bc2198657423107dac125a15d0c841f6a8895687432107ac9225961d08c41eb24487659413207d64921d965048c18812286759431207d62a219d65084c1880a286579431207a81a2159e504c81ea06486579421305cc18b01508909141181c103e187) (b2N (b2N b2Z
 (b2U 0x601506216514327345342543210c0940a482884a0520908e203e009) b2Z)
 (b2U 0xa0c8ea2c684e65086cea62844a210f2ca864039e59144bb2a1018e376050f2ca846038f5424c3ab2118855044930eac842615ed113cb42990a058f28512cae684039949434bac2109860f24580682482860920c80e103e108) (b2N b2Z
 (b2U 0x2a110ab2bb1b18aa09218601a05221882844c4684a40d003e00a) b2Z)))
 (b2U 0x14c1d849981c55d855150d4c8910c482a1d950c481cfe02a87654310273f80629d94d0841cf5028a7653420173d4061e9590c841cf48287a564320173d205a9e150c4819e1426a78543102678505a9d610c481ca9226a7584310272a4859ea14d0481ca8c267a853410272a3059e960d04819e0a267a583410267828624430610a413218403e1c7) (b2N (b2N (b2N b2Z
 (b2U 0xceac0ae2880a4eca686e4862446212f0ac86241a8e144c3b2a189068d38930eca86241ca4d243cb2a1180f2430912eca64821c2ca244bb2990a071a28530eac84621880924c3ab21018e432450f2ca68241bfc64434ba99200eeb1892f0ac680439d8544bc2b211886a514981280c828a0c214826103e188) b2Z)
 (b2U 0xe6c0c2a8a6cea8ea70c8824644210f2ac826058ca424bc2b189025bd84352eca862058c584543b29908262d48314cea82605660a254bab2188162b25180a88448520890c08e203e0c8) (b2N b2Z
 (b2U 0x127641560862345352414530786a540123ee05065a2950408fb80c19768542130eb418a5da150840fa7061c0344252448650a412218203e089) b2Z))
 (b2U 0xd9d519c085415cd0d1519c9048c84261d950c48278602987654312056708a61d950c806051c29876543201952689ea594d0842821827a96534201a04605aa1d50c4822f142798654321078a489e25950c482410c278965341205f628a844848a0c414426103e147) (b2N (b2N b2Z
 (b2U 0x819c5518d15d151c904d4c8842619d50c807afaa2c0322221430608920c816103e029) b2Z)
 (b2U 0xa08acea0c42a688c6ca42846642130eac68205b1e40d433a9a0096b248350cae6802585d10cc3ab218095de30312cea68205b0ca0c4b2b9a0816c524381281448860c21480e203e0c8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRRRR : E19B.Tree :=
 (b2N (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x4c2026ca428aac86ca6884260f30ca86241b2e443cc32a1810e7b9032ed0a86421b2e244bb42a1900e7b8834ed0a8420779120bd432a1009de430380a82430610a90b10d003e0c8) b2Z)
 (b2U 0x3676054561374546737145624131209768541320a4d106619d4c904292c249857642310a31086a1d950c84291a88a876543021a42a06a1d950c8428da28a875643102a2888701508920c41221e003e0e7) (b2N b2Z
 (b2U 0x327660130455574563514243210c0541248281450620a80e203e009) b2Z))
 (b2U 0x1459941d04d51c618d9c949090cc84261d950c805a4cc2987654321069330661d950c48203c82987654310280f206259d4d048201c428967534102807106a1d58d0481a9b02a8756341026a6c0661d950c84200aa29876543201802a86a1d950c481e5a82a876543102796a066159d0c8413ba2298567432014ee885da614d0481430c2769853410250c3059e560d04815f0a2679583410257c28702510850940c416403e247) (b2N (b2N b2Z
 (b2U 0xec0a8a2c8ca4ea48c2ea682442612f0ac86043d26444bb4299200f4a4892ecb080643d1d124c32b9908274844380a82441860c21481e003e088) b2Z)
 (b2U 0xc28c4a04c0c228a4a86a4286610f2ac864215d61454bb2a1908575491350ca846215d4a23c52b21188575149812884c1642a40c406203e088) (b2N b2Z
 (b2U 0xc598058955195150890cc425a1d50c807bb481c0544224321510940c20e203e029) b2Z)))
 (b2U 0xc55511405c8185d61cc950d908c84261d58d08415a602987654321056720a5e194d080559481987563421054671261d58d08054e1c2987653420155a689e61950c48149182798654310251a606259d4d08412614279568342104da48a5e1950c4813e0c2978564312054e28a84450848c414426103e187) (b2N (b2N (b2N b2Z
 (b2U 0xa06ea6ac08e2ccea4ea464822684150cea86241c025243cb2a190872e90330eca68421c74713b4c2a1810eda18380a84450642a212219003e088) b2Z)
 (b2U 0xce60a42e0a2488ac464a88662150eca84621797024bd2b219085e45034d0ae864216251453c2b211885cb4494f2ac846214dd10c532b9a1085a725150644430604940c20e203e0c8) (b2N b2Z
 (b2U 0x64056064554632725235413210c0340a28428608a40c40e103e009) b2Z))
 (b2U 0x191c058099d5095d50d50c84cd04225d950c48227442a876534210948922a5d950c482442428a965432109a860a2a5950c806699817a96534210950521ea5950c482349427a965432018a0505ea558d0842059287a956431206e648b10d10910c11480e403e147) (b2N (b2N b2Z
 (b2U 0x256505125646541432433108795634210eb32065a15d0c843abc21c1140a28341520890c40e203e049) b2Z)
 (b2U 0xc0a40c8a6c0ae828a6c48286464212f0ca6824199e20cbc2b1a010e9784352eac68421a7580d3cab21900e9c5030f4ca86205a5860c3d2b1a08161d14380a884844a08a0c416403e0c8) b2Z)))
 (b2U 0xec062a0ac48064acea84e8ae8c684262130eac8642064f214c3b2a1908193c4550eca846207f701543b2a11809fcc0330eca6482061a224c3b2a099016388530eac6482061a124c3ab2099016384550eca864205f924543b2a190817248550eac864205f914543ab21908172445152ca846207ecc13d4b29a1081ee290f52ca86240770a13d4ab1a1081ee250f52ac8624077091510910c11480e103e226) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2032831901b8b29aa2ba1091aa10844b3a9a090709a0382242450604a40a40e103e028) b2Z)
 (b2U 0x102a3982a328a9bb120b19209844bab1a10858ba050f2ac8640362a40bcc2b1a10858984584224308584640b08a403e068) (b2N b2Z
 (b2U 0x18c0d418915450d45491084c25e194d0807b3441c1141248422620990d08c803e029) b2Z))
 (b2U 0x5376605462703454817367521423210a8765431208b71865da1504c822cc419857642310777086a1d950c4822ba88a8765430218a2a06a1d950c481e0a28a8765430215a4886699d4c490222142a9675412038865065e194d0842298c8976854213087230a9e19504c0a1c0c198675431207661a25da14c850164862976854032159018701508920c41221a403e1e7) (b2N (b2N b2Z
 (b2U 0x106162404252145253435130c4342241450608a40e086803e009) b2Z)
 (b2U 0x86c464a8a2ca82f08ac428660cf2b08640354610d4bac2190855144534cb086421544913b52c21900d51143822884c2682a40c406403e088) (b2N b2Z
 (b2U 0x1312009b22ab18aa2a0918601a0920a14308520988d095003e00a) b2Z)))
 (b2U 0x18509c5408dd5491dd90d4d08c42619d5048c1c2e02986754120370980661d950c841c1c62976854231070510a615d908c41c0c24985764231053708a615d908c0550c218a67542310692492295d9048c192922785a64132046218a84490620aa1221c103e147) (b2N (b2N (b2N b2Z
 (b2U 0xb12a322b09ab1b21902299108453b29a10873f285c8248448510940c20e103e028) b2Z)
 (b2U 0x318a03131a3a93bab2a1aa1099084c32b9a010e2285150cea62085871215343aa0091e244834f0ac6204961910d43b2a1081d7128381240c50610a40910e403e0a8) (b2N b2Z
 (b2U 0x20564041765457326154332210c1144241441608a40a40e403e009) b2Z))
 (b2U 0x4517605645652371536432421307896542301985211e619508c0667c81786954231098f10a25d9508c420142497a654321090032304510520984d114403e0a7) (b2N (b2N b2Z
 (b2U 0x10654306754276245254313210c0340a28428610a40c20e203e009) b2Z)
 (b2U 0x2830ab2a2a31a391c3a9210999084bc32a19086c191130eca860437853253b4298a106c04892ead080643af1124c2b39892064e4452d0ea682416bc644b43a9920869b1892cb0e68241a64344b2c3a11885b60c980682442860c21481a103e128) b2Z))))
 (b2U 0xbc22b41b02a291b3c03209bb29918a1033c4aa11881ad9c152eca8640239e6154bb2a19080e698334cea8642057e524d33aa118096c9450f2ca846206b2423cc32a09901ab904f30ca846026aa40cd3b2a11809798c4f0d2a826406a6213c34aa09811a888312cea648204761244b3aa09900be84552d0a8462069d214d3b2a19081a631134eca86420694c14533aa118819d1d114cea8460264871434baa190817c190f34ca82460580613cd32a09811551832f4ac68420240543cd32992080c2148f34ca82460238514bb429a1080920d134cea8462022c31608a20c854814403e346) (b2N (b2N (b2N (b2N (b2N b2Z
 (b2U 0x4c88ecac860e2aa88a6c2a6462412cf0a60483bca214b3c2a0190e9a8492cf0a8046373e1153cb2982096f13092f4ca80427bc0c0cbc32a01895c91494f0ca80463a605153c32a0109dba14380688488604910b40d003e108) b2Z)
 (b2U 0x312a02b283b0a9b1229a09a191084c3b2a0811d3e88330eac820654fa11543b2a190855361112eca8640352ca44533aa0091d3928312eac8642152c944532ba009953924584282488484884c80e403e0e8) (b2N b2Z
 (b2U 0x14067356477565346534212210c0320a28428610910c80e103e009) b2Z))
 (b2U 0x6054054456275087137244363122130798654302184f2065da14d08420344898765432106c8689ea194c4901f19827a8654013276e605e95a10c841451287a568412304c84899e25508c41538c467895421305b030a1a55cc90417b8a486957321405ac28b01504860a213095003e167) (b2N (b2N b2Z
 (b2U 0x50625736155454726143234210c21406414484888a0c80e103e009) b2Z)
 (b2U 0x28b0133982a129bb2a1218a188543ab21900e6ac03512ac864219a5415342b9a10853a44550a48428620920c20e103e068) (b2N b2Z
 (b2U 0x512163415555234034422310e4120a28288488640a40e103e009) b2Z)))
 (b2U 0x1059c151a0cc15c615e09990cd484902259d5084c1974c179865431026632065da14d084198448976854321065f106615d8c508135a44976853124049c909e619504c819598498765432106503899e254c90417e8c467895421305d43099e2550c4095c8c1869573214048c289a165cd04819006867598321404ba18b08502848c854415003e1c7) (b2N (b2N (b2N b2Z
 (b2U 0x32929b0130ab1221a89a21098434ba9a090737890f30ca86421a02144bb42a11886e948984281484610a88b08d003e068) b2Z)
 (b2U 0xabb283393a9812a30b1a121a189043b4a9a108532c432cf0a6842180b00cbc32a1900d3c8432cf0a8602580520d32c39a1085c3442d2f0a86025690a0bb4c2a180952f18344244442608a40d106803e0e8) (b2N b2Z
 (b2U 0x604102465763754653514323210c0341248448844c41440e103e009) b2Z))
 (b2U 0x159c558160510061cd499d0c908cc842619d508c4279ca8a8675423109e52865e1950c48277c8898765430219dd20661d590c481d4428987564301256b08661d950c482101c2987654312084270661d950c4825c1a29876543120972686a5d94c49024d9829a765410238cc606259d4c8502731428a675410239c050629d95084c1a9922987654320169c4869a1d4d0842238c8987654213087a30a5a1d50c8061e0c1a7865431206a02a261d94c4901d80a29876543021652287015048a0c214826403e2c7) (b2N (b2N b2Z
 (b2U 0x405606540714243453132326510c11242113044a0620a08e403e009) b2Z)
 (b2U 0xc8ae0a2e40c8aa6ec8a6c2466842130eca86421acb00cb3ac1a010e158434ed0a6840389520bd4b29a1086ab30312cea86403660a0d4bab2190859624344242448604a41140e203e0c8) b2Z)))
 (b2U 0x20a9009ba923181a33b2a192a083d42b20811a14342f52ca8426074cc13d4b2a10819d030314eb2806244e892453aca0109931242cf4b2860244e85433d2ca100993114330eca8420684c30e22a91241882c403e106) (b2N (b2N (b2N (b2N b2Z
 (b2U 0x2933028822b9a2aa39b1209919084bb429a100f1a8832ed0a864036fe10cc33a9a10871964352cea86403c6d80d433aa1900e1944334eca86403b84c0c4bb2a1810dbc24380a84490510910a80e203e0e8) b2Z)
 (b2U 0xcc02a20ea8ac88f06cc6a8624644130eac8642168da0d4bb29a1085c160350eca684216ed20d43b2a19085c0283822824a18a0a411118803e088) (b2N b2Z
 (b2U 0x1880d49818945114514d084c1da614d004bb5c41c1141241430520988d094803e029) b2Z))
 (b2U 0x5726604170725645352464351433210987653421094f88a61d950c84253602987654320194b80661d950c841ea422a8675432108ce90a9e194d04818622279a6543210938609e6194d04825014279865431205e848a82490890c41440e103e127) (b2N (b2N b2Z
 (b2U 0x2044189c1d4d519d5894c910c48261d950c483aa264c0341244422610a40d095003e029) b2Z)
 (b2U 0xac82aac604c8c868a4268642130eca68403a3300cc3b2a190868b90541224430620a21311a103e048) b2Z))
 (b2U 0x1501c5805d915d41d90d59950c88c481e2959084c1e3c81789654123072d10aa5d94c4901e3302a79654321078aa225e959008c5e2281a9856431207328a21e994d0841e18c896a75423105d4313025084a0640b08a203e107) (b2N (b2N (b2N b2Z
 (b2U 0xc8ae0c2460ac8ce68ae646248a42180a84490620a20a20e103e008) b2Z)
 (b2U 0x1ba82b0aa321abba1ab3a09191084c3ab18a0156984930eac624096fe10d3cb2a18816405114f0ca642098f920c353a98a015651894f2ac862058e4544b42ba09905f714980a484486088c0c096203e0e8) (b2N b2Z
 (b2U 0x440262015236354132553410a967543012ee6922a5d950c807af228a976534201ee2322a619508c07b70c4c0942251450604a04c816103e089) b2Z))
 (b2U 0x818418d418e09dd1d50d1d4914c484261d94d048247442987653410291d10661d58d048247422987563410291d086a1d950c48247242a87654310291c906a1d590c48247222a87564310291c88669d950c482831829a76543102a0c606a1d950c4827e942a8765431029fa506a1d590c4827e922a8756431029fa48702510910c21480e403e1c7) (b2N (b2N b2Z
 (b2U 0x605455467016453365213341220c0344241304510988a40b003e009) b2Z)
 (b2U 0xc0a4ac60a246a4c88c28648620f12ca68421a064143cb29a100e7c9030ed2a86421b2e2143b4a9a100eca88330aec8620579520c4bb29a0815cd30382282430644a40a40e403e0c8) b2Z)))))

set_option maxRecDepth 100000 in
private def b2TRRRR : E19B.Tree :=
  b2N b2TRRRRL (b2U 0x3b0ab9a810b4032933a28c21aa1a19090343caa19080ec884d0f2a864023ae20b43aca19080ea844f30ac846023a5a23cc2b211808e868530aec6482035d824c2bb209180c0604f12ac864023a5643c4ab219008e85852b0ec6842035d444ac3b210980c05050cb2e684202d12442b4b992080b44890cb2e842602b121432cba10818a74830caf2684202791442b3c9920809e4490caf28426023511342cb992080e1288d0b2e842602e0a132c4b9a1080e1190cb12e824602e061610a11210d087003e2c6) b2TRRRRR

set_option maxRecDepth 100000 in
private def b2TRRR : E19B.Tree :=
  b2N b2TRRRL (b2U 0x6702455047630427618543635276351321097865423100c92125e195084c03248297685423100ef1125da15084c03bc4297658423100ef0925d961084c03bc22a876543201078d12a1d950c0841e342a875643201078c92a1d590c0841e322a9765423100f0c12a5d95084c03c302a9765431020dac0699e1508c401d244a67854213007490a99d6108c401d224a67584213007488a61d950c8402f9889a765423100bc61269d95084c02f1829a675342100ec52261d950c8403814498765431200e050a6995cd08403b12898756432100e049261d590c48038122c11441480e103e345) b2TRRRR

set_option maxRecDepth 100000 in
private def b2TRR : E19B.Tree :=
  b2N b2TRRL (b2U 0x8570685143775286140415363443762312087965432100832121e5950c48020c82a9865432100b8e821da550c084193848769543201064e0a1da550c84018b81879654302105cd121e5950c804173427698543021076c91da6150c8041db22a9765423100b6c12a5d95084c02db02a9765431020b4c05e1a550c0842caa478695432010b2a8a9e59508c402c284a7965421300b0a0a9e5950c4082ba81a67854231007e91299e15084c01fa42a587642310036892961d9084c00da2296785432100ac6a259e150c0842a9a496785432010aa689e29950c8402a1886a975423100a6611aa5d5084c0299826a975421030a4605e1a54d0840219486a7954231007c511a9e55084c01f1428a657342100484a22995d08c40119248a6574213004648a1e9590c8400f8a886a57423100322921a95d084c00c8a2c11442308d003e4c5) b2TRRR

set_option maxRecDepth 100000 in
private def b2TR : E19B.Tree :=
  b2N b2TRL (b2U 0x1028ca6f064eca89227268484eca6a2ec4200d52b08064205724354ac21810815c88d52b08640205721354ac21908015c82d530a8064205714354c2a1810815c48d530a8640205711354c2a1908015c4330eca86420063044c3b2a1188018c0930eca84260063014c3b2a1081818c030f2ca8642005e4443cb2a11880179090f2ca8426005e4143cb2a1081817902f0d2a8642005a243c34aa1188016888f0d2a8426005a213c34aa1081816882f0cb28642005a143c32ca1188016848f0cb28426005a113c32ca108181684352eca8642005d8454bb2a118801760952eca8426005d8154bb2a10818176034d12a86420059245344aa11880164894d12a84260059215344aa10818164834d0b286420059145342ca11880164494d0b284260059115342ca1081816443441481e003e484) b2TRR

set_option maxRecDepth 100000 in
private def b2T : E19B.Tree :=
  b2N b2TL (b2U 0x32810c24aa01b8c4923c21b18b293a3b299084bb42a1908015cc130eca86204053244c3b2a0981014c8930eca82064053214d3ab21081813c8334eac8420604b144d3ab20901812c4934eac8204604b114c3b2a190800dc1130eca84620037024c3b2a109800dc0530eca8420602700bc532a1881011990f14ca82604046623c532a08190119850f2ca864200164443cb2a11880059090f2ca84260016414d432a01908108d1350ca86042042324d432a19008108c4f0d2a8642002e243c34aa118800b888f0d2a8426002e213c34aa1081808882f0cb28642000e143c32ca1188003848f0cb28426000e114d432a1881011691350ca82604045a24d432a081901168552eca864200158454bb2a118800560952eca84260015813c532a01908104d0f14ca86042041323c532a19008104c54d12a8642002d245344aa118800b4894d12a8426002d215344aa10818084834d0b28642000d145342ca11880034494d0b28426000d113d34aa1908006290f4d2a84620018a23d34aa10980062850d52a86420018644354aa11880061890d52a84260018614c3b2a190800f0d130eca8462003c324c3b2a109800f0c5441481a103e6a4) b2TR

set_option maxRecDepth 100000 in
private def b2pre : List E19Cert.Row :=
  [⟨[31],[],[(225,1,11649936536080),(226,1,11649936536065),(228,1,11649936535585),(232,1,11649936524065),(240,1,11649936278305),(353,1,11645910004240),(354,1,11645910004225),(356,1,11645910003745),(360,1,11645909992225),(368,1,11645909746465),(417,1,11645406687760),(418,1,11645406687745),(420,1,11645406687265),(424,1,11645406675745),(432,1,11645406429985),(449,1,11645359501840),(450,1,11645359501825),(452,1,11645359501345),(456,1,11645359489825),(464,1,11645359244065),(480,2,11649936536080),(609,1,11517060985360),(610,1,11517060985345),(612,1,11517060984865),(616,1,11517060973345),(624,1,11517060727585),(673,1,11516557668880),(674,1,11516557668865),(676,1,11516557668385),(680,1,11516557656865),(688,1,11516557411105),(705,1,11516510482960),(706,1,11516510482945),(708,1,11516510482465),(712,1,11516510470945),(720,1,11516510225185),(736,2,11585512026640),(801,1,11504478073360),(802,1,11504478073345),(804,1,11504478072865),(808,1,11504478061345),(816,1,11504477815585),(833,1,11504430887440),(834,1,11504430887425),(836,1,11504430886945),(840,1,11504430875425),(848,1,11504430629665),(864,2,11577458962960),(897,1,11503424254480),(898,1,11503424254465),(900,1,11503424253985),(904,1,11503424242465),(912,1,11503423996705),(928,2,11576703988240),(960,2,11576641073680),(1121,1,8424684532240),(1122,1,8424684532225),(1124,1,8424684531745),(1128,1,8424684520225),(1136,1,8424684274465),(1185,1,8424181215760),(1186,1,8424181215745),(1188,1,8424181215265),(1192,1,8424181203745),(1200,1,8424180957985),(1217,1,8424134029840),(1218,1,8424134029825),(1220,1,8424134029345),(1224,1,8424134017825),(1232,1,8424133772065),(1248,2,9523927724560),(1313,1,8412101620240),(1314,1,8412101620225),(1316,1,8412101619745),(1320,1,8412101608225),(1328,1,8412101362465),(1345,1,8412054434320),(1346,1,8412054434305),(1348,1,8412054433825),(1352,1,8412054422305),(1360,1,8412054176545),(1376,2,9515874660880),(1409,1,8411047801360),(1410,1,8411047801345),(1412,1,8411047800865),(1416,1,8411047789345),(1424,1,8411047543585),(1440,2,9515119686160),(1472,2,9515056771600),(1569,1,8154403582480),(1570,1,8154403582465),(1572,1,8154403581985),(1576,1,8154403570465),(1584,1,8154403324705),(1601,1,8154356396560),(1602,1,8154356396545),(1604,1,8154356396065),(1608,1,8154356384545),(1616,1,8154356138785),(1632,2,9322601132560),(1665,1,8153349763600),(1666,1,8153349763585),(1668,1,8153349763105),(1672,1,8153349751585),(1680,1,8153349505825),(1696,2,9321846157840),(1728,2,9321783243280),(1793,1,8133217104400),(1794,1,8133217104385),(1796,1,8133217103905),(1800,1,8133217092385),(1808,1,8133216846625),(1824,2,9305740030480),(1856,2,9305677115920),(1920,2,9304418824720)]⟩,
   ⟨[31,225],[],[(290,3,11649936536080),(292,3,11649936535840),(296,3,11649936528160),(304,3,11649936343840),(322,3,11649920807440),(324,3,11649920807200),(328,3,11649920799520),(336,3,11649920615200),(386,3,11649417490960),(388,3,11649417490720),(392,3,11649417483040),(400,3,11649417298720),(546,3,11585512026640),(548,3,11585512026400),(552,3,11585512018720),(560,3,11585511834400),(578,3,11585496298000),(580,3,11585496297760),(584,3,11585496290080),(592,3,11585496105760),(642,3,11584992981520),(644,3,11584992981280),(648,3,11584992973600),(656,3,11584992789280),(769,4,11649936536080),(770,5,11649936536080),(772,5,11649936535840),(776,5,11649936528160),(784,5,11649936343840),(1058,3,9523927724560),(1060,3,9523927724320),(1064,3,9523927716640),(1072,3,9523927532320),(1090,3,9523911995920),(1092,3,9523911995680),(1096,3,9523911988000),(1104,3,9523911803680),(1154,3,9523408679440),(1156,3,9523408679200),(1160,3,9523408671520),(1168,3,9523408487200),(1281,4,10619144385040),(1282,5,10619144385040),(1284,5,10619144384800),(1288,5,10619144377120),(1296,5,10619144192800),(1537,4,10490295366160),(1538,5,10490295366160),(1540,5,10490295365920),(1544,5,10490295358240),(1552,5,10490295173920)]⟩,
   ⟨[31,480],[],[(545,6,11649936536080),(546,6,11649936536065),(548,6,11649936535585),(552,6,11649936524065),(560,6,11649936278305),(577,6,11649920807440),(578,6,11649920807425),(580,6,11649920806945),(584,6,11649920795425),(592,6,11649920549665),(641,6,11649417490960),(642,6,11649417490945),(644,6,11649417490465),(648,6,11649417478945),(656,6,11649417233185),(769,6,11637337895440),(770,6,11637337895425),(772,6,11637337894945),(776,6,11637337883425),(784,6,11637337637665),(1057,6,10619144385040),(1058,6,10619144385025),(1060,6,10619144384545),(1064,6,10619144373025),(1072,6,10619144127265),(1089,6,10619128656400),(1090,6,10619128656385),(1092,6,10619128655905),(1096,6,10619128644385),(1104,6,10619128398625),(1153,6,10618625339920),(1154,6,10618625339905),(1156,6,10618625339425),(1160,6,10618625327905),(1168,6,10618625082145),(1281,6,10606545744400),(1282,6,10606545744385),(1284,6,10606545743905),(1288,6,10606545732385),(1296,6,10606545486625),(1537,7,11649936536080),(1538,7,11649936536065),(1540,7,11649936535585),(1544,7,11649936524065),(1552,7,11649936278305)]⟩,
   ⟨[31,225,290],[],[(578,0,7324403179840),(642,0,7325158154560),(1090,0,11447571784000),(1154,0,11448326758720),(1538,1,10490012180800)]⟩,
   ⟨[31,225,769],[],[]⟩,
   ⟨[31,225,770],[],[(1058,1,11649653350720),(1090,1,11649684808000),(1154,1,11649936466240)]⟩,
   ⟨[31,480,545],[],[(1089,2,11640845312260),(1153,2,11641600286980),(1281,2,11649653350660)]⟩,
   ⟨[31,480,1537],[],[]⟩]

set_option maxRecDepth 100000 in
private def b2start : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b2T : b2T.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
  have hb2TLLLLL : b2TLLLLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLLLR : b2TLLLLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLLL : b2TLLLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLLLL
    exact E19B.Tree.all_node_of hb2TLLLLL (by decide +kernel) hb2TLLLLR
  have hb2TLLLRL : b2TLLLRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLLRR : b2TLLLRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLLR : b2TLLLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLLLR
    exact E19B.Tree.all_node_of hb2TLLLRL (by decide +kernel) hb2TLLLRR
  have hb2TLLL : b2TLLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLLL
    exact E19B.Tree.all_node_of hb2TLLLL (by decide +kernel) hb2TLLLR
  have hb2TLLRLL : b2TLLRLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLRLR : b2TLLRLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLRL : b2TLLRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLLRL
    exact E19B.Tree.all_node_of hb2TLLRLL (by decide +kernel) hb2TLLRLR
  have hb2TLLRRL : b2TLLRRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLRRR : b2TLLRRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLLRR : b2TLLRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLLRR
    exact E19B.Tree.all_node_of hb2TLLRRL (by decide +kernel) hb2TLLRRR
  have hb2TLLR : b2TLLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLLR
    exact E19B.Tree.all_node_of hb2TLLRL (by decide +kernel) hb2TLLRR
  have hb2TLL : b2TLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLL
    exact E19B.Tree.all_node_of hb2TLLL (by decide +kernel) hb2TLLR
  have hb2TLRLLL : b2TLRLLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRLLR : b2TLRLLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRLL : b2TLRLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLRLL
    exact E19B.Tree.all_node_of hb2TLRLLL (by decide +kernel) hb2TLRLLR
  have hb2TLRLRL : b2TLRLRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRLRR : b2TLRLRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRLR : b2TLRLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLRLR
    exact E19B.Tree.all_node_of hb2TLRLRL (by decide +kernel) hb2TLRLRR
  have hb2TLRL : b2TLRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLRL
    exact E19B.Tree.all_node_of hb2TLRLL (by decide +kernel) hb2TLRLR
  have hb2TLRRLL : b2TLRRLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRRLR : b2TLRRLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRRL : b2TLRRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLRRL
    exact E19B.Tree.all_node_of hb2TLRRLL (by decide +kernel) hb2TLRRLR
  have hb2TLRRRL : b2TLRRRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRRRR : b2TLRRRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TLRRR : b2TLRRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLRRR
    exact E19B.Tree.all_node_of hb2TLRRRL (by decide +kernel) hb2TLRRRR
  have hb2TLRR : b2TLRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLRR
    exact E19B.Tree.all_node_of hb2TLRRL (by decide +kernel) hb2TLRRR
  have hb2TLR : b2TLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TLR
    exact E19B.Tree.all_node_of hb2TLRL (by decide +kernel) hb2TLRR
  have hb2TL : b2TL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TL
    exact E19B.Tree.all_node_of hb2TLL (by decide +kernel) hb2TLR
  have hb2TRLLLL : b2TRLLLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLLLR : b2TRLLLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLLL : b2TRLLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRLLL
    exact E19B.Tree.all_node_of hb2TRLLLL (by decide +kernel) hb2TRLLLR
  have hb2TRLLRL : b2TRLLRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLLRR : b2TRLLRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLLR : b2TRLLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRLLR
    exact E19B.Tree.all_node_of hb2TRLLRL (by decide +kernel) hb2TRLLRR
  have hb2TRLL : b2TRLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRLL
    exact E19B.Tree.all_node_of hb2TRLLL (by decide +kernel) hb2TRLLR
  have hb2TRLRLL : b2TRLRLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLRLR : b2TRLRLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLRL : b2TRLRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRLRL
    exact E19B.Tree.all_node_of hb2TRLRLL (by decide +kernel) hb2TRLRLR
  have hb2TRLRRL : b2TRLRRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLRRR : b2TRLRRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRLRR : b2TRLRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRLRR
    exact E19B.Tree.all_node_of hb2TRLRRL (by decide +kernel) hb2TRLRRR
  have hb2TRLR : b2TRLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRLR
    exact E19B.Tree.all_node_of hb2TRLRL (by decide +kernel) hb2TRLRR
  have hb2TRL : b2TRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRL
    exact E19B.Tree.all_node_of hb2TRLL (by decide +kernel) hb2TRLR
  have hb2TRRLLL : b2TRRLLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRLLR : b2TRRLLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRLL : b2TRRLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRRLL
    exact E19B.Tree.all_node_of hb2TRRLLL (by decide +kernel) hb2TRRLLR
  have hb2TRRLRL : b2TRRLRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRLRR : b2TRRLRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRLR : b2TRRLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRRLR
    exact E19B.Tree.all_node_of hb2TRRLRL (by decide +kernel) hb2TRRLRR
  have hb2TRRL : b2TRRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRRL
    exact E19B.Tree.all_node_of hb2TRRLL (by decide +kernel) hb2TRRLR
  have hb2TRRRLL : b2TRRRLL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRRLR : b2TRRRLR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRRL : b2TRRRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRRRL
    exact E19B.Tree.all_node_of hb2TRRRLL (by decide +kernel) hb2TRRRLR
  have hb2TRRRRL : b2TRRRRL.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRRRR : b2TRRRRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by decide +kernel
  have hb2TRRRR : b2TRRRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRRRR
    exact E19B.Tree.all_node_of hb2TRRRRL (by decide +kernel) hb2TRRRRR
  have hb2TRRR : b2TRRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRRR
    exact E19B.Tree.all_node_of hb2TRRRL (by decide +kernel) hb2TRRRR
  have hb2TRR : b2TRR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TRR
    exact E19B.Tree.all_node_of hb2TRRL (by decide +kernel) hb2TRRR
  have hb2TR : b2TR.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2TR
    exact E19B.Tree.all_node_of hb2TRL (by decide +kernel) hb2TRR
  have hb2T : b2T.all (E19C.rowD 11 5 4 2 0 2 b2T) = true := by
    unfold b2T
    exact E19B.Tree.all_node_of hb2TL (by decide +kernel) hb2TR
  exact hb2T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b2pre : b2pre.all (E19C.preQ 11 4 3 [4,0,12] b2pre b2T) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b2start : E19C.startP 11 5 b2pre b2start = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hex hf ht
  classical
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 5 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  obtain ⟨x, hx, hx2⟩ := hex
  obtain ⟨l1, h1, l2, h2, ne12⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (L.filter fun a => x ∈ a ∧ a.card = 3).card)
  obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have i1 := inter_single hlin hl1 hb bl1.symm xl1 hx
  have i2 := inter_single hlin hl2 hb bl2.symm xl2 hx
  have hD : E19C.Dset 5 2 0 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨(hT y hy).1, by
          obtain ⟨S, h2, hS⟩ := (hT y hy).2
          exact le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩) ht)
  refine E19C.solveW (by norm_num) (by norm_num) chk_b2pre chk_b2start chk_b2T L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2] rfl (by norm_num) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> assumption
  · simp [List.nodup_cons, qb.symm, bl1, bl2, ql1, ql2, ne12]
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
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
