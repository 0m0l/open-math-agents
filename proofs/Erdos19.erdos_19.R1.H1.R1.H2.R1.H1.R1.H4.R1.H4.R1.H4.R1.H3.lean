import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, s = 2, exactly one 3-point line missing `b`, t ≥ 3, has a proper colouring of its intersecting lines with 12
colours.

Here s is the largest number of 3-point lines through one point of `b`, t the number of points of
`b` on at least two 3-point lines, u the number on at least one.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. New here (`E19C`, as in the accepted steps of reduction
Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1, with the point-count bound generalised to a threshold r): class-restricted catalogs. A class is cut out by a part closed under subfamilies,
checked on every candidate (`E19C.okD`), and a part closed under adding lines, reached by witness
lines added first (`E19C.pre_chain`, or `E19C.ph_chain` with witness states kept up to relabeling).
Here: bounds s ≤ 2, f ≤ 1; witness lines (phase rows): the 4-point line, two 3-point lines through each of three points of `b`, one missing `b`. Each catalog row is checked by the
kernel (`decide +kernel`); the covering hypothesis is not used.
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

def badT (n K t r : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (t < ((List.range n).filter fun x => A.testBit x &&
      decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length)).length)

def okD (n K s f t r : ℕ) (L : List ℕ) : Bool := !badS n K s L && !badF K f L && !badT n K t r L

def candsD (n K M s f t r : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => isIn 3 M b && okD n K s f t r (b :: blocks))

def rowD (n K M s f t r : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == candsD n K M s f t r row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

/-- The downward closed part of a leaf class. -/
def Dset {n : ℕ} (K s f t r : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ x : Fin n, (∃ A ∈ S, A.card = K ∧ x ∈ A) →
    (S.filter fun a => a.card = 3 ∧ x ∈ a).card ≤ s) ∧
  (∀ A ∈ S, A.card = K → (S.filter fun a => a.card = 3 ∧ Disjoint a A).card ≤ f) ∧
  (∀ A ∈ S, A.card = K →
    (A.filter fun x => r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).card ≤ t)

theorem Dset_mono {n K s f t r : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T)
    (hT : Dset K s f t r T) : Dset K s f t r S :=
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

theorem Dset_map {n K s f t r : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n)
    (hS : Dset K s f t r S) : Dset K s f t r (S.image (Finset.map e.toEmbedding)) := by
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
      r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).map e.toEmbedding) ?_)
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

theorem okD_of_Dset {n K s f t r : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n)
    (hD : Dset K s f t r (L.toFinset.image (E19Mask.decode n))) : okD n K s f t r L = true := by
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
  have h3 : badT n K t r L = false := by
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
      (fun x => decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length))
      (fun x => r ≤ ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card)
      (fun x => by rw [decide_eq_true_eq, cnt x])
    rw [dec A hA] at len
    have := hD.2.2 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  simp [okD, h1, h2, h3]

theorem tree_stepD {n K M s f t r : ℕ} {T : Tree} (hK : 1 ≤ K)
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) (B : Finset (Fin n))
    (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1)
    (hD : Dset K s f t r (insert B (state n i.val))) :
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
  have okB : okD n K s f t r (E19Mask.encode B :: row.blocks) = true :=
    okD_of_Dset hK nd' bound' (by rw [hst]; exact hD)
  have cand : E19Mask.encode B ∈ candsD n K M s f t r row.blocks := by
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
theorem reaches_fromD {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M K s f t r : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) → Dset K s f t r (insert B (states i)) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (Fall : Finset (Finset (Fin n))) (hD : Dset K s f t r Fall)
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
    have dB : Dset K s f t r (insert (B.map e.toEmbedding) (states i)) := by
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

theorem colored_of {n K M s f t r : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) :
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
theorem finish {n K M s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n))
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (F0 : Finset (Finset (Fin n))) (hbF : b ∈ F0) (F0H : F0 ⊆ H.filter fun A => 3 ≤ A.card)
    (base : ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = F0.image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have reached := reaches_fromD (fun d : InTree T => state n d.val) M K s f t r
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
theorem solveW {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (preQ n M P codes pre T) = true) (hstart : startP n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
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
theorem solveD {n K M s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hstart : startQ n K T ext = true) (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card)) :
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
theorem Dset_of {n K s f t r : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (only : ∀ A ∈ L, 3 ≤ A.card → A.card = K → A = b)
    (hs : ∀ x ∈ b, ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) →
      S.card ≤ s)
    (hf : ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ Disjoint a b ∧ a.card = 3) →
      S.card ≤ f)
    (ht : ∀ T : Finset (Fin n), (∀ x ∈ T, x ∈ b ∧ ∃ S : Finset (Finset (Fin n)), r ≤ S.card ∧
      ∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) → T.card ≤ t) :
    Dset K s f t r (L.filter fun A => 3 ≤ A.card) := by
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

/- Phase rows: witness states kept up to relabeling (compared as sets), with witness kinds that
do not depend on the labels. -/

def cnt3 (L : List ℕ) (x : ℕ) : ℕ := (L.filter fun a => isIn 3 3 a && a.testBit x).length

/-- Witness kinds on masks: `4` a 4-point line; `2` a 3-point line missing a `K`-line; `20 + c`
a 3-point line through a point of a `K`-line that is on exactly `c` 3-point lines. -/
def wantB (n K code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  if code = 4 then isIn 4 4 c
  else isIn 3 3 c &&
    (if code = 2 then bl.any fun A => isIn K K A && (c &&& A) == 0
     else bl.any fun A => isIn K K A && (List.range n).any fun x =>
       A.testBit x && c.testBit x && cnt3 bl x == code - 20)

def wantS {n : ℕ} (K code : ℕ) (S : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  if code = 4 then B.card = 4
  else B.card = 3 ∧
    (if code = 2 then ∃ A ∈ S, A.card = K ∧ Disjoint B A
     else ∃ A ∈ S, A.card = K ∧ ∃ x ∈ A, x ∈ B ∧
       (S.filter fun a => a.card = 3 ∧ x ∈ a).card = code - 20)

theorem filt_map_eq {n : ℕ} (S : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ e x ∈ a).card =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).card := by
  classical
  have eq : (S.image (Finset.map e.toEmbedding)).filter (fun a => a.card = 3 ∧ e x ∈ a) =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).image (Finset.map e.toEmbedding) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩
      rw [Finset.card_map] at hc
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hx
      exact ⟨a, ⟨ha, hc, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, by rw [Finset.card_map]; exact hc, ?_⟩
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact hx
  rw [eq, Finset.card_image_of_injective _ (Finset.map_injective _)]

theorem wantS_map {n K code : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (e : Fin n ≃ Fin n) (h : wantS K code S B) :
    wantS K code (S.image (Finset.map e.toEmbedding)) (B.map e.toEmbedding) := by
  unfold wantS at h ⊢
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    rw [Finset.card_map]; exact h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  refine ⟨by rw [Finset.card_map]; exact hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A, hA, cA, dA⟩ := h
    exact ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
      by rw [Finset.disjoint_map]; exact dA⟩
  rw [if_neg h2] at h ⊢
  obtain ⟨A, hA, cA, x, hxA, hxB, hcnt⟩ := h
  refine ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
    e x, Finset.mem_map_of_mem _ hxA, Finset.mem_map_of_mem _ hxB, ?_⟩
  rw [filt_map_eq]; exact hcnt

theorem wantB_of_wantS {n K code : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n) (B : Finset (Fin n))
    (h : wantS K code (L.toFinset.image (E19Mask.decode n)) B) :
    wantB n K code L (E19Mask.encode B) = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have cB (k) (hk : 1 ≤ k) : isIn k k (E19Mask.encode B) = true ↔ B.card = k := by
    rw [isIn_iff hk, E19Mask.count_encode]; omega
  unfold wantS at h
  unfold wantB
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    exact (cB 4 (by norm_num)).mpr h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  rw [Bool.and_eq_true]
  refine ⟨(cB 3 (by norm_num)).mpr hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A', hA', cA, dA⟩ := h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
    have ha' := List.mem_toFinset.mp ha
    rw [List.any_eq_true]
    refine ⟨a, ha', ?_⟩
    rw [Bool.and_eq_true, cd K hK a ha']
    refine ⟨cA, ?_⟩
    have := disj_enc B (E19Mask.decode n a)
    rw [dec a ha'] at this
    exact this.mpr dA
  rw [if_neg h2] at h ⊢
  obtain ⟨A', hA', cA, x, hxA, hxB, hcnt⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
  have ha' := List.mem_toFinset.mp ha
  rw [List.any_eq_true]
  refine ⟨a, ha', ?_⟩
  rw [Bool.and_eq_true, cd K hK a ha', List.any_eq_true]
  refine ⟨cA, x.val, List.mem_range.mpr x.isLt, ?_⟩
  have tb (u) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
    simp [E19Mask.decode]
  have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x.val)
    (fun A => A.card = 3 ∧ x ∈ A)
    (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
  simp only [Bool.and_eq_true, beq_iff_eq, cnt3]
  refine ⟨⟨(tb a).mpr hxA, (E19Mask.testBit_encode B x).mpr hxB⟩, ?_⟩
  rw [len, hcnt]

def entryL (n : ℕ) (pre : List Row) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def phQ (n K M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst == (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c)) &&
    row.extensions.all (fun t => if row.blocks.length < P then entryL n pre row.blocks t
      else entryQ n T row.blocks t)

def startPh (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryL n pre [])

theorem entryL_sound {n : ℕ} {pre : List Row} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryL n pre blocks (b,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n, state n dst =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryL at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨dst, List.mem_of_getElem? hd, e, ?_⟩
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

theorem ph_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startPh n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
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
  obtain ⟨d,hd,e,hde⟩ := entryL_sound hb' check
  refine ⟨d,hd,e,?_⟩
  rw [hde]
  congr 1
  simp [E19Mask.decode_encode]

theorem ph_step {n K M P : ℕ} (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (phQ n K M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (W : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hst : state n row = W.image (Finset.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M) (hBW : B ∉ W)
    (linear : ∀ U ∈ W, (B ∩ U).card ≤ 1)
    (hp : wantS K (codes.getD (W.card - 1) 0) W B) :
    (W.card < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      state n row' = (insert B W).image (Finset.map e'.toEmbedding)) ∧
    (P ≤ W.card → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (insert B W).image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [phQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys⟩,valid⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have hlen : row.blocks.length = W.card := by
    rw [← state_card (of_decide_eq_true nd) bound, hst,
      Finset.card_image_of_injective _ (Finset.map_injective _)]
  let B' := B.map e.toEmbedding
  have lin' : ∀ U ∈ state n row, (B' ∩ U).card ≤ 1 := by
    intro U hU
    rw [hst] at hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    rw [← Finset.map_inter, Finset.card_map]
    exact linear V hV
  have fitsB := fits_of_linear bound B' lin'
  have want : wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks (E19Mask.encode B') =
      true := by
    apply wantB_of_wantS hK (of_decide_eq_true nd) bound
    change wantS K _ (state n row) B'
    rw [hst, hlen]
    exact wantS_map e hp
  have cand : E19Mask.encode B' ∈ (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map]
    exact ⟨⟨s3, sM⟩, want⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode B' at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  have bound' : ∀ u ∈ E19Mask.encode B' :: row.blocks, u < 2^n :=
    fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
  have hset : (E19Mask.encode B' :: row.blocks).toFinset.image (E19Mask.decode n) =
      (insert B W).image (Finset.map e.toEmbedding) := by
    rw [Finset.image_insert, ← hst]
    simp [state, E19Mask.decode_encode, Finset.image_insert, B']
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd⟩ := entryL_sound bound' check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

theorem filter_toFinset_card {n : ℕ} {L : List (Finset (Fin n))} (nd : L.Nodup)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (L.toFinset.filter P).card = (L.filter fun a => decide (P a)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext a
  simp

/-- Following a witness chain of phase rows from the start line `b`. -/
theorem ph_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (phQ n K M P codes pre T) = true)
    (hstart : startPh n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P) (nd : (b :: ws).Nodup)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  classical
  have ndk (k : ℕ) : (b :: ws.take k).Nodup :=
    List.Nodup.sublist (List.Sublist.cons₂ _ (List.take_sublist _ _)) nd
  have cardk (k : ℕ) (hk : k ≤ ws.length) : (b :: ws.take k).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup (ndk k)]; simp; omega
  have notin (k : ℕ) (hk : k < ws.length) : ws[k] ∉ (b :: ws.take k).toFinset := by
    intro h
    have hnd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp (List.mem_toFinset.mp h) with h | h
    · exact hnd.1 (h ▸ List.getElem_mem hk)
    · exact not_mem_take hnd.2 k hk h
  have ins (k : ℕ) (hk : k < ws.length) :
      insert ws[k] (b :: ws.take k).toFinset = (b :: ws.take (k+1)).toFinset := by
    rw [← take_succ_eq ws k hk]
    ext A
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.mem_append,
      List.mem_singleton]
    tauto
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = (b :: ws.take k).toFinset.image (Finset.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using ph_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hst⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have c1 : (b :: ws.take k).toFinset.card - 1 = k := by rw [cardk k (by omega)]; omega
      have := (ph_step hK hall row hrow _ e hst ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin k hk')
        (fun U hU => linear k hk' U (List.mem_toFinset.mp hU))
        (by rw [c1]; exact hp k hk')).1 (by rw [cardk k (by omega)]; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      exact ⟨row', hrow', e', by rw [hb', ins k hk']⟩
  obtain ⟨row, hrow, e, hst⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have c1 : (b :: ws.take (P-1)).toFinset.card - 1 = P - 1 := by
    rw [cardk _ (by omega)]; omega
  have := (ph_step hK hall row hrow _ e hst ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin _ hk')
    (fun U hU => linear _ hk' U (List.mem_toFinset.mp hU))
    (by rw [c1]; exact hp _ hk')).2 (by rw [cardk _ (by omega)]; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, ins _ hk', show P - 1 + 1 = ws.length by omega, List.take_length]

/-- A leaf with a witness chain of phase rows after the start line `b`. -/
theorem solvePh {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (phQ n K M P codes pre T) = true) (hstart : startPh n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := ph_chain hK hpre hstart b hb ws hlen hP wsnd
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

/-- A star witness from a count on the list of earlier witness lines. -/
theorem wantS_star {n K c : ℕ} {Ws : List (Finset (Fin n))} (nd : Ws.Nodup) {A B : Finset (Fin n)}
    {x : Fin n} (hA : A ∈ Ws) (cA : A.card = K) (hxA : x ∈ A) (hxB : x ∈ B) (cB : B.card = 3)
    (hcnt : (Ws.filter fun a => decide (a.card = 3 ∧ x ∈ a)).length = c) :
    wantS K (20 + c) Ws.toFinset B := by
  classical
  unfold wantS
  rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨cB, A, List.mem_toFinset.mpr hA, cA, x, hxA, hxB, ?_⟩
  rw [filter_toFinset_card nd]
  simpa using hcnt

theorem wantS_free {n K : ℕ} {Ws : List (Finset (Fin n))} {A B : Finset (Fin n)}
    (hA : A ∈ Ws) (cA : A.card = K) (cB : B.card = 3) (dB : Disjoint B A) :
    wantS K 2 Ws.toFinset B := by
  unfold wantS
  rw [if_neg (by omega), if_pos rfl]
  exact ⟨cB, A, List.mem_toFinset.mpr hA, cA, dB⟩

theorem wantS_four {n K : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (cB : B.card = 4) : wantS K 4 S B := by
  unfold wantS
  rw [if_pos rfl]
  exact cB

end E19C

private abbrev c4cN := E19B.Tree.node

private abbrev c4cZ := E19B.Tree.leaf

private abbrev c4cU := E19B.unpack 12 9

set_option maxRecDepth 100000 in
private def c4cTLLLLL : E19B.Tree :=
 (c4cN (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x68ecac842e8486c482ca2a664018094412111030a0c82a4091062050438007e00c) c4cZ)
 (c4cU 0xd958195105dc55c54c55088d0c982a5da14c8501d0485c032211110c0a109048a064050838007e02b) c4cZ)
 (c4cU 0x31323ab2a38a2a1ba9b11a8a0919004d43b1a289030e80aa61d950c84180905809221141090c82a4061052038007e04a) (c4cN c4cZ
 (c4cU 0x19d95d8d15dd84d94915048c4d0802a61d9490c4204509809441221105090c82a4092061038007e02b) c4cZ))
 (c4cU 0x6712656546177135342634512432009a87632451045d0254c3b1a1288236212a5e1914c841191038112210c0c82a4090460452038007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x2bb2032a3b2bb243ab0a1912999084db4392a1883a0912ae19d4904c1d0485c032111090c0a049108a064052038007e04b) c4cZ)
 (c4cU 0xacace8aeeca70c2eeac66824246481350ec468a20db8829a8762345106d440d4c3b12a1882e92826a1d890d4417a905809421241090c82a2061050838007e08a) (c4cN c4cZ
 (c4cU 0x9d95d915c4d59d914cd504490c802a5e195084c1f5085821441203110c82a4090860852038007e02b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLLLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x106e80ca8ae8eca68ce2c8446a6421c03221141088a4092089061050438007e00b) c4cZ)
 (c4cU 0x203b1b39232a0b3213aa1a8909a918054c3b1a289023700a6a1d8d144818d4052211110c0c82a4090860852038007e04a) (c4cN c4cZ
 (c4cU 0x1898d591194558958d44d0490c802a61d848d141ef405809221141090c82a0492060851038007e02b) c4cZ))
 (c4cU 0xe0c2ab0cb02c826ecc8e686426448a1350eca86240ac9029a87653421054480d4bc32298902b220aa5e18d5084151103841421090c82a0892064050838007e08a) (c4cN (c4cN c4cZ
 (c4cU 0xe6ca8ce4caa2c468c428a2866401809241121090c82a0491060850438007e00b) c4cZ)
 (c4cU 0x7546846653265614627343211524300a98763452107044254bc31a2890372206a61d90c944101089821441210c82a0491062050438007e06a) (c4cN c4cZ
 (c4cU 0x4a6ca8ec26c84acc82a624864018114092211030c0c82a4090460452038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLLL : E19B.Tree :=
  c4cN c4cTLLLLL (c4cU 0x2133a3283b29b8a39a2aba128989913054bc31a1288193012a5e18d08540c980534f0c8a642020a049a7864531201050154c3b2a190812ca12a61d950c48096505221141090c82a4092061038007e0c9) c4cTLLLLR

set_option maxRecDepth 100000 in
private def c4cTLLLRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x1561195c5515d8d4d910d8484c8802a61d95084c1da505811409221141084c82a4092061038007e02b) c4cZ)
 (c4cU 0x286707545736165723764315123240a97861435206644154bc3121a8832e206a61d914c8413c6058114412090a0c82a2090851038007e06a) (c4cN c4cZ
 (c4cU 0x33102ba3a8b9a93aa1a9a0909a13054bc3129a083f8a12a5e18d50841e0505811421203141088c82a4092061038007e04b) c4cZ))
 (c4cU 0x6465546837137741671651532423200a98763254105014254c3b2a190823ca0ae619d4d0480f4485c03221141088a4092089061038007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x19899cd5591cc5549915048c4d0802a61d94904c1ee505811441221109084c82a4092061038007e02b) c4cZ)
 (c4cU 0x2b0ec4ecae62ca8eec4868642a68401530eca84620df884a98765421306fc4154c3b2992082a2112a61d94c850151085821441202c82a4091061052038007e08a) (c4cN c4cZ
 (c4cU 0xdc9d1958511961d149914448cc802a61d950c841e5085821441211108c82a0894062051038007e02b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLLRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x9b1329388a33b1ba2a310a199284d3c31a29083d6212a5e1950c481e91058114212030c0c82a4092060851038007e04b) c4cZ)
 (c4cU 0x109d91994d8d5855d491944c48d0802a61d88d14410d409530ec4682a0a3a02a987643251067c4254c3b2190a834e20aa61d950c8419b1038112410a0c82a0494061052038007e0aa) (c4cN c4cZ
 (c4cU 0x33133a2ab0a91bb29a29a0909a1004d3c31a12883d4a1269e1914c841d65058094212031110c0c82a4092061038007e04b) c4cZ))
 (c4cU 0xca6c8ea4ecc2a24f0e28c28644a6801730ec4a682092444b987653412048a214d43b1a12882249126e1d94d0480f6485c032411090a0a1094062051038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0xc4c8c8aa2c8ca4c8aa82624664018092111210c0c82a4091060850438007e00b) c4cZ)
 (c4cU 0x6eac0ca8e8ae8ceca62ca44686421c032211110c0a109408a060450838007e00b) (c4cN c4cZ
 (c4cU 0xa84ca28cca848acc84262a66401821441209105090c82a4090862051038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLLR : E19B.Tree :=
  c4cN c4cTLLLRL (c4cU 0x283421bb9332a30abaa3a299108a1990054bc32a11881b3012a5e195084c0d9805350ec8a46206ca049a8764521303650154c3b2a1188136112a61d95084c09b085241120c82a1094062051038007e0c9) c4cTLLLRR

set_option maxRecDepth 100000 in
private def c4cTLLL : E19B.Tree :=
  c4cN c4cTLLLL (c4cU 0x705266506534643771644827413123250a987642351023d0254c3b2118a811e80aa61d94c9040a5109530eca6428052882a987654321028c40d4c3b2a189008cc12a61d950c840466058112210c0c82a4092051038007e0e9) c4cTLLLR

set_option maxRecDepth 100000 in
private def c4cTLLRLL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x195599519494599508850c50cc80269e1914c481db405809221141090c82a1090464052038007e02b) c4cZ)
 (c4cU 0x6cca06ceec868c2ee68c8a242464a152f0c286a40c8882a978624351063c40d4c3b2299082e8c82a61d950c8412c6058114212090c0c82a2090851038007e08a) (c4cN c4cZ
 (c4cU 0x11d019515d84d9d8dd58c5484c8902a5e1914c841f25098094052211110c0c82a4092061038007e02b) c4cZ))
 (c4cU 0xae4ccaca8ca882ceca488262466401530eca468209ea04a97863425104ec4254bc322909827220aa5e1914c841371038112210c0c82a4092060451038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x2b3ba3ab11bb0a12b1918a0a9a10054c3b2a19083de20aa61d950c841eb103821441209090c82a4090862051038007e04b) c4cZ)
 (c4cU 0x31b2b29ba229ba0b1a33a0a909190054bc30aa19031280aa5e190d48416e605809241121090c82a2091050838007e04a) (c4cN c4cZ
 (c4cU 0xce64cca2acc8a4e86aa8422866401821441209110c82a0494062050438007e00b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLRLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x4dd19945155d90dd15518848cc802a61d8950c41e31038114212090c0c82a2090861050438007e02b) c4cZ)
 (c4cU 0xc4cae6ca8c82e6a88a4c8a26246401350ec6a8420d5a049a8763541206ad0154c3b2a1890349212a61d950c841a49058112031410a0c82a4061052038007e08a) (c4cN c4cZ
 (c4cU 0x1d18995145915d5099484c50cc802a61d950c841db405809221141090c82a4092060851038007e02b) c4cZ))
 (c4cU 0xe0c2a4ec9026c2ec46cea8642a64a81530ec68a240b0902a987653421055c80d4bc31a28902ca20a69e18d50841631038214110c0c82a4090860852038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x1d5599519d11c59491058c48cc802a61d94d0841fb4098112211030c0c82a4092061050438007e02b) c4cZ)
 (c4cU 0x4ecc4ce8aca2e46aaec68a682268401530eca86420c7844a987654312063c2154c3b2a1908374a12a61d950c481ba505811421203140c82a4092061038007e08a) (c4cN c4cZ
 (c4cU 0xcc8ca8e6c8268ca682a42a446018094412111030a0c82a4091060452038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLRL : E19B.Tree :=
  c4cN c4cTLLRLL (c4cU 0x702656506546734841667432431123250a97864352103a44254bc321a8901d220aa5e190d4840e7103530ec864a2043844a987643215021c2154c3b2a18901c0c12a61d950c840e0605821441210c82a4091052038007e0e9) c4cTLLRLR

set_option maxRecDepth 100000 in
private def c4cTLLRRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x15cd5915c95905d4c98985050cc8026a1d88d5041df103841421209090c82a0490861050438007e02b) c4cZ)
 (c4cU 0x6043775265461565424362151433200a978645321069e0254c3b2a189030700a6a1d950c48107405221141090c82a4092061050838007e06a) (c4cN c4cZ
 (c4cU 0x19895d91d4588dd8d154d0484d0802a5e18d50841f05058114092031410a0c82a4092061038007e02b) c4cZ))
 (c4cU 0x2e4ccaca8e82a6cec46a6a82486401530eca68240aba08a987653142055d0254bc321a9082aa222a5e190c9441551098212030c0c82a4090460452038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x5c951958c5519c958d8d5048d0802a5e190d4481f71058114212030c0c82a4090860851038007e02b) c4cZ)
 (c4cU 0x29bb32ab2132a8b9ba1310a0a1990054c3b12a188382812a61d90c94415b089811221140c82a0492061050438007e04a) (c4cN c4cZ
 (c4cU 0xccaaeae84c2c48a842a624668018414092111030a0c82a0491064052038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLRRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x18c95951c59159d4d1d44850cc802a5e18d50841f14098112031410a0c82a4092061050438007e02b) c4cZ)
 (c4cU 0xcaf0a8c6e4cac6304eca482626a481350ec46a820d18829a87623541067440d4c3b12a18828d2826a1d8914c4144905811421241088c82a2061050838007e08a) (c4cN c4cZ
 (c4cU 0x199590ddd91c514d951144c84c88026a1d8d14842045098114412091050a0c82a2094061038007e02b) c4cZ))
 (c4cU 0x10468ecca88acaec2a84ea286246401350ec68a420bea049a8763451205f50154c3b2a18902d1212a61d950c841689058112211030c0c82a4061052038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x4dd5d905495d90c958959050cc802a61d8950c41ff103841421209090c82a2090861050438007e02b) c4cZ)
 (c4cU 0x18d155d885584c9d850514898cd002ae1d8d50481d0485c03211121088a4090489062054038007e02b) (c4cN c4cZ
 (c4cU 0x6a4eca4c2c886acc82a428664018414112091030a0c82a0492064050438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLLRR : E19B.Tree :=
  c4cN c4cTLLRRL (c4cU 0x8702a48eca68ca6ecaea624c0e4264281c81211140a4092062051038007e009) c4cTLLRRR

set_option maxRecDepth 100000 in
private def c4cTLLR : E19B.Tree :=
  c4cN c4cTLLRL (c4cU 0x29b833a832a0b1bb8b23a0b0a11199284d33c29a10815a112699e14d0480ad08574d0ea8642056484ba6875431202b2414dc3b1aa108158c126e1d8d50480ac605c03211140a208c052049038007e0c9) c4cTLLRR

set_option maxRecDepth 100000 in
private def c4cTLL : E19B.Tree :=
  c4cN c4cTLLL (c4cU 0x56270635654765871365627413123240a98765234101ed0254c3b2918a00f680aa61d90c944079109530ec8642a03c882a98765432101dc40d4c3b2a18900e1212a61d950c840709058112210c0c82a4061052038007e0e9) c4cTLLR

set_option maxRecDepth 100000 in
private def c4cTLRLLL : E19B.Tree :=
 (c4cN (c4cN (c4cN (c4cN c4cZ
 (c4cU 0xecae8a8ce828c4a8c2a624664018114412091030a0c82a0494061052038007e00c) c4cZ)
 (c4cU 0xecacca8ca4c2ac4a842862866401809221141090c82a1092064050438007e00b) c4cZ)
 (c4cU 0x84ea8cc6ea26ee428c28a2ca646840152ed068a42092444a97683452103ca214d3c321a908248a1269e190d4840f2505c032091210c0a2091064049038007e08a) (c4cN c4cZ
 (c4cU 0x6c8cca8c24ca84c68482a2a66401809221141090c82a4092061050438007e00b) c4cZ))
 (c4cU 0x6763755746615714317361452243200a98762354104924254c3b2a190824520a6dda150c48114485c03221141088a4089061052038007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x145d95d04c9d851498cc9905094c02a5e1950c481ed105821441203090c82a4090862051038007e02b) c4cZ)
 (c4cU 0x7266547565637641543274315123200a97865341206dc4154bc329a108366206a61d950c84170605821441209090c82a4091052038007e06a) (c4cN c4cZ
 (c4cU 0x95dcd95914591cd519904c494c802a5e1894c50205085811421209140c82a4092061050438007e02b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRLLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x1915819cd59dcd9d9504d4908c9042ae1d91484c1dc485c03221141088a4090489061052038007e02b) c4cZ)
 (c4cU 0xc48cce8a6e68ac2aa84ea28624640152f0c8a6420cba04a978645312065d0154bc322989026cc12a5e1914c841366058112211030c0c82a4092051038007e08a) (c4cN c4cZ
 (c4cU 0x18995d8d95184dc99515048c4d08026a1d90d4841ee5098114412091050a0c82a4092061038007e02b) c4cZ))
 (c4cU 0x2c6e4ca8ec2aca8ee64aa482866401350ec6a8240b1a089a87635142058d0254c3b21a9082ba222a61d90c94415d1098212030c0c82a0494062050438007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x5c9954cc59591d095d194c48d080269e190d4481f9105821441203090c82a4090860851038007e02b) c4cZ)
 (c4cU 0x46e8e4c8a2c48ace6ac8ca22866401350ec68a420e4a04a987623415073d0154c3b219288256112a61d94c850139085811221140c82a4090461052038007e08a) (c4cN c4cZ
 (c4cU 0x68ccaca8a826ca8a82c42466401821441211103088c82a4091062050438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRLL : E19B.Tree :=
  c4cN c4cTLRLLL (c4cU 0x1d51994d591ce161459151ccc485088026d9e0c81054cb50936cf064028a65a829a876324510205024d43b1920a810280aa5e18d09440c710952f0c6842a063882a978645321031440d4c3b2a18900e4a12a61d950c840725058112210c0c82a4092061038007e129) c4cTLRLLR

set_option maxRecDepth 100000 in
private def c4cTLRLRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x8d5959d055184c5c98595090cc802e61d8c91441dc485c032111410a0a209088c060851038007e02b) c4cZ)
 (c4cU 0x2606534776437614472645131223509a78635412068c414d3c31aa1083422066a1d914c84132a05821441209090c8294061052038007e06a) (c4cN c4cZ
 (c4cU 0x332b3a1b28a993a93212a0989a10054bc3129a083d4a12a5e18d50841e6505809421203141090c82a4092061038007e04b) c4cZ))
 (c4cU 0x7503655644676714746341321232509a8761345205350154c3b229908271282a61d950c8412a9058092111210c0c82a2060851038007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x15988d9d1885d118d504c84d548026a1d8914c41d54098112211030c0c82a0492061050438007e02b) c4cZ)
 (c4cU 0x2331023a9b3b38a39321a9890a192854c3b2a190829e10aa61d950c841c4505811441221108c82a4092061038007e04a) (c4cN c4cZ
 (c4cU 0x4caeca2acc242ca26a848686401c032091110c0a109088a062054048438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRLRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x31b932933ba0b39b22a090a199284d3c32298903de20a6a1d914c841ed103821441209090c82a1094060452038007e04b) c4cZ)
 (c4cU 0xaeccae8ca6a4ece28e4a6642824860134f0c48a620d88829a7862453106bc40d4c3b2a190828d482a61d950c8410ca05821441209090c8290862051038007e08a) (c4cN c4cZ
 (c4cU 0x198959d1d45d8c990d54d0484d080269e18d14842025058114412031090a0c82a2094061038007e02b) c4cZ))
 (c4cU 0x625756654675751462744131233200a98765234105e50254c3b2992082de212a61d950c841671038112210c0c82a4092061050438007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x5cd9548985159d58d119484c90c02a5e1950c482031058114412030a0c82a4090862051038007e02b) c4cZ)
 (c4cU 0x39aa2a33b0a8a3398a0a2911b19004d33c2291883a0912adda0d14481d2485c032111090a0a049208c064051038007e04b) (c4cN c4cZ
 (c4cU 0x68aca82cac8ac86c8a2424664018094052111410a0c82a4092060851038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRLR : E19B.Tree :=
  c4cN c4cTLRLRL (c4cU 0x754674836527885164685422311542309a87635421034c424d43b1aa0901a620a6a1d8d50840cd103530ec864a202a844a9876432150154214d43b2298901b92126a1d914c840dc905821441210c82a4062051038007e0e9) c4cTLRLRR

set_option maxRecDepth 100000 in
private def c4cTLRL : E19B.Tree :=
  c4cN c4cTLRLL (c4cU 0xc024ec6ec8b0e270268ce64ca682844a1350ec468a205b9049a8762341502dc814d43b1a290816a40669e18d148409310934f0c68a240498829a78634521024440d4c3b2a1908098a12a61d950c4804c5058114210c0c82a2094061038007e109) c4cTLRLR

set_option maxRecDepth 100000 in
private def c4cTLRRLL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x139b832a3b2bb2192b8a1b12a19084d33c1229883a4912e9da10944c1d2485c032111090c0a049108a062054038007e04b) c4cZ)
 (c4cU 0x6204635643517754754254131223609a7861354206550154c3b2a1908271482a61d950c84134a058092111410a0c8292060851038007e06a) (c4cN c4cZ
 (c4cU 0x1899551c5d14d8d894d450490c80269e19148c41df4098112031410a0c82a4090460452038007e02b) c4cZ))
 (c4cU 0x14d9d95915591c51915cd04848cc8026a1d8c9144149409350ec64a280a3a02a98764325104d44254c3b2190a827220aa61d950c841311038112210c0c82a0494061052038007e0aa) (c4cN (c4cN c4cZ
 (c4cU 0x332029ba2bba28aa39aa09909913054c3b2921883d4a12a61d94d0841e2505811441221103088c82a4092061038007e04b) c4cZ)
 (c4cU 0x8cac6ac684c8c2aac84268a26401921641082c02a1088850849038007e00a) (c4cN c4cZ
 (c4cU 0x1189995c55d4dcc9154c844d10982a61d95084c1db085811409221140c82a4092061050438007e02b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRRLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x119591958d4590d518c5485088c02a61d848d141e54058092111210c0c82a2090460851038007e02b) c4cZ)
 (c4cU 0x2c0ac6ca2a4ee28a648e846a2486c134f0c4a8620d68829a7862543106ac40d4c3b2a19082e9482a61d950c84104a058114412090a0c8290862051038007e08a) (c4cN c4cZ
 (c4cU 0x33ab2b9b20a993932a1228989a1004d3c32192883f8a1269e1950c841d85058094212031110c0c82a2094061038007e04b) c4cZ))
 (c4cU 0x7678655467147615814261543233200a97864235104922254c3b2a18901d910a6a1d8d1448108485c032211110c0a4092061050838007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x9ba32c0bab0bb9ab322909199204d3c31a29083fa212a5e1950c482011058114412030a0c82a4092060851038007e04b) c4cZ)
 (c4cU 0x563606547352317735422314145260a9876543210534214d43b21928839ca12a61d950c841c8505809441221110c82a4092061038007e06a) (c4cN c4cZ
 (c4cU 0xcc8ca8e4e82ca84482a62a66401821441209103090c82a4090862051038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRRL : E19B.Tree :=
  c4cN c4cTLRRLL (c4cU 0x3822b310329a38c22b9a3a919908aa13054bc32299081b6812a5e1914c480db405530ec864a204c844a98764321502642154bc32298901c8c12a5e1914c840e4605811221140c82a4092051038007e0c9) c4cTLRRLR

set_option maxRecDepth 100000 in
private def c4cTLRRRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x4cac8cac2aec6468c682a2486401809221141090c82a1090460452038007e00b) c4cZ)
 (c4cU 0x382a331aab930aab132a1989092218054bc32a18901fb00a6a1d914c480fd405241121090c82a0894062050838007e04a) (c4cN c4cZ
 (c4cU 0x13b1b22a2bb89a93228b1892190054c3b1a29083ae812a61d88d0541eb4058112411030a0c82a0494061052038007e04b) c4cZ))
 (c4cU 0x2b83a2832a0b38b923a0b0a3191992854c33a1a9081fd10a6a1d90d484108505c032411110a0a2094061048838007e04a) (c4cN (c4cN c4cZ
 (c4cU 0x2eacca862c2ca6c8a6a8428446018092111210c0c82a0491060850438007e00b) c4cZ)
 (c4cU 0x2b1b033a392428bba921a1098a91b054c3b2a190821e10aa61d950c841ca505811409221140c82a4092061038007e04a) (c4cN c4cZ
 (c4cU 0xcc4cae2aca8a84ca84262866401809405221141090c82a4092060851038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRRRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x6ec88caca8a2c6a8ca2842466401809241121090c82a2091060850438007e00b) c4cZ)
 (c4cU 0xc2ac90ae2ecce270ec6a68a4246481350ec68a420d98849a8763451206cc4154c3b2a19082e5212a61d950c481729058114412030a0c82a4062051038007e08a) (c4cN c4cZ
 (c4cU 0x1b3132b38b23c3921aa108a1992854bc3129a083fa112a5e18d50481e1085811421203140c82a4092061050838007e04b) c4cZ))
 (c4cU 0xe46ec8cac6f08e2c46eca6282484a1350ec64a820bf8829a8763254105f440cd43b21a9082e92426a1d8d50841769058114212090c0c82a4061050838007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x1d5991959c985155098904c54cc802a61d94d084201103821441209090c82a1094062050438007e02b) c4cZ)
 (c4cU 0xd9d995d185451884dc5094d508c02e5a1d0c8541d0485c03241121090a109048a060854038007e02b) (c4cN c4cZ
 (c4cU 0x64acaac428cac68c82a428664018214092111030c0c82a4091062050438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTLRRR : E19B.Tree :=
  c4cN c4cTLRRRL (c4cU 0x1b33a93243b0a90a3b8a9892a21990054c33a9a1081e910a6a1d914c840f8505c03241121090a2094061048838007e04a) c4cTLRRRR

set_option maxRecDepth 100000 in
private def c4cTLRR : E19B.Tree :=
  c4cN c4cTLRRL (c4cU 0xe0c2aeac8af02c90268ece868642644a1350ec648a205f9049a8763241502fc814d43b21a908176406a5e18d50840c310952f0c6a8240618829a78643521030440d4c3b2a19080e8a12a61d950c480745058114210c0c82a4092061038007e109) c4cTLRRR

set_option maxRecDepth 100000 in
private def c4cTLR : E19B.Tree :=
  c4cN c4cTLRL (c4cU 0x573606256547625816785374121332409a876325410235024d43b1928a011a80aa61d90c94408b109530ec8642a045882a987654321022440d4c3b2a1890095412a61d950c8404aa058112210c0c8294061052038007e0e9) c4cTLRR

set_option maxRecDepth 100000 in
private def c4cTL : E19B.Tree :=
  c4cN c4cTLL (c4cU 0x328293b03a9a4392ba9b2a338a119a1085cb3c2299080d1112e59e114c48068885530ec8a64201c304a98764531200e18154bc32a1908088a12a5e1950c48044505c032111410a0a4092049038007e0c9) c4cTLR

set_option maxRecDepth 100000 in
private def c4cTRLLLL : E19B.Tree :=
 (c4cN (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x64acaac428cca68c82a428664018114412091030a0c82a2094061050438007e00c) c4cZ)
 (c4cU 0x1955d1d89dd44d9cd50c484d949026a1d88d5041d51038114212090c0c82a0490861050438007e02b) c4cZ)
 (c4cU 0x36764736542658714326424151532009a876234510624414d43b11a28830a2066a1d90d484178905841421209090c82a2061050838007e06a) (c4cN c4cZ
 (c4cU 0x18d959504999148d94945050cc80269e18d50481f3405809221141090c82a4090461052038007e02b) c4cZ))
 (c4cU 0x1323b2b2a2b1bb8a1a9318aa0911804d3c322989023a80aa5e1914c84106a05809221141090c8291064052038007e04a) (c4cN (c4cN c4cZ
 (c4cU 0x8d9c1951d51d94dc9859148d0c842a61d914c841d2485c032091110a0a109088c064052038007e02b) c4cZ)
 (c4cU 0x2c086ecae2a8e82aa8e6a8642446c134f0c68a420da8849a7863451206d4414d43b1a29082d54126a1d8d144816aa058114412030a0c8294061052038007e08a) (c4cN c4cZ
 (c4cU 0x8ec68ca24aca8a6ec4a4622c48601821411241108c82a0494062050438007e00b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLLLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x1cd581951c5055c4dd45508c908d82a5a1d4c8501dc485c032211110c0a109048a060854038007e02b) c4cZ)
 (c4cU 0x4052776565471447572466131233200a97864532104e60254c3b1a289020700a6a1d8d14481814052211110c0c82a4092061050838007e06a) (c4cN c4cZ
 (c4cU 0xdc8dd95904959d8d51914484d080269e190d4841ec5058114412031090a0c82a4092061038007e02b) c4cZ))
 (c4cU 0x31232343a9b0ab0b909a38a1a9a91005cc3b1a28901dca0aa619d0d4480ee485c032411110a0a2094089060838007e04a) (c4cN (c4cN c4cZ
 (c4cU 0x19c9199558c5d158c954c5048d0802a61d8d14841f9103821441209090c82a1090460452038007e02b) c4cZ)
 (c4cU 0x1cc999d9591dc5918e09150448cc942a5e190d4841c3109350ec8a6240e7882a97864351206ec40d4c3b21928825a112a61d94c850175085821441210c82a4091060452038007e0aa) (c4cN c4cZ
 (c4cU 0x68acaac8c28a86cc82a42644601821441211103088c82a4091060452038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLLL : E19B.Tree :=
  c4cN c4cTRLLLL (c4cU 0x39a332402329bb2b0b9b9b28a909912054bc31a1288163012a5e18d08540b1805350ec68a4203fa049a8763451201fd0154c3b2a1908140a12a61d950c480a05052211110c0c82a4092061038007e0c9) c4cTRLLLR

set_option maxRecDepth 100000 in
private def c4cTRLLRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x29abb2ba30a8a3b8a98932219190055bb41a12883a0912ada1cd08541dc485c032091050a0a109208c064051038007e04b) c4cZ)
 (c4cU 0x240a6ce8e2a6ec2ace4a8ac624468134f0c6a8420ce8849a786354120674414d43b1a290825d4126a1d8d144812ea05821441203090c8294061052038007e08a) (c4cN c4cZ
 (c4cU 0x332b3aa232b98a329a218a909910054c3b12a1883c8a12a5e1894c50204505811421209141084c82a4092061038007e04b) c4cZ))
 (c4cU 0x7346570654457765376281645233210a9786234510502225cc3b22989023d10a6a1d950c480f8485c03221141090a4092061050838007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x185d0dc5d8595d59cd50c848d4902a5e194d0481f51058114412030a0c82a4090860851038007e02b) c4cZ)
 (c4cU 0xc48ecaa8cc2ea6ce864a6a22486401530eca86240dca08a98765413206e50254bc321a9082a6122a5e190c944153089821203140c82a4090460452038007e08a) (c4cN c4cZ
 (c4cU 0x46acca2a6c2428a2eac48686401c03241111088a109088a062054048438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLLRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x39b2b22ab230a229b20a909199004d43b21a9083ce8126a1d8c94501eb4058112211030c0c82a0494061052038007e04b) c4cZ)
 (c4cU 0x755667543571465737644312123200a978624531061d0154c3b12a188270c82a5e1890d44102605841209121090c82a2091050838007e06a) (c4cN c4cZ
 (c4cU 0x33b23b2b2a309bab1a218a90991004d3c31a12883dca1269e18c90541da5058094212051110c0c82a4092061038007e04b) c4cZ))
 (c4cU 0x24aeaca8c28aeca88ae48c62466401350ec648a20bba049a8764251305d50154c3b2992082da212a61d950c841691038112210c0c82a4090461052038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x31b232baa2a0bba1aaa0909199304d3c31aa09040a20a6a1d8d5084203103821441209090c82a4091060452038007e04b) c4cZ)
 (c4cU 0xaeac10e84b0aceeca82c868646421c03211141088a2091088464052038007e00b) (c4cN c4cZ
 (c4cU 0x6a8caac882c8c6ac82a426446018214092111030c0c82a4091060452038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLLR : E19B.Tree :=
  c4cN c4cTRLLRL (c4cU 0xe0ca290a4cb062424cf0e486642c886a1350eca846206a9049a876542130354814d43b2a190819e406a5e19148c40d510952f0c8a42606a882a978645321033c40d4c3b2a11880be112a61d95084c05f085841420c82a1092064051038007e109) c4cTRLLRR

set_option maxRecDepth 100000 in
private def c4cTRLL : E19B.Tree :=
  c4cN c4cTRLLL (c4cU 0x57360625654762571685637412133240a98762435102ad0254c3b1218a815680aa5e194c9040a910952f0ca6428054882a978654321029c40d4c3b2a1890129412a61d950c84094a058112410a0c8294062051038007e0e9) c4cTRLLR

set_option maxRecDepth 100000 in
private def c4cTRLRLL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0xc99595d0588515c54c55910c8c80269e194c8501d0485c03221141090a4090488861052038007e02b) c4cZ)
 (c4cU 0x4eaec6ca886cec828ae482a624460134f0c6a8420c9a049a78635412064d0154c3b2a1890261412a61d950c84130a058112211030c0c8294061052038007e08a) (c4cN c4cZ
 (c4cU 0xccaace82c8ce868ca686a242644018114092411050a0c82a2094061038007e00b) c4cZ))
 (c4cU 0xaece6aa8ecc2ae26c2a8e2486846401730ce8a642092444b98674531203ca214dbc329a108280a126e1d90d44813e505c032091210c0a1094062049038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x339b22b32120ab9b21120a8a999004d43b0921a83e620aa61d8950c41e7103841421209090c82a2090860451038007e04b) c4cZ)
 (c4cU 0x564657643462761352642143135200a97862453104750154c3b12a18834cc82a5e18914c4182605841211121088c82a2091050838007e06a) (c4cN c4cZ
 (c4cU 0x195c9994518d949d50cd084550c8026a1d88d4501f3085809441221110c82a4092061050438007e02b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLRLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x8c4c8cac2aac84c8aa42628664018092111210c0c82a2091060850438007e00b) c4cZ)
 (c4cU 0x6206536544573714745241531232609a8763154206b50154c3b2a190834d242a61d914c841a8905809221141090c82a4060851038007e06a) (c4cN c4cZ
 (c4cU 0x18d9d591459194dc95485050cc802a5e18490d4205405809241121090c82a2090460851038007e02b) c4cZ))
 (c4cU 0xc4cacb0e862cae286c42e26a8846401530ec48a62092284b97863451204814154c33a29188224912e5da10d4480fa485c032091410a0a4092089061038007e08a) (c4cN (c4cN c4cZ
 (c4cU 0x3932b22b23a30a29320a989199004d43b21a9083fe8126a1d90944c1fd4058112211030c0c82a4090461052038007e04b) c4cZ)
 (c4cU 0x562705747657613726534312135240a98765432106442154c3b12a18839ca12a61d950c841c2505811421209140c82a4092061038007e06a) (c4cN c4cZ
 (c4cU 0x68acaac828cca68c82a424664018114212091030c0c82a2094061050438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLRL : E19B.Tree :=
  c4cN c4cTRLRLL (c4cU 0x56348765546526617474235211433200a987643521037d0454c3b2192881be812a61d8d14840d7111530ec684a206b884a978645321034440d4c3b1a29080ba122a61d8d094405d089841220c82a0492064050438007e0e9) c4cTRLRLR

set_option maxRecDepth 100000 in
private def c4cTRLRRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0xd95951d849518994c945050cc802a5e1914c841df4098112031410a0c82a0492064050438007e02b) c4cZ)
 (c4cU 0x366534657564716446384152123200a978614532043d0154bc31a290834cc82a5e194d0841286058092111210c0c82a2091050838007e06a) (c4cN c4cZ
 (c4cU 0x19c95d91d0dd8510c990c49454c802a61d9508c41f25098114052091410a0c82a4092061038007e02b) c4cZ))
 (c4cU 0x627565654564531726353141243200a98763245105850254bc31a12882be212a5e1914c8415d1038112210c0c82a4090460451038007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x1959d595cdc5511cd50c4848d09826a1d914c841f5103821441209090c82a4090460452038007e02b) c4cZ)
 (c4cU 0x2b23b2a9b28b312b12399188a192004d43b22909839a80aa61d95084c0fd085811221140c82a4090860852038007e04a) (c4cN c4cZ
 (c4cU 0xccec8a8c8c2c86a8a26424a64018214092111030c0c82a0491064052038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLRRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x18d89951849951d50dd04854cc802a61d950c841f34058092111410a0c82a4092060851038007e02b) c4cZ)
 (c4cU 0x4eae8cca88c6ec2ae864628a24460134f0c6a8420d7a049a7863541206bd0154c3b2a1890335412a61d950c8419aa058112411030a0c8294061052038007e08a) (c4cN c4cZ
 (c4cU 0x19cdd994985519d50c909444c90c0269e1914c481d5085821411203140c82a4090860852038007e02b) c4cZ))
 (c4cU 0x1331baab230a229b923b22898919004d43b09a2902fe80aa61d914c8416c9058092111410a0c82a2060851038007e04a) (c4cN (c4cN c4cZ
 (c4cU 0x5c9d15c4d5d5918c954d9048d0802a61d9490c41fb1038114212090c0c82a4090861050438007e02b) c4cZ)
 (c4cU 0x149955d185485945d18590d0c8c80269e188d4501d2485c03221141090a1090488864052038007e02b) (c4cN c4cZ
 (c4cU 0x4a6ca8ce26ca48cc82a624864018214112091030c0c82a4090460452038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRLRR : E19B.Tree :=
  c4cN c4cTRLRRL (c4cU 0x2665736574615712314571453243200a986754321044a2254c33a1a9081f510a6de194d048110505c032111210c0a2094060849038007e06a) c4cTRLRRR

set_option maxRecDepth 100000 in
private def c4cTRLR : E19B.Tree :=
  c4cN c4cTRLRL (c4cU 0x57344765654526774165432216133200a98762345102cd0254c3b11a0a816680aa61d90c9440bd109530ec8642a05e882a98765432102e440d4c3b2a189015d412a61d950c840aea058112410a0c8294061052038007e0e9) c4cTRLRR

set_option maxRecDepth 100000 in
private def c4cTRL : E19B.Tree :=
  c4cN c4cTRLL (c4cU 0x31b8339032a3a1b2933bb2a0922999084d33c29a108106112699e14d04808308572f0ca8642024484b9786543120122414dc3b1a2908090c126e1d8d1448048605c03241110a208c052049038007e0c9) c4cTRLR

set_option maxRecDepth 100000 in
private def c4cTRRLLL : E19B.Tree :=
 (c4cN (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x6e4ca28cc8a468cc842a2a664018114412091050a0c82a4090862051038007e00c) c4cZ)
 (c4cU 0x33aab32b298aa3a329a189091a10054bc30992a03b620aa61d8950c41d91038114412090a0c82a0490862051038007e04b) c4cZ)
 (c4cU 0x637565564562541763252141433200a987632541045d0254c3b1a128831a212a5e1914c8418b1038112210c0c82a0492064050438007e06a) (c4cN c4cZ
 (c4cU 0x1994151d51dcd0515cd0c5484c8982a61d8d50841fa5058114092411030a0c82a2094061038007e02b) c4cZ))
 (c4cU 0x2704580654756762454671453233210b97684253104922254c33a1a90824110a6e1d8d5084110505c032411110a0a2094060849038007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x4d919d905dd95188d1d09454cc802a61d90d4841e9103821441209090c82a4091062050438007e02b) c4cZ)
 (c4cU 0x70ca6ca8e8e2ca8c8ae68a2424640152f0ca86420c2a04a97865431206150154bc32298902ccc12a5e1914c841666058112031410a0c82a4092051038007e08a) (c4cN c4cZ
 (c4cU 0xd5c91958519149d519908454cc802a61d94904c1ef085811441221108c82a4092061050438007e02b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRLLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x1d995519d85451dc4d851488d0c802a61d9094c41d0485c032111090a0a089208c064051038007e02b) c4cZ)
 (c4cU 0x562734576671464546524213153200a97864253106650154bc321a908270c42a5e18d508413a6058092111210c0c82a4091050838007e06a) (c4cN c4cZ
 (c4cU 0x3a31322a8b32a2a3129098a1990054bc31aa1083b2812a5e1890c541fd4058112031410a0c82a4090461052038007e04b) c4cZ))
 (c4cU 0x567365754625471626352141433200a98763245105950254c3b1a92082be212a61d914c841551038112210c0c82a0494061050438007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x19cdc9949585d1590d5504850cc802a61d8d50841f7103821441209090c82a0491062050438007e02b) c4cZ)
 (c4cU 0x463726654175654762355211433200a987654321072d0254c3b219288252112a61d95084c1a7085811221140c82a4092061050438007e06a) (c4cN c4cZ
 (c4cU 0xaaccaa28a6c8c6a86c242644801821441211109084c82a0894062051038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRLL : E19B.Tree :=
  c4cN c4cTRRLLL (c4cU 0x32941b3aaba32bb30ac938a40a19219004d43b21a9080da1126a1d90d44806d085730eca8642036444b98765431201b22155c3b1aa1080d8912ae1d8d504806c485c03211140a4092062051038007e0c9) c4cTRRLLR

set_option maxRecDepth 100000 in
private def c4cTRRLRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x3b118322abb31bba920921a2b19084d343a291883b8912e9a1cd50481d0485c032091110a0a049208c061054038007e04b) c4cZ)
 (c4cU 0x14d9d95915d91c51915cd04848cc802a61d890d44105409530ec4862a0baa02a97864325106a44254bc32990a034e20aa5e1950c841a51038112410a0c82a0494062051038007e0aa) (c4cN c4cZ
 (c4cU 0x12ba3b2b2a18b3929a218ab09910054bc3129a083dca1269e18c90541f2505809421205141090c82a4092061038007e04b) c4cZ))
 (c4cU 0xce668eccaa8cf082aac86a824246401350ec26a840a78829a87623541052c40cd43b1a290828d2826a1d94d0841269058114212090c0c82a2061050838007e08a) (c4cN (c4cN c4cZ
 (c4cU 0xd89d159895585914d450850cc802a61d8914c41f74098112411030a0c82a0492061050438007e02b) c4cZ)
 (c4cU 0x52867526553274165736443116342009a87645213071c414d3c322990837e206a61d95084c159085821441210c82a4090860852038007e06a) (c4cN c4cZ
 (c4cU 0xca84ca642ca6c8a6a2842c48601811441221103088c82a4090460452038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRLRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0xd919591855950d519504848cc8026a1d84c9501ef4058092111410a0c82a0492060851038007e02b) c4cZ)
 (c4cU 0x2eccea86a8430a86ea8c448a626c401350ec6a8420d08849a8763541206844154c3b2a1908285212a61d950c48142905821441203090c82a4062051038007e08a) (c4cN c4cZ
 (c4cU 0x3b28321b23a338a39b228990991284d43b1a29083f8a12a61d950c842005058114412091030a0c82a2094061038007e04b) c4cZ))
 (c4cU 0x185ce18995d4495d9158d150850cc8026a1d90d484175209530ec6a8240bd9029a8764352105cc80d4bc31aa0902e220aa5e1914c8416b1038114210c0c82a4092061050838007e0aa) (c4cN (c4cN c4cZ
 (c4cU 0x1b32a3bb2320bb9b22289091992854c3b2a190840a20aa61d950c841fd1038114412090a0c82a4090862051038007e04b) c4cZ)
 (c4cU 0x1589995d1059855c548490d4d0c802a5da0d48501d2485c03241121090a109048c062050838007e02b) (c4cN c4cZ
 (c4cU 0xc64ea4ca2a8e86aa826428c6401821441209103090c82a0494062050438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRLR : E19B.Tree :=
  c4cN c4cTRRLRL (c4cU 0x293293b4c2a1b98c0932a8a38b21a190054c3b2299080c0c12a61d914c4806060552d0e68a42030284a96873451201814154bb429a1080c0912a5da14d048060485c032211110c0a4092089038007e0c9) c4cTRRLRR

set_option maxRecDepth 100000 in
private def c4cTRRL : E19B.Tree :=
  c4cN c4cTRRLL (c4cU 0x1342a3a33c1ab0ab89b10aa38a29991005cc3b21a90809d112e61d90d44804e885530eca6842028284a98765341201414154c3b21a908074912a61d90d44803a485c032111410a0a4091062038007e0c9) c4cTRRLR

set_option maxRecDepth 100000 in
private def c4cTRRRLL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0xb92b3a0a1b3aa2311a1b2891a90054c3b091a283b620aa61d8950c41d7103821441209090c82a0490862051038007e04b) c4cZ)
 (c4cU 0xacecacae86e4aec28ae46462828640152f0c846a20ca882a978642351064c40d4c3b2a190828cc42a61d914c84148605821441209090c82a4090851038007e08a) (c4cN c4cZ
 (c4cU 0xc6ac8cac24a8c64ca4a282866401809221141090c82a0492061050438007e00b) c4cZ))
 (c4cU 0x184e19194559e1c5558dd50848cc9026a1d8d1484147209530ec6a8240a29029a87634521050c80d4bc31aa09026620aa5e1950c8412f1038114210c0c82a2094061050838007e0aa) (c4cN (c4cN c4cZ
 (c4cU 0x3322b39a32bb0a2ba1aa0990991004d43b2192883c8a126a1d88d4501f2505809441221111084c82a4092061038007e04b) c4cZ)
 (c4cU 0xc46c0a8ea6ee62aa6e48a6282844c1530eca86420a5844a987654312052c2154c3b2a1908378a12a61d950c481bc505811441221102c82a4092061038007e08a) (c4cN c4cZ
 (c4cU 0xaeccac846e2cae6c846428284a601811409241120c82a0494062050438007e00b) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRRLR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x32c2ab31b9a0b3b21a189093a1284d43b0a29903ca20aa61d8950c41e11038114212090c0c82a2090860451038007e04b) c4cZ)
 (c4cU 0x8cce4aaec824cc2e8a82e2a4686640152ed084a620a0444b986743512042a214d3c3122988280a126e1d8d144810a505c032091410a0a2091064049038007e08a) (c4cN c4cZ
 (c4cU 0x33132b9b22b8a92a1b2a09909a1004d3c3219288408a126a1d8c94501da5058094212051110c0c82a2094061038007e04b) c4cZ))
 (c4cU 0x32a3b131ba0b120b40a9b8a191aa90054c3b1aa1081e110a6e1d90d4480f0485c03241121088a1094062051038007e04a) (c4cN (c4cN c4cZ
 (c4cU 0x9d9d9510591949159144c48cc8026a1d90494c2054058092111210c0c82a4090460851038007e02b) c4cZ)
 (c4cU 0x4ecaa8cec28c2ae2c42a864686401c032211110c0a4092088861050438007e00b) (c4cN c4cZ
 (c4cU 0x6a8c88acca2c86aca2842466401821441209103090c82a0494061052038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRRL : E19B.Tree :=
  c4cN c4cTRRRLL (c4cU 0x3392831ab2a233bb0a3a411a098919284d43b1a29081d68126a1d8d14480eb405530ec864a2029844a987643215014c2154c3b2a18901c5212a61d950c840e2905811221140c82a4061052038007e0c9) c4cTRRRLR

set_option maxRecDepth 100000 in
private def c4cTRRRRL : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x198959d0d95d850d8954c49050c802a5e1914c841da509809405221141090c82a4092061038007e02b) c4cZ)
 (c4cU 0xc0e688eaac4c428ce8ca6a242648601530ec8a2640c5c04a987645123062e014d43b2289902328126a1d91448c1194052031210c0c82a2091061054038007e08a) (c4cN c4cZ
 (c4cU 0x1243b1aa3a89aa2a132a0b18991004d43b21a9083d4a12a61d914c841e85058114412091030a0c82a4092061038007e04b) c4cZ))
 (c4cU 0x7056467563327751357433121544260a98765234104050254c3b2992082b6212a61d950c841531038112210c0c82a0492061050438007e06a) (c4cN (c4cN c4cZ
 (c4cU 0xd899951585158d895485050cc802a5e18950c41f94098112031410a0c82a0492061050438007e02b) c4cZ)
 (c4cU 0x2c8f0e8ac2a6eca8ae846a642c68401530eca68420e2884a98765341206f440d4c3b21928824e112a61d95084c147085821441210c82a4091062050438007e08a) (c4cN c4cZ
 (c4cU 0x46c8ca6242c82ca2ca8a4686401c03209141090a2091088864052048438007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRRRR : E19B.Tree :=
 (c4cN (c4cN (c4cN c4cZ
 (c4cU 0x31b932933bb0a1bb22a090a1992854bc32092983e620aa61d9490c41f11038114212090c0c82a4090860451038007e04b) c4cZ)
 (c4cU 0x6204635647514457357253141223609a7861354206c50154c3b2a190834d482a61d950c8419ea05809221141090c8292060851038007e06a) (c4cN c4cZ
 (c4cU 0x31bb32a13ba093a9a120a8a9993054c3b2921883d6112a61d94d0481e3085811441221102c82a4092061050838007e04b) c4cZ))
 (c4cU 0x6465468357136156774151532423200b98764351203f9415cbb4121a88248912e619d14c840ec485c032211090c0a4092089061038007e06a) (c4cN (c4cN c4cZ
 (c4cU 0x3313ab1a2b3298ab122a09189a10054c3b2921883f8a12a61d94d0841fe505809441221103090c82a4092061038007e04b) c4cZ)
 (c4cU 0x2a8ae842a8624c68a6c8424c6a01809221141090c82a4090460452038007e00b) (c4cN c4cZ
 (c4cU 0x6a8ca8ecc82a68cc82a424664018114412091030a0c82a4090862051038007e00c) c4cZ)))

set_option maxRecDepth 100000 in
private def c4cTRRRR : E19B.Tree :=
  c4cN c4cTRRRRL (c4cU 0x5636276754615615771241243453200b987642351044a4254c3b1a29081ed20a69da0d1484114485c03241121088a108c062051038007e06a) c4cTRRRRR

set_option maxRecDepth 100000 in
private def c4cTRRR : E19B.Tree :=
  c4cN c4cTRRRL (c4cU 0x3aaba332429bb0a8aa43409b8a19191005cc339a29080f9112e619cd144807c885530ec6a842035284a98763541201a94154c3b1a29080b4912a61d8d144805a485c032111410a0a2091064038007e0c9) c4cTRRRR

set_option maxRecDepth 100000 in
private def c4cTRR : E19B.Tree :=
  c4cN c4cTRRL (c4cU 0x56437846572674575124375121233400a98764532102160454c3b22918810b0126a1d914c8403f411350ec8a46201fa049a87645312027c444d43b22899013e212a5e191484c09d1032410a0c82a0494062050438007e0e9) c4cTRRR

set_option maxRecDepth 100000 in
private def c4cTR : E19B.Tree :=
  c4cN c4cTRL (c4cU 0x3412ab39aba330ab8930b9a40a19219004d43b21a90807a1126a1d90d44803d085750ec8a642021444ba87645312010a2155c3b1aa1080dca12ae1d8d504806e505c03211140a4092062049038007e0c9) c4cTRR

set_option maxRecDepth 100000 in
private def c4cT : E19B.Tree :=
  c4cN c4cTL (c4cU 0xca830ecaa4c2e6ae24cc68a64248860152f0c8a624033a08a978645132019d0254c3b1aa1080ca422a61d8d4904065209530ec8a642031901a97863542101644454bc31a92080b2212a5e1914c840571038410a0c82a0492064050438007e109) c4cTR

set_option maxRecDepth 100000 in
private def c4cpre0 : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205031107473921),(580,3,205031107473441),(584,3,205031107461921),(592,3,205031107216161),(608,3,205031102300961),(642,3,205030604157441),(644,3,205030604156961),(648,3,205030604145441),(656,3,205030603899681),(672,3,205030598984481),(770,3,205018524561921),(772,3,205018524561441),(776,3,205018524549921),(784,3,205018524304161),(800,3,205018519388961),(1090,3,201938731020801),(1092,3,201938731020321),(1096,3,201938731008801),(1104,3,201938730763041),(1120,3,201938725847841),(1154,3,201938227704321),(1156,3,201938227703841),(1160,3,201938227692321),(1168,3,201938227446561),(1184,3,201938222531361),(1282,3,201926148108801),(1284,3,201926148108321),(1288,3,201926148096801),(1296,3,201926147851041),(1312,3,201926142935841),(1537,4,201668450071056),(1538,5,201668450071041),(1540,5,201668450070561),(1544,5,201668450059041),(1552,5,201668449813281),(1568,5,201668444898081),(2114,3,135968033354241),(2116,3,135968033353761),(2120,3,135968033342241),(2128,3,135968033096481),(2144,3,135968028181281),(2178,3,135967530037761),(2180,3,135967530037281),(2184,3,135967530025761),(2192,3,135967529780001),(2208,3,135967524864801),(2306,3,135955450442241),(2308,3,135955450441761),(2312,3,135955450430241),(2320,3,135955450184481),(2336,3,135955445269281),(2561,4,135697752404496),(2562,5,135697752404481),(2564,5,135697752404001),(2568,5,135697752392481),(2576,5,135697752146721),(2592,5,135697747231521),(3073,4,130543791649296),(3074,5,130543791649281),(3076,5,130543791648801),(3080,5,130543791637281),(3088,5,130543791391521),(3104,5,130543786476321)]⟩,
   ⟨[63,960],[],[(1089,6,201938731020816),(1090,6,201938731020801),(1092,6,201938731020321),(1096,6,201938731008801),(1104,6,201938730763041),(1120,6,201938725847841),(1153,6,201938227704336),(1154,6,201938227704321),(1156,6,201938227703841),(1160,6,201938227692321),(1168,6,201938227446561),(1184,6,201938222531361),(1281,6,201926148108816),(1282,6,201926148108801),(1284,6,201926148108321),(1288,6,201926148096801),(1296,6,201926147851041),(1312,6,201926142935841),(1537,6,201668450071056),(1538,6,201668450071041),(1540,6,201668450070561),(1544,6,201668450059041),(1552,6,201668449813281),(1568,6,201668444898081),(2113,6,135968033354256),(2114,6,135968033354241),(2116,6,135968033353761),(2120,6,135968033342241),(2128,6,135968033096481),(2144,6,135968028181281),(2177,6,135967530037776),(2178,6,135967530037761),(2180,6,135967530037281),(2184,6,135967530025761),(2192,6,135967529780001),(2208,6,135967524864801),(2305,6,135955450442256),(2306,6,135955450442241),(2308,6,135955450441761),(2312,6,135955450430241),(2320,6,135955450184481),(2336,6,135955445269281),(2561,6,135697752404496),(2562,6,135697752404481),(2564,6,135697752404001),(2568,6,135697752392481),(2576,6,135697752146721),(2592,6,135697747231521),(3073,7,130543791649296),(3074,7,130543791649281),(3076,7,130543791648801),(3080,7,130543791637281),(3088,7,130543791391521),(3104,7,130543786476321)]⟩,
   ⟨[63,193,834],[],[(1281,8,135693724754181),(1537,8,135886998282501),(2305,8,201664422420741),(2561,8,201857695949061),(3073,9,186327362642181)]⟩,
   ⟨[63,193,1793],[],[]⟩,
   ⟨[63,193,1794],[],[(2305,9,201660144230661),(2561,9,201788993249541),(3073,9,202819785400581)]⟩,
   ⟨[63,193,1856],[],[(2305,10,201664422420741),(2561,10,201857695949061),(3073,10,203919280251141)]⟩,
   ⟨[63,193,3840],[],[]⟩,
   ⟨[63,833,1312,2592],[],[(194,11,205163982954816),(196,11,205163982955536),(200,11,205163982963216),(208,11,205163983024656),(386,12,151164164448576),(388,12,151164164449296),(392,12,151164164456976),(400,12,151164164518416),(642,12,167914536902976),(644,12,167914536903696),(648,12,167914536911376),(656,12,167914536972816),(1090,13,153353591136576),(1092,13,153353591137296),(1096,13,153353591144976),(1104,13,153353591206416),(1153,14,153354597769476),(1154,15,153354597769536),(1156,15,153354597770256),(1160,15,153354597777936),(1168,15,153354597839376),(1538,16,171147841970496),(1540,16,171147841971216),(1544,16,171147841978896),(1552,16,171147842040336),(2114,13,202960463405376),(2116,13,202960463406096),(2120,13,202960463413776),(2128,13,202960463475216),(2177,14,202961470038276),(2178,15,202961470038336),(2180,15,202961470039056),(2184,15,202961470046736),(2192,15,202961470108176),(2306,16,204004341784896),(2308,16,204004341785616),(2312,16,204004341793296),(2320,16,204004341854736),(3073,17,205163982954756),(3074,18,205163982954816),(3076,18,205163982955536),(3080,18,205163982963216),(3088,18,205163983024656)]⟩,
   ⟨[63,449,1568,2336],[],[(578,19,152520350703936),(580,19,152520350704656),(584,19,152520350712336),(592,19,152520350773776),(642,19,152521105678656),(644,19,152521105679376),(648,19,152521105687056),(656,19,152521105748496),(770,20,151433942081856),(772,20,151433942082576),(776,20,151433942090256),(784,20,151433942151696),(1090,19,153551142854976),(1092,19,153551142855696),(1096,19,153551142863376),(1104,19,153551142924816),(1154,19,153551897829696),(1156,19,153551897830416),(1160,19,153551897838096),(1168,19,153551897899536),(1282,20,153495526383936),(1284,20,153495526384656),(1288,20,153495526392336),(1296,20,153495526453776),(2114,21,202831614386496),(2116,21,202831614387216),(2120,21,202831614394896),(2128,21,202831614456336),(2178,21,202832621019456),(2180,21,202832621020176),(2184,21,202832621027856),(2192,21,202832621089296),(2561,22,186609724236036),(2562,23,186609724236096),(2564,23,186609724236816),(2568,23,186609724244496),(2576,23,186609724305936),(3073,22,188671308538116),(3074,23,188671308538176),(3076,23,188671308538896),(3080,23,188671308546576),(3088,23,188671308608016)]⟩,
   ⟨[63,960,1312,2592],[],[(1089,24,153353591136516),(1090,24,153353591136576),(1092,24,153353591137296),(1096,24,153353591144976),(1104,24,153353591206416),(1153,24,153354597769476),(1154,24,153354597769536),(1156,24,153354597770256),(1160,24,153354597777936),(1168,24,153354597839376),(1537,25,171147841970436),(1538,25,171147841970496),(1540,25,171147841971216),(1544,25,171147841978896),(1552,25,171147842040336),(2113,24,202960463405316),(2114,24,202960463405376),(2116,24,202960463406096),(2120,24,202960463413776),(2128,24,202960463475216),(2177,24,202961470038276),(2178,24,202961470038336),(2180,24,202961470039056),(2184,24,202961470046736),(2192,24,202961470108176),(2305,25,204004341784836),(2306,25,204004341784896),(2308,25,204004341785616),(2312,25,204004341793296),(2320,25,204004341854736),(3073,26,205163982954756),(3074,26,205163982954816),(3076,26,205163982955536),(3080,26,205163982963216),(3088,26,205163983024656)]⟩,
   ⟨[63,208,833,1312,2592],[],[(1552,27,171147842040336),(2320,27,204004341854736),(3088,28,205163983024656)]⟩,
   ⟨[63,416,2241,2592,3088],[],[(336,29,186416199119376),(592,27,186605193474576),(656,30,202961469125136),(784,31,185385658626576)]⟩,
   ⟨[63,416,1665,2592,3088],[],[(208,29,201660145349136),(336,32,201805100495376),(592,27,203029165191696),(784,33,202973548720656)]⟩,
   ⟨[63,416,720,2592,3088],[],[]⟩,
   ⟨[63,416,705,2592,3088],[],[(336,32,186279297036816),(784,34,202973548720656)]⟩,
   ⟨[63,1345,1568,2336,3088],[],[(208,27,205163983024656),(400,30,169855324336656),(592,33,186605193474576),(656,34,186605696791056),(784,35,203037973230096)]⟩,
   ⟨[63,848,1312,2592,3088],[],[]⟩,
   ⟨[63,833,1312,2592,3088],[],[(208,28,205163983024656),(400,31,203935890813456),(656,31,171143815508496)]⟩,
   ⟨[63,416,705,2576,3104],[],[(336,32,186279044395536),(1104,28,188598075077136),(1168,31,203927836766736),(1296,36,204004340871696)]⟩,
   ⟨[63,1217,1312,2592,3088],[],[(336,34,204004090196496),(400,34,204004341854736),(592,31,170116797248016),(656,31,170117048906256),(784,37,167926616568336)]⟩,
   ⟨[63,416,1601,2592,3088],[],[(208,32,202832620106256),(336,32,202836646638096),(656,34,184274335838736),(784,34,184286415434256)]⟩,
   ⟨[63,464,1312,2592,3088],[],[]⟩,
   ⟨[63,449,1312,2592,3088],[],[(592,36,170112519057936),(656,36,170113022374416),(784,37,205163983024656)]⟩,
   ⟨[63,416,1728,2592,3088],[],[(336,38,204004089213456),(784,39,202973548720656)]⟩,
   ⟨[63,1472,1568,2336,3088],[],[(592,39,186605193474576),(656,39,186605696791056),(784,40,203037973230096)]⟩,
   ⟨[63,960,1312,2592,3088],[],[]⟩,
   ⟨[63,208,1345,1568,2336,3088],[],[(386,41,205027079954736),(388,41,205027079955216),(392,41,205027079959056),(578,42,205155426640176),(580,42,205155426640656),(584,42,205155426644496),(641,43,205087226274051),(642,44,205087226274096),(644,44,205087226274576),(648,44,205087226278416),(770,45,205163982037296),(772,45,205163982037776),(776,45,205163982041616),(1154,46,188465703821616),(1156,46,188465703822096),(1160,46,188465703825936),(2114,47,205086723940656),(2116,47,205086723941136),(2120,47,205086723944976),(2177,48,203987983081731),(2178,49,203987983081776),(2180,49,203987983082256),(2184,49,203987983086096),(2561,50,204124886147331),(2562,51,204124886147376),(2564,51,204124886147856),(2568,51,204124886151696)]⟩,
   ⟨[63,208,833,1312,2592,3088],[],[(386,52,188534406521136),(388,52,188534406521616),(392,52,188534406525456),(642,52,205091505447216),(644,52,205091505447696),(648,52,205091505451536),(1090,53,188525598482736),(1092,53,188525598483216),(1096,53,188525598487056),(1153,54,188594552840451),(1154,55,188594552840496),(1156,55,188594552840976),(1160,55,188594552844816),(1538,56,188663003881776),(1540,56,188663003882256),(1544,56,188663003886096),(2114,53,204953848389936),(2116,53,204953848390416),(2120,53,204953848394256),(2177,54,204958378238211),(2178,55,204958378238256),(2180,55,204958378238736),(2184,55,204958378242576),(2306,56,204962404770096),(2308,56,204962404770576),(2312,56,204962404774416)]⟩,
   ⟨[63,1217,1312,1552,2144,2192],[],[(322,57,205030603170096),(324,57,205030603170576),(328,57,205030603174416),(386,58,205031107469616),(388,58,205031107470096),(392,58,205031107473936),(578,58,205159452188976),(580,58,205159452189456),(584,58,205159452193296),(642,57,205159956488496),(644,57,205159956488976),(648,57,205159956492816),(769,59,205163983020291),(770,60,205163983020336),(772,60,205163983020816),(776,60,205163983024656),(2305,61,205099557527811),(2306,62,205099557527856),(2308,62,205099557528336),(2312,62,205099557532176),(2561,61,205163731362051),(2562,62,205163731362096),(2564,62,205163731362576),(2568,62,205163731366416),(3074,63,205163983020336),(3076,63,205163983020816),(3080,63,205163983024656)]⟩,
   ⟨[63,1168,1568,2336,2576,3137],[],[(194,64,204129164337456),(196,64,204129164337936),(200,64,204129164341776),(322,64,171147841052976),(324,64,171147841053456),(328,64,171147841057296),(385,65,186609724301571),(386,66,186609724301616),(388,66,186609724302096),(392,66,186609724305936),(578,67,186609724301616),(580,67,186609724302096),(584,67,186609724305936),(641,68,151421861568771),(642,69,151421861568816),(644,69,151421861569296),(648,69,151421861573136),(769,68,167926616563971),(770,69,167926616564016),(772,69,167926616564496),(776,69,167926616568336),(1282,70,188671307620656),(1284,70,188671307621136),(1288,70,188671307624976),(2178,70,205159956488496),(2180,70,205159956488976),(2184,70,205159956492816)]⟩,
   ⟨[63,1217,1296,1568,2208,2576],[],[(322,71,204133190869296),(324,71,204133190869776),(328,71,204133190873616),(386,72,204133190869296),(388,72,204133190869776),(392,72,204133190873616),(578,73,186609724301616),(580,73,186609724302096),(584,73,186609724305936),(642,74,185506454577456),(644,74,185506454577936),(648,74,185506454581776),(769,75,167926615580931),(770,76,167926615580976),(772,76,167926615581456),(776,76,167926615585296),(2114,77,205163983020336),(2116,77,205163983020816),(2120,77,205163983024656),(2305,78,205163983020291),(2306,79,205163983020336),(2308,79,205163983020816),(2312,79,205163983024656),(3074,80,205163983020336),(3076,80,205163983020816),(3080,80,205163983024656)]⟩,
   ⟨[63,449,1120,1552,2192,2336],[],[(578,81,205155426640176),(580,81,205155426640656),(584,81,205155426644496),(642,82,205159956488496),(644,82,205159956488976),(648,82,205159956492816),(770,83,205163983020336),(772,83,205163983020816),(776,83,205163983024656),(1154,84,188534406521136),(1156,84,188534406521616),(1160,84,188534406525456),(1282,85,188538433052976),(1284,85,188538433053456),(1288,85,188538433057296),(2114,86,205086722957616),(2116,86,205086722958096),(2120,86,205086722961936),(2561,87,205159453171971),(2562,88,205159453172016),(2564,88,205159453172496),(2568,88,205159453176336),(3073,89,205159956488451),(3074,90,205159956488496),(3076,90,205159956488976),(3080,90,205159956492816)]⟩,
   ⟨[63,897,1168,1568,2336,2576],[],[(194,91,204129164337456),(196,91,204129164337936),(200,91,204129164341776),(322,91,171147841052976),(324,91,171147841053456),(328,91,171147841057296),(578,92,186609724301616),(580,92,186609724302096),(584,92,186609724305936),(1089,93,188671056945411),(1090,94,188671056945456),(1092,94,188671056945936),(1096,94,188671056949776),(1282,95,188671307620656),(1284,95,188671307621136),(1288,95,188671307624976),(2113,93,205155677315331),(2114,94,205155677315376),(2116,94,205155677315856),(2120,94,205155677319696),(2178,95,205159956488496),(2180,95,205159956488976),(2184,95,205159956492816),(3073,96,205163983020291),(3074,97,205163983020336),(3076,97,205163983020816),(3080,97,205163983024656)]⟩,
   ⟨[63,705,1168,1568,2336,2576],[],[(322,98,171147841052976),(324,98,171147841053456),(328,98,171147841057296),(386,99,188671307620656),(388,99,188671307621136),(392,99,188671307624976),(770,100,186609724301616),(772,100,186609724302096),(776,100,186609724305936),(1090,101,188671307620656),(1092,101,188671307621136),(1096,101,188671307624976),(1281,102,188606884094211),(1282,103,188606884094256),(1284,103,188606884094736),(1288,103,188606884098576),(2114,104,205159955505456),(2116,104,205159955505936),(2120,104,205159955509776),(2178,105,205159956488496),(2180,105,205159956488976),(2184,105,205159956492816),(3073,106,205163983020291),(3074,107,205163983020336),(3076,107,205163983020816),(3080,107,205163983024656)]⟩,
   ⟨[63,833,1296,1568,2336,2576],[],[(194,108,205163983020336),(196,108,205163983020816),(200,108,205163983024656),(386,109,167862192054576),(388,109,167862192055056),(392,109,167862192058896),(642,109,151433942147376),(644,109,151433942147856),(648,109,151433942151696),(1090,110,188671056945456),(1092,110,188671056945936),(1096,110,188671056949776),(1153,111,188671308603651),(1154,112,188671308603696),(1156,112,188671308604176),(1160,112,188671308608016),(2114,110,205099306852656),(2116,110,205099306853136),(2120,110,205099306856976),(2177,111,205099558510851),(2178,112,205099558510896),(2180,112,205099558511376),(2184,112,205099558515216),(3073,113,205163983020291),(3074,114,205163983020336),(3076,114,205163983020816),(3080,114,205163983024656)]⟩,
   ⟨[63,449,1168,1568,2336,2576],[],[(578,115,186609724301616),(580,115,186609724302096),(584,115,186609724305936),(642,116,170113022370096),(644,116,170113022370576),(648,116,170113022374416),(770,116,186609724301616),(772,116,186609724302096),(776,116,186609724305936),(1090,117,188671307620656),(1092,117,188671307621136),(1096,117,188671307624976),(1282,118,188671307620656),(1284,118,188671307621136),(1288,118,188671307624976),(2114,117,205159956488496),(2116,117,205159956488976),(2120,117,205159956492816),(2178,118,205159956488496),(2180,118,205159956488976),(2184,118,205159956492816),(3073,119,205163983020291),(3074,120,205163983020336),(3076,120,205163983020816),(3080,120,205163983024656)]⟩,
   ⟨[63,449,784,1312,2592,3088],[],[(578,121,170116797243696),(580,121,170116797244176),(584,121,170116797248016),(642,121,170117048901936),(644,121,170117048902416),(648,121,170117048906256),(1090,121,171147590377776),(1092,121,171147590378256),(1096,121,171147590382096),(1154,121,171147842036016),(1156,121,171147842036496),(1160,121,171147842040336),(1537,122,170117049884931),(1538,123,170117049884976),(1540,123,170117049885456),(1544,123,170117049889296),(2114,124,202973298041136),(2116,124,202973298041616),(2120,124,202973298045456),(2178,124,202973549699376),(2180,124,202973549699856),(2184,124,202973549703696),(2306,125,202973549699376),(2308,125,202973549699856),(2312,125,202973549703696)]⟩,
   ⟨[63,960,1104,1184,2320,2592],[],[(1281,126,188606884094211),(1282,126,188606884094256),(1284,126,188606884094736),(1288,126,188606884098576),(1537,126,188671055962371),(1538,126,188671055962416),(1540,126,188671055962896),(1544,126,188671055966736),(2113,126,205018272899331),(2114,126,205018272899376),(2116,126,205018272899856),(2120,126,205018272903696),(2177,126,204954099065091),(2178,126,204954099065136),(2180,126,204954099065616),(2184,126,204954099069456),(3073,127,205163983020291),(3074,127,205163983020336),(3076,127,205163983020816),(3080,127,205163983024656)]⟩,
   ⟨[63,960,1168,1568,2336,2576],[],[(1089,128,188671307620611),(1090,128,188671307620656),(1092,128,188671307621136),(1096,128,188671307624976),(1281,129,188671307620611),(1282,129,188671307620656),(1284,129,188671307621136),(1288,129,188671307624976),(2113,128,205159956488451),(2114,128,205159956488496),(2116,128,205159956488976),(2120,128,205159956492816),(2177,129,205159956488451),(2178,129,205159956488496),(2180,129,205159956488976),(2184,129,205159956492816),(3073,130,205163983020291),(3074,130,205163983020336),(3076,130,205163983020816),(3080,130,205163983024656)]⟩]

set_option maxRecDepth 100000 in
private def c4cpre1 : List E19Cert.Row :=
  [⟨[63,960,1296,1568,2336,2576],[],[(1089,131,188671056945411),(1090,131,188671056945456),(1092,131,188671056945936),(1096,131,188671056949776),(1153,131,188671308603651),(1154,131,188671308603696),(1156,131,188671308604176),(1160,131,188671308608016),(2113,131,205099306852611),(2114,131,205099306852656),(2116,131,205099306853136),(2120,131,205099306856976),(2177,131,205099558510851),(2178,131,205099558510896),(2180,131,205099558511376),(2184,131,205099558515216),(3073,132,205163983020291),(3074,132,205163983020336),(3076,132,205163983020816),(3080,132,205163983024656)]⟩,
   ⟨[63,608,776,1168,1345,2320,3104],[],[(200,133,185365273326096),(2120,134,201938226598416),(2184,135,201938729914896)]⟩,
   ⟨[63,400,776,1345,1568,2144,3088],[],[(200,133,166819318223376),(1160,136,135903606755856),(2184,137,201938730959376)]⟩,
   ⟨[63,672,776,1224,1296,2128,3104],[],[]⟩,
   ⟨[63,672,776,1217,1296,2128,3104],[],[(2184,138,201938730959376)]⟩,
   ⟨[63,224,776,1345,1552,2320,3104],[],[(1160,136,171018990993936),(2120,134,204132937187856),(2184,139,204133188846096)]⟩,
   ⟨[63,656,1312,2144,2433,2568,3088],[],[(200,136,201788992279056),(328,136,203935387435536),(1096,140,205155425538576),(1160,141,188663002780176)]⟩,
   ⟨[63,656,1312,1601,2144,2568,3088],[],[(200,134,201788992279056),(328,134,203935387435536),(392,138,201801826910736),(1160,141,205091504345616)]⟩,
   ⟨[63,712,784,1184,2128,2592,3080],[],[]⟩,
   ⟨[63,705,784,1184,2128,2592,3080],[],[(328,139,201873801167376),(392,137,202836645593616)]⟩,
   ⟨[63,400,712,1568,2144,2576,3080],[],[]⟩,
   ⟨[63,400,705,1568,2144,2576,3080],[],[(328,135,202835890557456),(776,140,185514506539536)]⟩,
   ⟨[63,449,592,776,1184,2336,3088],[],[(1096,142,153559697277456),(2120,139,201938225615376),(2184,143,201938728931856)]⟩,
   ⟨[63,705,784,1184,2144,2568,3088],[],[(328,139,201805098406416),(392,142,202836645593616),(1096,144,205159452070416),(1288,145,188606882992656)]⟩,
   ⟨[63,456,656,1312,2144,2568,3088],[],[]⟩,
   ⟨[63,449,656,1312,2144,2568,3088],[],[(1096,146,205155425538576),(1160,145,205155677196816)]⟩,
   ⟨[63,400,705,1568,2144,2568,3088],[],[(328,143,201805098406416),(1096,147,205090749370896),(1160,144,188598829928976),(1288,146,188606882992656)]⟩,
   ⟨[63,776,1184,1345,1552,2144,2320],[],[(200,133,200835207610896),(2184,142,204129162252816),(3080,141,205163982041616)]⟩,
   ⟨[63,776,1168,1345,1568,2144,2320],[],[(200,148,184265778475536),(2184,149,204129164280336),(3080,150,205163982041616)]⟩,
   ⟨[63,776,1224,1312,1552,2144,2192],[],[]⟩,
   ⟨[63,776,1217,1312,1552,2144,2192],[],[(3080,151,188671308608016)]⟩,
   ⟨[63,1224,1312,1552,2128,2208,2568],[],[]⟩,
   ⟨[63,1217,1312,1552,2128,2208,2568],[],[(328,149,204004090135056),(392,142,204004340748816)]⟩,
   ⟨[63,1217,1312,1552,2144,2192,3080],[],[(328,141,205030604157456),(392,150,205031106490896),(584,150,205159453176336),(648,141,205159955509776),(776,151,188671308608016)]⟩,
   ⟨[63,328,784,1568,2208,2625,3088],[],[(648,136,185506454581776),(1160,143,153495524426256)]⟩,
   ⟨[63,392,656,1312,1608,2592,3088],[],[]⟩,
   ⟨[63,392,656,1312,1601,2592,3088],[],[(2120,152,202836647621136)]⟩,
   ⟨[63,656,1312,1601,2120,2592,3088],[],[(392,152,202836647621136),(776,150,203037972185616),(1160,150,205091505390096)]⟩,
   ⟨[63,400,840,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,400,833,1568,2336,2576,3080],[],[(200,143,201801826910736),(648,153,204129164280336)]⟩,
   ⟨[63,1296,1568,2208,2312,2576,3137],[],[(200,136,205099557532176),(584,150,185514507584016),(648,153,184411237859856),(1160,154,205091504345616)]⟩,
   ⟨[63,328,705,784,1568,2208,3088],[],[(1160,135,153495524426256),(2568,140,185514255004176)]⟩,
   ⟨[63,392,705,784,1568,2208,3088],[],[(1096,149,153358622282256),(2120,137,202973547614736),(2568,153,204133190873616)]⟩,
   ⟨[63,705,784,1184,2120,2592,3088],[],[(392,149,202836645532176),(1288,155,188606882992656),(1544,156,205163730260496)]⟩,
   ⟨[63,400,833,1568,2336,2568,3088],[],[(200,135,202832619061776),(1096,144,205099558453776),(1160,157,188667280970256),(1288,158,188606884037136)]⟩,
   ⟨[63,456,656,1312,2320,2592,3080],[],[]⟩,
   ⟨[63,449,656,1312,2320,2592,3080],[],[(584,159,204132937126416),(776,160,202973548597776)]⟩,
   ⟨[63,1217,1296,1568,2120,2208,2576],[],[(392,137,204004339765776),(648,144,186605697712656),(776,159,185514254881296)]⟩,
   ⟨[63,1224,1296,1568,2208,2312,2576],[],[]⟩,
   ⟨[63,1217,1296,1568,2208,2312,2576],[],[(584,155,203037973107216),(648,157,201934703383056)]⟩]

set_option maxRecDepth 100000 in
private def c4cpre2 : List E19Cert.Row :=
  [⟨[63,1217,1296,1568,2208,2576,3080],[],[(328,140,188606631457296),(392,153,205163983024656),(584,156,186609471541776),(648,158,204129164280336),(776,160,170117047800336)]⟩,
   ⟨[63,449,776,1312,1552,2144,2192],[],[(1096,143,188533651550736),(1160,135,188598830051856),(3080,159,188671307624976)]⟩,
   ⟨[63,449,776,1120,1552,2208,2320],[],[(1160,137,188606884098576),(2120,138,204132937126416),(3080,145,188671055966736)]⟩,
   ⟨[63,449,776,1120,1552,2192,2336],[],[(1160,149,188606884098576),(2120,152,205159453114896),(3080,155,188671055966736)]⟩,
   ⟨[63,833,1312,1552,2144,2192,2568],[],[(200,135,205155677319696),(392,149,205031107473936),(1096,161,205086722961936),(1160,162,205091505451536)]⟩,
   ⟨[63,833,1296,1568,2144,2192,2568],[],[(200,143,205155426644496),(392,137,205031107473936),(1096,163,205086722961936),(1160,164,205087226278416)]⟩,
   ⟨[63,705,1312,1552,2128,2208,2568],[],[(328,152,203935385408016),(392,138,203935889707536),(1096,163,188666778759696),(1160,161,188667282076176)]⟩,
   ⟨[63,456,1312,1552,2128,2208,2568],[],[]⟩,
   ⟨[63,449,1312,1552,2128,2208,2568],[],[(1096,162,205159453114896),(1160,164,188667281093136)]⟩,
   ⟨[63,456,1120,1552,2208,2320,3080],[],[]⟩,
   ⟨[63,449,1120,1552,2208,2320,3080],[],[(584,159,188666777776656),(648,155,188663002903056),(776,145,188671055966736)]⟩,
   ⟨[63,328,784,1409,1568,2208,3088],[],[(648,134,185506454581776),(2568,144,185514255004176)]⟩,
   ⟨[63,656,1312,2120,2433,2592,3088],[],[(776,150,186609470558736),(1160,150,188663002780176),(1544,156,171143312192016)]⟩,
   ⟨[63,840,1312,1552,2128,2184,2592],[],[]⟩,
   ⟨[63,833,1312,1552,2128,2184,2592],[],[(1096,161,205155425538576)]⟩,
   ⟨[63,897,1296,1568,2208,2312,2576],[],[(200,134,205099557532176),(584,150,204132938109456),(1096,161,188671055843856),(1160,165,205091504345616)]⟩,
   ⟨[63,904,1168,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,897,1168,1568,2336,2576,3080],[],[(200,144,188594551861776),(328,144,205099306856976),(584,156,205159453176336)]⟩,
   ⟨[63,328,784,1217,1568,2208,3088],[],[(648,139,185506454581776),(2568,146,185514255004176)]⟩,
   ⟨[63,392,705,1296,1568,2208,2576],[],[(1096,142,188534405542416),(2120,138,205099558515216),(3080,157,188671307624976)]⟩,
   ⟨[63,656,1312,2241,2312,2592,3088],[],[(584,151,203037720527376),(1096,140,205163982963216),(1160,153,188606882992656),(1544,160,188671308546576)]⟩,
   ⟨[63,705,1296,1568,2120,2208,2576],[],[(392,138,205099558515216),(776,151,185514255925776),(1160,161,188598829007376)]⟩,
   ⟨[63,456,1296,1568,2192,2336,2568],[],[]⟩,
   ⟨[63,449,1296,1568,2192,2336,2568],[],[(1096,164,205163980935696),(1160,166,205159955386896)]⟩,
   ⟨[63,833,1312,1552,2120,2192,2592],[],[(392,142,205031106490896),(648,140,186605695746576),(1160,164,188598829928976)]⟩,
   ⟨[63,833,1296,1568,2208,2312,2576],[],[(200,139,205099557532176),(648,153,203029920043536),(1096,161,205099558453776),(1160,166,205091505390096)]⟩,
   ⟨[63,712,1168,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,705,1168,1568,2336,2576,3080],[],[(328,146,205099306856976),(392,157,205163983024656),(776,160,204133190812176)]⟩,
   ⟨[63,200,833,1296,1568,2336,2576],[],[(3080,147,205163983024656)]⟩,
   ⟨[63,1312,1552,2184,2320,2592,3137],[],[(328,141,185385658565136),(584,141,185514505617936),(776,158,167862192058896)]⟩,
   ⟨[63,897,1312,1552,2184,2320,2592],[],[(328,141,204004090135056),(584,141,204132937187856),(1096,163,188606631334416)]⟩,
   ⟨[63,840,1312,1552,2184,2320,2592],[],[]⟩,
   ⟨[63,833,1312,1552,2184,2320,2592],[],[(1096,163,205163981918736)]⟩,
   ⟨[63,840,1296,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,833,1296,1568,2336,2576,3080],[],[(200,147,205163983024656),(392,158,188606884098576),(648,158,205163983024656)]⟩,
   ⟨[63,449,656,1312,2120,2592,3088],[],[(776,155,204132937187856),(1160,155,205155678241296),(1544,167,205159452070416)]⟩,
   ⟨[63,449,656,1312,2312,2592,3088],[],[(584,159,204133188846096),(1096,146,205163982963216),(1160,157,205099558453776),(1544,168,188671308546576)]⟩,
   ⟨[63,449,1296,1568,2120,2208,2576],[],[(648,146,186605697712656),(776,159,186609724244496),(1160,164,205155676275216)]⟩,
   ⟨[63,449,1296,1568,2208,2312,2576],[],[(584,155,186609472586256),(648,157,185506454520336),(1096,164,188671056888336),(1160,166,205163982041616)]⟩,
   ⟨[63,456,1168,1568,2336,2576,3080],[],[]⟩]

set_option maxRecDepth 100000 in
private def c4cpre3 : List E19Cert.Row :=
  [⟨[63,449,1168,1568,2336,2576,3080],[],[(584,167,186605193351696),(648,168,171143813480976),(776,168,204133190812176)]⟩,
   ⟨[63,449,1296,1568,2184,2336,2576],[],[(584,145,186609472586256),(776,160,167926616568336),(1096,162,205163729277456)]⟩,
   ⟨[63,456,1312,1552,2320,2592,3080],[],[]⟩,
   ⟨[63,449,1312,1552,2320,2592,3080],[],[(584,168,188671056949776),(648,168,188671308608016),(776,169,170117049889296)]⟩,
   ⟨[63,1217,1312,1552,2184,2320,2592],[],[(328,145,202973549642256),(584,145,203037972185616),(776,168,167862192058896)]⟩,
   ⟨[63,1217,1312,1552,2320,2592,3080],[],[(328,160,205099306856976),(392,160,205099558515216),(584,160,205163730383376),(648,160,205163982041616),(776,169,202973549703696)]⟩,
   ⟨[63,960,1312,1552,2128,2208,2568],[],[(1096,170,205086723883536),(1160,171,205159955509776)]⟩,
   ⟨[63,960,1104,1184,2320,2592,3080],[],[]⟩,
   ⟨[63,960,1296,1568,2120,2208,2576],[],[(1160,171,205091503362576)]⟩,
   ⟨[63,960,1296,1568,2208,2312,2576],[],[(1096,171,205163731304976),(1160,172,205091504345616)]⟩,
   ⟨[63,960,1168,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,960,1312,1552,2184,2320,2592],[],[(1096,170,205163980935696)]⟩,
   ⟨[63,960,1296,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,449,584,656,1120,1296,2184,2336],[],[(3584,4,114875801285136)]⟩,
   ⟨[63,200,897,1296,1568,2192,2336,2568],[],[(3136,2,149235455767056)]⟩,
   ⟨[63,392,705,1104,1568,2192,2336,2568],[],[]⟩,
   ⟨[63,200,1296,1568,2192,2336,2568,3137],[],[(832,0,186335916016416),(896,1,205090750476816)]⟩,
   ⟨[63,705,776,1184,1552,2144,2184,2320],[],[(1344,5,201866253447696)]⟩,
   ⟨[63,449,648,1312,1552,2120,2208,2320],[],[]⟩,
   ⟨[63,200,833,1296,1568,2192,2336,2568],[],[(3136,6,149098549560096)]⟩,
   ⟨[63,648,1104,1312,2241,2320,2592,3080],[],[(832,7,188534405542416)]⟩,
   ⟨[63,776,1168,1345,1568,2128,2336,3080],[],[(704,9,205099557532176),(2688,10,153357869396496)]⟩,
   ⟨[63,705,776,1184,1552,2120,2192,2336],[],[(1344,8,201866253386256)]⟩,
   ⟨[63,392,833,1104,1568,2192,2336,2568],[],[]⟩,
   ⟨[63,648,833,1104,1312,2320,2592,3080],[],[(2240,3,153495524426256)]⟩,
   ⟨[63,449,776,1104,1312,2192,2592,3080],[],[(1664,15,202835892584976)]⟩,
   ⟨[63,449,648,1104,1312,2320,2592,3080],[],[]⟩,
   ⟨[63,200,833,1296,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,449,584,656,1120,1296,2208,2312],[],[(3584,11,148896471134736)]⟩,
   ⟨[63,705,776,1168,1568,2144,2184,2320],[],[(1344,12,201866252464656)]⟩,
   ⟨[63,776,1184,1345,1552,2128,2336,3080],[],[(704,13,205099557532176),(2688,14,153357868413456)]⟩,
   ⟨[63,776,1120,1168,2241,2336,2576,3080],[],[]⟩,
   ⟨[63,449,656,1312,1544,2120,2208,2320],[],[]⟩,
   ⟨[63,392,1217,1296,1568,2208,2576,3080],[],[(832,19,205091505390096),(2368,20,152521105740576)]⟩,
   ⟨[63,1160,1296,1568,2208,2312,2576,3137],[],[(448,24,186609723322896),(704,24,186347997647376),(832,24,186400344588816),(896,26,205090750476816)]⟩,
   ⟨[63,449,776,1120,1296,2192,2592,3080],[],[(1664,16,202835890618896)]⟩,
   ⟨[63,705,776,1104,1568,2208,2576,3080],[],[(1408,17,203029166113296),(2368,17,153551895872016)]⟩,
   ⟨[63,392,705,1168,1568,2336,2576,3080],[],[(1344,22,203029921088016)]⟩,
   ⟨[63,648,833,1296,1568,2336,2576,3080],[],[(1216,25,202973548720656),(2240,25,153495526453776)]⟩,
   ⟨[63,449,776,1104,1184,2320,2592,3080],[],[]⟩]

set_option maxRecDepth 100000 in
private def c4cpre4 : List E19Cert.Row :=
  [⟨[63,648,1217,1296,1568,2336,2576,3080],[],[(832,21,205027079959056)]⟩,
   ⟨[63,833,1104,1312,1544,2208,2312,2576],[],[]⟩,
   ⟨[63,449,1184,1296,1544,2144,2312,2576],[],[]⟩,
   ⟨[63,833,1120,1296,1544,2208,2312,2576],[],[]⟩,
   ⟨[63,449,1120,1296,1544,2192,2312,2592],[],[]⟩,
   ⟨[63,897,1160,1296,1568,2208,2312,2576],[],[(3136,18,149171030274576)]⟩,
   ⟨[63,449,1160,1312,1552,2192,2312,2592],[],[(3136,23,149235455767056)]⟩,
   ⟨[63,449,584,1168,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,449,648,1296,1568,2336,2576,3080],[],[]⟩,
   ⟨[63,449,784,1312,1544,2312,2592,3088],[],[]⟩,
   ⟨[63,960,1120,1288,1552,2208,2320,2568],[],[]⟩,
   ⟨[63,960,1168,1288,1568,2144,2320,2568],[],[]⟩,
   ⟨[63,960,1160,1296,1568,2208,2312,2576],[],[(3136,27,149171030274576)]⟩]

private def c4cpre : List E19Cert.Row :=
  c4cpre0 ++ c4cpre1 ++ c4cpre2 ++ c4cpre3 ++ c4cpre4

set_option maxRecDepth 100000 in
private def c4cstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4cT : c4cT.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
  have hc4cTLLLLL : c4cTLLLLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLLLR : c4cTLLLLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLLL : c4cTLLLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLLLL
    exact E19B.Tree.all_node_of hc4cTLLLLL (by decide +kernel) hc4cTLLLLR
  have hc4cTLLLRL : c4cTLLLRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLLRR : c4cTLLLRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLLR : c4cTLLLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLLLR
    exact E19B.Tree.all_node_of hc4cTLLLRL (by decide +kernel) hc4cTLLLRR
  have hc4cTLLL : c4cTLLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLLL
    exact E19B.Tree.all_node_of hc4cTLLLL (by decide +kernel) hc4cTLLLR
  have hc4cTLLRLL : c4cTLLRLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLRLR : c4cTLLRLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLRL : c4cTLLRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLLRL
    exact E19B.Tree.all_node_of hc4cTLLRLL (by decide +kernel) hc4cTLLRLR
  have hc4cTLLRRL : c4cTLLRRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLRRR : c4cTLLRRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLLRR : c4cTLLRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLLRR
    exact E19B.Tree.all_node_of hc4cTLLRRL (by decide +kernel) hc4cTLLRRR
  have hc4cTLLR : c4cTLLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLLR
    exact E19B.Tree.all_node_of hc4cTLLRL (by decide +kernel) hc4cTLLRR
  have hc4cTLL : c4cTLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLL
    exact E19B.Tree.all_node_of hc4cTLLL (by decide +kernel) hc4cTLLR
  have hc4cTLRLLL : c4cTLRLLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRLLR : c4cTLRLLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRLL : c4cTLRLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLRLL
    exact E19B.Tree.all_node_of hc4cTLRLLL (by decide +kernel) hc4cTLRLLR
  have hc4cTLRLRL : c4cTLRLRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRLRR : c4cTLRLRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRLR : c4cTLRLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLRLR
    exact E19B.Tree.all_node_of hc4cTLRLRL (by decide +kernel) hc4cTLRLRR
  have hc4cTLRL : c4cTLRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLRL
    exact E19B.Tree.all_node_of hc4cTLRLL (by decide +kernel) hc4cTLRLR
  have hc4cTLRRLL : c4cTLRRLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRRLR : c4cTLRRLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRRL : c4cTLRRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLRRL
    exact E19B.Tree.all_node_of hc4cTLRRLL (by decide +kernel) hc4cTLRRLR
  have hc4cTLRRRL : c4cTLRRRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRRRR : c4cTLRRRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTLRRR : c4cTLRRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLRRR
    exact E19B.Tree.all_node_of hc4cTLRRRL (by decide +kernel) hc4cTLRRRR
  have hc4cTLRR : c4cTLRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLRR
    exact E19B.Tree.all_node_of hc4cTLRRL (by decide +kernel) hc4cTLRRR
  have hc4cTLR : c4cTLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTLR
    exact E19B.Tree.all_node_of hc4cTLRL (by decide +kernel) hc4cTLRR
  have hc4cTL : c4cTL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTL
    exact E19B.Tree.all_node_of hc4cTLL (by decide +kernel) hc4cTLR
  have hc4cTRLLLL : c4cTRLLLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLLLR : c4cTRLLLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLLL : c4cTRLLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRLLL
    exact E19B.Tree.all_node_of hc4cTRLLLL (by decide +kernel) hc4cTRLLLR
  have hc4cTRLLRL : c4cTRLLRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLLRR : c4cTRLLRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLLR : c4cTRLLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRLLR
    exact E19B.Tree.all_node_of hc4cTRLLRL (by decide +kernel) hc4cTRLLRR
  have hc4cTRLL : c4cTRLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRLL
    exact E19B.Tree.all_node_of hc4cTRLLL (by decide +kernel) hc4cTRLLR
  have hc4cTRLRLL : c4cTRLRLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLRLR : c4cTRLRLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLRL : c4cTRLRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRLRL
    exact E19B.Tree.all_node_of hc4cTRLRLL (by decide +kernel) hc4cTRLRLR
  have hc4cTRLRRL : c4cTRLRRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLRRR : c4cTRLRRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRLRR : c4cTRLRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRLRR
    exact E19B.Tree.all_node_of hc4cTRLRRL (by decide +kernel) hc4cTRLRRR
  have hc4cTRLR : c4cTRLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRLR
    exact E19B.Tree.all_node_of hc4cTRLRL (by decide +kernel) hc4cTRLRR
  have hc4cTRL : c4cTRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRL
    exact E19B.Tree.all_node_of hc4cTRLL (by decide +kernel) hc4cTRLR
  have hc4cTRRLLL : c4cTRRLLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRLLR : c4cTRRLLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRLL : c4cTRRLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRRLL
    exact E19B.Tree.all_node_of hc4cTRRLLL (by decide +kernel) hc4cTRRLLR
  have hc4cTRRLRL : c4cTRRLRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRLRR : c4cTRRLRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRLR : c4cTRRLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRRLR
    exact E19B.Tree.all_node_of hc4cTRRLRL (by decide +kernel) hc4cTRRLRR
  have hc4cTRRL : c4cTRRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRRL
    exact E19B.Tree.all_node_of hc4cTRRLL (by decide +kernel) hc4cTRRLR
  have hc4cTRRRLL : c4cTRRRLL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRRLR : c4cTRRRLR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRRL : c4cTRRRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRRRL
    exact E19B.Tree.all_node_of hc4cTRRRLL (by decide +kernel) hc4cTRRRLR
  have hc4cTRRRRL : c4cTRRRRL.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRRRR : c4cTRRRRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by decide +kernel
  have hc4cTRRRR : c4cTRRRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRRRR
    exact E19B.Tree.all_node_of hc4cTRRRRL (by decide +kernel) hc4cTRRRRR
  have hc4cTRRR : c4cTRRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRRR
    exact E19B.Tree.all_node_of hc4cTRRRL (by decide +kernel) hc4cTRRRR
  have hc4cTRR : c4cTRR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTRR
    exact E19B.Tree.all_node_of hc4cTRRL (by decide +kernel) hc4cTRRR
  have hc4cTR : c4cTR.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cTR
    exact E19B.Tree.all_node_of hc4cTRL (by decide +kernel) hc4cTRR
  have hc4cT : c4cT.all (E19C.rowD 12 6 4 2 1 4096 2 c4cT) = true := by
    unfold c4cT
    exact E19B.Tree.all_node_of hc4cTL (by decide +kernel) hc4cTR
  exact hc4cT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4cpre : c4cpre.all (E19C.phQ 12 6 4 8 [4,20,21,20,21,20,21,2] c4cpre c4cT) = true := by
  have h0 : c4cpre0.all (E19C.phQ 12 6 4 8 [4,20,21,20,21,20,21,2] c4cpre c4cT) = true := by decide +kernel
  have h1 : c4cpre1.all (E19C.phQ 12 6 4 8 [4,20,21,20,21,20,21,2] c4cpre c4cT) = true := by decide +kernel
  have h2 : c4cpre2.all (E19C.phQ 12 6 4 8 [4,20,21,20,21,20,21,2] c4cpre c4cT) = true := by decide +kernel
  have h3 : c4cpre3.all (E19C.phQ 12 6 4 8 [4,20,21,20,21,20,21,2] c4cpre c4cT) = true := by decide +kernel
  have h4 : c4cpre4.all (E19C.phQ 12 6 4 8 [4,20,21,20,21,20,21,2] c4cpre c4cT) = true := by decide +kernel
  have e : c4cpre = c4cpre0 ++ c4cpre1 ++ c4cpre2 ++ c4cpre3 ++ c4cpre4 := rfl
  refine (congrArg (fun l => List.all l (E19C.phQ 12 6 4 8 [4,20,21,20,21,20,21,2] c4cpre c4cT)) e).trans ?_
  simp only [List.all_append, h0, h1, h2, h3, h4, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4cstart : E19C.startPh 12 6 c4cpre c4cstart = true := by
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

private theorem free_ne {n : ℕ} {b g l : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (h : l ∩ b = {y}) : g ≠ l := by
  rintro rfl
  have : y ∈ g ∩ b := by rw [h]; exact Finset.mem_singleton_self y
  exact Finset.disjoint_left.mp dg (Finset.mem_inter.mp this).1 (Finset.mem_inter.mp this).2

private theorem free_not {n : ℕ} {b g : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (hy : y ∈ b) : y ∉ g := fun h => Finset.disjoint_left.mp dg h hy

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 1 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x1, m1, x2, m2, x3, m3, n12, n13, n23⟩ := Finset.two_lt_card.mp (by omega : 2 < (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card)
  obtain ⟨bx1, s1⟩ := Finset.mem_filter.mp m1
  obtain ⟨bx2, s2⟩ := Finset.mem_filter.mp m2
  obtain ⟨bx3, s3⟩ := Finset.mem_filter.mp m3
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨l3, hl3, l4, hl4, ne_l3_l4⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨hLl4, xl4, cl4⟩ := Finset.mem_filter.mp hl4
  obtain ⟨l5, hl5, l6, hl6, ne_l5_l6⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x3 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl5, xl5, cl5⟩ := Finset.mem_filter.mp hl5
  obtain ⟨hLl6, xl6, cl6⟩ := Finset.mem_filter.mp hl6
  obtain ⟨g1, hg1⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx2
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have il4 := inter_single hlin hLl4 hb (Ne.symm bl4) xl4 bx2
  have ql4 : q ≠ l4 := fun h => by subst h; omega
  have bl5 : b ≠ l5 := fun h => by subst h; omega
  have il5 := inter_single hlin hLl5 hb (Ne.symm bl5) xl5 bx3
  have ql5 : q ≠ l5 := fun h => by subst h; omega
  have bl6 : b ≠ l6 := fun h => by subst h; omega
  have il6 := inter_single hlin hLl6 hb (Ne.symm bl6) xl6 bx3
  have ql6 : q ≠ l6 := fun h => by subst h; omega
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have qg1 : q ≠ g1 := fun h => by subst h; omega
  have e_l1_l3 := ne_of_point il1 il3 n12
  have e_l1_l4 := ne_of_point il1 il4 n12
  have e_l2_l3 := ne_of_point il2 il3 n12
  have e_l2_l4 := ne_of_point il2 il4 n12
  have e_l1_l5 := ne_of_point il1 il5 n13
  have e_l1_l6 := ne_of_point il1 il6 n13
  have e_l2_l5 := ne_of_point il2 il5 n13
  have e_l2_l6 := ne_of_point il2 il6 n13
  have e_l3_l5 := ne_of_point il3 il5 n23
  have e_l3_l6 := ne_of_point il3 il6 n23
  have e_l4_l5 := ne_of_point il4 il5 n23
  have e_l4_l6 := ne_of_point il4 il6 n23
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have e_g1_l3 := free_ne dg1 il3
  have e_g1_l4 := free_ne dg1 il4
  have e_g1_l5 := free_ne dg1 il5
  have e_g1_l6 := free_ne dg1 il6
  have wsnd : [b, q, l1, l2, l3, l4, l5, l6, g1].Nodup := by
    simp [List.nodup_cons, e_l1_l3, e_l1_l4, e_l2_l3, e_l2_l4, e_l1_l5, e_l1_l6, e_l2_l5, e_l2_l6, e_l3_l5, e_l3_l6, e_l4_l5, e_l4_l6, e_g1_l1, e_g1_l2, e_g1_l3, e_g1_l4, e_g1_l5, e_g1_l6, ne_l1_l2, ne_l3_l4, ne_l5_l6, bl1, bl2, bl3, bl4, bl5, bl6, bg1, qb, ql1, ql2, ql3, ql4, ql5, ql6, qg1, Ne.symm e_l1_l3, Ne.symm e_l1_l4, Ne.symm e_l2_l3, Ne.symm e_l2_l4, Ne.symm e_l1_l5, Ne.symm e_l1_l6, Ne.symm e_l2_l5, Ne.symm e_l2_l6, Ne.symm e_l3_l5, Ne.symm e_l3_l6, Ne.symm e_l4_l5, Ne.symm e_l4_l6, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm e_g1_l3, Ne.symm e_g1_l4, Ne.symm e_g1_l5, Ne.symm e_g1_l6, Ne.symm ne_l1_l2, Ne.symm ne_l3_l4, Ne.symm ne_l5_l6, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bl4, Ne.symm bl5, Ne.symm bl6, Ne.symm bg1, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm ql3, Ne.symm ql4, Ne.symm ql5, Ne.symm ql6, Ne.symm qg1]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_c4cpre chk_c4cstart chk_c4cT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3, l4, l5, l6, g1] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show E19C.wantS 6 4 [b].toFinset q
      exact E19C.wantS_four cq
    | 1, _ =>
      show E19C.wantS 6 (20 + 0) [b, q].toFinset l1
      refine E19C.wantS_star (Ws := [b, q]) (List.Nodup.sublist (List.take_sublist 2 [b, q, l1, l2, l3, l4, l5, l6, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl1 cl1 ?_
      simp [hcard, cq]
    | 2, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, q, l1]) (List.Nodup.sublist (List.take_sublist 3 [b, q, l1, l2, l3, l4, l5, l6, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl2 cl2 ?_
      simp [hcard, cq, cl1, xl1]
    | 3, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, q, l1, l2]) (List.Nodup.sublist (List.take_sublist 4 [b, q, l1, l2, l3, l4, l5, l6, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl3 cl3 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2]
    | 4, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3]) (List.Nodup.sublist (List.take_sublist 5 [b, q, l1, l2, l3, l4, l5, l6, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl4 cl4 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2, cl3, xl3]
    | 5, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2, l3, l4].toFinset l5
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4]) (List.Nodup.sublist (List.take_sublist 6 [b, q, l1, l2, l3, l4, l5, l6, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl5 cl5 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n13) bx3, cl2, not_on il2 (Ne.symm n13) bx3, cl3, not_on il3 (Ne.symm n23) bx3, cl4, not_on il4 (Ne.symm n23) bx3]
    | 6, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3, l4, l5].toFinset l6
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4, l5]) (List.Nodup.sublist (List.take_sublist 7 [b, q, l1, l2, l3, l4, l5, l6, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl6 cl6 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n13) bx3, cl2, not_on il2 (Ne.symm n13) bx3, cl3, not_on il3 (Ne.symm n23) bx3, cl4, not_on il4 (Ne.symm n23) bx3, cl5, xl5]
    | 7, _ =>
      show E19C.wantS 6 2 [b, q, l1, l2, l3, l4, l5, l6].toFinset g1
      exact E19C.wantS_free (List.mem_cons_self ..) hcard cg1 dg1
