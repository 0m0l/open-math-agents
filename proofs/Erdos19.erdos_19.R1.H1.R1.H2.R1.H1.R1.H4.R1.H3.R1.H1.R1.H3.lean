import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, a point of `b` on at least three 3-point lines, none missing `b`, at most three points of `b` on two or more, has a proper colouring of its intersecting lines with 12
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
Here: bounds f = 0, t ≤ 3 checked on every candidate; witness lines: three 3-point lines through one point of `b`. Each catalog row is checked by the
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

private abbrev a1cN := E19B.Tree.node

private abbrev a1cZ := E19B.Tree.leaf

private abbrev a1cU := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def a1cTLLLLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x9bb032813b2a32c2cc0baa1931208984c53b229810c7c150897a64350128f81918114212031050c0c08a4092061054007e04b) a1cZ)
 (a1cU 0x3b2b2a3c021b813b232a41b3909a09a9084dc3b2a118841c6049b876542013836c034d0f2a68402ca91229a1e54c900574a22353c4a98210ae72446a78953024164c4850f52ca6824107c6221ea594c8502140c143d34a9a010b9714887a6953204172c2858054112090c0a2094064052018207e14a) a1cZ)
 (a1cU 0x1d45d2194159c81950d91624a05c90d8c448229e594d048145c44543cb2a1900a89881b8976543210500a03730cea864209fd122a61d95048c0c2a215cc33aa010997d4419b786532410374508f730ca642806f0a0a6de1950480cda140c5cbb29920824b2449b87653214047a485172cea860248e4906269d914c8413c0a84c5b3a98a1022214498b6754012343e283134eca862408743226a1d9504c80d3062454bb2a09182060c298a765412303481838094212050c0c4092061034007e269) (a1cN a1cZ
 (a1cU 0x57685406507625327763434122163140a87b64531208b41a18054211090c0c10a2094064048231007e02b) a1cZ))
 (a1cU 0x6567854023768346757434968534121251098a675431202b10a1350cea68420562122de6194c5008eca425cbc32898211d9482a98765124032d6889512eca420865ad10aa61d94048d0c6a20c54bb2a09811bd2908a976521403388509152eca804626789422a5d940508cd69224d433a8190a1b124189a7651403237a311134eca2408671060a269d9410c84cf0a444d3b2881219ad14298a67530124362283841405209102c10a206401c007e229) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x6057065576674348733425114232109a78653412092c1918094052111410a0c10a208c064052030207e02c) a1cZ)
 (a1cU 0xecaac4a0ce20ca8d0427068e268486e421512eca6804313e406e619d0d484225a245c4b3a9a010c33441ab8765342017f250374ed0a86402d289065ea1914c482250c8545bb29a08140a181b768954302160e1838094411110a0c20a049406102c007e10a) a1cZ)
 (a1cU 0x11a01655a0dcc1d19a1d1ce14c549048842a259d50c805b1c20dbc4b2a1810ac74819a786534021742503530ce8a6420e74942e9da14d0481ca920cbd4329a010bb5181b7a685341206ea283841405211120c10a208886401c007e0ea) (a1cN a1cZ
 (a1cU 0x675586065036576485784341214223109b68754320190a4a1811409241120c02a208c060454019007e02b) a1cZ)))
 (a1cU 0x4aece0d0a0cea66b0c8a8e7130c8e6824224114f2ca6482034621261e99504c803f4414c3d32a098107e8819a78654231017908934f0ca846202d210a69e19508c045a420dd43b2a19080ed502ba8765432011daa03750cea684203b1122ea1d950c840372215d43b2a190086e441ab8765432101fe605570eca864023fcc062de594d08407f1444dbd32a19080fd2829b7a65432011fa503530eca864203945426e9d9508c40690a24dd3b2a11880a01429ba7654230114028316f4ca8642026c3222de99508c406a86245bd32a190808f0c28b7a654320111e183841421210c089204c034007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x340320baa1828c39b2b3a2892199310854b43aa1908491608a98765432108d8c034f0d28a62411e5105ea25950c8423c940bc54b2a189046f18187a694532108de2838094052111410a0a409206204c019007e0cb) a1cZ)
 (a1cU 0xae0ca0aec6ae6cc6e9106e8628484242150ed2a86420e36106de2594d0481c6a40c5d33aa190843a301b97864532107d4521370eca68402b5ca069e5a10d4481f50a4545b3aa1810ad7141a98765432107e8183841405221110c10a088a04c034007e10a) a1cZ)
 (a1cU 0xe019415d89e099a10de114c5148d08442a259d50c84189420dbc4b29a100b1b481a9b6753401263460372f0ca68024b4ca06a2d9d4d08058b8a0db44ba9a10830d0c8a867954320159e183805441211120c10a208c048834007e0ea) (a1cN a1cZ
 (a1cU 0x764031807515673746654532164221308b76a4350218ca491803405241110c40a108885202a01c007e02b) a1cZ))
 (a1cU 0xc830aec20ec8460aed08aed048a46684221512ec8a642095b00aa25d914c8052b600bd44b229908255888789a64513202a7104f134c8a260454e206e29a5148c412aa225cc35229890153442b986a4531022a6882f752ca84620950a12ae25914c480d014155c4b2298811a02817ba695423104a6489570d2a8624093890aae1a550c40927120c55cb2a190825318878b9654132049c304f172ca826049386062ada550c8412a0a43c5b4a289901a014278b694513023402834212090c0c10a209406401a007e289) (a1cN (a1cN a1cZ
 (a1cU 0xd0e6b00ca10a48e2a50ce864a42c82618214091110c0c04a1094064048232007e00b) a1cZ)
 (a1cU 0x1d95805e10e1c19d059521d4d08c48d44825e2994d008605c40dd3c329a100ad6601a79685431025e688336f0ca86024a489061ead94d0482050c0c35bca9a0903aa14878b695430125b42838414112090a0a209106405041c007e0ea) (a1cN a1cZ
 (a1cU 0x63062650362763478754451231542109ba674531028b42a18212111050c0c08a0294064052049007e02b) a1cZ))))
 (a1cU 0x1459e1c19520098d5e118da5509261c90c4c4829a5e1504c804fc81534bc2a098109f901a786954132013d0854f0d2a8260427a106e619d50c840453045cc33aa190807a602b98675432010f4c03712eca68420275422e25d950c8404e2815c4bb2a190089c501ba78654231010650974f0ca824601d0a0ae9e1950480c3a140d433da9a108067248b867a5324100c848970cf4a8642017c90ae19e950c8042f920cb543a9920809b18496a875423101343052d50ea846022686061da694c90404c86243b54aa09900930c2876a95413021261838094411109408a06202c007e2e8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x6502665057626374837434124153210a89765431208e62a18052091210c0c20a1094064051048207e02b) a1cZ)
 (a1cU 0xeca0ca0ac8a4f0cce9066af0624848262170ed2a86205089122de1a550804dda220d4c3b299208398284a98765320148145036f30ca60842b60612de6194c09060d8c15bd342a1908356148b7a685304216322896f4d0a80462afc50a9da61508c054b8625b3c4a9882130a0c2b76895410235641838092031110c0c04a209406404a007e18a) a1cZ)
 (a1cU 0x3b404311aba433b20428b29929920a11884c3d32a18902c6881a798654320157ea0352ed0a68240a59105ea6194d08055f980cd3b42a1890296241678a95431025681838214112090c0c4091052034028407e0ca) (a1cN a1cZ
 (a1cU 0x73648706540376576376454213122150a876b4532018dc4a1811241121088c40a208826105041c007e02b) a1cZ))
 (a1cU 0x3084321b242a2c38b0412bb1b9291a10988544bb2a18902249019a786531240446c0574ed0a86402885806a59e14c5080e82225c3b4a990a01fc442a967854321039e88336d0ea86420878a226da1d508c410e140cd3c329a10815c1889a78653142042030934f0ca82640548606a5da14d04809d8a454bb429920811c144a97685321402b228552ed0a8426046c506a5a1d4d0480f286454b43a992081b00c4a968754312035e1838114091050c0a209406404a007e249) (a1cN (a1cN a1cZ
 (a1cU 0x7406505656746237827332511243410ab8675430128a42a18114031210c0c20a0494064049030807e02b) a1cZ)
 (a1cU 0x1a141d8c98521dd50189615cc48d150c482699e150408de7c20cc5bb2980a13e8502987a65324107ce90930f4ca64280f99209e6a194d0841f29843d4c329a100aa82487a9865324015fa48934f0ca62408c2c905a269d4d0841790643cc5b299200a9c0c4689b753204167c185811405209140c408a05203022c007e16a) (a1cN a1cZ
 (a1cU 0x43753586046736543867615241223109ab675431028c42a1811409241120c20a028c060454019007e02b) a1cZ)))
 (a1cU 0x559c2194d9cd5c8d819148e1d108c49054226d9d50c48090c8444db3aa1098120901a876953421023b09150ed2a8246047e10a29da5504c088a420d5cbb2a118811e601b78a654132023a9096f34ca82046455205ee1a54c49008e1213dc34aa190091b24189ba65413202343093174ca82046464606a62d94c90408c0623db542990a01170c286b79540123222183821409140a048c06405102a007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xa406c0cae68ace4ce28c648a26421821409241110c04a108c05404a032028207e00c) a1cZ)
 (a1cU 0xce0842cb08e026a90ca70ea4a6842c6421530eca86204ec5806a25d950c04a04a40c53b4aa19084452508a967543102802483314eca86024c906062699d4d0409a80a0b53c4a9a10843f0c898a7654301270e183811409241121084a208c061054007e10a) a1cZ)
 (a1cU 0x198091c191d5d618d1609e0d1450c8c4842a61d950c4097ba40d44b3aa180934c4418a97654301268e50314ed2a86420d989422a59d50c049b2120c4d3b2a188133718198a675430126c6283811409241121084c40a206101c007e0ea) (a1cN a1cZ
 (a1cU 0x280420cacae88ec70e64c64a86a42218034091050c0c40a1092062049034007e00b) a1cZ))
 (a1cU 0x1d580961c159151e0d1609a18dd04c8c4842a619d4d0480e948154c33a9a0811d2901a8967543120486a05512cea8620490d406a1e594d08411ea41543cb29a100a3d4819a6875431202bc50534d0ea86204578a0629da514c8413a12845b3caa19082192428b67954320143248350ed2a6842068850aa1da54d0804d10a0d3b4c29a1081730c2a76985342012e6183821409141090c108c064032007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x67640457606546357837552341312120987a64530128a81a18214052031110c0c4090889062034007e02b) a1cZ)
 (a1cU 0x3988329ac238238b342a43b1a32909910854c3b2a1900aa7881b896754302154e88356f0ca68205068a066a19d4d004a0b920dc53b29a08141718197b68534012834283811441221084c20a409086101c007e0ca) (a1cN a1cZ
 (a1cU 0x2c6ce0caceb08e2b0c8aa8464286241841405221110c08a109206404821c007e00b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLLLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x23b33a823832b9c24c2991a908a11b085d4bb2a1900c874507b9a6435102904191841411205120c02a109086205402c007e04b) a1cZ)
 (a1cU 0x1590219415d91a1d9cc611cc84d0c49482299e54d0805db420cc5bb2a1810b51501987b65430127c2902f350ca862410bcc05ae61d14c841871284db43a9a0812ac241698a7543021678183821405209140c408905103202c007e0ea) a1cZ)
 (a1cU 0x6caee06caae2c0ca8e268ae24884642c1172cea80624a3e8126a1d950480d47d00b44bdaa018928e844a9b6754302151ea11714eca84260a3d40aa61ed50c085472244d35baa0901a8e28186ab754213051c305821241110c409086204842821c007e10a) (a1cN a1cZ
 (a1cU 0x1706506256743856871235261243410b96875430218d08a18054211110c0c02a0894064049032007e02b) a1cZ))
 (a1cU 0xd85e1195d1895a1d021d18960549048cc42e619d4d0481046045cc33aa0819207c017a89654123040d104f134ca82406692206ae19d508c4102b0255c33aa18109c86017b8695324103ec488f70d4a842066d89066ae195048c1020c143dd32a09019a81818ab695432103562910f6d4a804265d0506de5a9504c80980684d3c5aa09901450c4a98765432102221834212090c0a2094088464051007e1e9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x47652750647488514352642131630987b654321092a1914112211050c0c40a109088a060252034007e02c) a1cZ)
 (a1cU 0xacec8c4f0606aeca8aec6824a422861811421241104c40a208825082901c007e00b) a1cZ)
 (a1cU 0xac0ca0ce4ac24e8eb070e2662848246a1512cea84206f52106e299d504c81e9a824dc3b29a0813cb2889b87653104278e50534ed0a68240ce892269da15084c1609214d3b42a1009b5f24198b76534012788311316eca62804f18612a61d950c841470645c3cb2a0190b270c4b96875401325d0185811409205140c409028a06202c007e18a) (a1cN a1cZ
 (a1cU 0x70657054668454573738143265132210a896754302190c2a18034112051210c0c20a4089054030807e02b) a1cZ)))
 (a1cU 0x2980abb2b41a4c29a13823b13cc1a230911884d43b2a1098109a029a876542103213403512eca648203cd4129e6195048c057a8153cc32a09018af501a768953241020a8894ed12a8246035110a9da2550480c6a220cd3c329a1080f22889a7865421301de50534f0ca842063bca066a19d50c840781244d433aa11880f52449a86754213014e485350cea8420629c9069e61950c8407f0c453c4b2a09180fc182a78965412031f8303314cea68420308522a25d9508c406c0a2544bb2a1098095142a897654210312a28330f4c8a462039c34261e9950c840450644c3d32a091807a0c2987a65412030f41838112211090c0c2094064007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x333a8329823393ac32c3a1228998a10854bb42299084934509a786435201926511803405241121090c08a109406204c007e04b) a1cZ)
 (a1cU 0xec408ce6ea70c0ca886b064ea8624224c0f314ca68240ee62069e2d94d0049d8240db43caa1890442450b68975430127de882f570ca86042dc0c062e5d94d004990120cb5bc21a90843d14886b79543012620283811421241088c40a045103201c007e10a) a1cZ)
 (a1cU 0xd008f0ae0ca6ca8ac8f0e6c4862264240f134ca68042d56206a2dd94d0481a9a84545bb2a1890351501b978653402163c883156eca86420d3cc0629da514c841a01284dbb429a09033c241896a75341025e2183821441209090c049405103202c007e10a) (a1cN a1cZ
 (a1cU 0x3201b032b22bba13411a118aa0a9098454bb29a08147e908b97865430218f28a18034091210c0c40a0491062049034007e04b) a1cZ))
 (a1cU 0xca0a50ea8ec0cea8f0c8693064862462421530eca8624096610aa61d950c4092cc20cdc3b29a10826d6029b8765342014dac03730eca8624068d10ae61d950c408d1a20c54bb29a1081bc2828a976534201378503314eca8624099860a629d950c409330c0c4d33aa190826215098b6754312027a285316cea862044f4506a5e190d48412a0644d3c329a1081750c29a7865342012ea183811421209140a409206104c007e209) (a1cN (a1cN a1cZ
 (a1cU 0xe2d0ce0ca80e6ac486a4248a662842c1803241121090c40a108a06085041c007e00b) a1cZ)
 (a1cU 0xca02cec900ca6e508c70ea264824a826152ed0a80246eea106e61d94c49020a3014dbc329a0812de2889b78653210475c5032f70ca68024f6862262dd94c5009f00c25c533a9a100ad3148b8a67532401582289714cea84260d8050aa1e5950c4817106453cc3298210bdb0c4a7896540213616183811409241104a029408a06204c007e18a) (a1cN a1cZ
 (a1cU 0x2ac70ee10a60e62ca8e6884c6a248421809405211141082c409206202c019007e00b) a1cZ))))
 (a1cU 0x151d9c195181610de109521589d8e048cc84425daa15048c06d4414bb542a09018da8819768a54123013d0852ed14a8240627a106e619d50c84066b045d433aa1890079602ba8675431020f2c03714cea8624036540ae299d50c4086ca80d4dbb29920809b304a9b76542130134605536eca84206268c06a1dad4d08405d9245c3b52992080dd244b876a54321016648570ed4a864022cc9065ea19508c406e0c2435cbaa09180db18286b975412031b63030ed36a864203483221da6d508c405086243b4daa09180a00c28769b5412031401838094412109408a05202c007e2e8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x586758065065136453784347214223109b8765432018d84a1805409241120c02a208c061054019007e02b) a1cZ)
 (a1cU 0x82ca0f08aa0c8e506e8306c46ca64282174f0ca6804308ca22e9e194c8501e31414d3b429a010bc62489a7685321408464856f50ca6082508c612dea194c4811e30c0cbd342982093c614497a685312048462836ed30a86024a88322d9e61500c855106253b44aa09182a20c2a67895421035441834092111410a0c02a049208c064007e18a) a1cZ)
 (a1cU 0x3832181ab3b2b9032a41339a90a8a1a108345cbaa18902eb9019786a5342105d5083570f2a86420bad806e1e994d048175240bdcc52a19082e924169ba85431205d2303811409140a048c06405202a019007e0ca) (a1cN a1cZ
 (a1cU 0x32013032b239ba3141aa298920990a8543db2298904730d0b87965341208be1918114211090c0c40a2090461048234007e04b) a1cZ))
 (a1cU 0xca0c40ae4c4cf0a8e70c228730862426a8152f0ca864208da222a1e5950c80519440dcb3c299208235444b9687541320468883370eca6248075cc0a6a1d9500c48eb180dcb43aa0990223244a9678532140426485750cea86042848906e1e594d0840fc0c45cbc32a10981bc182b9786543102376303530eca84620584542e61d94d0840af0a45c4bb2a1098121142b897654310224028350f2ca68420880322a1e594c50810f062543cb2989202080c2a879654032140e1838054212090c0c10a4092054007e289) (a1cN (a1cN a1cZ
 (a1cU 0xecae8460a8e0ec4ca8c8a2486ca62241803409221140c40a108a05042c019007e00b) a1cZ)
 (a1cU 0x119c1cd89cd91a14c19521c8c548d148442699e150480ddb420cdc3b2982093026049b87653021461ec032f14ca64802ff12125e2994c8501fc2413d4c329a0903b730887b965430216662912d70ea82064fec509e26994d08418806434c5ba99200b450c4789b653204156a185811405209140a408a05204c030207e16a) (a1cN a1cZ
 (a1cU 0x1676265768230614485345323154210b98765432109148a18052211110c0c08a1094064052048207e02b) a1cZ)))
 (a1cU 0x5645697057636738526874794824311321098a76543210329211134eca8604264e406a259d4c4900c82815cc33aa118098f501a879654213032490572f0ca860426452066da1d504c80a314245bcb2a109815a2829a68754203124650334ed0a84620638912299e55008c4c6920cc3b52a1890188148a976853142030e28930ed4a804626185061daa550c840c60644c353a98a1018a0c4a7689541320312183809441121084c108c062034007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x608776308534637765542131425210789a653412092c3118114412091050a0c02a209405204902c007e02c) a1cZ)
 (a1cU 0xc0ca80c4eaed068d2f0508a68a46262421712eca864210dd406a5a1d50c049c8140d4b3c29a081411241a97865340127723034f0d28a6421114542a5da14d0049c78a0d4b3c29a1084440c8a9687534102624183809421211141084c109208c064007e10a) a1cZ)
 (a1cU 0x1c901d1c19512195a114e0dc98c548c4482a25d94c0905ca4415c4bb29a10838f488b9a76531024634603530cea68042e20922a619d4c4091b9920dbd342a0189385144b7a685410327002856f4d0a82046b48506e61d950c481be064544b3aa10982da0c2a86795412036d61838034412110a0c04a208c050834007e16a) (a1cN a1cZ
 (a1cU 0x2c33b2039b300ab8b9b2a092191aa09054bc321a900c83a0896a785431028da2a18032091210c0c20a1094064048419007e04b) a1cZ))
 (a1cU 0x1d94195015d8959ce04e1da6091c490cc4902a61d950c40942600d4c3b2a1188283444a9876542130488885712cea802468b11066de194d0480fc14445cbb2990a02692828b796542013376503370cea864209b89226a1d94c4900fd1214dc33aa01099c724179a865423104fc309316eca8620470c60626dd9508c413c0a844d3b298a101fc14498b6754203139e282f134ca86420840321ea2594c50809e0623c54b2a09181340c279a865412302661834092051210c0c20a1094064007e269) (a1cN (a1cN a1cZ
 (a1cU 0x3933392831b83b1a3ab2a2a098a191084b3c5229900c5d841b76a85430218ba903350ce8a642118cc222add950c84231180cdb53aa1810c5c28186b7a4532018b8283811421209140c04a408a04c032019007e0cb) a1cZ)
 (a1cU 0x1333a02bb1b3a2a429bcc392a1890989054bc32a1908424881b798654320184a903516eca86024ab8c06a619d4d0049e5920dbd3429a108418141b786953420172e183805441221090c10a088c052034007e0ca) (a1cN a1cZ
 (a1cU 0x76505765470546586486743121232310978b653402191c3118112051090c0a409028a062054049007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLLL : E19B.Tree :=
  a1cN a1cTLLLLL (a1cU 0xa0c860490ec8eca70ca69020b22f126c8e422641530eca8462013f012a61d95084c027e0154c3b2a108184fc019a78654321009d40934f0ca8624013a80a69e1950c40827500d3dc329a108038508a7b86543210044a094f70ca8624008940a9ee1950c40811280d3b44a9a108049448a768954231005a8894ed12a842600b510a9da2550840c16a20bd45b2a19080392847a8b6543120072504f516ca862040e4a05ea1a54d0840269243dc34aa118803d2447b86954213007a484f70d2a842060f49061ead950c840218c243d5b2a189004318287ab6543102086302d34f0a684200c0521a69e150c840148a234d3c2a189002914269a78543102052282f314ca864200d434261add508c400f8624c35baa109801f0c2986b754210303e1832211110c0c2094064007e407) a1cTLLLLR

set_option maxRecDepth 100000 in
private def a1cTLLLRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x2b382331b8329432cc3a190a1a989208544bb2a190848d8509ba764352018fc491805409211140c40a209106025202c007e04b) a1cZ)
 (a1cU 0x1d9611c1950c1d958a11dd508904cc54842a61d94c049216d00dbcb429a090421448a98765324017e4509530eca842070a0a06de6194c5009d00c25bcc32a0118be5182b7a685431206ae2916f4d0a60824c005129a61d50c049770685bb44aa01892980c4a98765420136641838092211110c0c20a0294064048407e16a) a1cZ)
 (a1cU 0x602756678348457160754196385453211320a8976530421464a09512eca64082a1140aa61d94c904122a2254c3b2980a1231442a987653210450e88314f2ca680248c8a2229e594c085142140cd3c329a100a452489a78653124050e48534f0ca620488c4906a25d950084d460c843cd329a010a8918878a96530412512309530eca860428905422699d4d0804e48a444d33a982109fb14489a6753024139a28534f0ca8062489034261a9d4d0048fd8644c353a992081c90c4986a753201439a1838114092031050c0c2094064007e2a9) (a1cN a1cZ
 (a1cU 0x39b032832a11c3b439b2392a09a0892854b43a1a900c64a089687a4531028b82a1803241121088c20a109406044c019007e04b) a1cZ))
 (a1cU 0x42ce90ece0c860cea2ca930e6aa86264421512eca842607cf00aa25d950c840e9e00bcd4329a10811a84879a865312402b7084f134ca8260444e106ea6194c90408d2225d4c32990a015b442b98a6543102226882f516ca846207d4a066e1d950c480f41244dc3b2a09901ee2448ba765410323cc4833156ca864207d4606a2dd950c480f70a4545bb2a09901e81449ab765401323cc283441221108c20a409106041c007e209) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x704606565727638734243153152140a879643512092c1918054112411090a0c20a109406024c032007e02c) a1cZ)
 (a1cU 0xc0cae0ca9086eaccb248f0468642a46221730cea804630dd40aa25d94c481228280d4b43aa190844c290a968754230186450952ed0a84620ec4912a59e14c805227920d4bc329a100bd5188a78965324017e23094f12ca64082e4460aa259d4d0841c98a453c34aa1180c00144a78695320417b02854f0d2a64209004506a1a5d4d0805af06453b44aa118834c0c4a76985321407f41858094052211030c0c109408a064007e20a) a1cZ)
 (a1cU 0x1e1808d9dc1950e19650e61c54c90508541e26994d0085e2c40d43db2a1900bc4481b9786534021784882f750ca86042f0cc06299e514c8419a1284db3c29a0902ba24197b68543012654283821441209090c04a405103201c007e0ea) (a1cN a1cZ
 (a1cU 0x7074635768104376456545463221321078a695430218ce2a1841411203121084c20a104c034018807e02b) a1cZ)))
 (a1cU 0xe04d002aec0cea6d068aa704f12e6862884421314eca8642038a422629d950c480464814c53b2a188108c9019a87654321010b091350eca864201be10a6a1d950c80437c20dc3d32a11880e2484b87a654132011890570f4ca82604231206e9e19508c4042a225d3c32a118806f442ba7865423010de883174eca8462040cc0a2e9d9508c0481980cdbd32a19081032829b7a6543201206503174eca864203585222e9d9508c405f0a245d3b2a11880901428ba7654230112028336f4ca864202f83226de99508c406b0624dbd32a19080900c29b7a6543201120183841409120c10a204c034007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4188312bb032b409222b9aa138a199084c533a29881487841ba86754301290e883572ec8a602521ca0626dd950c40a438c0cd433a299084900c8a9876543210910183811421209140c04a409206104c02a007e0cb) a1cZ)
 (a1cU 0x18a01954191d1e0d9a1c9160d054cc48842a1da550c481ac420dbcc329a10835e4819b7865341206e8503750cea86420f9c906a25d914c4821e0c84c53b29a1083e3181a7b68543012714283809421241110c40a048a06101c007e0ea) a1cZ)
 (a1cU 0x3b2bb42a029bb32a032a3a419218899090545bb2a0190b17504a8b76541032632a054d2f0a80462cd510aa59e150084d95220c55bb2a180932f3088ab7654231067060936cf0a86240cec922299e550084d9e120bcc532a1018b3d0d0986a75342015e0191811441221088c209405043022c007e14a) (a1cN a1cZ
 (a1cU 0x10654358704671765587646532132210a89765432108f68a1803441211121084c10a409086201c007e02b) a1cZ))
 (a1cU 0x3ac1b2b9b40439032a349a2c3918a112188844db3a9a1081ef90289b675342013df20334ed0a8642082a10a69da150c80505420d5cbb2a19081ef602ab9765432013dec036f50ca6842082920adea194d080505240bdd432a18901ee2827ba865431023dc503356d0a682407b850a6ada14d0408f70a0db3d42a18902490c2b67a8543102492183809421140a108c064049032007e1c9) (a1cN (a1cN a1cZ
 (a1cU 0x60150785437416458854743512263120986a75430128a81a1841405221111082c20a109084c034007e02b) a1cZ)
 (a1cU 0xeb0e6c0ca860caed082e270a26844a82414f0d2a82064ee610aa1da550408debc20dcc3b2a18814116089b7865304217e050936f0ca60483020a0a9ee1914840df58c84bdc3298a103fc184b8a6754320169e291714cea60842be8512de619500c498b06254c3b2a1018afd0c2a79865320147f6183809421241110a049408a06024c007e18a) (a1cN a1cZ
 (a1cU 0x10cce40cacb0468f10ea8286468a2421803441211120c04a209405084902c007e00b) a1cZ))))
 (a1cU 0xec70a0ca90e32a6c08aec4850706ce824462a1530eca864202df006a1e59508c405b44853c4b2992008a6881b786952413016c89170ed2a46082299106a619d4850c0389825c4bb2891a0071302a89765214300e060352f6ca682401b4a22a5add4c850046941543db289821062281a876b52413014049150ed6a248602d4912a1dad44c10847120cbc5b2a11880a0190978b652134016a3052f16ca628042386061e5ad50c840368a8434bda91a0808d1449786b5314020c4283441211084c20a409081c007e288) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xb024ae08c0cac2e730e68c6842684a21841411205120c20a089106025402c007e00b) a1cZ)
 (a1cU 0x3b202b3011ba343ac3a92c218a91a19088544b3aa1900ac6841b987654320158c903570eca86024b48a066e19d4d004969120d45bb29a0092d218198b675430125a4283805411221140c20a108c064018807e0ca) a1cZ)
 (a1cU 0x734665740457064547366751523212310b679854013259b8054ed12a82046b37005a6a1d504c81664823cd432a09182cb902ba978543102598c11752d0a84206b2d8062a6dd50c4096514434d3daa09902ca144876ab54013253a1a1421141090a209088c064048430207e12a) (a1cN a1cZ
 (a1cU 0x75358450713076265481712466324130a76985340218e51118034052410a0c40a109084903201c007e02b) a1cZ))
 (a1cU 0x765065458746064873573628247214332110a976854312045d80350ed2a846208b5112e19e550c48116220cd433a9a0902203089a867531240452605350cea8246081cc066de195048c0f69414d343aa011896c28179a86531420292308f152ca82460544609ea259504c80890c0bc534aa190821b14879a685314202f8288f30d4a804625e8505e9a255048c0bc0683cb54298a101e80c47968a5402312cc183409221141084c20a409104c007e229) (a1cN (a1cN a1cZ
 (a1cU 0x28eae0ca60f082ca906acc8a64264421811441221105082c20a409086101c007e00b) a1cZ)
 (a1cU 0xcaad10eace0ca8cb286690e8624624421350cea86042e4a806e619d4d0841f9a20d5c3b29a100bf028197a864532107dc321516eca68204e08606de9a14d00857d0a0dbcc329a1082f90c8a689754310259a1838112411090a0c20a049406104c007e10a) (a1cN a1cZ
 (a1cU 0x5701665065473671875431424253210ba6874531028ca1a18032211090c0c20a1094064050449007e02b) a1cZ)))
 (a1cU 0x1945dc189595cc19495e105ce110c84d08422a5d950c840abd01454bb2a1900957a01a79865431202691054f30ca862044d2206a2d9d50c840af281545b3aa190095e501b87694532102ba8a174ed0a6842057110ae9da14d0804ae220d5c34aa1908159242ab8695432012b2482f570ca8624052c609eae1950c408a58c0cdb4529a1081450c29b68a53420128a1838112210c0c0894064052029007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xead00ca02ec4e8ae8c468ca82642618054092111410a0c209108c064048232007e00c) a1cZ)
 (a1cU 0xaeccaee0c6a0eac4ca928506842626482150f2ca68402bf2106de25950c8057e220cd3c329a100c062819b8764352107dc49152f0ca86420b40906dea1950c806030c0d45bb2299083ee150b79865342105a0283805441211120c20a409106081c007e10a) a1cZ)
 (a1cU 0x15c1cd581cc555c4d952118c490d098842629d950480dc0c28545bb298920380502a8b765402136fea036f12ca64820c89212de2594c85017d241453cb29a1083702888a7965324106f250914ed2a68402cc892229da54c9005b792233d44a9a010b2114867a8953204160e285811405209140c208c064032018207e16a) (a1cN a1cZ
 (a1cU 0x56785705705674365863431424213210b98675432108aa1a1803421209140c04a208c064049031007e02b) a1cZ))
 (a1cU 0x41c0233b832a1bb22a9c13213c10a3189084c53b2a109827c90298a765421034f9203730ec8a46209e5412e61d9144c813c2815cc3b228981278501b96875423104f690972d0ea824609e920ae5a1d50480d3d240cdb43aa19082622889b6875421302c250536d0ea84206584a0669da114c8413a1244d3b42290982562429a7684521034ac48350ed28a642097452229da5508c413b8a24d3b42299081781429a7684532012f02834ed308a6420918321e5a29148c412a06254b3c2a19081a00c2a96785432013401838114091410a0c208c064032007e2c9) (a1cN (a1cN a1cZ
 (a1cU 0xec80cac64f00ca84eaace4a628622481803441121088c20a109406042c019007e00b) a1cZ)
 (a1cU 0x1d8c159c9a1d14091d9511cd909444cc48225e994d0481ebc40d3c5b29a010c1f481b89765430217d2882f570ca86042de4c062e5d94d00498f920cbdb421a89033414886a7954312056a283811421241088c40a205103041c007e0ea) (a1cN a1cZ
 (a1cU 0x4760630657654865478535123412321089a764531028b02a1841409205120c20a109026404901c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLLRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x6e4a900ca804ecacf0e8cc8a24266241841421211104c10a209086404821c007e00b) a1cZ)
 (a1cU 0x1d8c19419514e1d9a0c9dd2089054c508426a19d50c08615500dbcb429a100bd5441a98765431027885036f30ca86420f48606de5a150c841ad8a85bd3429a0812ad141b68975430216541838092111210c0c20a0494064049007e0ea) a1cZ)
 (a1cU 0x38329b03a2833a931a3908ab90a18a29183b54c2a19082b0901679a853412056110370f4ca86420aa1206de1a950c84157a20c5d3b29a0902a83017b68a53412055e4838094050c0c40a205103402901a007e0ca) (a1cN a1cZ
 (a1cU 0x56576765687306548347432112342109b6875430128d41a18114211050c0c02a2094064049030807e02b) a1cZ))
 (a1cU 0x5707538358768746528674965342311241098a7654321042b211314eca864027ee406a5a1d4c5080ab2425434ba98920136482a968754123022c90352ed0a8426083910aa19e5500c8506220c54b3a98a102173048a96754032141660314f2ca846207bca122de5950480cc8940d43b4aa190820a1489a76853124040c28512ed4a806426cc506a59e150c840c606444b53a989201de0c28967a540321312183821405141088c10a404c032007e229) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x6c0a40aca8e6e48a284c84266c21803405221141090c40a089108a06105202c007e00d) a1cZ)
 (a1cU 0xc4ee6206eca0ca868ee42a26884c42a1811409241084c409028a06103201c007e00b) a1cZ)
 (a1cU 0x3b1832a343982bb22c1b41ba2289099108544bb29a0902f7888b98675314025ee88956f0ca84620e84a12ade1950480de5940cd3b42a1180bdc2449b8675421307b44856f50ca86420f70622a2dd950480ded0c0cbdb42a1900ba114897b68542130796285821441209082c10a409046201c007e14a) (a1cN a1cZ
 (a1cU 0xec80c60ce468e4cf0aca84a268a22641803441209120c20a109404842c019007e00b) a1cZ)))
 (a1cU 0xbb2a854c03b29c1a3b3429a2c9a39a1091084d3c32a19080ee8849a7865431201dd10534f0ca862043ba20669e194d084064c224d3c329a0900c98429a786534102193083750eca684203b9412ea1d94d0480772815d43b29a0810ee501ba876543210192889750eca8624032510aea1d950c40864a20d5c3b29a108101304ab876534120202605570eca68204404c066de1950c840809424dbc32a18901012829b786543102202503530eca684203985226e9d94d0840508a24dd3b29a0900a11429ba7653410214228372f0ca864203983422de9950c8405086245bd32a18900a10c28b7a6543102142183841411220c209104c034007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc4eea406e0caca8f062a86c6842241803411221140c20a108c06404843081a007e00c) a1cZ)
 (a1cU 0xac0ca0aec4ac42c827106e828646842e150ed2a86420fea106e61d914c482222485c4bb2a1900c30481b8a6754301287460372f0ca68204e2ca06de9a14d0842208a4545b3aa18813e2141b78965342016de183805441221110c10a088c04a034007e10a) a1cZ)
 (a1cU 0x19419008dd9459d9e1461d0c50c948c502a5e194d084181c40dbc34a9a010b5e44198a7654312069a60352f0ca86204c8ca06de9a114c841ad8a84c5b3a9a100b56141b689754320166a1838054212110c0c40a0892049034007e0ea) (a1cN a1cZ
 (a1cU 0x1405606557462637837132561243410ab8675430218be2a18034051210c0c20a1094064049030807e02b) a1cZ))
 (a1cU 0x21094055d9591e1d481d18e54d0c5908c84226dd950c84130c8144dbb2a1900a619018a79653421042110514f2ca68402842206ae59d50c84130b0155cb3aa1900a61601b7a695342104208856f4d2a68402841105eea1950c480ce9413dd432a188119d2819ab6854312033a285356d0a86204674505e6ae10d484138064533dc29a0902410c2a67b85341024821838094110c0a109406404a032007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x2406506856474756872315364322110ab9674532018a42a18034211050c0c40a1092060849034007e02b) a1cZ)
 (a1cU 0xcaeeac0ca0eac4ac907270488624462821350eca8642104a106ea1d94d0085ffa40cdc3b29a1083922418ba7653410280c303350eca68420da4522e259d50c841620a0dd43b2a19083ee0d0ab876543120740183811405221140c20a088c064051007e10a) (a1cN a1cZ
 (a1cU 0x10347486365370654783165432125210a86975430218ec1a1803411221141084c209088c064031007e02b) a1cZ))))
 (a1cU 0xaec4e0ca60c4ab1282cce4912e46282642681512eca648203864122a5d9504c8067481454bb2a09810ce9019a8675423101b1089350cea8462025610a6a19d508c044ac20dd3c32a19080f1602ba7865432011e2c0374ed0a684203c1122ea19d50c4805b2215d433aa18810b6441ab7865423101de50556f0ca846023bca061ea594d0840748c443d4b2a189007718287a965431020ee303350eca864201905222e5d94c90406b8a245cb3aa09180631428b9675412030c628330d4ea86420394342e9a5d4d08406b0645d34baa09900b50c2ba69754130216a183821411140a409086204c007e308) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x233c31aa394282c31a93229309a190885cbb4229810c8c250a68975340218f41918094032111210c0c10a2094088464007e04b) a1cZ)
 (a1cU 0xce4900e68e08ca8c70ec4ca86a224a4261712cea80264fa700aa619d50408df4e00c34bdaa01893c2844a967b543021784891356eca86402fa4c222e9d9508c41f49824d45baa0901bc228168ab7542130784305421241110c40a209084842821c007e10a) a1cZ)
 (a1cU 0xec6860a4eaf040e8cce68ca2a4c826421350eca68420be68226e19d4d084173500b4c3d2a1890307841b8a765432105f2a21516cea86420b99406e25e94d048183a20c5b53aa190830728196ba753421060e303805241120c409106084a02901c007e10a) (a1cN a1cZ
 (a1cU 0x685650648038746477456415323122109a8674530128ea4a1841405211121082c10a209086401c007e02b) a1cZ))
 (a1cU 0x638065284739605864774356873451213210a679854130248b1216ed12a28064915122a259d40904ccf1825cc3b2900a199e302a987653210432e60370d2ea284065e4a22e5e1948050cc79415cb43a9810a12c281b967851430244a49150ed2a0284673c912e19e54c049101120d34c3aa0819225190b789651024339e3054d12ea064288086069a1e550408cbc8a853cb428120998f144a6978503124258283803441211084c20a409081c007e229) (a1cN (a1cN a1cZ
 (a1cU 0x16036065367467138574534241221508a6b74531208a61a18214091110c0c40a0290462049034007e02b) a1cZ)
 (a1cU 0x1d8c1851dc19452159951e0d550848cc48225e994d008600c40d43db2a18903a7481b98765340216d6882f750ca86402e90c0669da150c8059d920b3d4c2a189030e15089b67534012560283821441209090c10a405203041c007e0ea) (a1cN a1cZ
 (a1cU 0x746065573207647546438125343216109a8765432018cc2a1809405241120c20a108c060254019007e02b) a1cZ)))
 (a1cU 0x35676742706530437665498275412153210a897654213038b805512eca86240713005e6a19508c40a7c223cd432a1098151842798a65431022250837152ca684204e9122e2a594c4900cea215d44b2a01891314417b9a6541230386503572eca824605e0942ae5d94d0840c412455cbb2a010996524198ba65413203843093174ca8246070460662dd94d0480e00a4545bb298a101bf1448ab7654103237c283441221110c08a409206041c007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x28ca0c80ac8eaca2ea64c482626414412051110a0c08a209408906025202c007e00c) a1cZ)
 (a1cU 0x7367681503610357865485474512234210978a64531208971052f14c8a620512e2066a1d950c841f73014d43b2a1900bee601b69785431205de8856d2f0a86204bbd105ea5a150c4817c9213d4b42a18812f9241879a65431208943050f34ca862051286061aa5cd50842248a443db4a298903a914287b694531027522838114212090c0a209406405101a007e1aa) a1cZ)
 (a1cU 0x1d95619c41449c1ce1951cc988c510d884262dd94c0509ce281544bb298210b35444a89765302416128854ed30a80246ac110629e594d0805d3944453cb299200b9a2848a9765342016f8491152eca64802e98911aa5e150840dbb120bcd342a180933f14869b785410326502858114052090c0c209406403021a007e16a) (a1cN a1cZ
 (a1cU 0x1506265053674716782342363154210a89765431208d42a18212051110c0c08a1094064052048207e02b) a1cZ))
 (a1cU 0x605763360495764782793848245415232110a896754321050aa114d30ea824609bd40a9e61950480d22a80d3c4b2a1890288488a789654021350e903512cea82640964c12269d94c4900e918154c33aa10819c9301a86975413204f852152f0ca846209a8a12a5a1d50840ce6940d4bb42a118815f2448967a5421304c648550ed2a842065609065e9a14d08412f8a4534bc298a1024014496a785312403282854f0d2a802465c05065da294d048141064533cc2a099025f0c4a76895421033021838094112211050c0c408a034007e2a9) (a1cN (a1cN a1cZ
 (a1cU 0x606507546648737548653415323122109a8674530128c04a1811405241121082c40a209086101c007e02b) a1cZ)
 (a1cU 0x18819594dc10dd945a261c84514c90c482a25d950c805ec420dd3c32a1881429601b978653421083e4830f74ca86024ff8606e25d94d08419d0a0dc3d329a10835b0c8b8796534120554183805411241120a109088c062054007e0ea) (a1cN a1cZ
 (a1cU 0x303a1b3022bac39a33b2a28a11909908453b4a29810c5d25087a964350128ba311841403205121090c10a205402c018807e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLLR : E19B.Tree :=
  a1cN a1cTLLLRL (a1cU 0xe0ca80d0a86090c6eaae84d06f0d2a8642644221530eca86420157012a61d950c4802ae0154c3b2a1881055c01a8967542310075089512cea842600ea10aa259d50840c1d420d3c4b2a190805d488a879654321008290950f2ca8624010520aa1e5950c40820a40d44b3aa190804d448a987654321007a889530eca862400f510aa61d950c4081ea20bcd432a190803630479a8654312006c604f350ca862040d8c062de59508c402194245bcb2a10980432828b796542103086502d512e8a642016c9426dda1508c40179224dbb42a109802f2429b76854210305e482f152ca6842015c621e2a5950c8401f8c23c54b2a189003f18278a9654310207e302d152ea68420170521e2da5508c401e0a23c5b4aa109803c14278b69542103078283411241120c40a201c007e407) a1cTLLLRR

set_option maxRecDepth 100000 in
private def a1cTLLL : E19B.Tree :=
  a1cN a1cTLLLL (a1cU 0xe0ca812ca86e8ea6d0610ca84b2e30c93042246421512eca64820056412a25d94c85000ac81544bb2990820159018a79652341002b10914f2ca4628005620a29e5948c4100ac40d4b43a99208019604a9687532140032c0552d0ea64208065806a25d950c8400c2885c4bb299208011504b8976532140022a05712eca64208045406e5da150c8400a2285cbb4291a08010444b976852314002088572ed0a4620804110629e594d08400c14445bcb291a080112848b79652314002250516f2ca46208044a066d9e14d08400a1244db3c2992080102449b67853214002048536cf0a64208040905e269950c840078c843d4b29a10800f18887a9653241001c3090f52ca6428003860a1ea594c8410070c0bc534aa190800d15079a6853421002e290f34d0a64820030511e69a14c8500060a13cd3429908200c141976a854321002e1a10ed52a684200343225daa148d040060624bb542918a000c0c2976a85231040181838114210c094064007e506) a1cTLLLR

set_option maxRecDepth 100000 in
private def a1cTLLRLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4133832832b9aba34c239a9a10a099084c53b21a80947f148a879645301290e1a18054212031110c0c10a2094064050807e04b) a1cZ)
 (a1cU 0xec60860ca88ad0e470eae70ca42842c621350cea804630b280ae1da550c049fea245c3b4aa1081bb2441a987653204183c505530eca62409020a069e619508c05c60c85bcc3298210c19184b7a685432107c42916f4d0a80642c5051299e254c50097086253b4c299020b1e0c2b86795301245241838212031110c0c08a049406404a007e18a) a1cZ)
 (a1cU 0x1d9011c609d94159c4d611aa5a1d4c84c9042a61d950c80546440dcc3b298a10275604ab8765403123fcc03730cea6824085d122e619d4c5081152225cc33aa0811a0b4418b9675324103e0489370cea6428064090a2a59d50c840c7920bc5cb2a18901f718887b965421303f0304f350ca860427d460626dd950c480f78a44c5bb2a109819214289a76543012322283530eca68240800322a25d94c50812406254c3b2990a020a0c2a98765432103fe1838054112090c0a2094064052007e269) (a1cN a1cZ
 (a1cU 0x67847053606246783842554123231150968a74350218bc1918054112031210c0c40a109084a034007e02b) a1cZ))
 (a1cU 0x380b1032a3b40a9a33c2c234293a29989108544bb29a0901cec02a897653410239d802f530ca8624046a209ea61950c4088d440dcd342a189011a442b9a68543102234882f712ca68420794a09ee2594d0804f2940bdc34a9a1081e42427b8695342013c84835172ca6842079060aa2e594d0804f20c0d45b4a9a1081e5142a8b695342013ca2834112410a0c40a109206081c007e1c9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x667408546370763457245133152120976a845321092c1918054412111090a0c10a209405204822c007e02c) a1cZ)
 (a1cU 0x90ca0c64ee0ac8850ad0ae6a624846221530eca8620514300669e1950c841f8140dd3b429a0903f0241a79865342108943112f50ca86420eb8606a259d14c842250a85bd3429a0903ae141a76895342105f01834112051210c0c20a0894089064007e10a) a1cZ)
 (a1cU 0x1595c81509e1195a11cdce510c498c4482a25d950c841dc440dc4bb29a1083b3481a9b76534012588603530cea68024b40906de9a150c085d00a0d34bc29a1083aa0c8a96785431025b61838054412110a0c10a208c050834007e0ea) (a1cN a1cZ
 (a1cU 0xe2ae8eca0ca8c82e90e6c84a2646421803441209120c20a109405044902c007e00b) a1cZ)))
 (a1cU 0x506780476570654582366478393827124321109a7865423101d510534f0ca846023aa20669e1950c84073c284d3c32a190809e8429a78654320113d083734eca8642033d422e29d950c8403e2815c53b2a190087c501ba8765432101be891750eca8624030d10aea1d950c40861a20cdd3b2a11880fe3048ba765423101f8605174eca846023f0c066de99508c40809424dbd32a09900ff2829b7a65413021fe503570cea684202e4522ea19d4c9040640a255cb3aa1098072142ab9675421030e428336f0ca864203203222da5d508c407c0624dbc32a099006d0c29b7865413020da183809411240c209404c032007e328) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x39a032ab8c0329ba40c230b2921191884c53b1aa09049190298a76354102923203750cea6824124580aea19d4d040a48b00cc3b59aa0904782429876b3541028f04834f16ca682411e060a9e2d94d040a3c0c0d33dc2298904900c2a67b84531029201838094211110c0a409208906105402a007e14b) a1cZ)
 (a1cU 0x1d959e019518095d61d0dce08c490904c426a19d50c8060a500dc3b4aa1810adf441a98765341026f05034f30ca86420e74642de6194d0409688c0dbd342a18812f6141b76895342015c61838212051110c0c08a109406404a007e0ea) a1cZ)
 (a1cU 0x1d90d5ce0121c1950d1d9d94944490c482d9e614d048196e0453b4c29a10832cc0178b96534120657203570d2a68420cad805ee5a94d084195120c4dd329a09032a181876ba5431205fc1834091410a0a049208c064051029007e0ea) (a1cN a1cZ
 (a1cU 0x33b203a3132ba0329a11c29920899288544bb29a10847a448a86975430218f21a1803411221141084c20a409084c031007e04b) a1cZ))
 (a1cU 0x2ba02394302a39a43b3c2c94322b099189084c53b2a190825990889a76543021393203512cea64820949412a259d5048c104281544b3aa0981203501a978653142049690950f2ca6248096920aa5a1d5048c11ca40c534baa11882572848b6975412032a850314ed28a64209589422d9e55040c908920cd3b42a1890248148a97685312404a228512ed4a80642684506699e150c841268644c353a989201ab0c28967a5403212d4183821405141088c108c064032007e249) (a1cN (a1cN a1cZ
 (a1cU 0xd0c20ea8c42ce1068cea6a46286842a18034052211110c0c40a109084a034007e00b) a1cZ)
 (a1cU 0x32832b421822bb1233cc1baa1189188a8543cb2a00993ad850a978654103279108574f0ca84603039812e5e19504c82051225cbc32a1018bae242b97865420138104830f34ca684210406221ee5950804e078c0dc4bb2a1890349148b897654132069e289712eca80246a80506e1e5950c085f10645c3cb2a1018b0f0c2b87965420135ec183803411241108a049208c062054007e1ca) (a1cN a1cZ
 (a1cU 0x5648305628546748873524311653210a98765432108ed0a1805441211108c02a209405204902c007e02b) a1cZ))))
 (a1cU 0x2b1bb242b403a9202a1c3b3a944a198a10908534c3aa19008b0c01a78965314201589094f12ca6428029d20a9e2594c409053240d3c34a9a0900ac448a786953124014e8854f0d2a602482991062a59d4d084033184454bb2992080663048a9765421030c060312d4ea64820210a1225e994c850037141453cb2a009186c2818967a53421010849112ed4a624801b890a29da550408c36120c3cd32a189009e190869a75324101463090f34ca840262586061e5a9504c804f0a8434bd29a1080a31488796a54021312c283441205111088c20a401c007e2c8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xca0c4ca0ae6cc6e9084e842662a84218052111090c0c02a2094064052049007e00b) a1cZ)
 (a1cU 0x188158195861d0d4a1d20d9c4d510c8842a5a1d4d040a1b440dd43b29a010c325019b76854321082848334f0ca86204d5c606e619d50c409810a0d5b3c2a18903620d0ab6785340125801838094052210c0c2094089064051007e0ea) a1cZ)
 (a1cU 0x19418811d599d14e151e1c990c844d4842a5da14c108563c2253cb42a0118ac9842b8976542013590903356cea86240b14c22ae19d50c0495d92455c33aa00992c124298b76531420540309316eca60248af8606e61d9508c414e0625cc3b2a10982b50c2b9867541203574183841403221110c08a048a05402c007e16a) (a1cN a1cZ
 (a1cU 0x5105606537462617875423464132150b86975430218dc1a18034211110c0c40a2090460849034007e02b) a1cZ))
 (a1cU 0xcb012e40cea8e86ac8b0c6a50e824662421530eca86024746406a25d95048c114a81544bb2a0981228501a876954213030688550ed2a840625bd10669e194d04810c9444534ba992082272848a79654302141a50314cf2a846204fc912299e5508c0490120d43cb2a09901a51848a7965412302f830534f0ca824604a86069da25504c80f18623d34c2a09181750c29a6785412302501838094051210c0c2094064029007e209) (a1cN (a1cN a1cZ
 (a1cU 0x8ee6086ece0ca4ca8e4ca642482a261441211121084c10a409088a06021c007e00b) a1cZ)
 (a1cU 0xac0ced08a0cea890e630ae6864264a241350cea68240e42806e259d4d0841f8a20d5c3b2a18093f2281a8b765340126e0303314ce8a6420fa8542de9a14d0805888a0d344ba9a1083400c8a6897543102598183811241121088c20a049406104c007e10a) (a1cN a1cZ
 (a1cU 0x617756012058236547843354241263109b8765431209102a1809411241120c20a108c060454018207e02b) a1cZ)))
 (a1cU 0x1c11941951dd58c19495e0920d1848cc9044226d9d50c8409b48444db3aa19081359018976a54312026909130ed4a802464ce106ae5d9508c409b30255cbb2a1188135601b79a65413202689096f14ca820464cd205ee1a95084c0991213dc352a108193124198ba65412302643053174ca824064c4605a2a6d50c8409806834c5d2a109812f0c2a987654321025a183805421140a208c064051028807e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xe4cea60e406eca88ca8a262c486420f152ca68205256206ea1a54d004a4aa20d5bb49aa00949524187b9635410292a3038414112090a0c04a109206205402c019007e08c) a1cZ)
 (a1cU 0xcc0a4ee70ca0ce86a708b0e462a4882421530eca68024e35206a259d50c409c6a20bd44b2a19084442908a9765340127c8503152cea86204fe8906269d94d0049fd0c0bc534a9a09044414889a675431027c82838414092051110a0c10a206401c007e10a) a1cZ)
 (a1cU 0x10ae0caacf0606eca8e70e6c862848424214f2d0a68240d3a106e5e194d0841a7240dd433a299083693108ba675341206ce603370eca68240d28a06a2d9d4d0841a50a0dcc33a1a9082f90c8b98675342105e6183841411209120c04a108a04c034007e10a) (a1cN a1cZ
 (a1cU 0x6865038477064556445764513213221097a864530219023218414112031050a0c20a109086401c007e02b) a1cZ))
 (a1cU 0x389b38131b28b83291cbc23422aa12099084dc3b2a1908262a049b8765431204c5405370eca8620498a8065e9a150c8412ac224bd342a189025584297a685431024ab083734cea86420989412e699d50c481312815cd33aa1881262501ba7684532104aa88974ed08a624095510ae9da114c4092aa20d5cc3229908255284ab9864531204aa5055730c8a6204954a05e6e1950c8412a8c23cdc32a189025518279b865431024aa30370d4ea684209d8322a61d950c8413806254c3b2a18902700c2a98765431024e0183811241120c209406104c02a007e2c9) (a1cN (a1cN a1cZ
 (a1cU 0x76206506543684757657245133211240a687b5341208ac2918112411090a0c40a208826045101c007e02b) a1cZ)
 (a1cU 0x10b9942832a3b09c429a2c3b1aa2090904bd4329a010bc9841a97865341026e6c03730cea86024b91105e62d94d040960940c3dd329a08141c18189b6753402151e283811441221108a409206104841c007e0ca) (a1cN a1cZ
 (a1cU 0xce470c0caa0e8ce4c90aea8262486421841409211120c04a209026404901c007e00b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLRLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x67560656054713784836513254432120a96785430128ce1a1805403221141090c20a409106084c007e02b) a1cZ)
 (a1cU 0xcaacf0acc104e8b0e64ec86846262428134f0ca864030b2206ea1d94d048218a80d5b3c2a1890411241ba87654320160030336ed0a68240d4c5226dda150c0494f8a0d4b43aa18903ea0d0a968753401262e183821411241084c089108c062054007e10a) a1cZ)
 (a1cU 0x737063505266473576473822451141320789a654102354f103750eca82604a99812e29d9508c0552a823d44b29a1082982488a796531240520484d36f0a68402a90521e2da55080c54e0a13c4d329a0902a30c8798a65421035441838114212410889048c060254032007e12a) (a1cN a1cZ
 (a1cU 0x655760457057635746732431321412096b785430128ca2a1421241111088c40a029208846101c007e02b) a1cZ))
 (a1cU 0x10c8a06aecac8ec04b090e4aec8426286421350cea820468468061e5a94c50810842243cb52a0811952841b97a65341203ca91172f4ca802466bd206e5da94d048107a245cbb52a009199f4418ba965432102785111752ca624804d0a0aae259500c488a940d45cb2992081aa184a8b965321403b8304f172ca86024654606a2da5508c40f00a2545b4a990a020414278b69543012336283805211140c08a406204c01a007e209) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x660650617474368513143523524210a97683542109304918034052111210c0c08a409108a062054007e02c) a1cZ)
 (a1cU 0xca0c8c04e6a8eae4ce6c6248a2486218114092050c0c409028a052034029007e00b) a1cZ)
 (a1cU 0x6068420572657643786449875432131120a89765423107aca094f2d0a68042f21122a1da550804de2a20c53cb299200b632848a79654203159250534f0ca64028cdca0669da15080c59c9214d3b42a1009ac824187a965324017b23090f52ca64280f5c6099ea254d0409e786453b4c2a1018bc90c2a769854201379c183805441203121088c209406102c007e1aa) (a1cN a1cZ
 (a1cU 0x60654576657840743786343152321210a798653421090a291809411205141082a209108c064052007e02b) a1cZ)))
 (a1cU 0x4cf0a6af0ca0ce60eca5128cf3064828648221152eca4286032e212a25d9448d0065c414c53b290a1807f8818a967521430197089512cea2468032e10a6299d4850c03fc20dcc3b2a11880cb490b9a76531420196909750eca628401fd206e619d508c4065a285cd33a98a100cb444ba8675314200fe883370eca4826032ca226e9d944c9006594155c3b28992007f2819b867524130196491374cea2648032c90aae19d44c9003f920c55bb2a19080cb190a8b76534120196311316eca864201fc6062ad9d50c840658a8545b3a9a0900cb14898b675432100fe283811421240c40a046081c007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xcaac0c40cac84eae8842628646a214112091410a0c04a209108c064052028207e00c) a1cZ)
 (a1cU 0xc60d0a2ad0808e2cc8f06ea82a4466420d4f30a86240f46109a9e6150c409e8c20cd43b2299083ec6029a8764532017d8c036f30c8a6240cd110ade61914c4099a220bd45b2a189035b2827a8b65431026b65030f34ca862410f060a1e69950c40a1e0c0cc5b3aa189032d14298b6754310265a283841411221108a109206404a01c007e18a) a1cZ)
 (a1cU 0x3b2a83943b42293b0329c21898a12319084c3d32a009935c881a97864512306b6c0572f0ca84206d698065ea1914c481a9a844bd4322988134b5019b67854132061a48936cf0a82460c3890a6d9e1500c4976120bcd3422990832d14878b69451320668288f34d08a0642c74505a5ea150c481a10644b3d42289903460c4897b654312067a1838094112410a09208c062054030407e1ca) (a1cN a1cZ
 (a1cU 0x2c032833b3aa2b9b42399a0910a18904d43b2a180947e901ba8674532018de88316f2ca860431fca06ea1d950c8423c0a454c3b2a189046a141b86a75432018b61838214051110c0c10a089406404a032007e0cb) a1cZ))
 (a1cU 0xe6c0ca8c0a4e6930eaec904b0c682a46422152cf0a862409bf00aa59e150c40937e00dc33caa190822d442b867954320145a883350cea68240948c0a6a19d4d040929180cd343a9a1081a32829a687534201346502f314ca68420954621e62994d08409d0c13cc5329a10093a1817986a4532104ba2a0f30d4a68420698509e61a94d0804d30a0bcb452a190824f0c27968a54320149e183421209141090c10a409204c007e209) (a1cN (a1cN a1cZ
 (a1cU 0x860370654765617282732345415213098b765432108a62a18054211110c0c40a1092060848234007e02b) a1cZ)
 (a1cU 0x8f0c2ee0ca60a902ca912e64a2c68644214f12ca86042af2122a25d94c8501b24215c3cb2a0190abc444b98765312406c888574f0ca80247034a06e5e1950c085e59245cbc32a1188383244b97865410236ea4832f50ca820470346069e61950c841c18a453cc32a0190bcb144a79865401236ea283803421241108c40a209106041c007e18a) (a1cN a1cZ
 (a1cU 0x686206550726683474357534214311209a6875340128e4191811405241121082c08a209406104c007e02b) a1cZ))))
 (a1cU 0x4176062573076167845754389852335241210a97865432101c110952f0ca8624038220aa5e1950c40870440d4b43a9a108068844a96875341200d108552d0ea682041a2106ea1d94d0840712825d43b29a0900e2502ba8765341021c4a03750cea864202f1112ea19d50c4805e2215d433aa18810bc441ab8765342101c2609570eca68240384c0aae1d94d040870980d5c33a9a1080c5244ab86753412018a485570cea6820431490625e9950c840440c244bd32a1890088182897a654310211030330d4e8a642037834225e9950c8404106244bd32a18900820c2897a6543102104183841411220c209105402c007e328) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x70657483042755846936845631312120a97684352019164918034092111050c0a409108a062054007e02b) a1cZ)
 (a1cU 0x8cca0f046e0ca8b0c84c870a462862421530eca864210e7006e9e194d0805b6140cd3b42a1810b6c241b7a865432016d83032f4d0a68042db0506a61d914c841a3068544bb21a9083460c8a7698543210568183411221141084c20a109088c064007e10a) a1cZ)
 (a1cU 0x33aac39b039b13b18239932a10a1a0a9083c4d3298812301881a79865423105f6a0950f2c8a0462bb1142da1e54c1085752223d4c32a19083003087a9865421305fe60536cf0a68024bf8921ea5a15080c57e9213b454a9a0902f10c8678a95314205f01898114092210c0c4090452034028207e14a) (a1cN a1cZ
 (a1cU 0x6c0c40ac6ea90d0e8ec4a2488624261803405241090c40a109085202a01c007e00b) a1cZ))
 (a1cU 0x121d95d6188195015d994c9d21ccc8450c48226dd950c4811ec8444dbb2a109816f901987a653124034d10514f2ca806244ae206ae59d508c40b7300dbc352a18901a2448b786a54132034a8896f4d2a820644a9105ee1a54c49011e1213dc34aa190096524189ba65413203703093174ca82046598606ea619508c411d86245b53a990a023a0c2a6b795402134701838214090c0a049406405102a007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xc2caa0c6e0cea8ec6e28468a84262414052411090a0c40a029208906101c007e00b) a1cZ)
 (a1cU 0x3b1841a3033a193b232a29bc892a2909883c4d32988123fd881b897653142079aa09730cea60842b9d112a59e150048d93a20bd44b29a0903c42889b86753401272e49134cf0a82064ef4909daa614d08418f8a43b54c2992082e414487a965312405282858114092210c0c409046023401a007e14a) (a1cN a1cZ
 (a1cU 0x77640583747650654837654231132210a86975430129141a18054112211030c0c20a4089054030807e02b) a1cZ)))
 (a1cU 0xe0ca80a6c8cf0a6acf10acee906642482241512eca842606bb00aa25d950c408d6e00bc534a9920813284478a69532140293084f30d4a8420644a106e2a594c4900d62415cc532a090194c4819ba764512303405215730ca8062467ca066e1a94d0480c61244dc352a0091967241a7b86531420356308f572ca802645a86069eda150c480d50a453db4298a101a91447ab69540132350283441221110c08a408a06041c007e209) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xce0c608ccace8aea64268a82644218094051210c0c10a209406404a031028207e00c) a1cZ)
 (a1cU 0xaf06c082ee0ac2a6908e6ca88244d06421530cea86420eab00aa619d50c805d5600b3c4da299083a98426789b45320175308350f36a86420ea510aa1e6d50c805d4a20c5d3b2a19083aa3028ba7654320175460314d728a6420ea4a0a29ae514c805d4940bb55caa19083a918276ab9543201752303421211140c10a409204c02a018807e18a) a1cZ)
 (a1cU 0x19e5c190c1951d58e0d95e0c94d044885021da694d0085cf420d4bc32a1810b74601b98675430125c6882f316ca86024d80a061ead94d0481ce8c443dd32a1810b9c18169b78534021594283811441221108a409206044901c007e0ea) (a1cN a1cZ
 (a1cU 0xc4e0c4cea0ea86ceb0ae8a6288624241821441205110c08a109405204822c007e00b) a1cZ))
 (a1cU 0x8e0ca0cea4e90a6c2ad08f2650264a84621530eca86420a1a40aa61d950c80543480dcc3b2a190826f442b98765432014de88334f0ca862409b4a0a69e1950c40936940cdc3b29a1082132429b8765342014264836f12ca862409a460ade25950c409348c0dcc33a29908279150a8976543210452285512eca864028a4506a5e194d0841310645c3cb29a09013f0c2b879653410227e1838094111210c0c20a1094064007e209) (a1cN (a1cN a1cZ
 (a1cU 0x726765506470874462654413521332109a8764352108c2611841405221110c20a088905402c018207e02b) a1cZ)
 (a1cU 0x3a9338b8321820abb2a49c12a0b1a99108544bb2a19082a7841b987654312054e88374f0ca8620509ca06e5e1950c8420d120cbd432a1809427181a7986543120834283811421241104c40a209086101c007e0ca) (a1cN a1cZ
 (a1cU 0x303293ab343aa029bbb21a190a9908a04c53b29a00945d148987a64530218c81a18214112051030c0a4091088862054007e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLRL : E19B.Tree :=
  a1cN a1cTLLRLL (a1cU 0x122e4c10680ea850ca70ec32685104c8ea68242150f2ca8462012e212a1e595084c025c41543cb2a108184b881a876954231009708950ed2a8426012e10aa1da550840c25c20dbc4b2a118804b484b78965421300969056f12ca8420612d206de1a5508c4025a225bc34aa109804b442b7869542103096883730eca86420158c22ae1d9508c402a18255c3b2a1098054302ab8765421030a860336f0ca684200cca226de19508c400e9424dbc32a109801d2829b78654210303a50336ed0a684200cc9226dda1508c400e9224dbb42a109801d2429b76854210303a4834f70ca684200cc6229ee19508c400e8c253dc32a109801d182a7b8654210303a3034f6d0a684200cc5229eda1508c400e8a253db42a109801d142a7b6854210303a283811441220c20a401c007e407) a1cTLLRLR

set_option maxRecDepth 100000 in
private def a1cTLLRRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x6064635875674049584765431223112097a685430219142a1805441203121090c209088c061034007e02b) a1cZ)
 (a1cU 0xeca0c80ca84d0ea6ec90a90e682442a621350cea802470ba806e259d50c04a12a2454c3b298a103bf284a98765321048465036f30ca60842f30612de6194c09060c0c15bd342a1890359148b7a685304215fe2896f4d0a60284aa850ae19e5500c49480625bb44a988212eb0c2b76895310246561838092211110c0c04a029406404a007e18a) a1cZ)
 (a1cU 0x576065065747586136948291827312424130a987653412050d111512eca862048ca206e259d4c5081432225cc33aa0981232441a9876541320502509730eca8246075ca0aae1d9504c08ea140d4c33aa0990275244b98675412304da485570cea826049ac906e25d950c4813a8c4544bb2a109826d18298b765431024d6303712cea86240a04522a259d5084c0eb8a14c5b3aa18811d4141a89764532104ac1a1512eca68240864322e619d4c50810c86254c3b2990a020e0c2a987654102341a1838054212090c0c10a2094064007e2a9) (a1cN a1cZ
 (a1cU 0xacee6cc0e840ae6ca8c4e2684a482261803405241108c40a108a04903201c007e00b) a1cZ))
 (a1cU 0x3ac3a432a8338832a18a43cb4290a1b19108454b3a9a1081fd848a98765431023f7083712eca864207f9406e61d950c840f8224544b3a989201ed442b98765403123d888334f0ca648207cca122de594c8500e2941453cb2a09019b52818b9675324102ac489370cea6428048490a2e59d50c0488b120cbd432a11881f718487b965421033ea303152eca8642079032229e59504c80f08623cc532a09181de0c298a765412303ba183809421205140c409206102c007e249) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc02ccae0c28c6b06e868a4248a6241805409221141082a109208c06405104a007e00c) a1cZ)
 (a1cU 0xa0a4906aeca90ce0f08f30c4c846262241530eca86204ffd806a61d94d0049f9a20cd3c32a18813f324187a9653401289c3032f50c8a624112c542629d950c409da0a0bcc5321a90844b0c8897a65340127681838114212051090c0a4092061054007e10a) a1cZ)
 (a1cU 0x1941499c15cd996119cde10848d10c4842629d90d4481e8c244d43b29a081384841a8b765340217a0a036f12ca68024d2520629e594d0841c5140b5c4ba9a08133624189a67534120594283809405221140c108c06403101a007e0ea) (a1cN a1cZ
 (a1cU 0x33831832b22b93a341ba118aa0a909854c3b21a810c87908a86974530218da1a18034211050c0c40a2091060849034007e04b) a1cZ)))
 (a1cU 0x6104736763458054682783159682352341210a76985421301630854ed30a842062c6106a5e195084c08330154bc32a1081906601a698754321020a8914d12ea8426041110a9a25d50840c82220d44bb2a11880e2304a8976541230118605512eca82406230c06a1e59508c4070942543cb2a091808b282a87965412031165030f52ca684203806225e299508c40430c253cc32a0918080182a79865412031003034f2d0a684202145229e5a14c90405e0a2534bc2a0918084142a69785412031082834ed30a684202283229da61508c40628624bb542a10980890c2976a8542103112183809411241120a209404c007e328) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x300bc03a9abb239b2b240a89a1211908544bb229809493501a97865431208f850352f0c8a62411749069e5a10d4842490a4544bb2a189048a141a87965431208c81838094112051410a0c209108c064032007e0cb) a1cZ)
 (a1cU 0x2191c9811d95a1c81950e0d5d44c8d048429e61950c085e0c40dbcc329a1083fd481ba8675432016ba60374ed0a684210f0922e9da150c4820d920d44b3aa1881375141a68795431027d21838114092410a0c04a208c054031007e0ea) a1cZ)
 (a1cU 0x1d880dda1d159a1141951609d4c508484c1e62994d0085a4440d5c3b2a1908323601a786954312068a883174eca86042c08c065ade150c049988a0bc354a298903460d0968b7534012566183841421209090a209045104c034007e0ea) (a1cN a1cZ
 (a1cU 0x3283282b2a3b329b9c3a1a0910a1890454bb22918847c904ba7685431028e889174ed0a802651d510aade5914048e3e940cc53b2298094771489ab674503128d4289356ce8a046316850a25a9d504c822e06245b53a289184530c2b96a75402138ca1838214051110c0c08a029406404a032007e14b) a1cZ))
 (a1cU 0x19408dd996250d1da2551e61d8d0c48548422a59d50c48131c2454c3b2a1890158841b97865341204cc911530eca8426099d20ae61d950804ce2240dcc33aa1908247448a98675412304b0885730cea804266b51062a5d94c9041321424d43b2a10982652829a7865403123b2503350cea846209709126a19d5084c11f12145cb3aa009196b24197a865423104cc309136eca862046f46066299d50c8412b0a84c53b298a1024714489b6754203133c283809441205120c20a406101c007e269) (a1cN (a1cN a1cZ
 (a1cU 0x76564730716057665475112435234120b786a5430128a62a1811421241084c40a029204903081c007e02b) a1cZ)
 (a1cU 0x8402aca8ee0c4a8b06d0e26c62a6842416f12ca86024ee1222e1e5950804deca40d5bb429a00940a248ab76853104274e485314eca60842aec612629d94c0905888c15bd34298a103e3144a7b685320417cc285730cea86402aa0322a25d9508c05840625bc34aa00992960c2a79685312046661838052111210c0c08a408a060254007e18a) (a1cN a1cZ
 (a1cU 0xac8ec0c6ac8ed08f0e6a2864a462421805441211120c20a029405084902c007e00b) a1cZ))))
 (a1cU 0x449281bac12b3c229c323cc3b3cb1218908a04b53c2a11880c5904a69785423101132054d2f0a846022264069e1a5508c404bc2153c34aa1180897841ba68754321018ac1172d0ea8642022580ae5a1d50c80444b00dc3cb2a1908097482b879654320112e90352f6ca846202f8a12a5ed95084c04814154bdb2a1081890281a967b53421018e49172ed4a842602e890ae5da950840c5d120c34dba992080c7184879a65412301743050f34ca824062e86061e5ad50c8405f0a443cb5aa09180901428796b541203120283821441110a408886201c007e2c8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x20caf0a0b048d08646f0286ca4462281805403221141090c08a409206104c007e00b) a1cZ)
 (a1cU 0x1d1941d159c18d4a1591520cc85890c44269e1950c049cc1444d3c32a0091b77281ba76854230173448974ed0a8402707c9065ea1950c841cd0c44bd432a0118c1f182b7a685403217302896f4d0a82064ddc50ade61914048d9e868533cc2a00992b30c2b76895410235661834212031090c0c04a2094089064007e16a) a1cZ)
 (a1cU 0x3b2b43a282b2381c3b2a3b2189a11189084c3d32988122df88198b765304125a2a09730cea60824b3911299e615008c56aa21453cb29a0902de2889b8675340125b4490d72f0a62084b74909e2da54d0049658a43cd34298a0128f14489a765312045942838114092210c0c029406403041a007e14a) (a1cN a1cZ
 (a1cU 0x76464806540634787572325313152140b67985430218e89218032411090a0c40a048906205101c007e02b) a1cZ))
 (a1cU 0x18c1940559d5e10d9a1c8cd4a509060c5082a61d94904c1194845cc33aa0990231450b986753142045c88974f0ca642807f8a0ae9e194c4090ea140cdb43aa1881221250ba768501243442485370eca246088489069e2594d0840fa8c45bcc32892181c3184b7896521034368303512eca82046870542a25d94d00490f8a4544bb29820920b144a897653102440628350f2ca68240550322e1e5944d0808f0625c3cb2989201600c2b978650312422c1838034091210c0c10a0494064007e269) (a1cN (a1cN a1cZ
 (a1cU 0xcce8e0c8a0c6848cf0ea6a42686422a18214052031110c0c40a109084a034007e00b) a1cZ)
 (a1cU 0x4e0e6cace840ca8a8ed0e868a624226414ed30a68042fde1066a1d950c409fcb00cbdc32a188134a5017a9865432105de4a136cf0a86042a48905e2e994d0481f70c43c55b2a18813e5181789b654301260e1838414112211089208906045402c007e10a) (a1cN a1cZ
 (a1cU 0x23012b280b931b2bac3a09a91a320904d33c2a091848a842a9768452103915082f570ca860432106229e2d9140c4a420c24c5b3aa188145f14898b675413028a4289356eca8026519450a25add14c4822906444b5ba2899045f0c4a97b64510238ca183809411221140a029208c06405044a007e14b) a1cZ)))
 (a1cU 0x32c032981a2bab9a1423b132c2209910b0844d3b2a189015f90898a765430212b120350d2ea62840569212e5e195048c0a724154b43aa118094d481a96785412302c688570cf2a8420658910629a5d508c40af1424db43aa19009542818b6795432102c24a134cf0a8620458090625e9950c8409d8c4543cb298a1013a1848a79654123026430514f2ca824604c460625da950c840ac8a44d3b429892014f1428976a540321298283841405121088c10a206401c007e249) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc08ecea0ace706ae8ca248662484218094052111410a0c10a409206204c018207e00c) a1cZ)
 (a1cU 0x39333a02b02b23a3c1ab1cc12a189908904d433a9a0093b1848a9867532014725083750eca684031212226e1d94c50821912255c33a98120c312428ab76530241804305136eca60429018606ea19d508c42230a255c3b2a1098305142ba876541023634283530eca84602fac342a61d950c841ce06454c3b2a10982d10c2a987654021379a183805421241108c02a208c061054007e1ca) a1cZ)
 (a1cU 0xaec0caa0c6ecf0a6708e870c628482442150ed2a82640c921129e1a55008c5974215cc3b29900a38d481b987645312071852134f0ca64082e28a0ae9da150c085c31245d3b42a009938824297a865314026e23092f50ca60428dd0606de9a150c805c10a45bd342a01892d0144b7a685402136e0283841403221110c08a048a06401c007e18a) (a1cN a1cZ
 (a1cU 0x76508747581057665454643216322130a697b5342108d2291811421241084c40a028a05103081c007e02b) a1cZ))
 (a1cU 0x43b31ac3b832a02ba1a41b2bb2c2189091084c53b2a190825f90889a67543021303203512eca6248097940ae259d504c08bca80dc33caa189027a450a97685430124e288336f0ca826405fca1229e594c85012e1414d343aa101896b2819a6785413204c048914ed2a8046258890661e9950c481210c4543cb2a099024f184897a653124038030550f2ca806426f86061da6950c8412686444b53a98a101730c4a76895413202d4183809441121084c109406202c007e249) (a1cN (a1cN a1cZ
 (a1cU 0xacec6c8e60e6acca8a704862a284241803241121088c40a048906205101c007e00b) a1cZ)
 (a1cU 0x4328393a41b032a2ba31b143a118a8989054bc329a108422881b7896534021790903314cea86240b14c06e619d50c805c1920cbd342a1890419141b687954320174c1838054212110c0c40a088a051034007e0ca) (a1cN a1cZ
 (a1cU 0x33aba3032821bb2b22c1b9a090a9118854b3c229180c79844a96784520318c908574f2c8a0625235212adda114c8423b12455bb4228109c83241b98a654203191e3054f72ca80427208606ea19d50c806470a455c3b2a1098469142ab9765421038b0283803421241110c04a208c06085401a007e14b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLRRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x6ea0ca0a4ca512ea90c8e8c242648621809411241120c04a028c062054019007e00b) a1cZ)
 (a1cU 0x1d8d8085c1a0c4de15951e10908554d084225e994d048219c40cc5bb2a1900be5501a689753412052488314f2ca86403028a062a59d14c841d492835cbc29a08137b24169b785340125cc2838214052090c0c1094064032019007e0ea) a1cZ)
 (a1cU 0x3ab028c11bb2b243829340aa20991b92085d43b2a18812c0608ba87653021457ec03714eca86420af9422e29d94c09055ea813543ca99200ab12446a897532104560482f34d0a60842ae8511e29a54c85015b0a134c53a992082b30c4698a75321405341858094052410909208c062054030207e14a) (a1cN a1cZ
 (a1cU 0x506575638027455838764126434321109a8675430218d64a18034052111210c0c10a2094064018807e02b) a1cZ))
 (a1cU 0x1c12181951949d81cd5611c9e10cc844c9042e619d4d04810f6015cc33a9a08121ec01798a654312043b104f314ca86204876206ea19d50c480e63015d433aa18811cc6017b968534120370484f72d0a682046e09069ee5950c841078c153dcb2a1900a0f18197b6a5431203002852f6d4a86204600506a1ee550c8409c8683b55ca9a0901180c276ab95341022301834212090c0a2094089064051007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x6776065747065364575324313214120a86974351208a6511405241121090c40a109088a06021c007e02b) a1cZ)
 (a1cU 0x2bb043a9b932b1ba832a3c21209190a1885433ca988213ce84269a78530124713083730eca62048f898069e6194c9005d2a823cc5329a100be128878b9653402162c290f350ca62840a58512269d94c4901710a1434dba9a0812ba0c8968b75304216201898114092211409048c06404a030207e14a) (a1cN a1cZ
 (a1cU 0x50577586467350654781361432324210a76984530128e81a1805403221141090c209088c064031007e02b) a1cZ)))
 (a1cU 0x1092ee0ca8c10a86a8f04850ece6ca246642212cf508a462039e21259ea11484c073c414b3d42290818e78819768a5423101cf0892ed14a8426039e10a5da2950840c73c20dd433a291880e7604ba8674521301cec05750ce8a420639d806e29d9508c4073a825c53b2a10980e7502b8a765421031cea03152eca86420398c222a5d950c84072982454bb2a18900e53028a9765431021ca60356cf08a64204389226dda1508c407c9224dbb42a10980f92429b7685421031f24834d70ea864204386225ee19148c407c8c24bdc32290980f918297b864521031f23036ed52a86420398322ddaa550c840728625bb54aa18900e50c2b76a95431021ca1838114412209408a05202c007e388) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x762046567740654427543121313260b8a96435012928191841421211088c109048a06025403202c007e02c) a1cZ)
 (a1cU 0xae70c04cecf0a410e6ca88ca8242866421530eca8426110b00aa61d950c841d4600bb4dc2a0990442884769b854213075110370d52a86421109222e1aa5504c81d4240c5d33aa09184423028ba6754231075060334f16a8624110892269e2d5048c1d4120b3dcd2a118844214467b9a5431207502834212110c0c08a408a054032018407e18a) a1cZ)
 (a1cU 0x2bb8320828b932a3c13423193189aa09044bd32a1890364881a8b765341206b2a0350f2ca86420b911062add94d0841af980cd33c29a100b30241897b65340215441838114412090a0c209405103042c007e0ca) (a1cN a1cZ
 (a1cU 0x65063064657257362487214354132108a97654312090120372f4c8a64031f5206adda150c0862f120cd43b2a18904731419a7864532108dc1838094051210c0c10a408a062054031007e0ab) a1cZ))
 (a1cU 0xe8cb0912ec10ca0ca8cae8706e26244a6421136cea862409c640629da54c90410ec22453b4aa1810977841ab9765413204e2c036f52ca68420875222dea59500c84bba40bdcd32992081b72847b9a65321402e4504f712ca860245c4a0626da94d0840db8a444db5298920172142a8b695403122e2283714eca864208e83226a19d508c411d06254c3b2a109824a0c2698ab543201470183805411140a088c06404a032007e209) (a1cN (a1cN a1cZ
 (a1cU 0xe6c0e2eb0c208a6ca84eca8426c84261803441221090c10a408a05043081c007e00b) a1cZ)
 (a1cU 0x640764565720654326784753125123410987a654013282d08552f0ca84207061806e25d94c50817fa8235cc3aa1810afe2487a9685420315d4484f136ca86420fd8621e2699504c820b8c24c35baa19082a40c8986b75314206881898114092211409048c064052028207e12a) (a1cN a1cZ
 (a1cU 0xaccaeead060ca8a90c6e28464682241803441209120c04a408905102a01c007e00b) a1cZ))))
 (a1cU 0x30a839b0343a1b2412bbc9921ac8c211a890853b44aa09180f7842a76895412031ef08372f0ca862403d980ae5e1950c4087b300dc3cb2a19080f3488a87965421301e290550f2ca842063c5206a25d9508c4077182544bb2a09180ed302a89765412031da60352ed0a846203a0942699e14c90406c1224d33c2a10980a52429a67854210314a4830f34ca684203886229e259508c40688c253cc32a09180d0182a79865412031a03032f4d0a684203285225e9a14c9040340a24bd342a109806614297a685421030cc2834cf30a8642027432299e61508c4061062533cc2a09180980c2a6798541203130183809411241120a208c054007e348) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x3303a9c382b2341229429a918a2118885cc3b29a010c8c288a89675430129182a18094032111210c0c20a0494089064007e04b) a1cZ)
 (a1cU 0x2ba1c03933b42902a1a3ab2a0b120999085cc33a9a10837bc016987a5431205b5083712f4a68420b691062add94d0841bd980c5b53aa18902da28196ba75342105b4303405241120c40a089104a02901c007e0ca) a1cZ)
 (a1cU 0x19601584151da14d5c5a0dd0c905084c8225e994d08418ac40dd43b2a1809314601b8a765430215a6a02f50d2a86420c30941ea25950c8056a920bc534aa1908310141789b65431026261838214052410889108c061054032007e0ea) (a1cN a1cZ
 (a1cU 0x71374560724071265483665421323510b79864531208d4321841421211108c10a048a05402c018207e02b) a1cZ))
 (a1cU 0x20343b832a43b13421bc212a29b190892988454b3aa19081eba028a9675432013d74032f4d0a682407d210a5e9a14d0408fa420d45bb2a1908192502a8b76543201324a0374f0ca6842080120ae9e194d080500240d5c34aa1908188242ab869543201310482f570ca862407a0609eae1950c408f40c0c535ca9a09024a0c28a6b9534102494183811221140c088c064052029007e1c9) (a1cN (a1cN a1cZ
 (a1cU 0x2806c0cacea88e4304e646ca82a42618034091110c0c40a0492062049034007e00b) a1cZ)
 (a1cU 0x4670747586236570654792185123326410a987654032173708952f0ca60482f1610ae25d94d080602a8444bd32a0109c06281b98765403217d0489730eca80462c0890ae61d950084d8b920dc4bb2a18903a7148b89765402315bc285712eca80426fc050661ed9140c49a58685bc4b2a18903600c8b789654012357c183803411221140c209048c064030807e1aa) (a1cN a1cZ
 (a1cU 0x33ab032b021b8ac39c2328a2919920904dc3b21a90848c288a89674530128fc2a1805403241121090c20a109406084c007e04b) a1cZ)))
 (a1cU 0x65067450765454762587339648312421310a98675431023a30a1134eca6840273612262dd94c9004ea28253c4b2892019c1484a7896512304372902f712ca64082710a09ea6194c4090e9940c5cb3a8a0119602488b967532041240485370cea64028554906269d950084cc78a844dbb281a0917d14498b765031422d8285350eca806245a0342629d940508cb506244d3b2809219890c2a9876501234252183805409203140c208c064031007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x2c0cea2a08e6e6d0a8a6c848246421803411241121084c40a109088a06201c007e00c) a1cZ)
 (a1cU 0x5980657854306544537668374621132210a79684532108970854f2d08a640312e106e5da150c84225a215cbb42a1900c4b441a98765431206d2605530eca86204da4c066de1950c481f71414dbc32a18813ee281a7b864531207dc3054f70c8a6204fb86069e1a54d08422486454c33aa18903aa0c2a9867543102754183809421211140c10a409204c02a007e1aa) a1cZ)
 (a1cU 0x1cda19c4c1d440d59d95211d55049088c4261e9950c085d9c40dcc3b2a180939f601a796854312059a882d6f30a68042b84905e2a5950c409d70c0c4db3aa18903a915086b795430216ec2838114212090c0a4092060454019007e0ea) (a1cN a1cZ
 (a1cU 0xec604eace7008e6ca8a4ea2488c242618034412090a0c04a408905103201c007e00b) a1cZ))
 (a1cU 0x650625747567046556483987324321311207a986534210513111730eca460829ad80aa61d941084cbca245cc33a9020996d444b89675201433d8885370cea806248709426e19d440d09141214dc33a9018a21624179b865234013763092f70ca462086e460662dd950480d388a84c5bb291a0096f14489b765231043d4283152eca086245dc322a25d944108cd986254c3b2881219a10c28a9765103242561838034092050c0a4092061054007e229) (a1cN (a1cN a1cZ
 (a1cU 0x3282a032b22baba1c3a19a0910b18905cbc322989045d450b8a765342108b82918094211110c0c10a0494064048232007e04b) a1cZ)
 (a1cU 0x5706452586706543875474862436131120a8976532410854a094f0d2a68403095122a1da550804e10a20c53cb299200b4c2848a79653204154e50534f0ca64028bdca0669da15080c5809214d3b42a1009aab24187a965423018483090f52ca84260f60609a25e94d0805e78644bb542a1018bca0c2967a853210482c183805421203141088c409206102c007e1aa) (a1cN a1cZ
 (a1cU 0x3606105647675357174651243422130b986743521091c611803441209110c04a408905202a01c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLLRR : E19B.Tree :=
  a1cN a1cTLLRRL (a1cU 0x218d4195c95d892121d8c2145d91450484cc829a5e1508c4035c81534bc2a118086b901a78695324100d10894f0d2a8462019a10a9e1a5508c0433420dcb43aa190806b602b96875432010d6c0370f2ca684201a1222e1e5950c840332415c3cb2a1900866481ba8765423100d4621174eca864201a4c0a2e9d950c80434980c533daa11880672448a67b5432100ca48514cf6a864021949065aadd50c840338c44b55baa118806518296ab75423010ca3032cf56a864201903221dae9508c403206243b5d2a19080630c2876ba5432010c6183841411120a088a05402c007e2e8) a1cTLLRRR

set_option maxRecDepth 100000 in
private def a1cTLLR : E19B.Tree :=
  a1cN a1cTLLRL (a1cU 0xca4f06e8ca02f0ca8ace860b0ed287046284241512eca864200ef012a25d950c4801de01544bb2a188103bc01a976854321007508952ed0a862400ea10aa5da150c4081d420cc5bb2a118803950498b76542130072a05316eca842060e540661ed950c8401c2444c3db2a1188037484987b654213006e90530f6ca842060dd2062e5d9508c401b18245cbb2a10980363028b97654210306c60316f2ca864200cca2229e5950c84016142453cb2a189002c2828a796543102058502d530ea684200d0921ee1a5508c400d9223dc34aa109801b2427b8695421030364832f6d0a864200d45421eda5508c40170a243db4aa109802e14287b6954210305c282d316ea684200c0321a62dd508c401486234c5baa10980290c2698b7542103052183441211120c208c034007e407) a1cTLLRR

set_option maxRecDepth 100000 in
private def a1cTLL : E19B.Tree :=
  a1cN a1cTLLL (a1cU 0x52b0e6f2ac300d072a88b30ec05094624eca826421314eca86420056412629d950c4800ac814c53b2a1881015901987a654321002b10930f4ca8624005620a61e9950c4080ac40d44bb29a108014508a8976534210020a09512eca6824004140aa25d94d040808280d43cb29a108014488a879653421002090950f2ca6824004120aa1e594d040808240dcbb429a108013448b876952341002488970ed2a4628004910ae1da548c41009220c54bb2a19080143108a976543210020609152eca86240040c0a2a5d950c40808180c53cb2a19080142908a79654321002050914f2ca86240040a0a29e5950c40808140cdbb42a19080132508b76953241002448916ed2a6428004890a2dda54c841009120bc534aa190800b15087a695342100162910f4d2a648200205121e9a54c8500040a143d34a99082008141786a95432100161a10ed52a6842002c3221daa54c90400406243b54a990a00080c2876a95321040101838214110c0c4034007e506) a1cTLLR

set_option maxRecDepth 100000 in
private def a1cTLRLLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x60747356854760654418754312236120a76985340218d81918054412111030a0c109088c062034007e02b) a1cZ)
 (a1cU 0x1e095c5c15901194c90621d190d448d8482a25d950c085e9c80dcc33a9a100bfd441ab87654301276a50374ed0a68402bd0906a2dd94d004a140c0dcbc329a0903290c8a869754310251e183811441121088c20a049406102c007e0ea) a1cZ)
 (a1cU 0xac8e0cb008b04d08a708ed2b04e4e626224152f0ca86240a2a20aa5e1950c40945440cc53b29a10828150298a76534201502a03730cea862405f910ae619d50c408bf220cdbc329a0901c22829b786534102384503370eca6824096890a6e1d94d04092d120c4d3b22990827915098b67543120440285316cea862048805066a1d90d48412e8644d43b29a1081a50c29a87653420134a1838114212090c0c4092061034007e209) (a1cN a1cZ
 (a1cU 0x66477056306434726827554213213150a78965340218bc1918214112031050c0c40a109084a034007e02b) a1cZ))
 (a1cU 0x39c31032a02b933b1a43422c239a28990890544bb2a10981dfc02a897654320138d802f512ca6248052a209e629950480c89c40dc534a990a014a442b896a54210322688356f0ca82640770a11ee69950408ced940d5bb42a18901de2487b96a5401233ba4832f70ca8264077861226e9950408cee8c0cbdb42a18901dc14889b6a5401233b6283421241088c40a209106041c007e1c9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x26ce0a80ca42ed0ec84c68a28a46218054212091110c0c10a409206025402a007e00c) a1cZ)
 (a1cU 0xec60cace406caea708d304e88a42624821350eca6824103a206ea1d94d048226a245d43b29a1084354419b876534210762483572eca68205008606e259d50c085aa0a0cd43b2a190843e0d09b8765431207001838094212110c0c04a2094064051007e10a) a1cZ)
 (a1cU 0x302398983b2abb23a48c2c1b2a19093090544bb2992083bb504a796853420177489150ed2a64820ee1112a1da54c8411dca20cd3c32a1018b632828a79653201471a50334ed0a84620d4091269da15080c5971214d3b42a1009ac724187a9654310275a3210f52ca64082e6c6099ea614d0481db06453b4c2a10983890c2a769854201373c1838054412031090a0c209406102c007e1ca) (a1cN a1cZ
 (a1cU 0x3381b2341a82bb1ba9a3b2892189210854b43aa1908485608a98765402138d6c0350ed28a02651c510a9e1a514048e32220c53cb2a01894712847a8965402138c85030f52c8a06431d4611e2a595008c6418c143d34a28190c8314478a695402318ea2858094052031410a0a409206204c019007e14b) a1cZ)))
 (a1cU 0xc0a908b0eaf0c80708ed08ca52ce4a42664221530eca8462040b00aa61d9508c0481600d4c3b2a11880d3844a978654231016d08552f0ca846022da106e5e1950c8407aa245cbc32a19080a7442b978654320114e883572eca862403f0c0aae5d950c4087e180c5bcb29a108101288ab7965431201fa50556f2ca862043f4a06de259508c40660c25bcc32a1188077182b79865423010ee303350ce8a64203e45422e59d4c90405d8a2454b3aa10980b31428a96754210316628374f2ca68420370322ade19508c406e8625d34baa10980c60c2ba69754210318c183421211140c08a409204c007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x13831032b91a2a3b34118a319aa108854c3b2a1908491848a987654321090b08372f4c8a64032352066e9d950c08646980d4c3b2a189046d1419a7864532108da183809405241120c10a208c05404a031007e0cb) a1cZ)
 (a1cU 0x1bc29103a402bb32c3c12ab230a09a11884d43b29a1083dba016897a53421059d083714eca86240f6d406e61e950c48167220cdb53aa18902ce28186ba753421059c303841209110c049206404a02901c007e0ca) a1cZ)
 (a1cU 0x218c195805e15d219e10514dd14488c4c82a619d4c481192420dc4bb2990a03244829ba67543012634611156eca80642c68c12ae19d50c4819192455c33aa009932224298b76541302646309316eca82046c88606e619d148c418e8685cc33aa009931c0c2a8976541023638183841421205110c02a208885402c007e16a) (a1cN a1cZ
 (a1cU 0x2b3931039b31bc32a3a118a1228a8985343ca1a900c79848b86974530218f2921803441221108c10a408844a03101c007e04b) a1cZ))
 (a1cU 0xe064c0ca90d28ee6ad0926b08e428a624421512eca6824096300aa25d94d04092c600bd4c32a189014f8827a98654310229f103734d0a6824053d10ae69a14d0408a7a20d5bc329a1082542887b98654312041e504f730ca8620483ca05ee1a950c841269213dc352a1900a4d24198ba653421049a3053174ca684029346065eda150c8412a0a854db429a09020f142a9b6853410241e283421241090c40a109206081c007e209) (a1cN (a1cN a1cZ
 (a1cU 0x2c0c60ca8acece24f046468a82a42618054091110c0c40a1092062048234007e00b) a1cZ)
 (a1cU 0x650140386256476754942813421527130a987654032181708950f2ca60482ee210a29e594d084206944453cb29890240c281b98765432105ae491730eca82460c4490ae61d950480d7a120d3cc32a18813ab150b798654123078c2856f30ca82406de0506de25950c841ab8645bc4b2a11883510c4b789654120353e183803441211120c209048c060834007e1aa) (a1cN a1cZ
 (a1cU 0x64720372507565874648754312631120967a85340218e81918114412051030a0c209088c061034007e02b) a1cZ))))
 (a1cU 0x392338329832a1b4ab90c323a4c1a89aa1090544bb28992008b9028a9765140320f7203530eca284602721226a19d48c50052c2154c3b289920094841ab786524310156c0374ed0a8642029d142ea19d4d0840542245d3b42a18810a6441ab78652143015450956f0ca206842a4a065ee1950c8403b8c843d4b291a0808718487a965341020ea303350eca8246017c5422a59d44d080328a24d43b2891a00691429a8765012430bc28374d2ea82460240342e9a5d4508c04d0645d34ba90a180a00c4ba69751024311c183809421140a409046104c007e2c8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x20478457607255734837653461132210a79684350128c02918054032211110c0c10a408a054030807e02b) a1cZ)
 (a1cU 0xb032832ab9c32343894121921a98a10854c3b2a01894159049a86753120485720372cf0a6802504d122ade195084c21a94154c3b29a090314188a9876541320554309530eca64280afc60aa61d950804db08c0dd3b429a0092ad148ba76853041257028974ed0a60284c3c50a6da1d4d0805ab0644db43a98a013e20c49b6875301426b21858054111210c0c08a2094064048207e1ca) a1cZ)
 (a1cU 0x38832032b9ba1b140a3c232aa119098a853cb42a1810ab9841b9786534210556903734cea68042b14c06e5e1950c0855f140d45b3a9a0902a6141a8679543201530183811441209120c04a208c049034007e0ca) (a1cN a1cZ
 (a1cU 0x39b2a3832a20339c2bc1b0a92193090854b3c21a900c71a08a68974531208e03218032411090a0c20a109406044c019007e04b) a1cZ))
 (a1cU 0x1c19081951885d81e61215c61c9544cc850c2e619d50c841106015cc33aa1900a20c017a98654312034b104f530ca86204696206ea59d4d0841133015d4b3a9a100a266017b96853412036e484f72d0a682046dc9066add950c480d48c14d5bb2a18811a918198b675341202ec285316cea682045d8505eea194d08409c86453c4da9a1081170c2a789b53420122e1834112210c0a1094088864052007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x67466048704573765865453241132210a76985430128a81a1811403221141084c20a409084c031007e02b) a1cZ)
 (a1cU 0x1d95c15191a1419e0d9514de0c508488c41e62994c0491f8c40dcc3b2a00993eb610b986753042160e8896d2f0a60248d051066e19d4d0049b79243d34c2a1018b3624278a965341206dc310f152ca62840fc06125a9e14d0481f48a4435bca98210b6b14487a965312407de2858114092210c0a409046025401a007e16a) (a1cN a1cZ
 (a1cU 0x54763806547530376874323614152120b97864351208c0891809441211120c20a049405104822c007e02b) a1cZ)))
 (a1cU 0xcb00a2c0f068a904e2e8c50ac6826446c21152eca8642049a422629d950c84092480dcbc3298920125482a869754103224690372ed0a62840495112a19e5504c0891a20cd343a989201212828a69754032122c50334cf0a62840484912299e55008c48b120c4bd32a190811c1889a78653124023430512f4ca8064244c60625da950c4808e0a44d3b4298a1011a1448976a540231226283841421109084c10a206401c007e209) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xe4c08eeca0a88c4ca8286a4c626421805421211140c10a409206084c02a018207e00c) a1cZ)
 (a1cU 0x19411c1619095d919ce1d60c4d088d8442a1da54d0805f2420dc3cb2a1881430481b8a6753401288c60372f0ca68204b5ca06a2d9d4d0409f40a0db44ba9a1083ed0c8b798653420159c183805441211120c10a088c04a034007e0ea) a1cZ)
 (a1cU 0xca0ac0ec70cae6a704908c4284648e2214f30c8a2640d9a2129e619144c81ae440dcbb42a1890366448b97685431206b8883570eca84260da4c0aae1d950c085b4180cdc33aa19083622489b8675421306a6485370cea80246d2c906a2dd9148c41b10c2545bb228918353182a8b76451023696303730eca86420c30322a259d148c418606254c33aa10982ef0c2a98675432015dc1838054212110c0c08a409205402a007e20a) (a1cN a1cZ
 (a1cU 0xc406c0acf08cce4b0a68a86224864218054091210c0c02a2094064049031007e00b) a1cZ))
 (a1cU 0x1a05c1909945e01951214de5e08d50c8c4842a61d950c4810ac2154c3b2a188121584198a765342104eaa05314eca684029d5406e61d950c48100a215cc3b2a18812014419a78653421038a50534f0ca68402714a066e19d4d04809b1214dc33a9a08113624198a765431203f0305314eca862047e060629e590d484123064453cb29a1081e30c28a7965342013c6183811421209140c409206102c007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x76202865735034787465454136132120968b75340218aa311811441205108a409028a06204901c007e02b) a1cZ)
 (a1cU 0x310339222bc01b2bc2b3c22a9a08990903d4b42a18903ca841a978654310272ac0372cf0a68042a51105e62d950c049af940c3dd32a188141b18198a7654312051e283821441211108a409046204901c007e0ca) (a1cN a1cZ
 (a1cU 0x366870657568446583475412123321098a764531028d22a1841409211120c20a049026404901c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRLLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x302b0329343aa31c3ac3991a28a1889054c3b2a180948d190a98675340128fc2918054112031410a0c20a409106084c007e04b) a1cZ)
 (a1cU 0x7656573057605672584624874213132410a798654012386110370ed2a82640c0d112de1a55008c58c2214dc3b29a100be52889b87653014285e505570cea68204edc922ae19d4c09060e9214c5bb29a010ba518898b765304127a0309316eca6204906c606a2d9d4d0481cf8a4545b3a98a10419144a8b675301246fe2838114092050c0c02a209406401a007e1aa) a1cZ)
 (a1cU 0xeca6c2ea06e806e2cca8eac248864a4214ed30a86402a670229da6150480d4c600c33dcaa0819297882ba98754031252cc097530ca80426a558062a5ed500c494a12234d5c2a1018a9318269a8b5430215242914212090c0a2094088464051018207e10a) (a1cN a1cZ
 (a1cU 0x74073065675441272873236541521308b9764532108ca2a18034211110c0c40a0492060849034007e02b) a1cZ))
 (a1cU 0x185670765573866058248723564243432110a9876532104419802f34d0a468204ce111ea5a14c850099c215cd432a0918133490ba98651432026691156f0ca4862076ca226de194c4900d414155bb42921881a82489b7685312403b64854f70ca8426076c6425ee1944d080d40c253db42a10981a815097b685134203b6289421211140c08a048c064018207e1a9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x60ac0ca690ea6c90e428aec648422152d0e68a02525d2066a19d0d440a4b980d4c33a9a1084961419a68735412092c183809405241121090c10a208c05404a031007e08c) a1cZ)
 (a1cU 0xf08eac60cea0c4eca8a4c64a28242861811421241084c40a209025082901c007e00b) a1cZ)
 (a1cU 0x8ce0c40ac6eea8ccf0a72904a426862241512eca82604f56212e5e1950c481ec2445bcc32990a03d748289b765423016ba609314cea64208c14c06e619d4c0905e19215cc33a990823c024197a685340217a42912f4d0a64028f34506e19e550c481de8645cb3c2a09183be0c2a96875420137841838034112050c0c40a2088852034007e18a) (a1cN a1cZ
 (a1cU 0x606568457347607484765425313121208a7965340128fa5118034052111210c0c4090889062034007e02b) a1cZ)))
 (a1cU 0x65475478506a3017652738949478612323140a9876543210217805530eca8640242f006a61d950c84079444544bb2a19080aa882a8976543201155103712cea846203c9112e619d508c40552215cc33aa11808aa4418b9765324101dc509572eca846201f8a0aae5d9508c043f140c5cb3a992080e2244ab9675423101a0485572cea84602340906a6dd94d0840710c444dbb2a19080d018289b765432011a0303536cea684203b852226d9d50c8403f0a144db3aa190087e141a987654321017e1a1512cea86420264322e61d9508c404c86254c3b2a19080920c2a98765432011241834212090c0c10a2094064007e328) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xeca0e8c8e082ca8a2e26484c6a26418114212050c0c02a209406405082901a007e00c) a1cZ)
 (a1cU 0xe6c06c50ed0a406caca8b08ea824286420f134ca68042ef2206a1e5950c40a04240d4c3b2a1908442450b67895430126d4883136eca68241100c2226dd950c805db980b5bc4a9a00931e24189b675430126422838114212090c0c04a4054032019007e10a) a1cZ)
 (a1cU 0x1d885a11c1cd951d81952108d50c48c49421e69950c085ac440d45bb2a1890357501a87965342105c6883156eca86420d24c066d9e114c4819492845b3ca9a00931c241987a65432015e0183821441209090c109405043202c007e0ea) (a1cN a1cZ
 (a1cU 0x76856657475603726735345112432108ba765430218ca2a18034051210c0c20a0894064049031007e02b) a1cZ))
 (a1cU 0xc40c8706cea0ae8c90ea6d304ea86242241530eca6842090210aa61d94d080520420dd43b29a09026c602ba8765341024d8c03512eca864206e920aa25d950c804dd240cd433a9a1082052429a86753420140a482f152ca86240990609e2a5950c409320c0cc5b3a9a09014414298b67534102288283350ec8a642094c3426a1d94d0841230644d43b2a19081990c29a876543201332183811421241108a208c061054007e209) (a1cN (a1cN a1cZ
 (a1cU 0x6ece8c0ca0c8eaca8b08ea8242644621811421241104c02a208c060854019007e00b) a1cZ)
 (a1cU 0x6074624085657646793852835132431210a897654203182aa0552ed0a64802e51112a5da15080c5dc2213d44b29a010b652889a78653240163650914f2ca84206b18a0669da14c90415e1224d3b42a1009b1224179a865420317683052f50ca84026e3860661a9d4c90056a0624c353a99020b890c2986a75321047921838034052091210c0c2094064029007e1aa) (a1cN a1cZ
 (a1cU 0x63014778650573185376451243624210a98765431208bcc0350ed2a8642115110629e5950c84239140c3d4b2a189047418187a695431208ec2838114052091210c0a209406404a019007e0ab) a1cZ))))
 (a1cU 0x32a423c32c2a31b902c3b4baa3241899118884d343aa189007aa029a6875431020f540330f4ca6842037e22261a9d50c48051c414c353aa18810a3881b6a785431200f4a056d4f0a862041e9406de1a94d08406fa245b43d2a18900a3442b687a54310214688312f6ca64820354a1225ed95084c05a94144bdb2a10818b52818976b5324101ba48912ed6a862402cc90a25dad50c40859920d3cdb2992080dd184a79b65431201663054f36ca862042cc6069e5ad4c90406a8a253cb5aa10980b5142a796b54210316a2838092410a0c409206101c007e2c8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x303b032bb4aa1b429413a1218a98a108544b3aa1810c7f150a97864350129061918054112031210c0c20a1094064048807e04b) a1cZ)
 (a1cU 0x419415d191e0d949861e610d0c9588c442a61d95040ca1c28154b43aa1180c2b284a968754201385c50352ed0a64821098912a59e150804de9920d4c3b29a090425188a78965320418443054f12ca64028ff4606a259d4d0409e40a453c34a99020c24142a786954210378228350d2ea68024b083229da254c9041b206253b44a990a03470c2a768954201354e1838034052091210c0c109408a064007e1ea) a1cZ)
 (a1cU 0x3b2c22bb0212abb1832a419391a0898b104bc532a08192f7882ab8765403215ecc096d0f2a80462bb91429e25950084d75a20c5d3b2a18092f53088ba765423105e86092d6f0a68420bcc5225a9e150840d790a0c3cd32a18812f10c8879b65401325e0185811421241088a049405024c032007e14a) (a1cN a1cZ
 (a1cU 0x7857642067305766543652413531142096a875431028dc321803421209140c40a108a05042c019007e02b) a1cZ))
 (a1cU 0x2086ec60a30cee4a90d0ae72904a8c464221512eca846208d54129e61950480d18a80d43cb2a1908235488a7896542103462903152eca628407f4c12a619d5048c10a98154c33aa01099fb3018a7965341203fa51152d0ea84260854a0aa5a1d50804cfd940cd3b429a09015f2489a6785314202be48934ed0a8426049890aa1da550840c92120cb43d2992081f1144a79685421303282854f0d2a8042664c50659e294d0840f886453b4c2a09181940c2a76895420133261838054212111090c0c408a034007e289) (a1cN (a1cN a1cZ
 (a1cU 0xae0ca0e2c68eacc6a30e2846468a2418034092410a0c20a109404c030419007e00b) a1cZ)
 (a1cU 0x10ce0cae508c0cea686ad0ae82a4668422150f2ca86024c4a2229e25950804da4440dbc34aa0189312444b876954021369088356f0ca60824e18a12ade194c0509c11414d3b4298a103e02449b8675320417f04856f50ca68240f80622a2dd94c0905fc0c14bdb429a00938614897b685310427042858054412090a0c10a409206021c007e18a) (a1cN a1cZ
 (a1cU 0x4032b3a283a324339c3a9a29909891084d3b42a188148c2509a6874350128f2191811405241121082c08a208c061054007e04b) a1cZ)))
 (a1cU 0x1c1950190d95c61d8e064e1610dcc84945082a25d950408ccf600bc4b529920813b8447896a5430122370837152ca8246067520ae629950480ca8240bdd4b2a091819c2829b8a6541203336502f72d4a86420628921ee5a95048c0ba9214dbb52a09019282418ab965314202ec308f174ca802464a46062ada54d0480cd0a4455b4aa099019914478b69541032330283441205110c08a408a06201c007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x667406504736437754145233522110a869754312092c1918054412111090a0c109208c062048234007e02c) a1cZ)
 (a1cU 0x8540477065448656754387316312235120a97865432018031114f30ca64802e6e212e1e595004ca1a241545bb29900a446301a9867530421714489530cea64082e9090aa619d4c8051ca920dbd3429a08142f148b7a6853210473828352cf0a86240b74322e59e14c5081de8625cb3c2989203760c2b87965412037de1838034412050a0c10a088c052034007e1aa) a1cZ)
 (a1cU 0x3b2843aa02a3b13b2b2a34a3992089189853dc3299200b95504b6798530421612889712eca60248ac9105ea2d94d0481cc1444dc3b2a18092db2487a96854203172c48534cf0a84026df0905a2de54d04099d8a43cd342a1180b2514479a6854123056c2858114092410a0c409046203021c007e14a) (a1cN a1cZ
 (a1cU 0x2bb33a82b2bb2031bc239a190899210854c3b2a189046f85089ab6534210904311811441205108c02a209405204902c007e04b) a1cZ))
 (a1cU 0xcb0acacf020ae8c64ec913062e48266284152cf0a86240a16122a619d50c08522c20dcc3b2a0990284501ab7865423104ea50974f0ca642809b0a0aa5e1950084d35940dd3c32a11882232449a68754213042648572ed0a84260848906e1e594d08413f0c453c4b2a09181c2182a7896541302382303530ce8a64209e0542e25d950c481150a45c4bb298920243142b897654023145028350f2ca684204f4322a1e594c904130862543cb2a09181360c2a879654120326a183805421209140c109208c064007e289) (a1cN (a1cN a1cZ
 (a1cU 0x32b38341bb832a32a3a1a118918a89045b4ba9a00945b288a6b795431028b62a1441211121084c20a409088906021c007e04b) a1cZ)
 (a1cU 0x142b3881b8abb218392b341a1b2a0a110854c3b29a0092c8481a8967543102590883152eca86205098c066a1d950c04a12140cc533a9a081424141a987654310282c183841405209121090c10a204c034007e0ca) (a1cN a1cZ
 (a1cU 0x3032a432b9a4302c3b3aa212989890904d3c321a80948d288978a64530218f21a18214052111030c0c4090889062034007e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRLL : E19B.Tree :=
  a1cN a1cTLRLLL (a1cU 0x15e191a5d1421505cc121d921d94a594848c44c826299d4d0840294814c533a9a100852901a896753421009d091512cea4862013210aa259d490c0426420dd43b2a1908052602ba8765432010a4c03730eca86420139242e61d9508c40262415cc3b2a118084c4819a876524310072511350eca46820088a126a1d948d040109414d43b291a00821281ba768534210094491750cea46820104912e9da148c500201215d3b429188204024197a86543210094321314eca648201046125ea194c8500200c14bd43299082040181b8a675423100722a1714cea64820088512e299d4c9040108a15c533a99200821141b687954321005e1a150d2ea684200bc3229da614c90401586253b4c2a189002a0c2a7698543102054183809421140a108c064007e3e7) a1cTLRLLR

set_option maxRecDepth 100000 in
private def a1cTLRLRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x334201abb02ba322bc3a2aa1891188904c533a29810c89150968a74350128de191811441203121084c209088c061034007e04b) a1cZ)
 (a1cU 0x19420980d1d5d9121d4e1c99084d4c4482a259d50c08617480dcc3b2a19083c14819a87653402167050374ed0a86024fd89069eda14d004a0f8a0d4b3c29a10832d0c8b86795430125221838114211090c0c40a048a061034007e0ea) a1cZ)
 (a1cU 0x2833c2013ab2a1c0bbca31c52c88a311990854bc32a1188286484a9786542103508903530cea64820a15112a5e194c49014422154bc32a0091a2e4418a97654312046c611152eca62480a18c0a6a1d950408d19180cd433a9a10826f2489a78653214046a485350eca824068d09065ea194d0481450c444d3b298a1028b184a9876542103512303314cea682408545222699d4c50812c8a24c53b2990a026a1429a87654102342828330d4ea842609f0342a5e1950c480e90644d3c32a09901fd0c4a97865401233a21838114092211050c0c20a4054007e2c9) (a1cN a1cZ
 (a1cU 0xec80c4cae602ec4ca86f0246aa6882418034092210c0a109408a064050419007e00b) a1cZ))
 (a1cU 0x4c804cea0ce2ec906d0e2b0a68a86262441350cea864207ee406e5e194c85009b2415c3cb2a1081916481b876953241035c88950ed2a6428077d10aa1da550408ccba20c54bb2a09901fa3049a8765403213f260336f0ca684207bca222de5950840cf5140cc3b52a09901ee1449a7685412303ec28514ed2a82460798506a1a5d50c480f28644c33d2989201e20c2896a75403213b61838214051090c0c40a104a034007e209) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x608265602743847576345121543210986a743521092c1918054112211090c0a109408a064052048207e02c) a1cZ)
 (a1cU 0x19d2098194dd5d9019160e5c9508c44c842a1e595084c22424153c4b29a009433448a9876542130766885530eca64208ef11062a5d9508c4202982454bb2a1009c033017a98653412086849134f0ca84602e3c91269e194c805210920cc53b2a1180bfd14498a765421307e2285314eca84206b7c50625e9914c049d686844bd32a11883910c4897a65420318441858094052211030c0c20a4054031007e1ea) a1cZ)
 (a1cU 0x2c30b1bc3831202c332a41b92091a91a08433d4aa00993ca8426897a541023793083714eca62840f31412e61d94c1085932225cb43a980922e84417a896534120796511370eca68024ca89222da5d4c41097592143dcb29a09033818887b965314205e8309811409221140c409046022c01a007e14a) (a1cN a1cZ
 (a1cU 0x565873706450248654423421361237108a76945301290c4a1811405221141082c409206102c018807e02b) a1cZ)))
 (a1cU 0x70516065406782354568715387846242313210a987654321020b809530eca8624041700aa61d950c40882e00d3c4b2a19080ad884a789654312015b1054f12ca862042b6206e1da550c84056a225c3b4aa18900ad442b876954310215a883530ec86a420378c22a25d94d084041982544bb29a090083302a897653410210660372f4ca864202e4a12e5e9950c4805c9415cbd32a18810b9281a876b54321017c48950ed6a862402f890aa1dad50c4085f120cbc5b2a19080be184978b654312017c3052f16ca862042f86061e5a950c8405c8a243cb52a18900b91428796a543102172283441221090c20a409101c007e328) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x393043b2a3c20902b0ba28aa1b19190854c3b21a908492a02a987643520192540372f0ca6842124980ae5e194d080649300d35c3a9a090463182a6b875341028c63032d6f06a824118c50a5ade0d5040a318a0d33dc2298904630c2a67b84531028c61838092211110c0a409208906105404a007e14b) a1cZ)
 (a1cU 0x4029332b9bac31032a1b3ba289a20919085cc33aa19083bec016897a53412072f083730f4a86420e5d1062add94d0841df180cdb53aa189039728186ba753421072e303405241110c40a089204a02901c007e0ca) a1cZ)
 (a1cU 0xec602c9068ecd0ea0ca9086ea284464a2112f4ca68240d0e206ae1d950c04980300d3c4b2a19083204418ba765430126446032d6f086a240d005221e9a550c4819f0a0cc3d32a18903420d0978a6534201626183811421241088a209405104c030407e10a) (a1cN a1cZ
 (a1cU 0x76456906506544873783613524322110b98764530218e48a18034091210c0c40a1090462049034007e02b) a1cZ))
 (a1cU 0xcacb06e0cea8a9306708ed2e90864224421512eca6824097e40aa25d94d04092fc80d4c33a9a10817e502a98675342012fca0352f0ca6842096920aa5e194d08052d240c5bcb2a190814e2828b79654320129c50334ed0a6824097090a69da14d04092e120d4bb429a10825d148a976854321036e28552ed0a864026dc506a1a5d14c8412a0685434ba9a1081760c2a86975342012ec183821441111088c108c062034007e209) (a1cN (a1cN a1cZ
 (a1cU 0xc0a206e28eca90c8b0a8e8a264c64421841421211105082c10a209086401c007e00b) a1cZ)
 (a1cU 0x32b4393832a0233994c3422ba11a898890544bb299208412504a8976532014822a0350ed2a68240f55122a1da5508c41de222453cb2a1018b472829a7865421037f450334ed08a6420d7094269da15084c18192143d4b299200c0918487a965320418003050f52ca64028f04605a61e94d0481db0644bb54299200bf70c4967a854213070e185805409221141082c409206102c007e1ca) (a1cN a1cZ
 (a1cU 0x4c68f0e0c6a06e8ca8e84a826c244a21811421203141084c409206102c018807e00b) a1cZ))))
 (a1cU 0x1c15899461e12589410dd595c61a1cd04cc8482a59e14c904062d0254b3c2a11880c4a02a967854230118940350ed2a6482030a112619e9504c804ac214c33d2a0981095841b76985432101869056ed30a8640230d206dda2950c840612245bb452a1890098442b768a543102130883350cea86420304c222a5d950c48039981454bb2a1881073301896b753241018050912d4ea82460194a0a25a9d50480c32940db453aa19080bf19096ab75432101263052d56ea8640224c606da1e94d08405f0a45b43d2a19080bd142b687a54320117a283821241110c40a084a01c007e2e8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x406127406357765498413362155421309a8765340129002918094032051110c0c10a4092062054007e02b) a1cZ)
 (a1cU 0x1d8416019515e0d9a049e090c90d4c50842a61d950c4820ad00dbcb429a010b8f441a98765341025b85036f30ca68402e8c606de9a14d00854f8a0d34c3a9a0903a20c8b768953401259e1838092111210c0c10a2094064048407e0ea) a1cZ)
 (a1cU 0x328391a82b1ba3ab2b1c399091a2309083b4d42a08192d98429867a5410235a9083516eca62840b61412de2594c10856ba42453cb29a0902d62889b876534012562490d712ea62084b54909e6a194d0409668a43cd43298a012cc14489a7653120451c283811409221140c028c06403041a007e14a) (a1cN a1cZ
 (a1cU 0x762743107250657536654534162143209867a5432018e50836d14ea860431c92062e9d914c4822b180dd3b4a29810c5f24187a964532018be303821411241108c40a108845202a01c007e0ab) a1cZ))
 (a1cU 0x47674801756703652864534987321521340a9876512403458889512eca420868b110aa619d440c9117a20c54bb2a09811f52908b976523401382509152eca802468949422a5d940508cfc9224d43b28118a1cb24189a765140323ea311136eca6408270460a269d941084d128a444d3b2881219f914298a76520134396282f134ca80246548341e629941084ca90643d44b280a191150c478a9651034222a1854052091030c0c10a2094064007e229) (a1cN (a1cN a1cZ
 (a1cU 0xea60ca60ae8b0cee6cc8a2c484862241803441221110c10a408a05042881c007e00b) a1cZ)
 (a1cU 0x185ce0981951861565c9219d48d104c4829e6194d0085c3c20d4bc329a0813de601b6987534102676882f370ca86204a78c061ea5950c805c00c0c34dba1a89030d0c8786b9543012550183841411221108a109205404842c007e0ea) (a1cN a1cZ
 (a1cU 0x76504104287651887265421436353210a68794530129170836d0f4a860432291066a1d950c08631180cd3c32a1809455281a7b864532018a2303805409241120c20a109404c02a019007e0ab) a1cZ)))
 (a1cU 0xd0e40ea30eac28aec0d0a7064a682486421136cea8624058240629da54c9040ae422453b4aa1810952841ab9765413202c0c036f52ca68420571222dea59500c84a9240bdcb52a118815b2447b96a5321402a2484f70d2a8602454090626e9950c840ad8c444dd3298920151182a8b965403122a03036f50ca864204e032269da1508c409c06254c3b2a109812f0c2698ba54320125a183805411140a088c06405202a007e209) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xaecd080ca0c88ea8ce48266a242641811421205140c02a208c06405082901a007e00c) a1cZ)
 (a1cU 0xca06c04c70aec8cae67308e4862a8224150f2ca68402ee6106de61950c84224280c53cb29a10840f2819b7864352107d4491730eca86420b4c906de61914c481d60a85bcc329a1082dc141b7896534120600183805441211120c209108c060834007e10a) a1cZ)
 (a1cU 0x242bb23b1c183b2b43a9c321a890a1108544bb299020b37882b986753021466e88374f0ca84602e0ca12e9e1950804dbc940cd3b42a180937a2489a7685401236e64836f50ca80642de8612dea195040c9b98c14bd342a190838314897a685402316f2285841421203088c04a209106401c007e14a) (a1cN a1cZ
 (a1cU 0x42883b32b832a9c0a3b219a138a11908544b3a2980947c841b98675430128f8883374ec8a62051f0a062add950c40a3e0c0cdc3b2299084630c8a98765432108c2183805421211140c10a409206084c02a007e0cb) a1cZ))
 (a1cU 0x4aecae90e0c6a08b0eca92f0c6826264421530eca8642099f00aa61d950c80533e00bc54b2a189013284278a965431022650837512ca682404c910aea2594d040899220c53db29a10827e2828a7b65342014fc503570ec86a4209dc922ae5d950c4812112155cbb2a188124224197ab65432104fc3052f56ca864029f860662dd914c8413b8a844dbb29a09024214289b76534102484283441211120c20a409106081c007e209) (a1cN (a1cN a1cZ
 (a1cU 0xec80ca4c70e0ecaca8ae64a628262841803441221088c20a109405042c019007e00b) a1cZ)
 (a1cU 0xa2b381ab8ba1b44c21c33a9b2920910854c33aa1810ac9841b897654320159290334f0ca68403068a06e9da150c0860d120cbd432a1900c1a181b7a68534021834283841421211108c10a208846401c007e0ca) (a1cN a1cZ
 (a1cU 0x765046867430376654745324151212309867b5342018b0491811421241084c40a208825083101c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRLRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xe6a0ca0a4ad0e48cea7088c242648621811409241120c04a028c062054019007e00b) a1cZ)
 (a1cU 0x2b3b2ab413b02ba3c21c1a9099221908853cc32a1908365881b7869543021586883370eca68024e70a06ae19d4d0085c2920cc5bb29a0812d8181a8b675340215a22838094052110c0c10a209406401a007e0ca) a1cZ)
 (a1cU 0x3b13a4c302429bab032a410b89a291930844bd32a08192b9882ab876530124570c036d2f0a60842abd1129e25950084d59220c5d3b29a100ab730896b7853402156c2912d4f0a62804ad45121e6d950c8054d86443cd32a09812b40c4978a65412305661858114092410a0a049405204c030207e14a) (a1cN a1cZ
 (a1cU 0x6504606556746738873434122153120a87b64532108d41a18114211090c0c04a2094064048231007e02b) a1cZ))
 (a1cU 0x2338b2a383ab19038b3c2a431a92989920854c33a9a090219c02a9867534102433802f12d4a86240572109e25a950c408ae420dd4c329a09011d482ba98653410223a90336f4ca862406c0a0a6de9950c408d8140d5bb4aa1908218242ab769543201430483316eca6824066860a62dd94d0408cd0c0d45b3a9a09019c142a8b67534102338283409221140c20a108c064019007e1c9) (a1cN (a1cN a1cZ
 (a1cU 0x72301606548356743687154163241250a796b5341208a2291811241121088c40a028a06045101c007e02b) a1cZ)
 (a1cU 0x30830abbb228239b32a3c29a1a91189084c533aa1810ad98419a8765342015a4c036d30ea68042a591062de594d04095f940c3d4b2a18813df18189b6753410264a283821411241108a109406204c018407e0ca) (a1cN a1cZ
 (a1cU 0x765027768430536654752324151412309867b5342018ae491811421241084c40a028a05083101c007e02b) a1cZ)))
 (a1cU 0x2259945e1c15901a0d15d2494e50609084cc842a61d9508c4084c4154c3b2a1180909881a97865432101e691172f0ca862403c520ae5e1950c40878a40d4bb429a10810c448b976854312020488572ed0a862044091062a59d4c904086982454bb2a091810b3028a976541203216603370cea648203cc9126dda1504c80579214dbb42a09810af24189a765342101fc311314eca648204046126a1d95048c07e8c14d43b2a09018fd18189a6753421019e291314cea648203845126a19d5048c0670a14d433aa09018ce141a96875423101ce1a134d0ea68420290322a5a1d4c90406f86254bc32a09180a30c2a97865412031461838094112210c0c20a4054007e368) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x2465034063467275665132431152078ab64530129281914412111050a0c10a209408886025202c007e02c) a1cZ)
 (a1cU 0xc0e6ca8e42e0ca8b2d0502868a264426c1530eca860250b1806a259d4d0049f8a20c54bb29a08137228189a765341026863032f4d08a62411105426299d50c4098c0a0b44bd29a10843f0c8a8976543012712183811421205141088a409206104c007e10a) a1cZ)
 (a1cU 0x1d501d504dd9552181589049c84e0d8904225e994d0049af440dd43b2a1908362610ba8765342016c2c03714eca68420d81405ea25950c8059b120b4dbc2a1900b45141689b75431025e01838094052410a09108c061054032007e0ea) (a1cN a1cZ
 (a1cU 0xc890eec46ace0ca90e4c264aa4682218034051090c0c20a1094064049032007e00b) a1cZ))
 (a1cU 0x2ba03c32ac2339a43b04a1432a110b19890844d3b2a189026a90889a6754302139b203512eca8246087940aa25d9504c090e280d43b4aa1098272442a87695420134e288336d0ea82640864a126da1d5080c508940c533caa11882612448a6795421032c048314f2ca86240800622a1e594c5080d30c244bd329892017b1829a78654023125630334d0ea8624062c3229da254c5080f08623cb542989201760c29a6875402312521838094051210c0c109406402a007e249) (a1cN (a1cN a1cZ
 (a1cU 0xe0f068ead0208ace86ca8a86c4426421841421211105082c10a204c034018807e00b) a1cZ)
 (a1cU 0x6570657438605642746839754231123510a897653041267308952f0ca80426e36106e25d950c481a82245bcc32a109834e442a987653014280c605730eca6024903cc06a5e19508c41fc12254bc32a1018be1242a97865420137ce4832f16ca8602501c622e1e99148c41f5868543cb2a1810be30c8b78965403127c0189841411221104c20a089025402c007e1aa) (a1cN a1cZ
 (a1cU 0x206eeb06cf0680ca90c26c8a642484218054112031410a0c209088c064031007e00b) a1cZ))))
 (a1cU 0x84627062506546513872874197436135432108a9765421301d5205152eca842063aa406a61d9508c40744284d433aa190809f8429a86754320113f08356f0ca846203d980aade19508c047b300dd3b429a1080f5448ba8675432101e8885750cea864023d1106ade594c90407914255bcb2a09900ef282ab7965413021de5030f72ca684203306221ee59508c40440c243d4b2a189007618287a965431020ec303370eca8642019c5226a1d94c9040600a24dc3b2a09900651429b8765413020ca28374d2ea684202f8322e9a5d4c9040690625d34baa09180bd0c2ba69754120317a183809411140a409206204c007e328) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x23281b903aa333c122a41ab118a1890854c3b22990847b0d0a89764352108f6191803411221141084c20a109088c064007e04b) a1cZ)
 (a1cU 0xcaae290aec10ca6ea28d08e826464c42152ed0a60284dca10a9e5a14c049200420dbc34aa1900bf3448b79685423017e2889570cea826050e8c12e9e1950480df59485d3c329810a3d0281a89765341027f2311512eca62480dc460ada5e14d0049b5064533cc2989203c20c2a76895321047de183821411241108c04a029404c02a007e18a) a1cZ)
 (a1cU 0xe8c4c06e20ac2ee8ae4cca6a624886420cf1528a6420c3a2099e2a514c80587440bb44d2a190830e8427689a54320161d083536ce8a6420c3540aa6d9d14c80586a80d43cdaa190830c442a879b543201618883356eca86420c34c0a6add950c80586980c53dca2990830c2828a7b9453201618503841421210c109204c03402a018807e18a) (a1cN a1cZ
 (a1cU 0x27560467367530537832535164241120967a85340128ec1918414112031050a0c20a109084c034007e02b) a1cZ))
 (a1cU 0x1c0c9811e4c1499d950d9e1611c950458c8426299d4d0480f6c814c533a9a0811ed901a976853412040d08552ed0a6820481a106a2d9d4d0480c8281545b3a9a081190501ba78653421049090574f0ca68402921205ee6190d4841231444dbc32a18901e42829b7865431023c850336ed0a8624063090a6dda150c408c6120c535caa18901420c28a6b9543102284183811421140c088c064032029007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x20c8e108690cacea6eb02ac4862644218114032051410a0c20a409084c031007e00b) a1cZ)
 (a1cU 0x620470365757644856798125431236120a987653042180308950f2ca80462e5210ade6194d080601a8444bd32a0109c02281b9876543210716491730eca82460c8c90ae61d950480d9c120dbcc32a189039a148b79865402317882856f30ca80426db8506e1e9950804dad0685bc4b2a0190b610c4b7896540213580183803441221110c209048c060834007e1aa) (a1cN a1cZ
 (a1cU 0x3018b829b3429abb209a428a19213908544b3aa1810c83150a8697534021912191803411241121084c20a108c054030807e04b) a1cZ)))
 (a1cU 0x38506717065438647483655816421732120a986754312039b203512eca6248073140aa25d95004c8e5a80dc3cb29a090192488b978654213030690572f0ca840265bd2066de19508c409e9424dbc32a108191e2818b76953241039448916ed2a82064678906a1da54c5080db8a244bb52a09181bf1429a7685412302e228314d2ea862406c03229da614c5080cc8623cb452a09181a90c29a68754123032c1838094051210c0c408a061034007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x665807525670745674143252433110a879643510292e9118054412111090a0c02a208c052049034007e02c) a1cZ)
 (a1cU 0x260654063778946875295434531132210a789654321088b1054f12ca86403116206e259d50c84226a815c4b3aa1900c4d5019a7864531206a650534f0c8a6204d4ca06a5da114c4822012154bb4229881440241b8967543210758285712cea86402eb05069e618d50842218645c4bb22989030d0c2b897645310261a1838094412110a0c109208c062034007e1aa) a1cZ)
 (a1cU 0x5860656574046578734691354327312120a897645201375b121750cea82460ec580a6e19d4d0841d81244dc33aa10983af2429b86754210375c4832f50ca68204e2c6225ea194c9005b00c24c5b3a9a0903a114898b67542310710289316cea84026e90506a25d950c48165064534bc2982093270c4b69785401326821858114092050c0a409028a062054007e1aa) (a1cN a1cZ
 (a1cU 0x85606447606756357375423145312120a97864352108eb091805441209120c20a109405104822c007e02b) a1cZ))
 (a1cU 0xeb04cf128a0ca804d0d062e6ae2628246481172cea846209ea80a2e59d508c053d500cbc532a118825d88487a965421302f11050f52ca842065e2206a6dd950c8413d28154dbb2a1900a7a501b876a5432104ba89174ed2a824605e110ae9da550480cbc220c5cd322990825d288ab8964512302f05055712c8a24065e0a05e6da9148c412e8a23c5b4a2909817814278b694521032f0282ed3708a64209cc32269ee1508c413986245cbb2a118825b0c28b9765423014b61838412110a0c089206204c034007e289) (a1cN (a1cN a1cZ
 (a1cU 0x3ab032a823c343a243b20a09910999284bb45229810c64841b67a84532018c8903730ec6a842118cc222e9d914c8422a980c5b3ca2980945c241a6b974531028b8303821405241110c40a088905202a01c007e0cb) a1cZ)
 (a1cU 0x1d9189c18e14195115e0e09d5484d0c4482e61d94c841212240cd43b298210af42849a87653024154a50574ed0a86420f98922e9da14c104a0b92255c33aa0118bdc242a7b685430128462914f6d0a608250a0512a5da1504c094886254c3b2a1018aea0c2b97685310246581838094211110c0c40a048a060234007e16a) (a1cN a1cZ
 (a1cU 0x2bb031832b1c2bc1a432189a121289085d3b42a188145d4507ba9643510291e311811441221104c08a029405204902c007e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRLR : E19B.Tree :=
  a1cN a1cTLRLRL (a1cU 0x9746545876706545086341621897934821233210a98675432100b3221530cea8426014a40aa619d50840c29480cd3b42a11880598509a7685412300a508534ed0a8240614a106e5a1d4d08402ca445cb43a92098052482b96875241030a490374cf0a48620165122e99e14508c0292215d33c28a101852441ab8765234100b2609570eca24860148c0aae1d944900c29180cdbc32992080592849b7865214300a450536f0ca42806148a06a5e1950c840218c85cc3b29a108043188a987653241008c309530eca8642010860aa61d950c804210c0dd3b42a1908046150ba86752431008629156ed0a4682010c512e9da1490c40210a15d3b42921808421419a6875423100861a134cf0a684201183226d9e14c9040218624d33c2a11880420c29a678542301084183809411140c20a404c007e427) a1cTLRLRR

set_option maxRecDepth 100000 in
private def a1cTLRL : E19B.Tree :=
  a1cN a1cTLRLL (a1cU 0x1161d85d960500d9162025895d50a11d88cc84429da614c904015e0253b4c2a190802ac02a7698543201055802f172ca468200a6411e2e59490c400f4813c5cb29218081e9019768a5342100530912ed14a8642007a10a5da2950c8040f420d5c34a99208029604ab86954231003cc05570d2a84602079806d9ea150c84014a485b3d429a10801e482b67a853420103c902d536ea486200a4a21aa6dd48d0400f141354dba91a0081e2818b96a534210056491172d4a846200a890a2e5a9508c0415120bcdd32a190802b19079ba6524310054304f374ca486020a8606269ed508c40148a844d3da9920801e14289a7b53240103c283421140a108c064018807e367) a1cTLRLR

set_option maxRecDepth 100000 in
private def a1cTLRRLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x3323bb1ba413032a4c11aaa190909a8854bc32a18094810d0a97865340128fa1918054212111030c0c10a2094064050807e04b) a1cZ)
 (a1cU 0x4e0cacae8e08c6a870d0e8486a2426241512eca86241002206ea1d94d080616b00cdbb429a08136c241b8a7653402165e303314cea68204fd4506dda6114c481768685bcb429a0903340c8b697854301252c183811421241088a209048c061054007e10a) a1cZ)
 (a1cU 0x581941d18a0d5a051da0d21d49148c4c8429a25d50c4811ac415344baa1881235881b867954312046a88570cf2a862048d5106a25d94d08413a18454c3b2a19081ce302a987654320139c60370d2ea684207b4a0ae1a5d4d0804f6940dc33caa19081fa242b86795432013f44834d12ea864207e860a9a25d50c804fd0c0d343ca9a1081ed142a68795342013da283809441221090c20a409101c007e1e9) (a1cN a1cZ
 (a1cU 0x6536857602764785847243122514130a89765431208b01a1803421209140c10a208c064050429007e02b) a1cZ))
 (a1cU 0x412340b82bb0c3b29a413abc9b2a18991084d43b2a18901f19029a8765431023e3203530cea684207c140aa619d4d0804f8280d4bc32a18901ef482a97865431023de90334d0ea86240494a0a69a1d50c40892940c53b4aa189018e2428a76954310231c48314ed2a684207b850a29da54d0804f70a0bd344a9a1081de0c27a6895342013bc183809441121090c108c062034007e1c9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc0ac0cae8c6d0e90a628a646484221809405241121082c10a208c05404a031007e00c) a1cZ)
 (a1cU 0xc0c8c04aee9126ab2c84d0e6a82646422152ed0a68403141106a61d94d040a09180d4bc329a081392281a97865340125f83034f2d08a642112c542a619d4d0409d98a0d4b3c29a10844b0c8a9687534102770183809421211141084c10a409204c007e10a) a1cZ)
 (a1cU 0xcaeeca0aec40ca8eb087064c486262824150f2ca68240ef2206e259d4d0481dda80dd43b21a8903532889a78654321056e503370cea68024dc4906de5a150c841d60a84c5b3a9a081398141b967853401260c1838094212110c0c4092089060434007e10a) (a1cN a1cZ
 (a1cU 0x10caeca0ac0d0e6ca8a68e68242844621821409241104c02a108c062054019007e00b) a1cZ)))
 (a1cU 0xcb04a0c2e60d0e8f04acb06c2e870628844212cf50a6842021621259ea14d048042c414b3d429a0810858819768a54321010b0892ed14a8624021610a5da2950c40842c20dd433a9a108085604ba86753412010ac05750cea68204215806e29d950c84042a825c53b2a1890085502b8a7654310210aa03356cea86420390c126ad9d50c480721814d5b3aa18810e43018b67a54321018e48916cf4a8624031c90a2d9e950c40863920c35d3a9a1080c718486ba753412018e3050d74ea6820431c60619ead50c84072062433d5aa18900e40c2867ab5431021c81838414212109208905402c007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x3832bb2ca23ab02a1bc19209b2990908544bb2a1810c8c501a87964531208fc50352f0ca68421244922a61d950c48233920d3cc3229890489141a78965431208e21838094052111410a0c209108c064032007e0cb) a1cZ)
 (a1cU 0x181958151d519ce0a61d0e1d90c8548c442a25d94c49021da8154b43aa118842c284a968754210382850352ed0a64802b80912699e14c8501d89214d3b42990823d3241a789645321075a3214f30ca68420f506229e2594c90416f8c2544b3a9a010bba148a78695423108122894f0d2a8426102c50aa1a5d4d00498a86453b4c2a11882f70c4a76985420137c81838094212031050c0c109408a064007e1ea) a1cZ)
 (a1cU 0x1c0e1819518dc981d0c95dcd44904c950429da614d08419b600bc4d329a108335881ab897534210668c117530ca68420ccd8066da2950c84199120bc5d329a0902fd18187b6a5341206622834092110c0a049408a064052019007e0ea) (a1cN a1cZ
 (a1cU 0x763376205370657745654541214263109a67b5431028b44a1841411205120c02a208885402c019007e02b) a1cZ))
 (a1cU 0x5d01d8982144e15d95e091d92150c8c4842a619d50c8410ac8154c33aa1900a15901a9876543210412a05530eca86402825406e1e5950c48125a415c3cb2a188124b4818b7965341202ac50516f2ca68204558a06699e14d0840d71214d33c29a1009ae241a97685432103ce28552ed0a8640279c506259e94d08412986444b3d29a1081e00c28967a5342013c01838114211090c0c408a061034007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xce0cace4ce8704eaf0a88642264a821811409221140c04a028c064052029007e00b) a1cZ)
 (a1cU 0x19e085dc190c11d459525e0d504c958c842a1e5950c08550c20dc4bb2a19082f7441ab78653412081a50372f0ca68240ed49069ee194d0482080c0cc5bb22990839d150a79865341206e6283811421241108c40a049206101c007e0ea) (a1cN a1cZ
 (a1cU 0x60266875308274675576351432431210a79684350128ea2918054032411110a0c10a208c054030807e02b) a1cZ))))
 (a1cU 0x2ce108eb06ec84ed26a80ca46ae9306a48242150ed2a864202c6142a1da550c84058420dcbc3291a080af604b9876543102156c036f30ca486202bd422e25d9504c0855a80c53cb29920808c2848a7965321400fc50530f4ca804261f4a0669da150c4804f92854b3c298a1009c2449a76853214012a48552cf0a820462509061ea594d0840460c443d4b29892007e182978a65420130fa3032f4d0a8264027c5429a5e14d04804e0a44bd34298920095142a69785401231282832ed50a684201ac32259ea14c9040358624bb542990a00610c2976a85321040c01838054112091409208c064007e308) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc0ea08d0aaec646ed30ce428a66824218034092051110c0c2094089064032007e00b) a1cZ)
 (a1cU 0xca04ce06c2ac2ed06a8f0848426a62841730eca6428102d20a6a1d94c50096b9424d43b29890235f281ab7685431207c6491750cea60842f70912e9da150048def920d3db42a18903c6148a7b685304215b82894f6d0a60482ebc50aa5e19504c81498625cbb42a08192ac0c2a96785320146161838094051110c0c40a028a062034007e18a) a1cZ)
 (a1cU 0x1404081b8b1b39243b2c32b9a28aa110854bb429a1082c8841b7986543120590903156cea86420ab8c06ae19d50c48152920cc5bb29a1082a5181a9876543210548183841405221110c10a088a05402c007e0ca) (a1cN a1cZ
 (a1cU 0xea80264102caed06ceca8c624a848621841411221108c20a108845402c018207e00b) a1cZ))
 (a1cU 0x577065406456785435287143822346132108a96754301239b20336d0ea80426885806e1da54c8501132215c3b4aa1900a254419b68754312045451136d0ea826408a4a126da1d5048c114140d43cb2a099011d184897a654123027830552f0ca8264045460661da9504c80ce8a2453b4aa091815b142a97685413202a028330d4ea862408603225da29504c80f10623cb542a09181990c2a96875413203301838094051210c0a109406404a007e229) (a1cN (a1cN a1cZ
 (a1cU 0xc80c60ca8caece84f064462a82a42618114091030c0c40a0492062049034007e00b) a1cZ)
 (a1cU 0x1d941a0dd01a0561d99521d0d0c49488c4261e9950c481c7440d3c4b29a081377481a96785431206d6883172eca86204e00c06699e14d048165920c4dbb29a09030d14886b7954301255e2838114212090c0c40a2051034018407e0ea) (a1cN a1cZ
 (a1cU 0x76156806506371476854334521422310a9b675431208cc2a1809411241120c20a028c060454019007e02b) a1cZ)))
 (a1cU 0xea8ce0ca8a6ce0ca4c904b0e86264468221370eca8462055a8126e1d950c840aad00c3cd329a09013e888879a65314202791094f12ca820644ce206e699d50c840aa280dd3b4229098153450ba7685430122a4883172d4a6428053c90aae1a550c048a6120bc5d32a190814a18878ba6541230292304f374ca8240651c6069ade54d0840a2864544b5a989201430c2798b65401232801838052210c0c1094064052028807e209) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc20c8ac0cacea82eaa68442624861841409221090a029108a06045204c034007e00c) a1cZ)
 (a1cU 0x4ec0ca6d0ae0eca6c912a708628a82442150f2ca68402c92106de25950c08592220cd3c329a100c022819a876435210880491730eca86240f78906dea1950c086010c0dc53b229890440150a89765342107bc283841405211120c20a089106401c007e10a) a1cZ)
 (a1cU 0x3b2a820b0328a1c33b2a242b91a0b9909053dc32a1890374508a7b865302416e6a054ed12a64082b3910ae259d50804d85220bd45b2a19083782887a8b65304216ee508f50d2a64802b689126a1d94c8411bb120b4d3c298210b3c14478a69532140638285809405241090c409206203021c007e14a) (a1cN a1cZ
 (a1cU 0xc0caeca9004ca6aed08e42684a4682218094112031050c0c20a409105402a007e00b) a1cZ))
 (a1cU 0xa0ec40eb06e0ca8c4ace8310a6286224468112f4ca8462091a2121e6991484c0d044143cd32290819a08819876a45231048d088f12d4a84260682109e25a950840cd0420dc533aa1908278502b8a675432014f0a0370ed48a64209dd122e5da9504c80bc2215cbb52a09811784418ba764532104f0605174ec8a64029e0c062de9950c8413b9444dbd32289901782829b7a64513022f0502ed752a864204e4322ada61508c41380624c35d2a09901300c2986ba541302260183841421210c089204c03402a007e289) (a1cN (a1cN a1cZ
 (a1cU 0x5776470425382665454721433516120b98674352108ac611803441221110c20a408904843081c007e02b) a1cZ)
 (a1cU 0x31b0213823abaa32b3941b228921899084533ca9a010bcf8419b87654320155ac032f16ca86204f69205ea61950c8420e980cb5c3a9a00932c141798a6543021574183821405209140a408905104c032007e0ca) (a1cN a1cZ
 (a1cU 0x64776404604376654857331525122310a98765430218c42a1809405241120c20a028c061054019007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRRLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x70250656743851387482664523314210a978643501290c1918054032111210c0c10a2094064048807e02b) a1cZ)
 (a1cU 0x19da0d181d4c18d56091e0dc9508c484502a25d950c04a17280d4c33a9a0813fd4418a976534102542503350cea86204c04906269d94d0409eb8c0bd434a9a0903d10c8a9876543102792183811421205141088c409206102c007e0ea) a1cZ)
 (a1cU 0x3b231ac3823a93b2832a43a3091aa1188854bc32980922ad601b68975304215508896d2f0a60248ab1105e6a194d00854f9843cd432980a12a630296a785341205222910d6f2a60842a58512629d94c8501498a13c35ca9a010a9a0c8786b95304215441898114092210c0a409045404a030207e14a) (a1cN a1cZ
 (a1cU 0x63747054205645627487651342621310a98764350128d0491803405211141088c40a209105202c007e02b) a1cZ))
 (a1cU 0x657024606536584174973187621423352108a96753412042b211512eca860428524066e1d95048c109b015d343aa0901a12601b97685312403f488552cf0a8046271d1066da1d508c41041424db43aa19082032818a79654321042031152f0ca628404f861261e995008c4998c0cd3b4298a101321448a76954123029e28550ed2a806424485065daa11448c0d00684c33d298a101dc0c4986a754023132a1838094211050c0a2094064049007e229) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x60b0ec4ec0ca62a42a8c86e64821805409221141090a109208c06405104a030207e00d) a1cZ)
 (a1cU 0xce80caeb0c60862a8ee8224a68462c41811421241084c40a029205082901c007e00b) a1cZ)
 (a1cU 0x339318bc039b2411832a3c0aa0a9a910a054b3c29882139e84268a795310247930832f50ca64820e7d412da25d4c1085842225cb43a980923db44189b7653402162e611136eca64082bd8c0a25e994d0841ed14443cdb29a08133c0c8978b65304215e4189811409221140c409044a03022c007e14a) (a1cN a1cZ
 (a1cU 0xa8c108f020a8c642b0ec8264ea6c8421821441205110c08a029405204902c007e00b) a1cZ)))
 (a1cU 0x32833a982bc1a34232939b3a4ac192099108854b43aa19080f7842a96875432011ef0834f12ca86420431222a1e595084c081241543cb2a1081902481a8967543210210891712eca842603e910ae25d950840c7d220cc53b2a11880e0304a8976541230196605512eca8240632cc06a1e59508c406794254bc32a109807c282a97865421030f850352cf08a462039c942699e1508c406692254b3c2a0918079242a96785412030f24830f34ca684203b86225e2994c9040688c253cc32a091807e182a79865412030fc3034f2d0a684203b05229a5e14c9040648a2534bc2a091806e142a69785412030dc283809411241120c40a201c007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xec6aec04a086e4cca842a8826c6421803405221140c20a088c06405102901a007e00c) a1cZ)
 (a1cU 0x650862758720836675475433412413120798a6543120889104f314ca86205112206a5e1914c841f530154bc3229900bea601a796845312087a8854f2d08a62050f5105eae1950c482209813d5c32a188144130169a87534210886290d36f0a86240fb4509a6de150c409f68a0c4b53a298903420c2896a74531026841838414112090a0a209105204c034007e1aa) a1cZ)
 (a1cU 0xca0ca0ca4ea4ece90c70a682684864221530cea80462d5610ae5e1950c8418da445bcc3299208318484ab9675321046a860336ed0a82064d68942ae19d4c4811ab920dbcc32a1810b3a188b79865410326443056f30ca82046cbc606e259d50c48198864544b3aa109832a0c2a6879542103640183803411241120c04a208c054028807e18a) (a1cN a1cZ
 (a1cU 0x2832a80c11c3b2bb20a4109a13211b884d3c32a180947f290a79685340128e22918054032411110a0c10a209404c030807e04b) a1cZ))
 (a1cU 0x1c14d81951589d01d959d60e11c908448cc42e619d4d048114e015cc33a9a081229c017a98654312034d104f530ca8620469a206ae1d950c840e830155c3b2a19009d06017b86a543120478484f70d4a862048f09066add950c480d50c14d5bb2a18811aa181a8b675341202ea285516cea682045d45065e9a150c8413806834c5d29a0901380c2698ba5341022701834212110c0a2094089064050807e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xeac0ca0ca6ec90a46ce48428686242a1803241121088c40a108846205101c007e00b) a1cZ)
 (a1cU 0x1d619c5c118c11c5595254e09058d4c8842a25d950c805a3c20dbc4b2a1890366450b798654312058488372f0ca68043040a06e5e194d0841bc920d3cc329a010bfe181a7986534120742283805411241120c40a109086201c007e0ea) (a1cN a1cZ
 (a1cU 0x606204865673557369287512433412108a9765341029006118094032051110c0c20a4089054032007e02b) a1cZ))))
 (a1cU 0xe50cc108f0a6e8830eca0ca50eca62686442152d0ea864203a2812a5a1d50c4807450154b43aa18810e8a01a87964532101cf10950f2c8a624039e20aa1e5914c40873c40dd43b2a11880e8604ba8765421301d0c05750eca842063a1806e25d950c84073a825c4bb2a18900e7502b89765431021cea0330ed6a8642039892261dad508c40729224c3b5aa10980e52429876b5421031ca4836d30ea8642038c6229ae1d148c40350c2535c3a2909806a182a6b874521030d43036f4d2a86420378522de9a5508c405f8a25bd34aa10980bf142b7a6954210317e2830ed528a64203783221daa5148c405f86243b54a290980bf0c2876a945210317e1838112210c09408a064052007e388) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x57560655064738472862523164431210a97865341208d0191805409211141082c10a409206204c007e02b) a1cZ)
 (a1cU 0x4195419d11c6618a0d9e114d08d58c8442a1e5950c0861c240d4c33a9a00942a301a97685430127ac483530eca86025084606a619d4d0481b30a454bb42a18092bc141a967854301278a1838054092211110c0c10a408a054007e0ea) a1cZ)
 (a1cU 0x158194149d9618da1c9120dc508cd08442a259d4c85017e4215cc3b29a100b03488b9a6754130260a609536cea84206c10c06e5e195004c97d1415cbc32a0091af5281a8b67542310604289516cea82046c00506da25d504c817606854c33aa09182e90c2a86795412035c6183803441221108c20a048c049034007e16a) (a1cN a1cZ
 (a1cU 0x76578605460587365463723144312120a69874531028e63218034212090c0a109408a064050419007e02b) a1cZ))
 (a1cU 0x1d4d9cd941950159c9a148e0d1c904508c42e619d4c904121e025cc33aa1081a28c0178a965321402f7104f314ca840264ae206ae1d950840ce7b00bdc352989202422427b86a5413022ca482f174ca862406686225ee9950048cca8c0bcdb52a18901e314879b6a5413202e6289516d2a802644a05066ea1950c8412086445b4baa10981380c2b6a7954201325a1834112210c0a049408a064050807e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xe2a06ecb0e8062eca8e8cc4862a464218414052110a0c02a209085402c019007e00b) a1cZ)
 (a1cU 0x4ed0eae0c680c8aeca8e6a928a26264421530eca68042d321229e2594c85015cc215c4bb29820934c444b879653120457288356f0ca84602ff8a12a5e19508c05ca92254bc32a091837a242a97865421037804832f70ca86420ff8622de61950c841ca8a45bcc32a09183c0142b79865421036f4283821441209102c10a409046201c007e18a) (a1cN a1cZ
 (a1cU 0x47202306573846348875363514152120987a64350128ac191821441211108c10a049405204822c007e02b) a1cZ)))
 (a1cU 0x95da51d5c194c151cd951e118d04c588842a61d9440c90dae00bc54b2a1018919850789a6513420299088f134ca26048542106ea259490c048ca245cc5329892014c442b98a65312042a0882f714ca042866d0a0a6e9d950084cb312855cbb28a181186248ab9765103422e24853174ca408266d061226dd95040c8c30a8455bb28209196614889b765014322e2289441205110c08a409206021c007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc0ceeac0c8e6c688ea48a2662a42418054212111090c0c10a209406404821a007e00c) a1cZ)
 (a1cU 0x19c41901950a19dcd61a2450cd148854c426a1d94d048217420dcbc329a100c294819b8765342107a6483174eca68205034606e259d50c085828a0d5c3b2a190843c0d0ab876534120838183809421211140c04a208c064051007e0ea) a1cZ)
 (a1cU 0x1841d90d84dc1950d1d9e11550c848944229e594d0481c4c20d5bc329a0813a3601b897653410257aa02d730ea68042b309061e6994d0409c40c0cc3d329a0903a20c8867b95430126121838114212411089208c061054028407e0ea) (a1cN a1cZ
 (a1cU 0x658367065675307348457134242512109a786534210908311811441205120c20a029405084902c007e02b) a1cZ))
 (a1cU 0xe860ca8e90ca08ca706b0e50e4c42ca6422152ed0a68420a2300aa5da14d080544600d4bb42a1890244442a9768543102488883172ec86a4209e4c226a19d4d08410f1814d433a9a100a1e3019a6875432104bc50534d0ea86402978a05e2a5950c840a78c13c54b2a190094f1817896a5432104a2284f12d4a86402944505e1a6950c8412e8683c34d2a19081b80c27869a543201370183409221141090c20a409104c007e209) (a1cN (a1cN a1cZ
 (a1cU 0x3201b032b23aab23c3a1a98920910984dc3b22988145b150ba6875340218b61918114211090c0c40a0492061048234007e04b) a1cZ)
 (a1cU 0x370630763464752167981531254524130b98765432018488916f12ca64802f65112e9e594c81061394155bcb2a0091c0d281a9876542310576489530eca84260d7c90aa61d950804d52920d3cc32a1900c20148a79865423018462894f30ca842070785069e25950c4815686453c4b2a10983590c2a789654012354c1838034111090c0c40a0492062034007e1aa) (a1cN a1cZ
 (a1cU 0x1b33a032b2a3a43aac39aa0911898905435ba298094580d0986b74351028b0191841421211104c10a209085404822c007e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRRL : E19B.Tree :=
  a1cN a1cTLRRLL (a1cU 0x658067534307651758346496528298172413120a98765431200b5105530eca8620416a2066a1d9490c402cb044d43b2899200526029a8765132040a4c03314eca84620165442629d94c4900292814c53b298902052501a79685432100768a152ed0a684200ed122a619d4c850012a2154c33a990820254418a79652431009c51114f2ca6482013ca1229e594c490026141453cb29890204c2819a768524310096490f52d0a468201549126a19d4c8500221214d433a9908204424187a9654231009c3210f52ca4682013c6121ea5944c900260c143d4b28990204c18197a685423100962a0f34d0a648201545126299d48c500220a14c533a91882044141867a95432100741a10ed52a684200e83221daa54c90401206243b54a990a00230c2876a95321040461838094212110c094064007e427) a1cTLRRLR

set_option maxRecDepth 100000 in
private def a1cTLRRRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x417257076065586197638653214324108b7a6534210908191841411203120c20a109086045402c007e02b) a1cZ)
 (a1cU 0x32382b013b23b1ac4229bc228a919a1088544bb299020b1b882b9867532014636883370eca80642e80a126e1d950048dc0140d5c33a98210ba3244ab867530124838483316eca60824e8c61262dd94c050a0e0c1545b3aa01893a0144a8b675401327002858094212030c0c04a2094064019007e14a) a1cZ)
 (a1cU 0x8c0ca24cf0ed0a88ad30730a6e6a2484261512cea862408da10aa259d50c4091b420dcc3b2a1890236482b987654310246c903730eca864209b0a0ae61d950c80536140d4c33a9a10826c242a98675342014d8483712eca684209b060ae25d94d0805360c0d44b3aa190826c142a89675432014d8283530ce8a64209d0342a259d0d48413a06454c3b2a18902270c2a987654310244e183809411221140c20a108c064007e209) (a1cN a1cZ
 (a1cU 0x65057574660358573764124334212109a8765430128d740370f2c8a602519d2066dda150c04a29920dbd432a1810c6a18186a795432108d22838052111410a0c10a208c064052018807e0ab) a1cZ))
 (a1cU 0x1c0d9415cd815d89951a11ce08dc90450c84226dd950c84100c8444dbb2a01099ec9018a7695341203e909130ed4a802466ce106e699d50804cc7a80dd3cb299208200484ba7965410233fe902f730ca84620784a11ee6194c8500f194155bcb2a18091dd2817b86953214031448536ed4a842066249061eda550c840a10645d4b42a091812e0c27a98654213021e183805421140c108c064032028807e1e9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x60650756574367758313452432211098a7653401292e2918054112091410a0c20a409106024c032007e02c) a1cZ)
 (a1cU 0x43aa08493abc0900bc232b2a319231990853c34a9a108449c04a78695341208938054f0d2a6820512700661da950c84224c224c3b52a18904498429876a5431028930836f0d48a6421125112de1a914c48224a215bc352298814494418ba965342108926091752ca68241124c0a2ea594d040a24980bdcd32a19084492847b9a6543120892504f734ca86205124a0626e9914c842248c244dd322989044918289ba6453102892303421211140c10a409204c02a019007e24a) a1cZ)
 (a1cU 0x10c0ca4ce908f06d0cea90a68246624a2150ed2a80264ce610a9e1a550408d9cc20dc3cb2a1900b39488b789654231067290934f0ca60824f1ca1269e194c4811e1940dd3b42982093c3244ba76853120478e4832f50ca68042f1c6225ea194c8501e18c15bd3429a010bc3148b7a6853214078e285841411209120c04a028a06401c007e18a) (a1cN a1cZ
 (a1cU 0x303282339b1423baa39c32109a899288453cb29a010c8728897a685430129062a1841403205121090c20a109086401c007e04b) a1cZ)))
 (a1cU 0x382a1832a0239c32b2a143a9bc421910b0990854c3b2a1908108c04a9876543120211805530eca862044230069e2594d08407ac4253c4b29a0900f5882a78965341021eb10370ed2a864203d5112e1da550c4807aa215c3b4aa18810f5441a8976534210182609512eca68240304c0aa25d94d040860980dcb53aa19080c8284b96a754312019050572d4ea86204320a062dda54d084073124543b5aa190809b244a876b54312013648550ed6a8620426c9069ee5950c840730c84bc5b29a10809b184978b65341201363052f16ca6820426c6061a5e94d0840640a2434bd29a0900c81428697a5341021902834412110a0c20a409101c007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x3bab032b02ba2bc11c1a1118a32189085cbb42a180948c4419b786453102918503350eca862411fc606a619d14c8423f8a0d4b43aa19084910c8a98765432108d61838094052111410a0c10a409206204c007e0cb) a1cZ)
 (a1cU 0xac0ec6a0c26ee6c2ca90a86248684a421314eca684210fe122629d94d0049db420dc53b2a189043e510a8b7653420185ea036f12ca68204d3d20629e594d0841b8940b54c3a9a10831e24169b87534012682283805421209140c108c06403101a007e10a) a1cZ)
 (a1cU 0xf0a0caeb08c0ac88ce706b0c846262424152ed0a80642cde1129e5a14c0905974215cc3b29908234e4819ab6754312069a61172f0c8a0264d2ca426e1d94c4901a4941545b3aa1881311148a8b675403125a6289516cea80246be8506e619d508c41a28625cc33aa109833e0c2b9876541203678183841403221110c08a048a04c034007e18a) (a1cN a1cZ
 (a1cU 0x6586505667558374764341323214210b8a675430218fa8a18114092210c0c04a0294064052029007e02b) a1cZ))
 (a1cU 0x194115e95d8a5e10d996108e56050c8c84426a1d950c841354814d43b2a1900a6a901a97865341202ae90552f0ca6820455d206a59e14d084123a2154b3c29a100a474418a976543210434605152eca86402868c066de1950c4811e9414dbc32a188123d2818a7695342102e428514ed2a684025c8505e9a610d4841298643d34c29a10819c0c27a6985342013381838094111210c0c40a104a034007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x67476560547074164557112533241320b98764532018a2621811405241120c40a028a05082901c007e02b) a1cZ)
 (a1cU 0x3b813222bb4032a1abc13438a91b218890544bb299208413504a89675341207a889150ed2a64820ecd112a1da54c8411c7a20c53cb2a1018b642829a7865320147c850334ed0a84062c6090a69da150804d61920c3d4b299200c0b18487a96542031802304d34f0a68240e103221daa54c9005c38624b3d4299020ad90c2867a95321047941838054092031410a0c409206102c007e1ca) (a1cN a1cZ
 (a1cU 0xc2ecac2e0ae6cca8f0866a848244621805421241108c10a208c060254019007e00b) a1cZ))))
 (a1cU 0x1c190819501d18a0d1a09d560da149d44c4c842a61d950c8406a60154c3b2a19008d4c01a78965342101a71114f12ca864202b220a9e25950c80456440dc3b4a992080d3444b876954231015888570ed2a846022b1106a61d914c8405f988544bb2a1908074302a89765432010e860352f6ca64820320a12e1e99508c40391415c3d32a1180872281a876b5324101a448950ed6a826402f490aa1dad504c085e920cbc5b29a1080d2188978b654312017a3052f16ca862042f46061e5ad4d0840640a44bc352a19080721429786a5432010e42834412090a0c10a409201c007e2e8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x32bb032b021bb9942c3211228998a10854c3b2a18094750d0a98765340128c01918054212111030c0c10a2094064048807e04b) a1cZ)
 (a1cU 0xcecac0ea604e8cae7030ce84a86864221530eca862050df00669e194d0085d8140cd433aa18903ac250ba7685341206fa4832f50ca68042fc8606de9a14d0481b70a0d344ba9a1083420c8b76895341205361834052111210c0c10a2094088864007e10a) a1cZ)
 (a1cU 0xe6d0a04ec08e66ecaea4ca8248862c420d172ea86402b92421a2e5d50480d71c80bb44daa18812e2848ab8795423015c8c09570f2a84206b8d806a1ae5504c09712424d43daa00992e124268ab75410325c2305805421140a208c064051028818207e10a) (a1cN a1cZ
 (a1cU 0x746065658270172761654215343134209867a5432018e90836d14ea860431d12062e99d14c4822b980c4bdb2a1900c73281a796b5430218e6283821411241108c40a108844a03201c007e0ab) a1cZ))
 (a1cU 0x1c98195161d0805d1a0994dd21cc4d14c8582a619d50c8411ae0154c33aa1900a35c01a876954312046088550ed2a862048c11066a19d4d08410b9814d433a9a100a173019a68753421032050534d0ea68402640a05e2a594d0840ae8c43c54b29a10811a18278a96534201234302f12d4a68420818509e25a94d0805030a0bc34d29a1081870c27869a53420130e183409221141090c10a409204c007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xc60c6104a8ec6c4f0ec828a4a4862218034051110c0c20a0894064049032007e00b) a1cZ)
 (a1cU 0xcac6eec90608ecaa7090ea68264a244214f0d2a82064bf210aa1da550408da1c20dc4bb2990823fa4819b7865304216da50936f0ca60482fe4a0aea19d50c841fc1245d3b42982093f5244ab8675402317bc485512ec8a6024fac64262dd94c1085f38c253db42a18093c3148a7b685304126e0289809421241110c40a048a06021c007e18a) (a1cN a1cZ
 (a1cU 0xc0ca0a8ceceb06e8d12e8846a26242416f30c8a406323140a69e19500c4a43942453cb228109c81281a96875432108d049134ed0a806251809126a19d14084e43120d34c3a2988148b14897a68540321912289314ce8a046322850a9e259500c862a062543cb2a00994790c2a78964501238e41838094052031410a0c209108c064032007e18b) a1cZ)))
 (a1cU 0xe06ca0c6aea0ec2ca8e270d0a86284486421136cea864205fa42226d9d500c48bec80c53cb29a09017c888897a65413202f710950f2ca820645ea206e299d50408cbca80dd3b4229098178450ba7685430122ee882f714ca846205d8a11ee2594c8500ba94155bcb2a18091742817b9685321402e648536ed4a842065a89069eda550c840a4064544b5a989201420c2789b654012324e1838054210c0c1094064032028807e209) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x37046063656374753124553214210a986753412092d091805409241120c10a208c05404a031028207e02c) a1cZ)
 (a1cU 0xec20cae500ae8cd0a69250266a4882462134f0ca6842100e206ea1d94d048216220cdc33aa1900b902419ba7653401281e303750eca6842111c522e259d50c8418d0a0cdc3b2a19084400d09b8765341207461838114052210c0c20a0894064051007e10a) a1cZ)
 (a1cU 0xe6cec80ca8c0e64690e490ca48a26a2241530eca82064e4a80ae259d4c0851c8a20d5c3b29a00936c288ab8765423016fa509570eca84062ddca0aa2dd94d0049bc8c4545bb2a018938a18498a674513206962a16f4d0a68402c8c5229e25950c4096586454c3b2a0118b070c2b798653021467e183811241121088c20a049406024c007e18a) (a1cN a1cZ
 (a1cU 0x33a031832b39a1ba4422b89a92128908454bb21a890482188896b74531028e01a1811441221104c20a029405084902c007e04b) a1cZ))
 (a1cU 0x194211581949d5d91d518d24e0890c4c44826a19d4d04814142454c33aa1881181841a8976543201500a0372f0ca682409f9222a61d95084c134a4154c3b2a10189c14817a9865423104c8509152eca64280768a0a2de5950480cec940cdc33a9920815a2449a87653214047e485172cea802465349062699d50c8413c0a84c53b298a1026e14489b6754102344a2830f34ca8642083c32229e59504c80d50623d44b2a09182040c297a86541230350183809441205120c208c061034007e269) (a1cN (a1cN a1cZ
 (a1cU 0x6306256846025773547651421433210976a84532018c1103730cea86025179806259ed14c40a2f920d34dba29810c5a181a7b695432018b02838114092210c0a049408a064052019007e0ab) a1cZ)
 (a1cU 0x2119d941950189cd518de11c88d4504c4829e2594d048210c40dcc33a9a0903d66019b86753401283c4832f50ca86420a80606de9a114c481ce8a84c5b3a9a08137a141b69785340125ca1838094212110c0a4092089060454007e0ea) (a1cN a1cZ
 (a1cU 0x763065056453978837746124534212109a68754301290b40370d4ea86043219206a59ed14c04a29120dbcd322980947718196a7854301291c2838052091410a0c10a208c064052019007e0ab) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRRRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xae40ca0a6c8eb04eaf0c68c262644821805409241120c02a108c062054019007e00b) a1cZ)
 (a1cU 0x1d9416184085d99d0d951ce608c510d484225e994d004a1a440cc5bb2a180942f501b897654312061c8a14cf30a86042ac910629e5950c085cc140b54c3a9a09036a24168b7953420167e2838094212050c0c1094064032019007e0ea) a1cZ)
 (a1cU 0x32b83218130bb2a2bc0c39b09922921883c4d32a18902c3881a7986534120570a036cf12a86024a4d105ea6194d048160180cd33c29a090295241768b95340215661838114212090c0c409045103402a007e0ca) (a1cN a1cZ
 (a1cU 0xc60ca0a8ecc68e6ecea682a464242812ed148a40631be10ad9ea114084e37a40cdd33a29900c693088ab764523108d260914d2e8a46031b8a1229e591480c6369415b53ca2990846e148b7a694502138da283821403241110c40a048884a03201c007e10b) a1cZ))
 (a1cU 0x1c9811d86254d81610965cd05a1d504cc84822a59d4d0840e9481454b3a9a1009d2901ba687543120446c0574d0ea8620488d806e59e150c841112215cb3c2a1900a224419b78653412043450536f0ca68204868a0625e9950c840a58c144bd32a190094b1818976a4532102ba2a112ed4a8642047450a25da950c8048e8a0bcb542a19082040c2796a8543201408183809421141090a409206104c007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x1060ca048ae2ec8ea6ace82a4642c68130cf48a406315210ada29d14084e2a240cdd33a29900c513088ab764523108a260912cf6a8640314c922e9da51408c629121534dbaa118845318487a964520138a4303821403241110c40a048885202a01c007e10b) a1cZ)
 (a1cU 0x1d85d20d8158d9d141952055d508c4848c21e6994d0481f2440d5c3b29a1082d7601a79685431027ba883174eca68042f88c061ade54d0481d10a43c5b4aa18092ce141978b65340215341838414112090a0a209105044c034007e0ea) (a1cN a1cZ
 (a1cU 0x765631046051486544873413257223109a78654301290310374cf08a64031511066e19d50c04a30120dc4bb2298904841819b8765431028ac2838214052110c0c10a409086205401a007e0ab) a1cZ)))
 (a1cU 0x3c2a1032a483c2aba1343241baca11b189890854c3b2a190810cc04a9876543120219805530eca86204433006a5e194d08407842254bc329a0900f0842a97865341021e1083730eca864203c1112e61d950c480782215cc3b2a18810f04419b8765342101fc609370eca682403f8c0a6e1d94d04087f180d5bc32a19080fe284ab7865431201fc50556f0ca862043f8a069e61950c840748c253cc32a18900e9182a79865431021d2303730eca68420438522ea59d50c8406e8a25d4b3aa18900dd142ba9675431021ba28352f0ca8642043834229a5d4d08406e8624534ba9a0900dd0c28a6975341021ba183421241110c10a209404c007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x806575301636147547164324232150a769843521092a1918054112211090c0c40a108a052048234007e02c) a1cZ)
 (a1cU 0x7430438775498046565478365612122310879a654312088b1050f34ca86205116206a1ed914c481d6241543db2298813ac481a68795432108848854d0f2a864031091062a5d914c8421f181454bb229900c3e3019a76845321068048534ed08a6402d00905a2e5d50c842218a4435bcaa189030c14286b795431026182838114412090a0c20a405103201c007e1aa) a1cZ)
 (a1cU 0xcae0c860ae2cca8c24f06e426484a86210f34ca86240d9a20a1e69950c409b3440cc5bb2a190835b50298b765432016b6a034d2f0a86420bb510a9a5e150c80576a20bd4c32299083623027a9864532016c460334cf08a6420cd090a699e114c8059a120cc353aa18903460c2986a754310268c1838114412090a0c209405103202c007e18a) (a1cN a1cZ
 (a1cU 0x37506502556778462854646211324310b9876534012900911803411221140c08a048c064052029007e02b) a1cZ))
 (a1cU 0x1d618d95ce01e141950da11e11d908448c48226dd94d0840c1c8144dbb29a100983901a97865431202f710552f0ca862045ee206ae59d4d0840c230155cb3a9a100984601b7a685341202f88856f4d0a682045f1105ee1a550c841211213dc34aa1900a42241a9b865341203803055370ca682047006065eda150c8413986834bdd29a09023a0c2697ba5341024741838114210c0a2094064050829007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xec402e0cae2a8ceca90e4a8626484261803441221088c10a408845203101c007e00b) a1cZ)
 (a1cU 0x2807645435706572654583716433212108a97654013279d085570eca82407065806e1e594c50819d24235cc3aa18092e52486a7985420315ce4850f52ca86420ed46221ea594c90420d0c2345cba9a010a9814868b9753042163e289811409221140a048c064052018207e12a) (a1cN a1cZ
 (a1cU 0x76273660527075453665451344123210ba867435210910611841405221110c20a088904c034018207e02b) a1cZ))))
 (a1cU 0x1c189419501d9610855cda1521a11cc50cc8482e25d9508c407d6015c4bb2a11808fac01a78695413201e90854f0d2a826043d2106de25950c840782445bc4b2a18900a7482b789654310214e903712cea648202e0c12e619d508c40399815cc33aa1180873301896b753241017250930d6ea826401c8a0a61add504c0839140d5bb4aa19080e52509876b54132013448530ed6a826042689069e2d94d0840508c453c5b2a11880d5184a78b654312011e3054f16ca8620423c606de1a950c8407c0a45b4bd2a109806d142b697a5421030da283411241120c40a208881c007e2e8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x32b9b381c22b242b19b8a118a8931204bb45229810c83841b67a8453201906903730ec6a8421240c222e99d14c84247180c5b4baa180946d281a6b795431028da283821405241110c40a088904a03201c007e0cb) a1cZ)
 (a1cU 0x159a1de15901915215cdcd850c488d44829e61950c085bf440dcbc329a1082df481b9a7653402169a603530cea86024dd0906de9a14d0481f60a45bd342a18902d8141a86795431027321838114412090a0c04a208c051034007e0ea) a1cZ)
 (a1cU 0x120194189cd61912149e1cd8548d0c84429e1a550c8058ac20dcc3b2a1900b18481b8a7653402163460372f0ca68204c44a06a2d9d4d00498c8a0db44ba9a10830e0c8a6897534201612183805441211108c10a208c04a034007e0ea) (a1cN a1cZ
 (a1cU 0x6eca0e6c8cea60a6ec8aa8424286241752ec8a46211ccc12e699d50408e39980c533ca2898146a244b976a5420318d44856f34c8a62411a86221aa5d50084e350c0c3b54a29900c730c88679a5401328e6185441221109082c10a049408a05202c007e10b) a1cZ))
 (a1cU 0xe06ac0ca8ac5080caed06eae904842246621730cea8642094b022e619d50840d0b600bd44b29892025188278a96540312343103570eca84620941812ae1d950c048e3b00bdc34a992081e72447b86953214049e484f72d4a8402659090662dd9504c81270c853dc32a00991af181a7b6953421049a2914f6d2a8046259c5066ea19508c41260623c4d32989201450c2ab7685430212801834212090c0a049408a064051007e209) (a1cN (a1cN a1cZ
 (a1cU 0x1602306565745712837453424162130b87965431208a41a18214091110c0c40a1090462048234007e02b) a1cZ)
 (a1cU 0x3a4323b83218211bb2a44a9928b1109a88543cb2a009935c850a97865410326bd085712eca86402fe9122de2594c9005a42225d3c32a1018c042829b78654012380450372f0ca82640e18912e5e195080c5d21215cbc32a1009bf9241b7a8653401280e3112f70ca842070186069e61950c805c50a453cc32a1180bc3144a79865421036e2283803411241108c40a049206201c007e1ca) (a1cN a1cZ
 (a1cU 0xec810408e6ace64ca90e262a4c8a42618034052410a0c40a108885103201c007e00b) a1cZ)))
 (a1cU 0x656597370654654824758398474321211309a8675432103270a1314eca68402606122a1e59480d04eca4153cc32899021d8481a98675104322c4889512eca2468048d10aa61d9484c10a6a20c5d3b2992081d63048a976514203386510f512ca246086eca06269d950048ce78a844db3a81a109cb14489a7650134238e284f314ca806246bc341e2699410c84cf8643c54b2809219950c27a896510234336183841405203108c20a104c034007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xccea0ac0ca6ce8a90e286a468442218054112091210c0c20a409106025402a007e00c) a1cZ)
 (a1cU 0xa02b032ab91a424338b41911b2a099084d343aa118844d8849a68754231089910372ed0a86241135122e5da150c48226220d5c3b2a091844d302ab876541230898603730eca8624110462269e19508c41ad8c24dc3b22909835b1829a8765412306b430374ed08a6420d6c52269da1508c42208a255c33aa091835b142ab7685431206b428372cf0a86240d6c322a5a1d144c81ad86255b43aa09184410c2b96875423106b41838054112210c0c08a409205404a007e24a) a1cZ)
 (a1cU 0xec8ecac0e640ca8b0e848d064a6286224170ed2a86204ecd122e5da14c8051da220d5c3b299200b75284ab8765321406e850574ed0a86402d48922e9da14c1085979225d3b42a0118abd242b7986450231756321516eca62804e68612e5e19500c496606254c3b2a1018b260c2a869753102467e1838094411110a0c20a049406022c007e18a) (a1cN a1cZ
 (a1cU 0x76062650372661745847453231542109a8764532108ee2a18212051110c0c08a0294064052049007e02b) a1cZ))
 (a1cU 0x32822b3a83b212bb339a44c3a99920891884d43b2a1908289881a89765413204d8a09516eca84602751406e259d4d04810f2245c4b3a98a10229444b896754102340e882f730ca842609a4a09ee61950804ce0940c5cbb29a0902722488b976532140306485172eca8602460890626d9d4c9041008a24c5b3a990a01a314289a76541320258283530ec8a26405e03422a5d9504c80d1062544bb2a09181f40c2a98765402312541838054092210c0c2094064031007e249) (a1cN (a1cN a1cZ
 (a1cU 0x5676306547683514615713422541230a78964531208b0321803421241108a109408a06044c019007e02b) a1cZ)
 (a1cU 0x338318c3389832a1c231413aa918a21288544bb29a0812ab481a9867543102572883134cea682050acc066a19d50c049ec920cc53b2a188142218198a6753410279c1838114052091210c0c20a4054029007e0ca) (a1cN a1cZ
 (a1cU 0x67620437606546347872542351513120987a65430128e41a18214112031050c0c4090889062034007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTLRRR : E19B.Tree :=
  a1cN a1cTLRRRL (a1cU 0x2185c095d8c1d859e115d0d62594d0d490484229e59508c40434424c3d32a0990080882987a654130210110352f0ca846201a2112a5a1d504c8030c2154b43aa0981061841ba876543210118a05750eca86402231406ea19d4d084042a245d43b2a1908084442ba876543201108883570eca8642022cc0aae1d950c80445980d5c33a9a10808a2489b867543120112485370cea8620422490661ed94c9040440c24c3d32a1098087182987a654210310e30312d4ea6842020c32261add4c90404106244b53aa10980810c2896a7542103102183841421210c089205402c007e2e8) a1cTLRRRR

set_option maxRecDepth 100000 in
private def a1cTLRR : E19B.Tree :=
  a1cN a1cTLRRL (a1cU 0x20055819d4d011d8a154e185e1d8c95260d084842a1e5950c84025e02543cb2a189004bc02a8796543102097803530cea84620092112a619d5084c01242154c33aa1081824841a879654231009490950f2ca8426012920aa1e5950840c25240d4c33aa1908049448a9867542310090889530cea8426012110aa619d50840c24220bd4c329a1080333087a98654321003a608f530ca86240074c09ea61950c4080e980c53cb2a11880472848a79654213008e50514f2ca8420611ca05aa25d4d0840229243db44aa11880282447b689542130050484f6d12a842060a09061ea59508c40230c243d4b2a109804618287a9654210308c303314cea684200c852262d9d508c40158a24c5b3aa109802b14298b67542103056283441221110c20a401c007e3e7) a1cTLRRR

set_option maxRecDepth 100000 in
private def a1cTLR : E19B.Tree :=
  a1cN a1cTLRL (a1cU 0x3482a13829cc20133aa421c3b2c3b29ca439188908544bb2a1908012c04a8976543120025805512eca8620404b006a25d94d08400bc44544bb29a10800c884a8976534120019105512eca68204032206a259d4d08400bc24544b3a9a10800c844a8967534120019085512cea68204032106e61d950c8400ba485cc3b2a190800c484b9876543120018905730eca86204031206e619d50c8400ba285cc33aa190800c444b9867543120018885730cea862040311062add950c84009182455bb2a18900123028ab76543102024603374eca8642005ca426e9d950c840061424dd3b2a189000c2829ba76543102018503374cea8642005c9426e99d50c840061224dd33aa189000c2429ba67543102018483156eca6842005c6222add94d0840060c2455bb29a09000c1828ab76534102018303156cea6842005c5222ad9d4d0840060a2455b3a9a09000c1428ab67534102018283441220c10a401c007e4c6) a1cTLRR

set_option maxRecDepth 100000 in
private def a1cTL : E19B.Tree :=
  a1cN a1cTLL (a1cU 0x6908427037654814259876089473587652653941321096a875342100072112d50ea6482000e4125aa1d4c850001c814b543a99082003901a679853421000f1114cf30a6482001e21299e614c850003c41533cc299082007881a678953421000f0914cf12a6482001e11299e254c850003c21533c4a99082007841ba687534210006c1174d0ea6482000d812e9a1d4c850001b015d343a99082003601b769853421000e9116ed30a6482001d212dda614c850003a415bb4c299082007481b768953421000e8916ed12a6482001d112dda254c850003a215bb44a99082007441ab87654321000c621570eca68420014c22ae1d94c90400298255c3b2990a0005302ab87653210400a60372d4ea86420010a42a5add4d08400114454b5ba99208002284a96b753214000450552d6ea64208008a06e59e950c8400212854b3da9a108002248a967b53241000448952cf6a6428000890aa59ed4c841001120c34d3aa1908004190869b75342100043110d36ea648200086121a6dd4c8500010c1434dba990820021818697a5432100082a10d2f6a684200085221a5ed4c9040010a2434bda990a00021428697b532104004283821440a401c007e625) a1cTLR

set_option maxRecDepth 100000 in
private def a1cTRLLLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x300a31abc2a4302ba240baa18911b09053b4c22980945e0d0968a74350218ec191811441221103084c209088c061034007e04b) a1cZ)
 (a1cU 0x3b2ac3b1042382b39b2a391b099221890843cd329a0813d48819b876534102832c034ed30a86042bad1062a59d4d048147120c3d4b29a10842018168b7953420177a2838094212050c0a109406405101a007e0ca) a1cZ)
 (a1cU 0x1851d19c195142190d184a1660c94c9c84c42a59e1504c091a42854b3c298a01287844b976851403246889172ed0a26084a1d10a6a1d9448d01401814d43b28099226b301ba78652143050050974f0ca204689aca069e2595084c0de8c85bcc32921881bd188a798651032436a303512cea862405b8542e259d450c80c88a4544b3a909a0271142a987651302447228350d2ea82460644342e1a5d4d0840b70645c34ba892182710c4b9786531204472183803411241104c20a089404c007e269) (a1cN a1cZ
 (a1cU 0x4383283aabb239ab43219a1089219084dd3b29a00945b1488b6a74530218b21a18094211110c0c10a2094064048230407e04b) a1cZ))
 (a1cU 0x6546987057646723887539384213422511098a675342102bf091530cea86024492106e61d94d0480eaa44544bb2a08119d3481a8976543120394891530cea8246073910aa619d50048ce3220bd4c32a11881da2848a9765432013b0503172cea628405fc9122a59d4c8500c7121454b3aa081196924198a7653142038a309134eca864026d4606629d94c5080d70a244d33a990a01b214289a6754320132e283809441221104c20a406101c007e229) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xcae60a40cac508e690826a4c4286218094032051210c0c20a109406405102a007e00c) a1cZ)
 (a1cU 0x6ecad00ca0c64ef0c872a90448a2682241530cea6804313e122a619d4c8501ddc215cc3b2a188144e488b9786542103890903370eca806251309426e1d9508c061b12244d3b299200c041848ba7654103280e305156eca64208ff8606ea59d4c9005ae8a25d43b2a0118b4d142ba867532104874283530eca862050bc322a61d9504c09bf86254c3b2a0118bd20c2a98765421037a0183809403241120c04a208c061054007e20a) a1cZ)
 (a1cU 0x159dc18c4c0499a1d5950e108904d51c842619e94d0481db420d43cb2a1810b86481a89764531206188a16d12ea68024ac91062add950c049db980bdc4b2a18812b728197a8653410267e283809421205140c10a404c032019007e0ea) (a1cN a1cZ
 (a1cU 0x786067065761384568534345214223109b8765342108d6491821409241110c04a108c062054018207e02b) a1cZ)))
 (a1cU 0x3ac31032a3a2c48449b2bca93312499a09098854c3b290a18100c01a98765413201e90a152f0ca648202b2112a5e194c904053420dcbc328a1180f4448b9876523140158885730eca462802991062e5d94d04807f9844dc3b29a1008fb301ab7965432101fe52156f0ca860423eca069e6194850c03b0c25bc4b2891a0076182a79865214300ea303570cea4826036c522ae1d944d080598a255cb3a990a00ba142ab86751302416428314f2ca8642036c3422da5d48d0405d0624dbc32989200b30c28a796542103164183405241110c08a209404c007e2c8) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x1b3ba3041023942b2343a8a29299098854b43a29809471841b87a64530128fe90356ed08a62051bc9066de9914c806410c0d5c33a1a908490148ba9675430128d2283805421241110c10a208c06085401a007e0cb) a1cZ)
 (a1cU 0xc80c4e0ecb0cae6aec690e84a684226421530eca86204b81806a25d94d004a00240c54b3aa188140024198a7653410265c303134cea86024cb8505a9e2514c841e8868533cc21a8903d10c898a765431025b2183821411241109084a108c062054007e10a) a1cZ)
 (a1cU 0x6074305717635376507166541522434210b769854013262d8054cf12a82046c5b005e2e59500c85904823c5cb2a0091b1f901ab869543012640c11570d2a82064c7d80a2a5ed504c818f12234d5baa188131e188867ab54013263a1a1421141090a209088c064050228407e12a) (a1cN a1cZ
 (a1cU 0x3183282ba3339a42bc38a0a910999204c33d229900c71841b67a84530218f2903356ce8a64211c0c06e59e114c4822d920cbd431a2908478188a68974532018ca303821411241108c40a048905202a01c007e0cb) a1cZ))
 (a1cU 0xe0c8a0eac8ce260ca48d0430a6e246648a21136cea6842095e40a26d9d4d08052bc80c4bb521a9082558489a76854312042108534ed0a86204842106ae5d950c8412bb0155cbb2a1900a57601b79a64532104aa9216f50ca6824084120adea194d040908240bdd342a18901ac2427ba685431023584833570ca682406b060a6ae194d0408d60c0cbb5c29a09024c0c2976b8534102498183809421140a108c06405102a007e209) (a1cN (a1cN a1cZ
 (a1cU 0x8ce6f00b00ceae4ad0ac4a46224868218114051210c0c02a2094064049030807e00b) a1cZ)
 (a1cU 0x15dd4e181951cd1610d61d050d8884498261e9950c085dc440d5bc329a090382601b9876543012532882f72d0a68042bc8905e2ad94d0805d70c0bcdb421a8903a914889b765430126ec2838114412090a0a409206045101c007e0ea) (a1cN a1cZ
 (a1cU 0x2a8e206eea8cb0c870ecc864a462421821441211104c08a029405204902c007e00b) a1cZ))))
 (a1cU 0x2bb1082bb4b22938321ac4c22c39a2099909054b3c2a1908079a02a96785432010f340330cf4a8624029610a619e950c40852c20dbb5429a1080a4488b67985432101469056cf30a8640228d206dda2950c4804e2215bb452a188109c4419a876542310104609370cea864201c4c0a6e19d50c80438980c4b5ba99208064284896b75431200be50512d6ea8620417ca06de29950c8404c8c45345ba992080a2184b69a75412301243056d34ea82406248606da1e9508c40508a25b43d2a09900a0142b687a541302140283809241120c40a204901c007e2c8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xa20e4ca0ca4e62ed0e8ac68462a84218052091110c0c02a2094064052049007e00b) a1cZ)
 (a1cU 0x1a01954d9c195d1e08da090c85150c48426a19d50c0861ad00dcc33aa1900b8e441a987653420174e5036f30ca68042e94606de9a150c0854f0a0d344ba1a90830c0c8a689753420155e1838052111090c0c10a209406404a007e0ea) a1cZ)
 (a1cU 0x19419415cd98dd4a1d92151c508c90c442a259d4c09055e4215bcc32a19082c6488b9786532410586909734cea62048b10c06e5e194d0085609445cbc32988122bd281a8b67531240580285516cea60428a7c506e619d50c48157864544b3aa10982b10c2a8679542103532183803441211120c04a208c048834007e16a) (a1cN a1cZ
 (a1cU 0x3b1832032a3ab1c21aa1baa0919089305433da29900c6d250a687b5341208e0291811241121088c40a208826045101c007e04b) a1cZ))
 (a1cU 0x1c19141951d4d981d455061e190c4c88c5082e619d5040c90fe00bc4d32a118817c884789a65421303e9104f314ca840264aa206ea59d5004c912b00bdd34aa11881bf2447b86a5420132e2482f174ca68420664621e2e994c4900ce0c153dcb2a018919618179b6a5342103c22914f6d2a826044a4506e25a94d04809c06455bb42a11881180c4789a65423012221834112210c0a0894088464052007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x1603606567545617748353424122130b98765430218a88a18114091210c0c40a0290462049034007e02b) a1cZ)
 (a1cU 0x32ba42b40323b3a9ab241b889219928904c33d2289183d18429867a5410327030832f16c8a2640fb92125e2d9140c85c6240d433caa099030d444a86795412307da88550cf2a80426bb11062add950c481f6184455bb2a10983eb301897b64531207d451112f6c8a0462d2ca065ea1950c841a00a44bd432a09902f914497a8654031253a283811409221140c20a404c03041a007e1ca) (a1cN a1cZ
 (a1cU 0x574765056075436544836316241223109b8765341208c2291821409241110c10a048c062054018207e02b) a1cZ)))
 (a1cU 0x21d4d619c1195dc1194a1914a1d9048c84c426a1d94d0840924845cbc32980a1123482a968752013424490372ed0a6082448d112a59e1480c5091220cd343aa099011e2909a68752134024050534cf0a82460478942699e14850c09012244bd328211891b1888a79650124323230530f4ca2064844860625da9410c848d8a4453b4a80a119191449876a510234224283841403109084c10a206401c007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xce8a0ca80ec6a6eca848a2662c42418054112211090c0c20a109406404821a007e00c) a1cZ)
 (a1cU 0xc30eaed06806aca2ce6708e6a482844214f2d0a68042e36106e5e194d0805c6a40cd43b2299084473108ab6753412088c603570cea68402e2c90662dd94d0085c58c0dcc33a1a90843d0c8b98675342107ba183841411209120c04a108a05402c007e10a) a1cZ)
 (a1cU 0x7560656583705734627885621423243110a97685432106c90914f2d0a64802d62112e1e595004c9b2a415c533a9900a367301b978653241069250972f0ca64280d7ca0ae5e194c8051a9140d45b3a9a090361148a8b675320146a228350cf2a86240b54322a19e5504c8175862543b4aa091830a0c2b87695412035c2183803441205120c10a088c04a034007e1aa) (a1cN a1cZ
 (a1cU 0x6106306567542761384723454152130a89765342019032118034091210c0c40a2091060449034007e02b) a1cZ))
 (a1cU 0x195d92240d89e11cd9950e1e548d048494422a5d950c840afc21454bb2a190095f841b79865342103b49056f30ca68402769206a25d950c480bfa21544bb2a188117f4419b87654312038a505370eca86204714a066e19d50c480d71214dc33aa18811ae24189a765431203aa305134eca862047546062699d50c8413a0a84c5b3a9a0901ca14298b67534102394283841411209120c20a106401c007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x30313ab302ba29c23c311aa19098a1084d33c229810c540d0a96874350128a8191821411241105082c08a108c062054007e04b) a1cZ)
 (a1cU 0x31823b13c13032ba232c1abaa108998903cd3429a0903c9841b98765340127ccc034d12ea68204ad5105e62d94d0085ac940c3cd329a100c1b18198b76534021522283841411221108a109046404a01c007e0ca) (a1cN a1cZ
 (a1cU 0xec40c68ec0d0ec8e508a68a6224a6421841409211120c04a209025404902c007e00b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLLLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x68725704606573459583415323462110a9876435102903091809441203120c20a109406045102c007e02b) a1cZ)
 (a1cU 0x19c09d958d6015d9d951610d04c8c5084225e994d048218440cd3c32a19083e260197a865431207d0a02f512c8a6420fb4941ae5e14d0409ed920b4dbc29a0093fb141967a85432105341838214052090c094089064051032007e0ea) a1cZ)
 (a1cU 0xe6c8c086eaec606eae8cca8a422484261152cea82604a468126e1d950084d48d00cc33daa0189290844b9a67543120522a11516eca84062a4540a9a1ed50c08548224354dbaa0901a9028189ab7542130520305841221110c209086404842821c007e10a) (a1cN a1cZ
 (a1cU 0x675587107560576684547143224332108a9765430218cc621841409205120c02a108a05402c019007e02b) a1cZ))
 (a1cU 0x1c194c1950dd85811c9460de1c98850c85502e619d5040c905e00bc4d329892020a882789a65423013ff103752cea82640825812ea59d5040c8fcb00bdd34a992081ee2447b86a54201330c4833570ca684207886226ae194c4900f00c143dcb2a09811db1818ab695342103bc2910f6d2a826046245069eda14d08409786455bb42a11881430c49ba865432102201834112090c0a2094088464052007e1e9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xd00ecc8eceab090a42a6848626420f152c86a40325a206ea1a50d40864b220d5bcb1a2810c9628187b6934520192c2838414112090a0c04a109206204c034019007e08c) a1cZ)
 (a1cU 0xf0c0e20ca8ae830e6c64aa68264842c1811205141088c409028a06205102c007e00b) a1cZ)
 (a1cU 0x15959da0d541d8c9d2621d90904d04c8426a19d4d0085eb500dbc34a9a1083d5441ab87654320177e503516eca86024f0c6066299d14c841b10a85bd3429a100abb141b679854302164c183809241121090c20a049406104c007e0ea) (a1cN a1cZ
 (a1cU 0x343a832b8423340a9b98a0a19299209054c3b29a010c87188a96784530218e21a1803421241105090c10a209406084c007e04b) a1cZ)))
 (a1cU 0xe90ca0ca8a0ce2ce6b050832f30ca642664281530eca8642042b006a619d4850c077c22544b3a891a00ef842a9867512340153083730eca864203bd242e25d94d048077a445cc3b29a0900a94818b976524130118511572eca264803b4a0a6e9d940c5083e940c5cb3a920980ed248ab967513240118485174cea280641f490626dd9508c40460c854dbb298a100ed1849ab765304120fa303136cea846203b4542a6d9d4c5080460a2455b3aa098107d141b8a675423101261a1750cea4826024c322629d94c5080498624d43b2899200930c2a9876543210122183421211140c08a048c064007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x3081b2bb832a2a14343892918a211b0853cc329a010c93188a89674530219262a18094112031210c0c20a0494089064007e04b) a1cZ)
 (a1cU 0x1040ad0c6808ceaa8ce704ce8a6224642150ed2a86240dca106ea19d50c80618b00cdbc329a010b6e281a7b864532108803212f70ca68042fe0606e299d4d0085910a0db4c3a9a10843d0c8a689754310262c183811421241108a049408a06104c007e10a) a1cZ)
 (a1cU 0x3b1283b1a33c31ba032a3942a0a99091885d43b29900a356601b8a765324016a4a08f512ca68024b3c921aa5e15080c5749214d33c2a1009b0924178b69534102660290f14d2a64802c94511e69a15048c18e0a13c4db29a010ab30c8698a75324106261898114092410a09048c062054030207e14a) (a1cN a1cZ
 (a1cU 0x3832831a3ba89abc1c1a31ab211208904d3c321a80947e288976a85430218f21a1841405221103090c20a109084c034007e04b) a1cZ))
 (a1cU 0x31039a081bb2aa3b232c1cc093aa18930904c533a9a10825f848a98675431202e1083714eca842609b540aa25d950c48135a80dcc3b29a090268488a9876542031372902f512ca64820994a122e5d950c804ec940c5cbb298a101462449b8675321404c0485370cea82046504906629d94c5081280a24c5b3a990a021a14298b6754320140428350f2ca826409383421ea5950c8410c0644c53b298a1019a0c4978a6540231330183809441221104c208c061034007e249) (a1cN (a1cN a1cZ
 (a1cU 0x1636706573646813785423544152120896a74530128a21a1805441221110c20a109405084822c007e02b) a1cZ)
 (a1cU 0x1881959060195cd4e11e1c84d5044908c2a5da14d0085c9c20dd433a9a100c156019b7865430216fa5032f50ca86240fe0606e299d50c0855e8a0d3b44a299083ed0d0a7698543201610183805421241108a209408906104c007e0ea) (a1cN a1cZ
 (a1cU 0x576765065065734653847341214223109b8764531028bc4a1805411241120c02a208c060854019007e02b) a1cZ))))
 (a1cU 0x67257056154687207348656188354413321209a67854321019b40934cf0a8624033680a699e150c40866d00cc33d29a1080d88449867a5341201b108530cf4a68204362106dda614d08406fa425bb4c29a0900df482b76985341021be9036ed14a68420275112dda294d04804ea215bb4529a08109d4419a876543210170609350eca862402e0c0a6a1d950c4085c180c4b53a9a108067284896a75341200ce50512d4ea6820419ca06da29d4d08406f0c4534dbaa1908099184a69b75431201323054d36ea86204264606da1e950c840690a25b43d2a18900d2142b687a5431021a4283811241120c40a204901c007e328) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x778660357057425768345142362341109a76853420190a4918034092111050c0c20a409105402a007e02b) a1cZ)
 (a1cU 0x5995815d019d4dca14610c8c91490c442a61d950c40a1c600cd3c329a1083bf281ba7685341207884832f50ca68420f10606de9a14d0481df8a0d3b4c29a1083460c8a76895342105461834112051210c0c08a109408a064007e0ea) a1cZ)
 (a1cU 0xe6cac046e10e4e6acca88c62848a26421134cea82460bbe40a2699d508c4177480cb3d42299082ed888967b84513205d9103570eca84260bbd80aae1d950c84177300dbb542a19082ed488a76b85413205d8902f73148a4620bb4911ea62d14c48176120b4dc52a11882ed14469a8b5431205d82838094210c0a408a061054032018407e18a) (a1cN a1cZ
 (a1cU 0x6cee8ce0a500ac4ceaca8a2846248621841421211088c10a049205402c018207e00b) a1cZ))
 (a1cU 0x18151d9d1a4e149244c0c61e0dd4c549085829e6194c50811a28253cc329890222e501a78965341204689114f12ca642088b9206269d950c8411218844d3b2982109d130489a7653024142860512f4ca84620890a4225e994d0084e894444bd3299020a142828a7695340212b049114cf2a6084256091229da54c8500921214353ca98a0119314486a795310422e02850d4f2a6240860450619ea54d0408c9864433d4a980a11700c2867a95321043021838054032111090c0c408a034007e269) (a1cN (a1cN a1cZ
 (a1cU 0xeca0ca0a6c8b0cee4ae46426886242c1803241109084c40a109206204901c007e00b) a1cZ)
 (a1cU 0x29b832a0322a3a8a8c3c39b10b21899104c33d29a0903848419b876543021570c0330f6ca86204f81205ea61950c481c2980cb543a9a081333141789a654312056c183809421205140a408905104c032007e0ca) (a1cN a1cZ
 (a1cU 0x1b039b2813239bb2432b928a20a99085cbc321a890489448b8a764532108da2a18092111210c0c20a0494064051048207e04b) a1cZ)))
 (a1cU 0x753860654675840563743878643241321120a897651032432f802f512ca048624c6211ea6194084d0a3c40dc534a901a0931442b9a6852031428e882f750ca08246654a21ee6194050c8cb1423dd342a00919892507b9685014322e84893570ca08426624622a6e19440d08ba0c14d5b42a0109995150a9b6851034232c285405241090c40a089206021c007e1a9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x736576085043376654125442361120a976834501292d091803405221140c20a108c06405102881a007e02c) a1cZ)
 (a1cU 0xec2ac06e2f04c0a6e8c4ca84868a26421370cea86420e8a80a6e19d50c805d1500cbb45aa19083ed8429768b5432017db083734eca86420e8940ae69d950c805d1280d33c5a299083ed442a678b4532017da882d53708a6420fb4a09aa6e114c805f6940bcd5c2a19083ed18279ab85432017da303811241120c209406104c02a018807e18a) a1cZ)
 (a1cU 0x6084610536757466784197345432123120a8976542301720a09512eca64028e494069e5a14d0481c9a24543b4aa1009b944419a78654230171a50914f2ca84062cdca0a69da15080c5921214d3b42a1009b4e24187a965324106fc3090f52ca64280dc860a9da2550c481c086833c4d29a010b840c8a76985420315a8185805441221103088c209406102c007e1aa) (a1cN a1cZ
 (a1cU 0x23381b032b239bc1a1c2b11a8a0a909054c3b29a108483848987a64530128e01a1805441221108c20a109405104822c007e04b) a1cZ))
 (a1cU 0xe6c0ca810ae486b0ced2e46f08a82a464221530eca68240a1700aa61d94d040942e00d4bb42a1890283442a9768543102506883350cea68420820c0a6a19d4d080504180cd343aa19081a72829a68754320134e502f350ca684204c8609e6a194d0804990c0bcd3429a1082771487a9685432102f6284f52d0a864025ec505e9a6114c8413b8683d34c2a19081c00c27a698543201380183411221141088c20a409104c007e209) (a1cN (a1cN a1cZ
 (a1cU 0x655704657706536237262413324115097b6a5430128be2a1421241109090c40a029208846101c007e02b) a1cZ)
 (a1cU 0x3b2a389838b032a2c23913439209a9b108544b3a9a010c26901b786953401284a883570eca86402f00a06e9da14d080552920d45bb2a1809423181b76985430215ce183809441121090c20a049406102c007e0ca) (a1cN a1cZ
 (a1cU 0x24031328392a21b3c1ab1b0920a9908454bb29a10848f1888a6b74531208b81a18112211050c0c20a0294064050849007e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLLL : E19B.Tree :=
  a1cN a1cTRLLLL (a1cU 0x19d4c055d99e0d1501d4a14ca61e618d10488c42a61d94c50802950154c3b298a01052a01a978652341009f10952f0ca2684013220aa5e1944d00826440dcc3b2a118803b490b879654123004a90570f2ca82406095206e619d508c4025a285cbb42a1890044442b9768543102088883350eca48620144c222a59d50c48028181454b3aa1881050301b97685423100724a172ed0a486200dc922e5da14490c0109215cbb4289201821241b8a7652431007e3116f50ca6482011c6129ee19484d001f0c153dc329098203e181b8a6752431003a291714cea468200d8512e299d4490c00e0a15c533a8920181c141b968754231005c1a16f0d2a486200a432299e254c90400f8625bc34a90a1801e0c2b786952140303c1838112210c0c08a4054007e3e7) a1cTRLLLR

set_option maxRecDepth 100000 in
private def a1cTRLLRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x338313283392a1bb42b9a18918aa1085d3b42a18814894507ab864351029043118112211050c0c08a0294064052049007e04b) a1cZ)
 (a1cU 0xe4ce840ca8a0c6e904e704caa82662c421350cea6804304a806e5da150c805f9a20d4c3b29a0813f0281a79865432107dc3216f30ca68042e7c606de9a150c0857d8a0d34c3a9a1082ef0c8b76895340215321838212111090c0c10a049406404a007e10a) a1cZ)
 (a1cU 0xa60ca06a8cf0a9124ef08d0e64842c264214cf30a86240a2220a99e6150c40944440dbb44a9a090288442b7689534102510883530eca86420960c0aa61d950c8052c180dcb43aa1908185282b968754320130a50352cf0a684209e4922e19e550c840e61215c33caa19009cc241b69875432104f23214d12ea6842073060a9a25d4d0804e60c0d34bc29a108185142a697853420130a2838094412110a0c20a409101c007e209) (a1cN a1cZ
 (a1cU 0xce0ace0ca8ca6ec8aea6246868424218034091210c0c40a108a060434019007e00b) a1cZ))
 (a1cU 0x1d49991c5c190c1459d952610c850d4c8842a61d950c840eae0154c3b2a19009d5c017a896543120295084f512ca8620452a106e6a1950c840aea285c4d329a10811c442b89a6534201238882f734ca684207e0a09ee6994d0804fc140c5d3b29a0901e72428ba765341023ce482f374ca684207dc609e6e994d0804fb8c0cd5bb29a0901f61429ab765341023ec283411241120c40a109086201c007e1e9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xec60e8e4c06aac4ca84a282c686421811421209140c04a409206104c02a018207e00c) a1cZ)
 (a1cU 0xc0cae0ca8ac48f0930c7064e8462a64221530eca680430ed406a5a1d50c4822694854b43a9a009413281a967853401277648352f0ca86024ef0606a619d4d0482228a454bb42a1809394141a96785430126aa1838054092211110c0c109408a064007e10a) a1cZ)
 (a1cU 0x3b282ba082439b09bb2a44b910a1b1a90844bd329a0093c8881a7b8653412078ea03712eca68024bad105ea2d94d0841e3140cd43b2a18813bd24179b685432015382838094052410a0c409106103201c007e0ca) (a1cN a1cZ
 (a1cU 0x1636706573646813875423544152120b987654321090c8a1805441221110c08a109405204822c007e02b) a1cZ)))
 (a1cU 0x39c13032a0a34b9c02b143bc32c239aa091890544bb2a1908104c02a897654320120980350f2ca862402a220aa1e5950c40854440dbc34aa09900a8442b7869541302150883730eca68420208c22a259d4c904041182544bb2a1908081302a897654320110260350d6ea84620390a12e5e995048c0469415cbd32a090188d281a876b5432101ac49150ed6a8264024090aa1dad504c0848120cbc5b2a11880d6184978b65431201203052f16ca862042406065a1ed50c840720a443cb52a109808d1428796a54210311a283441221088c20a409101c007e2c8) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x382b33982b3a3ab14c121929a0a099084dbc32a190848c250a879643501291a1918054032111210c0c10a2094064050807e04b) a1cZ)
 (a1cU 0x1d95161d81909c19cd951e0c88c504d48421e6994d0409eac40cc5bb2a190843c51098b7653401283aa034cf30a86042cad10629e594d04820f140b54c3a9a0903c224178b6953420164e2838094212050c0c109406403101a007e0ea) a1cZ)
 (a1cU 0xa0ec60e90ec626cae0c8a2ec4282648a414ed30a86420d07005e2e594d0481a048434d43a9a09033f901ab869543210680c21752f0a86420cfd8066e2994d084190940bc5b52a1890321141867ba53412060c1834091410a0a049108c064049032007e10a) (a1cN a1cZ
 (a1cU 0x60616017545785736786353241432210a86794352018f68918054112031410a0c20a409084c031007e02b) a1cZ))
 (a1cU 0xe0a860a6e2e08d0ca8d062b086ec24486421134eca8624061640a269d950c408c2c80d4bc32a1890251882a97865431024a3103516eca6824097940aa2dd94d04092f280dc3b4a2990825d450ba76853421043a88574ed0a68402875105ee2990d48412a14455bc32a1908180282ab78654320130050356ed0a8624093490aadda150c40926920c534da9a0901480c28a69b5341022901838114210c0c0894064032029007e209) (a1cN (a1cN a1cZ
 (a1cU 0x40ac0e68aaec66d08d04e6c2a84822418414052031110a0c20a109084c034007e00b) a1cZ)
 (a1cU 0x1940d9195d41cd9a04dd460c4d0891c482a25d94c4811ec440dcc33aa18094126089b76854032177e48936ed0a82064fc890ae29d950c085a50c45c53b298120af518297a685413207ce2892f6d0a64082fd850a9da61148c05760685bcb42a00992950c2a6879531204666183805421241090a209088c060254007e16a) (a1cN a1cZ
 (a1cU 0x40ca8cf0e10c86b08d04e862ca642421809405203141090a209108c064052007e00b) a1cZ))))
 (a1cU 0x3c132033aa8431b9c33aa43b14aa198a091084b53c2a099006f90296a785413020df2032f0d4a648202f21125a1e9504c80424214b43d2a0981084841ba6875431200dec0574d0ea862041bd806e1e994d08405e2445c353aa1890084482b86a754310210890314d6ea846202e4a1229add50c840469414535baa190088d2818a67b54231017648914cf6a864202e890a299ed50c8045d120cb55baa19080bb18896ab75423101743052d56ea846022e86065a9ed50c8405c8a44b53daa118808d14296a7b54230111a283841411120a088a06401c007e2c8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4502665057644673873232164153210b87a64531208be1a18052211090c0c20a1094064051048207e02b) a1cZ)
 (a1cU 0x1d959d4195181d4951e0de0c8c490904c42de5a14c4091d9a20d4c3b29a100b77288a987653120475e5036f30ca68402b48622de6194c90060e0c25bcc32a091839c182b7a6853412062e2916f4d0a62840b00512dda2550c84172064544bb2a01892ce0c4b98675402136121838112031210c0c08a2094064048407e16a) a1cZ)
 (a1cU 0x567056404671654671353871234325210897a65301245a90836f30ca62804b4d412a1ed94c500969242543db2a0118ad14828a9765341025a0610d730ea68024b3c922699e150804d67120b44dba9a010acd0c8698a7531420596189811409241120c208c054030228407e12a) (a1cN a1cZ
 (a1cU 0xe8c0c6cb0e608aee8cca8a2648424261803441211108c10a408844a03201c007e00b) a1cZ))
 (a1cU 0x765065406741568732471988327342121350a967854312046380352cf0a846208c1112a5da15008c517a20c54b3a989201f03028b96754130231e60334d0ea624808a8a0a69a1d5048c105940bd44b2a190811c188798a6531420294308f134ca6248056c609ea259504c80898c0bd434aa190818814879a685314203dc288f50d2a82640618505e5aa150c841050643cb54298a101f40c47a689541320366183409241121084c10a209404c007e229) (a1cN (a1cN a1cZ
 (a1cU 0xcae82c0aece0c6ac64a4264824ae2681803409241120a109408a06044c019007e00b) a1cZ)
 (a1cU 0x4183293b9ab032a193ac2a3a09318a1084c3d32a00993f78429a7865412037a4c0372d0e8a0642bb1142da1e54c10857ea2245cbb29a1083003088b9765312405f66050f34ca68240fd8621e2699504c81fa8c24c35baa19083f40c8987a6542310688189811409221140a409045204c028207e14a) (a1cN a1cZ
 (a1cU 0xe6c0e4ae5020e70ca8a8ca824c86642150f2ca84603226212de25914c80644a445cc33aa0918466302a986754210391060374ed0a860431c0922e9da150408e2b120cbd34228190c7014497a684501238ac2838034212110c0c08a408a054032018407e10b) a1cZ)))
 (a1cU 0x195815c41e10d0a1c5a54de1951048c8d4422a59d4d0480afc81454b3a9a08115f901b97865431202b490572f0ca86204569206e19e550c840a32215c33caa19009464418a6975342102ac50514d2ea68402558a06699e14d08409b1214d33c29a1009362419a7865342102ba31134f0ca6842056c60a69e194d0804ad8c0c53b4a9a10814a1428a769534201294283841421109090c10a206401c007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xe0ac0caf068a7048ec28ac66482421809405241121082c20a109405104c02a007e00c) a1cZ)
 (a1cU 0xe6cce406ace0c8aace730e48a482862241314eca86403122406de25950c48222a285bcc32a18903934419a7b653420180e503530eca68240c889069e6194d0481d80a0dc3cb29a0904410c8a78965431206281838054111210c0c40a1090862034007e10a) a1cZ)
 (a1cU 0x19d1c1059811c521cd9520dd4944cd48842699e150480dc2420d43cb298210b83484a8796530241704905512eca60842cc5112a25d94c090557a215bc4b29809230a4418ab7653420170a610f712ca68204c44a21ee2594c500991942435cbaa1810b3f14896b875410325cc285811405209140c20a404c03021a007e16a) (a1cN a1cZ
 (a1cU 0x10ea0caaec0cad068eae6868422846421134cea86025206122a619d500c863f4225d4b3a29881481448b89674502318fc885174eca824611f8a0aae1d950840e40940cd5bb22899047e18498b76452013902303730eca8642119832226d9d508c06310625d43b2a08194620c28ab675401238cc183803421205140c08a409206104c02a007e18b) a1cZ))
 (a1cU 0x3083c22bcaa22c38b01b14314191aa1890854c3b2a190827c902a98765432014f920352f0c8a26409f580aa5e19144c093eb00d43b4a29188279444a87694512304f088550ed28a24069e110629e5950c8413c944453cb2a10982782828a7965421034f050350f2ca8642057462225e99508c412a8c24d3c32a19081531829a7865432012a630330ed48a642095452229da5148c40ae8a254bb4229188153142a97684523012a62832ed148a642094c321e5aa1508c412986254b43aa190824e0c2a968754320149c1838114091410a0a409206204c007e2c9) (a1cN (a1cN a1cZ
 (a1cU 0xaceec6c0a26086e8cb02c28464a8e241803441209120c04a408904a03101c007e00b) a1cZ)
 (a1cU 0x3b2833c12a3b02313b2a43c9a118a889903cc5329a010bd9881ba786543120706c034d0f2a86240a711066e1d94d00494c120c3d5b2a1810c2018196b7854301274c283841421209090a209046405101c007e0ca) (a1cN a1cZ
 (a1cU 0x57065068674537565874342112432108b6a74532018ee1a18054211090c0c02a2094064049031007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLLRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xec40ec0cac70ae48f08ac628a8244621809405241120c10a028c062054019007e00b) a1cZ)
 (a1cU 0x28828b3b832a322a429c39b211b1908904533ca9a100b8484197a86543120738a03530cea68240a4d10626dd950c409b0980c4bdb2a18093e3281879a6543210638183821405209140c409104903202c007e0ca) a1cZ)
 (a1cU 0x3b21a93383b0832a30b939a92889a1a1053b4c2a19082acc0178b96534120565203570d2a86420ac9805ee1a950c84158920cc5d329a0902b1181876ba5341205521834091410a0a049108c064052029007e0ca) (a1cN a1cZ
 (a1cU 0x66477053604634762825754213213150968a75340218d81918034112211050c0c40a109084a034007e02b) a1cZ))
 (a1cU 0x82015766743847625073548657451332120a897654310239320356cf0a6248084d80ae619d500c4909300dcb3c2a1908217448b967854231042c88334f0ca62840814a122de594c8501049414dbc32a0901a02281a978654132029430912f4ca824606b060aa1e59500c84a38c0d43b4a289181531509a76853142026828930ed4a80462454506299e550c8410786444b53a98a101a90c49867a540231350183809421141084a409206104c007e229) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xeccec3080c2aa8e2a4868a6464218034052111210c0c08a409108a062054049007e00d) a1cZ)
 (a1cU 0xec60c40ca90ce6a68ce64a84262842a1811241121088c40a028a06105041c007e00b) a1cZ)
 (a1cU 0x617065406455167647387432345311220689a753102470f083370eca62408c518065e2d94c9005ef2423d4c329a100ba33087a98654213079a6052d50ea68240a545225aa1d4c50818b0a23cc532a18813dd0c8698a7532401660189811409221140a408845204c030207e12a) (a1cN a1cZ
 (a1cU 0x62478657063558638276514332142109ba674530218d42a18212031090c0c04a1094064052049007e02b) a1cZ)))
 (a1cU 0x3b1c31ba883b1032a3ac3a49c99422892109854c3b2a190810dc04a987654312021b805530eca86204437006a259d50c84057422544b3aa18900ae842a896754310215d083730eca864202b9212e61d950c480572415cc3b2a18810ae481ab8765342101a2509570eca68240344a0aae1d94d040868940cdc33aa19080d12449b8675431201a2485370cea86204344906a2dd950c840688c2545bb2a18900d1182a8b765431021a2303316cea6842034451262d9d4d0480688a14c5b3a9a0810d1141a89675432101bc1a1530cea68420378322a61d950c8405106254c3b2a18900a20c2a9876543102144183411221140c20a108c064007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xcac90070aeca8eec64286a6248241803405221140c20a108c06404903081a007e00c) a1cZ)
 (a1cU 0x6c0ca68cf0acf090c8f0ae68a2426442150f2ca86240d56206de1a54d0481aaa20d5bc329a010b71281a9867435120880491350cea86420f84906e25d914c482200c85c53b29a1083e118197b685430216e22838094412110a0c20a409106041c007e10a) a1cZ)
 (a1cU 0x31023b4329b82a342b3a39c22a0990990853cc329a081315488a87965324015f890950f2ca64028c492069e5a14d0481af224543b4aa11883554448a79653240164850914f2ca64280cb8a0a29e594c84119c940c53b4a99200b4e2448a7695320416a04850f52ca64082d0c60a1ea594c8411a40c0c3d34aa1900b5c15087a695321406b0285805441209121082c20a406101c007e1ca) (a1cN a1cZ
 (a1cU 0x60767065368455763148751243432210a76984530128e41a1805403221141090c20a409084c031007e02b) a1cZ))
 (a1cU 0x195c1890194d15e05985ce2091c508cd48422a5d94d048135481454bb29a08126a901b9867543210446c05730cea8640288d806a59e150c8413722154b3c2a1900a6e4419b68754321048650536d0ea8640290ca0625e9950c8409a0c144bd32a19009341818a7695432102a228514ed2a86402544505e5aa150c841230683cb542a190819a0c2796a85432013341838094211110c0a2094064049007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x6ec04e0caeb08cca8f084a82426c4621821411241108c04a028c062054019007e00b) a1cZ)
 (a1cU 0xcac6eeb08c0e8c4ca93046884262a4621530eca68042d8e1229e2594c8105644215c4bb298209363444b879653021459088374f0ca84603040a12e61d9508c41f31225cc3b2a10983da242b98765421037f84832f50ca86421040622a25d950c805f30a4544bb2a09183fc142a89765412037b4283841421209102c10a209046401c007e18a) (a1cN a1cZ
 (a1cU 0x60657042673855864862325431314120967a85340128bc191803441211121084c109088c062034007e02b) a1cZ))))
 (a1cU 0x83b282943bb2a022c3b342a1cb9942191890854c3b29a1080cf904a987653412019f205530eca6820433e406a61d94d08406142254c3b29a0900c2842a987653410218508356f0ca864203cd812ade1950c48079b0155bc32a18810f3601ba7685432101a688974ed0a8624034d10ae9da150c40869a20d5bc329a1080f2284ab7865341201e450556f0ca682043c8a065ea1950c840660c24bd432a18900cc18297a86543102198303730eca6842038c5222e59d50c840320a245cb3aa18900641428b9675431020c828330d4ea86420398342e9a5d4d08406a8625d34ba9a0900d50c2ba6975341021aa183821411140a409106204c007e348) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x16748656597308251287353246243110a76985340218f61918094112031210c0c04a109408a064007e02b) a1cZ)
 (a1cU 0xea90c8e4ca0ace0ca8e84ca82467026420d34f0a86024dae421a69e150804dccc80bb45caa098136a884ba9875403126d6c097530ea80426e65806a1a6d50c409b52244d43daa00993ef24268ab75410327de3058054210c0a2094064051028818207e10a) a1cZ)
 (a1cU 0x3832a0343992b39ac3420bc2909aa219083cd342a190830b901876b95431206151037530ea86420b55806de9a150c84184a80c5b3d29a090308241876ba53421059e1838094050c09408a064051032029007e0ca) (a1cN a1cZ
 (a1cU 0x7406306554366435837453124122170986b75430128e61a18114211030c0c40a2090460849034007e02b) a1cZ))
 (a1cU 0x1c190c1951d60998de0914e2119c548c49042a61d94d048123e0154c3b29a081247c017a9685341202a3084f52d0a68204546106e26994d0480aca415c4d329a0811594819b8765431202e6505370eca862045cca06ae19d4d04810212155c33a9a0812042417ab9653421048c3113570ca8624086060a6ae1950c4090c0c0cc5b52a189018b14298b6a543102316283411241120c40a088906201c007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x8a0ca04aca8eae6d06e46c4224868218214051110c0c02a0894064049032007e00b) a1cZ)
 (a1cU 0x19501d581d58cdd520dd9204d048489941e26994d0085ca440d43db29a100ade481b97865430216d4882f750ca68240e18c062dda54d04099e120b3d4c29a09030d14887b695430125622838114412090a0c04a405103201c007e0ea) (a1cN a1cZ
 (a1cU 0x60417486505365764831751432326210a76984350129141918054112411030a0c20a108c054030807e02b) a1cZ)))
 (a1cU 0xd994a1dc19511cd60e618a119d0944c4482a61d950c480e4c885c4b3a980a11c8502b897653021438ea0352ed0a48062645122e5da148c104c1221453cb281a091c62848b79650312435a50334ed0a846025509426dda14c90049a9224d3c32882191b6184a978650134237c30534f0ca02468618606299e54108c4d78644533ca80a191980c4a8679510342350185809405141082c409206102c007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xa704ae0cb0608ecec8c84228664a20f12d46a820525a106e62994d004a4b240cdd33aa19084973019ba76354210928183811421209140c04a408a05104c032029007e08c) a1cZ)
 (a1cU 0xcaec4a50ec0ac8c4f07068e684228a6214f12ca8624112e2229e25950c085d6c40dc4b3aa0190c4c5019a7864513206c450934f0c8a2460fa8a0a69e19148c41a5940d4bb422918843c244a97684512307d848552ed08a2604fac906e299d14c842250a44bdb42289183ac142a8967450321756283712ec8a6420c38322e25d9148c41f6862544bb2289182ed0c2b89764523015d81838054412090a0c109208c062034007e20a) a1cZ)
 (a1cU 0x3b2bb2c100b1b821332a43a9891a21a8904c3d32a00993ad88198a7645312073aa11314ec8a4260e31406a1da550c481d122454bb422909830c442a87695430125dc88314f2ca84620eb0a122de5914804dd5940c533caa09903aa2449a76845123075248514cf2a80624ea0905e69a114c841948a4345bca2899034014479a6845032153a2838094112410a0c409206203041c007e1ca) (a1cN a1cZ
 (a1cU 0x5106765057364671872342363154210b78964350129083118112031210c0c04a2094064050849007e02b) a1cZ))
 (a1cU 0xe0c6a0c690ca804aec8a70f0ec64822a6421172eca862409fe80a2e5d950c4093fd00c3d34a9a10827784897a685431204370852f4d0a8620486e106ae59d4d04813fb0155cb3a9a08127f601b7a965432104ee9216f50ca6824086d20adea194d04090da40c55bb29a0901ab1828ab76534102356303356cea862406ac50a6ad9d50c408d58a0db3cc29a0901370c2b679853410226e183809221140a108c06405104a007e209) (a1cN (a1cN a1cZ
 (a1cU 0x3b2b829b3b832a1b2bb2210991a08904c33da9a10845c248a687b5431208b82a1441211121084c20a409108886021c007e04b) a1cZ)
 (a1cU 0x85c0d59d0dd60d8195260dc5950c490842a25d94d0805ebc20dcbc32a1890429601b98765342108504830f56ca86025040606e25d94d08417f8a0cbc5b21a9083620c8b8796543210582183805411221140a109088c064052007e0ea) (a1cN a1cZ
 (a1cU 0x635766840457645783764512123321098b6745320191c2a1841409205120c20a029106404901c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLLR : E19B.Tree :=
  a1cN a1cTRLLRL (a1cU 0x6745706545864720485367149839526112332109a8765432100b3409350eca8624016680a6a1d950c4082cd00d4c3b2a190804f884a987654312009f105530eca8620413e206e299d50c8402ca825c533aa1890059502b8a675431020b2a03712cea8642013d112e259d50c48027a215c4b3aa188104f441ba876543210070511750eca864200dca12ea1d950c4801b9415d43b2a18810372819a7685342100ba49136ed0a846201049126dda15084c0209214dbb42a1081841241b7a865342100ba3114f70ca846201046129ee195084c0208c153dc32a108184118198a67543210070291314cea864200dc5126299d50c4801b8a14c533aa1881037141a79684532100b61a14ed30a864200c83229da61508c401886253b4c2a10980310c2a76985421030621838112210c0c2094064007e427) a1cTRLLRR

set_option maxRecDepth 100000 in
private def a1cTRLL : E19B.Tree :=
  a1cN a1cTRLLL (a1cU 0x157635864790475280675278364968353421210a798654321004b8054f30ca86402097006a5da150c8401242854bb42a1908023842a9768543201047083316eca6482008941262dd94c850010a814c5bb299082021501987b653421004491130f6ca6248008520a61ed94c481010a40c5cbb29920801d3048b976541320038605172eca82604070c062de594d08400e94445bcb2a189001c2828b79654310203850314f2ca4862006c9222a5d948d0400d922354c3a8a19001a2426a987514302034483134eca8462007c541a6e1d4c9040100a234dc3a9892001e14269b8753120403c28312f4ca8642007c341a62dd4d08401006434c5ba990a001e0c2698b753210403c183441211108c208c034007e3a7) a1cTRLLR

set_option maxRecDepth 100000 in
private def a1cTRLRLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x13b31c03282baa33cb9c22a188a1118855c3b229900c802509b876435021900491841405221110c08a109206025402c007e04b) a1cZ)
 (a1cU 0x1cd8995e0215c41d95d91520c50950cc481e1aa550c481cf420dcc3b2a18093e7601a798654310268a882f316ca86042d5ca061e69950c481e80c0c354ba299082ed15096b78543021526283841421211108a049206404901c007e0ea) a1cZ)
 (a1cU 0x41883290230c3bac49a21ab43b1a2b11890853b4c2a1900a31881b6789542301462883530cea86420728c22e25d9508c40e5182544bb2a10981df302a897654321038c60352d0ea826407f0a12a5a1d5048c10494154b43aa09901f9281b97685431203e049172ed0a8426080490ae5da15084c0f6120d3cc32a09901f0184a79865412304023054f30ca824607b0606da5e150c480fe0a45b4bc2a1098209142b69785431203f2283805421241088c40a209101c007e249) (a1cN a1cZ
 (a1cU 0x23a8231b9032b12c3c3aa0b19291a08854c33aa18904570d0b98765341208ac1918034112210c0c20a1094064050828407e04b) a1cZ))
 (a1cU 0x50915270a8ce70cea0e4acec68a68242241530eca8624064e406e259d4c4900f6a8154c3b2a01909ec501b97685431203d689150ed2a840627a910629a5d504c80f49424d343a990a017f2828a7965430212d250314ed2a846205189122dda550c48091920d43cb2a09901e71848a7965412303d030552f0ca806427986061daa550c840f206444b53a98a101e30c49768a5402313ba183809441121084c209406102c007e209) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4ce1028e20a6cb06ea8a2664cc4821841421211104c10a088a06405023201c007e00c) a1cZ)
 (a1cU 0x6065615870376574582984262341541320a98765412308a0885530eca824070ed1066a1d94d0086149444d3c32992084052849a786532014890503350cea680250d89226a19d508c42089224d433aa1009c2a241a798654230181c309314eca6408313860a6299d50c40a260a84c533a99200c1414498a675320418562854f30ca680250c0322a1e594c900580862543cb299020b180c2a87965321046061838094052031210c0c20a1094064007e22a) a1cZ)
 (a1cU 0x195c195015a1e159611ce18d10c488c44829e25950c805dd440dcc3b2a1900bb4481b8a67534021588603530cea68402e08906de9a14d0481cf8a0d3c34a1a9083a90c8a68795342016f8183805441211088c10a208c052034007e0ea) (a1cN a1cZ
 (a1cU 0xc0c48e8d0e40b0d0a686ea268462a421803405211141088c20a404c032019007e00b) a1cZ)))
 (a1cU 0xca0aec6af2c680906eccb084f2470842642214f2d0a846203de1429e5a150408c58420dcbc3290a18102604a9786520134200c034d30ea428603e91129a25d4c49006a2215344baa01890b74418a9765413201d4621152eca68420338c222a5d94c08503d980c53cb29a0900d02888a7965314201da50912f4ca604281f4a061ea594d0840400c443d4b2989200cb182978a65312040fe3034d2f0a864203685429e5a14d0480620a453cb42990a007a142a69785421030f02834ed30a682402d032299e614c90407586253b4c2990a006f0c2976a85301240d8183811405209140a409204c007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x33b2a8323833a3139c1a9091aa19208854b43a2980947a441a987654312091a60352f0ca8624121ca065e9a0d50482488a4544bb2a1890486141a87965431209061838094112051410a0c20a409104c032007e0cb) a1cZ)
 (a1cU 0x2ccb0ace6ed0a804c82e70446a8846221530eca862050ef00669e190d4481d61444d3c32a19082de281ba7685341208104832f50ca86421020606de9a114c841d60a85bd3429a0902de141a67895342105e21834052111210c0c20a0894089064007e10a) a1cZ)
 (a1cU 0x6c0ca090c2cae8b028ed0e68a24462641530cea86042cba106e25d950c80597240c55bb29a108304301ab86753401265e483316eca68204cbc606a61d914c841948685cc33a1a89032d0c8a987654321064a183841411221108c20a108845402c007e10a) (a1cN a1cZ
 (a1cU 0x76367850764063774565451422133210a97684531208b44a1841409211120c04a208905402c018207e02b) a1cZ))
 (a1cU 0x65573866875442867085437652412321310a89675342104b3211134eca86420852406e259d4c9041282825c4bb2990a0205502a8976540132404a0372f0ca6428096920ae1a5d50840d1ca40cdbc329a1082572888b7965421032aa50314ed2a62840960912699e1500c84d6920d43b4aa0990187144a976853124049e28514ed2a80462590505e5aa1504c812706844b3d2989202040c2896a75403213361838214051090c0c4089062034007e229) (a1cN (a1cN a1cZ
 (a1cU 0x17667506506373548856443522134120b98765430128a21a1811409221140c20a048c064050229007e02b) a1cZ)
 (a1cU 0x7344677056305278654938265162213410a87965403216b10894f12ca60482d5610ae1e594d0805892245c4bb2a11883e4444b978653124080450574f0ca80427030a06e5e1950c481c11245cbc32a0118ad6242b97865402136da4832f50ca8240703c60662dd914c841c60a853cc32a19083c7148a79865402136e8283803421241110c40a049206081c007e1aa) (a1cN a1cZ
 (a1cU 0x1607365027647614653825344153210b8a674530218dc2a18052111210c0c20a0294064050849007e02b) a1cZ))))
 (a1cU 0x2eed06a8046d0ea8a2f0d12c72e9086a424214d30ea864202c700a9a61d50c80458e00d3c4b2a11880ad484a879654213015090550f2ca842062a12069e1a550c84056a24543b4aa09180a8442a8769541203150883152cea864201a0c222a5d9508c4034182454bb2a10980613028a9765421030c260312f4ca84620214a1225e995084c03794144bd32a108186f2818976a54321010a49112ed4a824601bc90a25da950480c37920c3d4b2a11880a418487a9654123012e3050f52ca8240625c6061e9a550c840520a443d34aa109809714287a6954210312e283441221111088c20a401c007e308) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xceca0c48e0c8aaf0d0e644a682628241805441203121090c109088c062034007e00b) a1cZ)
 (a1cU 0x191da0d8115c19e09215ce195448d084c426299d500c4a1b2824c533aa1009c35501a8967542310790889512cea84062e4d10aa259d50084ddd220cd43b2a18813652889a876542130860505152cea86420c549222a59d500c49af122454b3aa08192c224298a76543120868311314eca842070cc6062699d50c085e78644d433aa09183840c298a6754120376c1838114032051090c0c209406402a007e1ea) a1cZ)
 (a1cU 0xd0aec8e0ac6084f084acc70e28a64462214f30ca68204b09222a1e595080c55e24153cb429a0092c2448a876954230157888914f2ca64280b20a0a29e594c841163940c53b4a992082c82448a76953201458e4830f52ca64082ae460a1ea594c8051508c0c3d34a99200ab914487a69532104542283803441221109084c20a406101c007e18a) (a1cN a1cZ
 (a1cU 0x33ab02bb2219383a14329a1a891098b04c533aa1810c71150967a85340218de191841411203121084c20a109084c034007e04b) a1cZ))
 (a1cU 0xc02b40c33a11abb22412bcc3b22991908854c33a9a0901fd902a98675341023fb20350d2ea6842048520aa1a5d4d080490a40d43b4aa189020e442a876954310241c883152cea684208a8c0a2a59d4d080515180cd3c32a18901922829a78654310232450350ed2a684207d050aa1da54d0804fa0a0d3b44a9a10818a0c2a7689534201314183821409141090c10a404c032007e1c9) (a1cN (a1cN a1cZ
 (a1cU 0xec6ce4a0c4e0e6ce8aca8a2848266421841405221110c10a088a05402c018207e00b) a1cZ)
 (a1cU 0x3b2a2c33839b03a4132a3194109a09a90843cd32988213f38829b8765401237a0c03730eca80642bb1142da1e54c108598a2235cbc29a0093062486a79854203160e4850f52ca86420fc86221ea594c9041b60c2345bca9a00939914868b795304127d22898114092210c0a0494064052018207e14a) (a1cN a1cZ
 (a1cU 0x2636706576346823857413544251210ba6784532108d08a1805441221110c08a029405204902c007e02b) a1cZ)))
 (a1cU 0x1519dc189019498dc521cd5e0584c94d048226d9d4d08409fc8144db3a9a10093f901a976853412027d08552ed0a682044fa106ae5d94d08409eb0155cbb29a10093d601b79865341202789056f30ca682044f1205ee1a550c8409d9213dc34aa190093b2419ab865341202743053570ca682044e8606da5e950c8409c868453dcaa19081380c28a7b9543201270183811421140a208c064050829007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x304606572484765238245163152130a869745321092a1918054412111090a0c10a208c052048234007e02c) a1cZ)
 (a1cU 0xec4aecc0e6a0c6aee6930846682a2844214f12ca86420cba106de2594d048197220d4bc329a1084042819a8764532108784a1750ec86a2410f0922a61d950c841ef920d3cc329a10840c181a79865432107ea283841405221110c08a109206401c007e10a) a1cZ)
 (a1cU 0x33a39c32832a00bb1a1c432389a92110a84bc532a0091b72881ab7865403126e2c094f2d0a80462cc510a99e6150084db7a20b5cbc22909831d2507a96853412068a490f156ca86042db0621e2ad9508c41b70c24c53b29a09036b14897a865321406d4285811441221088a409206025041c007e14a) (a1cN a1cZ
 (a1cU 0x20e8eac50090a2ca86f0ca8e642c46218034412111050a0c10a409086201c007e00b) a1cZ))
 (a1cU 0x3831a81b0c32a010bb2cc23c3b1920aa190845cbb29a0901f0a028b9765341023e14030f4d2a6824082a10a1e9a54d040905420d5cb3aa18901f0602ab9675431023e0c036f52ca8624082920adea5950c40905240c55bb29a0901de1828ab765341023bc303356cea8624077850a6ad9d50c408ef0a0db3cc29a09012e0c2b679853410225c183809211140a208c06405104a007e1c9) (a1cN (a1cN a1cZ
 (a1cU 0xe8602a0ca8c70e2e6aaecca4268442818112411090a0c40a208826105041c007e00b) a1cZ)
 (a1cU 0x323b8130b00a43c1ab2a41a129099a290844b3d29a0093cf841a87965432016f49034d30ea68420a5d1062add950c8060e980bdc4b2a18812bb28196b87534012650283821405209140c10a404c032019007e0ca) (a1cN a1cZ
 (a1cU 0x706576948043754637582416533122109a76854301290c4a1803405241121090c40a209086101c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLRLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x1065053458767832626814625323114089a675430219022a1805421203141090c08a409206104c007e02b) a1cZ)
 (a1cU 0x6078627045657636934854825142331210a8976532401862a09512eca840630b540aa5da14c9005e2a2254bb42a10983b94427a89653420186051114f2ca84206c6ca0669da14c9041aa9224d3b42a1081afc24189a76542031764305314eca84026fcc60625a9d50c841c08684c353a990a039e0c2986a753210479c1838034052211090c0c2094064029007e1aa) a1cZ)
 (a1cU 0x5676057485737645076263522134312410987a653104255710534f0ca82406aa98065ea19508c054f28235cbc29a010aa92489a768542013550482f16d2a68042a54521e2da54c1085488a2433d4aa18812a30c8967a85413025361898114092210c094088464052030207e12a) (a1cN a1cZ
 (a1cU 0x7606506548626713782334252143150b98765431208ce8a18094211110c0c04a1094064048232007e02b) a1cZ))
 (a1cU 0x115c191419515219c9a108dce148dc4c4482a25d950c408fdc884d3c328091a212601b967853421041689172cf0a6248081d10a69e1940904ce414245bcb2818921f92819a78650143222630952f0ca206844c460a69e194048d0a60c0d43b4aa01909521508a76950143226628950ed2a2068445050a299e54108c4cf8644533ca80a191960c4a86795103423b6185809405141082a409206104c007e1e9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4c8e0e40c8caa42a86a26c68421405241121090c10a089408a06204c031018207e00d) a1cZ)
 (a1cU 0x2c0c4ca6eec26084e8caa86482642a18112051090c0c409028a062049034007e00b) a1cZ)
 (a1cU 0x1a024511d94195c5618de11cd4d048c8842a61d950c409e9b00d44b3aa18813c14418a9765430127b0503134eca68204b1c6066299d50c0499c8a0bcb5429a0903d10c898a76543012794183811409241121084a209406104c007e0ea) (a1cN a1cZ
 (a1cU 0x60477485606355746781351432326210a97685430218d64a1805403241121090c10a208c054030807e02b) a1cZ)))
 (a1cU 0x4cf088ec70a0ec406cae730ec5128aa6224821350eca64820382212269d9508c404044144d3b2a11808808819a8675324101c1089134cea8462020210a2699d508c0440420dc53b29a1080e0488ba976543210100905752eca86402201206e299d4d0840702245d4b3aa1908080442ba967543201100883172eca68420380a22ae1d950c8404014155c3b2a19008802818b9675342101c0491570cea8642020090aae19d50c80440120d4dbb2992080e018498b76542310100305316eca84602200606a6d9d4c9040700a24c5b3aa118808014298b67542301100283821441210c08a406201c007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc070f0cce8a0ca6ae8a864228446218114412051090a0c029208c062049034007e00c) a1cZ)
 (a1cU 0x650538257460427675448734132613210786a954321087f084f0d52a864030fe106e9e1914c842203015d3c3229900c40601b69874531206808856d30e8a6204d01105e6e1950c841a99813cdc32a1900b5330187b9654312087c3050f72ca862050f86059e2e4d5084221864343d4a2989030e0c2687a945310261c183841411221108a109205404a02c007e1aa) a1cZ)
 (a1cU 0x650750536826756487354871243432110a98764513026b912172ed0a86240d1d122de5a14c8501a1a214c5bb298a0135d30498a765321046a860352f0ca64280d3ca0aa5e194c8411a5140cc5b3aa1810b1414898b6754231061e289316cea82046bec506e19e550c8419b0645c33caa091832b0c2a967854201363c1838034112050c0c40a209084a034007e1aa) (a1cN a1cZ
 (a1cU 0x339032b39032a1ac3c2b9a29898920904c53b21a900c7f888a89675431208e01a18034212090c0c10a2094064050429007e04b) a1cZ))
 (a1cU 0x18819418a10de151c9915ce1d91144c4c8429da614d048137c44533cc2a1810a34881b67895314204de8896ed12a806428d1106a25d950c8412b18854c3b2a10981b2302a987654321036260350f2ca82640978a12a1e595048c0d3941543cb2a099016c281a87695413204dc48950ed2a8246094090aa1da5504c80e3920dbc4b2a189026e188b78965421304a03056f12ca8624071c606de1a550c4812f0a45bc34aa10981a7142b78695431202d82838054412090a0c10a409201c007e269) (a1cN (a1cN a1cZ
 (a1cU 0xc0c68e0e8acae8cce70a8a42862464218114052031410a0c409206102c018807e00b) a1cZ)
 (a1cU 0x313832c31013b2a9ba33ca419aa0a091884d433a9a0093d3848a9876542103721083750cea68403055122e61d9508c4209a2255c3b2a0118c0328298b7653024181a305316eca6240903c606ae19d508c41b38a255c3b2a1098354142ba876541023588283370eca84602e303426a1d950c481c28644d43b2a0118ad80c29a876540213798183805421241108c02a209406104c007e1ca) (a1cN a1cZ
 (a1cU 0xe0c4eac60ce6a90e324b0a84c68622418094032051110c0a4092089062054007e00b) a1cZ))))
 (a1cU 0x382c902bc09a343a83c8b1ab1441ab18a21108533cc29a1080ca884a67985341201951054cf30a6820432a2069da2550c8406542253b44aa18900ca842a7689543102195083730cea68420329812e619d4d0480653015cc33a9a0810ca601b8976543210194a09712eca8624032940ae25d950c40865280cdbc321a9080e32889a7b65342101ae50934f6ca6824035ca0a69ed94d04086b940c5bb52a19080c02448b76a54312018048516ed4a862043009061ee994d0840600c243dd329a0900c018287ba65341021803032f6d08a642038c5425e9ad50c8406b8a24bd35aa18900d714297a6b5431021ae2838414212109208906401c007e348) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x7065394640675586778144523631212098a674351028d02918094112031050c0a409108a062054007e02b) a1cZ)
 (a1cU 0x18195a15d1c91a0c120d5d5190944cc8442a619d5080c61ca8154c3b298902437501a968753410286c51134f0ca846210c4a1269da1508c41c91224d3b42a1009bbb241a79865342108683114f30ca64802fcc612a25d94c8105c70c154c33aa1180b72144a98675420317ae285530cea84206e6c506a5a1d50c841ae06854b43aa1180ab90c4a96875421306901858094052211030c0c2094089064007e1ea) a1cZ)
 (a1cU 0x195c18d0194d189d5d1a61c8904d4484c1e62994d008581c40d4bc32a18902f6601b78964531205da8a16cf12a86024b89105e6a1950c48181180c35cbaa18092fd141697a85432105e01838114212090c0a4090454049032007e0ea) (a1cN a1cZ
 (a1cU 0x5702803746568467276542315131240986a75432018eb1036cf148a60431d91066ad9d14c8422c180c533da29881473241a7b965430128dc303821411241088c40a049105202a01c007e0ab) a1cZ))
 (a1cU 0x56306278056468475476538372432115210a8976543210481211134eca860425c2406a259d4c5080d3a82544b3a989201a3502b9876543102258a0352f0ca624808f520aa1a5d500c851ca40cdbc329892023f2828a69754103229a50314ed2a648208f8912299e5504c08b5920cc3b52a189023c148a976853142037028930ed4a824606d85061da695048c0d006843b54aa190818b0c8876a9541320252183821441109084c108c062034007e229) (a1cN (a1cN a1cZ
 (a1cU 0x2eea06ecae0ca8ac8e2c846a46282414412051110a0c08a409208906021c007e00b) a1cZ)
 (a1cU 0x850650754667342746534984321231150a98765314027830894f12ca62408dfa106e25d94c8105ffa8144bd329a0903fe288b98765432106a4491730eca82460d2890ae61d950084d5b920dbcc32a1180b7d144b79865412307302856f30ca84206efc506de259500c85a58685bc4b2a18813560c8b7896542301570189821441211104c089028c062034007e1aa) (a1cN a1cZ
 (a1cU 0x60651046775866735584345312321240978a64350129141918034112211050c0c40a1088852034007e02b) a1cZ)))
 (a1cU 0xe048c0ca88b0cec8f06e70b0ec42a6624421512eca842606cb00aa25d950c804d8e00bc54b2a190813a88878a96531240297104f512ca80624466206ea1a5508c409d2225d434a990a014b442b8a69543012232882f712ca684206c0a21ee259500c84d7940bdc34a9a1081802487b8695403212d04835172ca64820600612a2e5950c084b40c0d45b4a992081b0144a8b6954302135e2834092410a0c40a109206041c007e209) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc0caace0d0686cee8a28a4664824218054212111090c0c02a209406404901a007e00c) a1cZ)
 (a1cU 0xc900cb0cae608c4eae68f0a424a686422150f2ca86420d9a20aa1e5950c805b3440dbc34aa1908366442b78695432016cc883370ec8a6240fb0a0a6e1d914c409f6140dd433a2989039d242ba86745310273a483314ec8a6240e7460a629d914c409ce8c0d45b3a298903ec142a8b674531027d82838094112410a0c40a109206201c007e18a) a1cZ)
 (a1cU 0x3ab3831aab1c383b1b2a42a190a1a091084d43b2a009939e842a7896532410742909512eca80642bb9142da1e54c10859aa2245d3b29a1083a03088ba7654120373e60336d0ea86024c18921e9a615080c5931213c5cb29a0902f518878b9653142065e309811409221140c40a045202c018207e14a) (a1cN a1cZ
 (a1cU 0x6717210655746032758345324436121097ab6435102908311811441203120c04a209405084902c007e02b) a1cZ))
 (a1cU 0x3b1032a02b23c3213994ba3439a9a8a1098854b3c2a1881287c01b976854132045a88950cf2a64280a0d10aa59e15080c516220c54b3a9892027f3029b8765423012f260316f2c8a42609e0a4269a1d508c050e140bd44b2a190815918879a86531420358308f512ca82640530605ea1a550c8411e0a43cc35298a101f61447896a54123036e284f50d2a806426d8505e1aa550c481240643cb45298a101a20c47a6985413203421834092411050a0c10a209404c007e249) (a1cN (a1cN a1cZ
 (a1cU 0x76463706506544682873223154152130ab9674532108be2a18114211030c0c40a0492060849034007e02b) a1cZ)
 (a1cU 0x3b2c2b3882bb0341bb2a3a41a18911a1084bc532a1810c228819b876543021798c034ed30a86420a61105ade254d004947120c3d4b2a1810bc618189b6754301272c2838114212090c0a2094064050419007e0ca) (a1cN a1cZ
 (a1cU 0x3933b1b02b9039ab22b2a28a1a0919085c3d32a18814592909786a5340128b2291841405221110c10a088a04c034018207e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLRL : E19B.Tree :=
  a1cN a1cTRLRLL (a1cU 0x765301765475386506278683942985344122310a98765423100b3409530eca8426016680aa61d950840c2cd00d4bc32a118804e884a978654213009d10552f0ca8420613a206de259508c401da425bc4b2a109803b482b78965421030769036f0d2a84620155112de1a55084c02aa215bc34aa10818554418a9675342100b0611152eca84620144c122a5d95084c028981454bb2a1081851301b976853421007049172ed0a84620088912e5da15084c0111215cbb42a1081822241a7b865342100ae3114f70ca846200fc6129ee195084c01f8c153dc32a108183f181b8a67543210066291516cea846200b0512a2d9d5084c0160a1545b3aa108182c141b869754321006a1a16f0d2a864200c0322de1a5508c40100625bc34aa10980200c2b78695421030401838112210c0c20a4054007e427) a1cTRLRLR

set_option maxRecDepth 100000 in
private def a1cTRLRRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x139aa3823032a3b2b49bc32a089911884c53b2298094840d0b8a76435102908191841411221104c20a109086025402c007e04b) a1cZ)
 (a1cU 0xca0caea4d0ad06e490d068e824662482150ed2a80264c0610a9e1a550408d80c20dc3cb2a1900b01488b7896542310602909570eca62841060a12ae1d94c4091e9140cdc33a992083d22449b867532014830483516eca68205060622a2dd94c0509e90c14c5b3a9a100bd214898b67530241830285821411209140c04a028c06401a007e18a) a1cZ)
 (a1cU 0xea40ca40ae8cb308e8ae7130c468c626242152f0ca86420a1610aa5e1950c80542c20dcc3b29a108285442b987653420150a883750eca8624075cc0aea1d950c408eb980cd3c329a0901d72829a7865341023ae5034f30ca8624099c60a9e61950c409338c0dcc3b29a10827b148a8967534120306285512cea6820460c506a5e1950c8413d8685c34baa18901830c2b8697543102306183809421241110c10a209404c007e209) (a1cN a1cZ
 (a1cU 0x751065406727158236563236413452109678a4530128d10836d14ea8604319d2066a1d950c08633180dc33d2a1890465241b69a75430218a6303805409241120c20a108c05402a019007e0ab) a1cZ))
 (a1cU 0x430ba432b03a9832a10c23ca9bb121a899084d433a9a0901f1848a9876543102327083512eca864027f9406e619d50c840fe2245c4b3aa09181fa442b98675402133f2882f530ca628407c8a126e1d95048c0ed141453cb2a09019d82819a8765413202b4489350eca6428049490a2e59d50048c91920cbd432a11881f818489b765431023ea3030f34ca8642079432229e594c5080f00623d44b2a09181dc0c297a865412303b6183809441205120c209406102c007e249) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x757687065468358423631454321210a896735412092e2918034112091410a0c04a209108c064052007e02c) a1cZ)
 (a1cU 0xc0630ccea80ace250ac8f530a48624862152f0ca806250a58126a1d95084c214b0153cc32a18093d5448a97865403127a8889512eca8246109510a29e59500c86129224d43b2a10983d42427a8965421037aa4830f34ca860430a4621e2a5950480e148c0cbd432a180942514898a765412307aa284f152ca82406f505061e69950c085ea06444bd32a0190bd50c4798a654210384a1838034112091050c0a2094064052007e20a) a1cZ)
 (a1cU 0x19c1cc580dd0515cd9521d95084d498842a259d4d0481e8c2444d3b29a1083cf841a8b765341027a4a036f12ca68024a8120629e594d0841e1940b5c4ba9a08132b24169a8754301264e283821405209140c108c06403101a007e0ea) (a1cN a1cZ
 (a1cU 0x3b282333a811bb32a2c1b990a0a92188453cb228109c87881ba6785423018e488974cf08a40631c510aad9e150c086339244dbb42281894862447b8a64510329043051734ca840272106066e1d950c8062a8a44d43b2a10984511428a9675421038e02838214052090c0c02a409106205401a007e14b) a1cZ)))
 (a1cU 0xca04eaced2a68ca830e10a82f128686422641530eca8602441e806e25d9484d0078a81544bb2881218ab501b67895314201f48894ed30a6248041110a9da254804d05ba20c53cb29a0900aa2888a7965314201de50934f0ca620482a4a0669da14d08405b1244d3b42992080a82449a7685321401e8485350cea824062989065ea1950c480818c843d4b29a0900fd188a79865402131f6303512eca8642027c5426299d4d08404c0a4544bb2990a00a514298a6753120412828330d4ea84260368342a1e594d0840448644c3d3298a100790c4986a75310240f01838112091050c0c2094064007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x282b032bb42929a3424191a09392098854c33a2881948c442a9867542013926883350eca82605230a126a1d914840e49940d44bb22990848018898a764503218fa309134eca8046323460a2a59d50c482400a44c533a28190c8d14489a675402318fa28552d0ea86421214322a61d9140c862f0624d433aa0118c5e0c2a98765402138d81838094052031410a0c10a409206204c007e1cb) a1cZ)
 (a1cU 0xe0a4c0aec60ca8cae4e8a6ce8262464821370cea684210f68226a1d94d0841fdd00b4c3d2a190836f841a8b6754312087aa21714eca86240fed406e25e94d0481b7a20c5b53aa189036f28196ba75342106de303841209120c049106404a02901c007e10a) a1cZ)
 (a1cU 0x1d9581d09e11595cc1950a10cc904544c81e269950408da6440dd43b2a091834b610b8a76532401694a0936ed0a68024cc8921ea2595080c59592134dbc2a188134414878a69542301676288d36f0a84062cf8509e62994d04814d864344d3aa09902f80c4689b75410236261838114092410a09048c060254032007e16a) (a1cN a1cZ
 (a1cU 0x1657706430475165483754563213221097a864530218fa3218114412031050a0c20a409086101c007e02b) a1cZ))
 (a1cU 0xa4ce8af0e0a860c70aca930e64286c2442152f0ca6842099b00aa5e194d080533600bd44b29a0901498427a8965341022930837512ca68420955122e269950c4809da215c4d32a188113b4419b8a65432104d25053714ca864029a4a062e9d950c4812792145d3b2a188124f24178ab65432104d0304f156ca864029a06062add950c8412e8a854dbb29a10823c142a9b76534201478283421241110c40a089206101c007e209) (a1cN (a1cN a1cZ
 (a1cU 0x6577646028307356542753412521143096b874530128a4321811421241104c40a028a05082901c007e02b) a1cZ)
 (a1cU 0x160195591d41d8c61d19e0d048d8d08482a619d50c48209d00dbc4b2a1890394481ab768543120730483314eca86402adc606de9a150c805f08a0dbb4c22989030d0d0b79685340125521838092211110c0c20a4089060454007e0ea) (a1cN a1cZ
 (a1cU 0xaeceac0ca0ca6eca90e8662848244621821405241108c10a028c062054019007e00b) a1cZ))))
 (a1cU 0x4eca0ac90c0ea6b270890c6f270ec68224421134eca84620346412629d9504c80684814c53b2a09810d09019a867542310193089350cea826402d210a6a19d504c085a420dd3c32a19080cb482ba78654320119690372d0ea68420329122e5a1d50c480332215cb43aa18810664418b97653421019e611374eca86420338c0a6e9d950c80467180d5c33a9a1080cd2489b867543120188485370cea86204310906e5e994c9040660c254bdb2a0918076182a97b65412030ec30370d4e8a64202fc342e5e99508c405c06254b5baa09180710c2a96b75412030e2183841421110c08a205402c007e308) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x303282b32c3a13a1c341ba19289188a04c533a298094871509a7684350128de191811421205141082c08a409206104c007e04b) a1cZ)
 (a1cU 0xca6c0cea6c0e6a904e64b0e482684a22136f0ca80624eaca4269e194c8106101415d3b42a1810c0a248ba76854013275e4852f50ca628050786125ea194c0851bc0c0dbd342a1900ba7148b7a685403125b82896f4d0a804270a0506d9e25500c85780625b3c4aa0118b130c2b67895401235341834032211110c0c08a049408a064007e18a) a1cZ)
 (a1cU 0x14819541d2151d921d8dca0d04d8c84842a61d950408d6fc40dc4bb2a19082e05089a7865413205a650934f0ca80246b5ca066e19d504c09681224dc33aa08192d624298b675431025b8291316cea80264b7850aa5da1500c854e8685b3c4a9a0092ca0c8b768953041251c1898214112090c0c4090488262034007e16a) (a1cN a1cZ
 (a1cU 0xe60c208caeaec6ce2eaca2486844261803441211108c10a408845202a01c007e00b) a1cZ))
 (a1cU 0x765065468457078543574628236213432110a976854301246980352ed0a648208b5112a59e15084c119a21543b4aa1900a2b4419a867543120444611350cea84062858c062de594c5080c29424d343aa011896d2817a9865413202a6320f314ca6248052c609e6a19500c848c8c0bc534aa190821d1487986a53124034a284f34d0a80642690505e1a69504c80b90623cb452989201e70c27a6985412302c81834052091410a0c20a409104c007e229) (a1cN (a1cN a1cZ
 (a1cU 0xe900ca4108eacf0ec8a8c2a646842261803441221108c10a408845202901c007e00b) a1cZ)
 (a1cU 0xec2f0c860c8ab0ec0ca9226ea6482424610f34ca86042fea206ae1d950c841c5b00d3cb429a0813f44418ba765341207d4611174eca86042fa0c05e6da150c049b78a0c3b54a298903420d0968b7534012534183841421209090a209105044c034007e10a) (a1cN a1cZ
 (a1cU 0x24039b280a33bc2b341a091aa2918904dbc322989048ca01b9867453102912883156eca860252086066add914c04a2d8a0d435ba1a8904780c89b7864531208a61838092111410a0c10a409206205044c007e0cb) a1cZ)))
 (a1cU 0x1d1c1951c0d19214d96190d8e1cd448844826a19d4d0804b84845cbc32980a114d482a968752013428290372ed0a608245ad112a5da14c4810b4a20c54b3a80a1916c3048a9675012432da60534f0ca826405b8a4269e19484d00b794144bb52821909651488a7695014232cc28930ed4a20468590505e1a695004c8b40683c354a821891670c8876a9510324250183841403109084c10a204c034007e1e9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc08d0a80a68ee6ace8a2486624c4218094052111410a0c02a409206204c019007e00c) a1cZ)
 (a1cU 0xc8eaec0c40cea8e870b308466a42824621530eca86241016206e619d4d048216a20cdc3b2a19082e02419ba76543012818303530eca68042c105066a1d950c481ce8684dc3b29a0903ec0c89b8765431205a41838094212110c0c10a2094064050407e10a) a1cZ)
 (a1cU 0xecaaec0ca8c0ea8306af0ce62648648241530eca62084e4280ade1a550c049c7a245cbb429900a38e441ab8765324016dc509570eca64280de0a0a5ea1914840dc60c8545bb298a01383184b7a685432016922916f4d0a60842c88512de619500c496686254c3b2a1018b210c2a69875320145cc1838092411110a0c20a049406024c007e18a) (a1cN a1cZ
 (a1cU 0x3281332833a921c3c3a99a0920a9908545bb2a190846e150a89765341208b42918112091210c0c20a0494064051048207e04b) a1cZ))
 (a1cU 0x52c0ea60ea8cb26f068d0f04c8862a24421350eca86240a0a40a6a1d950c40941480d4c3b29a10827f502a98765342014fea0370cf2a864209ed142a5da150c4813922154bb42a18812724419a78653412047c50534f0ca682048f8a066dda150c480b19214dbb42a1881163241897a64352104ee31114f2ca684206fc60a29e594d0804df8c0bd34c29a1081ab0c27a698534201356183809441121090c109406202c007e209) (a1cN (a1cN a1cZ
 (a1cU 0xca08cc2e8c0286a6e8ea24866e4a421350ec8a026517a80ade259508c062ea425cbb4229180c5c2449876b4501238b64836f50ca86403168622de69914408e2c8c0cb53c2a1810c5814896a785410238ae2838032091410a0c10a208c064052018407e10b) a1cZ)
 (a1cU 0x1d91d58818dc19519215d610c94c50c4482e619d4c481211220d5c3b29a00941a288ab87654230172a509570eca84062dcca0ae9da14d08059c1245d3b42990a02be242a8b7653401283e311516eca80625080612e5e1950c0494786454c3b2a0118ae70c2a9687530214650183811441121088c20a049406022c007e16a) (a1cN a1cZ
 (a1cU 0x57604706564783854783234121562310a96874531028a908374f0ca860251f5206ae19d50c04a3a920d45bb229810c84181ba8675431028ae283811421241108c04a208c06105401a007e0ab) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLRRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x104eb08ec06ceac4b0eac6a282844621809411241120c04a108c062054018207e00b) a1cZ)
 (a1cU 0x71674506544067528371583632542163109a86754023186540572ed0a804270cd106a61d94d0805be94454c3b298821420282a987653120475c5036f30ca68240e14622de6194c50820e8c25bd3429a1083e8148b7a685324106c228970ed2a86240a50322dda254c10856a8625bb44a98120b360c2b67895301245601838112031210c0c08a049406404a007e1aa) a1cZ)
 (a1cU 0x3283ab0a3a9829328b941b39920a10b1844bd329a0812c2881ba876534102554c03714eca86402b0540629a5d4d04814a120bc5b4aa1900ab5141698a75431205441838094212410849108c061054032007e0ca) (a1cN a1cZ
 (a1cU 0xe8c6e2a04ce04e2ecaca8a2648c46821841409221104c20a108824c034019007e00b) a1cZ))
 (a1cU 0x6806847875474863506253287132452113089a675432103fb211152cea864027464066a19d500c4910b00dcb3c2a1098220442b967854321043e88336f0ca62840730a126de1950084ce5940d43cb2a099011a184897a654123027430552f0ca82640464606a1da550c840ae0a44c3b52a099013e1448976a54123023e28552ed0a826404505065da29504c80ce0623cb542a09181e00c2a96785413203361838094051410a0a409106204c007e229) (a1cN (a1cN a1cZ
 (a1cU 0xe6caec408ce08aeca8e868a242646c218414112050a0c02a209085402c019007e00b) a1cZ)
 (a1cU 0x3282b8b3ab0833a9b2a421ba18911a108533cc29a0902d48419a8765342015b0c036f30ca68042a551062de594d0049ab140c3d4b29a100be318189b6753402156c283821411241108a109406044c01a007e0ca) (a1cN a1cZ
 (a1cU 0x6cecace40a8c4ca890e68a242650621805421241108c02a208c061054019007e00b) a1cZ)))
 (a1cU 0x23b43832a3042a1a1cbaab41bb9c3189091084bb5429a1080ec884976a85341201d91052ed50a682043b220659e2950c840764224b3c52a18900ec8429678a5431021d9083750eca864203b1812ea1d950c480763015d43b2a18810ec601b8a675342101d8a09714cea682403b140ae299d4d040876280cd5b3aa19080f83049ab675431201f0605356cea862043e0c06e99e114c840871284d3b5aa19080dc2449a76b5431201b848534ed6a86204370906daa1d0d4840870c44bd5b29a1080dc18497ab65341201b83052f56ca682043706061dae950c8407c06243b5d2a18900f80c2876ba5431021f01838414112209208905402c007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x53075670656134754142742335210a986734521092b091805409221140a409108a06105204c028207e02c) a1cZ)
 (a1cU 0xed00ca0cae66b2cf08ad0e68628482442150f2ca68402d42206e1da550c085a8220dd3c329a09036d2819a7685432106da483512ec8a62410f8642dea194d0481d20c0dc4b3a1a90843e14897a685432107482838414112050a0c20a089106401c007e10a) a1cZ)
 (a1cU 0x308339418bb02b92342c2b3a29918a10844bd329a0093658819a7865432106acc032f50ca86420d854062a59d4d048171120bc5b4a9a100b33141967a85431205661838094212050c094089064051032007e0ca) (a1cN a1cZ
 (a1cU 0xd0ea0ce904aec10686cae246a868422152cf08a40631ed10a9a5e150804e3d220cc53b2298094803088a9765403218fe60934f0ca806251f0a1229e5914084e3f140cb53c22988146814897a685403218ba289314ce8a046319c50aa1e59500c8637862543cb2a00994760c2a78964501238e81838094052031410a0c20a409104c032007e18b) a1cZ))
 (a1cU 0x1d16196191c25e01951d90d6158cc4884c84226d9d50c8413948144db3aa1900a729018a76953421043708514ed2a6840286e106ae5d950c8413930155cbb2a1900a72601b7a965342104369056f52ca6840286d205eea1950c480df9413dd432a18811bf2819ab6854312037e285356d0a862046fc505ae6a10d4841398645b3d429a09023b0c2b67a8534102476183809411140a108c06404a032007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x1606365074626174825325344153210b87a64531208a41a18052211110c0c20a1094064050848207e02b) a1cZ)
 (a1cU 0x3102b1ba13b033ab3aa3c21a2988918903cb542a18903ce841b97865431027f8c034d30ea86204a71105e6e1950c80553180c3d4b2a1900c19181968b75430125d4183841421211108a049205404902c007e0ca) (a1cN a1cZ
 (a1cU 0xe700c80ca8ceab0ed08c6a8244626241841421205110c08a109205404822c007e00b) a1cZ))))
 (a1cU 0x10161dc119416190cd61d9a50e1e150c84484825a9e1504c8075c814b53c2a09810eb9019687a5324101930892d0f4a826401ba10a5a1e9504c0837420dd343aa18900eb602ba6875431021d6c0370d4ea68420325222e1a9d50c480372415c353aa188106e481b98765423101f2621174cea8642036cc0a2e99d50c8046d980c535baa11880c82848a6b75432100da50514d6ea864021b4a065a9ed50c840640a44b53daa118806d14296a7b5423010da2832cf56a864203743221dae9508c406e86243b5d2a19080c60c2876ba54320118c183841411120a088a04c034007e2e8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x8265947603568725865735141422310a96875430128e508372f0ca86043201206ae19d50c40a3a120bdc532a1881484181ba8675430128b0283805421241110c08a208c06105401a007e0ab) a1cZ)
 (a1cU 0x1581219d81cc5d9511d55a0c90c54c848225e994d0409c9c40d3dc32a1900b88501a67985431207da8a1712eca68024b55105ea2d950c8056e140c534ba9a0903ef24168b7954320167c283809421241084c409106103201c007e0ea) a1cZ)
 (a1cU 0x1d9419d45c619618c1951cd20d08508c84225e9950c4818c440d4bc329a090317601a697853412062c882f350ca68240c3cc061ea590d4481870a4435bca9a010b0b141796a85342106261838214112090c0a409105404a030407e0ea) (a1cN a1cZ
 (a1cU 0x746318205170875654675531264243109a6b75431208d45218414092030a0c10a209044c034019007e02b) a1cZ))
 (a1cU 0x18501cd98151d94de0e1d51e0554c9048842a259d4d0480ca481544b3a9a081194901a9867534210402a05530cea68402805406a1e594d084125a41543cb29a100a4b4819a6875342102b450534d0ea68402568a062dda550c840bf92145bb4aa190097f241a87695342103ec28550ed2a684027d8506259e914c8412306844b3d29a1081e10c28967a5342013c2183821441109090c108c062034007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xc0ac0ec4ac6e8b0c4708e26a84846221805403241121090c10a209404c030807e00b) a1cZ)
 (a1cU 0xaec0caeca8486ae0ca8f25068246643021530eca86042dca106dea194d080601a80c5bcb29a081407281b98765341207d4491730eca86240c64906e25d94d0481f90a0cc3db2299083530d0b789653412057a183811409221140c209048c064031007e10a) (a1cN a1cZ
 (a1cU 0x1032ba42b02291bc22c3b21b2889910854c3b229810c7f310a76984350129121918054032111210c0c10a408a054030807e04b) a1cZ)))
 (a1cU 0x15a11a1d5c1950159c960da1d24c84d0c48422699d4d0480e942454c3b2a19081c984198a765324103aea09316eca86402759406e25d950c480c822454c33a98a10185444b89765401322da88334f0ca84260754a0a2de5950804cde940c54b3aa10981612509a8675321402ae485370cea860244789061ea594c5080e10c243d4b2989201ba18287a96540132368303152eca86420600321e6299504c80d586253cc32a09181760c29a8765413202e8183805409221140c409206102c007e269) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x307606575417656834126454321320a879653421092a1918054112411090a0c20a108c060254032007e02c) a1cZ)
 (a1cU 0x1313a4023ab832a29943421ba98a31890854c3b2a109844d602a9876542103898c03512ce8a4621115112a259d1484c225a21544b3a29009bad4418a97654321088a511152eca8246112ca0a2a5d950084dd6940c4d3b2a189036618889a76541320888309134eca80246d706066299d14c482220a44c533a2899036614498a674510236b8283530ec8a6240f443226a19d504c81e886254c3b2a109843f0c2a98765421037021838114092051410a0a409206204c007e24a) a1cZ)
 (a1cU 0x1d95a1d44211c11cd9951d58d0c488d484261e9950c481da440cdc3b2a18813a0601a7698543210532882d70f2a68042b349061ea594d0409d78c0cc53b29a0903aa14886b795430126f82838114212090c0a2094064051018407e0ea) (a1cN a1cZ
 (a1cU 0xec8104806eacf04ca826e642aca826418034092210c0c40a108a050434019007e00b) a1cZ))
 (a1cU 0x16019d49c19511d95520da60c9d08c4c44821e69950c481454444bc532a180928988198a765324104daa09314eca84620759406e259d50c4812f224544bb2a09901ed444b89675401232d888334f0ca842609a0a0a2de5950804ce1940c54b3aa109827a2509a8765321403d6485370eca860245b890662d9d504c81218a24c5b3a9892025214298b67540123406283134eca8624086c3222a5d9504c8128862544bb2a091817b0c29a8765413202f41838054092210c0c4092061034007e269) (a1cN (a1cN a1cZ
 (a1cU 0x302b3818b3429ab238c3a0aa11a11908544b3aa1810c64150a86975340218ba191803411241121084c20a109404c030807e04b) a1cZ)
 (a1cU 0x3b2b0c033a9832a149c3bc2090a1a1a908544b3aa189042b901b7986534210790903350eca68420af8a06e9da150c805fe120d3db42a1809420141b67895430215d41838094211110c0c40a048a061034007e0ca) (a1cN a1cZ
 (a1cU 0xc6ae2e2808ecaa8ce70c8a24c466421841409221102c20a049106404901c007e00b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRLRR : E19B.Tree :=
  a1cN a1cTRLRRL (a1cU 0x3832a33c229ab3c042a392c1b4a34198910a084d3c3289920080882a97865041320ff10352d0ea482601ae122a5e1948c5003342154b43a8a019060841ba8765314200fca09712eca846021f5406ea19d504c8037a285d433a98a1006e444b98675413020d8883570eca684201f0c222e9d950c8043d980d5c33aa189007a250ab8675341200f2491570eca682401e090661e994c90403b8c24c3d32990a0076182987a65321040ea30312d4ea864201d034261e994c9040398624c3d32990a00710c2896a75321040e0183841409220c049105402c007e2c8) a1cTRLRRR

set_option maxRecDepth 100000 in
private def a1cTRLR : E19B.Tree :=
  a1cN a1cTRLRL (a1cU 0x468573456856087430284765934968571322110a879654213008980550f2ca84206113006a25d9508c401d428544b3aa0918023842a89675412030470836f12ca684201052229e25950c4802024153c4b2a1881040481b896753421007a891512cea648200b5112a259d50c48013a21544b3aa188102744179b86532410058608f350ca64820070c09e6a194c90040e180bd44b2a11880432908a79651234008450514f2ca24608108a05ea619508c40179284d433a992080312449b867521340054485370cea426080a89061ee594d08401f8c43c54b29a10803e18278a9653420107c3030f52ca486200f0522269d948d040140a23454ba89a1002614268a9751340204c283411241108c40a201c007e3a7) a1cTRLRR

set_option maxRecDepth 100000 in
private def a1cTRL : E19B.Tree :=
  a1cN a1cTRLL (a1cU 0x57438648765307614820876568359495431122130a9876543210031811530eca84620063012a61d95084c00c60154c3b2a1081818c019a876543210029411350eca846200528126a1d95084c00a5014d43b2a1081814a01a987654321001f111530eca8462003e212a61d95084c007c4154c3b2a108180f881b8a67543210028a11714cea84620051412e299d5084c00a2815c533aa1081814501b896754321001e891712cea8462003d112e259d5084c007a215c4b3aa108180f4417b986543210016510f730ca8462002ca11ee6195084c0059413dcc32a108180b2817b86954321002e490f70d2a8462005c911ee1a55084c00b9213dc34aa1081817241a8b9654321002e3115172ca8462005c612a2e595084c00b8c1545cb2a1081817181a9b68543210016291536d0a8462002c512a6da15084c0058a154db42a108180b141a769845321002c1a1530eca86420028322a61d9508c400506254c3b2a109800a0c2a98765421030141832210c0c2094064007e526) a1cTRLR

set_option maxRecDepth 100000 in
private def a1cTRRLLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x1b1ba323832a139c3ca90922a9318885c53b2a1810c7f45078a96534012904191803441211120c10a049406205082c007e04b) a1cZ)
 (a1cU 0x58195d60d41d90a059d8e1108d48c4502a619d4c481216500dc4bb29a010c09488ab76854320176049156ed0a84260f1090a629d9504c819d0c24c53b2a0109b8b181b7a685423017bc2894f6d0a84062f8450a9a5e15008c58e8685c33ca9a0812930c8a69875324105c41898212111050c0c08a4088262054007e16a) a1cZ)
 (a1cU 0xce60caf06c8090a4cac86ee73048a244622152cf0a862409be122a5da150c48122c20dcb3c299208288444b967854130245c883370eca624809b4c0a6e1d950480ceb180d5bc32a1188281284ab7865421304d850552f0ca80426750a06e1e594d0841330c45bc4b2a10981c5182b7896543102388303530eca846209e8542e619d4d0840c90a45c4b3aa109823d142b89675431022de28350d2ea68420610322a1a5d4c9041390625434baa091825a0c2a8697541203304183805421209140c10a409204c007e289) (a1cN a1cZ
 (a1cU 0x47065072657438567812362512434109b6875430218b41a18054211110c0c02a2094064049030807e02b) a1cZ))
 (a1cU 0x39c21032a30138ba98c421aba432b0990a105c4b3a9a1081cac02b8967534201395802f52d0a8624056e109ea5a150c408adc20dc4d329a09011c482b89a6534102238903370eca8624078ca0a6e1d950c408f1940d5c33aa18901e0242ab8675431023c0483316eca8624078860a62dd950c408f10c0d45b3a9a0901e1142a8b675341023c2283411241120c40a108886201c007e1c9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x678057650467568245435112324130987b654321092c191821411241108a109048c06025404a032007e02c) a1cZ)
 (a1cU 0xd0ca8e06ed0aec60ce6890ea6a82424421512eca86204d39206a619d4d0049a7220c54bb2a188144f3017a8695431208964a1350cea6802502c905e2a594d0842258c44c53b2a188140b181a98765431027ee183841405209121090c10a205402c007e10a) a1cZ)
 (a1cU 0x15949de109411599cd211d4d0c498c4482a25d94c8501dcc415c4bb299200bbc484b9a765413026a8609516cea62408c10c06a619d5008c5b812154c33a9810a3b5241b7a6854302176e2916f4d0a80246e8c5069a5e1504c81d406854c33aa09183960c2b9678542013732183803441221088c20a048c051034007e16a) (a1cN a1cZ
 (a1cU 0x86307673606546375754315244321210987a64530218aa1a1803441221108c20a109405044902c007e02b) a1cZ)))
 (a1cU 0x283b2022c38233a9a43b32b94454a9091990884d43b2a09180ce9109a8765412300f7203350cea8426028e1426a19d4c85006cc214d43b2990a0096841ba78651423019c91174f0ca284601ed206e9a1d4904c051a245d343a918a00d9442ba78652314012c883370eca428603f4c122e9d9448d007d980d5bc32892180fd2849b7a65213401f6503370cea826402345422a5d94508c0390a44d433a98a1006d1448b9765201340c428374f2ca824601c8342ada1d450c80468645d343a89a1006d0c4ab7965021340c4183809411140c20a404c030407e2c8) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x39b013b3c2903c1b2a232aa090a199084b3d4229900c89881b76a8543021912903350ec8a6421240c222add950c84233180d5b3caa1900c7024186b794530218e02838114212090c0c04a408a054032019007e0cb) a1cZ)
 (a1cU 0x1d61d205819cc4195119560dc90c54c848225e994d0841dd440d3dc32a1810ad0501a89675342105c2882f516ca86042ebca05ea1a550c841d49284dc3b29a0812dd24168a795432105e4283821405241088c409106103201c007e0ea) a1cZ)
 (a1cU 0x1c0d581951d8c594dc19145cc8504c91482d9e614d048194e0453b4c29a108328c0179a8654312064f203752d0a86420c9d8062e6994d084193140bcdb529a090326141867ba5431205ca1834091410a0a049208c064049031007e0ea) (a1cN a1cZ
 (a1cU 0x33b2a8438839b3421baa1a29210990854c3b2a190847ac01a89674532108b260314ed68a60431b49065ead950c806368c0c3b5d2299084780c8a76985432108ee183411221141084c40a109088a05202c007e0cb) a1cZ))
 (a1cU 0xe402caec870b08e4c0f086eac88a2664241530eca8642096640aa61d950c8052cc80cd3c32a18902136029a786543102426c0372cf0a8642094910ae59e150c80529220cd343a9a1082502829a6875342014a050352f0ca8642052460aa5e1950c804a48c0cd3b42299082551509a76854321027828534ed0a864024f050625a9d4d08412a06444b53aa19081aa0c2896a7543201354183811421141088a409206104c007e209) (a1cN (a1cN a1cZ
 (a1cU 0xc026a904c08cea4e2f06ca2684e4c621809411205141082c40a209105202c007e00b) a1cZ)
 (a1cU 0xca08e0ed06cea8a8ec930646842a42261530eca86043026106e25d950c80607280c5bd329a108402281b98765431205ea483316eca86420eb0542de6194d0841bb8a0dbc4b29a1083530c8b789653412053c183811441209120c209048c061034007e10a) (a1cN a1cZ
 (a1cU 0x762072705466546428247435113521308967a5341028b0491811409141084c409028a06203102c007e02b) a1cZ))))
 (a1cU 0xec4a02aeccea90aec8408a6e930c686264241512eca862401f240aa25d950c4083e480d4c3b2a190809d848a9876543210131085530eca86402262106ae1d9508c4057b0155c3b2a11808af601ba76853421015a89174ed0a862402b110ae9da150c40856220d5bc32a11880ae284ab79654132015450556f2ca826042a8a065ea19508c40440c24bdc32a190807618297b865432010ec303570ec8a64201a85422a59d4c9040338a245cb3aa109805f1428b9675421030be28374d2ea8642026c322e9a5d4c9040508625d34baa091808f0c2ba69754120311e183809421140a409206104c007e308) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc04ceb0c8cea80c6b06e4a46826282418054112031210c0c4090889062034007e00b) a1cZ)
 (a1cU 0x1d50194194d161da1949dd0c884d90c48426a19d4d00861b500dc3b4a9a010b91441a98765430217345036f30ca86204f40606a259d14c841ad8a85bd3429a0812b8141a68975430216621838092051210c0c20a1094064049007e0ea) a1cZ)
 (a1cU 0xd81941c59191d5592061cd11448c848c2a259d50084d63c20dcc3b2a1018ac74829ba67543012588611156eca80642b10c126e1d9504c095b9424dc3b2a08192bd282a8b6754312056e291516cea80246af4506e619d148c414e8685cc33aa00992b60c2a897654102356c183841421205110c02a208884c034007e16a) (a1cN a1cZ
 (a1cU 0x3a82b0329bb21323c3aa118b20990a85cc3b29a090471448b87965431208da1a18094211110c0c40a2090461048234007e04b) a1cZ))
 (a1cU 0x83b202bb1349c43b22cb2baa41a91a1908854c3b2a1908227c02a987654320144f802f34d0a8624047e109e69a150c4088fc20dd4c32a189011f482ba98654310223e903370eca68240664a0a6e1d94d0408cc940d5c33aa1890199242ab867543102332483316eca8624066460a62dd950c408cc8c0d45b3a9a090199142a8b67534102332283411221140c20a108c064018807e1c9) (a1cN (a1cN a1cZ
 (a1cU 0x86ca0ce6480a4ecaee8aac428624261421241109084c40a209028906101c007e00b) a1cZ)
 (a1cU 0x1d881a0ddc19156119951ca0d4c50488c421e69950c481c8c40d3c4b2a1810b78481a9678543120732883172eca68240fb0c222e5d950c049c2980b5bc4a9a0092ca24189b675430126642838114212090c0c40a2050434019007e0ea) (a1cN a1cZ
 (a1cU 0x76164740368071657365425341532210a786945301290d08370f2ca86025219206ae19d50c04a44180cd3c32a1810c52281b7a684530218a4283805421211140c10a408a04c032018807e0ab) a1cZ)))
 (a1cU 0x7065406815654507467386184353122432108a9765013422594052f50ca826044ae2425ea19440d08954415d4b3a8821912c604b7a685140322568916f4d0a028644a91125ee19504c80948c84c5bb288192128181a7b68514230252291516cea024684a0505daae544d080938624354da989201270c2a679850132421e1838032090c0a049406405104a007e1a9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc90cae0ac0c8a8e8ea42a682664421803409241120c20a048c06105402a019007e00c) a1cZ)
 (a1cU 0x8730657532806547354668321624432110a79864532108891054f30c8a6403112206e5da150c842222215cbb42a1900c44441ab87654312088e605570eca8620511cc066e19d50c481f51214dc33aa18813ea241a8b764531207d4305516ec8a6204fa8606dda6150c8422186454c33aa18903a20c2a98675431027441838094212110c0c10a409205402a007e1aa) a1cZ)
 (a1cU 0x280650376576354538682673145421210a87965401326c71054f30ca60248d42206e5da14d0841a82245bc34aa1188363444ba8764523016d0621370cea60842d809126e19d4c0491a7920d45bb29a10834f188a8b765312406c0305712cea86024bc8322e61d9500c8588062544b3aa09183100c2a98765421035e41838414112090a0c04a029205402c007e1aa) (a1cN a1cZ
 (a1cU 0x280370654576786286535431124321098a76543201903203750ce8a60251d91066de9914c40a40140d4c3b2a189045a141b97865431208be1838214091110c0c04a109406404a032007e0ab) a1cZ))
 (a1cU 0x1881195c15c59d915920c6609cc50d4c8842a25d950c840ca421544bb2a1900994841b8a765341204eaa05714eca682049d5406e619d50c48104a215cc33aa18812094417a8965431203b4504f512ca86204768a062a59d50c480a3121454b3aa188114624198a765431203ee305314eca862047dc60629e594d084129864453cb29a1081e20c28a7965342013c4183811441209120c209406102c007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xc210260aeccea8eaccaea4868462241811409205140c409028a04903202c007e00b) a1cZ)
 (a1cU 0x23c39942832a30410c23c2bb3129a0989053cc329a010bca841a97865341027b8c036f30ca68204cc1105e62d950c80555140c3cd329a100c1c18189a67534120522283841411221108a109206404841c007e0ca) (a1cN a1cZ
 (a1cU 0x7367576257360654847245211234310ba86745302190c8a18054211090c0c02a1094064049032007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRLLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4032b9b02b3a341a88c3a0a921a19090544b3a1a80947c148a96874530128ba1a1805411221141082c20a409106084c007e04b) a1cZ)
 (a1cU 0x6506406546857275836483224313151209a786540123855103730cea628050494126dda150c4821692455b3c2990a042e242ba876541230696321750eca68024bd8622ea1d94c5009530c24dbb42a18812ff1489b76854130263228936ed0a80264fa050aa5a1d4d08414f06454b43a992082fb0c4a96875401236a21838114092410a0c209048c060254007e1aa) a1cZ)
 (a1cU 0x3b2b82289b2c2a33832a40a39a091310984bc532a0091aa1881ba876542310540c09714eca80642a7d412e29d94c81054f28135cbc22909829d2506a978534120538490f152ca68420a645221ea594c4901490a134c5ba9a10829b0c8789a65421035341838114412210889208c060250434007e14a) (a1cN a1cZ
 (a1cU 0x60560623756737584682415423423110a76984350128ce1918054112411030a0c20a109404c030807e02b) a1cZ))
 (a1cU 0xb3c203ab03b212b4399a43c122a919a108854c3b2990a020ec02a987654103241b802f512ca864204fa221e269950084c8a440dc534aa118813e444b986a542013228882f752ca846206a4a126de9950804ccb140bdd34aa11881e22449b76a5420133304831572ca864207886221ee9950084ccc0c0c55b4aa19081a914887b6a54021332c2834212090c0c10a2094064018407e1c9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc04ecace9020e28ac4284a6a686421530ec8a6025261806a61d94d04824a8c0d4bb41a2890495141a968745312092a1838094052111410a0a209108c064052049007e08c) a1cZ)
 (a1cU 0x76301606546345583713651423242170b678a5340218a2191811205141088c409028a06105202c007e02b) a1cZ)
 (a1cU 0x2b2b380b42abb1b41ba3ca409a121190854bc329a1083d9881b78965431207a8903572eca86204b14c06e9da14d0841e6120d44b3a9a0813c7141b876953420172c183805421241090c10a088c054032007e0ca) (a1cN a1cZ
 (a1cU 0x3023032934239b43a243a921a89a889054c33aa180947c150a96874350128c8191805411241121082c20a109406084c007e04b) a1cZ)))
 (a1cU 0x33a80abb2cbb2203413bcc2992a341a18911884d3c32a09901098909a87654032120f10352f0ca684203d9222a61d94c904057a4254bc329a1008ab481a986753421020c891530cea64820409112a5da1504c0880220cd43b2990a010b3028a967514032214603370cea482603d89226a19d4c8500789214dc33a9081a0ab2418a976543120206321314eca628403f0612629d94c85007f8c144d3b29810a0fb1819a8675412301d42a1314cea628401f05126299d4c8500458a14d433aa009187b141a968754123013c1a152f0ca6824036432269a1d4c90404b86254b43a990a00c30c2a968753012412c1838054092110c0c20a4054007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xe402c02aca84aeaeca682846c4621821409241110c10a048c05404a032028207e00c) a1cZ)
 (a1cU 0xe4ce900ca880ecaaf04706c4a62862c421350cea86403046806e1da54d0085f8a20d4c3b2a180936e281a798653412087c3116f30ca86402dfc606a2d9d50c842208a85bd3429a08130f141b76895432016401838112051210c0c20a0894064049007e10a) a1cZ)
 (a1cU 0x1d8c15d88559da11c194de09050950cc84269e194c5009abb024d3c329890235960197a865310426a2a04f530ca68402c20921ea6194c9005751223d4b42a1081b0b24169a78543012666290d36f0a82064cb050a59ea14d084151064433dca982092f00c4876b95301426261858114052090c09408a064052030207e16a) (a1cN a1cZ
 (a1cU 0x6106106554766375483753424322110ba6975430218ca1a18214091030c0c40a1090462049034007e02b) a1cZ))
 (a1cU 0x1c18d41951499d01619a15ce1d0908448cc42e619d4d0481116015cc33a9a081222c017a986543120345104f530ca8620468a206ae1d94d04813730155c3b29a08126e6017b9685341202e4484f72d0a682045c8905e2e990d4841298c453dc32a19081b0182a7b865432013603034f6d2a8642062c50a9eda550c804c58a0c3d4daa18901450c287a9b54310228a1834112210c0a0894089064052007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xa6ecaa8e0cae8ca908e68c242644621821411241108c04a108c062054018207e00b) a1cZ)
 (a1cU 0x181891da1d155d90121cd5cc944c90c48426299d4d040a0a280d4c33aa188137e4417a9864351206cc511152eca68204b0ca066a19d50c049a4120c4d3b2a180939118189a6753410273c1838114052091210c0c2094064029007e0ea) (a1cN a1cZ
 (a1cU 0x76306506776825642453812454321310ab8675430218bc4a1809405241120c10a208c060254019007e02b) a1cZ))))
 (a1cU 0xac300aec2e6c90ac90a4f052930ec8644622134d0ea8642022a81269a1d50c480455014d343aa188108aa01a879653421014910950f2ca6824029220aa1e594d040852440db53c2a190808a504b6a78543120114a056d4f0a86204229406de1a54d0840522225bc34a9a0900a4442b786953410214888312f6ca68420358a1225ed94d04806b14144bdb29a0810d62818976a53421017648912ed4a682402ec90a25da94d04085d920dbcd329a1080bb184b79a65341201763056f34ca682042ec6069e5ad4d08406b0a253cb5a9a0900d6142a796b5341021ac2838112410a0c409206101c007e308) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x106575305674268437681462532311409a7684350218ec1918114032051410a0c08a409206104c007e02b) a1cZ)
 (a1cU 0xc0c4acf060a8ec2c90f30e64a264882641512eca628050e1112e259d4c050a1ba2154bc329a0814292889a786532014806503350cea680250d49226a19d508c42099224d433aa1009c1224198a7653204181c305314eca64208ffc6066299d4c9042190a24c533a99020c2e14298a6753201485828350f2c8a6204d703429e6194d0049b2864543cb2990a02c30c2a87965321045561838034052211090c0c20a1094064007e20a) a1cZ)
 (a1cU 0xb008aece8ca0ca6ace8d06e4682262440f314ca68240bf2206ae1d950c0497db00db43caa18902ef450b68975430125c2883174eca86024be8c065ade10d48417c8a443db4aa18092f2141879a65431025f0183811421241088a049405104c032007e10a) (a1cN a1cZ
 (a1cU 0x67474608756027343765425133154120a98765342018eb4118032211090c0c20a1094064048419007e02b) a1cZ))
 (a1cU 0x74856706146458065474835368131225321098b7652403147321152ed0a8042668614269da1404d08d242155c33aa1180a39610b79865041233429116f50ca20864691211ee259448d00db1413dcc328118a164281a8b6952143036c289536d0a40268590505eda2948500d1c0624b5d4289021a380c2b67a852013446e183803409140a048c064049032007e1a9) (a1cN (a1cN a1cZ
 (a1cU 0xe28ae80ca8086ae8d0e624c6a62c42418032411090a0c40a048906105201c007e00b) a1cZ)
 (a1cU 0x3138328239b2bc323c21b2c1228989910853c4b2a19082b9881b876954312057288356f0ca68024e0ca066e19d4d0841fe120d45bb29a0903fc18197b685341027062838114412050a0c08a409206101c007e0ca) (a1cN a1cZ
 (a1cU 0x1832b94231b2b82b1bc2a2290b1908a04c53b29a009489148987a64530218e21a18214112051030c0c4091088862034007e04b) a1cZ)))
 (a1cU 0xe0c6406902ca808ceab04cf0e26a284c6241370eca8426069e80a6e1d950c408b6500d3c34aa19081a6848a786953124034b0850f4d2a80624692106ae19d508c40d1b0255c33aa100996d601b78965314203449096f34ca820466852065ee19504c80d00c84bdc32a018916818197b685342103162912f6d0a8062459c506a62d94c9040a40623cd432a10981370c28b76954320124e183821209140a048c06405104a007e209) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xe0eaec6ae4c0ca88e68a64226c84218054212111090c0c029408a064049032007e00c) a1cZ)
 (a1cU 0x15c4159619d010619d20d14dd0d888c4482a5e194d084205c40dc3cb2a1881433481a8b765340126ce603530cea68024b58906de9a14d0841f28a0dbcb429a1083a90c8b79685342015b41838054412110a0c10a088c052034007e0ea) a1cZ)
 (a1cU 0x1d94184dd015d9e605952114d0c84944c821e69950c085cdc40d43db2a189039a481b9876534021732882f750ca86042e28c066d9e114c4819692845b3ca9a0092b624167b9854301266a283821441209090c10a405043201c007e0ea) (a1cN a1cZ
 (a1cU 0x302b2b1421a31033a242ba0a99190b884d433a1a810c83248a86975430128de1a1811403221141084c209088c064031007e04b) a1cZ))
 (a1cU 0xcaace900e4c0eca2cea6523086268464281530eca68240a1b00aa61d94d040943600d44bb29a09022d442a897653410245a88316f2ca682406f0a0a2de594d0408de140cdc33a9a0902502429b8675341024a0483134eca682409a060a269d94d0409340c0c4dbb29a10827914898b675431203a0285316cea86204740505ea25914c8412a8683d44b2a190813e0c27a89654320127c1834212091110c0c10a2094064007e209) (a1cN (a1cN a1cZ
 (a1cU 0x765736605470743654546421315232108a9675430218c46218414092050a0c02a109205402c019007e02b) a1cZ)
 (a1cU 0x338ab9b832a0322a10bc3c99219290b09853c4b2a18902c9841b7986543210592883512eca8624109cc06a1e594d048213940d3cc329a090417141a789654312082e183841409211120c04a209104c034007e0ca) (a1cN a1cZ
 (a1cU 0x3201332832392339c3a99a8920a99084d43b229881459150ba6974350218b61918212111090c0c10a0494064052048207e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRLL : E19B.Tree :=
  a1cN a1cTRRLLL (a1cU 0x99625960de0c1d9141d095a615d090e6104c8442a61d94d08402ac44543cb292188044882a8796524301089103530cea68420156122a1da5490c4022421543b4a92180844841b89765432100aa9216f12ca8462011120ade259508c0422240dc4b3aa1908055450b78695423100888856f0d2a84602111106e61d948d0402a18254c3b2a0990053302a98765413020a660356f0ca684200d8a22e9e1948d0401614255bc32918a001c282ab78652310403850356ed0a684200d8922e9da148d0401612255bb42918a001c242ab7685231040384832f70ca864200d86425ea194c9040160c24bdc32990a001c18297b865321040383032f6d0a864200d85425e9a14c9040160a24bdb42990a001c14297b68532104038283809421240c40a101c007e3e7) a1cTRRLLR

set_option maxRecDepth 100000 in
private def a1cTRRLRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4206465031676714485215373254210ba8674530129148a18032211090c0c04a1094064052049007e02b) a1cZ)
 (a1cU 0x3b1a44b9031b81ba332a3932a89209a9083cc5329a1084258819b876534201830c0350d2ea68240a41105ae5e14d004974120c3d4b29a10842318169b7853410277c2838214092050c0a109406405101a007e0ca) a1cZ)
 (a1cU 0x765065106757658354928698432421332140a9867510432509089512cea02684a1210ae61d950c409422485c4bb29a0092844889b8765240313fc511570eca06482a00a0ae61d94084d0eb140cdc33a92018a80248ab8675032413fc485530cea2604875890662dd9508c04ff0c8545bb298210a80184b89765203143ac303316cea84602a00542a2d9d4c1084ff0a2544b3a989021d6141b89765401234221a1730eca08426844322a259d44900d0886254c33a90821a110c2a9876532104418183803421211140c08a048c064007e2a9) (a1cN a1cZ
 (a1cU 0xcae8a68eaa0ce90cea8c4286c6242418032411110a0c40a049086204901c007e00b) a1cZ))
 (a1cU 0xb28339300a434b9a24293bc29a29918908454bb2a19081fd9028a9765432013fb203530eca684207f140aa61d94d0804fe280d4bc329a0901eb482a97865341023d690336f0ca86240484a0a6de1950c40890940c53b4aa18901b22428a76954310236448312ed4a684207a050a25da94d0804f40a0bcb4529a1081dc0c27968a5342013b81838094111210c0c4089062034007e1c9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xe02ccae0c84d028a4e482a6a6864218054092111410a0a209108c064052048207e00c) a1cZ)
 (a1cU 0xee850c0ce8af0c60ca9270a4a48626224150f2ca86025039206a5e194d0049d9220c54bb29a08140e3019a876543102764482f152c86a421114522269d94d0049c70a0c3cd32298904450d0987a654310271c1838114212091050c0c40a2051034007e10a) a1cZ)
 (a1cU 0xb039b2b1b8832a2b1bc239a2990912084b3c529a010bce841ab78654302179ac03712eca86024af9405ae5e14d008547120c3cd32a1810bc7181897b65430125d21838114212411089208c060454029007e0ca) (a1cN a1cZ
 (a1cU 0x57606306563477583643813244521210a97864532108e90a1805441209110c02a209405204902c007e02b) a1cZ)))
 (a1cU 0x10ae268cee0ca8610c4ae830d2ca8468442a2152f0ca8642041b00aa5e1950c80483600d4bc32a19080ad848a9876543210151085530eca864022a2106e61d9508c4056a225cbc32a11880a8442b9786542301150883570eca8264040cc0aae1d9504c0881980cdbc32a18901032829b7865431022065036f30ca684202206229e2594c9040440c253cc32a1908087182a798654320110e303750eca864202ec522ae19d4c9040638a25d43b2a09900ba142ba87654130217428314f2ca8642031c32269e19508c405d8624d3c32a18900ba0c29a786543102174183409241120c10a209404c007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x30b28320310b9abb43a111a29a10a8854c3b2a1908493c019b876534120924491370eca8642122c9069e61950c842478c0d5c3b2a189045c1419b7864532108b81834052111210c0c08a409108a062054007e0cb) a1cZ)
 (a1cU 0x39c32b01a3abc1032a339b9310a0a9a10834d43a9a0903bd9019876a53421074d083752f0a68420ef5806de2994d0481d3240b5cd42a190839628179b8a54312072c283811409140a048c06404a032019007e0ca) a1cZ)
 (a1cU 0x1cd81589dd8d5920c19520dc909444c50821e69950c481a3c40d5c3b2a1810aff601a789654321063e883174eca86042ce8c061e9a550c805a20a0cbc532a18903460d0869b7534012544183811421241088a209405044c031007e0ea) (a1cN a1cZ
 (a1cU 0x32031832baa3323ac29a298920910984d43b21a88147c9088a6975431028b81a18214091030c0c40a0491062049034007e04b) a1cZ))
 (a1cU 0xcb00c4e0d0a6a6d0e8e46cea90628482421530cea8642098e40aa619d50c80531c80d4b43aa189023f482a968754310247e90372ed0a8624098110ae5da150c40930220cd343aa18902572829a6875431024ae50316cf2a86420988942699e150c481309214d33c2a1881261241a87965342104aa31150f2ca6842067460aa1e594d0804ce8c0d43b4a9a1081ac142a8769534201358283841409121090c10a206401c007e209) (a1cN (a1cN a1cZ
 (a1cU 0x74674604875068465465753121232310a78964532108a91218114092050c0c409028a062034019007e02b) a1cZ)
 (a1cU 0x328093ac1a323c0a429c313a09932990854bb429a010ac2841b98765342016c890336f0ca86042e54a06adda150c085ee120cc53b2a18903e6181a7b685430216e6283805421241108c40a208906101c007e0ca) (a1cN a1cZ
 (a1cU 0x40ea8680d02d06e4aeca8cea86426421841411203121084c20a105402c018807e00b) a1cZ))))
 (a1cU 0xad0e88ead010ca4e6108ecd08ae8a4264462212d4f0a486203124225e9a140d0483c480cbc35291a080c38449786a50341212d08374d0ea84620311842e9e194c10483c300dc3d32992080c3484b87a653041212c90352f6ca486202f4a22a5ed9484d004794154bdb29018a08e281a867b5412301744a170cf4a6248031890aa59ed500c4859120cb45ba8a1180ba188968a751324018c3050d36ea086242c86061e5ad508c405e8a843cb5a891a008f1428796b50231411c283805441120a408906081c007e288) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x67560652076563847538423451431120a89764530128fa3218054032111410a0c20a409106084c007e02b) a1cZ)
 (a1cU 0x3b0ba3032a303a11c20bc9429a9210a9884d433a9a010c2ba01b97685342017a8883530eca86024f18a06de61950c481e68c0dbd3429a0812a6141b68975430215d21838092111210c0c04a2094064049007e0ca) a1cZ)
 (a1cU 0x765025760835158146549763123443621098b765413025a4a09316eca82064b6140a99e61500c8567a2254b3c2a0109ab14418a7965341025b8510d72f0a68042b6c92269da150804d6d120b45bca9a010acc14868b7953042151e2898114092210c0c2094064030218407e12a) (a1cN a1cZ
 (a1cU 0x7650767653801366541471423243152096a875432018e63218034412090a0c20a109405042c019007e02b) a1cZ))
 (a1cU 0x3b2832a33a94029bb0c1aba4c3109219892054c3b2a1890232c01b896753142045a889512eca642808c110aa25d950408d15a20cdc3b29a0901f72888b976542013372503152eca862408989226a1d95048c0e61214dc3b2a00919c824189b76532410384309136eca864026d0606269d94c5081048a24c53b29892021a14298a76542310404282f314c8a264054c341e269950c480ae0643cd43298a1011d0c4798a65402312281834092211050c0c20a1094064007e249) (a1cN (a1cN a1cZ
 (a1cU 0x2a0a80ca64cec2e4b0e8c68442682a18094051210c0c10a2094064048231007e00b) a1cZ)
 (a1cU 0x215c0d5d951e5d9201915d59108c448c481e29a550c085c4c20dcbc32a18093f8601a789654310267c882f370ca86240a7cc061ea5950c841bf8c0c34dba298903ed0d0986b7534012616183841421211108a209045404902c007e0ea) (a1cN a1cZ
 (a1cU 0x76504106518438765487334122653210a789645301291510370f2ca86025229206a619d50c04a30980dd33caa190845124186a794532108a22838054212110c0c10a408a054032018807e0ab) a1cZ)))
 (a1cU 0x10a46a4ec06aceec6a0c8a30e2882c286441712cea8462058700ae259d508c04b0e00bcc532a118815d88478a965421302a7104f152ca8420654e206e25a914c840aea245d434a28918153442ba8694512032a6883356eca86420584c0a6add950c804b0980c5bb52a190815d248ab7695412302a648556ed2a8240654c9065ee99148c40ae8c243dcb22909815318287b964521032a6302ed516a864204e4322a5ee1508c409c8624c5bb2a11881300c298b765423012601834412110a0c08a209405202c007e289) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x70ecab0eca08ec86c824a642846218214091110c0c10a049406404a032028207e00c) a1cZ)
 (a1cU 0x19c194d1e1841891860de10951448c84d42a259d50c40a19280d4c3b29a0812df4819a876543102606503152cea68204d609062699d4d0049cd8a0b4c53a1a8903d10c8a98675431025a81838114092051210c0c408a061034007e0ea) a1cZ)
 (a1cU 0x118210c5d9141061d950dd95448d88c84219ea55004c9c3c2134c3d2a0091b89841ab876540132718c21730eca60842c85112de2594c085193a20c5bcb29a010b8b28878a965341206ea310f152ca62840db46121ae5d4d0049900a4435cba9820929914487a965312405c2285811409221140a409046024c01a007e16a) (a1cN a1cZ
 (a1cU 0x76501667481654075454643215322130b768a5342018d2191811409141084c409028a06103202c007e02b) a1cZ))
 (a1cU 0xca0c90e090accea8b24e730e64624842621314eca824609f2142a619d500c4912420dc4bb29a108281508a8b76543102500a0370f2ca862409f9222de2595084c13424153cc32a10189c34818b7965413204cc508f712ca82460754a09ea6195008c4de940cdc33aa099015e2448b9675412304ae485152cea8026455090626dd94d04813f8a44c5bb298a1025e14498a675412302f2283530eca68240934322a61d94c5080c606254c3b29892018b0c2a98765413202ce183809411205140c208c064032007e289) (a1cN (a1cN a1cZ
 (a1cU 0xec8d040ca6e0ca8ae6ea4a42686224818034211090c0c40a108a060434019007e00b) a1cZ)
 (a1cU 0x159c0a1e19141188e1d1a5d4504c8d58842a61d95008c5e2c415cc3b2a1900c21488ab97653210460a60374ed0a80625074912e9da150408e0e120d44b3aa18093a1148a89675420316f2285512cea84027068506e25d950c481d3064544b3aa10983970c2b69785402137d21838034112410a0c04a208c054030807e16a) (a1cN a1cZ
 (a1cU 0x2c03282333a1abb221c3a189109a89044d3b229900c87901ba86745301290688356f0ca86025234a06629d914c40a2c8a0d4b43a9a1084780c8b97865431208a41838214111090c0c04a109406404a032007e0cb) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRLRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xaec0a4e8408ca6ec90ec88624c62a241811441209120c20a049405104822c007e00b) a1cZ)
 (a1cU 0x9c195952141d84e09d9e0504d14d08842a619d50c48219500dc3cb2a190837e481ab768534102734483314eca68042c8c6069eda14d0805f38a0db43ca9a0903340c8b687954301252a1838112091210c0c04a408a061054007e0ea) a1cZ)
 (a1cU 0x1083ac1383219aa22bb40b2a2b18990903c4d329a010abc881a8b7653412055aa0372f0ca86042a5d1062add94d08415d980c5b3ca9a0812ba241896a75431025461838114412090a0c049405103202c007e0ca) (a1cN a1cZ
 (a1cU 0x67306557603674853689442513124120b98765430128d21a18114092210c0c20a0494064050229007e02b) a1cZ))
 (a1cU 0xed08a0ca8ace4aed060e850870c642264821730cea84206873005e62994c49010dc413cc532a0901977881ba867541320434c09750cea8406272d805ee9a54c9040f41223dcb52a10981c02427b8695431022cc4832f74ca684208606229ee595008c4cf8c0cbdb529a1081e414897b6a5402132d02832d70ea684204e0322a61d9508c40a286244d3b2989201170c29a78b5410322221834112090c0a049408a064052007e209) (a1cN (a1cN a1cZ
 (a1cU 0x546505783408537657462631421312097b6a5430128a42a1421241109084c40a029208906101c007e02b) a1cZ)
 (a1cU 0xc02c38bb228231bb2a1c3b21a9118908353c4a9a010ad48419a8765341205a2c036d2f0a86042b891062de594d008560140bc54b29a100be018198b67534021638283811421241108a049406104c01a007e0ca) (a1cN a1cZ
 (a1cU 0x640516505674473178363152426321098a674532018e62a18032091210c0c20a1094064050449007e02b) a1cZ)))
 (a1cU 0xc06ac32e850ec6d2f0a806f0b08ce28a426421350eca68240425822a5e194850c084b0254c3b29009a10760198a76543120212a214f30ca24860425412a25d94084d083a80d43cb2a09900f7450a78965143201ee89150f2ca648202c5112a1e594c805058220bd44b29a108109288897a652134021250514f2ca6240841ca062a5d94508c0589243d4c3291a080f72448a9765231401ee485152eca204682c0905e2a5950c840848c843cd32891a010918287a9651320420e303134eca824602c4541e6a194c90407b8a244d3b2990a00f714289a7650123416028330f4ca824603dc3425e2994508c07b8644c3d32990a00b10c2987a65321041601838054212111090c094064007e388) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x6a4eccaeca0e68ea8842c26a864218214051110c0c08a109406404a032028207e00c) a1cZ)
 (a1cU 0xcb00aeea90c0ac8f068a90c6862446224152f0ca86241026206e5e194d0805d9240d45b3aa1881354301a98675431026da4836f4d0a68421100522de9a150c481d28a0d34bc2a19084420d0b96785430126d6183811441221088c20a048c051034007e10a) a1cZ)
 (a1cU 0x184194190dd5d8cdc61a1d50d490508842a5da150c4819cc20dcbc329a1083634818ba765432106ba603570cea68420bd0906de6190d4481b10c44c5bb2a1810b5f181b8967534120688183841411209120c20a048905402c007e0ea) (a1cN a1cZ
 (a1cU 0x31b832bab13b201abac3212288a1990854bc322899047f884b98765431208fea1136ed0a842611ac90a6dda150840e36120dcc33aa18904731489a8674513208da289370cea824611b850ae9a1d50c4823686454b43a289904730c4ab6874521308dc1858054112210c0c089408a064052030207e14b) a1cZ))
 (a1cU 0x2b43b242b832a04321a9c13421390a19890844d33aa0811a24901a986753142044ca09712eca642809b940aa619d5084c112a80dcbb42a0990272444b97685403214e288334d0ea68240728a222de594c4901239414d343aa118819e2819b7685431204c249136ed0a8604258090669e194d08411e0c44d3c3298a102421849a78653124031030534f0ca82460594606a59e14d04810c0644d33c298a1020f0c49a67854132033e183811409141084c409206202c007e249) (a1cN (a1cN a1cZ
 (a1cU 0xeca0ec40aecb30ec90ca842868626241803409241120c20a109404c028419007e00b) a1cZ)
 (a1cU 0x15d81941891d9d5121ce5ce090c844c94429e6194d084163c20dcbc329a090337441ba8765432107fc60334f0c86a240fb0922a61d950c841ee120d3c4b2a1900c0d181a87965432107ec183841421205110c08a109205402c007e0ea) (a1cN a1cZ
 (a1cU 0xcaae60b0ed0a8ac8906e8246c246421841409221110c20a049026404901c007e00b) a1cZ))))
 (a1cU 0x6583754640658275086737634875231241210a69785413201ef8054d2f0a826043df0069e2594c90407aa42543cb2a10980f4482a87965421031e89034f0d2a8642034d1229e1a54c904078222543b4aa09180b6442a876954120316c883152cea86420328c222a59d5084c035981454b3aa108186b301896a75423101d850912d4ea842603aca0a25a9d50840c75940c4bb52a19080bc2488976a54231019248912ed4a824602d090a25da950480c5a120c3cd32a19080e7190869a75421301b23050d34ea842063646061e5a950c8406f8a443cb52a10980c31428796a5421031862834412091110a0c20a401c007e328) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x2b42bb03282b321c3c3a1a099190a108454b3a2980948d850b9a7643510291a911803405211140c20a088c064049032007e04b) a1cZ)
 (a1cU 0x3832a04328aa1bac318b9393109a1930a04b53c29a090376901697a85432106ed1037530ea86420b75806dda2950c841be220bdc3529a09037c24198ba65341205b63038094050c0a409206105402a019007e0ca) a1cZ)
 (a1cU 0x19c19d4dd91419511d5a0dc50c944848c225e9950c08589440d5c3b29a108311601b6978534021620883174eca68042c3cc065ade10d4481860a44354ba9a00930a141869a75431025361838414112090a0a049105204c034007e0ea) (a1cN a1cZ
 (a1cU 0x6403606564754762872323154152130a87964532108dc1a18054211090c0c40a2091061048234007e02b) a1cZ))
 (a1cU 0x194a01159dd15959c821d8e0d14d0448c8426e19d508c4125d024dc33aa19081eaa018796a53412040d0914f0d2a820646ce106e69d950c840c8a80dd3cb299208248484ba7865410323fe903172d4a6428061c90aae1a550c048c3120bc5d32a19081f618878ba65412303ce304f374ca804267986065a9e14d0481250645cd342a09182490c27a98654213046e183805221140c108c064052028807e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xc60ca0cea2ae2c8e68ec248a8646421841409203120c10a208844c034019007e00b) a1cZ)
 (a1cU 0xc408e0eca6ae8cce8b12648a862462241530eca86043002106e29d94d080602a80c53cb29a081404281b987654312065e4836f30ca86240db0506a1ed914c481ad8685bc4b29a0903620c8b789653412057e183811441221108c209048c061034007e10a) (a1cN a1cZ
 (a1cU 0x60656548407653876584743152321210a9876534021916491803405211141088a209108c064052007e02b) a1cZ)))
 (a1cU 0x6550764704563764868452582721343121089a765432103a5211134eca86420746406e259d4c8500e82815c4b3aa09811cf501b978654213030890572f0ca840265b92062de594d0840af1444dbc32a118813f2849b78654210324050314ed2a6284073891229da550084cd8920d43b4aa09901b81448a76954123038028552ed0a826405985069da61504c80cd0623cb452989201aa0c2a968754132032a1838094051210c0c4089062034007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x667028303566842754514324213510a678945321092e191803411221141084c40a109088a05202c007e02c) a1cZ)
 (a1cU 0x10aeea40aec88eac104e6c86a864226c4214f2d08a26411161129e5a1144c81d6c20dcbb42a1890445448b976854312075a883530eca8426111cc0aa61d950480db4180cdbc32a190843e2889b78654213073a50536f0ca86204e30a069ee19148c421f0c253dc322891839d182a7b86451302718303730eca86420ea4322a25d9148c41d486254c33aa10984420c2a9867543201750183805421211140c08a409204c02a007e20a) a1cZ)
 (a1cU 0x3b181ab3b81ab32c132a421390a2a0918843cd32988213b2882a7896532410760909512eca80642ea1142da1e54c1085d322245cbb2a19083a33088b97654021374a60336cf0a68024b94921e9a615080c59092133d4c29a100ae314867a985324016402898114092210c0c40a0452034018207e14a) (a1cN a1cZ
 (a1cU 0x70c0cae8c0ca8cea8b30e8a422646421821441203108c04a109405204902c007e00b) a1cZ))
 (a1cU 0x19418c1ce615996109e10c99e1104c885442a1e594c508142c4253b4c2a1180a2e881b678954302150e883530cea8624091cc22a619d5084c0d718154c33aa18901ad301b87965432103a051152d0ea84620898a12e1a5d5048c1029415c34baa11881c8281b97685413204fe48972ed0a824605f890ae5da1504c80be920d3c4b2a1890190188a78965421303463054f12ca842605b46069a5e1508c413c0a85b43caa091821a142b6879542310396283805421241090c40a089201c007e269) (a1cN (a1cN a1cZ
 (a1cU 0x32039832a32b93a3431b918aa0a90985cbc329a090464448b89764531208b82a18094211110c0c40a0492061048234007e04b) a1cZ)
 (a1cU 0x1d59d88195019cd465a0ca11c490cd14482a619d4d048215500dbc4b2a18903c5481ab76854302183c483314eca68402a806065eda10d4481f60a45bd342a1900bda141b79685430125fc1838092211110c0c10a408a060454007e0ea) (a1cN a1cZ
 (a1cU 0x3032ba42b03239b2a2c1ba0a991891085343ca29900c7a4508a79653402191a511805403241121090c40a109086201c007e04b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRLR : E19B.Tree :=
  a1cN a1cTRRLRL (a1cU 0x10ca606ace8f064cc0f08302eaca8482442a614ed30a4268018620a9da61484d0030440d3b44a90a18061844a76895214300c1083730eca68420185822e61d94d084030300dc4bb2a1908061510b89765432100c0a0334d6ea2846017ca222de9948c5002f94145bd329209805e2819a67b5143200be49116ed4a4682017c9122dda9490c402f120cb55baa091805f19087ba65321400be3050f74ca842601786065a9ed504c802f8a843db529920805f14487b6a5423100bc2838414212109088846401c007e288) a1cTRRLRR

set_option maxRecDepth 100000 in
private def a1cTRRL : E19B.Tree :=
  a1cN a1cTRRLL (a1cU 0x833a42a8243b3b29240243b1c9aa4293919908853b4c2a1908032c08a76985432100638094ed30a862400c700a9da6150c40818e00bdc34aa1908030a087b869543210041408f70d2a86240082809ee1a550c40810500cc35baa190801f884986b754312003f10530d6ea8620407e206a2e5950c84018284545cb2a1908020504a8b96543120040a055172ca862040814069a1ed50c8400fa225343daa189001f442a687b54310203e882d4f72a864200b8a11a9ee550c48017141353dcaa188102e2816a78b54321005e488d4f16a862400bc909a9e2d50c40817920cbd5c2a190802f18497ab854312005e3052f570a862040bc6061ea6d50c840170a243d4daa189002e14287a9b54310205c2832210c0c2094064019007e3c7) a1cTRRLR

set_option maxRecDepth 100000 in
private def a1cTRRRLL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x32ba33812032a9c244b9918a12909b085cd3b2a190847c45079ba653421091e191841403211120c10a049086205402c007e04b) a1cZ)
 (a1cU 0x1cd81a0c96189c1d8d950dd15504850c841e26994d008610c40d43cb2a18813bf481b6789534012784883136eca86402f48c062a5d950c8417692835bc4aa180929724198b6754301264c2838214112090c0c04a4054032019007e0ea) a1cZ)
 (a1cU 0xecac30e0ca88104c6a2d0f2906486244a621530cea864208d6122a5da150c40918c20dcb43aa1188235444b9678541302462883350eca624809d4c0ae61d950048cff180dd3c32990a0275282a97865410233fc5036f12ca684207546229e6194c9040ea8c253cc32a10981f3182a79865432013a6303712cea684207bc522a259d508c40f58a25cc33aa109824b142b98675431023d428370d2ea864207ac322a1a5d4c9040f786254b43aa091824b0c2a96875413023d4183805409221140c10a409204c007e289) (a1cN a1cZ
 (a1cU 0x2bbb1b82919c1332a2a390a1a28b09045bd322989045b29097b6a4352108b6291803441221110c10a408a04843081c007e04b) a1cZ))
 (a1cU 0xa01ab8ba41b293439b244c3b2b2991208854c33aa1890126842a986754310224d083530eca682407cd20aa61d94d0408f9a40d44b3a9a0901df442a89675341023be883350eca862407cca0a6a1d950c408f9940c54b3aa18901df2428a9675431023be4830f52ca684207c860a1ea594d0804f90c0c4db3aa18901e914289b675431023d2283821411241108c40a106201c007e1c9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xeeca0caa2ec0e8686c486ca68242418054092111410a0c40a209105204822c007e00c) a1cZ)
 (a1cU 0xc0c20ace6a4d0ece87112e28a482686421512eca864030dd106a61d94d040a01940d4c3b2a1881431241a8976543102890303314cea86241134542a25d950c40a0a8a0d3c4b21a9084440c8a89765430126361838094112051210c0c20a1094064007e10a) a1cZ)
 (a1cU 0x2b3ba41b03b19032a43a29419218a889303c4d32a0091bc1881a7b86532401780a0972ed0a60842ba5112e25d94c049195a20bd45b29a1083bf2889b76853401272c491370eca62084ef8909e69a14d0805a20a43453caa1180b3014479b6854203156a2858114092410a0c409046023201c007e14a) (a1cN a1cZ
 (a1cU 0x6346806524766487875324511353210ba8674530128ce8a1803441221108c04a109405204902c007e02b) a1cZ)))
 (a1cU 0x4e320b0c28ce5072eac904eb4d30e8a664221314eca86420386422629d950c48045c814c53b2a188108b901a9876543210149091530eca8624025e10aa61d950c4084bc20dc3d32a11880e1484b87a654132011690570f4ca8260422d206e5e19508c40522225cbc32a0990097442b978654130212e883172eca8426040cc0a2e5d950840c81980d5bcb2a0918103282ab796541203206503172cea864203905226a1d9508c405c8a24d43b2a189008d1429a87654310211a28374f0ca864202e4322ada5d508c40720625d3c32a099008d0c2ba78654130211a183821409140c10a404c032007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x7676505867452836348731544213210a987654321091c1a1803405221140c20a088c064049031007e02b) a1cZ)
 (a1cU 0x300af02ec8a086ceca870ec86a44624214cf128a6420f4610a99e2514c805e8c20cdc3b2a190839d6029b87654320173ac036ed128a6240bb510adda2514c40976a20c5bcb2a18903622828b7965431026c45030f74c8a64210f060a1ee9914c8061e0c0cc53b22990832914298a76453201652283811421241108a209406104c01a007e18a) a1cZ)
 (a1cU 0xa01581e114dd915921e1909054cc84842a25d950c8059cc40dbc34a9a010b374419ba7653412060a603370cea68024ce8906a2dd94d04819c0c0dc4b3a1a9083340c8b89675432106601838414052110a0c10a209085402c007e0ea) (a1cN a1cZ
 (a1cU 0x2765068727034165375436414213520a98765432108f780374f2c8a6205168a0629dad14c08637120cbd5b229900c6e18187a694530128b4283411241121084c40a109088a06201c007e0ab) a1cZ))
 (a1cU 0x1d4e19c158d8a141951e0d8950e050890c44226dd950c8412d48444dbb2a1908182901897a65413204a310930f4ca820465ea206ae59d508c412d30255cb3aa1188182601b796a5431204a28916f0d4a802465e9105ee1a95084c1279213dc352a10099be24198ba654123049e3053174ca804266f860625e995084c12d8683cc5d2a109824a0c2a98765432104701838054210c0a2094064051028807e1e9) (a1cN (a1cN a1cZ
 (a1cU 0xc0acce5060c8ae8eb0a642a6488462218034212111050c0c10a2094064018807e00b) a1cZ)
 (a1cU 0x18b832baa418238b322c4339a32909910854c3b299082347881b896753120468e88356f0ca80642f00a12ade195040c9da9414d433aa1810bfc2489a8675401327ec485714eca80642ff0612e29d95040c9fb0c14bdb42a1810bc014897b6854013276a285805441221088c20a409106021c007e14a) (a1cN a1cZ
 (a1cU 0x2c04cca0c6e48e2d0ea68a6462a84218032111210c0c04a2094064050849007e00b) a1cZ))))
 (a1cU 0xc90eae0ca8a46d302926c070af0ca6624428e12cf50a246802d220a99e61448d0036440cbb45290a180b4844a76895214300d9083750cea682402d1822e619d4d048036300dc53b2a19080b4510b89765432100d8a03356cea248601c8c126e9d9484d00391814d5bb2891a00623019a67b51432016649116ed4a468202cc9122d9e948d04059120cb55baa09180b319087ba65321401663050d74ea642802c860619ead50c4803906843b5d29a1080720c8876ab5341200c41838414212109088845402c007e288) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x2cea0ca0ae68508e70c2e48ca6628421803405241121090c08a108c062054007e00b) a1cZ)
 (a1cU 0x195cc92185d1d442158d49d9084d584c82a259d4d004a1ac80dcc3b29a1084014819a8765430216a450356ed0a86042f789069eda150c085bb8a0db3cc22990830e0d0a76985432015501838054211090c0c40a2089061034007e0ea) a1cZ)
 (a1cU 0x3100bc39ac202bb0b422c323a8a1931908544bb29a0812a7481a896753401254e883152eca86204a9ca062a59d50c04953920cc53b2a18812c918198a67543012592283821411241109084c40a106201c007e0ca) (a1cN a1cZ
 (a1cU 0x76564830567065447674514232351210a68b74532018be3218034411090a0c20a109406042c019007e02b) a1cZ))
 (a1cU 0x1d941951219d41609d994c9dce10c5088c442e59e140d0851622254bb428992022b4429a86751402343e611350cea420688a0c0629a5d44108cbe9424534ba8811a1ec2817a986540123236320f152ca0268451c609ea6194408d0a80c0bcd342a00991ff15078a695043212ee290f14d2a026844a8509e9a25500c84b28683d344a882191710c47869a5102433cc185405209141082c20a409104c007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x680c602cac8e4ec706e224aca4868218114051030c0c20a0894064049032007e00b) a1cZ)
 (a1cU 0x1cc815d0dce1181195952099d9450488c41e629950c481c7c40d3c4b2a188137d481b67985340217de883172eca86024dfcc0669da150c48166120c4dbb2a18903ed15076a985340216142838214112090c0c40a0452034019007e0ea) (a1cN a1cZ
 (a1cU 0xeca04c06e8cca4eca90ea6428a8226418034212090c0c40a108a050434019007e00b) a1cZ)))
 (a1cU 0x650675270564435876826181474132312509a8675430122b120350d2ea8426053920ae1e5950c840a6a40d4bb4299208146444a867953124028888572ed0a864025051066da1d50c840ab9444534baa11809552819a67853421027a49134cf0a648204fc912699e150c8049a920c4bd32a09181531909a7865312402a230512f4ca80642540606a1da5504c80a58a2453b4aa09181491429a76854123028e2838414051090a0c20a106401c007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc2aec0cace2a8e8ec84a626486421803409241120c20a049406104c02a019007e00c) a1cZ)
 (a1cU 0x4f0aece084a0ca8e864930c6826a642c21512eca68402d0e106de61950c482222285bc4b2a1881315441ab87654320181e603730eca68420dc0906de25950c842038c0cc3db21a90843e0c8a7896543210710183805411221140c40a109085202c007e10a) a1cZ)
 (a1cU 0x3ac018c2ba9c3032a229c389309a2110b044bd32a081937e882a78b65324016fa9096d2f0a60842df1112e61d94c0491bda20bd5c329a09037a3088b97654302159e490f4d30a84062cc890a69da150804d57920cb5bc29a010b1c14897a6853140267c2898114092410a0c40a045203021c007e14a) (a1cN a1cZ
 (a1cU 0x67855076402676473583212354342110a69875430128f6883512ec8a62411f4c06a1e5914c48240940d3cc3229890460141a78964531208ea1838094052111410a0c20a409104c032007e0ab) a1cZ))
 (a1cU 0x3243b82a102c38b2a23c8b4392891b19908544bb2a1908254884a89765431204a9105512eca862049522062a59d14c8412a422454b3a298902548428a9674531024a9083714cea864209e5412e299d50c4813ca815c533aa1881279501ba7685432104ba88974ed0a8624097510ae9da150c4092ea20c5d3b2299082793048ba764531204f2605174ec8a62049e4c06ade1914c8412e94255bc322989025d282ab7864531024ba50372f0ca684209d8322a61d950c8409c86254c3b2a18901390c2a9876543102272183841421210c109204c03402a007e2c9) (a1cN (a1cN a1cZ
 (a1cU 0x76157440617027572665425343612130b98674352108aa611803441209110c04a408904a03201c007e02b) a1cZ)
 (a1cU 0x7650468365387042765487262431152130a87b654032183c90952ed0a80462e5d10a9a5e150084dd3220bdd432a180941a3087ba865423016ea60936ed0a86204cc092229da55008c55d12144dbb29a010ae414898a7653210452e283811441221088c20a405023041c007e12a) (a1cN a1cZ
 (a1cU 0x8cee640caa0ce8e84d0a6a24682c6421841409221104c20a109026404901c007e00b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRRLR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc0e64ccb04e0ae70ceca8a2864826421841403205121090c10a204c034018807e00b) a1cZ)
 (a1cU 0xeac0ec0ca8ecb0868d050e4a462862a421530eca824610c680ade5a150480dde220d4c3b2a180936c288a987654103283e505530eca84026ec0a06de6194d0085c00c45bcc32a099042f184b89675410326b42a16f4d0a68420c08522dda2550c4818f86454c3b2a009936f0c2b986754012366a1838112031210c0c20a0494064048807e18a) a1cZ)
 (a1cU 0xc4190190dcd5d89c61115e1491848d442a5da14c050950c2153cb42988122a7841b8976543201556911750cea82604ab8c12ae19d504c095692255c33a988122aa241b798653410254a3116f30ca62084a8060ada5e14d00494b864533c4a990a02900c2a7689532104528183821411241108c04a028c05402a007e16a) (a1cN a1cZ
 (a1cU 0x53857470654036543747362413121260b98764532018d26218114052410a0c40a029205082901c007e02b) a1cZ))
 (a1cU 0x15d81c9950159cd21d9a09661d5104c8c4842a619d4d00490a484544b3a88121a07502a896752130442ca0350f2ca6208460920aa5e194840d0f5240c534ba98a011352849a6875213042aa50334ed0a8046284494269da14c508106922453b4a821099ff1488a76950143234828950ed2a026845e850a699e14104c8b38644533ca80a191dd0c4a86795013422e8185809405141082c108c064032007e1e9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xcc8e0e6ca0ac6e82486aa6482241809405241121090c20a109405104c03022a007e00d) a1cZ)
 (a1cU 0x90a0eae6b0c0ca90e8c2ec26484642a1811421241104c40a028a04903081c007e00b) a1cZ)
 (a1cU 0x677065408576645637474352135312120689a7531024795083316eca62804c654125e2d94c9005ee2423cd432a1900ba030879a8654213079860536d0ea86024aa492269da150804d84120bcc532a18812f30c8798a6532401676189811409221140c408845203022c007e12a) (a1cN a1cZ
 (a1cU 0xec8104c0e648eb06eaca86a4282c2641803441221108c20a109404842c019007e00b) a1cZ)))
 (a1cU 0x522860b0290c6e4aed0d30eb2e68cca648221350eca8642021a2126a1d950c480434414d43b2a18810868819a86754321010d089350cea8624021a10a6a19d50c40843420dc53b2a1908086484b8a7654312010c905714eca86204219206e299d50c840432225c533aa1890086442b8a6754310210c883172eca86420218a122e5d950c4804314145cbb2a18810862818b96754321010c489172cea8624021890a2e59d50c40843120d4dbb2a1908086184a9b7654312010c305536eca86204218606a6d9d50c840430a254db3aa1890086142a9b6754310210c283811421240c40a206101c007e308) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xec604c08664f0eaca824a8e86c2241803411221140c20a108c06405042881a007e00c) a1cZ)
 (a1cU 0xc8eecaa0c70048ed0e86b0c824a686422150f2ca86241112222a1e5950c085ae440dbc34aa0990444444b78695403216b8883370ec8a62410f0a226e1d91484c2201414dc3b229009beb281ba86745312087c491750ce8a4260fb890aea19d14804dc6120cc53b22899043e18498a764512307dc305314ec8a0426e30606a2d9d144c821e0a2545b3a28918440142a8b674502137d62838054092410a0c40a109206201c007e20a) a1cZ)
 (a1cU 0x18c190115a095d9a115e1cd549044c8c429e5a150c481a6420dbcc329a108301481ba9675341026ba603370cea86420d6c942ae19d4d0409ac920dbcc32a1881338181a687954320163e183811409241120c04a208c054029007e0ea) (a1cN a1cZ
 (a1cU 0xce0ca04c6aecce8b0e8486422468a218214091050c0c02a1094064049032007e00b) a1cZ))
 (a1cU 0x1b0c3b1a832a010bb2cc23c3b192a2109885cc33a9a09022ac02b9867534102455802f134ca68240802209e26994d040900440dd4b3aa18901fc602ba9675431023f8c02f70d4a86240620909ee1a950c408c4120cd5bb2a18901dc1829ab765431023b8303516cea6824062850aa2d9d4d0408c50a0bd35ca9a09012f0c27a6b953410225e1834092110c0a2094089064052007e1c9) (a1cN (a1cN a1cZ
 (a1cU 0x5647275405466732387513246351210987b64531028a21a1805441221110c20a029405084902c007e02b) a1cZ)
 (a1cU 0x218595c19409d58d1d964611d08d4c49042a5e194c104a074424d3c32a0109c05881ba876543021828891750eca6408304510a6e19d4d0841eb12455c3b2a1180bbb244ba97653024180e305536eca60429040606ea1d950c481b40a8544b3a990a02c5142b896753120469a283370eca86042edc3226e1d9500c85f28624dc3b2a009939f0c29b87654012374a1838214052110c0c02a0894064052007e1ea) (a1cN a1cZ
 (a1cU 0x26750655047317682483714635324120a8976435012902311805403241121090c10a209406084c007e02b) a1cZ))))
 (a1cU 0x4687807450563836754285767986331221410a87965423101c110930f4ca8264032e20a61e99504c0865c40d4bc32a11880ca844a97865413200d708552f0ca826041ae106e29d950c840772845c53b2a18900ed502b8a765431021daa03750eca864203b1122ea1d950c84075a215d43b2a19008eb4418ba765431201d4605174eca862043a8c06ae19d148c407392855c3b2a11880da242ab8765423011b448330f4ca864203a462261ed9508c40660c244bdb2a1098077182897b65421030ee30312d4ea6842030432261add4c90405c06244b5baa10980730c2896b75421030e6183841411220c089205402c007e328) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x4056065546787823483622316543121098a76435201900311805403209141090c10a409206204c007e02b) a1cZ)
 (a1cU 0xc0a204e68a90ceec90730c2a8a426c6421512cea862050e5106a61d950c04a02940d4c3b2a180942d241a897653401280a303512eca680250b45069e25914c481b3068543cb21a8903660c8a987654310258c1838054212111090c0c10a2094064007e10a) a1cZ)
 (a1cU 0x18c190149d9195d9e10a1cd55084c484c2a1da550c0857bc20dcc3b29a100b01481a8b7654310260a60372f0ca86204bd0a06a2d9d50c0497f8a0d344baa19082ed0d0a86795432015c8183811441221108c20a048c049034007e0ea) (a1cN a1cZ
 (a1cU 0x5606536576047572472621344312150b68974530218ec9218032411090a0c40a108846205101c007e02b) a1cZ))
 (a1cU 0x765065485746057263684724837341221310a967854310248b80350cf2a64820911112a19e5504c0916220c54b3a98a1017e3048a967531240402605172eca842064b0c0669a1d5084c1219414d343aa1018a032817a896543120276310f350ca62480674609e6299500c84988c0bd434aa190824214879a6853142037e288f30d4a824606f8505e1aa51448c0bc0683cb542a19082000c8786a9541320256183421241109084c10a209404c007e229) (a1cN (a1cN a1cZ
 (a1cU 0xec80cac102a430f08cca824a6684e621841409221104c20a108825402c019007e00b) a1cZ)
 (a1cU 0x3283b1aa823b2c31b89c1a089a11209303c4d32a0099400882a7b865423107f2a094cf30a80426bb1142e25d94c05099b2213d45b29a0093f22887a8b65423017e0509350eca68204e6492269e194c8411e1120b4dbc29a1083f414868b7954201368a283811421241088c409026043201c007e14a) (a1cN a1cZ
 (a1cU 0x50537476350653765487361234124210a97865340128d0c11803405211141088a409206204c019007e02b) a1cZ)))
 (a1cU 0x46382576706430635765498735512143210a897654213037b802f134ca8426054e141e26994c9040acc223c4d32a100991b841b8a965432102968917152ca824606b110aea619500c48a3a20cdc532a09181bc2829b8a6541320376503174eca8642061c9222e9d95048c0b912155c3b2a098116424198ba65413203743093174ca824606e46066add94d0480dc0a44d5bb2a09901b714489b7654013236c283441205110c08a409206201c007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc6d00e8e5080ac4cae4a6282a864218054412111090a0c02a209405204902c007e00c) a1cZ)
 (a1cU 0x3934301c1034188baa93b298aa3a21908343dc9aa108443884687b9354120887104d0f726a820510e20619e6d4d084221c22433cda9a0904438428679b534102887083734d06a842110d412e69a0d5048221a815cd341aa081443501a697b5432108868894d2f6a8624110d10a9a5ed50c40a21a20cdd4329a1084433049ba865341208866053750ca6820510cc05ee29950c842219423dc532a18904432827b8a6543102886503841421210c109204c03402a019007e24a) a1cZ)
 (a1cU 0x19414de1e1181951915e1d0d04c884c8425e9a150c481c3c20dd3c32a18813a5601b7986543021596883172eca86204d48c05e269950c409d20c0c4b5baa189030c0d0879b6543021560183811421241108a209405044c029007e0ea) (a1cN a1cZ
 (a1cU 0xeca0a2a0e8250ceca8cea4682c684261803405241088c40a108a05103201c007e00b) a1cZ))
 (a1cU 0x56065065726748535872191384143232410a897654312050d211512eca86042a12406e619d508c41442225cc33aa09902874419a78653124050250572f0ca80246a00a06e5a1d14c8413e92855b3c2990a0223242a98765423104424836f30ca684207dc6229e2594c9041340c25bc4b2a10981ba182b7896543102372303512eca86240888522a25d9504c810b8a2544bb2a1098252142a897654103242c28370f2ca6842095c322a1e59508c40ab8625cbc32a10981560c2b97865431022aa1838054091210c0c10a2094064007e2a9) (a1cN (a1cN a1cZ
 (a1cU 0x6806505656476735387434211243210ba7685432018c08a18114211050c0c02a0894064049032007e02b) a1cZ)
 (a1cU 0x1d8c1209d5e11819c995218d54904c44c821e69950c481ec440d3c5b29a010c28481a98765431207d2882f570ca86024e84c05ade614d04817692435cc3a9a00929424186b79534102688283811421241088c40a205043101c007e0ea) (a1cN a1cZ
 (a1cU 0x32804506564782487785664512133120a8b674350128ae291841411221104c20a089106404821c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRRL : E19B.Tree :=
  a1cN a1cTRRRLL (a1cU 0xae2c92a90ec20e492cc070e8870aca5046642214f2d08a642016f0229e5a1148c402de0253cb422909805bc02a79684521030b780316d2ea864200d68222da5d508c401ad0245b4baa1098035a028b69754210306b402f314ca864200d6221e6299508c401ac423cc532a1098035882798a654210306b1034d6f2a864200d54229ade5508c401aa82535bcaa1098035502a6b7954210306aa03712d4a864200d5122e25a9508c401aa225c4b52a1098035442b896a54210306a882d4f70a864200d4a21a9ee1508c401a942353dc2a10980352826a7b854210306a503172d4a8642016c9222e5a9508c402d92245cb52a109805b2428b96a5421030b6482f374ca8642016c621e6e99508c402d8c23cdd32a109805b18279ba65421030b63032f516a864200d45225ea2d508c401a8a24bd45aa109803514297a8b54210306a2832210c0c209406401a007e487) a1cTRRRLR

set_option maxRecDepth 100000 in
private def a1cTRRRRL : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x33b1832812bb33a2acc1a2a1909208984d3c322988148c250987a65340218fc1918114052211030c0c08a4092061054007e04b) a1cZ)
 (a1cU 0x13042b3c19293b42439c2b2228989920853c4b2a1900aab881b8769543021556883370eca68204f30a06ae19d4d0409e6920cc5bb29a0093cd181a8b675340127982838214112050c0c08a109406401a007e0ca) a1cZ)
 (a1cU 0x3a49c032a3c2a18232aa1bc9bc331089910854c3b2a190827bc04a98765431204f7805530eca862049ef005e69a150c8413bc223cd342a189027784279a685431024ef083752d08a64209dd112ea5a114c4813ba215d4b42298812774418ba675432104f6609174cea862409ecc0a2e99d50c4093d980d5bc32a1908277284ab7865431204ee50556f0ca862049dca065ee1914c8413b8c24bdc322989027718297b864531024ee30372f0ca68420a34322a61d950c8413986254c3b2a18902730c2a98765431024e6183421211140c10a409204c02a007e2c9) (a1cN a1cZ
 (a1cU 0x65764584707831563486124335262109a8765430128d94036d12e8a60431a120625dad14c40a32920c34dba2980946a18197b685432018d22838052111410a0c08a208c064052019007e0ab) a1cZ))
 (a1cU 0x73657462065402576638428457241153310b9867524103407810f530ca624805ea209e6a19480c50d9c40dd433a90218a026047b9685324013cc488f70d2a640826f890a9ee195008c4cc0c84bdc328819219b181a7b685402313ba2a12f6d0a286405a8521adea1504c08968683b55ca89a101400c487a9b5031422221854212090c0a0494088264051007e1a9) (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xce80caace0c90ece8a24a686426421803405221140c20a088c06404903101a007e00c) a1cZ)
 (a1cU 0xec60cb00a6cc6aee688ca842a2468421811409205140c409028a06202c019007e00b) a1cZ)
 (a1cU 0x31032ba341b2c23a29c4393228989910853c4b2a1900ac8881b876954302159088374f0ca68240f2ca0669da14d0841e0120dbd4329a0903c018197a685342107962838414112050a0c08a109206401c007e0ca) (a1cN a1cZ
 (a1cU 0x60653476685470478476545312231120978a64350128ce1918034112211050c0a1094088864052007e02b) a1cZ)))
 (a1cU 0x2b233c2281a43b402a13a328944b2889b9118854bc32a0990109a02a9786541302213403512eca842603d940aa25d950840c7b280d3b44a9a108108448a76985431201f48854ed30a862043e910629e5950c84079144453cb2a11880ae2849a78654123015450534f0ca824062a8a066a19d4d0840569244d433a992080d32449a867542130158485350cea842062b09069e259508c40808c253c4b2a09180ff182a78965412031fe303314cea864203a05426299d4c90404e8a24c533aa109809c14298a6754210313828350f2ca6842033432261e994c9040628624c3d32a10980c40c2987a65421031881838092111210c0c2094064007e348) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x32b383281bb2b239240949a12b92089854c3b29a100c934489a7865432109264a18054032211110c0c08a4092061054007e04b) a1cZ)
 (a1cU 0x3ab042383a991bb3ab242b090a1a9920854bb42a109843f842a9768542130703083530eca8426110580aea1d950c805ad300d3c4b2a0990440484a78965403217d6902f530c8a6241100c21ea61914c085f5980cb543a2990833414897a8645132087a2892f50c8a0624c74505e629950c4821e86434c53aa11883340c4798a654301263a183811409241120a208c05404a030407e1ca) a1cZ)
 (a1cU 0xe60ca0ac902c8ee8b0d0c6882a4462641530cea68420d42106de6194d048192240cdd33a9a090354301a97684532106a64a1570cea68240d4890662dd950c0497a8c0dc4b3a1a9083400c8b8967543210676183841405211120c10a208885402c007e10a) (a1cN a1cZ
 (a1cU 0x1032b82b19b42a39b42939a0ab120890453cb29a00947c28897a685430218c82a1841405203121090c20a109084c034007e04b) a1cZ))
 (a1cU 0x32842b2023ab2bb1b3aa1491c390a19890844d33a9a10826a848a9867543102429083712eca628409b1412a2dd9508c0535a80d3c4b299208269484a9876542301376902f512ca6428099ca09ea6195080c4e2140c5cb3a9a0902612488b96753214027e485172cea860244d490626dd94c9040bf0a24c5bb2990a01a714289a67540321258283350eca82640680341ea259504c80b986253cc32a091818a0c2a9786540231250183805409221140c208c064031007e249) (a1cN (a1cN a1cZ
 (a1cU 0xeac0eaaed060ca8c8ea6c426886242418034091210c0c20a1094064028419007e00b) a1cZ)
 (a1cU 0x323832ba413032b9ac1a42b90a919a1088543cb2a18902bc881b786954312057888356f0ca86240de8a066a19d50c841ed120dc53b2a19083da18197b685431206f4283809441221090c20a409106041c007e0ca) (a1cN a1cZ
 (a1cU 0xcecb06e08c40ca4ca8e6a8a264246821805421203141090c409206102c018807e00b) a1cZ))))
 (a1cU 0x95d81519e19d505d90e01d951604c4d0c88425ea195048c04fc814bd432a090189f901a68975413201b51054d12ea8260436a206e619d50c8406cb015cc33aa19008d9601b89675342101b0a11712cea8642029540ae259d50c80452a80cd3c32a11880d72848b7965412300d250516f2ca824061a4a06adda14c90404c9224dbb42a09180932429b7685412031264836f4d0a68420358522de9a14c90406a8a25bd342a11880b5142b7a6854230116a2830cf72a864202e032219ee5508c404106243b54aa18900710c2876a95431020e21838094110c09408a064032007e2e8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x606506462487798538634435212311509a8675340128e8191811405221141082c08a409206104c007e02b) a1cZ)
 (a1cU 0x18195c11599215c8e61158a1d08c54c8442a25d95040ca1ba8154b43a9a010c352889a78653241082a50934f0ca640290b4a0669da14c9041eb1224d3b4299082390241a798653421086631150f2ca64280ed060a9e2594c8411d90c0d4c33aa18093ad150a98675420317b2285530cea84206df8506a5a1d508c05ac06254b43aa10983430c2a96875421035421838034052091210c0c2094089064007e1ea) a1cZ)
 (a1cU 0x3b2930439ba13029bb2a2328a1a9099084dc33aa19082e8a016897a5341205cf083516cea68420ba1406e61e950c48173a20cdb53aa19082e728186ba75342105ce303805241110c409206084a02901c007e0ca) (a1cN a1cZ
 (a1cU 0x3432833aa1a3b022bbb2a21a891098904c353a298094720d0968a74350128e8191841411221105082c20a109084c034007e04b) a1cZ))
 (a1cU 0xe8c0ac2c50e60cea8a906ef2830a42686421530eca864208db00aa61d950c8051b600d44b3aa1890233442a8967543102466883172eca682406e8a0a2e5d94d0408dd140cdc3b29a0902052429b87653410240a483136eca862406e860a26dd950c408dd0c0cc5bb2a189020514298b7654310240a282f350c8a6420574341ea6190d4840ae8643d4c32a190811f0c27a98654320123e1834212111090c0c10a2094064007e209) (a1cN (a1cN a1cZ
 (a1cU 0xcb0ae04cce86ec8b0a4e2864648a221803421209140c04a108c064049032007e00b) a1cZ)
 (a1cU 0x1958dd0de6015d92614de11904c9448842a1da550c48150c20dcc3b2a1900b4c4819b7865340216ea503570cea68042fd8906a25d914c841f60c84c5bb29a010be6181a7b685340126f2283811421241108c40a048a06101c007e0ea) (a1cN a1cZ
 (a1cU 0x1648665768230613785225433154210b96874532109168a18052211110c0c08a0294064052049007e02b) a1cZ)))
 (a1cU 0x56306586057458647478356873431221120a9867543120303203730eca8246061540aa619d5008c4bea80d4bc329a090184488a978653214030690552f0ca8604260920669a1d504c80a21424d343a990a014e2829b78654302124450314cf2a846205fc9122dda550c480b5920cc3b52a0990178150a97685314202e428930ed4a804625c45061da6950c480c00644c353a98a101750c49768a5402312e8183809441121084c208c061034007e229) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xa404c0caca690eea8268c86a244218054092410a0c10a209405204c031028207e00c) a1cZ)
 (a1cU 0x195d8c1950d61d9a509dce088d04550842a1da550c481cdc20dcc3b29a0904366019b7865341206f05034f70c8a64210f0642629d94d0841f00c0dc533aa1900b49141b67895430215fa183809421241110a049408a06104c007e0ea) a1cZ)
 (a1cU 0xceaea20ae8c8eca10a8706e2862446c2414f12ca82064e4e20ade25950c841c72445cbc32a1188391484a8b6753240169a609516cea64028c68c06a619d4d0841c312454c33a9810a37a241b7a685301426fe2856f4d0a60428b44506a59e14d0841bd8645433caa10983760c2a76895412036d4183803441211088c04a208c052034007e18a) (a1cN a1cZ
 (a1cU 0x3b0313283392a341a9bc1a0920a99085cbc329a009482188a8b675430218da2a18112051210c0c20a0294064050849007e04b) a1cZ))
 (a1cU 0xca0ce700ac52cea670a8e530e8468282241512eca8642097e10aa25d950c8052fc20dc53b29a090281502b8a76534102502a03530eca8642070920aa61d950c804e1240bd4c329a0902652827a9865341024ca503152eca8624053890a2a5d950c408a7120c4d33aa190827915089b6753412044c285136cea6820489850629e594d08412a064453cb29a1081a90c28a796534201352183811441209120c208c061034007e209) (a1cN (a1cN a1cZ
 (a1cU 0xe6cf0a60b0e0cea68cca8482a286442150ed2a84603182112de25914c806302445cc33aa0918462302ab8675421038c260334f0ca8620517ca2225a9d50804e2d940dbd3422898145f144b697a4502138b6283803421211140c08a408a04c032018407e10b) a1cZ)
 (a1cU 0x3b2c2b3901230231bb2a4bc1a19089a8904bc532a1810c24881ba786543201796c034f2d0a68204a911066de194d004948120c3d5b2a1810c2318179b6854301272e283841421209090a209106405041c007e0ca) (a1cN a1cZ
 (a1cU 0x39b33981381ab932a3c22aa090a1318844bd3229900c7c881ba6874530128c888356d0e8a602517490625e9950c40a478c0cd43b21a9084631488b9675430128a22838214112090c0c04a409106205401a007e0cb) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRRRR : E19B.Tree :=
 (a1cN (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x65026650563767348742421331542108ab965340129083118112051090c0c02a2094064052049007e02b) a1cZ)
 (a1cU 0x2141890dd81915d5e18e1c91048d4c48426a19d4d008609d00dcbb42a1908434441a98765341025bc5036f30ca68420edc606de9a14d0409a88a0dbcc329a09030c0c8b69875340215621838092111210c0c10a049406404a007e0ea) a1cZ)
 (a1cU 0x10c80ca6f29002ea50a288eac2a464862c14f0d2a82064b0a10ae61d950c84161a44545bb299200ac5304a8b7653201458860372f0ca68240aeca22e5e194c40915b940d45b3aa09902b8144a8b6754203157e285516cea84026a78506a19e54d084159064543b4aa10982b00c2a7689542103524183803441211108c04a208c04a034007e18a) (a1cN a1cZ
 (a1cU 0x2bb39b031a3832a339ba9a09929090a05434ba2990846f8908976a5341028e0491811409241084c409028a06203101c007e04b) a1cZ))
 (a1cU 0x2c38322b832a32a41a9c13421390a19890854c33aa1810a24901a8967541320440a09512cea6428088940aa259d5080c50fa80d43cb2a0990184484b87965312403d690550f2ca806425b920629a5d50c4809e94445b4ba990a01572828a69754302123c50314ed2a8642086492229da5504c8108920cd3b429a10821d1489a76853142043628934ed0a826405dc506a59e14d0480f206454b3c2992081800c4a96785431202d0183811409141084c208c064032007e249) (a1cN (a1cN a1cZ
 (a1cU 0x650630656527452658734312217413098a764352108a62918214091110c0c10a0494064048232007e02b) a1cZ)
 (a1cU 0xca04cc8e70eca9106a90ea48264a2642152ed0a80246c56106e25d94c1085f22424dbc329a0812d62889b786532104748503750cea68402f78922adda15048c1f01215d433a989023df24198b765341027c2311316eca62804f8c6129eda14d0805680a453db4299200b88144a7b6854123078e285811409241104c40a028a06201c007e18a) (a1cN a1cZ
 (a1cU 0x474893706540825654738621351236107a8695430218c04a1805403221141090c409206102c018807e02b) a1cZ)))
 (a1cU 0x8326061577635358608417654241523421098b6754203122d22152ed0a8042645614269da1440d088a42155c3b292180916608b798650412322a9116f50ca02864451211ee1a5480d04899213dcb429018a112241a8b965024312263095370ca04268448605eda2948500c888624b5d42890219110c2976b8530214220183803409140a048c064052029007e1a9) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0xc082eca0ae62c6aec8a24866c484218114092051210c0c02a209406404a019007e00c) a1cZ)
 (a1cU 0xe6ccea0ca8c0e866b04f0ae44a28628421350cea86042eee806e259d0d484222a245cc33a9a100c34441ab8765342018105032f50c8a64210f8642a2dd94d0409c30c0dbd342a1900b4f141b67895430216421838092411110a0c20a049406104c007e10a) a1cZ)
 (a1cU 0x1d8194098e15d8da0dd1611c550908c442a5da14d0841a4420dc4bb229890366490b98765430216ca903572cea86204d34c06ae19d50c8057b120dbcc329a100b60181b8796534201664183805421241110c10a088c05402a007e0ea) (a1cN a1cZ
 (a1cU 0x76577042606544372873541362321510a9876435201900611809405203141090c40a209105202c007e02b) a1cZ))
 (a1cU 0x41765761068428093576538427523342110a89764532104e9809512ec8a62409d300aa25d914c4093a600bcd4322990815d88479a864531202bb104f350c8a6204576206ea5a114c840aea225d4b422989015d442ba9684531022ba883570eca86420918a12ae1d950c4812314155c3b2a18812462819b8674532104a6489370ce8a624094c90a6e19d14c40929920d45bb229908253184a8b764531204a6305516ec8a620494c60662d9d50c841230a24c5b3aa189024614298b6754310248c2834212110c0c10a209406401a007e2a9) (a1cN (a1cN a1cZ
 (a1cU 0x65053580645757648437413262132108a6975431208a61a18052211110c0c20a0294064050849007e02b) a1cZ)
 (a1cU 0x3903b21ab13832a23b2c39b2a18908990533cc29a010c168419a876543102780c032f70ca86204a954066d9e14d008548120bc55b2a1881418181798b65430125ce1838414212111089208906045402c007e0ca) (a1cN a1cZ
 (a1cU 0x6776306556872476358454132413120a9b674530128d22a1841421205110c08a109206404821c007e02b) a1cZ))))
 (a1cU 0x3cb29023ab2c4b99a343829b23413a9a0908904d3c32899200d0882a97865231400fb10334d0ea284603ae12269a1d44c9004242154bc329201886c841ba8765314201a0a09730eca648201f5406ea19d504c8075a285d433a98a10084444b98765423010d8883570eca684203f0c22ae5d94d04087d980cdbc32a18900fc2908b7965430121f6503374eca284602685226e9d94490c05a8a24dd3b2899200bd1429ba7651324011c28316f4ca826402683422de994c50805e86245bd32909a00b50c28b7a653142011c183841409220c049104c034007e2c8) (a1cN (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x39b1a383282c11b2a43b1290a0b121884c3d32a1900c7e881ba6874530128f288356d0ea68241244922ade1950c48234120dbc4b2a18904821819b8765430128e02838214092110c0c04a409106205401a007e0cb) a1cZ)
 (a1cU 0xc80caace7068d0ef08d0ea662a482442150f2ca68402d3a206de1a550c085a7220dd3c329a0903f9281b98674352107dc49134ed0a86420b58906a25d914c481f70c85bd4329a0902d618197a685432107f22838414052110a0c20a089106401c007e10a) a1cZ)
 (a1cU 0x1d5c1890194d84dd5d861d08508d4c85021e6994d04818dc40d4bc329a100b19601b786953402162c882f350ca68402c50c061ea590d4481868a4345bcaa1809308141687b95432015361838214112090c0a4091054048432007e0ea) (a1cN a1cZ
 (a1cU 0x763376207430476547654415251263109876a5432108ee4a1841405211120c02a208885402c019007e02b) a1cZ))
 (a1cU 0x1da1141a115d8c09961214de61d884cc85042e619d4d04810be015cc33a9a081217c01798a6534120491104f314ca68204922206ea19d50c480fd3015d433aa18811fa6017b96853412030e484f72d0a6820461c9066ae194d0841298c453dc32a18901e5182a7b865431023ca3034f6d2a8642063050a9eda550c804c60a0bb55caa18901430c276ab95431022861834112090c0a2094089064052007e1e9) (a1cN (a1cN a1cZ
 (a1cU 0x2c0c60cac8aeae2d08e6a68482442618114091210c0c40a2090260449034007e00b) a1cZ)
 (a1cU 0x3b1823b2b0213abc132a41bb12a098899043cd32a0091c09881a78b65423108109096d0f2a80426ea1142e25d94c0905dea213d5c329a0093b53087ab865423016da609172eca68042b8c9226a1d94c84118f120cb5bc29a100bdd14897a68542130620285811421241088c40a025043201c007e14a) (a1cN a1cZ
 (a1cU 0xec80ae8f06c0e6aca8ac46a422c842618034412090a0c04a408905203101c007e00b) a1cZ)))
 (a1cU 0x32ba2c3433a982b229233cbc191218899084c533a9a108194848a98765431022e1083714eca8426075d40aa25d950c480ea280d44bb2a18901d0448b8967541230398885512cea80264721105ee2594c5080ed1424d43b2a11881d92818b96753142029c489370cea6428058c90a6e19d50408c91120c3d4b298a101bc18489a7654231036830350f2c8a26406803421e69950c480d8064544bb298a1019c0c4978a654023132c183809441221104c209406102c007e249) (a1cN (a1cN (a1cN (a1cN a1cZ
 (a1cU 0x20677540651765842616345243132098a6754301292e2918054212091110c0c10a408a060254032007e02c) a1cZ)
 (a1cU 0xec0ca0c6aeeb04aec929046648282426150f2ca6842113a206de61950c48225a285bc4b2a18813ba441ab97654321080c60352f0ca68240be89069e61950c4817d8a0cbc5329a10844a0c8a789654321075e1838054112210c0c40a1090852034007e10a) a1cZ)
 (a1cU 0xca0e602c8e6c90e90acc7088624a244a1512cea86042ec6406e619d4d0841d9220d5c3b29a100b6d281ba7685340215ea483516ec8a6240eb0642a2dd94d0409d38c0dcbc329a0903400c8b96875430125961838114411090a0c20a049406102c007e10a) (a1cN a1cZ
 (a1cU 0x606562584645307548437412353217109a7685340218ea4918114032051410a0c209088c064031007e02b) a1cZ))
 (a1cU 0x6e04aecc906e0ca86b2d130e8a8a4262241530eca86240a2e20aa61d950c40945c40cdc3b29a1081d76029b8765342013aec03730cea8624069d10ae619d50c408d3a20cdc33aa18902082429b867543102410483314eca862409f860a629d950c4093f0c0c4d33aa190827b15098b76543120308285316eca862046105066a1d94d08413b8644d43b29a10817c0c29a8765342012f81838114212090c0a4092061054007e209) (a1cN (a1cN a1cZ
 (a1cU 0x74662750672073675365453211434120b98674352108ae611803441221110c20a408905042881c007e02b) a1cZ)
 (a1cU 0x1a061d819581d0c9461d24dd4914cc50842a619d4d00861342454c3b2a10983d6842b9876543102856891730eca642090a91066e1d9504c0a149424c53b2a1180c27184a8976541230820305512eca82406ff8606ea1d9504c09ae8a25d43b2a0118ac5142ab86753210455c283350eca864030743226a1d9500c4a0d8624d43b2a00994180c29a876540213832183809403241120c04a209406104c007e1ea) (a1cN a1cZ
 (a1cU 0x67227503606572458593415434362110b98764351028fa891809441211120c20a029406045102c007e02b) a1cZ)))))

set_option maxRecDepth 100000 in
private def a1cTRRRR : E19B.Tree :=
  a1cN a1cTRRRRL (a1cU 0xb0c420ead084eca0cae68cb0e90e68266424134cf0a46820226812a5da140d0843c500d43b4a89a10098844a87695034211290836ed50a6842025d222dda614d00844b240db3c4aa1890095450b768a534012128883370cea862401ccc426a19d48c500409814d433a9a009070301987b65124300ca50930f4ca2468018ca0a25add410c482f140dbc4b292188093188b68a75312401243054d16ea80246244606da1e95048c0480a85b43d29892008f142b687a53024111c283805241120c40a084901c007e288) a1cTRRRRR

set_option maxRecDepth 100000 in
private def a1cTRRR : E19B.Tree :=
  a1cN a1cTRRRL (a1cU 0x8065706742557864315746804876932843211320a9876541230099805530eca8240613300669e195084c0265014d3c32a108184ca01a7b8652431006ea114f70ca2684008540a9ee1944d00810a80d3b44a9a108048448a679852341007a8894ed12a4628009d10a9da2548c41013a20bd45b291a080372847a8b6514320042504f516ca28604084a05aa5e1490c401e9243d434a992080482447a86952134004e484f50d2a4260809c9061ee9950c840230c843dd328a19004218287ba65143020843030f52ca864200b8541a69e14d0840100a434d3c29a09001e14269a7853410203c282f134ca846200b834259ea14c9040100624b3d4298a1001e0c2967a853140203c1832091110c0c2094064007e3a7) a1cTRRRR

set_option maxRecDepth 100000 in
private def a1cTRR : E19B.Tree :=
  a1cN a1cTRRL (a1cU 0xa04e30ce0c92604c8af0a70ec312c692b08e682421530eca8642004f022a61d9508c4009e0254c3b2a1098013c02a9876542103027803530eca86420036222a61d9508c4006c4254c3b2a109800d882a987654210301b103530cea86420036122a619d508c4006c2254c33aa109800d842a986754210301b083712eca86420035222e25d9508c4006a425c4bb2a109800d482b897654210301a903712cea86420035122e259d508c4006a225c4b3aa109800d442b896754210301a883174eca8642004cc222e9d9508c400998245d3b2a10980133028ba76542103026603174eca86420034a222e9d9508c400694245d3b2a109800d2828ba7654210301a503174cea864200349222e99d508c400692245d33aa109800d2428ba6754210301a483356eca864200346226add9508c40068c24d5bb2a109800d1829ab7654210301a303356cea864200345226ad9d508c40068a24d5b3aa109800d1429ab6754210301a283441220c20a401c007e506) a1cTRRR

set_option maxRecDepth 100000 in
private def a1cTR : E19B.Tree :=
  a1cN a1cTRL (a1cU 0x2bc321bc1cb284328a10243b33aa1cca1a890891854c3b2a1908011c04a9876543120023805530eca862040470066299d508c40084824c533aa109801090298a675421030212032f4d0a6842003e122a259d490c4007422544b3a9209800e842a896752410301d083750eca48620041812ea1d94904c0083015d43b292081810601ba78654321001e921730eca84620039212e61d95084c0072415cc3b2a108180e481ab9765342100165115730ca48620020a12ae6194904c00414155cc3292081808281ab96853421001a491570d2a48620030912ae1a54904c00612155c34a9208180c24179b8654321001a320f172ca84620030611e2e595084c0060c13c5cb2a108180c18189b675432100162a0f36d0a84620020511e6da15084c0040a13cdb42a10818081417b69a5432100141a10d752a68420028322a61d950c8400486254c3b2a18900090c2a9876543102012183421140a108c064007e4c6) a1cTRR

set_option maxRecDepth 100000 in
private def a1cT : E19B.Tree :=
  a1cN a1cTL (a1cU 0xa0d348502208c712e906eca324130ecab26e90eca46421512eca86420007042a25d94d084000e04544bb299208001c04a8976532140003805512eca642080070062a5d950c84000d08454bb29a108001a088a976532410003409152eca6428000680a2a5d94c841000d00bb4d42a1908001890769a8534210003110ed350a64820006211da6a14c850000c413b4d42990820018817698a5432100030a0ed314a68420006121da6294c904000c223b4c52990a00018427698a532104003083516eca86420005442a2dd94d084000a84545bb299208001504a8b76532140002a05516eca64208005406e5aa150c84000a485cb5429a108001488b96a853241000290972d50a6428000520ae5aa14c841000a40dcb452a1908001450b968a53421000289172d14a64820005112e5a294c850000a215cb452990820014418ab76543210002621156eca68420004c222add94c904000982455bb2990a00013028ab7653210400260336d50a86420004a426daa14d0840009444db542992080012849b6a853214000250536d50a64208004a066da2950c840009284db4529a1080012489b68a53241000248936d14a6428000490a6da294c841000920bb5d42a190800119076ba8534210002310ed750a64820004611daea14c8500008c13b5d429908200118176b8a5432100022a0ed714a68420004521dae294c9040008a23b5c52990a000114276b8a532104002283240c401c007e784) a1cTR

set_option maxRecDepth 100000 in
private def a1cpre : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,2,205163983024656),(1281,2,204133190873616),(1537,2,204004341854736),(2305,2,171147842040336),(2561,2,171018993021456),(3073,2,167926616568336)]⟩,
   ⟨[63,193,769],[],[(3073,0,186609723187461)]⟩]

set_option maxRecDepth 100000 in
private def a1cstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1cT : a1cT.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
  have ha1cTLLLLL : a1cTLLLLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLLLR : a1cTLLLLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLLL : a1cTLLLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLLLL
    exact E19B.Tree.all_node_of ha1cTLLLLL (by decide +kernel) ha1cTLLLLR
  have ha1cTLLLRL : a1cTLLLRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLLRR : a1cTLLLRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLLR : a1cTLLLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLLLR
    exact E19B.Tree.all_node_of ha1cTLLLRL (by decide +kernel) ha1cTLLLRR
  have ha1cTLLL : a1cTLLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLLL
    exact E19B.Tree.all_node_of ha1cTLLLL (by decide +kernel) ha1cTLLLR
  have ha1cTLLRLL : a1cTLLRLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLRLR : a1cTLLRLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLRL : a1cTLLRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLLRL
    exact E19B.Tree.all_node_of ha1cTLLRLL (by decide +kernel) ha1cTLLRLR
  have ha1cTLLRRL : a1cTLLRRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLRRR : a1cTLLRRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLLRR : a1cTLLRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLLRR
    exact E19B.Tree.all_node_of ha1cTLLRRL (by decide +kernel) ha1cTLLRRR
  have ha1cTLLR : a1cTLLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLLR
    exact E19B.Tree.all_node_of ha1cTLLRL (by decide +kernel) ha1cTLLRR
  have ha1cTLL : a1cTLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLL
    exact E19B.Tree.all_node_of ha1cTLLL (by decide +kernel) ha1cTLLR
  have ha1cTLRLLL : a1cTLRLLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRLLR : a1cTLRLLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRLL : a1cTLRLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLRLL
    exact E19B.Tree.all_node_of ha1cTLRLLL (by decide +kernel) ha1cTLRLLR
  have ha1cTLRLRL : a1cTLRLRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRLRR : a1cTLRLRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRLR : a1cTLRLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLRLR
    exact E19B.Tree.all_node_of ha1cTLRLRL (by decide +kernel) ha1cTLRLRR
  have ha1cTLRL : a1cTLRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLRL
    exact E19B.Tree.all_node_of ha1cTLRLL (by decide +kernel) ha1cTLRLR
  have ha1cTLRRLL : a1cTLRRLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRRLR : a1cTLRRLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRRL : a1cTLRRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLRRL
    exact E19B.Tree.all_node_of ha1cTLRRLL (by decide +kernel) ha1cTLRRLR
  have ha1cTLRRRL : a1cTLRRRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRRRR : a1cTLRRRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTLRRR : a1cTLRRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLRRR
    exact E19B.Tree.all_node_of ha1cTLRRRL (by decide +kernel) ha1cTLRRRR
  have ha1cTLRR : a1cTLRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLRR
    exact E19B.Tree.all_node_of ha1cTLRRL (by decide +kernel) ha1cTLRRR
  have ha1cTLR : a1cTLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTLR
    exact E19B.Tree.all_node_of ha1cTLRL (by decide +kernel) ha1cTLRR
  have ha1cTL : a1cTL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTL
    exact E19B.Tree.all_node_of ha1cTLL (by decide +kernel) ha1cTLR
  have ha1cTRLLLL : a1cTRLLLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLLLR : a1cTRLLLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLLL : a1cTRLLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRLLL
    exact E19B.Tree.all_node_of ha1cTRLLLL (by decide +kernel) ha1cTRLLLR
  have ha1cTRLLRL : a1cTRLLRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLLRR : a1cTRLLRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLLR : a1cTRLLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRLLR
    exact E19B.Tree.all_node_of ha1cTRLLRL (by decide +kernel) ha1cTRLLRR
  have ha1cTRLL : a1cTRLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRLL
    exact E19B.Tree.all_node_of ha1cTRLLL (by decide +kernel) ha1cTRLLR
  have ha1cTRLRLL : a1cTRLRLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLRLR : a1cTRLRLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLRL : a1cTRLRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRLRL
    exact E19B.Tree.all_node_of ha1cTRLRLL (by decide +kernel) ha1cTRLRLR
  have ha1cTRLRRL : a1cTRLRRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLRRR : a1cTRLRRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRLRR : a1cTRLRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRLRR
    exact E19B.Tree.all_node_of ha1cTRLRRL (by decide +kernel) ha1cTRLRRR
  have ha1cTRLR : a1cTRLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRLR
    exact E19B.Tree.all_node_of ha1cTRLRL (by decide +kernel) ha1cTRLRR
  have ha1cTRL : a1cTRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRL
    exact E19B.Tree.all_node_of ha1cTRLL (by decide +kernel) ha1cTRLR
  have ha1cTRRLLL : a1cTRRLLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRLLR : a1cTRRLLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRLL : a1cTRRLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRRLL
    exact E19B.Tree.all_node_of ha1cTRRLLL (by decide +kernel) ha1cTRRLLR
  have ha1cTRRLRL : a1cTRRLRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRLRR : a1cTRRLRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRLR : a1cTRRLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRRLR
    exact E19B.Tree.all_node_of ha1cTRRLRL (by decide +kernel) ha1cTRRLRR
  have ha1cTRRL : a1cTRRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRRL
    exact E19B.Tree.all_node_of ha1cTRRLL (by decide +kernel) ha1cTRRLR
  have ha1cTRRRLL : a1cTRRRLL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRRLR : a1cTRRRLR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRRL : a1cTRRRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRRRL
    exact E19B.Tree.all_node_of ha1cTRRRLL (by decide +kernel) ha1cTRRRLR
  have ha1cTRRRRL : a1cTRRRRL.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRRRR : a1cTRRRRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by decide +kernel
  have ha1cTRRRR : a1cTRRRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRRRR
    exact E19B.Tree.all_node_of ha1cTRRRRL (by decide +kernel) ha1cTRRRRR
  have ha1cTRRR : a1cTRRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRRR
    exact E19B.Tree.all_node_of ha1cTRRRL (by decide +kernel) ha1cTRRRR
  have ha1cTRR : a1cTRR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTRR
    exact E19B.Tree.all_node_of ha1cTRRL (by decide +kernel) ha1cTRRR
  have ha1cTR : a1cTR.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cTR
    exact E19B.Tree.all_node_of ha1cTRL (by decide +kernel) ha1cTRR
  have ha1cT : a1cT.all (E19C.rowD 12 6 3 4096 0 3 2 a1cT) = true := by
    unfold a1cT
    exact E19B.Tree.all_node_of ha1cTL (by decide +kernel) ha1cTR
  exact ha1cT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1cpre : a1cpre.all (E19C.preQ 12 3 3 [0,11,11] a1cpre a1cT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1cstart : E19C.startP 12 6 a1cpre a1cstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro L b hb hcard hle hsize hlin _hcov hA hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 4096 0 3 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun _ _ S _ => E19C.card_le_big (by norm_num) S)
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (ht))
  obtain ⟨x0, bx0, hx0⟩ := hA
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, ne_l1_l2, ne_l1_l3, ne_l2_l3⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (L.filter fun a => x0 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx0
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx0
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx0
  have wsnd : [b, l1, l2, l3].Nodup := by
    simp [List.nodup_cons, ne_l1_l2, ne_l1_l3, ne_l2_l3, bl1, bl2, bl3, Ne.symm ne_l1_l2, Ne.symm ne_l1_l3, Ne.symm ne_l2_l3, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3]
  refine E19C.solveW (by norm_num) (by norm_num) chk_a1cpre chk_a1cstart chk_a1cT L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2, l3] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 1, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
    | 2, _ =>
      show l3.card = 3 ∧ l3 ∩ b = l1 ∩ b
      rw [il1, il3]; exact ⟨cl3, rfl⟩
