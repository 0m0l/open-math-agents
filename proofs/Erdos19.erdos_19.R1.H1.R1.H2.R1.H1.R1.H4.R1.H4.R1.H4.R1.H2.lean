import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, s = 2, exactly one 3-point line missing `b`, t = 2, has a proper colouring of its intersecting lines with 12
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
Here: bounds s ≤ 2, f ≤ 1, t ≤ 2; witness lines (phase rows): the 4-point line, two 3-point lines through each of two points of `b`, one missing `b`. Each catalog row is checked by the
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

private abbrev c4bN := E19B.Tree.node

private abbrev c4bZ := E19B.Tree.leaf

private abbrev c4bU := E19B.unpack 12 10

set_option maxRecDepth 100000 in
private def c4bTLLLLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x28ec8e4cae42a8e70a6c8a6c4268401350ec86a42181c424d43b1a28905c29098114212030c0c82a0461050438007e04a) c4bZ)
 (c4bU 0x2b832a0231bab8b38b240b1b8a19191285cc3b22990837088534f0ca82640dd1414d433aa09903b4485c032091410a0a2091064038007e069) (c4bN c4bZ
 (c4bU 0x6ca6ec828aca8e8e6c8ac24264401821441203109090c82a4090462038007e00b) c4bZ))
 (c4bU 0x870ec2c70e8cac42ea270c4a8e4a286401530ec8a6420c6d0854c3b21a90831b411530ec864a20c6d0254bc32299082cf12152f0c86a420b3c4454bc32192882cf109530ec8a642055c2854c3b21a908157091530ec864a2055c2254c3b2990a02aa921530eca46280aaa4454c3b2909a02aa909841202c82a0464050438007e188) (c4bN (c4bN c4bZ
 (c4bU 0x8aeacc48a2cc8a4c484268626a01a21541082c029108886084a038007e00a) c4bZ)
 (c4bU 0x8acec40ac886d10e2acb06e6422a864152f0c64a8216dc4254bc321a8905b5103530ec684a20e9c2254c3b2a190859a609841421210c82a0491050438007e089) c4bZ))
 (c4bU 0x22933c23283a9b39a2c38a42128989193054c3b21a908267811530ec864a2099e024d43b22990812b411350ec8a46204ad0254bc32a189026b11152f0ca826409ac4254bc32a1098269103530eca826407c98454c3b2a18901f26092410a0c82a0494052038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x9b32a3b2120bbb2a299313aa0999004d3c32992086391038114212090c0c8290864050438007e02a) c4bZ)
 (c4bU 0x3aaa3b31ba2aba1b18bb2a198a10910054bc30a92184fb405530eca6842129a4154bc329a10845a6058092111210c0c82a2050838007e069) c4bZ)
 (c4bU 0xa82e0ca88c626e502cec4b04c626a481530ec6a842110d0454c3b1a920844340952f0c86a4211044454bc3219288441109530eca846210f28454c3b2a190843ca098212030c0c8290460454038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x8ec4cac8ae8a62ce4ca662a2486401811221140c82a4090860850438007e00a) c4bZ)
 (c4bU 0xae0e4608ceae46aceeca82846c86421c03205111088a209406404a038007e00a) c4bZ)))
 (c4bU 0xca409060a68cea6cee8ad06e842864c42152ed0a864205042254bb42a1890141085730ec8a642067a825cc3b22989019ea0572f0ca86420649425cbc32a189019250556d0e8a46204f12255b43a2909813c485c032411209108c062038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x2a33a31ab319238b2a139098a9a10054c3b2298906231038112210c0c82a0890460454038007e02a) c4bZ)
 (c4bU 0x2c0cea84cace4230a6eac6e68a426481350ec4a862148c424d43b12a098523105530eca8624139a8254c3b2a19084e6a05530eca6824126a4254c3b29a10849a9058114412030a0c8262051038007e0c9) (c4bN c4bZ
 (c4bU 0xc48cca88caae24c8aa28624664018112411030a0c82a0890461052038007e00b) c4bZ))
 (c4bU 0xa9c3b2b322bb22b8b22ba1a1091990054c3b2a19083cd411530ec68a420f2c8454c3b2298903c920352f0c68a420f1c4454bc32298903c51038410a0c82a0892064050438007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xcc6eacea8e826e86a8ac686a2424401821441211109084c82a4052038007e00a) c4bZ)
 (c4bU 0x23ab032c3a193b2a139c432389a91218854c3b2a19083aa60552d0e8a4620f014154b3c2a11883c0485c032111210c0a089408a038007e069) c4bZ))
 (c4bU 0x11b3c4a102b9b2939b28c1c3b2aa08992054bc32a19082d710952f0ca86240b5c4154bc32a19082d5103530eca8462071c2254c3b2a10981c7085350eca86240afa824d43b2a19082bea05530ec8a6240af98254c3b2299082be605841421210c8292054038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa06cece88ca2ca8acca868242644601221141090c82a4090860452038007e00a) c4bZ)
 (c4bU 0xc46e068ccae8c682ed0e468a822446a134f0c8a462161c424d3c3229890583103530eca84620f8c2254c3b229890576a09821441210c8294060452038007e089) c4bZ)
 (c4bU 0xa0d048e8ceac6a6cea284c8a262468401530ec8a2640e0e024d43b22899043b40934f0c6a48212ac424d3c32298904a91032410a0c82a2091061050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xacca8e462cc4a8c6a6824248a6018112031410a0c82a0490864050438007e00b) c4bZ)
 (c4bU 0xe0c2aea8b02c8628e8e6c8642644ca1530ec8a64217bc80d4bc32a19085e9103821441090c82a0494060852038007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLLLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x9b3ab2b20933b2a399292a0a1990054bc32298906171038112210c0c82a0890464052038007e02a) c4bZ)
 (c4bU 0xa4cecace86ac8af02864ace82626440136cf024086b43d424db439180a2d11505350ec486a211ed0254bc32992084b310952f0ca8642126440d4c3b2298903ca5098112210c0c82a0494061038007e0c9) (c4bN c4bZ
 (c4bU 0x88a0ca8aec2ec6e6acc62a42644818114092211030c0c82a4092060438007e00b) c4bZ))
 (c4bU 0x13b0ba9b343992b2a1a393b2909a1a908804dc3b22990834a509370ec8a6240d29414dc3b22988134a503c81241120a2094061038007e068) (c4bN (c4bN c4bZ
 (c4bU 0xcec906c8aae288acec46a62824460134f0c4a86219250254c3b2a1908642a098112031410a0c8290461052038007e04a) c4bZ)
 (c4bU 0x30ac3a4a3ab190bbb2a1bb21118a9a10054c3b229098591205530ec8a642159c80d4bc32a109857710552f0ca8642154440d4bc32290983bf085841420c82a2090864051038007e0a9) c4bZ))
 (c4bU 0xce8c62e0ac4ca2ee6c430e4a4268a68134f0ca8264086a284d3c322909821888934f0c8a46208622154c3b22899021a4c1530eca842608612254c3b2a1188218485a41521082c0291061038007e0c8) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xcce8406cac8ef08428ce6a8264264a1530ec8a64217ea414d43b2a19085fa505841421209103090c82a2064038007e04a) c4bZ)
 (c4bU 0xa8ce8c86caec68ec250ae484262a640156d0e26084b435424db439081a2d07505350ec64a820e6d0254bc321928853310952f0ca864214ac40d4c3b1a2890420509841221090c82a0492061038007e0c9) c4bZ)
 (c4bU 0x2c3932aa31c3b0ab89340ab189a1219005cc3b2289903ce88534f0c8a6420e59414d433a291883ae485c032091110a0a2094064038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x6cec0ca8caee2c4ec46a842a246681811409241120c82a0494062038007e00a) c4bZ)
 (c4bU 0x2ceae8ae4ca264cec8a668424a6801530ec6824a177d0154bc32189285e11058212030c0c82a0891061050838007e04a) c4bZ)))
 (c4bU 0x382a339b282b21b391a09b442139098a12854c3b1a9208225409530ec6a42808950154c3b299208223109530eca6428088c4154c3b2a1908221103530eca862407824254c3b2a19081e0905530ec6a82404c18254c3b1aa1081306058412110a0c82a2051038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xce20a8cca2ec6e2b0ca6e68a4246481350ec68a4218b44254c3b2298905e69098114212030c0c82a2060451038007e04a) c4bZ)
 (c4bU 0x392b2a3032a1b3a30a39bb109a09912854bc31928a053380534f0c86a240e3d0154c3b2a19084c25052411110a0c82a0894062038007e069) c4bZ)
 (c4bU 0x4322829b832a38b0a338bb1a091a119284d433aa091835d085750ec8a4260d3a214dc3b229890372505c03209140a4092062049038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcac606e864ecea2e64ac84262a4c81530eca842617ec2154c3b2a189065a505821441211102c82a4090862038007e04a) c4bZ)
 (c4bU 0x2a3b32ba92938bb1b2299890a11a0054bc32298905bf1038112210c0c82a0490860852038007e02a) c4bZ))
 (c4bU 0xec1082aca0ca824d10e26868ce4642846a1350ec6a2840c74824d43b1a892031d205350ec8a2640c6c80cd3c32289902c910934f0c8a2460b24414d3c32289902b1103530eca8462056c2254c3b2a109815b08534f0ca86420c61424d3c32a1890318505821440c82a4091061038007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xccae46c8ec8b0e2a8ea488a24626401821409205141090c82a4062038007e00a) c4bZ)
 (c4bU 0xca690eac8aca4ce2a86e84c422866401530eca6842166d0454bc31aa09057f11152f0c8a642156440d4c3b1a2908359091841220c82a0492060850438007e089) c4bZ)
 (c4bU 0x302a3b9aa939b40ab391b2a198909220054bc31928a04d780534f0ca86240ddd014d43b2298904be505241121090c82a0894062038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xc2c6eae2824ce8cae86a424ac861821441203090c82a0890460450838007e00b) c4bZ)
 (c4bU 0x398231ab1ba330a39ba32a090911a84d3c311aa085fd1038114212090c0c8290860451038007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLLL : E19B.Tree :=
  c4bN c4bTLLLLL (c4bU 0x39c123b291aca43b0a3b328bb4909c0aa190054bc32a19080f309152f0ca846203cc2254bc32a10980f3085730eca864203ca245cc3b2a11880f2889730eca842603ca215cc3b2a1908062611730eca84620189825cc3b2a109806260552f0ca864201894454bc32a118806250952f0ca842601894154c3b2a190805c491530eca846201712254c3b2a109805c485c03221140a4092038007e1e7) c4bTLLLLR

set_option maxRecDepth 100000 in
private def c4bTLLLRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x420e86caec26a2ce4ecac8a624468134f0c86a4218444254c3b29a10860aa098114212030c0c8294060451038007e04a) c4bZ)
 (c4bU 0x82cecacea86c6230a4ea48c4a628640156cf042a60941d4455b3c109a82507509350ec86a42112d044d43b21928844b40952f0c86a4214144454bc3219288505109530ec8a4620e014454c3b2299083805098412030a0c82a2090460438007e109) (c4bN c4bZ
 (c4bU 0x24ec8ae2a6eca864caa6c824684018414112030a0c82a2090864050438007e00b) c4bZ))
 (c4bU 0xa6ec86f0cab090e4a2acece84642826401350ec68a420cad024d43b1a289032b405530ec864a206c42254c3b2190a81b1085530eca86240af28254c3b2a19082bca05530eca86240baa4254c3b2a19082ea905811221140c8261052038007e108) (c4bN (c4bN c4bZ
 (c4bU 0x8ac6c8ca64cca828ca426a826401921641082c02a0488850449038007e00a) c4bZ)
 (c4bU 0x6eca6cecea8c82e86508ce4a84a224601530eca846213742254c3b2a10984dd085530eca8642169a4254c3b2a18905a6905350ec8a64216e1424d43b2298905b8505821411203140c82a4062038007e0c9) c4bZ))
 (c4bU 0xcac0a86e0e86ac2e6d082f0c286286444a152f0ca846205e24254bc32a1098178905530eca846205b22254c3b2a109816c885350ec8a46205e1824d43b22909817860534f0c8a46205b1224d3c322909816c485c03221141090a4052038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x26eccae8ac28e8acac6e8a42466401350eca6842171d0454bc321a89063f1118212030c0c82a0890464052038007e04a) c4bZ)
 (c4bU 0xc2ac4e0ca8ec24306ceb0e686a42648134f0c48a62150c424d3c3122898543105350eca682411f2424d43b29a10847c905530ec8a62411918254c3b2299084646058114412030a0c82a2051038007e0c9) c4bZ)
 (c4bU 0x3830aabb23ac0b21b8a433a1a190991284d43b11a8a0461205350ec68a24117c80cd3c322989045110534f0c68a24113c40d4bc32a18903bc505821441090c82a0894062038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x4eca06e8ec8e82cc648e8a262644a1821441211108c82a0494062038007e00a) c4bZ)
 (c4bU 0xe68ecaac84ace82c4ec642a8266401809241121090c8291062050438007e00a) c4bZ)))
 (c4bU 0xae4c08cac0ea6908eaca4f08e6c2684642152ed0a864204a42254bb42a189012908572ed0a846205f2225cbb42a109817c885370eca864204b1824dc3b2a189012c60536f0ca84620649424dbc32a1098192505c03241120a209104c038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x2e0e8aca2e4ca2ecaec6c8a426648134f0c68a4218ac424d43b21a9085e6a098114212030c0c8292061050438007e04a) c4bZ)
 (c4bU 0xc0ea850e8aec66acea2cca8424628640152f0c682a414260254bc31a0928509805350ec8a2641105024d43b22891844140534f0ca864212a1424d3c32a18904a85052211030c0c82a4091061038007e0c9) (c4bN c4bZ
 (c4bU 0xce8cca86f0e26a4e8682a2a446c1811441221102c82a4090860452038007e00b) c4bZ))
 (c4bU 0xe08ac08caa4cec48c62e8e6c6242468a1530ec648a20fdd0254bc32a11883f510952f0ca86420fcc40d4c3b2a19083f0a098112210c0c8290460451038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x2d0eac6ac4c2ca8eea6488462a4860152f0ca846219544254c3b2992085e7089821441202c82a4090461052038007e04a) c4bZ)
 (c4bU 0xae0ac80a8eacee8caeca82846644621c03221141090a4088860452038007e00a) c4bZ))
 (c4bU 0x38321c2832a21b1b1430aba9c391089a9204d43b21a9082ff411350ec864a20bfd0254c3b1a2908309111530ec684a20c244254bc3229908307103530ec68a4204d42454c3b1a1288135089530eca82640c128454c3b2a1890304a09841220c8290460452038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x80ca4ecaca8ec8c82a48e2e6246640152f0ca82461726014d3c32a09186174052411030a0c82a2094061050838007e04a) c4bZ)
 (c4bU 0x68ceb0e68aec68ec42e8c4a42a28460134f0c6a824164d044d3c31a8a1059340952f0c86a420fcc2454bc32192883f3089530eca8264158a8454c3b2a1890562a09821241102c8290460452038007e0c9) c4bZ)
 (c4bU 0x100a8c6e6ca68eca6e268c68a242844c01530ec8a6420d66044d43b22989035f411350eca86241284444d43b2a091848d1032410a0c82a0494060850438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xccace8ae28a68e8ec686a24264401821409203141090c82a4090462038007e00b) c4bZ)
 (c4bU 0xaec8a8f06cc2ace28e26c286464a401c03241121088a109048c062038007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLLRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xacace8ac8ac86c2e8ac66284246401809241121090c82a2061050438007e00a) c4bZ)
 (c4bU 0xc6ea8cce86a64a90a2e86e4428a2640152f0c6a84214650254bc31aa090519405530eca862413928254c3b2a19084e4a0552f0c68a240e418254bc31a29083906058412111030a0c8292051038007e0c9) (c4bN c4bZ
 (c4bU 0xcc8ac8eae2c86e8c6aa6824264401811421203141088c82a4092060438007e00b) c4bZ))
 (c4bU 0x193b3a2832a432a293aa39c0a31199084d43b228918355085750eca82460d52214dc3b228990398505c03241120a2094060849038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x6c8ca6ce8e68cca2a906a28424640152f0c4a86218750254bc322989060c6098112411030a0c82a0492051038007e04a) c4bZ)
 (c4bU 0xce6b0aec8caa8c902e46a84c482264601350ec68a4215c4424d43b1a289054b103530ec864a20dec224d43b2a18905a0909841421210c82a2060451038007e089) c4bZ))
 (c4bU 0x382a332c12c321bb28a493c3a329890a11855b4389021aa9d50956d0e24068aa754154c3b192288299409530ec6482a0a650154bc32a118826310952f0ca8426098c4154bc3229908253103530eca862409da4254c3b2a1908276905530eca862405a14254c3b2a19081685058112210c0c82a4061038007e168) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x4c8e6ce8aca8eea2a8c4a28624640152f0c4a86218ed0254bc32a18905f46098112411030a0c82a2090451038007e04a) c4bZ)
 (c4bU 0xa4cecaace68e82ca8c8c6e486224640152f0ca8624152d0454bc32a099054b409530ec86a42124c2454c3b219288493089530eca846215518454c3b2a1908554609821203140c82a4090452038007e0c9) c4bZ)
 (c4bU 0xec4a6d0eca8e8ac8ec28a70826426401350ec68a421225024d43b1a2890489405530eca86240f5a8254c3b2a19083d6a05530eca8624114a4254c3b2a19084529058112211030c0c8261052038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x4ece0ca8eacec26ae64c862a264481811441209120c82a0494062038007e00a) c4bZ)
 (c4bU 0xae0ca80c6a2cee2c82e6c28646448a1c03211141088a209046404a038007e00a) c4bZ)))
 (c4bU 0xca2ea8f0c6ca8c2e50e62ac48a48626401530ec68a42091d0454c3b1a1288247409530ec6842a091d0154c3b21a908241111530ec864a209044254c3b2190a8241105530eca8264081a8454c3b2a1890206a09530eca8642081a8154c3b2a0990238911530eca862408e24254c3b2a19082389058212030c0c8262054038007e188) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x9bb123ab3a0abb2a129a2a130999004d3c329a108633103841421209090c8291064050438007e02a) c4bZ)
 (c4bU 0x2b13b2a343a1baa3a0aa91b09a09910054bc31920a84ef805350ec68a2410bd0154bc32a19084a45052111210c0c82a4090862038007e069) c4bZ)
 (c4bU 0x32b11bb2a4398b1ba89389a40a192a1005cc33a2989041a88534f0c8a4620dc9414d433a2918835c485c03211121088a2094064038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcea6cac8e6ca42ce6a484282864a01811221140c82a0890464050838007e00a) c4bZ)
 (c4bU 0xc2eb0ca4ce42aec86c8a68642648a01350eca6842171c80cd3c31aa0905cd1038214110c0c82a0890464052038007e04a) c4bZ))
 (c4bU 0x2b931bb282a341a2a428b9a3942188913054c3b1aa10833b109530ec6a8240cec4154c3b1aa108339103530eca64820a042254c3b2990a0281085350ec68a240b12424d43b1a29082c4905530ec8a6240c998254c3b229908326605811421240c82a2051038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xeacaae68c28ecca86ac88624246401841209121090c82a0491050838007e00a) c4bZ)
 (c4bU 0xac4e70acc8ac8ae2c84e68a822466401530ec86a4216850454c3b1a290857b11152f0c8a624155440d4c3b1a29083b7091841220c82a0892064050438007e089) c4bZ)
 (c4bU 0x2302ba02b1a38b2c389b430b89299912054bc3229890370905350ec8a6420da9814d33c22918841c485c03211121088a408a054038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xc2c6aece282ceec86a86428446a1841421203090c82a0492060854038007e00b) c4bZ)
 (c4bU 0xce26aeccae2c48a2ec48a84a624860134f0c86a42180c424d43b1a28905bca098114212030c0c8290460451038007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLLR : E19B.Tree :=
  c4bN c4bTLLLRL (c4bU 0x42aca8e6e50c6a82c6310ec88e2c6408642a1730eca86420479845cc3b2a118811e609730eca84260479815cc3b2a108191e60352f0ca864204794454bc32a118811e50952f0ca842604794154bc32a108191e503c81221140a4092038007e107) c4bTLLLRR

set_option maxRecDepth 100000 in
private def c4bTLLL : E19B.Tree :=
  c4bN c4bTLLLL (c4bU 0x32902bc31832b9a1bab2a33c4a1398a1910854c3b2a190808f091530eca8462023c2254c3b2a109808f08572f0ca864202aa445cbc32a11880aa90972f0ca842602aa4154bc322990803689152f0c8a46200da2254bc3229098036885370ec8a64202a9844dc3b2291880aa609370ec8a42602a9814d43b2a1908036491350eca846200d9224d43b2a1098036485c03221140a4052038007e1e7) c4bTLLLR

set_option maxRecDepth 100000 in
private def c4bTLLRLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc42e8cca8ea2a82eec84a862466401530ec8a624183d0454c3b29a09060d1118212030c0c82a4090462050838007e04a) c4bZ)
 (c4bU 0xe28a08ca86ce4306c2aca4e4c626a481530ec68a4214050454c3b1a1288501409530ec86a4212b44454c3b2192884ad109530eca826413824454c3b2a18904e09098212030c0c82a0462054038007e0c9) (c4bN c4bZ
 (c4bU 0xcea8cae62c4acec64a46a282864018114412031090a0c82a4090460438007e00b) c4bZ))
 (c4bU 0xe0a8c0cea0ac86c42ee6c86e8c4462284a1530ec6a8420cdd0254c3b1aa090337405530eca648207ec2254c3b2990a01fb085530ec8a6240c4a4254c3b22990831290552f0c68a240b618254bc31a29082d8605841211120c82a2051038007e108) (c4bN (c4bN c4bZ
 (c4bU 0xa6cac4c82cac8a4c644288626a01a21541082c089028846044a038007e00a) c4bZ)
 (c4bU 0xc6aeaec86acae2c46e6e84a482264801350eca682416d5044d43b298a105b5409530eca68420e8c2454c3b2992083a3089530eca846215224454c3b2a1908548909821203140c82a0464050438007e0c9) c4bZ))
 (c4bU 0xe68cce84a08ca6ecae62506ace2a42648152f0c648a208c60254bc31920a823180534f0c468a209cd024d3c311a0a8273405530eca864209ba4254c3b2a189026e905350ec8a64209a9424d43b22989026a5052111210c0c82a4062038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xaceaec906ec48a826e4ac842c6264018054092111210c0c82a2094038007e00a) c4bZ)
 (c4bU 0x2caec810a62ce4ec630ce4a48a62648134f0c84a621504424d3c3212898541105350ec68a2411b2424d43b1a290846c905530ec8a62411d18254c3b229908474605821441203090c82a4051038007e0c9) c4bZ)
 (c4bU 0xc2aeaec4c8eea228e70a4c6648286401530ec6a842112d0454c3b1a920844b40952f0c86a4211144454bc3219288445109530eca846210e24454c3b2a19084389098212030c0c82a0464050438007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xa6ca08e6c2ee6acae64c8c42264a81821441211108c82a4090462038007e00a) c4bZ)
 (c4bU 0x2b39b2baa329238b11ba90a0a1990054c3b2299085d51038112210c0c82a0494060850438007e02a) c4bZ)))
 (c4bU 0x30b92c2a33c2a198c2bb2a29322189190054c3b1a29081dd811530ec684a20776024d43b2299081a3411350ec8a462068d0254bc32298901db11152f0c8a264076c4254bc32290981d9103530eca846207598454c3b2a19081d66092410a0c82a2094050438007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe66caeec8ea4a2ec846c428a286401809241121090c82a0461050438007e00a) c4bZ)
 (c4bU 0x2c0cae68caec4230a6ecae448a626481350ec4a8621494424d43b12a098525105530eca862414028254c3b2a1908500a05530eca682413ca4254c3b29a1084f2905821441203090c8262051038007e0c9) (c4bN c4bZ
 (c4bU 0xcc8aec8c2ac86e8e6aa68242644018114212031090c0c82a4092060438007e00b) c4bZ))
 (c4bU 0xc70e06cac8aecaae2706aec824246481530eca46820f9d0254c3b2992083e1109530eca86420f5c40d4c3b2a18903b89098112210c0c82a0461052038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x270ecaf0a4e2ac8eeca8448a2866401350eca8426194c4154c3b2a10985bd085821441202c82a1094060851038007e04a) c4bZ)
 (c4bU 0x1b23ab1ab23192a30bb2a10a28990054c3b2a19084ed083921640c04a1088850849038007e029) c4bZ))
 (c4bU 0xa06ec50c8ee8ca630aa6c8ce84a8226440152f0c6a2840bde0254bc31a89202f780534f0c8a2640b6d024d3c32289182db405530eca8462072c2254c3b2a10981cb085530ec8a4620be14254c3b2290982f8505221140c82a4092061038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe8c4c0a6c8e26a8f084eaa4262864c18212091110c0c82a1090850438007e00a) c4bZ)
 (c4bU 0x313ab2ba1b2a8b22a312b9a21889190054bc312a188571409530ec864a2129c2254bc32a189057a609811241120c82a2090451038007e069) c4bZ)
 (c4bU 0xc608c4cae6f0684e82c8c6ea824264a152f0ca864212ec4154bc32a19084b9103350eca86420f8a8154c3b2299083e2605841421209090c8292054038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x2ecaecae42ac8e8c4a48a628664018214112030c0c82a4091060850438007e00b) c4bZ)
 (c4bU 0x2bb132ab22b2238b132a209891990054bc32a19085f51038112410a0c82a2090860451038007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLRLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x26e68ecca842b0c8e64c848ca2a6401350ec68a421874424d43b1aa09060e909841421203090c82a2061050438007e04a) c4bZ)
 (c4bU 0x3b290329b23ab8b0b3cc092189a2111a854bc32a0918373085730ec8a4260dca214dc3b2a10983d2485c03209140a2091064052038007e069) (c4bN c4bZ
 (c4bU 0xccacea6a6c2e844ec8482a62864018114092211030c0c82a4090460438007e00b) c4bZ))
 (c4bU 0x2b410bab2b238a30b9a92b19a09219004d3c31a9208389409530ec6a2840e0c8254c3b22899038120352f0c6a2840e1c4254bc32289903851038410a0c82a2091061050438007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xccac90e4ae82aca6e86c48642a264018054212111090c0c82a4092038007e00a) c4bZ)
 (c4bU 0xe4aceac8cac8e682d0d08646822464a1350ec86a42163c424d43b21a890565103530ec684a211842254c3b29a090574909811441220c82a4060451038007e089) c4bZ))
 (c4bU 0x32a1c3a33a929b9329b38c3b228909a1005d34390a182a9391174d0e42680aa4e4254c3b229908189811530ec8a4620626024d43b1aa108211411350ec6a4820845024d43b22989025d111350ec8a2640974424d43b22909824f103350eca824606fa444d43b2a10981be9092410a0c82a0462050438007e168) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc6ca68ceaae8c28e68ae82a42464018092211110c0c82a1090450838007e00a) c4bZ)
 (c4bU 0xa2ec08b0c6cea24c2f0c64e486264a8134f0c8a624157c444d3c322899055f109530ec86a420f642454c3b2192883d9089530ec8a42615428454c3b228918550a09821441202c8294060452038007e0c9) c4bZ)
 (c4bU 0xcacb0e868aeae24c68e8a4c48262640134f0c8a6421215024d3c3229890485405530eca862411c28254c3b2a1908470a05530eca862410a24254c3b2a19084289058112031410a0c8264052038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xa6ca10c90e2e6caeca6484c2264a81530eca8426173c214d3c322989064a505821411203140c82a4090862038007e04a) c4bZ)
 (c4bU 0x323102a31b13ba0b3b21a9890a192854bc3211a885e31038114212090c0c82a0490850438007e02a) c4bZ)))
 (c4bU 0x8e2b0cae8c6e8ce2702c868a6c64244a0134f0c8a62407e5044d3c32289901f9409530ec68a4208ec8454c3b1a128823b209530ec8a64208e480d4bc31a290823711152f0c684a208dc4254bc3229908235103530eca846207b28454c3b2a19081eca098410a0c8290464052038007e148) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc60c4aac8f02ccae506e842a26648134f0c48a6218d50254c3b2a19085f4a098112031410a0c8292061050438007e04a) c4bZ)
 (c4bU 0x8ace8cc6e8a8e4ae62ca8e442626a401530ec846a20e550254c3b29920853b109530eca864214e440d4c3b1a2890422609841221090c82a0492051038007e089) c4bZ)
 (c4bU 0x2ce4ea6cca8ec2ac870e84a8a6246401530eca6284105d0254c3b298920417405530ec862a410444254c3b218928411105530eca8426101a4254c3b2a11884069058212030c0c82a4062051038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x2b0e88eac246eca8ce68446c2a6840152f0c8a42619744154c3b2a10985e9085821441202c82a4090862051038007e04a) c4bZ)
 (c4bU 0x22bb2bb2a312a8b3b2129098a1990054bc32298905cb1038112210c0c82a4090460852038007e02a) c4bZ))
 (c4bU 0x28233831a832a293b3c30a232b91188a1184d43b1a2908335109350ec68a240cd44154c3b1aa108333103530ec684a207f42254c3b1a10a81fd085350ec8a6240b82424d43b2299082e0905530eca86240cb98254c3b2a190832e605841421210c82a2051038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x2ccea6ca2ceae830cea886a4248461350ec6a842191c424d43b2298905c69098114412030a0c82a0462051038007e04a) c4bZ)
 (c4bU 0x131c0312b2a10bb32bc3a9b2288999204d3c32129885af409530ec684a2116c2254c3b22990857aa09811241120c8294061050438007e069) c4bZ)
 (c4bU 0xc6ca4e6ec8a90a4ec288a6c82a42640152f0c6a84213750254bc31aa0904dd405530eca862413128254c3b2a19084c4a0552f0ca86240f698254bc32a19083da6058112211030c0c8292051038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x26cae82ec2aceec6a8ca426446818114412030a0c82a4090460851038007e00b) c4bZ)
 (c4bU 0x3239a33b29ab28c3a2329a9890921004d43b11aa085f91038114212090c0c82a0461050838007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLRL : E19B.Tree :=
  c4bN c4bTLLRLL (c4bU 0x2b399432a13cc231a8b39a2b1a413a08990054c3b2a1908117811530eca8462045e0254c3b2a1098117805350eca8642040d044d43b2a1188103409350eca8426040d0154c3b2a1908105091530eca846204142254c3b2a1098105085530ec8a64203198454c3b2291880c6609530ec8a42603198154bc32a19080c651152f0ca846203194254bc32a10980c6505241120c82a2094038007e1e7) c4bTLLRLR

set_option maxRecDepth 100000 in
private def c4bTLLRRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x42c8e6cae2aea29050cea6c8248461350ec86a42184c4254c3b21a90860e9098114212030c0c82a4061050438007e04a) c4bZ)
 (c4bU 0xae60a4ca2e8c2ec84426e248866ca1350eca8624141a2854c3b2a118850c891941621082c04a0850248838007e049) (c4bN c4bZ
 (c4bU 0xc4acca882cae8c48a8a2624664018112031410a0c82a0890464052038007e00b) c4bZ))
 (c4bU 0xe68cca490cea6c2e6a4ceca6844a228601530eca84620cc50254c3b2a1098331405530eca84620d042254c3b2a109834108552f0ca68240bd98254bc329a1082f6605530ec6a8240bd94254c3b1aa1082f6505811241120c82a2094038007e108) (c4bN (c4bN c4bZ
 (c4bU 0xc0c480ca8ec248c6ee86ca6824264a18054112211090c0c82a4052038007e00a) c4bZ)
 (c4bU 0x4c8e68cead06af02a8a708ea622484c1350ec4a8621614424d43b1aa09055d103530ec864a20f9c224d43b2a189059c909821441210c82a0462051038007e089) c4bZ))
 (c4bU 0x2843a03293b421aba3140b2ba329890a11855b3c10821aa1950956cf042068a865414d43b12a18828d409350ec4a8260a350154bc32a118828b10952f0ca84260a2c4154bc3229908289103530eca8624087a8254c3b2a190821ea05530eca862406694254c3b2a190819a5058112210c0c8294061038007e168) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc60ac6c8aeac6a2d0c4e82ea246481350ec4a86219050254c3b2a189063e9098112411030a0c82a0461052038007e04a) c4bZ)
 (c4bU 0xc2ac6ece8ae2d0e2472cae484a624681530eca864214d44254c3b2a1890535105350ec68a24109a424d43b1a2908426905530eca682410594254c3b29a1084165058214112030c0c82a4062038007e0c9) c4bZ)
 (c4bU 0x64cec86eca8ca90e28a6ec4a28246401530eca846211ad0254bc32a118846910952f0c8a642119c40d4c3b2299083c69098112210c0c82a4060451038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x4c8ecaca826c8cae8ca66a22844601811221140c82a4090860452038007e00a) c4bZ)
 (c4bU 0x4cce6a0c8ac2902ce24702e684864a1c032111090c0a0492062054038007e00a) c4bZ)))
 (c4bU 0x2b093c32b429a41b8a3a0aa923218919004dc3390298a219611370ce406a28865824dc33881922a1b60552f0ca862406950454bc32a09901a5409530eca684207048454c3b2992081c1209530eca864206dc80d4bc329a10821f11152f0ca6482087c4254bc32a190821d10352f0c8a26404f98454bc322989013e6098210c0c82a4090452038007e1a8) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xbb2b243b3b09b3aa29ba21a909190054bc3121a8862f1038114212090c0c82a2090850438007e02a) c4bZ)
 (c4bU 0x3aa323902329bb2bb093b1a89909a92054bc311a8a04eb805350ec68a2410ad014d43b2299084d05052211110c0c82a4092060838007e069) (c4bN c4bZ
 (c4bU 0x4ecaeca8ac62ee8ca6682a2486401841411221102c82a0490860854038007e00b) c4bZ))
 (c4bU 0xc82e6aeccae2c4902aec48a4a6286401530eca68420ffd0454c3b2992083ff409530eca68420fcc4454c3b2992083f3109530eca84260fe24454c3b2a09183f89098212030c0c82a0462050438007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xc46eca8cac28ca8ea6848a2246640134f0c8a64219350454bc321a8905ed091821203140c82a0890464052038007e04a) c4bZ)
 (c4bU 0xe60c4a0c8aceaa6cee48c248a866421c03241121090a088c062050438007e00a) c4bZ))
 (c4bU 0xe0a8c0a4eb0c86f02c8caea8ce46422846152f0ca48620c450254bc3292098311405530ec684a207a42254c3b1a10a81e9085530ec8a6240bca8254c3b2299082f2a0552f0c8a6240c318254bc322990830c605811241120c8294051038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xeacea0a6c8c2e88cee68c86242464a18212091110c0c82a1090450838007e00a) c4bZ)
 (c4bU 0x1b02131b3aba2c2a0b9bc292a090993054c3b2a10984bb085530ec8a462161a414d43b2a1188586505841421209110c82a2064038007e069) c4bZ)
 (c4bU 0x80ce4b0aecca8ce8e28ae4a8262466401530ec8a6420d96044d43b22990841f411350eca864213444454c3b2a09904cf1032410a0c82a2094060850438007e089) (c4bN (c4bN c4bZ
 (c4bU 0x4cca8aca8c6c2a4c662a824864018112411030a0c82a2090860850438007e00b) c4bZ)
 (c4bU 0xe606cac8aacef02d0a6e82a4246481350ec48a6217e50254c3b2a18905ec9098112211030c0c82a0461052038007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLRRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x3b2b2a2b3abb18a2b3a9a218909190054bc31a290861d103821441209090c82a0491052038007e02a) c4bZ)
 (c4bU 0xac8e8eca8ecc8a702ecc86a624246401530eca648213c50254bc329920852110952f0ca8642147c40d4c3b2a18904a29098112410a0c82a0462051038007e089) (c4bN c4bZ
 (c4bU 0x24cae8cc2a426ea6c8a68c42684018114092031210c0c82a2094060438007e00b) c4bZ))
 (c4bU 0x438328a3ab2a409b0a13a39b190a311a854c3b2989203a9405530ec6a2480e848154c3b22918839f20352f0c6a4280e844154bc322990839f1038410a0c82a1090860851038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xcce8a06acacf0a2e4ce464826a264818114212051090c0c82a2064038007e00a) c4bZ)
 (c4bU 0x2b032b832a0bb1321ba39b111a08992854c3b2a19084f908552f0ca8642167a414d43b22918859e605811409221140c82a4052038007e069) c4bZ))
 (c4bU 0xca28f0aec4ae8e82c6a2e8470c64286401530ec8a6420ac50854c3b21a9082b1411530ec864a20ac50254bc32299082b712152f0c86a420adc4454bc32192882b7109530ec8a64205342854c3b21a90814d091530ec864a205342254c3b2990a02b2a21530eca46280aca8454c3b2909a02b2a09841202c8290460454038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe0a8cac8e46a2e4a886ca6242468c01241121090c82a0490860850438007e00a) c4bZ)
 (c4bU 0xa8ce8ecaae64eacea25068c426268401350ec6a82415ad044d43b1a8a1056b409530ec86a420fb42454c3b2192883ed089530eca846215a24454c3b2a1908568909821241102c82a0462050438007e0c9) c4bZ)
 (c4bU 0x24cecace86ae628ca8eae4c8a6246401350ec68a4211f5044d43b1a128847d409530eca684212644454c3b299208499109530eca84620f118454c3b2a19083c46098212030c0c82a4090452038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xe8680ca8cea42aeec46aa42624c681811409221140c82a4090460438007e00a) c4bZ)
 (c4bU 0x231ba32b23228bab3a1aa89091990054c3b2a19085eb1038112210c0c82a0892061050438007e02a) c4bZ)))
 (c4bU 0xa2ec706ac8e4ecca310a8c704a48248601530eca864205fe0854c3b29a10817f811530eca648205fe024d43b229908213421350ec86a42084d044d43b21928821340934f0ca8426093c484d3c329209824f11134f0ca4286093c4254c3b2990a0202a21530eca4628080a8454c3b2909a0202a092030c0c8290460454038007e188) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc4c8eaca862e8c8aac466a28244601809221141090c8290461052038007e00a) c4bZ)
 (c4bU 0x2133b2b39a29bb1bc0a923198a8a110055b4391820acfd509350ec486a210c50254bc31a128853110952f0c8a64214a440d4c3b2298904085098112210c0c82a4090461038007e0a9) c4bZ)
 (c4bU 0x30b9b283218b13c398a939b2128992a04d43b11a8a0431205350ec68a24109c80d4bc31a289043710534f0c68a2410cc40cd3c322989040a5058214110c0c82a4090862038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x31399332b13a38b3c1a12a08a1992854c3b2a190865d103841421210c82a0492060854038007e02a) c4bZ)
 (c4bU 0x2cac8eca842ce2c8e4a848a6266401809221141090c8292064050438007e00a) c4bZ))
 (c4bU 0x2a8e6d12a8ccae4b082ecc46ea4264860134f0c6824a0c66084d3c318a128319811350ec2864a0b0c884d43b09a1282c3211350ec8426a0aac80cd3c30a19282cb12134f0c2684a0b2c444d3c32109a82b3103350ec2864a0544284d43b09a128151091404c82a0494064050838007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc08c40ac684aeae82ea68a8264264c152f0ca846218c2414d43b2299085d0605809441221103090c82a4052038007e04a) c4bZ)
 (c4bU 0x3829b33832a1b8b1b3ab9b12a108a992054bc32129885a9409530ec684a2131c2254c3b29a0905a4609821211140c82a4091050438007e069) c4bZ)
 (c4bU 0x24aeacca86e2e8aeac848e686c246401350eca648210d50254c3b2992084ef109530eca8642139440d4c3b1aa10836c6098412110a0c82a0492051038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x2eac8ac286eca8c86e68c42a44601821441203090c82a4090460851038007e00b) c4bZ)
 (c4bU 0x2ba2ba1b29b9330a3a132b1098921804d3c31aa108607103821441209090c8290460452038007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLLRR : E19B.Tree :=
  c4bN c4bTLLRRL (c4bU 0xc6a0ca80cae8424ec8c2f0e268284646a152f0c8a64205b42254bc322989016d085730eca846205ba825cc3b2a109816ea0536f0ca86420579424dbc32a189015e50574cf08a64204c9225d33c229890132485c0322114092089064038007e108) c4bTLLRRR

set_option maxRecDepth 100000 in
private def c4bTLLR : E19B.Tree :=
  c4bN c4bTLLRL (c4bU 0x3280b94029b032a420bac3a0b23932a18911854c3b21a9080ef211530ec864a203bc8254c3b2190a80ef205530eca864203b480cd3c31a29080ef11134f0c684a203bc424d3c31a10a80ef10534f0c8a64203b440d4c3b2a190808d091530eca846202342254c3b2a109808d08552f0ca8642038a4454bc32a11880e290952f0ca8426038a414d43b2299080e2611350ec8a4620389824d43b2290980e2605821440c82a4052038007e227) c4bTLLRR

set_option maxRecDepth 100000 in
private def c4bTLL : E19B.Tree :=
  c4bN c4bTLLL (c4bU 0xc0a28f00ca50a6e8ea42d082ce8eca6428461370ce60a42827d844dc3398128a09f609370ce6042a827d8154c3b2a190809d411530eca846202750254c3b2a109809d405530eca6842026c8454c3b29920809b209530eca6428026c8154c3b2a190809920352f0ca6842025c4454bc329920809710952f0ca6428025c4154bc32a1908095103530eca8264015a4454c3b2a1890056909530eca8642015a4154bc322899003c61152f0c8a62400f18254bc322990803c6058210c0c82a4052038007e287) c4bTLLR

set_option maxRecDepth 100000 in
private def c4bTLRLLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc62eacc8a82e2a8eac868a42466401530eca8624182d0454bc321a8906091118212030c0c82a0494060852038007e04a) c4bZ)
 (c4bU 0xc2f0a68ca84ec24a8ce6ce884264a601530eca248610f60254c3b2891a043d805350eca24860e15024d43b2891a0385405530eca648212a44254c3b2990a04a91052030c0c82a1092062054038007e0c9) (c4bN c4bZ
 (c4bU 0xcca8aec6acce244c6a462a82864018114412091030a0c82a4090460438007e00b) c4bZ))
 (c4bU 0x100ec8e0ca866c8c6b024ec6cea442624a81350eca86420cc5024d43b2a1890331405530eca846204ec2254c3b2a109813b08552f0ca86240b6a8254bc32a19082daa05530ec8a6240b6a4254c3b2299082da905811241120c8262054038007e108) (c4bN (c4bN c4bZ
 (c4bU 0x32b1baa9939a1c0bbb2112098a31284d43b11a288641103811421241088c82a0461050838007e02a) c4bZ)
 (c4bU 0x4c8e0cf0cb0e86e26c8d06ea622448a134f0c6a84216ec424d3c31aa0905b9103530ec864a20f7c2254c3b2a19085a2a09821441210c8291060452038007e089) c4bZ))
 (c4bU 0x9b3b3aa2b3a189c393b2a1b391228990054c3b211a88233409530ec8462a08cd0154c3b299208273109530eca642809cc4154c3b2a1908271103530eca8624099a8254c3b2a1908266a05530ec68a2405d18254c3b1a2908174605841221090c8292051038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x398322bb29338bab3391920a8999204d3c31a290863b103841421209090c8292061050438007e02a) c4bZ)
 (c4bU 0x2a30398b2a1b93230ab0a109a2990054c3b2a19084ecc05921641082a1088850849038007e029) c4bZ)
 (c4bU 0x338ab1832a0bab0b99412c32118929a04d43b11a8a044d205350ec68a24112c80d4bc31aa09044910534f0c68a24110c40cd3c329a1083885058214110c0c82a4090860838007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x64ca06c8ae2ca6ee64ac8ac2264481530eca842617fc2154bc322989065c505821441203110c82a4090862038007e04a) c4bZ)
 (c4bU 0x2b3932b22b22b98b291b18a092190054c3b2298905d71038112210c0c82a4090460450838007e02a) c4bZ)))
 (c4bU 0x39b2929b43b2a3a2b0c31a1abc2090990054c3b291a081b3409530eca462806cd0154c3b2992081b1109530eca642806c44154c3b2a19081af103530eca8624051a8254c3b2a1908146a05530eca8624062a4254c3b2a190818a9058112210c0c8261052038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x2e0ac8c44e26a2cee6ac68c424a68134f0c46a82189c424d43b1a28905d8a09841421203090c8290460451038007e04a) c4bZ)
 (c4bU 0x31ab439932a238b1baa1231a10a899004d3c3192a08527405530eca864212c28154c3b2a1908520905809221141090c8260851038007e069) (c4bN c4bZ
 (c4bU 0xc4acca88e2c8e4a6cea2824664018112031410a0c82a0890461052038007e00b) c4bZ))
 (c4bU 0x242bbb1aabb20b2b28a4389b091a119004d43b2a09903af085730eca82460f52414dc3b229890352485c03209140a408a062051038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcaec8c8e6a84ece6284ca4a2862640152f0ca846218ca414d43b22990863c6058094412111030a0c82a4052038007e04a) c4bZ)
 (c4bU 0xa4caa90ce46e428a6ce4c8e8c262640152f0c8a46212150254bc322909848540552f0c68a2413498254bc31a29084d2605530ec86a2413a14254c3b21a9084e85058112031410a0c82a4092038007e0c9) c4bZ))
 (c4bU 0x2833924032a233b1abb8ab2c139988911a04d43b21a9082ed411350ec864a20bb50254c3b1a29082eb111530ec684a20bac4254bc32299082e9103530ec68a42062c2454c3b1a128818b089530eca84620b8a8454c3b2a19082e2a09841220c8290464052038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa0ec4ec6ca88eaa2ce46a26824864012411110a0c82a0894062050438007e00a) c4bZ)
 (c4bU 0xace906caa8c4aee82c8e64a422866401350eca682415cd0454c3b1aa10858d111530ec8a64215a440d4c3b1a29083fb091841220c82a0490864050438007e089) c4bZ)
 (c4bU 0xa04ec0ac68ecca6ece2a4eca826244681530ec468a212d50254bc32992084b110952f0ca864212b440d4c3b2a19084a2a098112410a0c8290462051038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x2cecac62acca8ee6a88a642468401821441203090c82a4090860850438007e00b) c4bZ)
 (c4bU 0x6cc88d0ea6c2ac26e6e28284a6a4401c032411090a0a2094089060438007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRLLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x33a1b3b2a23120aba1b110a8a9990054bc32298906151038112210c0c82a0892060454038007e02a) c4bZ)
 (c4bU 0x3ab03a302a31a10b9ba2b9a9118a0a93054c3b092a18517405530ec86a42136a4154bc3129a0838e605841209121090c82a1050838007e069) (c4bN c4bZ
 (c4bU 0x4cce8eaa8c6c2a4c662a824864018112411030a0c82a0490860852038007e00b) c4bZ))
 (c4bU 0x32a011b83a33b12232bab9b0992a190854bb42a190837f08574d0ea82460da24155c33a29098368605c03211108a408a05204c038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x4ca4b0ec8e8a286ce84e686c2a26401530eca846219198154bc32a11886405058094212031110c0c82a4092038007e04a) c4bZ)
 (c4bU 0xc08ae086cca4ed0ae28c4ae84622a8461350ec86a42161c424d43b21a89055f103530ec684a20fa42254c3b29a090590909811441220c82a4061050438007e089) c4bZ))
 (c4bU 0x10c8aae6c8d0a4ec2b0c24ea2e8624684601530ce8a462067c2254c33a2909819f085730eca864206b2425cc3b2a18901ac905530eca846205094254c3b2a1098142505530cea846204b12254c33aa109812c485c03211140a408a062038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x39ab2b323ab220b29b2a209091990054bc32a18906431038112410a0c82a0890462051038007e02a) c4bZ)
 (c4bU 0x323832281c23abb1398b33a910a9899204d3c31a1288517405530ec86a4214ca4154bc312a188478605841211121088c82a2050838007e069) c4bZ)
 (c4bU 0xe04c80ca88caa6ec2caec4e662a244681350eca486212050254c3b1a128847710952f0c8a64211c440d4c3b2a190841ea098112210c0c8290464052038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x3821b3b32b39230c1b23929089921a84d43b1aa09064b103821441210c82a0891060452038007e02a) c4bZ)
 (c4bU 0xeaaec4a8c2ea6c8ea46c6428286401350eca8462178d0254c3b2a19085be9098112031410a0c82a0464050438007e04a) c4bZ)))
 (c4bU 0xc6e4ae8ce6d0a8c2ac2692824f028a64401530eca8642052c2254c3b2a189014b085730ec8a642052a225cc3b22989014a885370ec8a64208a1424dc3b229890228505530eca846204b92254c3b2a109812e485c03241120a2094061038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc6c4aeca884ae8c2ca6882a426640134f0c84a6218cd0254c3b2299085f2a098112211030c0c8294061050438007e04a) c4bZ)
 (c4bU 0x2b33a922b39c128bb229a3b2189099004d3c3289218537405530ec68a4214c28154bc329a1084126058092111210c0c8294050838007e069) c4bZ)
 (c4bU 0x2ce4e8c6ca8ac62a8ce8e4aa86244601530eca6284103d0254c3b29892040f40552f0ca628410344254bc329892040d105530eca8426100a8254c3b2a1188402a058212030c0c8294061052038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x84ecc68eac8aa2e4eca6a262486401530ec8a642195d0454bc321a890605091821241102c82a0490860852038007e04a) c4bZ)
 (c4bU 0x4ccac8a70ec2aea24c26e268a864401c032091410a0a209108c060438007e00a) c4bZ))
 (c4bU 0xec0a270ca0ca9082d024e88ce64842466a1350ec6a2840c9c824d43b1a8920327205350ec8a2640c9480cd3c32289902c510934f0c8a2460b14414d3c32289902ad103530eca8462063c2254c3b2a109818f085530ec8a4620c514254c3b229098314505821440c82a1094062038007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x9abbaaa320ab3aa1a922130b1990054c3b2a190863f1038112410a0c82a0890461052038007e02a) c4bZ)
 (c4bU 0x2c8af0ac6e824ceac88e46a46286a401350ec86a4216750454c3b1a290857d11152f0c8a624155c40d4c3b1a29083b9091841220c82a0890464052038007e089) c4bZ)
 (c4bU 0xc2e4c8e90e6aca2c26eea488a626440152f0c862a413660254bc32189284d980534f0c8a26411cd024d3c322891847340534f0c8a4621301424d3c32290984c05052031210c0c82a1094062038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xccacea62c68a4e48ca48a262864018114092031410a0c82a4090460438007e00b) c4bZ)
 (c4bU 0x1b01b3b2bb218a33b39a2a090911a84d3c32299085ff103821441209090c8294060452038007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRLL : E19B.Tree :=
  c4bN c4bTLRLLL (c4bU 0x3821b2c32cc211b2a2a13b0c39a39b09099005cb3c19208291591172cf064280a456425cb3c190822915905530eca864201060454c3b2a1188041809530eca84260106014d43b2a19080fb411350eca846203ed024d43b2a10980fb405350eca8642044c444d43b2a1188113109350eca8426044c414d43b2a1908111103530eca8264024a8454c3b2a1890092a09530eca8642024a814d43b228990046911350ec8a624011a424d43b2299080469052210c0c8264052038007e267) c4bTLRLLR

set_option maxRecDepth 100000 in
private def c4bTLRLRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc40c68ca88aeae284ae6a2682464c18092111210c0c82a4060850438007e00a) c4bZ)
 (c4bU 0xc62eca6ea8c2ce4a28ec46a4a8286401350ec86a42110d044d43b219288443409530eca684214244454c3b299208509109530ec8a4620e118454c3b2299083846098412030a0c82a0492050438007e0c9) (c4bN c4bZ
 (c4bU 0xeca8ce6a82ca6e8e4a8ac262644018114412031090a0c82a4090462038007e00b) c4bZ))
 (c4bU 0x64ceca8ad30e844e2c86eae8c682a26401530ec68a420d160254c3b1a2890345805350ec68a4206a5024d43b1a28901a9405530eca864209598254c3b2a189025660552f0ca864207694254bc32a18901da5052211110c0c82a4092038007e108) (c4bN (c4bN c4bZ
 (c4bU 0xca826c4c6a4a8c2a42426a8c6801921641082c02a108c05104a038007e00a) c4bZ)
 (c4bU 0x3822b328329a3093bb239a131188a192854bc329a10859f409530ec684a2135c2254c3b29a090596609821211140c82a4090451038007e069) c4bZ))
 (c4bU 0x2821b3c03b21aa343a28c1b9baa090919305cb3c192082a8391172cf064280aa0e4254c3b2a1908173811530eca846205ce024d43b21a9081f5411350ec864a207d5024d43b2a1890257111350eca8264095c424d43b2a109824b103350ec8a264075a444d43b2298901d69092210c0c82a0464052038007e168) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xcecaaec688e2ca8c86ea862424640152f0c6a84217450254bc32a18905ea6098112031210c0c82a2090451038007e04a) c4bZ)
 (c4bU 0x31a02a332a292320ab23190a9899004d3c322891850cc11941621082a0288450448838007e029) c4bZ)
 (c4bU 0x431b1238232b13abb239aa40a12999084d43b2a1890397105730eca84260d42214dc33a289183b2485c032110c0a2094060852038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x8eceacea86c2a84eec4a646a2286401530eca6428181c214d3c329a108656505821441203110c82a4090860838007e04a) c4bZ)
 (c4bU 0xc48ecaac8ce26a8c4ec66a28244601809221141090c8291060452038007e00a) c4bZ)))
 (c4bU 0xca408ca0cae6828ece2c70842e286644a1530ec8a64208348254c3b22989020d20572ed0a846207ba225cbb42a10981ee88536f0ca846207c1424dbc32a10981f050556cf0a846204912255b3c2a1098124485c031210c0a2091064038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe28aecc8a62ce2caca686a8424460134f0c4a86218bd0254c3b2a19085eca098112211030c0c8290461052038007e04a) c4bZ)
 (c4bU 0xcaea4cac8e650c82a8c8a6e86242640152f0c4a86214b50254bc312a09852d405530eca862414a28254c3b2a1908528a0552f0c8a62410318254bc322990840c6058112031410a0c8292051038007e0c9) (c4bN c4bZ
 (c4bU 0x4eccaea82ca6cce6a868a22486401841421203110c82a0490860854038007e00b) c4bZ))
 (c4bU 0x3b3b22a32b9c30baa89bb28a0921991005cbb42a0990362885530ec8a2640da18154b43a2899034c505c032091410a0a4092049038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xead02e8cac242a6c64e8c6482a4680152f0ca824619644154c3b2a10985df085821441202c82a1090860851038007e04a) c4bZ)
 (c4bU 0xca0a6e08ace2cec262c8e28464864a1c03241111088a049206204c038007e00a) c4bZ))
 (c4bU 0xc0b084ea4e8eca6c2a4eac4ec686228640152f0c6a2840bf60254bc31a89202fd80534f0c8a2640c25024d3c3228918309405530eca648207542254c3b2990a01d508534f0ca86420b31424d3c32a18902cc505221140c82a4091061038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xcaaca8ec6c46eea2a4e8428628640152f0c6a84218dd0254bc31a28905c86098412111030a0c82a2091050438007e04a) c4bZ)
 (c4bU 0x301422b939b2a31228b1a2bb098aa190054c3b228918581805350ec8a42616050154c3b2a10984b7085241120c82a0891061050838007e069) c4bZ)
 (c4bU 0xe0ca8c4aca8e6ec2a84ee86c62428640152f0c6a284132e0254bc31a89204cb805350eca82640e8d024d43b2a09183a340534f0ca86421231424d3c32a189048c5052031410a0c82a4091061038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x24ea8cae26a8ce64cac6a824684018214112030c0c82a4090860850438007e00b) c4bZ)
 (c4bU 0xcac8e686ce62c2c90ea2628644aa401c03241121090a0494062050838007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRLRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xec2ca8eca2e8682aca6e868a424460134f0c48a621884424d43b1a289060aa09841421203090c8292060451038007e04a) c4bZ)
 (c4bU 0xaec8ceacae8ae650ec2846ac46282640134f0c64a82146c414d3c3192a08519103530eca86420e528154c3b2a1908434605821441209090c8290851038007e089) (c4bN c4bZ
 (c4bU 0xcae6ec8e2aca4ec84a4a8262684018114412031090a0c82a0494062038007e00b) c4bZ))
 (c4bU 0x2943abb1ba32b28a389309b389a12190054bb42a189035d08572f0c8a2640d72414dc3b2a109839c605c03211140a088a05204c038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xec8ce0a6c8ec268cee904a4262864a1821241111088c82a1090450838007e00a) c4bZ)
 (c4bU 0xca08ec0ca684eaea28ae6844826264c1530eca846213dc2254c3b2a10984f708552f0ca864216b24254bc32a18905ac905350ec8a6421529824d43b22989054a605811441221102c82a4052038007e0c9) c4bZ))
 (c4bU 0x283a30232b1c23b9b2ac10bb3a91098992055b4389021aa1750956d0e24068a85d414d43b212988225409350ec84a2608950154bc32a11882a310952f0ca84260a8c4154bc32a19082a1103530eca86240a7a8254c3b2a190829ea05530ec68a2406814254c3b1a29081a0505841221090c8292061038007e168) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x4ecaae86c8e2cca84c68862a2464018092211110c0c82a4090450838007e00a) c4bZ)
 (c4bU 0xc90e42caca828c62f0eca646a2486401350eca6482151d024d43b2990a054740552f0c824a615a44254bc32091a8569105530ec864a20fac2254c3b2190a83eb085841202c82a1092062054038007e0c9) c4bZ)
 (c4bU 0xc60c64e8ca8c4e270e8e8c6a824264a1350ec62a84122c414d43b192a08489103530eca86420f9a814d43b29a1084569058114212090c0c8261050838007e089) (c4bN (c4bN c4bZ
 (c4bU 0x8c4e0ca8ec8c26e84e6ca6242684a1809421211140c82a4092060438007e00a) c4bZ)
 (c4bU 0x8c0ec80ac6e26ae2882ae2a464684c1c032091110c0a049206404a038007e00a) c4bZ)))
 (c4bU 0xe0a2cca0ace690c26b024cecae484624681350ec648a20914824d43b1920a8245205350ec86a4208fc80cd3c311a28824910934f0c4682a0924414d3c31a2908247103530eca864207e18254c3b2a18901f860552f0ca864208294254bc32a189020a5058114210c0c82a4092038007e148) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc6cea8ca884aece24c6e42a826640134f0c8a46218e50254bc32a1890618a098112411030a0c8294062050438007e04a) c4bZ)
 (c4bU 0x3ab2b39032a1b9a0c2ba13aa2109899304d3c310a29851b405530eca864214ea8154bc312a18842e605841211121088c8291050838007e069) c4bZ)
 (c4bU 0xa42ece8ac8a82b026e8a4c66c8246401530ec64a8210b50254c3b1a128842b10952f0c8a64210a440d4c3b2a189041e9098112210c0c82a0464052038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x2b423b3b29b138a3239299188a9a1004d3c32a1908653103821441210c82a4090860850438007e02a) c4bZ)
 (c4bU 0xcaae6c8eacc2aa2cc30e62864486401c03241109090a0492062054038007e00a) c4bZ))
 (c4bU 0xcac870c8a7304e6250ea2d0286e2864a40152ed08a6420cfa2254bb422989033e885530eca846205298254c3b2a109814a60552f0c8a46205294254bc322909814a505530eca846204e12254c3b2a1098138485c03241121090a2094038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xae2aec8ca2e46ce2864ac64c824860134f0c6a8421924424d43b21a9085cca098114412030a0c8290461052038007e04a) c4bZ)
 (c4bU 0x382a31302b21b38a3b2a2b139908aa11854bc31aa1085ab409530ec864a213242254bc32a189058a609811221140c82a0492051038007e069) c4bZ)
 (c4bU 0xac68f08ace8cae82e8a8ca6242644601530ec8a642108e044d43b22990836d411350ec8a62412944454c3b2a09904911032410a0c82a0894060452038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xc6caac88ce8e26ca882a424664018112411030a0c82a0892061050438007e00b) c4bZ)
 (c4bU 0x8c6aec8aec42e8ac8c4a4a26286401350ec84a62181d0254c3b2a19086049098112031210c0c82a0461050438007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRLR : E19B.Tree :=
  c4bN c4bTLRLRL (c4bU 0xe6c8ca4e68b0ecc250ca28306ae2a48640152f0ca864205744254bc32a189015d10572ed0a8642054a225cbb42a1890152885730ec8a6420551825cc3b22989015460536cf0a84620489224db3c2a1098122485c032210c0a4092051038007e108) c4bTLRLRR

set_option maxRecDepth 100000 in
private def c4bTLRL : E19B.Tree :=
  c4bN c4bTLRLL (c4bU 0xd0a4692e8ca6ea4e6e2cec4b08ce4224860152f0ca6428033e1054bc31a90a00cf82152f0c64a28033e044d3c32990a00c944134f0c6a4280325084d3c31928a00c9411350ec8426a034c904d43b1209a80d3221350ec4286a034c844d3c32190a80d120334f0c8642a0114304d3c31a10a80450a134f0c6482a0114244d43b121a880da941350ec846a2036a484d43b2192880da911104c82a0860450838007e207) c4bTLRLR

set_option maxRecDepth 100000 in
private def c4bTLRRLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x2ce70aec8eca824ae46ac4a82684601350ec8a624182c80cd3c32a189060f1038114410a0c82a0894060452038007e04a) c4bZ)
 (c4bU 0x3b28c32abb2309ac3892129b11a0a19004d43b11a0a8503205350ec68a24140480cd3c31a28904b510534f0c68a24126c40cd3c32a189036e5058114210c0c82a2094060838007e0a9) (c4bN c4bZ
 (c4bU 0x62e8cae2ca2cee6cac8a424664818214112030c0c82a0894060452038007e00b) c4bZ))
 (c4bU 0x4ecaca907290e2caee690ce8a66822440152f0c4a8620cd50254bc312a098335405530ec684a209fc2254c3b1a10a827f085530eca86240b1a4254c3b2a19082c690552f0c8a6240b998254bc32299082e6605811241120c82a2051038007e108) (c4bN (c4bN c4bZ
 (c4bU 0xc8cac6a9084eaa2c46c8426a268401821241111088c82a0490850438007e00a) c4bZ)
 (c4bU 0x4ec670eaca8ad0882cec6a882a24460134f0c8a62416e5044d3c32289905b940952f0c86a420f6c2454bc32192883db08952f0ca826415828454bc32a1890560a09821241102c8294060452038007e0c9) c4bZ))
 (c4bU 0x23ab2b242a41bbb219b8b432299890910055b3c10821aa7950956cf042068a9e5414d43b2921881fd409350eca482607f50154bc32a118827f10952f0ca842609fc4154bc32a190827d103530eca862408028254c3b2a1908200a05530eca862406314254c3b2a190818c5058112210c0c8292061038007e168) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x6ca06e84a2c4ef0caac6e8ca2426481805441221109090c82a4092038007e00a) c4bZ)
 (c4bU 0x3b33929b2ba3293b98a9aa318a10a10054c3b290a18545405530eca684212ca4154bc329a1084686058092111210c0c82a4050838007e069) c4bZ)
 (c4bU 0x2ce6c8e6a8c62aecea8a8e6a84244601350eca4862115d0254c3b299208455109530eca8642114c40d4c3b2a19083b8a098112210c0c8290461052038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xac6eceac8e288ea6ec488422a66401811241120c82a2090861050438007e00a) c4bZ)
 (c4bU 0xc4cac90ae62ece26a42ce268a846401c032111050c0a089408a062038007e00a) c4bZ)))
 (c4bU 0x1830c032933c228c39928b3b29ba290992054c3b291a081eb409530eca462807ad0154c3b2992081e9109530eca642807a44154c3b2a19081e7103530eca862407328254c3b2a19081cca05530eca862405118254c3b2a19081446058112210c0c8292051038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x82eaec8ca2a462ed0846c46ca268401350ec86a4218a4424d43b1a28905d2909841421203090c82a0461050438007e04a) c4bZ)
 (c4bU 0xec68e9008ca6eace62c6ace2a426448152f0c682a413a60254bc31a09284e980534f0c8a26410a5024d3c3228918429405530ec8a64213394254c3b2298904ce5052211030c0c82a4092061038007e0c9) (c4bN c4bZ
 (c4bU 0x26cac8c2ee42e46c84a8c26846a1811441221102c82a0894060452038007e00b) c4bZ))
 (c4bU 0x1b23429b422bb0a8ba328c1b8a291910054c3b2a09183c0885530eca82640f41414d43b229188354485c03241121088a2094061038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xc6ea0ae8aecec24e46ac842a246681530eca84261744214d43b22989064e505821411241102c82a0894062038007e04a) c4bZ)
 (c4bU 0xca8626e4a86cea8ecaae8c42042c82461c81211108a2094064052038007e009) c4bZ))
 (c4bU 0x302923c32841baba32a8b3b43921889211854c3b1a29082dd411530ec684a20b750254c3b21a9082f3111530ec864a20bcc4254c3b2a19082f1103530ec86a4207342454c3b2192881cd089530ec8a2640c018454c3b229890300609821240c82a0494052038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe8caca6e88a4e2c684ca42a626840152f0c86a42178d0254bc321a9085c06098212111030c0c82a0491050438007e04a) c4bZ)
 (c4bU 0xca48f0caa8cac862ae846ec622486401350eca682415b50454bc31a290858d111530ec8a624158c40d4c3b1a29083f1091841220c82a0890460454038007e089) c4bZ)
 (c4bU 0x3a2b12b82329bb2318bb13a09189a12854bc311a8a04c780534f0c8a6240de5014d43b2a18904bc505221141090c82a4092060838007e069) (c4bN (c4bN c4bZ
 (c4bU 0x2ceaca8ac226cc8a668a424864018112031410a0c82a0892064050438007e00b) c4bZ)
 (c4bU 0x2bb193ab2229238b329a2090b1990054c3b2a19085f31038112410a0c82a0892061050438007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRRLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe4a8ecca8a2c8c6e468c682a246401809221141090c82a0461052038007e00a) c4bZ)
 (c4bU 0xc246eaea90e28308ad2a90e86a42c461530eca864212e44254c3b2a18904b9105350ec86a240f92424d43b21a9083e4905530ec68a240f914254c3b1a29083e4505841421203090c82a2064038007e0c9) (c4bN c4bZ
 (c4bU 0xccac6e8c8aea828c6a8a264264401821441209103090c82a0494062038007e00b) c4bZ))
 (c4bU 0xa4ce8caeca8ec6ae28ca4c6628244601350ec64a820e550254c3b1a128839310952f0c8a6420e4440d4c3b2a189036ca098112210c0c8294060452038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xe8a8e0ac686e24ecac4ae4c262a648152f0c6a842176d0254c3b1aa108618609841203121090c82a2090451038007e04a) c4bZ)
 (c4bU 0x2b310323a9ab23c38a2ba1b210989a9054c3b2a109848b085530eca864216118154bc32299085b2505809441221110c82a4092038007e069) c4bZ))
 (c4bU 0x8ceaae4cc6b08ec2a2a8f2ec25026486401530ec8a64205bc2254c3b22989016f085730eca864205e2225cc3b2a1890178885350eca84620899424d43b2a1098226505530eca846205792254c3b2a109815e485c03211140a4092062038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc0ea4ea6ca82cee6a48ac82624864012211110c0c82a0490860854038007e00a) c4bZ)
 (c4bU 0x2b0e8ccb06ec24ca8eec84646286a401350eca62841535024d43b29892054d40552f0c842a6158c4254bc32109a8563105530ec864a20fe42254c3b2190a83f9085841202c82a2091064052038007e0c9) c4bZ)
 (c4bU 0xca0ca6e8c6cea6e4630eac4482624a8134f0ca2486121c414d43b291a08485103530ec68a4210b2814d43b29a1084809058114212090c0c8264050838007e089) (c4bN (c4bN c4bZ
 (c4bU 0xacca048ce28e68ae6a488642264ac1821409211140c82a4090462038007e00a) c4bZ)
 (c4bU 0x4ccacaf068c2ae2684c2e28a6648401c032111210c0a089408a060438007e00a) c4bZ)))
 (c4bU 0xe2ca48b0ece90eca2ca270870e68426401530ec86a4208fd0454c3b21928823f409530ec8642a08fd0154bc321a90823d11152f0c864a208f44254bc32190a823d105530eca826408d28454c3b2a1890234a09530eca864208d28154c3b2a09901b8911530eca862406e24254c3b2a19081b89058212030c0c8264052038007e188) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x13b21bb2abb41b8ab932aa098919204d43b211a886351038094112210c0c82a4060450838007e02a) c4bZ)
 (c4bU 0x3193b2a2c239b2a3b0991a30a289910054bc31920a853b80534f0c86a240e4d014d3c32298904a45052111410a0c82a4090862038007e069) c4bZ)
 (c4bU 0x30093b2ba31c389c18b2311b9aa0a11284d43b1298a0419205350ec6a824105c80cd3c321a89041510534f0c6a824103c40d4bc32a190840a5058114410a0c82a4090862038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x8eccacea8c6e48e2ea6c4462a286401530eca6428180c214d3c32a1908652505821441211102c82a4090860838007e04a) c4bZ)
 (c4bU 0xca0ea806acc2eec26e28c24866484a1c03211141088a049206204c038007e00a) c4bZ))
 (c4bU 0x3aa342139c3a9b3ba2b0cac3219908aa1054c3b2a11882d7109530eca84260b5c4154c3b2a19082bb103530eca846208b42254c3b2a109822d085350eca68240c8a424d43b29a108322905530ec6a8240c894254c3b1aa108322505841421210c82a2064038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc6caa6ec86c8e82cac8682a4246401821241111088c82a1090850438007e00a) c4bZ)
 (c4bU 0x133aaba42ba1a338ab33a1a98a0911804d3c31aa1085b3409530ec864a211542254c3b2a190857ca09811221140c8290461052038007e069) c4bZ)
 (c4bU 0xca0ac4c8eae4690c2e88ec68624264a152f0c648a2137c4154bc31922884dd103530eca86420df28154c3b2a19083de6058114212090c0c8290851038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xc86cac88acce2e8a6a26424864018112211030c0c82a0892061050438007e00b) c4bZ)
 (c4bU 0xaec2caa6e2ace28cca868642468401350ec6a42816f50154bc32189286011058212030c0c82a0891061052038007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRRL : E19B.Tree :=
  c4bN c4bTLRRLL (c4bU 0x3023894241abbb2a1a18b0b2ba9c13298910054c3b21a908107811530ec864a2041e0254c3b2190a810780534f0c68a42041d044d3c31a128810740934f0c6842a041d0154c3b2a190811d091530eca846204742254c3b2a109811d08552f0ca864203724454bc32a11880dc90952f0ca84260372414d43b2299080dc611350ec8a4620371824d43b2290980dc605221140c82a4052038007e1e7) c4bTLRRLR

set_option maxRecDepth 100000 in
private def c4bTLRRRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xecc88cf0a6c2ace26a28e28466a4401c032411090a0a109048c062038007e00a) c4bZ)
 (c4bU 0x1ab820bb13398ba31390b10a29a1a854bc32a10985128c1530eca862414422454c3b2a0990510889a21541082c029046044a038007e069) (c4bN c4bZ
 (c4bU 0xccac8eac28a68e8ac686a242644018114092031210c0c82a4090462038007e00b) c4bZ))
 (c4bU 0xea8c6aec40ca86c42f0ec8c86e624284a1530ec648a2088e0254c3b1920a822380534f0c486a20a8d024d3c31218a82a340552f0ca864207924254bc32a18901e4905350ec8a6420979824d43b22989025e6052211110c0c82a4052038007e108) (c4bN (c4bN c4bZ
 (c4bU 0xcca8eae8cca82e470e6c44628a264018114092051210c0c82a4062038007e00a) c4bZ)
 (c4bU 0xc82f0ace8cae423086eae64c46a268401350ec8a624164c444d43b228990593109530ec86a420ffc2454c3b2192883ff089350ec8a2461532444d43b22909854c909821441202c82a0462050438007e0c9) c4bZ))
 (c4bU 0x22bc2c311b3a2a933c1b8b2a1c1890a10054c3b1a9208291409530ec6a4280a450154c3b29920828b109530eca64280a2c4154c3b2a1908285103530eca862407024254c3b2a19081c0905530eca862406598254c3b2a19081966058112210c0c82a4051038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe2aace6ac6e422c8aa4c884c624860134f0c68a421904424d43b21a9085c6a09821441203090c8290461052038007e04a) c4bZ)
 (c4bU 0x8acca6ec48e2aea684c48426826a01530eca862413fa4454c3b2a09904fe909a21541082c028846044a038007e049) c4bZ)
 (c4bU 0xace6ce4aca8ea848e2d0a6c824266401530ec64a8211bd0254c3b299208469109530eca8642118c40d4c3b2299083caa098112210c0c8294061050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0x382b2392b3b1b28c21ab39908aa21904d43b1a2890651103841421210c82a0491060850438007e02a) c4bZ)
 (c4bU 0x3b2b1abb2b3909aa4213292098a19004d43b211a885db1038214112090c0c82a4060450838007e02a) c4bZ)))
 (c4bU 0x130e0ca8264c8ca6290a642e8ea6426a48c152f0c64a2804de0454bc3190aa0137809350ec64a2804dd044d43b190aa0137409350ec64a280714844d43b190aa01c5209350ec8642a06ec80d4bc31928a01c511152f0c642a807144254bc32190a81bb103084c82a2094064052038007e148) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xb004aca8c2c8e8ec48ce84262664a18092111210c0c8291060850438007e00a) c4bZ)
 (c4bU 0xe0ca8a4c8ce6ac2eac4e8ae662428640152f0c6a28414160254bc31a892050580534f0c8a2641115024d3c322891844540534f0ca86421251424d3c32a18904945052031210c0c82a4091061038007e0c9) (c4bN c4bZ
 (c4bU 0xae2e8ca2e6ca2e486cc6482a68401821441211102c82a4090462050838007e00b) c4bZ))
 (c4bU 0x3830ab132a3c09b38c2941ab2190a99204d43b11a8a0401205350ec68a240ffc80cd3c32298903f710534f0c68a240fbc40cd3c329a108360505821441090c82a4090860838007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xcae8c68ac84cac2468ae4262a86401530ec68a2419650454c3b29a1085e1091821241102c82a0490860850438007e04a) c4bZ)
 (c4bU 0xaeae6ccae8c2b02a8ec262468846401c032111410a0a4090862048438007e00a) c4bZ))
 (c4bU 0x2823c91b41b3aa30bab329aa11c0892190054bc30a99202df82152f0c26a480b7e044d3c31298a030542134f0c46a280c15044d3c31a09282cd22134f0c6284a0b348454bc30a19282b520352f0c2864a073c2854bc309a1281cf091104c82a0494064050838007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xeacac0ca686ec42ce8ce442862864a18212091110c0c82a4090450838007e00a) c4bZ)
 (c4bU 0x22bb032a41ab8b2313bc1b11188992284d3c32299085a9409530eca84620de42254c3b229890598a09811221140c8290464052038007e069) c4bZ)
 (c4bU 0x3b2a12b03229aa39b8aaba109189a13054bc32918a04d580534f0c68a2411dd014d3c32298904d05052111210c0c82a2094060838007e069) (c4bN (c4bN c4bZ
 (c4bU 0x4ce0ca8caee62a6e4c862ca2644818114092411030a0c82a0494062038007e00b) c4bZ)
 (c4bU 0xce06eaac8e2cca6eeca68a24246481350ec48a6217f50254c3b2a19085e49098112031210c0c82a2061050438007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRRRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x2b39b2a3aab90b239b1290a0a1990054c3b2299086251038112210c0c82a0490864050438007e02a) c4bZ)
 (c4bU 0x2e8cc8e6a8c82aecea8e8c6a64244601350ec468a213d50254c3b219288521109530eca8642147440d4c3b2a19084e2a098112410a0c8290461052038007e089) (c4bN c4bZ
 (c4bU 0xcc4cae8c2a6a4ec86aa68242684018214112031090c0c82a0494062038007e00b) c4bZ))
 (c4bU 0x3ab832a1b392b2438b1bb2290a189a904d43b2a19083ad40552f0ca86420de28154c3b229908378905809241121090c8262054038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcac8ac6e824ec6e8a8c4482626a401841211121088c82a0491050838007e00a) c4bZ)
 (c4bU 0x2b041902ba3b09bb1a91bab21908a92054c3b2a190853f08552f0ca8462163a414d43b22990858e605821441211108c82a4052038007e069) c4bZ))
 (c4bU 0x86a330ec704eca82ecca2ec46842a8460152f0c86a420aa60454bc32192882a980952f0c8642a0aa6014d3c31a29082a941134f0c684a20aa5024d3c31a10a82a9405530ec86a420ae48454c3b2192882b9209530ec8642a0ae4814d3c321a9081bb09134f0c864a206ec224d3c32190a81bb085102c82a4092062054038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc84ecca6e8cb0a26ece84a824626401841421205109090c82a2064038007e00a) c4bZ)
 (c4bU 0xca064eb0e86cf0ce266eca486242a481530eca8462127c2254c3b2a109849f085530ec8a642157a4254c3b22989055e905350eca86421579424d43b2a189055e505841421211102c82a2064038007e0c9) c4bZ)
 (c4bU 0xc30e8a6c48b0a2cc48ea86e6428a4601530eca46820e7e0254c3b2918a039f805350eca64820e7d024d43b2990a039f40534f0c864a21274424d3c32190a849d1052030c0c82a2091061052038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xc8ca04c8e2a6a8ee486a6a422846c1811441209120c82a4090462038007e00a) c4bZ)
 (c4bU 0x3832a312b2239398a9aba1890aa193054bc32a19085e51038112210c0c82a0892060451038007e02a) c4bZ)))
 (c4bU 0x33a1c29b3aa293ab13a0ab39b28909218054c3b229908181811530ec8a4620606024d43b1a2908215411350ec684a20855024d3c31aa09025d11134f0c6a2840974424d3c322909825b103530eca842608128454c3b2a0918204a092410a0c8290460452038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x33a9ba332a310a42bab3912098a99004d43b11a28863d103841411221088c82a1060450838007e02a) c4bZ)
 (c4bU 0xc2ace60a8c862e3068e8eb086a4244c134f0c48a6214f4424d3c312289853d105350eca6824113a424d43b29a10844e905530eca862411798254c3b2a190845e6058114212030c0c82a2051038007e0c9) c4bZ)
 (c4bU 0x438328a33ab18c2b3093c23b190a2921854c3b229098389405530ec6a24810fc8154c3b22891843d20352f0c6a24810ec4154bc32289184391038410a0c82a0891061052038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xaec4c6ac88ace284ec6882624a6401811221140c82a0892061050438007e00a) c4bZ)
 (c4bU 0x2bb33a132a3118c23a1b29a090a99004d43b1922885d11038214112090c0c82a1060450838007e02a) c4bZ))
 (c4bU 0x382a332822c3193932b28c3ac239890a1184db3c190a02b4750936cf064208ad1d414d43b2921881ab409350eca482606ad0154c3b1a1288345109530ec6842a0d144154bc3229908343103530ec86a2407d18254c3b21a9081f4605530ec86a2407714254c3b21a9081dc5058112210c0c82a4092038007e168) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa0c4e0e8aea26e46c6cae86c242a481821411241109084c8294062038007e00a) c4bZ)
 (c4bU 0xca8ecaa8c6ec84ee2cae46842626840152f0c8a62416d50454bc32289905b5409530ec86a42132c2454c3b2192884cb08952f0c8a46215618454bc3229908558609841221102c82a0492050438007e0c9) c4bZ)
 (c4bU 0x3ab042b82a31bb0ab2a3a2bb1a090911854c3b18aa104f9405530ec8a642135a4154bc311a2883766058412091110a0c82a1050838007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcca086ee8cec288ec68a2642644a1821441209103090c82a4090462038007e00b) c4bZ)
 (c4bU 0x382b2392b1b138abb22b39890aa211854c3b2299086011038112210c0c82a0490861050438007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTLRRR : E19B.Tree :=
  c4bN c4bTLRRRL (c4bU 0xc48ca8ee0c8a62cb0e2cb04e2626a4648152f0ca864206144254bc32a189018510572f0c8a64205f2225cbc322989017c885370ec8a6420509824dc3b22989014260574cf0a864204f1225d33c2a189013c485c032210c0a4091052038007e108) c4bTLRRRR

set_option maxRecDepth 100000 in
private def c4bTLRR : E19B.Tree :=
  c4bN c4bTLRRL (c4bU 0x31baba2b12a31cc38b428b21c4298b8a1190054c33aa19080f9091530cea846203e42254c33aa10980f9085730ec8a64203e2445cc3b2291880f8909730ec8a42603e24154c3b2a1908090611530eca846202418254c3b2a1098090605730ec8a64200c9445cc3b229188032509730ec8a42600c94154c33aa1908032491530cea846200c92254c33aa1098032485c03221140a408a038007e1e7) c4bTLRRR

set_option maxRecDepth 100000 in
private def c4bTLR : E19B.Tree :=
  c4bN c4bTLRL (c4bU 0x14b01ab423021baaa3b4229babb1409a11084d43b229908059111350ec8a4620164424d43b229098059105730eca8642028a845cc3b2a11880a2a09730eca8426028a8154c33aa190803e891530cea846200fa2254c33aa109803e885350ec8a64200e9444d43b22918803a509350ec8a42600e9414d433aa190804e491350cea84620139224d433aa109804e485c032410a094062038007e1e7) c4bTLRR

set_option maxRecDepth 100000 in
private def c4bTL : E19B.Tree :=
  c4bN c4bTLL (c4bU 0x3a1332c123a341bab28a0c193938a40a9990054c3b2a1908075211530eca846201d48254c3b2a1098075205530eca8642014a4454c3b2a1188052909530eca8426014a4154c33a29908068891530ce8a46201a22254c33a29098068885350eca864201a1444d43b2a1188068509350eca842601a1414d433a29908052491350ce8a4620149224d433a29098052485c031210c0a2064038007e1e7) c4bTLR

set_option maxRecDepth 100000 in
private def c4bTRLLLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x23b323932ab109abc321aa98909a1004d43b211a886031038094112210c0c82a0460850438007e02a) c4bZ)
 (c4bU 0xe0ac8ecad086b069062e68ea6242844c136cf0240a693f5424db439900a2cff505350eca46820ded0254bc32992084a710952f0ca8642124c40d4c3b2a18903b65098112210c0c82a0492061038007e0c9) (c4bN c4bZ
 (c4bU 0xacca4c68c4a2e6c8a8264264a8018112411030a0c82a0490861050438007e00b) c4bZ))
 (c4bU 0x339a429bb2aa33934228ba311a908a190054c3b1a290831d411530ec684a20c750254c3b1aa1082d1111530ec6a4820b444254c3b2299082b7103530ec68a4205642454c3b1a1288159089530eca84620b0a4454c3b2a19082c2909841220c82a0464050438007e128) (c4bN (c4bN c4bZ
 (c4bU 0x2cecea6ac4c2ae870c84a48a6286401350ec68a421914424d43b2298905cc909821441203090c82a0462051038007e04a) c4bZ)
 (c4bU 0xa6ce50ecc8aeac2ce8ce48a822466401530ec86a42168d0454bc31a290858b11152f0c8a624158440d4c3b1a29083bb091841220c82a0892060454038007e089) c4bZ))
 (c4bU 0x202b18c341bab2a20a9a0b3a3b1b909118054c3b229908175811530ec8a46205d6024d43b1a29081f7411350ec684a207dd024d3c322989026f11134f0c8a26409bc424d3c322909826d103530eca846207ca8454c3b2a19081f2a092410a0c8294060452038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x21228322a9bb0b2bb931b18a89192054bc3291a086371038114212090c0c82a4090850438007e02a) c4bZ)
 (c4bU 0xacb06e0ca8ec6aed0266aec862424481530ec62a8414fc4154c3b192a0853d103350ec468a211424154c3b2299084606058094112410a0c82a1050838007e089) c4bZ)
 (c4bU 0xe0a280ca88c6264e2eca4aec4c626a481350ec648a211250254bc31a1288447109530ec8a642111440d4c3b2a190843ea098112210c0c8290460454038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xaec8ca6c842c8cae46c8462286a401811221140c82a0890460450838007e00a) c4bZ)
 (c4bU 0xc42eacca8c28a26e4c6a6a82486401530eca8624174d0454bc321a9085d51118212030c0c82a4090460450838007e04a) c4bZ)))
 (c4bU 0x2a33b2439aab3b91ab1b8c32291098a10054c3b291a081ab409530eca462806ad0154c3b1a12881a9109530ec6842a06a44154bc32299081a7103530eca862405ca8254c3b2a1908172a05530eca8624068a4254c3b2a19081a29058112210c0c8264052038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe66ceab08c4e82ec4a6c42a8286401350ec8a462189d0254c3b2a19086249098112411030a0c82a0462050438007e04a) c4bZ)
 (c4bU 0xce8af06cca84ce2c86e8e4a4a2626401350ec68a421495024d43b1a2890525405530eca862412b28254c3b2a19084aca05530eca8624147a4254c3b2a190851e9058112031410a0c8261052038007e0c9) (c4bN c4bZ
 (c4bU 0xeea6ceaa8ce24c4ac8482a62684018114212091030c0c82a2094060438007e00b) c4bZ))
 (c4bU 0x32832a0229b3b8b2389c438b09219912854b43aa09183ce905350ec8a2640ec18154b3c2a1188350485c032091410a0a4089052038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcce84cea884aea6e2c8a6a62842640152f0ca846218ea414d43b2291886346058214092111030c0c82a4052038007e04a) c4bZ)
 (c4bU 0x32a29b2a413ab891aa3b2a19a090b10054c3b2a18903ad40552f0c64a8213198154c3b11aa084c6505809241121090c82a2094038007e069) c4bZ))
 (c4bU 0x2031bc92c3b129b20ba99313b22889a920054bc310a9a02c181152f0c426a80b06024d3c30929a02c141134f0c246a80b050254c3b11a8a02d3211530ec462a80b4c824d3c32190a82b920334f0c6482a0714244d3c3190a281c5089104c82a4092062054038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa0ce4ec6ca88acae246ac268248640152f0ca82461866014d3c32a09185cb4052411030a0c82a1094062050838007e04a) c4bZ)
 (c4bU 0xac90e6ca86c64ee82ca4e8642286a401530ec86a2415e50454c3b1a2890581111530ec8a642156c40d4c3b1a29083a1091841220c82a0490860850438007e089) c4bZ)
 (c4bU 0xc4b0caae68cc6e8a82e4ac8826246401350ec648a2120d0254c3b2a11884b3109530ec8a64212bc40d4c3b2298903c66098112210c0c82a4090451038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x2ecae8a2c862e68ca6ac424864018112031410a0c82a4090460450838007e00b) c4bZ)
 (c4bU 0xec8e8c70aec2a2c6ee2a828466a4401c03241121088a2094089060438007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLLLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x2b1c3b32a321320bb99290a0a9990054bc32298906191038112210c0c82a0892064050438007e02a) c4bZ)
 (c4bU 0xec8ecacea86a48ecea30a64426826401530ec4a86214550254c3b12a098515405530eca862413624254c3b2a19084d890552f0c68a240e318254bc31a290838c6058412111030a0c82a2051038007e0c9) (c4bN c4bZ
 (c4bU 0xcca8ceac8eec62ea86862a42644018214092111030c0c82a4090462038007e00b) c4bZ))
 (c4bU 0x29ba30a3bb2a193b2c329bb1a90810990a04dc3b229188348509370ec8a4260d21414dc3b229081b48503c81211140a4092062038007e068) (c4bN (c4bN c4bZ
 (c4bU 0xa406caca88e2c8cee506862c2446a1809221141090c8290460851038007e00a) c4bZ)
 (c4bU 0xa8e31068cca462862ceeca4646c2a8401350ec8a624160c444d43b228990583109530ec86a420f942454c3b2192883e5089530eca8426159a4454c3b2a0918566909821441202c82a4062050438007e0c9) c4bZ))
 (c4bU 0x1babb228229339323b20b13990a189a84d3c3228990216c1134f0c8a624085b0254bc32299082944c1530eca84620a492454c3b2a1908292489941621082a0288450438007e0a8) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc08aeea4e6c2acc4ac8a662428648012411110a0c82a0490860854038007e00a) c4bZ)
 (c4bU 0x8c08cacae68f042ca6f0ae44a262648134f0c68a421455024d3c31a2890515405530eca862414aa4254c3b2a190852a90552f0c6a82411c98254bc31aa108472605841203121090c82a2051038007e0c9) c4bZ)
 (c4bU 0xe6d08caeca8e42cac2846ca4a8266401530eca468211fd0254c3b1a9208479109530ec8a64211cc40d4c3b2a1908420a098112210c0c8292064050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0x1323a332b398c3a3b421a98891a1284d43b1aa09064f103821441210c82a0891062050438007e02a) c4bZ)
 (c4bU 0x2a33b2a131933b0a1a329890a1298054c3b2299085e11038112210c0c82a0490860850438007e02a) c4bZ)))
 (c4bU 0xe0c2ac64eea8cc291302a48c8ea8642a461530eca864208b48254c3b2a189022d205530eca864208ac80d4bc32a19081c710952f0ca8624071c4154bc32a19081bd103530ec8a64205224254c3b229890148905350eca86420521424d43b2a1890148505841421090c82a2064038007e148) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x1b3b1ba32a343a40a9b22aa090919004d43b19228862b1038094112210c0c82a1060450838007e02a) c4bZ)
 (c4bU 0xc6b04ece68a8e650c2886ac82a42640152f0ca486214d50254bc3292098535405530ec8a62414ba8254c3b22990852ea0552f0c8a62410418254bc32299084106058112211030c0c8294051038007e0c9) c4bZ)
 (c4bU 0xa933c2b322b22bb38a2b922189199004d3c32a189040b411530ec68a4210248454c3b22989040720352f0c68a4210144454bc32298904031038410a0c82a2090864050438007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x8c6e4cc8a2ec8acec6a4a42286640134f0c8a642192d0454c3b21a8905e5091821203140c82a4090462050838007e04a) c4bZ)
 (c4bU 0xe0c2ac4a902ac624e6cea86426a4c81350eca684216f480cd3c329a1085c31038414110a0c82a0490860854038007e04a) c4bZ))
 (c4bU 0xec308aca086cc24eb082d08a4e64284a61350ec6a2840c8c824d43b1a8920323205350ec8a2640c8480cd3c32289902bf10934f0c8a2460afc414d3c32289902a7103530eca846205242254c3b2a1098149085530ec8a4620c794254c3b22909831e505821440c82a4091062038007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc42ec8ac82ea82aeec84a862466401350ec6a84217350454c3b21a9086431118212030c0c82a0890462054038007e04a) c4bZ)
 (c4bU 0x2c8f0ce48ac26aeeca84a8e6a6426840134f0ca684216bc424d3c329a0905ad103530ec684a211742254c3b2299085a0a09841421210c8291064050438007e089) c4bZ)
 (c4bU 0xe08acea0ac6864cee2c88ce44262864a1350ec8a46211fd0254c3b2291884db109530eca8642136440d4c3b1aa1083666098412110a0c82a2090451038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xcae84ac64aac2ca6862842c486018112411030a0c82a0490860850438007e00b) c4bZ)
 (c4bU 0xe60a6cca82ec6ecacea68a242464818092111210c0c82a0460851038007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLLL : E19B.Tree :=
  c4bN c4bTRLLLL (c4bU 0x870ecaed068a8d0508c2a6f08eca44226401530eca684203950454c3b2992080e5409530eca642803950154c3b1a290810f111530ec684a2043c4254c3b1a10a810f10552f0c8a642043440d4c3b1a2908043091530ec684a2010c2254c3b1a10a8043085530eca826403d28454c3b2a18900f4a09530eca864203d28154c3b2a09900c2911530eca8624030a4254c3b2a19080c2905841220c8264052038007e207) c4bTRLLLR

set_option maxRecDepth 100000 in
private def c4bTRLLRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x4ccea6ac8c288a6e4eca8a26246401350ec48a62184d0254c3b22990860c9098112031410a0c82a2061050438007e04a) c4bZ)
 (c4bU 0x233ab2ab39a29b4310ba2931098a19004db3c18928250d509350ec468a211350254bc3121a8850b10952f0c6a842142440d4c3b29a1083825098212110c0c82a4090460438007e0a9) (c4bN c4bZ
 (c4bU 0xeca8ae6ca90e26ae488c2a62644018114412091030a0c82a4090462038007e00b) c4bZ))
 (c4bU 0xe6caca8cb30846a84ec26e6f0c2842640152f0c8a6420d0e0454bc322918834380952f0c8a4260d0e014d3c32299081a741134f0c8a462069d024d3c32290981a7405530eca864209298454c3b2a118824a609530eca842609298154bc32a19081d851152f0ca846207614254bc32a10981d85052211030c0c82a4092038007e188) (c4bN (c4bN c4bZ
 (c4bU 0xac86cc4a82ea46cc4a426a826801a21541082c029088906084a038007e00a) c4bZ)
 (c4bU 0x2b11c3032a3922a38c392a1a1098a9b054c3b2a10984df085530eca846216aa414d43b2299085ba505821411209140c82a4062038007e069) c4bZ))
 (c4bU 0xc6eaae8cca870ec2b0826ee269028464401530ce8a64206442254c33a29890191085730eca86420642425cc3b2a1890190905530eca846205514254c3b2a1098154505730ce8a4620551225cc33a29098154485c03221140a408a061038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa0e86ec4c8aa8e4a2ea6c2c4268460152f0ca82461856014d3c32a09185c54052411030a0c82a1094060852038007e04a) c4bZ)
 (c4bU 0xcace4a0ac88c4e6f0288ce68624264a1530ec26a8415144154c3b192a08541103350ec4a682120a4154c3b21a90846a605809421241090c82a1050838007e089) c4bZ)
 (c4bU 0x32a3ab29c323b0ac0a3ac0930a1b9910054c3b2a09183c2885530eca84620ff14154c33a2918834c485c032411090a0a2094061038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xa43b3a3298abb2a439a92990b1a10054c3b2a190865b103821441210c82a4090462050838007e02a) c4bZ)
 (c4bU 0x4ca8ceca8c28e86cc4a66a28246401350eca846217750254c3b2a19085c49098112031410a0c82a2064050438007e04a) c4bZ)))
 (c4bU 0x100c8e2a08ca6c8e42d026aeca4e4626a481350ec8a624082d044d43b22899020b409530ec68a4208248454c3b1a1288209209530ec8a642081c80d4bc31a29081c311152f0c684a2070c4254bc32299081b9103530eca826407b24454c3b2a18901ec9098410a0c82a0464052038007e148) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x3ab2bb232b93230a2aa1392098999004d3c322990862d103821441209090c8294062050438007e02a) c4bZ)
 (c4bU 0xea48eca0c8a68ce8e628ce42c62644a152f0c862a414ae0254bc321892852b80534f0ca82640e35024d3c32a091838d405530eca864213014254c3b2a18904c05052411030a0c82a1094062038007e0c9) (c4bN c4bZ
 (c4bU 0xc8cacee864e2e864a642a248a6c1821411241102c82a0490860854038007e00b) c4bZ))
 (c4bU 0x4380ab22932a418b20b9321b990a311a854bc32a1890361411530ec6a8420fec8454c3b2289183f920352f0c6a8420fc44454bc32289183eb1038410a0c82a0490864050438007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x42e6e8caea2a2ce70caea8c246648152f0c8a426196c4154c3b2a10985ef085841421202c82a0892061054038007e04a) c4bZ)
 (c4bU 0xaeb06ccae8c2a8e2ce2a62864486401c03221141090a088c060452038007e00a) c4bZ))
 (c4bU 0x40c28f0eca8eca64e2ca2d0864aa6268401530ec8a6420bee0854c3b21a9082fb811530ec864a20bee024d3c32a190830742134f0ca68420c1d044d3c329920830740952f0ca8426074c2854bc32920981d309152f0ca4286074c2254c3b2921882b4621530eca84620ad18454c3b2a19082b4609241102c82a0494050438007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa4ceca8ec8c2a8ace48a82626446012411110a0c82a0890462054038007e00a) c4bZ)
 (c4bU 0x31ab9bb2b2a132ab8b21a9390a0a19004d43b212988595409530ec684a20fd42254c3b2a190858c909811241120c82a0461050438007e069) c4bZ)
 (c4bU 0xc8eacaa8ce646ceae288c4a426286401530eca64820e9d0254c3b2a11884cd109530eca8642132c40d4c3b29a1083586098212110c0c82a0491050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xccacea88ece68286ca862a4264401821409241103090c82a0494062038007e00b) c4bZ)
 (c4bU 0xca690e8caea2cc2830ace28644a6401c03241121090a2094060450838007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLLRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x1bb23b1b2a310b43a9932120a8a99004d43b11a288621103841411221088c82a1060850438007e02a) c4bZ)
 (c4bU 0x2b03292b9a31238c2a39aa3a1890993054bc318aa1051b405530eca864213ba8154c3b129a08392605841209121090c8291050838007e069) (c4bN c4bZ
 (c4bU 0xccece8ae2c6a4ea6c8a6824268401811441203121088c82a0494062038007e00b) c4bZ))
 (c4bU 0x2e4c8caeca8c28ae6d064ca6a8246401530eca48620e6d0254bc31a128838f10952f0c8a6420e3440d4c3b2a18903669098112210c0c82a4060452038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xc4caa86ce8e2ca8e4ce6862a246401809241121090c82a0491050838007e00a) c4bZ)
 (c4bU 0x3abb3832a1b2a40b933b212990a0929854c3b2a10983ad085530ec8a64216a18154bc32a19085a8505809411241120c82a2094038007e069) c4bZ))
 (c4bU 0x2a3831b82b1391b2b8ab3138909a29a04d43b229188278a11350ec8a64209e28254bc322990829a4c1530eca84620a712454c3b2a190829c489941621082c0288450438007e0a8) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc4ca6eca88ce8e2a4ec6826a246401809221141090c82a0460851038007e00a) c4bZ)
 (c4bU 0xe0a300a8cca2ce4c2706e48c6482468a134f0c8a62415ac444d3c322899056b109530ec86a420fbc2454c3b2192883ef089350ec8a426151a844d43b228918546a09821441202c8290460452038007e0c9) c4bZ)
 (c4bU 0x3aab3a41b2a0933a3a9b2a11209899004d43b19228848b405530eca86420f828154c3b2a19084549058092111210c0c8260851038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcaac0ca8ec2e64c4c8e646822684a1530eca862418bc2154bc322990864c505811421203140c82a4092060838007e04a) c4bZ)
 (c4bU 0xae0c6a0ca8e2ce2c6e2c828464864a1c032111210c0a0894062048438007e00a) c4bZ)))
 (c4bU 0x2a33b22c1bb2a392a1c38b22b11098990054c3b291a08249409530eca462809250154c3b219288243109530ec8642a090c4154c3b2a190823d103530eca862408228254c3b2a1908208a05530eca862408ea4254c3b2a190823a9058112410a0c8261052038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xcec8eac8ac82a68eae466a28246401350ec8a46218dd0254c3b2a18906169098112031410a0c82a0464052038007e04a) c4bZ)
 (c4bU 0xcaae8ccae68e8470ca28ae442862640134f0c48a621465024d3c3122898519405530eca862414e28254c3b2a1908538a05530ec6a82410918254c3b1aa108424605841221103090c8292051038007e0c9) c4bZ)
 (c4bU 0x39b29b3a132bb8b2b28a0b9b09212a18054b43aa109841d105730ce8a2461072814dbb42a10983b4485c032110c09088a062054038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xc6ecaaec828ce8c484e6a84a2246601821411241108c82a0494062038007e00a) c4bZ)
 (c4bU 0x8cca8af06c2e6ca2ee82c2a46864401c03241111084a089208c062038007e00a) c4bZ))
 (c4bU 0x6ed3082a6c8ca24cea82c8a46e42a48601530ec46a280cb60454c3b118aa032d809350ec4286a0b04844d43b109a282c1209350ec8642a0aa480cd3c30921a82c111134f0c2468a0b04424d3c31a10a82a910334f0c6482a04dc244d3c3190a28137089404c82a4092062054038007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x32abb1b243998c3b2bb1a1890929204d43b11aa08649103809421241090c82a0461050838007e02a) c4bZ)
 (c4bU 0x4ecac66e90ccae828ece6a882624a40152f0ca8624169d0454bc32a09905a7409530ec86a4213142454c3b2192884c508952f0ca846215818454bc32a1908560609821241102c82a0494052038007e0c9) c4bZ)
 (c4bU 0x2bb201ab02328baab8a0ba1c091a119304d43b2a189036b085750ec8a2460dd2414dc3b22899041c485c03211140a208c060852038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xae2e6ca2468c2e8a4c84c62a486018114212030c0c82a4090460851038007e00b) c4bZ)
 (c4bU 0x382b23b32a23aa98bba1a989092193054bc32a19086051038112210c0c82a0890460451038007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLLR : E19B.Tree :=
  c4bN c4bTRLLRL (c4bU 0x10e0a2c8eb048cb026d028c4c68e642846a1350eca6824056d044d43b298a1015b409530ec6a84205648454c3b1a9208159209530ec8a642055c80d4bc31aa10814f11152f0c6a482053c4254bc322990814d103530eca846205424454c3b2a19081509098410a0c82a0464050438007e148) c4bTRLLRR

set_option maxRecDepth 100000 in
private def c4bTRLL : E19B.Tree :=
  c4bN c4bTRLLL (c4bU 0xc0a8e300ca4eb307028aca2cf0e4c86428461530ec68a4203650454c3b1a12880d9409530ec6842a03650154c3b29a1080d7111530eca6482035c4254c3b2990a00d7105530eca8642035440d4c3b21a90804b091530ec864a2012c2254c3b2190a804b085530eca8264032a8454c3b2a18900caa09530eca8642032a8154c3b2289900cc611530ec8a62403318254c3b2299080cc605821240c8294052038007e207) c4bTRLLR

set_option maxRecDepth 100000 in
private def c4bTRLRLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa33b3a2b38aabb2392a2918a1990054c3b2a19086091038112410a0c82a2090861050438007e02a) c4bZ)
 (c4bU 0xc90a0c8a86cec4a62f0ec4a42626a481530eca4682140d0254c3b2192884b1109530eca8642125c40d4c3b2a18904e29098112410a0c82a0461052038007e089) (c4bN c4bZ
 (c4bU 0x4c8eac8caeca24ca8a28624664018112411030a0c82a2090861050438007e00b) c4bZ))
 (c4bU 0x4ecaca906a92e30ec708ae8ca66822440134f0c8a6420ccd044d3c322918833340934f0c8a4260ccd0154c3b21a90827d091530ec864a209f42254c3b2190a827d085530eca82640aba4454c3b2a18902ae909530eca86420aba4154bc32a09902e461152f0ca86240b918254bc32a19082e4605821203140c82a4052038007e188) (c4bN (c4bN c4bZ
 (c4bU 0xcacaae6c8c4e2a6c8a4c482626840152f0c68a42189d0254bc31aa0905d6609841203121090c82a0491050438007e04a) c4bZ)
 (c4bU 0x32ba02b211c20b9313c139a11889b2284d3c32291885b7409530eca84620e942254bc322989056ea09811221140c8290460452038007e069) c4bZ))
 (c4bU 0xca830eca6eac90e28ae62c86ea64248401370ce20a6489e5844dc33881a9227960952f0ca862405dd0454bc32a0990177409530eca684209648454c3b299208259209530eca8642093480d4bc329a10827711152f0ca648209dc4254bc32a190827510352f0c8a26405818454bc32298901606098210c0c82a0494052038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xccacf0846ea488ac2ca688a26426401530eca846217e18154bc322918862e505809441221103090c82a4092038007e04a) c4bZ)
 (c4bU 0x8eec4a68eace2c4a68ca8e66a242840134f0c68a42150d024d3c31a2890543405530ec8a62412624254c3b22990849890552f0c8a62411898254bc32299084626058112031410a0c82a2051038007e0c9) c4bZ)
 (c4bU 0xa6ce6ecaec8ac4290eca64e428286401530ec48a6211350254c3b1a9208447109530ec8a642110440d4c3b2a190843a9098112210c0c82a0464050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0x4ec4ecea8ac264aeeca86a682268401530eca842618b4214d3c3229908654505821441203110c82a0894062038007e04a) c4bZ)
 (c4bU 0x2d0aeca4ce86ce42aac68684248a601350eca6842176480cd3c329a1085d31038214110c0c82a0490860854038007e04a) c4bZ)))
 (c4bU 0x230bc1bb2923b2920b3a0aa39aa909990054c3b2299081a1811530ec8a4620686024d43b1a29081e1411350ec684a20785024d3c32298901e511134f0c8a2640794424d3c32290981e3103530eca846207228454c3b2a19081c8a092410a0c8294062050438007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xab102b2190b8bab329ba1b10a992054bc31a2908629103841421209090c82a0491050438007e02a) c4bZ)
 (c4bU 0x6c0ca6e8caac5070a2f04ec482a2648134f0c428a6149c414d3c3192288523103530eca8642140a814d43b12a1884f4905811421241088c8261050838007e089) (c4bN c4bZ
 (c4bU 0xeec08cacaece62e6ca862a42644818114212091030c0c82a4092060438007e00b) c4bZ))
 (c4bU 0x9b3b281b2238b4339a31a3a290991284d43b11a8a03e9205350ec68a240f9480cd3c32298903e310534f0c68a240f6440d4bc32a18903be505821441090c82a4090862038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x86ecca8cac24a8ce64ca4a2286640152f0ca862419450454c3b29a1085bf091821203140c82a0490864050438007e04a) c4bZ)
 (c4bU 0xe682a84cca68ea6ecaea6c240c4264281c81241110a0892062054038007e009) c4bZ))
 (c4bU 0x2329c3b2ab423c19338b2993a2908a190054c3b29a1082ff411530eca64820bfd0254c3b21a9082fd111530ec864a20bf44254c3b2a19082fb103530ec86a4207442454c3b2192881d1089530eca84620b798454c3b2a19082de609841220c82a0492050438007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe6ca86cea26ec8ca8ca68a242464018092111210c0c82a0491050838007e00a) c4bZ)
 (c4bU 0x8cea0ca8ca8c4e6e2cf046c6422468a134f0c6a4821654424d3c3229890593103530eca84620fdc224d43b22989056ca09821441210c8290460452038007e089) c4bZ)
 (c4bU 0x826eb0a8ceca28aeac8ae86c42466401530ec8a6421086044d43b229908367411530eca8642130c4454c3b2a09904c11032410a0c82a0894062050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xc68eca8c2acea86aca82424664018112031410a0c82a4092060850438007e00b) c4bZ)
 (c4bU 0x26ecacc8ae28ac8ecea68a42466401350ec6a82417dd0454c3b21a8905f51118212030c0c82a0494062050838007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLRLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc28ecac8aa26c82cca466ea824460134f0c8a462187d0254c3b2a1908616a098112031410a0c8290464052038007e04a) c4bZ)
 (c4bU 0x32a2939a2b3a2bbb2cbb19409932118854c3b2a1908399085750ec8a2460f422155c3b2a09183d0485c03211108a2094064052038007e069) (c4bN c4bZ
 (c4bU 0xecaca8e2c648aea64846a2c2864018114212031090c0c82a4090460438007e00b) c4bZ))
 (c4bU 0x328339039c2a3a32931baa4309a1299085cc33a2891838aa0534d0ea82640d59414d33c2a0990350485c032091410a092089064038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcecacae68e8a28ac8c46862a24640152f0c6a84218850254bc32a18906086098112031410a0c82a0492051038007e04a) c4bZ)
 (c4bU 0xa6ca0ac68ece4b0e62e6a4c842c26481530eca846212242254c3b2a1098489085530eca864215718254c3b2a189055c60552f0c8a64216c14254bc32298905b0505811441221102c82a4092038007e0c9) c4bZ))
 (c4bU 0xe0c2a8d0aca6f02c912246ec8e4486264a1350ec86a420a64824d43b21a890299205350ec8a6420a5c80cd3c321a90826510934f0c86a240994414d3c3229908255103530eca864205aa4254c3b2a189016a905350ec8a64205d9424d43b2298901765058114410a0c82a4062038007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xaec4ac6e8cca26ac4ca8826248640152f0c8a2461896014d3c32290985d74052031210c0c82a0891061054038007e04a) c4bZ)
 (c4bU 0x2b0e8cc68af02ac48ee8c644628a4601530ec846a2154d0254c3b2118a855340552f0c824a6156c4254bc32091a855b105530ec864a20e7c2254c3b2190a839f085841202c82a1092062051038007e0c9) c4bZ)
 (c4bU 0x2b32b9c2231918ba3b1ab2112098a9004d3c31a2908487405530eca864210aa8154c3b2a1908476905809221141090c8261052038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xc8480ca8ace26eaaec46a62426c481809411221140c82a4092060438007e00a) c4bZ)
 (c4bU 0xe0c2a4ca8c270ea246cae8642a64c81530ec8a624177c80d4bc32299085df103841421090c82a0490860850438007e04a) c4bZ)))
 (c4bU 0xea68ae8c68b0ceca282eb10e26c2c464401530ec8a64207fc8254c3b2298901ff20572f0c8a64207ba225cbc32298901ee88572f0ca864207c1425cbc32a18901f050556cf08a46205c12255b3c229098170485c031210c0a4091062038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc60ec8ca8e82aa8e46eaa4282664c18092111210c0c8294060850438007e00a) c4bZ)
 (c4bU 0xace4ca890ec6a2ce6aca84e82626440152f0c862a414e60254bc3218928539805350eca82640e45024d43b2a091839140552f0ca864212414254bc32a18904905052031410a0c82a4091062038007e0c9) c4bZ)
 (c4bU 0x64b0a86eca8a8d0c82e4ac6c28246401530eca846210650254c3b299208413109530eca8642103440d4c3b2299084089098112210c0c82a4061050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xa6ceca8ca4eaac26e84c428286640152f0c6a824194d0454c3b29a108601091821241102c82a0490862050438007e04a) c4bZ)
 (c4bU 0xe80ec60ca8ec864ea8cae2ac6486421c032111210c0a2094060848438007e00a) c4bZ))
 (c4bU 0x290ea48ceaf0c4270ec692ec6a464c2a801530eca86420b544454c3b2a11882d5109530eca84260b544154c3b2a190822b091530eca846208ac2254c3b2a109822b085350eca82640c82444d43b2a1890320909350eca86420c824154c3b228990320511530ec8a6240c814254c3b229908320505841421202c82a2064038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xeccacae86ea28ca86a8e862424640152f0c68a42187d0254c3b1aa1085c8609841203121090c82a2091050438007e04a) c4bZ)
 (c4bU 0x4caecb088ea2ec708ae8a6c682246401350eca862416c5044d43b2a09905b140952f0c86a42114c2454bc3219288453089530eca8264155a4454c3b2a1890556909821203140c82a0464052038007e0c9) c4bZ)
 (c4bU 0x2b293b32a39a1c0bb22aa3121098990054bc318aa104df405530eca864213228154bc329a1083dc6058092111210c0c8291050838007e069) (c4bN (c4bN c4bZ
 (c4bU 0x26e8ccae82eca86ea8a8c42466401821441203090c82a4090462050838007e00b) c4bZ)
 (c4bU 0x1b3b1a3b2a2b0bc229ab22a090919004d43b1922885fb1038094112210c0c82a1060850438007e02a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLRL : E19B.Tree :=
  c4bN c4bTRLRLL (c4bU 0x2824133b421bbb2a19aa3438a9a4b109891005cb3c00a9920a191172cf0026a48286425cb3c00992a0a1905530ec86a42017e0454c3b21928805f809530ec8642a017e014d43b1a29080b3411350ec684a202cd024d43b1a10a80b3405530eca8642046c4454c3b2a118811b109530eca8426046c4154c3b2a1908119103350ec8a2640122444d43b229890048909350ec8a64201224154c3b2a09900b4611530eca862402d18254c3b2a19080b46052210c0c82a4052038007e267) c4bTRLRLR

set_option maxRecDepth 100000 in
private def c4bTRLRRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x312433b2ba9c1a8bb941a98a0921304d43b211a886111038094112210c0c82a4060850438007e02a) c4bZ)
 (c4bU 0xace084c6ce64cc28eec84246a682a134f0ca824614422854bc322909850e891a41521082c0290860848438007e049) (c4bN c4bZ
 (c4bU 0x8cacca8c268acec6a6a2428446018112031410a0c82a4090460852038007e00b) c4bZ))
 (c4bU 0xc4ea8ea6cb0e866c8eeca2704e26824401530ec86a4208860454c3b219288221809530ec8642a0886014d3c31a29082a141134f0c684a20a85024d3c31a10a82a140552f0ca8642078a4454bc32a11881e290952f0ca8426078a414d43b229908250611350ec8a4620941824d43b2290982506052211030c0c82a4052038007e188) (c4bN (c4bN c4bZ
 (c4bU 0xcce8aace8ac2e847086e44682a26401530eca8642186a414d43b2291885dc5058114092031210c0c82a4062038007e04a) c4bZ)
 (c4bU 0x40bcaa32332ab8a3193b2921990929a004d43b2a109856d205350eca8642151c80cd3c32a109857310534f0ca8624153440d4c3b2990a0361085841420c82a0891061054038007e0a9) c4bZ))
 (c4bU 0xc82ea4ec70c8a2ec4e269090a66a428401530ec86a420a3d0454c3b21928828f409530ec8642a0a3d0154c3b21a908289111530ec864a20a244254c3b2190a8289105530eca826406da4454c3b2a18901b6909530eca864206da4154c3b2a1908194611530eca846206518254c3b2a10981946058212030c0c82a4052038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc4ca8ce6a6e2ca8cac488a2624640152f0ca684218f50254bc32298905f26098112031210c0c82a4090451038007e04a) c4bZ)
 (c4bU 0xacace68eace8a73042eae848426246c1350ec68a2414dc4154c3b1a290852d103350eca648210c24154c3b192a08418505821441209090c82a1062038007e089) c4bZ)
 (c4bU 0x2c6e48ecca8aec2e8ac8b06a84266401530eca628411b50254c3b29892046d405530ec862a4119c4254c3b218928467105530eca84260f228254c3b2a11883c8a058212030c0c8294062051038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x8caecaea6c2aa4cae64c4622864801811241120c82a0490862054038007e00a) c4bZ)
 (c4bU 0xca6e4aeca8e242ca28ad02864c86401c03211109084a2094064052038007e00a) c4bZ)))
 (c4bU 0xca0eac480c8ea642cee82d22708286464a152f0ca846206124254bc32a109818490552f0c8a46204a22254bc3229098128885350ec8a46206b1824d43b2290981ac60534f0c8a4620501224d3c3229098140485c032211110c0a4052038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe6a8ceac8e48c2ca486a428c26640134f0c48a6218c50254c3b2a19085eaa098112211030c0c8292061050438007e04a) c4bZ)
 (c4bU 0xe46aca6ae8ceac882ac4e6882c246401530ec648a210dd0254c3b1a9208531109530ec8a64214bc40d4c3b2298904046098112210c0c82a0494051038007e089) (c4bN c4bZ
 (c4bU 0xcac8ec64ee2a8a4e664282a486c1821441211102c82a0890460450838007e00b) c4bZ))
 (c4bU 0xc8ea6eca8ac4eca902ee84a426286401530eca846210050254c3b2992083f5109530eca86420fb440d4c3b2a19083fa9098112210c0c82a0461050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xa4f0acac882aac6e468c6c2248640134f0ca682419450454c3b29a1085c1091821203140c82a4090460450838007e04a) c4bZ)
 (c4bU 0x2b23b2ab91ab3b09321a989092218054bc32299085c11038112210c0c82a0492060850438007e02a) c4bZ))
 (c4bU 0x439aab9b032a1c313b0ac2b193a10891a054bc31a290831110952f0c68a240c444154bc31a290830f103530ec864a207ac2254c3b2190a81eb085530eca86240b728254c3b2a19082dca05530eca86240c098254c3b2a1908302605821441210c8291052038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x6ccaac68e6c4eac2e648428a28640152f0c6a84218e50254bc31a28905ca6098412111030a0c82a2090451038007e04a) c4bZ)
 (c4bU 0x201b38322bc2b3893b2bb2919288999204d3c32a118859f409530eca84620ddc2254bc3229908596a09811221140c8292064050438007e069) c4bZ)
 (c4bU 0xc02e4a8e8ec6aca2e26cec488a626440152f0c862a4134e0254bc32189284d3805350ec8a26411c5024d43b22891847140552f0c8a46213394254bc32290984ce5052031210c0c82a2094061038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x62e4cae24e2a86ae8c8a428664c18214112030c0c82a0894060450838007e00b) c4bZ)
 (c4bU 0x2c08e6ca2e8ce82cce68a8642446a134f0c68a4217ec4254c3b1a28905eea098114212030c0c8292060451038007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLRRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x26cecaac8e24ac8e64ac4a82866401350eca6824174d0454bc321a8906231118212030c0c82a0490864050438007e04a) c4bZ)
 (c4bU 0xa2ceca6eca8ea82c82eae6c864244601530ec86a4213cd0454c3b2192884f3409530ec86a42147c4454c3b21928851f109530eca846213828454c3b2a19084e0a098212030c0c8290462054038007e0c9) (c4bN c4bZ
 (c4bU 0xcc4ace8e2a6c4e6c8aa68242684018114092031210c0c82a0494062038007e00b) c4bZ))
 (c4bU 0x2382b13832a1b2a43929abb209319a10854bb42289903aa885350ec8a2640d51814d3c32a0990354505c03241121088a2094049038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xac8ec6e8a8a4ec62a4c8428626a40152f0c6a84217750254bc31aa108614609841221103090c82a0492051038007e04a) c4bZ)
 (c4bU 0xc406e80c6a68ece82cc8e46a826244a1530eca864214f42254c3b2a189053d08552f0ca864216224254bc32a1890588905350ec8a6421591824d43b229890564605821441211102c82a4052038007e0c9) c4bZ))
 (c4bU 0x20cae0506f08b08a2cec90ac8e48642a46152f0ca86420aec4454bc32a11882bb10952f0ca84260aec4154c3b2a19081bd091530eca846206f42254c3b2a10981bd085350eca82640a9a844d43b2a18902a6a09350eca86420a9a8154c3b2289902a6611530ec8a6240a998254c3b2299082a6605841421202c8292054038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x68e4cc6ea8a26ea50ca68a8c2426401530ec8a64217fa414d43b2a19085fe505841421203109090c82a2064038007e04a) c4bZ)
 (c4bU 0x8ad0e664eeca68ca2cce684242a84601530eca2486156e0254c3b2891a055b805350eca4286156d024d43b2909a055b405530eca648212742254c3b2990a049d085241102c82a2091061052038007e0c9) c4bZ)
 (c4bU 0xc042e0ca70e8e6c2e2ad0c4a8a6244681530ec68a42126d0454c3b1a128849b40952f0c86a42125c4454bc3219288497109530eca8462123a8454c3b2a190848ea098212030c0c8290464052038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x84ca08c6ae2ce8ae84ac6ac2284461530eca862417f42154bc32a190864a505811441203120c82a4090862038007e04a) c4bZ)
 (c4bU 0x3832a2b31a1baa389ba299890a112b054c3b2a19085ed1038112210c0c82a0890461052038007e02a) c4bZ)))
 (c4bU 0xca2eec4a8aec70c4a22e8aa86c86426401530eca864209550454c3b2a1188255409530eca842609550154c3b21a908253111530ec864a2094c4254c3b2190a8253105530eca826409328454c3b2a189024ca09530eca864209328154c3b2a1908162611530eca846205898254c3b2a10981626058212030c0c8294052038007e188) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x6cae8cca84c2eca84c68482a266401809241121090c8294061050438007e00a) c4bZ)
 (c4bU 0xae8ae4caca8c4c28ae86424c86620134f0ca826413fa284d43b2298904fc891a41521082c0290460848438007e049) c4bZ)
 (c4bU 0x32ac23bb2a41a8b2892438a18a191b10054c33aa190841a885530eca82640f49414d43b22899034e485c03241121088a1094062038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x3832a3222993c0b2ab1399908a931a054c3b2a1908659103821441210c82a0890460450838007e02a) c4bZ)
 (c4bU 0xacaec8ca862ceac8ca866824244601809221141090c8290464052038007e00a) c4bZ))
 (c4bU 0xca0ca8c090ea6502e4e82cc2e70286464a152d0e8a4620cf22254b43a2909833c885530ec8a46206418254c3b22909819060552f0ca846205714254bc32a109815c50552f0c8a46205492254bc3229098152485c032211110c0a4092038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc0d060ca82ce66acea6ce86a2424481811409221141084c82a4052038007e00a) c4bZ)
 (c4bU 0x2823b1c33932a28ba2b2b993108a1990054c3b2290985a5805350eca84261665014d43b2290984bd085241120c82a2094060851038007e069) c4bZ)
 (c4bU 0xbb2b4032a38ab432b9abc1a190991204d43b1920a84f1205350ec86a24139c80d4bc31a28904f510534f0c86a2413cc40cd43b2a190836e5058114210c0c82a4092060838007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xccace6aa8ce246a4c8482a6268401811441221103088c82a4092060438007e00b) c4bZ)
 (c4bU 0xe02cae6ca902eac2eae6c8642a44681350ec6a428170d0154c3b2989206051058212030c0c82a1090862051038007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRLRR : E19B.Tree :=
  c4bN c4bTRLRRL (c4bU 0x100ea2c8c86eec8304af026caec4462a648134f0c6a824060d044d3c31a8a10183409530ec6a84206048454c3b1a9208181209530ec8a64205fc80d4bc31aa10818911152f0c6a48206244254bc3229908187103530eca842605ea8454c3b2a091817aa098410a0c8290460452038007e148) c4bTRLRRR

set_option maxRecDepth 100000 in
private def c4bTRLR : E19B.Tree :=
  c4bN c4bTRLRL (c4bU 0x28b9a44b29ba3b28b9b43293a1329909218054bc32109a80df84152f0c4826a037e0854bc310a1a80df811350ec8642a02f4904d43b1a10a80bd221350ec6482a02f4844d43b2190a80b720334f0c8642a0404504d3c31a10a810112134f0c6482a0404444d3c32190a80ff10334f0c8642a00c4304d3c31a10a80310a134f0c6482a00c42454bc3121a880f664152f0c846a203d98854bc32192880f6611404c82a0890450838007e227) c4bTRLRR

set_option maxRecDepth 100000 in
private def c4bTRL : E19B.Tree :=
  c4bN c4bTRLL (c4bU 0xa2c6e9306eca8c4e4ad0f082a906a4248601750ce86402a286905d4339a100a8a1a21750ce64802a2868454c3b2990a0039841530ec6a42800e60854c3b1928a0039811350eca64280155104d43b1a90a0055421350ec64a2801550454c3b2990a007b241530ec6a42801ec8854c3b1928a007b211530ec8642a01dc80d4bc32990a00a714152f0c6a428029c4854bc31928a00a711152f0c8642a029440d4c3b1aa10804ca41530eca684201328854c3b2a190804ca11084c8290860850438007e287) c4bTRLR

set_option maxRecDepth 100000 in
private def c4bTRRLLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x29ba3aab23a2a38b1baa309091990054bc322990860d1038112410a0c82a0892060451038007e02a) c4bZ)
 (c4bU 0xcb086ec8aea4ac48e2c6ac8242648601530ec8a24610fe014d43b228918387405530ec8a42612ac4154c3b2299084951032410a0c82a0891061052038007e089) (c4bN c4bZ
 (c4bU 0xac6ac488c2a488c6a862424ca6018112031210c0c82a0490861050438007e00b) c4bZ))
 (c4bU 0xf06c8ca8d306a4a6ce24eaa6e828424601530eca86420d060254c3b2a1890341805350eca864204ed024d43b2a189013b405530ec8a64207298254c3b2298901ca60552f0ca864207294254bc32a18901ca505241121090c82a2094038007e108) (c4bN (c4bN c4bZ
 (c4bU 0xe8caa86ec8c4e6c24a8c42a626840152f0c46a8218a50254c3b29a1085d4609821241103090c82a0491050438007e04a) c4bZ)
 (c4bU 0xa6c8f0ca6ecc64e82c8e4ca42286a401350ec86a24166d0454bc31aa10856f11152f0c8a624152440d4c3b1a290835f091841220c82a0490860852038007e089) c4bZ))
 (c4bU 0x6ecaac8e4f0ca902e864d0ea868242640152f0c86a4208be0454bc321928822f80952f0c8642a08be014d3c31a290827141134f0c684a209c5024d3c31a10a8271405530eca864209b24454c3b2a118826c909530eca842609b2414d43b229908268511350ec8a46209a1424d43b2290982685052031210c0c82a4062038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xcc66cb0e8ec4aea62c84aa428628401530eca846218798154bc32a11886365058094112211030c0c82a4092038007e04a) c4bZ)
 (c4bU 0xca0ca490ae6e4d0ce288c6e8264264a1530eca684215050254c3b29a090541405530ec8a62412ba4254c3b2299084ae90552f0c8a62411998254bc32299084666058112211030c0c82a4051038007e0c9) c4bZ)
 (c4bU 0x1323b29aa343b0a8ba3338940a29991005cc33aa190838a88534f0c8a2640f514154c3b2a11883b0485c032091210c0a1094062038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xacce0ca86cee2c4c84e646282864a1809441221110c82a4092060438007e00a) c4bZ)
 (c4bU 0x26cecaca84e2ca8e6e4a4a82866401530eca862417650454bc321a8905d71118212030c0c82a0494060850438007e04a) c4bZ)))
 (c4bU 0x402b21b9ab1aa39312c398a321a890a130054c3b1aa1081d1811530ec6a4820746024d43b229908135411350ec8a46204d50254bc32a18901d511152f0ca826407544254bc32a10981d3103530eca846207398454c3b2a19081ce6092410a0c82a0494050438007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xecace4e8a8c6ea2c648e624a28460134f0c4a86218a50254c3b2a1890622a098112411030a0c8290460452038007e04a) c4bZ)
 (c4bU 0x4c0a4ce8caaec4e6c3104c6682a26481350ec62a84149c414d3c3192288525103530eca864213c28154c3b129a084b4905809421241090c8261050838007e089) (c4bN c4bZ
 (c4bU 0xccaace6e284c6eca4848a262684018114212031090c0c82a2094060438007e00b) c4bZ))
 (c4bU 0xace606acac88e6ae2908ae68242446c1530eca46820f7d0254bc32a11883dd10952f0ca86420f6c40d4c3b2a19083baa098112210c0c8292060451038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xcac4e8ceae2ca8ec6c4868642a264018214112051090c0c82a4052038007e00a) c4bZ)
 (c4bU 0x31b2ba1b42910a32b1baa1ba2890990054bc31a289048740552f0ca648213a98154c3b192a084d4505809221141090c82a1092038007e069) c4bZ))
 (c4bU 0x2b9b24232bb2a3932ba0b3211a9089990054c3b29a1082e1411530eca64820b850254c3b1aa1082e7111530ec6a4820b9c4254c3b2299082e5103530ec68a4206342454c3b1a128818d089530eca84620bba8454c3b2a19082eea09841220c8292064050438007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x6cc88aec66caee2aa6e8a28424640152f0c6a842173d0254bc32a18905e46098112211030c0c82a0492051038007e04a) c4bZ)
 (c4bU 0xe06ac0ac8cae4c8c830ce4864822664a134f0c8a462163c424d3c3229890589103530eca84621144224d43b229908574a09821441210c8294062050438007e089) c4bZ)
 (c4bU 0x100ca68ec8a46ee48ea268ca624264c801530ec8a2460e86014d43b2290983a1405530eca624812dc4154c3b2a190849d1032410a0c82a1090860851038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x28acca8c42a2848ca4ac628664018112031410a0c82a2090864050438007e00b) c4bZ)
 (c4bU 0x2c4eeac8ae2c8acea4e88a62466401530eca684217c50454bc321a8905f31118212030c0c82a4090460852038007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRLLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xcecea8ca8a86ee2cac4662a824460134f0c8a462186d0254bc32a1890614a098112411030a0c8294060452038007e04a) c4bZ)
 (c4bU 0xae8aec0ca848ec2ec70ce644628264a1530eca6284145c4154c3b299208515103350eca684211fa4154c3b29a10839a6058114212090c0c82a4050838007e089) (c4bN c4bZ
 (c4bU 0xc6ad0e8ca4c286a4c42a828664018112411030a0c82a0490862050438007e00b) c4bZ))
 (c4bU 0x3a1032983aa29ba2a3393ab0b192118854b43aa109836b105730ce8a2460daa814dbb42a109835a485c032110c09088a064052038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcca0cae68e4c2ea70cae484a2626481530ec8a46219118154bc32291886485058094412031110a0c82a4092038007e04a) c4bZ)
 (c4bU 0xce2508aecca28d062aeac46868a246401350ec8a6241624444d43b228990589109530ec86a42117c2454c3b21928845f089530eca8246153a4454c3b2a109854e909821441202c82a4060452038007e0c9) c4bZ))
 (c4bU 0x40aa33a312bb1acc0abb1c23929189a1005d33c0a990229592174cf026a408a56445d33c099282295909530eca8642061e0854c3b29a108187811530eca6482061e024d43b22990820f421350ec86a42083d044d43b21928820f409350eca8426096c484d43b29209825b111350eca4286096c424d43b2899201b4921350eca624806d2444d43b2990a01b49092030c0c82a0464050438007e1e8) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa04cec8eca82caca8e4a882626446012211110c0c82a0894060452038007e00a) c4bZ)
 (c4bU 0xc28e8eca6caea2c4ec8ae6446a26480134f0c8a6241575044d3c322899055d40952f0c86a420f5c2454bc32192883d7089530eca8462155a8454c3b2a1908556a09821203140c8290464052038007e0c9) c4bZ)
 (c4bU 0x3389b2832a38b2c289391b3a128919a04d43b11a8a047b205350ec68a2411d480cd3c31a289048310534f0c68a2411f440d4c3b2299083cc5058214110c0c82a0894062038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xa6cececa8c24a8cec6844822a66401811221140c82a4092060450838007e00a) c4bZ)
 (c4bU 0xae6ceae8aae2c4ca4a8c4826284601809221141090c8290460452038007e00a) c4bZ)))
 (c4bU 0xbb2b3aa2b3a1a10bc3b2a2b1911a099004d43b299208233409350eca642808cd0154c3b299208231109530eca642808c44154c3b2a190822f103530eca862407da8254c3b2a19081f6a05530ec6a82404a98254c3b1aa10812a6058412110a0c8292051038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe2c690caae2a26f0ec4aa8c6246481350ec86a4218cc4254c3b2a18905f09098114212030c0c82a4060451038007e04a) c4bZ)
 (c4bU 0xca0c4aaec8f0846a82e8ae68624264c134f0c68a4214dc4154bc31a2908535103530eca864210da8154c3b2a1908414605821441209090c8291052038007e089) c4bZ)
 (c4bU 0xa48e8ea6ca90e6a82ec48cac26244601530ec648a210550254bc32a118841310952f0c8a642104440d4c3b229908404a098112210c0c8294060451038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x4cca08c6e8aea8286ea48a262644c1530eca842618ac2154c3b2a1890654505821441211102c82a0894062038007e04a) c4bZ)
 (c4bU 0x33a2ab32a32928a3a2939098a1990054bc32298905c91038112210c0c82a4092060850438007e02a) c4bZ))
 (c4bU 0x3aa302a339b2b13ac38b232c211188a1184d43b29218832b109350eca48260cac414d43b29a108329103530ec684a206cc2254c3b1a10a81b3085530ec8a6240c5a8254c3b229908316a05350ec8a6240bb2424d43b2299082ec905841421210c8264051038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc6c8a6ce8c86e2ac870aa28424640152f0c6a842186d0254bc31a28905c46098412111030a0c82a0492051038007e04a) c4bZ)
 (c4bU 0xa6f0a8ceca8c48ec2ae846c42826640134f0c8a62416b5044d3c32289905ad409530ec86a4211642454c3b21928845908952f0ca826415528454bc32a1890554a09821241102c8294062050438007e0c9) c4bZ)
 (c4bU 0x392b2b2032a1c3a18b3ba310a189912854bc32918a04db80534f0c6a82411e5014d3c32298904c25052111210c0c82a0894062038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xe84aac8ca28aca84cc42628664018112031210c0c82a2090861050438007e00b) c4bZ)
 (c4bU 0x626e8ccaa2e2aed06ceaa8c4246481350ec68a4217fc4254c3b1aa0905e89098114212030c0c82a2061050438007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRLL : E19B.Tree :=
  c4bN c4bTRRLLL (c4bU 0x2143b2aba439ac221bb09b2c3a32998891004db3c0829920b151136cf0206a482c5424db3c08192a0b1505350ec68a42039d044d43b1a12880e7409350ec6842a039d0154bc321a90810b11152f0c864a2042c4254bc32190a810b10552f0ca8642042440d4c3b21a90808b091530ec864a2022c2254c3b2190a808b085530eca826403f28454c3b2a18900fca09530eca864203f28154c3b2289900c4511530ec8a62403114254c3b2299080c4505821240c8294062038007e267) c4bTRRLLR

set_option maxRecDepth 100000 in
private def c4bTRRLRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x3103b1b29c3a320b933a2a098911a84d3c31aa108613103821441209090c8291060452038007e02a) c4bZ)
 (c4bU 0xace6caace686c4ee82ca46c428286401530eca648211250254c3b21298850b109530ec86a42141440d4c3b1aa1083866098412110a0c82a0492050438007e089) (c4bN c4bZ
 (c4bU 0x6ccaca8c24a8c46ca4a2828664018112031410a0c82a4090462050838007e00b) c4bZ))
 (c4bU 0xa8c6e0ec6c8a6e488ca26e2c42a86401530eca86402a0c2154c3b2a1908283083530eca86420d1b0154c3b2a1900b46c03921640a1088850849038007e088) (c4bN (c4bN c4bZ
 (c4bU 0xc0ae60ca84eaceac2ec844628a2846152f0ca846218e2414d43b2299085da6058094112211030c0c82a4052038007e04a) c4bZ)
 (c4bU 0x30120bc1b32c3898b9b43b1a2989221284d43b2a0918575205350eca8264153c80d4bc322909857510552f0c8a624153c40d4bc32290983bd085841420c82a0892064051038007e0a9) c4bZ))
 (c4bU 0x328ba93b22bb1bb20b8a94321aa190990055b3c08299221b51156cf0206a4886d4255b3c08192a21b505350ec6a8420a1d044d43b1a9208287409350ec6a4280a1d0154bc329a10828511152f0ca64820a144254bc32990a0285105530eca826408728454c3b2a189021ca09530eca864208728154c3b2a1908198511530eca846206614254c3b2a10981985058212030c0c8294062038007e1e8) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe0ca4ca68cea8cc2a4a6c2682486401530ec8a426188e014d43b2289185d54052211030c0c82a0891061054038007e04a) c4bZ)
 (c4bU 0xc8a0e6cea4a82ca46cca4426826801530eca8462141b0454c3b2a1908506c09a215410829028846044a038007e049) c4bZ)
 (c4bU 0x2ec40c6eca90e2ea870e84a8a62464c1530eca628411950254c3b29892046540552f0ca6284118c4254bc3298920463105530eca84260f124254c3b2a11883c49058212030c0c82a4061052038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xceacaa8eca6ee42cae6484628286401811441221108c82a4090460438007e00a) c4bZ)
 (c4bU 0x32ba82ba123b218bb399118a09b12854bc311a2885dd103821441209090c82a0490851038007e02a) c4bZ)))
 (c4bU 0xce290aca8ea6cb042e2a6cc84a4626840136ed024a60885d844dbb4091a8221760952f0c8a624060d0454bc3228990183409530eca864208548454c3b2a1188215209530eca8642084c80d4bc322990821111152f0c8a46208444254bc32a190820f10352f0ca824604998454bc32a10981266098410a0c82a0492050438007e188) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc6c68eca826ae8caca86a8242446018092111210c0c8290460851038007e00a) c4bZ)
 (c4bU 0xc30ae40c8eec2a6c2aee46c864a2648152f0ca864214b44254bc32a189052d105350ec68a2410ca824d43b1a2908432a05530eca682410398254c3b29a10840e6058214112030c0c8294052038007e0c9) (c4bN c4bZ
 (c4bU 0xe6e8caec828ece468a82c24664a1821441211102c82a0494062050838007e00b) c4bZ))
 (c4bU 0x32938232832a0b3ba0b438920a191992854c3b2a091834d085730eca82460ff2414dc3b2a189037e485c03221140a408a060851038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x84ce6ec8ae2ca8ce4ca6a62284460134f0c8a642193d0454bc321a8905eb091821203140c82a4090460852038007e04a) c4bZ)
 (c4bU 0x4a0ca80ce8ae84acee8ca2c86644621c03221141090a0888464052038007e00a) c4bZ))
 (c4bU 0xc84e4ecacb068ea8702ece86a462a2840152f0ca86420c3d0454bc32a118830f40952f0ca84260c3d0154c3b21a9081e7091530ec864a2079c2254c3b2190a81e7085530eca82640bc28454c3b2a18902f0a09530eca86420bc28154c3b2a099030a611530eca86240c298254c3b2a190830a605821241102c8294052038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xeacec0ca686ae4e2ae4a842862864c18212091110c0c82a4090850438007e00a) c4bZ)
 (c4bU 0x4e68c4eae6ca286ec50ec68aa8c226401530eca846212e42254c3b2a10984b9085530ec8a642160a4254c3b229890582905350eca86421609424d43b2a1890582505841421203110c82a2064038007e0c9) c4bZ)
 (c4bU 0x3822b3292b9b238aa133b2299890a190054bc31298a04cd80534f0c86a240e95014d3c32a19084a05052111410a0c82a4090860838007e069) (c4bN (c4bN c4bZ
 (c4bU 0xc4caac86ec8c24a6c62a828446018112411030a0c82a0492060850438007e00b) c4bZ)
 (c4bU 0xa6ca8e0ca82cee282f08628c44664a1c032411110a0a0894062050438007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRLRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x3392b242b1a3b28a393219a0a8911804d3c3192a0861b103821441209090c8290860451038007e02a) c4bZ)
 (c4bU 0x2caea8f08eaa2cc690e8a6c684246401530ec86a42139d0454c3b2192884e740952f0c86a4214744454bc321928851d109530eca8264123a4454c3b2a189048e9098212030c0c82a0464052038007e0c9) (c4bN c4bZ
 (c4bU 0xeae0ca8caee6c2ae64862ac2644818114412091030a0c82a0494062038007e00b) c4bZ))
 (c4bU 0xac8eeca8a4e8a4cec26c86a624246801350eca48620e9d0254c3b1a12883a510952f0c8a6420e8c40d4c3b2a189035ea098112210c0c8290460452038007e089) (c4bN (c4bN c4bZ
 (c4bU 0xc04eacb08ec2e6a50eca686a2426481530eca86421872414d43b2299086125058214112031090c0c82a4062038007e04a) c4bZ)
 (c4bU 0x2b012b02b23a1aba8a3aa1921890993054c3b2a19084fb085530eca864215c2814d3c32299085ae505821411241108c8294062038007e069) c4bZ))
 (c4bU 0x80ac50e0e6acca8ecb026ecc4ea2624648172cf002a648a4e445cb3c009a9229390972d0e02648aa564154c3b2a1908131811530eca846204c6024d43b1a290829f411350ec684a20a7d024d43b22989025f111350ec8a264097c424d43b229098251103350ec8a2640722444d43b2298901c89092210c0c82a4060452038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x3282b1b2b3990ba33b1221098921a84d3c31a2908645103821441209090c8290461052038007e02a) c4bZ)
 (c4bU 0x60ea430caeae862a2ca846cac8284460152f0ca864215660854bc329a10855981134f0ca86421525084d3c329a108549411350eca82461234284d43b28a11848d091241102c82a0494060850438007e0c9) c4bZ)
 (c4bU 0x1002ec4a8acae62ceca8ea4e6682468401530eca28640e060454c3b289a10381809350eca286410e5044d43b289a1043940934f0ca68241254444d3c3298a104951092030c0c82a4092062050438007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xcaac0ca8ce2e64d048e664822486a1530eca6428178c214d3c329a108650505821411203140c82a4090860838007e04a) c4bZ)
 (c4bU 0xea0ae80ca82ec8c2ee2c828464664a1c032111210c0a4090862048438007e00a) c4bZ)))
 (c4bU 0x4c4d0e8ac90ae6c2ae270830a4e28a66401530ec8a46208324254c3b22909820c905530cea846207fa2254c33aa10981fe885350ec8a46207f9424d43b2290981fe505350cea84620831224d433aa109820c485c032111210c0a2064038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xa2e6ce8ca284ec8308ec448c62a6401350ec68a4218ec4254c3b2298905f6909841421203090c82a2060451038007e04a) c4bZ)
 (c4bU 0x82cecace86a6e26ea30ae866a428440156cf040a2693fd4455b3c100a9a4ff509350ec68a42109d044d43b1a128842740952f0c86a4214bc4454bc321928852f109530eca846210194454c3b2a19084065098212030c0c82a4090462038007e109) c4bZ)
 (c4bU 0xc4ae0ca8ca8ec6882f0e4c66282446a1530ec648a210d50254bc31a128842f109530ec8a642109440d4c3b2a1908422a098112210c0c8292060454038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x2b1bc1b32bb13a0b213a9a108a921804d43b229890655103821441210c82a4090460852038007e02a) c4bZ)
 (c4bU 0xc6a8ceca8ec2a28d0682e28a4644601c032411110a0a0894060452038007e00a) c4bZ))
 (c4bU 0x1b392c031aaa3233c30ba3c11a2089192854c3b21a908317411530ec864a20c5d0254c3b1a29082bd111530ec684a20af44254bc32299082a5103530ec68a42051c2454c3b1a1288147089530eca82640b8a4454c3b2a18902e2909841220c82a0464052038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xb3b2b1ba0a3ab3aa2a39a29909190054bc31a2908647103841421209090c82a2091050438007e02a) c4bZ)
 (c4bU 0x301ba143a9b2a32a18b2923b0a892190054bc32a0918597805350ec8a426165d014d43b2290984bf085241120c82a0894062051038007e069) c4bZ)
 (c4bU 0x18bb32b2a39b238baa41a3b2290991004db3c099202ced509350ec864a210b50254bc3211a884eb10952f0ca684213a440d4c3b1aa0903645098412110a0c82a2091060438007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xc68cac8ca28ea6ca8a82424664018112031410a0c82a0892061050438007e00b) c4bZ)
 (c4bU 0xce6ecaca8a4c2ceae48a42862864018092111210c0c82a0460850438007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRLR : E19B.Tree :=
  c4bN c4bTRRLRL (c4bU 0xad0e2406acca8c2f10e26ae4ca86246481350eca862405ad044d43b2a099016b409530ec6a84205a48454c3b1a9208169209530ec8a426059c80d4bc31aa10816511152f0c6a48205944254bc3229098163103530eca846205824454c3b2a19081609098410a0c82a2064050438007e148) c4bTRRLRR

set_option maxRecDepth 100000 in
private def c4bTRRL : E19B.Tree :=
  c4bN c4bTRRLL (c4bU 0x3228bc4b21042b09c30b9c22ac3b1990aa1054c3b2a19080eb211530eca846203ac8254c3b2a10980eb205530eca864203a480d4bc32a19080bf11152f0ca846202fc4254bc32a10980bf10552f0ca864202e440d4c3b2a1908061091530eca846201842254c3b2a1098061085530ec8a64203824454c3b2291880e0909530ec8a4260382414d43b2a19080e0511350eca84620381424d43b2a10980e0505841420c82a2064038007e227) c4bTRRLR

set_option maxRecDepth 100000 in
private def c4bTRRRLL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc60c6aca8aed06a2f04c82ea246481350ec84a6218450254c3b2299086089098112211030c0c82a4061050438007e04a) c4bZ)
 (c4bU 0x2b3b2a2b41b930ab89b10a2c0921992005cc33aa091837088552f0ca84620dd1414d433a2899035a485c032091410a0a4091062038007e069) (c4bN c4bZ
 (c4bU 0x4ccaca88c28ac4ca88a2624664018112031210c0c82a4090861050438007e00b) c4bZ))
 (c4bU 0xb06e690eca9302aecca4ec92464822460134f0c8a6420ca5044d3c322918832940934f0c8a4260ca50154bc321a9081af09152f0c864a206bc2254bc32190a81af085530eca82640ba28454c3b2a18902e8a09530eca86420ba28154c3b2a09902a4911530eca86240a924254c3b2a19082a4905821203140c8264052038007e188) (c4bN (c4bN c4bZ
 (c4bU 0xa6ccaac8a4cac82c6a4288626401941621082c04a1088850249038007e00a) c4bZ)
 (c4bU 0x3b19031aab22bb3b099c29320a8919204d43b1229885bb409530ec684a20f742254c3b2a190858a909811241120c82a2061050438007e069) c4bZ))
 (c4bU 0xe0c2ae70c0ae90c2a702a6cca6e86424481530ec648a20a048254c3b1920a8281205530ec86a4209ec80cd3c311a28828110934f0c4682a0a04414d3c31a290827b10352f0ca8642063a4254bc32a189018e905350ec8a6420639824d43b22989018e605821441090c82a4052038007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe0ca8c8a64cc48ac2ae86264264a80152f0ca824616fe014d3c32a09185c14052411030a0c82a0891061054038007e04a) c4bZ)
 (c4bU 0xcae7080ca6ea470a62c4eca48262c48134f0c486a215144154c3b1a9208543103350ec4a86211ba4154c3b21a90847a605811421241088c82a2050838007e089) c4bZ)
 (c4bU 0xac8e8caeac8e4ca8e2c48ea426266401530eca468211750254c3b29920845b109530eca8642116440d4c3b2a19083b6a098112210c0c8292061050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xace6ca8ca4eaa2c46e8c4282866401811241120c82a0490861050438007e00a) c4bZ)
 (c4bU 0x6e8ecaca84e2c8acac464a2826640134f0ca8462176d0254c3b2a19085caa098112031410a0c8292064050438007e04a) c4bZ)))
 (c4bU 0xa2ce6930ca84cea4ec2ea868ca42648601530eca246805ee1054c3b0a91a017b82134f0ca4268049d104d3c31289a0127421530eca246808149054c3b0a91a0205221530ec4268a080c80cd3c32909a01bf14134f0c4a26806fc484d3c3190a281b5103084c82a1090860850438007e148) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x32bab9332932ba0c19b2a218909a1004d43b121a88627103841411221088c82a0460850438007e02a) c4bZ)
 (c4bU 0xe0a2cca0c68aac2eec2ab06e864246481350ec68a4210cd044d43b1a1288433409530ec86a4214a44454c3b219288529109530eca846210098454c3b2a19084026098212030c0c82a0494052038007e0c9) (c4bN c4bZ
 (c4bU 0x6cc8cace4ce30e6a4482a2a66481811441221102c82a4092060450838007e00b) c4bZ))
 (c4bU 0xe0a2c064ec8aa2ece24cac6e8642a4681530eca68420fbd0454c3b2992083ef40952f0ca68420fb44454bc32992083ed109530eca84260faa8454c3b2a09183eaa098212030c0c8290460452038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0x290ec8aca62ea8ceeac4646a2c6840134f0ca6482195c4254c3b2a11885c3089821441202c82a4091061050438007e04a) c4bZ)
 (c4bU 0xae0ac80ca8e2c2c8e2ec828644664a1c03221141090a408a060850438007e00a) c4bZ))
 (c4bU 0x29b14381ab32a3a1ab8a44213aa08911b054c3b21a908303411530ec864a20c0d0254bc31a290830d11152f0c684a20c344254c3b22990830b103530ec68a4205142454c3b1a1288145089530eca84620c028454c3b2a1908300a09841220c8292060454038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc8cac8a6e284ea6cc84a4a262684018212091110c0c82a0490850438007e00a) c4bZ)
 (c4bU 0x2834391b9b32a28b31aaa11ba0892190054bc32a109856f80534f0ca842615fd0154c3b2990a04a1085241120c82a0891061054038007e069) c4bZ)
 (c4bU 0xc6aeca6eac8ae8c82ea8ae6824246401530eca46820df50254c3b2992084c9109530eca8642131440d4c3b2a18903ba6098112210c0c82a0492051038007e089) (c4bN (c4bN c4bZ
 (c4bU 0x26e8ace2cc2aee6cac8a42466481821441203090c82a4091060850438007e00b) c4bZ)
 (c4bU 0xc0e28e8cae2702c8ee86ca6424684a1350eca684217dc80d4bc31aa0905f11038414110a0c82a0892064050438007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRRLR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xb932b9b298b2b9a43921a1ab0921004d43b11aa0861f103841421209090c82a0461050838007e02a) c4bZ)
 (c4bU 0xca70c4cae8c6f30ea24ec6a86242a481530eca862412ec4154c3b2a190849f103350ec64a820fa24154c3b11aa083e8505841421209090c82a2064038007e089) (c4bN c4bZ
 (c4bU 0xcc408cae2a6a4eae68a68242684c1821441203109090c82a0494062038007e00b) c4bZ))
 (c4bU 0x142ab3a0329bb2aa3b39b1409a11a1084d3c32a0918397105730eca82460d5a214dc33a29098352485c032090c0a4092062051038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xcace48ecaa8cd0e62c8468624a26401530eca84621882414d43b2299086105058214112091030c0c82a4062038007e04a) c4bZ)
 (c4bU 0x28843b23232c20b9439a9a41190929a3054c3b228918579205530ec8a462154c80d4bc322909857910552f0c8a642154c40d4c3b2a10983a9085841420c82a0891061050838007e0a9) c4bZ))
 (c4bU 0xbb22b13b3aa198b43a194a43a9a90a10055b3c08299229b51156cf0206a48a6d4255b3c08192a29b505530eca86420a5d0454c3b2a1188297409530eca84260a5d0154bc329a10826111152f0ca648209844254bc32990a0261105530eca826409d24454c3b2a1890274909530eca864209d24154c3b2a1908166511530eca846205994254c3b2a10981665058212030c0c82a4062038007e1e8) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x4ccae6c8a8c2ea684ac88a26246401350ec4a86219150254c3b2a18906429098112031410a0c82a0461052038007e04a) c4bZ)
 (c4bU 0xca2f0eac8c6c482e82ae864c48626a40134f0c8a6241594444d3c3228990565109530ec86a42113c2454c3b21928844f089350ec8a642153a844d43b22918854ea09821441202c8294062050438007e0c9) c4bZ)
 (c4bU 0x3123ab2b1c23b0ac0a34109b8a1a9910054c33aa19083ce885530eca84620f514154c33aa1188356485c032411090a0a1094062038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xaecaece8aca26a4eec8464682268401530eca862418c42154bc32a190864e505811441203120c82a0894062038007e04a) c4bZ)
 (c4bU 0xaece6b08ca824cea8e8a484c2626401805409241121090c82a2094038007e00a) c4bZ)))
 (c4bU 0x2a33c23b12ab3b1929c38b32299890a10054c3b299208245409530eca642809150154bc329920824310952f0ca6428090c4154bc32a1908241103530eca862408da8254c3b2a1908236a05530eca8624070a4254c3b2a19081c29058112410a0c8262051038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc20ca8c6e24cae2c4ce6486a26a48134f0c86a4218d4424d43b1a29085f6a098114212030c0c8294061050438007e04a) c4bZ)
 (c4bU 0xa2ceca8d08e6c2aa82e8a6c86426440152f0c862a413960254bc32189284e580534f0c8a2641095024d3c322891842540534f0c8a4621241424d3c32290984905052031210c0c82a4091062038007e0c9) c4bZ)
 (c4bU 0x3282a3033a9a0b1ba0bb438a0a191192854b43aa091841a905530eca84620d398154bb42a118839c485c03221141088a4089052038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x29c3b32b2ba90a33b23a91208a199004d43b29a108657103821441210c82a0894060450838007e02a) c4bZ)
 (c4bU 0x2b89b932a0920a33a329a310a9990054bc32298905c51038112210c0c82a0494060852038007e02a) c4bZ))
 (c4bU 0x4ec2c70e0a8cec30e2a910c8ea86a2446134f0c8a6420ce4444d3c322918833910934f0c8a4260ce44154c3b21a90827b091530ec864a209ec2254c3b2190a827b085350ec8a2640ab2444d43b2298902ac909350ec8a6420ab24154c3b2a0990324611530eca86240c918254c3b2a1908324605821441202c82a4052038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xca8c28cac4882caac2426a686401921641082c04a1088850849038007e00a) c4bZ)
 (c4bU 0xe0a8cec0ac8e6a4902a6a84e4622864c152f0c48a6216cc4254bc31a28905b1103530ec684a2115c2254c3b2a190859c609841421210c82a2091050438007e089) c4bZ)
 (c4bU 0x230b9c2322b338aba8a31a2a9099118054bc322989036f411530ec68a42138c8454c3b2299084e120352f0c68a24128c4454bc322989048f1038410a0c82a0890464052038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0xcaace46c842caa68c8264264a8018112211030c0c82a0890461052038007e00b) c4bZ)
 (c4bU 0xea6eca8acc4aa8e24a8c42c6286401350ec84a62180d0254c3b2299086009098112211030c0c82a0461050438007e04a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRRL : E19B.Tree :=
  c4bN c4bTRRRLL (c4bU 0x290f0ca6844eca690ecaeca66a42ec064228172f0ca86420482445cbc32a118812090972f0ca84260482415cbc32a1081920903370ec8a6420481844dc3b229188120609370ec8a4260481814dc3b229081920603c81221140a4052038007e107) c4bTRRRLR

set_option maxRecDepth 100000 in
private def c4bTRRRRL : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x8cca8ea6cec26c82ee28a2a46468401c03211141088a049206404a038007e00a) c4bZ)
 (c4bU 0xb13a333a9a30ab9a2c213b2a189910055b3c10289a51151156cf0402a69445424db3c1810a2d13505350ec68a4211d5044d43b1a128847540952f0c86a4212bc4454bc32192884af109530eca84620f214454c3b2a19083c85098212030c0c82a0494062038007e129) (c4bN c4bZ
 (c4bU 0xccac8ea2c8a68eca8686a242644018214112031090c0c82a4090462038007e00b) c4bZ))
 (c4bU 0xea8c6c8e40ca86c42eecb0ea6c6242a481530ec648a207ee0254c3b1920a81fb80534f0c468a207ed024d3c311a0a81fb40552f0ca8642077a4254bc32a18901de905350ec8a6420779824d43b2298901de605221141090c82a4052038007e108) (c4bN (c4bN c4bZ
 (c4bU 0xe2c8e6c8aa28e2caa8c6a68424460134f0c4a862191d0254c3b2a190863ea098112411030a0c8290461052038007e04a) c4bZ)
 (c4bU 0xc08ea0c86ca4ceeb0288ea4c4622a8461350ec68a421654424d43b21a89056b103530ec684a21004224d43b21a890572909811441220c82a0461050438007e089) c4bZ))
 (c4bU 0xe0c2ad0e40a8d0c2a502a6eca6e86426481530ec648a20a448254c3b1920a8291205530ec86a420a3c80cd3c3121a8828d10934f0c4862a0a34414d3c31aa10828710352f0ca864206924254bc32a18901a4905350ec8a6420671824d43b22989019c6058214110c0c82a4052038007e148) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xe0ca8c8a4a6e48ac26a8c264264c801530eca82461786014d43b2a10985e14052411030a0c82a1090860851038007e04a) c4bZ)
 (c4bU 0x2b3ab1bab391a338a2b2a109a0990054c3b2a09904fca11941621082c0288450448838007e029) c4bZ)
 (c4bU 0xb3942b21b3bb2a43a89b2922298991004d43b1298a046b205350ec6a824119480cd3c329a09046f10534f0c6a82411b440cd3c32a18903cc5058114410a0c82a0894062038007e0a9) (c4bN (c4bN c4bZ
 (c4bU 0x329bb22b3b10b3a9c3929208a9992054c3b1aa09064d103841421210c82a2091060850438007e02a) c4bZ)
 (c4bU 0xc40e6a0ca8ecae6c4ca8e28a6486421c032111210c0a089406044a038007e00a) c4bZ)))
 (c4bU 0x108c40aece0ca86ca9064ecec6a826a4842152f0ca864204e42254bc32a1890139085730eca864204e2225cc3b2a1890138885730eca864204b9825cc3b2a189012e60552f0ca864204b94254bc32a189012e505c03221140a4092049038007e108) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x9ba392ab0bb132ba1aba32290999004d3c311aa086311038114212090c0c8290861050438007e02a) c4bZ)
 (c4bU 0x302a3a93a3b29b8b3392a1b29890a190054bc311a8a050b805350ec6a824111d014d3c329a1084aa5052211110c0c82a4090860838007e069) (c4bN c4bZ
 (c4bU 0x648ac8a8eae2e648aca2826446c1841421211102c82a0492060854038007e00b) c4bZ))
 (c4bU 0x313a329b2a43b0ab8b20a9240a299910054c33aa091836288552f0c8a2640ff14154c3b2a1188368485c032091210c0a2094061038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xecca0ec8a6e4ea2ea86446282864c1530eca862417e42154c3b2a189064c505811441221102c82a4092060838007e04a) c4bZ)
 (c4bU 0x4a0ac808e6e8aeca846ce2c68644a21c032091110c0a209046404a038007e00a) c4bZ))
 (c4bU 0xe06c8508caec8a6ec8268c8ca4e2a26440152f0ca62840c4e0254bc329892031380534f0ca82640b65024d3c32a09182d9405530eca8462077c2254c3b2a10981df085530eca84620bd14254c3b2a10982f4505241120c82a1094062038007e108) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xc0c4aace88e2e685090a686a24264c1530eca8642173a414d43b2291885fc505821409203141090c82a4062038007e04a) c4bZ)
 (c4bU 0xe0ca6ca0e8cea48a2908ea648422646c152f0c48a6216ac4254bc31a28905a7103530ec864a20df42254c3b2a18905a2609821441210c82a0491052038007e089) c4bZ)
 (c4bU 0x28cecac8ae6e264cea8ac484a6286401530ec6a48212050254c3b2291884d5109530eca8642134c40d4c3b1aa1083646098412110a0c82a2091050438007e089) (c4bN (c4bN c4bZ
 (c4bU 0xecaa8eca286c8ee4c686c2a2644018114092031410a0c82a4090462038007e00b) c4bZ)
 (c4bU 0x6ec6e8ac88ac26ea6a8ca2842464018092111210c0c82a2060850438007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRRRR : E19B.Tree :=
 (c4bN (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x8a2e8cc6e264a2cee84a4c62a68401350eca682417650454bc321a9086251118212030c0c82a0890460454038007e04a) c4bZ)
 (c4bU 0xcead08e6ca8c84e8e2a684c426a2640134f0c6a842148d024d3c31aa090523405530eca8624125a8254c3b2a1908496a05530eca862414724254c3b2a190851c9058112411030a0c8261052038007e0c9) (c4bN c4bZ
 (c4bU 0x4ca8eacc8ae62a64c8862ca2644018214092111030c0c82a0494062038007e00b) c4bZ))
 (c4bU 0x39b2ab1bab3a328a09b3b89b09212190054c3b2a18903b320572cf08a2460eba214db43aa10983b0505c031110c0a089206404a038007e069) (c4bN (c4bN c4bZ
 (c4bU 0xc8ce4cea6e8a4eac2ac68a82642640152f0ca846218b2414d43b22918862a605821441211103088c82a4052038007e04a) c4bZ)
 (c4bU 0x31b29b14c3aa0abb1b8aa0b38922a118054c3b22990836260572f0ca84620d894154bb42a19083c2485c032091210c0a409108a038007e069) c4bZ))
 (c4bU 0xbb1c2b1baaa328b9b293b11a2920a118054c3b21a9082c9411530ec864a20b250254bc31a29082d111152f0c684a20b444254c3b2299082cf103530ec68a42053c2454c3b1a128814f089530eca84620b2a8454c3b2a19082caa09841220c8290460454038007e128) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0xaec8a6c6cee6aa2cca862642844801221141090c82a0490864052038007e00a) c4bZ)
 (c4bU 0x193c29b3b22a0b39b213b2a2288919004d43b1a2908585409530ec864a20f842254c3b2a189057c909811221140c82a0461052038007e069) c4bZ)
 (c4bU 0xc2904c0a6f0ce242e8cce86a864264a152f0ca8642127c4254bc32a189049f105350ec86a240f62824d43b21a9083d8a05530ec68a240f618254c3b1a29083d8605841421203090c8292054038007e0c9) (c4bN (c4bN c4bZ
 (c4bU 0xc2ca48e26c24ec8e66a84248c6a1821441203090c82a0894060450838007e00b) c4bZ)
 (c4bU 0xe0c2ac6ed028cc82eec8a8642a44a61530eca6842179c80cd3c31aa0905e7103821441090c82a4090460852038007e04a) c4bZ)))
 (c4bU 0x1833a83292b3c24391b28b39b3aa090992054c3b192288265409530ec6482a09950154c3b299208263109530eca6428098c4154c3b2a1908261103530eca862409628254c3b2a1908258a05530eca862405918254c3b2a19081646058112210c0c8294051038007e128) (c4bN (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x26e8ecaceae428caee48648ca26640134f0c48a6218f4424d43b21a9085f0a09841421203090c8292061050438007e04a) c4bZ)
 (c4bU 0xcaac906ace8ea2c86ece8a668242440134f0c68a4213dd024d3c31a28904f7405530eca8624124a4254c3b2a190849290552f0ca862411618254bc32a19084586058112031210c0c82a2051038007e0c9) c4bZ)
 (c4bU 0x2333a923c31a8ba2930ba89b09a91a10054c33a2989038aa0534f0c8a6420d49414d3b42299083b2485c032111210889408a064038007e069) (c4bN (c4bN c4bZ
 (c4bU 0x4ce6ecca8a2ce8a8ec6aa822466401811221140c82a0890461052038007e00a) c4bZ)
 (c4bU 0x32b282b21a33a38b33a1a18909192854bc31922885cf1038114212090c0c82a0490851038007e02a) c4bZ))
 (c4bU 0xce490acaa68cea6d0e268c864a6228440136cf020a648a75444db3c081a9229d50936d0e20648aa6d414d43b1a290832f411350ec684a20cbd0254bc321a9082c711152f0c864a20b1c4254bc32a19082af103530ec86a4208042454c3b219288201089530ec8a2640bb94454c3b2298902ee509821240c82a0494062038007e188) (c4bN (c4bN (c4bN c4bZ
 (c4bU 0x68caccaa8c48a2c6c842a8626401941621082c02a0488850849038007e00a) c4bZ)
 (c4bU 0x3239b2a3ab1938b1b29a39292889a10054bc321a9085b7409530ec684a213342254bc321a89057e609821211140c82a0491050438007e069) c4bZ)
 (c4bU 0x102c0ae60ca82ce66a2cee6ca86a424481350ec286a413ec4154c3b1a92084f7103350eca684211724154c3b29a10837a6058114212090c0c82a2050838007e089) (c4bN (c4bN c4bZ
 (c4bU 0x6ca6ce828e8acec86a8ac24264401811441203121088c82a4090462038007e00b) c4bZ)
 (c4bU 0x86a4ec0ca8caeed1064e824ac866421c032411110a0a2094060850438007e00a) c4bZ))))

set_option maxRecDepth 100000 in
private def c4bTRRRR : E19B.Tree :=
  c4bN c4bTRRRRL (c4bU 0xca702e04acca9024eace30ec6a8426648134f0ca86240675044d3c32a099019d409530ec6a842066c8454c3b1a920819b209530ec8a426066480d4bc31aa10819711152f0c6a482065c4254bc3229098195103530eca846204fa8454c3b2a190813ea098410a0c8292064050438007e148) c4bTRRRRR

set_option maxRecDepth 100000 in
private def c4bTRRR : E19B.Tree :=
  c4bN c4bTRRRL (c4bU 0x1832bd48a1413b32a210bb89b121b28aa19004d43b2a09900f1811350eca862403c6024d43b2a19080f180552f0ca826403c50454bc32a18900f140952f0ca864203c50154bc32a09900c121152f0ca862403048254bc32a19080c120552f0ca864202ec80cd43b2a09900c1111350eca86240304424d43b2a19080c1105350eca864202ec40d4c3b2a099005b091530eca8624016c2254c3b2a190805b084c82a2094064052038007e227) c4bTRRRR

set_option maxRecDepth 100000 in
private def c4bTRR : E19B.Tree :=
  c4bN c4bTRRL (c4bU 0xae0308c0ca5126ced2482aa2cec8ea6428461570ce20864a2c58455c33881a128b1609570ce20648a2c5814d3c32299080a941134f0c8a46202a5024d3c32290980a9405530eca684201f48454c3b29920807d209530eca642801f48154c3b2a190807920352f0ca684202bc4454bc32992080af10952f0ca642802bc4154bc32a19080ad103530eca826402228454c3b2a1890088a09530eca864202228154bc322899003461152f0c8a62400d18254bc32299080346058210c0c8294052038007e287) c4bTRRR

set_option maxRecDepth 100000 in
private def c4bTR : E19B.Tree :=
  c4bN c4bTRL (c4bU 0xe02870c8d304cea8706a2eeca90c484a26401530ec86a42020e0454c3b219288083809530ec8642a020e014d43b1a2908065411350ec684a20195024d43b1a10a806540534f0c8a642021c444d3c322918808710934f0c8a426021c414d3c3229908085103530eca826401fa8454c3b2a189007ea09530eca864201fa8154c3b2a0990080611530eca862402018254c3b2a19080806052410a0c8294052038007e207) c4bTRR

set_option maxRecDepth 100000 in
private def c4bT : E19B.Tree :=
  c4bN c4bTL (c4bU 0x3a8c2323429ba32a90b441a0ba32911899004d3c322990807341134f0c8a46201cd024d3c3229098073405530ec68a4201c48454c3b1a1288071209530ec6842a01c48154c3b22990806f20352f0c68a4201b44454bc31a128806d10952f0c6842a01b44154bc322990806b103530eca826401428454c3b2a1890050a09530eca864201428154c3b2a0990066911530eca8624019a4254c3b2a19080669058410a0c8264052038007e227) c4bTR

set_option maxRecDepth 100000 in
private def c4bpre0 : List E19Cert.Row :=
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
   ⟨[63,208,1345,1568,2336,3088],[],[(896,3,205086723944976),(2624,4,133636668085296),(2688,5,153285139182096)]⟩,
   ⟨[63,208,833,1312,2592,3088],[],[(1664,20,202767441605136),(2432,20,153547116392976)]⟩,
   ⟨[63,1217,1312,1552,2144,2192],[],[(832,0,203992261276176),(896,0,203926831116816),(2816,1,153341763269136)]⟩,
   ⟨[63,1168,1568,2336,2576,3137],[],[(448,11,186609724305936),(704,12,169855321003056),(832,12,186335916807216),(896,13,205090750476816)]⟩,
   ⟨[63,1217,1296,1568,2208,2576],[],[(832,16,203992262259216),(896,17,203991255626256),(2368,18,152521104765456)]⟩,
   ⟨[63,449,1120,1552,2192,2336],[],[(2624,2,135831130288656)]⟩,
   ⟨[63,897,1168,1568,2336,2576],[],[(1344,6,201926148108816),(2240,6,135967529054736),(3136,7,149235455767056)]⟩,
   ⟨[63,705,1168,1568,2336,2576],[],[(1344,8,201934704488976),(3136,9,132609901483056)]⟩,
   ⟨[63,833,1296,1568,2336,2576],[],[(1216,10,202973549703696),(2240,10,153559950963216),(3136,14,149162978193936),(3200,15,149234700792336)]⟩,
   ⟨[63,449,1168,1568,2336,2576],[],[(3136,21,149235455767056)]⟩,
   ⟨[63,449,784,1312,2592,3088],[],[(1600,19,201805855470096),(1664,19,201805100495376)]⟩,
   ⟨[63,960,1104,1184,2320,2592],[],[]⟩,
   ⟨[63,960,1168,1568,2336,2576],[],[(3136,22,149235455767056)]⟩]

set_option maxRecDepth 100000 in
private def c4bpre1 : List E19Cert.Row :=
  [⟨[63,960,1296,1568,2336,2576],[],[(3136,23,149235455767056),(3200,23,149234700792336)]⟩]

private def c4bpre : List E19Cert.Row :=
  c4bpre0 ++ c4bpre1

set_option maxRecDepth 100000 in
private def c4bstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4bT : c4bT.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
  have hc4bTLLLLL : c4bTLLLLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLLLR : c4bTLLLLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLLL : c4bTLLLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLLLL
    exact E19B.Tree.all_node_of hc4bTLLLLL (by decide +kernel) hc4bTLLLLR
  have hc4bTLLLRL : c4bTLLLRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLLRR : c4bTLLLRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLLR : c4bTLLLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLLLR
    exact E19B.Tree.all_node_of hc4bTLLLRL (by decide +kernel) hc4bTLLLRR
  have hc4bTLLL : c4bTLLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLLL
    exact E19B.Tree.all_node_of hc4bTLLLL (by decide +kernel) hc4bTLLLR
  have hc4bTLLRLL : c4bTLLRLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLRLR : c4bTLLRLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLRL : c4bTLLRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLLRL
    exact E19B.Tree.all_node_of hc4bTLLRLL (by decide +kernel) hc4bTLLRLR
  have hc4bTLLRRL : c4bTLLRRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLRRR : c4bTLLRRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLLRR : c4bTLLRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLLRR
    exact E19B.Tree.all_node_of hc4bTLLRRL (by decide +kernel) hc4bTLLRRR
  have hc4bTLLR : c4bTLLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLLR
    exact E19B.Tree.all_node_of hc4bTLLRL (by decide +kernel) hc4bTLLRR
  have hc4bTLL : c4bTLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLL
    exact E19B.Tree.all_node_of hc4bTLLL (by decide +kernel) hc4bTLLR
  have hc4bTLRLLL : c4bTLRLLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRLLR : c4bTLRLLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRLL : c4bTLRLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLRLL
    exact E19B.Tree.all_node_of hc4bTLRLLL (by decide +kernel) hc4bTLRLLR
  have hc4bTLRLRL : c4bTLRLRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRLRR : c4bTLRLRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRLR : c4bTLRLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLRLR
    exact E19B.Tree.all_node_of hc4bTLRLRL (by decide +kernel) hc4bTLRLRR
  have hc4bTLRL : c4bTLRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLRL
    exact E19B.Tree.all_node_of hc4bTLRLL (by decide +kernel) hc4bTLRLR
  have hc4bTLRRLL : c4bTLRRLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRRLR : c4bTLRRLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRRL : c4bTLRRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLRRL
    exact E19B.Tree.all_node_of hc4bTLRRLL (by decide +kernel) hc4bTLRRLR
  have hc4bTLRRRL : c4bTLRRRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRRRR : c4bTLRRRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTLRRR : c4bTLRRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLRRR
    exact E19B.Tree.all_node_of hc4bTLRRRL (by decide +kernel) hc4bTLRRRR
  have hc4bTLRR : c4bTLRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLRR
    exact E19B.Tree.all_node_of hc4bTLRRL (by decide +kernel) hc4bTLRRR
  have hc4bTLR : c4bTLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTLR
    exact E19B.Tree.all_node_of hc4bTLRL (by decide +kernel) hc4bTLRR
  have hc4bTL : c4bTL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTL
    exact E19B.Tree.all_node_of hc4bTLL (by decide +kernel) hc4bTLR
  have hc4bTRLLLL : c4bTRLLLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLLLR : c4bTRLLLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLLL : c4bTRLLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRLLL
    exact E19B.Tree.all_node_of hc4bTRLLLL (by decide +kernel) hc4bTRLLLR
  have hc4bTRLLRL : c4bTRLLRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLLRR : c4bTRLLRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLLR : c4bTRLLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRLLR
    exact E19B.Tree.all_node_of hc4bTRLLRL (by decide +kernel) hc4bTRLLRR
  have hc4bTRLL : c4bTRLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRLL
    exact E19B.Tree.all_node_of hc4bTRLLL (by decide +kernel) hc4bTRLLR
  have hc4bTRLRLL : c4bTRLRLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLRLR : c4bTRLRLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLRL : c4bTRLRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRLRL
    exact E19B.Tree.all_node_of hc4bTRLRLL (by decide +kernel) hc4bTRLRLR
  have hc4bTRLRRL : c4bTRLRRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLRRR : c4bTRLRRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRLRR : c4bTRLRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRLRR
    exact E19B.Tree.all_node_of hc4bTRLRRL (by decide +kernel) hc4bTRLRRR
  have hc4bTRLR : c4bTRLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRLR
    exact E19B.Tree.all_node_of hc4bTRLRL (by decide +kernel) hc4bTRLRR
  have hc4bTRL : c4bTRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRL
    exact E19B.Tree.all_node_of hc4bTRLL (by decide +kernel) hc4bTRLR
  have hc4bTRRLLL : c4bTRRLLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRLLR : c4bTRRLLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRLL : c4bTRRLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRRLL
    exact E19B.Tree.all_node_of hc4bTRRLLL (by decide +kernel) hc4bTRRLLR
  have hc4bTRRLRL : c4bTRRLRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRLRR : c4bTRRLRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRLR : c4bTRRLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRRLR
    exact E19B.Tree.all_node_of hc4bTRRLRL (by decide +kernel) hc4bTRRLRR
  have hc4bTRRL : c4bTRRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRRL
    exact E19B.Tree.all_node_of hc4bTRRLL (by decide +kernel) hc4bTRRLR
  have hc4bTRRRLL : c4bTRRRLL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRRLR : c4bTRRRLR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRRL : c4bTRRRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRRRL
    exact E19B.Tree.all_node_of hc4bTRRRLL (by decide +kernel) hc4bTRRRLR
  have hc4bTRRRRL : c4bTRRRRL.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRRRR : c4bTRRRRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by decide +kernel
  have hc4bTRRRR : c4bTRRRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRRRR
    exact E19B.Tree.all_node_of hc4bTRRRRL (by decide +kernel) hc4bTRRRRR
  have hc4bTRRR : c4bTRRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRRR
    exact E19B.Tree.all_node_of hc4bTRRRL (by decide +kernel) hc4bTRRRR
  have hc4bTRR : c4bTRR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTRR
    exact E19B.Tree.all_node_of hc4bTRRL (by decide +kernel) hc4bTRRR
  have hc4bTR : c4bTR.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bTR
    exact E19B.Tree.all_node_of hc4bTRL (by decide +kernel) hc4bTRR
  have hc4bT : c4bT.all (E19C.rowD 12 6 4 2 1 2 2 c4bT) = true := by
    unfold c4bT
    exact E19B.Tree.all_node_of hc4bTL (by decide +kernel) hc4bTR
  exact hc4bT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4bpre : c4bpre.all (E19C.phQ 12 6 4 6 [4,20,21,20,21,2] c4bpre c4bT) = true := by
  have h0 : c4bpre0.all (E19C.phQ 12 6 4 6 [4,20,21,20,21,2] c4bpre c4bT) = true := by decide +kernel
  have h1 : c4bpre1.all (E19C.phQ 12 6 4 6 [4,20,21,20,21,2] c4bpre c4bT) = true := by decide +kernel
  have e : c4bpre = c4bpre0 ++ c4bpre1 := rfl
  refine (congrArg (fun l => List.all l (E19C.phQ 12 6 4 6 [4,20,21,20,21,2] c4bpre c4bT)) e).trans ?_
  simp only [List.all_append, h0, h1, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4bstart : E19C.startPh 12 6 c4bpre c4bstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 1 2 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (le_of_eq ht))
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x1, m1, x2, m2, n12⟩ := Finset.one_lt_card.mp (by omega : 1 < (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card)
  obtain ⟨bx1, s1⟩ := Finset.mem_filter.mp m1
  obtain ⟨bx2, s2⟩ := Finset.mem_filter.mp m2
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨l3, hl3, l4, hl4, ne_l3_l4⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨hLl4, xl4, cl4⟩ := Finset.mem_filter.mp hl4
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
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have qg1 : q ≠ g1 := fun h => by subst h; omega
  have e_l1_l3 := ne_of_point il1 il3 n12
  have e_l1_l4 := ne_of_point il1 il4 n12
  have e_l2_l3 := ne_of_point il2 il3 n12
  have e_l2_l4 := ne_of_point il2 il4 n12
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have e_g1_l3 := free_ne dg1 il3
  have e_g1_l4 := free_ne dg1 il4
  have wsnd : [b, q, l1, l2, l3, l4, g1].Nodup := by
    simp [List.nodup_cons, e_l1_l3, e_l1_l4, e_l2_l3, e_l2_l4, e_g1_l1, e_g1_l2, e_g1_l3, e_g1_l4, ne_l1_l2, ne_l3_l4, bl1, bl2, bl3, bl4, bg1, qb, ql1, ql2, ql3, ql4, qg1, Ne.symm e_l1_l3, Ne.symm e_l1_l4, Ne.symm e_l2_l3, Ne.symm e_l2_l4, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm e_g1_l3, Ne.symm e_g1_l4, Ne.symm ne_l1_l2, Ne.symm ne_l3_l4, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bl4, Ne.symm bg1, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm ql3, Ne.symm ql4, Ne.symm qg1]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_c4bpre chk_c4bstart chk_c4bT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3, l4, g1] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show E19C.wantS 6 4 [b].toFinset q
      exact E19C.wantS_four cq
    | 1, _ =>
      show E19C.wantS 6 (20 + 0) [b, q].toFinset l1
      refine E19C.wantS_star (Ws := [b, q]) (List.Nodup.sublist (List.take_sublist 2 [b, q, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl1 cl1 ?_
      simp [hcard, cq]
    | 2, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, q, l1]) (List.Nodup.sublist (List.take_sublist 3 [b, q, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl2 cl2 ?_
      simp [hcard, cq, cl1, xl1]
    | 3, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, q, l1, l2]) (List.Nodup.sublist (List.take_sublist 4 [b, q, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl3 cl3 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2]
    | 4, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3]) (List.Nodup.sublist (List.take_sublist 5 [b, q, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl4 cl4 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2, cl3, xl3]
    | 5, _ =>
      show E19C.wantS 6 2 [b, q, l1, l2, l3, l4].toFinset g1
      exact E19C.wantS_free (List.mem_cons_self ..) hcard cg1 dg1
