import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-!
Step H4 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, a point of `b` on at least three 3-point lines, none missing `b`, at least four points of `b` on two or more, has a proper colouring of its intersecting lines with 12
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
Here: bound f = 0 checked on every candidate; witness lines (phase rows): three 3-point lines through one point of `b`, then two through each of three further points. Each catalog row is checked by the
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

private abbrev a1dN := E19B.Tree.node

private abbrev a1dZ := E19B.Tree.leaf

private abbrev a1dU := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def a1dTLLLLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xec0ac0cace688e64862a68a2244152ed08a42613f490ade6195048c27e8c153b4c2299085050c2b7896452103a0c1838054212091110c0c10a409208886025402a007e08d) a1dZ)
 (a1dU 0xc810ace0caa8cee2c2a6446884621752eca684210cd80aae59d4d08061bb00c3dd3212980c380c8ba6795123407b01858214112050c0a109408886405084a030207e08c) a1dZ)
 (a1dU 0x19d4150ddc58054d950850cdc550881e2a5948c411abc40bcdb42a109835a142698a75312406b21858054112210c0a089408826405084a031007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x8d9cd4194919d58c4851504c82ea19d1440caa00a0d43cb1aa09053c0c8a9786351420a7e189841411209121084c08a109048a06205024c034007e06e) a1dZ)
 (a1dU 0x3284323b1b42bc33a990a0a12990844d3b2291883f18508a9764253017e30916f34ca6428108d20ae5e9948c41211a40cdc532990a04a924298ba6523104952283809403205140c20a108c064051032018807e0cc) a1dZ))
 (a1dU 0x3a8bb283903391b2a229c1b21209298854bc3299200975841b97865324012c8903570eca4680245c906ae1d94d0804c00c0cdc3b29a1082de148ba9675324012f6283821409241110c10a088c062054018407e0cb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6705406565747535143262143210b9867543120a3a485512eca862054746069da60d49042738625b44ba289904c80c2a86794513029901838414032091110a0c08a049208906205402c007e0ad) a1dZ)
 (a1dU 0x876508306546374472463151232510a9876542103924a0334cf0a68240e0c90a699e14d040a08120c4d3b2a1900c8d190a96785231409121858414112051030a0c209108886085402c007e0ac) a1dZ)
 (a1dU 0x17627016476658752542331452310879a654210377710374f2ca68240ee910aae5d9148c41b21284dd3b289201bb02417ab9654312076c2858214092110c0c10a0294064050432018807e0ac) (a1dN a1dZ
 (a1dU 0x5d5810418cd99509914cc5148842e1da50d484268a24533c4a818a14d04416a97853401299c4838214092111030c0c04a089406405102841a007e06d) a1dZ)))
 (a1dU 0x7606306258476725837414325243110a89765324103d320372ed0a6842078d1066de19448d00f09414dbc32a19009cd281b89675231403a6285712cea684207085062da9d148c40dd868453cb2990a01580c28a7965432102ae1838054211090c0c10a2094064048831007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x10c0ce0caae82ec8a86c428464621730cea824613a0906e25d95084c28d0c0d434b9a09285160c2b8976542130a281838114092051210c0c04a409088a062054029007e08d) a1dZ)
 (a1dU 0x332383282b13b1c3a19218a98a90a054c33aa18814644417a8965124308c0505136cea84260f5850a26d9d4c8411ee8a0d3cc329a1084540c8a89765231406ba1858054112211030c0c40a109086084a034007e0cc) a1dZ)
 (a1dU 0xac02cce0cac8eae28824664a86420f134ca42806e5a205e2da94c8501c88a13c34d2990a03980c27ab895214037201838054092210c0a0294088864052049031007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x727606556635415413124320879b6534102a92183811405241121088c20a089048c06025404903102a007e02f) a1dZ)
 (a1dU 0xd0ae08c0cab0e2ec8a48628646421512ce8a64212cf042a61d944d08253600bdcb528a1184b22489ba67541320932482f572c826a412c86122add950c4824c8c0c4dbb2989204b10c2a98765432108b2183405211141088c08a049108c06405202a007e10c) a1dZ))
 (a1dU 0xe6c0500aec48ceb0c6ca8a82426e642150cf2a24680bf210a9e1a550c80568c20dc3b5299200af0441a8b6753241049a60312f4ca64820840a1269add4d0840a4940d35c3a8a1902e7182a6b97524310496303809411241120c04a209404c028819007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xca0a80cac86c2e648c864422a18034412051090a0c08a409108846025202901c007e00e) a1dZ)
 (a1dU 0x27505104137665857436142465321079a864532018a50a0f350ca28640e46109ee699450c81d892155bc329908243124189b765431028f4283803409211140c10a208c064052030418807e0ac) a1dZ)
 (a1dU 0xa60cac808c8ecaea6824c642a64210f52ca6482100a2121ea5950840df4440bcdb4289920406142698a75124307b01858114052210c0a0894088264052048831007e08c) (a1dN a1dZ
 (a1dU 0x4e0ca0cac8e6e84c86a2284a46214f6d0a46821380506da5e15048c2688685b4bc2990a04c70c2a7986541203974183805403221141088c20a409088906044c031007e08d) a1dZ))))
 (a1dU 0x9dcd9d218c1950da11615c904d9484842a61d950c8407144154c3b2a19008e2881b89675342101daa05712cea684023b5406ea1d90d4840729444d3c329920804b2829a786532401096503370cea4682037490a6e19d48d0046e920dc533a291880ec15098b67524310158285316cea486022b0506e59e148d04073062544b3a9a10805b0c2a89675342010b61838094212110c0c4092089060834007e1ea) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4c0a60c4c8ea6e88c62a2a64842152ed0a86205438906e29d950c8427c8c153cb41a29084f80c8b78694513209c61858414112091030a0c04a109208886205402c007e08d) a1dZ)
 (a1dU 0xc0e6eca0c6aa8ecec8a8264482264152f0ca2486116920a2e59d504c82311814c533aa1900c5c141a86974325107a0189821441209111084c08a108c05024a034007e08c) a1dZ)
 (a1dU 0x21c1d95819595d151d04c88c508c426a1d9508c05c1440dd433a891a038160287b9a5234017001898114092210c0a0894088264052049030407e06c) (a1dN (a1dN a1dZ
 (a1dU 0x115959c195d19944c88d0504c82e299d4d0842a10a45c4bb228811d39141a9786351420a86189841411209121084c08a049108a06205024c034007e06e) a1dZ)
 (a1dU 0x4aec0c80aeec6a90466a28c4826241730eca824612b510ae61d9508c060f220c53cb229900caf28189a6745132095c285314ec8a4602fcc506629d8d14842020644c53b22918848f0c498a764532106c61838414092111050a0c10a089206204c034007e10c) a1dZ))
 (a1dU 0x81637657286401468573253441532109a87652341059f40372ed0a62840c9110ae9e194c900569a20cc53b29920832118497a86543210590303730cea4286075450ae619d4c9040e70a0dcbc32a19081d10d09a7865342012d81838092211110c0c20a1094064050448807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xb22bb4382b438aab21910a1989054bc329a1085282489a786452130a3a4856f50c8a46034a0512de61950480e748a0cbc5b2a11885250c2a87b6543201a3e1838094212051110c0c02a109408a064050832007e0cd) a1dZ)
 (a1dU 0x2b1380b032a938ba418ba3129a11885cc33a90a18437442a89765234017ca883350eca48260e9490aa5e190c944222062543cb29218835a0c29a7865324017ce1838114092051410a0c40a089206025102c007e0cc) a1dZ)
 (a1dU 0x866507503656276733541123442107ba9643251078a508f734ca64208f08a05eada54490c1df0a135bd4289a103d80c276a8b5324017a21834112091210c0c04a029408886404a031007e0ac) (a1dN a1dZ
 (a1dU 0x7016655760657125134642323410ba87652143097ac038094052111210c0a4091088462054048830207e02d) a1dZ)))
 (a1dU 0x1cc5d8d408dc1c48d1595151885098c425daa150c80536c40dbb44a99200a6c4419a8675321403f4605350cea86420668c066dda950c804da920c3dd32918a013a18287ba6534201216303841421211084c10a089205402c018807e0eb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xec8eaace0cb0ec4ac6822846462134f0ca4682146c9126e1d950c84277120dc4bb292188525148b8796452310a3e1a18214052091110c0c10a4090888462054030207e08d) a1dZ)
 (a1dU 0xea80628ce0e26ecca8c264a8446a217530ca84206f71206ade594d0481c11413dd4328a101c35281a9b685432018a42a1841411203120c20a108846084c034018807e08c) a1dZ)
 (a1dU 0xccae0e2e082aac6ea82a486864c42172ed0a68420d711066de194508c1c4940d4c3b29218838d181a98675243106e82838114412091050a0c08a409206104841c007e08c) (a1dN a1dZ
 (a1dU 0xb3983081a32ba2aa31190a299085b3cc280921cc44417a9685304129744838214112091030c0c08a109406405042841a007e04d) a1dZ))
 (a1dU 0x13133b2bb421031a2c399a8a20a99084d43b2a118834aa029a8765423105d940372d0e86a420d25122e619d508c4159a20bd44b291a0834518487b96543201560303172cea86420d00542e619d48d0410b0a0c534ba891a033f0c28a6975234014a21838092111210c0c20a0494064051048807e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x760750537462536141423261509b76a410523a684898034112411090a0c40a089208846045022901c007e02e) a1dZ)
 (a1dU 0x3b0b1383b032ba132a2921a099a90844d33aa0990468842a89674523016cb083752ec8a26411a120ae61d9508c05b2a40c5bb4a29900bcb241a7b96543201796303809411241120c20a108c06045402a018807e0cc) a1dZ)
 (a1dU 0x606567406556738437352411423210b9786534210846905152eca248070709066299d4d0805f98a4544bb2291883ee0d09a8765234107da189811421209141084c08a208c064051030207e0ac) (a1dN a1dZ
 (a1dU 0x10311ba020bb3ab2b39a09a2910854bc3282118cbf4417a8965120439e2483821441209103090c08a049406105202c018407e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLLLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xcaaeccea087086e862a446c2824174f0c826a413f4912ade194c410a67920dbd43292188502148b78a6501234a121838094052031110c0c10a2094088464052030807e08d) a1dZ)
 (a1dU 0x1819dd1561cc1951cc5450c8c909842e619d148c421fa81544b3a29180b865018a6975423018845032f4d08a264114050a1e9a550c842270a0bcb542a09904530c29768a4532108a4183809405221141090c109208c06404a030807e0ec) a1dZ)
 (a1dU 0x6c0c2ae0c68ecae2c824aa4686421750eca68402db180626da94c8501b90a15d34c29209836d0c27ab895134026de1838054092030c0a109408886405104a032007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x4d559c195cc558d0850988d0426a1d944108ea08a25d3cb2a0811d3b0d08a697415023a70191809411221141082c20a109048c064050848430207e06e) a1dZ)
 (a1dU 0x1033832b392a29c4398a1b29a110885c3cb290a01c644819a8675243107ae6052f0d4a48260d7c509e69a150840e328a0d3b44a9a09045c0c27a6895421036f6183805403221141090c08a408a05104c030807e0cc) a1dZ))
 (a1dU 0xec60cacae700e84ca84ce48a2268426150d2ea84602c2a206de25948d04184a40cc5bb29a1081a730298b765342011f060372ed4a268407e890ae5da948d00482920c3d34aa091830814296b78542301370283805421241088c40a088905103201c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1016637043655744562325314210a6789453120a2c8854cf128a64033f110629e590d4842961214d43b21a900ce724187a96543201a5a3038094212111050c0c10a409206085402a019007e0ad) a1dZ)
 (a1dU 0x6740670655764767545123312423108976a54213090d0856f2d0a68205065105ee699450c0a15940cd5c329a100bec1889ab865413208ae305811441203120c04a209406084902c018807e0ac) a1dZ)
 (a1dU 0xec60a4a8e0c6ec4ca824a8c8626420f52d0a62840f0a10ae69a144d081e12214dbc3298a013c2281a7b86513402784303803409241120c40a089106044a02901c007e08c) (a1dN a1dZ
 (a1dU 0x1980d81959d0d51c5508d0d4884426dda1504c0a69920d3dc328a0194d3181a678951234097e1838034052111210c0c20a0894089064050828407e06d) a1dZ)))
 (a1dU 0xec2c700ca0ca84c2f0e86468a82a4261530eca846028ca406e59e1490c4110a215cbc3291a00a1f4419b7a6532401462503530ec8a462082454226d9d4c90047b0a0c4bd3291a082290c2897a65234103541838094211110c0c40a1092060448834007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x332b83203432aa392a0989a118905434baa09185134429b687453210a284858114092211050c0c20a089406405102821a007e04d) a1dZ)
 (a1dU 0x1822832b29b9c23bab320a919090a0544bb29a09045b502a98765321048d2a0316ed2a486211cc922a25d9148c423b8c8544bb2a18903d5182986a74325108f0189809421211141084c409108a06085022c007e0cc) a1dZ)
 (a1dU 0x2ce0ca60ae8c6a2ce8a84c6468224170d2ea48602e78a06e19e5508c05cf120d344baa118839e182a687952431073c2858094412031110a0c04a409208906081c007e08c) (a1dN a1dZ
 (a1dU 0x3b03a83ab22ba1c319298b2219090854c3b2a11884b82429b876453201948483530eca864212dc60aa5e19508c064b8c0d44b3a992084b6144a987654123087e285712eca864030f8506a5e18d148425b0645cbc322909843f0c2a879645230187c1838054092111210c0c10a409088a062054007e14c) a1dZ))
 (a1dU 0x572438065406577267863641312532109a8675143205b708552f0ca46802932106e99e14d08412aa20cdbd32a1180aa228197ab65421305fa3050f74ca86420afc60662d9d148c41080a85cc3b2a190813e1429b87654320121c283841421209110c04a109206404881c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x71664706574565243453232110a8697402351a66185805421211141088c02a409108a06045084c030207e02e) a1dZ)
 (a1dU 0xc4aecc0ea6eb090864a8462682c241370cea6482128490a6dda148500e4e920d44bb229908496190a98765143028d6303712cea4268107450ae259d484c12080a0dcb43a192884150c4a978652140375a1838034212091110c0c08a409048a061054007e10c) a1dZ)
 (a1dU 0x8c08ec60cacea8e86a26446284a2152f0ca8260504e206ea1d9484d02093014c5b3a291883eb15087b9a5234017e81898214092110c0a0894088264052049030407e08c) (a1dN a1dZ
 (a1dU 0x19d901cd940d95195048c8c545082a1a5d4c085273220bdcc32a18814eb301987a65124309d81898114412091030a0c08a049405044903202c007e06d) a1dZ))))
 (a1dU 0xc595808dc15d09d505d958910c484c2e5da14c9040ace00cc3db291a0810f2819876b54231027448530ed6a846024509069e2d950c840a80c0d3c35a891a0158142a786b5234012ae2834112411050a0c40a109208886081c007e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x505705457665746162433421231089b76521430a262898094412111050a0c10a208c060450834018207e02d) a1dZ)
 (a1dU 0x706504276537162846463253211540a87965123408d8905152cea6428116c90a629d9148c061f0a8543cb291a084670c479a8651342086a1858214092051110c0c40a0888261052034007e0ac) a1dZ)
 (a1dU 0x200dc1951a1c95d9cd5914c4850c482a5e194850c1c72414c53b298a1038d18298a675243016b0283841421209111084c08a208906405021c007e06c) (a1dN (a1dN a1dZ
 (a1dU 0xec0caac0accaa2468684284261750ec84a603500c226a1d908d442a01825bb542100a9d400c2976a8421035a80183841403205109090c04a029108885404a03202c007e08e) a1dZ)
 (a1dU 0xec0ae0e6cacae906a8a8462682424152ed0a68403290922a61d94c900653920d4bc32a1900c9f190a87965132408c0305512cea462811a450aa259d4d040a2f0a0d434ba11a884750c4b96875423107941858094212111030c0c04a409108a060854007e10c) a1dZ))
 (a1dU 0xce202cd0a0ea8aec6708ea648864242152f0ca6428088610a6a1d9508c04e4c20dd3b42a190090a4419b87653240154c6032f70ca86420c6c60629a5d4d0840fa8644db43a891a01a70c2a86b75234011f8183821441211108c10a049405204882c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3bb2bba3032c228b2299092199084dbc32a1908503248a9786542310a5a4894f70c8a462143450a5ee1914c8067f8a0d3c5b2a19084ff0c2978b6542301a1a1838094032211110c0c04a109408a064052030807e0cd) a1dZ)
 (a1dU 0x233b1b82b0323a2bb190a9a0a991083d434aa1098499842ba9864352109369111734ca846211c4a09ee299490c0616140bd5b422990844c15079b6a512304832283803441211120c20a048c060849034018807e0cc) a1dZ)
 (a1dU 0xe6c08e0eaae2ce6ca8a2846c448621314cea86420f7e106ea1d94d0841efa40d5cb3a891a035724189b765213406ae303841409221110c10a088a06045402c018407e08c) (a1dN a1dZ
 (a1dU 0x3009b3a3281a38a90a39ab21909045bcb280a11cdb241976a841235098a185805421209141090c409108a06045083022c007e04d) a1dZ)))
 (a1dU 0x5706565385076474675321344312120a978653421052d4036f14ca86420aa1242d9e61490c4153a40c4bb5aa09901d52428976b54230137c4836f34ca846207c860ade699508c04b80c0c34bd29a0902931428697a53420151e2838052411110a0c40a088906205081c007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1c1181c5959ce1d09914d4c5088429e6195080c673220c5cbb21a89051a308786a94532109c81a1809405221141090c20a409105084c030228407e06d) a1dZ)
 (a1dU 0x3339032829babb11b3a891a1a0a1085cc3b29a108474508a89675321408aaa0536d0ea248071a8a062a59d44d082378a153b44a91a083c90c48a6975134207d21858094052211110c0c4092088260849034007e0cc) a1dZ)
 (a1dU 0xec8eca0ca06ea6cca846a2286482416f52ca46280eb120ae9e1949040dd7240cdd34299200b7e2448ab96512304764303821403241108c40a088906105202841c007e08c) (a1dN a1dZ
 (a1dU 0x3a03aab0093231131a8a1992288453b4a89a104cea01b87a6531420990909841205111088c04a108a06085204c034018207e04d) a1dZ))
 (a1dU 0x106204eaec0cac9024e8a6a84e2866421350ce8a6420c7e10a6a19d14c8058fc20dc533aa190831f442b8a6754320163e883172ec8a6420c7ca0a2e5d914c8058f940d4dbb2a190831f182a9b7654320163e303530eca86420cf8322a61d9508c41a586254c3b2a19082de0c2a98765432015bc183809421211140c10a409206084c02a007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x13331382a23a8aa31a29919088545bb212980d39148987a6530142a70185805411221141088c02a409108a06045084c030207e04e) a1dZ)
 (a1dU 0x3029b2b143a839a2a3920a9a0b19084db43aa1081ca76019a7865231408fa3050f4d2a86403150542a5da14c8501cc8a14533caa10983dc0c27869a5431028fc183805421203141090a089208c064051048807e0cc) a1dZ)
 (a1dU 0x72477631750732645164323614520b896745230183f820f72d0a862050a890626e994850c2168c153cb4291a083f20c469ba75423017a21834092031110c0c10a089408846405202a007e0ac) (a1dN a1dZ
 (a1dU 0xc10c0ca8ece8ae468a422a8462612f50c8a62413fd409ea1a4d148067c124354c3a298904fb242897a64513029fc183811441221105088c029408a06085203102c007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLLL : E19B.Tree :=
  a1dN a1dTLLLLL (a1dU 0xc3aba41b12b4383429c3b0a9a112098854c3b2a19080d3c02a98765432011a780374f0ca46820234a0ae9e1948d00446940cd3b429218808d2429a76852430111a4836f50ca4862023460adea19490c04468c0cbd34291a0808d14297a6852340111a2836f12c84a6201d8322e1e5908d4403b06253b4c2a19080300c2a76985432010601834092111410a0c10a089208c064007e1ca) a1dTLLLLR

set_option maxRecDepth 100000 in
private def a1dTLLLRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x423381b02b32bb1a89a1109a290853cc32a1018cdb44189a674352109e4291809411221141084c20a409106044c030218807e04d) a1dZ)
 (a1dU 0x105206554676574821642371342310a879654132087490570d2ea84602f912065e1a9490c42008a44c533a90a1842e142986a75213406ea1858094052211110c0c10a408a054048230807e0ac) a1dZ)
 (a1dU 0x2a0ca280ececa4a8c4c86682a6420f152ca64820d8e211e26994c8411afc40bcdb428a118369142798b65123406cc1858054112210c0a0894088264052048831007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x4382b2983ab209232a319099085c4bb22989053c301a7689453120a781838114092051410a0c40a209088845204903102c007e04e) a1dZ)
 (a1dU 0x980dc1a0955d91e10d590c50c48482a61d94d048255120d4c3b2990a0423181a89675423109182a1512cea48621000522a619d490c41bc8a0dc3cb2109a84ad0c2a97865214308741838054112091210c0c20a4091088860454007e0ec) a1dZ))
 (a1dU 0x3ab033bb2c181b13a2b2a18a122890984c33d291a00aeb841b68a75243015d6903530eca84620b9cc0aa61d9508c0556980cdbd321a90820a288b97a65341204d250570f4ca8640252ca061eda90c9441050a243cb5298a102691429786a542301296283805441211108c08a408904a03201c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x680e60cace8ca442ac8a2642860f2d508a6421402206e69a1508c4280280cd3b5aa109852c2428b76a542130a56483805441221090c209408886105083042c01a007e08d) a1dZ)
 (a1dU 0x686206506267437435435211354210a98765243018c4882f730ca48621180a0a269d914c8063a0a844bd32992083c80c47a9865432017b8183841421209111084c08a109206024c034007e0ac) a1dZ)
 (a1dU 0x37065680655647731152632443210ba87653420177ec03136d4a46280ee850a6299d4d0805be8645cbd429a0903510c279b8a5143027561838054112030c0a109408886405084a032007e0ac) (a1dN a1dZ
 (a1dU 0x7025021417657631654246335210a7986524301984883805409221141090c10a409206044c030218807e02d) a1dZ)))
 (a1dU 0xc04123389bb2839332ba9a12099288544b3aa190820c902a8967543201419203730cea8642083d80ae619d50c80507b00dc33caa1188209242b86795423014124834f30ca8462084460a9e619508c05088c0db3cc2291882100c2b67984523014201838094111410a0a209108c064052028807e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2b03281c3209aba0a3119a2910b84dc3b2a09185202829b786543102a3e503512ce8a42074785069da614d08428b8645bb44a2891851c0c2a86795412039a41838034412111090a0c10a049208c062048834007e0cd) a1dZ)
 (a1dU 0x7655710750657466542431643231209a7685132048e30836f12ca648211bd20ae9e1950840e38240c5bb4a91a00c5d244a9b86542310878321811421241108c40a088a06025102841c007e0ac) a1dZ)
 (a1dU 0x1d9015c19499dd59590854cc5108c42ae61944c811aa940bd5cb2a190839f182a7b8653410273a303803441211120c10a209406084842c018807e06c) (a1dN (a1dN a1dZ
 (a1dU 0x6e8a8a4a8c22ca864c2461803421211141088c40a209108846085044903022c01a007e010) a1dZ)
 (a1dU 0x604805767556738734531422314120a789645213096e9056f30ca8640327d2062a5d95084c25992145cb3aa118847924198a6745321096c291314eca8460312850625e98d490425a0624d43b2a10984680c2987a64523108ce1838094412051110a0c10a208c060852034007e12c) a1dZ))
 (a1dU 0x47026650567446738732321641532109b87654321063140372ed0a62840ce110ae9e194c90057ba20d5cbb21928832118487a965342105b8303730cea4682074c50ae619d48d004e78a0dd3cb2299081bc0d09b7865243012221838092211050c0c20a1094064051048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x730653607464124354562132109a876542031a66603821441209105090c10a049408825084a03202c007e02e) a1dZ)
 (a1dU 0x3032b9b301aba2bab222899091a10854bc32a188146a4819a76854213077848534ed0a842071ec90661e9950c841e58c84d3c32918a03b6182a97685231407982858054412031110a0c20a408886105081c007e0cc) a1dZ)
 (a1dU 0x606506474355864743452313121260b896754132081aa0516cf2a24609030905e2a5914c841f70c83d4c3292188407182986a74325107ee189841421209111084c089028a06105402c007e0ac) (a1dN a1dZ
 (a1dU 0x1832b8baa021b2a3a3291909318854bc32980924d660197b864315209c6289809411241121082a209408846045084c031007e04d) a1dZ))))
 (a1dU 0xec6ae0c8210c6ca4eca8e244286a84261314cea684202d640a6299d4d08045ac80cb3dc2a1188091882967b8542301123103750cea864202d580aea19d50c8045ab00d3b5c292188091482a76b8524301122902f5316a84620244909ea62d508c0448920b4d45a9218809114269a8b524301122283841409090a088a06405103201c007e18a) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4603707667544735632114322510b9876510342a1e503512cea0268543c50699e6148d04276062533cc2918a04f70c2b76985341209b01838034052091210c0c08a049408906404a031007e0ad) a1dZ)
 (a1dU 0x8e0c4ca0ca6ec8ea4264c6a884220f314ca68240ede20a9e259484c1218440bc5b4a29180c45150978b65412037a21838214112090c0a0294088864052048431007e08c) a1dZ)
 (a1dU 0x606567405657633874352411423210b8976534201716903350cea68240e0490a269d944d081bb8a14d3c3229900b840d089a765241306b6185805411221141082c20a088c064050831007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0xd0050d4195d958508984cd49022e99d4d0842a11814d5bb1aa100d42301a7698254310a88189811441209121084c08a209028c05104a034029007e06e) a1dZ)
 (a1dU 0x3bb2032a38a832a2bb2a319118899054bc3290a184b04829a8674253017e6611370cea26841070c0a2a59d490c06548a0c4b53a299083ef0d0896a74235107e0189841421209111084c08a208905024c034007e0cc) a1dZ))
 (a1dU 0xaec0c68ce0cb0c8eb0e688264a42642134d0ea42680a9210a69e19490c04aec20dcb3c29a100a7f4419ba765243103c2605570eca846024a4c065ead94d0841610c0cdb43a129883200c8a86b75234013fc183841411209120c20a109045404882c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x73647861076535665324451223109a876415230a3a311570eca4826134c606a619d44d082778a0d4b3c2289185200d09b6785412309ac1838214112091050c0c02a4090889062054048407e0ad) a1dZ)
 (a1dU 0x300a021a340bbb2ab9a891a31929085cbb4290a01c564419a7865431207b25052f50ca68240e58609e269950c40a2b8c0c3d34aa18903cc14279a685431027ce2838054032211110c0c20a0894064049018807e0cc) a1dZ)
 (a1dU 0xe2468e04c0c2ecaca8ca682a486421350cea26840f7a106e29d9450c81ef240c5cbb2a099035e281a9b675431206bc283841409205110c04a108886404a03201c007e08c) (a1dN a1dZ
 (a1dU 0x2c042a8e6e50e8c8a6c464a2c82156f0ca6204935890662dd9450c82648a45bd4328091a4bd141b78a65120349b41838034092051110c0c10a2094088464052030807e08d) a1dZ)))
 (a1dU 0xec2ec6a04ec0e2486aca8a8642846c212ed50a68402956206d9e2548d00548a20cd433a990a02933029a8675432104dc60316f4ca4826084ca0a2de994d0804e0940dbd34aa118821115097b6a53420127e283841421211084c10a089204c034018807e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc195915d8195d0c945190c4c488269e19504c82933013c54b228918523142698a7542301a2a1898094112211050c0a409208826085404a031007e06d) a1dZ)
 (a1dU 0x646706507355764473541323212160b9876512430866a05730eca24608ed14069e619490c41f48c14c353a299083fb0d0986a74235108a4189821441209111084c089408906205022c007e0ac) a1dZ)
 (a1dU 0x8329bb02a3138c21399322a108a9853c4b289201ba74819a867534120752485316cea64280d5850a26d9d4c8411bb0a0cbc532920983990c279a865431026ba1838054032211110c0c40a088a061050834007e0cc) (a1dN a1dZ
 (a1dU 0x233282982a329b109a89a1321085bb44a9a1084ccc018b9a653241098a5094052091210c0c10a049408886404a031018207e04d) a1dZ))
 (a1dU 0x4eca0ae6cea8410e6ca82c868642421730eca86420d3700ae61d950c805a6e00dc4bb2a1188340302b897654230168060314f6ca84620d30a12a1e59508c418f141543cb2a1180b1e28187a6b4532106982914f0d28a6420c7850a9e1a514c8058f0a0d33cc2a19083400c2a67985432016801834112091410a0c20a409108884c032007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x138390323a32b1a8a21188a9904d33c29a081536241b6a87534120a6c3058114092411030a0c40a089208846205102901c007e04e) a1dZ)
 (a1dU 0x3a3043b38809a3ab2a0929ab1219084d433a89a10476841b8a765143208ec90316f2c824a61124a122e5d950c481d1140d3db4a0a918449148a9b67541320744283805441209110c10a408886044a03201c007e0cc) a1dZ)
 (a1dU 0x414dd9015e05951cd9948d0508c842a1da5450c0a13a20c534ba9209841d28298a764532107ea3212f50ca86240e8c609e2a5950c409e78c0c3cb52a189041914279a6854310280a2838054032111410a0c20a409086084c019007e0ec) (a1dN a1dZ
 (a1dU 0x2810b3981932a3ab9421ab1a08905c4bb28091a4d74418a9675230419c2483821409241103090c40a089046105202841c007e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLLRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x20e4ce602cca4aeca4862a88462150f2c8a62414392066de18d50842839244d3c32290984c824198a765432109f4283821441209111084c08a108c06205043401a007e08d) a1dZ)
 (a1dU 0x2b183b282c238c20bb0a13191aa09054b43a9a10843e288b978654230186650370ed2a6840316c9069e25950c8062d8c0db4bc2a190843e150a7968524301866283803441211121088c20a409088906041c007e0cc) a1dZ)
 (a1dU 0x1dcd818c0dc5195159d518c84914842e5a1d4850c1bca4144d3b2918a037118298a675243106c6291811421209141084c08a208c064051018207e06c) (a1dN (a1dN a1dZ
 (a1dU 0x1d010409995d094d1994c5cc48269ed8d148429b141453cb2a188154228187b69543201a862838034092111410a0c10a409208846204c030819007e06e) a1dZ)
 (a1dU 0xccd0ee70ac0c8b0e848a462624a82156cf0a6284129c90a6a19d484c1255120d4c3b291a08498184b9876534102842303730cea4286109450aa259d484c11eb0a0dcb43aa11884910d0b968754120370a183803421211141088c08a209048c064051007e10c) a1dZ))
 (a1dU 0x3a3032b03c1a41bb2a3b08929a11a8904c3d3292188312888a78965423106231036d0f2a48602c55106ea1d9508c418a1815d43b2a1180af6301897a653412060250530f4ca68402990a061ade90c9440de0a25b43d299208270142b697a53240120c2838054092410a0c40a109084903201c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1302bbaa2bb43212a318892199084dbc32a190851e242a9786542301a36483516ec864a214a0512a25d914c40a8d0a0cc3db1a29085280c8b8796541302a341838034112211090c0c08a109408a064052030407e0cd) a1dZ)
 (a1dU 0x414559c194d19e1d1990d48d088442e25d94c50822c221454b3a99200c7f2449b8675241308c6485316eca2640925460669e19094c41e486443cd32990a03ac0c29a78652340177c1838114412051090a0c02a089406105202c007e0ec) a1dZ)
 (a1dU 0xc804cce0cacea8ea4a4622688264152f0ca68420f42222ea5d950c841e730144db52a1081bcf1418796b52314078c1858214092050c0a1094088864050249032007e08c) (a1dN a1dZ
 (a1dU 0x48194151d18c58991c94c55084c26e19d50c04a66920d3cc3298210cd6181b96875214309ae183803441211121088c20a089408846045102c007e06d) a1dZ)))
 (a1dU 0x10620ac0c4ceab0248e8c68a4e2648621530cea486028fa106ea1d9490c41232415cc3b2a1180a424819b867543201446483516eca86420604606ea1d914c840fa8684d43b21a90820d0c8b89675342102f6183809411221140c20a108c064050828407e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1819419d199d15d10548cc4894c42e25d948500e77280b5c3ca8091a4e6241867b9512430a381898114212091030c0c0894088464050432029007e06d) a1dZ)
 (a1dU 0x198c1a1c219d9cd5d0cd08545508842a259d48d0423a98254bb429a108479248b96785423018f64836f30ca864031e46429a61d490c423d8c1533cc2a11884610c2b76895243018c2183841421203111088c04a109088a05402c007e0ec) a1dZ)
 (a1dU 0x58055941cd95d0dd10c958c908442a5e19504c09ccc40dd4bb2a19083a8602a78b65134206de1858214092050c0a1094088864051048232007e06c) (a1dN a1dZ
 (a1dU 0xba182b0309bb2a312298a91a1085343caa08194bf4416a78950143297c4838094212111030c0c10a409046045402881a007e04d) a1dZ))
 (a1dU 0x1d841cdda11414594dd95148d0508c8429da25508c418942153b44aa1180b12841b67985423106249056cf30a84602c49206ea19cd094419f18254c3b2291882d7302a98764523015ae60352f0c8a64206f0a0aa5e1914c804de140dbcb42299081bc142b7968453201378283821441211108c10a408884a03201c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xee06e0cae846ac862264c482a18034092411110a0c40a089208846044903021c007e00e) a1dZ)
 (a1dU 0x30bba3039828b2a39aa921899321084d433aa091848a8429a8675432016c3083714eca8246122920ae29d950c805b0a40cdbd322918840328187b6a452310806283841421209110c08a208906044c03401a007e0cc) a1dZ)
 (a1dU 0x181a19d41d49591d9d150c4850c8c42a5da1148c05fca20c54b3a298904203028a96745230183e60314f2ca8462105c60aa25d9508c41f58c0c534b9a92084040c4896a745231078a183811421209141084c08a409205104c02a007e0ec) (a1dN a1dZ
 (a1dU 0x4c10e0acae84ec8a28c686244621350cea408273bc906e29d949004e778c0d44b3a099284ec0c2a67895243109a01838034052091210c0c10a049408a064050829007e08d) a1dZ))))
 (a1dU 0x51dd59c160c1d958c9950d9484910c425e9a14c9004d4480dc3b4aa19009a54419a68751423034e50534d0ea48620690a06a19ed508c40d3120cbd432a190814818286a97534210224303809441121084c20a109406082c019007e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1b832832ba1331a320a91a0a90985b3c4aa09905140d0a97685312049c2183805441221111088c20a109088c060248434007e04d) a1dZ)
 (a1dU 0x602506534725647867145323642110b87965412308d2905172eca482611b8c0a2e5d950c805eb180c54b3a9218843d1489a687523410898189811421209141084c08a408825104c032007e0ac) a1dZ)
 (a1dU 0xc5809dd8c0c595115d51c850d49842ea5a148c501cb22155cc32a1081b95281a9b76523104724303803441211104c10a209406084a02c018807e06c) (a1dN (a1dN a1dZ
 (a1dU 0x7166065266531447232314508b976352014a8c183821441203109084c02a089108c06045204903402a007e02f) a1dZ)
 (a1dU 0x184332b120c03a9aba1228b3a199083c54b292098357182879a65421036ae302f14d2a68240d6050a1e9a550c409ef8a0bc354a9a0903df0c2876a95431026b01838034052211110c0a089408906405084a007e0cc) a1dZ))
 (a1dU 0xc06c4eac90d0ea0ec8ea4a486228264134ed0a6824057d80a6a1d9490c40a9300cbd4328a190294502a897653241024ca02d4f30a864208f4a0a29e594d084080940b3d44a9a1081b0141678a953241034a1838414212091110849088a06104c034007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1b2b3b3a82a2418aa1338a19190854bc32a0918531242a9876542310a4c4836f50c6a28414c4512e25d95084c28c8a0cbc5329a0905310c8a8796451230a321838054092111210c0c10a409088a062054030407e0cd) a1dZ)
 (a1dU 0x23b023031b3a2b439a8929a990a108454bb22918845485089a764253107eb0917134ca6824127920a2e6994c841243120bcdd32909a042c14297ba65324017d2283803405209140c10a208c064052031018807e0cc) a1dZ)
 (a1dU 0x506406546735876743142363521210b8769541302752883370cea68240f90c0aa1e5948c501f40c14d33c2920983e60c27a6985421037ce1838054212031110c0c08a4092054049028807e0ac) (a1dN a1dZ
 (a1dU 0x3323810841b2b9191ba2a89b21085bb44aa1009cdf44187a695241309a22918094212051110c0c10a2094064048830218407e04d) a1dZ)))
 (a1dU 0x322ba839a03b1bb21431289229b1188853c4b2a19082ac450a78965423012b2883134eca24680784c0a269d950c840e6980cd3b4290a182742429a6875423104e64832f50ca86240a2060a1ea5950c841408c0d43cb2a11882a40c2968a7523410546183805411221141088c40a089105202c007e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6028ca0caae826ca28c464e4682174f0ca8462146d80ae9e1950c80693300c4d3b1a1288527144987a6435210a4e191811409241121084a209088c06105404a030207e08d) a1dZ)
 (a1dU 0x847763047046654736215351432210ba98653210476a9033714ca62840fa4a0a2e6994c500a17140cd5b42a1900c511509ab6851234080a285805441203120c20a108c060849034018807e0ac) a1dZ)
 (a1dU 0xce40aeaceac0e8ac84862a4268426114f2ca86204ed6206ea5d950c841da3013c5b5212980b800c8978b65134207561858214112050c0a1094088864050848232007e08c) (a1dN a1dZ
 (a1dU 0x333b2b2383a1ab189a9221a91088544bb281a094cf181b978651234098a185805411209141082c40a209108886045202c007e04d) a1dZ))
 (a1dU 0x1d99418c1959d0dd510c48508c9442a259d4490c1ab6014bdd32a0901b55181986a75214036a2183411221141088c02a089108c064052028407e06c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1a83b0219a328932a2131a88904c3b5aa189053b241a78b6541320a763038034092411050a0c40a109208846205102881c007e04e) a1dZ)
 (a1dU 0x606365675830745654542314121230a9687542130954c052f14c8a6420fb4642a1e59504c82140c1454b3a9a1083ef1488a697542301836183811421241109084a089408a06025104c007e0ac) a1dZ)
 (a1dU 0x606562760732743574415233124510a978653214075a90316cf2a824610d09066a1d90d4482190c44d43b289218392181a986752314080e2838214112051090c0c04a408906085401a007e0ac) (a1dN a1dZ
 (a1dU 0x6eca0c80caaca684a82c2684624152f0ca864033f11229a1e5508c42792213543caa11884fb24278ba6543102a043038094212111050c0c02a209406405102881a007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLLR : E19B.Tree :=
  a1dN a1dTLLLRL (a1dU 0x3c3032832a2b40bbc321a41889929a110854c33a9a1080cea02a986753420119d403730eca6842023920ae61d94d080447240d5bb42992080c0242ab768532401180483314eca4682019460a629d948d004328c0d3cb421a9080e4148b8a6754231014e285714cea8460229c506de5a14c90407186254c33aa19080520c2a98675432010a41838092211110c0c10a408a060854007e1ca) a1dTLLLRR

set_option maxRecDepth 100000 in
private def a1dTLLL : E19B.Tree :=
  a1dN a1dTLLLL (a1dU 0x240caea870c90e290a70e4c8ca6264421512eca684200ca20aa25d94d080419440dcc33a9a108032442b986753420106488356f0ca648202f0a0aade194c90045e140cd433aa11880b62429a86754230116c483714eca846202d860ae29d9508c045b0c0cbdb42992080bc14297b68532401178283809441221090c20a409106081c007e18a) a1dTLLLR

set_option maxRecDepth 100000 in
private def a1dTLLRLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe0caca08cacee6828a4c6844622136f0ca84261409809a6de1144c827d8a144db3a29900cc7141897b6542301a0c1838034112411050a0a089208c062054048831007e08d) a1dZ)
 (a1dU 0xec8a2ceec80e48c8a82a664c2a46116f2ca846210c4a09ee69948c4121b140dc53ca11a80c380c46ba975312047201834112091210c0c08a029408846404a031007e08c) a1dZ)
 (a1dU 0x3b22c383281b3b1b2a1928a1089a104dd3b299200b5a2818ab675234106b4285809421241104c40a108826084903201c007e04c) (a1dN (a1dN a1dZ
 (a1dU 0x6cc0ea8b0c6e284caa86464221156ec6a82414f050aa2dd914c40a9d0a0c53db2a189053a0c2a87b6534102a78183803405221141090c08a109208c06405104a030807e08e) a1dZ)
 (a1dU 0xc0e6f0ac6ae0ac8e848246ac428621530ec8a46212b540aa619d148c063fa80cdbc32a1900c91281a89674523108a62850f4d2a86420fc05065da28d14842478644bb542289184170c29768a4532106fc183821405211141088c109088c06404a032007e10c) a1dZ))
 (a1dU 0x86105773606545712476345231364210a9678543210525083750ec84a620831122e59e14c9040a5220cdd3b2990a0226302ab8765432012a86030f52ca86240ba460a1ea5950c841740c0cc35ba892182e70c2987a6523401496183805441211120c20a089405104882c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x40ac8ca0e4acec62ec8a486622416f2d08a46213d9142e61d94c090666220bdcc32809a152a24187ba6423510a02309811441221103088c08a409046105202841c007e08d) a1dZ)
 (a1dU 0xe068e4a8ec60e24ca848ac6ca22641712cea82640e05409e6a1944c902178c143d4b299200bdc181986a74325108a2189821441209111084c089408826105202c007e08c) a1dZ)
 (a1dU 0x278606506457354732143653241210b879651430277a90316cf2a86420ecc90a2d9e550c409d6920c53cb2920983ba1829a7685241307702858054112031410a0c08a108c064052018807e0ac) (a1dN a1dZ
 (a1dU 0x3302b832abb23b22a091921898904d3b42a1081ccd241b97684352109a2191821441211103088c10a089408846045202c007e04d) a1dZ)))
 (a1dU 0x390b9b183b100a3b2a1b2a2b18a9210853c34aa19009fc841b78965432013f6903712cea846207e8c0ae259d508c04fc980d5bcb2921809232818697b5234101ec283809421211140c10a408a04c030818407e0cb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe0c20ca6ecc8ea884a6c64a8224172ed0a8624132d10ada25d14c80679220bcdb42298904c514276b894512039c62838114052411030a0c40a089206204883101c007e08d) a1dZ)
 (a1dU 0x506506457636728724432162311540a98765412308d8905152eca824611b890a62dd950c8061f0a854bc329218844d0c8798a65214308601858114092051210c0c20a4088261054030807e0ac) a1dZ)
 (a1dU 0xc102cae106aaec828ea286484c462170f2ca68420e8120ae1e59490c05ab240d3cb429a090369142a769853124073e1858094052411110a0c20a108c054048230807e08c) (a1dN (a1dN a1dZ
 (a1dU 0x39bb02b0a932a1aa0b0921904bb541a289054a0c2978b6534102a8c183811405241121088c20a049088c06025404903102a007e04f) a1dZ)
 (a1dU 0xccea0cecea81064e86826a46428a2152d0ea862412cd20aa1a5d508c063ca40cdc33aa09904b53028a9765423018e6603350ce684a212d05122a59d508c422e8a0c4b53a299084b40c88a697542310898183841411221109084c08a108a05204c034007e10c) a1dZ))
 (a1dU 0xeca0840b0c686ecca925068422ae42614cf30a84602cde206dda61490c059ba40d4c33aa1908335302b986754320135260334ed0a826406bc90a6d9e1508c047e920dbd3428a1901af142a6b785243011fa2838054412090a0c08a408905203101c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6e04a0c8a68c284caca8662241841409221103084c10a089048826404a03101c007e00e) a1dZ)
 (a1dU 0xec80eacae0c6a6eca862a4428864212f4d0a8264122610ae9da1450c0a44a20d5cc32a099048928279b86514302912303809403241120c40a049106084a02901c007e08c) a1dZ)
 (a1dU 0x5606553065576437441322314261087a965342107ef111572eca462090298069eda1148c05f70a84c5b3a899203e6142ba6795431208121858214052090c0a1094088864052049030207e0ac) (a1dN a1dZ
 (a1dU 0x2716024043646544175335267210a89675312409c4885841421211105088c10a089206045402c018207e02d) a1dZ))))
 (a1dU 0x194218098e1591d9d4e60dd090c55044829e6194c90407042153cc32992008e0841b89765432101e4a05712eca864023c940629e59490c4078941453cb2921808f12819b7864253101ca491730eca8462013890ae61d9508c0427120dc53b2a11880ec150b79865234101402856f30ca46802280506de2594c9040728625bc4b2921880550c2b78965243010aa183809441211120c209108c060834007e1ea) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6e08aec6aec90c4cea8228464621370eca86421440906e25d94d04827e8a45c4bb298a104f9144b87964523109fe1a18214092051110c0c10a4090888462054030207e08d) a1dZ)
 (a1dU 0x7042476065675427186542313523108b976514320866485370eca2860515490626dd950c481de0a144d3b2291883c50d08a976524310888191811421241105088c08a208c061054030207e0ac) a1dZ)
 (a1dU 0x580499419d1d4dd890c9558d084421e6994c4811aec40cbdb42990a0387142a68b75123406a21858214052090c0a1094088864051048232007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x3c03282b3b2a0a1931229899085d3b42a118854224497a86543210a843118414112051090a0c04a089208906205402c018207e04e) a1dZ)
 (a1dU 0x1d80d41d59195d20d45588d10c48482ae19d490c424e9214dbb42a1180caa241a879653421095e311512cea8426107050aa619d50c40a0c0a0dcb43a29900bf90d0a97864325109201898094112211030c0c20a4090489060854007e0ec) a1dZ))
 (a1dU 0x3832a83a32429b43a1c38a1b1289910853cc32990a0326502a798654320158ca0352f0ca68420768a066a19d48d040eb9224d43b289a10249242a98675243102ec4834f30ca62840c9050a5e9a14c9041698a0d43cb2a19083220d0a78965342103f01838094112211050c0c2094089064030807e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x8654707565787425614334212130ba876425310a4a491570eca206853bc906e29d948d0428f8a25bd4328901a4eb141b8796543210a3c1a18114092211030c0c20a4090888460454031007e0ad) a1dZ)
 (a1dU 0x667206207354576673451323154120b986751243081aa0534d0e846a20ffca11e61a944d082040a14bc352a1900c0b1417a689543210850185841405209121090c109028886204c034007e0ac) a1dZ)
 (a1dU 0x3b203933a82929bb2a2918a3089a1055cbb28a18137428189b675143206e8285841409211104c10a088826404a03201c007e04c) (a1dN a1dZ
 (a1dU 0x133a019031b2a3aab209891aa09054c33a9810a4d74419b8675230419b04838114092411030a0c40a089046045202901c007e04d) a1dZ)))
 (a1dU 0x56876307166057184764514234253210a976842531050d41134f0ca64802a16806e1da94490c124a215bc34aa19009eb4418a6975342104f25036f50c8a46209e06421aadd508c41350c0db43d2891a0284142b796a5234103242838092411050a0c20a109406084c019007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x981941d1891dcd5c595108c4c842de5a1490c42668a0db4c3a298904e30d0a8679510243978183841403221111088c20a109088846044c034007e06d) a1dZ)
 (a1dU 0x382b031bb41a342ba90aa1b2119088544bb29a100c825088a67954213082448514cf2a64208e1490629e594c8502418c14c33d29a0903dc0c27a689543102902183805421203141090c409208886085102c007e0cc) a1dZ)
 (a1dU 0x137605406561575847563421422310a8967521430750885172cea62480e8090a6e19d484c11ca120cd3c32921883650c88a9765432107241858114092051210c0c20a4090261054028807e0ac) (a1dN a1dZ
 (a1dU 0x380b33981a32aba22b119298a108544b3aa09904ca4428b97645123098c4858114212091050c0c08a409206105402a018207e04d) a1dZ))
 (a1dU 0x5c188159d19d46095d1948d050cc8429da25508c4181c2153b44aa1180b03841b67985423106069056cf30a84602c0d2066a1d8d09441a59825cc33a29188320302b986745230164060352ed0a864209f090aa5da150c8053e120dbcc32a190827c182b79865432014f8303821441211108c10a408885202a01c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x34035051546552764631241230b9786452103a685038214112051090c0c40a109048826204883401a007e02e) a1dZ)
 (a1dU 0x703743378650724654652134511620789a654213086a3050f34ca48602dfc6062a59d44d081e20a143b54a91a084450c48a6975134207341858094052211110c0a4092088260854049007e0ac) a1dZ)
 (a1dU 0x81bba3303a8b9ab2a329218a119085c3cb2891824254818a67954213082048514cf2a84207028906a5e194c85020d8c14c533a1a900bf11489a7685231407482858054212031110c0c10a408886085401a007e0cc) (a1dN a1dZ
 (a1dU 0x2830a9bb281a32a239b1129a10884dbc32818924cf60189b765234109e6289821409211141082a049088c064051048432007e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLRLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1c0d99195c195d0d44d090848d442ea1d94850c285b00bc534a1a9084f6148876a94531209ec1a18214112091050c0a4091088862054048430207e06d) a1dZ)
 (a1dU 0x72056510656574817163523442310a89765432108af103750cea2468115980626d9d4c4901e78a0bd5b4a10a984400c49ba675231407201838114092210c0a0894088464052049030407e0ac) a1dZ)
 (a1dU 0xc0e2c8e10a86ecaec2a26846484a2170d2ea86240dad20a2a59d44c901bb181454b3a92180b731418a6975243016e4183821411209141084c02a408905084c032007e08c) (a1dN (a1dN a1dZ
 (a1dU 0xe802402686ca26ac8ec468a4218054112091410a0c40a209108886045202c018207e00e) a1dZ)
 (a1dU 0xcaec0ca0cace86870e286a46844221712eca68402fe9122e259d504c0a35220c54bb2299084152508a9675142308524850f52ca642812ac609e6a1949040e4f0c0cbc532920984190c279a865421038361838054032211110c0c08a4092061054028807e10c) a1dZ))
 (a1dU 0x15c5d94048189cd9511ce0d9090494c42a5a1d50c8407d420dd3c32a19009654819b86751432028a485570eca48602460906ae1d94d0805858c0cc53b2918a030814298a76534210358283821411241104c08a108c062054018807e0eb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2607506557426745146343122310ba768452310a1c4852f50ca8460343860699e25508c427c0625b3c4aa11884cb0c2a7698452301996183809403241121090c20a049108c06085402a007e0ad) a1dZ)
 (a1dU 0x75602806565774256441233154231089a675243108f5083734cea684210151066e1d944c901d8140bcdd3212898450188a8b7653124072c303811441209120c08a209406044902c018407e0ac) a1dZ)
 (a1dU 0x640477606567457341532235421109a786435210797111750eca86402f3580626da94c8501e60a15cb542a109836f0c26ab8951420378c1838054212030c0a1094088864050849032007e0ac) (a1dN a1dZ
 (a1dU 0x3031b2323832b9a8a91a2a1190885cbc32a18904d660198a674135209a2289809421211141084a409108a06045084c030207e04d) a1dZ)))
 (a1dU 0x6eec2e6cc6ea0ca90826824aa468421134eca648028fe406ea19d450c811ea215d43b291a00a36441ab786532401438503712cea486208a450ae259d490c04d50a0d5b4ba299082110d08a7965432102461838094211050c0c10a2094064048831007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc0b0caae208eec8824a6642864c1530eca86241475806629d95084c2768a0b4c53a98a105160c4987a65431209a21838414092051110a0a089208906205044c034007e08d) a1dZ)
 (a1dU 0x303283aa8c1a38b43a1a1288a119305c3cb29920845f482b87965431028d8903152cea864031e4942269d90c9406398a2543cb2921884770c8789a65234017a6183809441211121084c10a208c060250834007e0cc) a1dZ)
 (a1dU 0xc024cb00ae48ea2ceaa284686c6421172cea82640e78c09e2699448d01ca8c13c4d3291a00b55181896a7543201746183841409221111084c02a109085404a02c007e08c) (a1dN a1dZ
 (a1dU 0x70627150766541616543435231207a689530214978483811441205121088c08a408a06105043021c007e02d) a1dZ))
 (a1dU 0x2c60ae40ce8aac50f0e28ac48686242172f0ca46820c1ca0ae5e1948d00583140d4bb4292188307242a976852430160c4836f30ca48620c1c60ade619490c05830c0d3cb4291a08307142a796852340160c2834f30c84a620ab0322a5e1908d4415606253b4c2a190815b0c2a76985432012b41838054092111410a0c10a089208c064007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x21706558717251436624332410b9786531420a6a189803421209141090c08a409048a06045104c030207e02e) a1dZ)
 (a1dU 0x7036347065432867522534115421609a67852413093ac0530f4ca86420fac64225e994508c2378c1454b3a9a1084161488a697542301832183811421241109084a029408a06085104c007e0ac) a1dZ)
 (a1dU 0x3902b31832ab3a41b8a9b11a21088544bb2a190841b881ba876521340834c02f56d28a462105c54226d9d44c902058a0bd5b4a10a983fe0c49ba675231406de1838214092110c0a0894088464052049030407e0cc) (a1dN a1dZ
 (a1dU 0x141d1c9815d959518c5094c5048c2de299508c0677240cdbc32a18904ed25098b764325109c8289809411241121082c40a208846045083101c007e06d) a1dZ))))
 (a1dU 0xe2864e0ca10acc8e30e84c64a82a4261152eca468204d2406e59e1450c80afa215cbc329a1009524418b7965324102d0503134cea6284052050a26d9d4c9004890a0c4bd3291a081580c2897a65234102561838094051110c0c40a1092062048834007e10b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x13832839bb2190ab18aa229190b05b4bc2298905140d0a79684213509c4185805421211141088c40a209088906045022c007e04d) a1dZ)
 (a1dU 0x300aa3982bac0b439b12a18b1a09105c4bb2a1900c4a4509a8765214308d2484f370ca284611b0609e6e194d0806368c0cbd4321a900c3c0c88a9765421306d4185805411221141082c40a109086085202c007e0cc) a1dZ)
 (a1dU 0xc0e6eca0ca8ace8ec6a2648842642172cf0a42860e0510a6a1d950c409c7980bd4c32a10983821827a6895321406b41858094052111210c0c20a4090254049028807e08c) (a1dN (a1dN a1dZ
 (a1dU 0xe2cc0accaca8646a48482261841421203111088c08a049028a06105404843202c007e00f) a1dZ)
 (a1dU 0xf0c04202ace6e64ca8642aca886421134cea82460dee106ea59d4508c1bda20d5c3b2a091837b28198b765142306f6303841409205120c04a089106404a02901c007e08c) a1dZ))
 (a1dU 0x414819519e0d609da0c5d914c8c50842e5e1948c501932415cbc329a1082c64819a86753240159e483530eca6824078460a629d950c840f00c0d44b3a192882aa14498a67532140460285314cea8642058c506a59e10d4841910644d433a909a01f70c2a98675432103ec1838094052111410a0c10a208c064050807e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b3b2b3a0439c1918aa3210a990854bb41a1288531244a9867543120a3e483512ec6a82414c4622e25d9504c828f8c0d43cb1a09285300c2a9876543210a461838414112051090a0c04a089208906205402c007e0cd) a1dZ)
 (a1dU 0x300bb2ba0c3031ab399a10aaa119085d433aa189049c602ab68754310293ac03512ec8a642126c6422a59d4d08061e0a44d3b429188242b1419867a5231409321858114212051030c0a089408a064051048807e0cc) a1dZ)
 (a1dU 0x1d941cd5c8108dd995084d11458c482e2a5944900df3240c5cd3298a103a42828ab675314027c2283809403241110c40a108846084a03201c007e06c) (a1dN a1dZ
 (a1dU 0x1b3922a404139a320932a98931885c53b292009cdc181a97864231509961858114052091210c0c20a0494088264050829007e04d) a1dZ)))
 (a1dU 0x3a1b90b0439009ba32b2a30a92a1990853b44aa1900aa5841b679853420154a903530eca864206bcc0aa61d950c804cd980c5bb52921808ff24197ba65423011fe303841409221110c10a088a05402c018407e0cb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3506405657638476542121433120a9867435201a50491516eca8642146460a5ea19508c068f8c0d3cc32a1180d270c4b78964513209da185809421241111082c04a109208c06085402a007e0ad) a1dZ)
 (a1dU 0x505375605674654763621344213120b976852143082088514d2ea8642122ca422a5d950c842150c13c4b529209842f14297a685243019122838094052411110a0c40a209026084901c007e0ac) a1dZ)
 (a1dU 0x1c5d1d949d8055d950950c4d890c42a61d94904c1d9e0143dd32a09813b2181a698b5234016fa1894092211110c0c10a0894088264052028407e06c) (a1dN a1dZ
 (a1dU 0x3031ab818a0bbab0a291a29118b055bc3282118ccf60178b695130429982838214112091030c0a0494089064050448832007e04d) a1dZ))
 (a1dU 0x181c59d15c158d60ca1c514c50918c842e5e1950c8059e300cd3b429a1082e4248a9768521340648485350cea864206309069e6195084c1820c143d4b2a190829718198a675241304722852f4d0a648207885065e29908d44181862533cc2892182210c2978a653241030a1838054092111410a0a089108c064052007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x74065460546414235356221130ab867452130a666038114412051090a0c20a089408825104843202c007e02e) a1dZ)
 (a1dU 0x65065527374624876312441263510a79864352107d90914f30ca82406e92106e269950c482122414dc532a188148124179b86534120906285809405221140c10a028c064052031018807e0ac) a1dZ)
 (a1dU 0xdd1d581d410595115c99450c48d881ee9a5508c41ca9214dc352a188142f241a9b8651420385c303803409241104c40a088906105202a01c007e06c) (a1dN a1dZ
 (a1dU 0x10cec2cea0e28ac8a824648626a41350ce8a46033fc906e29d9508c427f8c1533c4a299084fc0c8a89675423109f01898094212111030c0c10a409208846085402a007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLRL : E19B.Tree :=
  a1dN a1dTLLRLL (a1dU 0x340ba3032a0338aacc1bc239a9a119090854c3b2a19080cc882a9876543201199103730cea6842026980ae619d4d08044d300cdc33a91a080c72429b86752340118e4832f50ca648200ec60a5ea194c90041d8c0d3cb42299080d815098b6752431010c285316cea48602218506da5e148d0406b86254c33a9a1080460c2a986753420108c1838094212110c0a4092089060854007e1ca) a1dTLLRLR

set_option maxRecDepth 100000 in
private def a1dTLLRRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1c1581d5915d9d8c594908d0c4482a5a1d4c090684220c54bb298120d09301798a6512430a0c1898114412091030a0c08a049405104843202c007e06d) a1dZ)
 (a1dU 0x39883ab2b83b3a1b2a3122a19099084c533aa11884328428a9674523016c9083750ce8a46210c910ae699d508c05b2220c5bcb229900c43281a7b96543201886303809411241120c20a109406044c02a018807e0cc) a1dZ)
 (a1dU 0x11d8091959cc1cd5d084c9558d08441e2a594c5009aec40cbdb42990a036e142978b65132406da1858054212090c0a1094088864051048232007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x28aabb02338a30a1921299930844dbb211828d3b142a97b6432501a761898034092411050a0c04a089408906205104c030207e04e) a1dZ)
 (a1dU 0x6c0e2ec290ecb06caa428864a6421314eca82460dba10a6a1d945080db7420c5cbb2990a035224289b765231046a4283809421211140c10a208c064050230418807e08c) a1dZ))
 (a1dU 0x3ab3b2832a02b1baa1139921898a10b054b3c2a1180b00a01b78a65423106069216cf30a46820c092066d9e948d0413e12244bb5aa18901d32428976b5432012384836f14ca86420c0460ade69950c8052f0c0cb53c2a09902fb14297b685423015ea2838052411090a0c40a088906205101c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x860a80ca8ce4e6cc462ae8a2264172ed08a42613e490ade6195048c27c8c15b3c4aa11885130c2b9876452103a561838054112091210c0c20a409108886025402a007e08d) a1dZ)
 (a1dU 0x206567551270174476416533214230b98765142308c4a0536d0ea42609190a069e1a50c9442270a23d4b42a118836e1427a6985423107aa1858414052111090a0c089108826204c034007e0ac) a1dZ)
 (a1dU 0x778306508436815754645322411320a8976523140780a0530ed4a24860da450a5da290d4841b186453b44a921883ae0c29768a5342016a41838414052111090a0c109208886024c034007e0ac) (a1dN a1dZ
 (a1dU 0x2c042ae684f0e6c8ac6464a28c21750eca6204933c906e29d94084d2698a0d3c5b29a1084d40c8b78a65012349821838034092111050c0c10a2094088464052030807e08d) a1dZ)))
 (a1dU 0x41036065465751848673536241221309a87653240143b20374ed0a864028811062de595084c11314155bc3292180a252818b9764523104142a1134eca6480280c50629add0d48410406444bd32921882130c2897a652431023e1838114211090c0c40a0492061048834007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3606504767232742164543512310ba786543201a40503316ce8a246135050a9eda114840e8d0a0d4bb42a09904ec0c2b67984512039e41838034052211110c0c40a109208886084a034007e0ad) a1dZ)
 (a1dU 0xecaf0c0e60cad06ca86482a42286417152ca24806f1d2066e9a1490c0622924545cb2891a03931827ab8652140386c303809403241110c40a108846085202a01c007e08c) a1dZ)
 (a1dU 0x386505204254767634512132463108ba69514320744484f572ca82604e88606a61d94c9041c00624b55c28a19039b0c27a68b541302736183403209141090c08a049208c06405102a007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x630eace48caca482866421821441205109090c04a089108c06105204883402a018407e010) a1dZ)
 (a1dU 0x4ee86aec0cae64ca8a26842c86421134cea8642123e10a2699d50c80647c20dd4b3a2990848f442ba96745320191e883570eca8642123ca0aae1d950c80647940cc5bb22990848f18298b7645320191e303811421209140c08a409206104c02a019007e10c) a1dZ))
 (a1dU 0x32ba0328231bbb42141299229898b1085cbc32a1890307482b9786534201570903350cea48602c8c906a61d94d04819d0c154c3b2a11881df181a986742351063e289530cea846208f8506a61d9148c413d86854bc329a1081bd0c8a987654231022e183809421211141084c10a208c064050807e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x76076025735751624314245310b69a7540312a683038114412091050a0c08a209408826045202c019007e02e) a1dZ)
 (a1dU 0x3032a3c0b2382b3bb220a991099a905cc3b2892184615029a6874325109445094f0d286a421134521ea1a5490c41b88a14bc352a1900bcc1417a6895342108e21858414052091110a0c109028886204c034007e0cc) a1dZ)
 (a1dU 0x602706568346728573432511534210a897653240181a882f712ca4862103ca0a6299d4c9005fc0a243cd32a19083ee0d07a8965432017c6183841421211109084c08a209106024c034007e0ac) (a1dN a1dZ
 (a1dU 0xe02ecaf0404e8aca4c866c48622172f0c8a46033a580626d9d14c842640a1435bca29081ce4141897b65423109d41858114052411030a0a089208c062054048831007e08d) a1dZ))))
 (a1dU 0x1d85a0980dd4049d951d0d50c850c944299e614d04809ec41543cb2a1900938881b876a532401264883570eca648204f0c06a59ed490c409d920c3dcb28a11813a18287b965243012483038094412110a0c04a209405082c019007e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc0eaacce60a8ea848a268c226441750ec8a46213d584269e19404c9277300cc533a82118d12141968b7413520a181898094112411030a0a049408906085044c032007e08d) a1dZ)
 (a1dU 0x17065160656743347432532145210a97865234108cf10934f0ca68205196206ea5d9490c4234b01545b4a29908448150698a75214308b21858214112050c0a0894088264052048831007e0ac) a1dZ)
 (a1dU 0x99c18dd1d8c21d5951450c9054c8421e69950c409abc40bcdb42a109838d142698a75231407181858114052210c0a089408826405084a031007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x2b02b82a3b3298b1220a9119885c3b4aa190853d241b7896453120a7a303803441221109084c08a049408a06105202c019007e04e) a1dZ)
 (a1dU 0xcae2ce248e0c7306e864a828c46a216f12ca48603259122a1e594c9005d3a20bdcc32a11884962508a97652341074e484f350ca46821090509e6a1948d006108a0cbc532992084210c2978a65324018481838054032211110c0c08a4092061054030807e10c) a1dZ))
 (a1dU 0xc4acee6808ac8e4ad0e68a62246c42134d0ea6284088610aa61d948d004a9c20dd33c2a190826d4419ba765324012ac6032f56ca84260ba460a1ee9950c8415e8c0d435ba892181b60c2b97a6523401366183841421209110c04a109205404882c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3547658706587636514224313120b9786532401a20483714eca468213fc512dea194480d2700a0dc3cb2291885020d0b7896415320a1c1918114092211030c0c20a4090888461054030407e0ad) a1dZ)
 (a1dU 0x13182ba033a1b139ba9b0aa0aa11085c3cb289920494281a867951342084048950cf2a842610389069e6195084c2100c853cc3289a1040e181a78695231409282838414112091050a0c20a109088846401c007e0cc) a1dZ)
 (a1dU 0xceaeec84ec0ea8c8a482626c4a621512eca28460f9300a5ee1950480df18c0d4db42192883e00c4b86a75243017301834092211110c0c02a0894089064052028407e08c) (a1dN a1dZ
 (a1dU 0xb3182380a39b2a9218a92193085cbb42899204dbc018b7a653142098e509441205121088c04a089108c06104a034018207e04d) a1dZ)))
 (a1dU 0x338b8b0310329c123b42a2299192a08854c3b2129882a188889a76532410541103714cea482608c110aea59d508c04e6220d5c33a92098288242ab9675324014ac483136eca68420a74606ea1d9508c413c06855cbb291a082930c2ab9765234104ea1838094212050c0c10a2094064050829007e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xec0c2ae690d0e6ca8c6468424a21350ec826a41468912ae1d948410e6e120d45bb2810a1ceb141978a64251309d21918094052111210c0c10a4090288462054030807e08d) a1dZ)
 (a1dU 0xc10eec860e8acaeca84a2866c2424172f0ca28640ddd209e6a1944d0821b0c14bc53292180be318198a674532108882a1821441209111084c08a408826105201c007e08c) a1dZ)
 (a1dU 0x42602ae0ce86e4a6e8682caca8442152f0ca48620e38a06a5da14904c1c7120d3cc32a118838e181a796854213071c283841421211105088c10a209088846401c007e08c) (a1dN a1dZ
 (a1dU 0x5815c1951d45d954d189048c84c2ea1d95048c266940dc533a892184c9144a97685012349981838214092031110c0c40a109088846044a034007e06d) a1dZ))
 (a1dU 0x1cd81c5951c1855520e11d504898cc842a5a1d14c8417250154b43a29900ae4a01b98675432105c8c05730cea86402b918069a61d508c41a58c25b4c3aa190820b182b69875432014163036d2f0a864209e050ada5e150c8053c0a0d33cc2299082780c2a67984532014f01838092211110c0a109408a064052048807e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2b33388122ba239b12918a09a85d43b2098295381429a786531402a6e189841409203105090c04a089108a06205024c034007e04e) a1dZ)
 (a1dU 0xc0caeac0d06e8ac6e88624a246842170ed28a640311d142e1da54c900613a20cd3c329a0904a6282a789653420188c3112f50ca68240e88609e26994d040a430c0c3d34aa189049914279a685341028ec283805403241121090c10a089406204c018807e10c) a1dZ)
 (a1dU 0x3032bb2843231a39aba192889912085c34ba1a9083f8488a87965134207d4905350cea862050a4c069e1a514c841fb8a844d33a892183e9142896a75124308501858094052111210c0c20a4088254049030807e0cc) (a1dN a1dZ
 (a1dU 0x1d1d811914195d894d90484c548c2e1e5950c8067b220c4d3b2298904f5302978a63542019e8191809411221141084c40a109205024a03082c007e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLRRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xa0e6eacea0c8ca884c262a486421712eca42807441405ee5a1148c427d1283d434a980a1508241867a94135209fc1898214112091030c0c0894088464050432029007e08d) a1dZ)
 (a1dU 0x382923b032b2b9c10ab29218a399085cbc328a19045f4829a8765241308b6485350eca482071609062699d094c06250a4543cb21928845d0c49a8765431207721858114092051410a0c20a088c064051030207e0cc) a1dZ)
 (a1dU 0xae0cec60ca8ecae6c826446284a210f52ca84206d7e205e2da94904c1bd8a13c34d2921883510c287b9a5423016f41838114052210c0a029408886405084a031007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x42b832abb0b90a9a3321191a0854c339a1288542144b9687435210a841918054092111210c0c10a409088a062054048430207e04e) a1dZ)
 (a1dU 0x45021372517658746613254364210ba8965421307c28857152ca842070191066ea1949040db4120cd5c3292180c01148a9b865213406bc2858114052030c0c20a0894064051032018807e0ac) a1dZ))
 (a1dU 0x30323b1ab00a3a439c3288a1a92919085cbc32a1180b166019a7685132405f848534d0ea84620b449069e6194c8501130c143d4b2a190815418197a8642531041e2914f2d0a6428051450a6299d48d040998a0d33cc2892182940c2978a6532410516183805411221141088a089108c064052007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6017016654736733241546235210a8b76543120a4aa054f70ca862054354066dda114c8068b924354c3a29180d0c241987b6542310a5c1858114052411030a0c089208c062054031028807e0ad) a1dZ)
 (a1dU 0x1819459c14d5d91e0d1144c8c850982e25d9490c423ca245cc33a909a04624428b9765341208b6485370eca86205178906269d9148c064b8c854bc3211a884780c47a9865342108de1858414092051110a0c20a089026105402c007e0ec) a1dZ)
 (a1dU 0x39b00a032a8bb9b32a28a11b112188544b3aa11883c3842b9876524310786905841409221110c10a088a06045402c018207e04c) (a1dN a1dZ
 (a1dU 0x166401307565732345513264210a76985432109b18034052091410a0c08a049108c064049032018207e02d) a1dZ)))
 (a1dU 0xecae8c0ca2c026eae6ca82648a46842150ed2a8640292a106e5a1d448d0124b015cc33a9a100a48601ba78653421041051174d0ea684204d8a069e619490c41238c0dbd342a190822a1509786a542310406283809421211140a409208906084c018407e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x94150194dd9215d84d50d0849842e9e190d44828d9445bcb42a1098519150a9768432150a46185805421211141088c08a409208906044c030207e06d) a1dZ)
 (a1dU 0x58567626870725654431212435310a89675324107af803570cea682411f490662dd950c4823e8c0cc53b2891a04400c2a98765324106f4183411205141088c04a209088c064052029007e0ac) a1dZ)
 (a1dU 0x4a06d08a0e4cc830aeca6e8486224150d2ea68420de0a06a19e54c9041bc120db44ba99208378181b68795342106f0283805441221109090c20a409108886041c007e08c) (a1dN a1dZ
 (a1dU 0x6527034026737643145261452310789a6504123982303809421211141082c40a049206085042c019007e02d) a1dZ))
 (a1dU 0x32c3b1982b3839aba332a209190aa1084b53c21298834390898a675324015d52036f0d2a42860d0910ade1a550c8055da20dc3d32992083412849a6b753421055e50350cf6a84620d00942ad9e5490c050d120c354ba8a19033f18296b875243104a43038094051210c0c10a2094064028819007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x66057065565654312142323140ab679503421a66489803421241109090c40a089208846045102821c007e02e) a1dZ)
 (a1dU 0x3313832b0239b992ba0a1299aa09085c3b4aa11883cd4418b6975214308f650352f0ca2648112460aa61d950c841b80c0bd434a89a10468144a98675432107622838054412111090a0c08a409106204841c007e0cc) a1dZ)
 (a1dU 0x103281bb3aa32bc391a309a918a0905c4bb29218841f448b986752134081a885172eca2486108ca0a26dd9448c120d0a0cc3d3291a083ef0c47a9865342107881858414092051110a0c20a089026104c034007e0cc) (a1dN a1dZ
 (a1dU 0x10118b203a32b9b0b9a2ab2118903dc34a898124d924179a685124309e0289821441211109084c08a408906205043021c007e04d) a1dZ))))
 (a1dU 0x746637065065446727823231541521309a8765324013bb20372d0e84a62075d122ea19d508c40e4220c5bcb2989201dc282ab7865234013b6503370ce8a46206f054262d9d508c04c88a0c4bd32921881d30c2897a652431039e1838094211110c0c40a0492061048834007e12b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xb004e0ecc2a4ca648c2a88664210f2d4a8642145e106e5e9914c8428ba40c5d3b2299085163029ba67453210a2a603811441209120c08a208c05104a034029018407e08d) a1dZ)
 (a1dU 0x605757607646375473413253214210b879654231087490570f2ca84602f752069e1a50d4842288a453cb42a1890406142986a75132407041858094052411110a0c10a208c054048230807e0ac) a1dZ)
 (a1dU 0xcae80a60eace26a8e2846c6a448214f72ca24860e6860a1ee9950c409ca8c0d3cdc29a1083980c267ba85142036f41834032091210c0c04a109408886405102a007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x746407552516433216524310b9a76531204a8e1838214092031050c0c02a049408886405104a032029007e02f) a1dZ)
 (a1dU 0xcace0ac08cc6eaf06826a848644221712eca8640311d142e259d44d00a0ea20c54b3aa10984a624287a96523140946304f152ca642092786065e2990d48424d8644bc5329a0903b50c278a965341028ca1838054032111210c0c10a4090862054028807e10c) a1dZ))
 (a1dU 0x50eca8ec0ac6eca50ec66a28284462152cf0a4862081a10aa61d9490c047cc20dcbd3291a00967481ab76853421036e483572eca84260ba460aea1d950c8055e8c0c55b3a990a01fa1428ab67543201334283809411241120c04a108c062054018807e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6e0e2ca064caca4e868a284261841411205103088c08a029048905404a03202c007e00e) a1dZ)
 (a1dU 0x1c1cdcd8d9d41951d91890c50485482e619d0d484239a84544b3a990a04185028a697543210940520f30d4a682411c050a5e1a9490c064c8a0d3b44a91a084780c48a6795423108581858094052211110c0c409028a060849034007e0ec) a1dZ)
 (a1dU 0x311402b032b3a1a1ba18a9a288910544b3a29188400c02a98764532017ff803172d48a6402fc4905e6e99508c05f88c0dc3d32289903fe0c269ab85432017fa1834412091110a0c10a209408886045202c007e0cc) (a1dN a1dZ
 (a1dU 0xecec20a68ecb06ca8c6468424a21570eca280473789069ee1948410e700a0cbc532289904c90d0a87964352109a81918114092211050c0c20a4090288461054030807e08d) a1dZ)))
 (a1dU 0xeacd0e0ca8c0e6ae84ae6246868a2421350eca84602b6a806e1da54490c16ca215c3b4aa190097a4418a69753421050850514f2ca684205b4a06de29948d0416b8c24b55ba9a108179181a6b7954230138a2838092051210c0c10a2094064048819007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xee0ac0ea8eacce6c842a28646421730cea28461480922a25d9484d02758c0db4bc2299084e40d0b87695102439ba183841403221111088c20a109088846045402c007e08d) a1dZ)
 (a1dU 0x1991c1d410da1d51d8c514c8c944842e5e19504c8246241543cb229180c744819a76854230192048314f2c8a462112460aa25d9508c41f70c0cc5339aa10848f148a89674523108a2283811441209121084c08a408a06205101c007e0ec) a1dZ)
 (a1dU 0x74676507301465446315234326251098a6752341073b085809421211140c10a208c064050428818207e02c) (a1dN a1dZ
 (a1dU 0x1233831039b29bb09b22a91a0890544b3a98120cd04419b8675230419884838114092411030a0c40a089046105202841c007e04d) a1dZ))
 (a1dU 0x3a13b3ab00bb2a33aa9b121890a18453b4a98a01355841b7a695134206aa885809421241104c40a109026084902a01c007e04c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x290290232bb28b99232a189908453b49a8a1053f244b7a86453012a7c303821441209105090c04a409088826105202a01c007e04e) a1dZ)
 (a1dU 0x3b1838bab00b9a2b2a28a121911b084d433aa118847e841b8a765243108fc90336f4c8a426114ca422e9d944c901bf940c3db52128984531489ab675312406fe283841409221110c10a088a06044c034018407e0cc) a1dZ)
 (a1dU 0xaeac0a4a0c48ce6ca84c286862e24172cf0a642810dd10a9e61948d0421b0c153cc3299200bc2181a89675423106a62858094052411110a0c40a109206084821c007e08c) (a1dN a1dZ
 (a1dU 0x195d01901951521cd5084858c48c2a59e150c48279a213d34c2a11884e22429b76845310298e483811441221105088c20a029406085102c01a007e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLLRR : E19B.Tree :=
  a1dN a1dTLLRRL (a1dU 0xaf06c09030ca2e0a86ca88ea8426c44261530eca8642030f00aa61d950c80461e00bcb54291a080c3882796a85234011871036d350a6482030d20ada6a14c900461a40c5d33aa19080c33028ba67543201186602d6f14a4682030c909ade2948d00461920cbdc52992080c314297b8a5324011862834412090a0c08a408905203101c007e18a) a1dTLLRRR

set_option maxRecDepth 100000 in
private def a1dTLLR : E19B.Tree :=
  a1dN a1dTLLRL (a1dU 0x65057167841065446378673432132521079a865234100fb084f350ca468021f610669e1950c8404b3014d3c32a1900896601a967853421008e8914d0f2a864200b110a9a1e550c80416220c5cbb2a190806d3028b9765432010da6030f34ca6842033c60a1e6994d0804678c0c4bdb29a1080670c2897b65342010ce183809421211140a409205104c028807e1aa) a1dTLLRR

set_option maxRecDepth 100000 in
private def a1dTLL : E19B.Tree :=
  a1dN a1dTLLL (a1dU 0x7626581707356473065478214153232410987a65432100ef10530f4ca864021de206ae1d950c8401fb0155c3b2a190083f601a68795423100c08854d0f2a846021811062e9d950c8403318145d3b2a190086630197b685432100dc2852f6d0a864021b8505e62d950c8403b068434dba91a0802f0c2869b752340105e183811421241088a209405084c031007e1aa) a1dTLLR

set_option maxRecDepth 100000 in
private def a1dTLRLLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x588409819195e15d490d14cc4482a1da51484c263a213d4b42a09905052427b9685431029e44838414112091050a0c08a209026405202901c007e06d) a1dZ)
 (a1dU 0xc6cae0caec8ea6a8c24a8864264217350ca24860ee920a2e6994c84121c940c55b4aa09183b9142a8b6951420380e283803405241108c40a088906104a03201c007e08c) a1dZ)
 (a1dU 0xcec606c0ca86c8f0eaa86242484a21712cea68240d71409e26994c5081ad0c1453cb291a00b5b181986a75342016ae183811421241109084c029208c060854029007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x19959cc0d1d150d484494d18842629d94c50829d0a2544bb2a1810d331419b7a6541032a76183841409221111084c02a049088a06105204c034007e06e) a1dZ)
 (a1dU 0xdd941581915d099cc559108c4c842a61d914c84256e085cc3b29a0904acc019b876541320952503516cea826412a45059eae144d082438624d43b2918a03fe0c2a98765342106cc183405209141090c08a049108c06404a032007e0ec) a1dZ))
 (a1dU 0xcf0f0c0ca0a8ceca90e86a824264462134d0ea8264081a10aa5e194c9004ba420dcbd32a1900aa04819b8675134203ee485570eca46802454906ae1d94d08056b0c0cd43b29a10820b148a8b6753420126e283821409241110c10a048c062054018807e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x101d559d4c1598d0c58949050c842a61d94090c685b00cc53b288121d2a141786a94152309ee191821411241103088a109408846085044c032007e06d) a1dZ)
 (a1dU 0x303b032bb2b1a3ac1a1a0a912098905bcc32920984214828b976532140924485316cea8462122c542269d94d0805cb8a0c3cd32990a042e0c28a796523401912183821441205111088c02a088c061052034007e0cc) a1dZ)
 (a1dU 0x606837608546758657354214122130b9876543210776905172eca26804ed09066299d50c409de0a0d3c4b2299083620d08a796534210708191811421241103084c08a208c061054030807e0ac) (a1dN a1dZ
 (a1dU 0x33033832b22bbaa2a1890a11918854c33a81209cd3241b89674351209a41918214092111030c0c10a409088846045402a007e04d) a1dZ)))
 (a1dU 0x58776507465073167365436421422310a97865243103af41134ed0a64802682806de1a550c804f8220cd3c328a1901f22829b7865243103de5032d14ea462807c460a9ee594d0840f68c0d3db4aa11881d1150b786a54231033e283809241121084c20a109406084c019007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4ae40a6086cace82ca868c6244214f30ca8640347110625ed950c8428e9414b5bc2a09184e514267b985432019c6283805403221141090c20a409086084c03101a007e08d) a1dZ)
 (a1dU 0x646706506463748573543123122150b987654312086e885512eca64802e05106629d948c501ee8a14c53b2a19084520d098a765243017d01838094212111050c0c40a2091060248834007e0ac) a1dZ)
 (a1dU 0x1d41959005d5c59d91048cc854c901e2a594c4901cec413cc53299200b9c881798b65132407361858114092210c0a0494088264052049030807e06c) (a1dN (a1dN a1dZ
 (a1dU 0x212b832390b129a31a9908a05c3cb2a09185470c2876a9351024a8c183803421205141090c04a409208886025084c03102a007e04f) a1dZ)
 (a1dU 0xec6e8c0b00aec6aca8a82426446821350cea826412ca10a6a19d508c063c420dc53b2a18904b2482b8a765432018f090356f0ca648212d0a126e9d914c80623140cbdb429a1084b41488ab6745230188c283841421209110c10a208886044c03401a007e10c) a1dZ))
 (a1dU 0xeca06cc10e6ae90ca8ec22864a4842612ed50a84602c26206d9ea1490c0584a40dcc33a9a108336302b986753420131e60356cf0a286407e890aad9e1490c4082920cb5bc2a09901fa14296b7854231020a2838054412090a0c08a408905103201c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x8acaec0caec8ca264864242681841421203105090c10a089028a06045084c034007e00e) a1dZ)
 (a1dU 0x606265675840725645543121432310a79865342108603050f34ca64803014606a259d4d0481d78a143b54a91a084440c4986a752413072a1858094052111210c0a409108a060854048207e0ac) a1dZ)
 (a1dU 0x8c0e8ca0c6a86ece826a44c684220f134ca482070162065eda148c502038a144bb529a1083e00c8a68b75321407301858054112210c0a1094088864052048230807e08c) (a1dN a1dZ
 (a1dU 0x13665782014764365437415232109a7864513209a8321530ec82a461350622e9e194d08425e8c0cdbb428a1904de141b96785412309bc1838114212091050c0c02a049408a064050849007e0ad) a1dZ))))
 (a1dU 0x24a15d80e151ce14e1d89d8cc551084842a61d950c8406ac4154c3b2a19008d5881b89675432101aa885712cea86402355106ea1d9148c407798845d33aa19080ee3028ba675432011dc603370cea486202a490a6e19d490c0454920d45bb2921880a9182a8b76524301152303730ec84a62038c322a619d08d4406b86254c3b2a190809c0c2a98765432011381838414092110a0c10a089205402c007e1ea) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xceae48ec04d0ec686a24c4a22861750ec826a413e4912ea1d94c410a6b120dbd4328091a50a141b87a6514320a1c1918094052111030c0c10a2094088464052030807e08d) a1dZ)
 (a1dU 0x603775106754653475541236243210b96785342106d688316f2ca2684118ca06a61d94d0841f08c0bd434a98a10432144a98675432106a62838114412051090a0c08a409206104841c007e0ac) a1dZ)
 (a1dU 0x8c02ec60cac8eae62a26446884a2152f0ca62408e0a206ea1d94850c1c2b014c5b3a29908384150ba7695231046ce1838214092110c0a0294088864052049030407e08c) (a1dN (a1dN a1dZ
 (a1dU 0x3a00a80b2332891aa3291a19085cbb4299208542244b7986354210a843118054112091410a0c40a209088906045202c018207e04e) a1dZ)
 (a1dU 0x60dc819d951c61d5950c8518d4842629d9148c424b480dc4d32a11883fc442ba7865432017da88316f2ca8642105c90aae5d950c805f5920d4bdb1aa1084040c8789b64523016c41838114211090c0c08a409206105403042a007e0ec) a1dZ))
 (a1dU 0x65056570536865748743413232142109a87653421064d405350eca68420b3a806e9da150c80559a20cbdc32a19082b01819a87645231063c2a1730cea864207fc50629a5d4d0841040644534ba891a01f20c28a69752340128c1838212111090c0c10a0494064052048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7760746157166841453252433210ba786512340a1430352ed086a2414385226a19d4508c26e0a0cd33c22990850e0d0a96875413209b81838114212091050c0c02a2094088864051048407e0ad) a1dZ)
 (a1dU 0x202cce40ca6e48b08e8a6c464a8221512cea862410fd10ae619d508c41fc220cd43b2a189048c2428b9764532108e8483134eca86403260606a5e18d49042478623c4d32a10984500c29a78645231089e1838114092051410a0c40a089206205102c007e10c) a1dZ)
 (a1dU 0x1955991dd8c1195d4c50c8c8514842ae5a14508c1ed9213cdc32a0901bdb181a76984235107b4189409221141082c10a089048c064052029007e06c) (a1dN a1dZ
 (a1dU 0x3029ab8192293ab12289a388993054bc32821894d360189a765142309b2283821411241103088a049408906085044c032007e04d) a1dZ)))
 (a1dU 0x6173634670617365487554321245210a98764253104f741134cf0a648029ea806e1e99508c413a2415c3cb2a1900a6f4818b6795243014f24834d72ea284608b060a9ae5d490c04e18c0d3db429920827814496a7b5342014ee283809221141084c20a108c064050819007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xcc0c60cace8b0e88462aa2648241750eca84621494a42e299d4c90428c8a25bcb42909824eb141b9867425310a301918414092111030a0c10a209088846044c034007e08d) a1dZ)
 (a1dU 0x2439b32bb282ba329a9909208a19044dbb229188482901b79684523108a0885734cea86402fb1106ae25914c805fa940bcc5b2290984800c26b8a95423017b4183821441109090c10a089406044a03202c007e0cc) a1dZ)
 (a1dU 0x664704701437658415513423215270b9876521340754885172eca68240de490a6e1d950c409d2920d4bc3211a883610c47a98653421072a185841409205121090c20a089026105402c007e0ac) (a1dN a1dZ
 (a1dU 0xd9d005019459cd55908484cd4902a59e1508c4263a213d344aa09904c62428b96745320198a483821441209105090c08a029406205102c01a007e06d) a1dZ))
 (a1dU 0x1c1581955a1d1e188cd20890c54c50842e5da150c481a52215cbb429a100aba4419a876514320694505350eca46820ae8a066a1d908d441a38c254c3b292188240181a9867524310690291530cea4862086c506699e1148c41a186854bc3298a102390c2a968754231046a1838094212051110c0c10a2094064048807e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1060820e4e8caeca28a8c464261803441209111084c10a409048886025202a01c007e00e) a1dZ)
 (a1dU 0x1d1d4118195d95260999504cc4884c2a619d44d0824d221544bb291a00c7b4418b796514320946505314cea4860311c52225e994c90422e8624bc53290a183b10c2897a65324018fa1838414092051110a0c10a089206024c034007e0ec) a1dZ)
 (a1dU 0x30394308322b3999239a920a2b19085c4bb298a104214818b976531420820483134eca2468100050a269d9448d01d40a0bc4d32289184170d08a976521340810183805409221141090c20a108c064050430807e0cc) (a1dN a1dZ
 (a1dU 0x3b3902183b32b9a0b1a2aa1908905cc33a8091a4cc44179a685124309e4289821441205109090c08a409106204843021c007e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRLLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1c1959159c195d1854d0908c8c442ea1d94850c285300bcd3429a1084fa148976a85431209f41a18214112091050c0a4091088462054048830207e06d) a1dZ)
 (a1dU 0xb828b28322c3b3a112a1a1b1188845cb3aa190844ba01ba8764531208a0905752eca8460313920662da9148c062a0a0bdc532298904400c26a9b85423017c01838112411090a0c20a088c060454049032007e0cc) a1dZ)
 (a1dU 0x4cca0c60acce6aa4ea62824868421530cea28460ddb00aadda1484c11ba920cbdc329a108362188987a65321046de183409221141090c10a029088c064052028407e08c) (a1dN (a1dN a1dZ
 (a1dU 0x3b83383b32b20a11a92a19889054bb5a8982153d242879b6531402a7a309841409211105082c20a049028886405102a01c007e04e) a1dZ)
 (a1dU 0x1c195d0c191cd189d511854c48d4842e59e1450c0a12a20c5bcb2a11884ac28297a865341206d0304f134ca682052206069e1a54d0806018a443d34a9a09048914279a685241036c02838054032411110a0c10a089406204c018807e0ec) a1dZ))
 (a1dU 0xed0eca0a6c0ce86ca8ae24a68826424152d0ea84602c42806de25948d04187a40c4bb5a8a1902292428976b5243012364836f34ca8462096c60ade699508c047a8c0c3db4aa099030814297b685423015dc283805241121088c40a088906205101c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x23833832b3a1baa309a92a10918855bc322899051d282ba7864521039fe5036f4d068a4214b4522e299d50840e870a0d3c34aa09185000c2b96874512039da1838034112051410a0c20a409108886084c032007e0cd) a1dZ)
 (a1dU 0x333c032822b93b233a921a889a11885cc33a891a047b5029b786532401896508f12d4a2468101c50a5e1a950c805e78a0bc34d2891a046f0c2a7689542301760183841405209121090c029108886204c034007e0cc) a1dZ)
 (a1dU 0xaed0e86ae20ca8c464628a86ec2411734ca64802f14a129eda548d041e20a1455b4a990823c31418ab795132046de1834032091050c0c10a209408886404a031007e08c) (a1dN a1dZ
 (a1dU 0x1021ab90329aba32b2098931a09054c33a8190a4d54418b9765201349aa483821411241103088c40a089046045202901c007e04d) a1dZ)))
 (a1dU 0x6e0a2ec8a0ae2cca8ec6c28446864212ed14a846028ea106e9da1448d011cb015cc3b2a1900a386019a6875432104285036d50e8a64208406421aadd508c41008c0dbc352a099022c142b786a54231044e283809421241104a109408a06084c019007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1961c190195d59d09504c4d08c482da1e55084c289a215cbb4228901cf04417a9685432109a44858094112211050c0c20a109406405022881a007e06d) a1dZ)
 (a1dU 0x74657266730372654351212434510b98765431208dd805512cea682051bb0066e19d508c423b9284bdc321a900c771887a9b85324018e4189409221141090c10a089208c064050428207e0ac) a1dZ)
 (a1dU 0x175608306546374471463521232510a987654210374ca0336d0ea82460e94a0a1e5a90d4805c20a4453b4a918823a3141a86795231407441858414112051030a0c209108886084c034007e0ac) (a1dN a1dZ
 (a1dU 0x5603445063676512436521324108a697541320975403841205121088c04a089106105404a02c018207e02d) a1dZ))
 (a1dU 0x2931c328bc2a0323ac118b1a21299084d43b291a0833ca01ba8764253105c889172cf0a64820b111061ea5950c4817e8c143d4b2a19082fa1819ba674523104f82a1730cea2486080850ae619d48d040840a0cdb43a892182700c29b6875324013381838052111210c0c20a0894064051048807e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x74065240414664135357221630ab867452130a686038114412051090a0c20a089408825044903202c007e02e) a1dZ)
 (a1dU 0x6065523076458746274352121316407a9865132407b6304f12d4a842610d850a1e9a5490c05d10a0c3b54a91a084520c47968a5132407381858094052411110a0a209028c060854049007e0ac) a1dZ)
 (a1dU 0x19c059941859d09d50d1451488c4c1ea5a1504c820bc21544b3aa1180c16841ab86745231082ac030f74c684a21010612a6dd950c841e58c0bd4db2289184140c269ba84532017e4183809421241110a109208c06045404882a007e0ec) (a1dN a1dZ
 (a1dU 0x312b031812bab2a8a18992213085433ca918a04dfc0198b6a5413209c62a1441205121090c20a089048c061048834018207e04d) a1dZ))))
 (a1dU 0xd818819d5195cdd1495d485050cc84261e994d0804b0440dc33d28921815f442b67895324012bc883350cea68402440c062de994d084096140cbdb52a109815814297b6a543201200283841405221090c10a089204c034018807e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x83a233b28232bb31229a991890845b3ca1a8905142487a9865432019aa4838094052111410a0c209108c064050830228407e04d) a1dZ)
 (a1dU 0x303133a0131abb2a439aa090aa19085cc3b289a014644419a8675431208c4485350cea6820518c90662dd944c902368c1543cb21a9084410c89a8765321406a81858054412111030a0c10a089406205082c007e0cc) a1dZ)
 (a1dU 0x506467106558314387134625322410b89675312406f0885530eca48602d711066e1d950c481c4121543cb29a10838d0c29a7865324016f6183811421205141088c40a089206025102c007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x68aace0ac862ac48e264c86421750ec46a28151450aea1d8d14842a10a0cd3c3192a085450c49a786435120a841838114092211050c0c04a089408a064052049031007e08e) a1dZ)
 (a1dU 0x102b0339bab3b1242289a2b219108854c33a921884265029a68754230184c502f50d2a48260d6050a5e9a150840e408a0bcb542920984810c2a76895421036b01838034052211110c0c089408906404a030807e0cc) a1dZ))
 (a1dU 0x1b434080b032a3394942b92a0a1a918844d3b29a108288842a897653420150f083734eca6482089910ae25d94c9004e5a20d5c3b29a1082a12489ba7653241024e482f374ca48602cc06065e2d90c94416c0624dd3b2a190830d0c29ba7654321057c183841409211120c20a089106045402c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x32041832b3a32910aba28990a183c4db2a0990530884789a6541320a5d1035172c8a62414c1422e2a5914c48297280cd3b5aa09185302429b76a541230a5c483805441221090c209408886085103042c01a007e0cd) a1dZ)
 (a1dU 0x607465506474876765543211322130a9867532140938c05512eca826411c460a2a59d508c42268a8454b3a99200c571418a697524310890191811421209141084a409208886105024c007e0ac) a1dZ)
 (a1dU 0x605606356746874735152344321210a9678523104752883152eca64280f94c0aa1e5948c501ef0c14c33d29a0903e30c27a6985421037be183805421203141090c40a089205104882c007e0ac) (a1dN a1dZ
 (a1dU 0x280b80a33a32ba9939a0b2a118903d4b4292081cdd24198a675132409a4285805441211121088c08a408906205043021c007e04d) a1dZ)))
 (a1dU 0x16723071604275863873435642451210a78695123405568854cf12a648025a5106269d950c840ee181544bb2a19081ca3019a687532140528485530cea84620a409069e61948d0414a8c0d33cc21a9082a80c8a679854231054a183841421211105088c10a089205402c007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe02cce8ca0a82ea428c6a6864241712ec862a41495412699e15048c29092845b4ba88211ce6241976a8431250a30185805411221141088c409208906045083022c007e08d) a1dZ)
 (a1dU 0x133a023832a3a93b1aa18918a8b105cc3b2a190848cc02b8967542301917803174d28a6420fc49062ae59508c41f88c0b5d43aa19084870c27ba985432018f8183441221111088c10a089408a06045202c007e0cc) a1dZ)
 (a1dU 0x502874340763672654461321532510a869751234075a90516ed286a420e18921e26994c5081d88c14d3c3291a00bb218198a67543201760283809421241111084c02a108c06085401a007e0ac) (a1dN a1dZ
 (a1dU 0x9467068016657561254353243210a98765243109948918054092111410a0c40a089206045102c018207e02d) a1dZ))
 (a1dU 0x15cdca01941199d52124c9908454cc842269d94508c1a34214c53b2a1180a53841b8a7654321068e8a1750eca486208b91062e9d94d0841a412455c3b2a11882332418ab765124306a0305516eca64802cb4605e2e994c9041a2862455bb29a1082fd0c28ab7653421056c183841409211120c04a089106205402c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x680e2e806caeeac4864a284261841411203105088c04a089028905404a03202c007e00e) a1dZ)
 (a1dU 0xec20a2e840acac4ca84a86c68264214f0d2a2486120610ae1da548500e40a20c5d4b290a184812827ab96512403902303809403241110c40a049206084a02901c007e08c) a1dZ)
 (a1dU 0x3a080b8392433b2b2a3299229899083c4b528a19041784889a6752143077d083734cea648210b51066e1d94508c216940c3dd3291a0841718498b7653412077c303809405241120c40a209106104882841c007e0cc) (a1dN a1dZ
 (a1dU 0xccae0c806cc6ea8428a6628a442150d2ea864033f9105ea25950c8428012143d5b2290984fd18278ab64521039f23038054032111210c0c20a089406405082a019007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRLL : E19B.Tree :=
  a1dN a1dTLRLLL (a1dU 0x3b13a340820aab1b832a4391a9a09193084c3d32a19080da882987a65432011b5103570eca4862032580aae1d9490c0464b00db43ca9a1080d9448b97685432100f688572ed0a864021ed1062e9d9490c404a98145d3b29218089530197a684325101ae2890f6d2a6842027450a1eda54d08044e8a0c3cdb29218803a0c2879b65243010741838094112410a0a209405084c031007e1ca) a1dTLRLLR

set_option maxRecDepth 100000 in
private def a1dTLRLRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x91580c81158d95c54c4c91908429da614850c284600c5cb52a11884fb25079ba65241309f6311405221141090c10a089208c064050828418207e06d) a1dZ)
 (a1dU 0x2b80c031a8a39aabb1a092a110b1844d3b2a1908442901ba968451320864885712cea86402f411062e69950c80620940cb545a298904400c278b9a5423107c01838114411090a0c20a089406044903202c007e0cc) a1dZ)
 (a1dU 0x773607306547413365543621242510b98675231406d8a04f134ca62480da460a69e1948d005b50c0cc353a91a083650c4986a75342016ba183809421241111084c029208c060854029007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x1bb42982ba3aa28b11318a09905d43b291820d3e1429a786532401a7c189841409203105090c04a089028a06205104c034007e04e) a1dZ)
 (a1dU 0x28343280ba32c394338a1b129a109843d4b29a09035e182789a65431026a83030f2d4a68240d7c509e29a550c409f40a0c3b4d29a0903c20c2786a95431026c0183805403221141090a409088a06085104c007e0cc) a1dZ))
 (a1dU 0x181954119d9e1118e161cd08d44c48482e1e5950c80576a40c4d3b2192882a13048a97653214048c605134eca84620554c06a61d950c8413a1214d43b2a118826f241a89765412304922852f50ca486207ac5065a29d0d484172064543cb290a182d40c2976a854321058a1838054112211090c0c40a1088852034007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x99d0189940d51cc4d1954c9044829a5e14c090688a20c54bb298120d0a301978a6512430a561898414112091030a0c08a049105404843202c007e06d) a1dZ)
 (a1dU 0xc1e01959d51a160c9d90494d0484c2e1e59450c8211a415c3cb289a0146d4819a867532401920489370cea4826124890a62dd9490c06488a44bc532918a03d50c2897a65324019101838114412051090a0c20a088c060251034007e0ec) a1dZ)
 (a1dU 0x320714176276578535614342523107a8965231406d3085314eca62408ee61062e5d9148c41b292845d3b289201b542417ab8654312077c285821409211140c10a028c064050432018807e0ac) (a1dN a1dZ
 (a1dU 0xb02a032b3a8ba2ab1218a19190854bb4298210cc1241b6978512043986183841409203121090c20a109088846045402c007e04d) a1dZ)))
 (a1dU 0xaeec0b0e6e0ca8c8ae62846c4628241530eca8642086300aa61d950c8410be00dc34ba1a908208288a87b65324013fe50350ed6a684028589065e2d950c8050b0c0d343ca299082081509786b5234013fe283441211121088c20a409088906041c007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xcc500cac408eae828a4668a24621530eca826413951062a5d950c48290180bcb54218a905160c4987a65432109a4183821441209111084c08a109405044a03202c007e08d) a1dZ)
 (a1dU 0x383b032a3393ab24109229b09a918854bc32899203ca4819a86743251087e609350eca64820e50c06a619d448d02378a0cc33d2989204680c2a96875123408621838114212051090c0c04a4088854049032007e0cc) a1dZ)
 (a1dU 0xec406a0c6aece848ca8a2624c84620f52d0a84260e8a109ee699448c11d0940c4dd32a091838218287b96531204738303803441211120c04a209406084902c018807e08c) (a1dN (a1dN a1dZ
 (a1dU 0x8ce8ca4c2a66a824286c41811421203141088c40a209028846045084903102c01a007e010) a1dZ)
 (a1dU 0xc04ecaed0840ca66e868a4228a624152ed0a862412e180aa61d914c84252300c3d4b2a11884b2182a97865423108ee303152cea648212d0512a619d50c8421e8a0d434b9aa1084b40c89a68745231087a183809411221141084a109208c06405084a007e10c) a1dZ))
 (a1dU 0x3883282b2bb21b39410b992b0921a084c53b2a1900b13901ba8764523106448a172ed0a46820b691062de594508c19d1414dbc3299200b1d2819ba67524310378291712cea426808b050ae259d4c9040860a0c53cb2a10981d30c28a7965432103a41838054211110c0c10a0894064048832007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3309ab832b388aa191922b120844dbb2a0091d34141a97b6450132a661838094052411110a0c02a109208c062054048830407e04e) a1dZ)
 (a1dU 0x33b20328322a30c43aaa1b9118899054c33a9892049a5028a6975324018945090f2d4a8462113054261da95048c1b80a153b44a992084700c29768a5432018fc183841405209121090c209108886024c034007e0cc) a1dZ)
 (a1dU 0xcce80ca0ae88aceecaa86424262641512cea4286103940a61e995048c2030c14c353a11a884020c4986a75243017bc183841421209111084c089208906025402c007e08c) (a1dN a1dZ
 (a1dU 0xe68e0ca028eaec4a8c6224c64a814d0f286a40339d12299e615084c271a21354bc2298904e424278ba64513029d2303821441211105088c02a089406205102c01a007e08d) a1dZ))))
 (a1dU 0x31383281b3a3a9c3329c4ba11a8a0a110853c4b2a1188064842a78965423010c908370f2ca4862019110ae1e59490c0432220dcbc3291a080b1282b9786523401162503570ec84a620390922e61d94c9040529215cc3b2992008a5241a79865324101623054f30ca648022c460662dd9148c40720a8544bb291a080a5142a897652340114a283841409211120c20a089106401c007e1ca) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x37743637073565416542542321109b768435120a0449156ed0a246093789069ee1914c842810c84bdc329081a4de181a7698512430a101838034052111410a0c20a089108c064050828407e0ad) a1dZ)
 (a1dU 0x17051360655764873653223442110a98765243108cb103752eca28641191806a2d9d50c8422e0a0c34d5a98a104400c49ba765231406a21838114092210c0a089408846405044a031007e0ac) a1dZ)
 (a1dU 0x664704701437658415513423215270b9876541320706885152eca64280de490a2a5d950840db6120d4bc3211a8837e0c48a97654312070e185821409205141090c40a089026105202c007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x3a038a303b2b3291a1a90a109854c3b219280d39304a7698431052a72185841411205103088c04a029088905404a03202c007e04e) a1dZ)
 (a1dU 0xcce60ac0ca8caf0e6aa68248244261512cea268412c110aa61d9490c0642a20c54bb211a80caf2848b796534120956505316ce8a46032445426299d490c05fd0a44bc53290a1842c0c2897a6532401952183841421205111088c10a089206024c034007e10c) a1dZ))
 (a1dU 0x3201b032b2a422b3c3a9a989209109844d3b211a8831f90489a7653420163920372cf0a42860ca110aea1d9490c0593a20d5bc32a1900b2928189b76521430602285136eca648027b8506ade1914c8413e0685d3c329a1081bc0c8897a653421020e1838114211050c0c40a2090861048834007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4075566730577546152324143210ba8764523109fec2134f0ca04629441806629d94c410a978a0cc3db20a9185000c8968b74125309fc1898094112411030a0a109408846085044c032007e0ad) a1dZ)
 (a1dU 0x1c15a18c1455d9191cd158c88c50482a61d950c40a4aa40c54bb2a10983d924289a675213406d8285134cea426091605065e2990d4841e586443cd32a18903b80c279a865241037d01838054032111210c0c10a4088862054030807e0ec) a1dZ)
 (a1dU 0xec80e40ca8ecec4ca824a686a26420f52d0a26840f7e10ae69a14c5081efa214dbc3298a013df281a7b865134027be303803409241110c40a089206044a02901c007e08c) (a1dN a1dZ
 (a1dU 0x1880d815191d5c8c50c9558d08442ae19d40d04a6d120dbcc32a0190ccf181b86975412309841838034092111410a0c40a209088846045102c007e06d) a1dZ)))
 (a1dU 0xc206c0cacea850ce90e6468a82a4261314eca84602796406e59e1484d014a2215d43b291a00a90441ab78653240152a503134cea2684098050a2699d48d004d08a0d5bc32291882610d0897a65324101fe1838094211050c0c40a2091061048834007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4c06e0ca8e64eca2a8c686a44221570cea2684147c912dea190548c2930c4544bb2821894ef181b9786513240a30185805411209141082c40a209088906045202c007e08d) a1dZ)
 (a1dU 0xc3b3b21338322bb0921a899229885cc3b29a090427c018b97651423090c503536cea824612185062de5908d442400624bb542109a84400c2a98765432107361834052091410a0c08a049108c064049032007e0cc) a1dZ)
 (a1dU 0x660736467340735653352141542210a896752341071460970cf2a68402e989069a25d50c841d30c1533c4aa11883aa0c2b7698524301754183841421203109090c04a109208885402c007e0ac) (a1dN a1dZ
 (a1dU 0x382b011b11b2b8a932a18a1ba0905433ca192884ca444b98675421039748838054412111090a0c20a409106084843021c007e04d) a1dZ))
 (a1dU 0x119d5d0098195e190d60c854c8c9904422699d14c841a4428544b3a91a082e2841ba976435210690911730eca64820b89206ae1d950c841a31414dd3b2a1900ab928198b6753421068c285156cea68402ae45062e99d48d041a086245d33aa19082fb0c28ba67543210568183805409211140c20a088c064049032007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xd899d40d9d4959084490cd504226dd914c8069b8a0c4bdb2189285360c29a6b7540312a681838094052411110a0c02a049208c062054049030807e06e) a1dZ)
 (a1dU 0x32807107245765875665144326321097a865432107cd0837314ca86420e9d2066e299508c41e3920cd5bb28a11843214897b865413206aa283811421209140c08a048c064051032018407e0ac) a1dZ)
 (a1dU 0x595c1d01948e0611ccc9194490d442a619d4c841212a20cd433aa189041a24287a965124308423050f52ca2480703c60669e194d0805f886443d4b29a0903730c278a965341027321838054032111210c0c10a089406405082a007e0ec) (a1dN a1dZ
 (a1dU 0x1c09991d90158994548d150cc8442e5e194d04826f300c4d33a129884f014898a674315209e6289809411221141084a409108a06045084c030207e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRLRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4086e4c640a4ca8a8c262c4a68212f70ca8240743d405ee1a5508c427b1283d4b42982094e6241867a9412530a181898214112091030c0c0894089064050432028407e08d) a1dZ)
 (a1dU 0x4606557063754631513522344261097a86435201887110f36d4a24680f8450a5eda948d005dc8a0bcdc529a0903d10c286b9a5421036ce1838034052210c0a1094088864052049030807e0ac) a1dZ)
 (a1dU 0x60280cac6ea70e8e2cc82a464a4281512eca68240de540aa61d94c8411bba80d44bb2a1890375182986a74235106c2189809421211141084c409208906085022c007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x3b33a283a32a0ab192129990885c53b21a908542148987b6352410a841898114412091050a0c08a049208c062051048234007e04e) a1dZ)
 (a1dU 0xe68042ce20cae46ca8c42aa68864212f4d0a8264102e10ae9da1450c0a05a20d5cc32a099040b28279b86514302816303841403209120c08a049106404a02901c007e08c) a1dZ))
 (a1dU 0x371016065752486527864526443213109a7685432104bb08374f0ca6428091120ae5e19508c0494240d5b43a1a90820f2489b768532410264483570eca46280c3460aae1d94d08057f0c0cc53b2918a02fb14298a765342014be283821405241110c08a108c062054018807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7027024655864761542363431120b8769435210a30891730cea264814491062e9d914c8428f9883cd4328190a50f301879a6512430a5c1898414112091030a0c08a049205404843102c007e0ad) a1dZ)
 (a1dU 0xc1c5a14195059e1cd5851490c88c42e25d944c9024a22154c3b2a1180c924419a8675324017f2489370cea48260dac90a1ea5950c8064b0c84c3d32a109842a0c29a7865234019061838414112051090a0c20a089106025402c007e0ec) a1dZ)
 (a1dU 0x765706537640745756145323242110b978652413079a905152cea26480f28c0a2699d4c9041e80a244d33aa1900b991418a69754320179e183809411221141084c02a408a05084c031007e0ac) (a1dN a1dZ
 (a1dU 0x1021b2ab901aba32a3098b1190a05d3c3282118cd660186b7952103499c2838214112091030c0a4090489060454048832007e04d) a1dZ)))
 (a1dU 0x67640673567530527584252413123410a68795231404308854f2d0a68402489106a61d94d048122181544bb29a108241301a987653142047a485530cea846208d89069e619490c41190c0d33cc21a90820f0c8a78965432103f81838094212111050c0c10a4092054028807e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xae8c08a0a8cac84286264ac6421512ce8a642148f0429da6150c84291600c5cb529a10851824879ba6532410a30309405211141088c08a049108c06405202a018207e08d) a1dZ)
 (a1dU 0xec8eec84ec0c8b0ea4862264ca621530cea842610eb00ae25d950840e1d600bcdd421298847c0c87b9a84235107fa1894092111410a0c10a089208c064048430207e08c) a1dZ)
 (a1dU 0x3b1834203a313b2ab38a91a12a188854c3b299208397302b98765423016ee60370cf2a64802db09069e2594d0841d48c153c4b2a1180ba8181a769852340174a183803441221109090c08a109408845202c007e0cc) (a1dN a1dZ
 (a1dU 0x645605704546652153132463210a769852431097d8034052111410a0c08a049208c064051028818207e02d) a1dZ))
 (a1dU 0x1d841d99e10c105e0d595094d054c88429a1e514c841914215343ca29900b22841b869754321064490570d2ea86402c89206ae19d508c419f1825cc33aa19082df302b98675432015be60350f2c8a6420744a0aa1e5914c804e8940dbc34aa19081d1142b78695432013a2283809421211140c10a408a04c032018807e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7707675063641264543521321089b76532104a6a603841421205103088c08a109048825104c03402a007e02e) a1dZ)
 (a1dU 0x3bb181b032a1b3aba1289a32109288544b3a89a1040c5018a697531240818502f50d2a68421228522a619d4508c1d78a0d3b44aa189048a0d09a68754132075e1838214112091050c0c4091088462048834007e0cc) a1dZ)
 (a1dU 0x801667506557644817514324233210b9876534210844905370eca28605060906629d94c90420f0a2543cb2291883c80d08a7965243107d6191811421241109084c08a208c061054030207e0ac) (a1dN a1dZ
 (a1dU 0x8c0b00a8a8cee8ca2c648426642156ed0a246093b89065ee19484c12770c0dbcc3210a984ea0c4a67895231409c21838034092111210c0c20a0894089064050428407e08d) a1dZ))))
 (a1dU 0x19e1d94c211821c595d950d5085088c425e9a14c9004dbc80dc3b4aa19009ae4419a68751423036c50516f2ca486206cca0661da9508c40da920db543aa1890158182b6a8754321029a303809421141084c40a109206082c019007e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x40901099521d5d9950c854cd884262dd9450c0a70280bdc34a289904f22506b9875140329be483821409241103090c109048c060454032028807e06d) a1dZ)
 (a1dU 0x3ba2831a9bb03b0b2a32a11891a1085cbb42891a04584419a8765234107a860352f0c8a26411a0642a5e194904c1db8c0cc33d2909a04530c29a6875312407721838214112051090c0c04a409105404a028807e0cc) a1dZ)
 (a1dU 0x602665707346475723142353542110a879653210472e903370eca64820e50c0aa1da55084c1cb0a14c33d2990a036a0c27968a534102722183805421203141090c10a408885084c032007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x731605375532646421542130ab786542103a8c1838214092031050c0c02a049408886405204903102a007e02f) a1dZ)
 (a1dU 0x8c08c046aecae90e8646c2aa86224172d0ea428072a0906a5e19504c81c58c154bc32a0981424181a9867523410904289512cea24860ea450aa259d448c11ae0a0d434ba9a0904260c2b86975142037ba1838034052111090c0c08a4092089062054007e10c) a1dZ))
 (a1dU 0x551c418d915d66120dd990c948c4842a5e1948c500afc214d3c329218092f841b9768534201204883370eca864024c0c065ee194d0805990c0d4bc3290a183350c2a86b7523401346183811441209120c20a049405104882c007e0eb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xa013838a32932992b30a21990844bb52299085328428976a453201a650836f34ca864214c920ade69950c80699240cdd3b1a92085323029ba76352401a64603811441209120c08a208c05104a034029018807e0cd) a1dZ)
 (a1dU 0x150dc1901955d91ce198d04944884c2a25d948d0424d22154c3b292180c614417b89652430193e511134cea864031cc54226dd950c481e68a14c53b2992084780c498a765423018fc183841421209105090c08a109206024c034007e0ec) a1dZ)
 (a1dU 0xaec8ec48ec0ca8ec48642246aa621512eca62480fab00aade19448c11f4940d345ca9a1083e00c897b8a5324017b41894092111210c0c10a089408826404a030407e08c) (a1dN a1dZ
 (a1dU 0x383a810a38b2bb18b2a12319a90853cc32a1180cdf44189a674153209962918054112091410a0c20a409106044c030218807e04d) a1dZ)))
 (a1dU 0x1d8c09dda14410d61c9951485118cc8429e1a550c80560c20dbc34aa1900ac0441b8976542310526605712eca846029d4c06e5e190c9441069424535ba9a108137281a79865243102dc303809421211140c10a409204c028818407e0eb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x76018065675441742315513243209a876352401a505096f4d0a8642146450a5e9a150c806928a0d3c349aa100d270c8b87694523109c81858414112091030a0c04a109208886204c034007e0ad) a1dZ)
 (a1dU 0x1bb1032832a339ba9210b0a2999085c4b3a29188490c109b86743520191c4910f74ca682411bc60a9ee5948500e140c0b3dd42a18904090c2a79b853420178c1834052091110c0c02a109408886405202a007e0cc) a1dZ)
 (a1dU 0xeceac08cce6ca8a6e4286628a4420f50d2a46280eda10a2e6994c9041d79413dc53292180bb128179b6a51420376a283803441211120c10a048c06084a034018807e08c) (a1dN a1dZ
 (a1dU 0x2705406574638136135434252610b876941325098c185805421211141088c08a409108a06044c030207e02d) a1dZ))
 (a1dU 0xccae0c60aec6e8ace88a264246842150d2ea46280d59209e2699450c81a98c14d3c3299200b5518198a675243016a8283811421241109084c02a208c060854019007e08c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b3032b3a2ba120a9aa18989105c4bb2a0109d3d141a9786543210a78191811441205121088c08a209048c06105024a034007e04e) a1dZ)
 (a1dU 0x303c32b82b243122131218a8a9918855c33a9a0904aa602ba687543102954c02f152ca86420fc46421e6994d0805f88c454bb42918824a91419a6785321409521858214112051030c0a409088906085404a007e0cc) a1dZ)
 (a1dU 0x3b20139bb031433b2a2899209a920854c33a92188436842b897654231086a905811441209120c08a208c060449034018207e04c) (a1dN a1dZ
 (a1dU 0x2606506436727545431631422150ab7865432109f250536f0ca864033d4a0662d9cd14842818a45bb44a299084f60c2a96784532019f41838094412031110a0c10a049208c062048834007e0ad) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRLR : E19B.Tree :=
  a1dN a1dTLRLRL (a1dU 0x1c3032b239c033aa2c23c2b9a289099108544bb29a10806c882a89765342010d9103730cea864201b110ae619d50c80436220d5bc3291a08084282ab786523401108503750ce84a6203909226a19d508c40591214d433aa11808b224198a764523101c8321714eca486202c860ae29d9490c04590c0cbdb429920808414297b685324011082838094412110a0c20a409106081c007e1ca) a1dTLRLRR

set_option maxRecDepth 100000 in
private def a1dTLRL : E19B.Tree :=
  a1dN a1dTLRLL (a1dU 0x7260461760745587165487625143233210987a654321018d10530f4ca8640231a2069e2d94c904062a4153c5b2992008c5481b876954321018888570ed2a86402311105eae19508c404c1813d5c32a11808983018b7695234100ba48516ed2a468021749065e9a108d4403a8a243db4aa190803114287b69543201062283809421241090c40a205083101c007e1aa) a1dTLRLR

set_option maxRecDepth 100000 in
private def a1dTLRRLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x19c9810414d8d9515d08cc5194842e1da514c84279a28533cc2982094d74416b8795210349b64838114092211030c0c04a0894064052029018407e06d) a1dZ)
 (a1dU 0xee4c0cac0ae48eaa8ca8246286642172ed0a826410e910a9e619094c42010c4454bb28a19042f18289a67521340786285809405241121090c10a209406084c018207e08c) a1dZ)
 (a1dU 0xce6c4e0ca0c4e86ea8a82428664a2134ed0a86240d8210ade6194d0409afa40bdd4328a18135e281a9b685412306ba285811441203120c04a208c060849034018807e08c) (a1dN (a1dN a1dZ
 (a1dU 0xa6024028c8ca28ce6ca486a421805411221141088c40a089108a06045202c018207e00e) a1dZ)
 (a1dU 0x9019410d9d90de1d499144cc94448269a1d504c0a53920dcc3b2a099046d182a98674532108e82a1712cea46280ea050ae619d49040db60a0d434ba11a8847f0c4b97865243107ba185809421241103090c04a109208c060854007e0ec) a1dZ))
 (a1dU 0xa0e08194d19da1c61d518d5105484826a1d9508c04e3420dd3c32a19009944418ba765432012cc6032f50ca86420ba460a5ea1950c8056e8c0d43db29a1081f50c88a6b75234011f6183821441211108c10a089405204842c007e0eb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7605705647657535142642313210ba786524310a1a511530eca26481380a06e259d5084c2808a85bcb4298a1051d144b7968502143a24183841409203121090c20a109088846044c034007e0ad) a1dZ)
 (a1dU 0x3bb2033832a238aabb2a13189919084db3c2a09903ea2428b679531402728482f530ca6840310c62229e594c85023d0c13cb452990a03c70c2786a953410276c183805421203141090c109208c064050828807e0cc) a1dZ)
 (a1dU 0x506557835760864574412363214210b9867512340778a0536f0ca82406ef4a05ea5a1508c41dc8a14bb452192883640c47a698542310758185841405209121090c089108826204c034007e0ac) (a1dN a1dZ
 (a1dU 0x11c1181959cd1d1584d4950848c42e5e195008c669940dc533a90a184d4144b68975102439981838114092031410a0c20a409088846044c031007e06d) a1dZ)))
 (a1dU 0x42ea6f06c602eb084ca88ca624c8421530eca86402812806e1da94c9004c4220c53cb29a10099f28186ba74325103ea3092d56ea482607e860a5aadd4d0840be0c0d35bca9a108202142a6b7953420137e2838092111210c0c04a2094064048819007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x191d41c819588d9c950c58c450942d9e615084c28a2215cbb4229900cd14419a6874532109c6485811441221105088c20a089406025102c01a007e06d) a1dZ)
 (a1dU 0x821832abb130b9bc23a11b10a98a0544bb2a18903d44427a8965142308d6505314eca8460315850669e1948d0422706243d4b289a103920c29a7865234017701838114092051210c0c02a089406404a031007e0cc) a1dZ)
 (a1dU 0xcace0e20e82b0e8ac62a468864c42152f0ca62480d592066dda150c481cf120cd43b2a091839c181a98675123406dc2838214112051090c0c04a4088862054019007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x438a83b32131a2ab09a1910855bc32891a054b0c2a9876543210a94183821441205109090c04a089108c06105204883402a007e04f) a1dZ)
 (a1dU 0x6cca4aeae60c90c8284ae2846c621530eca864212df00aa5e19508c424be00bdd4b2a11884b22429b7865423018ee483136ec864a212d05121ee5914c8061e0a0d4bdb1a29084b40c8a79b65423018781834092111210c0c10a409088a062054030407e10c) a1dZ))
 (a1dU 0x38073650274636748657251441532109a87652431067340372cf0a86420bc91065ee194d0481868c143dcb29a100af31819ba674532104c22a1730cea2846056050ae619d490c40800a0c534ba899202600c29b7865243013441838052091210c0c20a1094064051048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x17064075466565324245313210b6987450213a66303821441209105090c08a409108826045202a01c007e02e) a1dZ)
 (a1dU 0x6065877065416857644132513224308a79651432085c30514ed2a286410c450a1daa548d042278623c354aa189039d0c2876a952340172c1838094052411110a0a029208c060854049007e0ac) a1dZ)
 (a1dU 0x650655706557466744132231423109a786435201807111750eca8640303180626da95084c2058a15d34c2a10983ab0c287b9a5142038121838214052030c0a1094088864050849032007e0ac) (a1dN a1dZ
 (a1dU 0x91d804c09d94dd5590c48c551882a5da15084c2642213543caa09904e22429b8674513029c6483821441209105090c08a409026105202a01c007e06d) a1dZ))))
 (a1dU 0x5d95c194c15c998e10611c8914d0c8442a61d950c8407a60154c3b2a19008f4c01a98765243101d851134f0ca64820284a0a69e194c900450940dd3b4291a080df242ba7685234011be4832f50ca6482037c60a5ea194c90046f8c0d3cb42299080ec150b7a685234101422856f4d0a468022845069e2590c944073862533c4a9a1080490c2a67895342010921834092111210c0c20a0894089064007e1ea) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1576357606453717523413264210a9876530412a20503516cea82641408542de9a14d040a850a0d3cb4289a105000c4b6798523140998183803421209141090c08a049208c064048431007e0ad) a1dZ)
 (a1dU 0x303281bb3aa2bb2c39a2899118a0905cc3b2909a04614428b9765214308be505314cea846030f854226d9d448c122b0a0cc3d3291a084480c47a986534210862185841409205121090c20a089026104c034007e0cc) a1dZ)
 (a1dU 0x2a8e0acc8ea0e8c8e2c846a264462152d0ea68240e2120a6a19d50840dc4980d43b4a9188237b1418a6795321406c01858114412051030a0c20a088c050849034007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x1cd811961dc509158d4518c4882a2d9d14c842a10a4454bb229009d37141a8796541320a86189809441221111084c10a049208c06085024a034007e06e) a1dZ)
 (a1dU 0x3b03102b23b3a1c391a990a21908a84d3c3299200caa241a9876542310956305530eca68420fcc522a619d50c40a2a8a0dcb43a29900bf80d0b869742350183e1898094112211030c0c20a4091088460854007e0cc) a1dZ))
 (a1dU 0x85cd0195921c851e0d59914c854c4826a1d9490c0535c20dd3c32a1180a834419b7a653420124e5030f74ca86420c3460a1ee9950c8055f0c0dc4bb29a10820d1488ba67524310208283841411221108c20a089106404841c007e0eb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1e19c158861159d05518d0c944c82e9e19508c42968c255bc32a19084c9182ba87645320199230336ed08a62413a450ae5da1504c0a810a0cdb3c2289905020c2b96785431029d2183803405241121088c08a209108c06105404a007e0ed) a1dZ)
 (a1dU 0xee260ca08cace682e4c862a4a82641530cea6428103940a61da95048c1ad0a153b44aa11883c30c29768a5432017be1838414052111090a0c209108886024c034007e08c) a1dZ)
 (a1dU 0x357206456740736762652411342310a87965413207ba9050f4d2a82640f6c50a9e1a5490c05af0a0bc354a8a1183740c2976a85243017421838094052211110c0c02a408a054049030807e0ac) (a1dN a1dZ
 (a1dU 0x11c194150dd191c58c5490c948582adda1500c866d120d434ba918a04c50c2b87965241039ae183805421211141088c40a029208906045082c007e06d) a1dZ)))
 (a1dU 0x4606306564585467783453124122130a8976542130489205530eca4680279a406e619d490c41432245d343aa118827f4419b786532401512503316cea246809c050a2699d48d040ce8a0cdb43aa118827c0d0897a65243104501838094211110c0c40a2090461048834007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x41c594dd01951d8d18955088c442ade1940c90677b00bc534a89021d22141786a9415320a381918214112091030c0a1094088464050448832007e06d) a1dZ)
 (a1dU 0x199815cc10dd8dd1d4cd09445490842a25d9490c063f984544bb291a00c84304b869753241090a5054d0f2a648032145069da6150c8420f0685bb44a921883bc0c2a6798524301778183841421205109090c02a209108884c034007e0ec) a1dZ)
 (a1dU 0x128603606546178375543261432510b98765421306f0885530eca48602e791066a1d94d0481ab121543cb29a09039c0c2a97865324016be1838094212051110c0c10a4092060254028807e0ac) (a1dN a1dZ
 (a1dU 0x1dc501cc0d9955199508c94c508429da611448c2652215c4b3aa1900ccb4418a6795423109904858114212091050c0c08a409206025402a019007e06d) a1dZ))
 (a1dU 0xe406e0caeca8ae4d0c86a8622486421350ec8a6420d1e40a6a1d914c805a3c80dcbc3229908343442b978645320168688336f0ca84620d20a0a6de19508c05a4140dd43b22990834c148ba87654231041c285750eca84602838506a5a1d0c9441a606254bc322990822a0c2a97864532014541838214091110c0c10a089406404a032007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1b832a381b3a892a321a90990854c33a28189538301976b8453210a6c191821441211105088c10a049408825084a03202c007e04e) a1dZ)
 (a1dU 0xc40ca06ecaad0908e4a8462682c24136cf08a64032949429e2594c4902358c1543cb29890240f181a9867532140818285530cea64208f34506e1a5d08d44248062543cb2a11883760c2b869752430175a1838094052211110c0c02a4092089060854007e10c) a1dZ)
 (a1dU 0x30323390329b3942a39aa090929a08544b3a891824264419a867534120824485350cea86204f949061ea594850c2120c14d3c32a19083f50d09a8765321406ae1858054112211030c0c20a0894064050829007e0cc) (a1dN a1dZ
 (a1dU 0x1dc0d41951d8d5c990d44508c9842de9a1490c426d0a0db4bc2a19084f30d0a689751023497e183811403221141088c20a409088846044c031007e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRRLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x133ab33a02192b9a98b2218910a84dc3b2a190850e282ab786542103a1a503512ce8a642140c522de9a150c806748a0dc33ca2891850c0c2b76985431029f41838034412051110a0c10a089208c062048834007e0cd) a1dZ)
 (a1dU 0x19c151cd8145dd50dd944c9190c8842a5e19508c422b14154b43a91a00c55281b96785324018b04834f12ca68420ef460a9a25d508c05e70c0d3c34a99208442144b68795432018682838034112211090c0c08a109408846401a007e0ec) a1dZ)
 (a1dU 0xcae80ca08ce6ce8ae628a6464c242170d2ea82460ddd20a6d9e14d0805bb120bd44b2891a037018298a675342106c8291811421209141084c08a028c06405101a007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x3a83081a21b291b2a20b1a91084dbb42a1881542241a7b86453102a84303803409221141090c40a089108a06105202c018407e04e) a1dZ)
 (a1dU 0x40ac0caea4870af08c26c8a864422170d2e8a6420fe9242a1a5d4d048212a4145cb3a1a900bfa3088a96754310284a602f34d0a482612a450a9e1a550840e418a0bd344a920984830c2976a85421039521838034052211110c0c08a408905404a030807e10c) a1dZ))
 (a1dU 0x2403282b2bb233a1a1c389a92191088544bb2a1908313901ba68743521062489172ed0a84620b1d1062de594c5081821414dbc3299200acc2818ba675423103a22a1134cea62840a1050a62d9d508c04b68a0c4bd32921881d50c2897a65243103a81838054211110c0c40a0892061048834007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7675405757626485614324313120b97865234019dc483516eca42861474512dea194084d2668a0cc3db2920984e90c8b87a65021349b81838034092111210c0c10a4090888462054030407e0ad) a1dZ)
 (a1dU 0xa9c032832a0b3b3c1b1a292091098544b3a98a10494442a987654230174c882f730ca24861090a0a26dd9490c06410a44bc532892183db0c2897a65234019021838414112051090a0c20a089106024c034007e0cc) a1dZ)
 (a1dU 0x201406537266874715641533521240a867951230479a883350eca68240f38c0a269d9148c41e40c84c53b2892183c4182896a7432510792189821409211141084c40a089105024a02c007e0ac) (a1dN a1dZ
 (a1dU 0x7675061650545742546343132210a79865420319ae8838094052111410a0c20a409105084c030228407e02d) a1dZ)))
 (a1dU 0xad10ac0ca10e8ac6ee8c668244286241314eca8642091240a6a1d94c900521c80dd43b292180a374419b7a6542301466503314ec864a20820512e259d4d0804900a0dc3cb22918820e0d08a7965342013fa1838114211090c0c08a2094064048431007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1dc0901955d21885848d1508cdc42de9a144108e700a0d3cb42290984f30d0a89675312409c6185805411221141088c20a409028906044c030807e06d) a1dZ)
 (a1dU 0x33c1832a9b382a33922a1188a311885c3cb289a014564818a9765231408f66054f0d286a421150522a1da54c8501c88a15433ca9a0903d30c27968a5341028f41838054412031110a0c10a088c052048834007e0cc) a1dZ)
 (a1dU 0x3c3b01b832a389b9ab229b1092a108544bb29a0903944428a96753214074a4852f50ca42608e9c606a5e1948d041b20623c54b2a099039f0c29a78652430172c1838214092051110c0c02a0894064052029007e0cc) (a1dN a1dZ
 (a1dU 0x672301774031654143525646321079a8650142397a603811409221141082c04a409205104c030428807e02d) a1dZ))
 (a1dU 0x199d4c195c11a1618de0d0c5509084842a259d44d0819ea215b3cc2a1900a65441a897654231063e621134eca86420c10c0aa25d950c840c5180cd343aa1098328242a986753241064e4834f30ca48620ca460699e610d48418186453b4c2192883120c4a67985324103161838414092111050a0c10a089205402c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe80ac0ca8ec4c68a2264a482618034112411090a0c40a089208846044823101c007e00e) a1dZ)
 (a1dU 0x2a4eceb0c60c8b0e62ea468624c82136cf0a62840f0490a6a19d484c124e920dcc3b2a098149e181b897651324084e285512cea46208fa8506e1e59148c42410685c3cb29920844b0c4b978654120373c183803421209141090c08a209048c064051007e10c) a1dZ)
 (a1dU 0x1c02b2b832abb23a1a093190a1908544bb2a0918419881ab97652431083ac02f36d4a82460ff054226d9d44c901e60a0bd5b4a11a884140c4ab9675241307561838214092050c0a0894088464052049031007e0cc) (a1dN a1dZ
 (a1dU 0x181899191c1589d45490d4d0c8442a61d950c84277b00c4d33a1a9084ed148986a74231509ca185805411221141088a409108a06045084c030207e06d) a1dZ))))
 (a1dU 0xd0c2e0c240ce86ca8e46aa6248846a214cf12a6428056d10a99e2550c804a7a20d4bc32a19081652819a87654132028a485530cea846204609069e6194d0840b28c0cc53b28a190145142a89675243102302838094212111050c0c10a2094064018807e10b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7714052073636546145335264210b8976513240a288858094212111050c0c10a4092060454028818207e02d) a1dZ)
 (a1dU 0xeea806cae6c0ca8ec4ca862246482172f0ca4286116d20a6a19d48c5023718144d33a9a108467148896a743251089a189811421209141084c08a408a05104c030207e08c) a1dZ)
 (a1dU 0x1881898c195951dcd114c44d5048825ea1945080dc9440bc5b4a892183911428697b5241037201838214112090c0a029408886405044a031007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x268c08a264e86a2ac864c241803421209141090c10a409208846045084c03022a007e00f) a1dZ)
 (a1dU 0xea202ecea08cae6ca8c8644a826421134cea82640d62106ea59d450c81ac220d5c3b2a099035828198b765143206b0303805441209120c08a409106044a02901c007e08c) a1dZ))
 (a1dU 0xeacc4ec0e840e6af06ca82648a8622412ed14a84602c3e106d9ea1490c0587a40cdc3b29a1083333029a87653420165460370cf4a268408a490ae19e948d0408d920cb453a98a10229182968a7532410236303805441209120c08a408905102a01c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x21824032a42bb9b30992aa0911885d4339a0a90531244b9867543120a4a483714ec86a2414c4622e25d9144c82928c0d44bb2a09185300c2a9876543210a421838054112091410a0c40a209088906045202c007e0cd) a1dZ)
 (a1dU 0x3065174786501766354615232123409b786542130938c04f134ca264811c060a9e619490c05e98c0cc533a1a90844c1489a6875423108ba1a1821411209141084a409108826205084c007e0ac) a1dZ)
 (a1dU 0xf00ac6c0caace86ce2a6446884220f134ca64208fa2205e2da948c501f38a1343d4a9892036d0c26ab895412037301838054112210c0a029408886405084a031007e08c) (a1dN a1dZ
 (a1dU 0x1c19119d94119e194508cc4894c429ee194108c66f280bdc34a8a1904d22486a9785430129b64838114092211030c0c0494088864052031028407e06d) a1dZ)))
 (a1dU 0x1b83102b3a3429b92ba3290a0a1990853b44aa19082a8842a76895432015510836cf30a84620aa120ad9e61508c0554240dcc33a299081ba302b986745320137460352ed0a8462098490aa5da1508c0530920dbcc32a1908261182b79865432014c2303821441211108c08a408905202a01c007e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b02b023b3a2ba92a309891a19085d3b41a1288528244b9768541230a404852f50c68a4034a06229e61950840e900c0db3c4a299085180c2a7698452301a30183841403209121090c10a049088a06205402c007e0cd) a1dZ)
 (a1dU 0x1d580c814d9d51c9950508d91448c42a619d508c4217c215cc33a9920843044297b8652431089e311811441209120c08a209406044902c018207e06c) a1dZ)
 (a1dU 0xc11dd959d0c1d519519144848c8c42e61d95084c1d028144bd32918a03ae182a86974235106c6189811421209141084c089208c064051028207e06c) (a1dN a1dZ
 (a1dU 0x4023b20232b3ba30a921a991908854c3b29a1084cf601986a743215098e185805411221141088a409208906045084c030207e04d) a1dZ))
 (a1dU 0xcae40ec0c48acee6a8624286ca420f72d4a84206d4890626e994904c1a90c154bc5a9a1083510c2679b85432016a2183411203141088c04a209088c064052029007e08c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x14333a83292bb289a11a0a09905cc3b228109d3b141a9786345210a74191841411205121088c08a109048a06205024c034007e04e) a1dZ)
 (a1dU 0x3b19bb02982b3a2b2a2a090a11318844bb52a18814a9841b79a6534120952904f72d0a86402fc0941ee5a1450c820d92154dc329a1083f0188a9b86541302836303841411205120c02a208906085402c018807e0cc) a1dZ)
 (a1dU 0x27735041472763654465326135120a8796541230865105350ec8a460300a206e299d508c05e2a20c5d33aa1180c0124187b965432106c43038414092110a0c10a209086405202841c007e0ac) (a1dN a1dZ
 (a1dU 0xc1068ce0e6caaeca4286284a642170d2e8a42613d910ada25d50c40a79a20cd3c3229180cf7241879b6451320a023058114052031210c0c20a089406405082a019007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRRL : E19B.Tree :=
  a1dN a1dTLRRLL (a1dU 0x48bb29b40ba839b343a2a419aa120910854c3b292188072882a98765243010e5103712cea846201c910ae259d508c0439220dd3c3291a080aa282ba786523401154503570ce84a62036092269da14c9040579214d3b42992008af24198b764523101b03216f50ca468202bc60adea1948d004578c0cbd342992080aa14297a685324011542838414092110a0c20a089106401c007e1ca) a1dTLRRLR

set_option maxRecDepth 100000 in
private def a1dTLRRRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x981c81d5905e1d118d45448d0c82ea19d50c8427e928544bb289021d09181b98764251309f6191841409211121082c10a209088846045402c007e06d) a1dZ)
 (a1dU 0x677435760757316545234126431208a9674532018a3083752ce8a4603111105eea595084c2281414dc3b229180c4f28178b96453210708303841409211120c10a209086404a02841c007e0ac) a1dZ)
 (a1dU 0x1a1d1d8058195d45d94490d48cd0482a1e59504c81b744154bc3290a01b71881b98675413026d2883811421241088c40a089206025102841c007e06c) (a1dN (a1dN a1dZ
 (a1dU 0xd1915c118dd49194544d8c4882ae19d14048ea08a0d4b43a1a8905360c8a8796451320a74189809441211121084c10a209048c06085024a034007e06e) a1dZ)
 (a1dU 0x72016721347658654351445263210978a65241308a1091134eca82460d6e106e629950c841c5a40d5bcb2992083e3241a7b865342107b8283805421209140c08a108c064051032018407e0ac) a1dZ))
 (a1dU 0x57726657586206343428341641532109a87654321060f405350eca86420c1a806e5da14d08057ca20cbdc329a100aff1818b9675423104e22a1350ec86a4206ec522e619d490c408b0a0c5bcb2909a03010c28b7965324014b21838112091210c0c20a0494064051048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xa02e082ca6ecea86c82448c6a421316eca82461439409ae25d1484c27d12145cb3a298814d1241897b6542301a561838034112411050a0c089208c062054031028807e08d) a1dZ)
 (a1dU 0x3031b2b83a9abb2323aa1188a111885cbc3299200bf6484b86975213408b0905172cea26841214c0a6299d094c420b0a44c533a99200c39141a8697532401856183811441209121084c02a208c051048834007e0cc) a1dZ)
 (a1dU 0x403232b013a243992b920ab28999084db43a899023c16018a79652314076a30512ed4a48260ed850a61a9d4d0805c206444b53a990a03550c27869a5241037601838054112031210c0a109408886405084a007e0cc) (a1dN a1dZ
 (a1dU 0x2026054675654755634114323120a986750214397c883821441211105088c10a409086204843021c007e02d) a1dZ)))
 (a1dU 0x6165076526024775451635244312130b876953241045b80356d0ea48620828a2261ed94c9040c3940cc3b5a9218822c2429876b5243014564834f16ca864208686065e9ad14c841150a853c35a891a0229142a786b5234012ee283421241105090c40a109208886081c007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x181941a11d9d151d0944cc8454c825ea19144c828ca81354c3aa0990521242798a6352401a2a1898214112091050c0c089408826405203102a007e06d) a1dZ)
 (a1dU 0x5720424870657654766143513322109a7685321408ed08572f4ca642091952066e2994c9041ea9413dc532909823db281a9b675423108a82a1811441203120c20a048c060849034018807e0ac) a1dZ)
 (a1dU 0x1181898c1959d50dc948c44d1054825ea1945080dce440bc5b52920983a31428796b5421037301838114092210c0a029408886405044a031007e06c) (a1dN a1dZ
 (a1dU 0xb02b9c22b38439b8aaa19309219085c4bb2a11884b5302b987654321094060350f2ca846212d8a12a1e5950c8425714154b43aa11884a2281a786945321096c2914f0d28a46212b850a9a5e114c842510a0d33cc2a19084b50c2a6789542310940183805421241111088c10a089408a04c032007e14c) a1dZ))
 (a1dU 0x3382b032bb2a31b92c219a2889219084c53b29a100b3b901b96785342105d488336f0ca26480ce8a0a6de19508c058d140c5d3b29218820a148b89675213403aa285712cea648204785062da9d148c418f068453cb2990a02290c28a7965432102ee1838054211110c0c10a2094064048830807e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x14602158767454632236151340b9867520413a68289841421205109090c08a109028a06025044c034007e02e) a1dZ)
 (a1dU 0x1d8a0dda104115a14dd58c9108c54426a1d948500e4e120d4bc3292188495182a79865423018d8303730ce864a21198512a61d944900dd98a0d43cb22918844a0d0b86975213047061838034212111090c0c08a2094088464051007e0ec) a1dZ)
 (a1dU 0x339333a3b28329c2191a9208a299085c4bb29209840f4828b976524130814485314cea84620ffc542269d94c9005d48a0bc54b2921884060c28a796523401816183821411205141088c02a088c064052031007e0cc) (a1dN a1dZ
 (a1dU 0x4c0ec0e686e4eca28ac668a44221750eca486213a4a229eda14c9042758a0db4bc2918a04e50c2a698751420399c183805403211141088c20a409088906044c032007e08d) a1dZ))))
 (a1dU 0x3283b28a383a18c39b2a09219a9310854c33a90a18145a02a98765342012894036f0d2a8640250d106e9a1d50c840a1140d3cc329218810d1819786a5342012822838092111410a0c10a409206084c018407e0cb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xeeac0a20aec8ca88c4a6462862416f0d2a846213e9142a259d4c08526fa20c54b3a918a051124187ba6432510a1c309811441221103088c08a409046045202901c007e08d) a1dZ)
 (a1dU 0xcc0e904ea6c0ca84c6a68422468a21512eca684211a8c0ae25d950c80634980dc34ba92188466288a87965423108c850550f2ca84602ed0a069e5a148d042238a25b43ca9a100bbf141a67985234018bc183803421241109090c08a109408844c032007e10c) a1dZ)
 (a1dU 0xec8090ca6ec0ac8c8e624aa4286420f36d4a42680d6850a5eda94c9005b70a0b55c4a892183510c287b9a5423017181838034052090c0a109408886405104a032007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x104ca6e0488ec8a4c22ca686421516ec6a82414fc50a62d9d0d440a9b0a0d435b9a28905360c2987b6534102a7e1838114032091210c0c04a409088a062054049031007e08e) a1dZ)
 (a1dU 0x46f0cae08caed12e48c6a8282442614f30ca4862127d122a1e59490c4235a21453cb291a0845f2428a9765423019464830f72c864a0327c511e6a1950c842368a144bd32a1180c970d0798a654320192a1838214092111050c0c40a0290862051034007e10c) a1dZ))
 (a1dU 0x3023a3b2832b9ba9a4c28a9a091318905cc3b292098326602b987653420131cc0352cf0a28640b5090aa619d490c4159120d3cc3292188268181a6978532140650285512cea6482099c506a1e594d084107864543cb2992082a80c4a78965432102861838094112411050a0a109208c060854007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7676567403427533156442513210a98765412309fe503712cea824613fc506de258d05482960625cbc31a09285070c2a987654321098c183841405209121090c08a049108a06204c034007e0ad) a1dZ)
 (a1dU 0x3392c3031032ba32ba0aa1a19099083d4b428a190499842b9a8651342093290556f0ca64821120a12ade1950c40a43140cbdb429a10844814897b6854130290c283803441209110c10a408886044a03201c007e0cc) a1dZ)
 (a1dU 0x1d90dd815c1599d59514c4850890c42e2a594d0409f1a40c5d33a92081be2241a8b965142306e6305841411203120c20a108846085402c018807e06c) (a1dN a1dZ
 (a1dU 0x1da1c9d140914dd1049954c498c426dda15004ca6e120d44bb2192884c9184a76985402319b61838114092051210c0c20a0294088864050429007e06d) a1dZ)))
 (a1dU 0x71056065576436727218325612434108a97653421053120372ed0a864207dd10aea1d94c9004cca20c5bcb2921882a2281a9b76524310412291712cea826404e850ae259d508c049a8a0c53cb2a10982130c28a7965432103821838214051110c0c10a0894064048832007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xecce2aec06890e6a86c468424a2174f0ca260493bc90662dd950c4828d0a853dc32810a1ccd141a8796415230a3a1918114092051210c0c20a4090288461054030807e08d) a1dZ)
 (a1dU 0x104775606546471435642571323210a967854310272e883152eca6428118cc0aa1e5948c501f38c15433caa18903c70c2796a8542103784183805441203121090c20a089405104882c007e0ac) a1dZ)
 (a1dU 0xa4a4e862ec0ca8ea6c628286ca440f734ca64802d84a121eda548c501d78a1455b4a9a0813ae14189b7a5142037561834112091050c0c02a209408886404a031007e08c) (a1dN a1dZ
 (a1dU 0x761307404253655143652432610a86795231409858034412051110a0c20a089048c061048834018207e02d) a1dZ))
 (a1dU 0xc04e0caecb08b0c6508e6a8624628421730cea64280d2910ae619d50c84197a20cd3c321a90834f2889a876523401658503350eca26480d1860a629d94d08414d8c0d44b3aa1908347150a986751243044c285314cea68420894506a5da14c9041a206254b43a891a02490c2a9867534210490183809405241121090c20a109406084c007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3383a32833b2109a2aa189189054dbb2a0981539301867b9352140a6c1858114412051090a0c04a209408825204883102c007e04e) a1dZ)
 (a1dU 0x760560687375418354534624231120a987653421094a49172f0ca42806f04906de6190c94424c0c25c3cb2918a03a7182b7896524103776303512cea284611a850aa259d44c812050a0d4bc3291a084290c2b8796514203794183803405241111088c08a109208c062054007e12c) a1dZ)
 (a1dU 0x736073065376647654425112543120a796853420182d091730cea286050b11062ea595084c21594154dc32a19083eb1909ab765123047a6303821403241108c40a089106104a02841c007e0ac) (a1dN a1dZ
 (a1dU 0x1811c18989d95d5094d0454d0c482e61d950c8067d220c53cb2a18904f928298a765342019f0291809411221141084c20a409106084c03021a007e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRRRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x12065074746325164523315421609b768512430a02489370cea648033ac9065ea1940904e878c0dcc3b29a09050c0c8b97865142309b61838034412111090a0c10a089408846045202c007e0ad) a1dZ)
 (a1dU 0x1c1959d01595c4e0dd114d88c844902a1e594508c22fa4153cc32891824604819a8675241308bc485314ec84a60311c52261e9948d0421e862543cb291a083820c2897a65324018ae1838114092051210c0c40a088a060251034007e0ec) a1dZ)
 (a1dU 0xcb008ceaea4042eca848266a2c6480f134ca42608dfe205e6da14508c1b80a15b3c5211a80b7d0c4698a75132406f41858054092210c0a0894088264052049031007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x1d95d841d11591948cc945048c26e9d950c40a9c8a0cc3d32289185360c2b86a7452130a681838414052091110a0c02a049208906205084c034007e06e) a1dZ)
 (a1dU 0x1c1599d01955cda0dd0d4904508c842de61944c90255a41454bb21a900c932489a876524130818485314eca84603068506a5e1908d441f78623c54b2a11883700c28a7965234017741838114092051410a0c02a088c064052031007e0ec) a1dZ))
 (a1dU 0xe4c70ea0ce40e82ca8ecaa2688c4642130f4ca86402b1e206da1e9490c416da215bb44a99200982441b9a765432105be621350cea864025e4c066dda94d0804c9920c3dd32918a022c18287ba65342012183038414052110a0c10a089205402c018807e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xeccc1068b0e4e686a28c8a244621370eca4682143c606a619d14c842868a85cb43a1a90851a0c8a96874325109ea1898094212111050c0c10a4092088460854048207e08d) a1dZ)
 (a1dU 0xc1d819455d915de10c51894d0884c2e61d9148c064c2484d433aa189040d2429a8675341028f6483136eca62840f3850a62dd94c500a060a0d3c4b29a100c8e0c88a9765321407601858054412111030a0c10a088c062050834007e0ec) a1dZ)
 (a1dU 0x8e8aecaec60a86ca86a2424c68421512cea26480f5b00aadda1484c11ea920cc5bb2921883c818897ba85324017a4189409221141090c10a089028c064052028407e08c) (a1dN a1dZ
 (a1dU 0xa0eca2e0e8ca8ec4c2868a6644218114212091050c0c08a4092061054028418207e00d) a1dZ)))
 (a1dU 0xe6cd04c070e0e6aca88e6a284826a42130f4ca6480298e206de1a54490c11ea215bc34aa19009e444189a675423104c460352f6c8a6420984a422de59490c0496140db4bd289218260142b697a5234103442838094052410a0c10a209404c030819007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x60eaca028a6e8cec8a42486624c1530ec8a246149580a5a9e1504c82918a13cdb4229180ce4141867a9542301a2e189809421241105090a109408a06085024c032007e08d) a1dZ)
 (a1dU 0x3bb280b032a39aa4319a93220919085c4bb212980c425089b6785431207ac48516cf2a68204dd890629e594c85023f0c14533caa10983e30c27968a5421038fa183805421203141090c089208c064051028807e0cc) a1dZ)
 (a1dU 0x6a2e0ca0ce68ce82eac8a24648246170f2ca24680de520ae5e19448c11d4240d3c4b29218839318298a674532106fc2a1821441209111084c08a408906025201c007e08c) (a1dN a1dZ
 (a1dU 0x3b8b010831a1b2a230a99a9239085b43ca8109a4ba4416b7895140329844838214092111030c0c10a409046045402881a007e04d) a1dZ))
 (a1dU 0x32401b032b3a19c23bc2a09a921289084d3b42921883438489a68754231044108372ed0a62840d0910aea1d948d00527a20cdd3b2909a03463029b8765234015366033750c846a20d146121ea594d0841700c0d5b43a291883410d0ba78653240148e183809441221104c20a109405104882c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x760766506474143252453311209a876401325a6a603841421205103088c08a109048825404903202c007e02e) a1dZ)
 (a1dU 0x481d1c8d45d95a0d1950c4c9908422a5d94d08420442145d3b2a09903c324279b86425310804291811421209140c08a048c064051032018207e06c) a1dZ)
 (a1dU 0x8195d901954dd8e09114c58c844902a1e594508c211a4153cc32891824244819b8765234107f2489370cea8624102890a629d9094c05fd0a4543cb2921884130c2897a65324018361838114212051090c0c40a088a060251034007e0ec) (a1dN a1dZ
 (a1dU 0x1d9cd99d410d59511484c4dc908426a19d4d080669920d433ca892184f00c4a76985204319841838114052091210c0c08a029408a064051028407e06d) a1dZ))))
 (a1dU 0x60670684567525873873451342341210a86975243013a0883314eca42860784c0aa61d948d040ef180cd43b21a9081bd2489a7865423103284832f50ca8624077060a9e25948d040ec0c0d3c4b2192881d70c4978a654231038c183821409211141084c40a089105202c007e12b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x40ca2cace0ca24e2a86c4866482152f0ca8426146d80aae1d950c80674300bc534aa1098518142976a8345201a2e1918094112211050c0a109408a064052048830207e08d) a1dZ)
 (a1dU 0x774103557360712654514636234210b976853412070a883350eca26840f74c06a5e194508c1f10c0cc33d2989204500c29a68752143070e1838214112051090c0c04a409105404882a007e0ac) a1dZ)
 (a1dU 0xc030ecaace60ac8902a286484e4621730cea24680e214066da1d4850c1c4140d4c33a8a19039a1419a6875412307341838054092111210c0c4091088862048434007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x656505665352411624432130ab976532104a901838034212091050c0c04a409208886025404903102a007e02f) a1dZ)
 (a1dU 0x10cc0e680ae668cecea624a8a824421712eca428612b4c12a25d9448d025698154c3b2a19083c0301a97685421309604834f30ca486212c0606dda2550c8425686853b44a9a0904ad0c8a7698521430780183841411221105088c20a109088845402c007e10c) a1dZ))
 (a1dU 0x783762407650637426654412535121309867a5243016230836d14ea48602c452062e99d0c94416b9825d433a98a10336302ba86753240158660352f6ca864209c0a0aa1ed950c84083140c3cb5aa19082701429786b54321020c283805441211108c10a408884a03201c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2aeaec0cae28ca486286464c21803421241105090c10a089408a06045084c030207e00e) a1dZ)
 (a1dU 0xa2cae0826eccb0ea86c84428a64217530ca48260f9d10a2e6994c5081a992155bc3299082395241a9b765421037842838034092110c0c10a2094064052030418807e08c) a1dZ)
 (a1dU 0x1991c1941d5118e19cc50d48c948442a61d914c482002815c4bb2a1900bf65019b7684523107f2482f134ca86420ff060a69e19508c41f68c0cc353a291884040c4986a7452310802183809411241121084c209108c06085402a007e0ec) (a1dN a1dZ
 (a1dU 0x2c0b00ce8ae2eaca68c482464261750eca08265380a069eda10854c2648a25bcb42a0190cdc141b86795412309be1838034092111210c0c40a2090888460449034007e08d) a1dZ)))
 (a1dU 0x647685076806536734547134522321109a6785234103eec0552f0ca846206658069a61d4c50816da814c53b2a118824c5017a698542310492504f512ca864205c4a061a9e5508c41488a0bc354a9218820c0c8867a95234102801838114092411210849408a06104c030807e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1c099c4c9c195d94d58915050c842e61d941048e77b00cc5bb2818a1529141967b8412530a38189809421241103090a109408846085044c032007e06d) a1dZ)
 (a1dU 0x19cd80c41950dd945d054d090949842a61d90d480648a844d343a891a041c2828a6975143028b05034f2d08a640323854229da54c8502168a14d33c2920983d30c27a6895421039101838054212031110c0c4092088860849034007e0ec) a1dZ)
 (a1dU 0x5c1c9940d921cdc990c9558d084425ea1950c805dbc40cbdb42a18903b91426b79a5243016fa1918214112090c0a1094088864050448232007e06c) (a1dN a1dZ
 (a1dU 0x298328133c291b10a318a22990853c5ca29081ccb4819ab875412309a2605805403221140c20a408905084c03102881a007e04d) a1dZ))
 (a1dU 0xec6ce80ac0ace6aca8a8242644682134ed0a86204d62106dea194d0481ac2413dd4328a1183572829ab685412036ae283841411205120c02a208906084c034018807e08c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x43332382b3aa12298a8a198910454bb228109d3e141a8796543210a7e191811441221105088c08a049208c06105024a034007e04e) a1dZ)
 (a1dU 0x3a039193ac0b2c3a332990a1b210844bd3291a08495881b87a65421308a68a1750eca28460da91066e299508c41e9920c55bb292098468148a7b865314207642838114212090c0c08a0494064051032018407e0cc) a1dZ)
 (a1dU 0x55c14c8dd901c95951188c589504c1ea6195048c21844143cd32a18814358819a67b5324108701898114092210c0a0894088264052048431007e06c) (a1dN a1dZ
 (a1dU 0x1bab032b183a23210a8a119928833c5d2a19085050c2987ba452301a0a1834212051110c0c02a409088a054049032028807e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTLRRR : E19B.Tree :=
  a1dN a1dTLRRRL (a1dU 0x5c19415cc5d94cda1d21518d909084842a619d4d08407542154c33a9a1008ea841b89765432101d4905712eca864023a92062e99d50c8407498145d33aa19008e9301b97864523101ca521370eca48620200a0a6e1d9490c0440140d3cb42129880e5148a8b67542310100285516cea84602200506a61d90c94407306254c3b2a19080a40c2a9876543201148183841409221110c10a088a04c034007e1ea) a1dTLRRRR

set_option maxRecDepth 100000 in
private def a1dTLRR : E19B.Tree :=
  a1dN a1dTLRRL (a1dU 0x7360367150763691765478455142422310987a654321018510530f4ca8640230a2069e2594d08404824153c4b29a100890481b9876542310114885730eca846022291062e5d950c8404c98145cbb2a19008993019b8675243100b8485370cea48602170905e6a190d4840238a44353caa190802b14286a795432010562838114212090c0c40a2051034018807e1aa) a1dTLRRR

set_option maxRecDepth 100000 in
private def a1dTLR : E19B.Tree :=
  a1dN a1dTLRL (a1dU 0x2e0d042e8ca0ca88e650ae6864c6a2420f350ca64820252109e6a194c90044a420cd3c32a19080bb6029a786543201176c0370f2ca846200e510ae1e59508c041ca20c5cbb29a1080343028b976534201068602f134ca864202ac609e269950c804558c0cc3db2a190805f0c2987b65432010be183811409221140a409205104c028807e18a) a1dTLRR

set_option maxRecDepth 100000 in
private def a1dTL : E19B.Tree :=
  a1dN a1dTLL (a1dU 0x180640275667434867185375423312150a9867523410099085530cea46802132106e25d950c8402ca415c4bb2a1900859481a8b765243100b0605516eca48602160c06e5e194d0840279415cbc329a10084f281a8b675243100a6285516cea4860214c50699e610d4840238645c4b3aa19080430c2b8967543201086183809441211120c10a208c048834007e1aa) a1dTLR

set_option maxRecDepth 100000 in
private def a1dTRLLLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xec0c208ace68ae6a6c4886244a21730cea842613e4906a25d91448c27c8c0dbc4b2a10985070c2a9876543210a0a183805411221141088c40a089108a06045202c007e08d) a1dZ)
 (a1dU 0xce20ce2ceca0ea88ca8a644628462114f2ca48206ee2206ea5d94d08421a301343d4a989203d10c2b96a85341027201838214112050c0a029408886405084a031007e08c) a1dZ)
 (a1dU 0x1cc0611818d5d1985d44910c948c42ea5d9448c11ae300c3db52a189035b142ba6795241306b21858054092210c0a109408886405104a030207e06c) (a1dN (a1dN a1dZ
 (a1dU 0x19c0dd9414cd884d155184904826e9d91484c29f9814d5bb22909853d301976b8542301a801838034212111050c0c08a409208845404903082a007e06e) a1dZ)
 (a1dU 0x80ac0acc8ea6ea8e90264ca864422150d2ea86421245242a1a5d5084c20d241454b3a9a100c913088a967524103834602f52d0a682412a450a9e1a550840e3f0a0bd344a9209847e0c2a76985431029521838034052211110c0c40a088905084a034007e10c) a1dZ))
 (a1dU 0x710160656754576384375342432211089a765342015c520372cf0a42860b6d10ae5e19490c0557220d5bc3291a00ae1281ba9675432104542a1134cea6284096c50a2699d4c9004b90a0dd34ba9218820a0c8897a652431023a1838114211050c0c40a0892061048834007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xd015d05d41198c99458d0c9448269a1d144c827bd00dc534a299084f7501679ba4531209ee183805241121090c209408886105084c03042a007e06d) a1dZ)
 (a1dU 0xc1070acc8ea0ae8ecaa86424282641530cea248610dd40a9e259490c42170c14c353a11a8844f0c4986a75243017ce183821441209111084c089408906025202c007e08c) a1dZ)
 (a1dU 0x18dc2180555d1950e1d48510c98c842269d94c4901b8c2145d3b2899203ae24289b764532106c62a1821409211140c10a088c064052030418207e06c) (a1dN a1dZ
 (a1dU 0x293103202b2a328a31a89a191084d3c5a290984d224267ab84512039a4303403221141088c20a049108c06405082901a007e04d) a1dZ)))
 (a1dU 0x65767503606258473872414322435110a98675324103cb083712eca46820795206ae1d9508c40ee1414dd3b2a11809ca28198b675243103b8285156cea486027285062e99d48d040dd062455bb29a1081af0c28ab76534210336183805421209140c08a108c064049032007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xa019d941c951584d90d490844c22a5d91448c276500d33dc22990851c48179a8b453120a38283821209141090c04a408886205104c03041a007e06d) a1dZ)
 (a1dU 0x30328192b3a2b44139a291889923085cc33a990a046e442b98675231047a8883350eca6284117ca0a26dd9508c06330a8543cb21928844c0c4a987653241076e1858114092051210c0c20a0894064049030207e0cc) a1dZ)
 (a1dU 0x608465705731375764512433624210a87695243107288850f52ca82640dc060a9e61948d005c88c0bc534a89218392142a78695324017322838094052111410a0c02a409206084c019007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x22aa0323b0b129a3191908a85c3cb2a09185480c2b8796541203a92183803421205141090c04a409208886025104c03082a007e04f) a1dZ)
 (a1dU 0x6e900e80ca8eacce6a842462a2641730eca864212d700ae25d9508c0650600d5bb4a291884b4244ab9675432109364834f72ca864212d0622a6dd9148c424d8c0bcc532a18904b10c27ab984523018e4183441221109090c10a089408a06045202c007e10c) a1dZ))
 (a1dU 0x51026650657234177854346241532109b78654321062f40374ed0a62840bf110aea1d94c90057c220cdbd3211a882d818487b96543201584303572eca864209f0542e619d48d004908a0c53cb2899202700c29b78652430133a1838092051210c0c20a1094064051048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x680ac8a06aaca2c4864c284261841405211103088c02a089048905404a03202c007e00e) a1dZ)
 (a1dU 0x306265047156527837746123452310a798654321085e3050f34ca468031e86069e5a14c8501d88a143b54a992084510c4976a85321407241858094052411110a0a109208c060854048207e0ac) a1dZ)
 (a1dU 0xac0a4ca0caace90e8846226c826410f34c84a6210062221eda94508c2040a14bdb5289a0140714186a7b5321407561858214052090c0a1094088864050249032007e08c) (a1dN a1dZ
 (a1dU 0x1d41d019545d9d919508c8d044c82dda2550c8426306853b44a9a0904c60c8a7896510234976183841411221105088c20a109088846025402c007e06d) a1dZ))))
 (a1dU 0x42b8393a41302b232ba1c39aa18929889054c3b2a19080b0882a9876543201161103730eca6842020920ae61d94d080441240d45b3a9218806b302a8b675243010d6603530cea684201f090aa619d4d08043e120cbdb42992080e4144b7a685432101022856f4d0a864022045069a25d4d0840758645c4b3aa19080790c2b89675432010f21838094412110a0c10a208c050834007e1ca) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x10c0ae0caaec8e84a286c84266421530cea824613d4906e25d95084c27a8c0d3cc31a09285040c2a98765432109c41838414052111090a0c08a049208906205402c007e08d) a1dZ)
 (a1dU 0x3393032a8413b23b2a28a11a09990854b3c2990a0461442a96785321048c488336f0ca82461178a0a269d950c806230c843cb521a900c3c1489a76852310479e2838414112051030a0c20a089106404881c007e0cc) a1dZ)
 (a1dU 0x1201d458195519c59c54c88d108c42ae5d948c411c1b00cbdb428a11836a14289ab74253016fa1918214112090c0a109408886405044a030207e06c) (a1dN (a1dN a1dZ
 (a1dU 0x1d915d010d1d918945448cc49826299d144c0a9c0a0c4b539a89205360c2ba687451230a6a183841405221111088c02a049088a06105204c034007e06e) a1dZ)
 (a1dU 0x2bb243824031c32b9a09219a90b1084c533aa09184178429a8675432016fd083750eca8246105d20ae29d950c805bf240c5bd322918848d28197b6a45231091a283841409221110c20a088906044c03401a007e0cc) a1dZ))
 (a1dU 0x82050ca0c8e482cf0ea6ca6482a642134f0ca84620b36806ea1d94d08055aa20cbd432a19082fd18297a8654320156c303714eca86420838542e619d50c840900a0d43db29a10822a0c89a7865234012e61838212111090c0c10a0894064052048407e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x21833832b21bba2b11a8aa0909904dbc3299200d28284b9786453120a1a5052f6d06a84034a0522de5a1504c82868a15b3cc2a19085210c2b9876542103a5c1838054112091410a0c20a409108886024c032007e0cd) a1dZ)
 (a1dU 0x3832ab882313b2c233932a1a1891884d433a90a183772429a867531402868483316cea62480ecc50a26d9d4c8411f20a0cc53b21a9084430c889a7653214072c1858054112211030c0c40a1088860852034007e0cc) a1dZ)
 (a1dU 0x3823bb2832a2a3b3922a18b0919188543b4a990823d94419b8765324107a8604f530ca68402f2c622a1e5948c501e10c13cb452990a03d30c2796a853410277c183805421203141090c10a409205084c028807e0cc) (a1dN a1dZ
 (a1dU 0x7601506567147451642343522310a86975321409941858094052111210c0c20a0494089064050828207e02d) a1dZ)))
 (a1dU 0xec2e8cc082e0e6aca8c86a684426a42150d2ea482609d220a9e25950c80539c40dc3b52992009e3441a8b765324104e460330f6ca846209c4a422de59490c04a8140d343da8a190270142a687b5243104b02838094112410a0c04a209404c030819007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc6a4e0ea8c4e70c826a4c4e2862172f0c862a41480912dea19450c82740a453dc3280921cd3141b78a6501243a481838094032051110c0c10a2094088464052030807e08d) a1dZ)
 (a1dU 0x75717627360243654346242535110a987652341084d803570cea4826120490662dd95084c2408c0cbd432891a04800c2a98765324106b2183405221141088c10a049088c064052029007e0ac) a1dZ)
 (a1dU 0x6031014654727587362531464523108a76952413075448514ed2a46208e2490629e594c8501b40c153b4c29a09035b0c27869a5241037481838054412031110a0c109408886205082c007e0ac) (a1dN a1dZ
 (a1dU 0x12bb039022b2a398a9a3211b0890533cc2a08194c34419a8675103429884838414112091030a0c08a109046405202841c007e04d) a1dZ))
 (a1dU 0x3040a33ab8329ac311c0ba98a121b1085cbc328921834a602a97865234015ccc03530eca48620d249226a1d94c90415a920d3cc32a1098346182a78965234104a63034f30c8a6420d0c542629d950c8411b8a0cc3d32992083430c4a789654231043c183821409211141084a089108c064052007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b200a2a3bb2232992990909b04d43b209a90534144b9867530241a66285841409203105090c04a109088a06205024c034007e04e) a1dZ)
 (a1dU 0x30b8321b380b32c3aa29218992a1084bd432a190844c85087a9651230479f0836f34ca4826128d209ee2594d08062312443dd32a099047114297ba65314027aa283811405209140c02a208c064052031018807e0cc) a1dZ)
 (a1dU 0x3a3b029832b2b98ac12b0a1918a390544b3a992083f6444a897652143079c884f730ca24861088a0a62dd944c8120e8a0cd3c32129884160c889a7651432080e1858114092051410a0c20a409026104c030807e0cc) (a1dN a1dZ
 (a1dU 0x1b0318329ab221920a8a29913084bb45a29081cf3841a69b74521309e4905841421205110c02a088a05404903202c018807e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLLLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc819410cdd91c9591484c5508582ae19d48d0427c922544bb2810a1d0a181b87964253109f4191821441211109082c10a089408846045202c007e06d) a1dZ)
 (a1dU 0x2b3a1401a831bab3390921b298a1083c534a298904538429a8675423018a50837350c8a624112520ae25d950c80622a40bdd432a11884542818ab69453210882283811409221140c20a408886044c03101a007e0cc) a1dZ)
 (a1dU 0xc8cea70c0aeceaea86a2424884620f52d0a64280da210a2e699508c41ba94145bd329890237428179ba65123046e6303803441211120c20a049406084902c018807e08c) (a1dN (a1dN a1dZ
 (a1dU 0x1d9195c1951d458d09508c8c4422e9d901448e9f0a45d43b280a11d3d1449b786540132a801a1809411221141082c20a049108c064050848430207e06e) a1dZ)
 (a1dU 0x382b0339bab3b1242289a2b219108854c33aa10984645029a6875241038c8502f50d2a48260d4850a9e5a150c40a3e8a0bd34c29a09047d0c2a76895421036a41838034052211110c0c409088906084a034007e0cc) a1dZ))
 (a1dU 0x81028650367247168567453231542109b87652431061d40374cf0a86420bbd1061ee594c8501868c143dcb2a19082fe18189a764523104222a1730cea824604e850ae619d508c40920a0c534ba8992025b0c29a7865243013561838212091110c0c04a1094064052048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6105706547155765143242633210ba768542310a3448534ed0a846033f49069e618d49042968c25bb4c2289184fb0c2a86794513029ca1838414092031110a0c10a049208886205402c007e0ad) a1dZ)
 (a1dU 0xcec60cace6a0ca8ae8a8264482264172f0ca8642125120a2e59d504c8209181454b3aa1180c81141896a74325107d8189841421209111084c08a108a05024c034007e08c) a1dZ)
 (a1dU 0x3a9021abb012239b2a321892889b1055cc328918239a28179b68512340734285809441211104c10a408826084a03201c007e04c) (a1dN a1dZ
 (a1dU 0x7305275016632662451433245108a7695143209ab403841205111088c04a088a06105204c034018207e02d) a1dZ)))
 (a1dU 0x460630655674675238275231124341098a76543120461205530eca64802612406e619d50c841062285d33c2921881834419b7a6542301468503712cea4268080850ae259d4c9040cb8a0c53cb2a189022c0c28a79654320144e1838094211110c0c04a1094064048832007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1821d9558c149d915084d1844c9c2a61d9504c826a300cc53b2a18904f0141987a65413209e61838414112051090a0a089208906205044c034007e06d) a1dZ)
 (a1dU 0x676304804875654867421355213120b96875431208b490516ed284a6211d09229e25950c841e40c8544bb2992083db18298a675432018ec283809421241111084c40a108a06085021c007e0ac) a1dZ)
 (a1dU 0x6a0cec20c68eace2a284c864a4621752eca68402e95806a2da5448d01d20a15cbd429a0903980c297a8b5431026ce1838214052030c0a109408886405104a030807e08c) (a1dN a1dZ
 (a1dU 0x8c506ae0caaed308e4ac64228648214f30ca468212dd112a5e1950c84236220cd43b29a0904b72487a8965321408d8482f152ca246812dc50a629d9450c82360a0c4bd32a09184b70d0879a65214308d81838054092211110c0c20a1094064050430807e10c) a1dZ))
 (a1dU 0x4876568105347654847335624122310a976853421034108370f4ca68402aa5206adda150c8411c92155bc3292180909241ba8765321405fa305572eca864026246066ad9d50c8416f8a8544bb2a10981fa142a89765432012f8283805411241120c20a108c060854018807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe60a60ca4eaca26c8c82448261803441209111084c08a409048a06025202901c007e00e) a1dZ)
 (a1dU 0x65572672053468374134246315210b9a864352018a28917350ca42680e8d10a6ea1948c411d1120c4dd32a11883db14297ba652340185c2838034052110c0c20a0894064051032018807e0ac) a1dZ)
 (a1dU 0x33301ba833aa2393992a118918a0a854b43a9a1083f9288a976853241082048570ed2a64803048906da61d50c805fc8c853c34a91a08412142b79685234018202838094412111030a0c20a409048906081c007e0cc) (a1dN a1dZ
 (a1dU 0x2009e1595c195c4988d1504c4d082e5e191448c2743013b544aa09184e5142697a85412039d81838114092211050c0a409208886025404a031007e06d) a1dZ))))
 (a1dU 0x13b2833a1b832929a3a8a9b2120989054c3b2a190815bc02a98765432102b580350f6ca68402458a06a1dad4c90048b120cbc5b2992009161819786b53420122c283441221109090c20a409108886041c007e0cb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x401374601273654617535423261098a76432510a282898094212111050c0c40a2089060450834018207e02d) a1dZ)
 (a1dU 0x82321b832b0ba42b9ab2190991288544b3a990a03ce4419b87645213087e4a1350eca48260ecc906269d9490c42358c0d43cb210a984680c498a765214308601838094052211110c0c10a4092060854028407e0cc) a1dZ)
 (a1dU 0x386106506547155376514624322310a896751342071c885530eca48602e251066e1d95084c1ae1214c3d329a0903740c29a7865324016b0183841421205111088c10a089206025402c007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x10e0ec0cac6a8428aca2866442172f0c4a8261514a0ae1e5914c482a1940dbcb4292188545144b7869543210a862838114092051410a0c20a409088846104c032019007e08e) a1dZ)
 (a1dU 0xc4eae2a086ae3270c864a8282cc6416f12ca486032611229e2594c9005c5a20bdcc32a11884982507a986523410716485134eca4682118050a269d948d006078a0cc3d329920840f0c2987a65324018c01838054032211110c0c40a0892061050834007e10c) a1dZ))
 (a1dU 0x30143ac310329b2ba21c3aa0991a08905c3cb29a100ae5481a8976512430510605530eca86420958c06a5da14c85016d9214d433a992081c724197a684235104f62894d2f0a268407dc50a5e9a148d0408a8a0d3b4c21a9082e40c8a87965432105801838094412111050a0c10a208c050834007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6207506556742475243143161320b97865342109fe51152f0ca426813fca0ade5a150c4827f8a853cb42892184ff144a8796503124a5e183841409205121090c20a109088846024c034007e0ad) a1dZ)
 (a1dU 0x1ab832a338322a42bb210b0992990853cc32a1900c9b850b97a65231408449056f34ca6420917d2062ea5948c4124c920d45cb21a900c3d14898ba6521340856285811405203140c20a088c064051032018807e0cc) a1dZ)
 (a1dU 0x275303737260467654645131425210b97685213407ca8850f34ca82460f8860a9e2594d0805ab8c0bc354a9209838d0c2a76985342017481838094052211110c0c02a4092054049028807e0ac) (a1dN a1dZ
 (a1dU 0x180dd1d41c54dd594508c990d8842de2594c050a6ea20c534ba9900a4db24187ba64152309a8311841409221103090c10a089046045402c01a007e06d) a1dZ)))
 (a1dU 0x30831832b2a3ab8b41ba29a120910984c53b211a882aa9048a97653421055320372cf0a26840a9110ae5e194d080546a20c5bcb2a118829a28189a675124303e4285314eca468027bc506e5e9914c840e886844bd32a19082020c2897a654321037e1838214051110c0c40a1090862048834007e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1dc581d0115919510854d4c98c842a259d48c50291a214dc3b29a09052124878b96453120a323218414092111050a0c20a089106045402c018207e06d) a1dZ)
 (a1dU 0x42b8b931b3832a3a11a13211aa888544b3a98a10425c018ba96412530914509374eca86241224a0626d9d44d082440a0c4db3a918a04870c2a98765432106ce1834052091210c0c10a049408886404a031007e0cc) a1dZ)
 (a1dU 0x57760650655147764426314323210a8967452310715820f74d2a68204ec09062ae594c5081d80c14d345a91a083ab0c276ab8524301756183411203141088c04a089108c06405202a007e0ac) (a1dN a1dZ
 (a1dU 0x182b022b1bb2baa132a08a1918905cc3b289201cce44179a685234109962898054412111090a0c08a409106204843021c007e04d) a1dZ))
 (a1dU 0x143b3a82b0322b1c4c2399a28892190844d3b2891a030484289a765243013b3083712eca84620c7d142e69d948d004c0a20c5d3b289a1033a2428ba765342013be483156eca46802cb8605e6e19490c416c0643d5c32992083210c48ba76542310300183841411209120c08a109046205402c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6603265027632134554316412098b67540312a6a6038094412111050a0c04a209408825204903082c007e02e) a1dZ)
 (a1dU 0x38433282b399323c3a120ab209918855c33a989024a7601a97865321408ca3052f4d08a6403104542a5da14c8501d08a14d33c2920983c70c27869a5421038ec1838054212031110c0a4092088860854049007e0cc) a1dZ)
 (a1dU 0x199e01949d90115d9d4914c44d08c42e1a5d0d4841fca44543cb2921883d44828b96745320182a6210f4d2a826410b050a9e1a5490c06168a0bc354a8a19042a0c2976a85243018561838094052111210c0c02a408a054049030807e0ec) (a1dN a1dZ
 (a1dU 0xc0ca0c8cace686e6482a2846a4212f70c8a42613fd40a69a1cd508067e1243543ca289184fa242786a9451302a001838114092211050c0c029408a064052031028807e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLLL : E19B.Tree :=
  a1dN a1dTRLLLL (a1dU 0xb839c0bb1a82bb1b2a1c232a11a109083cc532921880a8842798a6524301151083350eca48620361822ea1d9508c40683015d43b2a11808d0601b9876543210082885730eca864021051062de59508c403814145bcb2a118087028178a965423101a8304f152ca84602350606269d9508c406c8a83c534a9920804514278a6953240108a283809421211140a409206084c019007e1ca) a1dTRLLLR

set_option maxRecDepth 100000 in
private def a1dTRLLRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x66740620656275425143135432109a876543120a0a4a1811409221141084c40a089206045102c018207e02d) a1dZ)
 (a1dU 0x431b830832b239baa2129aa09190854c3b22891843fc02b897645321087d803370ce8a64030f49061ee5950c8421e0c0c535ba9a10843b0c8769ab4523018701834092111410a0c10a209088c064052028407e0cc) a1dZ)
 (a1dU 0xa802aec0cacea8a2ec26446884620f152ca48620d92222ea59d448c11b5b00cbdb529a09036a142ab6785421306ce1858054092210c0a1094088864052049030207e08c) (a1dN (a1dN a1dZ
 (a1dU 0xb03a032b22b2b1921a091289845bb5291820d3e24297ba6532401a7c309803441205111088c08a409048a06025202901c007e04e) a1dZ)
 (a1dU 0xe42eca0240c6ca886c8ca66248a421350cea84620d4a106e29d9508c41a9240c5d3b2891a035f2819ab675123406be283841409211120c10a088a06044c034018407e08c) a1dZ))
 (a1dU 0x43765561046176548736175243223109a76854321050b08374f0ca6428091920ae5e19508c04aaa40cdb3c29a10827a241ab8765231405d2305752eca684025fc606a6d9d4d0841058a4454bb2920982931428a97653420128e283821405241110c10a088c062054018807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe0cae8cc60ecca84a82668224a41714eca628054414062dda51448c27d928453cb2980a1511241796a8413520a00189821441209103090c089408846105043202c007e08d) a1dZ)
 (a1dU 0x300bbb20312b39a41898aa12a319085cbc329218840f4818b9765431209184a1172eca86240ddc90626dd9508c42068a0bcd4321928848a0c4a897652134085e183821409241111084c04a088c061054032007e0cc) a1dZ)
 (a1dU 0x3bb181b1a43032a2b90a29b292108854bc32918823bd4818a96751234077e60530ed4a84260ef850a5daa114c805b10684534ba920983b20c27968a5421036a81838054212031110c0c40a2088850849034007e0cc) (a1dN a1dZ
 (a1dU 0x1903282b31ba123b20929a2890984d433aa18904c1241a97865021439a0183821441203111088c10a089408846045202c007e04d) a1dZ)))
 (a1dU 0xe2ca0ae8ce0ca6c68c2e48a664282416cf30a6482085700661ed9490c050a140dcb3d2921882092489876b5423014004834f16ca6428084c60a9e2d950c805090c0d3c35a891a0202142a786b52340132e2834052411110a0c40a109208886081c007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe0860ca868ea2eca8c462c4462a12f50c8a264147d409aa61d144c828c1213b4549a1280d150c4897b6541203a38183809441221105090c029408a06085203102c007e08d) a1dZ)
 (a1dU 0x776406504712645762246351533210b97865432108dc90516ed28a64030f89425e299094c42338c4454bb2891a043618298a675412308e0285809405241121090c10a208c060854018207e0ac) a1dZ)
 (a1dU 0xacae0620c490a70ea86e44826ac21512cea24680e3f006ae19d490c41d0920cc5bb2a10983a1181a9876521430718183409221141084c10a049088c064052029007e08c) (a1dN (a1dN a1dZ
 (a1dU 0xe88a8a6a4c22ca464c2861803421211141088c40a209108846045084903022c01a007e010) a1dZ)
 (a1dU 0x605856706567348473324514123120a897645132096e9054f12c8a462127d2062a5d95084c25a92145cbb22990847324189a7653421096c291136cea84603198506a5e19148c425a0624c3d32a10984530c2897a645231089a1838114092051410a0c20a088c064051032007e12c) a1dZ))
 (a1dU 0x65028360576264578473413253142109a87652431062d40372ed0a86420bc11065ee194d0481748c14bdc329a100ae8181b9867524130452285730cea684206d05066da9d14c841048684534ba899201480c29b7865342011ee1838052211090c0c20a1094064051048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x770657605465125344362132109a876543021a68603821441209105090c04a109408825084a03202c007e02e) a1dZ)
 (a1dU 0x67637016467657853543221453210897a65341028d710374f2ca48260f3110a2de994490c1d612155bc32a1081c6f24178b965432107962a18214092110c0c10a0294064052030418807e0ac) a1dZ)
 (a1dU 0x605708447655876476452131323210a967853214075488552cf0a642090351066a1d94d040a05180c4d3b2a1900c031909a6785231408161858414112051030a0c20a089105404882c007e0ac) (a1dN a1dZ
 (a1dU 0x2019d905d4195d184990d0c8c5482a61d950c4827430144dbb2298814e5141968a75342019ce191809411241121084a109408a06205024c030807e06d) a1dZ))))
 (a1dU 0x313abb38321823b2b2a4c399228989910853cc329920803d842a798653240107b08372f0ca468200f510ae5e1948d0041ea20d5bc3291a080b4282ab786523401168503750ec84a620360922a5e194c90404292154bc329920088524197b865324101683052f70ca648022d0606629d9148c406c0a85bcc3291a08085142b798652340110a283809441211120c20a409106081c007e1ca) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1819595d94191d508514d0c4c8482e25d90854c27ea82453cb29810a508241976a84312509f6185805411221141088c409108a06045083022c007e06d) a1dZ)
 (a1dU 0x4ea06ea6eac0ec8ca88c264a282460f152ca246810d6209e62994c9005f1440bc5b4a29188444150689b75231406ce1858214092110c0a0494088264052049030807e08c) a1dZ)
 (a1dU 0x38329bb032aa3b3b4222989091a108544bb298a103764428b97652341070c489172cea48260e2090a5ea19484c11c58c0c3cd32a09903820c29a7865243016fe1838214112051090c0c02a0894064052029007e0cc) (a1dN (a1dN a1dZ
 (a1dU 0xf306e80ca8d068c244a8226a41136eca6824150c50aea59d50c806a10a0d4bc3192a085440c4ab796453201a6c1838094112211050c0c02a409208906085404a031007e08e) a1dZ)
 (a1dU 0x1819d8d41950a1cd5d15048c4d1c842a19e5148c42572285c3b4a992083bf4419b68753124090a502f512ca4286114c612a61d948c501fe0c154c3b291a08369181a9867543210858283805441211121088c08a409106204841c007e0ec) a1dZ))
 (a1dU 0xbac1182b201bb338aa393121aa089904d3b42a18902a46029a87652431051ac032f50ca26840ca140aa25d9508c4146280c53cb2a19081bd2906a79852341047250514f2ca68420424a05daa2508d441910a23453ca92188204141678a95324103e01838414092211110849088a06104c034007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6664065768733753521441523210ba786512340a1630352ed084a6214045226a19d450c82678a0cd33c2290985010d0a968754123099e1838114212091050c0c02a2094088464051048807e0ad) a1dZ)
 (a1dU 0x1819c1d5e15159ce10544d0908c9842a619d148c421028154c33a29900b8a5018b697453201904503512ce8a462114050a1e9a550c841f60a0d3b4c2a18903fc0c29768a4532107f6183821405209141090c109088c06404a032007e0ec) a1dZ)
 (a1dU 0x606176506546583537532744321210a876953120471e883370eca68240f74c0aa1e5948c501ef8c154b3c2918a03dc0c27a6985421037bc183805421203141090c08a409205104c028807e0ac) (a1dN a1dZ
 (a1dU 0x3383182ba3b2b398a192aa191088544bb281a094d6181a7896521340990185805411221141088c40a089108826045202c007e04d) a1dZ)))
 (a1dU 0xec48eca0e500c8eca8ecaa82626464212f14ca86402a4a206da1e94490c14a2215bb44a99200a8b4419a86753420149a60336ed4a842608a490a6dda950c804da120d345ba1a90821118887ba653421025a303841421205090c10a089205402c018807e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x10ace0ea0c8ac8e628a4c648246214f12c8a264139110629e5950c48274940cc53b22899051614498a765431209962838414052111090a0c08a049206204c034019007e08d) a1dZ)
 (a1dU 0xc1941955d91c998e1dd0548d0484c2e1e594d0482112415c3cb2a18813bb4819b87652413090a485134cea8640310854226d9d094c06410a44bc532918a03e90c2897a653240190c183811441205121088c20a088c060251034007e0ec) a1dZ)
 (a1dU 0x102bb3a8232b39c39230aa1a1099085cbc328a101b8b4818b976512340752485314cea86240e2450a2699d4d0409d30a0cbc532920983a10c27a9865421036bc1838054032411110a0c08a208c061054030807e0cc) (a1dN a1dZ
 (a1dU 0x1dd581c411d199511894c8c54c482e1da514c48263a2854c33aa0118cc34418a967524031998483841409221103090c04a089106405202841c007e06d) a1dZ))
 (a1dU 0xe0cae90c20ca8a8e70e6c8a6c46424214f30ca84620d351429e61950c80516a20c4d3b29a10834830889a76512340674605134eca86420c68c06a5da1448d01a11214d433aa19082bb24197a8654312068c3050f52ca86420af06065e29908d441a2062543cb2a11883280c2968a7523410596183805409221141090c40a089105202c007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1bb23a832b9b28b2121189928844db3aa0109d38141a8697543210a6c191805411241121088c08a109408a06205024c030407e04e) a1dZ)
 (a1dU 0x527065672065438374431613245210a97865421038b90837314ca86241181209eea194904c23b1214c5d321a9083d014898ba6541302742283811421205140c02a088c064051032018807e0ac) a1dZ)
 (a1dU 0x83a032b23a398c3a9aa1b118910a8544b3a90a184184428a976513420844505134eca8420709c50629e59490c41e80644c3d3291a083ec0c489a765234107381858114092051210c0c40a089026104a034007e0cc) (a1dN a1dZ
 (a1dU 0x303223b032a3ab38aa1191a8990853b4c281a094c24416a8795102439c24838214112091030c0c08a0494064052029018407e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLLRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x8608c0cace868eac26a4a8424621350eca8406343ca0662d9d4904c2868a453cc32a18904f60d0a87965132409ca185805411221141088c20a409108826044c030807e08d) a1dZ)
 (a1dU 0xb402b18322bb9aaba2a13191a08905c34ba8a11843f288a968754231086e50352cf0a86421168906da61d4d08422d0c0d343caa091843f150b697852431086e283805441211121088c20a409088906041c007e0cc) a1dZ)
 (a1dU 0x5e181840c9d19521d5518c8c514842a5e194850c1bc2414c53b2a109836e182a89675243016be283811421209141084c08a208c064050219007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x1d81d4191599458c90950c4c84229da4d45082a192243cdb21a908542188b7a86543021a70303821441209105090c10a409088826045202a01c007e06e) a1dZ)
 (a1dU 0xcc06c04d0acea890e64a862862a24136ed0a628412a090a6e19d48500e55120d4c3b291a08496184b978653410281e303730cea6248106850ae619d4c4812090a0d4b43a291883fa0d0a96875214036ec183803421241111088c08a209048c061054007e10c) a1dZ))
 (a1dU 0x56642063642558478374143257312109a86743521055109152cf0a64820582106e59e150c84131a20cdd3b2a09181dc302ab8765423012546030f52ca86240c3460a5ea1950c841798c0d435ba892183140c2a96b75234014b4183805441209120c20a109405104882c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xb343bab02a2c20a9a312091909855c3b2298905202429b8764513029fa483316eca8462140850a62dd9504c0a740a0cbc531a920852d0c4987a65432019a81838034092111410a0c20a089048c064051032007e0cd) a1dZ)
 (a1dU 0x18158195914959d61d085d0d0c48c42a1e5949040e4aa40cdc3b2a11884422509b86751234072e485316cea46280eb450a26d9d48c411e50a0d3cc32920984570c27a98654210380a1838054032111210c0c40a2088860851034007e0ec) a1dZ)
 (a1dU 0xc4086ce4ae868e8ec286aac426420f52d0a26840f3210ae6a19450c81e62414dbc32a09813cf281a7b6854310279e283803409241110c40a108886044a03201c007e08c) (a1dN a1dZ
 (a1dU 0x7504274073256512435631624109b6875243109af403841205121090c20a089046105404882c018207e02d) a1dZ)))
 (a1dU 0x671767630646754848355123432521089a6753241047f083750eca8264091120aea5d9508c0520a40cdc33aa1890226242ab967532401448483136eca684208c4606ea19d50c8410806855cbb291a081fa0c2ab9765234103f2183809421205140c10a208c064050829007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4208a0ca6e8ce24c26a8684a4c2174f0ca802653b8a06e299d50c8428e8a85bb4c2989204e40c2a79865214039be183805421203141088c08a409208906044c031007e08d) a1dZ)
 (a1dU 0x4c8e8ecec60e468ca28a664c2a42156f2ca246810b8a09ee61950480e17940cb5bc291a0847c0c47ba965341027301834092031210c0c10a089408846404a031007e08c) a1dZ)
 (a1dU 0x620c4ec0c690ea4aea84c862a4621530eca48260dce206ea5d944c901d4b00d45b3aa19083a4141ab9675324106da1838114052210c0a089408846405084a031007e08c) (a1dN a1dZ
 (a1dU 0x102b23983132bb28b3a1921a889054c3b2a0118cbe4417a9865201439804838114412091030a0c08a409046105202841c007e04d) a1dZ))
 (a1dU 0x185dd18184119cd951e0d5508cc494842a5e1950c840dec2154bc32a19009bd841ba78645321055490574f0c8a6402aa92066de1950c840eb9214dbc32a19009d7241b978654231064230572f0ca84602c846066a1d94c90419f0a25d43b2299081f5142ba8764532013ea283809411221140c20a108c06405081a007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xec0ea0acac4ea268c684248261803441221105088c10a409088846024a03101c007e00e) a1dZ)
 (a1dU 0x611c40c996190c95c94d98d504842269d914c8424c480dd3cb2a118848a442b8976452301790883572eca8642112490a2de5914c805f7120cd3db21928848f0c47a9b65432017081838114091210c0c20a089406405103042a007e0ec) a1dZ)
 (a1dU 0x606367206546723785243515411320a9876523401820883152cea8640307c9421ee594c9042108c1543cb21a9083ed0c8789a652340178e183809441211121084c10a209406025082c007e0ac) (a1dN a1dZ
 (a1dU 0x3b0980901ab2b228a1b212b9908544b3a299084e2c10a76985432109c3803411205141088c04a089108c06405202a018207e04d) a1dZ))))
 (a1dU 0x1d0dc54c19c4159d9514d9944908c90425daa14c9004d8c40dc3b4aa19009b04419b87652134035e605370eca648206b4c06a59ed4c9004d3120c3dcb29a10815818287b96534201256303809441221084c20a109405082c019007e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3283221831bb0910a1b8992b2a04bdd422989051418279ab8541302a28303805403241120a209108c06085404a029018807e04d) a1dZ)
 (a1dU 0x105376405716654763652341423210a97685234107d48854f30c8a4621148642269d94490c2038c13cc352918a04301428796a53240176a2838094052111410a0c20a409026084c019007e0ac) a1dZ)
 (a1dU 0x100e80caace7086eea4a28c6624482172ed0a42860e0d10a6de1944900dcb940c53cb28a1903931828a76951432072a2858094052411110a0c40a029206084901c007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x6752067741453264533211608a796431025a8c183841421203111084c02a049088a06085404903202c007e02f) a1dZ)
 (a1dU 0x3033b2b3c2983a0b1a1a092a29118854bc329a0904a8601a9876543210826302f30d484a620ff0522a619d44d081ba8a0cbb452290983fc0d09a6875312406ea1838214112091050c0a4091088862054048407e0cc) a1dZ))
 (a1dU 0xc4e0accf08a0e64d06ea826a848622414cf12a84602cc6106dda61490c0598a40d5c33aa1890335302ba8675432015e260370f4ca64820980a0ae1e994c90047f140cbc35291a082601429786a5234011fc283805441209120c08a408904a03101c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x39b33c21039ab2a328a1a289190854bc32a1098531182a9876542310a3630334ed08a62414c45226a19d144c828d8a0dd33c2a09905310c4ba687543120a361838054112091210c0c08a409108a062054048407e0cd) a1dZ)
 (a1dU 0x3b01903a2b33a19c12ab10a21908a84d3c3291a0849d242a879654320193c303512eca86420fd8542e25d94d08423a0a45c3cb211a80c1e0c4a97865124307d41858094212051110c0c10a4092088260854007e0cc) a1dZ)
 (a1dU 0xecec80acceaca890ea4262648642134ed0a68204f7a106dea194d0481ef2413dcc328a1903e8282a9b685143027d0283841411205120c02a108a06084c034018807e08c) (a1dN a1dZ
 (a1dU 0x283a2b8b280b3a30b2119a91218853dc3281218cdc5016a9785403129be4838214112091030c0c0494088864052031028407e04d) a1dZ)))
 (a1dU 0xe6c064eb0c60c4a70eca8a28482c46214cf12a24680b5210aa1da550c80562c20dc3b52a118098d441ab8675324104ee60356d2ea684029a8a061ae9d0c9441068c24b55ba9209829318296ab753421028e303809441211120c04a209404882c019007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3687045065565375642121331240a9768534210a4e89152cf0a84621395109a9e25508c429192145cb3a29900d1824178b96542301a50309821441211105088c08a029406205102c01a007e0ad) a1dZ)
 (a1dU 0x1cd809d9d410d5c9950495118c4c841e29a514c84234421454b3aa1180bf7841b9a68451320914885752cea84602f251066de19508c424794245cbb2299084432817ab9654230191c303809411221140c20a409106044c02881a007e0ec) a1dZ)
 (a1dU 0xbbab00a239b2a3b1a1299893290854c33aa19083ae842b897654321075c905841409211120c10a088a06044c034018207e04c) (a1dN a1dZ
 (a1dU 0x1405406541733766345213252610a6978513204988183805409241121090c20a109088c060254028407e02d) a1dZ))
 (a1dU 0xce4a8e0e406aec6a8e6a282c48642134ed0a28604d4a106dea1944d081a92413dd43298a103542829ab685341026a8283841409205110c02a108886404a03201c007e08c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b02b8323ab1aa130918a09a905d3b49aa09053c24287a96534102a78303811409221141082c40a089048a06105202c019007e04e) a1dZ)
 (a1dU 0x606565067534673857342514121230b9687532140954c054f30ca84620fb86429e2594c4902150c1454b3a9a1083f01488a697542301910183811421209141084a409088a06025104c007e0ac) a1dZ)
 (a1dU 0x771506508534572736634154322160a9867523140866a05530cea462090d1406a259d4d0481d60a14bb45211a883c50c4986a75241308621858094052111210c0c409108a060848234007e0ac) (a1dN a1dZ
 (a1dU 0x4e0ca08cc4aeea8c8a2662844261570eca864213f4a0aa259d50c806810a0d3cc31aa1084fc0c8b78695423109e61858094412111030a0c10a049208c062048834007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLLR : E19B.Tree :=
  a1dN a1dTRLLRL (a1dU 0x1d8d91c600d1d9cd419520dc545088c944261e9950c840744414c3d32a19008e8881ab8765243101cac11570eca8462033580aae1d9508c0466b00dc3b4aa19080db442b87695432011b6883174eca84620378c0a2e9d9508c046f180cbd34211a880e614487b6954321014c2850f6d2a86402298505e62d9508c4073868434dba9218804d0c2869b752430109a183809421241090a209405084c031007e1ea) a1dTRLLRR

set_option maxRecDepth 100000 in
private def a1dTRLL : E19B.Tree :=
  a1dN a1dTRLLL (a1dU 0x4c02a870e2d0a8ef0a4aec88a26c64421512cea486200da10aa259d490c041b420dcc3b292188036482b987652430106c90334f0ca486202e4a0a69e19490c045c940dd3b4291a080b9242ba7685234011724832f50ca468202e460a5ea1948d0045c8c0dbd342921880b9142b7a68524301172283841409211120c10a088a06401c007e18a) a1dTRLLR

set_option maxRecDepth 100000 in
private def a1dTRLRLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7736054071634652654314532210a7896345210a08885512ce6a84033e1105ea61950c84283921454b3aa1900cf4241879b6354201a063038414112091050a0c08a209106405202901c007e0ad) a1dZ)
 (a1dU 0x3b93039b820931ab2a2a31189a29085cb3c2918a03bf442a79864235108023090f52ca84260edc60a9e6194c9005ae8c0bc534a98920406142a79685324018722838094052111210c0c02a2094064048819007e0cc) a1dZ)
 (a1dU 0x31a813bb200932a0aba0b91b0a92183d4b4290a01b5b841b9a685124306b6885841421209104c08a109026404902a01c007e04c) (a1dN (a1dN a1dZ
 (a1dU 0x398312a01abb0a1b2ab21099085cc3b2a189053a301a7698543210a741838114052091410a0c40a209088845204903102c007e04e) a1dZ)
 (a1dU 0x181a195c1955d9211c5450c908cc842e61d944d08255a40c5cbb29a09041c24198a7653124095a285316cea48620ef0506a25d94508c20b864454bb28921848a0c489a7654321075c1838114092411050a0c04a088c061054032007e0ec) a1dZ))
 (a1dU 0x56704847606757653386413245321210a96875243104f7091350cea84620546106e9da1448d013a2215d3c3291a00a50441ab8765324015386035712c864a20b606121ee5950c805680c0d5b43a891a02e70c2986b75234013d4183809441205120c20a109405104882c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3605604764757535461212343210b9768541230a024854f30ca8240740460699e24d490427a0625b3c4a291884c50c2a769845230198a183841403209121090c08a049108a06205402c007e0ad) a1dZ)
 (a1dU 0x23b0b931ba83b132a1b292921a08854c3b2909a0429c017b96a512430914489374cea46280ed890626e99484d02450c1455bb2992083b6181a9876521430812183411209141084c04a209088c064052029007e0cc) a1dZ)
 (a1dU 0x3839832ba33138c121b211a90a18a854c3b21a900b86448a897653142075a884f512ca26480eeca0a269d94c9005de8a0c3d4b289a103b70c29a78652340176a1838214112051090c0c02a089406404a031007e0cc) (a1dN a1dZ
 (a1dU 0x191e0158d808d9d4c91445590c482e1e5950c80669220c4dbb2299084d4302978b645210398a183811403221141084c40a089205084a03102c007e06d) a1dZ)))
 (a1dU 0x184059591c19d4d9d1cd548d0d0848426a1d9508c04c1d00dbb44a892181f7442b78695432012fc88374d0ea86240808a0ae9a1d50c840a6140c3dcb29a100a011819786a5423104002838092051410a0c10a409206084c019007e0eb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x11a1c1c804995d0c99cc54d1054829a5e114c8428a2215cbb4229180cf34418a96745123098a485809441221105090c20a109406085022c01a007e06d) a1dZ)
 (a1dU 0x423b032032b3a1c29ba9a09099128854c3b28921843f444b8967532140706883350eca48620f58906269d94c9042368c0bc54b2289184530d0a987653412086a1838054112211090c0c20a4091060854028407e0cc) a1dZ)
 (a1dU 0x199cc19541d91d8e1154490d048c842a5da150c841d0221544bb29209837118289a6753124073a285809405221141090c20a409106084c018207e06c) (a1dN (a1dN a1dZ
 (a1dU 0x21b1823bb128b18baa2191283b4dc29920854a0c29a6b8345201a94183821441205109090c02a089108c06105204883402a007e04f) a1dZ)
 (a1dU 0x707606576544831763342651523210a8967452310966a05530ec8a64031d540629da4d094425b1224d3b4229900c4724187a963452109683112f14c8a246112460a1ea5950c842240c0d434baa10984b20c2976a84532108f0183821405209141090c109088c06405202a007e12c) a1dZ))
 (a1dU 0xeca08ea90ec06d0ce6ca8628442a642130ed4a64802bca106de1a54850c19c2215bc34aa1900ad244189b675324014c460350d6ea468206e8a1269add4d084088140cb5c3a8a19031418297a865243104b4303809405241120c10a209404c028819007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe60ca0a8e8aca24c88c4264261803441211105088c10a409088846024a03201c007e00e) a1dZ)
 (a1dU 0x180c3283b41922bc0b120b2a9a10984dc3b2918824a1601987a654213091230550ed286a403234522a1da54c8501dc0a14c33d2918a03b20c27869a53410285a1838054112031410a0a409108886205084c007e0cc) a1dZ)
 (a1dU 0x3303b1ab832a2992a12a10991a08b054bc329920840a282a96785342107f049170ed2a84602f94906da61d50c805fc0c853c4b2921883e5182b79685234018142838094412111030a0c20a409108846081c007e0cc) (a1dN a1dZ
 (a1dU 0x1828aba3283239b3b22911a189083d4c32a1900cce241876a94531209c61a1809405221141090c209108c064050830228407e04d) a1dZ))))
 (a1dU 0x1a1195c18815d1921cd6609ccd485048c42a61d9508c405744154c3b2a11808ae881b9876534210196885730eca6840232d1066e1d9490c40511214dc3b2921808a22419ba765234101e0305374eca468023c0606ea1d94c9040778a25cc3b2a1908057142b98765432010ae283730eca86420360342a61d94d0840720644dc3b2a118807f0c29b8765423010fe1838094212110c0c10a2094064050807e1ea) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc486ec4e0ad06eaa2864c682a42172f0c864a21404912dea1940490e858a0dbc5328a1904f50c8a87b65102439b41838094032111050c0c10a2094088464052030807e08d) a1dZ)
 (a1dU 0x547607106556716387164325322410a986753412086e885530eca46802e0d1062e5d9450c823192154c3b2921884450c8a98765324017841838094412111050a0c10a209406025082c007e0ac) a1dZ)
 (a1dU 0x14c09c5818d1d95c4850990d548c42ae5d948c411c4300c3db4a8992035b142ba6795142306f41858214052090c0a109408886405104a030207e06c) (a1dN (a1dN a1dZ
 (a1dU 0x31b2ba031bb22298913288a1905cc33a91820d38142a9687532401a701898414092031050a0c04a089028906205104c034007e04e) a1dZ)
 (a1dU 0x403b32bb428832a22baa189211918854bc329a0904a1601a9876543210822302f50d2a6842105c522a619d4508c1d60a0d3b44aa18904170d09a6875413207581838214112091050c0a4091088462054048807e0cc) a1dZ))
 (a1dU 0xec2c6ea030c10e6e8aca8a48682464214cf12a84602b26106dda61490c0564a40d4c3b2a19082fb302a987654320156860334f0c8a6420838a426de994c90048e940dbd3421a90820e14887b6a52340123a283841409221110c10a088a04c034018407e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3bb1bc1303a932a11ab0a8a1a09054c3b22918851e182ba876452301a4c303350ce8a46214a0512ae19d14c806740a0d4b43aa19085280c8ba6875423019d0183809411241121084c02a109408a06205084c007e0cd) a1dZ)
 (a1dU 0x30093388211bab9bb2aa0919b229085433ca29908400450b87695324106d888336f0ca62481248a066a1d90c49420b8c154c3b291a08406181a9867543210854283805441209121090c08a409106204841c007e0cc) a1dZ)
 (a1dU 0x1d9d9015d5d99519cd4904c8450c81e61a9448c11ee420d5cbb289a013db28178b69521430742285841411209104c08a028906404a03201c007e06c) (a1dN a1dZ
 (a1dU 0x3823ba132821aa32b2090b19a9084c53b289a014da5017a896501432998483809421241103090c109048c060454032028807e04d) a1dZ)))
 (a1dU 0x67855046706744638865343152231120a8769532401504883152eca86420a20c0aa61d950c84143980c53cb2a1908226282a97865432103965032f50ca846209ec5425ea194c9041358a0cc3d3291a082860c4987a6524310506183841421209111084c08a109204c034007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xca06e0ca4ce6eac486a2c286428174ed0a62805490906de61940d086778c0dcc3b21289851c0c8b8697512430974183803411221141088c40a109088846045202c007e08d) a1dZ)
 (a1dU 0x18b2bab23b0438b29a2b1091a190854c3b229908484c108b96a521430906484f374ca4280720c606a61d948d041fa0624b5d4291a083670c27b68a5234016ce183403209141090c08a049108c06405202a007e0cc) a1dZ)
 (a1dU 0xeae80c60cace2b0e68ca6842468421530eca84260e8110a6a19d4904c1bc92154bc3291a083630c4a978652341073a1858114092051210c0c20a0894064051028207e08c) (a1dN a1dZ
 (a1dU 0x1de1809c051955191588c54cd084299e25504c8265a21353c4aa09904c524287b965423019923038094212111050c0c02a409206085402a019007e06d) a1dZ))
 (a1dU 0x1c9995c18c159d19161cc854d108c484269e1914c84150c414d3c3229900aa1881b98764523104f6885730ec8a46029ed1066de1914c841431214dbc3229900a862419a7865432105b030534f0ca86402b60606ea1d94c9041a58a25d43b22990820d142ba87645320141a2838094112210c0c20a109406405081a007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3a83b038b232b29921a0910a985cbc32a0118d3728186a79435210a6c2918214112051090c0c40a089108826204843401a007e04e) a1dZ)
 (a1dU 0xc02ecacf0480ea48c24826aa86624136ed08a6403295805e629914c842340c143d4b2a11883f718187a6945231091e2892f0d4a846210c850a1e9a5148c41b20a0bc354aa099048a0c28769a4523107921838094052111210c0a209408906405084a007e10c) a1dZ)
 (a1dU 0x276403767350572654564131234210b9768521430824885152cea28407098c05ea6194c8502098c153b4c2299083ec0d07a68952314071a1858094052211110c0c20a4090254049028807e0ac) (a1dN a1dZ
 (a1dU 0xd819c1519cd5d5151884490cc842ea1d949040e67940d433ca89a104f20c4a76985204319ae1838114052091210c0c08a029408a064049030407e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLRLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x9008eca0a4c8ec26a46ca84226136f0c8a264141281269e19144c8275500d345ba2989050c48189a7b452130a18283821205141090c10a408886205044c03081a007e08d) a1dZ)
 (a1dU 0x740616506556471765123324432108a7965213048af103750eca8642116180a5eda150c842208a83c34d2990a03c60c2ba6985421037a21838214092050c0a0294088864052049031007e0ac) a1dZ)
 (a1dU 0x19c194d00559c4d5d1048cc859490269e194d0409b9c40dd4bb292188377602798a65413206ce1858214112050c0a089408826405084a031007e06c) (a1dN (a1dN a1dZ
 (a1dU 0xe40c802ae8caca46828a664c218094412111050a0c10a049208c062048834018207e00e) a1dZ)
 (a1dU 0x40ba4282b040bb1b2a311a8b9219084d433a89218483841b8a76514230906902f752c824a60ff0a122e9d94d0481b4140c55b4a0a9183fc1489ab675314206d0283841405209110c10a048886404a03201c007e0cc) a1dZ))
 (a1dU 0xc80c2ef06aaec60ca88e2a2864464c2134cf0a8642051580aa5e194d084089b00d34c3aa189022150298a765423102a6a02f4d30a64820818a09ea2594c90407c940c353caa190826c141678a953421035c1838114212411090849408a06084c031007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xd41941950d9e1d9891450c484c82a5e19484d027a94153cb42892184f5144a8796521034a541838414092051110a0c20a109088846024c034007e06d) a1dZ)
 (a1dU 0x678507350267372564251431364210b87695234107ca88336d0ea28460e98a05ea2594490c2280c254c3b29a10835a181a98675342107b6283811441221105088c08a409206104841c007e0ac) a1dZ)
 (a1dU 0xe0e4ec8c0ea4e86ca8c42a6a82624152f0ca62840ea1209e6a19504c81e18c153c4b2a1180bc7181a896752431078a291811421241109084c40a208826085101c007e08c) (a1dN a1dZ
 (a1dU 0x21809c15d95cdc9559084490cd042ea1d948104e6b140d433ca899204cb0c2a76985302419aa1838114092051210c0c04a029408886404a031007e06d) a1dZ)))
 (a1dU 0x6e0a60cacea86aed08e2c84a2486421530eca48602902406ea19d450c811ca215d43b291a00a354419b786532401436503750ce86a4208a8522e259d4c9004be8a0d4b43aa190820e0d08a7965432102fa1838094211110c0c10a2094064048830407e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc08cc6e0cac6e8a4a28626a8442170d2e8a46034711066d9e114c8427692135cc3aa1180cf0241879b6452310a403058054112031210c0c20a089406405082a019007e08d) a1dZ)
 (a1dU 0x656504702656747262314142353107b96a5124038f44831374ca428611e860aa61d94c9041ed06254b45a91a083900c2769b8532401720183409203141090c04a089208c06405102a007e0ac) a1dZ)
 (a1dU 0x4032a8c032b20ba4398b229219118854c33a9a100b86448b896753124073c885172eca64280e9890a1ee5950c409d38c0c3cd32990a03930c29a786523401744183821441205111088c02a089406105202c007e0cc) (a1dN a1dZ
 (a1dU 0x33b080b839ba32a210a99a9231085434ba980a14bc4418a697503214974483841421209103090c08a109046045402c01a007e04d) a1dZ))
 (a1dU 0x313b9b0329bb20339242989aa212890854bc32a18903288429a876532401519083730cea86420c89142e9da148d040c4220cdd3b2a1180a9a30178b965324106423090f72ca64280bf460a5ea1950c840c48c0dcbc329a1081f10c2b97865324013da183809441221110c04a109405204882c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x9383922bb3aaa3119a30a891845cb3aa0981535141b86a7452130a661838414052091110a0c02a109208846205084c034007e04e) a1dZ)
 (a1dU 0x101a32a34288313ba1b218aba9118854bc32a19083c16019a8764532108a032152f0c86a241140622a61d94490c1cf8c0d4c33a990a03e91419a6875234107d21838114212051090c0a409048a060854049007e0cc) a1dZ)
 (a1dU 0x2670736374606756545413241512308a796521403837103752eca4682107180aa2da5148c41f78a843db5211a80bf20c4698a75321408121858214092050c0a0894088264052049031007e0ac) (a1dN a1dZ
 (a1dU 0xeee6ce8c0a62ca8a84c62684a421530cea026853b8906a25d90c9442748c25433ca918a04ed0c2a76985302419be1838114092051210c0c04a029408886405102a007e08d) a1dZ))))
 (a1dU 0xc80c602ed08a4eacf062246aa486821152eca6482059e406e5da148d040a2a215d43b2921809134418b7965234102ac503712cea2864056050ae259d490c04a68a0c53cb2990a013a0c28a7965432102161838094051210c0c10a2094064048831007e10b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x84194195e0d18498c5511c9484c2a25d9410c4a6e0c0db3cc2909a04e30c2a96875142039aa183805403211141088c40a209088906045202c007e06d) a1dZ)
 (a1dU 0x1a150094194d89dd518c5149884d042e61d9484c1235220cd433aa190844b2509a86753412077a4852f70ca62480eec609e6e1948500e358c0d3c4b2920983cf0c279a86543102872183805403221141090c40a089206105082c007e0ec) a1dZ)
 (a1dU 0x8329ac03923a8c3139a3129208b18543cb289201b8b4818a97651423071e485314cea86240d7050a2699d4d0409c28a0cbc532920983730c27a9865431026ae1838054032211110c0c08a408a061054030807e0cc) (a1dN (a1dN a1dZ
 (a1dU 0xe66c0a8ec2ca64a4e8842261841421203109090c08a049028a06105404843202c007e00f) a1dZ)
 (a1dU 0xcaae4c4e08c6b08e6826462ca84217350ca64280ded10a6ea1948c411b0120c4dd329a10837414297ba65324017342838034052090c0c10a2094064052031018807e08c) a1dZ))
 (a1dU 0x3b0b1b831032a38b4c129aa118a11a884d43b29a1082aa84889a765423102cd083734eca4286078510aea1d948d004ef220cdd3b2a09901dc242ab8765243013b04830f74ca48602cac6066a2d908d441908625cd3b2a19082e90c2b9a765432105ba183809441205120c20a109406085102c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x101b82332bc2229a9a0b0b1129884c53b29a108531502a8976534210a50a0334f0c8a64214c090a6e1d950c80693920c4b5392a1885320c4987a6453201a2e1838094112211050c0c409108a060852034029007e0cd) a1dZ)
 (a1dU 0xe6c02ead002a68eca8a28486446c21530cea684211c210ae25d950c8423824145bd32a118844d29097b6a52431089a291841409221110c10a088a06044c034018207e08c) a1dZ)
 (a1dU 0xa80ace60cacea8e6a2c6446884221750eca28406f9580662da950c481f30a15b54ba129883e00c8ba6795134207181858054112210c0a109408886405084a030207e08c) (a1dN a1dZ
 (a1dU 0x1981941515d8dcd150c84c5088582a25d9410c4a6f0c0d4bc32920984d20c8a789652134098e185805411221141088c40a109088826045202c007e06d) a1dZ)))
 (a1dU 0xc40ac0c28ed04aae2ea82a6868442612d0f4a48602a9e106e1a9d48d00553a40dcc33aa19081b6302b986754320133060370cf4a2684084c90ae19e948d040a7120cb453a8a190213182968a752431029c303805441211108c08a408905202a01c007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4a0ac0c8cea4ea8c8a6224866421350eca86205480a06a2d9d148c428d0a15344ba291884e70c4b87964512309e0185809441221111082c04a109208c06084a034007e08d) a1dZ)
 (a1dU 0x300bb3a82b9abb23a0a8a1921311885cb43a8992040a4819a867521430918609350cea62480e94c066a19d5048c2140a0c4b3d20a99048a0c8a968751432085c1838054112211090c0c40a1088852048434007e0cc) a1dZ)
 (a1dU 0xc0c8ecac8ae0a8eca8a86242464621512cea46280ecd40a6d9e14d0805d6920c4d3b2a10983af182a86974325106c8189811421209141084c089028c06405102a007e08c) (a1dN a1dZ
 (a1dU 0x70621750646547616345453231207b698510324986483821441211109084c10a408886205043021c007e02d) a1dZ))
 (a1dU 0x16305670572847815867252463432110a978653421069e51152f0ca84620c98a0aa5e19508c0567140dcbb429920834a242b97685324015d84834f30ca46820d2860a9e61948d005760c0d44b3a2918834f150b796852431064c2856f2d0a48602b38506de2590c9441a6862533c4a9a1082180c2a678953420142e1838054092111210c0c20a0894089064007e1ab) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1303902a3aaa2b1a0a10989b105d3b49aa09053a24287a96354102a74303811409241121082c40a089048a06205102901c007e04e) a1dZ)
 (a1dU 0x981d40dd49519e1d91518c4d048482a5e19504c0a54120d43cb298920424182b98674532107ec2a1512cea46280ddc50aa259d4d0409d28a0d434ba11a884840c4b96875243107c81858094212111030c0c04a4092089060854007e0ec) a1dZ)
 (a1dU 0xd15d941c805595099c59c8c9114c42ae61950840e18940c55b4a9a10839214298b6a541302860283803441211104c10a208c06084a034018807e06c) (a1dN a1dZ
 (a1dU 0x1cd9419c1d1598c589484d0d084299e25508c427a6024d3c5a289904f624267ab84513029ec303403221141090c20a049108c06405082881a007e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLRL : E19B.Tree :=
  a1dN a1dTRLRLL (a1dU 0xcf0820a70c0e2708eaca8acea648424261530eca8642030700aa61d950c80460e00bcb5c29218808f882796b852430111f1034d370a8462023d20a9a6e1508c0447a40c5d33a9a1080c13028ba67534201182602d4f16a8462023c909a9e2d508c0447920cbd45a9218808f14297a8b52430111e2834412090a0c08a408905103201c007e18a) a1dTRLRLR

set_option maxRecDepth 100000 in
private def a1dTRLRRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xcc0ae0caaec8e86a864228644c21350ec84a261408a22e299d504c82848a0d344ba990a04fb0c2b68975124039b6183805421211141088c02a409088906044c032007e08d) a1dZ)
 (a1dU 0x180ddd955d901d0594d44c911888c42a259d148c421fa815cc33a291883865018b679542301896482f134c8a62410c860a9e619508c41e80c0bc354aa09904490c2a769845231088a1838094052111210c0c209408906405082a007e0ec) a1dZ)
 (a1dU 0xc80cec60cacea8ea64a6226882440f152ca48620d962221eda550c481b88a13cdb52a1180b701418697b5421306de1858054212090c0a1094088864050249032007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x90194119d10850d94d498844c26dda95084c29d1214dbb42a0918537241b7986543210a82303803421205141088c40a209048906085102c01a007e06e) a1dZ)
 (a1dU 0x8c6ecce80c8cb08aea264428a64217152ca86240d6910aea1d950480dc3a20d5cc32920983de242a9b765421037be2838094032110c0c10a2094064052030418807e08c) a1dZ))
 (a1dU 0x2b3398322b1c1b43bc2289922a109084d433a1a908303848a967853241044508372ed0a864209f51066e9d94850c18218155c3b299200a9730197b865341205fa3052f70ca68402be860629add148c413c068543cb2a18901f10c2ba7865423012de183805441221108c20a109405104882c007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe20a80ca8e2d0e6c264ae8a44621730cea842613f4906e25d91448c27e8c0d44bb2a109852c0c2a9876543210a261838054112091410a0c40a209108886045202c007e08d) a1dZ)
 (a1dU 0x323383282b3b3a2baa2a18909191885c4b3a9a0904925028a769524301926490f134ca86420fb4641e269948c501dc8c13c4d329a100b6a181986a754230185a183841421211109084c029108a06085402c007e0cc) a1dZ)
 (a1dU 0x80651727846057661442135312543079a8651234076e304f12d4a84260eb850a1e5a948d005df0a0c3b54a91a0837e0c47a6895124306a61858094052111210c0a409028a060854049007e0ac) (a1dN a1dZ
 (a1dU 0x626302403564651453512463210a769852143097f803421209141090c04a109208c064050828418207e02d) a1dZ)))
 (a1dU 0x66377056406537265854252413124310a978651423043088572f0ca48620489106629d94d04811318154c3b291a08224301a9786532410442485530cea8462087c9069e61948d0410e0c0d3b4c21298820c0c8a87965234103f6183821441211105088c10a089405202c007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc0820e6cace68ae4a826c6a844216d2f0a8624148510ae619d144c0a76a20c4dbb2a109851f302968a7354201a2e1918094112411050a0c20a109405024c032028807e08d) a1dZ)
 (a1dU 0x2746057375607256545146332142109b876524130868604f152ca246810c4609e2699490c05d90c0c4b53a192884450c4896a7542301722183841409211121084c02a089105404a02c007e0ac) a1dZ)
 (a1dU 0x1840499408d915dcd10d498d508441e62994d0481c944143cd32a1081b9d881a78b65314027201838114092210c0a0294088864052048431007e06c) (a1dN a1dZ
 (a1dU 0x72858204765047665465311433221098a67453210969085314ce8a64032d2106ea1d950c8425a2415d43b2a1900cb44819ba6745321096c605374ce8a64032d8c066da1cd094425c86254c3b2a190843b0c2a9876543201876183811441209120c08a208c05104a034029007e12c) a1dZ))
 (a1dU 0x103b39ac38132ac324c21ab21898909054c3b2990a0307602a98765432015e8c03530eca64820ce090aa5da1508c417b920d3cc32921881dd181a896745321037a2a1314eca826409d050aa259d4d08408c8a0d434ba992083120c4a789653421040e1838094212111050c0a4092089060854007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7403706536645142363122415087ba6420513a66309803409241121084c40a109048886025102a01c007e02e) a1dZ)
 (a1dU 0x182181959d559d2051d504c890cc482de2594490c24f241454bb299200c842449b8675241308f6485134eca8640307450625e99490c420b06443cd32990a03af0c28a79652340176c1838114412051090a0c02a088c061052034007e0ec) a1dZ)
 (a1dU 0x30328323b2b1abc29a22989190892053cc329890240f4818a967514320818485314ec864a02fe0512629d948c501f20a144d3b2a11883f70d089a7652340180a1838094212111050c0c40a2089060250834007e0cc) (a1dN a1dZ
 (a1dU 0x1d9c410d940d9d515908c8d144482e5e194050ca73220c54bb281920ceb301798a65214309d4189821441209103090c08a049405104843202c007e06d) a1dZ))))
 (a1dU 0x1941cd459c1d205cd9950490d148c842a61d950c804a0500dc3b5299200939441ba68754321027e5034f70ca428604f860a1ae5d4d0840870c0cbc352a099013a1429786a54231026a2838092111410a0c04a409206084c019007e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xa0e60e8ce8ca6ae4c6822a84624170f2c8a2641435241ae5e148c41289120bcd34289a104ed14498a675321409ec2858054412111090a0c08a408906205043021c007e08d) a1dZ)
 (a1dU 0x2383b09832abb23988a9911a213083cc53210a98468884a897653412076b103572eca468211a980626da95048c2248a844db3a891a03ba1419ba7653142078c1838214112050c0a0894088464052048831007e0cc) a1dZ)
 (a1dU 0xca0aec80c6ce8a6ae2648864a4220f36d4a62480e3450a5eda9508c05c38a0bcdc52a189036d0c287b9a5431026b21838034052210c0a109408886405104a030807e08c) (a1dN (a1dN a1dZ
 (a1dU 0x4b83403b32aa1209b0aa1991085c3cb22989053f281b7869543210a7e2838114052091410a0c20a409088846104c032019007e04e) a1dZ)
 (a1dU 0xce0a60b08eeac9062ca8624c468241370cea8462129c90a6e19d484c124e120dcc3b2a0901ca3181a9867532410894289730eca6248115850ae61d94c4811c08a0d4b43a291884470d0a9687524103728183803421241109090c08a209048c061054007e10c) a1dZ))
 (a1dU 0x42873657065445869327513642132109b876524310659403730cea68420bf110aea1d950c80558a20c3dcb2a1900ae0181a9b6745321041c2a1730cea6482084c50ae619d4c90048f8a0dd343a1298820a0c89b68753240126c1838212111050c0c10a0894064052048807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x67074065357646135247142532109b786510324a205034f6d0a20649440506e5e1904d482830625bcc320992852b0c2b76985341209881838034052091210c0c08a049408a064049031007e0ad) a1dZ)
 (a1dU 0x8c0c28a8ec60e62ae42eac664a8421730eca86421230c0ae259d508c4245980d43b4a29188400242a96784532107fe4834f12ca8642100060a9a61d508c41ff8c0d3b4c2a190848c0c2a6789542310916183805441221111088c10a089408a05202c007e10c) a1dZ)
 (a1dU 0x3b2018b3a828a9bb2a289923111a084dd3b2a188139c2818ab67543120738285841411221104c20a108826084c034018807e04c) (a1dN a1dZ
 (a1dU 0x400b32832abb30ba8a191219920854c3b2a19084dc601986a7421350990185805421209141090a409108a06045084c030207e04d) a1dZ)))
 (a1dU 0x432bb80b28398b32a2c218a2991a1108544b3a9a090218442a897653420138888352f0ca48620a84a22a5e19490c414f940d4b43a990a0274242a98675432104a04834f30ca48620a706069e5a1508c41430a8544bb2a1188294142a7968532410500283809421241105090c40a109206081c007e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1d8dd1c580561159054c94c84990269e194904c2931244c5bb2a1890519150978a6432150a321858054092111210c0c20a4091088260454030807e06d) a1dZ)
 (a1dU 0x503206557646437872643211542310b98765132408c6a04f12d4a24680db850a5e1a9508c05b90a0bc354a899203c40c2a76895432016a81838414052111090a0c029108886204c034007e0ac) a1dZ)
 (a1dU 0x4ee8e6a84e06e2ca88ac626a4c421530eca28460eb700a6dda14d0409d6120cc5bb219288362184b87965312047561834092211110c0c10a0294088864052028407e08c) (a1dN a1dZ
 (a1dU 0x19c19c1951d8dd5850d49508c84429eda150c086668a0db4bc2891a04c80c2a7986521403984183805403221141088c08a409208906044c031007e06d) a1dZ))
 (a1dU 0x50caaeced0860ca9046e6a28846224152f0ca84620d3f00aa5e19508c05a7e00cdbc32a11883492429b78654230169248352f0ca84620d1460aa5e19508c05a28c0c55b39a920834c144b9876543210410285730eca864028205062de990d4841a606454bc32291882080c2a97864523014101834112211090c0c08a109408a064052007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xb83882b1bb292a31b18a120905cbb5229908538241879a6452310a70303803409241121084c40a109048a06205102881c007e04e) a1dZ)
 (a1dU 0x8c0a60af0cc8af0e68ac462862424136d0ea64821290912e59e150c40a4e920d43cb29a108497188a7896521304844303530cea86403280542e25d948d0062d0a0d434ba91a084a60c2b86975143028dc1838034112091210c0c20a4090889060454007e10c) a1dZ)
 (a1dU 0xe6c6e40ca064ce8ca8a4828c226a41152ce8a6420fb6142e69d90d4805f6a4455cbb28a101c2a28189b67541230854285841409211104c20a088826404903201c007e08c) (a1dN a1dZ
 (a1dU 0xc0c809194dd9d5159048518d48425ee191448c27aa81354bc2a10984f6242976a85412039ee1838094112211050c0c029408a064052031028807e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLRRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x820ca0e88ce6ea2c62a48a4642c1570cea628413fc912dea194810c6880c0dc4bb2a09904fa0d0b97865132409f6185805421209141082c40a209088906045102c007e08d) a1dZ)
 (a1dU 0x20b983c032b9a34232b09a92a111885c4b3a918a045a442a987654230170a883172eca24861180a0a26dd9094c06258a453c4b2992083e10c29a7865324018b81838094112051410a0c20a409106024c030807e0cc) a1dZ)
 (a1dU 0x6401636065674573151322344251087a965341026ff102f16d28a4602df8541e2da544d081bd8a1343cd291a0836f0c286a9b5342016cc1838214052110c0a0294088864052049030807e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x1302b8232a31298b2219090a984db3c228990538241a78b6543120a72303803421241105090c40a089208846105082a01c007e04e) a1dZ)
 (a1dU 0x1c1941195c4dd95219cd5908904c482a61d9484c1256220cd43b2a18904ab28289a67514320838285314cea28604efc505e629914c842018683c4d321a90848d0c8a89765321406be1858054112211030c0c20a1094064048830807e0ec) a1dZ))
 (a1dU 0x1d85cd981d14055d95158d48d0508c84299e614c9004c5c40dbb44a9920098b441ba8764523105bc621530cea86420c20c0aa619d50c804bc180cdbb5291a0090724187ba652340120e3038414092110a0c10a089205402c018407e0eb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe6ccf0280e8ac6aca6488a24462152f0c84a6214646226e1d94c5082770c0dcc33a29908525150a9687423510a3e1898094112051210c0c20a4090489060854048207e08d) a1dZ)
 (a1dU 0xdd581c4195059e18d4591490c88c42a619d504c822d22154c3b29a100c0a4419b876523410920489370cea48260e9890a1ea5950c8064c0c84bc532918a04280c29a7865324018ec1838114412051090a0c20a089406025102c007e0ec) a1dZ)
 (a1dU 0x57547263760654572342112365410a89765412307a9804f734ca46802f24a11e2da545080de98a0c5cd321a9083d20c8a87695314027a21834112091210c0c02a109408886404a030407e0ac) (a1dN a1dZ
 (a1dU 0x7026071476657255234641353210b76985213049b08838054212111090c0c10a2094064048830218407e02d) a1dZ)))
 (a1dU 0xc8eac80e30cae30aec8a2a4648664212f50ca64802976406e1da5448d01032215c3b4aa190099e4418a6975342104b850370cf4a2468096c90ae5da948d040d5920d3dcb22990820919086a975432012763038094411050a0c20a109406082c019007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x14145c99941c5951c50c918cd4842629d94108c692280b54c3a809a1522241867a94125309d8189809421241103090c109048c060854032028407e06d) a1dZ)
 (a1dU 0x67364706203682775421545134321097a685123048fd0836f52ca246811f520aae19d0d48062092443dd329a0903c4182a7b965214037aa303841405209110c02a108886405202a01c007e0ac) a1dZ)
 (a1dU 0x180c960981d1515d9cd508c5850c482a1a5d448d01bc24153cc329218839a18298a675243016f6283821441209111084c08a408906205021c007e06c) (a1dN a1dZ
 (a1dU 0x21832823339a2a3b18a9229090985d3b42a09814c1241a869750123497c183821409203141090c40a109088846045202c007e04d) a1dZ))
 (a1dU 0x1e15cd8c09c41d8995190c990d14544825e1a9490c41a2424543b4aa11882eb841b87a65423106889216f12ca48620bad2062e99d0c9441a098245d33a992082e73028ba6753241055a60370f4ca86420cfca0ae1e9950c80527140cbc3529a10833f1429786a53420149c283805441221108c10a408884a03101c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x71706565771551432624332410a8697402351a68185805421209141090c02a409108a06045084c030207e02e) a1dZ)
 (a1dU 0x65573674064577843413221653210789a654310281f1036f52ca6428102d109ee2594d08060192443dd32a099037514297ba65314028502838114052090c0c02a2094064052031018807e0ac) a1dZ)
 (a1dU 0x302bb3a8312a344392122988a199085c3cb2a10984244819b876543120824483314cea6248108050a62d9d50c841d50a0cc53b21a8903fc0c889a76543210786183811421241105088c04a088c061054032007e0cc) (a1dN a1dZ
 (a1dU 0x303a39b3a821b2a0a9b9131a09084bdc329009a4d35018b9765412309e04a1821409211141082c049088c064051032028407e04d) a1dZ))))
 (a1dU 0x68065056576465733847342112432109a8765234013b520374d0ea846206f5142e619d490c40cb220c5bcb28a1901e1282ab7865234013c0503172ce84a620744522e259d4c9040e00a0c53cb2a10981d50c28a79654320139c1838094211110c0c10a0494064048832007e12b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc0ae0a8cace2ea8468a2c86246414f70c8a624146940a9ee1914840e8ca80bdcc329a108517248798b6452103a30183811403221141084c409088a06085203102c007e08d) a1dZ)
 (a1dU 0xe0e6e8c0aec4ca8ce6ca268284642152ed0a846210e910a9e619094c42278c44c53b29892040818289a6752134086a285809405221141090c10a409206084c018207e08c) a1dZ)
 (a1dU 0xea6048cea0cae46a8cc24862a84621752d0a84206dfd1066e2994c5081cd14145cd3298a0139328189ba6512340732305805441203120c20a109406084902c018807e08c) (a1dN (a1dN a1dZ
 (a1dU 0x765607564365212415143320897b6534102a90183811441221105088c08a049208c06025104a034029007e02f) a1dZ)
 (a1dU 0x460560578443576873532614312120a986743521094a49172d0ea248072849069e25944c9024a8c153c4b28a101cab181a8976423510922289512eca24860ef450aa25d9448c11b58a0dc3cb29a1084250c2b86975421037a81838034052111090c0c08a409108a062054007e12c) a1dZ))
 (a1dU 0x1c551dd941951205a61cd90944c8c842a619d50c84092c20dcbb4290a1813d442ba786524301234883570eca68402588c061ee594d08059a0c0dcbc3290a183360c2986b7523401320183811441205120c20a089405104882c007e0eb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6e0e80ecc6ca2c4a84a8662241841409211103084c20a049088826405102a01c007e00e) a1dZ)
 (a1dU 0xc0260caace8ecb02e6a826448c6241530ec84a62127d222de619484d024f241454bb291a00c752448b96753214090a485316eca84621280542269d94d0806350a0c3cd32a10984710c28a796524301932183821441205109090c02a088c061052034007e10c) a1dZ)
 (a1dU 0xa00dc14d955d88dd9590490450c8269da15048c1fe42144d33a29180bef841b8a675423107f4a0316f2c8a4621010a126e9d914c80601940d4bdb2a09183fe0c26b9a84532017e8183841421209110c109208886044c03402a007e0ec) (a1dN a1dZ
 (a1dU 0x15805c1d55d191cd18c4948c50982e5da1484c1270120dcbb42289904c80d0b896742531098a191841411221103088c20a109088846045402c007e06d) a1dZ)))
 (a1dU 0x67236806537460267785413544251210a97865231405b7085350eca4680271e106e5da14c50816ca215cc3b291a009954418ba7653240153a603516eca46820b606125ea1950c8416b0c0d43cb2299082780d0b97865423012dc183809441221110c20a109405044882c007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1b033b2aa029a3120a9a0891b1034c55aa19085130c2876ba543201a261838034211110c0a409088a060454049032028807e04d) a1dZ)
 (a1dU 0xdc148099955d91e0d9484d0450c8262d9d508c4248c80dbcb4229908453442b9a675423017e088356f2c6a482123ca126e9d950c80646940c4bb52a18904870c26b8a95432017a4183821441111088c10a089406044a03202c007e0ec) a1dZ)
 (a1dU 0x11c5d8c1d41859519cc994c514c8842ea6194d0481dc2414dd4328a101bb2281a8b6752410376e283803441211120c10a208c060848434018807e06c) (a1dN a1dZ
 (a1dU 0x21b2829b2033bb3092891a2129833c5d2a11884ca0c2987ba4532019941834212051090c0c02a409108a054049032028807e04d) a1dZ))
 (a1dU 0x3b201b2bb02bbb1b2a2918a1089a1055cbb28918235328189b675213406a6285841421209104c08a108826404903201c007e04c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b01b8329932a89b210a1a290844bb59a2900d3f241a79b6435210a7e3058094212031110c0c04a409208906105402a018807e04e) a1dZ)
 (a1dU 0x303932b821429c23b19a2890b219084d43b2a19084a7601a98764251308a6311350eca64820e086066a19d44d081ea8a0c4b3d2290984490d0a96875421307261838114212091050c0a2094088464050849007e0cc) a1dZ)
 (a1dU 0xcec80ecca6e0ea6ca8a2846642842150cf2a642810dd10a9e25950c8421a8c14bc532a1180be8181986a751324070e1858094052111210c0c20a4091054048228807e08c) (a1dN a1dZ
 (a1dU 0xc08e0b0ae4caec8a82462c66482172f0ca64821411112a5e195048c263a20c53cb2a190850128198a765423109ec283821441211109084c04a409106084a03201c007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRLRR : E19B.Tree :=
  a1dN a1dTRLRRL (a1dU 0x1c55101e1815c5952119505cd8894c84c262dd9508c406e4814c5bb2a11808dc901796a85432101cd120f2d50a8642021e209e5aa150c80443c40d5c3b29a1080e6608ab87653421010ec05570eca6840221d806da6a150c8406e2415b4d42a19008dc4816b78a5234101b8484d6f14a468023709065ee2948d040730a24bdc5291a0808714297b8a52340110e283809441090a408a06205083101c007e1ea) a1dTRLRRR

set_option maxRecDepth 100000 in
private def a1dTRLR : E19B.Tree :=
  a1dN a1dTRLRL (a1dU 0x3a031232ba839b33c21c392a8919a090854c33aa19080d2a02a98675432011a5403730eca684202b520ae61d94d080456a40d5bb429920807a242ab7685324010f4483314eca6482017860a629d94c90042f0c0dc533aa11880ca142b8a6754230119428350d2ea8642011c342de5a148d0403a86254c33a9a10802d0c2a986753420105a1838092211110c0c20a4089060854007e1ca) a1dTRLRR

set_option maxRecDepth 100000 in
private def a1dTRL : E19B.Tree :=
  a1dN a1dTRLL (a1dU 0x726188476307265873136873154542210a89675423100e3085512cea846021c6106e61d9490c4038a415cc3b2921808714818ab67543210080605156cea86402100c06ae19d4c90403492155c33a9920086924198b765234100d2305316eca468021a4606a61d90c94403a86254c3b2a19080730c2a98765432010e6183841409221110c10a088a05402c007e1aa) a1dTRLR

set_option maxRecDepth 100000 in
private def a1dTRRLLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x32b383a032babb212a0989a118905434baa09185054429a7864512309c44858114212091050c0c08a209406405102821a007e04d) a1dZ)
 (a1dU 0x47051560656754172613523442310798a6421530865109512eca68240ee2206ea59d44c901deb00d45b3a91a08439141ab9675324107a21838114052210c0a0894088464052048831007e0ac) a1dZ)
 (a1dU 0x20e206aae6c8ceb0ceac8468644221530cea84206d7140669a1d4904c1ae141453b4a91882358141a86795321406b01858214112051030c0c409088906084a034007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x99915c195c994590d08c4c94422add95004ca9f0a0cc3d321a89053f0c8986b7451203a66183809411241121084c02a109408a06205044c030807e06e) a1dZ)
 (a1dU 0x9d9415181cc9e0d9505950cd084842e59e148500e0d220c53cb28a1904ac28297a865341206fe304f134ca8620506c6069e5a150c806468a843d34aa189040b14279a685431026f62838054032111210c0c20a0894064049018807e0ec) a1dZ))
 (a1dU 0xbb1829bc1bab032a420ba921b209090543cb2a19082e54818a976521430460605530eca86420730c06a5e194c50816c92154c33a91a0819524198a6742351050c289512eca2864081850a6299d48d040ba0a0d3c4b2a19082e40d0a87965342105821838094212111050c0c40a2089050834007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4304706567437546135254212310ba876453102a025034f6d0a8264135050ade9a150840e7a8a0d4bb42289904f70c2b69785413029e01838034052111410a0c20a409108886084c032007e0ad) a1dZ)
 (a1dU 0x3b03ab1b009c1a3c299a2930a291085434ba92188490288b86795423019204a14d30ea6482118860ada25d4d0806068c0d343caa190840d142b69785234018c4283841403211121088c04a209088906401c007e0cc) a1dZ)
 (a1dU 0x706571667130564734425313124520b8976514230778a04f30d4a26840dc450a5e1a950c805dd0a0cbb4521a9083650c87a68954321075e1858414052111090a0c109028886204c034007e0ac) (a1dN a1dZ
 (a1dU 0x400ba333c032b8a289a121191a8855c3b2892184d3601876a94152309a41918114092211050c0a4092088861054048430207e04d) a1dZ)))
 (a1dU 0x1d881c59d201cc9995160d4c510c94842a1e594d0804fc440dd433a891a01f7602b98675342013ecc0374ed0a684205b09061ae5d490c04e00c0dbcb4211a881f514486a7b5432103e82838094212110c0a2094089064050818407e0eb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x36065067437675214526245331109a786543201a3a503516ce8a246132450a5e9a114480e740a0d433caa189051c0c2a68794512039e61838034412111090a0c04a089208c062049034007e0ad) a1dZ)
 (a1dU 0xce8a0c80ca8ea70ac66a82424c6421530eca264810e910a2a59d44d0821992154c3b2a19084020d0a987652341089e1898114212091050c0c08a2094064051028207e08c) a1dZ)
 (a1dU 0x11c059d41955d91c8544d88d108c42a5e1950840dcfc40dd433a8921839e602ab7695412037361838114092210c0a0294088864052049030407e06c) (a1dN (a1dN a1dZ
 (a1dU 0x764504576213645413632210ab786523410a941898054412091110a0c08a109208c062050449034028207e02f) a1dZ)
 (a1dU 0xcec60d00ca8c6aee8aa26848424621530cea264812d540aa619d450c822f280cd343a98a104b52849a6875412308bc50312ed486a4212c8522a619d44d082388a0cc33d2298904b20d09a6875312408e21838214112091050c0c4091088862048434007e10c) a1dZ))
 (a1dU 0x103a22b9bac230132b41bab1a08991085cbc32a1180b0e601a98765241305f8485350eca84620b8c9061e6994c8501220c143d4b2a118812818198a7653124040c285314eca486206785065a29d0d484106064543cb2a190813d0c2976a85432102701838054112211090c0a1094088864052007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2c06a0a62c4cace682846482a18034092411110a0c40a089208846045022901c007e00e) a1dZ)
 (a1dU 0x376065056675648547124543213210a798654321091b0a17134ca6824108520a2ea5948c41244920bcdd32891a042a14297ba6523401726283803405211140c20a088c064051032018807e0ac) a1dZ)
 (a1dU 0xe80cac60acb0e8ce64a62268824410f6d2a68241020509e6da9508c06030a0d5b43a9a100bfd0c886a7b5421306da1858054112210c0a109408886405024a030807e08c) (a1dN a1dZ
 (a1dU 0x13b103283239ab198ab220a9910854bc32809a14e14417a968503241978483821441209103090c08a109406045202c018407e04d) a1dZ))))
 (a1dU 0x39b01a93b82a12431b2a433aa0a93099084c3d32a19080f3882987a65432011e71034f16ca4682034520a9e2d948d00468a40db3cc29a1080eb448b976854321013c88572ed0a86402279105eae19490c40461813d5c329218088c3017a6895324100c4484f4d12a648021889065e9a10c9440718a243db4a9a10804a14287b695342010942838094112410a0c40a205083101c007e1ca) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4c8aecae0cb04eaac68228464621370eca8642143c906e25d948d042868a25c3cb2289904f50d0b87964153209d01918214092111050c0c10a4090888462054030207e08d) a1dZ)
 (a1dU 0x331b832822bab2439b2a1890921188453b4a918a03bc2429a7685241038c648330f4ca6842110c62229e594c8501df0c153b44a9a09036a0c27869a524103872183805441203121090c109408886205082c007e0cc) a1dZ)
 (a1dU 0x667065406357642723524313214150a869753241070250572f0ca64802e0ca06a59e148d041b59215bc4b292180b85181a697854231070c2a1809421241111082c40a049208906081c007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x398388320b328b12a2ba11909845b3ca98210d38244a6b97534021a70311803441209105090c10a409088846025202a01c007e04e) a1dZ)
 (a1dU 0x4eac0caca4e0a688e6286ca684422152d0ea842612b920aa5a1d14c80649a40cdc3b2a1180c15301a78693425108082890f2d4a826411a050a9e1a5148c41b28a0bc354aa09904170c2a768954231082c1838094052111210c0c40a208905084a034007e10c) a1dZ))
 (a1dU 0x333a833833aa2bc18c239a29909891205cc3b2a1890326482b987654321064a903370cea46820c8c906a61d9484d01820c154c3b2a11881d918189a6752431063e291350cea6482088c506a5e19148c41430684d3c32992081d70c4a97865423102ea183809421241111084c10a208c060854007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7305706574166346432524511320a9768451320a4a4856f30ca8264149460a9da61148c068a86253b4c2299084ca0c2b78964512039d41838054212091110c0c08a409208906025402a007e0ad) a1dZ)
 (a1dU 0x41d559c1599cd0e05d8c9504c90842e5e1948500e4aa40cd433a9a09045624289a76512430868285314eca24806f345066a1d950c8062086843d4b2a18903720c279a86542103722183805403221141090c20a088c064050831007e0ec) a1dZ)
 (a1dU 0xeaacec8c6e0ea6ca868242486a421512cea28460f7700a9ee594c5009ee0c0c5cb5211a883da0c4a87965341026da183409221141090c02a089108c064052028407e08c) (a1dN a1dZ
 (a1dU 0x1dd880c4159cd9511894d4c5d0482a1da55004ca6ca20bdcb420a9904d22489a8675140329b04838414092111030a0c04a089106405202841c007e06d) a1dZ)))
 (a1dU 0x1776370381473538665445232156210a7986512430473205512eca8640278a406e1da94c90053ea20c4b53a91a082782849a6b75342104ec50312cf68a64209f0942ad9e5490c050c920c3d4b28a11827018287a965342103383038094111210c0c04a2094064028819007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x19819c1cd59d11d9148c4548d0842a5e194048d292140dc533a91a0851a144b97864153209ca191841409211121082c10a209088846044c034007e06d) a1dZ)
 (a1dU 0x76337407306267565451426125431097a685231049070836f34ca6428120520a6e99d508c05fa9283c5cb2989203e2182a7b96542103826303841405211120c02a208906085402c018807e0ac) a1dZ)
 (a1dU 0x385605106547613675164524322310a89675314206f0885530eca68402e211066e1d94904c1c49214bc532918a039a0c29a7865234016c0183811441205121088c20a089406025102c007e0ac) (a1dN a1dZ
 (a1dU 0x81c9d9cd41459514d9c518c50882ea1d9504c8264b014c5bb2a0901cc8141897b645120398e183811403221141084a409088a06085204c031007e06d) a1dZ))
 (a1dU 0x819541c918d1d21d9e14d194c4c48482a25d948c501a5281544bb29a100b2f501a978642531069051152f0ca48620874a06a61d94c9041a112154c33aa190824f241a79684532106922a1314eca46820bf050aa259d490c41588a0d344ba992083440c4a78965342104941838094212111050c0c4092089060834007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6e0c806cecea24a8ca846264218414052111090a0c08a049208906205402c018207e00e) a1dZ)
 (a1dU 0x1c1940995c51d96099d1588cc8504c2a61d90d480633224544bb2891823d74419a876543120946505134cea268411a450a6299d44d009e68a0d4c3b229900c460d0a89765231406fe1858054112211030c0c20a0894064048831007e0ec) a1dZ)
 (a1dU 0xbb201aa83c0b1bb2a2b12189921085c33ca918a041c4429a68752340184a5032f50ca64820fdc611ea2594c8502088c153cb42291883f01507a8695312407c22858094052111210c0c20a0294064048819007e0cc) (a1dN a1dZ
 (a1dU 0x393a01883a32b9b311a2a89b2108533cc289201ccc44187a695243109e62918054212091110c0c10a2094064048830218407e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRLLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4c1581959cd1d0590d4850948c42a5e194048d285940d45b3a91a084f5144b89764253109ec191821409211141082c10a409088846044c032007e06d) a1dZ)
 (a1dU 0xe80acc40cab0e8ce44a6226882641750eca6842115580aa2da5450c0a1c8a0b5d43a9a100be00c886a7b5321407a21858214112050c0a109408886405024a030807e08c) a1dZ)
 (a1dU 0x15dd4d9dd881951d150c5850c94841ee5a95084c1af12154dc32a0901b741818b97a5342016da1834112091050c0c02a2094088864052029007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x1d81951c1511848d9514c84c8426e9d944810e9c9814dd3b28901a53b301b67a8423501a82189841409221103084c10a089048825204c034029007e06e) a1dZ)
 (a1dU 0x2e6c0ca0ac8ca268aea84e62846421512ec8a26412b540aa61d9148c0642280cd3b4229900bfa241987a64521307f83050f52ca86420fbc6065daa14d0842020644bb5422891848a0c2976a84532106c2183821405211141088c109088c06405202a007e10c) a1dZ))
 (a1dU 0x102e240cac4ae70e90a8cc86468a242152f0ca68240a5210a6a1d9508c0493420dd33c2a19081b14419ba765324012d06032f50ca84260c3460a1ee5950c841860c0d435ba892181a70c2a86b7523401348183821441209110c04a109405204882c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2c0ea0ca8ae2acea84c62864642174ed0a684213e4922a619d48d00666920dc4bb2a189050e190a6879521043a221838414092031110a0c20a109088846045402c007e08d) a1dZ)
 (a1dU 0x823bab322b838a322b21a90919188544bb21a900c4b5088a6795421308c448514cf2a64208e9890629e5948c5023b0c15433caa18903e60c27869a5421038b8183805441203121090c209408886085102c007e0cc) a1dZ)
 (a1dU 0x26747534720367645451313526210a8976512430795804f74d2846a02f249125ee19094c41e40c4545bb2989023c7181b86a752340178c1834112211090c0c02a0894089064052028407e0ac) (a1dN a1dZ
 (a1dU 0x5567021064657242734641353210b67895240139aa8838094052111210c0c10a2094064048830218407e02d) a1dZ)))
 (a1dU 0x19c9d181cc58049dcd5950550d4c9084269da1484d011ed0154c3b2a1900a3ca01b786954320147688374d0ea68420484a06dea194d0841068c44b55ba921881fe1819786a534201450283809221141090c10a409206084c018407e0eb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1819119c194d15ccd5048494c8582a19e5508c42782213d344aa09185142428b9674513029a44838114092211050c0c20a029406405102881a007e06d) a1dZ)
 (a1dU 0x212a0bb3ab0229232a8b19938a1185c4b3a29180c79c10ab7965214308e2504f752ca826051c0a0626da9490c063c0a44b53c211a884720c47ba9654310278c1834092031110c0c10a089408846404a032007e0cc) a1dZ)
 (a1dU 0xcea80c26eca0ca8ae22a86464c482170d2ea82640e1520a2e59d450c81d31814c533a99200ba4141a8697532401742183809441211121084c02a208c051048834007e08c) (a1dN a1dZ
 (a1dU 0x282b1ba030b2bb29339a09a291085cbc32882194ba4417a8965201439764838114412091030a0c08a049406105202c018407e04d) a1dZ))
 (a1dU 0x181955c80d1c5a1c90615d054c8c85902a619d5084c19322154c33aa190818e4419a8765234015aa503152eca64820ce860a629d94d08414f0c0c4d33a90a1824614298a675342103d028352ed0a86420830342a59e14c90415406254c33a892181450c2a9876543210288183809405221141090c20a409106084c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x66065063543454132342121560a7986450231a6a303811421241109084c40a049208826085102a01c007e02e) a1dZ)
 (a1dU 0x30656761874075374541526312243079a865123407c4304f12d4a84260f0c50a1e5a948d005b40a0c3b54a91a083fb0c47a6895132406e81858094052211110c0a409028a060854049007e0ac) a1dZ)
 (a1dU 0x460646506367457431325532421108a796524103833103750eca6842106180aa2da514c8420b0a83c5b5212980bf40c8a68b754213078c1858214112050c0a1094088864052048230807e0ac) (a1dN a1dZ
 (a1dU 0x18dc8194109198d054858d0c944299e25508c4273e023544da29081ced24178ab94521309da305421203141090c04a209108c06405082881a007e06d) a1dZ))))
 (a1dU 0xc062eb0c4082eaac7304ea24868c4621512eca6824056d10aa25d94d080497220d4bc3292188131281a967853214027a485530cea684204689069e619490c40b10c0d44bb2a118815f142a89675324102b82838094112411050a0c40a109206081c007e10b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x98dc10c1d49a1d05914d49048c429e2591484c271a20c53cb2a11884c928198a765423109e42838414112091050a0c08a049206204c034019007e06d) a1dZ)
 (a1dU 0x3812032bb29bb094233219298a90a05cc3b2a091845a442a98765243016d688314f2ca624811b4a0a269d914c806210a853c4b298a103e20c2897a65324018ca1838114212051090c0c40a0892060249034007e0cc) a1dZ)
 (a1dU 0x1043726675302716546524315243108a76954213070648514ed2a84206e2090629e595084c1bf8c14c353a990a035b0c2786a95241036e41838054212031110c0c109408886405082a007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0xec106062a8ca24ac6a864e842136f0ca86421514a0a6de1950c806a2140d3db41a2908545142a7b68345201a882838054212111090c0c40a209108886084903401a007e08e) a1dZ)
 (a1dU 0xca10c6e4c8ea508ea6824248ac6217152ca68240e3510aea25950c409c6a20d5cc32990a0358242a9b865231046b02838094032050c0c20a1094064051032018807e08c) a1dZ))
 (a1dU 0x46d080ca8b0ecae4708ea82c2466421350cea46820a5210a69e19490c0540420dcb3c29a1009514419b78652340153e5032f56ca68420b406062ad9d50c841068a84dc33a909a01b6142a8b67532401206283841411209120c20a109046404881c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xb9303903ab3b2a2b211a099a9085c4bb29a108530448a9786541230a3088316f2c6a48214c09126a1d91484c28c120bc5d32a109853118287a96543210a3c303821441211109084c04a089406205102c01a007e0cd) a1dZ)
 (a1dU 0x602565063745743872345211642130b986753214093ac054f30ca426810b060a2a59d4c9006430a0c534baa118844e0d08a6975243107d8191811421241109084a209408886105024c007e0ac) a1dZ)
 (a1dU 0x3b233a81280928bb2a10a9a18b1a104dd3b291a00b8d2818ab6752341071a285809411241104c40a108826084a03201c007e04c) (a1dN a1dZ
 (a1dU 0x3bb203b2b822b2a2a18909191b085c4bb2921884d144879b865013249b8603809421211141082c04a409205104c030428807e04d) a1dZ)))
 (a1dU 0x333a81a342831bb39c3aa1a8a10a110853b4c2a09182ab442a67895324014fc88352f0ca46820a64a0669da114c840eb9284d433a89920221242a97685342103924834f30ca46820aa86129e61948d041530c0cc533a892182a4142a896754231051c283841411221105088c08a109206401c007e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe60eccaa60a88c482a862246c40f6d308a462149e8129ae6150c84293a84344d5aa11885210c2867ba543201a421838032211110c0c409088a060452049034028807e08d) a1dZ)
 (a1dU 0x734586570653855766124312423108976a53214091108572ed4a6420906d1066e2994c90421414145bd3292180c2a281a8b765243107e2311811441203120c20a049406084902c018807e0ac) a1dZ)
 (a1dU 0x59941c411d91cdcd4c9510c498842ae5a14904c1d89213cdc32a1081bb1181a6789432510700189411209141082c08a209048c064052029007e06c) (a1dN a1dZ
 (a1dU 0x333983a3880aaa38aa1192a18b105434ba8118a4ce4418a97651340299a603821441209103090c10a049405044883202c007e04d) a1dZ))
 (a1dU 0xe0cace60ea48ae8d308644ac62862241530eca48260d2910ae61d94d084173220cd3c32a190834f2509a87653240159a483152eca46820d4060a5ea1950c841968c0cc53b21a908348148a9876543210460285314eca864208bc50661e990c9441a38624d3c32921882440c2987a65432104861838094052211110c0c10a4092060854007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x36074065364551426314225310b7a96450132a663038114412091050a0c04a209408826105202c018807e02e) a1dZ)
 (a1dU 0x183b32a83b1943a323920b2a1890984dc3b2989024a8601a97865321409023050f2d4a86402fd4542a5da14c8501b98a154b3c2918a03e30c27869a543102906183805421203141090a409208886085104c007e0cc) a1dZ)
 (a1dU 0x43b282b0312ba0bb222b18a191908544b3a29908420c10a89675134207b3803570cea862410ac90662dd9504c82158c0cc53b2909a04140c2a98765432107b0183411205141088c04a089108c06405202a007e0cc) (a1dN a1dZ
 (a1dU 0x10994158191c918d58504c884d4299e25508c427c602454bdaa09904fa24269ab74513029f4303403241121090c20a049108c06085402a018807e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRLL : E19B.Tree :=
  a1dN a1dTRRLLL (a1dU 0x3b29b021c028bb43a232ba08a112990984c5bb2921880d790898b7652431017b205316eca486022f6405a1ea548d0404bc41343d4a91a00897881ab8765423101aec21570eca846202f580aae1d9508c045eb00dbc54a99208097482b78a953240112e902f6d34a6482025c909eda694c90044b920c35cd291a0809714286b9a52340112e2838094410a0a408906085103201c007e1ca) a1dTRRLLR

set_option maxRecDepth 100000 in
private def a1dTRRLRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6e0ca06e8ce6e64c824a68a242c156ed0a468213f49126a19d508c066d120dbcc3292188502188a9786502143a10183821441203109090c10a089408846045202c007e08d) a1dZ)
 (a1dU 0x19c0e19415995cdd4548d104850c82629d95048c224c41454bb229900c48881ba87654231088ec032f6d48a4621118506d9e294c90421d86253cb5aa10984400c269b8a453201700183841409221090a089108a06045204c034007e0ec) a1dZ)
 (a1dU 0x676103664370654715415325232410a86975413206d8905350eca84206dacc062a59d4d0805b10a4543b4a9188235e1418967a5241306d01858114212051030c0c40a088a051048834007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x11aba282319320b1ab12899208545bb211828d3d142987b6432501a7a189803409241105090c04a089408a06205104c030207e04e) a1dZ)
 (a1dU 0x3832b283a1b2bb11c21a28b0a111883c4d329209835d18287a965421036ba302f14d2a68240d4850a1e9a550c409ef0a0bc354a9a0903de0c2876a95431026a41838034052211110c0a409088906085404a007e0cc) a1dZ))
 (a1dU 0xec602ea0ec290ecca8e6aa82464c46212ed50a64802bbe206e1e994850c17e2415c3cb2a1900ae34819b8765213405f6605370eca6482097cc062d9e5490c052e120d35bc291a0821014496a7b534201278283809441221084c20a108c050834019007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xeec60820ea6cca8ac8464286a42152f0ca842613ed1062de58d50842961244d43b2289184c524187a96453210a04303821441209111084c08a109406205042c01a007e08d) a1dZ)
 (a1dU 0x31ba832012ba2bb32b928a18b219085c3cb289a0141a4818a67952413081a48514cf2a46209248906a5e194c8502440c153cb421a9083f1148a97685231406e42858054412031110a0c10a408886085201c007e0cc) a1dZ)
 (a1dU 0x3aba03a032a3b2c39332a09989109854c33a89a103c0442a8976524301778883136eca68240efc50a629d94d0841bf0644c53b2992083610c498a765423016a41838414112091050a0c08a109206024c034007e0cc) (a1dN a1dZ
 (a1dU 0xcc0ca0cacae8a8ea286484266421730cea8264135090aa25d950c40a6a0c0db44ba298904c70c2a867945130298e1838414032091110a0c10a049208886205402c007e08d) a1dZ)))
 (a1dU 0xec40caa030ed0e28ace48286a486642130f4ca6840288a206e19e94850c110a215b3c4a91a00985441b9a76543210416621350cea86402618c062de994d08410c940cbdb529209820214297b6a5342012102838414052110a0c10a089204c034018807e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2675674108626545164342313250ab876451230a3a50536f0c8a6205464a066299d50840e8f8a0d3c4b1a29085170c8a89765421039961838034112411090a0c20a109408846084c032007e0ad) a1dZ)
 (a1dU 0x42c3832823b13b23b2921a889a1188544bb29a10846e502b8967542301794a0316d2e8a6403198a429e5a10d48421e8a44c533a90a18393142986a75213408e21858094052211110c0c109408a064048230807e0cc) a1dZ)
 (a1dU 0x6785067064556747361532443221108a76952413070248514ed2a46208e7890625e995084c1d10c15433ca920983550c27a6895341027421838054112031410a0c409108886205082c007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0xe6caca2a84c4ca82866421821441205109090c04a089108c06105204883402a018207e010) a1dZ)
 (a1dU 0x8c07008caec90b0ae6ac462862424152d0e846a212e0912a61d950c4824e120d3c4b2921884b7188a98765312408be303512cea846212d4542a619d490c422d8a0d4bc32099284b30c2a97865134208dc1838054112091210c0c20a4090889060454007e10c) a1dZ))
 (a1dU 0x36648065564778644853542113232109a687521340651085350eca4860299e106e99e14d080533220cdd3b29a10833a302ab87653240153c6032f56ca86420adc60629e5914c841080684db43a129881ba0c89b78654320121a183841411221108c20a109045404882c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x8c0ce02a8cca24ce6a64886421805411221141088c40a109088a06045202c018207e00e) a1dZ)
 (a1dU 0x1c195d8d41d8e1d9951144c848d0842e5a1d0d48062524454bc329a08141d4818a7695421308c248514ed2a6420921490669e194904c24c8c14c3b52a190849b150a9768523140774285805441203121090c20a408886105081c007e0ec) a1dZ)
 (a1dU 0x346705406565748735564123122130a986752431081c885512eca46802ea910626dd94d0481f28a14c53b29a1083fb0c898a765423017be183841411221105088c08a109206024c034007e0ac) (a1dN a1dZ
 (a1dU 0x10c0ac0acc4ea4aea48622486682136f0c864a213a0a12ade1945080e6b140d3cb42a10984e9150a76985402319cc1838114052091210c0c20a0294088864049030407e08d) a1dZ))))
 (a1dU 0xeca6a0e620e2ca84e8cace4482c864261316eca864202e240a62dd950c8045c480bcb542992080b8882796a8532401171103570eca684202e180aae1d94d08045c300db4d4291a080b8482b69a8523401170902d6f14a648202e0909ade294c90045c120cbdc5291a080b814297b8a523401170283809441090a408a06085103201c007e18a) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1c15819195d95d1494d0450c8c482e1e591484c27ca483d344a9180a51124189a674312509f42858054412091110a0c08a408906205043021c007e06d) a1dZ)
 (a1dU 0x13838832ab33aa239321a9218990854bc32a109846888289a764523018cf103752cea846031751066ad9d14c84233180dd3c32a190843b0c8689ab4523016fa1838414092110a0c10a209085204c034028407e0cc) a1dZ)
 (a1dU 0x382b338832a3a8c2b98aa3121199085c4bb2989203854428a967523401714489172cea64280e2490a1ee59504c09c58c0c3cd32a10983750c29a7865234016d0183821441205109090c02a089406105202c007e0cc) (a1dN (a1dN a1dZ
 (a1dU 0x3a02b320393b30a9a1928a10985c4bb21a90853b308a7689430215a76183841405203111088c02a089048905404a03202c007e04e) a1dZ)
 (a1dU 0xea80e2c2e0cb04eca8c426a68864210f2d4a2684117210ae5da94c500a2e220cdc53298a1045c28278ba65134028b8303841403209110c08a049206404a02901c007e08c) a1dZ))
 (a1dU 0x64836706547630736875413524251210a978652413054908534f0ca46802a3a106e59e10d4840dea245cc33aa118810a4419b876532401532602f714c846a20c846121ee5950c8058d8c0cdb43a891a03140c2a86b75234013d8183809441211120c20a049405104882c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xeccec9060ca8e6a6a2488a244621370eca46821440606a619d148c427c8a85cc33a129884fd148a96874325109fe1898094212051110c0c10a4092088460854048207e08d) a1dZ)
 (a1dU 0x100c712e0accea8e86aa28648426421530eca8426108110ae259d508c420fa20c54b3a290984002428a9764532107ec483134eca86403258606a5e19508c4202062544bb2a09184320c29a7864523108041838414092051110a0c10a089206205402c007e10c) a1dZ)
 (a1dU 0x11811d8c1959d51d0d48c44c9054825ea19450c09f1440bcdb42a19083e1142987ba4235107c01898114092210c0a089408826405044a031007e06c) (a1dN a1dZ
 (a1dU 0x3302b832ab3a33a2a1098a19190854bb4289201cda241b976841532098e1918414092111030a0c10a209088846045402c007e04d) a1dZ)))
 (a1dU 0x761476065407643875812253431521609a76854230152d4036ed50a4680279d2066d9e948d0413092244bb5a9a0902132428976b53420129c4836f14ca684209a460ade69950c8052a0c0d3db428a190293142a7b6852431051e2838052411090a0c40a088906105201c007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x72065047673475264521315421309b768512430a40489370cea468033809065ee191484c2748c853cc3298210cde181b96875412309cc1838034412111090a0c20a089408846045102c007e0ad) a1dZ)
 (a1dU 0x746072052567746654513261343210ba98651243076c905374d0a648211109126e9a148c4123d120c4dd32a0990431182a8b965142037d2303803405241108c40a088906105202a01c007e0ac) a1dZ)
 (a1dU 0x4c60ce80cea6e846ea6a2c828a442170d2ea64802e24a06e19e54d0805c4920d344ba9a108389182a6879532410712285841421203109090c04a209108886401c007e08c) (a1dN a1dZ
 (a1dU 0x3a43814028b2bab0b1a12b1a19083cc5b29180a4cd28198b765432109962a1809421211141082c04a409206084c030419007e04d) a1dZ))
 (a1dU 0x1c195cd96018d15d8e11d8c5509084842a1da54c4901a7221533c4aa1900a5744189a7653421068c605512eca68420ae4c06a619d490c41a19244d343a920982db2429a76852341055c4832f50ca84620d1c6429e619508c41708c0d3b4c211a883440c4a67985243105921838414092111050a0c20a089105402c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b00abb0312a1b2a0a12b9909844d3b2a1908537301b769a543120a6e183803441221109084c04a089408a05204903102c007e04e) a1dZ)
 (a1dU 0x1815a1c418dd558dd14d51c90488c42a19e54c841253220cdb43a899204182828b6975132048bc502f530ca6840326c62269e1948c5022e0c13c534a29908446150a9768532140832285805421203141090c10a409206084c018807e0ec) a1dZ)
 (a1dU 0xeac8ea0ca0e8aceca868424c226641314cea84620fba142ea1d9490c05f724455cc328918242828179b68521340850285809441211104c20a408826084903201c007e08c) (a1dN a1dZ
 (a1dU 0x1ddd589d41d459514990c4d890c42e29d940904e6f0c0d3cc3211a884f00c4a97864321509e41858214052091110c0c08a0494088264052029007e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRLRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x43047065647375461352542123109a876504213a205034f6d0a46821438512de9a1504c0a848a0d44bb29a0904fe0c8b789651243099c1838034092111410a0c10a409088846044c032007e0ad) a1dZ)
 (a1dU 0x230309b032b3a289ba89911a212884bd4321a908446888ba9765342018bcc03536d08a4603174542a2da5448d022e0a15cbd42a18903c60c287b9a5431028b21838214052030c0a1094088864052049030807e0cc) a1dZ)
 (a1dU 0x1dd8810c11c95951cd9084d54c58482e1a5d4d0481bc241544bb29920837418298a675243016c0283809421241111084c40a208906085021c007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x38b23a81b2b99ab21212b1908845cbb2a0091d38141b9786534120a6c1918094412111050a0c10a049208c062050248834007e04e) a1dZ)
 (a1dU 0x1c18d5d019595ce1c515890c508c842de6194c490251a41454bb2990a045e24298a675432109442a1134eca84603190506a5e1908d442240623c54b2921883690c28a796523401798183821409205141090c02a088c064052031007e0ec) a1dZ))
 (a1dU 0x5d90195014dd61c591a0d518c8c48842e619d48c50183a215cc33a9a1082f44419a876532401630503314eca68420aa86226a1d94c4901440c14c53b2a1908161181a98675213403b8285314cea8642076c506a5da148d041890624d33c290a182060c2a987654321040a183809405241121090c10a209406084c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe404c0cace288eaca84686a2264152ed0a6482147c912de6194d08428f8c4533c4aa19085230d0a7896502134a52183841421209105090c10a209088846025402c007e08d) a1dZ)
 (a1dU 0xa02c0cae8a6acf0c2862c8484a64216f30c84a603259222de2594c500a4aa40c54b3aa19084152508b96751234077a485314cea8624124850a2699d4d040a428a0cbc5329209842b0c27a98654210385a183805403241121090c08a208c061054030807e10c) a1dZ)
 (a1dU 0x1d5d901cc9d9951cd8c50885550c41e25a950c409e3c20d5cc32990823c428178b69514230732285821441211104c10a028c06084a034018807e06c) (a1dN a1dZ
 (a1dU 0x20266756503474331465451321208a7965302149a0483809411221141084c409108a06045083022c007e02d) a1dZ)))
 (a1dU 0x303083389b243939aa943a90a1a19288544bb291a00a15441a978654312046050514f2ca64820610a0669a1d50c841079284d43b290a181f72429a6785342102fc4834f30ca8624091860a1ea5948d041228c0d3cc328992023914298a675423104702838054092111210c0c10a2094064018807e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1501941511d4e1d990c48c4948582a5e194d04828d1445bcb42a19084e8150a9768532104a44183805441209121090c20a109088c060248434007e06d) a1dZ)
 (a1dU 0xe4ea890c0e4ca86eaca8246226c40f30d4a24608f8e1062dda54850c1ba9214dd34290a01bc324179b865243017f6311841411209104c08a028906405202a01c007e08c) a1dZ)
 (a1dU 0x4c60e8c0c4ea90eea42a6c848a622170f2ca68402de4a06e1da54c9005bc920d3c4b299200b79181a78695342016f2283803441221109090c20a409108886041c007e08c) (a1dN a1dZ
 (a1dU 0x2627043073657145764314325120a986750124397e883821441211105088c08a409106204843021c007e02d) a1dZ))
 (a1dU 0x819595e1010dd214e1c990558cc848429e61950c804eb220cc53b290a1833a30289a7654321063a60334ed0a68420c88922a5da1484d016c9214d433aa190817a24197a865431206083050f52ca86420b306065e29908d44189062543cb2a11882db0c2968a75234103041838054092111410a0c40a089105202c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x36667305474554162243151320ba876421530a66289841421205109090c08a029048a06105024c034007e02e) a1dZ)
 (a1dU 0x302b0322b439b39ba28a9219a109085434ba899024294818b67952143076848536cf0a42807030906a1e590d4806018c454bc32a10983b5182a87695421308162858054112031210c0c08a4089062054018807e0cc) a1dZ)
 (a1dU 0x181941959d098de1d0d0c8548c451429e2594490c21124154bc32899024214819a8764235017f2489350eca68240f2890a62dd9490c060a8a453c4b289a104110c2a97865324018321838094212051110c0c10a408a060254030807e0ec) (a1dN a1dZ
 (a1dU 0x133a032831232920a98a9b192083544da298814f024178ab94513209e0305421203141088c04a209108c06405082901a007e04d) a1dZ))))
 (a1dU 0x3765602730574675267452414312130b87965324103ad80330f6ca48620754a0a61ed9490c04ea140d5bb4a921881bc2489876b5324103264834f16ca8426074c60a9e2d950c804e90c0d3db42291881d1150a786b52341038a283421241111084c40a109208886081c007e12b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3b3b292b83b232a2130989a921885434ba98a105130c4a8697531240a0a1858114052091210c0c08a049408a064051028207e04d) a1dZ)
 (a1dU 0x3032b2b82b399ba3a30a1299a109085433ca9188246a4418b6975243107d450516d2ea26804f50a0669e1948c5022b8c144d33a29900c54150a97685321408722858054112031210c0c20a0894064048819007e0cc) a1dZ)
 (a1dU 0x6a04c820c6cae8e242c4886aa4621350eca68240e66206ae5d948d041cbb00c4db3a899203721419ba765314207301838214112050c0a089408846405084a031007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x737607435235615416124320897a6453201a8e183811441221105088c08a049408a06025204903102c007e02f) a1dZ)
 (a1dU 0x181c851c19595ce09d05490d914c842e25d950c4824f240cd43b2a091841824189a7651324095c285134eca26480ed0505e2a5950c481fe068453cb29a0904490c889a765124306e2183805411221141088c20a108c064050430807e0ec) a1dZ))
 (a1dU 0x64e0ac0c44d0eae90f0a82a8c864262152ed0a684206a2106e1e9948d0049a240d5bb4291a0823d242ab786524301202483572eca84260c3460aea1d950c805860c0cc5b3aa10981af14289a7654320135a283805411241120c08a108c062054018807e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xce0c20acc2ca286a4a84646281803421241111088c40a089208846045022901c007e00e) a1dZ)
 (a1dU 0x158d21c15919215161d188c54c484826dda148d0424e1215d343aa1180c9c241b798645320193e321712ce86a4211cc522a619d50840e2c0a0d43cb211a80c790c4a97865213407a81858094212051110c0c10a409028a060854007e0ec) a1dZ)
 (a1dU 0x2381c2bb342bb1aba289920911a08544b3a289903fc8429a8675423017f7083730ec8a6240ff120ae29d950c805fda40bdcc32a11883f5281a9b685432107ea283841409221110c20a108886044c03401a007e0cc) (a1dN a1dZ
 (a1dU 0x1d9c411558195d515908c8d0c4482e1da50d484265a245cb43a80a194db4418a9765023419c0603821441211103088c08a049405104843202c007e06d) a1dZ)))
 (a1dU 0x48837657065448569372613542132109b7865423105ab40372ed0a86420b5110ae9e194d080559220c3dcb29a100ab7181ab9765423104c22a1570cea68420844522e619d48d004a10a0c5bcb290a182690c29b6875234013721838112051210c0c20a0894064051048807e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x19cd415814cd1950851cd059c8842e1da51484c2782285cb43a882194d54418a7695014329ba483811441221103088c04a089406105202c018407e06d) a1dZ)
 (a1dU 0x3343832822bab143a328921a1899084dbc32899204552828b79651320474a502f12d48a640310c54229da54c8502028a13cb452990a03e60c27869a534102774183805421203141090c109208c064048830807e0cc) a1dZ)
 (a1dU 0x705774657630654734254313161220a9867524130768a04f30d4a86240eb850a5e1a948d005db0a0d3b44a91a083610c48a6795423107621858094052111210c0c409028a060849034007e0ac) (a1dN a1dZ
 (a1dU 0x263504205347651453612473210a76985243109a18034092051410a0c04a109208c064051028818207e02d) a1dZ))
 (a1dU 0xc042ec6ea4c0ca86288264aa6c8421730cea68204d594066da1d50c481ab141453b4a91882352141a86795321406a41858214112051030c0c089408906404a030807e08c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xb8218329b28b2a1189a9130a055bc32a009953d28187b69345120a78291809421241111084c10a209408826084c03041a007e04e) a1dZ)
 (a1dU 0x320313929bc32ac2329890a1b210844bd3292081cab881b79864532017e08a16f30ca284610e5109ee6994904c24412154dc321a9083f7148a9b8654130285a2838114212050c0c02a0894064051032018807e0cc) a1dZ)
 (a1dU 0x4eec408c8e2ca8cea8ac62a664421530cea68420f0a106e29d950c841f4240c5cbb2899203542819ab675213406ba283811441209120c08a208c060449034018407e08c) (a1dN a1dZ
 (a1dU 0x3b032823312bb921228998a290984dc3b2a10985012829b7865431029fe5036f2d086a42140c5225e9a114480e810a0dc33ca289184fe0c2a86795431029ec1838034412091110a0c10a049208c062048834007e0cd) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRLR : E19B.Tree :=
  a1dN a1dTRRLRL (a1dU 0x148084194965d19a0c5e1cd18d050d44826a19d4c904070c814d433a992008e1901b96785432101c288572cf0a86402385106ade19490c407094155bc32921808e1281ab7865423101ca32156f0ca4862015060aade19490c042a0c0cd433a9a1080e51489a8675324100a8285350cea64802150506e59e148d040728625cb3c2a19080540c2b96785432010a81838094111410a0c20a409106084c007e1ea) a1dTRRLRR

set_option maxRecDepth 100000 in
private def a1dTRRL : E19B.Tree :=
  a1dN a1dTRRLL (a1dU 0x7430467145867071565487365162233210987a654321013710530f4ca8640226e2069e2d94d08406424153c5b29a1008c8481a786954231017e8854f0d2a846022fd105eae1950c840419813d5c32a19008833016b89742531008e49136ed0a468200b890a6dda148d00417120cbdb42a190806814297b685432010d0283811421241088c40a205083101c007e1aa) a1dTRRLR

set_option maxRecDepth 100000 in
private def a1dTRRRLL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x332b83202b32a3a929a08a1918905433ca11a88505444b9867524103984883805441221109090c20a409106084843021c007e04d) a1dZ)
 (a1dU 0x302704656746735872652411342310a97865231406ec903350eca62840f90c066a19d484d01e20a0cc33d2918a04320c29a68752134072a1838114212051090c0c04a408a054048831007e0ac) a1dZ)
 (a1dU 0x127476347801374654653136252107ba695134026d04831572c864a02d846122ae595084c1b00c1453cdaa19083670c276ab85143026cc1834092031210c0c04a109408886405102a007e0ac) (a1dN (a1dN a1dZ
 (a1dU 0x3a83ab202b289b29209231909844d3b2a189053e301b769a543120a7c183803441221109084c08a049408a05204903102c007e04e) a1dZ)
 (a1dU 0x9814c195c959d210dd590c50c48482e59e150c40a55120d3c4b291882423181a98765432019162a1530eca68402ffc522e61d9490c05bc0a0d43cb2892184ac0c2b86975214038741838034112091210c0c20a4091088860454007e0ec) a1dZ))
 (a1dU 0x10c202eeca0ca8ace68e6ca648864242134cf0a68402722106e619d44d0813a2215d43b2a11809194419ba76532140510605370eca84602584c061ee5950c8056e0c0d5b43a129882d70c8896b75234013e6183821441211104c10a089405204882c007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc08aec46c064ca84a8266c228a41714eca2680543d405a9e615040ca89120cc353a8a19051c0c8986a75124309ee1898114412091030a0c089408846105043202c007e08d) a1dZ)
 (a1dU 0x20119d95521c11c595150d8848c8c42e259d50c4821fa8154c33aa1180bf85019b67854321092048314f2c8a462122860aa25d9508c41e40c0d434b9a128848f0c4a8697452310888183811441209121084c089408a06205102c007e0ec) a1dZ)
 (a1dU 0xec808e0ca4ce8ecca842a662a84620f52d0a46280efa10a2e6994c9041d614145bd3290a01b5328178ba6513204770303803441211120c10a049406084a02c018807e08c) (a1dN a1dZ
 (a1dU 0xce0ca0caa8ecf08a82644826624134f0ca82407350a06de9a15048c2648a15bb44a298904d20c2a68794532019a21838114412031090a0c04a089208c062049034007e08d) a1dZ)))
 (a1dU 0x1d89d1404d941c859cd95054d188d08429e1a550c80503c20dd33c290a18206602b987654320140ac0374f0ca86420444a06dea194d0840fa8c44b55ba921881f31818697b532410322283809411221140a409208906084c018407e0eb) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7648067051565745264332141320b8967345210a2e891530cea846213b110a2de5914c40a8f140b4dc3a299084e514279b68453102a302838034112411050a0c40a089206204883101c007e0ad) a1dZ)
 (a1dU 0x82333a032a18bc2b9a9a31099128854c33aa18904554419a8765241307d4483134eca64820eec605e2a591448c228068543cb2092984320c4a987652431073a1838094112211050c0c20a4091060854028407e0cc) a1dZ)
 (a1dU 0x1e19c0d81959d0d5d10d49508c8442e61d950c481d0601544b3a9a0813a0c0179ba84325016f8189421209141090c08a109208c064050428207e06c) (a1dN (a1dN a1dZ
 (a1dU 0x84eec2e26acac684862a41811405221141088c20a409028846025104c03082901a007e010) a1dZ)
 (a1dU 0x408eae80ca8ead0e46ac86224c642152f0c82a4612dd222e61d94c508251a40c5cbb2a18904b52508b9765431208d2483314cea642812cc50a26d9d508c42308a0c54bb298a104b20c489a765342108e0183821409241105090c04a088c061054032007e10c) a1dZ))
 (a1dU 0x3322829b82bb234394121921a889b9085cbc32a1900b39601a9768512340670485350cea86420b489069e6195084c0ee0c143d4b2a190812a18198a6754213047a285314cea468207905065e29908d44154062533cc28921815f0c2978a65324102bc183805409221141090a089108c064052007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x10e08c0caca8c2468aa86426421841405209121090c08a049108a06204c034018207e00e) a1dZ)
 (a1dU 0x5814c191d49d860dd1188d48d44502a5e19508c0650920d43cb298920421182a89674532109262a1512cea642810d050aa5e190c94420f8625c34ba8a1903b30c2a87965123047281838094212031110c0c04a4092089060854007e0ec) a1dZ)
 (a1dU 0xd0ca0e60ecaad08ce88a2464628241712cea82640ea9409ea2594c9042040c143cd32a1180be6181a8697523410802189841421209111084c089208826105402c007e08c) (a1dN a1dZ
 (a1dU 0x1d41c9d818c9994490d14c5490426da1d508c4273500dc3b529a0904e544889ba65431209c83218412051110a0c20a089046105404882c018207e06d) a1dZ))))
 (a1dU 0x3b0a39032a2831bba409c2932a1198b10854c33a921880b3a02a9867524301167403712cea4682028d10ae259d48d00451a20d4c3b291a0809f282a987652340113e5032f70ca86420360642de61948d0403f0c15bcc3291a0087e181b7a685423100782856f4d0a846020f05069a61d48d0406c8625cc33a91a080420c2b98675234010841838212091110c0c08a109406404a007e1ca) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xc4e8c70e10e4ca826a84a8c6422174ed0a8062542c9065ea1950c04a858c0d44b3a099284f70c2a769852341097c1838034052091410a0c10a049208c064050829007e08d) a1dZ)
 (a1dU 0x3033830b393b22ac1212298aa199085c3cb2921884604819b86751342087e489370cea68240e0490662dd94d0842310a0cbd432299084490d08a97653412086c183821411241109084c04a088c062054031007e0cc) a1dZ)
 (a1dU 0xcce60ca0e8acae90a6a86242484621712cea68240e25409e26995084c1c38c13cc532a1900b5b181986a75243016bc183841421211109084c029208906085402c007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x39bbab01a32a290b1b2091a8905c4bb2a1908542148a8796452310a841898054112091210c0c08a409108a062054048230407e04e) a1dZ)
 (a1dU 0x1d81d41a1515d0e1cc54c9910c48482a61d94d04824e920d4c3b2990a0422181a896753421095c291512cea864210cc506a1a5d1448c21f86854bc32109a84200c2a97865413207401838054112211090c0c20a4091088860454007e0ec) a1dZ))
 (a1dU 0x76276150827017665464551434323210987a65432015951036d0f4a84620ca110adda2548d00565a20cd433a9a100aaf301b876a54231063c4a136ed4a8640261c9069ae5d4d0841070c443dd32918a01d518287ba653420123c303841405221090c10a089205402c018807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x233b232c01c3a1a9a90b0a2919084dbb429218851e2489b768531204a1e483316ec8a64214786429ee1944c812878c0d43cb20929852e0c4a7698523140a441838034092111410a0c20a089108c064050428407e0cd) a1dZ)
 (a1dU 0x3010a38832a933c339baa0931a118854c3b289a1040e442a89765234018c6883172eca68240db090a69e194c9041e28624c3d32918a03530c29a7865324017bc1838414092051110a0c10a089206025402c007e0cc) a1dZ)
 (a1dU 0xe4ca06c0c48c6eae628ac8624a421172d4a64208f7c90626e9948c501ef0c14dbc529209838c0c296ab85423016da1834052031090c0c10a2094088864052029007e08c) (a1dN a1dZ
 (a1dU 0x9815c1951d49d954518d08c4c842e61d95048c26d140dbcb4298a104d4144a79685120349b21838414092031110a0c20a109088846044c034007e06d) a1dZ)))
 (a1dU 0x610370656754271648732345415213098a765324013d320372ed0a68420a291062de5950c481441414dbc32a1900a8128189a765134204e0285134eca468029605066de9950c8413886844bd329920813a0c2897a65324102281838054211090c0c40a2091061048834007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2678687403627535314643122150ab876542103a4a503516ce8a24613a450ae299d14840e930a0dc4b3aa19085170c8b78695421039a21838034412111050a0c10a089208c062048834007e0ad) a1dZ)
 (a1dU 0x301b832b2c1a43aabb2a1098a119085c33caa0918455442b8679541203830883350cea84207214c069e25914c805fa8c843cd329a100c41188a967852314090c1858114412051030a0c20a089405084902c007e0cc) a1dZ)
 (a1dU 0x606572607247638635345211423510b798654320174e903350cea86240ea890a26dd94c5081d40a14bc5329a100b620c897a865431206aa185805441211121082c10a088c062050834007e0ac) (a1dN a1dZ
 (a1dU 0xb2b80a83a32ba11a2a0993190854c3b21a9084c6c08a76985342109898034052091410a0c08a049208c064049031018207e04d) a1dZ))
 (a1dU 0xe50ec6a08e40e6cc8aca8ac2628464214ed12a86420d1210a9da2550c805a2420db3cc2a1188344482b6798542301688903530ec8a4620d04c0aa61d9148c05a0980cd3c31aa10834c288a869745321041450550d2e8a6402828a06de9a0d49041a60a25b43ca2918820a142b6879452301414283821441211108c08a408904a03201c007e18b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x33829832b21b28a193190920a84dbd3200a9953828487b6a543021a6e2a1803421241111088c40a089208846044903021c007e04e) a1dZ)
 (a1dU 0x94dd1d21581509961d14d8584c8842a5e190d4806521245cc3b2a189046c182b7896524301946303530eca864211cc542e259d48c501e70a154b43a192884790c4b97865234107ac185809421241111082c04a109208c060854007e0ec) a1dZ)
 (a1dU 0x333a0328321a33a42baa18918910a85cc3b2921883f8448b9867541320820885152eca2684108ca0a26dd945080e128a0cc3d3291a083f00c489a765234107c41858214092051110c0c40a089026104a034007e0cc) (a1dN a1dZ
 (a1dU 0x331b83ab98122ba28a19210b1a885c3cb28a1904f244889b765120349b4603809411241121082c04a209405084c031028407e04d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRRLR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe0c8c8eca08ce8aa68424262a6414f30c8a426143540a29da4d148067a1244534ba289184e4242897a6451203a18183811441221105088c089408a06025203102c007e08d) a1dZ)
 (a1dU 0x470166506557641725136234423109a78653421087b111750eca8642116d80aae59d4d08062d300d45b3a29900c3c150ba6795321408b21858214092050c0a1094088864052049030207e0ac) a1dZ)
 (a1dU 0x14c1945018d61d05d858910c948c42ea1d950c841bcb0155c33aa1900b78601ab7695142306cc1858214092050c0a109408886405104a030207e06c) (a1dN (a1dN a1dZ
 (a1dU 0x3b01c032b1aa2899310a1a2908543b4a1a908536241b7896345210a6c3038054212091110c0c08a409208906105402a018407e04e) a1dZ)
 (a1dU 0xec06c0e50a82aed046486caa86224172cf0a2460929c906a5e19504c81d38c154bc32a0981460181a89675123408c8285530cea24806f94506e5a1d0c94422106254bc3291a0838f0c2b86975142036ac1838034052091110c0c08a4092089062054007e10c) a1dZ))
 (a1dU 0x68757606507631764854334521422310a9678532410493085530eca468025c6106e5e994d08054c240cdb3c29a10820f248ab678532410272483752eca48260bf460aae1d94d08055f8c0d45b3a918a0293142a8b675342014dc283821409241110c04a108c062054018807e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x32aa381b33ac1ba192a0b209099055bc32299085012429b8764513029f24832f70ca8264143850a62dd9504c0a7a8a0dbc4b1a92085030c4a78965413029921838034092411110a0c20a089048c061054032007e0cd) a1dZ)
 (a1dU 0x15cd415019515cd9d8c5cc919088442a619d0d480641284544b3a92081c565019b67851243083a4854f30ca682410ac609e629950c409d80c0d3b4c29209847a0c27a69854210390c183805403221141090c409088a06085102c007e0ec) a1dZ)
 (a1dU 0x701747575630356756564233422110b9867543102794a0316ed2a24860ea090a2dda544900de7120d44bb2299083cb190a86795241307981858114212051030c0c089408a064051028807e0ac) (a1dN a1dZ
 (a1dU 0x329383b032a2bb20aa11a1b099085bb44a882194d74416a9785340129aa4838114092211030c0c04a089406405102841a007e04d) a1dZ)))
 (a1dU 0x280560655764375268473461124321098a7654312048d205530eca46802916406e9da150c8411d220d5bcb2a1188234281b8967523140426285712cea6842084850625ed9508c4108868453cb29a0902020c28a7965342012981838114211090c0c04a2094064048831007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x2c0ae0eccae2ea8ac68428464621350cea082473b8906dea195040ca758c0d3cb429a09051c0c8b78695124309aa1838034092111210c0c10a409088846045402a007e08d) a1dZ)
 (a1dU 0x3030ab3832b3a2c38a2a0919a110985c4bb28990246b4818b9765143208f6485134cea648031d051226dd94c50821a0a144d3b2921883c90c889a765234018f41838094412111050a0c10a208c060250834007e0cc) a1dZ)
 (a1dU 0x102b032ac1b39a243920b29990a1085cc3b28a101ba74818b97651432072e485314cea86240e7850a2699d4d0409b58a0d3cc329a0903a40c27a9865421037461838054032111410a0c08a208c064051030807e0cc) (a1dN a1dZ
 (a1dU 0x3b00b032b3a0ba28aa11a1a911884d3b429a0814bd241a76985402319741838114052091210c0c20a0294088864051028407e04d) a1dZ))
 (a1dU 0xb8343281bb12338c3ab229918aa1084dc3b29a1082eda01b98675432105c88a174ed0a48620635105e269948d0416c0c243dcb2990a02e918297a865432102fe303730cea428608b050ae619d4c9040e18a0c534ba899202840c29a7865243013241838092211110c0c04a1094064052048807e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x67604567457214253563432110987a6532140a681858054032111410a0c20a409108886045084c030207e02e) a1dZ)
 (a1dU 0x320714717646523585614236532107a8965231406e1085350eca6840301e1062de994490c1d792155bc32a1081bc424178b965432108862a1821409211140c10a028c064052030418807e0ac) a1dZ)
 (a1dU 0xcc0ea46b06c0ca88e4a28468462c21512eca86421074c0ae25d94d08060e180d4bc32a118841a282a97865234018305034f2d0a46820fe8512da1e550c805e68a0dbb4c2921884150c8a67895423018181838034112411090a0c08a109408844c032007e10c) (a1dN a1dZ
 (a1dU 0x199d8d95c1cd19151484c4d4908426e19d490c427412453dc32809924ef181a79864315209da1898214052091110c0c08a1094088264052028407e06d) a1dZ))))
 (a1dU 0x4c30806e20aec66ed046e6c2a8a84421530cea862405ad10a99e254c9004b5220d4bc32a19081302819a8675321402be485530cea846204bc9069e6194d0840980c0cc533a918a015f142a896752431025e283841421211105088c10a209086401c007e10b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6754025053256542147331664210a9867523140a28885821441211105088c10a089406045202c018207e02d) a1dZ)
 (a1dU 0xce2806acae60ca8e2aa2864c46482150d2ea4268116920a6a19d5048c1eb181454b3aa1180c65141896a743251089c189811421209141084c08a408a05024c031007e08c) a1dZ)
 (a1dU 0x50ca0ca06cae4cc6e6a8224688421530eca82460e5300aade1944900dc9940d45cb212980b7d0c89876a5231047201834092111210c0c10a029408886404a030407e08c) (a1dN (a1dN a1dZ
 (a1dU 0x7466051453452651622314308b9a6453021a8c1838054212111090c0c40a089208906025104843402a007e02f) a1dZ)
 (a1dU 0xe8a02eaec0e28e6ca862c44ac86421134cea82640d82106ea59d450c81b0220d5c3b2a099036028198b765143206c0303805409241120c40a089106044a02901c007e08c) a1dZ))
 (a1dU 0x15c418dc501159d9161cd9188d448c8426a19d48d040afc214d43b29218095c841ba67853420124a88336f0ca864024c4a065ead950c8419a0c0d4c3b289218333142a8b67532401364283841411221108c20a109046404881c007e0eb) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1d9a0dd9410c95d14518d0c489442e9da0d14482989214dc339aa100d2824197a86435120a62305516eca684034a0606a1e59094c4299062544b3aa19085160c2a9876543201a2a183805409221141090c40a089108a06105202c007e0ed) a1dZ)
 (a1dU 0x908ecc6e0c8cb06aea264426a84210f34ca864211b220ae5e99148c4226a284dd3b29892047024278ba64253108ce2918114212090c0c08a0494064051032018207e08c) a1dZ)
 (a1dU 0x2eec20e48e66accea6ac88a426421350cea26840f9e106e29d9450c81f3a40c5cbb2a09903a3281a9b67543120746283805409241110c40a108886044a03201c007e08c) (a1dN a1dZ
 (a1dU 0x15d181cd941d95905908c8d504482e1da514c84262a2854c3b2a09184dd4417a9865103249bc603841421211103088c08a049105404843202c007e06d) a1dZ)))
 (a1dU 0xa30b832283293a1b21191ab1a128885c4bb2a19082acc02b8976543201559803712eca864209c4c0ae25d950c80538980d43cb2a19081bb282a87965432013765034f0d28a46206ec50a9e1a5148c04dd8a0d33cc2a19082710c2a67985432014e21834092111410a0c20a409108884c032007e14b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xe0c48ce04ccaeca24a86a866224170ed28a6241395142de2594c050a6ca20cd43b291820d2224178ba6415320a40311841409221103090c10a089046405202841c007e08d) a1dZ)
 (a1dU 0x5767520650723467343412146325107a8695421309130857530c86a403235221eea19448c1216940c55b4a899203b714278b69514203822283803441211120c04a208c060849034018807e0ac) a1dZ)
 (a1dU 0xccea04808a4ae8cce88a624246e621512cea64280e8140ae61d950c409d9a80cc53b2920983ac182a86974235106ca189811421209141084c089208c064050229007e08c) (a1dN a1dZ
 (a1dU 0x1d812019589d55d1590c4490cc842ade1944108e67940d3cb42a11884c9150a769854023199c1838114092051210c0c20a0294088864048431007e06d) a1dZ))
 (a1dU 0x19495e11d841950548c85050d948c22e9a54c8501aa12154dc3299200b531818ba695213046a21834032091050c0c10a2094088864052029007e06c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1a0328231a22b229098a9109b04dbb429a10853a248a79b6540132a76303809421241111084c40a109208826045082a01c007e04e) a1dZ)
 (a1dU 0x33a23382b02b33abaa29098992190843d34a8a1184a9842ba7965124039529035730ca46802fbca12ae6194d0482441413cdb42921883ef14879b68531402910283841403209110c10a048886404a03201c007e0cc) a1dZ)
 (a1dU 0x4e6c0e660e48ecaca8a2c86824a42170cf2a462810cd10a5ea1948d042010c2454bb28a1904301828a9675124308102858094052111210c0c10a2094064048818207e08c) (a1dN a1dZ
 (a1dU 0x4caceea80e4cac8a2c868462642174f0ca86403404a066299d148c427a8a15344ba29180cf40c4a89764513209e41858094052211110c0c40a109208826084a034007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRRL : E19B.Tree :=
  a1dN a1dTRRRLL (a1dU 0x3a9b283a081b3bc12b2a28910a1b210984c533a921880e390898a6752431017d205314cea486022fa40659ee1490c4045c414b3dc29218088b881ba8675423101c6c21750cea846202f980aea19d508c045f300d3b5c2a118808b482a76b8542301116902f5316a8462022c909ea62d508c0445920b4d45a9218808b14269a8b5243011162838414090a0a088906405103201c007e1ca) a1dTRRRLR

set_option maxRecDepth 100000 in
private def a1dTRRRRL : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1202a032a392abb2b20991b08990533c4aa19084e20d0b78965012349e2183841421209111084c10a209048886025402c007e04d) a1dZ)
 (a1dU 0x2383b029b2b398aba131a8a1a1108544b3a29900c4c841b9a765421308a6905714ec8a46031352066e9d914c84225180cdb43a1a90843b0c887a9b5432106fa183809421211140c10a408a05084c032028407e0cc) a1dZ)
 (a1dU 0x19e11cc054195cc559c490d894d04829e619504c81b94415cc33a8a1813704418ab965123046d4303821403241088c40a089106105202841c007e06c) (a1dN (a1dN a1dZ
 (a1dU 0x1c981491cdd5951884518cd4842269d90d48429e0a4544bb2a0190d34141b87a6450312a7a183841411221105088c02a049108a06085204c034007e06e) a1dZ)
 (a1dU 0x4c0ac0a68ecea90e46a6c28846224174f0ca4280729c906e1e59484d01c58c15bc4b290a01c6d181a9867423510896289512cea28460e5c50aa259d44c811c40a0d434ba9a0903d70c2b87965142037c8183803405241109090c08a109208c062054007e10c) a1dZ))
 (a1dU 0x30312b23b3c1282b9b41a29a091a08905cc3b2a1098307602a987654320160ac0352d0ea82640bf090aa5da1508c417c120d3cc3292188289181a79685423104f62a14d2f0a64280a9050a9e5a14c9040ae8a0d43cb2992083030c4a7896534210476183809421241105090a109208c060854007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x6065532760655372153434142610ba876543210a5ac10d370ea846213ec50a1ae5d50c40a720a0b44dba298904e40c2968b74523019f6183803405221141090a089208c06405084a031007e0ad) a1dZ)
 (a1dU 0x254706507624746465645312133120a879651234092890514ed284a620fd89221ea5914c841f58c84c53b2892183e118298a67542301906283841421209111084c08a108a06405021c007e0ac) a1dZ)
 (a1dU 0x1d81941610cdd9611d94c9051c48482e5a1d504c09e0920d4c3b2a09903bb182a8967532140768285530cea84206efc506e5a1d148c41c306854bc3219280b8a0c4a97865423106ac1858094052211110c0c20a4090289060854007e0ec) (a1dN a1dZ
 (a1dU 0x3204606562757346241553411320a7896512034980183841409205121090c20a109088846025402c007e02d) a1dZ)))
 (a1dU 0xc206c0ca6a8ee2a70ca8a68482442c1512eca846208c240a6a1d9508c0517c80dcbc3292180a1e4419b7a653420145c503316eca86420820542629d9508c40b98a0d43cb21a90822a0c8897a65243103fa1838114211090c0c40a0892061048434007e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x18195e11c41911950d4488c5948c25ea191448c28d281353c4aa19084ed242976a8541302a381838214112091050c0c029408886405203102a007e06d) a1dZ)
 (a1dU 0xc5941941195d05d8d158848d0c842a61d9148c423ae0845d34a12980c782488ba695314208ec484f572c846a211e0611eae594d040a3b0c0cbdd42992084590c26b78a5342018b2183403211141088c08a049108c06405202a007e0ec) a1dZ)
 (a1dU 0x4802eca0caa8cee42a26c468846210f52ca68204e5a205e2da54c5081d18a1343cd2992083900c286a9b5342017361838114052210c0a0294088864052049030807e08c) (a1dN a1dZ
 (a1dU 0x2ce08260c6ace68a6e6c4a8a824421512cea426812ccc0aa61d94d08424d180d4b3c289a104b3244a87695421309344834f12ca842612cc6429a61d44d0824d0c0d33c4a9a1084b30c8a76985213409341838414112091050a0c20a109088845402c007e10c) a1dZ))
 (a1dU 0x18194191920ddd61089a0d094c4c84542a619d5084c183a215cc33aa19083054419a87652340162e503314eca86420a846422a5d94c9040f08c14c53b29a10812918189a67521430488285314cea68420798506a59e14c9041818624d3b42891a023d0c2a98765342104781838094052111410a0c20a409106084c007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3403706547566145253212413086b79542031a682a1803421241109090c40a089208846044823101c007e02e) a1dZ)
 (a1dU 0x1d815815d91d94e10c54c9190c48482e59e14d040a4e120d3c4b29188245f181a9876524301944291712eca864030dc506e5a1d14c8421f06854bc32a11883d90c2b86975314027401838034112211090c0c20a4091088860454007e0ec) a1dZ)
 (a1dU 0xf00ceea0caaec8e8c82644628462152f0ca8624104620aae5d948c41208300cbdb42a1900bed15078b9a5243107e41918214112090c0a1094088864052048430207e08c) (a1dN a1dZ
 (a1dU 0x1981941919d51d45c94d1048cc482ea19d50408e75920cc53b20a9184e8188a98675132409c8185805411221141088c40a089028906045202c007e06d) a1dZ))))
 (a1dU 0x1d901899215c1d0d8d61d9448cc5094425e299508c04a5440dbc352891a0145442b8769543201266883134cea84602524c06e59e94490c0a41215cb3d291a080f724187b9652430125a3038094412050a0c10a209405082c019007e0eb) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x380903ab2ba330a30a1aa29990904d33c28a1905132488b6975012439ae483809421211141084c409108a06045083022c007e04d) a1dZ)
 (a1dU 0x333981b032bb421a42921a8aa0891054c33aa1900c664509a8675431208c2485316eca624811b0609e2e594c9006358c0cbc5329a100c3c0c8a7986534120764185805441211121082c10a089406205082c007e0cc) a1dZ)
 (a1dU 0x4a80ce60aec4ceae6cca628486224152f0ca64820e20a0ae5da148d005ae120d3cc3291a0835c182b7968532401710283809441221103090c20a409108846081c007e08c) (a1dN (a1dN a1dZ
 (a1dU 0xec0c20a8ecca6ac4882a44662114f6ca8426150ca0aada1d50c086a0940c3d35a29188543144a6b78453201a82283803421241109084c08a049408a06104c032019007e08e) a1dZ)
 (a1dU 0x42ecc8e6ec0cb1284aa286e648a42152f0ca4682108d10aa25d950c8064f220cd43b2a19084222429a8765342019564830f52ca648032bc512629d950c841dd8a14c3d3229900c960d0987a64352019301918094212111050c0c10a2094064050830207e10c) a1dZ))
 (a1dU 0x181959cc1d9495d90a50e114c8484d042a5e194c508183a2154bc32a11882b84419a87651342064c485350eca46802c94906a61d9508c41970c0d44bb21a90831f1489a87652341048c285530eca8642090850669e19148c41550684d3c32192882a10c49a7865324102c81838114212091050c0c08a2094064051007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x7667376504325745146343122510b9867543120a1a483512ec8a62414346069da6114c8428b0645bc4b2a10985040c2a9876543210994183805411221141088c40a109088a06045202c007e0ad) a1dZ)
 (a1dU 0x706547306736714745465322135120b96875143208d2905152eca42861268c0a6299d14c842240a85434ba11a884670c4a86975243018fa183821441209111084c08a028c052049034007e0ac) a1dZ)
 (a1dU 0x667506265470374732413253215410a86975413207c89050f2d4a86240f8450a9e1a5490c05d18a0bc34d28a11839c0c2976a85243016e61838094052411110a0c02a208c054049030807e0ac) (a1dN a1dZ
 (a1dU 0x7716014045466544215353263210a897653124098c8858414092111050a0c10a089206045402c018207e02d) a1dZ)))
 (a1dU 0xc40ca0d02eace2ae8e4c2a6848664212f14ca68402a2a206e19e9508c41522215b3c4a91a00aa34419a8675342014e460316f4ca4628074ca0a2de994d0804e1140dbc352a19081bb15097b6a54320121e283841421205090c10a089204c034018807e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1d9d8d9d00dd51955084c4d094842a619d1484c28d92853cc3292098526188a8697532140a421858094112051210c0c04a2094089064050828207e06d) a1dZ)
 (a1dU 0xe2aceec60a2ca886e8a6424684c20f12d4a86204f4e106e5da94904c22ba2155cc329908246f28178ba654320189c321821441211104c10a029406084a02c018807e08c) a1dZ)
 (a1dU 0xeca0e6ce806aea2ca84286ac84624152ed0a82604ebe106e619d484c11d8a20d5bc32918a03b0282a9b86524310708311811421241108c40a089206024902841c007e08c) (a1dN a1dZ
 (a1dU 0x7476061016657651534225343210a7986542301974883805409221141090c20a409106044c030218807e02d) a1dZ))
 (a1dU 0x3102b2cbbb231a42943998aa2109908544bb291a0831c881b9867523410638883570cea86420c1090a6e99d50c804c5120cc5bb2a19083041828ab76543201314303174eca68420c803222e9d94c90416b86245d3b2a19083080c28ba765432102f01838054092110c0c10a089406405202a007e14b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x29babb03289b8b1a12a1311a0845d3b202909d37148ba786540123a721a1805411221141082c20a089108c064050848430207e04e) a1dZ)
 (a1dU 0xe8cc700a60eaae4ca8a426284c862112ed4a682051f6106de6994d04823ea413dc34a8a118465242a8b965142038ca303841411205120c02a108a06085402c018807e08c) a1dZ)
 (a1dU 0x67547631760645375143223165420a987645321083d820f730ca842610b0a0aa6da150840e160a0d33cc212980bd20c8a76894235017e8189409211141084c10a089028c06404a032007e0ac) (a1dN a1dZ
 (a1dU 0x1c0d55d811995d0c8d50505884c829e259144c827ea41353cc1a1280cfc24479b864512039f6283809411241121084c40a108a06205023081c007e06d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRRRR : E19B.Tree :=
 (a1dN (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4c0460acc6e8e8a8c2a6a6248241350eca86421434a0ae299d50c806868a0d4c339a2900ce70c8a89763425019e8189841409211121084c10a089028a06204c034007e08d) a1dZ)
 (a1dU 0x776406534760845746145323252110b86975123408b690572d0ea24608f392062e59d504c823098144d33a2990845d150986a743251087a189821441209111084c08a108c052048234007e0ac) a1dZ)
 (a1dU 0x280ac4a0cacae8e244c6a268826410f6d4a86420dc4509e6da9508c05b48a0d5b43a92180b7c0c88796b5431206a21858054112090c0a109408886405024a032007e08c) (a1dN (a1dN a1dZ
 (a1dU 0xeea0caae4e2cac86426c848621134ec86a24150c5222add95080c69c0a0cc3d31a0a905430c4a87b6450231a70183811409221141084c02a089208c06405104a030407e08e) a1dZ)
 (a1dU 0x21d8c15819591c5cd10c9491444c82a259d148c425760154c3b229900ca2c01ab7695423019364830f72c8a460326c60619ead148c421d8625c3d32298904140c269ab85423016f81834412091110a0c08a209408906045202c007e0ec) a1dZ))
 (a1dU 0xeac04ea0e62d0e48e6ca86824c8a46212f0d4a84602b12106e1da54490c1922215c3b4aa190098c44189a765423014ec60372f0ca824607c4a0aada5d4d0840b7940d345ba91a0832018496ab753421030c303809441205120c10a209404882c019007e10b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x3654767506584735641232411230ba876423510a1a489750eca28065378906e25d950c806878a0dc3d32a19085010d0b78a6534120a401918094112211030c0c20a1094088464050430807e0ad) a1dZ)
 (a1dU 0x313a032829b1bac2ba289219b0a108544bb290a184554429a876524130866485152eca48206efc90669e19094c422286454bc3211a883fb0c48a9765341206dc1858114092051410a0c40a089026105202c007e0cc) a1dZ)
 (a1dU 0x706573404266745473465311322510a87965314207ac905152eca28406f5cc062699d4490c1ea8a14bb542299083d00d0896a75124307341858094052211110c0c20a4088254049030807e0ac) (a1dN a1dZ
 (a1dU 0xb022832b3a8aa3ab1a10a11918854bb4298210cbd241b69785201439b01838114092031210c0c20a4090888460454029007e04d) a1dZ)))
 (a1dU 0x1606306563473761875453424122150a897654213048d205530eca468027a2406e5a1d50c84133220cdbc329a100a6828189b765213404d2285134eca468206e45066da1d50c841308684db43a9a1082090c8897a65243102821838114211090c0c40a2090461048834007e12b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x75065054374675463152432121609b768524130a4a491750cea286414909069e6191484c28f0c85434ba918a05180c2b87965241039cc183805421211141088c40a029108a06045082c007e0ad) a1dZ)
 (a1dU 0x3b2983282a3398aba21298b211908544b3a2990847fc107b96a5214038fc4831374ca428611f860aa61d948d041e906254b45a91a0836f0c2769b85234016de183409203141090c04a089108c06405202a007e0cc) a1dZ)
 (a1dU 0x40ca02ac42e6e8d08e8c62a64284a1730cea28460ea940a6da1d50480dd4940bd4b42992083871427a6985324106ea185841405211121088c089108826204c034007e08c) (a1dN a1dZ
 (a1dU 0x13c182b03139b2a30a299289a090544b3a9810a4c24419b8675132409864838114412091030a0c08a409046045202901c007e04d) a1dZ))
 (a1dU 0x11c18c1951d5989d21cc88c5505484c22a5d908d441a3c82544bb29a10833b901ba68743521068889172ed0a84620b291062de59504c81a31414dbc32a1180abc28189a6751243067e285134eca468029485066de99508c41a006844bd329a10822c0c2897a65342104561838054211110c0c40a2090861048834007e16b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1bb2a38231bb0a329291a19088543cb2298815350d0987a6532140a66185805403221141090c20a409108886045084c030207e04e) a1dZ)
 (a1dU 0xec20ae04ce8aac4ca84a688c626421134cea86402d8e106ea59d14c805b1a20d5c3b2a1900b6328198b764532016c6303809421211140c10a409206084c02a018407e08c) a1dZ)
 (a1dU 0x637405406545678675524316123120a8976532401824883172ec84a602fd892226dd94c9042120c153cc32299083eb0d07a9865234017cc183809421211141084c40a209106025082c007e0ac) (a1dN a1dZ
 (a1dU 0x1038a3181933bab2bb21921a88905cc3b28091a4c24417b9865031429e2483821441209103090c08a409046105202841c007e04d) a1dZ))))
 (a1dU 0x76306530648587683756415242431120a78695324103cf08370f2ca4682079d2062ad9d08d440dd182455b3a91a081b63028ab6752341033060370cf4a6284075490ae19e94c9040df120cb453a89a101d5182968a752341037c303805441221108c10a408885202901c007e12b) (a1dN (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0xac0ca0e6ce688ae28c4668a44221530eca84207464a06e299d14c40a8d8a0d344b9aa1085150c8b7896451302a281838034412111090a0c10a089208c062048434007e08d) a1dZ)
 (a1dU 0x757676567306547843435211234210b9867523140874885730cea48206fa91062699d4d0481da0a1544bb2a11884510d098a764235108021898114212091050c0c08a2094064049030207e0ac) a1dZ)
 (a1dU 0x48ce6ace0ace648eaa26c42886421152cea46280e46106e699d4c9041c8a20d5c3b2a091839128198b76514320722303841405211120c20a089106404882841c007e08c) (a1dN (a1dN a1dZ
 (a1dU 0x4565047656531241232316409b876352104a92183821441203105088c02a089108c06045204903402a007e02f) a1dZ)
 (a1dU 0xec202404ac6ee86ca868a4c8a26421134ce86a42101210a2699d0d480602420dd4b39a2908404442ba967345201808883570ec86a421010a0aae1d90d480602140cc5bb1a290840418298b76345201808303809421211140c10a409206084c02a019007e10c) a1dZ))
 (a1dU 0x736061506476873715564512434221309687a52340160508370d4ea46802c092062ad9d0c9441901824d43b298a103333029a87653240163260370cf4a2684074c90ae19e948d0408e120cb453a89a101d3182968a7523410238303805441211108c10a408885202a01c007e12b) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x4e0a80ca48c6ac62828c4462a18034412091050a0c08a409108846025202901c007e00e) a1dZ)
 (a1dU 0x189c190188dd9961d50550cd4850841e6a19094c4227c2445cbb2a0990436242a9b7651234085e285805421209140c08a108c064051032018207e06c) a1dZ)
 (a1dU 0x7603665063672454741532514321087a9654130280b102f16d28a4602fec541e2da544d081f38a1343d4a91a083ab0c287b9a5432017b01838214052090c0a0294088864052049031007e0ac) (a1dN a1dZ
 (a1dU 0x1dcd81c411d8d9511894c944d0482e1da514c4826422854c3b2990a04bc4419b8765201349be483841411221103088c04a089106405202841c007e06d) a1dZ)))
 (a1dU 0xe2ceca0c20a70eca8d0866a84824462134d0ea2684092610aa5e19490c04bb420dd3c32918a0230482ba7865342012c690336ed0a86402658906ea1d950c805640c0d4c3b2a19082df1508ab675432013e8283809411241120c20a108c060454018807e10b) (a1dN (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x80ac6e808eeae8a4a26c268c442170ed28a62413b5142e5a1d4410ca67220bd44b288121d2924178ba6412530a3a309811441221103088c08a049406105202c018407e08d) a1dZ)
 (a1dU 0x331843383439b3a3a99a8920a291085c34ba9a100c92281a976853421083e49172cf0a8460318c906de61950c8060f8c8534c3a92188463182a6879543210924285841421203111088c04a109088a06401c007e0cc) a1dZ)
 (a1dU 0xe0cae4c0ca8ce68e468264a642a82152d0ea84620ecd20a25da94508c1dc8a13d344aa109839d0c2876a95342017701838094052411110a0c20a028c054049030807e08c) (a1dN a1dZ
 (a1dU 0xd5cc05019455d1895185850c88c2a59e1504c8268a213db44aa11884c62429b768453102990483809441221105090c20a029406085102c01a007e06d) a1dZ))
 (a1dU 0xeaca0e60c8ace68ce26848426a421172d4a84260d60909e6e9949040dac0c0cbdd42a19083590c26b78a5342016b2183403221141088c10a049088c064052029007e08c) (a1dN (a1dN (a1dN a1dZ
 (a1dU 0x1d819411951c850d94d490844c22dda91484c29e1214dbb42a109853e241b7986542310a80303803421205141090c40a209048886085102c01a007e06e) a1dZ)
 (a1dU 0x726016064687658452513424353210879a645320189d0a10f52ca28460dca10ae5e9950840e36a40cdc5329209847d24289b765431028fc283809403211140c10a208c064052030418807e0ac) a1dZ)
 (a1dU 0x1d5d901d9d619511948d0544c84c826e9d94c500a03140c55b4a98a10387142a9b68512304810283803409241104c40a088906104a03201c007e06c) (a1dN a1dZ
 (a1dU 0x6e0e4ca0a6c8ec24a86ca84226136f0c8a264141e81269e19144c8283500d345ba298904fe48189a7b4531209fc283821205141090c04a408886205104c03081a007e08d) a1dZ)))))

set_option maxRecDepth 100000 in
private def a1dTRRRR : E19B.Tree :=
  a1dN a1dTRRRRL (a1dU 0x3b282b8b2339833a0b2a4c1ba09911a9084c3d32a1908089882987a6543201113103530eca648203918126e1d950c840443014dc3b2a1900888601b98765423100c2885730eca846021851066e19d490c40319214dc33a9218086324187a965342101ac3050f52ca684023586061ea594d0840758a443d34aa190807814287a695432010f02838114212090c0a2094064051018807e1ca) a1dTRRRRR

set_option maxRecDepth 100000 in
private def a1dTRRR : E19B.Tree :=
  a1dN a1dTRRRL (a1dU 0x2a0c28650eaf08cd0e528b08c46a64221512cea486200d610aa259d490c041ac20dcc3b292188035482b987652430106a903570eca4862024ca0aae1d9490c0449940cdc33a91a080932429b867523401126483516eca4682024c60aa2dd948d004498c0cc5b3a9218809314298b67524301126283821409211140c10a088c06401a007e18a) a1dTRRRR

set_option maxRecDepth 100000 in
private def a1dTRR : E19B.Tree :=
  a1dN a1dTRRL (a1dU 0x248af02c904e0ead06b0ec6ca68642420f134ca486202de109e2699490c045bc20dc53b2a11880ba502b8a76542301174a03730eca864200dd10ae61d950c8041ba20bd44b2a11880922827a896542301124503370eca468200e090a6e1d948d0041c120c3dcb2a118803318287b96542301066303809421211140c409206082c019007e18a) a1dTRRR

set_option maxRecDepth 100000 in
private def a1dTR : E19B.Tree :=
  a1dN a1dTRL (a1dU 0x76435061707366725654172215344213098a6754231007d205314cea846020fa40659ee14c9040354414b3dc29920086a881ba8675243100eac11750cea486201d180aea19d490c043a300d3b5c29218806f482a76b85243010de902f5316a684201bc909ea62d4d080437920b4d45aa118806a14269a8b5423010d4283841421090a088a06405083101c007e1aa) a1dTRR

set_option maxRecDepth 100000 in
private def a1dT : E19B.Tree :=
  a1dN a1dTL (a1dU 0x657061404632653654158272143537210987a65432100b510530f4ca8640216a2069e61950c8402828153cc32a1900850501b789654321008e8a16f2d0a6842011110ade5a14d080422220bd4c32a19080563027a9865432010ac60316d2ea8462014490a2da5d508c0428920b3c5ca9a1080480c2678b95342010901838094112210c0c4091052034028807e1aa) a1dTR

set_option maxRecDepth 100000 in
private def a1dpre0 : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,2,130471312957701),(1281,2,134594481561861),(1537,2,134787755090181),(2305,2,184072504811781),(2561,2,184265778340101),(3073,2,186327362642181)]⟩,
   ⟨[63,1568,2336],[],[(224,3,205163983024656)]⟩,
   ⟨[63,224,1568,2336],[],[(321,4,166488137998596),(322,4,166488137998656),(324,4,166488137999376),(328,4,166488138007056),(336,4,166488138068496),(385,4,166488641315076),(386,4,166488641315136),(388,4,166488641315856),(392,4,166488641323536),(400,4,166488641384976),(577,4,133824911712516),(578,4,133824911712576),(580,4,133824911713296),(584,4,133824911720976),(592,4,133824911782416),(641,4,133825415028996),(642,4,133825415029056),(644,4,133825415029776),(648,4,133825415037456),(656,4,133825415098896),(769,4,167862191988996),(770,4,167862191989056),(772,4,167862191989776),(776,4,167862191997456),(784,4,167862192058896),(1089,4,135886496014596),(1090,4,135886496014656),(1092,4,135886496015376),(1096,4,135886496023056),(1104,4,135886496084496),(1153,4,135886999331076),(1154,4,135886999331136),(1156,4,135886999331856),(1160,4,135886999339536),(1168,4,135886999400976),(1281,4,169923776291076),(1282,4,169923776291136),(1284,4,169923776291856),(1288,4,169923776299536),(1296,4,169923776360976),(2113,4,201663920152836),(2114,4,201663920152896),(2116,4,201663920153616),(2120,4,201663920161296),(2128,4,201663920222736),(2177,4,201664423469316),(2178,4,201664423469376),(2180,4,201664423470096),(2184,4,201664423477776),(2192,4,201664423539216),(2561,4,203037974143236),(2562,4,203037974143296),(2564,4,203037974144016),(2568,4,203037974151696),(2576,4,203037974213136),(3073,4,205099558445316),(3074,4,205099558445376),(3076,4,205099558446096),(3080,4,205099558453776),(3088,4,205099558515216)]⟩,
   ⟨[63,224,1312,2592,3088],[],[(336,5,202763163415056),(400,5,202763918389776),(592,5,153478413693456),(656,5,153479168668176),(784,6,170117049889296)]⟩,
   ⟨[63,800,1184,1552,2144,2320],[],[(193,7,205163983020291),(194,7,205163983020336),(196,7,205163983020816),(200,7,205163983024656),(321,8,134807888863491),(322,8,134807888863536),(324,8,134807888864016),(328,8,134807888867856),(385,9,134739941138691),(386,9,134739941138736),(388,9,134739941139216),(392,9,134739941143056),(577,9,184410482942211),(578,9,184410482942256),(580,9,184410482942736),(584,9,184410482946576),(641,8,184415264448771),(642,8,184415264448816),(644,8,184415264449296),(648,8,184415264453136),(1089,10,188606632435971),(1090,10,188606632436016),(1092,10,188606632436496),(1096,10,188606632440336),(1281,11,171018741358851),(1282,11,171018741358896),(1284,11,171018741359376),(1288,11,171018741363216),(2177,10,205163983020291),(2178,10,205163983020336),(2180,10,205163983020816),(2184,10,205163983024656),(2561,11,204133190869251),(2562,11,204133190869296),(2564,11,204133190869776),(2568,11,204133190873616),(3073,12,205163983020291),(3074,12,205163983020336),(3076,12,205163983020816),(3080,12,205163983024656)]⟩,
   ⟨[63,224,1312,1552,2320,2592],[],[(321,13,151369265979651),(322,13,151369265979696),(324,13,151369265980176),(328,13,151369265984016),(385,13,151369517637891),(386,13,151369517637936),(388,13,151369517638416),(392,13,151369517642256),(577,13,167926364905731),(578,13,167926364905776),(580,13,167926364906256),(584,13,167926364910096),(641,13,167926616563971),(642,13,167926616564016),(644,13,167926616564496),(648,13,167926616568336),(769,14,167926616563971),(770,14,167926616564016),(772,14,167926616564496),(776,14,167926616568336),(1089,13,188606632435971),(1090,13,188606632436016),(1092,13,188606632436496),(1096,13,188606632440336),(1153,13,188606884094211),(1154,13,188606884094256),(1156,13,188606884094736),(1160,13,188606884098576),(2113,13,205163731362051),(2114,13,205163731362096),(2116,13,205163731362576),(2120,13,205163731366416),(2177,13,205163983020291),(2178,13,205163983020336),(2180,13,205163983020816),(2184,13,205163983024656),(3073,14,205163983020291),(3074,14,205163983020336),(3076,14,205163983020816),(3080,14,205163983024656)]⟩,
   ⟨[63,200,800,1184,1552,2144,2320],[],[(1288,15,134739941143056),(2568,15,184410482946576),(3080,16,205018524561936)]⟩,
   ⟨[63,416,1120,1552,2192,2312,2592],[],[(200,15,183174840926736),(584,17,200839236108816),(648,18,185506454581776),(1160,19,186400344650256)]⟩,
   ⟨[63,224,1296,1568,2192,2336,2568],[],[(328,20,200706360558096),(392,21,201805855408656),(1096,22,205099306856976),(1160,23,205027080942096)]⟩,
   ⟨[63,800,1184,1552,2144,2184,2320],[],[(328,15,200774559941136),(584,22,201933949452816),(1096,24,205018272842256),(1288,19,169855325258256)]⟩,
   ⟨[63,672,1312,1552,2144,2320,3080],[],[(200,15,188533651550736),(328,18,171018741363216),(392,21,169855325258256),(584,19,188666778698256),(776,25,203037722493456)]⟩,
   ⟨[63,800,1184,1552,2144,2320,3080],[],[(200,16,205018524561936),(328,19,204004090196496),(392,23,170950541918736),(584,23,204128660963856),(648,19,171147842040336)]⟩,
   ⟨[63,224,1312,1552,2184,2320,2592],[],[(328,16,204004090135056),(584,26,200835209576976),(776,18,201938730959376),(1096,24,205163731366416)]⟩,
   ⟨[63,224,1312,1552,2320,2592,3080],[],[(328,18,169854821941776),(392,18,169855325258256),(584,18,186605194396176),(648,18,186605697712656),(776,27,188671308608016)]⟩,
   ⟨[63,224,584,1296,1568,2192,2336,3080],[],[(321,28,170873031241986),(322,28,170873031242016),(324,28,170873031242256),(385,29,152186651947266),(386,29,152186651947296),(388,29,152186651947536),(641,30,202957191856386),(642,30,202957191856416),(644,30,202957191856656),(769,31,204133190873346),(770,31,204133190873376),(772,31,204133190873616),(1089,32,170933429158146),(1090,32,170933429158176),(1092,32,170933429158416),(1153,33,188525850083586),(1154,33,188525850083616),(1156,33,188525850083856),(2113,34,203987229032706),(2114,34,203987229032736),(2116,34,203987229032976),(2561,35,204124634493186),(2562,35,204124634493216),(2564,35,204124634493456)]⟩,
   ⟨[63,224,776,1168,1568,2128,2336,3080],[],[(321,36,152254096294146),(322,36,152254096294176),(324,36,152254096294416),(385,37,153354597777666),(386,37,153354597777696),(388,37,153354597777936),(577,37,202960463413506),(578,37,202960463413536),(580,37,202960463413776),(641,36,185369552437506),(642,36,185369552437536),(644,36,185369552437776),(1089,38,188533651489026),(1090,38,188533651489056),(1092,38,188533651489296),(1281,39,170881587622146),(1282,39,170881587622176),(1284,39,170881587622416),(2177,38,205091505389826),(2178,38,205091505389856),(2180,38,205091505390096),(2561,39,204124886151426),(2562,39,204124886151456),(2564,39,204124886151696)]⟩,
   ⟨[63,224,800,1096,1168,2312,2576,3104],[],[(321,40,151158879695106),(322,40,151158879695136),(324,40,151158879695376),(385,41,167656838873346),(386,41,167656838873376),(388,41,167656838873616),(577,41,167913530339586),(578,41,167913530339616),(580,41,167913530339856),(641,40,151353411453186),(642,40,151353411453216),(644,40,151353411453456),(1281,42,188606884098306),(1282,42,188606884098336),(1284,42,188606884098576),(1537,42,188671056888066),(1538,42,188671056888096),(1540,42,188671056888336),(2113,42,205018272903426),(2114,42,205018272903456),(2116,42,205018272903696),(2177,42,204954099990786),(2178,42,204954099990816),(2180,42,204954099991056)]⟩,
   ⟨[63,352,672,1160,1552,2320,2568,3104],[],[(193,43,202961470107906),(194,43,202961470107936),(196,43,202961470108176),(385,44,202961470107906),(386,44,202961470107936),(388,44,202961470108176),(577,45,170116798169346),(578,45,170116798169376),(580,45,170116798169616),(769,46,170117049827586),(770,46,170117049827616),(772,46,170117049827856),(1089,47,171147590381826),(1090,47,171147590381856),(1092,47,171147590382096),(1281,48,171147841978626),(1282,48,171147841978656),(1284,48,171147841978896),(2113,49,205155678241026),(2114,49,205155678241056),(2116,49,205155678241296),(2177,50,205159956492546),(2178,50,205159956492576),(2180,50,205159956492816)]⟩,
   ⟨[63,608,784,1160,1312,2208,2568,3088],[],[(193,51,153547619647746),(194,51,153547619647776),(196,51,153547619648016),(321,52,185514255986946),(322,52,185514255986976),(324,52,185514255987216),(385,53,203935890813186),(386,53,203935890813216),(388,53,203935890813456),(641,54,170113023295746),(642,54,170113023295776),(644,54,170113023296016),(1089,55,171143312191746),(1090,55,171143312191776),(1092,55,171143312192016),(1537,56,170113023357186),(1538,56,170113023357216),(1540,56,170113023357456),(2113,57,205163982962946),(2114,57,205163982962976),(2116,57,205163982963216),(2305,58,205163982962946),(2306,58,205163982962976),(2308,58,205163982963216)]⟩,
   ⟨[63,352,672,1096,1168,2320,2568,3104],[],[(193,59,167635699642626),(194,59,167635699642656),(196,59,167635699642896),(385,60,151160137924866),(386,60,151160137924896),(388,60,151160137925136),(577,60,151352153223426),(578,60,151352153223456),(580,60,151352153223696),(769,59,151369265983746),(770,59,151369265983776),(772,59,151369265984016),(1281,61,171018741301506),(1282,61,171018741301536),(1284,61,171018741301776),(1537,61,171147842040066),(1538,61,171147842040096),(1540,61,171147842040336),(2113,61,203854353543426),(2114,61,203854353543456),(2116,61,203854353543696),(2177,61,203919281307906),(2178,61,203919281307936),(2180,61,203919281308176)]⟩,
   ⟨[63,416,608,1160,1552,2320,2568,3104],[],[(193,62,167914536972546),(194,62,167914536972576),(196,62,167914536972816),(321,62,151433942089986),(322,62,151433942090016),(324,62,151433942090256),(641,63,186605697773826),(642,63,186605697773856),(644,63,186605697774096),(769,63,170117049827586),(770,63,170117049827616),(772,63,170117049827856),(1089,64,171147842040066),(1090,64,171147842040096),(1092,64,171147842040336),(1281,65,171147841978626),(1282,65,171147841978656),(1284,65,171147841978896),(2113,64,204129164280066),(2114,64,204129164280096),(2116,64,204129164280336),(2177,65,204129164341506),(2178,65,204129164341536),(2180,65,204129164341776)]⟩,
   ⟨[63,224,1160,1312,1552,2128,2312,2592],[],[(321,66,202763163353346),(322,66,202763163353376),(324,66,202763163353616),(385,67,186335920079106),(386,67,186335920079136),(388,67,186335920079376),(577,67,169906411942146),(578,67,169906411942176),(580,67,169906411942416),(641,66,153479168667906),(642,66,153479168667936),(644,66,153479168668176),(769,68,205099558453506),(770,68,205099558453536),(772,68,205099558453776),(1089,69,188598076059906),(1090,69,188598076059936),(1092,69,188598076060176),(2177,69,205027080880386),(2178,69,205027080880416),(2180,69,205027080880656),(3073,70,205163983024386),(3074,70,205163983024416),(3076,70,205163983024656)]⟩,
   ⟨[63,608,1184,1296,1544,2184,2336,2576],[],[(193,71,203025642897666),(194,71,203025642897696),(196,71,203025642897936),(321,71,153559699304706),(322,71,153559699304736),(324,71,153559699304976),(385,72,205031107473666),(386,72,205031107473696),(388,72,205031107473936),(641,73,170113023357186),(642,73,170113023357216),(644,73,170113023357456),(769,73,186609724244226),(770,73,186609724244256),(772,73,186609724244496),(1089,74,188671308607746),(1090,74,188671308607776),(1092,74,188671308608016),(2113,74,205159956431106),(2114,74,205159956431136),(2116,74,205159956431376),(3073,75,205163983024386),(3074,75,205163983024416),(3076,75,205163983024656)]⟩,
   ⟨[63,224,1160,1312,1552,2120,2320,2592],[],[(321,76,202831614456066),(322,76,202831614456096),(324,76,202831614456336),(385,77,186335920140546),(386,77,186335920140576),(388,77,186335920140816),(577,77,169906411942146),(578,77,169906411942176),(580,77,169906411942416),(641,76,153483446857986),(642,76,153483446858016),(644,76,153483446858256),(769,78,205099558453506),(770,78,205099558453536),(772,78,205099558453776),(1089,79,188598076059906),(1090,79,188598076059936),(1092,79,188598076060176),(2177,79,205027080941826),(2178,79,205027080941856),(2180,79,205027080942096),(3073,80,205163983024386),(3074,80,205163983024416),(3076,80,205163983024656)]⟩,
   ⟨[63,800,1120,1288,1552,2208,2320,2568],[],[(193,81,205163983024386),(194,81,205163983024416),(196,81,205163983024656),(321,82,186416199057666),(322,82,186416199057696),(324,82,186416199057936),(385,82,169923776360706),(386,82,169923776360736),(388,82,169923776360976),(577,82,186609472647426),(578,82,186609472647456),(580,82,186609472647696),(641,82,170117049827586),(642,82,170117049827616),(644,82,170117049827856),(1153,83,188671308607746),(1154,83,188671308607776),(1156,83,188671308608016),(2113,83,205099306856706),(2114,83,205099306856736),(2116,83,205099306856976),(3073,84,205163983024386),(3074,84,205163983024416),(3076,84,205163983024656)]⟩,
   ⟨[63,352,672,1096,1168,2312,2576,3104],[],[(193,85,167571023474946),(194,85,167571023474976),(196,85,167571023475216),(385,86,167588136173826),(386,86,167588136173856),(388,86,167588136174096),(577,86,167909503807746),(578,86,167909503807776),(580,86,167909503808016),(769,85,151369265983746),(770,85,151369265983776),(772,85,151369265984016),(1281,87,171018993021186),(1282,87,171018993021216),(1284,87,171018993021456),(1537,87,171147590320386),(1538,87,171147590320416),(1540,87,171147590320656),(2113,87,203918778052866),(2114,87,203918778052896),(2116,87,203918778053136),(2177,87,203854856798466),(2178,87,203854856798496),(2180,87,203854856798736)]⟩,
   ⟨[63,224,776,1296,1568,2336,2576,3080],[],[(321,88,152400058134786),(322,88,152400058134816),(324,88,152400058135056),(385,88,152400309793026),(386,88,152400309793056),(388,88,152400309793296),(577,88,185514255986946),(578,88,185514255986976),(580,88,185514255987216),(641,88,185514507645186),(642,88,185514507645216),(644,88,185514507645456),(1089,88,171018741362946),(1090,88,171018741362976),(1092,88,171018741363216),(1153,88,171018993021186),(1154,88,171018993021216),(1156,88,171018993021456),(2113,88,204132939215106),(2114,88,204132939215136),(2116,88,204132939215376),(2177,88,204133190873346),(2178,88,204133190873376),(2180,88,204133190873616)]⟩,
   ⟨[63,656,800,1096,1184,1284,2144,2320,2568],[],[(196,2,135831131141136),(580,34,184410482942736),(2180,30,201801828934416)]⟩,
   ⟨[63,200,800,1120,1288,1552,2208,2320,2564],[],[(324,11,169854821999376),(388,5,186347999667216),(1156,0,135903608775696)]⟩,
   ⟨[63,328,656,800,1184,1540,2144,2320,3080],[],[(196,2,203918777991696),(388,3,166626046780176),(2180,0,205027080938256)]⟩,
   ⟨[63,224,784,1096,1284,1568,2192,2336,2568],[],[(580,11,149234700661776),(644,16,149235455636496),(2116,17,201933949510416)]⟩,
   ⟨[63,608,776,1168,1312,2120,2208,2576,3076],[],[(196,11,203987229025296),(324,0,203029166044176),(388,3,205159956488976),(644,12,186605697643536)]⟩,
   ⟨[63,400,800,1120,1544,2120,2208,2564,3088],[],[(196,16,202956436874256),(324,30,203029166048016),(1156,32,205091505324816),(1284,38,205099306856976)]⟩,
   ⟨[63,584,800,1184,1296,2144,2184,2576,3076],[],[(196,5,202957191787536),(324,17,204128660898576),(388,0,203992262255376),(644,38,186601419584016)]⟩,
   ⟨[63,416,592,1288,1568,2144,2192,2568,3076],[],[(196,11,203025642955536),(324,34,204128661021456),(644,32,186605697770256),(772,12,203037974144016)]⟩,
   ⟨[63,656,800,1096,1184,1296,2144,2312,2564],[],[(196,39,134796312462096),(324,6,185248001500176),(388,5,167656838931216)]⟩,
   ⟨[63,328,656,800,1120,1540,2208,2320,3080],[],[(196,20,166622020121616),(388,10,166626046780176),(2116,13,203926830990096)]⟩,
   ⟨[63,400,608,1312,1544,2120,2208,2564,3088],[],[(196,6,202956436874256),(324,13,203029166048016),(1092,14,205086723941136),(1156,1,205087227134736)]⟩,
   ⟨[63,416,784,1096,1568,2144,2192,2568,3076],[],[(196,5,205087227134736),(324,10,205159453049616),(580,7,203029166105616),(644,1,186605697770256)]⟩]

set_option maxRecDepth 100000 in
private def a1dpre1 : List E19Cert.Row :=
  [⟨[63,400,592,800,1184,1288,2144,2568,3076],[],[(196,39,170933932536336),(324,17,133639691317776),(644,17,166819320312336)]⟩,
   ⟨[63,336,648,800,1120,1288,2208,2576,3076],[],[(196,22,152242016760336),(388,24,133640697889296),(580,24,166818313679376)]⟩,
   ⟨[63,224,800,1296,1544,2120,2192,2564,3104],[],[(324,24,203029166113296),(388,17,203029921088016),(1092,33,188594049528336),(1156,29,205155678302736)]⟩,
   ⟨[63,224,784,1092,1288,1568,2192,2336,2568],[],[(388,5,132678356779536),(644,6,166827373249296)]⟩,
   ⟨[63,224,784,1156,1288,1568,2192,2336,2568],[],[(324,10,151369517580816),(580,9,167926616441616),(2116,3,201934704488976)]⟩,
   ⟨[63,416,776,1104,1568,2144,2180,2576,3080],[],[(324,9,205159453172496),(580,25,203029166044176),(1284,23,205099558511376)]⟩,
   ⟨[63,352,776,1168,1568,2208,2308,2576,3080],[],[(196,6,205163983020816),(580,1,186609472517136),(644,40,203029921018896),(1092,19,205099306787856)]⟩,
   ⟨[63,416,784,1120,1544,2120,2180,2592,3088],[],[(324,10,205090750415376),(580,21,203029166105616),(1284,19,188606883968016)]⟩,
   ⟨[63,352,776,1184,1552,2192,2308,2592,3080],[],[(196,5,205031107473936),(580,4,204133190804496),(644,41,203029921018896),(1092,23,188606632436496)]⟩,
   ⟨[63,224,800,1296,1544,2120,2180,2576,3104],[],[(324,3,203029166113296),(580,1,204124634362896),(1092,4,188666778690576)]⟩,
   ⟨[63,224,800,1288,1552,2192,2308,2568,3104],[],[(580,25,204132939211536),(644,40,204133190869776),(1092,21,205163731362576),(1156,41,205163983020816)]⟩,
   ⟨[63,644,800,1096,1184,1296,2144,2312,2576],[],[(324,16,186347496416016),(3076,38,188671056819216)]⟩,
   ⟨[63,328,644,800,1120,1296,2208,2576,3080],[],[(2116,0,203991255626256),(2308,1,185385406906896)]⟩,
   ⟨[63,224,776,1168,1284,1568,2184,2336,2576],[],[(580,34,167926616499216),(644,35,133833971479056),(2116,24,201934704362256)]⟩,
   ⟨[63,800,1184,1296,1544,2144,2184,2308,2576],[],[(196,0,201874306449936),(580,23,204133190743056),(644,35,185514507514896),(1092,37,205163982897936)]⟩,
   ⟨[63,608,1168,1312,1544,2120,2208,2308,2576],[],[(196,34,201857193681936),(644,31,185506454451216),(1092,37,205090750407696)]⟩,
   ⟨[63,800,1184,1288,1552,2144,2192,2568,3076],[],[(196,1,188598830973456),(324,38,205099558446096),(388,35,188534406525456),(580,26,188662752166416),(644,36,204129164272656)]⟩,
   ⟨[63,608,776,1168,1312,2116,2208,2576,3080],[],[(388,24,205159956488976),(644,23,186605697643536),(1540,26,205163982955536)]⟩,
   ⟨[63,608,776,1168,1312,2208,2308,2576,3080],[],[(196,16,205163983020816),(644,35,203029921018896),(1092,31,205099306787856),(1540,36,186609724175376)]⟩,
   ⟨[63,592,648,800,1120,1288,2208,2320,3076],[],[(196,18,205018524561936),(324,16,167655832302096),(388,16,151164164456976)]⟩,
   ⟨[63,400,592,800,1120,1288,2208,2568,3076],[],[(196,20,169834689344016),(324,34,133639691317776),(644,34,166819320312336)]⟩,
   ⟨[63,352,784,1184,1544,2120,2192,2592,3076],[],[(196,16,205018272842256),(388,34,205091505390096),(580,33,203029166170896),(644,21,204129164280336)]⟩,
   ⟨[63,656,800,1092,1184,1288,2144,2320,2568],[],[(388,11,167656838935056),(2180,13,201938731020816)]⟩,
   ⟨[63,416,776,1168,1568,2144,2308,2576,3080],[],[(196,13,204133190812176),(580,32,186609724175376),(644,35,186605697647376),(1092,31,205163983020816)]⟩,
   ⟨[63,416,784,1120,1544,2116,2184,2592,3088],[],[(644,29,186605697704976),(1156,32,205159956362256),(1284,31,188671308481296)]⟩,
   ⟨[63,416,776,1120,1552,2192,2308,2592,3080],[],[(196,11,203935890752016),(580,29,204133190804496),(644,41,201938730959376),(1156,35,205163983020816)]⟩,
   ⟨[63,328,400,800,1184,1540,2144,2576,3080],[],[(196,28,132609905669136),(2180,30,203029921080336),(2308,31,202973549703696)]⟩,
   ⟨[63,648,800,1096,1184,1296,2144,2308,2576],[],[(196,2,134796312462096),(580,10,184410482877456),(1540,12,171147590382096)]⟩,
   ⟨[63,224,772,1168,1288,1568,2120,2336,2576],[],[(1092,24,135834402759696),(2180,24,201934704358416),(3076,25,205099558453776)]⟩,
   ⟨[63,608,1160,1312,1552,2120,2208,2320,2564],[],[(196,10,201857193620496),(324,30,201873803125776),(388,24,201874306380816),(1092,37,205159453176336)]⟩,
   ⟨[63,224,1160,1312,1552,2128,2312,2592,3076],[],[(324,31,204962153054736),(388,12,204958378181136),(580,12,188594049528336),(644,31,188663003886096),(772,25,205163983024656)]⟩,
   ⟨[63,328,644,800,1184,1296,2144,2576,3080],[],[(1092,30,170950038602256),(2308,32,185385658565136)]⟩,
   ⟨[63,224,772,1160,1312,1552,2192,2312,2592],[],[(1092,17,135964006691856),(2116,17,201805855400976),(3076,40,205163983024656)]⟩,
   ⟨[63,672,776,1168,1312,2144,2308,2576,3080],[],[(196,30,204133190812176),(580,38,186609472643856),(1092,19,205163983020816),(1540,36,204133190746896)]⟩,
   ⟨[63,608,1160,1312,1552,2116,2208,2320,2568],[],[(388,17,201874306380816),(644,19,186605697770256),(772,38,204132939088656)]⟩,
   ⟨[63,608,1184,1296,1544,2184,2336,2576,3076],[],[(196,32,188594552844816),(324,32,205099306795536),(388,40,205031107473936),(644,36,186605697647376),(772,36,170117049885456)]⟩,
   ⟨[63,328,400,800,1120,1540,2208,2576,3080],[],[(196,18,149102580089616),(2116,13,205090750346256),(2308,19,204004090135056)]⟩,
   ⟨[63,656,800,1096,1184,1296,2144,2308,2568],[],[(196,22,135831131144976),(580,9,184410482877456),(1540,23,171147590382096)]⟩,
   ⟨[63,224,772,1168,1288,1568,2128,2336,2568],[],[(1092,3,135834402698256),(2180,3,201934704358416),(3076,7,205099558453776)]⟩,
   ⟨[63,608,1168,1312,1544,2120,2208,2320,2564],[],[(196,9,201857193681936),(324,13,201865246684176),(388,3,201874306442256),(1092,15,205155426644496)]⟩]

set_option maxRecDepth 100000 in
private def a1dpre2 : List E19Cert.Row :=
  [⟨[63,224,1160,1312,1552,2120,2320,2592,3076],[],[(324,19,204957874864656),(388,23,204958378242576),(580,23,188594049528336),(644,19,188594552783376),(772,7,205163983024656)]⟩,
   ⟨[63,196,800,1120,1288,1552,2208,2320,2568],[],[(3076,14,205163982955536)]⟩,
   ⟨[63,672,776,1120,1296,2180,2336,2576,3080],[],[(324,33,204004090127376),(580,12,186609472520976),(1540,36,171147841978896)]⟩,
   ⟨[63,800,1184,1296,1544,2144,2180,2312,2576],[],[(324,12,204004341850896),(580,12,204133190746896),(1092,15,205099306787856)]⟩,
   ⟨[63,800,1120,1288,1552,2208,2320,2568,3076],[],[(196,14,205163982955536),(324,36,205099306856976),(388,36,188606884037136),(580,36,205163731304976),(644,36,188671308608016)]⟩,
   ⟨[63,592,648,800,1120,1296,2208,2312,3076],[],[(196,42,166750869267216),(324,6,151163157885456),(388,6,167656838873616)]⟩,
   ⟨[63,400,584,800,1120,1288,2208,2576,3076],[],[(196,27,166750869140496),(324,9,133639691256336),(644,9,166819320312336)]⟩,
   ⟨[63,416,784,1120,1544,2120,2192,2592,3076],[],[(196,6,205018272842256),(324,9,205090750415376),(580,8,203025139639056),(644,4,204124886151696)]⟩,
   ⟨[63,224,784,1288,1568,2180,2336,2568,3088],[],[(324,8,204004341724176),(580,7,203037722551056),(1092,7,205099306730256)]⟩]

private def a1dpre : List E19Cert.Row :=
  a1dpre0 ++ a1dpre1 ++ a1dpre2

set_option maxRecDepth 100000 in
private def a1dstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1dT : a1dT.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
  have ha1dTLLLLL : a1dTLLLLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLLLR : a1dTLLLLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLLL : a1dTLLLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLLLL
    exact E19B.Tree.all_node_of ha1dTLLLLL (by decide +kernel) ha1dTLLLLR
  have ha1dTLLLRL : a1dTLLLRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLLRR : a1dTLLLRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLLR : a1dTLLLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLLLR
    exact E19B.Tree.all_node_of ha1dTLLLRL (by decide +kernel) ha1dTLLLRR
  have ha1dTLLL : a1dTLLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLLL
    exact E19B.Tree.all_node_of ha1dTLLLL (by decide +kernel) ha1dTLLLR
  have ha1dTLLRLL : a1dTLLRLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLRLR : a1dTLLRLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLRL : a1dTLLRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLLRL
    exact E19B.Tree.all_node_of ha1dTLLRLL (by decide +kernel) ha1dTLLRLR
  have ha1dTLLRRL : a1dTLLRRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLRRR : a1dTLLRRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLLRR : a1dTLLRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLLRR
    exact E19B.Tree.all_node_of ha1dTLLRRL (by decide +kernel) ha1dTLLRRR
  have ha1dTLLR : a1dTLLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLLR
    exact E19B.Tree.all_node_of ha1dTLLRL (by decide +kernel) ha1dTLLRR
  have ha1dTLL : a1dTLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLL
    exact E19B.Tree.all_node_of ha1dTLLL (by decide +kernel) ha1dTLLR
  have ha1dTLRLLL : a1dTLRLLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRLLR : a1dTLRLLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRLL : a1dTLRLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLRLL
    exact E19B.Tree.all_node_of ha1dTLRLLL (by decide +kernel) ha1dTLRLLR
  have ha1dTLRLRL : a1dTLRLRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRLRR : a1dTLRLRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRLR : a1dTLRLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLRLR
    exact E19B.Tree.all_node_of ha1dTLRLRL (by decide +kernel) ha1dTLRLRR
  have ha1dTLRL : a1dTLRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLRL
    exact E19B.Tree.all_node_of ha1dTLRLL (by decide +kernel) ha1dTLRLR
  have ha1dTLRRLL : a1dTLRRLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRRLR : a1dTLRRLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRRL : a1dTLRRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLRRL
    exact E19B.Tree.all_node_of ha1dTLRRLL (by decide +kernel) ha1dTLRRLR
  have ha1dTLRRRL : a1dTLRRRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRRRR : a1dTLRRRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTLRRR : a1dTLRRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLRRR
    exact E19B.Tree.all_node_of ha1dTLRRRL (by decide +kernel) ha1dTLRRRR
  have ha1dTLRR : a1dTLRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLRR
    exact E19B.Tree.all_node_of ha1dTLRRL (by decide +kernel) ha1dTLRRR
  have ha1dTLR : a1dTLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTLR
    exact E19B.Tree.all_node_of ha1dTLRL (by decide +kernel) ha1dTLRR
  have ha1dTL : a1dTL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTL
    exact E19B.Tree.all_node_of ha1dTLL (by decide +kernel) ha1dTLR
  have ha1dTRLLLL : a1dTRLLLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLLLR : a1dTRLLLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLLL : a1dTRLLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRLLL
    exact E19B.Tree.all_node_of ha1dTRLLLL (by decide +kernel) ha1dTRLLLR
  have ha1dTRLLRL : a1dTRLLRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLLRR : a1dTRLLRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLLR : a1dTRLLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRLLR
    exact E19B.Tree.all_node_of ha1dTRLLRL (by decide +kernel) ha1dTRLLRR
  have ha1dTRLL : a1dTRLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRLL
    exact E19B.Tree.all_node_of ha1dTRLLL (by decide +kernel) ha1dTRLLR
  have ha1dTRLRLL : a1dTRLRLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLRLR : a1dTRLRLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLRL : a1dTRLRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRLRL
    exact E19B.Tree.all_node_of ha1dTRLRLL (by decide +kernel) ha1dTRLRLR
  have ha1dTRLRRL : a1dTRLRRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLRRR : a1dTRLRRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRLRR : a1dTRLRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRLRR
    exact E19B.Tree.all_node_of ha1dTRLRRL (by decide +kernel) ha1dTRLRRR
  have ha1dTRLR : a1dTRLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRLR
    exact E19B.Tree.all_node_of ha1dTRLRL (by decide +kernel) ha1dTRLRR
  have ha1dTRL : a1dTRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRL
    exact E19B.Tree.all_node_of ha1dTRLL (by decide +kernel) ha1dTRLR
  have ha1dTRRLLL : a1dTRRLLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRLLR : a1dTRRLLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRLL : a1dTRRLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRRLL
    exact E19B.Tree.all_node_of ha1dTRRLLL (by decide +kernel) ha1dTRRLLR
  have ha1dTRRLRL : a1dTRRLRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRLRR : a1dTRRLRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRLR : a1dTRRLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRRLR
    exact E19B.Tree.all_node_of ha1dTRRLRL (by decide +kernel) ha1dTRRLRR
  have ha1dTRRL : a1dTRRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRRL
    exact E19B.Tree.all_node_of ha1dTRRLL (by decide +kernel) ha1dTRRLR
  have ha1dTRRRLL : a1dTRRRLL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRRLR : a1dTRRRLR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRRL : a1dTRRRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRRRL
    exact E19B.Tree.all_node_of ha1dTRRRLL (by decide +kernel) ha1dTRRRLR
  have ha1dTRRRRL : a1dTRRRRL.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRRRR : a1dTRRRRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by decide +kernel
  have ha1dTRRRR : a1dTRRRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRRRR
    exact E19B.Tree.all_node_of ha1dTRRRRL (by decide +kernel) ha1dTRRRRR
  have ha1dTRRR : a1dTRRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRRR
    exact E19B.Tree.all_node_of ha1dTRRRL (by decide +kernel) ha1dTRRRR
  have ha1dTRR : a1dTRR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTRR
    exact E19B.Tree.all_node_of ha1dTRRL (by decide +kernel) ha1dTRRR
  have ha1dTR : a1dTR.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dTR
    exact E19B.Tree.all_node_of ha1dTRL (by decide +kernel) ha1dTRR
  have ha1dT : a1dT.all (E19C.rowD 12 6 3 4096 0 4096 2 a1dT) = true := by
    unfold a1dT
    exact E19B.Tree.all_node_of ha1dTL (by decide +kernel) ha1dTR
  exact ha1dT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1dpre : a1dpre.all (E19C.phQ 12 6 3 9 [20,21,22,20,21,20,21,20,21] a1dpre a1dT) = true := by
  have h0 : a1dpre0.all (E19C.phQ 12 6 3 9 [20,21,22,20,21,20,21,20,21] a1dpre a1dT) = true := by decide +kernel
  have h1 : a1dpre1.all (E19C.phQ 12 6 3 9 [20,21,22,20,21,20,21,20,21] a1dpre a1dT) = true := by decide +kernel
  have h2 : a1dpre2.all (E19C.phQ 12 6 3 9 [20,21,22,20,21,20,21,20,21] a1dpre a1dT) = true := by decide +kernel
  have e : a1dpre = a1dpre0 ++ a1dpre1 ++ a1dpre2 := rfl
  refine (congrArg (fun l => List.all l (E19C.phQ 12 6 3 9 [20,21,22,20,21,20,21,20,21] a1dpre a1dT)) e).trans ?_
  simp only [List.all_append, h0, h1, h2, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1dstart : E19C.startPh 12 6 a1dpre a1dstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro L b hb hcard hle hsize hlin _hcov hA hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 4096 0 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun _ _ S _ => E19C.card_le_big (by norm_num) S)
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨x0, bx0, hx0⟩ := hA
  have x0T : x0 ∈ (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) := Finset.mem_filter.mpr ⟨bx0, by omega⟩
  have cE : 2 < ((b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).erase x0).card := by
    rw [Finset.card_erase_of_mem x0T]; omega
  obtain ⟨x1, m1, x2, m2, x3, m3, n12, n13, n23⟩ := Finset.two_lt_card.mp cE
  obtain ⟨h01, t1⟩ := Finset.mem_erase.mp m1
  obtain ⟨bx1, s1⟩ := Finset.mem_filter.mp t1
  obtain ⟨h02, t2⟩ := Finset.mem_erase.mp m2
  obtain ⟨bx2, s2⟩ := Finset.mem_filter.mp t2
  obtain ⟨h03, t3⟩ := Finset.mem_erase.mp m3
  obtain ⟨bx3, s3⟩ := Finset.mem_filter.mp t3
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, ne_l1_l2, ne_l1_l3, ne_l2_l3⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (L.filter fun a => x0 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨l4, hl4, l5, hl5, ne_l4_l5⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl4, xl4, cl4⟩ := Finset.mem_filter.mp hl4
  obtain ⟨hLl5, xl5, cl5⟩ := Finset.mem_filter.mp hl5
  obtain ⟨l6, hl6, l7, hl7, ne_l6_l7⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl6, xl6, cl6⟩ := Finset.mem_filter.mp hl6
  obtain ⟨hLl7, xl7, cl7⟩ := Finset.mem_filter.mp hl7
  obtain ⟨l8, hl8, l9, hl9, ne_l8_l9⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x3 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl8, xl8, cl8⟩ := Finset.mem_filter.mp hl8
  obtain ⟨hLl9, xl9, cl9⟩ := Finset.mem_filter.mp hl9
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx0
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx0
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx0
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have il4 := inter_single hlin hLl4 hb (Ne.symm bl4) xl4 bx1
  have bl5 : b ≠ l5 := fun h => by subst h; omega
  have il5 := inter_single hlin hLl5 hb (Ne.symm bl5) xl5 bx1
  have bl6 : b ≠ l6 := fun h => by subst h; omega
  have il6 := inter_single hlin hLl6 hb (Ne.symm bl6) xl6 bx2
  have bl7 : b ≠ l7 := fun h => by subst h; omega
  have il7 := inter_single hlin hLl7 hb (Ne.symm bl7) xl7 bx2
  have bl8 : b ≠ l8 := fun h => by subst h; omega
  have il8 := inter_single hlin hLl8 hb (Ne.symm bl8) xl8 bx3
  have bl9 : b ≠ l9 := fun h => by subst h; omega
  have il9 := inter_single hlin hLl9 hb (Ne.symm bl9) xl9 bx3
  have e_l1_l4 := ne_of_point il1 il4 (Ne.symm h01)
  have e_l1_l5 := ne_of_point il1 il5 (Ne.symm h01)
  have e_l2_l4 := ne_of_point il2 il4 (Ne.symm h01)
  have e_l2_l5 := ne_of_point il2 il5 (Ne.symm h01)
  have e_l3_l4 := ne_of_point il3 il4 (Ne.symm h01)
  have e_l3_l5 := ne_of_point il3 il5 (Ne.symm h01)
  have e_l1_l6 := ne_of_point il1 il6 (Ne.symm h02)
  have e_l1_l7 := ne_of_point il1 il7 (Ne.symm h02)
  have e_l2_l6 := ne_of_point il2 il6 (Ne.symm h02)
  have e_l2_l7 := ne_of_point il2 il7 (Ne.symm h02)
  have e_l3_l6 := ne_of_point il3 il6 (Ne.symm h02)
  have e_l3_l7 := ne_of_point il3 il7 (Ne.symm h02)
  have e_l1_l8 := ne_of_point il1 il8 (Ne.symm h03)
  have e_l1_l9 := ne_of_point il1 il9 (Ne.symm h03)
  have e_l2_l8 := ne_of_point il2 il8 (Ne.symm h03)
  have e_l2_l9 := ne_of_point il2 il9 (Ne.symm h03)
  have e_l3_l8 := ne_of_point il3 il8 (Ne.symm h03)
  have e_l3_l9 := ne_of_point il3 il9 (Ne.symm h03)
  have e_l4_l6 := ne_of_point il4 il6 n12
  have e_l4_l7 := ne_of_point il4 il7 n12
  have e_l5_l6 := ne_of_point il5 il6 n12
  have e_l5_l7 := ne_of_point il5 il7 n12
  have e_l4_l8 := ne_of_point il4 il8 n13
  have e_l4_l9 := ne_of_point il4 il9 n13
  have e_l5_l8 := ne_of_point il5 il8 n13
  have e_l5_l9 := ne_of_point il5 il9 n13
  have e_l6_l8 := ne_of_point il6 il8 n23
  have e_l6_l9 := ne_of_point il6 il9 n23
  have e_l7_l8 := ne_of_point il7 il8 n23
  have e_l7_l9 := ne_of_point il7 il9 n23
  have wsnd : [b, l1, l2, l3, l4, l5, l6, l7, l8, l9].Nodup := by
    simp [List.nodup_cons, e_l1_l4, e_l1_l5, e_l2_l4, e_l2_l5, e_l3_l4, e_l3_l5, e_l1_l6, e_l1_l7, e_l2_l6, e_l2_l7, e_l3_l6, e_l3_l7, e_l1_l8, e_l1_l9, e_l2_l8, e_l2_l9, e_l3_l8, e_l3_l9, e_l4_l6, e_l4_l7, e_l5_l6, e_l5_l7, e_l4_l8, e_l4_l9, e_l5_l8, e_l5_l9, e_l6_l8, e_l6_l9, e_l7_l8, e_l7_l9, ne_l1_l2, ne_l1_l3, ne_l2_l3, ne_l4_l5, ne_l6_l7, ne_l8_l9, bl1, bl2, bl3, bl4, bl5, bl6, bl7, bl8, bl9, Ne.symm e_l1_l4, Ne.symm e_l1_l5, Ne.symm e_l2_l4, Ne.symm e_l2_l5, Ne.symm e_l3_l4, Ne.symm e_l3_l5, Ne.symm e_l1_l6, Ne.symm e_l1_l7, Ne.symm e_l2_l6, Ne.symm e_l2_l7, Ne.symm e_l3_l6, Ne.symm e_l3_l7, Ne.symm e_l1_l8, Ne.symm e_l1_l9, Ne.symm e_l2_l8, Ne.symm e_l2_l9, Ne.symm e_l3_l8, Ne.symm e_l3_l9, Ne.symm e_l4_l6, Ne.symm e_l4_l7, Ne.symm e_l5_l6, Ne.symm e_l5_l7, Ne.symm e_l4_l8, Ne.symm e_l4_l9, Ne.symm e_l5_l8, Ne.symm e_l5_l9, Ne.symm e_l6_l8, Ne.symm e_l6_l9, Ne.symm e_l7_l8, Ne.symm e_l7_l9, Ne.symm ne_l1_l2, Ne.symm ne_l1_l3, Ne.symm ne_l2_l3, Ne.symm ne_l4_l5, Ne.symm ne_l6_l7, Ne.symm ne_l8_l9, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bl4, Ne.symm bl5, Ne.symm bl6, Ne.symm bl7, Ne.symm bl8, Ne.symm bl9]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_a1dpre chk_a1dstart chk_a1dT L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2, l3, l4, l5, l6, l7, l8, l9] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show E19C.wantS 6 (20 + 0) [b].toFinset l1
      refine E19C.wantS_star (Ws := [b]) (List.Nodup.sublist (List.take_sublist 1 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx0 xl1 cl1 ?_
      simp [hcard]
    | 1, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, l1]) (List.Nodup.sublist (List.take_sublist 2 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx0 xl2 cl2 ?_
      simp [hcard, cl1, xl1]
    | 2, _ =>
      show E19C.wantS 6 (20 + 2) [b, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, l1, l2]) (List.Nodup.sublist (List.take_sublist 3 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx0 xl3 cl3 ?_
      simp [hcard, cl1, xl1, cl2, xl2]
    | 3, _ =>
      show E19C.wantS 6 (20 + 0) [b, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, l1, l2, l3]) (List.Nodup.sublist (List.take_sublist 4 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl4 cl4 ?_
      simp [hcard, cl1, not_on il1 h01 bx1, cl2, not_on il2 h01 bx1, cl3, not_on il3 h01 bx1]
    | 4, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1, l2, l3, l4].toFinset l5
      refine E19C.wantS_star (Ws := [b, l1, l2, l3, l4]) (List.Nodup.sublist (List.take_sublist 5 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl5 cl5 ?_
      simp [hcard, cl1, not_on il1 h01 bx1, cl2, not_on il2 h01 bx1, cl3, not_on il3 h01 bx1, cl4, xl4]
    | 5, _ =>
      show E19C.wantS 6 (20 + 0) [b, l1, l2, l3, l4, l5].toFinset l6
      refine E19C.wantS_star (Ws := [b, l1, l2, l3, l4, l5]) (List.Nodup.sublist (List.take_sublist 6 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl6 cl6 ?_
      simp [hcard, cl1, not_on il1 h02 bx2, cl2, not_on il2 h02 bx2, cl3, not_on il3 h02 bx2, cl4, not_on il4 (Ne.symm n12) bx2, cl5, not_on il5 (Ne.symm n12) bx2]
    | 6, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1, l2, l3, l4, l5, l6].toFinset l7
      refine E19C.wantS_star (Ws := [b, l1, l2, l3, l4, l5, l6]) (List.Nodup.sublist (List.take_sublist 7 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl7 cl7 ?_
      simp [hcard, cl1, not_on il1 h02 bx2, cl2, not_on il2 h02 bx2, cl3, not_on il3 h02 bx2, cl4, not_on il4 (Ne.symm n12) bx2, cl5, not_on il5 (Ne.symm n12) bx2, cl6, xl6]
    | 7, _ =>
      show E19C.wantS 6 (20 + 0) [b, l1, l2, l3, l4, l5, l6, l7].toFinset l8
      refine E19C.wantS_star (Ws := [b, l1, l2, l3, l4, l5, l6, l7]) (List.Nodup.sublist (List.take_sublist 8 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl8 cl8 ?_
      simp [hcard, cl1, not_on il1 h03 bx3, cl2, not_on il2 h03 bx3, cl3, not_on il3 h03 bx3, cl4, not_on il4 (Ne.symm n13) bx3, cl5, not_on il5 (Ne.symm n13) bx3, cl6, not_on il6 (Ne.symm n23) bx3, cl7, not_on il7 (Ne.symm n23) bx3]
    | 8, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1, l2, l3, l4, l5, l6, l7, l8].toFinset l9
      refine E19C.wantS_star (Ws := [b, l1, l2, l3, l4, l5, l6, l7, l8]) (List.Nodup.sublist (List.take_sublist 9 [b, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl9 cl9 ?_
      simp [hcard, cl1, not_on il1 h03 bx3, cl2, not_on il2 h03 bx3, cl3, not_on il3 h03 bx3, cl4, not_on il4 (Ne.symm n13) bx3, cl5, not_on il5 (Ne.symm n13) bx3, cl6, not_on il6 (Ne.symm n23) bx3, cl7, not_on il7 (Ne.symm n23) bx3, cl8, xl8]
