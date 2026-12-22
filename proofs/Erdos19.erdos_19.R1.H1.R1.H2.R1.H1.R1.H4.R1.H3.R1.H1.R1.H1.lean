import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, every point of `b` on at most one 3-point line, has a proper colouring of its intersecting lines with 12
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
Here: one catalog bounded by s ≤ 1, no witness lines. Each catalog row is checked by the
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

private abbrev a1aN := E19B.Tree.node

private abbrev a1aZ := E19B.Tree.leaf

private abbrev a1aU := E19B.unpack 12 9

set_option maxRecDepth 100000 in
private def a1aTLLLLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x1d9821d4d1026094de1a1d8d590dc48d144482629d95004ca68c8180540321108894062038007e028) a1aZ)
 (a1aU 0x44a310ab298c24b8922c0b1aba242bb32a193990083b4dc219082b76481da6e0d08415bb220ed37064820add908769b83214056ec823b4dc190822b7640aa5ae10c8415bac4152d7068420add610a96b83241056eb0454b5c190a02b75812a5ae0c84115bac05881500b0068018207e146) a1aZ)
 (a1aU 0x32c3a1c1abb20239b2a01bac12b4c3cc1bb10908854c3b192a00a2b006ade5944d08113281316ce284a6088901a796805134243c20c3db48aa190225a02ae1d90548c110c0372f0ca062848748198a764250314316055cc31a0a81204a06ae5a0d410490a483750ce480a62861c079b86534012428c0bcdb421a8812045069da60c9500508183411140a088a060407e1c6) (a1aN (a1aN a1aZ
 (a1aU 0x1d95951921cd90e04c9da061cd48c49080542a5da15084c282483805421209180c40a8091070007e029) a1aZ)
 (a1aU 0x42b24b1389b28a43bc942b41b92b2a1919082083cc53292098486209e629949040e43102f12d44a8261218427896a25410390c20b54c3990aa0408c09aa61cc8541204602d2f50264a80f1282697a813250478940b3cc51892a03c45099e628c49411e2283811421240c80b0018807e147) a1aZ))
 (a1aU 0x8075643672a95348451723a934165538763648221100a69875432102ff004dc3b2a181097b0126e1d950c804bd805370eca864205ec01a69875432102ed205cc3b2a081914e812e61d9504c08a7405730eca8264053a01a97685423102e42254bb42a109817210aa5da150840cb90830d52ea8642057700869a74532102bb404d43b2a08191018126a1d9504c0880c05350eca8264040601a987635421026a8254c3b1aa09013540aa61d8d504089aa0352f0ca684204d484a978653412026a4154bc329a081135206a619cc9504090609530ce64a28048302a986732510424180d4b4391aa08120a12a5a1c8d45009050552d0e46a208482819a768324510211224d3b41920a810890a69da0c904148448324112089038007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x1d9595181521cd60dd05a0c9cca1c58c4908042a61d950c8427e701750ec4286a1393019a7861234509c940d4bb42a10984d4906a61d8c9500670303805421209180c40a8091007e0a8) a1aZ)
 (a1aU 0x433ca1283b2a19aca43922bc132a1241b18908804b5c3aa190841b8026da1cc95041fd8034d70e28a64100a40b986734251073500d4c338192a0bb21065ade104d48200d01530ec86a420e6601b987630524176240cd43b218812b90a06ea19cd00495c8483211140a088a060438007e147) a1aZ)
 (a1aU 0x3ab21c132a1bbb21a8a29c3b1c4a924c10b28108804c3d32a190832221261e9950c4819110530f4ca86204c8881a987635421059b0254c3b1aa0902cd80aa61d8d5040966c03512eca68420b3504a897653412059a81544bb29a0812cd405ae1e490d44142488d70f24862a0a12426b87924310550920b45bca11a88284511a2de508c54142284d16f284620aa1141687a95423104a862343d4aa1098254309a1ea550840d2a18388144122091070007e246) (a1aN a1aZ
 (a1aU 0x90e2c0af04ce0ca688f0c8b070c48ea46264212111410a0c02a0860438007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLLLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xaece0ca8c0f086ab02f04ca92308c464822461809405211140c02a2038007e008) a1aZ)
 (a1aU 0x43832a1ba1b0242b1322c0bc39923b240890929854c3b2a19083db00aa61d950c805ed803530ec8a2460f1a02a987645120378d00d44bb2a09183c640aa25d950480de320370f4ca82460ea282b87a654120375140dbc532289183a860ade29914480dd4303111088c40a2098068007e147) a1aZ)
 (a1aU 0x9730542866715480843657195488643567941231209b67a10254357e804db3d0812a1ac7202a59e0090d454984152cf04086a2a4c109b68a1034525cd8054b3c0829a12d6882a59e0054d096b42152ed08264a086920a97681432504348854b3c20992828e282a59e050c9414712134f0c6a4820985209a7865324104c2884d43b1a92082a52826a1d94c904152921350eca64820913209a8763524104898854c3b1aa1082e0982a61d94d0841704a1084c0289050838007e266) (a1aN a1aZ
 (a1aU 0x3282c398b24ba9403b421b41abab439a21909084c3b52a19084a210a61da950c80651083530ec846a2122602a987642350191300d44bb121a8848940aa25d890d40644a0314f2ca68421222828a79653420191140c3d4b1aa10848860a1ea58d508064430380944122111098068007e147) a1aZ))
 (a1aU 0x43832a1aa3c3322c93c032490abcc2a1941bc92909884d33c2299081e260269a1d14c840f1281512ec68a42068908a897634251034482544bb1a10a81a240aa25d8d08414d120352d0e68a42074888a96873425103a44254b439a10a81d220aa5a1cd08414e910352cf068a42074848a96783425103a42254b3c1a10a81d210aa59e0d08414e908314f2ca684206e2888a79653241037142453cb2990a01b8a0a29e594c8410dc50314ed2a684206e2488a76953241037122453b4a990a01b890a29da54c8410dc48352f0ca8642057188a97865423102b8c254bc32a109815c60aa5e1950840cae30352ed0a8642057148a97685423102b8a254bb42a109815c50aa5da150840cae283841420e0098007e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xd0a8c8aa8d0eeca890e46a4e8c642240621821441090c08a0498068030207e009) a1aZ)
 (a1aU 0x43832a1bab23b2c084311ac1a2b29c30b909892054c3b109a2845b00aa61d884d0162d803530ec2a486113902a987615240389c80d4c3b0a9a103c610aa61d854d009e308316f2c8264a1122828b79641320589140cdc5328a11842460a6e29945080e12303411140c08a2098068007e147) a1aZ)
 (a1aU 0x500ace728aec912e08a6d30426d122c46cae22648134cf66420a8d7d009a76b3210546be405cbb41a882132f022e5da0d405099780952cf64620a8d7b00a976b2310546bd404dbb429882132e8226dda14c05099740952ed06482a0ab908a976832145055c8254b3c1920a82ae222a59e0c851415710934f0c684a20b85089a7863452105c2824d43b1a12882e12226a1d8d148417090952f0c864a20b8308a97864352105c18254c3b2192882e0a22a61d90d484170509084c028c04a038007e286) (a1aN a1aZ
 (a1aU 0xe8d0a0ca8c0b3046eb02eeac6e304c42626481221141090c02a0490838007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLLL : E19B.Tree :=
  a1aN a1aTLLLLL (a1aU 0x7065408a5174625976418303a429748653212a98163210ba9765432101ac604c3d32192880d221261e990c85406910530f4c86420a348819876a4325101a4224c3b52190a80d210a61da90c8414690830ed52a86420317008796b5403211634043cdb2a01908b1902a61d950c84054c09530eca862402a602a987654310215300c4bb5a821908b160225ed9410c8458a81512eca684202a504a897653412015281544bb29a0810a9405aea1c150c844c981530ec6a842021484a987635412010a4154c3b1aa081085206a619cd5084042889530ce6a824021442a986735410210a20cc3b582a1908b0e0261ed8150c8458681152ec6a84202a3048a97635412015181454bb1aa0810a8c06daa1d410c844c581350eca68420212849a876534120109414d43b29a081084a066a19d4d084042489350cea68240212429a86753410210920dd343aa0190898702629d950c84042309314eca862402118298a76543102108c0cc533aa19080845126299d50c48042285314cea8620421141a98765432101006254c3b2a189008030aa61d950c4084018384142121007e5e4) a1aTLLLLR

set_option maxRecDepth 100000 in
private def a1aTLLLRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x20595dc1950c0de151c9a118ca5a1d10c884541ee258144d0a6f881405211108c02a4052038007e028) a1aZ)
 (a1aU 0x7541837465048653758642063547298132621107b98615403272a605bc4b28a181394d02a61d884150dce381209105082c10a4052007e067) a1aZ)
 (a1aU 0x403ab238431281cab3a134ba9c4a2b133a989920884c53b2a190827a40661e9950c8413d10312d6e26a08499540b897643021544280c4db389a821265302e1e590c08551090350ed22408a696441986b71305424c9a045cbb21900aa20c0662d9c4c15093258116f2c86402a882818a7691240534b120c3d34a19082a045061daa50c841502183811409084c2034007e1c6) (a1aN a1aZ
 (a1aU 0x141d8ea24905da1d950c9159c8c555a0908d04402ea1d950c80641805752f08a620523a80ba98754310291d205d43b2a1180bce80aa5a1cc95041ef20534ed04a8620fd8829a7865243107ec2154c3b189228464a0aa619c4c914232484c02a109408a060838007e127) a1aZ))
 (a1aU 0x401bb2a023c29b4321bab832a1a9b5490d4c209091085d3b49a29081ae602e9e58d14840d7281314ec86a4206a90298a7643520135480dd4bb292188192302629d8d094409d105314ec684a024e88198a67342510274214c5339a128093a1061e9a50d4840d6d010f52c86a4206b640ba876345210353015d43b1a29009a9806269d8950c40c8981750ec864a204e482ba87643250127240dd433a1928813910aea19d0c94049c883314ec864a20642c0ab8762543102714155c3b12a180938a06ae19c950c409c485570ce4a86024e241ba876342510320e04c5bb29218813860a62dd9490c049c303316cea486204e14298b67524301270a0d4c3b2a190811030aa61d950c80488183811440a2060807e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xeca8caf0a6c2708eb2cae84850ca664284201530eca864033c881a98675432109f420cdc3b1a810a4e4a0662dd94c805272303805409210c20a4098068007e088) a1aZ)
 (a1aU 0x23b29322b9a83b240ca41bc39b29b0aa4018909054bc32a109844220aa5e1950840e21103730ec8a246110502b987645120388280cdd3b229188434c0a6e9d9148c061a60316f4ca864210d2828b7a654320186940cdc3b2a190841090a6e1d950c80608483881411240c0892038007e147) a1aZ)
 (a1aU 0x3832a43b214a9ba48b324291c32a194a94239908804c3d32a190834221261e9950c481a110530f4ca86204d0881a986754231067c2254c33aa109833e10aa619d50840d9f083350cea86420cd6049a86754312066b014d433aa18813358066299d14c8419aa09314ce8a6240cd50298a6745310266a80cd433aa19082f89126a19d50c4817c485350cea86204be24198a674532105f0a24c533a298902f850a6299d14c4097c28381144122098070007e246) (a1aN a1aZ
 (a1aU 0x90cae06ad0ee0ca86870c8c30e30c8264244a1241121090c02a0850438007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLLRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x1d219419515d8660a8d099c5950d51c4c8c84029a61d50c8427bc01209111084a2094088238007e028) a1aZ)
 (a1aU 0xdd25a141e095a61950c994d0c99d6188c84504025ae1d094c41f9c012d70e84a620fbc409b8765432107d600dcc3b11a28838a806a61d84914c1c7083530ec8a4620e2601b987645123071a20d4c3b0a1298390c06a5e190548c1c8503241120a1090848438007e127) a1aZ)
 (a1aU 0x60542874591684736594753236874596287131201089a764325105ec8244d3b2190a82f640a269d90c84157b203350ec8a6420c38c0897a64523106144244bd322909830a20a25e9914840d8510352ed0684a20bf844a97683421505fc2154bb41a1082afe105e6a194d084162608f350ca68240b130279a8653410258980bd4b42a190826c911ea5a150c48136484f52d0a862049b241678a92345104786233c5491a0a823c3099e2a48d04151e183841420d00a8031007e266) (a1aN a1aZ
 (a1aU 0x7658076453527847564329328163856212314100a986732541094ac05cc3b29209849d40ae61d949040e4ea03730ec268a4116482b98761345028b240dcc3389a29047110ae619c4d140a38883350ec4a28611f2829a8762514038f940d4c3b12298844860aa61d8914c0624303809411241180c2068007e167) a1aZ))
 (a1aU 0x2551e09a01d950c8120959dcd915da4e06618550c4482a61d950c840fb901712ec6a842066c08b8976352410336025c4bb1a90a019b00ae25d8d48410cd80352f0c86a4205b888a97864325102dc4254bc32190a816e20aa5e190c8414b7103734ec8a64206d508b9a7645231036a825cd3b2290981b540ae69d914840cdaa037512c68a42058488ba8963425102c2425d44b1a10a816120aea258d08414b0903730d468a42057448b986a3425102ba225cc351a10a815d10ae61a8d08414ae883356eca68420703089ab76532410381824d5bb2990a01c0c0a6add94c8410e060336f0c86a420562889b7864325102b1424dbc32190a8158a0a6de190c8414ac503481240c2038007e3a5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xeca662ae708c84e6ca870c68248244c0a21821441108c10a0498068030207e009) a1aZ)
 (a1aU 0x801475645796363985276543475798642322110087ba65432108d70043dd32a19084571026da1cc95042238032f74c2846a110a40b987642531084500d4c3b18a9203b21061ee9904c94220c81530ec486a2108601b987613254076220d4bc3192a00c74a06a61d950840dc8483209120a1094060438007e167) a1aZ)
 (a1aU 0xec70810e2a8c870ecad2a8312a826f02eca4420641314eca86420da90898a765423106d4824c53b2a109836a40a629d950840db520352ed086a420db608a97684325106db0254bb42190a836d80aa5da10c8415b6c0352d0ea68420d8488a96875324106c24254b43a990a036120aa5a1d4c8411b090334cf06a8420d82489a6783524106c1224d33c1a90a036090a699e0d48411b0483821441180a8070007e206) (a1aN a1aZ
 (a1aU 0x303a9249c3aaa41bb0b419340b9b2a08a119005cb3d0a11a84cec02e5da850c94267501084c02a109088c04a038007e048) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLLR : E19B.Tree :=
  a1aN a1aTLLLRL (a1aU 0x8506c32eb0cea8643264f22acf22b068904acca8640020d6f5086420a3aa206b7a83421051d50835bd41920828ea821adea0c8501475408d6f5064208a3aa0267ba84321051d49033dd41a10828ea4419eea0c9041475210cf75064280a3a90467ba83210451d481343cda990820ce181a1e6cd48410670a0d0f3664a208338486879b32150419c22343cd99082a0ce10a6dea10c841474c4136f5068420a3a6109b7a83241051d3044dbd4190a028e98126dea0c8411474c052f75086420a3a52097ba83421051d2884bdd41920828e94225eea0c8501474a092f75064208a3a502a879b53210419a30543cd9a90820cd142a1e6cc944106689150f36642a0833444a879b32105419a213d35ca990820cca81e9ae4d4841066520f4d7264a208332887a6b9321504199423d35c99082a0cca09daae54c841066340ed5726a42083319076ab9325104198c43b55c990a820cc611daae4c841506630590068018207e504) a1aTLLLRR

set_option maxRecDepth 100000 in
private def a1aTLLL : E19B.Tree :=
  a1aN a1aTLLLL (a1aU 0x51bb122994a52c3b2c4b138a33c20ac98394a1c32a1908805d4c302a190856182ea619410c842b0a17530ca8064215848ba9865430210ac225d4c32a190085610aea61950c8402b08374cf0a8642018640769a80543210a3103b4d4282190851841da6a1500c8428c10ed350a8604214604769a85432010a3013b4d42a1908051806da9e150c84030a80f2d500a864214520796a85043210a2883cb542a0190851421e5aa150c08428a08f2d50a8640214502796a85432100a280b5d4b82a190859181aea5d410c842c8a0d752ea80642164486ba975430210b22235d4baa1900859109aea5d50c8402c882f4d70a86420182c0a69780543210a150534bc282190850a429a5e1500c84285114d2f0a8604214284a69785432010a141534bc2a1908050a06da69c150c842c4c16d34ea0864216250b69a75403210b1245b4d3aa1810858912da69d50c8042c4856d34ea864201624176ab85432100c0e054b3c02a190850682a59e1410c842832152cf0a8064214188a96785430210a0c254b3c2a190085060aa59e150c8402830372d4e0a864216160b96a75043210b0a85cb53aa0190858522e5a9d50c0842c28972d4ea8640216142b96a75432100b0a0cdd3382a1908583826e99d410c842c1a1374cea80642160c89ba675430210b0624dd33aa190085830a6e99d50c8402c18390160007e743) a1aTLLLR

set_option maxRecDepth 100000 in
private def a1aTLLRLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x40e8c0c6e8e0ca90ca64a70ed04ea6a6242281803409240c0492049038007e008) a1aZ)
 (a1aU 0x157608537586247704653498362697534321210ba9762154306fc605c53b20190ab80b02ea1d810c855c038180544122091088860207e067) a1aZ)
 (a1aU 0x100c8ae0ca88046b30ccb1262ee68b22930c6624421752eca86420948c0a769832451049c40d3b44992a0824e1061daa4c9504128e01730ec8a642093601b897654321049a80d43b4aa1809234e02a1e59500c491a681530eca8642083301b69873054124696054bc329a108228a06a5da14c90411448372d0e06a8248d1c0a7986354210450c0d3cb41a9208228506dda60c950410618380544122091088807e206) (a1aN a1aZ
 (a1aU 0x215d0dc8e6194d95c5950c960c9e1cc5504990042629d8d0944249209314ec6842a12490298a7634210592480cc53b12298846d412629d89144c236a05314ec48a2071b501b867924351082a225c33c9218a841510ae19e490c4160a883841421180d0068031007e127) a1aZ))
 (a1aU 0xda01c9525c2150d811a1d50c66145d964cd51d848482e99e484114ccd60174ed24208a666a80a987653241032d1054c3b1a9208196842a61d8c95040cb411350cea204684a9209a867150234254884d43388291a12a42269a1d4408d09514134d0e2a04684a8909a687105234254444d3b420819299218269da0500c94c90a134ed020864a64848ab7684320152aa9055bb41a100a955442adda0c90054aaa1156cf086402a554a0ab6783420152aa4855b3c19200a955222adda10c8054c68c156ed068402a63450ab76832401531a244dc33a99082168c826e19cd48410b4621370ce64a2085a3089b6875321042d1504db439a9082168a426da1cc94410b4511804c0848238007e3a5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xeaa90ceeca86c90e64e6a82a72308642c240152f0c428a0740841a98763021459f280cd3b4190822ccc906a259cc4811668283809411241120c0498070007e088) a1aZ)
 (a1aU 0x1c951a190de1601950d9d0e05d1e60c584c48942de6984c94121388134f0c468a2107c027ba9631520484d2054c3b192a0841e80aa61d95084c1cf08552f0c8a426108482a987654312072a214d43b2a0918420c0a69e19144c81ca485241120c02a1050838007e127) a1aZ)
 (a1aU 0x44bb1aa3832a2824b931c3ca1c20b2c0b1ac9089905c4b3918822b36a02e25d88c41159b481530ec8a4260cca08a98764512306650254c3b1a2900ab6222a61d8d094055b109530ce68a402ad848a986734250156c225cc3b1a28092ed222e61d8d0144976909730ce68a024bb448b98673405125da225cc3b21a810b2cc22e61d90c148596609530eca86420a4288a98765423105214254c33aa1908290922a619d508c4148489803240c04a2038007e246) (a1aN a1aZ
 (a1aU 0x1c19149a55215261d8dc991d894d51c4c8c44029a61d500c865bc01205109082a2094049038007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLRLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xe0ca90ca7092e20e86c46ceaf062c4642428a1530eca864213cc01a987654320199420c53cb009229cdca061ea5841094e6e303409211104c20a4098068007e088) a1aZ)
 (a1aU 0x19d1c195225d8d040d5249d618d0926184d448841a6e1c50c941ee98170ed2a68204f2380b8796531402791a0544bb01aa093ccb02a5a1cc15085ea381805403111088c20a4007e0a7) a1aZ)
 (a1aU 0x4843b29923b22b228cc391a0ba9ab414211b0990805cc3b2a0918303022e61d95084c1818097350e6a2048bfb00b98a75310245fd405cc3b2a0118a3a822e61d95080c51d409530ce46a2808b908a986723154045c8254b439928a022e222a5a1cc8550117109350eca84620ba4489a8765432105d22254c3b2a1908264c22a61d9508c413260952f0c8a642099288a97864523104c94254c3b2a1188244922a61d950c84122489084c02a4092038007e246) (a1aN a1aZ
 (a1aU 0x100e19ea54841d95d951e19558de4d4860c488502ae619148c064f881570ec8a462114c02ba98623450193d205d43b11a28845280aa5a1d094c4223205530ce486a2111882a98765432107d42154c3b11a28846510a6a1d9148c4232484c02a4092061050838007e127) a1aZ))
 (a1aU 0x6a9306a830ec8470ecb032eca530c628e8eca424200130ed486a420798489876a4325103cc224c3b52190a81e610a61da90c8414f3083712ce68a42072508b8967342510392825c4b39a10a81c940ae259cd08414e4a0370d2e68a42072488b8697342510392425c34b9a10a81c920ae1a5cd08414e4903172ce86a420723088b9674325103918245cb3a190a81c8c0a2e59d0c8414e460316d2e86a420722888b6974325103914245b4ba190a81c8a0a2da5d0c8414e4503314cea864205f14898a675423102f8a24c533aa109817c50a6299d50840cbe28330d4ea864205f0c8986a75423102f8624c353aa109817c30a61a9d50840cbe183841421300c8007e385) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xcaca8d086e68f0c4b028eec2466248420a1805403111088c20a4098068007e009) a1aZ)
 (a1aU 0x23a9b1bb2a2a339b42a0b9439b2c9c3a0809108054bc30a921846a20aa5e1854900e35103730eca284611a502b98765142038d280cdc3b2a190841890a6e1d950c8060c483734ec6824a0ed142b9a76341205768a0c4bd32190a83b430a25e990c8415da183881411240c0892070007e147) a1aZ)
 (a1aU 0x6825147a9365273a9854157365916476418143200b987654320168e025cc3b2a1810b4700ae6a1c95040da16017314ea48206d0a80b987a542103685205cc3b2a1810b12812e61d950c8058940534d0e4a8260ba9049a6872543105d4814d433a920982ea2126a19d490c4175105350eca84260ba8449a8765423105d42154c3b1aa10831cc12a61d8d504818e60552f0ca68420c7284a97865341206394154bb42a190831c912a5da150c4818e484c02a4092089038007e266) (a1aN a1aZ
 (a1aU 0x8ece0ca8c1126ae4902e904caac2e86a2424618052091410a0c02a1038007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLRL : E19B.Tree :=
  a1aN a1aTLLRLL (a1aU 0x4832a1c39213d329c1a8b154c3ac3b23a194c1924b0880535c3a299080eb8029ae1d14c84073881370eca8064228c089b876543021146024dc3b2a19008a300a6e1d950c840518030f36c8a642038a80a7b965432101bd205d33c0902a1872822e99e049410c3940974cf024a8061ca02ba6781254300e500d4bc329a1080ae222a5e194c90405710952f0ca642802b882a978653210415c40d4bb421a90807e122a5da10c94403f08952ed08642a01f842a97684321050fc20d3dcb2a19080e1c021e6d914c8406ec8134ed0420a861c6089a7682150430e3024d3b410aa0187180a69da08550c038c03730ec6a84202b508b987635241015a825cc3b1a90a00ad40ae61d8d4841056a0372cf068a4201f448b96783425100fa225cb3c1a10a807d10ae59e0d084143e883370ec86a420223089b876432510111824dc3b2190a8088c0a6e1d90c84144460356f0c68a42022288ab7863425101114255bc31a10a8088a0aade18d084144450336ed086a420362489b7684325101b1224dbb42190a80d890a6dda10c84146c48324092038007e5c4) a1aTLLRLR

set_option maxRecDepth 100000 in
private def a1aTLLRRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x19d5c0e185601950dd58d49da49e145084c8502269d914048e74c81805403211108a4052038007e028) a1aZ)
 (a1aU 0xe80d26a0ca80cb2704eca4ee30a662ed02426481530ec6a8402f2c02b798645230178d2054c33922980bc280aa619d0c8541df085530ec8a2460ee482a98765432107318154c3b2a1188394a0aa61d950c841bc485241120c02a0889038007e107) a1aZ)
 (a1aU 0x76518063754507263458672298736341a98243110ba97640325155c6054c3b2a1900aaa206a61d950c8053d082cf57028604aa96409a87615042354300b53dc0a0192aa5502629d855008d50a03530ce40a8268344198b76354012521603dcc3098122a88a066a1d9080d4510483370ec6a0824a41c079b86132045510c0cc53b211828a2050661e994c84110218380541120894062007e1e6) (a1aN a1aZ
 (a1aU 0x1c1951a5604dc1cd2155a10a194ce0a51884d0842a61d950840e3d103530cea842071e84198a6754132093b404c53b2a099049d902a61d8d5040a4cc03750eca480270a481ba86752401385220d5c3b12a081c28a06ae19c95040e14483805409210a2064038007e127) a1aZ))
 (a1aU 0x12ae6904a9270ed470f6c82a8a6e90ec4ce7242422010f52ca6842072e0086a9753421038e204dc3b2a18109b30126e1d950c804d9805370eca864206cc0197a86543210385205d33c11882a14a812e99e08c5410a540574cf0462a8052a01a98674325102e42254c33a190a817210aa619d0c8414b90832d50ea684206e68097a86543210333204d343aa081913181269a1d504c0898c0534d0ea826404c601a978654231035a4254bc32a10981ad20aa5e1950840cd6903730ce846a204d444b986742315026a215cc33a118829351066a1d8c91440c4609350ec6482a0623029a87632410531180cd3c3192288144a1269e18c90540a250534f0c64820a512819a867234510241224d43391a0a812090a6a19c8d041490483221140a1038007e405) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xcb0e886eac6cea86aeeca86ca86024420421881411104a089027004c02a007e009) a1aZ)
 (a1aU 0x1a0d51e41491e1c1950e158e18565c6188484c9026add8854c1225881350ec468a210ac02a9b762135048952054c3b11aa0842a80aa619cd08541bf085530eca8624108482a9876542130732214d43b2a0990420a0a6a1d95048c1cc485241120c02a1060838007e127) a1aZ)
 (a1aU 0x1060eca80eca86aec95250290ed08cb22a8502442612d70e84a620d5e0096b874253106a6204dc3b2a1900b4f00a6e1d950c841a78036f52c468a20cea40b9876234501565015cc3b11a2882b2806a61d88d144161085530ec468a02b084187a964523106732054c3b229180ab180aa61d9148c4158c03730ec8a4620b0442b987645230158220d4c3b121a882dcc0aa61d890d4056e60352f0c84a620b7282a97864253015b940d4c3b2a190825c90aa61d950c8052e483241120a1090838007e286) (a1aN a1aZ
 (a1aU 0x1409261cd811da1951a54d0da1550e04c4849c2e9a60d484125f601084c02a4092051048838007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLRRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xf0ca8ca86d286a906c30a84c4a902e246402e1530ec64a8213fc02a98763254019fe00cdc3b2a19084d890a6e1d950c8066c483409221180c10a8094070007e088) a1aZ)
 (a1aU 0x3087654435878796575384664573654322110210a986712543080d0154c33892a01c068069a25d48d0420b281512ce24a86102902a896712540381480d3c3489a29041210a9e1a44d140a0908372cf08624a100602b967843120580300d3c3590a1a83a850a9e1ac850c15d4283821140a0898070049007e167) a1aZ)
 (a1aU 0x4b1abc3832a19283c131b48ba24312c3928b21089854c3b2a190831b012a61d950c4818d805530eca86204c6c01b798624531057a825bcc31228982bd40ade61891440d5ea036f12c84a620af484b789642513057a415bc4b212881abd206de61950c8411e8896f30ca862408f442b798654310247a20c5cbb1229882b8c122e5d89144c15c605172ec48a206ae3018b7964253105714245bcb2128982b8a0a2de5909440d5c503481241120c1038007e246) (a1aN a1aZ
 (a1aU 0x15a45dd6119d194e604d94c59e115a08c4c904802a5a1c950c425310952d0e4a826129882a968725410394c40dcb3c2921884a5112e59e14904c25288572cf0a48207294419b876542310949824dc3b2a10984a4c0a6e1d950840e52603811421280c40b0058007e127) a1aZ))
 (a1aU 0x348c13a4ba18ab0413b20aba98c24a42bb32a19019083b4d42990821fa481da6a0d48410fd220ed35064a2087e908769a83215043f4823b4d419082a1fa40ae5aa14c8410fcc4172d506a42087e610b96a83251043f3045cb54190a821f9812e5aa0c84150fcc05172cea864207f3406a9b84321053e990354dc1a10829f4c41aa6e0c90414fa610d537064280a7d3046a9b83210453e9813d44da990821e0981ea26cd48410f04a0f513664a208782487a89b3215043c1223d44d99082a1e0909a2a6d4c8410f02c0d15366a42087815068a9b3251043c0a43454d990a821e0511a2a6cc84150f0285881500b0018207e345) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xce28ed0e0ca86ea4d08acce7048a48626421881441211108c20a0490238007e009) a1aZ)
 (a1aU 0x2195e01914d018e61495e19d58c654c51c84d0482a619d0c841641083314ec8426a12368098a763514209132054c3b29a10843d806e61d950804e28903730ce84602af2441a98763240158f180cd3c319200ac2ca066a19c8d0055fe483809405221140a1038007e127) a1aZ)
 (a1aU 0xac6e8728f0acce850aa870ec4152c8650a6e40222152ed068a420dc640ba986453210503025d4c322989028180aea61914c40940c03530d664a8209b444a986b3251404da2154c3599288226d10669a2c8d50413648934d1646a2809b2429a68b2351044d920bb54c1a290837070262e9914c841403093174c8a6240a018298ba6453102500c0c354d992a0826c5121aa6cc94501362850d53664a2089b141689ab2354104d862344d591a8a026c309a26ac8d441136183901601090a2054007e286) (a1aN a1aZ
 (a1aU 0x12e86d086cae6ca806c8ee8c46ca86442a024210f4d264a8212c841ba76942531096220d5bb4921a884b09061eda550c84258283821441300d00a0861018407e088) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLLRR : E19B.Tree :=
  a1aN a1aTLLRRL (a1aU 0x1591ca252194d421d90502098dca60dd8dea454c4841eea5950c840a3881530ec64a82050c02a987632540128600cd5bc09182a13e302a5e185490c09d10552f0c2a48064e881a968725143020c2154b43928a01906105a9ee0840d509ea81730eca284604e502b987651420327280dcc33a9209810510ae619d49040c8288350ed2a864204d380968a7504132261a055cbb22909812cc0aae5d914840c966036d50e0a28644c2c08b7965412302594145bcb2a090192ca066e1d950c8408c485370eca8640246241a9876543210250e03d5c3189228124609eae18c4901492303516ce6824a03f142a8b673412051f8a0c4bd32918a00fc30a25e9948c4107e183411240c0892007e3a5) a1aTLLRRR

set_option maxRecDepth 100000 in
private def a1aTLLR : E19B.Tree :=
  a1aN a1aTLLRL (a1aU 0x3c3229c8339a2ac03a3192149c3b1b2d148a54a8b90885d3b49aa1080ae602e9e58d5084057281314ec648a202a90498a76324150154814c53b1920828aa4066ea1c80550c5318150f2c846a2021884a879642315010c41543cb211882886206a1da508d4404308950ed28462a021842a876942310510c20c3d34a9a1080ada021ea594d084056c81750ec468a202a604ba876234150153015d43b11a0828a9805aae1c08550c529816f12c486a2021484b789624315010a415bc4b121882885206de1a490d440428896f0d24862a021442b786924310510a20cc3b5aa01908a0e0261ed9500c8450681172ec648a20273048b9763241501398145cbb19208289cc069ae1c04950c4658156f0c684a201b284ab7863421500d94155bc31a108286ca06adda0d094403648956ed06842a01b242ab7683421050d920cdb438812a188c7025ee190c9440363092f70c8642a01b18297b864321050d8c0cbdb421928806c5125eda10c8540362852f6d086420a1b141a98765423100d06254c3b2a109806830aa61d950840c34183811440a2007e5c4) a1aTLLRR

set_option maxRecDepth 100000 in
private def a1aTLL : E19B.Tree :=
  a1aN a1aTLLL (a1aU 0x298d5200d651a85d508e61da452a1d88061d88d5d0e28842e9da550c8402130174f2ca864201094098a7643521007c844c53b21928803e412629d90c85401f205314ec86420a0f901ba976543210084604c3d321a90803e22261e990c94401f10930f4c8642a00f882987a643210507c40cc3b521a90803e12261da90c94401f08930ed48642a00f8429876a43210507c20c3b54aa1908039c021e9a550c8401cd010f52ca864200e640ba87643521006b045d43b219288035812ea1d90c85401ac05750ec86420a0d6016a87b105432062c03545b882a19031502e25d8d1484016a11712ec684a200b504b897634215005a815c4bb1a108282d405aae1c4150c81898170f2c68a4200b488b879634251005a425c3cb1a10a802d20ae1e58d084141690370ed268a4200b448b876934251005a225c3b49a10a802d10ae1da4d08414168834d0f602a8640c380a68b7015432061a045cbb21a90802cc222e5d90c944016609172ec8642a00b3028b97643210505980d35c380aa19030b022de590d48401651116f2c864a200b2848b7964321500594145bcb21908282ca062dda50d48401649116ed2864a200b2448b7694321500592145bb4a1908282c906a61d950c84014381530eca8642009188a9876542310048c254c3b2a109802460aa61d950840c12303530cea8642009148a9867542310048a254c33aa109802450aa619d50840c1228352d0ea86420090c8a96875423100486254b43aa109802430aa5a1d50840c1218384142007e823) a1aTLLR

set_option maxRecDepth 100000 in
private def a1aTLRLLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xc1d59da14d94d121589e0dd95518c50a048042a61d950c8426d301530eca86025349019a7864503129a440dd3b410aa01cd58061ea5950840e5c303809411084a2098068054007e0a8) a1aZ)
 (a1aU 0x3a8c30229b43401ba8a43a994b3a9cc3b21190885c34baa0981378d02e259d5040c9bc581403209104c408a031007e047) a1aZ)
 (a1aU 0x57647436850586147423987608936197653321210a987654320149e00d4c3b2a1900a4a405a6e1c49500d2298152d0e842a0690481a967842510348220dc3b4a29810a2ce02e1e59140c8516681172ec08642a8330196a87015432461604dbc3229081a20a066dda114480d1048352d0e60a8248e1c097a86342015438c0cbd341a010aa1c506a5a1d14840d02183405111088c20a4007e1e6) (a1aN (a1aN a1aZ
 (a1aU 0x8f0eacca9046cecae26284ce26a4486201811421281104c40b0088860258007e00a) a1aZ)
 (a1aU 0x23ac0c33aa039ac2341bb2b2a192c320b99009084d43b21a89044a40a6a1d90d440a2520374f0c68a24112482ba78634510289240c5cbb10a298434c0a2e5d885140e1a60356f2c248a610d282ab79612450386940cdc3b19228840890a6e1d8c9140604483811421180c40a8030807e147) a1aZ))
 (a1aU 0x424a84bb1aa42a4bb092012bb194c1bb0b529c918885d4bb2a118818a30261e98c90540c310530f4c64820a61881a876943215030421543b4a190829821061daa550c840b8e00cf5704062a852640a98765312402830154c3b298902141805a9ee008c550a4a81512ec6a248050502a897635120428280d4c33aa091810d10aa619d50480c8688330ed6a806425e380987a65410322d1a054c3b190aa012cc0aa61d8c85410966036f30c820a64552c0987a6312450271414c3d3189202938a06699e0c491408c48534cf062480a46241b97861405322a8e04bc5309922813860a5e2984c90149c3032d4f02648a04614296a78132405230a0cbb54190a2810430a5daa0c850148218381144122090807e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x10ca90eaca50ce2ed3048a250eca684462862014ed1262a40940841a976832105499b00cd43390982a4d0c065e1a8c4811664283811409241120b0088458007e088) a1aZ)
 (a1aU 0x431a29c22baba1341b941b22429332a1910800885343c8aa19041a10a9a1e4550c0a0d08370d2ea2864106482b869751430283240d4c3b290a183f0c0aa61d948500df860370f4c28a460ed282b87a614520376940cbc3520a9183b450a5e1a905480dda283809441300c80a2019007e147) a1aZ)
 (a1aU 0x15d951e09a61c1194c189e4c4da560a866090c90442a5da150840d9508312ed660a842c75808a7964251305daa054c3b091822ad94062a5d90854c17698152f0c24068ab6481a976810324549a20cc3b581aa10b1ce02a1e589144c176681350ec42608ab6301a89762415305d9604d3c31081a2ad8a0669da004c91526483530ec64a802c51c098a76320145550c0cc5339900a2a7850661a9cc841153c183841421211108c0407e226) (a1aN a1aZ
 (a1aU 0x15c0d2181218de1950dd1955d91a1d4488484c1e2e9940c49257c012110c0a0892050448238007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRLLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x3029a4c39243aaba338a3310cbc32a089199004d4359281a0ce7202a61ad48c10673501084c02a088a06104c038007e048) a1aZ)
 (a1aU 0x1410a618dc11d961a450e25c5cd254dd504c84982e5da0c81505f181172cf44208a6f1b00b976a12045378d405cbb4190228b82822a619cc94501cb21152d0e46a280e5888a98763254107ba2454bc32299083acc22a61d950c841d6511084c02a4092048838007e127) a1aZ)
 (a1aU 0xa0c930292104c6ea5306ecf0c4eca7072e2a6422810f74ca86420b3e0078ab64523105762055bb4209902aa700aadda104c941538030f74ca86420aea40ba67814230554d015d33c0a11a82a6806a61d950c8413b085530eca864029d84187ba654321053b2054c3b192a00a8d80aa61d8c9504146c0352f0ca28460b7482a97865142035ba40d4bc322918822510aa5e19148c0512883350ec2a4860b73029a8761524035b980cd43b2a190822490a6a1d950c80512483211108a4052038007e286) (a1aN a1aZ
 (a1aU 0x303ab18cc22194c3b2cb091c0bb122c3890aa18043d4b091aa04a1c021e69884d50250d010f2d4462a8128640a987654321092b00d4c3b1aa081481406a5e194d040a4090352ed0a86205204419a87635401290180cd3c329a009480a0669da150c04a4048380940524112109038007e147) a1aZ))
 (a1aU 0x706546182ba9543459183a726528776431437653210076a985432103cf004dc3b2a18109cf0126e1d950c804e7805370eca8642073c01b987654302139d025cc3b2a19009ce80ae61d950c840e7402ed5306a842068700769a8534210343403b4c52a19081a1902a61d950c084b2c09530eca8640259602a98765432102cb00d4c3b1aa108171412a61d8d50480b8a05530ec6a82045c501a97865342102e24254bc329a09017120aa5e194d0408b890352ed0a864205c444a97685431202e22154bb42a18811711066a1d8d50840b8609350ec6a82405c3029a8763541022e180cd3c329a108170a1269e194d0480b850534f0ca682045c2819a7685432102e1224d3b42a189017090a69da150c408b848324112109038007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x2ca6ace870aeca86b024c868c50840604221805421281108d00a4089060207e009) a1aZ)
 (a1aU 0x82476576545467176534258427a948163121300a98762134508e60154c3b109a02c73006a5e19148c4237281530ec2a486118902a98761524038c480d4c33929a083c610aa619c94d005e3083370ec826a41002429b87641350280120c55b39289a03a850a2ad9c944c11d4283411140c08a2098070007e167) a1aZ)
 (a1aU 0x857930765482974657635425476128a49316210310a79682453105e42253cb41228982f210a9e5a091440d7908372ed084a620bc444b97684251305e2215cbb4212881af1106a61d950c841b2681530eca48620d4304a98765241306a18154c3b292081b50c06adda0d094415c48956ed06842a0ae242ab76834210557120cbdb42192882b85125eda10c85415c2852f6d086420aae141a98765423105006254c3b2a109828030aa61d950840d40183811441300d00a2007e266) (a1aN a1aZ
 (a1aU 0x108caeca8ad0e2e6ca853048ca28ce62442601530eca8046333c01a987654210399480c53cb00a1a94bca06a25d8d040965c303411105088c20a4098068007e088) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRLL : E19B.Tree :=
  a1aN a1aTLRLLL (a1aU 0x64134f0ca0ad0924e6ae5128c6108d2f30e48ca86422216f4d2a8642036a80b7a965432101b5204d43b2a190806a8126a1d950c48035405350eca862041aa01ba7695432101b4c05d3cb2a19080da502629d950c84035209314eca862401a90298a765431020d480cbb5429a10806a2125daa14d0480351052ed50a682041a8819768a5342100d4224bb4529a09006a10a5da294d0408350830f4d2a864203668087a965432101b3205d43b2a1908069812ea1d950c48034c05750eca862041a6018a7695432101b2c0453cb2a19080d9502e29d950c84034a09714eca862401a502b8a765431020d280dbb5429a108069212ddaa14d0480349056ed50a682041a481b768a5342100d2225bb4529a09006910adda294d040834882d73506a84201a2846b9a83541200d14135cd41aa081068a05ae628d5084034488d73146a82401a2426b98a3541020d120b4dd41aa108068611a6ea0d5048034304d37506a82041a18169b8a3542100d0a234dc51aa090068509a6e28d504083428384062019007e584) a1aTLRLLR

set_option maxRecDepth 100000 in
private def a1aTLRLRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xa2ed084f0e8a4f0c4a0ca864b0e62684c622150f2c64a82138c017a8b62503149b940cc55b29180a4dc605ea6d88550c25c183409281120c80a1094060407e088) a1aZ)
 (a1aU 0x180d1d61021d4d4a4e1d8d91dd8d2591d48484602daa5d48c501dbc0156cf02846a0ebc0197ba6415320755205cb438a992037a806a5a1cd00549c708352f0c268a40e5601b987641530276280cd3c3282099390a06a5a1c094d05c248321110892088464038007e127) a1aZ)
 (a1aU 0x8576414853760734865657820654314a7292312107ba9632540151e2054c3b2a190828b0066add948c10547180f134c68a240a2881a879613254043c20bcc5b1a0128a8d5029ee594850c144a03712ec62a48087441a8796405321519a045d3b109aa0288c06e25d810d4854658136f4c24a680a22817ba9654213043920cd5bb12298821c505e62d944d0810e183411240c0892030407e1e6) (a1aN a1aZ
 (a1aU 0xecb0e0ca86ac482e650ca8e4a6d2ed0424628201512ec864a2124640b98764125308e3015cc3b209281c71806a61d8d0944248a81712ec284a611c502b89761425038e280dcc33aa10983d910ae619d50840dec88352cf0a4862100242a967852430180120d34bc12a18840050a9a5e0950c060028380944122118091070007e187) a1aZ))
 (a1aU 0x580642739420938767054361652987149858564112309b67a21043536e804dbb510821a9b720269da084114cc984134ed02408a664c109a768102453326044d33d9082a19c2c0269dac84150ce150134ed0064a8263a209a76830254131d084d3b41902a098e822a61d94c904099241530ec6a48204c910a98763254102648454bc3299208132282a5e18d490409912152f0c64a8204c8889a78625413027a904d3c329209813d44269e195084c09ea11350ec4a82604f4a09a87652413027a484d43b2a109813d222a61d94c8500de8c1530ec6a42806f450a987632514037a2454bc312a098148c82a5e194904c0a462152f0ca8426052308a98762541302915054c3b292098148a42a61d95084c0a4511088c0248438007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xd0eeb08ce8ca70a6e8d04a632270ca64282401530ec824a613f482a98764125039fa40cd4338a12984fc90a6a19c50940e7e483821441211180c08a8070007e088) a1aZ)
 (a1aU 0x10095a60dd9e0965c5955064e0dd890d944c50802ada24108d461ba0136cf00846a307c20ab698045213895804db3c0a11a842e88269da104c941bd24134d0ea26481088a0a987654321075a9054bc3211a88445182a61d94d0841fa641084c0292051048838007e127) a1aZ)
 (a1aU 0x654093856712059873679853a6542768924214310a976843215068c2154bb4219082b461061ea588d5041a0e010f34c64a820d068098a7623541067b2054c3b2a1900b1580aa61d950c8418ac03530ec8a4260bb502a98764521035da80d4bc32a10982ed20aa5e1950840d76903530eca82064c0442a987654102360220cd43b2289182ecc0a6a1d914480d7660334f0ca82460bb2829a7865412035d940cd43b2a009930090a6a1d950048d8048381140924112038007e266) (a1aN a1aZ
 (a1aU 0x84ea80ea6ac870eec90b306f0eca6c6242241805241110c02a2048838007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRLRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x14190ea05e49d9d950d5c4d95e15098d0848402ea61d50c8067d480c02a0891088462054038007e028) a1aZ)
 (a1aU 0x100c926a4e92cee4ac910a68642d10ec6a264a201730ce6482a0ffc04ba968314052815405d43b29a010ba6812a619c8c5501cd20952d0e642a80de8849a7864532107ea2254bc32291883e8a12a5e1914c841d6489084c02a4092061038007e107) a1aZ)
 (a1aU 0xd28e6810a4f270e0ca8652ca2e84cb0ec28442a261350eca86240c4c049a8765432106260154c3b2a1890312812a61d950c8418940534d0e6a82408c5049a687354210462814d433a9a0902312126a19d4d084118905350eca862408c4449a8765432104622154b439aa090230c12a5a1cd5084118605530cea682408c284a98675342104614154c3b2a1890230912a61d950c84118485241121090c0238007e206) (a1aN a1aZ
 (a1aU 0x11d95d950d94de21195d9d460916610c484c0482a1da5094c424908950ed284a26124842a876942510392420dbc34922988491112de1a49144c2488856f0d248a20724441a98765423108286254c3b2a109841430aa61d950840e0a183811441300d00a2068007e127) a1aZ))
 (a1aU 0x4ba9c23233a91a9a43b104321bb1ac8ba150cc28900854c3b2299081fb102a61d914c840e3811530ec8a462071c04a987645213038e0154c3b2290819c7005e29a514c840ad090f14d28a46205684478a694521302b4213c534a2908195a106ea1a550c840ac891750d2a8462056444ba8695421302b2215d434aa10819591062e9d914c840fc681174ec8a6420713088ba764523103898245d3b2290981c4c0a2e9d914840ce260356ed28a642056248ab7694523102b12255bb4a2909815890aadda514840cac4830f6d2a864205614887b695423102b0a243db4aa109815850a1eda550840cac28330f6ca864207b0c8987b65423103d8624c3db2a10981ec30a61ed950840cf6183421300d00a4007e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x2e6084ecceaeca6870ca906a4cea80462421809441281120c04a0261058007e009) a1aZ)
 (a1aU 0x5387639843087651485627837655761434122010a98763254108fe0154c3b192a00c7f006a61d950c84236701370eca862410d3029b87654310286980d5bc3228990434a0aade19144c0a1a503370eca86421012429b87654320180920d3cc3192a0842460a9e618c9500612303409221180c10a8094007e167) a1aZ)
 (a1aU 0x32a23093c2c1ab8a332c3a1911ac8ba4c138990800543cb12a188321212a1e589504c19090550f2c4a8206c8481a876925431064222543b492a09832110aa1da495040d9088314f2ca48620c82848a79652413064141453cb292081b20a0629da5490c419048914ed2a48260c82428a76952410364120c3d4b2a11883206121ea595084c1903050f52ca84206c818187a69542310640a243d34aa109832050a1e9a550840d90283841421211180e0007e246) (a1aN a1aZ
 (a1aU 0xc8aca8a90e62cf06c82ceb046870a460424021512ec84a62131301a879624531098940d34bc211a884c450699e6090d44262183805481241120c10b0088807e088) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRLR : E19B.Tree :=
  a1aN a1aTLRLRL (a1aU 0x6b2d0928ca6e0c870ea304af2c60e8a33306ec42421530eca8642043c02a987654320121e00dd4bb2a190810a3029da60c91440831054ed30648a0241881a768932541020c2153b44992a009061061daa4c9504084e01730ec8a642041602b987645320120b00dc4bb2a190810540ae25d950c80482a0330ed4a8206440380987a6540132201a05d4bb10aa180f8c0aea5d885500c7c6036d50e20a864402c0a97863524101f94154bc31a92008fca06a5da0d508407e48552ed06a84023f241ba687015432200e053cc32992080fc60a9e6194c90047e3034f2d0a684203f142a79685342011f8a0c3b54aa10980f830a1daa550840c7c18344122091088807e385) a1aTLRLRR

set_option maxRecDepth 100000 in
private def a1aTLRL : E19B.Tree :=
  a1aN a1aTLRLL (a1aU 0x22558d00e6151d858914e61d5261c81d950e9c8c588442e9e5950c84045281314eca846202190498a7654213010c814c53b2a1081886406ea5d950c8404518130f4ca8462021884987a654213010c414c3d32a108188620661da90c94404108930ed48642a0208429876a43210510420c3b54aa190807dc021e9a550c8403ed010f52ca806421e640ba8764325100eb025d43b2190a807580aea1d90c84143ac02d4f70204a861c54098a763542100da824c53b1aa09006d40a629d8d5040836a02d56f0204a861c4c0987a63542100da424c3d31aa09006d20a61e98d504083690370ed2486a201a444b87692431500d2215c3b492188286910699ee004950c38681134eca684201b30489a765341200d98144d3b29a08106cc069ade004950c3858112f4ca684201b284897a65341200d94144bd329a08106ca062dda508d4403448916ed28462a01a2428b7694231050d120cc533aa11880645126299d5084c032285314cea8420619141986a75423100c8624c353aa109806430a61a9d50840c3218384142031007e5a4) a1aTLRLR

set_option maxRecDepth 100000 in
private def a1aTLRRLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x10eca6e708c6ec28a6ec30c64eca864248a40214d0f228a46136842a68791452039b420dc33ca0a9184d910ae19e505480e6c883809441300d00a2068019007e088) a1aZ)
 (a1aU 0x40875759638804375652649763489876313221107ba9654321072620543b4aa190838ce02e1e59504c81c4681405209102c20a4019007e067) a1aZ)
 (a1aU 0x4c3832992281a33823a9b312a413a434133a89089855c3c92881a26f202e59e0d081453581172cf06804a29ac04ba7895210344dd804dbb4219028a6a8226dda10c094535409530ce64a28086908a9867321540434824d34391a8a021a22269a1c8c55010d10952f0c86a42099488a97864325104ca424d3c31a128826112269e18d1484130889350ec68a420993089a8763425104c98254c3b219288260922a61d90d484130489084c02a4052038007e246) (a1aN a1aZ
 (a1aU 0x7655067248870654369713358468913543241120a976843215092c2154c3b1a90a043d40aa5e194c85021e905530eca84260f54429a876351240879814d3c329892043ca0a6a1d95048c1ea485811409241120c0238007e0e7) a1aZ))
 (a1aU 0x10e0ca872902cea0d24ea8ea84d30ca864b2e65042621314eca864206890898a76542310344824c53b2a10981a240a629d950840cd120330f4ca8642067888987a654231033c424c3d32a109819e20a61e9950840ccf10330ed4a86420678489876a54231033c224c3b52a109819e10a61da950840ccf08350d2e8a642066488a8697452310332425434ba2909819920aa1a5d14840ccc90350cf28a642066448a8679452310332225433ca2909819910aa19e514840ccc88314d2ea86420662888a697542310331424534baa1098198a0a29a5d50840ccc50314cf2a86420662488a679542310331224533caa109819890a299e550840ccc483841420e0038007e385) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xea0f0c490e0ca692e26c70ac828d066482a241809405241121090c0238007e008) a1aZ)
 (a1aU 0x10ae8ce0ca690068acea32f04ac722ed044622481530eca8604310c40a987654321087e0254c33a192883d2112a5e1948d0421c909530ce864a02f0444a98763524108518254c3b129a0841ca12a61d8d14841d0489405211140c02a2038007e107) a1aZ)
 (a1aU 0xca08e50e108a6c0ec8ab23085224d084e8ac264261350ce04a268a69089a867021534534824d34381289a29a22269a1c0854d14d10934ed006824acc8489a768031425664225d43390289a299422ea19c8054d14ca0974d0e40a268a6488ba687201534532425d3b4182092b31122e9da0c0509598889370ce64a208c53089b867321504629824db43992882314a226da1cc854118a509805440c2048238007e206) (a1aN a1aZ
 (a1aU 0x1cd5219d21601950d9c96194d5c9a0488c4502e1e994c81065d481241120c02a1088850438007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRRLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xca92eca2cb0e40ce8ab0e846f0684c0642862150f2c0246a93b4817a8961540239c140bc54b288211ce0606a1e5950c80658183881409211104c20a4068007e088) a1aZ)
 (a1aU 0x322c3a9ba3c32a18a30c2993a9a3439b2810900854c3b2a19083e700aa61d950c805f3803512ec486a20ed302a897624350176980d43cb211a883b4a0aa1e5908d405da5034d2f048a620ed142a6978245301768a0d33cc2129883b430a99e61094c05da183481241120c10b0088807e147) a1aZ)
 (a1aU 0x103a32c3832a0434a9ba42132a0b2ba894249889185cbc3120829b0aa02e1e588c41157d481530eca86240a6a08a98765413205350254bc32a1900ab6222a5e19508c055b10952ed086a4028d848a976843250146c225cc3b1aa0092ed422e61d8d4104976a0972cf068a402c0448b9678342501602224d43b21a810ad4c226a1d90c14856a60956f0c68a402a4288ab786342501521425d3b421a810a68922e9da10c148534489803240c0492038007e246) (a1aN a1aZ
 (a1aU 0x1aa33b39aa23b1abb2a1a9c90bc0a4c1309001084c533992a0846a10a6299cc9500635083750ec84a6211a482ba8764253018d240d5c3b121a88468a0aae1d890d40634503316cea864211a14298b675432018d0a0d4c3b2a19083f030aa61d950c805f8183821441300c80a0861007e147) a1aZ))
 (a1aU 0x3caa3514080c29ca332c3a1932a4c2391d190b3990804c5bb2a19081e78022ad9d50c840eb901156eca8642075c409b68754103237e024db43aa09811bf00a6da1d504c80df803516cea6842075a80a8b765342103ad205cb43a8a0191be812e5a1d450c08df40572d0ea286406fa01a98762543103144254c3b12a09818a20aa61d895040cc5103530ce4a862062844a98672541303142154c3392a08198a10662d9cd50840ead01316ec6a842075640a968715403237b0254b438aa1811bd80aa5a1c550c80dec03730eca4862062484b9876524130312415cc3b292081989206e619d490c40c4889730cea4826062442b986752410331220cdc3b2a1188188a126e1d95084c0c4505370eca84206622819b867542310311224dc33aa109818890a6e19d50840cc4483240a2061038007e445) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x15c958dc1951d148d2188d4ca15d0d8480442a61d950c84282581811421281104c40b0088860207e029) a1aZ)
 (a1aU 0x2146591c0dd195c1952194ce1c9a1965c8c8845022e9d9504c8231901174eca8264113c40a987654321086600d4c3b29a00941e206a619d14804dd1083730ec6a820507481b986754210374220cdc3b2a1881478c066e19d50840df0483405220c08a4051038007e127) a1aZ)
 (a1aU 0xca8e0912a6c4b2c850d0ea864f3062c864ea264021350ce6a8420da680a98763524106bb0254c3b1a90a035d80aa61d8d48411aec03314cea68420da580a89765324106ba82544bb2990a035d40aa25d94c8411aea0350f2ca84620c6484a879654213063241543cb2a1081b19206a619d508c4192889530cea84260c9442a986754210364a20c53cb291a082f0a1229e5948c5017850514f2ca46208bc28187a962534105e0c243d4b1298a02f060a1ea5894c4117830381144122118068007e286) (a1aN a1aZ
 (a1aU 0xe8e0ca80ce62910ca46a630f0c46a6a244281809405241120c0289038007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRRL : E19B.Tree :=
  a1aN a1aTLRRLL (a1aU 0x63290aed4b12ce8250ea8526c06ec328e70a8ca8644021512eca864203bc40967b84321051c6104b3dc1a10828e304259ee0c90414718112cf7064280a38c04967b83210451c601454bb2a19080ee901a5ee10c841471440d2f7068420a38a10697b83241051c50434bdc190a028e2811a5ee0c8411471404ed15686420a2f860768ab34210517c283b4559920828be121da2acc850145f088ed15664208a2f842a8b765432101daa04b55c2190828e14825aae0d0841470a212d57064820a3850896ab83214051c2824b55c1908228e140a61aad0c84145e8c130d5668420a2f450986ab32410517a244c355990a028bd11261aacc841145e885156eca864203b34069ab84321051c19034d5c1a10828e0c41a6ae0c9041470610d357064280a3830469ab83210451c18144b55a190828bc98225aacd084145e4a112d5664820a2f248896ab3214051792244b559908228bc909da6ad0c84145e2c0ed35668420a2f150769ab324105178a43b4d5990a028bc511da6acc841145e285300d0018207e584) a1aTLRRLR

set_option maxRecDepth 100000 in
private def a1aTLRRRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xd0a20eca6e86c8ce5106ecb26830e84624a21530eca864033a881a98765432019a420cdc3b21900ace58065ea180c91466e303805411208a2098068054007e088) a1aZ)
 (a1aU 0x100ec8e0ca80ed268a4904ca8a30ca2e9062424616f30ca84026f6a40a98765431207ad0254bb42a19083ce112a61d8d50805e4a0952f0ca68402f24849a876532410741824d3c31a92083a0a1269da0c91441c0489805241120c0289038007e107) a1aZ)
 (a1aU 0x840762507654363752a19875819685282536312140a698754321059f004dc3b2a1900acb00a6e1d950c841658036d30e8a4620b1a40b986734250145d015cc339a128822e806a619c5490c161085530ce2a4806b0841a697854321058b4054c3b21a900a2d80aa61d90d484116c03730eca28460b0482b987651420358240d4c3b2a190827cc0aa61d950c8053e60352f0c6248a089282a978631240544940dcbb409a12822490ae5da04d081512483211140a088a038007e266) (a1aN a1aZ
 (a1aU 0x3b2a2ca393a432a2c19313b48c43292099088184d43b21289848a20a6a1d909440e45103350ce6a4281238429a86735210491c20d4bc3291a0845920aa5e1948d0062c903350ec4628a1273029a87623140593980c54bb118a2843460a2a5d88c50161a303841411220c08a8058007e147) a1aZ))
 (a1aU 0x508647a2913429867874653145651732995316813200b9a873521043b6405cd3c1a90821db102ae1d9144c80c7811570ec8a624063c04ab87645321031e014dd43a990821daa026e9e14c8410ed481750eca8264063a08ba87654312031d025d43b2a190818e80aa5a1d504c80df21152d0ea862406f904a968754321037c8154c33aa0990152222a619d50c480a9109530cea8642054882a98765413202a42454c3b2a1890152112a61d950c840a9085530ec86a4206c488a98764325103624254c3b2190a81b120aa619d0d4840d8891530ce864a206c444a9867432150362214d43b1a29081b0a226a1d8d09440d8509350ec6842a06c2829a867345210361244d4339a12881b09126a19cd08540d8484c02a4062038007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xa6c8e6ca8c6ae4ace66caf0eca6028442021881409211104c20a4070018207e009) a1aZ)
 (a1aU 0xa4cf0e0ca8c112e648a30f04ac8832cea68224616f30c2680a516a40a987654312087d0254c33a192883ce112a61d8d0940628909530eca46802f24449a876342510851824d3c31a128841ca12a61d8d14841d2489805211140c02a2038007e107) a1aZ)
 (a1aU 0x807654384657495732563274987126826415211300a98765432106c4c04c53b211a88336412629d908c5419b205314ec84620acd901a97863254105f44254bc31928a02fa20aa5e18c944117d10352ed064a820bd844a97683251405ec2154bb41928822f6106e61d9148c41aec09730ec8a4260d7602b98764521036bb00dd43b1a12882e4a12ea1d8d0854172505750ec68420ab928197a86523410578c24bd432918a02bc60a5ea1948c4115e303811440a2098068007e266) (a1aN a1aZ
 (a1aU 0xc62aeea688e6aca8d0650c6e306eca40804221530ec64a80331c01ab96850412396920bcdc3028a11cb46061ea590c841656183409281120d00a108c060407e088) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRRRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x10c84aee830ca0ca86ec8ec92e2506266442a10f74ca864213de0079ba60123549de204bdd320a9904ee9021ee9850d48276c81209120a1094060450238007e088) a1aZ)
 (a1aU 0x2019508de925955260dd9d909161e1894cc8444021ea5950c8420dc0156ed06284a0fdc01ba6781324507ed00c3d4b2a1908411902a61d88550c1cec0352f0c68240aec481a986743102571a20cd43b219082bb0c0669a1cd00495c6483211109084a4052038007e127) a1aZ)
 (a1aU 0x12ca8f0e0ca8648ce62a470ca8a84ed30aec2426201530eca86420c9c04a987654312064e0154c3b2a1881327006269d914c84186c81730ec48a620b1604b987624513058b015cc3b122881ac58062a5d950c84186a81712ec84a620b1504b897642513058a815c4bb212881ac5406e619d508c411e889730cea842608f442b986754210347a20b5c3c921a88280911ae1e490c54140484d70f248620aa024168b79423510500a2345bca118a8280509a2de508c4154028344122118091070007e286) (a1aN a1aZ
 (a1aU 0xb0ec4cf2a8e4c6a8a7302a730ed04ca8e6822401730eca864212a0c8b9876542310950625cc3b2a10984a830ae61d950840e54183881501240c20b0068007e087) a1aZ))
 (a1aU 0x429ca3b218acb413b429b249942c20a9bb2a19090b805c54b02a1909fe182e2a59410c84ff0a17152ca806427f848b8a965430213fc225c54b2a19009fe10ae2a5950c840ff082ed5300a86427f62076a985043213fb083b54c2a01909fd821daa6150c084fec08ed530a864027f60276a985432103fb00d4bb402a1909fc682a5da1410c84fe32152ed0a806427f188a97685430213f8c254bb42a19009fc60aa5da150c840fe303901600a8058007e245) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x8aeca88e4acaec28ca8e67230e4026464201881409211104c20a4090270007e009) a1aZ)
 (a1aU 0x368775834983546657134387651768522140120a987654321092460543cb12289848e20aa1e5891440e4710352ed06842a121842a976834210590c20d4bc32918a047180aa5e1948c41238c0352d0e4268a101242a968721340580920cbb54190a283c430a5daa0c85015e2183841411220a8090870007e167) a1aZ)
 (a1aU 0x68a2e0a650e90eca864e6c8a9304a708e64cc04221734ec8a6420d8508b9a764523106c2825cd3b22909836140ae69d914840db0a03750d26a8420c3448ba86935241061a225d4349a90a030d10aea1a4d4841186883374ce8a6420d83089ba674523106c1824dd33a29098360c0a6e99d14840db06035712c6a8420c3288ab8963524106194255c4b1a90a030ca0aae258d4841186503901481240c2038007e206) (a1aN a1aZ
 (a1aU 0x1009661cd99e096615520dcd9c90d944c450802ada24490d4269a01084c0291064052048838007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTLRRR : E19B.Tree :=
  a1aN a1aTLRRRL (a1aU 0x10e8ac2c40a90e810e6acb270e4c8ea723524866422152d6ea802645494098a7632451025c814c53b19228092e406a6d9d5004c8a918130f4c648a204b882987a632450125c40d4c3b19228811e10aa61d8c914048f08312d6ea0826454540b8a7634251025a815c53b1a128092d40626d9d4104c8a898170f4c684a204b482b87a634250125a40dcc3b1a128811d10ae61d8d094048e88330d6e0a8264543408ba764325102598145d3b21928092cc0662d9c1504c8a858116f4c864a204b2828b7a643250125940cdc3b21928811c90a6e1d90c94048e483316ce6428a03e14298b673214051f0a0cc35b990a280f830a61adcc850147c183841420c1030807e385) a1aTLRRRR

set_option maxRecDepth 100000 in
private def a1aTLRR : E19B.Tree :=
  a1aN a1aTLRRL (a1aU 0x3c322c8aca394343823298091d4b210b29a52d4c1b990854bb5aa01908b6602a5ed9500c845b281530eca846202a904a98765421301548154c3b2a10818aa406a6dd9500c845b18152f0ca846202a884a97865421301544154bc32a10818aa206a5da1508c405508952ed0a842602a842a976854210315420c4bb5a821908b560225ed9410c845aa81730eca486202a504b9876524130152815cc3b2920818a940626dd9410c845a98172f0ca486202a484b9786524130152415cbc32920818a9206e5da1490c405488972ed0a482602a442b976852410315220cc3b582a1908b4e0261ed8150c845a681370ec4a86202a3049b876254130151814dc3b12a0818a8c0662dd8150c845a58136f0c4a86202a2849b786254130151414dbc312a0818a8a066dda0950c405448936ed04a82602a2429b76825410315120d4c3b2a1908090702a61d950c8403a309530eca862401d182a98765431020e8c0d4c33aa1908074512a619d50c4803a285530cea862041d141a96875432100e86254b43aa189007430aa5a1d50c4083a183841420c1007e5c4) a1aTLRRR

set_option maxRecDepth 100000 in
private def a1aTLR : E19B.Tree :=
  a1aN a1aTLRL (a1aU 0x6721853a49b0457a83219986543217658349273632564100a79865432100bf0053c4b2a190805b4029e61950c8402d9012d70ea8642015c409b876054321096104dc3b28219084b0426e1d9500c8425811370eca8604212c049b8765432010960143dcb2a1908052c021e6d950c84029501730ec0a86420ca20b9876504321065085cc3b2a0190832822e61d950c08419409730eca864020ca029a86753210409c904d4339a908204e4426a19cc9441027211350ce642a08139049a86732105409c814d343a9908204e28269a1cd484102712134d0e64a208138889a68732150409c424d34399082a04e20a69da14c8410210c134ed06a4208108509a768325104084244d3b4190a8204211269da0c84150210854f72ca8642014700a79b65432100a34054c3b02a190831882a61d9410c8418c21530eca806420c608a98765430210630254c3b2a190083180aea19d4c841026a41750ce6a420813510ba86732510409a845d433990a8204d412ea19cc8415026a0574d0ea64208134a0ba68735210409a485d34399288204d222e9a1cc854102690974d0e6420a813482ba768532104082305d3b41a9082041142e9da0c944102089174ed0642a0810444ba768321054082214dc33a99082038c826e19cd484101c621370ce64a2080e3089b867321504071824dc3399082a038c0a6da1d4c84101c54136d0e6a42080e2909b687325104071444db43990a82038a126da1cc841501c50448238007e7e3) a1aTLRR

set_option maxRecDepth 100000 in
private def a1aTL : E19B.Tree :=
  a1aN a1aTLL (a1aU 0x3420490d39a81a4092d4bb4baa190d385490ac1d32c32a19083b5d4aa190801b801edaa550c8400da00f74d2a8642005c807ba9654321002e2053b4c2990820130829da60d48410098214ed3064a20804c08a76983215040260253b4c19082a01300addaa550c8400d6016f4d2a8642005a80b7a9654321002d203d34c299082012881e9a60d4841009420f4d3064a20804a087a698321504025023d34c19082a01280ae9da550c8400b30174f2ca864200594076a98532104024903b54c1a9082012441daa60c9441009210ed530642a080490476a983210540248143b5ca9908200e2821dae4d48410071210ed7264a20803888876b932150401c4243b5c99082a00e20a1da6d4c8410070c10ed366a4208038508769b32510401c2443b4d990a8200e1121da6cc84150070850ed52a864200670087a6954321002b4043d4b2a1908015902e9a614c841008c4174d306a420804610ba698325104023045d34c190a82011812e9a60c8415008c0514ed2a86420055808a79654321002aa05b54c299082011482daa60d4841008a216d53064a20804508b6a98321504022825b54c19082a01140a9dae54c8410069414ed726a420803490a76b932510401a4453b5c990a8200d2129dae4c84150069054ed36a6420803460a769b35210401a2853b4d99288200d1229da6cc85410068894ed366420a803442a8769543210029c0543cb2a1908014d01aea614c841008640d75306a4208043106ba983251040218435d4c190a82010c11aea60c8415008604f4d72a64208032a07a6b9352104019483d35c99288200ca21e9ae4c8541006508f4d726420a8032827a69b532104019303d34d9a908200c941e9a6cc9441006490f4d36642a08032447a69b321054019213b55ca9908200c681daae4d4841006320ed57264a2080318876ab9321504018c23b55c99082a00c609daa6d4c8410062c0ed5366a42080315076a9b325104018a43b54d990a8200c511daa6cc841500628418207eac2) a1aTLR

set_option maxRecDepth 100000 in
private def a1aTRLLLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x119415e1085d9510c9e194491d96608c80584c269a1cc104966ac0352f0c6842a136540b986715320498280dc3b489a102cbd1066299c840d165828381144130108892060458007e0a8) a1aZ)
 (a1aU 0x80eac3010aec6ae506cc1026a90e48ca664248211410a0c10a0860418207e007) a1aZ)
 (a1aU 0x1600d91c1da6090dc1950d1896105619461d04848c1ee61950408d1f881350eca824608ec089a876542130476024d43b2a09182368226a1d95084c11b409530eca864208c848a98765423104642254c3b2a1890219422a61d9504c810ca0952f0c8a624086488a97864513204324254c3b2a1890209122a61d9504c8104889350eca842608b3089a876541230459824d3c322909822ca2269e191448c116509241120c0248438007e226) (a1aN (a1aN a1aZ
 (a1aU 0xcca8f0e8ca6c862eae702530c8664a822401841421205109090c02a8070007e009) a1aZ)
 (a1aU 0x191c21d94d08e1e5905d590521589508dc94c4402a5da1508c424108950f2c84206b21700a897624103590b4054c3b2a1810bd5812e619c914c05e4a0972d0e84a602f2484a98673254107f98254b4391aa083fca12a5da0c91405f048980540324112089038007e127) a1aZ))
 (a1aU 0x2519414e25d90519cca560829a05e615d1950c884c4261e9950c480c110530f4ca86204608819876a543120304214c3b52a18811821061daa550c084b2e010f2d6a8026453680879b654013229b2054b43990aa011d80aa5a1cc854108ec0312ed6a0826453580897b650413229aa0534c39892a011d40a9a61cc494108ea032ed50264a8041482976a813250420a40cbb450992a010510a5da284c94108288330ed60a826453380987b6054132299a0354c38992a011cc09aa61c4c94108e602f2d50624a8041282796a831250420940bcb451892a0104909e5a28c4941082482ed350642a8041182769a8321504208c0bb4c5190aa0104509da628c854108228384142121018807e3a5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x3043b2a1a134c398a9339b3a89aa41129a08804bd4309a821501a025e9a0c5410a80c818054032111410a0a0838007e048) a1aZ)
 (a1aU 0x97546846535728364084627248756543221301109687a214530804214b43d10a281c02106e19e84914c20088570cf4248a0700441a9876543210829a054c3b290a183ecc0aa61d948500df660374ed2684a20ea242ba76934250175120c3d34a192883a850a1e9a50c9405d4283809441300d00a2019007e167) a1aZ)
 (a1aU 0x259164d21d80a259d051e0994c25861d950c88c544261da8c8501595082d0f56a80426ba70068a7b5042135d34054bb40190aa24d805aa1ec15084d74b014f2d06042a893501a769832015449a40cc3b52a1881310e02a1e595004c980681530ce6420a89e301a89765041326016054b4398902a278a0661da84c811524483530ec0a8264c01c0a69871320544f0c0cbc35189022a485065da28c841152418380944122111088407e226) (a1aN a1aZ
 (a1aU 0x100e48e08ca608ce28ecb0ac86ad02ea2642641405111088c02a4062038007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLLLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x2ce0ec870e0c6a8a6ed04c8a8d0e64a486242152f0c604a833b4818a9764352019c980bdc4b180a12cdca062e5d8804d1660483881409211140c04a2038007e088) a1aZ)
 (a1aU 0xe08ca0ca8090ea2ca690ced30e424e92a426642150ed26042a8ef380b8796035421779a0544b3a289813c0b02a619d14c481e0381403205140c08a108a007e087) a1aZ)
 (a1aU 0xcea50e0ca92ed062a0850ca6a69305527042682421356f080246ab88c0a97862405135b440d4b43821289a4e105a9ee01084d570a81730ec84a026b6501b986740521349a20cc3b5992a00ac8e02a1e58d140495a681350ec06824aa8301b8976430512569605d3c3180a12aa0a066dda0d4410938483530ec64a802a61c0a9876325401510c0d44b3992882220506e1a5c8c541110183805441210c2090807e206) (a1aN a1aZ
 (a1aU 0x32a934bc03b2a12cbb0a3c212b3214c1a19089854c3b2a10984a210aa61d950840e51082f530c6a4821233027a98635240191980bd44b29920848ca09ea2594c900646502f350c6a48212114279a86352401908a0bcc53299208484309e62994c900642183809411241120c80b0007e147) a1aZ))
 (a1aU 0x21c1950d8e5215e5e0c908e59d5925486215d0c884402629d950c840e9211314eca846207490498a765421303a4814c53b2a10819d2406a61d950c840ef18150f2c86a42067888a879643251033c42543cb2190a819e20aa1e590c8414cf10314ed268a420678488a76934251033c22453b49a10a819e10a29da4d08414cf083750eca8642076608ba8765423103b3025d43b2a10981d980aea1d950840cecc0352d0ea684206d488a968753241036a4254b43a990a01b520aa5a1d4c8410da90334cf06a84206d2489a678352410369224d33c1a90a01b490a699e0d48410da48352d0ea86420580c8a96875423102c06254b43aa109816030aa5a1d50840cb0183821440a8070007e3a5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x60cea4c708ceeca86b068c6eac8842a022418112210c0c04a8090860258007e009) a1aZ)
 (a1aU 0x211d941d950d4daa1e48505d9195e14d08c8484029a61d50c84235c01370eca8642119c01b987654321077500d34c3aa1908461902a61d88550c1dec03530ce08246b17441a987635120476180d4bc32990823b0a06a61d950840dc6483209111084a2094038007e127) a1aZ)
 (a1aU 0x463897354524938763487628a64176871232151009a8765342106bd024d43b29a09035e80a6a1d94d0409af403712ec8a6420bc484b89764531205e2415c4bb2298812f1206e619d0d4841b0701572ec648a20ce304ab9763241506718155cbb192082b38c066e1d908d4415e509370ec8462a0af2829b87642310557940cdc33a11a882c49126e19d08c54162485370ce84620ab1241b8a76235410570c25c53b11a8a02b860ae29d88d44115c303821241180c10a8007e266) (a1aN a1aZ
 (a1aU 0xe0a8c0ca806b08cee28b048ae902e4246462c14032090a0c04a1094038007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLLL : E19B.Tree :=
  a1aN a1aTRLLLL (a1aU 0x9856a34125439876a135b8764345747623a187629210096b8754321019f004c5b3aa19080cb20262dd950c84065881370eca806422dc089b87654302116e024dc3b2a19008b700a6e1d950c8405b8034f6d08a64202ea80a7b86453210175205d3438902a18a6822e9a1c49410c5340974d0e24a80629a02ba68712543014d00d4c3b21a9080ae222a61d90c944057109530ec8642a02b882a987643210515c40d4c33a1a9080ae122a619d0c944057089530ce8642a02b842a986743210515c20cbdb42a19080b9a025ee1950c8405cc8134d0e420a86296089a68721504314b024d34390aa018a580a69a1c8550c052c03730ec68a4202b488b987634251015a425cc3b1a10a80ad20ae61d8d0841456903730ce68a4202b448b986734251015a225cc339a10a80ad10ae619cd0841456883370ec86a420353089b8764325101a9824dc3b2190a80d4c0a6e1d90c84146a603530eca8642022288a98765423101114254c3b2a1098088a0aa61d950840c44503530cea8642022248a98675423101112254c33aa109808890aa619d50840c44483240a2038007e5e4) a1aTRLLLR

set_option maxRecDepth 100000 in
private def a1aTRLLRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x3ac231b123c032a1bb29b8b3c8c190909a9205cd432882194e3102e69d84108d66f481241120c02a1090860438007e048) a1aZ)
 (a1aU 0x956405764765384406835239876843573212110ab97654103273460533dc109a283acd02e619c0914c5d2381803441210a0888452007e067) a1aZ)
 (a1aU 0x85073460976543226948736754985678492521113078a6934251050f0055b43a09182a6300aada1d048d4131802d14f2684a20a0a80b98671354024cd015cc3389aa10266806a5e195084c13b10552f0ca842069d88198a673245104db204d43391aa00a1980a6a19c8d50410cc03530ce826a409f502a98674135024fa80d4c338a992022510aa619c54c8111288336f0ca48260892829b78652410344940cd3b409229825c90a69da049140d2e48321108894062038007e266) (a1aN a1aZ
 (a1aU 0x3399b2a421439b2b1c293c1bb28b8aa49100a0805343caa10983e510a9a1e550840df2883350ec6284a11a3029a8763142058d180cd3c309a128468a0a69e184d0816345032f4d06284a10614297a68314205830a0cbb5409a12841830a5daa04d08160c183809481241120c10b0007e147) a1aZ))
 (a1aU 0x4029578a613735698876543435768234529416821100ab9864521033764055c4b2290819b7102ade19144c80ab81156f0c8a624055c04ab7864532102ae015d44b2a10819bac02ea61950840cdb481750eca8264055a08ba8765431202ad025d43b2a190815680aa59e0c855009f21152cf064a2804f904a967832541027c814d3b4118aa013e22269da08d45009f10934ed046a8204f882a987654132022c2454c3b2a1890116112a61d950c8408b08552f0ca684206c488a97865324103624254bc32990a01b120aa5da10d4840bc89152ed0864a205e444a97684321502f2214d43b1aa1081b0c226a1d8d49040d8609350ec6a42806c3029a6783452102f1244d33c1a1288178912699e0d08540bc484c02a4052038007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xcc682eec3270a8ad024a906e330ec6a8642401152ec846a21403018a796243510a0140c3d34a9a1085005061daa4d5084280183805409241121090c80b0007e088) a1aZ)
 (a1aU 0x28ed08ec6e0ca8cb30865268af1472eca644221374ec0a24690a8c08ba76502134852604b45b992a08444d02a61d95084c218381803409220c10a4050407e087) a1aZ)
 (a1aU 0x3832a29433c9c338a83b4291c32a1922c943190a08543cb2a1188342212a1e595084c1a110550f2ca84206d0881a876954231068422543b4aa109834210aa1da550840da1083152ec6a8420c22848a97635412061141454bb1aa081308a062a59cd5084184489152ce6a8240c22428a96735410261120c4d3b29a108308612269d94d048184305134eca68204c218189a67534210610a244d33a9a09030850a2699d4d040984283811441220e0098007e246) (a1aN a1aZ
 (a1aU 0x1611d9820d1dc195219150a15d5c990c84844c22e5d84094d261881405241110c02a2048838007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLLRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xe90caca8628ed070ce8ce6852b0e4c642420a1530eca864033ec01a986754321099420cd43380a1a94c09066299c40d14a60283409211104c20a4098070007e088) a1aZ)
 (a1aU 0x1d0ca5619e0d95219155d88d20995d4904844c02ae1a4104d4a0390136cf0046a82e8c20ab7690425138058055bb40291a0bfe88269da1048d41cb24134d0e8246a0e28a0a987645321075a5054c3b2992083f9182a5e190d4841fa641084c02a2051048838007e127) a1aZ)
 (a1aU 0x41bb22b2a18bc3cc129c1b9332a194b92b09082084c53b2192882fa412629d90c85417d205314ec86420abe901897a63425105f44244bd31a10a82fa20a25e98d084157d10330ed4a84620bf8449876a5421305fc214c3b52a1081afe106ea1d9508c4182c09750eca84260c1602ba87654210360b00cbd4329a1082bd4125ea194d04815ea052f50ca68204af501798a6354210579423cc531aa0902bca09e6298d504095e50382144098068031007e246) (a1aN a1aZ
 (a1aU 0x1d610c1d21920dd9558dd21c59499254608404c82a5da0c950424908952ed064a28124842a976832510492420dcc3391a2884a5812e619c8d054252c05730ce46820b29601ba8763425108d9425d43b1a10a846ca0aea1d8d0841636503811441300a2098068007e127) a1aZ))
 (a1aU 0x53684549876326843950349876853794172651920110a89675432103f2a054dbb2a19081b9422a6dd9508c40dca09536eca842606e502a9b7654210337280dc5349a2908175122e29a4d09440ba889714d26842a05d442b8a693421052ea20c54bb2a19081f8e026ad9d50c840dc611356cea846206e3049ab67542130371814d5b3aa10819b8c062ea58d14840ba5111752c684a205d2848ba963421502e94145d4b1a1082974a06a61d950c840fa380f172ca684205718878b965324102b8c23c5cb2990a015c609e2e594c8410ae3030f6d2a684205714887b695324102b8a243db4a990a015c50a1eda54c8410ae28314d2e68a4207b0c88a6973425103d8624534b9a10a81ec30a29a5cd08414f6183901481240c2007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x26aae80eb06c8c4aeca868f0c42c48026421803409221180c10a8094030407e009) a1aZ)
 (a1aU 0x4ba019432bb40a982328cac31a9bc233c09209904db3d022909c5b4026d9e811484e3990136cf00846a30ac209b68a0512348fd804db3c0291a0c7a88269da1048d41cd24134cf08264a1088a0a98763542107f29054bc31229884452826a1d8d14841ee641084c028a050849038007e147) a1aZ)
 (a1aU 0xeca8f06ca84ca6f0cb290472e48ca8b042e246021350ec86a420da9089a8764325106d4824d43b2190a836a40a6a1d90c8415b5203712ce68a420d8508b89673425106c2825c4b39a10a836140ae259cd08415b0a0370d2e68a420d9488b86973425106ca425c34b9a10a836520ae1a5cd08415b2903530cea86420c3148a9867542310618a254c33aa109830c50aa619d50840d86283841421180c8070007e206) (a1aN a1aZ
 (a1aU 0x32c02ba0b381b2a432bc31229438b190a10984c533aa08194c9a02629d95004ca64c81803405111088a2064038007e048) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLLR : E19B.Tree :=
  a1aN a1aTRLLRL (a1aU 0x254e11d98c5611da1c94d020525d4dd24ca15950c848402ea618150c84770c17530ca086423b850ba9865403211dc245d4c32a18108ee112ea61950c804770857530ca864203b8417a9680543211da503d4b42821908ed241ea5a1500c8476910f52d0a860423b4847a9685432011da413d4b42a19080ed2069da60150c84766414ed30a086423b310a76985403211d98453b4c2a18108ecc129da6150c804766054ed30a864203b3018a9765432101e8e054bb402a1908f0682a5da1410c847832152ed0a806423c188a97685430211e0c254bb42a19008f060aa5da150c8407830372f0c0a86423c160b97865043211e0a85cbc32a01908f0522e5e1950c0847828972f0ca864023c142b97865432101e0a0cdc3b02a1908f03826e1d9410c84781a1370eca806423c0c89b8765430211e0624dc3b2a19008f030a6e1d950c84078183a01500c8007e4a4) a1aTRLLRR

set_option maxRecDepth 100000 in
private def a1aTRLL : E19B.Tree :=
  a1aN a1aTRLLL (a1aU 0x2341894ab8ab4c391a491c33ac214b89baa18c932a1908005b4c502a19085e882da629410c842f4216d314a8064217a08b698a5430210bd025b4c52a190085e80ada62950c8402f40372d140a864217920b968a5043210bc885cb452a019085e422e5a2950c0842f20972d14a8640217902b968a5432100bc80dcc3502a19085e282e61a9410c842f121730d4a8064217888b986a5430210bc425cc352a190085e20ae61a950c8402f102ed3140a8642176207698a5043210bb083b4c52a019085d821da62950c0842ec08ed314a86402176027698a5432100bb00bcb4502a19085d481e5a29410c842ea20f2d14a80642175087968a5430210ba823cb452a190085d409e5a2950c8402ea02f30d40a8642174a07986a5043210ba483cc352a019085d221e61a950c0842e908f30d4a86402174827986a5432100ba40d34c382a19085c9829a61d410c842e4a14d30ea8064217248a69875430210b922534c3aa190085c90a9a61d50c8402e48352d0e0a864217160a96875043210b8a854b43aa019085c522a5a1d50c0842e28952d0ea8640217142a96875432100b8a0d4c3382a19085c382a619d410c842e1a1530cea80642170c8a98675430210b86254c33aa190085c30aa619d50c8402e18388070007e6c3) a1aTRLLR

set_option maxRecDepth 100000 in
private def a1aTRLRLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xa0ce28cea4c8a6f290e70e6cae62ac64802241134ec8a462134901987a65432109a440d43cb101a28cc12062a5d8090d4660603811409084c80a4052038007e088) a1aZ)
 (a1aU 0x1c3b2a422bb1839b12b03ac141abb2a189092085d44b0aa190386501e29a544d081c2d01411140a088a060418207e047) a1aZ)
 (a1aU 0x1a4c2bb2844b1a13b1cc304392bcac1b2a19108a085d3b49a290825e602e9e58d148412f281314ec86a4209690198a7624153042c40cc533920a982161061e9a50d48412ed010f52c86a42097640ba8763452104b300dd43b210a98215206ea19d0854c10a883570ec2a846085281ab86715423042920cc5bb28a11821460662d9d4508c10a283811440a2060818407e1c6) (a1aN a1aZ
 (a1aU 0x8746075432987065439145748563136482315120a987654321092e0254c3b12a1883d1412a5e19490c41e890952ed0a84620f44449a876254310799824d3c32921883cca1269da1508c41e6489405241121090c0238007e0e7) a1aZ))
 (a1aU 0x9645174075268870465329517618642551984232130ba68754103232c825d343aa098119640ae9a1d504c80cb203750cea8206465884ba86754130232c415d433aa0990196206ea1d95040c8cb089750eca8260465842ba87654132032c20cd343a8a01919541269a1d450c08caa0534d0ea28640655019a86751403232a424d433a8a18119520a6a19d450c80ca903350eca28064654449a87651430232a214d43b28a190195106a5a1c5500c8ca60952d0e2a860465302a968715432032980d4c338aa019194a12a619c550c08ca505530ce2a864065281a98761540323292254c3b0aa18119490aa61d8550c80ca483841420c1038007e365) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x8aeeca867250caae42c6b0e4f08a42426c0281530ec2486a13f602a98761243059fb00d4b43909a284d890aa5a1c84d0166c483841411221180a8090870007e088) a1aZ)
 (a1aU 0xeca491202acf00ca68e4ac4ea913048ce6248261734ec82a0650da40a9876453120865024d3c3122980c1e212a619d508c05d3089730eca684030b484ba8764352107fa224dc3b2a1908428c126e19d508c41c0489803240c04a2051038007e107) a1aZ)
 (a1aU 0x3ca8a3401a2c343832a1bb2a432a1924b4139189084dc33992a0833b2026e1d8c950419d881530eca86402ccc02a987654321066600d4c3b2180a929620aa61d90c04954b103530ce8602a4a5842a986743012552c20dcc3b1a082929520ae61d8d040954a903730ce6820a4a5442b986734102552a20cdc3b2a109832cc0a6e1d950840d96603530eca84260b5282a98765421035a940d4c33aa10982d490aa619d50840d6a483409220c10a4038007e246) (a1aN a1aZ
 (a1aU 0x402339a992b4bba32c2c1ac1a43b298920908043dd32a0190cb7801e6e99504c8259881205120a0894060249038007e048) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLRLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x20d9d4194190e55c9d18520de6085d90844c942de618c9504279481803209110c04a2094038007e028) a1aZ)
 (a1aU 0x38322b2451ca8bacc1a132a0ab41a1b9319090804b543992a083e78026da1d04c941ef80372d0e2864a0f7a0198a675423107b3404c53b2a19083d9902a61d88550c1bec03530eca82046ec481a986754012376220cd43b228811bb0a066a19d14048dd8483205111088a4062038007e147) a1aZ)
 (a1aU 0x43c8329922bb1249822b438b28cc39341b290899205cd341a8812307202ae19d1448c149811570ce8a4260a4c049ba6853102460d405d433aa0918292822ea19d5084c149409530ce64a280ab908a986732154055c8254b439928a020a222a5a1cc8550105109530eca6842099488a98765324104ca424d3c31a12882a512269e18d1484152889350ec6a8420992889a8763524104c94254bc32192882a4922a5e190d484152489084c02a4062038007e246) (a1aN a1aZ
 (a1aU 0x421bb243b283b2a3b2a1b492a0b8d4a9909019084c533992a0845610a6299cc950062b083750ce84a62115442ba8674253018aa20d5c33921a8845490aae19c90d4062a483316cea864211514298b675432018a8a0d4c3b2a19083ec30aa61d950c805f6183821441300d00a0861007e147) a1aZ))
 (a1aU 0xca0b230ec46f04cb282062c9128aec654b30ec8642130ed48642a07a8429876a4321053d420c3b4daa18109cdc021e5ad500c84e6d010f52ca8642069640a987654321030b0154c3b2a190098580625dad410c84e6b0114f2ca6842069540a897653421030a81544bb29a1009854062a5d94c9040d298150f2ca6482061482a879653240130a40d4c3b12a18818110aa61d8950c04c088330ed60a864273380a8796354210349a0454bb1aa108184c0a2a5d8d50804c2603512ec6a4820692c08a79635241030941453cb1a9200984a066a1d9490c40c0485350eca4860260241a9876325410348e043d4b192a0818460a1ea58c95004c2303314eca846206014298a76542301300a0cc3d32a190818030a61e9950c804c018384142121110807e405) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xece6cb0a8708cae506eca86e2c846a24021803411209084a2098068054007e009) a1aZ)
 (a1aU 0x1d21941951e0a55902250598d51d468e5c4c8c841eea5950c8423b88150ed2a8642117380a8796243510871a0544bb020a99438b02a61d90144ca1c381409211104c20a4090207e0a7) a1aZ)
 (a1aU 0x706545476263984754725388695241756923321100a98765432106d46054bc3219288342212a5e190c8541a110552f0c86420ad0881a79683425106842253cb41a10a834210a9e5a0d08415a1083152eca86420d63048a9765431206b181454bb2a1881358c062a5d8d508417a509152ec6a8240bd2828a9763541025e940c4d33a9a1082f45122699d4d04817a285134cea68204bd141a98765432105f86254c3b2a18902fc30aa61d950c4097e183811421240c80b0007e266) (a1aN a1aZ
 (a1aU 0x82e06aed10e0ca6886ec904cb0ae844a6c24214052091410a0c02a1038007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLRL : E19B.Tree :=
  a1aN a1aTRLRLL (a1aU 0xa813945108765394459876238639175263947472532010768a95321041c4903b4549a90820e2441da2a4c9441071210ed152642a0838904768a93210541c48154c3b2a19080f1c026daa10c841472c4136d5068420a396109b6a83241051cb044db54190a028e58126daa0c8411472c05712cea864203b54097ab84321051ba904bd5c1a10828dd4425eae0c904146ea112f57064280a3750497ab83210451ba8153c4da990820c91829e26cd48410648a14f13664a20832448a789b3215041922253c4d99082a0c910a2e5d950c84076700f351686420a3732079a8b3421051b9883cd459920828dcc21e6a2cc850146e608f351664208a373027a8b9532104191503d45c9a90820c8a41ea2e4c9441064510f5172642a08322847a8b93210541914143d5ca990820b86821eae4d484105c3210f57264a2082e18887ab9321504170c243d5c99082a0b8609e2a6d4c84105c2c0f15366a42082e15078a9b325104170a43c54d990a820b8511e2a6cc841505c28590148018207e564) a1aTRLRLR

set_option maxRecDepth 100000 in
private def a1aTRLRRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x28cec906ee0ca890c70684ef2470ca64422a1803405220c08a4051038007e008) a1aZ)
 (a1aU 0x58467036942787065433825657618781512312409a7685421307a6024d3b42a10983ce812a619d4d0841cea0952d0e6a8420e7484a97685432106fa224d433a1a8903bcc1269a1cd14481de509241121090c0248438007e0e7) a1aZ)
 (a1aU 0x242b14b81b4c13ab832a191ac314bb0c3c0a8989203dc34a1081aabf20269da14c49014b81134ed0a64280a5c048b769421035575404d3b42989202b682269da14c85015b40952f0c86a4208c888a97864325104644254c33aa189028d422a619d504c8146a0934ed08a4260864889a7684512304324254bb42298902ad122a5da1144c8156889350ce8a4260ac3089a867451230561824d3b422989022ca2269da1144c81165092410a0c0248438007e246) (a1aN a1aZ
 (a1aU 0x6574808657870653476455984219427163211230a987643015287c4154c33a180a943e10ae61d8d0414a1e905730ce6820a50f442a98765421309318154c3b2a1098430a0aa619d5084c218485803409220c10a4038007e0e7) a1aZ))
 (a1aU 0x67951a48237654472a9538126584813586341913200ba9865421033ae205cc3b2a18811a7022e61d9504c08d3809730eca8206469c02b9a873521043a5805cc53a990821d2a02ea61d50840ccf481730eca806425aa08b98765430212d5025cc3b2a190096a80a699e0c85500a521134cf064a280529049a678325410294814d3b4118aa014a22269da08d4500a510934ed046a82052882a987654132029c2454c3b2a189014e112a61d950c840a708552ed086a42073448a976843251039a2254bb42190a81cd10aa61d914c840d8611530ec8a46206c304a98764521303618154bc32a19081b0a22a5e19508c40d850952f0ca842606c282a98765432102f12454c3b2a1188178912a61d95084c0bc484c02a4092038007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xe6b04c8ae0ca8650c6ce488e64c0482262a1881403209110a2094048438007e009) a1aZ)
 (a1aU 0x1c1218d41951e1a4d09618511d8de4c4a0844c942de61950c8062b881530ec64a80314c02b798654320189d2054c3b1a920843a80aa61d95084c1df085530eca86420ee442a98764523108418154bc32a1908420a0aa61d950c841c4485221140c02a0891038007e127) a1aZ)
 (a1aU 0x50462a798134867876453725827345593186231100ba9865341026be205d43b2a18812ef012ea1d950c049778057530e6a4208d6a80b9a8645210366d205d43b29a010ab6812ea1d94d08055b40534cf04682a0b89049a6782345105c4814d3b411a0a82a621269da08d144153105530ec8a624099844a98764532104cc2154c33a1928831d112a619d0c85418e88552f0ca84620d3284a9786542130699414d433a11a882c89126a19d08c54164484c02a2094061038007e266) (a1aN a1aZ
 (a1aU 0x3832a2c34a1994c233b2a3a32a4ba9990908804354ba980a14c78025ea18480d1660c81209105082a4091062038007e048) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLRRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x11d9595161d0cdd610904d5c64a1d8c4884182a5e185508c27f281530ec2840a73e901a986714025399c20dd3c321a8094d4906a619d094c425e283841411108c20a0498070007e0a8) a1aZ)
 (a1aU 0x100ac40c2e6e0ca88b3046cec6252487308624a215370e80a264fe8c0698b70453127f2a04b43daa0190bf8e02a61d884150e06381811441208c2090448207e087) a1aZ)
 (a1aU 0x564725498376a9786b3146435764212586323110096a87542310647004dc3b2a1900b1f00a6e1d950c8418f80374d0ea84206baa02ba6875421305d500bb544a29908309a01daa6150c84184c8134d0ea862048c6029a68754312046300d4c3b1892282c120aa61d8c4901560903530ce2648a0b0442a986713240558220cd43b190a28250c0a6a1d8c850152860334f0c6248a09d2829a7863124054e940cd3b409922827490a69da04c90153a4832111410a0a0838007e266) (a1aN a1aZ
 (a1aU 0x22c13aa3b1a42bb04339a2b9432a32a19018908853cc32299084a87021ee9950c8420a3090f74ca862410518287ba6543102828c0bc5b529a108414511e2da94d04820a284f16d4a6820505141986ba354210828624c35d1aa09041430a61ae8d5040a0a183881501240e0092049007e147) a1aZ))
 (a1aU 0x19e0514a09a5d150c995e01d50a0e61d499950c8c0441da2a54c8410fb240ed1526a42087d910768a93251043ec843b454990a821f6411da2a4c84150fb2052f15686420a78460978ab3421053c2284bc559920829e11225e2acc85014f08892f15664208a78442798ba4321053c1503cc5d1a10829e0a41e62e8c90414f0510f317464280a78284798ba3210453c1413455ca190829dc681a2ae4d08414ee320d157264820a7718868ab93214053b8c23455c9908229dc60a1aa6d0c8414ee2c10d53668420a7715086a9b3241053b8a44354d990a029dc5121aa6cc84114ee285901480e0018207e325) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xcb0ca08ec2ce90708a4e502e8c8642426a1803409211104c20a4098068007e009) a1aZ)
 (a1aU 0x6450765454327867649821985625284172031130a79861342508fa8153cc309a102c7d4069e61948d04248701152ec684a21103028a97634250188180cd3c31209a8454a0a69e18904c162a5030f52c426a811218287a96213504890c0cc533a8992040050a6299d44c81200283841481211108c2098007e167) a1aZ)
 (a1aU 0x2a411bb194232bc33a923a41319cbc2b2a1900880844d33aa19082864122699d50c48143205134cea86204a1901796a853421050c423cb5429a090286209e5aa14d040943103570eca86420a1604ab87654312050b0155c3b2a1881285806da6a0d50841429096d3506a8240a1482b69a835410250a40b5bc529a108284911ade294d048142484d6f14a68204a124197b8a354210508a24bdc51aa09028450a5ee28d5040942283881440a2070019007e246) (a1aN a1aZ
 (a1aU 0x106a8ee6ac8ce86ae86aca8506ca86424004221314ce64a8032d841ba87642530196a40d5c3b121a80cb4a0662d9d50c8065a283821441300c80a0861018407e088) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRLRR : E19B.Tree :=
  a1aN a1aTRLRRL (a1aU 0x43b01a94a104b3a29842a1b40bca2a12bb3b0a40891855b449081aa1634026da28840d50af88134d0e620a844ac209a687130542256084d343881aa112b0226d9e084114cad60134d0e064a8255a209a6873025412ad084d3439902a0956822a61d94c904081241530ec6a482040910a98763254102048454bc3219288132182a5e18d09440990a152f0c648a204c848a986753214022a9054c339a90a0115442a619cc945008aa11530ce6a82404f4a0a986753412027a4854c33aa189013d222a5da14c8500a88c152ed06a428054450a97683251402a2244d433a990a014cc826a19cd48500a6621350ce64a28053308a98673541202915054c33a9a090148a42a619d50c480a4511108c0248438007e3c5) a1aTRLRRR

set_option maxRecDepth 100000 in
private def a1aTRLR : E19B.Tree :=
  a1aN a1aTRLRL (a1aU 0x1805624dc928c9d2562a1d950d58a5d210c5a4c59144802ae1e4c8415061a0156f126420a830c809b76a32105417e2054c3b0aa18108f082a61d9450c0847821530eca8260423c08a987654310211e0255b3c9908228bac02adda4c841145d501530eca6420826a20a98763521041350854c3b19288209a822a61d8c854104d40952f0c4a86201c920a97865243100e48854bc32a1188072422a5e1950c84039209530ec4a86201c8a0a98765243100e44854c3b2a1188072222a61d950c84039109530ec4a862029860a987652431014c2854c3b2a11880a6122a61d950c84053089530cea6428028520a98673521401428854c339928a00a1422a619cc8550050a0952d0ea64280284a0a96873521401424854b439928a00a1222a5a1cc855005090952ed0a642802d460a976835214016a2854bb41928a00b5122a5da0c855005a889350cea642802c3209a867352140161884d4339928a00b0c226a19cc855005860934d0ea642802c2a09a687352140161484d3439928a00b0a2269a1cc8550058508c0248438007e5a4) a1aTRLRR

set_option maxRecDepth 100000 in
private def a1aTRL : E19B.Tree :=
  a1aN a1aTRLL (a1aU 0xd26a48f0724090ecb0ae852c0906b44346eca8c5530e2216f4d2a8642013a80b7a9654321009d204d43b2a190802e8226a1d9508c4017409350eca842600ba029a87654210305d00dd3b4aa190804e602e9e5950c84027281314eca864200b90898a7654231005c824c53b2a109802e40a629d950840c172037530e20a864128c0987a643521004c444c3d321928802621261e990c85401310530f4c86420a098819876a43521004c244c3b521928802611261da90c85401308530ed486420a0984187a6954321009b4043d4b2a190804d902ea1d950c84016c11750eca846200b604ba87654213005b015d43b2a108182d80629da550c84026b0114f2ca8642013540b8a7654321005a845c53b2a118802d412e29d95084c016a05714eca842060b5016a987105432092605c3d321a908025222e1e990c94401290970f4c8642a009482b87a643210504a40dc3b521a908025122e1da90c94401288970ed48642a009442b876a43210504a20cb5c380aa19048b01ee698d1484012510f734c684a20092847b9a6342150049413dcd31a1082824a05ee5a8d1484012490f72d4684a20092447b96a342150049213dcb51a10828249066da1c0550c824380f374c68a4200918879ba6342510048c23cdd31a10a8024609e6e98d0841412302f36d468a4200914879b6a342510048a23cdb51a10a8024509e6da8d08414122830ed7486a420110c8876ba4325100886243b5d2190a804430a1dae90c84142218384062007e803) a1aTRLR

set_option maxRecDepth 100000 in
private def a1aTRRLLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xe106c4ed0aad06890ac70ec844c8e284a26021512eca84027349018a7965402139a440d4c3b012a18cbd40669e180914c65e503809411084c2098068034007e088) a1aZ)
 (a1aU 0x48017560672587065438564358427846523132109a7683245107060154bb4192a0838280aa5da15084c1bf085530eca86240de502a97864531206f2414d43b2a0990378c0a69e19144c81bc505241120c0289048838007e0e7) a1aZ)
 (a1aU 0x65087430354871942398764365986516938421217096a873254104af004db4390aa01a4700a6da1c8550c12380372d0e24a80691a02b968712543048d00d4c3b2a190825240aa61d950c80529203314cea846208f68098a7654321047b2054b43992a00a0980aa5a1cc9504104c03730ec6a824089482b987635410244a40dcc339a8a1022510ae619cd4500912883370eca68240892829b87653410244940cdc33a98a1022490a6e19d4c500912483111088a4062038007e266) (a1aN a1aZ
 (a1aU 0x2c1bb9b2a241ab932b1b8c39b2d0cb2190a00904c3d32a189048e20a61e9950c40a4710350ed2a8624121842a876954310290c20d3b44990a283d910a9da24c85015ec88330f4c6248a118282987a63124058c140cd33c18922841090a699e0c4901608483811441220e0090838007e147) a1aZ))
 (a1aU 0x10ce68b22ea4730c920ca8650cea9250f2ca290422610f74ca864205fe008ab765432102ee403d5cb2a190816f1026e19d5040c8a9809370cea8260454c029b8675413202a600cbdd329a10815a902e59e0c481509f40972cf0624a084fa02b967831254027d00d4c3b1aa108146212a61d8d50480a3105530ec6a8204518819a876345210244224d43b1a289012210a6a1d8d14408910830f74c6a842056640a967813205427b0254b3c09928213d80aa59e04c95009ec03730eca6842051484b987653412028a415cc3b29a081145206ea1d90d484090889750ec86a24048442ba87643510224220cdc3b2a1908188c126e1d950c480c4605370eca86204623019b867542310211224dc33aa109810890a6e19d50840c84483240a2051038007e405) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xaece8ad0e8ca672250ab30c8cf06826482240152ed0a8640340841a98760213459e280cd3c31018a2cf0a06a25d8084d1674303841421209110c0498068007e088) a1aZ)
 (a1aU 0x102ecb0aec60e690caca8e40ca8749124e8462421536eca42087088c0897b6250143842a04bc53181228c1cd02dea180d09460e581803411240c0892030407e087) a1aZ)
 (a1aU 0x21c1950c085165d94ca619125524e1e49d16084c5821ee5950c84191c00f172c468a20bcc40ab6784123055c60155b3c2091a82e30061ee58c914417948174cf028460ab8a02ba6781423505c500d4c33aa109825210aa619d50840d29083316eca86420c968087b965432106332054c3b192280aad80aa61d8c9144156c03530ec6284a0b7482a98763142055ba40dcc3398a12827d10ae619cc508153e883350ec2684a0b72829a8761342055b940cdc3389a12827c90a6e19c4d08153e483209110a4062038007e2a6) (a1aN a1aZ
 (a1aU 0x14121c98119e1d950dd59219161d94cc484c482e61d950c84259881221140c02a0891048438007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRLLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xeac0aec902c90eaeca84906f0a2c8462404621516ec602a8539501b98763541029ba40dcc3b12a081cbd1066a1d80c905670503811441209180c2068030407e088) a1aZ)
 (a1aU 0x158da615e015d059c0d9509a251645ce0c8508422a5d950c841f098170ed2a82064ee380b8796540132771a0544bb01aa093d0b02a61d8c15085e8381403205111088c20a4007e0a7) a1aZ)
 (a1aU 0x4720359867306825905461689357165827691123409b68a1054235f6804db45082a11af72026d9e008d5054b84136cf0406a82a5c108b67a1052435e5804db3c102298aee8826d9e00914c57742134ed08246a08b9209a76814235045c884d343a099282b228269a1c50c94159121530ec8a462098520a98765423104c28854c3b2291882a5282a61d9508c4152921530ec8a6420b8460a98765432105c22854c3b2992082e8c82a61d8d4904174621084c0250849038007e266) (a1aN a1aZ
 (a1aU 0x8d0eaa90ce0aec8e0c8a430d5267522f02466421752eca60285268c08a97601534293260544bb20a901c98b02a61d850940e4c381805441220c10a0860207e087) a1aZ))
 (a1aU 0x3b2a53a409b3c1b2a134c2a109d4aa108c13b2909804c53b2a19081d6422629d9508c40eb209314eca842607590298a765421033ac80cd43b2299081e1602a25d914c840e0a11512ec8a462070504a897645213038281544bb2290819c1406e1a5cd14840e291170d2e684a2071484b869734215038a415c34b9a10829c5206a61d950c840f0701152eca86420703088a97654231038182454bb2a10981c0c0a2a5d950840ce060316d2e86a420712888b6974325103894245b4ba190a81c4a0a2da5d0c8414e25030f52ca864205b18887a965423102d8c243d4b2a109816c60a1ea5950840cb6303314cea864205d14898a675423102e8a24c533aa109817450a6299d50840cba283841421180c8007e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xaceca8e8a2cc68eb308a4eac24642842601409211103084c20a4098068007e009) a1aZ)
 (a1aU 0x18150a8e605dc961d950dd86098d518d60d048402ae61c490c1639881570ce8a4620f2c02ba9782134058e5405d43b2a19083ca80aa5a1cc95041fd20534ed04a6820eb882a978652431075c2154c338a921846510a6a1d94508c232504c02a109406084a038007e127) a1aZ)
 (a1aU 0x42329c329a2342993941bb2ba98a491ab0a490800853cb42192883221129e5a10c8541910854f2d086420ac8841b9786342510642425cbc31a10a832120ae5e18d0841590903530eca48620d5304a98765241306a98154c3b292081b54c06ade18d094416650956f0c6842a0b3282ab78634210559940cbdb42192882cc5125eda10c8541662852f6d086420ab3141a98765423105086254c3b2a109828430aa61d950840d42183811441300c80a2007e246) (a1aN a1aZ
 (a1aU 0x161c98196181ce509589e095c44dd5904c4c902de6194900c667481803211140c04a088a038007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRLL : E19B.Tree :=
  a1aN a1aTRRLLL (a1aU 0x900c4ae72a60e4d30e12a864cc629308330ea6c8ae224134cf06420a837d009a7683210541be4055c3b12a18088f082ae1d9490c0447821570eca8460223c08ab87654320111e0254b3c19082a0dec02a5da0c841506f501750ec4a860223a20ba87652430111d085d43b2a118088e822ea1d950c80447409530cea642801e920a98673521400f48854c339928a007a422a619cc855003d20952d0ea642801e8a0a96873521400f44854b439928a007a222a5a1cc855003d10934d0e2a86401c5209a6875143200e2884d343aa099007142269a1d50c48038a09350ce2a86401c4a09a8675143200e2484d433aa09900712226a19d50c48038909350ec2a8640294609a87651432014a284d43b2a09900a51226a1d950c4805288952d0e2a86401c320a96875143200e18854b43aa0990070c22a5a1d50c48038609530ce2a86401c2a0a98675143200e14854c33aa0990070a22a619d50c48038509530ec2a864029260a98765143201492854c3b2a09900a4922a61d950c48052489084c0238007e584) a1aTRRLLR

set_option maxRecDepth 100000 in
private def a1aTRRLRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x20dd59c1194c195ca15e18c546561c904848d022a5d8c5148273881405209110c02a4062038007e028) a1aZ)
 (a1aU 0x106ecaa0ec68d270ee0ca8652c6b0a930e842422174f2ca28046ec94087a69150423763404c53b28190a3a0b02ea19c148c51d0381805441110a2088860207e087) a1aZ)
 (a1aU 0x2011d895c1950c119d60610d88ca1da4a04dcc48542a61d950c8414f881530eca86402a6c02a987654321053600d4bc32a081929620aa5e1950408d4b10352ed08620a48e842a976843102547420dcc3b22809929540ae61d914048d4aa0372cf06802a48e442b967834012547220cd43b2980a1290c0a6a1d94c04914860374f0c6a2084a4282ba78635102452140cdc3b2a109826890a6e1d950840d34483411240c0892038007e226) (a1aN a1aZ
 (a1aU 0x65624798870465303162974983256917832415108a769315402902c0453cb18a8214815022a5d8c4150a4098150ed226a80520380a8796135042901a0544bb0982a1480b02a61d88550c24a381841421211109084c0207e0e7) a1aZ))
 (a1aU 0x53ab2293244bc3823298194ba320b1cc2ac150c9908854dc3aa08191be302a5e195084c0c310552f0ca8420661881a976854213030c2154bb42a108198610625dad014c84d8b0112f6c80a6426c540a897614523035281544bb0a29019a94062e5d90054c8c698172f0c284a6050482b978614250328240dcbb40a129814110ae5da050940ca088330ed608a6426c380987b6045321361a0454bb20a9181a8c0a2a5d905480cd4603712ec082a64632c09b786412530281414dbc3209281940a066dda10494c0a048536ed0824a0650241ba687540132328e04c53b190a2812c60a629d8c8501496303314ce6428a04b14298a67321405258a0d4b43990a2811c30aa5a1cc850148e183841421210c0807e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xb04c8ca690e8ca68ce4a90aecca864e2642021881421300d00a4068019007e008) a1aZ)
 (a1aU 0xce89032e6c0f0a4ce0c8a670ac94a5290a6424210f34ca840270b640897a654021385aa053cc32a1018c2cb02a5e195008c61638180341120910494062007e087) a1aZ)
 (a1aU 0x8ecae0ca808ae70d0ca8e674cb243152e24624421752ec8a2460cb8c0a98762345105b440d4c3391a2882da1062a5d84914c196981730ec8a4620b6481b98674523105b220cc3b5aa1900b4ce0261ed950c805a6681152ec2a4086d2301a89764253016616054c3b121a80aa0a06a619c90d40550483530ec486a02cc1c0a8976425301540c0d44b3a12980aa0506a61d950c8052c183805441220c10a0807e206) (a1aN a1aZ
 (a1aU 0x106e8a8ae6ce0ca8670c870ce48c46e042422a1172ec240a8730a01b987645210396240cdd3b0811aa4bcc062e9d8d5004a5c503881241120c04a1048838007e088) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRLRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xa8eeca86ec30a6a8ecb0c648930c420642420152f0c08246b3d4818a97605412398920c4d3b280a11cc4506a61d950c8425a183881409211104c20a4070007e088) a1aZ)
 (a1aU 0x8acf0048ceae0ca87064c90ec6526e8c64222a1350ec8a4026ff901a97865421037fc40d4c3b2a0990411902a5da10d408606c0374f0c68420ae8481b976832410574a20d5c3b21900aba0c066d9e08d0055d2483809405090a4052038007e107) a1aZ)
 (a1aU 0x21d5a5419d0a4e1c1950d9c6510d61966104c8c44826a1d950408d8d881530eca86240c5c08a987654132062e0254bb421a908312122a5da10c944189089530ec6a8420a5508a987635241052a8254bc329a108295222a5e194c90414a909530eca864208e448a9876542310472224d43b1aa1082b4c226a1d8d490415a60934f0ca68420ad2889a786532410569424d43b2a19082349226a1d9508c411a489405241120c0238007e226) (a1aN a1aZ
 (a1aU 0x19521905c1d060d9a1d50cd20595e48e04c8414822a5d950c84252609152eca86241293028a97654310294980c54bb1aa108490a122a5d8d5048248505152ec6a82052428189a67534210920a244d33a9a09049050a2699d4d040a48283811421241180c80b0007e127) a1aZ))
 (a1aU 0xd0a924e8e650b048eca6eca68426b30ec52ca6820021530ec8a642072c08a98764523103960254c3b2290981cb00aa61d914840ce5802f14d268a4205f84878a693425102fc223c5349a10a817e109e29a4d08414bf0837512c86a4205f488ba8964325102fa425d44b2190a817d20aea2590c8414be903174ce8a6420723088ba674523103918245d33a290981c8c0a2e99d14840ce460356f2c68a4205f288ab7963425102f94255bcb1a10a817ca0aade58d08414be5030f6d286a4205f14887b694325102f8a243db4a190a817c50a1eda50c8414be283570ec8a64207c0c8ab8764523103e06255c3b2290981f030aae1d914840cf8183421300c80a4007e385) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xacecae4250aef04cac8a6630ce4862460821803411209104a2098068054007e009) a1aZ)
 (a1aU 0x261d948d190ca5c61188551e0d949d15854c48026de29140c4a43a01370f4a8062521c809b7685402317a6044dbb42a09904828226a19c850d41dd21134d0e2486a0ee888a97864532107ea8454c3b2a19083f52226a1d8c91441ee891084c0264052048838007e127) a1aZ)
 (a1aU 0xce473430c9020d2a460ceb28292d0ea70ae4a864210ed52a86420d170087a6954231068b4043d4b2a1098345902a61d950c84194c0314ed2a48620d15808a79652413068aa0544bb29a1083294062a5d94850c1a298150f2ca64820ca481a876953214065220d43b492a188344e02a1e589504c1a2681152ec6a8420ca301a897625143068960453cb1a9208328a0629da4d4850194483530ec42a860d11c087a96325410650c0c3d349928a03285061daa4c855019418384142121110908407e286) (a1aN a1aZ
 (a1aU 0x130e0ca864cae8084d08acec48a8e5026422a61084c02a4092061050838007e008) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRLR : E19B.Tree :=
  a1aN a1aTRRLRL (a1aU 0x612ce8a0708aeccae527088144eb130c4eca8644222172cf484a62048980b96a7425310244a04b5438a291811e40a5aa1c51480c8f2034d12e2a864046882a689715430223440d343c8aa19011a10a9a1e4550c088d0830d2f448a62048680869a7245310243205d343a0a91811d80ae9a1d05480c8ec0370d2ea2864046482b869751430223240dc33ca8a19011910ae19e5450c088c88330ed6a8206445380987b6541032229a045cbb190a28110c0a2e5d8c850148860352d6e28a4603f282a96b71452031f940d4b3d8a29180fc90aa59ec51480c7e4830d36e82a4603f182869b74152031f8c0c34bda0a9180fc50a1a5ed05480c7e283809440a2019007e385) a1aTRRLRR

set_option maxRecDepth 100000 in
private def a1aTRRL : E19B.Tree :=
  a1aN a1aTRRLL (a1aU 0x38765490176a4358542398764987621632955419832100ba687540321134845d343aa181089a412e9a1d50c8044d20574d0ea8642026901ba867540321134445d433aa181089a212ea19d50c8044d105750cea8642026881ba876540321134245d43b2a181089a112ea1d950c8044d085750eca8642026841a987654321012b8054bc32a1908095a02a5da150c8404ac81750ec86a42024608ba876432510123025d43b2190a809180aea1d90c841448c0336d0e420a86235089b68721504311a824db4390aa0188d40a6da1c8550c046a03370ce420a86234889b86721504311a424dc3390aa0188d20a6e19c8550c046903370ec420a86234489b87621504311a224dc3b10aa0188d10a6e1d88550c04688372d0e240a8623308b9687125043119825cb43892a0188cc0ae5a1c4950c046603730ce240a8623288b9867125043119425cc33892a0188ca0ae619c4950c046503730ec240a8623248b9876125043119225cc3b092a0188c90ae61d84950c04648384142038007e564) a1aTRRLR

set_option maxRecDepth 100000 in
private def a1aTRRRLL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xca68ea6c68caeecb02850e6cab06c22408042152d0e60284b314819a86703412598980cbd3420109acb4505e5aa01048d65a183811409301084c80a4052007e088) a1aZ)
 (a1aU 0xe90ca66e90ad00ca866e8d0c4e92c65042422a1530eca86402eac40a987653421074e0154c3b29a1083a280aa619d4c8501cf085530ec8a4260e2482a98765421306f2214d43b2a0990398c0a69e191448c1ca505241120c02a1048838007e107) a1aZ)
 (a1aU 0x506480576482967543408263729837639485321110ba7695432104fcc0454bb229009a7a406a1e5950084d3d1030f52ca864209d640a97681035244e300b55c38a101aa61302a5a1c8054d11490352cf0280a6488441a68b74102354c1a04d43381289a228c0669da10540c910483530eca842609a1c087a96542103438c0cbd34218812a14505e5aa0d004950a183811409084a4052007e1e6) (a1aN a1aZ
 (a1aU 0x2c3c3832a1a83c192248bb2431ac1a3a893188905bcc320929845940ade61904940e2ca036f12c284a6116482b78961425038b240dbcc32a18903d910ade61950c409ec883350ec6a2481103029a87635120488180cd3c3298920440a0a69e194c481220503809481241120c1038007e147) a1aZ))
 (a1aU 0x3cb0218ac02c1ca313832a432192cc391a229339098845bb52a108199f4022d9e950840ccf90116ed4a8420668c40a987654132032e0454c3b2a1890197012a61d950c840cb805350ce02a648559089a8670135242ac824d43380992a15640a69a1c054c90ab11134d0e026a48558849a6870132542ac414d3b400a99218e12269da004d490c708934ed00264a863842ba8671053242aa845d433881a92155412ea19c40c950aaa0574d0e20a64855488ba6871035242aa425d34388192a15520ae9da0414c90c689174ed0206a4863444ba76810325431a214dc339928821a4c226e19cc85410d2609370ce6420a8693029b687325104349444db43990a821a4a126da1cc84150d2505440c2048238007e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xad0e80a8cee0ca8cae26530c730e2464224681803405220c08a4061038007e008) a1aZ)
 (a1aU 0x725670654056731882635863279531823412140a978654103287c4154bb42188293d610ae61d91404ca1ea0572cf06802a4f54429a876430251861815d3c31a1028c30a0a6dda10c094606485803411240c0892038007e0e7) a1aZ)
 (a1aU 0x403b2a1a1c3a83b1aa1aa3942cb8c34c2a18908b1054c3b229188336812a61d91484c19b405530ec8a4206cda01a78964523105f44253c4b2290982fa20a9e25914840d7d1034f2d0a64820c2844a79685321406142153cb429908230a106de618c914418c9096f30c6482a0c6482b798632410563240d44bb2a1188338c12a25d95084c19c605512eca84206ce301a7b86324510538c253dc31920a829c60a9ee18c904154e303821240c10a8058007e246) (a1aN a1aZ
 (a1aU 0x2015d0d91d949a1cd545ce1d95205cc844c9002e69d840d0965f481241120c02a0889060438007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRRLR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xe0ca8a4ca2ed0104c8ac70844a8d0264282e61530ec0842a73c901a987614035299c20dcbc3128821ce4a06a61d90d48426e303841411108c20a0498068007e088) a1aZ)
 (a1aU 0x2cbb2042131b3ca2c10433cb9cc232a191908a884c3b5aa19083e8e0261ed950c841f4681803441220c10a0818407e047) a1aZ)
 (a1aU 0x857430548327472398657368165432837154612100987a62435105e4424c3d31218a82f220a61e9890c41579102f530c86a420c3700a987654321053b0254c3b2a189029d80aa61d950c4094ec03512ec68a420ae504a897634512057281544bb1a28812b9405e6a18c9144182608f350c6482a0c130279a8632410560980bcc532291882e4a11e62991484c172504f314c8a4206b92816b8972345104d92235c4b91a0a826c909ae25c8d04153648388141124092038007e266) (a1aN a1aZ
 (a1aU 0x4076556487746537534663892719158343211200a987654321094c6054bc31920a848e20aa5e18c904164710334ed04682a1238429a76823410591c20d4bc31a920847120aa5e18d490063890334ed0a648211c2429a7685324018e120d4b43990a2840830aa5a1cc8501604183821441210c08a8070007e167) a1aZ))
 (a1aU 0x5706492830437269898654326835735764978451112087ba65432103e7004b53da299081ef1026e1d95040c88b809370eca8260445c029b87654132022e00b4d5ba1a9081eea02e619d4500c88b409730cea2860445a02b986751432022d00cd34392298812221269a1c9144c09110534d0e48a20648881a96782543102442254b3c12a09812210aa59e095040c910831374e68a4207b700a968715403222b0254b438aa18111580aa5a1c550c808ac03750ce84a62048504ba867425130242815d433a12881921406e5da1490c409088972ed0a4826048442b976852410324220d5c3b229188120c12ae1d91484c090605570ec8a4206483019b786542310241424dbc32a1098120a0a6de1950840c9050324092049038007e3e5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xdd5e1951950d4d9c55e099c550849188c042a5a1c090c5682c03809411301084a2098068054007e029) a1aZ)
 (a1aU 0x15d9c1951a44d5e0125d4ce1509aa1e498d0848422a5d950408e3c98130ed6a8640319380b87963254018a1a0544bb020992c3cb02a61d900c4961e381805409211102c20a4007e0a7) a1aZ)
 (a1aU 0x4876575842870465374523665983219325843211009a6874235106bc424d343a118a835e20a69a1d08c415af10374cf0486a20d7444ba6782431506ba215d33c121882b5d1066e1d9508c41ac609370eca84260d63029b8765421036b180d4c3b2a190836cb02ada1d4c90419a50956d0ea64280cd282ab68753210466940cdb3c1a92083349126d9e0d485019a48536cf06a4208cd241a96875432106086254b43aa189030430aa5a1d50c40982183811421280c40b0007e266) (a1aN a1aZ
 (a1aU 0xe0ca8eb0090ca4e8a30d0684ab08e262424c61530ec8a642133a01a897654321099c80d4bc30922984c0a069e6188514c260303805111088c40a2098068007e088) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRRL : E19B.Tree :=
  a1aN a1aTRRRLL (a1aU 0x1c238c932b39aa140c823a8cc4c18a3b32a194b43a810845cbb2a19080f2a01edaa54c84106f440f6d526a420837a107b6a93251041bd043db54990a820de811edaa4c841506f404cf17286420a308a0678b93421051844833c5c9920828c22219e2e4c8501461108cf17264208a30882786ab432105174303c3559a10828ba141e1aacc904145d090f0d5664280a2e844786ab3210451742155cbb2a19080f1a022daa54c84106ec4116d526a4208376108b6a93251041bb0445b54990a820dd8122daa4c841506ec054f17286420a304a0a78b93421051824853c5c9920828c12229e2e4c85014609094f17264208a30482986ab432105172304c3559a10828b914261aacc904145c89130d5664280a2e444986ab321045172213545ca99082094a81aa2e4d484104a520d517264a208252886a8b9321504129423545c99082a094a09a2ae54c84105e340d15726a42082f19068ab9325104178c43455c990a820bc611a2ae4c841505e305a0068018207e544) a1aTRRRLR

set_option maxRecDepth 100000 in
private def a1aTRRRRL : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x1c58d95d21c1950d9d48d21a6094d09144c842a61d8c4815277881405241110c02a2090838007e028) a1aZ)
 (a1aU 0x8046570653407451683842693184872633122150a98765432107ae0254bb42a19083d2112a619c914c05e0a0952d0e84a602f04849a876532410749824d3c31a92083a4a12a5da0c95041c0489405241120c0289038007e0e7) a1aZ)
 (a1aU 0x108ecae0ca86b2290ec06ed08d0a68550b24e642420f752ca86420b7c40a98765432015b600d4c33aa0811a4a1062e9d95084c16a98152f0c08246ab4481b986710324548220d43b4aa19082c0e02e1e5950c80558681174eca86420a8301a8976041352529603d44b0a2819288a066e19c15048d14483530ec8062a4a51c078a96410532510c0cc5b3a80a11a28506a61d950840d0a183409211104c20a4007e206) (a1aN a1aZ
 (a1aU 0x403b2a1b2a38a1bb2bb2a4a9c13b42a1910819084c53b192a0849e40a629d8c950064f203314ec64a8211388298a7632540189c40cc533992a0846210a6299cc9500631083750ec2486a110482ba87612430588240d5c3b109a28440a0aae1d884d01620503821440c80a0861038007e147) a1aZ))
 (a1aU 0x4a1c282129cc3b433a299b8b294d2c3b242131b89008543cb1a29081d6222a1e58d09440eb10950f2c6842a075882a87963421053ac40d4b43aa19081e1c02699e10d4840ecc1134cf0864a20766049a6784321503b3014d33c2190829d9806a5a1d14c840eeb01730ec86a42066508b9876432510332825cc3b2190a819940ae61d90c8414cca0370f2c68a4206d488b879634251036a425c3cb1a10a81b520ae1e58d08414da90372ed068a4206e448b9768342510372225cbb41a10a81b910ae5da0d08414dc883370ec68a420703089b876342510381824dc3b1a10a81c0c0a6e1d8d08414e0603314ec6a84205618898a763524102b0c24c53b1a90a015860a629d8d48410ac30384142128058007e3c5) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xe06cac86aeca8b0ce486ce850ae842420621205109082c10a2098068054007e009) a1aZ)
 (a1aU 0x1b22aa34103b0a2149c3b43931b2489c39098a854bc30a921845620aa5e1854900e2b103712ec2a864110502b897615430288280c5d3b20a918448c0a2e9d905480e2460312f4c8642a109182897a6432105848c0dc4bb0a1a903a850ae25d850d409d4283881411240c0892058007e147) a1aZ)
 (a1aU 0x6ecb090a68e906eca8b0e72f02ca46b482c422041512eca86420d9a80a98673245106b50254c339920a835a80aa619cc90415ad403730ec8a6420d88c0a78964235106144253c4b2118a830a20a9e25908c415851034f0d284a620bd844a78694251305ec2153c34a12881af6106e1da4d094419288970ed26842a0c9442b876934210564a20cd3c3291a082c4a1269e1948c5016250534f0ca46208b1281a87695243104d862543b4a9209826c30aa1da549040d36183811240c20b0068007e286) (a1aN a1aZ
 (a1aU 0x18d1e15954928e61cdc5915a16059c8450c802de61950c84265481221140c02a0891088438007e028) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRRRR : E19B.Tree :=
 (a1aN (a1aN (a1aN (a1aN a1aZ
 (a1aU 0x23b023c1b0b2ba41b2a1429b98c943291890804c53b2a00994f9a02629d95040ca78c81803405209110a2064038007e048) a1aZ)
 (a1aU 0xca10a6ec8ae650c80ec4a530ec72c7084862220cf5702680a4fd6406a7b81304527eaa0544bb2a1810bfcb02a61d9500c85fe38180341120908494062007e087) a1aZ)
 (a1aU 0x40537a862198765876543721642854646325231100ba98754310264e205d43b2a1810b03012ea1d950c805818057512e86420abdb00ba9873421055ed405d43b2a1810a36812ea1d950c8051b40534cf04682a0989049a6782345104c4814d3b41920a826221269da0c9144131105530eca8426091844a987654231048c2154bb42a118831d112a5da15084c18e885530ec6a8420b2304a98763541205918154bc329a1082c8a12a5e194d048164504c02a4092049038007e266) (a1aN a1aZ
 (a1aU 0xce6a908ecae512a8830c70eca2ac842264601241120c02a0889048438007e008) a1aZ))
 (a1aU 0x1c18d215166185921d4e09e5500dc564e61d8848c42e61d8c9500507803370ec64a08283a0198b7632054141c80b54c3aa1900a09302e1e595084c10290370ed28a426081441a69875430214116045bcb2a1188204a062dda5148c410248352d0ea80642821c087b96543210408c0c3db4a29908204506ddaa485500d001831410a0c10a0860407e1a6) (a1aN (a1aN (a1aN a1aZ
 (a1aU 0xaecca8c702e906ec486ed22f0466842420a1805409211102c20a4098070007e009) a1aZ)
 (a1aU 0x3c29a9b23c349b8a29b931c3b2c28b1a1208090543cb2990a048a20aa1e594c841245103530ce6a428121842a986735210490c20d4bc32918a045980aa5e1948c4122cc03350ec642a810d3029a87632150486980cbc53118a2844c60a5e2988c501626303841411220a8090858007e147) a1aZ)
 (a1aU 0x15d921d6490d521d8819162460d915d0a61d8c48042e61d914c841ba681174eca86420d93088ba765423106c98245d3b2a1098364c0a2e9d950840db2602f70d486a420c32487b86a432510619223dc352190a830c909ee1a90c841586483316d468a420c314898b6a342510618a24c5b51a10a830c50a62da8d08415862832ed7086a420dc0c8976b84325106e0624bb5c2190a837030a5dae10c8415b8183881441300d00a2007e226) (a1aN a1aZ
 (a1aU 0x18234b92c2b43bb2a12b419a413b12890a09805cbc51a88124d72026e1e94c04926b601084c02a108c05084a038007e048) a1aZ)))

set_option maxRecDepth 100000 in
private def a1aTRRRR : E19B.Tree :=
  a1aN a1aTRRRRL (a1aU 0x1a60d5d1409e610e1c1950c985d251896251d854844c26a1d950840cb7881350eca826405ac089a8765431202d6024d43b2a190816b00aa61d950840cb7481530eca826405aa08a98765431202d50254c3b2a190816a80aa5da10d4840b309152ed0864a2059844a97684321502cc214d343a2899013142269a1d14c48098a0934d0e8a64204c5029a867541320262444d433aa18901312126a19d50c84098905350eca82640404489a876543120202224d43b2a190810110aa5a1d144c809861152d0e8a62404c304a96874532102618154c33aa0990130a22a619d50c48098509530cea864204c282a98765413202012454c3b2a1890100912a61d950c84080485241120c0238007e3a5) a1aTRRRRR

set_option maxRecDepth 100000 in
private def a1aTRRR : E19B.Tree :=
  a1aN a1aTRRRL (a1aU 0x38432a1b1c0dd2a14c12a3d498a0bb29bb2a3b21c9108043d4b2a19080cf801e2a5950c84065881370eca806422cc089b876543021166024dc3b2a19008b300a6e1d950c840598030f52ca8642032a40b9876540321165045cc3b2a18108b2812e61d950c80459405730eca864202ca01a976843521018c2454bb42192880c6112a5da10c85406308552ed086420a3184176a9854321017b803b4d42299080bda01daa6150c8404ac81530eca806421e608a98765430210f30254c3b2a190087980aa61d950c8403cc03530ec8a64202b508a987645231015a8254c3b2290980ad40aa61d914840c56a0352f0ca864202b488a978654231015a4254bc32a10980ad20aa5e1950840c56903530eca864201f448a98765423100fa2254c3b2a109807d10aa61d950840c3e883350ec8a64202b3089a876452310159824d43b2290980acc0a6a1d914840c5660334f0ca864202b2889a786542310159424d3c32a10980aca0a69e1950840c56503350eca864201f2489a8765423100f9224d43b2a109807c90a6a1d950840c3e48324112038007e5c4) a1aTRRRR

set_option maxRecDepth 100000 in
private def a1aTRR : E19B.Tree :=
  a1aN a1aTRRL (a1aU 0x140d1a249c690ca9a61e61d950c85e0959e8558950c6244019e2e950c8402da00cf714a8642016c8067ba85432100b6205cc3b29908202b082e61d8d4841015821730ec64a2080ac08b9876321504056025cc3b19082a02b009da2e950c8402d600ed714a8642016a8076ba85432100b5204dc3b29908202a8826e1d8d4841015421370ec64a2080aa089b876321504055024dc3b19082a02a80aa5a1c550c802524152d0ea2864012910a96875413200948454b43aa189004a412a5a1d50c84025205530ce2a8640128a0a98675143200944854c33aa099004a222a619d50c48025109530cea8642012882a98761543200943054c3b28a19004a142a61d9504c8025091530eca8624012844a9876543210094214d3438aa19003148269a1d450c8018a2134d0ea826400c5089a687543120062824d343aa190803140a6a19c550c8018941350cea286400c4909a867541320062444d433aa18900312126a19d50c84018905350ec2a86400c4609a876514320062284d43b2a09900311226a1d950c48018889350eca864200c442a96871543200619054b43a8a190030c42a5a1d504c801861152d0ea862400c304a96875432100618154c338aa190030a82a619d450c8018521530cea826400c288a98675431200614254c33aa1908030a0aa61d8550c80184c1530eca286400c250a98765413200612454c3b2a1890030912a61d950c84018484c0238007e7a3) a1aTRRR

set_option maxRecDepth 100000 in
private def a1aTR : E19B.Tree :=
  a1aN a1aTRL (a1aU 0x33990a5ad4c009ad44ba154c32a190a93c323b50c2ca131b8043dd32a19080238021ae9d50c8400fa010d56ea8642007c8086a7b54321003e204dc3b02a19081b0826e1d9410c840d821370eca8064206c089b876543021036024dc3b2a190081b00a6e1d950c8400d802d174ea8642007b0068ab754321003d403453daa190801e902e61d8150c840d441730eca0864206a10b9876540321035045cc3b2a181081a812e61d950c8040d405730eca8642006a01ba68705432102c905d343a82190816442e9a1d500c840b21174d0ea8604205904ba68754320102c815d343aa1908016406ea19c150c840b141750cea0864205890ba86754032102c445d433aa1810816212ea19d50c8040b105750cea8642005881ba87605432102c305d43b282190816142ea1d9500c840b091750eca8604205844ba87654320102c215d43b2a190801610662e9d50c8400ee013156ea864200768098a7b54321003b2054c3b02a190819882a61d9410c840cc21530eca8064206608a98765430210330254c3b2a190081980aa61d950c8400cc0334d0e0a8642055209a68750432102a884d343aa019081542269a1d50c0840aa0934d0ea86402055029a68754321002a80cd43382a1908152826a19d410c840a921350cea80642054889a86754302102a424d433aa190081520a6a19d50c8400a903350ec0a8642054609a87650432102a284d43b2a01908151226a1d950c0840a889350eca86402054429a87654321002a20d4b4382a190814c82a5a1d410c840a62152d0ea8064205308a96875430210298254b43aa1900814c0aa5a1d50c8400a603530ce0a8642052a0a98675043210294854c33aa0190814a22a619d50c0840a509530cea8640205282a986754321002940d4c3b02a190814982a61d9410c840a4a1530eca8064205248a98765430210292254c3b2a190081490aa61d950c8400a48238007ea42) a1aTRR

set_option maxRecDepth 100000 in
private def a1aT : E19B.Tree :=
  a1aN a1aTL (a1aU 0x248d1c2933b42ca15389814398d2cb3aa18d1054bc1a32a19083b5d4aa190800b801edaa550c84005a00f74d2a8642002c807ba965432100162035d4c02a190807081aea61410c8403820d7530a8064201c086ba9854302100e0235d4c2a1900807009aea6150c840038036ed52a8642002b00b7a69543210015405bd4b2a190800a902daa60150c84034416d530a0864201a10b6a9854032100d045b54c2a1810806812daa6150c804034056d530a8642001a01ba769543210014c05d3cb2a190800a502e9a60150c840324174d30a0864201910ba69854032100c845d34c2a1810806412e9a6150c8040320574d30a8642001901ba976543210014605d4b402a190806282ea5a1410c8403121752d0a8064201888ba96854302100c425d4b42a190080620aea5a150c840031037530c0a864201860ba98650432100c285d4c32a0190806122ea61950c084030897530ca8640201842ba98654321000c20c3b54aa1908009c021e9a550c84004d010f52ca864200264076a9805432100b103b54c282190805841daa61500c8402c10ed530a860420160476a9854320100b013b54c2a190800580629da550c84004b0114f2ca86420025407a69805432100a903d34c282190805441e9a61500c8402a10f4d30a86042015047a69854320100a813d34c2a19080054062a5d950c84004980f52d00a8642014a07a96850432100a483d4b42a0190805221ea5a150c08402908f52d0a86402014827a96854321000a40bd4c302a190805181ea619410c84028a0f530ca80642014487a98654302100a223d4c32a1900805109ea61950c8400288350ed2a8642002380a8796543210011a053b4c02a190804c829da61410c84026214ed30a8064201308a76985430210098253b4c2a1900804c0a9da6150c84002603512eca86420022c0a79680543210095053cb4282190804a429e5a1500c84025114f2d0a8604201284a79685432010094153cb42a1908004a069e618150c84024c14f30ca0864201250a79865403210092453cc32a18108049129e61950c804024854f30ca8642001241a9876543210010e054bb402a190804682a5da1410c840232152ed0a8064201188a9768543021008c254bb42a190080460aa5da150c8400230352f0c0a864201160a9786504321008a854bc32a0190804522a5e1950c0840228952f0ca8640201142a9786543210008a0d4c3b02a190804382a61d9410c84021a1530eca80642010c8a98765430210086254c3b2a190080430aa61d950c8400218207edc1) a1aTR

set_option maxRecDepth 100000 in
private def a1astart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1aT : a1aT.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
  have ha1aTLLLLL : a1aTLLLLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLLLR : a1aTLLLLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLLL : a1aTLLLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLLLL
    exact E19B.Tree.all_node_of ha1aTLLLLL (by decide +kernel) ha1aTLLLLR
  have ha1aTLLLRL : a1aTLLLRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLLRR : a1aTLLLRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLLR : a1aTLLLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLLLR
    exact E19B.Tree.all_node_of ha1aTLLLRL (by decide +kernel) ha1aTLLLRR
  have ha1aTLLL : a1aTLLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLLL
    exact E19B.Tree.all_node_of ha1aTLLLL (by decide +kernel) ha1aTLLLR
  have ha1aTLLRLL : a1aTLLRLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLRLR : a1aTLLRLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLRL : a1aTLLRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLLRL
    exact E19B.Tree.all_node_of ha1aTLLRLL (by decide +kernel) ha1aTLLRLR
  have ha1aTLLRRL : a1aTLLRRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLRRR : a1aTLLRRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLLRR : a1aTLLRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLLRR
    exact E19B.Tree.all_node_of ha1aTLLRRL (by decide +kernel) ha1aTLLRRR
  have ha1aTLLR : a1aTLLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLLR
    exact E19B.Tree.all_node_of ha1aTLLRL (by decide +kernel) ha1aTLLRR
  have ha1aTLL : a1aTLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLL
    exact E19B.Tree.all_node_of ha1aTLLL (by decide +kernel) ha1aTLLR
  have ha1aTLRLLL : a1aTLRLLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRLLR : a1aTLRLLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRLL : a1aTLRLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLRLL
    exact E19B.Tree.all_node_of ha1aTLRLLL (by decide +kernel) ha1aTLRLLR
  have ha1aTLRLRL : a1aTLRLRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRLRR : a1aTLRLRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRLR : a1aTLRLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLRLR
    exact E19B.Tree.all_node_of ha1aTLRLRL (by decide +kernel) ha1aTLRLRR
  have ha1aTLRL : a1aTLRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLRL
    exact E19B.Tree.all_node_of ha1aTLRLL (by decide +kernel) ha1aTLRLR
  have ha1aTLRRLL : a1aTLRRLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRRLR : a1aTLRRLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRRL : a1aTLRRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLRRL
    exact E19B.Tree.all_node_of ha1aTLRRLL (by decide +kernel) ha1aTLRRLR
  have ha1aTLRRRL : a1aTLRRRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRRRR : a1aTLRRRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTLRRR : a1aTLRRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLRRR
    exact E19B.Tree.all_node_of ha1aTLRRRL (by decide +kernel) ha1aTLRRRR
  have ha1aTLRR : a1aTLRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLRR
    exact E19B.Tree.all_node_of ha1aTLRRL (by decide +kernel) ha1aTLRRR
  have ha1aTLR : a1aTLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTLR
    exact E19B.Tree.all_node_of ha1aTLRL (by decide +kernel) ha1aTLRR
  have ha1aTL : a1aTL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTL
    exact E19B.Tree.all_node_of ha1aTLL (by decide +kernel) ha1aTLR
  have ha1aTRLLLL : a1aTRLLLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLLLR : a1aTRLLLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLLL : a1aTRLLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRLLL
    exact E19B.Tree.all_node_of ha1aTRLLLL (by decide +kernel) ha1aTRLLLR
  have ha1aTRLLRL : a1aTRLLRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLLRR : a1aTRLLRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLLR : a1aTRLLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRLLR
    exact E19B.Tree.all_node_of ha1aTRLLRL (by decide +kernel) ha1aTRLLRR
  have ha1aTRLL : a1aTRLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRLL
    exact E19B.Tree.all_node_of ha1aTRLLL (by decide +kernel) ha1aTRLLR
  have ha1aTRLRLL : a1aTRLRLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLRLR : a1aTRLRLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLRL : a1aTRLRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRLRL
    exact E19B.Tree.all_node_of ha1aTRLRLL (by decide +kernel) ha1aTRLRLR
  have ha1aTRLRRL : a1aTRLRRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLRRR : a1aTRLRRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRLRR : a1aTRLRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRLRR
    exact E19B.Tree.all_node_of ha1aTRLRRL (by decide +kernel) ha1aTRLRRR
  have ha1aTRLR : a1aTRLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRLR
    exact E19B.Tree.all_node_of ha1aTRLRL (by decide +kernel) ha1aTRLRR
  have ha1aTRL : a1aTRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRL
    exact E19B.Tree.all_node_of ha1aTRLL (by decide +kernel) ha1aTRLR
  have ha1aTRRLLL : a1aTRRLLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRLLR : a1aTRRLLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRLL : a1aTRRLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRRLL
    exact E19B.Tree.all_node_of ha1aTRRLLL (by decide +kernel) ha1aTRRLLR
  have ha1aTRRLRL : a1aTRRLRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRLRR : a1aTRRLRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRLR : a1aTRRLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRRLR
    exact E19B.Tree.all_node_of ha1aTRRLRL (by decide +kernel) ha1aTRRLRR
  have ha1aTRRL : a1aTRRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRRL
    exact E19B.Tree.all_node_of ha1aTRRLL (by decide +kernel) ha1aTRRLR
  have ha1aTRRRLL : a1aTRRRLL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRRLR : a1aTRRRLR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRRL : a1aTRRRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRRRL
    exact E19B.Tree.all_node_of ha1aTRRRLL (by decide +kernel) ha1aTRRRLR
  have ha1aTRRRRL : a1aTRRRRL.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRRRR : a1aTRRRRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by decide +kernel
  have ha1aTRRRR : a1aTRRRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRRRR
    exact E19B.Tree.all_node_of ha1aTRRRRL (by decide +kernel) ha1aTRRRRR
  have ha1aTRRR : a1aTRRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRRR
    exact E19B.Tree.all_node_of ha1aTRRRL (by decide +kernel) ha1aTRRRR
  have ha1aTRR : a1aTRR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTRR
    exact E19B.Tree.all_node_of ha1aTRRL (by decide +kernel) ha1aTRRR
  have ha1aTR : a1aTR.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aTR
    exact E19B.Tree.all_node_of ha1aTRL (by decide +kernel) ha1aTRR
  have ha1aT : a1aT.all (E19C.rowD 12 6 3 1 4096 4096 2 a1aT) = true := by
    unfold a1aT
    exact E19B.Tree.all_node_of ha1aTL (by decide +kernel) ha1aTR
  exact ha1aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a1astart : E19B.startQ 12 6 a1aT a1astart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro L b hb hcard hle hsize hlin _hcov hs
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 1 4096 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S _ => E19C.card_le_big (by norm_num) S)
      (fun T _ => E19C.card_le_n (by norm_num) T)
  exact E19C.solveD (by norm_num) (by norm_num) chk_a1astart chk_a1aT L hsize hlin b hb hcard
    (by norm_num) rest hD
