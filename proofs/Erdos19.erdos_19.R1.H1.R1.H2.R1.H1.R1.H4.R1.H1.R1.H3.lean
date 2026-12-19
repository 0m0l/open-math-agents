import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1: a complete linear space on
11 points with one 5-point line `b`, all other lines of at most 3 points, and every point of `b` on at most two 3-point lines and one on exactly two, and exactly one 3-point line missing `b`, has a proper
colouring of its intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of the parent reduction. New here (`E19C`): class-restricted catalogs. A class is cut out by
a part closed under subfamilies, checked on every candidate (`E19C.okD`), and a part closed under
adding lines, reached by witness lines added first in a fixed role order (`E19C.pre_chain`). Here:
at most two 3-point lines through a point of `b` and at most one missing `b`, checked on every candidate; two witness lines through one point of `b` and one missing `b`. Each catalog row is checked by the kernel (`decide +kernel`); the covering hypothesis is not
used.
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

def okD (n K s f : ℕ) (L : List ℕ) : Bool := !badS n K s L && !badF K f L

def candsD (n K M s f : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => isIn 3 M b && okD n K s f (b :: blocks))

def rowD (n K M s f : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == candsD n K M s f row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

/-- The downward closed part of a leaf class. -/
def Dset {n : ℕ} (K s f : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ x : Fin n, (∃ A ∈ S, A.card = K ∧ x ∈ A) →
    (S.filter fun a => a.card = 3 ∧ x ∈ a).card ≤ s) ∧
  (∀ A ∈ S, A.card = K → (S.filter fun a => a.card = 3 ∧ Disjoint a A).card ≤ f)

theorem Dset_mono {n K s f : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T)
    (hT : Dset K s f T) : Dset K s f S :=
  ⟨fun x ⟨A, hA, hc, hx⟩ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.1 x ⟨A, h hA, hc, hx⟩),
    fun A hA hc => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.2 A (h hA) hc)⟩

theorem Dset_map {n K s f : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n)
    (hS : Dset K s f S) : Dset K s f (S.image (Finset.map e.toEmbedding)) := by
  classical
  constructor
  · rintro x ⟨A', hA', hc, hx⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.mem_map_equiv] at hx
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).image
      (Finset.map e.toEmbedding)) ?_) (Finset.card_image_le.trans (hS.1 _ ⟨A, hA, hc, hx⟩))
    intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
    rw [Finset.card_map, Finset.mem_map_equiv] at hB2
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ Disjoint a A).image
      (Finset.map e.toEmbedding)) ?_) (Finset.card_image_le.trans (hS.2 A hA hc))
    intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
    rw [Finset.card_map, Finset.disjoint_map] at hB2
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)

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

theorem okD_of_Dset {n K s f : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n)
    (hD : Dset K s f (L.toFinset.image (E19Mask.decode n))) : okD n K s f L = true := by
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
    have := hD.2 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  simp [okD, h1, h2]

theorem tree_stepD {n K M s f : ℕ} {T : Tree} (hK : 1 ≤ K)
    (hall : T.all (rowD n K M s f T) = true) (i : InTree T) (B : Finset (Fin n))
    (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1)
    (hD : Dset K s f (insert B (state n i.val))) :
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
  have okB : okD n K s f (E19Mask.encode B :: row.blocks) = true :=
    okD_of_Dset hK nd' bound' (by rw [hst]; exact hD)
  have cand : E19Mask.encode B ∈ candsD n K M s f row.blocks := by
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
theorem reaches_fromD {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M K s f : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) → Dset K s f (insert B (states i)) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (Fall : Finset (Finset (Fin n))) (hD : Dset K s f Fall)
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
    have dB : Dset K s f (insert (B.map e.toEmbedding) (states i)) := by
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

/-- Witness kinds: `0` meets the `K`-line in one point; `1` meets it where the line of role 1
does; otherwise misses it. -/
def pred (code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  match bl with
  | [] => false
  | k :: rest =>
    if code = 0 then isIn 1 1 (c &&& k)
    else if code = 1 then
      (match rest with
       | [] => false
       | l :: _ => (c &&& k) == (l &&& k))
    else (c &&& k) == 0

def spred {n : ℕ} (code : ℕ) (Ws : List (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  match Ws with
  | [] => False
  | K :: rest =>
    if code = 0 then (B ∩ K).card = 1
    else if code = 1 then
      (match rest with
       | [] => False
       | l :: _ => B ∩ K = l ∩ K)
    else Disjoint B K

theorem pred_of_spred {n : ℕ} (e : Fin n ≃ Fin n) (code : ℕ) (Ws : List (Finset (Fin n)))
    (B : Finset (Fin n)) (h : spred code Ws B) :
    pred code (Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
      (E19Mask.encode (B.map e.toEmbedding)) = true := by
  match Ws, h with
  | [], h => exact h.elim
  | K :: rest, h =>
    simp only [List.map_cons, pred]
    simp only [spred] at h
    split_ifs at h ⊢ with h0 h1
    · rw [← E19Mask.encode_inter, isIn_iff (le_refl 1), E19Mask.count_encode,
        ← Finset.map_inter, Finset.card_map]
      omega
    · match rest, h with
      | [], h => exact h.elim
      | l :: _, h =>
        simp only [List.map_cons]
        rw [beq_iff_eq, ← E19Mask.encode_inter, ← E19Mask.encode_inter, ← Finset.map_inter,
          ← Finset.map_inter, h]
    · rw [disj_enc, Finset.disjoint_map]
      exact h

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

theorem colored_of {n K M s f : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowD n K M s f T) = true) (i : InTree T) :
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
theorem finish {n K M s f : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree}
    (hall : T.all (rowD n K M s f T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n))
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f (H.filter fun A => 3 ≤ A.card))
    (F0 : Finset (Finset (Fin n))) (hbF : b ∈ F0) (F0H : F0 ⊆ H.filter fun A => 3 ≤ A.card)
    (base : ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = F0.image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have reached := reaches_fromD (fun d : InTree T => state n d.val) M K s f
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
theorem solveW {n K M P s f : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (preQ n M P codes pre T) = true) (hstart : startP n K pre ext = true)
    (hall : T.all (rowD n K M s f T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f (H.filter fun A => 3 ≤ A.card))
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
theorem solveD {n K M s f : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hstart : startQ n K T ext = true) (hall : T.all (rowD n K M s f T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f (H.filter fun A => 3 ≤ A.card)) :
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

end E19C

private abbrev h3N := E19B.Tree.node

private abbrev h3Z := E19B.Tree.leaf

private abbrev h3U := E19B.unpack 11 11

set_option maxRecDepth 100000 in
private def h3TLLLLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x180550dd49e0d95118d84cc90854402a1d950804e92d04a875642310baf40661d950c40b00302a867534201bd851261d5890c42d79249865743021b7c48a6195d0c04b1192192110a142844828c0c40e003e0e9) h3Z)
 (h3U 0x31ba2929b3a8b9b23a2a40b09209900452bb20091c77c1112aec8024726f0144b3aa009949aa1112cea802652668244abb2189029985112aec82640bc61244abb209182d784530eca84621101444c3b2a190848a50530eca86420e5d144c3b2a19083ed44530eca84620db8c44c3b2a190846530924220b01488508980e003e1a8) (h3N h3Z
 (h3U 0x2b01bb02a1a3a190b198ba0931285432b990a076a44512aec48261d58a150490512218301508940940e003e04a) h3Z))
 (h3U 0x6c0ea80cae2ea86ce28cae8a2484426114eac20864acb044d32b92009aa0c0952eca86420a8a80c4bb29a09030591112eca80246c1240c4abb21180b0160550cae80624c0d124d33a9892030228514211290482610940e003e108) (h3N (h3N h3Z
 (h3U 0x3023a9a32a1221bb12891289988054bb29a1086e6c0530eac68421b9210c90890c0544244460610910e003e04a) h3Z)
 (h3U 0x11d9419d4d950d19d51cd0c84488402699d44c81285e028a76532140a1b80661d590c04ad4b049876523401b5c912a1d94d0482d6a4291114212290450608a08e003e0a9) (h3N h3Z
 (h3U 0x190d5c50d09945885590c4c802a5d9484d03cb5088975643120f350a248441602a2121224308540910e003e04b) h3Z)))
 (h3U 0x72045605616053474525617724631241309867543120423412619d50c804d64489867542301243112259d50c480b7c4298657423013850922595d0c48101422a975634210418a22a5d590c84104a84a86574320141a89229d5908c40969849a765431022ce606695d908c40919448a675431022cc50700c90604940940e003e1a7) (h3N (h3N (h3N h3Z
 (h3U 0x650547013656342767246421321350a865721403c2c8926159c4810f592229876532140d4260a619d50c842ab1509867532410cd0512619d50c482ea9309876532410a9e49261d94c85028c122a1121221421602a41240e003e109) h3Z)
 (h3U 0xa0c8e4680f0c2cae630c6ae8648a224130eac2846121d884c3b2a091848761130eca86240e29824c3b28a1184e449130cea42861209224c3ab209184e446130cae248612091244bab2109848832112eca48261220c44c3b290821b8b30312eca48261280a444bb28921848e28912cea40269258a0c4bab210984a026112eac428612389244b2b8109a496243806814848a10a1410e003e208) (h3N h3Z
 (h3U 0x21b8b2ab390ba3123a91218988054b3aa190874ca0530eca86241cb6114c3b2a19086fc84312eca86421c64914888a0c0542242450640a20e003e08a) h3Z))
 (h3U 0xaec40ce48c08a62c8e4642e8826264a112eac864210bb014c3b29a10842ea0530eca4682106d224c3b29a10835a48530eac46821091124c3ab1a10832c44512eca64821090a244bb2a190832c28512eac6482106c9244bab2190835a24521224430602a20c80e003e148) (h3N (h3N h3Z
 (h3U 0xc0a80a6aee2c4a64ec462842c68130eca86421d1b0254bb291a0872744952eca68241bc910d019050c181290490620a20e003e06a) h3Z)
 (h3U 0x194150191c95908c5c5d8cc5084c942a19d50c8430ba289876542310c12612619d50c482d09489867542310b3c512619d50c482a9928a0522228424602a41210e003e0a9) (h3N h3Z
 (h3U 0x50564652637263432512311409876541032f5688a25d94c8503d51429876541230f2e48b0250890514210b01520920c20e003e06b) h3Z))))
 (h3U 0x2b81b410a13c330229a9b9442a3b32a0990854b2b920818e1c1152cae4620837f0254b2b9180a0dfc0534cae84206386884d32b990820dfa0934cae6402837e814c3ab209900bc92112eac286402f2444c3ab192080bb90930eac642802ee414c2bb209900bc8a112aec286402f2244c2bb192080bb88930aec642802ee2144b3a90a180d651112cea462802d54244b3a91a080b550512eca428603592444bb2918a00b548912eca468202d5214c33a892180d632130cea642802d4c24c33a992080b530530eca24860358a84c3b2990a00b528930eca648202d4a14216028c0940e003e346) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x4605736605453727337623251211409876534210d57842619d4c904321a449876542310bf08c261d944d0828ea249876512340c6a88a25d94c8503221828967521430c98492259d4c4902e4122a1121221421602a20a80e003e109) h3Z)
 (h3U 0x24328313a8339ab338a3a8a11890a11844bb2a19084d1a0530eac84260be61144bb2a1180c2984330eca86421305244c3b2a18904a448530eca864210f5144c3b2a189032e44514eca68421334a4453b2a10984af28514eac68420fe894453ab2109835b24581244450602a40c20e003e168) (h3N h3Z
 (h3U 0xc68a6ce8c86a4cea4a42864220130eca86421df9814c32b918a076944512eac68241dbcc0cc2bb1209871828530aec86043c88a0e01a0920a24430520910940e003e0aa) h3Z))
 (h3U 0xaac68ec6b0e84b02ce427082684420130cea68420e15244c33aa1081b7e48330cae86420e15184c32b92081b7e44330eca84620bd8c84c3ab121882f631112cea68420d8ca444b3a9920834828912cae86420d8c9844b2b91a0834824940641450850c09420e003e148) (h3N (h3N h3Z
 (h3U 0xce0a6804aa84c8cc8624862624a114cea28065c970244ab398a106e384930eca82461bd142490882c0524222304510940e003e06a) h3Z)
 (h3U 0xc15d8519d950990d5d88d08944c40261d94d0482c9e048976534120aab80a61d9490c42f74249876534120b6108661d94d084275a2492112180a884a0610910e003e0a9) (h3N h3Z
 (h3U 0x64605644367362543131221509876540321f3b0930150192112184281488608980e003e02b) h3Z)))
 (h3U 0x151814dc1d60c9945cd9055d8d0850c4826159d08c413e42498756432104c6c2261d590c084e4b04a875642301382a12a1d590c4093b281a857643201378922a15d908c049e244a8576421033a490661d5908c4106984987564213041c60a615d90c8410614898576423103e0512615d9084c0f994289657430124e44a22595d08c04ef12498657421303c048b01501911141180e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x62753652054621678134141433250a976532401d9580a29d9490c43655029876543120b1d08a61d950c8433bc219876534210b7888a259d50c842de12292112180a844a0620a20e003e0c9) h3Z)
 (h3U 0x19d5014810d9459851d8c8c8450c94261d94c9006b06029876532401abf40a61d58d0842ada289875643210ab088a259d50c842a41428975634210a6c4a261d950c8429812290312218301520910c20e003e0e9) (h3N h3Z
 (h3U 0x3902832a318aa3389a89aa1218904c3b2a091874e88550eac84261d3911543b2a1081f7c28330eac82407df090e01a0922218308508940c10e003e08a) h3Z))
 (h3U 0x100288ceec0a86c48a8e6c50a4a62642130cea864031c6244c3b2a118846a88550cae846211c512543ab21900c6a44350cea86420b04a44c33aa1180c2528950cae86421094944c32ba1180ac124940642430604a21280e003e108) (h3N (h3N h3Z
 (h3U 0x8c4aeace2c4e68a68626842a40150eca80463d2a84543b2a1018f53a0930cae86241d3e144c32ba09906fc84930eca82461d54a4490882c0544244444608980e003e0aa) h3Z)
 (h3U 0x1d0995cd0150d94ddc98cd4448850269d94d04832de01a967541302cc340a61d950c086b23049867524301c4489261d949040f28a218976542310b6c492259d48c502f6122921112142824a0620a08e003e0e9) h3Z))))
 (h3U 0x2813a341b240a1c2bb3b2a3291aa13891880543b2a18090c4c0950eca8620431301543ab11882068a2150aec642081a284543b2a1809048a0950eca862041228144b2b8a1900af91112eac428601964244bab109a006590512ace826402be2844abb0921806588912aec246801962144bb2a18900c344912eca8642030d114c3b29a10808d31130eca864201d8c24c3b2a189007630530cea86420234a84c33a9a10807628930cea682401d8a14c33a8a19006b26130eca826401ac944c3b2a189004924930eca8642012491421602a41240e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x405763065654735576617121233240a865724301d3f80a2959d08c074fd029865743120ba508a6195d0c8432c4219867543210d3290a25d94d08434c98292112180a84450510980e003e0c9) h3Z)
 (h3U 0x301ba282a393298b1a43c0b210899228543b2a10984afa0930eca842612c6814c3b29920832c84930eca64280bca114c3b2a189042184330eca6842116d1444bb29a0904ab29130cea864212a0a244bb29a1083fe25112eca86420c5c9244bb2a189031a24522228301508908c80e003e168) (h3N h3Z
 (h3U 0xec086aa04aeaeacce4428642268150eac80463c5a84543ab21018f59a0930cae86241d9a144c3b2a099076e29130eca86241db4a2490882c0544242448608980e003e0aa) h3Z))
 (h3U 0xe846ea8cc0a86ea62ecc42a2a62448130eca86420d97014c33aa19082d849130cae86420d79144c3ab2118830e44930eac86420d011144bb29920835a30912aec68420d289444abb1920834124922222430602a40a10e003e108) (h3N (h3N h3Z
 (h3U 0x13302a01a3b1b3b3a19aa090892844bab1810a6f184314eca86421c39824d3ab2098170424934eac62409c2090e02a1124222281450608a80e003e08a) h3Z)
 (h3U 0x18dd4151921c949950d4d9048c84402a1d590c40aeb5029875642013a2cc1261d9508c42a6b01a876524031b6a50aa19d4c8052d99419875623401ba0492a1d59084c2df12292111210a824908c0c40e003e0e9) (h3N h3Z
 (h3U 0x98d55d9094990d5050c484c02619d48d043cdd028956734210f4448a40c50850c0544242448640a20e003e04b) h3Z)))
 (h3U 0x6032754786705346156573185461423120a8765432104b944261d950c8411750289675423104b114261d9504c8111c4289756423102df0c261d58c90410042489765314202a508aa5d9490c411d242a97652341041c892a5d948d040fa2228a7654321047260a29d950c8052d9819a756423101f44c229d590c480741228a756432011f848700c88610a40a20e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x43187655056257542874224311360a965741230d5f812a595d048c34ad089865724130d232222595c48d02ea48198567241309d71226159c850c29a4448956712340a3310625d94d084349148844c0548242450610980e003e109) h3Z)
 (h3U 0x1015d8d59d9509150d9890488c44c026959cd084282e02a965743120a094122559cd0482814229865743120a0308625d950c8428198491114180a90448508940e003e0a9) (h3N h3Z
 (h3U 0x2b02a02a1bb38923189a31910a854bab2118878250534aec48603e08a0e01a0524224244460610940e003e04a) h3Z))
 (h3U 0xc08268b0ecb0e844ac8266c86a44220134aec2846114f00d42b39a0902e8a0330aec48062d11824c2b392180be660530ace28460d0180cc3ab118a03e950530eac68402d5940cc33a9218833928912aec46280e40a144b3a9a10830228312cae486211409244b2b9a108392243212244224a08a0c80e003e188) (h3N (h3N h3Z
 (h3U 0x3182a02b1b92bb3139a2909188a04c3b29892074428530eac68241b949450490314211301508920c80e003e04a) h3Z)
 (h3U 0x1d494598114d94d5dd85104c8d048261d9504c83226029876541230c8741261d58d084319a289876543120bee88a25d94d0843169489876543210b624a225d590c842fa92491114210b01520910c10e003e0e9) (h3N h3Z
 (h3U 0xac8ea4264ea6a68c44682201806824828a10a1812884888c0c08e003e00c) h3Z))))
 (h3U 0x9d914c2191d8150e1cc9c49985454c49022559c8c500e4604895672314038f4122595c8c500d5288896572314023ea12615d9084c0d525098576241303049222559cc85008524489567421302fe8c26195cc85007ba24896572314037462225d588c5009c98489576421303745422559c904c0da948895763214026851248442850c04910e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x11d8150158dc549c94dc5858c88c50261d950c807585029867543120b4890a61d590c48302a228976534120c1e60a25d94d040b471818957634120ab448a255d8d040b20121c0322222430608a40a40e003e0e9) h3Z)
 (h3U 0xc04a0a80c8ae64c26e84e42c286462a130eca86403373014c3b2a19084dcc0330cea82460e1a214c33aa0901b8688350cae84260e19115432ba1081b8644330eca8642126cc14c3b2a1900c9b30330eca82640e6ca14c3b2a098139b28350eac86240e6c91543ab2188139b24341244430610a11280e003e188) (h3N h3Z
 (h3U 0xaec60a0c8e264c42c824848662a112eac68421caa10d4bb29920878548914eca48621e089260290914180a88460608a40e003e06a) h3Z))
 (h3U 0xc0a8a8f028d0e46c2aa84a6c6244620134cea84206faf014d33aa10983ebc0350cea86402afa815433aa19082bea0330eca86402fa9814c3b2a19083ea60350ace68420fa511542b39a100be944330eca68420ce0c14c3b29a100b3830330cea86420e3ca14c33aa1900b8f28321228428520920920e003e188) (h3N (h3N h3Z
 (h3U 0xe40a60ae2caa8ce862826c48264130eac48621cc912543b29a09073144330eca48621c749250190511214302510940c80e003e06a) h3Z)
 (h3U 0x195c40d1815115c85899d0c908544c261d950c84306e0498675432019ef086a1d950c8427ba22a0522228301520920920e003e069) (h3N h3Z
 (h3U 0x1515cd91498c919084c8d4440261d950c483d45049867534210f4e51300c888a108981290490890c08e003e04b) h3Z)))
 (h3U 0x158dd0e15981492144d5e21059c8504c8261d94d08054644898765431024a110661d58d08054642898756431024a1086a5d9508c41473048a7654320151ac06a1d948d0051fa44a9765324104f490aa5d94c50091ca41a87562340147e892a5d58c90413d222a97563140247288629d9490c053d9489a7652340145e51269d9450c09161418a756243014f64a269d588d005179249a7561430245848708502908a20c80e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x14d89c15918d9d4604dc90c485490261d590c40ad4421a876531420d9c91261d94408d362a41a875631420ce289261d94408d3352218a76513420d9c51225d94048d3629418a75613420ce249225d94048d335121c1144242442604a40c40e003e129) h3Z)
 (h3U 0x1d8150c0c9d208d51d144c48550c982695d88d006c9e02a957624301b2740a6159cc850276c228976543210a0ea0a61d9508c428398292110580a44450520920e003e0a9) (h3N h3Z
 (h3U 0x26605463754163351424351209876543210f25806814848910c1822824a08a0c08e003e02b) h3Z))
 (h3U 0x8cf0a62a4b0eca6e82c90a64624820152cae8240722301542b3a0901af7a1150ace842070a68254b2ba1180af9a0512eac28460fe24444bab118a03f590512aec48260f162444abb10a1846588912aec24680f06214c3b2a190844e31130eca86421120c14c33aa19083d729130cea86421044a24c33aa19083d828508580a844a08a0980e003e1c8) (h3N (h3N h3Z
 (h3U 0x282b29ba12ba32b9318921208984c33aa1098762a0930cea68403d7d2444bab1920875930912ace68421ba49460291114210b01520890a10e003e08a) h3Z)
 (h3U 0x1c14d598150dc94d598dc90488c450261d9508c433d5089856743120cf10a261d94d0482c7988a976542130ad4606a19d500c86b4941c0321228304520920910e003e0a9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLLLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x18c91ddc14d11958dc551448d18482a1d950c4834c602a876543120b0b41261d58d084294c249876543120b3308a61d94d08428d4219867534210d2251261d950c842a592491114180a844908c0c10e003e0e9) h3Z)
 (h3U 0x2031c12bab3c0a2399320a1a8990a900452b3891a0459c2114ace42680d27044d2bb118a0348c0912eac4826106a4444bab10a182e890912cae4628105a40c4abb2109845b8a112aec42860d422244ab3990a034d88330cea6842114d444c33a9a10848c50912cea8462118d1844b3a9218840e45108980a42320520920e003e1a8) (h3N h3Z
 (h3U 0xca0a80a4ceae64e82626846428c130eac86403da110cc33a91a0874d28930eca84621d2c9250192110a14302508940c40e003e06a) h3Z))
 (h3U 0x1339a8c32a2bb2193b18a99218920804d2bb02091b33c0934ace06428cd7014d2b3818922a7a2134ace08246b2a8444bab0a19030191130eac46820bfa424c3ab118a02a290530aec86420c6e2844abb091a030b88530cea24860cd9124c3b29a10831331108580a90490510910e003e168) (h3N (h3N h3Z
 (h3U 0xec0a60a8cea6ac6ca862442428130eca84621be98454bb2a18096f551150eac82065be141601a0924214250448604a10e003e06a) h3Z)
 (h3U 0x6547075605437552667233212131409876543210b8d80a619d508c428e421a856741320a54892a1d9504c82e1184a1124222301510940910e003e089) (h3N h3Z
 (h3U 0x100d95910991d89508c48c4542a1d58c050bcfa228975641230f3a48b0450492110a10b01508940c40e003e04b) h3Z)))
 (h3U 0x158a11c0e119c150d94d9d61d4584c4890261d950c84114604987654321044d80a61d950c8410ed02896753241035509261d95084c085422987654321031b086619d4d084115a48986754312045490a61d950c840b9228987654321025889261d950c48083a22897654312043e60a259d4d0840d3928896754321022a48a44450602a40a20e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0x5670156054356537267214231231409875631420d7909261d9508c4339308a876543210c82922a1d9508c43502449a76534120b7452261d950408f171419a75634120b9c4a261d590408ee6121c0340a44450520888c20e003e109) h3Z)
 (h3U 0x82a84ecc0a7042b04ef0ac264c2a86130eca8624136a214c3b2a18814da88330eac8624136a114c3ab218814da84352eca286413692154bb28a1814da48352eac286413691154bab0a1814da44334eca82641368a14d3b2a09814da28334eac82641368914d3ab209814da24382288484608a40c40e003e188) (h3N h3Z
 (h3U 0xe60aa0c22cce4848ca48a268246150eca86421e25214c3b2a188173a28330eac86205d1890e01a05212283045208a0c40e003e06a) h3Z))
 (h3U 0x2b23b841b302a2ba1232baa1190908984c3b2a1908447c1112cae86421106184c3b29a1083f449150cea42860c3d224c33a900a1baa48350eac64820ca5125432b92180aa944312eca826410cca844b3a98a103d528940642442604a40940e003e128) (h3N (h3N h3Z
 (h3U 0xcae6040a8ea82cc8e42846ca426114cea68421ceca0e01905121812884a0640920e003e02a) h3Z)
 (h3U 0x11d94159c5950d1d4510d84c8c884026995c4900f0ee028a75621430a95806a1d94d0842995019876524310a04c06a195cc508312a229875632410c4488629d9490c42f5941921112142884a0608920e003e0e9) (h3N h3Z
 (h3U 0x2ac8a66ac28a8466284420180648442850c0944244460610a08e003e00c) h3Z))))
 (h3U 0x1901d481d50d960dc58554dcdc98c4849026959c48c10b86029a567123402e1806a15d8500c8b5504a8576243011e540aa15d890c407950198675342102d108a619d4d0804b44219867534201230c0a619d4d08408c301a8765431202eaa0aa1d950c408baa818a675432102c0512299d50c840ae9428a675432012ba506a559cd084089122a95673420122448644450490890c80e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x18148151d58994a18c8dd90c4c8450261d950c843576019876502413c8711261d9408c5350c41a875620143c8688aa1d58804d350a219a76532401a4051229d948c107171429a75632401c5c49229d588c10690122a1120a18310508920c08e003e129) h3Z)
 (h3U 0xe8b0c204c8acea68cc88270e4662240114eca8642128f00d4bb28a011ccea0950eca486212a280c4b3aa11883ec84930cea86024c5210c4b3aa0901cce60530cea842612a180d4bb2920983ec44550eca68204c5110cd33a91a0840324914eca6428100c91453b2a18813af24320a28288488640a40e003e188) (h3N h3Z
 (h3U 0x101ab423b29239232b0a289899004d32ba189075fc0952cae68421d7e814c3ab10a1876e90912eac24681dba41421602a2121230320510940e003e08a) h3Z))
 (h3U 0x3b0192b1a2c02293a1b913238a1098a844b3aa0091bcac1112cea80246f270144b3aa0109bc8a1112cea80246f1e8244abb218902ac85112aec82640f1a124c3b2a11883a551130eca86420ed1414c3b2a19082c645130eca84620cd0c44c3b2a19083c530924220b01488540910e003e168) (h3N (h3N h3Z
 (h3U 0xca0a8c04aa4ec6ace6862462428150cae62085cb9114c3b2990a06f930530aec68241ca8a450492110a10b01510910980e003e06a) h3Z)
 (h3U 0x191518d5d1899585105c84c894c40261d950c842cad089876543210aaf40a615d8d048302c288a67541230be650aa19d500c86dd9419867543120a8e4a2299d5080c68a121c0321228304490888c80e003e0e9) (h3N h3Z
 (h3U 0x45650653746436132342121509867532401f4d40a44450842c0542248444640a20e003e02b) h3Z)))
 (h3U 0x18d15d58a0dd0151a05cd5e0558844c90229d950408d246088a7654012349181225d950408d42e02897654013250f42225d95040c943d0489675431203690a2259d504c80da424896753214037308a259d504c8110a888967543120442a12259d50c8412d2829867542310486922619d50c84121a4489675413202b68a2259d50c480ada2489675432102bc88a619d504c80e892898675431203a249240c50602640a10e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x158dd4151958495e1c589048c84d0261d58d084353428a876513420d8291261d940850f63a41a875613420bca89261d580850f572218a76524310da452229d948d043669448a75624310d2c4a229d588d04339124c2140642442604a20c80e003e129) h3Z)
 (h3U 0x1811c4915d9509158c5cd8d4c4884022959d0c482a16048a56743210a8380a2559d0c482bc4229865734120aef086619d50c842a5a4492112180a88460508920e003e0a9) (h3N h3Z
 (h3U 0xa02821ba933a412bb1ab11208984c3b2990a074e84512eca80625e34a0cd3b2990a078324534eca80247dd890e01a1121228304510908c80e003e08a) h3Z))
 (h3U 0x302a01280b29bab43c1342b9118a09a0543b29a090481c0330cea462811ae214c33a9900a37e88350cae086251fd10cc3b29a09040731150eca68240f0cc0cc3b28a1183fc29150cea42680b88a15433a881922c928330cae2648108c914c3ab010a1aa824344242428608a09280e003e168) (h3N (h3N h3Z
 (h3U 0x40c68e0caaecc4a46e2a8624628114eca64083cf7024533aa091875aa1112cea68241ca61444bb298a106e484930eca84621c8512490882c0541248308540910e003e0aa) h3Z)
 (h3U 0x1551d8d59d10d989cd5c8c9048440261d9508c433a6019867542310cdc912619d50840ed02419865742103a3088625d9508c431d9848976542103ae06062595d04c0b26121a1124221424604a20a80e003e0e9) h3Z))))
 (h3U 0x381232b20cc29c29a3929329a1bb241890804d2b3899020bec0534ace264802fb00d4b2b891820bea0552cae246802fa80cc3b2a190808884530eca8640222210c4bb28821909d61130cea28064275824c3b29218089060530eca4862024180cc3b29a1080d551130eca864202d1414c3b2a19008b450350cea6842016114543b2992080c644930eca8462014d114c3b2a118085344312cea64820354a244b3aa11880b428512cea846022d0a0c533a9a1080c625114eca648201609244b3aa190805324512cea8640214c90c84890940c80e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x18d91d4d59d45105c9cc9891444c80261d950c40b53c819876543120d3c90a61d58d048352a228976543210d4a51225d58d08434f124c0940a24430602a20c80e003e0a9) h3Z)
 (h3U 0x329b1aba2a3b1318a3c138a8a1109804c3b2a19084c7c0530eac684210b6144c3b2a18902f684550eca842612b5214c3b2a1081cc648350eac84260da5114c3ab21081c0744312eca68421314a444bb2a11884b928512eca68420fe49444bb2a11883c824540642450608a20c80e003e168) (h3N h3Z
 (h3U 0x33b02982a3b29b39a8a1a90910a044bb298a0176f84952eca86403dd980d433aa0109f7348334eca82407c5890e02a1120628290450608a20e003e08a) h3Z))
 (h3U 0x8c0ea40c62eea86c2a6d04ea62a4428114eac64082ae3024d32b99200adfc0514eac42680a4b00d43b29a09033fa0330eca86240cf21144bb29a00930484330eca86240cfd80d43b29a09033c44552eca86024c1110c53b29a010b77283242242884a0608920e003e148) (h3N (h3N h3Z
 (h3U 0xe0a08e6c6884cce468a424262a130cea82641c5220d42bb1a09071345134eca68421bb494602a0922218301508940a10e003e06a) h3Z)
 (h3U 0x1d805195814d49c95d9cd504c88c50261d9508c42f36029867542130ae6942619d4490c2962449865742310a388c261d588c502eaa228976512430bc66122595d04c82ef930a1124220c24602a20a10e003e0e9) (h3N h3Z
 (h3U 0x19491d9595cd855490cd04840261d94d0483cd9429865742031f3848a824828830c180a844a08a0c40e003e04b) h3Z)))
 (h3U 0x1d4d90d5209d9951d145c9185cc844c802299d50048c9de088a67541023277812299d50408ce9e028a576401324eb422295d9040c93ad0489576431203a90a2255d904c80ea42489576421304d108a259d504c80942888967543120250a12259d50c840d828298675423103f2922619d50c840fca44896754132028e8a2259d50c480a3a2489675432102d488a619d504c813a18898675431204e861240c50602508980e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x6054573015725357732862314126409876542310abf092a1d94d0482d2a28a876543120cd0886619d4c9043641448a76534210ba64a2a5d9508c4344924a0320a24302508940c80e003e0c9) h3Z)
 (h3U 0x6035050475363424676234212131509876542310a5f422619d4d0842974489867543120a5b106a15d8c508295a248a56734210a004a2695d8c904282124c0521218301510940a10e003e0c9) (h3N h3Z
 (h3U 0x2b221b3aaa10b38b1091aa118804c3b2a190878a60530eac68241ddd114c33a918a078528530cea86043d68a0cc3ab118a06d824530eac68241c1c90e01a0920a28428520910c40e003e0ca) h3Z))
 (h3U 0x31b92b2a039a2bb139a420b20899128543b2a1180c67c0550eca84602bce814c32ba109834084530cae86420f9a10cc33aa190846448530eca86420f94c444bb2a19083b130512cea864210509444b3aa19082c3245242243015088c0a20e003e128) (h3N (h3N h3Z
 (h3U 0x322b829ab893aaa1b2189210b1805433a9218874fa0330eca84603d3d814848a108944244442640a40e003e04a) h3Z)
 (h3U 0x18150c1d48959c99cdcd18c8451054269d94d040b25e02a967543120c9740661d950c08716b049867543120c4688a25d94d040b11921921122122814a0620a10e003e0a9) h3Z)))
 (h3U 0x1c14d919214cd15e091958dce098844840229d9450c80f4601a9675412033cb40aa1d95084c0c450198576412303cd08a615d9008c4ccc218967510423296c2225d949004cb13049867523410206c06a1d58d0840a6228a8576324102d0892a1d950c84082221a9765413203ce612a5d9500c84cd981896753412029a522a59d4c8500b4942986754312020a50644444504940980e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x564576498325364155161321423009865734201d6b80a615d90c40b5a5049865734201c2f40a61d950c843189849875634210c6660a619d50c8428d1429865743210ab64926195d0c8429412291114210b01520911140e003e109) h3Z)
 (h3U 0x22b0c392b829b41a3392a329891a1085432ba10984e3c0950cae642810b6845432b99020c2ea0930cae48260dd6444c32b909a037490912cae2468115a40cc2b3918a043889130ace426810de2244ab3891a049788330eca86421240c44c3b2a190848d30930cea86421278a44c33aa190849f28908980a824a08a0980e003e1a8) (h3N h3Z
 (h3U 0x102ab239b2b8b389a0a1a91a0904c3b2a1908787a0912eca68403cf4a0c4bab1a10878224912eca86403dc490e0190514214302510910c80e003e08a) h3Z))
 (h3U 0x381ab029a3b2a38920b1a1938a1109a84c3ab2190840cc0530cae8426102a11543ab2189036950550eac86402fd940cc3b2a091829648530eca82406b8920c4bb2a19083e829112eca82460f7ca144b2ba18902d4245406424506088a0c80e003e128) (h3N (h3N h3Z
 (h3U 0xaa6ca50eacc86c8e6684284220130eca86421d07044c3ab2190872e45130cea64281cf4a150492110611301508940c40e003e06a) h3Z)
 (h3U 0x504273866615516453754142133200a965702413c27822a595c0d04a7d510a965713402b0340a25d590c482e7c909875624130be5222255d908c429dc509857624130a89122255d848d02f44429876543210b8e542619d50c48309142842c0541244460610940e003e149) (h3N h3Z
 (h3U 0x605305474652425235161421308975634012f2ac12a1d58d0807d02248a67524310f4e51301501909122182814a0620910e003e06b) h3Z)))
 (h3U 0x32823883a9233a092bab1b1a9918892044ab3a0190ad6c1112ace80642b570144ab3a0190ad4a1112ace80642b4e8244ab3a18902d285130eca84620a89444c3b2a19082b450530eca84620b19244c3b2a19082d148530eca84620a90c44c3b2a19082b730924220b01448540910e003e168) (h3N (h3N (h3N h3Z
 (h3U 0xc0a80a6a2ca4a2e48c6424288c6130cea68241b6a20d4bb29a0906db44534eac84261b60915049050c180a88488640a40e003e06a) h3Z)
 (h3U 0x603505402461471764675124321530a876543210b40a06259d50c482c79489a67542130af850a619d4d048299928a03222223044a0888c80e003e089) (h3N h3Z
 (h3U 0x570740517463641162332142508967524301f2c5128148888309180a824a0640940e003e02b) h3Z))
 (h3U 0x3ab1241b292328b3938a9aa089a190054ab389218439c2134aec2468124f0454ab381218c27a2112cae62480a7a484c3ab0a11841f91112cae64280e4e40cc2bb1892031a8a112ace64280ed220cc33a9920848d46130cea46821241144c33a9a10848c32108980a84484520920e003e168) (h3N (h3N h3Z
 (h3U 0x321aa102a0930ab9b2908b199204c3ab2118871744912eca48621c5ca24848910c180a88484640910e003e04a) h3Z)
 (h3U 0x6035054056165152672634212313409876534210d0f80a6159cd0842f04229856734201c81086a1d950c482fe2829867534210d0c50aa559cd048282922a09222283014888a0c80e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLLL : E19B.Tree :=
  h3N h3TLLLLL (h3U 0x8c6e2b0ec86aeb06ca468c48a8e2644220112aec620842070444abb180a1081c0912ace642802028844ab39812087fa1112ace640821fe824c3ab118a005d91130eac426801764244b2b8992007890312aec6428015e2844abb118a004289112aec4268010a2244ab38992004d88330cea684201f9244c33a9920807e48912cea648201f51444b3a9a10807d44912eca684201f0c444bb29920807c30930eca486201ec984c3b29920807a25130eca684201e892422602a40a10e003e2a6) h3TLLLLR

set_option maxRecDepth 100000 in
private def h3TLLLRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6043054651761274546722513214309875641320d2d80661d94c90434a4449876542301b3b106a1d59004caab2219876542310afa51269d950c04ab69419875642310cec49269d590c04a8f921a1120a18302508920c80e003e109) h3Z)
 (h3U 0x608f04a28cec8a4e6a6a4c48c42a260152cae64280fdf0454b2b990a0458c0952cae64281022884c32b990a033f92130cae46280c32444c32b909a045190930cae64280c2e40cc2b3990a03fe8a130ace46280d4e244c2b3990a031b88330cea6842127d2444bb2a190840e32108980a82460510940e003e188) (h3N h3Z
 (h3U 0x3382a021b23b11938b29219188a84c3b29892071044530cea84261d0ca144bb29a10876725130eca82461bc09150490510618301508920c80e003e08a) h3Z))
 (h3U 0x32a39b2a382a1b129abb91b091188a04c3b2a189032ac0530eca86240ca6824c32ba109832884530cae86420c9e10cc33a9a10832649130eca86420c5cc24c3b2a190829f25122228301520890a10e003e0e8) (h3N (h3N h3Z
 (h3U 0x3382a18289b1abb32989219128a04533a8a1816f0c0512ace62481b5611490882c0524224304510940e003e04a) h3Z)
 (h3U 0x6045735736542734532761224131008976541320b7580a25d590c842dc42198765342109fe8a225d950c842de14891114180a90488610910e003e089) (h3N h3Z
 (h3U 0x24667556546534541323121009876543021f3cc12a1d94c9043cc2448a75623401f3049300d0290914214288444640a08e003e06b) h3Z)))
 (h3U 0x1d1a0d415908560d9d50de19d08c48c4802295d904c0905e028a57641320417806a1d590c804d4502a87564321035140661d58d0480d94229875634102365086259d5040c8b23049876542301262c0a61d9508c4098b01a87652341040a912a1d950c840e6242a87654320139890629d94c9040b0144987654312029a50a61d950c408a6941a9756243102c049261d590c4808d9229875643102236486424505208a0c40e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x6053045267641785248164351212309876523410d7691261d590c8435d2309875623410d6689225d950c843531909876524103b5060625d948d043561448967523104d5650661d5908c434b9309875632410ce849261d58c9006f3121c0342242450844c09440e003e149) h3Z)
 (h3U 0x3b21029022c1b3b0b22c2b891a88a1184c3b2a11884e5a1130eca8642135a814c33a9a10847485130cea862411b2115433aa118848244530eca68421314c44c3b2a09904b930530eca846032e0c0d433aa18904cc28550cea86403348a0cc3b2a19083e825130eca86420f7c914c3b2a1900bde24380642450608a41240e003e1a8) (h3N h3Z
 (h3U 0xe208c0a884686ec428a6c44262a130ace86403dfa10cc33aa190878828534aec68421bb491602a09242243014888c0c40e003e06a) h3Z))
 (h3U 0xe6c4ae8ac0a862d0684e2c8822644a130eca684210f7024c3b29a100c3cc0530eac684030ee814c3ab2190842484930eac86240ab6114c3ab2190839884330eca864210e1224c3b2a189043448530eca86420ff8a14c3b2a19082d0245242243015108c0c20e003e148) (h3N (h3N h3Z
 (h3U 0x821a3b293a3b3b092a119188a84c3b2a1908748a0330eac86025c4510c4bb2a1900f4428312eac68403c9490e0490512218302510940c20e003e08a) h3Z)
 (h3U 0x1cc15816090d5c84d99cc505484c90261d950c8430e5049865743210c348a261d94c9042fe9849876541302bc6606619d50c842d214898675413029f4506619d50c843011289857642310bf649261d590c806ef921c0322221430604a41220e003e129) (h3N h3Z
 (h3U 0x11995d09914cdd894d0848c440261d94d040bd29419875634201f5248700d0490514214302510910c80e003e04b) h3Z))))
 (h3U 0x159c4d00a19c1e0d5895d4da195108c48422595d0c0849fe04896574302127d80a2595d0c0849ed04987563412023ca2261d590c84084a84896573412022ca0a615d90c4808f25098576342102129122559d0c4808b24289567431201ec8c22595cd04807b22898657432101ce89225d58d04809c1888975643210266612255d90c4809c150895763421026651248448842c04910e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1594dd8115d51c9159d090c84844c26195d0c84356430a867521430b8c912619d48050f27241a875632410bc2892a195c90c06922218976541320d44542259d4c508322944c1140642442604a40940e003e0e9) h3Z)
 (h3U 0xa0eca26a8ec4e8cac8f04a28624426130eca8642125a10cc3b2a18904bb60912cea684212ed814c3b2a19084a560330cea42861349225433a982094b448350cea26840b4d12543b2891a039944530cea86240b2910c4bb2891a04d230514eca062852d0c0c533a90a1839924914eca62480b4c9144bb29a1082ca24382288484884a40a40e003e1c8) (h3N h3Z
 (h3U 0x31a1a302a13b11ab3a8910a98a044bb29a108771c0530eac86241dc6824818910c180a90488620910e003e04a) h3Z))
 (h3U 0x2b021bb3a3821aa9b413ab12909098a0543ab20190ba2c1150eac80642e8701543ab20190b29a1150eac80462e82824c32ba190839f85130cae62840e7a1244bb2a091839649112eca86420e75214c3b2a118839431112eca84260c04a444bb2a189038c28924220b015088c0910e003e168) (h3N (h3N h3Z
 (h3U 0xc0460c0a8c24a2c8ca2a8684426130ace68241cae824d3ab11a0872830914eca86421c20c0e0192110981288448540940e003e06a) h3Z)
 (h3U 0x6053052635476372161471421432509876532401bfb80a61d94c9006fe5029875643210bf28a261d590c842fba228967543210b20522259d50c842771429876543210be04a261d950c842e592291110618301520910c20e003e109) (h3N h3Z
 (h3U 0x4056375325276154263231140a876540132f3e88a619d5084c3d29429876532140f3a48b0450490510618301508940c40e003e06b) h3Z)))
 (h3U 0x507660540736428731556317256321124098765430214c741261d950c80531d0298675423104e7112619d5084c139c4298756423104eca1261d59084c13b282a8567423104ea892a159d084c13aa22897564231040461225d59084c1011828975642103402606259d508c40be94489675421302fa50a259d50840cbe14189657423103e24922595d084c0f8922896574210350248700c88860c21280e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x15951c10d89905d619c48c508854c261d590c84353c289876543201da490661d950c8074b2218976543210da252225d950c843669428976543210d1e4a225d950c84339122c0540642450608a20c80e003e0e9) h3Z)
 (h3U 0x6054053652736537576233214211409876541320ae180a61d95048c2b7d049875643120a9a88a61d950c842b59488976543210ad051261d950c8429d12492110614301508940c10e003e0c9) (h3N h3Z
 (h3U 0x308282a332b11c3989211a9908a04c3b281a0976384950eca60285d8d1154b3a81a0978d28912cea60285e34a14d3b299200f4024914eca46083d0091601a1120a28310508920c08e003e0ca) h3Z))
 (h3U 0xcac0a8a090e64e2c4ae8c2ae6824246130cea864211b5244c33a9920847548930eac864211d51444bab1920842e30930eac84620be4c144b3a9a10843129112cea64821180a24c3b2a118833128530eac86421184944c3ab2190836524580a44450848c05480e003e148) (h3N (h3N h3Z
 (h3U 0xa04906cecac8aa6ca8282466240134cae62841c47044d32b9920870aa0530eac28461bfe444c2bb120986f689112aec24681d5621421602a0922230308540940e003e0aa) h3Z)
 (h3U 0x1908150d95d8e0dda1d50d4490448261d950c84338d049876543210ce140661d5900c8696c21a876542031bce90669d94c50832f144a976541203c90506a5d590480eb6121c0522228308520890c10e003e0e9) h3Z))))
 (h3U 0x2b92332a193c21bb42993c0a3132889890044b2b810a18d1c2112cae402863470444b2b908218d1c0912cae042863428844b2b900a18d0a1112cae42086342824c3b2a190805e8a130eca6842017a244c3b29920805e88912cae264802714844b2b9892009c51112cae642802714244bab0992004d4a112eac624801352444bab190a004d48912eac264802f11844bab189200bc45112eac642802f1124c32b899200cf32130cae6248033cc44c32b990a00cf30930eac26480190a84c3ab1892006429130eac64280190a2482842c04910e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x635563456752445672634212311009876543210d4b41261d94c9043524849876534201cdf206a19d50c8432c942a876542301d3e49269d58d084315922c0512218301520910c40e003e0c9) h3Z)
 (h3U 0xc8e2aaece0a86acca850ce66428642130eca468212b6814c3b2918a02c084530eca68420ae610cc3b2a190843746130eca68421191144c3b2a19084a82a130cea682412f4a14c3b2a19083b126130eca684210d89444bb2a189031524524224301504910c20e003e148) (h3N h3Z
 (h3U 0x3381aa02a2c2a3b32a10989210984d3ab10218f56c1114eac40863b9a8444b2ba190870385130eca84621d5524490882c0541224308508980e003e08a) h3Z))
 (h3U 0xc8ae6a26e0a870acec8e24a2448c26150cea86240dc3015433aa10982d6a0930eac84620d7a124c3ab2109834184530cae86420c4a10cc3b2a190835331130eca86420cf49444b3aa19082dc249242243015088c0a10e003e108) (h3N (h3N h3Z
 (h3U 0x3282a2029339a3b189091a1893284c32ba188171044330cea46821bb0a250190512218302508940940e003e04a) h3Z)
 (h3U 0x1d151598150d1c8918d9cc4884c542615d90c842efe029857643210bbd4126159d0c842ed2289876543120a02622619d50c842e594490312218301508940910e003e0a9) (h3N h3Z
 (h3U 0x18c1c151c4918d91504898cc543014848910c180a884a0608920e003e00b) h3Z)))
 (h3U 0x705216548636054725674282671342113098765432104cd81261d950c8052e60298765432104b980661d9450c8112442987651430244910661d588d04100c2489765134202ab08a25d944d008aac21a87654132044890aa1d9504c0912241a875632410402892a5d94c5080aaa22a9765314022aa88629d950c841371828a765432014dc60629d590c480a21228a7564310228848684490620a20a20e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x457365064561426871921232413509876543210d8b80661d950048ec04309876530124c0f086a1d944900e96224a876512304b3a88629d944900f61144a876543201d144c229d948d042e4924a0521224308504940c08e003e109) h3Z)
 (h3U 0x570130245665454671644321251309875634102a370a261d950c482923049867534210a46c0aa1d9484d02912828967520413a40512695d850c828a1288a65723410a124922959cc490287122c2140642442490884c80e003e109) (h3N h3Z
 (h3U 0x2133ab3a0a9bb0a9ba29a10899004c3b29a08178a48330eac86205e1d10c4bb29a09078728512eac86241e2891602a0321224430608a20c80e003e08a) h3Z))
 (h3U 0xc4a8e8cae0a8682cce6e2c8622464a130cea86421173014c33a9a1083efa0930cea86420b06814c3ab192083ea84930eac86240ca2114c32ba19083bd84330cea8624116d2144bb29a09045130530eca86420ac49244b3a9a09029f245222283015088c0a40e003e148) (h3N (h3N h3Z
 (h3U 0x2b3922bb2339b0a193a1a90899004c3b29920874848930eca84207d0920cc3ab21081f1444312eca64821d38a2608a0320a28424604a40c40e003e08a) h3Z)
 (h3U 0x1d18d918150dc94c9959cc48854502615d90c843266029857643210c6b4126195d0c84319a289876543210c8e62261d950c8429818490312218301520910910e003e0a9) (h3N h3Z
 (h3U 0xca0a8ac6c64a864262ac428180644450844c0948248448610a08e003e00c) h3Z))))
 (h3U 0x1411981500de1059cd49949d58c4c48850261d950c840ee51098765432013b740a615d8d0480ec44298756243103a4a2261d58d0480e828298657423103ac88a61d950c840b399098756342102da62261d95084c0aa18298765421032aa606619d4d0840bd94889675321401f650a259d50840c7e141985674321034a4c22595cc8500c7922896573210432448700c84850c11280e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x5d519814d1d099d4985cc950484c2a195d0c843412229876524301be261229d950c8072a1819875643201a72492695d8d0806b1921c0340a44430520910a40e003e0a9) h3Z)
 (h3U 0x60ead048c2e8ca86d0462ea424a8260134cae86025307024d32ba18814c1c0552cae680253068254b2b9a0814c1a0512eac648213664244bab190a04d990512aec64820b7e2244abb190a02df88530eca68420f5d224c3b29a0903d748512eca86420f5ca244bb2a18903d728508580a88460640940e003e188) (h3N h3Z
 (h3U 0x3883302a193ab092bb21a91098a04c3b2a190877ea0930eca86421c78c24c3b2a18816e830330cea68403bf8a0e0190512218302520910940e003e08a) h3Z))
 (h3U 0xc0a80cae40e6a4c88c2e8e46462862a130eca86402ff6814c33aa109834888530eac86420fe544543b2a09183f750550cae84260fed114533aa19083ef29114cea82460b84a14533aa09812e228312cae84260fd09144b2ba1081bf324380642428608940c80e003e148) (h3N (h3N h3Z
 (h3U 0xac6a8e0acae4cc4e8428642826130eca86421ceb024c3ab2118871d84950cea68421cdd20d0190514181290450620a20e003e06a) h3Z)
 (h3U 0x180d415015885955885d18508c850c2619d4d048307c48a876543210bf088629d95084c3031829875643120a664a261d59084c2c6922a0321218304510908a80e003e0a9) (h3N h3Z
 (h3U 0x19004151c4d18c914c84d188542619d50c087d02428965742031f2848b024828830a180a88460610a80e003e04b) h3Z)))
 (h3U 0xe2c8ec4ac0a68ecea706c8484a2642112eca42860a73014c3b2909a029ca0930eca68420a65244c3b2a189029548530eac86420a65184c3ab1a09029544512eca68240a64a444bb2a190829528912eac86240a649844bab1a10829524920628428602a10c10e003e148) (h3N (h3N (h3N h3Z
 (h3U 0x2a3398b3a2a1929309091a289804c3ab218906d484312eca68421b4ca44888a0c0548244444608920e003e04a) h3Z)
 (h3U 0x620654437613155367524354121200a876543210b2ea0a619d508c06c91448a67534201b1e5066995d0c806c6921c0340a44450490890c80e003e089) (h3N h3Z
 (h3U 0x60534362636556441252311400a876543210f2940a44441860c0542248444640a20e003e02b) h3Z))
 (h3U 0xae90c6090e4a6c88a6acc46e2462420114cea28406ed3014d3b29209831ac0352eac6824105680cc3ab210983b084512eca86402c6610c4b3aa0811c8a60912eca846210d980d433aa118840348952cea48260f012154bb29a00932248314eca4862122492453b29a010c3024321228288460608a40e003e188) (h3N (h3N h3Z
 (h3U 0xac684eac686ca6ce886a424220130eca86403d05814c3b2a190870f60350eac60285c45114c3b2a0811f5a28312eca60285c8891608a0924221421508940c40e003e0aa) h3Z)
 (h3U 0x5617063605472556172543422141309876534210d0780a619d50c842a9c229876543201aa5086a19d50c482cda229876543210be660a299d4d048340142a0922228301520910940e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLLRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x762647605436571537121351322409876543201d3780a61d950c807475049876543201c1f40a61d590c48332a229867534210b2051261d950c842b21428975634210bd249225d58d0482d892292110614301508940c40e003e109) h3Z)
 (h3U 0xc068250e8eaca90e4ca62e86a642240134cae46803267084d32b99200c78c0552ace648032668454ab391a00c78a0530eac84260f924844bab120983b491130eac46280eca414c2bb210983b48a112aec48260f922444abb190a03b288530eca86421045484c3b29a10836f50512cea68421044a444b3aa190836f28508580a44450610980e003e1c8) (h3N h3Z
 (h3U 0x22a1ac33a930b130a09a910a1804c3b2a190873230930cea86421da8a250190514214302520921120e003e04a) h3Z))
 (h3U 0x283b09b13a432a0ab9aa329a2118908044b3aa0189296c1112cea80624b8b0244b3aa01892bbc0512cea80624d3e8444b2ba189032085112cae62840d3a124c3b2a190830b51130eca86420d094144bb2a09182a245112eca86240ad11244bb2a109834d29124220b014a0610910e003e168) (h3N (h3N h3Z
 (h3U 0xca0a820ca8cee688c686246424a130eac62841bbcc24c3ab190a06f030530cae62481c109150892110a10b01510890a80e003e06a) h3Z)
 (h3U 0x18dd158d415099d0dc99048904c54225d9504c82e76028976532140a6f08a61d590c842e5c219876543210b9a92225d950c8428192891114180a90448610a10e003e0a9) (h3N h3Z
 (h3U 0x19508150599544884c54d8c90244450848c0542248444640a10e003e00b) h3Z)))
 (h3U 0x6027350548647352763472683174112350986754320149380a61d9508c0524504986754230146b40a61d94c9040dd424987654213026908a61d950c840ea42198675432103708a2619d50c48099222987654321048862261d950c841151829867543210452512619d50c8410d942986754321033c4a261d950c8408c924987654321020048a48448602a11280e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x10189d5c18d55d91890c9cc4850c54229d94c0906f26088a76530142cdd81229d94c050b5e5088975643120a2d0a225d58c5082fcc249876543210ba892261d950c8432d2449876543210c508a261d950c84313a2492110580a82308508980e003e129) h3Z)
 (h3U 0x1815c855d1950d485d98d10cc4884026959cd08427ae02a9657431209eb4126195d0c8427a42198675341209e090a25d950c8427818491114180a90448520910e003e0a9) (h3N h3Z
 (h3U 0xce8c0a6ae44ac6ea2a82644628130cea68421e29244c32b9a10873045112eca82605d1cc0c4bab2190871325112cae84603c2c90e01a0922221430604a10a80e003e0aa) h3Z))
 (h3U 0xa8cc0a86ac8ed0af0644ce66424228130eca8642112e884c3b2a1908447a0312cae8642110e1844b2ba188143f84330cea62840f79224c33a9810a3a848350eac64820e85125432b8a1812a744312eac0628513cc0c4bb2a09904232a112cea62840e80a244b3a9810a2a828382242442604a40940e003e188) (h3N (h3N h3Z
 (h3U 0xa8ccae824c6a8e6c468424a260130eca84621d30a244bb2a1900f3b28312eac86403d2890e0190512212302510940c80e003e06a) h3Z)
 (h3U 0x562745363766427453751342112008a57643012c7180a615d90c8431bd088a57643021c6d4126159cc9042b24248956732140af308a61d950c84314a829876543210bd062261d950c8430f18492110580a44450508980e003e109) (h3N h3Z
 (h3U 0x80a6aac2c6aa8c646244281812814888a108580a90484610940e003e00c) h3Z))))
 (h3U 0x4607526385770543615532881673112240987654312035981261d950c840d6602987654312035741261d950c840d5d02987564321035509261d590c480d5422987564321035308661d950c840cf244987654312033c90a61d950c8407aa2498765431201ea88a25d94d0840d4184897653412035060a259d4d0840d3944896753412034e50a44450602a40940e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1018c1419ca14591885d14494d084c2a19d4d08074f5029876543120cc708aa19d50c84357a429a76534120cbe60a69d94d040b2f18189675431209d848a2595cd0806a3121c03212283045208a0a40e003e0e9) h3Z)
 (h3U 0x2ca68aecc0a8e86c4f0ec64648422a112cea864033430144b3aa19084d0c0330eca86240f3e114c3b2a18813cf84330cea86241319214c33aa18814c648330cea86420b89114c33aa1900ae244314eca82461348c1453b2a0901cd230312cea86420f509144b3aa1900bd424342248444608a20a80e003e188) (h3N h3Z
 (h3U 0x3b02a193aa23baa892090aa191b04c3b2a190872084330eca86421e04944888a0c0541244460610a10e003e04a) h3Z))
 (h3U 0x1004ce86aa4c2cee8aca848c62862640134aec24860f57044d2bb09a103a2a2130eac28460ac2444c32b990a02b290312aec82460ec6284c2b3990a03a488330cea46820f59144c3b2a19083be30508980a90488520920e003e108) (h3N (h3N h3Z
 (h3U 0x282831ab120b1a0b90a191218a84c2bb1a09073085114cea80463c38a0cc32b9a10872b25112cea86403c0890e01a0521228304490888c80e003e08a) h3Z)
 (h3U 0xc18a115d1d9454c590d9444950c802699d5084c302e049a67542130aa342225d5884d02a5c849865712340b65206255d8904c2c644889576213409d71126159c48d0284441844c0544250320508920e003e0e9) (h3N h3Z
 (h3U 0x61060574613743532544153120a975634120f328870250190514181290490620920e003e02b) h3Z)))
 (h3U 0x219008dd4d951c1146099dd04d904488d422959c08d05236109a567132404f78126959c0c90538d108a567132405194222595cc4900c349089657132403512222595c48d00c3c8498657321403f32062559cc49011545089567132404891222559c490c115c449856732140487106259d48d04103a909876523410416a12259d48d0412025089675234104e0912259d48d040f099089675243104de62211301450508920e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x81d45a124d95095188d1904d4c4802695d8d04835ae04a975643210d6b40a255d9084c3424848957642130b8f20661d5890c43424429875624310b8f10661d94d0483494248967543210d2508a61d950c84328421602a0924230320510940e003e129) h3Z)
 (h3U 0xd8591515da1488d9cd051488c440261d950c806c3e049876543201b0d80a61d950c806c2d029876543210ab689261d950c482942229867534120af250a61d950c482bb92290312218301510940c20e003e0e9) (h3N h3Z
 (h3U 0x630450257562645514232141308965724301f1e492814818890a180a82460640a40e003e02b) h3Z))
 (h3U 0xc0a60a80a2e4c8aeec84e8ca8246426130eca8642121b00cc33a89a1048388930eca068431fe20d432b9892048344550eac604831fd10cc3b2a190844f30350cea24860aeca2543b2891a03cc28550cea02468aa4a0cc3ab10a183cc24930cae42680aec914c32b881922a924342241430620a11240e003e188) (h3N (h3N h3Z
 (h3U 0x33a2aa41b9aa131329099218880543ab21180f5da0530cea68421d3ca44c3b2a190870328530cae68421cd0944888a108580a90488888c20e003e08a) h3Z)
 (h3U 0x9961d0d51d8d15cc989c4c8505402a595cd040aeee02a965734102c85412a595cd040abad028975621430cb521261d588c50324c828957632140a0f10a61d94d048327942842c0548244450620980e003e0e9) h3Z))))
 (h3U 0xe0ac84ac930468e6c30a8e46a6430c62240134ace2640835f014d2b3899200d7c0352ace2048635a8454ab3909820a9a0552ace426802a680cc3ab219080c885130eac862401b6114c3ab2188106d84312cea820642f1824c3b2a118089660530eca8462025980d43b2992080d548950eca842602d121543b2a10818b448350eac6482021d12543ab2109808444550eac8420621110c4bb2a19080d529114eca846202a0a244bb2a099009b28512eca8260426ca0c4bb2a190808725114eac648203309244bb2a099007524512eca826041d490c848a0a20c80e003e326) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x760543605742766352617211523340a876532410cdb40a61d59084c2acc229876543210a9b086619d50c4832b9429876534210d324a261d950c4827f12292112180a824888c0c20e003e0c9) h3Z)
 (h3U 0x2b2ba283b1a313a38a920c318a110984c3ab2190847d86130eca4280732920cc3b29a100c7b45150eac4820720510cc3b29a1084c731130eca6428130cc144b3aa1900cc92a130eca842612e8a144bab21900bfd26130eca684212709444bab190a03d124580a80c84890c11480e003e168) (h3N h3Z
 (h3U 0x8c4a6c0ae86aee8646a284224c114eca86025df3014c3b2a099073788930eca82461d0e21543b2a0118f5c44514eac82641dbc925089030c180a84490608a80e003e0aa) h3Z))
 (h3U 0xc86f0a70af284c2aa842e6c4228640150cea86420e13015433aa1908383a0950cea86402e0a814c3b2a189038184530eca86420e0210cc3b29a10837530930eca68420c98c14c33aa190837528930cea86420c98a14c3b2a190829824524224301510941120e003e148) (h3N (h3N h3Z
 (h3U 0x30aab182a33ab1bb21218a119084c3ab1a1086ea44912cea86421c70a24848910c180a824a0620910e003e04a) h3Z)
 (h3U 0x194d1d950048a119519c448c4950c2619d5008c67ae089867540231b1b422615d8c050af55049856743120b710a22595d04c82f4c249876543210b7ea2261d95048c2f414892110580a44444608980e003e0e9) (h3N h3Z
 (h3U 0x9518158d598dc914c4c84490261d950c843d26049876532401f42892814818910c180a88484610a80e003e04b) h3Z)))
 (h3U 0x256760540547836651472882617341123098765432104c344261d950c8051bd02987564321038b0c261d588c5009ec2298765421304f090a61d94d08413b22898765241303a088a61d94d08413d988897653214045860a25d950840d2d98189675432104a654261d95084c111942987654210344450625d590c840b313098765342104004a225d58c8500a912289756321042a648700c84890c11480e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x562156605457375876433412341209876543210d9d80a61d95084c366e019876541230d2908a61d95008c6b9c21a876542130d1c88aa1d95080c6b7a21a876542301d9650669d9504c0add921a0922228308520910c10e003e109) h3Z)
 (h3U 0x4053717062551654277642631412308a67540312aa782229d9500c4aa96028a76540312aa34222595d0c842a84289876542310a22a2261d950c842a1a829876542310a7692261d950c842a024292110580a24308540910e003e109) (h3N h3Z
 (h3U 0x84870caeaecca2ac8a64228640130eca48603c48c0cc2bb21900f1228330cae64803c4890e0190912218302510941120e003e06a) h3Z))
 (h3U 0xac0ca8e68c2b062a4ea8e6c46482420130eca846211b984543b2a1900c6d49150eca864211b1214c3b29920845d30930eca864030e8c0cc33a9a1082e729150cea64803074a24c3b2a18812ce28330eac8642119c944c32ba0981370243806814888a0a41120e003e148) (h3N (h3N h3Z
 (h3U 0xca48c6b0e28c24c686822a4460150cea84621d2680cc3b292180efc60534eca48603d4490c8489108948241448620a80e003e06a) h3Z)
 (h3U 0x1814815151d8d1d995cdd4c5084c48261d5908c0731e029875642301cc540a6159cd084318a289856743210a9a88a25d590c8432c18898765432109fa60a619d50c842a294290312218301520910920e003e0e9) h3Z)))
 (h3U 0x75481606352728634381465752323411008a765143023fd80a29d9450c80ff601a8765140322bd412a1d9490c048cd02a87652431023340661d9490c40afc24986574321023508a6195d0c8048d421987653420133cc0a61d94d0840cf301a86574312033e88aa195d0c408cfa2198765243102c061229d950c8408d9828a76543201236606299d50c480d01428a6754310234050648448510910980e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x181441514d9d1c85d1d09508c8c458261d950c8435ce029875642130b4b08a61d59084c2c0421a876541320b0a912a1d95048c2d12429876542310d0c51261d5908c434d124a11212283015108c0c10e003e0e9) h3Z)
 (h3U 0xac08aeec0a68c2a4ea8f02c46482246130eac8620537a10cc33a9a010ce149150cea86043359214c3ab2180947645150eac86042e251144bb2a19084d130912cea68241320a444b3aa19084b328930eca864211889444bab21908366249812814888a0c05480e003e148) (h3N h3Z
 (h3U 0x2319b0b3ab211ab9212892a188044bb29a100f54c0530cea86403d52814c3b29a10874f44512cea86421d3c9149089108580a844a0620a20e003e08a) h3Z))
 (h3U 0xa0c64ece8e6a8cc6ae2a4a282824640130cae68421077014c32b9a10841ca0930cae68420da2814c32b9920841b84930cae86240d6a114c32ba190840684330eca86421069214c3b2a190841530512cea86421050a244b3a9a09033d285242243015088c0940e003e148) (h3N (h3N h3Z
 (h3U 0x8cae04c0a8c6ca4c6a2646a2428112eac68241c130244bab1a090725c0530cae86241bb9114818910c180a884a0608920e003e06a) h3Z)
 (h3U 0x18150dd2149c595d8e194cc84851402619d48410e76b0489765214039dac0a61d94850c2aa301a876543201b6a892a19d4d0086daa228a76534201b6a492299d50c086da92290910a10a884a0640a40e003e0e9) (h3N h3Z
 (h3U 0x1995cd18d149099490c484c402a1d94c9043cc141a865742310f2648700d0290914214288488888c80e003e04b) h3Z)))
 (h3U 0x1b8b02b3a3029223ab9a31b92920918844bb2a19082f9a0530eca64820ba9224c3ab1a1082f245130eac64820bb91244bb2992082ad28912eca86420b00a144bab1a1082d825112eac64820b309244bab211882e524521224430602a08c80e003e128) (h3N (h3N (h3N h3Z
 (h3U 0x3b1aab23b3891a299192a1208804c3b2a19086e1c0930ace86043b7d10d0192112211302510940920e003e04a) h3Z)
 (h3U 0xd0dd58959c51cd9519c5144848c0225d950c842d3e019876532410b4691261d950840ecfa419875642103b3888625d94c9042c39448976542103ae850625d590840e96921a1120a28424604a20c80e003e0e9) (h3N h3Z
 (h3U 0x180d01159cd90d914d08448854261d590c087ccb04a867543201f309130150191114212290442608a40e003e04b) h3Z))
 (h3U 0x406c290eed0ca84ea86a50c6a628240134ace42680f13044d2b389218449c0552cae24860f128854b2b909a0449a0912eac84260c1a484c3ab1a1083a591130eac624811024144abb218903a58a130aec48620c1a2444abb09a1044088930cea68420f612444bb2a18903d832108580a84460508940e003e188) (h3N (h3N h3Z
 (h3U 0x3b22aa341a9a1310b11a9209880543ab21180f68a0530cea68421d98a44c32b9a10874925130eac86421b50914888a108580a90484890c20e003e08a) h3Z)
 (h3U 0x19815094e1c91d50509cc914cc458261d9508c4346308a876543120b2e92229d94d0482c99489a76531240d0c50a25d950048eb49418a75634120d124a225d590048ee4921c0341244450508888c80e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLLR : E19B.Tree :=
  h3N h3TLLLRL (h3U 0xf0c82a0a90c64c6e4a8a864eceb04246220134cae2640824f014d32b89920093c0352ace204862ea8454ab3909820aca0552ace426802b280cc3b29a10808685130eca862401d2114c3b2a188107484312cea820642718244b3aa118088f60512cea8462023d80d433aa18900b448550cea862042d120cc33a9920805944930cea84620115114c33aa118084544312eca846202a0c2453b2a091809b30514eca8240626cc0c53b29a10807925114cea648201389244b3aa118804b24512cea8460212c90c90888a20a80e003e2e6) h3TLLLRR

set_option maxRecDepth 100000 in
private def h3TLLL : E19B.Tree :=
  h3N h3TLLLL (h3U 0x5648173607543427653728943875286521310987654213007744261d94904c01dd0898765214300774122995d0840c0a4908a657241030292222995c8500c0a484897562104304d20a2959d0840c0a4508a567241030291222959c8500c0a444895762104304d10a2595cc40901c43089657130240710a22595c40c901c424896572104307508a6995d0840c19a909a65724103066a226995c8500c19a849a567421030669426959c9040c19a489a567214030669126995d0840c1ca309a657241030728a26995c8500c1ca248a7564210306864229d589040c1a1888a75621403068612295d90840c1a1508a57624103068522295d88500c1a144c02c08908e003e3c5) h3TLLLR

set_option maxRecDepth 100000 in
private def h3TLLRLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x15d880dd05518cd551d0990c588840269d944900f2ee028a67512430b95806a1d94d084348d019876543210af4c06619d4c490312a229876543201b5a88625d948d006df12191111218290490610a10e003e0e9) h3Z)
 (h3U 0x28391b4230bab221b0a9b3a28992090054ab3891a0376c2134aec2486115f0454ab3811a0c1da2112cae62480a464844b2b8a1182b191112cae64280ad240c4abb189204368a112ace6428122a20cc33a9920849f46130cea46821279144c3b2a190848c32108980a82488520920e003e168) (h3N h3Z
 (h3U 0x3282980ab339a33b2120919209a84c3ab11a0876a44950eac68421d7510cc3b29218875428912eac64821b6c9250190912211302510940c80e003e08a) h3Z))
 (h3U 0xca70e80a80ce68a4c6ae4eca2446228130cea26840c7a814c3b2990a031d84530eca86420c7210cc33aa19082aa46130cea68420af51444bb29a10831731112eca86420c54c144b3aa190831a2a124224301508908920e003e108) (h3N (h3N h3Z
 (h3U 0xec0a68a06acec8662c42264884a150eca84621bb2814c3ab210986ea84530eac86421b9e10c888a0c0542242450640920e003e06a) h3Z)
 (h3U 0x4675057265473546436243211321009a67534120a77806a595d04c0ad95029875643021a20c12619d50c806da2449867523104b6e9062995d0c086d992291114212282460604a40e003e0c9) (h3N h3Z
 (h3U 0x605446211662453231351245008976534120f344a244450842c0548244444610a10e003e02b) h3Z)))
 (h3U 0x84650765342357816654451247323112009a6571342040d806a559c804d10b508a956731240429406259d5080c48f30489675423012d8c0a259d5048c08fb019867532410408912619d50c408e5a4198576423102348926159cc8500b4222987564310220888625d95084c0b8982897654201324c60625d58d0840cf92889576423102b84922559d084c092922897564310220248642442860a20a80e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x6305403467226747676315412132509876543210d7780661d5904c835a2249876543210c2c88661d9508c43361849876542103a42606619d50840f219419867542310aa4492619d508c068e121a1124222422604a21280e003e109) h3Z)
 (h3U 0xa0690ec406cca908eaae6d0a2428264134ace680250f7024d2b39a08143dc0552cae860250f68254b2ba188143da0512eac24860fc24244bab091a03f090530aec42860fc2224c2bb109a03f088530cea86421139224c33aa189044e48512eca68421138c244bb29a09044e30508580a90450520980e003e188) (h3N h3Z
 (h3U 0x10206c0a8e4aa2ce4c8a68442826130eca68403cc210c53b2a190874630512cea86241e20a1602a0924224301510910980e003e06a) h3Z))
 (h3U 0x6d02aca808cea86e24ce506484622a130eca620850cf024c3b298821423a1130eca62084bbe824c2b398a1034584930eca824610c9424c3b2a11883da2a130eca84620fc0a44c3b2a19083a428930eca84620e30984c3b2a19082a124924220b014848a0c10e003e148) (h3N (h3N h3Z
 (h3U 0x820329329a9b390aaa119908a04c3b2a1180f4790350aec80625c3110cc33aa118874028330ace82047c0890e04a1110a18302510940c20e003e08a) h3Z)
 (h3U 0x572406457376154786152413153209876543210c3780a61d950c4830c2229856743201c3288661d950c482ee1829867534120bb850a61d950c4827b922a0324224424608a21280e003e0c9) (h3N h3Z
 (h3U 0x576524361647543362114253009867543120f4b107015049110c180a844a0608a40e003e02b) h3Z))))
 (h3U 0x54076306481628375756518853721231408a567201342558222959cc490094e01a867541023251412a19d504c8093d01987654231024d2062559d0840c77b0298576412301ccc06a1d58d04808d228a85764213024a88aa1d950c48080a219867542310236512699d50c80482941896754132022649269d58c850089122a8567431021fe48621430508940c40e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x746375605437273672433421211508976543210d59806619d50840f50a419865732410c8089261d950c40a8ba218976542310c8461225d950840e911818976532410cf2492259d504c0aef921a1124222422604a20a80e003e109) h3Z)
 (h3U 0x300a3ab829a2b23aab1411b3919098a0453b2a00994a2c1114eca802652df01453b2a0118ccca1114eca8026534a8244bb2a18902c785112eca8264105e1244bb2a091839884512eca824612c92444bb2a19084ce48512eca82460c2d1444bb2a190834244530eca82640f4c944c3b2a189045624924220b01508608a80e003e1a8) (h3N h3Z
 (h3U 0xca08a08acc84e6ec4664824622a130eca84621dff04543ab21810f6845130eca80265de1114c3b2a109877428530eca84261c009150490514210b01520910c40e003e0aa) h3Z))
 (h3U 0xa06308eccec4a8c4a8ae70c64624820152cae08426e2f045432b82109a9ca2150ace28046bf2825432b8a101afca0512eac86420cd2484c3ab1209834d91112eac26480dba4144abb218903348a130aec48620d362444abb09a1036e88930eca86420cd8c84c3b2a189036f30530cea86240cd8a84c33aa190836f28908580a844848c0940e003e1c8) (h3N (h3N h3Z
 (h3U 0x281a3b23b38a132b2b90918a9a004d3ab10218f28c1114eac40863b628444b2ba190872085130eca84621c8524490882c0541224308540910e003e08a) h3Z)
 (h3U 0x605317375654715237264242413100a876523410b2380a69d94d0806f8d028975634120a6308a25d58d0842f842198765342109e088a259d50c842fa14292112180a844a0620920e003e0c9) (h3N h3Z
 (h3U 0x670544273471376543231261508976532401f40492814818910c180a84484620a80e003e02b) h3Z)))
 (h3U 0x140dda1085924de14995c8d155884904c022959c5008cece108a657410233b38222995d0c048a06048a6574301227d80a2995d0c0853fd0498756243104e922261d584d080e6c8498756213403a320a615d908c413a450985763142039b112615d848d00e8c42986753241042ca22619d4d0840fc28498675234103faa0a61d948d0410b25098765432103f091261d94c9040fea4289675421303be8c225d94904c0efa28897652134028689210b01320520910e003e287) (h3N (h3N (h3N h3Z
 (h3U 0x1589d0050ca10a1e191d4c905458c261d58d0842d3c28a876502413d8a906a1d58490c35ca24a875602413cd488629d94904c3679488a75624130d184a225d58850c35f924c2140641444604a20c80e003e0e9) h3Z)
 (h3U 0x760543035025632614316121423450a875632410ac740a6195d0c842b0c219867543210ac492225d950c482a518291114180a84444510980e003e089) (h3N h3Z
 (h3U 0xc26ac80a4cca904e24a8624826112cea48621d3212543b2a190870d44314cea48621e149250192110981284490620a80e003e06a) h3Z))
 (h3U 0xec48c0a8608cae6a42ceea2662a2448112eca864211f2814c32ba109836584512eac8640302e10cc3b2a189047850530cea6842104d24543b2a190837048512cea68420f9ca4453b2a18903ba28512cae864210709444bab219082eb245812444506028c0c20e003e148) (h3N (h3N h3Z
 (h3U 0x301a82a2b2b92b3b11a1091889a0453b29a108757c0512eca48261d5a114c3ab2189075084350cea84261d512150491114180a90448608a40e003e08a) h3Z)
 (h3U 0x1961c151418d5885d9d88d08c8c450261d950c843356019875630124cd1086a1d944900eb9a44a876512304b40906a1d950c8071b9508a76523410ad251229d588d04317924a05212243085048c0c08e003e0e9) h3Z))))
 (h3U 0x4339aa032ba1921c13aaa1a99321339088804d2bb081218c9c1134aec426081c3014d2bb109a0070c0350eac268041c681543ab09a10071a0330cea8642032e2444bb2a190807488512eca864021d220cc32ba08190c560912eac846021498144bab2118805260330eac6482033142543b2a091807550550eca824061d540d43ab219080c645150cae84620155115432ba118085544312cea64820318a24533aa109805328514cea8420614ca0c532ba109806f24514cae842061bc90c90848940c40e003e2c6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1814c15009951a115d1d59084c844c261d950c843516019865741023bf1086a1d950c80750a819867534120cec522699d5084c3179419856734120c404a2a59d5040ca87121a05222223044a0888c80e003e0e9) h3Z)
 (h3U 0xe24c0a6cc0a86e4a6c5046ec86a4228130eca864212f28844b3aa118840a86112cea48620d8a14543b29a09045545150eca248611191244bb2892184a630912eca086432d8c0c533aa19082ec26114eca64820a689244bb2a19082a924380641444604a40a40e003e148) (h3N h3Z
 (h3U 0xce84068c4a84ceca86a622a4620150eca64821b9e80cc33a9a100f6660534eca68205d9490c888a108948241448610a40e003e06a) h3Z))
 (h3U 0xca50c0a8a0f062cee28a6ce82864624130eac86402d2210d43b2a1900b5549150cae86402b9d145432b99200ac244912eca64820da8c244bb2a118836930514eca86402da0a44533aa099036728580a44444602a40980e003e108) (h3N (h3N h3Z
 (h3U 0x8282b230929b139b21a91188a04c2b3a1900f0b86112eca04827c38c254bab209816f326114ace64821bcc92608a0320a22302520884a40e003e08a) h3Z)
 (h3U 0xda15155219d8d0988dd48490c4402a1d9508c42ec5029876543210baf086619d4d0842de1489876543210b9450a61d94d0842b112891114180a90488888c20e003e0a9) (h3N h3Z
 (h3U 0x650540151356365432132162408976534201f1e512814888830c180a84484640940e003e02b) h3Z)))
 (h3U 0x1d591814d1c0e11558c85d5da04848c850261d950c8413260298765432104c50c261d58c8500ed422a867524301490922619d4c85011a24298675214034c0906a1d9490c409da28a87652143026c88a61d588500ceba21987654213048a60a61d950c8412995098765342104b0522259d4c850111942897564321034a4c261d94d0840f8928987654213031e48a80c88888c11480e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x189cd51941519059e058c5048cc94269d94d048360604a967543210d8140a259d48d042bd4249876532140af508a61d950c84316c219876534210be8892259d50c482fa12292112180a824a0620a20e003e0e9) h3Z)
 (h3U 0x1d914d44dd94d1995114c49088c40229d94c104a8c6088a57621403a2f80a2595cc49028b4228976543120a2aa2225d95084c2892509876543210a0e92261d9508c4285a4292110580a24304510940e003e0e9) (h3N h3Z
 (h3U 0xc60a806ec24a6824ae4a282648c150eac68421da91150292111214301510940c20e003e02a) h3Z))
 (h3U 0x229b41a3b0b2b8a2293b13990929880453b288121b5cc1114eca4028701f02453ab101a0c58a1112eac68240ae61444bab18a1040484930eca86420d092844bb2a091831849112eca82460ed5224c3b2a19083db46112eca82460a951444bb2a09902b844930eca86421158a844bb2a091845429124220b01504610910e003e1a8) (h3N (h3N h3Z
 (h3U 0x3082a029b31132b389a2991188a04c3b2a190874ec0350eac86241b7110c4bb2a1900f3828312eac68403ba090d0490512218302508940c40e003e08a) h3Z)
 (h3U 0x11d9415c4d950c5cd50d90c4988840269d58508c314601a976541203c5140a61d950c08723b04a875632410c4289229d948d0071094490912218290484620908e003e0a9) (h3N h3Z
 (h3U 0x8ac22aa4a86ac244862680140642442850c0940a44460640a40e003e00c) h3Z))))
 (h3U 0x1c1950ca199cd4a0515cd195c914490c402619d50c804e8602985763410239f422615d8d0408e7504a85763410226b40a6159cc9040da424985673214026708a25d950c840e6a82987654132034262261d950c480c1984987654321021a60a61d950c840b595098765432102c652261d950c840a714298765432102ec4c261d9508c407892498765432101da48a48441602911140e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1418e09d19195055c5598844c908c02a595cc4902b0508a965732140bfb41261d588c502fa4889865713240be52066159c8c502b14489856721340ca71126159c4c9030fc419867543210ccc52225d950c84342144844c0542250450608980e003e129) h3Z)
 (h3U 0x3302283a41b28b9312a3a8b18a110984c33aa11884de88930eac846031ed424c3b2a18814dc50330cae84602e2512542b3a1081c8444312eac84603270c24c3ab2109849d30512cea846030aca24c33aa109842c28512cae84603250924c32ba109849524580a80c88860c21280e003e168) (h3N h3Z
 (h3U 0x282b2ba1b929ab33921909098a0542bb1a10877748912eca84621e08c244bab1a100ee530312cae68403ca890e01905142123025208a0a40e003e08a) h3Z))
 (h3U 0x3b02a19a302b923392b39b0b890a91a0542bb0a1813f7c0530cea68402fda824c33a9a100b5ba0530aec64820b92124c2bb190a029584512eca84620fd5414c3b2a10983f030930eca84620c58c14c3b2a09183ed26130eca86420b7c9244bb2a18902c524524220b014888a0a40e003e168) (h3N (h3N h3Z
 (h3U 0x301a82a03a2b89330a8921892a1844ab39218873684952cea86241cd520d0192110981284450520980e003e04a) h3Z)
 (h3U 0x564575347621752416751432231009867543210b0c9226195d0c843052289856742310bec89225d9504c0b039818957634210a4e4a22595d0480e8b921c0322221430604a40a20e003e0c9) (h3N h3Z
 (h3U 0x50564562637263432512311409875641032f5088a259d5084c3d21429876541230f3248b0250890510618301520920c20e003e06b) h3Z)))
 (h3U 0x141d84a60d0dd99510949ce1095c850c402699d50c84143e049a6754231049380aa5d9508c4143d08a97654321049340a255d90c48138484895764321047120a255d90c8411f48198756413204e112261d5908c411c442987564231047d10661d9504c80ff42889675431203fd09261d950c840f1c2298765432103c9086619d4c904145224986754132049a88a25d94d084145128897654312049a48980a884a0640a20e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x194d1d0dd5951c8c45c9848d50840261d950c84353b049876534210c2891261d94d040b57a419875643210d5289261d590c40b5e2218976534201d5251225d94d04835e1428975643201c2849225d590c48357922c0540642448860a20c80e003e129) h3Z)
 (h3U 0x6206541436775463575323514212009876542310b2ac22299d50c482c9948a967532140afe50a619d5080c6b5141a957643120a844a2259d5080c685121c0341244450488888c80e003e0c9) (h3N h3Z
 (h3U 0xc1d9d8d4d98550c9445509080248441850c0541250448610a10e003e00b) h3Z))
 (h3U 0x10ec0a8644ca0a88eb04ccea82628426134cea86420f7f0254bb2a11883dfa1130eac42860b764244b2b989202c590312aec48260b76244c2b3990a02c588312cea86420f85124c3b2a11883e125108980a884a0640a20e003e108) (h3N (h3N h3Z
 (h3U 0xec0a0ac68ace464ec684a246228130eca86421d8e844c3ab21018f5f44512cea84261cdca144bb29a09075c25130eca82461be09160490510618301520920c20e003e0aa) h3Z)
 (h3U 0x6054407535726477543723212113608a76523410b79806a19d4c9042de5019876543201ceec0a61d950c482c73019876524310b5e88629d94c9006d7921921122112844a0620a20e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLRLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x407105053762166456724352241130a876534201b1340a619d4d0842e2c229867534201cf3086a19d4d08434c2428976543210cc060a2959cd0482a0922c09222283015208a0a20e003e0c9) h3Z)
 (h3U 0xa048d06e6c8f0a2ceae2c6a82248640134aec08463187084d2bb0a11845fc0934aec084632868844b2b990a02bd92112cae24860afa424c32b9892039d90312aec64280dce2844abb091a037588930ace62480fe220cc3b29a10835752130eca68420fad4244b3a9920846646108980a48310508920e003e188) (h3N h3Z
 (h3U 0x8c28cea4aec2a4a6ea68424620130eca86403d1d814c3b2a19086e260350eca80265b8111543b2a0091f1144312eca60249d68a0cc3ab180a176424530eac82047c8890e08a0920621430508940c40e003e0ea) h3Z))
 (h3U 0x4af06c0aec8e8c2c84b0650a2826640114eca86420cf700d42b38a101ab4a0550ace48260a4680cc2bb2188131988330cae82046ad1824c32ba118829160350eac68024c6540c532b9920833c24934ace46280cf0914532ba188130824321218242450640a40e003e148) (h3N (h3N h3Z
 (h3U 0xc0a6040a8ca664a6ac8426c2248130eca84621c0a814c2b398210efe84914cea82461c04a160192112184250444610908e003e06a) h3Z)
 (h3U 0x4025687306558656477451312412309a75643021b91812699d508c06e26029a65742013a3742261d58c9042d5c849875632140a2320a255d850c82dfc489857613240a3310a61d94850c2e3a24842c0544250320510910e003e109) (h3N h3Z
 (h3U 0x5507463737665243521213140a875643021f3ea0702501911142113024908c0c20e003e02b) h3Z)))
 (h3U 0x21195cc4dd19559049e18950d94884c4022959c08d050ee109a57613240485812695d80c90516d108a576132404834222595cc49007749089657132402ef2222595c48d0078484896573124028f206255d8c49010dc5089576123404571122559cc490110c419876543210248a4261d950c840d6a8489675324104808c261d950c840f4990987654321042662211301490508920e003e207) (h3N (h3N (h3N h3Z
 (h3U 0xd581591cd51c990e1c990488c4542a19d4d080752d029876534120bf708aa19d50c8435e242a876534120ba660a61d94d08072f1818967534120a0048a2595cd080715121c03212243045208a0a80e003e0e9) h3Z)
 (h3U 0x1815d0d45d19551cc98984848d04c0225d5904c8277e0289657432109dd08661d950c84275a4898765431209ce90a25d950c8427814891114180a90448610910e003e0a9) (h3N h3Z
 (h3U 0xc40a0a68ecac28ec2626a848624150eca84621ddd1244b3a91a0875428912eca86403c34a0c4bab1920874b24912eac86403d4c90e0190912211302510940c80e003e0aa) h3Z))
 (h3U 0x2bb0833a1a1429b2a1c2a98b99210880452bb1a010c4ec0914aec6824113700d43b29a090434a0330eca86402e61814c3b2a18902ad60330eca68421001124c3b2a18903e044530eca86024eb110cc3b2a189040228330eca86240e3c914c3ab1a0902ff24324221428510940c20e003e168) (h3N (h3N h3Z
 (h3U 0xc0a6ae0a84aca26e4c8244c6628112eac86241bc210e0291114180a90490608920e003e02a) h3Z)
 (h3U 0x1419e1019195055d58cdd4c8c84490261d95008c715e089876540231a014226159d004cb155048956743120ba30a261d9508c4314a489876542310c5062261d950c8431398492110580a82448508980e003e0e9) (h3N h3Z
 (h3U 0xc60a8acceca8a8426284426180641444850c0942248460604a80e003e00c) h3Z))))
 (h3U 0x63075407543841276641465675221215309a56712340335806a55d90480cbc502a8576421301e9406619d5048c0ccc2189675104232a0c2261d94500c8c1b04986752341020cc06a1d94c9040ca284a876542301320a06259d4d0480ae9489a675421302d250a619d50c480a5141985673421028a4a261d58c9040c0924a9765423101fc486444444a0888c80e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7860543205152755617631432132409a67541230d0582269d59084c2fb6048975623140a0722225d5884d02784848965712340a25206255d884d029a4448956712340c4d10661d9490c4342228844c0541250320520920e003e109) h3Z)
 (h3U 0x2c3101a33c02baa330ab8b2a09a109904c3b2a19084c9c0530eca86240d26114c33a9a1084cd49130cea862412bd214c33aa18814d848350eca68420bd1144c3b2a19082f044530eca86402f3110c53b2a10984d430512cea8642124c9444bb2a190843324540644444608a40a80e003e168) (h3N h3Z
 (h3U 0x3b02a1a0213b31ab09108a919aa054bab11a0871ea0530cae84261c5e114c32ba190871f84312cea86421e04a1490890c0541244450610980e003e08a) h3Z))
 (h3U 0x3b09a3b2a82342911c23a899a1108b04c3b2a19083d2c1130eca86420f4700cc33a9a1083cf89130cea62408cbe20cc3ab10a183c950950eca60824f0d40cc32b8a1903cc45130eac08426aa510c4bb291a0839928914cea62084b28a0c4bab02109ba824344241424604940c40e003e168) (h3N (h3N h3Z
 (h3U 0x2382b302a39aa8930998b289192044bab1209872730512aec48261ca0a150492112211301508940940e003e04a) h3Z)
 (h3U 0x653743140546776587211225631408976534120be780aa1d950c482bfd049875623410bdd09261d58904c2bc4228976534120b6308625d950c842c612492112180a84460620a10e003e0c9) (h3N h3Z
 (h3U 0x18c15004c5cd8c991484c8595026195d0c807d32248967543201f26512814848830a180a90484620980e003e04b) h3Z)))
 (h3U 0x50834967210366541768457763524131209a7563412037981269d58d0840de602a976543120379412a5d950c840de50298576431203dd212615d90c840f748298576432105072062595c8c500b9c4489657234102e710a2595c490c0ba44198675321402e7092619d4c9040b9c2298675214302e908661d590c84145224987564312051488a25d94d084145144897653412051450980a884a0640940e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x158815590dd95c5a0dc5050c8d048261d9508c4367d049876542310da540a61d9504c8337c249876531240b4908a619d504c83601448a76542013d9650625d9504c82b3924a976531240cb248aa5d950408f18121c0322228308508908c80e003e129) h3Z)
 (h3U 0x651055627475373651724233211409876542310b0741261d9508c42c15019876542301b03206a1d950c4828da218967542310afa512a59d50c842b69418976531420a8c4926159d004ca89921c1110a18302508940c40e003e109) (h3N h3Z
 (h3U 0x65743254135462214563321009876543210f1d08648448602a0928224310510910e003e02b) h3Z))
 (h3U 0xc0840a80a8c2e8eae8c6ec6262a4624130eac84603213014c3ab21188484c0330cea842611e6214c33aa1081c7988350eac8264120d11543ab2098148344330eac84620f24c14c3ab21180bc930330cea84260b54a14c33aa1081ad528330eac82460e80914c3ab20901ba024342242430608a41240e003e188) (h3N (h3N h3Z
 (h3U 0xaaec60c8aec4a48ac468228426130eca46821d6e2254bb29920871d44934eac86421d7090e01a05222182824a0610a40e003e06a) h3Z)
 (h3U 0x7048364685357326553272121431008a76543012ae781229d950c40b21e028a76542103ceb42225d590c48332c288976541320c6709261d9508c4325a449876542310cc290a61d9508c4288a2492110580a88308540910e003e109) h3Z))))
 (h3U 0xa0508cc0a806ed028e64ae4acac27062428130eca6842033a884c3b2a18900a4a0930eca86420292814c33aa11880da88930cea8426036a214c3b2a19080c786130eca8462019e124c3b2a109806784550eca8462037142543b2a10980dc50550ace6482031112542b3990a00c444512eca86204350c8453b29218089a30914eca48062268c144bb2920818a730334cea64820250a24d33a990a009428534cea842062d8a0cd2b3a190808026114eca864201c892453b2a189007224552cae4620832890e01910c21280e003e2e6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7564056035447672524673212411309876543210d4540a259d4d0482e11489a67542130d1250aa19d50c087241419867534120a084a2a59d5040ca87921c03222223044a0888c80e003e0c9) h3Z)
 (h3U 0x313a00b2302a3a9411bc1abb298918a04c3b2a1810cc988512eca8624116a11543b29a0094c849150eca8640331122543ab1a00946245150eac8640325112453b2a18814c730314eac864210bc94453ab2188142b24380682488604a40a80e003e128) (h3N h3Z
 (h3U 0xec8cc0a86eae4a64c462462a28130eac68403de7014c3ab1a081778a0930eca68421c54a24908830a180a884a0890c10e003e06a) h3Z))
 (h3U 0x324282a3029439ab930a98b3899099204c3b2a118837ea0930eca84620df6814c3ab2190837946130eca68240d64c44c3b2a18902e030530cea86420bb4a84c33a9a1082e929130cea86420a54a24c33aa189032126130eca86420c90924c3b2a189034524524220c28602a11210e003e168) (h3N (h3N h3Z
 (h3U 0x302282a03b21920993109990b228542bb2190871648314eac46821c60c250190514181288448520980e003e04a) h3Z)
 (h3U 0x11c5815814ddc499d09518d489044c261d950c842b8d109876543210a474066159d0480ee4430a976503412b76612a5d940c852e4981a975641302a144c22559cc104a8a124c1120a22302520884a40e003e0e9) (h3N h3Z
 (h3U 0x19158dc9958d8494c90904c40261d94d0843d01419875642310f2c48700c828890c1812844a08a0c40e003e04b) h3Z)))
 (h3U 0x1d1941950d5ce48618d91185d1488c4480229d950c8413ce01a9675402134e9422a1d950c840d9d01987654203137cc12619d508c049c3029876541320272c0661d58c508135a24986754213049888a6159d0480d25a21987654231035c61261d950c408931819867534120364522619d4c8500fd142986754301232250661d58d0480f312898576423102d0492615d9084c0a6122987564301229248641444860a21280e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x7206436054437413318245316122508976542301d59086619d4d084343a288976534201d9262229d95084c3621828a67534201b124a2259d50c842f0922c0541248448602a10a80e003e0c9) h3Z)
 (h3U 0x7603540210347637614261254321508967520431a8582261d9480d06a0d088965743120a7d0a261d95084c28aa889876543120a8054261d9508c429f94892110580a44444608920e003e0c9) (h3N h3Z
 (h3U 0xa0ace864ceec26ae484a622648130eca84621e24c24c3b2a1081f4130330cea84621e28a24c33aa188174228330eac82407c2c90e01a1124221424604a21280e003e0aa) h3Z))
 (h3U 0x13b29abaa1b4c32910b18b28a0a1900543b2a109846aa0950cea84620e16814c2bb2118838184930eac64280dea114c3b2a189046984330eca86421190c24c33aa190845b29130cea862410dca14c33aa190841a25130eca86420aa8924c33aa18902bd24522228301504911180e003e168) (h3N (h3N h3Z
 (h3U 0x32ba012b239aa2b29919089a1080543b2a19086fba0330cea46803c7d8144ab39a09075124534cae46803d4890c848850a140a48460640a20e003e08a) h3Z)
 (h3U 0x641756455736145223762323141008a76530142b9d82229d94c050b2e604a876540132acd42225d950c482834288976531420be109225d95048c32da488976543120cb491225d9508c430f92892110580a82460610a10e003e109) h3Z)))
 (h3U 0x150da09d9cd519d09d4d149d4904844c022959c0490c85e108a567031243258126995c1084caae029a657041233e94426995c1048cfe508897564132021b24261d58c9040c748498756321402ad20a615d90c480a445098576342103cb122255d8c4900adc42987653421021e94261d950c840ac24298765421303ee8c2259d4490c0fda2498675324103f064210b01510510910e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x562624837521446571364153231009876543210d70c12a195cd08075ba24a865743201d6a88661d94c9043549849876534120d5060a619d50c4834c1429867534210abc4926195cd048295922c0540644444860a41240e003e109) h3Z)
 (h3U 0x23302a303cc1943a89ab918b189289204c3b2a1900cdea0530eca864211d1244c3b2a189038748530cae86421381144c32ba109848544512eac842610a0c144bab21081c2930330eca8642117ca44c3b2a189036328530eca86204d90a0c4b2b9a10849225112cae842611089144b2ba1081c4324380644444860c11480e003e1a8) (h3N h3Z
 (h3U 0x1b02b0212b9b1aa93b22891908a05433a9a10878649134eca80643dd4c0cc2b39a10877225134cea82065be890e01a0522222304520888a80e003e08a) h3Z))
 (h3U 0x1a2943b322b2b8a9bbb11aa0891a10054abb0a190412c2152aec28640b6a884c3ab2109829092130cae64280ace40cc2bb210983158a130ace64280fc220cc33a9920841046130cea68420f84c84c33a9a1083eb30508980a88488520920e003e128) (h3N (h3N h3Z
 (h3U 0xaa8cc8eaa468ac4e6684246220130eca84621d0b04543ab2180973145130eca64281cdca150490314211301520910c40e003e06a) h3Z)
 (h3U 0x75642554683534161267131423200a876542310c1f40a61d94c8502ae4229876543210bef086619d4d0842fa1489876534210b184a261d950c4827392291114180a90484890c20e003e0c9) (h3N h3Z
 (h3U 0x646205436642734523134112509876543201f4e893014888a108580a90490610a10e003e02b) h3Z)))
 (h3U 0x320ababb382a1b29a3393b2918a19084c3ab218902eca0930eac86240bae814c32b990a02ea84530cae86240ba610cc3b29a0902e849130eca86420ad4c244b3aa19082cf29130eca86420b70a24c3b2a18902c328522228301504890980e003e128) (h3N (h3N (h3N h3Z
 (h3U 0xa82ccae8c48a2e46c68424a620130eac64803b71124c3b2a09186da28530eac82641b5c9250890311211301510940c80e003e06a) h3Z)
 (h3U 0x653654547626152413571422313009867543201b45106a195d0c842cda228a76532410b24612695d88d0069c924a0522218301520910a40e003e089) (h3N h3Z
 (h3U 0x6040556135665354323122140a876543102f2ea2300d0292111182250444604940e003e02b) h3Z))
 (h3U 0x2b022b9982b9323ba32ba9b121888904c3b2a190848e88530eac864212558244bab21180c3e60550eca846210f542543b2a091832e50550eca82406f1d40d432ba09902af44550cae84602e6510c53b2a118849328914cea842610cca14532ba09903f224582280c90848940c40e003e168) (h3N (h3N h3Z
 (h3U 0x300baa38293328b391a2910998a0453b29a108746c0512eac48261ca2114c3b2a189070084350eca86241d2d1150491114180a90488608940e003e08a) h3Z)
 (h3U 0x18dd41501d88d1da0dd099084c4854261d950c84345e019875642301bf1086a1d94c508320224a857640231a2e886a1d95008c7451819867532410cb8512699d50c842e4941a1121221302510940980e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLRL : E19B.Tree :=
  h3N h3TLLRLL (h3U 0x3a1c2b0432a19312c38b0a23929aa39089804d2bb0990207ac0534aec264801eb00d43ab2019088da1150eac8260423281543ab2099008ca0330cea8624020e214c33aa188108388312cae820641358244bab2118084260512eac8462010980d43b2a189008450550eca8620421140cc3ab2118804f44930eac82640115114c3ab2098104544312eca84620138a244b3aa189004328512cea8620410ca0c532b9a10807725112cae64820228924532ba091806e24514cae824061b890c84860920c80e003e2c6) h3TLLRLR

set_option maxRecDepth 100000 in
private def h3TLLRRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x156837604547227675143542211309876543210d2f806619d4d08434a2489867541203b3a9066195cd0842a92289865741203a9e88625d950480ec09818975643210cf24a22595d0840ee4121a0922221430604a10a80e003e109) h3Z)
 (h3U 0x608b0e2cceaca846ea864ea24428260152cae642811770254b2b990a03f9a1152cae64280de28244b2b918a03e591130cae42680ec64244b2b891a03b390312ace46280d0e244c2b3909a033e88912ace24680d0a20cc33aa190846348912eca68421278c444bb2a190847e30908980a90450508980e003e188) (h3N h3Z
 (h3U 0x102a2b399b8bb23a322899318904c3b2a19086e1a0330cae86025b8110c4bab1a08172330312aec86205c8ca0e0492112211302510940920e003e08a) h3Z))
 (h3U 0xca8ea08e6c0a86ea704cce466424228130eca84620ccb014c3ab2190832f84330eca86420c3d284c3b2990a031e48550eac84260b35184c3ab11a082ae44912eca62840cb8c244b3aa118832a2a142248444602a20910e003e108) (h3N (h3N h3Z
 (h3U 0x33829a022a9a31b31a09189120a84533a898216f5c0912eca82641bd142490882c0521228304520920e003e04a) h3Z)
 (h3U 0x815c599d1951c494dcd08d0d448402a1d950048eb4e04a876541032a4180a29d950408eddd089876534120b530a225d58c5082d8c248976542130a3289225d9504c82e094892110580a884a0610910e003e0e9) (h3N h3Z
 (h3U 0x1415188d1d0dd090d48484c58225d94c5083cb9849856731420f3c4930450292111210b015048c0a40e003e04b) h3Z)))
 (h3U 0x1c18a114d58d589d0515c4d9cc904490c02a1d58c490106608a875632140419812a5d95008c4d6508a97654203135941261d588c50098c8898756213402632122595c4c900b248198576231401d9122615d884d007644489567132402c3106259d4c904109a28896753421042689261d950c840ff14898765423103fc512619d4c9040d8928986753421036249211301504940c80e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x6403464562735674354725321121009876541230cc8c2261d95084c345b04a876534210cce8a2a1d94c9043012249a76541320d34612a5d9500c4b1c1819a67543120acc522619d5080c6b7141c0340a44444504940980e003e109) h3Z)
 (h3U 0x8e30ca0ca4eac86eca908e646426420134eca486032ff014d3b2921884bfc0350eca864032fe81543b2a19084bfa0312eca64820f8e1144bb299200be384312eca648032fd8144bb2992084bf60350eca86420f8d11543b2a1900be344334eca48620f8c914d3b292180be324321228290490620a20e003e188) (h3N h3Z
 (h3U 0x1b02a0313b1a1bba1322909890a8543b298a1077e44952eca82065df0c0c4b3a9920873a28950cea86403cfca0e01a1121221302510940980e003e08a) h3Z))
 (h3U 0x84ce6ca80c8a6c8eca708ea6a24224112eac864210fb024c33aa118843188912eca84602f3620cc3b29a100c3b51150eca84260f2941543ab21180c2544950cae86420e711144b3a9a10842729140a48428602940c20e003e108) (h3N (h3N h3Z
 (h3U 0xca66a40a8e426cec88422c864a112eca86421cb4a24888a109180a90484608940e003e02a) h3Z)
 (h3U 0x18d5c515d898c5d4dc9190d484840261d590c086d43049876543201b50c0a61d950c8427e3019876523140c2690a61d948c412f3a419875623410c2689261d588c052f3a218976532140c2650a25d94c8412f39418975632410c2649225d58c8052f3921c1144240c44844a40c40e003e169) (h3N h3Z
 (h3U 0x64573842116264342531135200a876534210f3e606619d50c483cf9419865743210f5648700d0292111214304504921180e003e06b) h3Z))))
 (h3U 0x1d1a0d418950960dd915d50d1cc848c44026995c480d0ac6049a657231402af806a1d590840ca3d02a8756421301dd40661d9504c80a64249856740231293086259d50084cab308987654312020ec06a19d4d0840ad248a8675432012b290661d95048c0a69829a76540321294606a55d90c480a2928a8675402131fe48644450520888a20e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6530566074743624743724321211509875643201d57086619d4850c33da449867530142c9a906a1d588d04323224a875613402a4688625d580c50b571818967531420c8c512259d4c085291941c1144242442604a40940e003e109) h3Z)
 (h3U 0xc6ea0a8e4b22c910628cac688244620150ace802651a6845433aa1900b79a0530cae820471a5824c3b2a118837960330eac84602ffcc24c3ab2081931f30530eac84206eecc0d42bb219083ff29150aec82460eeca1542bb20091b1f28330ace86024d58945432ba0190b5624924222421510941110e003e188) (h3N h3Z
 (h3U 0x60ce8408ca6cc8f068a242a8624114eca86403dd3014d3b29a010f80a0912eca64821b9e12490882c0542248310540910e003e06a) h3Z))
 (h3U 0x3212baa1bb02a323bab31ba8990989044b3a901a0bbac1112cea40682ee70244b3a901a0bb8a1112eca86240c921444b3a98a103b784930eca84260c61444c3b2a09183b550912eca86420ed1284c3b2a19083b249130eca86240e54984c3b2a19082b625124220b01444608a20e003e168) (h3N (h3N h3Z
 (h3U 0xe06c8aa8ceac4cec284228646a0152eca86421c9b014c3ab118a072d84530eac68421bba10c888a0c0542248460608920e003e06a) h3Z)
 (h3U 0x1d451958150dc91884d9cd0884c54261d950c807016029876543201c0341261d950c80693d029865743210c0088a61d950c8427a1829867543210be0512619d50c842d514290312218301508940940e003e0e9) (h3N h3Z
 (h3U 0x670540217473742152332145609875642310f3888680c90885091812884a0610940e003e02b) h3Z)))
 (h3U 0x60544759832528673426345346732111009a657213043d980a6995c84d00f6601a9567123043d940aa559c48d00f650198765430214a2c1261d950c804c13029876543210304c06619d490c4141244986754312032890a619d50c408ca24198765431202d088a61d950c408b4221897654231050461225d94d0480ca1828976534102328606259d4d0480b412289675341022d048644450848a40a40e003e227) (h3N (h3N (h3N h3Z
 (h3U 0xd80919c18d5c4d51e051550484c98261d950c842d4421a876531240d8890a61d94c50835ca24a875631240ce088a29d944c903621428976513420d7249229d584c90338122c1144241444602a40c40e003e0e9) h3Z)
 (h3U 0x1815014cd951d89d90d09cc8490454261d9504c82ba6029876541230ae741261d950c482ac2229867543210ac852225d590c842b092490314214301520910c10e003e0a9) (h3N h3Z
 (h3U 0x130b3a02b29b40b9aa1a98910a04c33aa1900f8dc0550eca84621e3700cc33a980a173d84530cea60249cde10d43b29882173744550eca62049cf510d04921121842844a0604a10e003e0ca) h3Z))
 (h3U 0xe4ca0ca86ca90e2a2e85064e8624260150eca608251528454b3a92009bf5a0930eca84206d65814c3b2a10982e960350eca60482d59114c3b29810a3ff44330cea80642d60a244bb29809240228330eca86042e48944c3b2a0190b0a24912eac60284c24914c3ab20091b0424320621430508920c80e003e188) (h3N (h3N h3Z
 (h3U 0xace80c60a84ce4c6c826448262a112eca64821d67014c3ab2190875845112eca86421b9ca44888830c180a90488610910e003e06a) h3Z)
 (h3U 0x6054050437571342671621232431509876543210ce740aa19d4d084335a488a76541230cc060aa1d9500c87251819876534120c564a2699d50408e87121c0322222304520888a80e003e0c9) h3Z))))
 (h3U 0x8c604b0ea40d06e0a82ed04e2ac6ca22648114ace046822c708452b3901a08b1c1114ace4268034702452b3901a08d8a2114ace046823628444b2b9892005a92112cae2648016a4444b2b909a005b90930eac642802be40c4ab3989200978a112ace2648025e2444abb10a180a588930aec6428033e20cc3b29a10807a52130eca864201e9444c3b2a190807b50930eca6842024d284c3b2a190809349130eca864202ad224c3b29a1080d746130eca8642035d144c3b2a19080bd32130eca684202f4c4422602508920e003e2e6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x302476045546721561746145312309867541203d38906a1d590c40b512218a76543201d0e522259d5084c31f1428a75634201c084a22995d0c48322922c0540622430608a20c80e003e0c9) h3Z)
 (h3U 0xc46ea8eae08a62cc86e62d0822644a130eca86421307024c3b2a1900cbec0530eca864032aa814c3b29a10841b84930eca68240b32114c3b29a10839e84330eca86420dd5124c3b2a189032644530eca682412aca14c3b29a10833f24522228301520920c20e003e148) (h3N h3Z
 (h3U 0xc0a60c0a8c2aa2eeac248684426130ace86241dca824d3ab11a0875630914eac86421dc4c0e0192110981288448520980e003e06a) h3Z))
 (h3U 0x6cea4ca8a8d0ec2668a4a2e8224640150eca62840d9e814c3ab190a034084530eac86420d1610cc33aa19083734a112eca68420d48c44c3b2a19082b026130eca68420b70944c3b2a189029024524224301504890a20e003e108) (h3N (h3N h3Z
 (h3U 0x2b1b21baa1311a31aa11a8890804c3b2a190871360550eca48261c4941543ab21810f1150312aec86241b98a1604a03222284224908c0c20e003e08a) h3Z)
 (h3U 0x1d5151d8114d955c8c99c8c48c450261d9504c82f1e029876541230bc541261d58d0842ed2289875643120bae88a25d94d0482b21489876543210b544a261d950c842e892491110618301520910c10e003e0e9) (h3N h3Z
 (h3U 0x10405563326261245331521408a65743210f3c48700d028890a182282460640a40e003e02b) h3Z)))
 (h3U 0x195c526118dd414899e0d8d515c8490c422959c08d052a6108a567203414a98222959c80d0518d108a567023414634222595cc49007949089657132401e52222595cc8500b54818957631240453142255d84c90114c4889567321404b510661d94d0840b829098765432102e0a22259d4c90413823089675234104e08a261d94d0840f619098765432103d862211301488508920e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x18dd5190815059961d4488454cc90229d94d0483646048a67543210d9180a619d50c842b2c249876534120acb08a61d950c843164219867543210b9a89261d94d0482e6a2292112180a884a0608a20e003e0e9) h3Z)
 (h3U 0x1419cc598d1d4c9455949108850c402a195d0c48295e02a865743120a554126195cc904294c249865743210a5108661d94d08427f98491114180a904888a0910e003e0a9) (h3N h3Z
 (h3U 0x283382a3121b9a2391a1a90908b04c33a9920877f48930eca26841c2d124c33a8992077a44512eca46281dfcc144bb298a1077a24912cea62481c2c91608a2121221421602a40a40e003e0ca) h3Z))
 (h3U 0x28313b41a302a0baa932228b9a0891184c3b2a1908462c0930eac86421182124c3ab2188145e84330eca68420d51224c3b2a18903e748530eac86420bcd124c3ab218902f444514eac86403174c244bb29a10845c28940a44450602a40940e003e128) (h3N (h3N h3Z
 (h3U 0x202b39832ab2baa3239098921098453b2a1900f50c0514eac86241bde8244bab1920874f84912cae84261c1a11490882c0542228310508980e003e08a) h3Z)
 (h3U 0x181155cc9219cd50d5d4d8c48904402295d90c84327e01a876534021bb541261d950c806ed3029867543210c42512a19d4d048310942921122112884a0890c08e003e0a9) (h3N h3Z
 (h3U 0x8ace64ac68c486c424a26201806814888a1091822904848a0c08e003e00c) h3Z))))
 (h3U 0x645817365454728327636175432312100a9657201433c1822a595c8410cf0604a8657210432f9442a559cc05087d508a9567310421f541225d5850c80b2c8889756134202cb212615d90c840d845089576243102a1122255d88d040a844498765231403be8a261d9484d00efa249867532410330622619d4d0840cc18498765243102e854261d94c9040ac14898765342102b051210b01520908910e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x194151c1158c985058d9c890c44c94261d9508c4359e019867540231d6488661d950c843471889876541203ade606619d50c8434a1489867541203ae650661d5908c068e921a0924221428604a11280e003e0e9) h3Z)
 (h3U 0xd26808ec46830eaa86ec2a8c4a22640114eca8642138b00d42bb21900b80a0550aec86240e0680cc2b3a1810b8060930ace86420e0580cc3b2a190836b30350aec68420ef0a24c2bb218903bc28530aec68240eaca0d42b3a19083bc24930ace68240ef0914c2b3a18903ab24321224430504941140e003e188) (h3N h3Z
 (h3U 0x2a3123ab1ab0a0b3989a29118804c3b2a190878660530eca48261e14a14c3b2a1810f8028312eca68241bdc90e01a0924224422508940c40e003e08a) h3Z))
 (h3U 0xc60ae20a8c90ae826e4cec46484622a130cea82407023014c2bb21900c07a1150aec86204fda82542bb21900b69a0530aec6482101a124c2bb210982e984530eca86420d35414c3b2a09183e431130eca84260f68c24c3b2a190830630530eca84260b44924c3b2a19082c624524220b014888a0a80e003e188) (h3N (h3N h3Z
 (h3U 0x32292b29bb2a8bb1a11889a210044b3a9a10873ec0530cea68241cf6824c33a9a09072944512cea86421c7c924908830a180a844a0608a40e003e08a) h3Z)
 (h3U 0x1805151c8d219d50519d94d488c4402295d8850c309601a8765432019ed40a61d590c0867b3049867524301b68512a19d5080c6da1429865742301b68492a195c900c6da122909122182824a08a0c08e003e0e9) (h3N h3Z
 (h3U 0xd8150dc88c518d4d18885054261d58d0807c89819867543102f3250700d0490512218302508940940e003e04b) h3Z)))
 (h3U 0x3b1a2b2c098293ac1b13ba990a118a04532b901a0abcc1114cae60482aef024532b901a0abaa1112cae86240ae6144c3b2a10982a551130eca82640ae14244bb2a19082b44a130eca86420ac9244c3b2a19082b348930eca86240adca84c3b2a11882b629124220b01444608920e003e168) (h3N (h3N (h3N h3Z
 (h3U 0x21ab8a832938b239331109a18a854bb2a19086d8c0530eac86421b5a10c888a0c0548248448610910e003e04a) h3Z)
 (h3U 0x194d51d519d88495058dc5088c4c02619d5048c2cec41a875634120b368a225d95084c2a6182a867543120a824a2a1d94c8502c6922a0922218301508908a80e003e0a9) (h3N h3Z
 (h3U 0x19c181509988594d054894cc503014908890a180a884a0608920e003e00b) h3Z))
 (h3U 0x2b82c31b02292b3b8a2a13b2190909844b3a9a09048e89130eca86240f458244bab1a10844760530eac2468123d414c3ab0a19042245130cae24860e8912453b291a0832a28912eca462810d4a14533aa1180b3528314eac26840c40924532b811a0ba824380688484844940c40e003e168) (h3N (h3N h3Z
 (h3U 0x3829232a9bb2a3231909a19090804c33a8a101ed460530eca48261c9180cd32b918a075124534aec46209d9490c828830a142248460640a20e003e08a) h3Z)
 (h3U 0x1419209cd91d45498554d044c90c802699d500c8742e089a67540321abd42225d588c502a54889865713240c3b206255d84c90273c489856713240a81106259d48d04342228844c0542250320508920e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLRRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d899158150c59d0c5c9104c4c894261d9508c434ee029876542310c2340a61d94d0842eda229876534210aca50a61d9490c42f712292112212301510940c20e003e0a9) h3Z)
 (h3U 0xc4a6e8cae08a62c6c8d0e26822644a130eca86421293014c3b2a19084a2a0930eca64820b62124c3b2a109835a84530eca86420e7e10cc3b29a10843445130eca86240dcd1144bb29a1084a329112eca68240d4c944c3b2a190835224922228301520910c10e003e148) (h3N h3Z
 (h3U 0x281aa3b10bbab3b10a1289899204c2b3a1900f6c44330eca86241d84c14c33a9a09076128530eca86241b8491602a0324224424608a21280e003e08a) h3Z))
 (h3U 0x23ac3082bb19322aa21b8a3b118918804d3b28a011b42c0914eca48620cfb00d43b2a1890353a0312cea86024d6220c4b2ba0901ad160530eac84260a4d80d4bb291a0833844950eac84260cf111543b2a180930544334eac48260ce491453ab1a08130224320a18290490620a20e003e168) (h3N (h3N h3Z
 (h3U 0x30399022b9a2b9a1aa21928890b04c2bb2188170c60530cea86241c2d80cc3b2a0091f0a50330cea60285bc4a144abb180926f728330cae60285c1c91608a0920a284214888c0c40e003e0ca) h3Z)
 (h3U 0x61574652054747342367323142150a876540123b93812a1d95040cae66028a76541023add42261d58d0482d84288976531420b5509225d94c4902884228976542130ba891225d9504c82df92892110580a88460610a10e003e109) (h3N h3Z
 (h3U 0x14191915950d58d4c84c5088402619d4c9007d0d029875634210f3448a44441860c0541248448640a20e003e04b) h3Z)))
 (h3U 0x70135665842247385545378627324311009a5764320147d80a695d90c8411c601a976541023487412a1d9508c411550198765314202e309261d95048c10242298765413202b3086619d50084d10b089876543210436c06a1d950c480c9a28a87654213039888aa1d950c480882219a7653421049e522a1d9508c05271418a765342102364a269d94c5080d01249a7654021320448644450520910c10e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x361674653746475271434522311009876543210d7d80a61d950c8435fe019876541230b4710a61d95008c67cc41a875642130b4688aa1d59080c67ca21a876542103c7050661d590480f1c121a0922218308508940c10e003e109) h3Z)
 (h3U 0x60150504735246364762142323115098765412309f740a61d95084c27d481a8576423109f0892259d5084c2779429a756314209ea4922995cc490276122c1111218301504940c40e003e0c9) (h3N h3Z
 (h3U 0xe2cec0a86ca4ae6e24846a46228130eca86421e26824c33a91a0874c28930cea68205ce0a0cc3b2a11886db24912eac68403c0090e0192110a14302508940c40e003e0aa) h3Z))
 (h3U 0x3a328b239282a1b23b190bb190990a84d3b28811a3f1c1134cea28460ecb00d4b2ba1881397a0530eac86420cee144c3ab20118b0984530eac80426e3a10c4b3aa1009c4060950cea628410092254b3a988123bf48334eac628050c092453b299020b9224521228282460604a40e003e168) (h3N (h3N h3Z
 (h3U 0xce0a880ac64e2e6e4a4a866242c130cae86205cbd10cc3b2a118871a30930cea86421d2ca250190514212302520920940e003e06a) h3Z)
 (h3U 0x1814c114158919d519c991084c484c261d950c8431ee049876543210c7d806619d508c06f1441a875641320c02892a159d0048eef221a876541320c70606615d900c4ad6121a1120a18302510940a20e003e0e9) (h3N h3Z
 (h3U 0x8ace82488a66ca48462a20140a42441850c0541248460640a20e003e00c) h3Z))))
 (h3U 0x6074350546358427728715686131213240987653402137981261d94d0804de602987563410237741261d58d0048ddd02987563421037509261d58d0480dd422987563421037308661d94d0840dc244987653412037090a61d950c840c3984987654312030e60a61d94d0840b914498765341202e450a61d950c8407812498765431201e048a48448602a21180e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x62784470543652167513131356240a876534120abf412a1d94d0842fe5029875632410bb709261d58c8502ccc229876543120ccb08661d94d08433f9449876534210a0649261d94d04829a92292112180a844848c0c40e003e109) h3Z)
 (h3U 0xc0a806e84ce6ac268ae30a8c4622a84112eca8642136b0844bb29a1084c3c0330eac86420bde184c3ab2188129c84330eca84621361284c3b2809924b648330eca84620fd9184c3ab0921849b44930eac02648f0910c4bb290209cb528312eca628412649244bb290209bc424342241444604a20c80e003e188) (h3N h3Z
 (h3U 0xe8ca24c6c8ae8e6ac4682a6420134cea86205ce3014d3b29a090784a0912eca64821b661244bb2a10986ee84530eca84621db511490882c0542248310508980e003e0aa) h3Z))
 (h3U 0x806d0eeaceca6886c248c4a84a42620130cea80624f7f044c33aa01893dec0550cea80426c3e844c33aa0109bdda0930cea86420c4a144c33aa09903dc84912eca82460a91144c3b2a118830b31112eca84260c18a444bb2a18903da28924220b01508940910e003e148) (h3N (h3N h3Z
 (h3U 0x230ab2c39a91238b21a912098804c3b2a1180f33c0530eca68403cca814c33aa190871528530cae86421bb8914818910c180a884a0890c20e003e08a) h3Z)
 (h3U 0x1815014d4e1c94ca1995c48c504990261d5908c42cb424a876543120c0e90669d94c9042be1448a75634210c0c4a2a5d5908c42c9924a0320a243025088c0c80e003e0a9) (h3N h3Z
 (h3U 0x45656446257263235411321008a67543201f4e48700d0291114212282488640a40e003e02b) h3Z)))
 (h3U 0x14189225cc5d19950dd0d159cc54c48840269d9508c413b6089a7654321038380aa5d590c8413b504a97564231038340a615d890c410ac82985762431042f2066195c84d00d6c4898657231403df1126195c8d040cb4429865712340331106259d484d00f7c28896752314035b092259d490c40cb4228967513240331086619d50c8414524898765431204f290a2595d08c414512489756413204f248980a84460620a80e003e247) (h3N (h3N (h3N h3Z
 (h3U 0xc0d9595d059c94da1c85094448d0261d950c482d3c229876541320d8890a61d9504c0b672419876541320ce088a61d9504c0b38a218976543210d9e50a25d950c84346122c1140642450608a40c40e003e0e9) h3Z)
 (h3U 0x761056587473552662174232131409876543210b1340a619d50c842c44429867543201b0f106a19d50c84295a228976543210af660a295d8d0482a1122c0922218301520920a20e003e0c9) (h3N h3Z
 (h3U 0x620105463361426514334221508967524301f2050700c90885091812884a0610940e003e02b) h3Z))
 (h3U 0xac0a80ac6e8e2a48e4c82ea6284426130eac684031b9444c3b2a1900c8050330cae8460320510cc3b2a19083fd32130eca68421030c44c3b2a10983d030530cea684210aca44c33a990a02fb28530ace864211689844b2b990a044a24580a80c84850c11280e003e148) (h3N (h3N h3Z
 (h3U 0x392a302298b3a190a2098993128543b2a1908760a0530eca46821c70a14888a109180a90490888c20e003e04a) h3Z)
 (h3U 0x453673176758457426232125431008a75630142b7582229d58c050b3b604a875640132b8742225d590c4828f4289875641320cef09225d95048c2d5a488976543120c4e91225d9508c42df94892110580a82460610910e003e109) h3Z))))
 (h3U 0x288323822b93302989ba4341ab9bb0990a1044bab021098ce91114cae02846292424532b809218a490512aec0842633a24452b380a118a488914ace024862922144b2b821098e285114cae02846382124532b809218e084552eac80426339484d32b882118a450934cae204862914154abb201098ce4a134ace20846291224d2b3881218a448552cae80426389184d32b882118e044934cae2048638111453ab10a018dd30914eac42086374c1452bb10a018dd28914aec42086374a1601a20c20908e003e2c6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x180d41518dd4589d0dc5884908c514261d950c843556049876534201d4711261d94d08431cc42a875643210d46892a1d590c8071ca21a0322218302520920c20e003e0a9) h3Z)
 (h3U 0x2cac6eac0a8e6886e50c48e864422a112cea864032ce2844b3a992084bc88512eca86402d9a184c3ab2118844784552cea684212cd2454b3a91a00cbc48352eca68420d9914543ab12180c4744314eca864030ac984d3b29a10842b25181280c88604a40a20e003e148) (h3N h3Z
 (h3U 0x2b0283239b2213b9a121189188a84c3b2a190877da0330eac68025de510c4b3a9a08174328312eac68403bd490e0492110a14302510940c20e003e08a) h3Z))
 (h3U 0xc04a0a8084cea8c42c6ee62c628264a150eca84602e27014c3b2a099038888530eca84602e1a20d43ab2118838344950eac82640df1114c3ab2118832d30530eca84620bd0a24c33aa091829a28530cae64820d30924c3ab2099032924542242430602a41240e003e148) (h3N (h3N h3Z
 (h3U 0x282339b3929a2a2a9309209918804d2bb21900efec0534cea68043c8a8244abb1920871f84930eca86421c8541490882c0522228310540910e003e08a) h3Z)
 (h3U 0x11d940dc99950cd149191c4c94484026995cd0482f4601a967543102bd140a61d950c0867a3049865734201b7a892a1d58d004af62218967543210b7a51229d950c086f6142909122182824a0604940e003e0e9) (h3N h3Z
 (h3U 0x1544cd885159c910c8491944028148189109180a90484620a80e003e00b) h3Z)))
 (h3U 0x760543235860472576436126178121435089675243014b7812259d48d0051660298675234014b7422619d490c051650289675342101ed0a2619d4c90407b42498576321401cf08a25d95084c12ca848976542310440a0a25d95048c0ffa3098765423102c689261d95084c0a722298765412304b262261d950c8411018298765421303fe4c225d950c840b1928897654123029c48a48441602920a20e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x105830475264546761824352211308967512403bcd086619d4c050b63a41a876512430c7a89261d950c842b8a218976512430d9c61229d940d04b629818a76521430b0649225d950c842b9121c1144241444604a40a40e003e109) h3Z)
 (h3U 0x180c8150105d9c5915d499504c848c261d950c842abe019857634120aa50a2615d90c086a7c21a876542301aaca06299d5008c6901419865734210a8c4a2259d508c0689921a0521228304490888c80e003e0e9) (h3N h3Z
 (h3U 0x281aba3130b3a8bb121289899204c3ab2099078b44930eca84621e18c24c3b2a1081f0f30330cea86205dfca0cc33aa118873024930eca82407c3090e01a1124222422604a21280e003e0ca) h3Z))
 (h3U 0x8062aecec0a868c48e6a648e4ac2642130eca864211db00cc3b2a1900c7288930eca860251c620d43ab1a010c7244550eac682051c510cc3b2a188143b30330eca86024b64a0d43ab1a0812d924340a44430608a41240e003e108) (h3N (h3N h3Z
 (h3U 0x2a93383a329b2b2b9a1909889204d3b2a118870e60950eca86421cf180d43ab180926f244334eca82407c2090e02a1120612290490608a80e003e08a) h3Z)
 (h3U 0x191d414dda148d51591cc8c84850402a1d590804eac504a875642310bef40661d950c40b32b029876523410b6e512a19d4c8106f5942a875642301c4649261d589004f28921921122112844828c0c40e003e0e9) h3Z)))
 (h3U 0x1810c561dd520d950c9d499218508844c022959c08d04d5e108a567203413578226995c090c5065109a657204314194222595cc4900d7c90896571324035f2222595cc8500d848189567312402331422559c4c9008cc4889567321402bd10661d94d0840d6a50987654321035a92261d94c904105a3098765234104168a2619d4d084105190986754321041462211301508508920e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x14140d5d195c9c5959c8504c884d026195d0c8075c428a876542310d7490aa1d5908c075c981a867543201d4a522a1d950c80697941a865743201d0e4a261d590c40b1e121c0340a42450608a21180e003e0e9) h3Z)
 (h3U 0xeac20e8ac086aceae490468c4862642112eca8642136e844c3b2a1900cc7a0512eca864210b6144c3b2a18902f884530eca8462134d214c3b2a118840844512eca86421334a444bb2a09904a628512eca826052dca0c4bb2a19083fa25112eca82640f289144bb2a09813c924380642450608a20c80e003e188) (h3N h3Z
 (h3U 0x3b02b02a390b29b1a921a91188a04c2bb2009970b84350eac82065c2d10cc3b2a091870e30350cea84261c38a0e02a0922228308520910910e003e08a) h3Z))
 (h3U 0x382a03a330212a9b2b898b29091990a044bb2a190842ca1130eca864030ae814c3ab2189042a90530cea8246106521543ab2189042244514eca68420fbca444b3aa109839c28512cea84206e6ca0c53ab1a10834c25114cae84260ca4914532ba18813a024380622430608a20c80e003e168) (h3N (h3N h3Z
 (h3U 0xc08a6ea0ac646ce4c864242882a112eca86241d16214c33aa190874488334eac86241b98915049110c180a82488640a40e003e06a) h3Z)
 (h3U 0x18c151015d8dcc885451cc550884d82a19d5080c70b2219876542310c1e612619d4d0842cb1489867542310c20512619d50c842cd928a0324221424604a21280e003e0a9) (h3N h3Z
 (h3U 0x166454534532764534221361009876534201f230a300d0490514181284460604a40e003e02b) h3Z)))
 (h3U 0x381ab022902b3b2bb8a293a3210989184c3b29a1082fbc1150eca68240b85244c3b291a082d648950cea46082b2120d43ab1a1082bc45150cae46802aa110c53b2a18902e32a112eca64820b50a2453ab219082ba26140621424604a40c40e003e128) (h3N (h3N (h3N h3Z
 (h3U 0x20806ca84e4c8e28ca8644622a130eca84261b8a40d42bb209906e144952eac64821b7892602a1111218301510940c10e003e06a) h3Z)
 (h3U 0x505726045653731512764123312409876523410b04912a19d4c8106b8a41a865732401a4688629d94904c2ca9488976523410b0851229d5890c42ab928c2140621424604a20c80e003e0c9) (h3N h3Z
 (h3U 0x109959d58519508d44508c8c02a1d950c807cdd028956743210f3448a40c48860c0542242450640a20e003e04b) h3Z))
 (h3U 0xa08506ec6ceca84a6eeca9042428260152cae864032630254b2ba1900c3ac0552cae86402f1e8454b2ba1900b2ea0512eac28460f6a444c3ab0921848a90912eac24680e924144abb0a1183b689130aec46280c5a214c33aa189044848512eca68420f5cc444bb2a189033630508580a90450510980e003e188) (h3N (h3N h3Z
 (h3U 0x282a339a933a313a1a0991188a8542bb2190876948912eca64821c74c244bab1a100ed730312cae68403d7090e01905142123025108c0a40e003e08a) h3Z)
 (h3U 0x1d419d591c9550990cc55d0c48c8402619d4c508346c449876542310d20c22a159cd0842fb2289a76541230d14606a5d94d0842a0928a876532410a0a492295d904c0a84921c0340a44430508908a80e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLLRR : E19B.Tree :=
  h3N h3TLLRRL (h3U 0x3122b9c32a2ba1944c0b230a9b9928899005433a989200bfc1150cea642802ff02542bb190a00a2a2150aec6048218684542bb19020861a0930eac8426016e484c3ab118a004691130eac4268011a4244b2b8992006490330aec46280172244c2bb109a005c88912ace264802c220c4b3aa11880bd45112cea864202f5124c3b2a190808b32130eca864201c4c44c3b2a118807130930cea864201f0a44c33aa118807c28930eca486202a8984c33aa118806c25130cea864201b092422602a09280e003e2c6) h3TLLRRR

set_option maxRecDepth 100000 in
private def h3TLLR : E19B.Tree :=
  h3N h3TLLRL (h3U 0x463298750576318875432462351643546121008a7654032104982229d95040c8096048a7654130202580a29d9504c8009601a96571403201f412a595c50c0807d02a96571432001f406255d8d084012c488957643210027112255d90c48009c4289576431020271066159d0c84008c24985674312002308a6159d0c40808c21895671403201ec122559c50c0807b02895671432001ec06a5d58d084012a88a975643210026a12a5d590c48009a82a975643102026a06a195d0c84008a24a86574312002288aa195d0c40808a219a7654231002061269d95084c0081829a76542103020606299d508c40081448a6754213002050a299d50840c08141920940940e003e3c5) h3TLLRR

set_option maxRecDepth 100000 in
private def h3TLL : E19B.Tree :=
  h3N h3TLLL (h3U 0x19610c9d90e1c541d50dc60d0d961951c48482255d80850c0a6108957620143029822255d88410c0a604895762103404d80a255d80850c19d108957620143067422255d88410c19d04987654321001b24261d94d084006c88987653241001b212619d50c8401048298675432100610c2619d4d084018428986753241006109261d59084c0112909875624130044a2261d58850c0112849875632140048a0a61d5890c400b250987564231002c92261d590c8400b244987564321005290a6195d084c00ea30986572413003a8a26195c850c00ea24897564213003e64225d58904c00f988897562143003e61261d5890c4019150987564231006452261d590c84019144882c04910e003e3e5) h3TLLR

set_option maxRecDepth 100000 in
private def h3TLRLLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0xc15d0a199d5518d948d1450844c80269d94850c3016089a76521430c654426195c84d02f44818957641230ac5142255d8508c27fc489856731240a1910661d948d04349228844c0548244310508920e003e0e9) h3Z)
 (h3U 0xc2eea86cc0a8e4a8ac30e846844226112eca864032770144bb2a190849dc0312cae84260d921144b2ba1081b6484350eca82640ee521543b2a09813b948330eac86421061114c3ab21900c1844312eca82461264c144bb2a0901c9930314eca84620dc4a1453b2a1180b7128342242450608a20980e003e188) (h3N h3Z
 (h3U 0x3a81b302a1b9118a319a3110a0a84c3b2a190876bc0330cae86205d7510cc3b2a18816dd30330cea86205d40a0d0490512218302508940940e003e08a) h3Z))
 (h3U 0x281b13423aa439b29a131b12920898804d2bb20189313c1152ace86024a92824c2bb20901b0d60530ace82460c4980cc3b2a0109b1150330cea80264c14a144abb1881230028312cae80642c28924c2b3a009930824520a284214888c0c40e003e128) (h3N (h3N h3Z
 (h3U 0xace60ec0a8c484c8c682442662a112eac68241ba70244bab1a0906e8a0512cea86241b9ca14818910c180a824a0620920e003e06a) h3Z)
 (h3U 0x6057435744653676252642123113008965742301a2980a2995d00c86855088a65742031a7b4122595d04c82d8c248965741230b6108a61d95048c2d914892110580a44450608980e003e0c9) (h3N h3Z
 (h3U 0x640530175736356532142162409875642310f368928148888908580a824a0640940e003e02b) h3Z)))
 (h3U 0x15c1059921cd81516109d145d894c8844c261d950c84109608987654321042380661d950c048d5c8889765432012db21261d950804c9048189567432014010926159d0804ce2421a867543102356922a59d50c084b6a42a867542103240906a595d0c08500222a86574210338888629d950804d081819a6754210342050681450608a40940e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0x20504376147552175472451323160a867523410d66912a1d5904c834b1909876543210cd4606a1d9504c83481509867512430b2a512619d4048d2b9141a865731420d44492a1d588104e91921c0340a42448610a09180e003e109) h3Z)
 (h3U 0xe8d080c6ac0a8e866ce4e64c642422a112eca864032570144bb2a1908495c0330eac8624110e114c3ab2188144384350cea82640fcd215433aa09813f348350cae8426108d115432ba1081c2344314eac82461260c1453ab20901c9830314cea84621114a14533aa1180c4528342248444608a20980e003e188) (h3N h3Z
 (h3U 0x31382a1b30b8a3b291a88a11298543b2a1908788a0312eca68025b6a20d43b2a180972244334eac86403cd490e029090c1822884a0608a40e003e08a) h3Z))
 (h3U 0x60ce4a8b0ceeac2c84a866ac2824640114eca8642107b00d42b38a101b93a0550ace48260a7a80cc2bb2188143088330cae82046e4d824c32ba118829e60350eac680250c140c532b992083d924934ace46280f64914532ba18813a324321218242450620a80e003e148) (h3N (h3N h3Z
 (h3U 0x388282c322b39193b0a1299188a04c3b2a1188747a1150eca84063c291144bb29a09072c29112cea84261cf4a144bb29a09072a25130eca64281bf89160490510618301510940c20e003e0ca) h3Z)
 (h3U 0x18d149524e1dd8d0599d548450c802a19d50c8430c5029876534210bb661261d950c842ac9829867543210bb6512619d4d0842ac94292112212301510941110e003e0a9) (h3N h3Z
 (h3U 0x760543674735134211542325609876534210f4508644450602a0922230308508940e003e02b) h3Z))))
 (h3U 0x607543348724137626576357543125120089567243011f98122559c8d0047de0298567234011f94226159c90c047dd0298657421301fb08a25d95084c075a8489765423101d2a0a25d95048c077a5098765423101e291261d950c48076a4298765412301d662261d950c8407498298765421301de54225d950c8407894889765413201da50a484416028a0920e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d814d98150cdd5cc9cc9909448450225d950c843565089865732410cce89225d9508c42ee1848976543102a426062595d0c842fd1288976532410a54492259d504c0aef121c0324222422604a20a80e003e0e9) h3Z)
 (h3U 0xac0ae2808ea64caa8d0ec426482426130eca8624123a114c33aa19084d060912eca846032cd81543b2a11884c150950eca8246129141543b2a0901cb850350cea64820b6d124c33aa11882ce44530cea84602e8510c4b3aa09904d428512eca84620fb89244b3aa11882e324582280c90888940c40e003e188) (h3N h3Z
 (h3U 0xecf0c0a86ce6e86c84a8424622a150eca84621da5124c3b29a100f7328312eac68403c8c90e0192112211302510940c20e003e06a) h3Z))
 (h3U 0xec0ac6ec0a84c8a4f02882ca8624246130cae86402e2a10d43ab1a100b8951150aec86402e25284c3ab1a10836631112eca86240cc8c14c2bb219083662a112cea68240cc8a14c2b3a19082fa26130cae68420be8944c32b90a1829d24580a82490890c05120e003e148) (h3N (h3N h3Z
 (h3U 0x302a01a8112a22b2309892093298543b2a190870450314aec86421c98a250190910981248460640940e003e04a) h3Z)
 (h3U 0x764546605437531727161531232409876543120aa740a61d948d042bc1848957632410bdc512619d50c842c594292112212301504940940e003e089) (h3N h3Z
 (h3U 0x30256566546745534214211308967531240f4a50b0450492110611301508940c40e003e02b) h3Z)))
 (h3U 0x705436528646435754714368713121320089765243014f581225d948d00522e0298765234014f542261d9490c0522d0289765342102f50a261d94c9040bd42498756321401fb08a25d95048c121a5089765421304aa91225d9508c410f24289765412303f28c225d95084c0d1a24897654231033888a61d95084c12195098765412304aa52261d950c8410f14298765421303f24c261d95048c0d1928987654321033848a48441602a20c20e003e267) (h3N (h3N (h3N h3Z
 (h3U 0x4672050586316645781243511422309876543201d9340a61d94d0842bac229876534201c85086a1d950c842eea228a67534120d9050a61d950c482c9922c0922228301520920c20e003e0c9) h3Z)
 (h3U 0x6047054054617665167321533212409857632410abb0926159d0c806ad421a876534210abea0a2995c8d0069c124a05242243014888c0c40e003e089) (h3N h3Z
 (h3U 0x310302b20b1b290c39a1a88991204c3b2a099077f84350eca86241df5144d3b29a10878c29114eca68421d1894602a0922228301520910c10e003e08a) h3Z))
 (h3U 0x3b1182918422b33ab8b11ba8a0a89920543ab2190847ba0930cae846031d6124c3ab2190847a84550cea864031cd244c3b2a1900c7830330cea86403170a45433aa118843928950eca862050d4a0cc32ba1900c2725150cae84620b08924c3ab21180aaf24380644450604a11180e003e168) (h3N (h3N h3Z
 (h3U 0x1209ba82320b13a93329920a898543b2a0118f3ba1150eca84063c36824c33aa189074985130eca82641bd894490882c0544242448608a80e003e08a) h3Z)
 (h3U 0x19c10d411d494dd0d898dc48c490542299d4c050b346088a67531042b3f812255d8c5082ac4248976543120caaa2225d9504c8324a848976543210c528c261d9508c4285a2492110580a42304510940e003e0e9) h3Z))))
 (h3U 0x38321898acb423a412b2a19c31318ba91080452b3890218aac0914ace248062ab01452b3892180aac0350aec420862aa82542bb10a018aaa0550aec428602aa80cc3b2a19080c890930eca86240322414c3b2a18810c890330aec86042145824c2bb2190085160530aec8642014580cc3b2a190807948930eca862401e5214c3b2a188107948330eac68420319124c3ab1a0900c644530eac6820431910c4bb2a19080c628912eca86240318a144bb2a18810c628312eac684201e49244bab1a09007924512eac682041e490c48860a20c80e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6475054036576552687262312311409876541230d4341261d9504c83345029876534210cca8a225d94d0843161489867543120a3c50a25d590c842d49288975643210ba249225d590c482e592291114210b01504910c80e003e109) h3Z)
 (h3U 0xe02c8aa6c8cae6aec4b0846e4642820130cea802472e7044c33aa0109cb8c0530cea8042729a844c33aa0109cb7a0930cea86420b2e144c33a98a102d784930cea8246101a1144bb2a091833445112eca86420fe1114c3b2a11884b231112eca86240c189444bb2a18903e424924220b01508940a10e003e188) (h3N h3Z
 (h3U 0x3b232282a1b1babb129889190a0453b290a1876ec0330eca86403d61814888a108948248448610a08e003e04a) h3Z))
 (h3U 0x212b809ab1a3b8b429a3b29b18920904c3ab21900b6384350eca86402d81245433a99200b5548930eac86402b6914453ab2118835b30512eca86420b98a444bb2a18902e128580a44450602a40920e003e0e8) (h3N (h3N h3Z
 (h3U 0x332a3029b2939b9a921289188a04c3b2a190870fc1130eac86421c1514543ab180a170944512eac84261bf89150492110a10b01508940c40e003e08a) h3Z)
 (h3U 0x751357605437423216473422161509857641230a9d412615d9048c28bd028975643120aee62261d950c482749828957634210b60522619d50c8428314490314214301508908980e003e0c9) (h3N h3Z
 (h3U 0x18114dc550d9185485148c4c802a5d948c503c7d049875642310f4509248441602a0922228310540910e003e04b) h3Z)))
 (h3U 0x56163457072645583853448976342121098765432014c380a61d950c84130e01987562314027d08a61d588c4109f42198765314204c090a61d94c50093024198756243104be8a261d584c900e7222987561320439c88661d94d08412e98898765321404b660a61d94c84112d981987654213044850a61d950840d1214198765342104024a225d58c8500aa92289756321042aa48688484890c11480e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x546735674316742632711243521009876543210d60c12619d50c40b58a419875642310abc89261d590c40aa8a218976532401c2861225d94d0483469828956723401abc492255d8d04831f922c0540644444860a40a40e003e109) h3Z)
 (h3U 0x1d810d4150115d958d4dd848c488502a59d44c90287e04a967513240a1d42261d95048c286a849876543120a1854261d950c8428594892110580a42450608920e003e0a9) (h3N h3Z
 (h3U 0xca0a804caec6ea6eac864264228130eca64281da1114c3b29a09070d29112eca84261dcca14c3ab1a09075925130eca84261be49150490514210b01510910c80e003e0aa) h3Z))
 (h3U 0x1ab13b2a3243aa1a98a90b38a0919005433a89821455c0950cea24087062845433a898212eba0930aec68240f9a144c2b398a1032484930eca82461151424c3b2a11883e42a130eca86420ec8a24c3b2a118833726130eca84620acc944c3b2a19082b224924220b01490888c10e003e168) (h3N (h3N h3Z
 (h3U 0xc60a806ca2ca6eec2a8a2426448112cea46281d14a150492112211301508940c40e003e02a) h3Z)
 (h3U 0x507565683476365272514213231409856740231c6908661d9508c43233089876543210bc2c06a19d4d084321248a867543201c8890661d9504c8317181a957643210c404a2619d50804e85121c0940a44450520888a20e003e109) (h3N h3Z
 (h3U 0x86c2a44aa86a26448c2680140641444850c0942241460640a40e003e00c) h3Z))))
 (h3U 0x70626053404267554278156671531412309876543210393812615d908c40e4444985764310238d10661d9508c04dfa849875642031380a0a6159cd0048dda2898657432102748926195d0c480db2229875643210388612615d90c840c014898576432101f05122595cd0840d6128985674321031649281488860c05280e003e1a7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1c8158d8150dc55d8e09d90d444890261d5908c4342a248976534210c2261225d94d0842cf1828956723410aba492255d8d0482f0122c0522222430602a40a40e003e0a9) h3Z)
 (h3U 0x40ac6048ace8e2ec8b04e2c86a2246130eac46280e2a114c3b298a104dd48530eac48621371144c3ab0992048044512eca6842136cc444bb2a10984c330530eca84207368c0cc3b2a10984bc28530eca842072eca0c4bb29a10849d25112eac64280f409144bab190823d224380688484890c11480e003e188) (h3N h3Z
 (h3U 0xc0a84e8aea8aa6e6c4626244820114eca60483cdf044533aa1018f84a0912eca68241c561444bb298a1071b84930eca84621bfd14490882c0542242310540910e003e0aa) h3Z))
 (h3U 0xec86a6ac4e0a2c4eae2c6ae2482648114ace60284fbf04452b3988213efc0914aec60284fba84452bb188213eea0912ace86240d1e1444ab3a099034784930eca84620e45444c3b2a190839150930eca84620fb5244c3b2a19083ed48930eca84620e74c44c3b2a190839d30924220b01444508980e003e188) (h3N (h3N h3Z
 (h3U 0x60c4aecc8a62a6842ca28284460112eca62841cd6814c3ab2190873445112cea86421c90a14818910c180a82488640920e003e06a) h3Z)
 (h3U 0x6417050547326174676253522411309876534210c1b40a61d950c843064229876543201c17086a19d50c8427c2228976534210aaa60a259d50c842aa942c0924224301510940920e003e0c9) (h3N h3Z
 (h3U 0x50564675367632435212311409876534021f508870250192112211302510940c20e003e02b) h3Z)))
 (h3U 0x604303718554276677982485632215431098765431204dd10a61d950c4093744198756431204dd08a61d590c40937421987654321051ec1261d950c84147302987654320151cc06a5d948d0412ea44a9765134204b690aa5d944d0092da41a9756234104ba892a5d584d0812da22a9756134024b688669d94c90412e9449a765314204b650a69d94c50092d9419a756324104ba49269d58c50812d9229a756314024b648704510908a40c40e003e267) (h3N (h3N (h3N h3Z
 (h3U 0x1195dd814d19055ca1c498c944490c2619d50c0870dc22a876543201c3689261d950c04b649819867534012d9250661d950c40b06921c0341244450604a41240e003e0a9) h3Z)
 (h3U 0x6035054051665152676234212313409867541320a2f086259d4d0482c9948a967542130afc50aa159cd0482a0928a0922228301488888c80e003e089) (h3N h3Z
 (h3U 0x66045731264632532142431509856743021f248870250192112211302510940920e003e02b) h3Z))
 (h3U 0x2821b90c33b21aa99312b8aa310a1880542b389920488c1152cae26480be28854b2b918a042aa0930cae82460c9a484c32b8992035091130cae4286103e4244b2b918a03d390330ace624810d2284c2b3918a045b89112ace4628111220cc3b2a190844c32130eca86421198c24c33aa190847e2a108980a824888c0940e003e1a8) (h3N (h3N h3Z
 (h3U 0xae0ac0a84ea6acc4e6862446228130cea84621d8a10d433a9a10876149152aec86421bb494604a0522228301520888a20e003e06a) h3Z)
 (h3U 0x2109d8d5948cd891591cc504d448026995d04c833c60889756241309fd2226195cc850285c819856732140a7f106619d490c433e228844c0542250320520920e003e0a9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRLLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x150e099d4185c99851d185048cc942a595cc500b4c602a965731402b0f422a595cc500ac45028975624130cbb22261d5884d032ac828957614230a81122255d8c85029fc429867534210cfa522259d50c842e3942842c0548244450610980e003e129) h3Z)
 (h3U 0xc82c068c0a8e6a4b0e2ea46a644228130eca8602518a4444bab2190840c90912ace86421272125433aa188146249152aec862410312154b2ba189049c44514eca86024ff4c0cd33aa18813fd28380681450608a40940e003e108) (h3N h3Z
 (h3U 0xc60a80a6ce462ae4684a822648c150eca64821d811150292111214301508940c40e003e02a) h3Z))
 (h3U 0xc0ea8680ae4f0c2cb0e6cc6a4262a48134ace86420b3f00d4b2b9a0902cfa0330cae86420cea10cc33a90821ab360912eca24806acd814c3b290a1829060352aec86420ce12254abb2180930948334eac68240ce0c14d3ab1a08130930321221290450520980e003e148) (h3N (h3N h3Z
 (h3U 0x31aa3a2b08ab2931210918a1a80453b2a1900f00c0534eca86241bc68244bab192086fc84930eca84621bfd21490882c0542228310540910e003e08a) h3Z)
 (h3U 0x6054547234876544566752313121009a57624130b8f806a1d58d00868d5049875643201a50c0a61d94c8106db142a865732401b7a4926195d0c482d6922905142142884888c0c08e003e0c9) (h3N h3Z
 (h3U 0x10d51d95d5189914c84904c40261d950c843cfd049875632410f2649300c828a10a1812884888c0c08e003e04b) h3Z)))
 (h3U 0x140e0998150118ddc58d5d1c5a14508c48261d950c84119d04896754230143911261d950c48119442987564320124709225d950c480d3422a876534012462922a1d950c80516a44a9765432104188a2a5d950c840f82249a7654231046061229d950c409179818a756342103004a269d9508c407c9248a756431022fa48700c88604a40a80e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0x8d9d195d0cc9559c9d19490c4440261d950c8435eb049867524310d52912619d50c40b35a419865743102c6488625d9508c07549848976534120cd660a2559cd048319122c0540644450848a40a40e003e0e9) h3Z)
 (h3U 0x703654564156647726725212313400a8756324109d940a6195d0c84274c2189765342109d662225d950c4827518292112180a84444540920e003e089) (h3N h3Z
 (h3U 0x82ecaa0ca8cceec4846428662a152cea86421e17014c33a918a06ea84530eca86421c1a10c888a0c0548244450610a10e003e06a) h3Z))
 (h3U 0x3022ab9c232411baa1a29b2919090880452bb20811c48c0952eca80625112844c3b2a1081b2b60530eca84260ab180d43b2a09813ff44930eca64082c45114c3ab1900a3ab44312eca60248efca0c4bab2180943025112eac60284e38914c3ab20811b0024320621430520920c20e003e168) (h3N (h3N h3Z
 (h3U 0x28b01282a3b1a8ba3199230a189054bab21180eec44334cea64821d34a1602a0324222284490620980e003e04a) h3Z)
 (h3U 0xc1c519d95914d5108d884948504c0261d95008c682e089876540231ac7422a19d4c050b105048956743120b970a22559d04c82f84249876542310c4c92261d950c8431218892110580a84444508980e003e0e9) (h3N h3Z
 (h3U 0x80ac6a64ca2c8ae6624428180a824818910c180a84450608a80e003e00c) h3Z))))
 (h3U 0x506472267845473647365127514131320089567431203018122559d0c840c060298657341203014126195cd0840c050298657432102ff0926195d0c480bfc2298657432102fd08661d94d0840bba8498765341202eea0a619d4d0840bca4498675341202f290a25d950c840bc98489765431202f260a259d50c840bb94489675431202ee50a444506028a0980e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0xc1585d1d99518494dcc9890944c40225d94d0483436028a76534120d0141261d948d042814249876523140af108a25d58d0482884219876534120a6888a259d50c8433f94492112180a844a0608940e003e0e9) h3Z)
 (h3U 0xcea80a86ec0a86e2aca66e2c6242448112cea6802524b0244b3a9a081492c0530eca8602524a824c3b2a1881492a0530cea86421081224c33aa189042048530cae86420d2d124c32ba189034b44512eca68421080c244bb29a09042030512ace68420d2c9244ab39a09034b24522228421602a40a40e003e188) (h3N h3Z
 (h3U 0x3aa33a82a1a39b3b11908a190a85433a9218871ba0330eca84603c6d81452bb0a19075124534eac82605d4490c848850c140a44450640a40e003e08a) h3Z))
 (h3U 0xaec806c8ec0a86ea46ace4ca6424228112cea84602f3f0244b3aa1180bcec0512cea84602f36814c33aa190839849130cea86240b1d214c3ab219083b744930eac86240e9d1144bb29a1083c631112eca86420bb4c144ab3a189032024520628428602a40a20e003e148) (h3N (h3N h3Z
 (h3U 0xae848eac2cac26ce8268a46420130eca86421cc1814c3ab120986d830512eca86043bc4c0cc2bb1209872628512cea68241c88a0e01a0922228422520910940e003e0aa) h3Z)
 (h3U 0x1c594198150c99dd4d5c990c884c50261d950c843025049856734201c05086a59d4d0806f89448a67543210b8450a6995d0c8427a922c0522228301490890c80e003e0a9) (h3N h3Z
 (h3U 0x561706354655436432214321009a76534120f3580648444844a1121228310540908e003e02b) h3Z)))
 (h3U 0x18150150dc14d19c5599c8e1c9848c4490261d950c80544604987654302151180a61d9508c40e3424987654213038d08aa1d950c80524244a87654302149090a61d950c40942a41a87564231036c892a1d59084c0db22298756421033a688625d9508c413d98489765421304f660a259d508c4121144896754213048450a25d9508c40b692489765421302da48a80c888a0c21480e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x15915c0d959105ca09c58904c4c94225d9508c0753421a876534201da2922a1d58d080747a288976543201d9252225d950c483609428975643201d544a225d950c482f2922c0541244450602a10c80e003e0e9) h3Z)
 (h3U 0x1418d1d89d15894dd854504850cc802255d9008c6bfe088957630241afd422615d9008c6bed049856743120a910a261d950c842892889876543210a1062261d950c842a018492110580a42448540910e003e0e9) (h3N h3Z
 (h3U 0xace0a8e6c4cb06e4842866a842150eca86421e191144bb2a188178c28330eca86205d5c90e01a0521228304520920c40e003e06a) h3Z))
 (h3U 0x3023a9b9ac8c22a32932b1939091a080453b2a0190b7fc1114cea802651af024533aa0109c83c0514eca8042720a8444b2ba189046985112eac628411be124c3b2a19083d351130eca86421159414c3b2a190833449130eca86420f15224c3b2a19083f848530eca86420a91144c3b2a19082b744924220b01308540910e003e1a8) (h3N (h3N h3Z
 (h3U 0x232b83b02a329b2a9b18918910a044bb29920875cc0530cae68421d61144c3ab2189070344512eca86421c6ca44888830c180a90488608920e003e08a) h3Z)
 (h3U 0x505745073265617273161432231409867524310ce912261d584d083392849865714320ce68a225d948d0431e1448a67542031ae450625d580850f26921c0344241424604940c40e003e0c9) h3Z))))
 (h3U 0x39832a032a1a13c8c329c3a1bb42188910a8453b2a19008dbc0514eca8642036f00d4b3aa00990b0a1150eca8640217281543b2a190805ca0330cea8642034a244c3b2a18900b388530eca862042ce20c4b2ba08190b060930eac84602171814c3ab2118805c60350cae8462034912543ab209900b344550eac826042cd10cc3b2a190808930530eca86402224c0d433aa190805929130cea84620318a24c3b2a189005528530eca86204154a0d432ba19080c625130cae8462016492543ab2099005524550eac8260415490c84860a21280e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7560543036516775357164312122409867542310d46912619d50c482d0a429865743120bfe88a25d9490c4352184a0522228424602a40a40e003e089) h3Z)
 (h3U 0xa806ce40ace662cca8f08c22486a24130eca8620524610cc3b2a19084c860350cea68043315215433a9a0094ac48350eca86043015114c33a9a0092e744314eca86403314c2453b2a18814ac30314cea684030149244bb2a18812e7243812814888a0a40a40e003e148) (h3N h3Z
 (h3U 0x23b2b82b193a0ab9229192188b0543b291a00f77c0530eac68403daa814c3b2a190870628530eac86421b90914888a108580a904888a0c20e003e08a) h3Z))
 (h3U 0xca6e900a680c4e4ce2c6ec28242846a130eca64802de3014c3b2a118836aa0530eac84260b02114c3ab2190834784330eca86420dd5244c3b2a190837348512eca68420d0ca44c3b2a190831728512eca68420b78944c3b2a190829324522228301520890c20e003e148) (h3N (h3N h3Z
 (h3U 0xca66ea0a82462cec88422c864a130cae68421c5d124888890c180a90484608940e003e02a) h3Z)
 (h3U 0x159815019d0d91c5d455d0c508488c2619d50c842972489867541320aea912619d4c5082e2a248976543210bc86222559cc5082f0124c0521228428602a40a10e003e0a9) (h3N h3Z
 (h3U 0x45457626652463253134121009865723041f4248a8249089108580a844848c0c40e003e02b) h3Z)))
 (h3U 0x1185c1618dd8150d21895d21c90c94c484261d950c8413be04987654321039109261d590c4093142198675340214d292261d9508c051aa44986754203149090a61d590c048dda28a87564230127489261d59084c09da22987654321048c61261d950c8412a148987654321043a51261d950c840d59289876543210240492814888a0c05480e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0x191d4150099458d91da04cc844c914261d95048c2f24229876542130d43086a1d9504c82fe224a876541320d90512a1d94c4903619429876542310cc049261d95084c2e7122a1121228301504920c80e003e0e9) h3Z)
 (h3U 0x501736762654153512564241433200a965732401a7380a2959c8d0069c5028956734120a6f08a2559cd08429b4219867534210a6a90a25d950c8429a18291114180a84460520920e003e0c9) (h3N h3Z
 (h3U 0x232a2bb1298939b8b09a29118804c3b2a190874e60550eac86241ccd114c3b29209875b28512cea68043e10a0cc3ab118a071824530eca86043dbc90e01a0920a24430508940c40e003e0ca) h3Z))
 (h3U 0x4383129a01a2a330b98b92bb0892992054abb0a118467c2134ace264811a30254abb02118af5a2112cae64280ac2484c3ab091a02b190912cae62480e4640cc2bb190a03178a112aec24860d0e2244ab3989203b688330cea84621199184c33a9a10845332108980a88484520920e003e168) (h3N (h3N h3Z
 (h3U 0xc0a60a86ac8ee4c46c48246228a130eca86241bcb014c3b2a1890700a0930cae68241d25114888a108580a90488608940e003e06a) h3Z)
 (h3U 0x10195c8d9d94c9950d1c54c45490802a5d9508c432a5029876532140a6308a25d590c8429d4219876543210ca68a2259d50c8432b94292112180a82488610980e003e0a9) h3Z)))
 (h3U 0x6054823774552764674723636451321100a8756231403e7822a1d588c500f8604a9765231403e5442a1d58c8104c5d04987564213030f24261d5884d0084484896571234029f206615d88c500bcc4898576213401d51122559c48d00a344189675324103d88a2259d50c840f4a2489675234103d0512619d48d040f7930986754321033449211301504940c40e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x756776054326475337422546132109865732410d6c892a195d0c8430ba229876534210d46612619d4d0842ae924a0522222430602a41240e003e089) h3Z)
 (h3U 0xacec0a86026aceb04af04e6c4862248130eac8642138e144c3b2a19084c760950eca846032b1224c3b2a1180cd448350eac84602de1124c3b2a1180c5844312eca68421354a4453b2992084be28912eca84621330a144bb29a10845d25114eac648210f09244bb2a118848f24580a80c848a0a20c80e003e188) (h3N h3Z
 (h3U 0x1302a83213bb193b29a1a89188a04c3ab20190f1484350eca84063c3d20d4bb2a098177628352eac82605cfc90e02a0922228308520890c10e003e08a) h3Z))
 (h3U 0xc0a2ae906690e4ca8ca4c62a6844220114aec4806304702452bb12098410c0350eca8624103e80cc3b2a1900ad760530eca86240b6180cc3b29a1083e944930eac46280f81114c3ab2180931144330cea8624100ca14c33a9a010c0228330eca86240ce0914c3b2a189030924320a24430510940c20e003e188) (h3N (h3N h3Z
 (h3U 0xe0a048cac66cace6a8a2464228134eca06825cf0c2453b28990273f30314ace04827c0892608a2120a22302520884a40e003e06a) h3Z)
 (h3U 0x705636472554647286714352211309876542310c2720661d950c842c1b0298765431209f6c06a15d9048c305a22a856740123b88886619d508c42e6141a975632140bd448a6159d040ca9e921c0942221430510940c20e003e109) (h3N h3Z
 (h3U 0x630740562563326452121531409876543120f53812814818a10a180a90444620a20e003e02b) h3Z)))
 (h3U 0xe0ca864ca6b0e28ace8ce68a2486240150ace28604b8f01542b38a101ae2a0950ace28604b86814c2b3990a02e084512eca84620a8d414c3b2a10982b330930eca84620a80c14c3b2a09182d12a112eca86420b7ca24c3b2a19082c528524220b01490890940e003e148) (h3N (h3N (h3N h3Z
 (h3U 0x231abac3089292231a8912189804c3b2a0190edca0530cea86241b50a14c32b9a1086d925130cae86241b54914818910c180a824a0890c20e003e08a) h3Z)
 (h3U 0x761576605436552767434321342109876543201b4980a61d950c806d1d049876543201b4540a61d590c482cc2228976543210b20512259d4d0482b21429876543210a6c49261d950c4828092290312218301508940c40e003e109) (h3N h3Z
 (h3U 0x15cd4d9d091988c914c450840225d950c087cbb04a876523410f2c91300d0291114212282450640a08e003e04b) h3Z))
 (h3U 0xe8cac0a68a082e8c8e4a4ae264242c6130eca86421253014c3ab1a10849285130eac8624110a115433aa091831e48550cea84602ee520d432ba109832544550eac86204f3110c53ab2109848f30512cea6842124ca44533aa118844628540648444608a20980e003e148) (h3N (h3N h3Z
 (h3U 0x308231ab212a9a1338a921891880543ab19200edb44314eac46821cd891602a0324212284490620a80e003e04a) h3Z)
 (h3U 0x4653780720546446562472135112308a76521043d15812a1d948050f1bd088976534120beb0a225d94c5082e8c248976543210cc294261d9508c43442449876542310c484c225d950c8428a92892110580a88444610a10e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRLL : E19B.Tree :=
  h3N h3TLRLLL (h3U 0x80ca2e4eb30c6a906ecca8e864ce4246220134aec40286217044d2bb18902082c0534aec6248020b00d43ab09a0107ca0550eac268401f280cc33aa190808689112eca8642020e2144bb2a190088388330cae820641e18244bab2118085d60512eac8462017580cc3b2a091808950530eca8240622540d432ba190805845150cae8462013912543ab2190804344550eac8640210d10c4b3aa118807928912eca84620188a144bb2a118086228312cae846201dc92453ab2189006f24514eac862041bc90c84860940c40e003e2e6) h3TLRLLR

set_option maxRecDepth 100000 in
private def h3TLRLRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1515d98d5d1449c9451d850c88c40261d950c8434bd049867534210d2a9226195cd084302a288976541302b0060625d590c842951288957642310b364922595d0840e8e921c0322221430604a10a80e003e0e9) h3Z)
 (h3U 0x3b03241b933aa12c231a9b8911a288804c3b2a190840c60930eac82604fdd40cc3ab21180ae744930eac82604b8d10c4bb2a118841228912cea86240dc8a14532b9a100c5225112cae84620d80924532ba09903df24580a80c84860920c80e003e128) (h3N h3Z
 (h3U 0xc40a808c6c82c6e42ca2862644a150eca84621da91244bb29218874528912eac46821ca09250290914214301520908c40e003e06a) h3Z))
 (h3U 0x2831030c23229bba8b2a1abc218918904c3b2a1188330c0530eca84620cbe824c33aa19082cb4a130cea68420ab1244c3ab2190830d46130cae68240c711144bb29a09032b31112aec86240c9c9844ab39a10832424924220c28602a10a10e003e128) (h3N (h3N h3Z
 (h3U 0xc0860c0a8a8e62eea6a2468442c130eca86421bce8154bb2a1810ef151114cea84261bbca160192111182250444604940e003e06a) h3Z)
 (h3U 0x6753047126543162456534125321009a65713204a7f80a29d584c9028ae019876543012aeec12a1d590c806d7224a865723041b6c88a259d48d006df144909122182884a0608908e003e0c9) (h3N h3Z
 (h3U 0x25605475573134341723461209876543210f3f806824828a10a1812884888c0c08e003e02b) h3Z)))
 (h3U 0x1811d455e10dd20c99515a0984d4c884402295d890c050be028a5762431042b806a59d50048cffd08a87654321037b40661d950c480b8c48987654213035d10a61d950c0849344189657410233fec1261d5908c40deb01a8756413202e2892a1d59048c0d7222a87564032124c88661d950c840d0148a8765423103ce512a1d950840ccd94198756432103ce4a2a1d5908c40d0124987564120333648642430510940c10e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x6032548716734451533261453221008a75632410d33806a1d948d0434cd019876543201cb0c0a61d950c482e93019865731420ca488aa1d58c9006e82218967513420ca450a29d948d006e814190514214288488640920e003e109) h3Z)
 (h3U 0xce820a848ad30268ec2ca86ea646420114eca8640339b01453b2a19084e6c0350cae684031c2815432b9a108470a0330cea864031c1814c33aa190847060330eca68420f80c14c3b29a100be030330aec46820f80a14c2bb11a00be028330cae84620f80914c32ba1180be024322222430520921120e003e188) (h3N h3Z
 (h3U 0x32b98282a12bab3b10a0913198a04c3ab1a1086eb84912eca86241bd610e0291114180a90450608a20e003e04a) h3Z))
 (h3U 0x383181b2b02a1ab39b92b92b210908a044bb29920843188912eca84602f3a20cc3ab1a100c3c51150eac846030e51244b3a9a10842529114eca82640bc0a14532ba19083ba24580a48428602940c20e003e0e8) (h3N (h3N h3Z
 (h3U 0x8282b21933b2b389a1a91098a04c33aa1900f4888350cea86421c4d11604a0522218301520920a20e003e04a) h3Z)
 (h3U 0x15cdc18d1558c4958dc85048c8550261d590c8070dc28a876543210c3890aa1d590c806f2981a876543201b4c522a19d508c067d941a865734201c084a2a1d590c40af0921c0340a48444608a21180e003e0e9) (h3N h3Z
 (h3U 0x1414d91584dd8505194c8d0482619d4d040bd21418975634201f2e48700d0492110a14302508940c40e003e04b) h3Z))))
 (h3U 0x1814c51e1d1509d94c59d592114c8c84402a595c840d0a1604a96572104328980aa195c4810c7e510a8567210431f9422a195c8410c74504987562431025122225d58490c087484897562134022f20a615d908c4094450895762143021d112255d848d008bc429876521430286892619d4c904095188986753421021e61261d948d04095150987654321021e51210b01520920910e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x19cc414c1d155c859d8c950948c450261d58d0483575109876543210cd540a61d58c050b22422a876503412cea91229d950c84345150a876523401b76512a1d948c10725142a875623401c60492a1d588c1068f922c03212243085048c0c08e003e129) h3Z)
 (h3U 0x123382a831c3a431320c10ab98a8a1185433aa19084d6a0930cea648031d6124c33aa118848584550eca684031cd144c3b2992084ac30930eca86403290c0d433a9a1084d529150cea84603300a0cc3b29a100c5225150cea64820d54924c3b2a1900b1024380644450604a41220e003e168) (h3N h3Z
 (h3U 0x1ab392a3b1b929b930a1218a88054bb292180f73a0530eca84261db898490882c0542248444620a20e003e04a) h3Z))
 (h3U 0x242b033a9129bb222b21ab12091988804d3ab0a0193adc0952cae80624e5a844c3ab21081b2760530cae84260e9d80cc2bb21018bac48530aec84026ead20cc3ab20811b8e30312ace86024e34944c32ba08193a324520a284215108c0a20e003e128) (h3N (h3N h3Z
 (h3U 0x3092b182a32b1b93222989219084c33a9218872d44912eca84621ba8924888890c180a90484608a40e003e04a) h3Z)
 (h3U 0x1880d5d141d919d855d0584d1484c82619d50c842cb2489867542310abe912619d50840e79a419876534210b348a26195d0480eeaa218976542310bfa612259d4d0842fd928a0322221424604a40a80e003e0e9) (h3N h3Z
 (h3U 0x5635476525665314224313100a867524310f3940a40c50850c0542248444640a20e003e02b) h3Z)))
 (h3U 0x50432768846376543257462575212113009a657013423158426995c40d08c56088a567102435038126995c0490cf9d109a657102433e742225d5908c40c1c90897562431030722261d58c90412948498576431202c5142615d8d0480b1448987653421033094261d950c840cc24898765312403f68c261d944c900fda289876521340506892619d490c40fe99098675423103fa62210b01504510910e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x14191411585d08d8de08448d0c8542619d4d080768a48a867541302d9e906a1d94d0842d32289876543201ce688629d950c483691828a76534201d4a4a225d950c84351122c0540644444608a40a80e003e0e9) h3Z)
 (h3U 0x180d415015c99511589d91084c844c261d950c842b96109856742103a9f0c2a1d94c1086b7a848a67521034ada506255d8810c687124a1120a22302490884c80e003e0a9) (h3N h3Z
 (h3U 0x318282b23092b3c091a1288919a04c3b29a10876184550eca86403d8510e04a0322228302520920c20e003e04a) h3Z))
 (h3U 0x32302a2039b2c12ba38a90c3190a89184c2bb2188147d88350eca860431ed414c2b39a00947645150ace860431b91144bab2190847c30912cea862410bca444b3aa19082fa28912cae682411889444b2ba190843e24981281488860c05280e003e128) (h3N (h3N h3Z
 (h3U 0x132b982a3b39b09b921ab0910a054bb2a1900f3f60352eca80643bf51254bb2980926f044334eca82407d2890e02a1120618290490608a20e003e08a) h3Z)
 (h3U 0x576465576452763146233422311009876543210ce380a61d95084c3396019875631240cdd08a61d59008c696421a876542130cd890aa1d95080c690a419a76541302c6050669d5904c0ab7121a0922228308520890c10e003e109) h3Z))))
 (h3U 0x3a3129c0a3b2acb421bb142993a138918804c2b3810a18a0c2130ace40286283044c2b3908218a0c0930ace42086352884c2b3890218d4a1130ace204863528244bab2109804c92112eac482601324444bab10a1804c90912aec864202762844abb1a10809d89112aec648202762244b3a921880c952112cea846203254444b3aa19080c950912eca486202e92844bb2a11880ba49112eca864202e92244bb2a190806b32112eca684201acc444bb29920806b30930eca48620358984c3b2a11880d625130eca8642035892421602888a10e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1551cd99d495051cd5885048c48c0225d950c843536019876532410cd891261d950840f342419875632410d1c89261d590840f03a218976532410c8451225d950840f221418975632410c7649225d590840ef1921a1121228422604a20c80e003e129) h3Z)
 (h3U 0xca6e900a408c6e6c8cef0c24242864a130eca648032b3014c3b2a11884aea0530eca86240b96114c3b2a190840484330eca684210e1144c3b2a190832344512eca684212fca444b3aa19084a828512eca68420f94944c3b2a190830724522228301520910c20e003e148) (h3N h3Z
 (h3U 0x6c4ae88ecce46a68e28a642240150aec80463d7284542bb21018ee5a0930ace82641c6e124c3b2a190875531130eca86421db8c2490882c0541244450508980e003e0aa) h3Z))
 (h3U 0x28123c1b3390b3c232b191a38a18a90054ab38a118372c0952ace28460b528844b2ba10982dc92130eac24860a46424c32b990a02a090330aec24860cfa224c2b3990a031688330cea86420db0c84c33a9a10835730508980a884a0520920e003e128) (h3N (h3N h3Z
 (h3U 0xe46ac0a68ece6ace882a468224130eca64821c4b014908890a180a844908c0c10e003e02a) h3Z)
 (h3U 0x1949c15d81515d0d599d0cc508c448261d950c842f0e049875641320bc109261d950c482ef421a867534210bb8922a595d0c84282128a0522228301520888a20e003e0a9) (h3N h3Z
 (h3U 0x11954dd9c519914c8450c89402619d4c9007d1d029856743120f4448a40c48860c0544242448640a20e003e04b) h3Z)))
 (h3U 0x6245837362580451784681736211423509a567034214618422959c490c117e088a567124304e34422595cc49009849089657142302632226195cc8500d1c81895673124044f1422559c508c114c4898567321404ab106259d48d040f529098765243103dca22259d48d04105a829867523410470942259d490c4132a4898675234104e090a25d948d040ee99089765234104de60a11301448510940e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x158d85581159549d205c8904c904c261d950c84363e019876502413bc509261d9408c5304421a876520143bc488aa1d94804d304221a967503412d8c512259d4c050b631429a76532401b9849229d948c106e6122a1120a28310508920c08e003e129) h3Z)
 (h3U 0x6572054605345647536744312311209876543210a49842615d90c40a8c4309857614302a390a2a1d94c508290a84a957614203a264a22959cc508287924a0320a22302490884c80e003e0c9) (h3N h3Z
 (h3U 0x8c6ac6e86cec8e64aa48624220130eca86403ddd10c4b3a91a0878528512eca46821b9891602a0321228428510910c80e003e06a) h3Z))
 (h3U 0xa4e8ae6ced086c8aca2624e2682440130eca8602517f024c3b2a188145fc0530eca8602517a824c3b2a188145ea0530cea86420bc5224c33aa18902f148530cae86420d39124c32ba189034e44512eca6842105cc244bb29a09041730512aec68420ef49244abb1a0903bd24522220c30602a40a40e003e188) (h3N (h3N h3Z
 (h3U 0xca8c8a0a8cae6ca6e624624428112eac86241be70244bab218906f5c0530eac86241c19114888830c180a90490608920e003e06a) h3Z)
 (h3U 0x180955cd8151d495d9d908d048504c261d950c84326e019857602431c6b092a1d5880d071aa229a76513042c9460a299d4c500b25144a1124221310508920908e003e0a9) (h3N h3Z
 (h3U 0x80a6ca4cc6448a6262a428180a824818a10a180a90448620a10e003e00c) h3Z))))
 (h3U 0x1c151814d00d51d9c4959d48d85c4c8850261d950c840ede0298576341203b510aa1d94d0840db288a87654321026aa0a61d950c804e7281a86573142026c88aa195cc5008e7a2198765432102cc64261d58d0840b798898765421302a460a619d4d0840be94898675421301f650a6159d0c840d3130896573214032a48a80c84850c11280e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x74554536298265416651132132400a856740123c2d4126159d0048f595029876543120aa060a619d50c843329489867543210a9a5126159d0c482eb1289856743210ab04926195d0c4829292291114210b01508909180e003e109) h3Z)
 (h3U 0x6e28ceec0a868c4e6b0ea4c4a82642130eca8642138700cc33aa1810b8384530cea86204e0a10d43b2a1900b8344950eca86024e0910cc3b2a18094aa30330cea680252a8a0cc3b2a188135f24341244450604a41240e003e108) (h3N h3Z
 (h3U 0x118281ba2931bab293a2b09188a0453b29a100f7b29134eac86043dec98601a0521214304504940c08e003e04a) h3Z))
 (h3U 0x3ab20b1baa02a1abbb2b98b190910a04d3b291820bb5c0934cea24806fc3014d3b2891a0315c0350eac86240b4280cc3ab1a10838f84930eac68240f66114c3b2a18092ff84330eca68240ff980d43b29a09040348550eca8602500920c53b2a1900b3a24322228290450608a20e003e168) (h3N (h3N h3Z
 (h3U 0x4ec0a60a8ec6a2ea6c86ac24428152eca86403cf180d4bab180926f544334eca82407ceca0e02a1120628290490608920e003e06a) h3Z)
 (h3U 0x181500d158a1d99d0905d4c845490c261d59048c2ca421a876532410c20912a5d94c9042bf1448975634210a984a2a5d58c9042c7924a05212243015048c0c80e003e0a9) (h3N h3Z
 (h3U 0x1151d8d498d09594904cc84402a1d94c9043d3941a875642310f1e48700d0290914214290488888c40e003e04b) h3Z)))
 (h3U 0xc08e6ae0a842ca4ac8d0eeca2462846114cae68240aa702453ab219082a8c0514cae68420a9e8444b2b989202a684512eca82640a954244bb2a09902a24a130eca86420a81224c3b2a19082a148530eca86240a90a84c3b2a11882a329124220b01450608920e003e148) (h3N (h3N (h3N h3Z
 (h3U 0xc0a8ae4a622a84c8c6462862c40130eac64821b5e8144b3a9a1086d629112cea86421b54a14818a10a180a82488610980e003e06a) h3Z)
 (h3U 0x180d01514dd0448d9d5c994848c590261d95048c2ced049876541320b3940a61d94d0842cc2289867543120a9050a25d58d0842bb9289876543210ac249225d590c482c512290312218301504910c80e003e0e9) (h3N h3Z
 (h3U 0x18c15019d91598955084c8450c261d950c843cae04a865734210f28892814818910c180a90484610940e003e04b) h3Z))
 (h3U 0x201343a9ab9b429ba329213289089a004d2bb09920441c2134aec46280f3702452bb118a048ea1112cae2648106a4444b2b90a182ab90930cae26480e5a40c4abb209184348a112aec42680c9a224c2b38992033488330cea68420ef94244b3aa118848d46108980a48320508920e003e168) (h3N (h3N h3Z
 (h3U 0x33931882a30b1a3a2a89922989044bab12180f4bc0512eac48603b6e814c32b9a10873444512eca86421bf0a14888a108580a90488610940e003e08a) h3Z)
 (h3U 0x6571054248736475636152433121009a56742130d09806a1d94d0842ccd019876534201ab6c0a61d94d0482ae3019876513420c4a50aa19d48d007111419875634120bda48aa195cc9006db12190514214290490890c20e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRLRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x631646457235747375315423121009876543210d3942261d950c843485029867534120d3712229d95048c3431828a76540231c7060661d590c4828212898756421309ea48a255d90c4828a121c0321218304510908a80e003e109) h3Z)
 (h3U 0x1004ace866c28ea2e84c6eca424a8620134eca86024d87024d3b2a1881361c0552cea86024d868254b3aa1881361a0512eac64820ae24244bab190a02b890530aec64820ae2224c2bb190a02b888512eca86240db51244bb2a190836d44530cea86240db4924c33aa190836d24508580a884a0640a40e003e188) (h3N h3Z
 (h3U 0xb032a39b129a3bb112298992084c3b2a190876cc0330eca86421b7cc0cc2bb2190875e28330ace68421d7890d0290912218304504941140e003e08a) h3Z))
 (h3U 0x301a8b82a3239ab90b9b1432211188a8543b299200b55c0550eca64802d52814c33aa189034084530eca86420d1210cc33aa19082be45130cea86420a51114c3b2a190834331112eca86420cf8c14c33aa190835228524224301508940920e003e128) (h3N (h3N h3Z
 (h3U 0x101bb2832a92a13aa3a0a1889930453b2a1018f08c0914eac60483c1e8444bab18a1070684930eca86421bd922490882c0541228308540910e003e08a) h3Z)
 (h3U 0x18151520dc9d8d4d914d584c8850402a19d4508c2a250198765420319d2c1225d5908c06a2b029875643210ba0892299d508c42d69448a67523041b6850a299d49004eda94190914211281490620980e003e0e9) (h3N h3Z
 (h3U 0x705643555465236212341134008976534120f3508644450602a4122222308508940e003e02b) h3Z)))
 (h3U 0x60544587387392156462435764131212008a7654321049b806a59d50048ce8d08a87654321026540661d95080c4ea3049876542301368c0a61d9504c809a301986573214049888a61d950c08525a21987654231039861261d95084c0ca1829876543012220606619d4d0480ba9489867542310408512619d50c048ac941986573421033e4a26159cc85008d122986574210320248648442848a21280e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x101c815da14d44915855d0d845088c261d5908c435f508a875642310d7340661d590c482c3c2898756430219f5086a1d95008c709a419876543210cbc52261d950480f2b1419875643210d024a2a1d590840f1b121c05212283045108c0c10e003e129) h3Z)
 (h3U 0x1c94559814d1d94ddd91504c8d048261d9504c827d60298765412309f341261d590c8427b22898765431209e288a25d950c8427714489756341209e84a225d590c8427492490312218301508940c10e003e0e9) (h3N h3Z
 (h3U 0x32ba1a1ab9b232b0a108a91a100543b291a08782a0530cae84261c72114c32ba190872984330cea68241e04a14888a0c0541244450610980e003e08a) h3Z))
 (h3U 0x30229a42bbb42921a33129a389910880543ab20099416a1130cae42068d15824c3ab10a01b1c60530eac42860c9180d42bb18a103ff48950cea62048eed20cc3ab1a00933a31130eac60284c28c14c3ab1810a38d30330cae608250c0924c32b98120b92245212214215208a0a80e003e168) (h3N (h3N h3Z
 (h3U 0xe2cac0a688eea6e48a46268c42150eca68421cca814c3b2992086ea28530eac46821cb4914888a109180a824908c0c20e003e06a) h3Z)
 (h3U 0x7026050465342767437624312131509876543210c7b42261d950c8431e5019867534210c77122619d50c806f1c41a876541230c6888625d9504c0b1b9818967543120c544a2a15d90c08687921c0920a18302510940a20e003e109) (h3N h3Z
 (h3U 0x80aacca6c6aa86246244281812814888830c180a90484610940e003e00c) h3Z))))
 (h3U 0x40157665837378425762654564332121009a5672130435b80a6959c84d00d6e01a9567410322c3412a15d908c0476502a8576423101d9406615d8c9040afc24986574321029908a6195d0c804a6421986754320134ec0a619d50c840d3b01a876534210364a0aa1d94d0804d9281a86754321034050aa19d50c804d0141985764231033a492695d8d0480a29229a5763410228a486484484888c0c40e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x245367605437571676141453213209867543210c06922619d50840eab2419865734210b368a26159cc9043312249876543102bb288625d9508c43499848965734210cc64a22559cc904341124a0322222422604a40a80e003e109) h3Z)
 (h3U 0xa8ec6c6e4ae8c68aa24a30c2428460112cea604832bf0444b3a98120cd8c0914cea2068530a8444b3aa189029585112cea62840afe124c3b2a10984b051130eca826413654244bb2a190848a46130eca86420e91144c3b2a19083f044930eca86241194984c3b2a19083c125124220b01484608a20e003e188) (h3N h3Z
 (h3U 0x2a302a0193a8bb3a3118b110a298543b2a190878360950cea84621d152254b3aa190873d48334eac46821e0892602a0321228288460608a40e003e08a) h3Z))
 (h3U 0xc04aae906c70e84a84aea8c46824220114aec82064f630254bb2a0190bd3a1130eca84206b2d814c3b2a109839f60350eac82640eed124c3ab19020bac44512eca62084ebca14c33aa0811bbf28312eac86024e489444bb2980a130524520a28421520920c20e003e148) (h3N (h3N h3Z
 (h3U 0x82eae0ca6c68ca8eca64284642130cea46821c70a249089109180a884a0888c10e003e02a) h3Z)
 (h3U 0x6051054647354623767212432311509876541230c1141261d9504c8303d029876534210c008a225d94d0482bc94898675431209dc50a25d590c842d81289876543210bea49261d950c482dc12291110618301504910c80e003e109) (h3N h3Z
 (h3U 0x18c15018d8c998d51448c845502a1d9490c43ca2448975624301f4e492814848830a180a90444620a80e003e04b) h3Z)))
 (h3U 0x19d0159dd814d150591d492049cc8448c261d950c4094448898765401324ef20a6195d0c08531c28986574013239308aa19d504c0944244a8675410324ee90aa159d00c8531a24a85674103239288a69d95008c519982a9765401234bc606299d5080c51994289675410234bc50661d95084c108922987654210342448700d048a0c21480e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0x1d8150c8d951d4e05c4d20485148d8225d9490c07646029876523401d9140a61d95084c276c228976542130cb48c261d9508c4324a229876541230cb44c225d950c8432492292110580a88488610a40e003e0e9) h3Z)
 (h3U 0x4051586605437525617233262131409876543210b13812619d50c806c2c41a865743201aba892a19d50c84295222a0522218301520920a20e003e089) (h3N h3Z
 (h3U 0x181510d859d45950c8544c89002a19d50c807c85029875634120f1c48a44441860c0542242450640a20e003e04b) h3Z))
 (h3U 0x2ab2398323a9328c13a28c39a0909184c3b2a1908487c0330eca4682120d224c33a9188247f48330eac846211e5184c3ab1920846b44930eac46802df910cc3b2a190842932130eca46208bf0c0cc3b291a0844328930eca264090fca0cc3ab2118840b26130eac46820f3c924c3ab11a00b2f24342242450844c09440e003e1a8) (h3N (h3N h3Z
 (h3U 0x3182a20131bb1a3bb1a8921908a8542bb1a010f5d49130eac84261d4cc14c2b3a18906e525112cae82461cd49150491110a10b01520890a80e003e08a) h3Z)
 (h3U 0x4765036716543477344563125221009a75621403c4f80a29d58850c27f601a8765342109ff40661d9490c42e03019875632410b7a88625d94c9042df141921112142884a0610910e003e0c9) h3Z))))
 (h3U 0x182b8b302a021432b943141bab3a1c120988543b2a19080e2a2130eca86240382824c3b2a19080e0a0530eca86420342284c3b2a11880b788930eca842602de214c3ab219080d086130eac846202de124c3ab210980b784550eca6482037122543b2990a00dc48550eac6482037112543ab190a00dc44552eca4860237cc254bb2920188df30550eca48206384c0cc3b2a19080a02a130eca8642027ca24c3b2a189009f28530eca862042d8a0cc3ab219080a026130eac8642027c924c3ab2189009f24530eac862042d890e01910c21480e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x15cd958150d8dd1c9c91908c48454261d94d080754c84a865743210cc688aa19d50c8072f9419856743210d3e49269d58d080680121c0340a24430520910c40e003e0a9) h3Z)
 (h3U 0x39ab30229029b32b8a9b40b92090992044bb2a19084cbc2112eca82640be6184c3b2a19082fc84330eca826412b528543b2899204a648530eca82640da5184c3b289a1047744950eac26480f2911453b2989204c028512eca428611e092453ab1892043a24542241444602a20c80e003e168) (h3N h3Z
 (h3U 0xa86cc0a8c84eae4a2648c4a226130eca86421df7024c3b2a190876a44930eac68043de110d0192110a14302510940c20e003e06a) h3Z))
 (h3U 0x323a82a031c3928a33a1340a189091a84c33aa1908388a0530ace86420e05144c2bb2118837a44930eca86420bc8c44c33aa118832c28930cea84620b00a14c3b2a190834a25130eca84620ca0924c3b2a118831d24521224430602a09280e003e128) (h3N (h3N h3Z
 (h3U 0x3082b2232b191b092291aa09908054abb19200f1a48314eca48621c78c1602a0322228290448510940e003e04a) h3Z)
 (h3U 0x1921415c495d8d509199c44c8d0840229d948d04278601a875632410b1940625d94d0806f4b028976534120b16c06a1d94c4902f6a429876523410b6e9062595c8d042f612192112211284460620a20e003e0e9) (h3N h3Z
 (h3U 0x18d881505991c4c9485050cc943014888a109180a90490610a10e003e00b) h3Z)))
 (h3U 0x5864921736547365162354723523141009a756423103a581269d5908c409e6029a756423104eb42269d5908c40dbd0289567413204172222559d08c40f548289567423103f72062595cc8500d8c44896573241025310a2595c84d009544198675213404070a2619d48c500b842498675243102af08a619d44c900ac42198756423104d889261d5908c4126a2289675432104f250980a90490610980e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x1d098141590dd45921cc584d490c48261d9508c4366d029876541320d2b09261d94c4902c3422a876542310d1a892a19d5084c3611419a76531240a9848aa5d950408e8f921c0322228308520908c20e003e0e9) h3Z)
 (h3U 0x7054326567436426345713121542009876521430aad40a61d950c842a82309876534210a9a8a261d94d08428f1489867543120aa850a25d590c842a29308975634210a744a261d950c8429f12291114210b01504910c20e003e109) (h3N h3Z
 (h3U 0x3382a031ba13b0ba11a2919188a84c3ab2109874784350eca82641d21224c3b2a118878828930eac84621e0c92602a11212283015108c0c10e003e08a) h3Z))
 (h3U 0xc0840a8ea508c64acc2ec62e26a2648130eca860251d3024c3b2a1881474c0530eca860251ca824c3b2a1881472a0530eac864211bd124c3ab2189046f44530eca68420e60c24c3b29a09039830530cea86420b5ca24c33aa18902d728530cea68420f70924c33a9a0903dc24522220c30602a41240e003e188) (h3N (h3N h3Z
 (h3U 0x31a18b82a0939b433a8913298a044bab1a108708c0530eca86241c22824818a10a180a90488620910e003e04a) h3Z)
 (h3U 0x18dd415014994dd9cdd949084c4850261d950c843326019857642301bb3086a1d94c508300a24a857640321a9c886a5d9508c432f184a976542301cac606699d5080c6e6141a1120a22302510940980e003e0e9) h3Z)))
 (h3U 0x68751404357257643386465673132211008a5671230440780a2959c48d0101e01a976514032345412a19d490c0496502a86752431025940661d94d084102c84987653421040920a61d94d08050248198576342012eec0a615d8d0840bbb01a8657431203cc88aa195d0c408f32218a675431203ce50a299d50c408f39419a7652341033a4926959d0c480899229a5674310222648624430510910c80e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6205420567357631727614153132409876542310d7580661d94d04835a228a857640132c2c88661d950480ec01819867534210cdc522619d50480e961419867543210c804a261d590c8071a921a0922221430604a11280e003e109) h3Z)
 (h3U 0xc08a712e24aca8a6c6c2e4a86482240152eca862413930454bb2a109847aa0952cea84620e1e814c2bb118a046690930aec46280dbe40cc3ab2099046389130eac84621236214c3ab2099044888312eca426812321444bb29209840184912eca48620efa1144bb28a1183ad84330eac62841388924c33aa10984d7244c0541244460620a80e003e1c8) (h3N h3Z
 (h3U 0x382b2c39a312b893b1a921208984c3b2a1908713a0350eac86025c2940c4b3a9a0816f928312cae86205c1090e04911142113024908c0c20e003e08a) h3Z))
 (h3U 0xec84a8ca8b0c6aece6c4a286224640130cae8642109f014c32b9a108426a0930cae86421096814c32b9920842484930cae86240cb2114c32ba19083c684330cea862410692144bb29a09041530512cea8642107ca244b3a9a09041e285222283015088c0940e003e148) (h3N (h3N h3Z
 (h3U 0x3012a38b22a2b1ba991a0992890044b3a9a090743c0912cea68241d13014c3b29a1086e444930eca68241c55114908830a180a884a0610a10e003e08a) h3Z)
 (h3U 0x643552439874166536312151342009876542301c2d412619d508c070ad029875643120c0062261d950c4828b1829867543210bae512619d50c482fb9429865743210b304a26159d0c8427892492112210b01508941110e003e109) (h3N h3Z
 (h3U 0x1cd810d595cc988d09448c5450261d950c483d5d049865732410f4049300c888a1089812904888a0c08e003e04b) h3Z)))
 (h3U 0x31ab2a3a9b3a2920939ba308a11188044bb2a1180af690330cea68402b6924543b299200ae748950eac84602b091244b3a9a1082f329114eca82640bbca144b2ba18902eb24580a28428602a40c20e003e0e8) (h3N (h3N (h3N h3Z
 (h3U 0x10b2b029b22b9a2b3a28991a0904c3b2a19086e2c1130eca86403b71144c3b2a00996df44530eca84261b749150490310a18301508940c40e003e08a) h3Z)
 (h3U 0x565725674354471214734132132009876532410a5c91261d58d0482c42289875631420aea89225d94c9042cf1448975634120b4a4a225d58c5082d0924c0521224430602a40c10e003e0c9) (h3N h3Z
 (h3U 0x650540674746436432132112508976542301f30512814888a108580a84484640940e003e02b) h3Z))
 (h3U 0x32b9a2a1b3ba2aa31a113b190909880453ab2009932dc1114eac80264f2701453ab20118c8fa1114eac802652628244bab218902a685112eac826410821244bab2091839e84512eca82460c6d2444bb2a19083b348512eca82460e511444bb2a19083db44530eca82641110a44c3b2a189049728924220b01508608980e003e1a8) (h3N (h3N h3Z
 (h3U 0x2bb2b832193321b9099212098a8543b292180f69c0530eca68403d82814c3b2a190875828530eac86421b58914888a108580a90490890c20e003e08a) h3Z)
 (h3U 0x19515915cd945d88c9c508c450c80261d94d084347d029875643120ac108aa1d94d084346a429876543120ca850a25d94d040b2e1419875643120afc48a25d58d040abe921c03212243045108c0c80e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRLR : E19B.Tree :=
  h3N h3TLRLRL (h3U 0x8e4ad00eb064cc0a864e2a62b0cce662248112cae624802c70444b2b990a00b1c0912cae624802e28444b2b990a00b8a0930cea6842017e244c33a9920805f88930cea864202ba20cc3ab2109809e52112cae6428023d4444b2b9892008f50912cae6428015d2844b2b990a004249112cae62480109224c32b990a009645130cae624802591244b2ba10980a532112eac6428025cc444bab1892009730912cae8426016ca844b2b990a004629112cae62480118a2482860c04910e003e2a6) h3TLRLRR

set_option maxRecDepth 100000 in
private def h3TLRL : E19B.Tree :=
  h3N h3TLRLL (h3U 0x204176583895746549836271823657451312008a657210340718422995c480d01c6088a657102340718122995c8410c1d60289657021430734422595c8050c1cd08896572104307341261d950c8400c490987653421003122261d94c90400c484987654321004f20a619d50c8400c4509867534210031122619d4c90400c444986754321004f10a259d450c800b290896754132002ca22259d50c4800b2848967543210052a0a25d9450c800b250897654132002c92225d950c4800b244897654321005290a61d95084c01fa30987652413007e8a261d94850c01fa249867514320064642619d504c8019188986754312006461261d9450c8019150987654132006452261d950c48019144842c04910e003e405) h3TLRLR

set_option maxRecDepth 100000 in
private def h3TLRRLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x101c814158dc58d915d85054c90c482a19d4d0807025029867534120d2710aa195d0c843192228a76534210b7460a29d94d08073b1818965743120b1a48a2559cd0806f5121c0324212304510940a40e003e0e9) h3Z)
 (h3U 0xc0828f06aea70c4a864cc8266a44220114aec8260527b01452bb2099049ec0350eca64802dd681543b299208375a0330eca6480306d814c3b29920841b60350eca64820ef111543b299200bbc44330eca84620f00a14c3b2a1180bc028330eca64820cf0914c3b299200b3c24321228428520910c40e003e188) (h3N h3Z
 (h3U 0x2a3231ba8b1a8939309219298804c3b2a1908730a0912eac48621d2cc24c3b2a18816f230312aec86205bf4a0e0191114211302520910940e003e08a) h3Z))
 (h3U 0x8e6cb00ae42a86ca8e86c4e8246c420114cae86240b1b00d4bb2a0811b1ba0912eac62840c66124c3b29900a30a84312eca60284c618444b3a92081b1660550eac68420c0d14543ab1892030044550eac60428c1110c533a9882132228520a24290488604980e003e148) (h3N (h3N h3Z
 (h3U 0xc0a80c0a6c4aa6e4ac462826428150cea68241bb68244ab3921886ec84914eca86421ba4c0e0192110981284450520980e003e06a) h3Z)
 (h3U 0x1159c19c48dd91d49158504c8d4840269d94d048288e01a965741302a1140a25d94d004ad8b049867534201b6c91229d59080c6db92292112212282460620a08e003e0a9) (h3N h3Z
 (h3U 0x5665724613536443213542100a867532041f3650a8249088308980a844908c0c40e003e02b) h3Z)))
 (h3U 0x141059e0d1c9a1950c95dcd9514c8c484026959c050c8e1e109a567104323878222959c4108d00e029a6570142341d4426995c4108d07508897564213034324225d58904c0d0c88987563214034520a615d90c480a5c509857634120297122255d8c8500af442987653421025494261d950c8409524898765432102e890a619d4c49010ba30986751324042e8a2619d4d08410b190986754321042c62210b01508510910e003e247) (h3N (h3N (h3N h3Z
 (h3U 0xd815816109dcc55885d8d144848d0261d950c8435dd089856732410d6a89261d9508c43501849876543102a44606619d4d0843499489867543102c8850661d590c842fb1289867542310c0a492619d508c06e2121c0324222422604a21280e003e129) h3Z)
 (h3U 0xce860a8e068cac62e4d0ca244a22468130eca86403397014c3b2a19084e5c0330cea824611ae114c33aa0901c6b84350eca842611ad11543b2a1081c6b44330eca864212dcc14c3b2a1900cb730350cea846212dca15433aa1180cb728330eca86420f74914c3b2a1900bdd24341244450610a41220e003e188) (h3N h3Z
 (h3U 0x3883302a1b92a8b3b1a1929098a04c3b29a10872730530cea86421baca160290914214301520920920e003e04a) h3Z))
 (h3U 0x2b23932a3a431a9220ab8a9898991005433aa1180c39c0550cea84603096814c3ab2189031d84530cae86420ede10cc33aa190843849130cea864210dd2144bb2a190843630512cea8642107c9444b3aa190829e245222283015088c0a20e003e128) (h3N (h3N h3Z
 (h3U 0xce08a08ace4468e6a268a44622c130eca86421d23024c3b29a10873244930eac86025c2510d0190512218302510940c20e003e06a) h3Z)
 (h3U 0x6705404673541667212731234231509865743210c308a26195d0804f0b2219876532410bf8612619d50c842d11489867543210a4e4a2615d908c42fd124a0322221430604a41220e003e0c9) (h3N h3Z
 (h3U 0x36554663751764135424221008a67542301f3048700d0290914214282488640a40e003e02b) h3Z))))
 (h3U 0x64057207543753861635658723613212409a56712340249806a159cc810478d04a9576124031d740aa15d8850c072d0198765413202350926159d008c482421896754021322ec22619d50c8408ab01a87654310225ca06259d50c48097948a96753214023650aa19d5084c081141a9567341202224a261d5908c40899248a675402311fe48644450488888c80e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x560540253736837675633421121409867543210d5b10661d950c8431eb029876542130a5ec06a15d8c49033ca22a856740123bbe886a5d9500c4b451819a76532140c4048aa15d90c08687121c0942241430510940a20e003e109) h3Z)
 (h3U 0x39b2b02298328bb391a943a8a10909a04c3b29a1084cfc1112eac864210aa184c3ab1a10842885150eca482612c524543b298a104a248930eca402872a520d43b29209835c45150eac62840cb5124c3ab100a1c4f44314eca86421350a8453b291a084cc28914eac8642116098453ab11a0848f24940642442604a40c40e003e1a8) (h3N h3Z
 (h3U 0xce06c0a8ae4eace4a2a68442826130eac86241dfa1454bb2a109877630330cea86421c0890e01a0521228304520888a40e003e06a) h3Z))
 (h3U 0xe0c4a88cb04a6eca8684e48a2626420114cae86420a7f00d433a8a101b91a0550cea48260ac280cc3b2a1900b9290330ace82046e31824c2bb211882c360352ace48620e4112542b39a00938d44334cea46280e3ca1452bb2188138e28311218282490640940e003e148) (h3N (h3N h3Z
 (h3U 0x2b3981302a32b12aa30a11a0909844bb29920872ac0530cae68421c19144c3ab2189072044512cea86421ca4a44888830c180a844a0608920e003e08a) h3Z)
 (h3U 0x6054054654735272676533122131409875631420bf140a6195d0c842fba309876534210bea622255d90c842981508957634210b14522619d50c4827414292110614301504910920e003e0c9) (h3N h3Z
 (h3U 0x1895815055d89d8d1d4448cc903014888890c180a90490610a10e003e00b) h3Z)))
 (h3U 0x73546573146054337286531725122614089675401323e3822259d5040c8f8e04896754103250380a259d5004c8f950889675410323e54126159d0c480c6c28985674132031b0926159d084c128c22896754132031ca22259d50c480c728489675432104a4a0a259d504c80fca4889675431203f2912619d504c80f298898675431203ca612619d504c80bc12898675431202f049240c506028c0a10e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x118815cd9219461161c584d490c48261d94d084368d029876543120b2f08aa1d94d084335a228967534120d8650a25d94d040b681419876543120b1e48a25d94d040b3b121c0321224304510940c80e003e0e9) h3Z)
 (h3U 0x1d8150c994115d9155dd9048d0448c2a15d8d0842b56029a57624301ad34126159cc8502b44228976543210a16a0a61d950c4829f98492110580a48448508940e003e0a9) (h3N h3Z
 (h3U 0xac6ceca882ac45028e82464a260130eca80247d1e18543b289a0171444914eca24807e34a254bb2a180977c26130eca46803cfc92601a0521224308504940c08e003e0aa) h3Z))
 (h3U 0xac0a8ca90e642ea904eea2c6824246130eca864031f6814c33a9a10847449130cea842611b1214c32ba189047a44512eac684210b4c444bb2a10982f630512eca84206bdcc0c4b3a9a10845e29112cea84260f38a144b3aa1081bcf28312cae862410289144b2ba188140b24380642450850c11480e003e188) (h3N (h3N h3Z
 (h3U 0x3a028241b122938abb1b291208984c3ab118a071250530aec86241d58a1604911142113014908c0c20e003e04a) h3Z)
 (h3U 0x1019d49d60d9591494d09c4c84d0402299d500c4ad0e088a67540312cd980a299d500c4b35d088957643210a4b0a261d9508c4325a889876543210cbaa0a61d950c8428622892110580a44308540910e003e0e9) h3Z))))
 (h3U 0x2428bb03ac319311aa39aa2411a3b09188804d2bb1082187bc0934aec428061ef014d2bb10a1807bc0350eac2806422e82543ab0a18108ba0550eac2864022e80c4bb29a10808688912eca6824021a2144bb29a08108688312eac6804215d8244bab1a10085760512eac6842015d80d43b2a190808750950eca8624021d41543b2a188108750330eac86420165124c3ab2189005944530eac8620416510c4bb29a10805828912eca68240160a144bb29a08105828312eac864201dc9244bab2189007724512eac862041dc90c90850940c40e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6035054035672663472611242314509876532410d4721261d94d080736c81a865743210cc488a29d5890c074f924a0512218301520910c40e003e089) h3Z)
 (h3U 0xa08c068ec0d0a4cec28e2904264426a130eca864212eb0444b3aa118840986112cea48620d8e144c33aa0118ca748350eca68240bad14543b290a182ae44930eca86420aa110c4bb290a184b930914cea86420fec98453b298a1037224940641444604a40a40e003e148) (h3N h3Z
 (h3U 0x23b28292a31aa239231908b19080453b298a10719c0350eca86241baa80cc33a8921871760330eca62841d4490c848850a141248460640a20e003e08a) h3Z))
 (h3U 0x90ca0c6e2eca864428a8e8e6624a420134cea86024db7024d33aa189036cc0350cea86240a6280cc3b2a1900b5d60530eca86240d7980cc32b9a010b6b44330eca86240cf0c144bb29a010b0430330cea68240cf0a144b3aa1810b0428324224422510940920e003e148) (h3N (h3N h3Z
 (h3U 0xc0a6868eca6c8caa2c8242a4640150eca82605c42814c32b9a1086e725130cae86241b8c914818910c180a90484890c20e003e06a) h3Z)
 (h3U 0x1811c15010d8d91099d88d4848c4542619d504c82ecc21a876532410bb0a12619d4d0482dd148a857643210ac64a2a15d908c4280124a05222223014a0888c80e003e0a9) (h3N h3Z
 (h3U 0x190150198d8d1099448cc850542824818910c180a84484640940e003e00b) h3Z)))
 (h3U 0x602357054674582371246886173411325098765430214d581261d950c8053560298765342014d341261d94d008534d02987654321036b09261d950c480dac2298765432104d108661d950c8409ba24987654312026e88a61d94d084115984987653412045660a619d50c84115944986754312045650a61d950c8408e924987654312023a48a48448602a21280e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x209419c15184ddcd99c48d0d444890261d950c84355c219867521430d82912a19d4490c2c1224a876512340c7888a25d9448d03609828a67521430c7849229d9484d02c1122c1144242442602a40a40e003e0e9) h3Z)
 (h3U 0x194dd11589d4d4dd950d884c490402a5d581048e906028a75604123a3f4122595cc90428f4248976541230a3294261d950c8428aa429876543210a2254225d9508c428694492110580a84450620910e003e0e9) (h3N h3Z
 (h3U 0xc2acc8eaa4886eec2686a446220130eca68403e1e40cc33aa190878328552ace86421dc891602a0912218301520910c40e003e06a) h3Z))
 (h3U 0x3829b02a22b143aa3a8b38b1092190984c3b2a1900c5aa0512eca8624116621543b2a109845850530cae6842115d145432ba091845544514cea86420d30a44533aa10982bc28514cea86204aeca0c53ab1a1083e725112cae84260ee89144b2ba1081bb924380644424608940c80e003e168) (h3N (h3N h3Z
 (h3U 0xc40a80ce6ceec8e246a2682644a150eac64281cc91144b3a918a073928512eac46281bac9150490512218301508940c40e003e06a) h3Z)
 (h3U 0x306752567654235252374412143100a967540231c6180a699d500c87245089a67540321c95412619d4d084323c289867531420a0309261d950c8432598892110580a84490540910e003e0c9) (h3N h3Z
 (h3U 0xac462ac86e8c8c6422468a01812814818910c180a90484620a20e003e00c) h3Z))))
 (h3U 0x76428585031640545644617635713231208a7651023426d82229d94408d0e7e0489756102343af80a25d948050ceb50889756341203ab0a22595cc5080ea4249876543210338a2261d950c840d1a82987654321022e94261d950c4808724898765431202a091261d950c480b2a4298765432102f08c261d950c48074a2898765431201d689261d950c840e8950987654213039a52248441602610910e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x141099dda10d589144dc544c48d0802299d500c4ad2e088a67540312b4780a299d500c4b58d0889576432109e30a2255d9048c2adc229876542310cb6a2261d950c8432d2829876543210c3c8a261d950c8430ea2292110580a44308508980e003e129) h3Z)
 (h3U 0xc64f0a884ce6a24ca2d068a22a6840134cae862412fb0254b2b9a0904bea0930eac428612f6424c32b990a04d990330ace42680a4a224c2b3990a02b888330eca68420f59224c3b29a10849e48512eca86420f58a244bb2a190849e28508980a88460640940e003e148) (h3N h3Z
 (h3U 0xe8c8c0a68ca24ee4a46246ac28130eca86241da2824c3b2a1890731a0530eca68241bf0a14c3ab1a10871b24930eac68241b9c9149089108580a824888c0c40e003e0aa) h3Z))
 (h3U 0x3293a323a9baa1aa23090bb09891180453b290218aecc1114eca60842ff301453b290218bfba1112cae68420c721444b2b9892034484512eca84260fc54444bb2a189039146130eca86420a81144c3b2a19082b344530eca86240fe0a84c3b2a19083f529124220b01488608920e003e168) (h3N (h3N h3Z
 (h3U 0x31a93a82a0b3238b190a0a199284c3b2a1908739c0530eca46821c71114888a109180a90490610a10e003e04a) h3Z)
 (h3U 0x7560540346531673417423416122509867543120b109226195d0c483062289857641320b8a89225d94c9043049848957634120bfe4a2255d8c5082a9924c0522222430602a40a10e003e0c9) (h3N h3Z
 (h3U 0x367502654626363142415321008a76543210f1d80641450848a2122222320520908e003e02b) h3Z)))
 (h3U 0x301aba22ba93b1a0b9bb28ab108992005432b98a10296a0530cae86420a5610cc33aa19082944a112eca68420a4cc44c3b2a190829230530eca86420a44a844b3a9a09029028524224301508888920e003e0e8) (h3N (h3N (h3N h3Z
 (h3U 0x6305053746163627827154251123409867541320d6708aa1d950c48359a229876542130d9a60a61d950c80767181a867541230d9a50aa19d508c07671419876543210cf448a61d950c8073d921c0341244450610a41220e003e109) h3Z)
 (h3U 0x714672603546747572433251432109875634210a4c8a225d94d0842c71488967532410a9251261d950c842c592891114212301520908c10e003e089) (h3N h3Z
 (h3U 0x630540675437345541232112608975642301f26492814818890a180a82460620a80e003e02b) h3Z))
 (h3U 0xc6a2eec6a8ae82ac6e448ce4842620114cea80264c7b044533aa0091bf3c0914cea80426ee7014533aa0118c8ba1112cea86240c861444b3a98a1034b84912cea62480ef6114c3b2a190831b51130eca86420ecd4144bb2a091844049112eca862412292244bb2a189041625124220b01460610a10e003e188) (h3N (h3N h3Z
 (h3U 0x2b2822b322139b99321909188a84c3ab2099076384350eca86241d8524453b29a10875729114eac68421ce894602a0922228301520890c10e003e08a) h3Z)
 (h3U 0x34716654567614357623522314100a876523410be380a69d94d0806c95028976534120b1708a25d94d0842f4c219876534210cfe90a25d950c842b112292112180a84460620a20e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRRLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1814d1c8dd159199d4c5a084550c80225d58d04834d6028a75634120cb34126195d08c42b2c248965724130af508a61d590c842b5c219876534120d3290a25d950c8432994492112180a84460608940e003e0e9) h3Z)
 (h3U 0x10046ae8c8cac8e2acee28aa82246640134cae4682126b0854ab39920849aa1112cae82460d4a484c32b8a11831a91130cae46280fc640c4ab3a091831a8a130ace28460d4a2444ab3990a03f188330eca86421041484c3b29a10846650512cea68421040a444b3aa190846628508980a44450610980e003e188) (h3N h3Z
 (h3U 0x32b28c3991a923123209a920980543ab2190875d31130aec84603d74a24c32ba18096dc25150ace80643b709250190914211302520921108e003e08a) h3Z))
 (h3U 0x6c2aeca8a8d0ee42a68ea468446220130cea86420b86824c33aa19082bca0530cae64820d06124c32ba189032184312eca86420cfcc44c3b2a189033e30512cea68240b3c944c3b2a190829124924224301508888a80e003e108) (h3N (h3N h3Z
 (h3U 0x3b029a28393aa3a8b2109a310a98543b292018f04a0930eac64821c0e124c3b2a11886ff2a130eca86421bd0a2490882c0542242450620910e003e08a) h3Z)
 (h3U 0x7605430345476767513762115232408976534120a7d086619d50c482e525089765432109fc4c225d94d0842a512892112180a82448610a10e003e089) (h3N h3Z
 (h3U 0x65420543573652213365112409867532401f4180a44441860c0548248448608a20e003e02b) h3Z)))
 (h3U 0x1a1015c4c1c915590499e1d151948c484c22959c1048d0d6109a576041234458122959c0c851126029a567031244754422959c0c49123d0889756413201db24225d5850c80bb488987563241028d21261d58c850077c82985764321043d142615d8c850121c42987654321021ea4261d950c840952849876543210330a0a619d4c49011e230986751243047c89261d9508c40fc190987654231042c62210b01490510910e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x1598115418dd4cd9c9cc98d0848450261d590c48356422a875641230bcaa0aa1d590480f38a81a867541230a5e90aa19d508c071ea418a67541320d1650a2995d084c351122c11406484446088c0c40e003e0e9) h3Z)
 (h3U 0x60540533275114867473632142165098765214309e740a61d590c84278a3098765342109dc522619d50c8427694298765432109d24c225d58d04827412290314214301504910c20e003e0c9) (h3N h3Z
 (h3U 0x310282a1bb2b09b8b20a2991a0904c3b2a190878aa0912eca68403cf8a0c4bab1a10871a24912eac68403c2090e0190514214302520910c40e003e08a) h3Z))
 (h3U 0x381ab2b9b02a1a3aa12bbb21210908984c3b2a190844aa2112cae8642110a184c3b29a1083f249130cea62840f7d22543ab192083a244912eca08462f0cc0c4bb2a09902ef2a112cea62840b34a244b3a9810a2c828380642442604a40940e003e128) (h3N (h3N h3Z
 (h3U 0x60a04c22aea8cce8a8a4264286152cea62481d18a14c33aa0190f3c28312cea80463bcc90e01a1121228304490888c80e003e06a) h3Z)
 (h3U 0x4052767063556354754761321413208a67540312bff822299d500c4b00e028a67540312c654222595d0c842ebc288965741230c6308a61d9508c42d5a889876543210c4ea0a61d9508c42f424892110580a24308508980e003e109) (h3N h3Z
 (h3U 0x80ac6ca26acc8a646244281812814818910c180a90484610940e003e00c) h3Z))))
 (h3U 0x70634535864546782436543623721121008a657120343318122995c8c500cb601a96754021331d422a1d950c480c25019867534210327122619d50c840c8c41896574120328cc0a61d59084c075301a8567413202d0892a1d58c4900ae222a876541230292886a1d9508c40cd98189765431203024a269d94c4900a292298576402131fc48641430510940a20e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x5d20d814d15c991c9d454918484c261d9508c434e308a875634120d048a225d95084c3401828a76541032cac606a5d94d0482a1128a8765321409ea48a295d90408e89921c0341244430508908a80e003e0e9) h3Z)
 (h3U 0x2a30bc013b1833ab2a321abc190a1188453b288121cb1c1114eca4028731b02453b2901a0cd4a1112eca86240b821444bb298a1034784930eca864213392844bb2a09184b049112eca82641365224c3b2a19083b346112eca82460e99144c3b2a09903b544930eca8642125c9844bb2a091843225124220b01504610a10e003e1a8) (h3N h3Z
 (h3U 0x3b02a1923ab233ab93091aa090985433a8a181744a0530eca64281c92114c3b2a189075526130eca86421bd091490882c0542242450620a20e003e08a) h3Z))
 (h3U 0x4cec0a8ae8c6e4b08eca8c46824226130eca86420f4a884c3b2a19083d0a0330cea62408cc220cc3ab10a183c750930eac60824f1140cc3ab02109b3544312eca46820e6ca2453b2988212c828312eac86420ee49844bab018a13aa24382241424604940c40e003e148) (h3N (h3N h3Z
 (h3U 0xc0680a842ca8a2ea8ca246428c6112eca68241ca2114c3ab2189072384334eca86241b609150491114180a82448640a40e003e06a) h3Z)
 (h3U 0x14109995d0c51dc58d9d448d14c48261d9490c06af424a875634210bec88a61d9508c06c89848a76534201afc606259d50c80703141c0340a48448510910980e003e0a9) (h3N h3Z
 (h3U 0x1d814d05d0dd05c885148c4d582a59d50c483c9d049865731420f3509248441602a0922228310508980e003e04b) h3Z)))
 (h3U 0x1d520d815905da108d50d95ce04884c8402695d904c09386029a576413204e1806a1d950c80522502a87654321048940661d94d0840bac2298765342012eb086619d5040c92d3049876542301452c0a61d9508c4114b01a876524310504892a1d950c840ca222a876543201328886a19d508c4145944897654312049e50a25d950c4092794198765432102c049261d950c480ae92298765431022ba48642450520920c40e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x195d5898150d95d461c4c904c84c90261d94d084368b04a876524301d48892a1d94d0843502228976523410d9451229d950c807601419876532401b22492a5d950c40ae1921c0340a42448510940c80e003e0e9) h3Z)
 (h3U 0x141d9d91814994cdd4958508cc8450261d9508c42c1e089876543210b0980661d950c806c0481a856743120aa48a2a159d0408e8e2219a67542310adc506a159d0c40a8a121a0910a18302508940c40e003e0e9) (h3N h3Z
 (h3U 0x181514c59d991194c8504c8940248441850c0541244460610a10e003e00b) h3Z))
 (h3U 0xc90a0a806d0ae482cec8428e426264a130eca246811fe824c33a90a1847fa0530eca862411a5184c33a9a10846945130eca86421084c84c3b2a19082b930930cea68241084a44c33a9a0902b928530eca86240c80984c33a9a10832025130cea86420c70924c3b29a09031c24522228421602a09220e003e188) (h3N (h3N h3Z
 (h3U 0x3182a203131b9a311b290a1890a8542b39820973144950cae60285c41114c3ab2091875c30530aec82641d64a250890910a10b01510940980e003e08a) h3Z)
 (h3U 0x1d18c0d8150dd49d91c9594489044c261d950c84322d029875643120ccf0a261d94c85032a182a976543120c90606619d508c4289921c0321228304520888a40e003e0a9) h3Z))))
 (h3U 0xc0a8a6f3084ce8625308ea8ac2ca4664220114eac8460237b01453ab211880dec0352ace248062f68154ab3892180bda0312aec208641798444ab38a0190ae60912ace2680417d8144ab389a1005f60330cea86420299244c33a992080d248930cea82460265214c33aa090189948330eac86420349144c32ba10980b344530cae842062cd10c4bab211880c830912eac824601b4c144bab2090186d30312cea6842032ca444b3a9920808628912cea824601d0a144b3aa090187428330eac864202189444b2ba091808324512cae8240620c90c888a1091480e003e326) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x660570475362576427163245121309867534210d5112261d950c8431e302a857631240b8a88aa1d950c483262218a56734120c564a2695d8c850299922c0940641430510940a20e003e0c9) h3Z)
 (h3U 0x62ca8cec0a86c48ea6d048e4a82642130cea684031c6144c33aa190837c84550eca648211c512543b2a1180b7c44330eca864032b8c45433aa11884ae28950cea68420d50944c3b299200b5424940642450604a41240e003e108) (h3N h3Z
 (h3U 0xea0a6c0a868ec46684648242c2a130cea84261deb014c33a9a08177849130ace86241dc49450491114210b015088c0a10e003e06a) h3Z))
 (h3U 0xc06a0a80c62ea84c82e6ce48824462a130eac42680dfa10d433a990a037b48550eac86240d6cc84c3b29a09036931150eca28460d9ca44c33a989202e128530eac82460bac985432b899202ef24541241450602a11140e003e108) (h3N (h3N h3Z
 (h3U 0x302ba1aa2b2a31291b10909a1880543b29218871da0530eac86241c72114c3ab2190871b84312eca86241c64a14888a0c0541244450640920e003e08a) h3Z)
 (h3U 0x149815915cd915d50dda10c48c448261d950c842b95089876543210a49406615d850c0ae2428a876531420bcea12a59d4840d2e6141a957614203a7a4a22559c0904ed6124c2120a22302490884c80e003e0e9) (h3N h3Z
 (h3U 0x630605361653356752143221408975642130f2048b024818850a180a88460610a80e003e02b) h3Z)))
 (h3U 0x86105273563470456384774538542113208a567041234738422959c1048d2de048a567042134f580a6959c0c491285109a567041234dd42225d59048c0a749089756142302d722261d58c9040a7c8498756321403ff20a615d90c8411045098576341204ad122255d8c508110c4498765243103eea4261d944d080fda84986751342042ea0a619d44d0811e250896751342047c91225d948d040a199089675143203be62210b01450508920e003e267) (h3N (h3N (h3N h3Z
 (h3U 0x181145414dc9d4dd48dda0c85188502a1d950c84362d089876534120d9941261d9450c0a7d4289876513402a5b092a1d950408f09a309a76512403d8c51225d950c04b1c130a976534201c6c4a2a1d94c9006b6124c0320a28302508920c08e003e129) h3Z)
 (h3U 0x6053474752655637657142113243008975642310a9940a2595d084c2a4c229875643210a9108661d950c8429a2488976543210a9652225d950c842a514291114180a82448610980e003e0c9) (h3N h3Z
 (h3U 0x2122b41ba8b2b0ba1a9908a19004c32b9a09078ba0930eca48621cccc24c3ab1a10871130350aec64821ddca24c2bb1a10877928350cae86421c2890e0190514214302520921120e003e0ca) h3Z))
 (h3U 0xc0a60a8c870ae42e4c6ece28824264a130eca864211b7014c3b2a1908382a0530eca86420e05114c3b2a190841b30930eca86420b30c14c33a9a10841b28930cea68420b30a14c3b2a190835e24524224424602a21280e003e108) (h3N (h3N h3Z
 (h3U 0xc8ea0a8ce62ac28e682646424a0150cea24807c8281543b290a186d5a0312cea24807d4890c888a109142241444640a40e003e06a) h3Z)
 (h3U 0x18dd498d4151d9d4d1d9450904c48229d944d00b30602a876514302af740a61d58c85029f4228976541230cba94261d950c8432aa429876542130c4e4c225d9508c428692292110580a84450620a20e003e0e9) h3Z)))
 (h3U 0x1d1a0941950cd5a09d189d51d0c8c484402295d90c804fde028a576432103d5806a5d590408cfcd04a87564231030d40661d58c4900fd4229875640321323086259d50048ca7b089876543210210c06a1d950c480ad248a87654213032890aa1d950c084882418a765342102ba52269d94c5080f39449a7654021329450629d58d0840a69289a7564021320a48644450520890c10e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6305035842776265773164512132409867543201d6e89261d94d0843521849876534210a5c60a619d50c482c41429867534210d0a4926195cd0482e2922c0522222430602a41240e003e0c9) h3Z)
 (h3U 0x2b832a2a1c3b098b139aa313992090804c32ba09904e484530eca8642121184543ab2190838960550eca8642138124543b2a189048548530eca8624123cc14c3b2a1900c9830350eca86421014a44c3b2a18903a228530eca86204e84a0d432b9a10846825130cae82460dc8914c32ba0981371243806824888a0a41120e003e1a8) (h3N h3Z
 (h3U 0x1ab32ba1aa1b92339211a8908804c3b2a1900f4260530eca86421dfd80d43ab1882177944512eca62085e00a14c33aa0811f8428312eca80265bc491604a1120a28421520920c20e003e0ca) h3Z))
 (h3U 0xc0a860ea4ed0a82d086c864e642824a114aec2864103b00d43b29a090350a0330eca48062b91824c3b292180c0460530eca28640b9580cc3ab1218840044950eac68402ffd10c4bb291a083e328930cea48260fb0a144b3a9a09031428312eca46820ce49244bab1a09030a24321224422510940c80e003e188) (h3N (h3N h3Z
 (h3U 0xe40a0c6a82cac6e42a8a2626448130cea86241ce4a160492112211301510940c20e003e02a) h3Z)
 (h3U 0x54762570643176437126311423250a876524310c2980aa1d9508c0708d029876534120ab308a61d950c842fcc219876543210b9a50a61d950c8427592291114180a90490890c20e003e0c9) (h3N h3Z
 (h3U 0xc15199189149d90944c8454c261d950480fd4c21a876542013f549070450490514181290448604a40e003e04b) h3Z)))
 (h3U 0xac0e84c8ee0a862acea46c2a6224648130eac86420bd7014c3ab219082f4a0930eac86420bce814c32ba18902f284530cae86420bc610cc33aa18902e848512eca68420b78c244bb29a0902c430512cea68420ac4a24c3b2a190829f28522228301520890940e003e148) (h3N (h3N (h3N h3Z
 (h3U 0xc28ea6ca48cac24e84a6826420130eac68241b7a824c32b91a086db84914eca86421b74c0e0190514181284450520980e003e06a) h3Z)
 (h3U 0x7051566054327572676134322131409876543210b4d412619d50c806d2441a976543201b2261229d94d0842b3982a867532401a70492695d8d084282922c0522218301520910a40e003e0c9) (h3N h3Z
 (h3U 0x19415009954d9d4d0c84c845902824888a108580a84484640940e003e00b) h3Z))
 (h3U 0xc6804c8c0a8ea46506ee6caa426228130eac684212524444abb21900c948a150aec46802f4520d432b9a10843e45152ace48602f4110c53ab192083d130514ace864030f8984d32ba11883d024580a80c24608a40a40e003e108) (h3N (h3N h3Z
 (h3U 0x32c382a0393118b31b9a118920a844bb298a10767a0530eac86421d991444bb2a190871529112eca86241b50a14888830c180a82488640920e003e08a) h3Z)
 (h3U 0x6704530271536736153671243251408a67530412b39822299d4c500b03e028967534210a4b0a2259d4c490278c228976543120d10a2225d95084c3132309876542310a0e8a261d9508c429fa2292110580a44304520920e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRRL : E19B.Tree :=
  h3N h3TLRRLL (h3U 0x8c0ae30640caf0068aa68ce8e6d0c842642130ace04862247084c2b390218891c1130ace408622b6884c2b3812188ada1130cae62480112484c32b8992004491130cae6428015a40cc2bb189200908a130aec26480242244c2b3990a009d88312cea684201c14844b3aa190807051112cea864201ed4144bb29a1080ac4a112eca864202b12444bb2a19080ab48512eca864201a8c844bb29a10806a31112eca864202a8c14c3b29a1080a926130eca864202a494422602890a20e003e2a6) h3TLRRLR

set_option maxRecDepth 100000 in
private def h3TLRRRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1954185c151895cc59d4c90c488c5022595d084c34bc22a876541320b8c90a61d9504c0b3da419865742130b0488a6195d0840ec1a218976541230d2c60a25d95048c2ab942c1140642450608a40940e003e0e9) h3Z)
 (h3U 0x8e06c48c0a868caea86b0e2a46c224130cea864212862444bab21900c9c60950eca8260526940d432ba19082f545150cae84602b6912543ab21900ad444312cea84620dd8a244bb2a11883fb28512cae84620d5492453ab211883f224580a80c84860940c40e003e148) (h3N h3Z
 (h3U 0x3b02b02a3922a0a132a1a910b0984c33aa1900ee184350eca86421b8511604a0522228301520920920e003e04a) h3Z))
 (h3U 0x30ba9abb381aa33c312a93b1210a0984c33a90218b33c0530cea40862aa2844c33a90218ac8a0930aec64820c4a124c2bb1892032184530eca86420c18a84c3b2a118831629130eca86420c04984c3b2a19082a024924220b014888a0c10e003e128) (h3N (h3N h3Z
 (h3U 0xec0a86a06acece88c642864224a150eca48603be6814c3b2a10986f62a112eca84621bd0a1490882c0542248444620920e003e06a) h3Z)
 (h3U 0x141919cd0dd94d9495949084c850402619d50c842e26029867543210a394126159d0c842942288975634120b54622255d90c842dc14492112210b01508940910e003e0a9) (h3N h3Z
 (h3U 0x159501591cc9cd0c9848c4514261d948d007ce2248976534201f304928148489108580a90484620a80e003e04b) h3Z)))
 (h3U 0x1c14a190d459590de091d84cc9d048d0402a1d590804d04604a87564210341180aa1d950840cb7508a976543012245412a5d950c40891502897561243034721225d5848d00d1c8298576143202d5122255d8490c075c4489576123401d710a259d48c5010b224896752341042c88a619d4d08410c94889675423103c8512259d5084c0f214298675214302e84a2619d48c50095124986752341025448a10b01510940c80e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x605487233645236273564124151300a965731240d79812a595cc490337d089865724130b9b2222595c48d02e7c8198567231409ff1226159c850c34cc448956712340c51106259d4d084333148844c0541250450610980e003e109) h3Z)
 (h3U 0xa6ca8ecc0a8ae508e302e4c4286246130eca4860331e2444bb291a084c788930eac4860331e1444bab11a084c784950eca486033452454bb2a19084cf48550eac486033451454bab219084cf44514eca46821344a24d3b2a1180ccf28314eac46821344924d3ab21180ccf24380681490620a10c40e003e188) (h3N h3Z
 (h3U 0x2c8c8ea46cea8ace6a68244620130eca86421e2581543b2918a073344530eca86241e10a0cc3ab118a072624530eac68241bc490e01a0924221428508940c40e003e0aa) h3Z))
 (h3U 0x2bb201ba3302a19abb3ab2b9118908a044b3aa1180c43c0912cea8460310b0144b3aa1180c41a0530cea86420e79244c33aa18902a648530cae68420f71144c32ba190834644930cae86240c9d1144bb2a190842130512ace68420ef49444ab3a189032124522228421602a40a20e003e168) (h3N (h3N h3Z
 (h3U 0x303a82a01321a3918b09198932284c32b91a0874b84950cea86421d2920d0190514181284450520980e003e04a) h3Z)
 (h3U 0x746506543572654764452321211300a876514320c3f40625d59080c6983048975642301b96c0aa1d588d00711a248976542310c42512299d4900c71114290914211288482640940e003e0c9) (h3N h3Z
 (h3U 0x4950158d9609d8d914cc48850261d94c050bd2422a967532041f4a88b00d0491114184290488604a10e003e04b) h3Z))))
 (h3U 0x1181c54d95e01d50c59e1949cc948c84502259d5004c8b7e0889675410322df812259d5040c8b760289675401322db422259d5040c8b6d0498576431202d90a2615d904c80b642498765423102b6a2261d950c840ada8498765432102bca0a25d9504c8077a2889765431201de89261d9508c408b988987654321022e61225d95084c0b594889765412302d651248441602940910e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x605378425536137172654112434200a965734120c754126195cc85032ac819856712430a951126159cc850286c419876534210cf851261d950c84349142844c0542250450620980e003e0c9) h3Z)
 (h3U 0x2318c943aa832993ba33b1a1a09092854b3aa1890482c1152eca862412168254bb2a190846ca0530aec862411fa424c2bb2190844c90530aec86240cda40cc3ab2091840e89130eac8426127e224c3ab209183d888312eca8246114e1444bb2a190835784512eca86240c4e10cc32b990a04d7244c0548242448620a80e003e1a8) (h3N h3Z
 (h3U 0x2b02833a132ba9b391a1891188a04c2b380a11f7a84950cae20487de91144bb28982177530552cea62805dd4a2601a1124221310508920908e003e08a) h3Z))
 (h3U 0x3a1c32832922b9b23aa1a3b1091890804d3b28a011bb3c0914eca48620ec700d43ab218902c4a0312eca64820ec21244bb2a1810b8d84312cea82406ed9814c3b2a109831760350eca64280f0121543b2a18093bf48314eac46280e4091453b29a100b0224320a28290450620a20e003e168) (h3N (h3N h3Z
 (h3U 0x302a292bb1a2a2b1a318921188804c3b2a099072ea0530cea86241c80a14c32b9a10872925130eac86421b8c9149089108580a824888c0c20e003e08a) h3Z)
 (h3U 0x1519c551a09d458d494dcc8c904402a19d50048eab508a8675410239e7412a19d50480eca5029857632410bad092615d8c8502cc4229876541230be462261d95084c2e09849876542130a2449261d950c842a212292110580a824888a0a80e003e129) (h3N h3Z
 (h3U 0x5643016126237423415214350a867524301f2888680c828890a1812844a0640a40e003e02b) h3Z)))
 (h3U 0x1815015d0c19149d1d9d05609d84c4848c261d950c80543602987654321050d80661d58c8500ecc2298756321043b3086619d490c4142a48986753142046c90a619d4c50091b241a8765243103a68a2a1d94850c0e7a22a87652140339e88661d94c85013d18298765321044f460661d94d08412b948896753214044450a259d4c84111114198765342105024a261d95084c0c9122987654210332448688488888c11480e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x752563605456715681341432143209876543201da380a61d94d0482cb422a876543210b4288aa1d950c807362218967543120d8050a61d950c482e1122a0321228304520920c40e003e0c9) h3Z)
 (h3U 0x6025054025713616247631433214509876543210aed82261d590c482ad428a867543210ae690661d95084c2b3982a0321228304520888a40e003e089) (h3N h3Z
 (h3U 0x2bb0232b118b4130989a111a0a84c3b2a189078a85150eca86421e25145433aa091878d28330eca80247c3890e01a0521228304520908c40e003e08a) h3Z))
 (h3U 0x3b2a198ac13b2a2b232992389211880453b2a0091c7fc1114eca64082df7024533a89201b7ec0512eac628411a61244b2b990a037984512eca862411514444bb2a099043250912eca86420d35284c3b2a11883f549130eca86420f052144bb2a190841646130eca86420a8d124c3b2a19082b644524220b01304510940e003e1a8) (h3N (h3N h3Z
 (h3U 0xc8e6aa0a84cc8e4c624486262a152cea86421d6f014c33a990a071c84530eca86421d6210c888a0c0548248448610a10e003e06a) h3Z)
 (h3U 0x5660850347661774271641432231509876542310ce9422619d508c4337a448976542310c7261225d950c40ab79818967543210cc44a22595d04c0b1a921c0324221424604a20a80e003e0c9) h3Z))))
 (h3U 0xe08ca6c0a808b04c686ea2eace62d042264130cea84260366844c33aa09180d9a0930cea864022e2244c33aa11808b888930cea84260342214c2b3a190086085130ace84602182124c2b3a10980c784550eca8602436144543b2a01890d850950ace864022fd14542b3a11808bf44914eca860422b4c4453b2a01908ad30914eca82046350c0cd33aa190089129134cea84602244a24d33aa10818a028330eca864201fc944c3b2a118807f24930eca8420620090e01920c09280e003e2a6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x150d59d95d1c5c8551c9890c448c0225d590c80753e029876543120c2090a61d950c40b4a2419875634120cda88a61d58d040b372218976543120cde50a25d58d04834a922a0321228428608a40c40e003e0e9) h3Z)
 (h3U 0xca0ea8c6c8e6aa8462b0426e4268240130eca68421286144c3b2a19084c460930cea8260530920cc33a99200ac244930cea84602ae910c53b2a11884be30914eca842612e4c1453b29a100c1d25114cea64820b689244b3aa11883a224580a80c90888a20a80e003e148) (h3N h3Z
 (h3U 0x1823ab3a2b2a11b93192890a188044bb29a090774c0930cea86421dd2814c3b29a10876644912cea86241d989149089108580a824a0620a20e003e08a) h3Z))
 (h3U 0x1002aea84cc0a8ae886a4e68c64c2642130eac86402d2610d43b2a1900b5449130cea82640c79215432ba1900ae645150cae64802b05125432ba189029644512eca84602de0c2453b2a1900b7629140a44444602a40980e003e108) (h3N (h3N h3Z
 (h3U 0x10229ba32ba3b322baa189188904c3b2a1908714a1130eca64083c451144bb29a0906e525130eca82461ba09160490310a18301520920c20e003e08a) h3Z)
 (h3U 0x195d0151815158dc949d8cc848c450261d950c842f2e029875632140bc908a61d59048c2f1421a876543120bb8922a1d95084c2ec2429876543210b8652261d590c842b3128a0922228301520890c10e003e0e9) (h3N h3Z
 (h3U 0x18c9551c599184d45050c8c80244450848c0541244450640a10e003e00b) h3Z)))
 (h3U 0x19d14e015cc981515cd055a0dd848450c8261d950c84119e0198765430214a710a61d950c4090e441897654302134b08a61d590c40896c21a8765340124a8922a1d950c8052c244a96754201344c906a1d58d0048d5a28a8756432013e2892a5d950804cc4a218a765431024e260629d590c841391288a756431023bc48682488604a40a80e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0x564653547625416712832131423009876542130aad086a1d94d0842d1228a876542310cda892a19d508c43619448976534210cbe4a2a5d94c90432a124a0521224301504940c80e003e0c9) h3Z)
 (h3U 0x735745605437674336144121322509876543210a5d80a61d5908c4294a249876543210a4c88a61d9490c428112492111214301510940c10e003e089) (h3N h3Z
 (h3U 0x6cac4e688a86eea8c8a6424220130eca86403d8d814c3b2a190871460330eca62085c2911543ab1881275f44312eca60249e10a0c4bab1882176f24530eac80247bdc90e04a1120621430520920c20e003e0ea) h3Z))
 (h3U 0x302a1c393a2a2b10bb0b2b1a089919004d2b381218c5cc2134ace24860b0a884d2bb091a03eea1130eac62480b0e4844b2b8a11841491130cae64280e3240c4abb189203528a130ace64280f9220cc33a9920846346130cea68420ef8c84c3b29a1083eb31108980a84490508920e003e168) (h3N (h3N h3Z
 (h3U 0x23ab03aaa31b22a23189919090804d3b2892186f6c0350eca68403c1a814888890c148248444610a08e003e04a) h3Z)
 (h3U 0x2065834706557526274561314412309a57620341bbf82269d588c107266049a75631042c6944261d588d043124848957642310c3f142615d8d0843144489876514230ca08a2619d4490c327a24842c0548242310510910e003e109) h3Z)))
 (h3U 0x81951d5a60d59cc6150e108dc84c5048022959c4c900f0e01a8576402313bf422a15d9048c0eed0198765420312f4c1261d9508c047b30298765413201eec0661d94c8500e6242987654210339690661d58c9040d7224987563214032888a61d590804cc8221897653421036452225d94c8500c9942897654210332250625d58d0480ba92889756324102e249225d58c8500ad12289756420132b248641444860a20c80e003e247) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x21c15c14c918498dd5d84d14484c90261d9508c434e9849876543120aea60a619d490c434e9449867534120aea50a61d950c48306122c0524224424602a21280e003e0a9) h3Z)
 (h3U 0xec0a8604c826ae86cead02ae42a6248134eca862412af00d4bb29a0904aba0330eca86420dde10cc33a99020cd960912eca64803365814c3b290a184bd60352eca86420f011254b3a9a0903c044552eca68024eb910cd3b29a1083c024934cea86240f00914d3b2a18093ae243212212884a0640a40e003e188) (h3N h3Z
 (h3U 0x3102a0329bb322ba898a9a118a10543b29a09072e44330eca86421e089250190514214302510910c80e003e04a) h3Z))
 (h3U 0xcaec0a8a86cee4a902d0ea46844226112eca86421036844c3ab21900c0ca0530cae84261026114c3b2a099040850530eca82460d3d214533aa19083e729114eca82640c3ca144bb2a09813dd28312cae86240b589144b2ba18812d5243806424506088a0c80e003e148) (h3N (h3N h3Z
 (h3U 0x2b02133228ab98b1b909a11a90804c3ab1810a6f784314eca86421d018254bb2a018972a44934eca82407cf4a0e02a1124222281490608980e003e08a) h3Z)
 (h3U 0x4075862301656127466541352412309a67543012c19812699d50c04b05e029a675430129f141225d58c90429e4849875612340a8720a255d88d0429e4449857621340a8710a61d94490c309224842c0548248310540910e003e109) (h3N h3Z
 (h3U 0x1d80d5191d8d899085450cc8542a5d95048c3d05088975643120f1d0a248441602a2122222308508980e003e04b) h3Z)))
 (h3U 0x3832a1812a89b39933abc3a989218920542b38109a2cac0550ace02486b2684542bb0109a2c8a0930ace64820b1e1244bb2a19082b650530eca82640ac8c44c3b2a18902a130930eca86420b18a844bb2a18902c529124220b014888a0910e003e128) (h3N (h3N (h3N h3Z
 (h3U 0x302a23a98b20b12b93118918aa004c3b2a18906d546112eca86421b54984908830a180a84484608a20e003e04a) h3Z)
 (h3U 0x6054053362755667582373214211409876541230b4141261d9504c82cfd028967543210af2522619d50c482b414289756432109fa49225d590c4829812290314214301504910c80e003e0c9) (h3N h3Z
 (h3U 0x50405316513652146335221409a67534120f2a50700d048850c181284490640940e003e02b) h3Z))
 (h3U 0x104ce86a6eca4ce8aca848c62822640114ace2486110b08452b390a183cec1112eac28460af6444c32b918a02b690312aec824610de284c2b3990a03c188330cea68420f85444c3b2a190848c50512cea846211351844b3a921883d645108980a44320520920e003e148) (h3N (h3N h3Z
 (h3U 0x3038aa3a3b19a2930aaa189910804d3b2909a06d3c0350eca46281cb680cc33a9920872d60350eca42681d9490c848a10a144242460608a20e003e08a) h3Z)
 (h3U 0x674525363172476473651342152008a57640132d0d822295d9008c7035088957640132d03412615d90c482774289857641320b2109261d950c843132889876543210b6462261d950c8430e98492110580a44444508980e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRRRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x631673456752445672134252311009876543210d3d41261d94c90434ec849876534201d2b206259d50c4834d142a867524310a7249269d590c842a3922c0512218301510910c80e003e0c9) h3Z)
 (h3U 0x33a902b9a302a3aa30a8924318a0911844b3aa19084b3c0912cea648211861244b3aa1180c4184330cea684032a9245433aa10984a648550eca68402b65145433a99200b6844930eca86420ca51144bb29a10845c25140a44450602a40a20e003e128) (h3N h3Z
 (h3U 0x3381aa022a339b38b289099129a04d2bb101a0eebc1114aec40683c628444ab3a18906d485130eca86421db544490882c0522222308508980e003e08a) h3Z))
 (h3U 0xa06c2e8ececa864a2a86ec4a8446220130eca86420d87025433aa1900b60c0530eca68420d7e814c3b2a189035e84530eca86420d7610cc3b2a189029844530eca86240cfcc14c33a9a09033f28524224301510940920e003e108) (h3N (h3N h3Z
 (h3U 0xf00c8c0a86aec46a4c64a242628130eca82461c2f0144bb2992086f230930cae82641c209250892111210b015108c0a10e003e06a) h3Z)
 (h3U 0x6457054056731566731652131322409856743210a4c8a26159d08c42aca249876542310a6e612255d90c842e914891111218301504940910e003e089) (h3N h3Z
 (h3U 0x630470565624256215432141309875623410f4288680c828910c181290488610940e003e02b) h3Z)))
 (h3U 0x5027646782443765526417541681313200987653014246582261d94c41091960498765301424a742261d94c410929d04896753412022d0a2259d4c50808b42498765432104b494225d9508c412ca4889765432104b291261d950c840d823089765423102a08a225d950c840a822498765423104aa62261d950c8412a98498765432104a44c225d950c840c1928897654231030649248441602a08a10e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x1c58115418d09dd1851948d148844c26195d084c307422a875641320d72a0a61d5904c0b5f281a8765413209f690aa1d9508c06c1a418a76541320cc850a25d590c8434e122c11406424506088c0c40e003e0e9) h3Z)
 (h3U 0x18c91d8d59d4519d15c4d950484c80261d950c8427e48198765312409f690a61d58c50827da2489765132409f650a25d584d0827d924c1144222422602a40c40e003e0a9) (h3N h3Z
 (h3U 0x3932302a1bb3a1b90a2a098991284c3b29920873928530eca84621ca09160292111214301508940c40e003e04a) h3Z))
 (h3U 0x8c0e2a0ac4eea86ca4ac26ec6426428114ace4860305301452b392188414c0350eca86402ac681543b2a19082b1a0312aec64820ec22144abb19200bb088330eac84602ac5814c3ab211882b160352ace68420ec11154ab39a100bb044314eac48621140c1453ab12180c50303212182884a0520920e003e188) (h3N (h3N h3Z
 (h3U 0x3182a02b89b9ab33992290990b20543b29882172f44530cea68241cb0a44c3b29a09074a25130eca84261c109150490310a18301510910c80e003e08a) h3Z)
 (h3U 0x4061757063554361622472321143508a76540132bc182229d95004cb206048a76540132c7f4222595d0c482fbc288965741320bf309261d9508c43122889876542310b6492261d950c8430ea4492110580a22308508980e003e109) (h3N h3Z
 (h3U 0x40ac8c6486ca862462842a1812814908830a180a82490610980e003e00c) h3Z))))
 (h3U 0x195c8d50dd9c150d91485d9a05c50488c225d950c840e2602897654321038741225d950c840e150289657423103550922595d084c08fc2289657432102d9086619d4d0840cf248987654321031090a61d94d0840bba2898765431201e688a25d950c480de98289675342102e4522259d50c840d7944896754312024e50a44450602a10980e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d4119551c59c5c98d8c948d04c480261d94d084347b04a876534201d3a912a1d94d08434da429876532401b24512a5d950c40ab31419875632401be2492a5d590c40af9921c0340a424485108c0c80e003e0e9) h3Z)
 (h3U 0x8c4eac86a4ec2ec648f0c626a22480112eca8640336f0144bb2a19084dbc0330eca86240bde114c3b2a18812f784350eca8246136121543b2a0901cd848350eac82460fd911543ab20901bf644312eca826412e0a144bb2a09814b828312eca82640f1c9144bb2a09813c724342242450608a20c80e003e188) (h3N h3Z
 (h3U 0x281b930322b39ba13b0a190a10a84d3b2901a0f45c1114cea40863e168444bb2a18906e385130eca86421bd914490882c0541244308540910e003e08a) h3Z))
 (h3U 0x4c90ea0ac2eea86a24a86ce46286420134eac28046f6f02453ab121882ddc0350eca86240c3280c4bab2180930a84312cea82406f69814c3b2a109830760350eca84260f651154bb29a08130044334eca48260f8ca1453b29a100b1428320a28290490620920e003e148) (h3N (h3N h3Z
 (h3U 0x840cac0a82e6e4c62a6a2c24648150ace68421cc91150290914214301520920920e003e02a) h3Z)
 (h3U 0x762571605434573617641532341209876543201c1781261d950c8070560298765432019ef40a6195d0c4827b2229876534210b6060a619d50c842d814292112210b01510940920e003e0c9) (h3N h3Z
 (h3U 0xdd81515895d5c89058c9044c2a19d4d0807c81449865723401f4c492814908830a180a844848c0c40e003e04b) h3Z)))
 (h3U 0x50254877046536452571678261321413098657321044fd08661d94c81054328298765321044c8a06619d50c8414425098675320414c290a619d4c84111ba4198576431024c68c2615d8c8104ee22298576321043b688625d94c90054318489765320144c8606259d50c4814415089675324014c2512259d4c80511b94189576430124c64c2255d8c9004ee12489576320143b648702502921121840e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x18c14195d0d848d5e1c8c505488c502619d4490c30e424a867521340c3888aa1d94c9043679849876523140d9e60a61d94850c3661819867543210d8e50661d944d08332124a876531240cc848a61d950c84327121c0342248442620a21220e003e129) h3Z)
 (h3U 0x760543465025767362614211324350a975642310b1f40a25d59084c2c74229875643210ad108625d950c8427f14292112180a82448610980e003e089) (h3N h3Z
 (h3U 0x19c15018d8918d8550c8c84514261d58d0483c8e04a875634201f20892814818910c180a824a0610940e003e04b) h3Z))
 (h3U 0x8cb04e6aa70ce628ee24ca82248640150ace82460bda84542b3a1098428a0930cae48260dce444c32b990a045490330ace48260c8e244c2b390a1846488930ace642810ca20cc3b2a190844d31130eca8642118cc14c33aa19083d629130cea86421040a24c33aa190840e28508980a844a08a0980e003e188) (h3N (h3N h3Z
 (h3U 0x8ea6ae8ca6c486e4c648a24220130eca86421d8581543b2a1810f5f44312eca68241d6ca1604a0324224422510940c20e003e06a) h3Z)
 (h3U 0x567473605475264187263422151309876543210cf780a61d950c8433d6019857640312a3b086a1d590c04a8ea219a76541320b76606299d50c482dd941a0922228308520910910e003e0c9) h3Z))))
 (h3U 0x1328b9abb20ca52c3b31c2128b941a19080453b2a18108e4c0914eca8640239301453b2a19080e4c0350eca8604229682543b2a19008a5a0550eca8642029680cc33aa19080a684930cea8624029a114c33aa18810a684330cea86042295824c33aa19008a560530cea8642029580d43b2a19080a644950eca8624029911543b2a18810a644350eca864202a0c2543b2a18900a830550eca862042a0c0cc33aa19080a828930cea862402a0a14c33aa18810a828330eca86420228924c3b2a189008a24530eca8620422890c888a0a41240e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x5467053087436617467133121422509875643201d5540a61d58d0482974229875634201c77086a1d950c843542429876543120d1250aa1d58d0482be122c09222283015208a0c20e003e0c9) h3Z)
 (h3U 0xab183b032a31bb13a24391a19108a84c3b2921884a588512cea468032ee20cc3ab2109833284530eac4860312e10d43b2a11884d04a150eca826412e921543ab2118840d46152eca62840f4511453b29a0904cf30514eca864210b098453b29a0902fb24581284490602a20a20e003e168) (h3N h3Z
 (h3U 0x382812331a231bb20a2919890a84c33aa1900f6388350aec80625d8910d43b2a099077c30350aec84063be890e04a1120a18302510940a20e003e08a) h3Z))
 (h3U 0xaac8ece64b08a62c864e30a6824240130eca86420e2a824c33a9a10838749130cae86420e1d184c3b2a11882f832130eac48620be0c444bb290a01a9c30312cea68420d88a444b3a9920834928912cea84206cbca0c4b2ba190836226112cae46820d249244b2b92081b2f24380641450850c09420e003e188) (h3N (h3N h3Z
 (h3U 0x4c0a60a848e8c686c86c24224a130cae84603c8a124c3b2a118870261152eac86403c8d44601a0524224250444610908e003e06a) h3Z)
 (h3U 0xc0595d59d95150cc99c94908504c026959cd0842a3e02a965743120a8f4126195d0c842f74248956734120bdd08a6195d0c842dcc2192112180a84460508940e003e0a9) (h3N h3Z
 (h3U 0x148d9945990d1d50c845148c0225d950c483d2e049867532401f46892814818910c180a88484640a20e003e04b) h3Z)))
 (h3U 0x1c0c951a12158e49585d4c559c904490c022995c84d01316108a567203413918222959cc4900e36048a567213404f942225d584c900d9c8889657214303712126195c4c9013a4818957631240371142255d88c50099448895762143026f1126159c4c900e8c41986754321040ca22619d4d084105284987653421042694261d950c840f4a4898765342103d8912259d508c4137a3089675234103c28a211301320508920e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x180951cc9d19509d5461d84c550c80261d950c842aa4219867543120cae8c261d94d08432ba288967543210cae4c225d94d04832b92892112180a82488610a10e003e0a9) h3Z)
 (h3U 0x1c1950d54d9c8d1919514885048c402a1d9508c42ad5029865732140ab308a6195d0c842ac4219876534210a6a622619d50c842a514292112180a824888c0920e003e0a9) (h3N h3Z
 (h3U 0x1b2302a29b992bab129930908a04c33aa188178648330cae86205dad10c4bb29a09078630512ace68241dac91602a0322228424608a40a40e003e08a) h3Z))
 (h3U 0x239c0b013b029a24229bb92a2909b1084c3b2a1908478c0530eca846211de824c3ab211882d884930eac84260bca114c3ab219082d284330eca8642103d244c3b2a189046448512eca68241144a444bb2a190843628912eca682410549444bb2a19082b5249222283015088c0c10e003e168) (h3N (h3N h3Z
 (h3U 0xe4aca80a866c8c4c886224642a134eca86205d5701543b2921886e4a0330cae84207d4490c888890c142241450640a10e003e06a) h3Z)
 (h3U 0x1c5151d8150c9d5c5a19cd4884c50261d950c80733e029876543201c8141261d950c806ad5029856743210cca88a25d58d08429b1848975634210a0260a619d50c8428814290312218301520910940e003e0e9) h3Z)))
 (h3U 0x180d5d0611d4e19149d50c9d99448844c022959c08d0496e109a6571234034b8226995c4c900b3e049a657023414214422595cc49008ac90896571423034f2222595c490c08c484986573124022f206255d8c8500c4450895671243033d1126159cc4900f2c41987654321039494261d950c84101a44987654231040e8c2259d490c4105a28986753421041e64211301504520920e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x4758534876371271636253245112009867534210d70922619d50840f59a419865742103d7488625d590c807539889876542130b4e60a259d4d0807581488967543120ce850a2595d0c4834b922c0540642450850c11480e003e109) h3Z)
 (h3U 0xc80eac86c86ae48a26870e42246a420112eca84603325844c33aa19084c960930eca8640335544543b2a0901cd350350cea68420bd514543b29920842744930eca8460308910c4b3aa11884d528914cea8426134ca14533a9a100c2725114eca64802bd49244b3aa190842224580a80c84890940c80e003e188) (h3N h3Z
 (h3U 0x28231439b2ab9a12aa0a109899004d32ba1900f12c0552ace68403c4a8144bab109a06f490530aec24681bd221421602a1124230320510940e003e08a) h3Z))
 (h3U 0x100e4068ecc08aac8e62ac28e28a4264130eca864210af014c3ab2189042890530cea82460d9d214c33aa0901c1848350eac86240c9511543ab2188142344314cea68420fb8a444b3aa109839a28512cae86421014944532ba10983a224540622430608a20c80e003e148) (h3N (h3N h3Z
 (h3U 0x32a12b028bb98bb2199089a212844bb2a1908746c0330cea68205cb220d43ab2180970144314eca68025bc490d049050c181288488640a40e003e08a) h3Z)
 (h3U 0x194151c14d8558d9c849d9084c84d026195d0c8070aa309876513420c10612619d50c482cf95098675241309e6522619d44d082ce1449875643120a9c4c261d58d0482ec928a0524220c24602a21210e003e0e9) (h3N h3Z
 (h3U 0x50546762377632432512311409875634021f568870250192110a14302510940c20e003e02b) h3Z)))
 (h3U 0x8e2c04ceac0a68e88a6e8d0ea462642112eca42860bf3014c3b2909a02fca0930eca68420a99244c3b2a18902b948530eac86420b49184c3ab1a1082c745130eac68240b811144bb29a0902a629112eca86420ae4a244bab218902d226112eac68240b1c9444bab1a1082e024922228421602a10c10e003e188) (h3N (h3N (h3N h3Z
 (h3U 0xc0e4a8ec4ac2a6842ca28264860112eca64821b97014c32b9a1086e445130cae86421b8d114818910c180a90488608920e003e06a) h3Z)
 (h3U 0x14188d8151d19d5051d490c84548c261d590c806d44819876532410b06912a1d94500cab9241a875614302a4888625d948d042c19448a76541032ae450629d5904c0a92121c1144221424604a40c40e003e0e9) (h3N h3Z
 (h3U 0x19c15019150d44d10c94c84498261d950c483cee029865734021f3888a824908830a180a84490608980e003e04b) h3Z))
 (h3U 0x2813a31c231c3ab2b991aba10908a1804d2bb01920b31c2114ace0248710f04452b3810a1bcfc0934ace0428723a884c3ab209902a392130eac64820e764244abb209184328a130aec6842125e244c3b2a19083ad52130cea64820f894244b3a9892033646112cea284611391444b3a892183d744908580a42310510910e003e1a8) (h3N (h3N h3Z
 (h3U 0xe40a06c8aae2ecc2e8268a48624150eac64821da51244b3aa190874d28912cea86403b68a0cc3b2a118873624912eca86403d6490e0190910a14302510940c80e003e0aa) h3Z)
 (h3U 0x504574075136627367122143312509875634201d1ea22a1d9504c0b46281a865743102d20886299d4d0807439488a67541320b2a50a2595d084c345922c0540642428608940c80e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TLRRR : E19B.Tree :=
  h3N h3TLRRRL (h3U 0x2831241bb3ca0a1abb292438a9b1420918804d3ab218810b6c1134eac68024253024d3ab1a081094c0552eac682042da8854bab21809094a0952eac86204252814c3ab192080c190930eac64280306414c2bb209900508a112aec28640142244c2bb1920804188930aec64280106214c3b29a10808d49130eca846201d9224c3b2a109807648512cea428602e91444b3a918a009544912cea468202551144bb2a190808d2a112eca486201d8a244bb29209807628530cea248602e8984c33a990a009524930cea6482025491421602a40c40e003e306) h3TLRRRR

set_option maxRecDepth 100000 in
private def h3TLRR : E19B.Tree :=
  h3N h3TLRRL (h3U 0x23812b02bc0b1b02a19ba2a30b9aa309909044abb180a1069c1112aec620841a70244abb18821068c0512aec6028419e8444abb18821067a0930eca8642019a144c3b2a118806684930eca84620151444c3b2a190805450930eca86420159414c3b2a190804d4a112eca842601292444bb2a091804a48912eca84260131214c3b2a190805046130eca86240105144c3b2a099004144930eca84620194c44c3b2a190806530930eca86420190a844bb2a109806329112eca8246018ca2490882c04910e003e2c6) h3TLRRR

set_option maxRecDepth 100000 in
private def h3TLR : E19B.Tree :=
  h3N h3TLRL (h3U 0x218dd50159c90c850d661d0da0d1d614984840229d950c0841b6048a7654320106d80a29d950c8401b601a867514032037412a19d450c080dd02a8675143200374066159d08c401ac24985674213006b08a6159d0840c1ac218976510432040c2225d94500c8063048976514302018c0a25d9450c80063019875642310062a1261d59084c018a829875642103062a06619d4d0840142489867543210034912619d50c4800d242986754310203490661d5908c4008984987564213002260a61d590840c08981985764321004a522615d908c4011944985764213004650a615d90840c1194189657432100424a22595d08c4007124896574213001c48a2595d0840c07121911141180e003e3e5) h3TLRR

set_option maxRecDepth 100000 in
private def h3TL : E19B.Tree :=
  h3N h3TLL (h3U 0xe08a2d06506ca928a2730ece6a2526e90ec4420114eca8064202304453b2a1810808c0914eca8640202301453b2a1908008c0352ace2086400a8454ab38a019002a0952ace2860400a8154ab38a190002a0330cea8642002a244c33aa118800a88930cea8426002a214c33aa108180a88330cae86420016144c32ba118800584930cae84260016114c32ba108180584312cae208640098444b2b8a01900260912cae286040098144b2b8a19000260350eca8642002944543b2a118800a50950eca8426002941543b2a108180a50350ace8642001514542b3a118800544950ace8426001511542b3a108180544314eca86420018c4453b2a118800630914eca84260018c1453b2a108180630334cea86420018a44d33aa118800628934cea84260018a14d33aa108180628330eca8642002c944c3b2a118800b24930eca8426002c914c3b2a108180b243241280e003e504) h3TLR

set_option maxRecDepth 100000 in
private def h3TRLLLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x18dd4151d619099d14dcd9084c48402295d90c48349601a876534210bfd40661d590c80718b029876534120a4cc06a1d94c9006de941a865713240c4a48aa1d58d0842d692191110a18290490890c20e003e0e9) h3Z)
 (h3U 0x3810a343b029a1abb9b09ba29a29089044bb2a190849da1130eca864032728144b2ba190845e85112cae84260d8a11543b2a189048b48530eac8642106511453ab2099047730512eac8260526cc0c533aa19082f429114eca86240a68a1453b2a1900ad528380642450608a20980e003e168) (h3N h3Z
 (h3U 0xe8c8c0a68cae4a42e46a462c28130eca86241d76824c3b2a1890710a0530eca68241b64a14c3ab1a10876624930eac68241d3c914908830a180a824888c0c40e003e0aa) h3Z))
 (h3U 0x38212b01b31aa3aa3b3abb299890a0904c33aa1908310c0530eca84620c3e824c33aa118830e84930eca86420c3610cc33aa19082ab45130eca86420c30c44c33aa190830728924224301508940910e003e0e8) (h3N (h3N h3Z
 (h3U 0x302982a02a33b1199310a1908a28542bb219086e548314eac46821b98c250192110981288448520980e003e04a) h3Z)
 (h3U 0x1d194194d0dd951d50d518c48844802699d4904c286601a975643102b5740a61d590c086d53049867532410b5a912a1d948c052d7a4191114212290444604a40e003e0a9) (h3N h3Z
 (h3U 0x19415015918c988c8d04c84514261d950c843cbe04a875642310f38892814888a108580a90484610940e003e04b) h3Z)))
 (h3U 0x1c1205981501590d055dc991d894c8844c2619d50c40909504986754301242540a619d508c4091444986754213024510a259d50c408b744198657423103870926195d084c0e1c228965743102403086a5d590c84104284a975643120410a0aa195d0c84107224a86574312041c88a69d9508c40d29849a7654213034a60a299d508c40d31448a6754213034c50b04490602940940e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x8140d159d05919d59d45054c8c482a1d9504c83461909875614230d1862261d950c843349819876514230d38522a1d948104eb8941a875641320d384c261d580850eb8921c0340a42428608a09280e003e0e9) h3Z)
 (h3U 0x6c0ea80e82cea86c6270a6ce42a4428114aec4860307f01452bb1218841fc0352cae8640307e8154b2ba190841fa0312ace846212261144ab3a1180c8984312cea8460307d8144b3aa118841f60352aec864212252154abb21900c8948314eca48621224c1453b292180c8930321228288460520920e003e188) (h3N h3Z
 (h3U 0x39030a232a89a3391aa9a0991080543b2a190878860950eac84621c9d12543ab1a1086fe44334eca48621c6892602a03212182884a0608a40e003e08a) h3Z))
 (h3U 0x3219b42a22b38aa390b21b91288918044bab2189042fc0930eca864210ba424c3b2a188142d90330eca68420da1224c3b29a09041c48530eac86421095124c3ab1a09042644512eca6842109ca244bab2190841d24940a28428602a40c40e003e128) (h3N (h3N h3Z
 (h3U 0xaac8c0a6ea4ea642e846c46228130eca86421d1f044c3b2a190872f45150eca80265c25114c33aa109873e28530eca62481bf49150490510618301508940c40e003e0aa) h3Z)
 (h3U 0x854575426933251646511231432009876543201c3580a6159d0c40b0cd049876543201c3140a61d94d0842fc9849876543210bb460a619d50c842fc9449867534210bb450a6195d0c8427b12292112210b01510941120e003e109) (h3N h3Z
 (h3U 0x46554624357263325411231009876543021f54c1301501921122122814a0620a10e003e02b) h3Z))))
 (h3U 0x705614605423456748577562746231321098657432101f58126195d0c8407ce0298657432101f140a2559d0c4807bc2289567432101ed08661d950c8407828898765432101e4a1261d950c4807728298675432101d8912619d50c4807524289765342101ea62225d950c8407a18289675432101e650a484486028c0920e003e1a7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x563745366725734543272141231008967540321c7180a259d500c4b2b5089867542310d15412255d90c84280c2898675324109e9092255d9048c2bbc229876542310c4c88a61d950c8432d98892110580a84490508980e003e109) h3Z)
 (h3U 0x3299243b09822b398c23ab20922899054b2b990a04c2c1152cae642813530254b2b990a04d3a2130eac842612ae4844bab120984a391130cae642812ca40cc2b3990a02d08a130ace46280b12244c2b3909a041588930ace64280e5220cc3b29a10848d49130eca864211992244bb2a19084632a108980a82460610940e003e1a8) (h3N h3Z
 (h3U 0x30839b02a13ab092bb1a2910a0984c3b2a190877ec0330ace86205da110cc3b2a18816e930330cea68403bf4a0d0490512218302520910940e003e08a) h3Z))
 (h3U 0xa6ca8eac90e4c682ea42a6e6284240130cea68240e21244c33a990a037f48530cae86240e21184c32b918a037f44512eac86240be4c844bb29a0902f931112cea68240d94a444b3a918a033128512cae86240d949844b2b990a033124541241450850c05420e003e148) (h3N (h3N h3Z
 (h3U 0x229bb310b229a8b12092a1918804d2bb10218f27c1114aec40863c9a8444ab3a190872485130eca86421bfd44490882c0521224308540910e003e08a) h3Z)
 (h3U 0x6052054465737161276433411232509865743210ab88a225d5908c42f79848957634210a62522255d8c9042c594491114212301520908910e003e089) (h3N h3Z
 (h3U 0x19558d8550859d0908c448d140261d950840fd2c41a976531024f32887045049050c181290488604a40e003e04b) h3Z)))
 (h3U 0x756460345770534165863287216123214089765423104fb11225d950c84108424a8765432104bcc2261d950c48119b04a9675432014a8922a59d508c050ea44a87654312048490aa1d58d0804d6228a976542301316892a1d590c480f92229a7654231048c61229d950c4093d9819a765432103004a269d9508c407c1248a756431022f648700d02910a40a80e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x15d94c14591d8995cca05084c84d0261d94c50834c4249876543210d88c22a1d950c84297228a876543120a44886699d4d0843619488a76543210afc4a2a5d94c508343124c0540644450520910c10e003e0e9) h3Z)
 (h3U 0x1c5899d80d51d5d5119ccc9450c84261d58d0842ae2289875632410ab289261d9508c42a49448975634210a6e4a261d9508c429892490912218301520908c10e003e0a9) (h3N h3Z
 (h3U 0x31b82a310b2b940ba8a11922898543b29a09078ca0912cea48621d36124d3b291a0874524914eca86421dd090e0192110981284490620a80e003e08a) h3Z))
 (h3U 0xc08e0a80cae86ca424eae6c24262648150eac846211ef00cc3ab2118847984530cae82406e2210d433aa1180c7248950cea82406e1520cc3b2a1900c7730330cea64802fbca2543b2a098139c28330cae64803098924c3ab21900aae24342242450604a21180e003e148) (h3N (h3N h3Z
 (h3U 0x6cea02a0a84ce62c6828448c62a130eca64821d5b014848910c180a90488620910e003e02a) h3Z)
 (h3U 0x1d098dd50150cd95dd8954c448850269d944900f2d6028a67512430caf806a1d94d0842e6d019876543210acac06619d448d0329222a876534201c4288625d950c806da92191114212290490610a10e003e0e9) h3Z))))
 (h3U 0x23830a83192bc302a1a18bbc120b2391892844bab010a18a2c2112eac4028628b0444bab108218a2c0912eac0428631e8844bab100a18c7a1112eac4208631e824c3b2a19080ae86130eca684202ba144c3b2992080ae84912cea264801e14844b3a9892007851112cea642801e14244bb2899200c54a112eca624803152444bb2990a00c548912cea264801411844b3a9892005045112cea64280141124c33a899200b032130cea624802c0c44c33a990a00b030930eca264802bca84c3b2989200af29130eca642802bca2481884c04910e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6053587537465461386141421322009876543201d4180a61d950c807365049876543201bb140a61d590c483002229876543210cee51261d950c483169428975634210be049225d58d0482d512292112210b01508940c40e003e109) h3Z)
 (h3U 0xce0a8608e4a2c8ec88ea4ed024624a6112cea602852db024533aa0118ca7c0512cea804632d68444b3a9a0902e985112cea62840ab21244b3a9892029984512eca826412c14244bb2a099044046130eca86420c59124c3b2a19083b244530eca86240db8984c3b2a11883f525124220b01490608a20e003e188) (h3N h3Z
 (h3U 0x302182a03b28ba3322a90990a1184c3b2a19086edc0312eca68403d9e40d432ba180975944314aec86205dbca0d048850c181284490640940e003e08a) h3Z))
 (h3U 0xd0aa8e6cc0a8ea8c4e30a4e6484226112eac86420d9b024c3ab21900b6284330cea68420d7d245433a99200b5448930cea84260c3d214c3ab219082d945130cae84620a691144bb2a190835129140a44450602a40920e003e108) (h3N (h3N h3Z
 (h3U 0x8ec06a0a88cae2ea4c46ac28426130eac60249c1e10cc3b2a190870e60552eac62085be51154bab1881270044334eca80265c34a1608a0920a28290488604940e003e0aa) h3Z)
 (h3U 0x5061473635745371456524232161009867541230a9f41261d9504c828c5029865734210bac8a225d590c482a29828957634210b52522255d90c8429d14491114210b01508908980e003e0c9) (h3N h3Z
 (h3U 0x605443611664567231531242009876534210f444a244450842c0541244460610a10e003e02b) h3Z)))
 (h3U 0xd4189c19201159d8560d1a1c54c508c482a1d950c4812f504a8765432104bd40a259d508c4129c4489675421304a710a25d9508c40b342489765421302cd08aa5d950c84120a44a97654312048290aa5d950c840f9a24a9765431203e688a69d9508c411f9849a7654213047e60a29d950c4092e9819a765423101f449269d95084c07d1228a756431022f848700c88610a40a80e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x537164573642737176244235121008976542130d2ec12619d508c43073029876542310d30a1261d950c40b09a8198567423109f089261d59084c295a229875643012a36886259d4c8503579428975632410c644922595cc8502a8922c1140641444860940c40e003e149) h3Z)
 (h3U 0x1d8114c1440d4d1985118c490c88542a55d8c904285602a957632410a134226159cc4902834229876542130a1054261d9508c428394892110580a44450608920e003e0a9) (h3N h3Z
 (h3U 0xeaacc0a86caea46e4c846246228130eca86421e1a8244bb29a10875428912eca68403dd0a0c4bab192086ec24912eac68403d4090e0192112211302508940c40e003e0aa) h3Z))
 (h3U 0xcaf084062e886ec828a6e4ca62a4420114cea28406f93014d3b292098352c0352eca6824114680c4b3a990a03ec88512eca86402d6220c4b2ba0811bed60912eac84620ad580d43ab2118833844952eca48260e3d11543b2a188130344314eac4862114092453ab1a009392243212182884a0608a40e003e188) (h3N (h3N h3Z
 (h3U 0xa8e6048ccec86c70e6842a422a130eca68241ceca44c3b2990a074328530eac68241c589450490314211301510910c80e003e06a) h3Z)
 (h3U 0x1d58420d81515c9d95c858d088504c261d950c843236089876543210c8b80661d590c483204289856741023c6b086a19d50c80721a419a76542130c60606a19d50804e8a121a0521228304520888a40e003e0e9) (h3N h3Z
 (h3U 0xc60a8ecaca48a842628c426180641444850c0942248460640a08e003e00c) h3Z))))
 (h3U 0x95a18151019cd6209d51c58855cc5048c261d950c480e4d04985764231038f112615d90c408e2c419875643201382a126195cd0804de228a85674230136e89261d590c840e1184987564312038660a259d4d0840c014898576432101f2512615d90c4807d14289657342103564a26159d0c840c4924985674312031448b01488860c05280e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d98150c18d5d95d4dcc490c5448902619d50c482d2a429875642310aba8926195d0c482a9a228976534210d3a6122559c8d04342924a0522222430602a40a40e003e0a9) h3Z)
 (h3U 0xc6ea0a8e0ac62ac4ca70e42c8244628130eca8642137700cc33a8921838684930cea02684df610d433a909a038644550cea20864df510cc3b2892184d830950eca42681360c14c3b290a184b630330cea864212a4a0cc3b289a103b924950eca62480ee4914c3b2a19083aa24342248442620a21220e003e188) (h3N h3Z
 (h3U 0xce8a0e60aacaceac48642428826112eac68241d5a114c3b2a18906f984334cea86241e14a150491114180a82488640940e003e06a) h3Z))
 (h3U 0xce902a0a8e4ac86a8ec26c4e6426420134eac48602b7b014d3ab121882dec0350eca86402d0e81543b2a1908343a0312eca64820ce61144bb299200b3984312eca64802f958144bb2992083e560352eca68420e411154bb29a100b9044334eca48620fb0a14d3b292180bec28321228290490620920e003e188) (h3N (h3N h3Z
 (h3U 0x102ab39a328bb38a189a29218904c3ab1920873344912cea86403cb0a0cc3b29218871e24912eca86403c5890e0190511214302510940c80e003e08a) h3Z)
 (h3U 0x1d818d0d1d9499d45950c8490d48402a19d50c84305222a876543201b26606a19d4d0806c9941c0340a48448510940920e003e069) (h3N h3Z
 (h3U 0xdd8150595d18485094d4508c280c90891089812884a0890c20e003e00b) h3Z)))
 (h3U 0x15891d95d814d14d8e05d60d184c50848261d950c04944450987654230146f11261d590c04944430987564230146f092a1d94c900525244a87653412050c90aa1d58c900525224a87563412050c88a61d9490c4146984a87652401351c606a1d950c8412f150987654321045c512a1d950c4091e941a8756432104bc4c261d590c84117124a87564310247a48700d02910c21480e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x4605075683262154676143512142309876543201c3740a61d950c4830d2229876543120c8260a61d950c40b211819867534120c8250a619d4d040b211419876543120c1448a61d950c40b05921c0324224424608a21280e003e109) h3Z)
 (h3U 0x1815115d49d85450d99cd4c84c8500261d94850c2ca5029875643210a2c8c261d950c842b41509876534210a9052225d950c842769429876543210a0c4c225d58d04829f12292110614301504910c20e003e0e9) (h3N h3Z
 (h3U 0x15367425216564543223411009875643120f25412619d50c843c79449865734210f1e49300c828a10a1812844908c0c08e003e06b) h3Z))
 (h3U 0x2a283b082bb1aa43213b90b190a10984c3b2a190848890530eca864210b18244bb2a1180afa60530cea842610d5214c33aa1081c4548350cae8462104d125432ba109832a44550cae86204f5110c4b3aa09903fb28514eac846211a0924532ba10983cb24582280c44860a40c40e003e168) (h3N (h3N h3Z
 (h3U 0x33839b02a23a8b10ab18aa0921185432b990a076044512aec48261baca150490512218301520910940e003e04a) h3Z)
 (h3U 0x6051537368742541655233242411008a57643201cfb80a295d90c8433e601a876524310a5340661d5908c4294b01a876523401b5c50661d58c9006d7121921112142884a0890c10e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLLLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x148da11d5d185d85915504508cc802a595cc5082c35089865724130b952226195cc85034448198567142309cf1226159cc85028ac419867534210cf8522259d50c84342142844c0548244450610980e003e0e9) h3Z)
 (h3U 0x320231aba2bb09b0939a9a3911a889004c3b2a11883fd61130eca86421169824c3ab21180c5d50950eca8420702140d43ab2190841d45150cae8260506510c533aa1900b5129114cea64803170a24533aa189034f28514eac864031489444b2ba118848b24580a80c88848940c80e003e168) (h3N h3Z
 (h3U 0x3102a02b1b3b1aba0b0aa1918a10543ab2189070544330eca86421c689250190514214302520910c40e003e04a) h3Z))
 (h3U 0xa8d00c62ea4f06ca82c6a6e86424820114aec86042cdb0254b3aa0190b34a1130eca84206b1d814c3b2a10982a660330eac82604c7d12543ab1882131144512eca86024c50a44c3b2a0811b2228312eac86024c089444bb2980a130324524221421510940c20e003e148) (h3N (h3N h3Z
 (h3U 0x312a2b02a33b39b3920998910a84c3b29a1086fec0530eca68421bf6824c32b9a0906fc44512cea86421beca24888830c180a844a0608940e003e08a) h3Z)
 (h3U 0x5468050673452747557263122411309867542310b8d4126159d04c82e2c249876543210b89086a195d0c48295a288976541320b74612259d4d0482e1948c0522228301520910910e003e0c9) (h3N h3Z
 (h3U 0x65567426623751254334121009865732041f2848a824908830a180a844848c0c40e003e02b) h3Z)))
 (h3U 0x1d9609009159c150d85594a059ccc44c90225d948d0410e602986753241043940a61d950c4808a422987654321034908661d950c84114a90987653421044ea0a619d50c840d7a30986753421030a8a2619d50c840832228967534210452522259d50c84113942897654321030a4c225d94d0840d7928897653421020c48a44450602910c20e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0xd49a1d155a1c4c4dd9144490d0802a595cc810754e04a965734021d4941261d5848d02e54848965712340cbb2066159c48d027f4448956712340c4f106259d4d084349144844c0541250450620980e003e0e9) h3Z)
 (h3U 0x1d8150c1081518559c84d8844d4c9026195d0c8427442198675432109ce94225d94d04827398892112180a84444508920e003e069) (h3N h3Z
 (h3U 0x2030293ab129b3389a9892190a04c33a9a09078989114eca80463df0c0cc33aa18906ed25114aec86205bcc90e01a0521218304510908a80e003e08a) h3Z))
 (h3U 0x3a32832a1a941b3a2b3a1ba299090880543b298210c32a1152cea28046f06824c3b2a1081aed60530eca8426108580cc3b298120bbb44530cea80624c50a244bb2988213ae28512cea82047008a0cc3b2a1810c3025130eca80642e349244bb2a00992ff24520a28421508920c80e003e168) (h3N (h3N h3Z
 (h3U 0x2032b392b09b22b91a1189a8a1004c3b299200f4cc0530eca64803d36814c33aa19086e744512eca68421d24914818910c180a88488610a80e003e08a) h3Z)
 (h3U 0x11d9415d89590d510d909cc844c840229d948d042b1601a875632410a0740661d590c806f83029875643120a62c0661d94490c312a429876543210c469062995d0c806f612191114211290448610a40e003e0e9) (h3N h3Z
 (h3U 0xcaac68a268c6a848462240140a40c44850c0541248460610a80e003e00c) h3Z))))
 (h3U 0x780236605140354634574178654152312089567401322fb8222559d040c8bee0489567410322f980a2559d004c8bdd0889567410322f74122559d0c480bd42889567413202f509261d9508c40a3a88987654321028ea1261d950c840b5282897654132028c92225d950c480a324489765432102c290a61d9508c40bc18898765432102f061225d95084c0bb14889765412302ec512484416028c0910e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6032458716735463476235143221008a75632410a69806a1d948d0429a5019876543201cfcc0a61d950c482f7b019865723410c4a88a6195c8d042d9a218967532410c4a50a259d4c9042d994190512218288488640920e003e109) h3Z)
 (h3U 0x2a033a932bc1ab3a0ac10ba18a109184c3b29a10848885130eca8624133d824c3b2a19084c360550eca2648129121543b281209cb448350eac268411e112543ab0992032e44550eac0482712510c53b29a0904d329114eca642812e4a1453ab1a09040825114eac4286126892453ab190a03c824584280c82888a20c80e003e1a8) (h3N h3Z
 (h3U 0x281a3413b2aa32b12a0a109899004d32ba1890779c0952ace68421de6814c3ab10a1876d90912aec24681db621421602a0924230320510940e003e08a) h3Z))
 (h3U 0xc0ae48e86b0ca8c8a84a46ec2642620112eca60284bc30444bb2980a13ccc0912eca60284f2e8444bab2189031c85130eca84260e994444bb2a09903b550912eca86420e4d184c3b2a19082a145130eca86240f14a84c3b2a11883c129124220b01484608920e003e148) (h3N (h3N h3Z
 (h3U 0x6a2aa8f0ca624e64a48c486220130eac82641cbe814c33a9a1086fc29130eca86421c80a14c32b9a10871f25130eac86421c90914888a108580a824888c0c20e003e0aa) h3Z)
 (h3U 0xd185d59521c99145d88d4890c4402a1d94d048301d04a876534210b2d40a61d58c8502ff4229875643210c0108661d94d0842fa1449876534120b7850a61d94d04827812292112180a824a0890c40e003e0e9) (h3N h3Z
 (h3U 0x1881501918c98d894d04c84514261d950c843cce049875623401f4c892814888830c180a90484610940e003e04b) h3Z)))
 (h3U 0x6375605450483276187435581762411320987654310251141261d950c04944502987654231038b09261d95084c0e2c22987654231050e91261d95084c143a4298765432103a489261d950c480e9222897654231045e61225d95084c11798289765421034ba606259d508c412c14489675421304b050a259d50840d2b94189765423102de49225d95084c0b792289765421032dc48700c888a0c21480e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x14185c1591498d9461cc90c488c502259d5084c33a422a867541230d8290aa19d50480f672419876543210aec88a61d950c807232218976541230da460a25d950c842ca922c1140642450608a40a40e003e0e9) h3Z)
 (h3U 0x605743751475546325621212341300a875643120af981225d58d0482bde029875634210af509261d590c842bcc2198765432109fe91261d950c4829924292112180a88460610910e003e0c9) (h3N h3Z
 (h3U 0x30ba32ab29a9141b89219908a004c3b2a190878cc0330eca68205cee10d433aa180973b44314eca86205e0090d0490514181288488640a40e003e08a) h3Z))
 (h3U 0xca8c4246ad0e86c86eae4a86428a20150eac86421206844c3ab1a090480a0930cae468211b2124c3b2a091840832150eac28640fdcc44c3b2a19083c430350eca28641154a44c33a98a1043328930eca40826ccca0cc3ab2099041926150cae26840b8c925432b810a1aca24380641450604a11140e003e188) (h3N (h3N h3Z
 (h3U 0x38ab1282a1bb3b3091920a190a8543b292188729a0330cea84603ca58144ab389a1075224552cae62805d4890c848850c140a44450620a80e003e08a) h3Z)
 (h3U 0x9815118ddcc9c8d909ccd5048454261d58850c3382849876540321cd2a0661d581084eb92218976523410c7c51225d590c84332130c1140641424604940c40e003e0a9) h3Z))))
 (h3U 0x1ba32c02c313a302a1a38ac0933aa310891844b2b980a10a3c1112cae6208428f0244b2b988210cdc0512cae6028436a8444b2b988210daa0930cea6842019a244c33a9920806688930eca864202ba214c3ab2190809c52112cae826402394444b2ba189008e50912cae86420275414c3ab219080c54a112cae826401512444b2ba189005448912cae86420159214c32ba18900c145130cae82640305124c3ab219080cf32130cae826402c8c44c32ba18900b230930eac864202bca84c32ba099006529130cae86240194a2481860c04910e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x180d50e1d58dc9190dc958850494402a19d4508c314d0189756420319fac1225d5908c06e8b029875643210ca2892259d4c9043109448a67524031b7a50a299d50804edf14190914211281490640940e003e0e9) h3Z)
 (h3U 0xe6ca08cac08a62c4e86f02c4482264a112eac648210ba1244bb2a1180c2884330eca864032f9244c3b299200cac48930eca864030f1144c3b299200b7844914eca684032b8a444bb2a10984b128514eac68402da89444bab2109835c24580a44450602a40c20e003e148) (h3N h3Z
 (h3U 0x8cc0a8086ce84ceca464a2422a6134eca84621dd582543b2a190877660352cea80427dd120cd3ab209816e924934eca82407dc490e02a1120622290450608a80e003e0aa) h3Z))
 (h3U 0x303aa1a3a91b3ab39bb2aa0b108992004c3b291a08369a0530eac64280b96114c3ab219082e084330eca86420dd1284c3b2a190833e2a130eca86420c54a14c3b2a19082dd26130eca68420ad49444bb2a190829224524224301504890c20e003e128) (h3N (h3N h3Z
 (h3U 0x3219b202a13311ab3a8910a98a044bb299208716c0530cae68421c55144818910c180a90488610910e003e04a) h3Z)
 (h3U 0x81855159cdd85158d21d14c48c48261d9508c42f35089867543120ae8942619d44d08296a449865742310b888c225d944d082f11848965741320bbc4c22595c50c82ec928c0524220c24602a20a10e003e0e9) (h3N h3Z
 (h3U 0x18c15985d1898915084c90c54261d950c40bcb9818957643201f3a50700d0491114211302520910940e003e04b) h3Z)))
 (h3U 0x19cc5550e189c1508e195d915a1084c842295d90408ce06088a57640123381812255d90408d2fe0289675401324ed422259d5040c93b50489567431202710a22559d04c809c424895674213037308a61d9508c40c7288987654321031ca1261d950c8412928298765423103fe92261d950c840ffa44987654231028c8a261d950c840a322498765432102c288a61d9508c413a18898765432104e861248441602508980e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x7026455634564571813671312432009a67514230d8d80a699d4508c36150489675324109dd09261d94c8502a44228976541230ba88c261d950c843442229876543210cb64c225d9508c432a92492110580a84490620a10e003e109) h3Z)
 (h3U 0x760543035045367624236212143150a875632410a6740a2559d084c298c228956743210a6108625d950c8429918892112180a82448510980e003e089) (h3N h3Z
 (h3U 0x323aa2bb0932b9339889aa1118804c33aa188174e48330eac86205cc110c4bb29a09078930512aec68241df891602a0322222430608a40a40e003e08a) h3Z))
 (h3U 0xcae28ca8e906a2c8a8446ec4646220130cea602851a3044c33a98821468c0950eca80264bd284543b2a08192f4a0930eac86240d12144c3ab2099034484912eca826411952444bb2a189046548930eca84620eccc44c3b2a19083b330912eca84620e309444bb2a190838c24924220b015048c0a10e003e188) (h3N (h3N h3Z
 (h3U 0xac8e0c20a8e268cec662468442a112eac86241c8f0244bab218906f0c0530eac86241b59114888a108580a90490608920e003e06a) h3Z)
 (h3U 0x4765057215463547424361323621008a75623410a6b806a1d94c904329d019876543201a6cc0a61d950c4829bb01a875634210c4a88aa1d58d0806d9a218a67542310ca450a29d94c900728941905122182844a0620920e003e109) h3Z)))
 (h3U 0x1d94920d1949d1945c95c588d5044cc8026995c0d084c4e108a567124303e38226995c090c4f8510896573124020d2422595c508c0c2c8898657321402a12062559cc490081c50985673214029710661d950c840cb25098765432103de90a61d94c9040f523098765234103dc8a2619d4d0840f699098675432103d860a11301508520920e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1519610e5d894485d5590c8450c80261d950c8075be029867543210d6d40a61d94c9042949829857624310a5250a6195d0c8429492290912218301510941120e003e0a9) h3Z)
 (h3U 0xc84b06e6ea08a2ed0c2e8c6224864a134cae64281317044d32b990a04acc0934cae642813568244bab120984bf91112cae426812a2424c32b891a04ce90330ace46280b7a2444ab3909a02dd88930ace24680f6e20cc3b29a10849049130eca864211312244bb2a190840e28908980a82460640940e003e188) (h3N h3Z
 (h3U 0x3902a03b3a398b22b1a0b2918a90543b2a109874148352eca62841e0ca2602a0322228308520890c10e003e04a) h3Z))
 (h3U 0x68a2d0ec8acae4ae6c426a84426820134ace04682d47084d2b3891a02e7a2152aec24861016844c3ab189202dc92130cae64280cde40c4abb189203078a130aec28460f96244c2b3990a03da88330cea64821039184c3b29a10840132108980a88488508920e003e148) (h3N (h3N h3Z
 (h3U 0x2b2a93a322b39a1aba1909908804c3b2a1188741a1112cea68241ceca444b3a990a073e28512eac68241c049460492110611301510940c20e003e08a) h3Z)
 (h3U 0x170450568356442667213254211309876543210b04c0aa15d9048c306222a867542130b90886a59d4d0842f99488a65734120a8e4a269d58c8502c6922c0940621430510940c20e003e0c9) (h3N h3Z
 (h3U 0x605305464625265235411421309876543021f52c12a1d94c9043d3a448a75623401f4e49300d0290914214290444620a08e003e06b) h3Z)))
 (h3U 0x1b28ba32ab43a131ab98a92211098804c3ab1a1082dbc0930eac68402b6b014c3ab1a1082d9a0530cae68240b62114c32b9a1082d784330eca68420af9224c3b29a0902ab48530eca86240b40c14c3b2a19082cf285242243015108c0920e003e128) (h3N (h3N (h3N h3Z
 (h3U 0x80aec6c4e2a8a8cec242a264680152eac64821b6e814c3ab219086d984330eca68241b4ca14888a0c0542248444640920e003e06a) h3Z)
 (h3U 0x605305406455477264275214321130a867534210b42922a19d50c842cfa41a876531240af660a61d94d048280128a0322222304520888a80e003e089) (h3N h3Z
 (h3U 0x1901501d84d918d14c84c850942824888830c180a84484640940e003e00b) h3Z))
 (h3U 0x42831b92aa31ba9223b1b92b211888804c33aa190849189112eac8640325182543b2a1180c3c50950eca84206f2140d43ab2190842745150cae84602e6910c4b3a9920843928914eca86240f2ca14532ba11883b824580a80c90848940c40e003e128) (h3N (h3N h3Z
 (h3U 0x3299ba82a0bb993b220913218a84c3b291a00f36c0530eca46803bb2814c32b9a10876644512eca86421b64a14888830c180a90488610940e003e08a) h3Z)
 (h3U 0x642376543753542661571513224009a67520341d13822699d480d06be50898576342109d10a261d95084c3442889876543120c3a4c261d9508c428592892110580a42448608a20e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLLL : E19B.Tree :=
  h3N h3TRLLLL (h3U 0xace8500ce5086690ae2e2884ca6ca462240134aec246081f7014d2bb091a007dc0350eac286041fa81543ab0a19007ea0330eca84260222214c3b2a108188888330cae608421318444bab0a01905660912eac486021118144bab1218804460330eac6482021d424c3ab2118808450530eac8460221140d43ab2190807945150cae82460189115432ba090186244314cea8642013ca44533a9920805928914cea84260114a14533aa108184528314eac864201dc9444b2ba118806f24512cae846021bc90c88848940c80e003e2e6) h3TRLLLR

set_option maxRecDepth 100000 in
private def h3TRLLRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6217055034762672174653542411309876542310d1941261d9508c434b5029875631420d2b09225d9504c82e1144a976531240d0050aa5d950408edd9418975641320afe492a5d590408eb7121c0322228308508888c80e003e109) h3Z)
 (h3U 0xac08ea6a0e82a2cc4e8ec4a4682246112cea864212822144bab2190840d60930eca84602d99814c3ab2099045850550cae64821015124c3ab209902ba44514eca6482104ca244b3aa109837028512cea84206dc4a0c53ab2118836124914cae82460c40914532ba09813de24380684484860920c80e003e188) (h3N h3Z
 (h3U 0xc20a808ce8c6e46ec2a6846422a130eca64281d75114c33a9a0906da29130cea82461d10a14c3b29a09075325130eca84261c8c9150490510618301510910c80e003e0aa) h3Z))
 (h3U 0x33821a82a32c21b3ba9191bb109188a04c3b2a190832ec0530eca86420cb6824c3ab2109832c84530eac86420cae10cc3b2a190832649130eca86240c8d2144bb29a09030c29130eca86420c68a244bb29a0902c425122228301520890c10e003e128) (h3N (h3N h3Z
 (h3U 0xa062ce0c4a4c2c8e8c84862624a134aec60285bcb04452bb19020ef1a0912ace68241bba14490882c0521224310540910e003e06a) h3Z)
 (h3U 0x1951c11d48d1d95191558848cc4840269d58508c28ce01a976541203a3340a61d950c086dcb049875642310b5a89225d9490c06d694490914214290484620908e003e0a9) (h3N h3Z
 (h3U 0x760430572521653453221631409875634120f3d812814818a10a180a90484620920e003e02b) h3Z)))
 (h3U 0x18114d5261c619d1490d8590c95c8c484026959c4c90107e01a96571234041f406619d480d048b308897652304122cc1261d9490c04d23029876514320228c0661d950c840baa889876542130364a0a61d950480c97281987654321033e8a2619d508c40f32249867542103332886259d508c40ba944896754123036450a259d50840c9714189765432103cc4a2259d508c40cf924897654120333248642448844940c80e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x564714376553372642173241521009875643120d4cc1261d590c842d3b029876532140d5090a61d950840f56a419875632410d3089261d58c8502eea229875642013cea88625d94c8503469428975632410d6249225d58c850335922c1140641444860a40c40e003e149) h3Z)
 (h3U 0x282b202a3b18ab923b34389192089184c3b2a1081c7d84330eca86043395214c3b2a1009cd648330eca86043211114c3b2a1009c6e44330eca8460336cc244bb2a1009cc730330eca84603340a244b3aa1009cc428330eca846030349244bab21009c0c243812814888a0c21480e003e168) (h3N h3Z
 (h3U 0x3b029a32ba1bab9b8a091aa110b0543b291820f43a0930eca64821b52124c3b2a118876d26112eca84621bd092490882c0542248444620a10e003e08a) h3Z))
 (h3U 0x30239283a231abac32a3bb2989918890543b2a18903baa0950eca86420fd2814c33a9920832884930eca64280d2a114c3b2a190832084330eca68421069144c3b2a189043630512cea86240ff8a44c33aa19083b128922228301508908980e003e128) (h3N (h3N h3Z
 (h3U 0x10c0a0aec8cac6ee2c482a626448130eca48261c49114c33aa189074528530eca86241c9c9160490512218301510940c20e003e06a) h3Z)
 (h3U 0x670540467326146731372521413250a875643210c308a2a15d8c90430ba249876532410bc8612619d50c482d29489867543120bfe4a261d9504c82f0124a0522222430602a41210e003e0c9) (h3N h3Z
 (h3U 0x670506462617423452323114509875634120f3b0870150491114180a84460608a40e003e02b) h3Z))))
 (h3U 0x1d91410d59081d94dc59a0dc51ccc84494261d950c840a0e02986574321028108a6195d0c8049f4219875624310276a2261d588d0409b2829857642310276942615d8c90409b242897653421024462225d95084c0861828967543210244542259d4904c08614289657432101f44c22559cd08407d12898657213401d048a82490890c05120e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1418a1cd19950e14d5d18c4c8504802a595d004cb56e02a965740132a5b422a595d040caf1d048975614320cc3222255d8904c2864488957621430c3d112615d848d0314c429867534120c9e52225d950c842e3944842c0542250450608980e003e129) h3Z)
 (h3U 0xc6ea0a808cae6c4f06d0e482482264a150eca8462135b00cc3b2a190848384530cea82604dfe10d433a99200c7244950cea82604ded10d43b2a1180ccd30950eca86403298c0cc33aa1180ca228330cea84602f9c924c3b2a1900b0f24342248444604a21280e003e148) (h3N h3Z
 (h3U 0x3202339b2989aa3a8b18a910a1004c3b2a118877660914eac86205ba094602a0324212281490608a80e003e04a) h3Z))
 (h3U 0x2ba133b2a19b391aa29132a0990a08044b3a881923aac0912cea20468ea70144b3a90218ba8a1112cea62840e9e1244b3a9892032784512eca82640e994244bb2a09903a54a130eca86420e91214c3b2a189039626124220b01450608a20e003e128) (h3N (h3N h3Z
 (h3U 0x302a01a933b38b3b1a918a091aa04c3b29920872ca0530cea86421bed1444bb29a1086ee25112eca86241c90914888830c180a82488610a80e003e08a) h3Z)
 (h3U 0x1c981501194c5d8dd1c594514c8c482619d50c842cba489867542310ac091261d94d0842fb2288976542310bf861225d950840eca1818967534210bf44a22595d04c0afc121c0322221424604a40a80e003e0e9) (h3N h3Z
 (h3U 0x474675567321375534622311009875643012f3e8870250190512218302510940c20e003e02b) h3Z)))
 (h3U 0x60415479813743286543628613535221008a567143024df80a2959c50c8137e01a8576413024df40aa15d904c8137d0198765430212fcc1261d950c804bfb0298765432102fec0661d94d084102a44987653412040890a61d94d040902241987564321050489261d590c480fd22298756431023f488625d94d08414114489765341203f450a25d94d0408fd141897564321040a49225d590c48102122897564310240848642448860a20c80e003e267) (h3N (h3N (h3N h3Z
 (h3U 0x900d918150d5c5ce1d8554c584890261d950c40b5ec21a867543021da290a619d4d0483022228a76534201da261225d950c84302124c0940a44450602a40a40e003e0a9) h3Z)
 (h3U 0x18094150158994d499cc9904cc8450261d950c842b8e089856724103a9d0a269d940904eb51848a76512304ad86062959c0d04a9e924a2120a22302520884a40e003e0a9) (h3N h3Z
 (h3U 0xc0a8ae6ecca4d0c6424268426a8152eca86421ce51254bb2a190877344314cea86421d6c92501909109812884a0640a40e003e06a) h3Z))
 (h3U 0x3ab02a1b0239ac39b90a4133921889284c33aa190838249130cea648211c5224c3b2a190837f48530eac864211c5144c3ab2190838844530eca846210b8c24c3b2a190843129112cea64821184a24c3ab2190846025140a44450848c05480e003e128) (h3N (h3N h3Z
 (h3U 0x3a02829b239332a1339a9090a0984c3b2a091870ba1112eca64821c00c244ab39a10874a25112ace64821c209260292111210b015108c0a10e003e08a) h3Z)
 (h3U 0x7062056538465471371461352431209876542310ce540a61d58c508337c24a876542310cd691269d94c49032f942a976541023c94506a5d590408eb6921c0322228308520888c20e003e0c9) h3Z))))
 (h3U 0x3ab214032a18a1cc3b132a141ba13a989080453b2a18108d3c0914eca8640234f01453b2a19080d3c0350eac8604216e82543ab2190085ba0550eac8642016e80cc3ab219080d284930eac8624034a114c3ab218810d284330eca6804216d824c3b29a10085b60530eca6842016d80d43b29a1080d248950eca6824034921543b29a0810d248330eca86420330c24c3b2a18900cc30530eca86204330c0d43b29a10804e28950eca68240138a1543b29a08104e28330eac86420138924c3ab2189004e24530eac8620413890c888a0a41140e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7206543604547731575141643213209876532410bb091261d950c40b50a419875632410c1e89261d590c40b042218976534210d2652225d94c9043209448975634210bfa4a225d58c90431d124a0321228422604a20c80e003e109) h3Z)
 (h3U 0xe4cac0a80c68a8e662f0e268628244a112cea864212ce814c3b2a109833184512cea8460310e10cc33a9a1084c149150cea84261301214c3b2a190841345130eca86420ca91144bb2a11884b130512eca86420fbc9444bb2a19082e124581244450602a40a20e003e148) (h3N h3Z
 (h3U 0x2b391ab231a9931aa209908a100453ab21018f71c0914eac80463dc28444bab18a1075884930eca86421db922490882c0541228308508980e003e08a) h3Z))
 (h3U 0x20328bc32a9ba30b223912a3919188805433aa0099372c1150cea80246dc7015433aa0118a9aa1150cea80264b56824c3ab2190830d85130eac82640d76124c3ab2091834e84512eca82460db9244c3b2a118831b31112eca86240c049444bb2a189033724924220b015088c0a10e003e168) (h3N (h3N h3Z
 (h3U 0xe4acc0a68eca8ec6a628486224130eac86403c47014c3ab21900f09a0930cea86421b90a24818910c180a884a0890c10e003e06a) h3Z)
 (h3U 0x4765075605434176146433211232509867543120bc140a6159cc9042eda248975632410a04612255d8d08429b94291111218301504940940e003e089) (h3N h3Z
 (h3U 0x1a0041511d884dd144c8990c5430149089109180a884a0610910e003e00b) h3Z)))
 (h3U 0x2571663845549873546328726134211008a576430214cf812295d90c40932e028a576431204cb806a1d950c80515d02a87654321045740661d9490c4102c2498765432102b508a61d950c804ad4219876534201456c0a61d94d084115b01a87654231040a892a1d94d0840ad222a8765342012b488629d94d0841369428a765342014da50661d950c48097922987654310225e48648448510940c20e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x63257653054766382714411243250a867532410d8740a61d94c8502a4c229876543210a3d086619d50c8433fa288967543210d224a2259d50c842e512292112180a82488610a80e003e0c9) h3Z)
 (h3U 0x165563605425747627653422141309876543210a478226159d0480e8ec309856724103a2f0a269d940904e8f984a975641302a124c22959cc904285124a0320a22302520884a40e003e0c9) (h3N h3Z
 (h3U 0x322a2b39b39933a1199228908804c3b2a190877d60550eca86241c4911543b2a1810f7944312eca86241c6091604a0324221428510940c20e003e08a) h3Z))
 (h3U 0x3182b902a3243a8b1a13b8b1a0899128543ab1a100c5dc0550eac86420fea82543ab21900b6aa0530eac8462106e124c3ab218902ea84530eac8642105e10cc3b2a190845b48530eca86420f94a24c3b2a190835328530eca86420b78924c3b2a19082c4245242243015088c0c40e003e168) (h3N (h3N h3Z
 (h3U 0x123301ab3b89a0b3a2a091899284c3b2918a070f48530eac46821d1d124c3ab118a074144512eca64281c3ca144bab1920874724912eac64281d0491608a2120a22421602a40c40e003e0ca) h3Z)
 (h3U 0x7564050435667257672463122411309876532140c9d44261d948c50326d089857642301c990c2615d890c06efc28a875610432c68892a5d941084f17988a976502413c60612a59d5040cb17150c0320a22302520920908e003e109) (h3N h3Z
 (h3U 0x8cea68ca44868642a4a62201806814888a109182290490888c08e003e00c) h3Z))))
 (h3U 0x605470543046715643237264371312215098765432013b980a61d950c840ee60198576341203b310a615d8d0408ecc4198765342103a6a2261d950c840e7a82987654320139ea066159cc5080eba2298567314023ae88661d58d0840b718898765421302a660a61d950840ca998198675342102f8522619d4c85007e14298675321041f85062595cc8500cb922896573210432e48688484850c11280e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x181c814150dd91458d9c504d490c482a19d4d0806d35029867534120bed08aa1d94d084358a828a67543210b9c50a299d50c8072e1418976534120a6648a2595cd040b10121c03212243044a08a0c80e003e0e9) h3Z)
 (h3U 0xc0a6b0e4a70ce8ca82c6ce822842640130eca86025383024c3b2a18814e0c0530eca86024e0e824c3b2a1881383a0530eca86420e01124c3b2a189038044530eca86420e78c24c3b2a189039e30530cea68420e78a24c33a9a09039e28530eca86420d74924c3b2a189035d24524224421602a21280e003e188) (h3N h3Z
 (h3U 0x3282a029b3292b3139a1189188a04c3b29892073144512cea64281dcca14c3ab1a09075c25130eca82461bd49150490514210b01508920c80e003e08a) h3Z))
 (h3U 0x302a22c39ab43992139a31a2990890804d32b90a18401c0352eac84026e56825432ba11882aaa0330cae86402d2d814c32ba189034a60350aec84261001214c2bb218093ff48330eca86420e40c244bb2920983d930530eca86240c00c0cc32ba189033b24322228422520890a40e003e168) (h3N (h3N h3Z
 (h3U 0x302a029329b3a33a11990a0990a84c33a9920873ba0512eca86241b8c914908830a180a82488610a80e003e04a) h3Z)
 (h3U 0x6035054035627662374611422314509876532410c2321261d94d080708481a865734210bf488a2995d08c429c924a0512218301510910c80e003e089) (h3N h3Z
 (h3U 0xd98151d1c489909914c9444c261d950c807ce144a875634210f284928149089108580a844848c0c40e003e04b) h3Z)))
 (h3U 0xe0a4c08a40a6cc2ae4a62e4c8262648112eca86420a77084c3b2a190829c90350eca84620a59284c3b29892029a48550eac84260a59184c3ab18a1029a44912eca26480a6ca144bab09a1029b24942222422602a20c80e003e108) (h3N (h3N (h3N h3Z
 (h3U 0x302a29ba892a1bb321190a10b1804c32ba18906d446112cea68421b50a44818a10a180a82488610910e003e04a) h3Z)
 (h3U 0x1419c4d9d94d0d4549dc9090904c402a1d950c482cdd04a857643210b3540a6195d08c42ccc249865743210b3108661d94d04829a1829867534210ac4512619d4d0482c614292112180a844a0888940e003e0e9) (h3N h3Z
 (h3U 0x610405476461436543231221509876543210f2b40b024818910c180a90484610940e003e02b) h3Z))
 (h3U 0x2b1a4392b223b21bb229b930990890054bb2990a048bc0952eca24680ee28854bb2909a03f2a1130eac48261056444c32b918a039790330aec84260b122844abb092182d088930ace64280b1a20c4b3a9a10848c44930cea48620ef8984c3b2a118840125108980a90490610a10e003e168) (h3N (h3N h3Z
 (h3U 0xce0a8604acac8ec42c2462848a6114cea86403b7701452bb1a010f64a0912aec64821cd21244ab3a10986e484530eca86421d5541490882c0522228310508980e003e0aa) h3Z)
 (h3U 0x1909c1541d0dc585919cd44d490c482a19d4d080741d029876543120d0508aa19d50c842a8a229a76534120a9860a69d94d040b409818a675342109de50a299d4d0806be941c0321228304520920940e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLLRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1c08d15981151c5591c548558c848c261d950c8434e6019867542031c11106a159d0084eeca218976541230d0260a29d95004cb1b1819876531240bd448a295d90048e9e921a1121218304510908a80e003e0e9) h3Z)
 (h3U 0x10ec0a846a2c086a8ece2ec6824682a4152cea86240d83024d3b2a1890360a0912eac42860a4a424c32b990a02df90330aec42860a4a2244ab3990a02df88312eca86420db1124c33aa190836c24908980a884a0640a40e003e108) (h3N h3Z
 (h3U 0x3a9ab43a13b30a2290a919218804c3b2a190876030930cea68421d80a250192112211302510941120e003e04a) h3Z))
 (h3U 0x1b28bb2a2a43b138a1aab91a11188804c33a9a108351c0530cea68420d32824c33a9a1082e6a0530cae86240d2a114c32ba190834b84330cea86420d412144bb29a10834330912eca68240c30c14c3b2a190829724522228301520890a40e003e128) (h3N (h3N h3Z
 (h3U 0xca0a802cac688ec6ec84626244a150ace62085c15114c33a9a09070129130cea62481bd4a150490514210b01510910980e003e06a) h3Z)
 (h3U 0x11960dc1c815191159891c48d4484c2a5d941048ee66028a76504123adb41225d94c9042dc4248976532140a8b08a25d95048c2e7a509876543210b564c225d9508c429e12492110580a84450620a10e003e0e9) (h3N h3Z
 (h3U 0x46554665623264234511321008a65732401f4048700d0292111214282448620a80e003e02b) h3Z)))
 (h3U 0x5874703845024766371653763153121240987654231049580a61d58c8500a042298765432013b308661d948d00524244a87653142046890a61d950c804e0230987653241036c89261d95084c09aa22897654231047e64261d948c5011c982896753241045051261d944c9010d14289765423103864c225d58c9040c5124987652341021648a844848a0c05440e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x1595d011d4d58919d59c8c904844c261d5900c8756c219876543210ce2c2261d950c842f2b01a876543120c84922a1d950c086912419a76534210cec52261d9500c4b179419a75634210cb84a261d5900c4ae4921c0541244450520890c10e003e129) h3Z)
 (h3U 0x1c161855d94d049550c990c8904c402a19d50c4827c602a8675431209ef4126195d0c8427b42198765342109d6612619d50c8427594492112180a884a0890910e003e0a9) (h3N h3Z
 (h3U 0xa2c86eca8a4c2ec48846a24620130eca86421d2181543ab118a071244530eac86043c2910c4bb29a09078528512eca86241c9891604a0320a24430510940c20e003e0aa) h3Z))
 (h3U 0xa08e6c508ecc8a46aea68ce62624240152aec026850d70854abb009a1445c0952aec04682abe8854abb009a1399a1112eac84620a864844bab1a10838c91130eac64820e4e424c2bb219083f18a130cea64281121184c33a891a044e44930cea48620eb4c84c3b29a1083e231108580a82490510910e003e188) (h3N (h3N h3Z
 (h3U 0xe4cac0a68ecea6a2e826468c24150eca86025cbe82543b2a18096dca0530eca68241beca14c3ab1a10873424930eac68241d24914818a10a180a824888c0c40e003e0aa) h3Z)
 (h3U 0x1d515198150dd5c95cc988c48c450261d950c8071de049876543201c7580a61d950c8071cd029875634210c6289261d950c48319a229876543210af250a61d94d0482d492292110614301510940c20e003e0e9) (h3N h3Z
 (h3U 0x68acac6cca6a8426284420180642450844c0948248448620a08e003e00c) h3Z))))
 (h3U 0x54073606714728365681657857321321408a6573120436380a2995cc4900d8e01a876541032361412a1d9508c04d7d02a87654231035f406619d50c840d7442986754320135d10661d590c8047ab0298756432101eac06a19d4d0840cfa22a86753420133e886a5d948d040b01848a7653421029a60a29d94d0804a69818a6573421033a492a559d0c840a2922a95674320128a48644430520910a40e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x185815140dd11859c9c914c950844c261d58c508357c249876542310d2cc22a1d950c84349a489a76534120aaa52269d94c5082e19448976541032a4050669d58d0483301289a75631420be649225d59040cae6121c0340a44450508888c80e003e129) h3Z)
 (h3U 0xe6cac0a6808acc86e25042ec248426a130eca86421313014c3b29a10845e85130eca86240f3a115433aa18904ad48550cea8640336120cc33aa190829644530cea86402aed10c53b2a10984cc30512cea8642115c9444b3aa19083d524540648444608a20a80e003e148) (h3N h3Z
 (h3U 0x328a3282a1ba30b9b21918910a844bab1a100f82c0530eca86403e0a814c3ab2190872944512eca68421ca4a14818a10a180a88488640920e003e08a) h3Z))
 (h3U 0x29b123c32293b322ba9a1a909890a004d2bb009a132ac2134aec02486f53024d2bb009a12cea2134aec02684e868444bab209902a092130eac64820e464244abb209183a68a130aec68420ece244c33a990a03d846130cea24680f5d124c3b29a1083ad32108580a88484510910e003e168) (h3N (h3N h3Z
 (h3U 0xc0a8aa8c6e4ace8a4c642482620150eac82605cc6814c33a9a10871b29130cae86241c90914818a10a180a90484890c20e003e06a) h3Z)
 (h3U 0x751602654637453654157423132100a867514230be540661d95080c6773049876542301a90c0aa19d508c06d9a24a876542031bd888a29d94d0806db1248a67543021b6848a25d94c8412f592190910a18281490620a80e003e109) (h3N h3Z
 (h3U 0x65320546546625124345121309876543201f4f80a44450842c0548248448610a10e003e02b) h3Z)))
 (h3U 0x57065340456832563715683741214312098765431024f908661d950c8414430898765432104eec06a1d950c04935248a86754302150e90aa19d50804d24a41a8756340123788a261d950c0853aa22987654301236e88661d9508c054618489765420134e2606259d4d0481189489867542301482512259d50804d1694189756340124184a225d5908c0504124897564201341248702502911141480e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x11d98d595d18950e09cc4944508c02a1d95048c367e0198765423019e7086a1d94d0482d1a28a876543021b3e886a5d9504c0b631418976534120cbc4a229d950c40b24121a0920a24302508940c80e003e0e9) h3Z)
 (h3U 0x1d095198150c5dd4dc85944c4c890261d950c482c46029876532410a5289261d950c842ae2229867543210af451225d58d0842bc12490912218301510940c10e003e0a9) (h3N h3Z
 (h3U 0x52653613672614145324321008a75634201f1e48700d0292112212284444620a80e003e02b) h3Z))
 (h3U 0x3b302a302921c3a0a93a238b1a8909184c3b2a1908487a1130eca46821215224c3ab2118847a46130eac468211b1124c3b2a190842a32112eca48206bf0c0c4b3a9a10845929130eca46821104a244b3a92081c3f28330eac84621024984c3ab1218834825130eac46820f34924c3ab11a00b3024380642450844c09440e003e1a8) (h3N (h3N h3Z
 (h3U 0xca0a804ac2e6ecce2626486428a130eac86403d7510cc33aa190875428912eac64821cd89250192112211302508940c40e003e06a) h3Z)
 (h3U 0x54182765063752543747343211260a965741032ceb80aa595d004caba508a965741032c8941225d58d048325c888975631420cb7212255d850c82844489857612340c4d10a619d4d048328148842c0548244450608980e003e109) h3Z))))
 (h3U 0x2a439a13b2c1bb2a2a14138b2c318908980543b29a0810e0c0550eca6824038300cc3b2a19080cd88930eca64082262214c3b29900a09888330eac86420336124c3ab1902089884530eac6402826210d43b29a0108d149150eca4806224921543b29200989248350eac6804234514543ab1201889244550eac4802624910c53b2a18900df30514eca8620437cc0d43b29a1080d429130eca86240268a14c3b2a188109a28350eac68420350944c3ab2189009a24530eac8620426890d10910c11480e003e2c6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x67524545873155626143311432200a876532410d5380aa1d94d080751d029875643120a4d08a61d94d084318c219876534210d2250a61d950c8427f92292112180a884888c0c20e003e0c9) h3Z)
 (h3U 0x302941a3a3aa9b09b0c339aa0891a1004d32ba18904b9c1134cae86241332824c3ab120984a891112cae642812c240c4ab39209829389112ace42860ad62244ab3990a02a588330eca68421135244c3b2a190847e48512eca86421040a244bb2a190849f28508980a84460640940e003e168) (h3N h3Z
 (h3U 0x6c8a4cc86ac8684eaa24682420130eca86421df3044c3b2a190877bc0330eac86205b761444bb2989026e884352eca82047ce120d0490514181284460604a40e003e0aa) h3Z))
 (h3U 0xc8ea0a8c0b0e64ae4ac262ce2642648130eca86402e1f014c3b2a1900b86a0930eca86402e16814c32ba190838045130cae86240de5114c3b2a190834730930eca86420cacc14c33aa19082f129130cea86420a64a14c33aa190834b25130cea86420d18924c33aa190832724522220c30602a41220e003e188) (h3N (h3N h3Z
 (h3U 0x2b8342aa3289ba133a09a319108054bab11a0871d50534aec64803c74a0e01a0524224244450610980e003e04a) h3Z)
 (h3U 0x159c419d0951cd5085a0d4d084c84026995c8500ea06028a756214309cf806a1d950c842a5d018975634210af0c0661d590c842f6a229875632410b6c886299d508c06f5941909122182884a0608920e003e0e9) (h3N h3Z
 (h3U 0x18991d4d1519cd508c4d44480261d950c843d25028976532140f2048b024818910c180a88484610a80e003e04b) h3Z)))
 (h3U 0x653860545034728716357486147241132098765431204ef41261d950c840e3c2498756431024e7086619d50c80535248987654320149291261d950c804de228987654320127889261d950c84118184987654312047e60a259d4d08412a148987654321044c51261d950c4811414298765432103584a261d950c84090924987654312024448b014888a0c05480e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x5167030637426635853724322511409876543210d9d41261d950c843625019876531420b0f09261d9500c86ba421a876542130bce88661d950c807631419a76531420d02492a5d950480eb5121c0522228308520910c10e003e109) h3Z)
 (h3U 0x1d8150c184dd1cd1c954908490d458229d5850c0aaae02a875613402aab40a61d59048c2aa4228976542130a8694261d9508c429e2429876541230a8654225d950c8429e14292110580a88448610940e003e0e9) (h3N h3Z
 (h3U 0x282b3a190b338ba91a1298899204c2b3a1900f8b44330eca68241df4c14c33aa189074828530cae68241c4c91602a0322222430608a41240e003e08a) h3Z))
 (h3U 0x2b9322931cba430aa13a8a3188a1900543b29a108473c0550eca684211ca82543b29a100c71a0530cae864211c2124c32b9a09037a84530eca864211be10cc3b29a10843830930eca684210d0c14c33a9a10840f28530eca86420af8924c3b2a19082ab24522228301520911140e003e168) (h3N (h3N h3Z
 (h3U 0xcae80a8026c2ec46484624628ca130eca64821d4e814c3ab2190874f45112eca86421b90a44888830c180a84484640920e003e06a) h3Z)
 (h3U 0x9941595d0d5c899cd9d50c484c50261d950c843325089875634210cc70a2a1d94c508319224a976542310cb2612a5d9508c071b1818a67543120af6522a19d5080c6b6941c0320a22302510940980e003e0e9) h3Z)))
 (h3U 0x50671436478437651675452245723211008967540132405822259d5040c901604896754103240380a259d5004c90050889675410324014126159d0c4808f428985674132023d0926159d084c0d4c229876542310250a2261d950c840942849876543210360a0a25d9504c80ffa4889765431203fe91261d9508c40f298898765432103ca61225d950c480bb12889765413202ec492484416028c0a10e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x5027057698456651231754131322409876542310d7341261d5904c82c44249875641320b03086a1d950c4834c248a876543210d0052261d9508c432f944a875643210cb24a261d5908c42a6124c05222283015088c0c10e003e109) h3Z)
 (h3U 0x6eca0aa0508ecec2ac62c70a8422648130eca64281376884c3b2918a04caa1130cea846211ea184c33a9218838785150eca4286139112543b29a0904c231130eca4286134cc24c3b291a084b530350cea86421350a84c33aa09184b428330cea86420fc8984c3b29a1083b825150eca6482122c924c3b2a19083a824380641444604a41240e003e1c8) (h3N h3Z
 (h3U 0x3a83302a1b291baa9321909098a044b3a9a0816f528312cae86205c9490e01911142113024908c0c20e003e04a) h3Z))
 (h3U 0xc0a68f06e2a8ac2c8cae44c64248620114cae80462c97044532ba0118c23c0914eac80642f33014532ba0118c22a1112cae864210861444b2b98a1042084930eca86420e51444c3b2a19083db50512eca82460bf92444bb2a189039348912eca86420e452144bb2a109841629124220b01460610910e003e188) (h3N (h3N h3Z
 (h3U 0x32933a82a320bb38989a092192844bab1a108727a0512cea46821cb4a14848910c180a82488640940e003e04a) h3Z)
 (h3U 0x617053564765724687242351432109875643210bfb08aa1d94c90070a244a976524310be251225d94d040ae7141a975624310b2249225d58d040a77921c03212243025108c0c80e003e0c9) (h3N h3Z
 (h3U 0x64605462375752352123161409876543210f57806814888a1091822904848a0c08e003e02b) h3Z)))
 (h3U 0xe02cc0a840aceca886ea8ec48462642112eac86420beb0244bb2a1180af890330cea68420b6524543b299200ae648950cea82640b3521543ab21180ac144930cae84260ab91144b3a9a1082f529140a28428602a40c20e003e108) (h3N (h3N (h3N h3Z
 (h3U 0x28ba1bb2b10ab221321289990804c3b2a19086e160550ace86043b8110c4bb2a18906d830512cea68241b60a1604a0324224422510940920e003e08a) h3Z)
 (h3U 0x1c415918114d95c8d109d8914c4c84225d950c842d3d089876532410b4891225d94d0842cb1488976532410b0a51225d950c40ab99418975634210abe4a225d590c40a96121c0320a28424604a20c80e003e0e9) (h3N h3Z
 (h3U 0x650605465653536431231221409876543210f3340b024888830c180a90484610940e003e02b) h3Z))
 (h3U 0x2924339b3aa1339aa33a9a909889200452b380a11c3fc2114ace40286cbf044d2bb12180b30c0514ace0264925a824c3ab1218839691112eac2684105a424c3ab109a02a490530aec84621112284c2bb091a03d388530cea48620c4d444c33a91a083ad50512cea842611211844b3a920983d845108580a44320520910e003e1a8) (h3N (h3N h3Z
 (h3U 0x3282a0312a3131a239a1909890a8542bb1a010f6849112eac82461d9cc14c2b3a189071625130cae84261d289150491110a10b015088c0a80e003e08a) h3Z)
 (h3U 0x3027466571853486164371542231008a67540231b3d822299d5004cb476048a67540132d1b422259d50c482ac4288967531420ab709261d9508c4330a889876542310a108a261d950c842a022492110580a42308540910e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLLR : E19B.Tree :=
  h3N h3TRLLRL (h3U 0x8a0c32a4070ec090ec86f0e6b0cca846242112cae6028424b0444b2b98821092c0912cae620842870144b2b980a10b7a1112cae620842de824c33a9a10804789130cea6482011e224c33aa190805e88530eac84620239444c3ab2190808e50930eac86420275414c3ab219080784a130eac86240129244c3ab2099004a48930eac84260131214c3ab219080bc46130eac862402ed144c3ab209900bb44930eac846202c8c44c3ab219080b230930eac864202c0a844bab2189006329112eac8264018ca2490842c04910e003e2e6) h3TRLLRR

set_option maxRecDepth 100000 in
private def h3TRLL : E19B.Tree :=
  h3N h3TRLLL (h3U 0x642509187308524037654785346846527132109a6754132005b822699d50c48016e049a6754321005b80aa5d9504c8016d08a97654312005b412a5d950c84016d02985672143002b2226159c904c00ac84985672431002b20a6159c50c8014c81896572143002b1222595c904c00ac44896572431002b10a2595c50c8014c4198765413200250a261d950c48009424987654321002508a61d950c84012421986754321007c922619d508c401f244986754213007c90a6195d0c8401b228986574231006c8926195d084c01b222897654321007c62225d9508c401f184897654213007c60a2559d0c8401b128895674231006c4922559d084c01b122602a40a80e003e3c5) h3TRLLR

set_option maxRecDepth 100000 in
private def h3TRLRLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7054623537461462341753121542009876532401d2780a61d94c900701d029876543210c628a261d950c842eba228976534210cee522259d50c8428f1429876543210bd24a225d590c842dc12291114210b01520910c20e003e109) h3Z)
 (h3U 0xd08a0ae86c8e4a2a890426ec2644260114aec8246127f00d4bb2a0811c56a0950eca84620dd280cc3b2a1900c0660530eca86240d6980d43b2990a040044550eac86024c7d10c4bb29209840328530cea86240c88a0c4bab2190845024912eac46280cf09144bab1a010b0824320a28428520910c40e003e188) (h3N h3Z
 (h3U 0xce06c0a84c6e68e642a6844282a130ace68403dae10c533aa190875728552cae86421b7891602a0922228301490890c80e003e06a) h3Z))
 (h3U 0xc0a886b0ee470cac688acca82644220152cea20846ada8454bb292009aa3a0930eca84206c85814c3b2a109832060350ace60482c7d114c3b2a0190b1930912eac82046c24c0cc33aa1810b0229112cea60284bfca14c2bb1809230428320a28421510910980e003e148) (h3N (h3N h3Z
 (h3U 0xac8c88cac26a2868c2466a4420130cae86421bb6824d3ab11a086eb30934eac68241ba0c0e0190514181288448520980e003e06a) h3Z)
 (h3U 0x1d5901950cdc585514d950c48850802a595cc841283d02a875632140a7940625d950c04ad83049867534201b6a91229d59080c6da12291114212282442640a40e003e0a9) (h3N h3Z
 (h3U 0x630540113356672452132165408976534201f2c512814818910c180a84484640940e003e02b) h3Z)))
 (h3U 0x70654324586536187717362852421314009a5671234040f806a195d0c804b5d02a87564213023940661d59048c0bac22987564023125d08625d944108cd1b0898675340212c6c1261d948d04098301a876532410408912a1d950c804e5a41a97654231023651269d94c8500b4942897654310220a50625d58d0840d0128a9756423102ba49269d59084c0979228975643102204486424485048c0c80e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x6205740165546761345374315231209865741320d7508aa1d950c4835da429876542130ce460a61d950c807389819876542130c8a50a61d950840f231419865741230b0848a6195d04c0ac1921c0341244450610a41120e003e109) h3Z)
 (h3U 0xa0ce0a70c0a88e4a8ce4e48c8624226130cea2864112e214c33a8a18144b88312cae2684112e1144b2b89a0144b84350eca8264112d41543b2a098144b50352ace6284112d1154ab398a0144b44314eac8624112cc1453ab2188144b30334aec6824112ca14d2bb1a08144b28381284490620920920e003e188) (h3N h3Z
 (h3U 0xa04d068eca2ea2e6a8228466840134ace42861ccf0444bab120986d391112cae46281bfe40c4ab39209871989112ace46281db620c22602a0922230308540940e003e0aa) h3Z))
 (h3U 0xc84eac6ae0a8646c4e8ec46264822a150eca862410d701543b2a189039ca0930eac64820c3a124c3ab2109834a84530cae86420e9e10cc33aa190843449130eca864210789444b3aa19082b0249222283015088c0a10e003e108) (h3N (h3N h3Z
 (h3U 0x60a0ae4c8a42cce2828a464826150ace86241cc11454b3aa118873f28330ace86241bcc90e01a0910a18302508940c40e003e06a) h3Z)
 (h3U 0x1518c92159c591d4cd85cc5508840261d950c8430db04a867543201c3488661d9490c430a1849876543120bba60a619d508c430a1449867534120bba50a61d950c4827c122c0540648448848a21280e003e0e9) (h3N h3Z
 (h3U 0x657305475467246436511221309867534012f48c12a1d9490c43d02248a67524301f2c49300d02921112142824a0620a08e003e06b) h3Z))))
 (h3U 0x6478152057450367467745665342313210987653241024780a61d94c904096d02897563214022908a2595cd08408b421987654321023294261d950c84081a4298765432101e48c261d94d08407622898765432101ca88a25d94d084098988897654321026060a259d50c84096150896753421025650a48448602a10920e003e1a7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x180dd51c150d1958c9589c8484d450229d950c04a966048a76543102bc580a29d950804f56d088976543120c010a225d5904c82ed4248975641230a3508a61d9508c432da449876542310b5689261d9508c431222292110580a88308508980e003e129) h3Z)
 (h3U 0x312a3aa3b82a1ab30abc0b189899120543b29a100cd5c0550eca8642133682543b2a1900caea0530eca84621092124c3b2a18902ee84530eca8642108210cc3b2a189035044530eca864212fca24c3b2a18904a328530eca86420d0c924c3b2a190830c24524224301508940c40e003e168) (h3N h3Z
 (h3U 0xe60a06ca8ca46ce4ac84a246228130eca86421dfe844c3b2a1018f7944512cea64281dd0a14c3ab1a10876725130eca82461bc89160490514210b01520920c20e003e0aa) h3Z))
 (h3U 0x100a2ec64eca90ead08f0a8c8624426130eca86420e2e40cc3b2a18902fd60930eac86420bf5814c3b2a190829d60330eca64280dc521543b28a18133548330eac64820dc512543ab0a01933544312eca46280dc4a1453b2a098133528312eac46820dc492453ab2081933524382288444844a40c40e003e188) (h3N (h3N h3Z
 (h3U 0xa086cee4caa8c8ac6a248624620150aec80463caa84542bb21018ed7a0930aec82641ca6124c3b2a190872131130eca86421bd8c2490882c0541244450540910e003e0aa) h3Z)
 (h3U 0x1814415191cd449dcd891908c8c454261d5908c06fb6029875642301b3540a6159d0c842ada2898567432109e288a25d58d0842f81888975643210a0c60a255d90c842fa94292112210b01508940920e003e0e9) (h3N h3Z
 (h3U 0x620544736466732543132112508976532041f2648a824818910c180a84484620a80e003e02b) h3Z)))
 (h3U 0x150195c980e145c8dc49cd1d188c9045426195d0c4813fc2298756234103b8c42615d8c9040ee3089876543201282c0a61d94d08413aa88a8756143203aca0a619d50c8413aa50a8576413203ac90a61d5890c410418898756214303d660a61d588500cfe1819857642310410542615d8490c0f594298576124033f85062559d08c40f013089657243103c04a22595c850c0a1122986572140328848700d04921121120e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x1660540436647572785263524211309876534210d610a2619d50480f67a419867543201aae88629d950c483669828a76534201d3c4a2259d50c84322922c0540648444608a20a80e003e0c9) h3Z)
 (h3U 0x3068455674655437265232121431008975634120acd80aa1d590c482b3d049875632410acb09261d590c842b24219876534120a6a90a25d950c842b114492112180a84460620910e003e0c9) (h3N h3Z
 (h3U 0x640a08c6e88c70ea2c82ca462a4130eca62841d2212543b2a109870f44352eca62841e2092602a0322228308520910c10e003e06a) h3Z))
 (h3U 0x212b3c1a2039a1bac0b3b29b0990a9044bb2a190847cc0930cae846211821244bab21900c0984330eca842611dd415433aa1900ad949150cea84602bcd22543b2a11882d648512cea86421148a444b2ba190841d25140a444506028c0c20e003e128) (h3N (h3N h3Z
 (h3U 0x103a9a33b3a233b2a20a99188904c33aa109870ca0930ace86403c451444bab1920875330912aec68421d40a460291114210b01520910910e003e08a) h3Z)
 (h3U 0x181518815cc99c8d5cd9c8c85144502a1d590c843355089875634120cd341261d584d00aba4249a76534102cac522a1d94c9007241448a75643021c704c2a1d58c9006b5124c0320a283025088a0c08e003e0e9) h3Z))))
 (h3U 0x3012c1ba3a40aab21bbb0a3211b9298918804d33aa0109880c1134cea84026203024d33aa1081880c0552eca804262028454bb2a1009880a0952eca84206202814c3ab0a19005691130eac2684015a424c3ab0992005690512aec2864015a2444abb09a1005688912aec2648015a214c33aa190808d49130cea84620235224c33aa109808d48512cea428602151444b3a9209808544912cea486202151144bb2a190808d31112eca84620234c244bb2a109808d30530eca42860214944c3b29209808524930eca4862021491421602a40a80e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d899518150d59c55c48c4d44c890261d950c843526029876543210d4740a61d58d0842ff2229876534210af450a61d9490c42e012292111214301510940c20e003e0a9) h3Z)
 (h3U 0x2acc870ac0a8e6486f04ec6684422a130eca864212ef044c3b2a19084bcc0312cea48620d921444b3a89a0133084330cea602852a520d43b29209841845150eca24860e6d124c3b2a19082c844312eca248612e0c244bb281a094b530314eca42860dc49244bb2a190833524344241444604a40a40e003e188) (h3N h3Z
 (h3U 0xce086a0a4aca6cea4c428266428114eca80463ba7044d3ab19020f6fa0912cae86241d621444bab18a1076684930eca84621db524490882c0542222310508980e003e0aa) h3Z))
 (h3U 0xa8d026ec8a04caec4ea28ea4624826134ace26480d3f024d2b3891a02baa2134ace24680b8e844c3ab1209833d91112cae24680b3e424c32b918a030190330aec84260d4e2844abb0921833f88930ace64280c1a20cc3b29a10835731108980a90490508920e003e148) (h3N (h3N h3Z
 (h3U 0x38201ab12b132bb12aa189188a04c2b39a100f0c85150eca62841c3d4254abb0a18170225114ace42861be892610a0320a22302490884c80e003e08a) h3Z)
 (h3U 0x6457054057365262676351322311409875631420bb340a6195d0c842eba309876534210b7062225d58d08429f18289576432109fa542619d4d0842b094892110614301508908920e003e0c9) (h3N h3Z
 (h3U 0x605455637516467231134242009865743120f344a244441860c0541250448610a10e003e02b) h3Z)))
 (h3U 0x86260450467355127576227541314213098675423014c911261d950c80531c3098765423013b7092a1d9508c0525284a8765341204c2a0aa159cc9004a0a24a8657341203b888a29d950c8052f190897652340145c61225d949040d2e181a967532410476512a59d50840d1e941a9567430214244c22559cc9040fa924a9657231043ec48700d02910c21280e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x191c81414dd195852085d8c545088c261d950c84360d049876531420b1109261d9504c8322421a876543120d508a2699d4d0843601488a76534210afe4a2a5d94c904303124c0522228301520910c10e003e0e9) h3Z)
 (h3U 0x158dc5d9491958494d0d490c504802295d90408e8ee048a76541302a3980a2959d0c04a8dd088965731420a3509261d950c8428ca829876543210a1891261d9508c428424292110580a28308540910e003e0e9) (h3N h3Z
 (h3U 0x3932b02a1ab38ab891a09a8991204c3b29a10874528530eca86421d589160292111214301510940c20e003e04a) h3Z))
 (h3U 0xce8a0ae48c0a86c2aa4e62ec6242648112eca46803167014c33a99200c59a0530eca86421011484c3b2a19082b950530ace86420f99184c2b39a1083b745130aec86420c911144b3a9a10840429112cea68420ae4a144b2ba19083b726112cae68420f989444bab1a10832424522228421602910c20e003e188) (h3N (h3N h3Z
 (h3U 0xe40a0c6a8ca2ace826286a46824130eca86421d3a8244bb29920874d28912eca86403cdca0c4bab1a10871d24912eac68403ba490e0190512218302508940c40e003e0aa) h3Z)
 (h3U 0x14c9d99500d8d5d9519d4508c50482a19d4c8503246049a67523041c5f422259d4c5082984249876541230c92a1261d950c4830f13092110580a42450608a20e003e0a9) (h3N h3Z
 (h3U 0xa80a6cacce64c8a626422481812814818910c180a88484610a80e003e00c) h3Z))))
 (h3U 0x6743556381740543167257582621231408a5764013236d822295d9040c8db60489576410323a780a259d50048ce950889675410233a54122559d0c480df428895674132037d09261d9508c40ab28898765432102aca1261d950c840d1282987654231029e92261d950c840a7a4498765432102c890a61d9508c4077a2898765432101de89261d9508c40e898898765432103a261248441602540910e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0xd949d551e194c9d8dc545050c8802a1d9508c42d15029875642130ab908a61d950c842a84219867534210cfe52261d950c8432b9429876534210ca64a261d950c482a512291114180a824888c0c20e003e0e9) h3Z)
 (h3U 0xcac0a8c0a6e8b0e42eae90246248426130eca8642137a184c33a9a100cd649130cea4280737520cc3b29a100b8945130eac4280721910cc3b2990a04cf30530eca86421324a84c3b29a1084c429112cea642812f0a144bab21900c5a26130eca68421250944c3b2a109844724580a80c88888c11480e003e188) (h3N h3Z
 (h3U 0x1b02b0212b99ab3932a2909890a0543b298a1076b44934eca84621e0cc254bb2a098177b30334cea84063d00a0e01a1120a22302510940980e003e08a) h3Z))
 (h3U 0xe86ca46ecaca886ea2eae2c2428640112cea80264feb0444b3aa08193fac0912cea60284fe68444b3a988213f9a0912aec86240afe1444abb209902bf84930eca84620ed9444c3b2a19083b650930eca84620b45144c3b2a19082d144930eca84620fe0c44c3b2a19083f830924220b01484540910e003e188) (h3N (h3N h3Z
 (h3U 0x302b93aaba22a9b39a19098a10804c33a9a090738c0530cea68241cde824c3b29a09071b44512cea86421cd0924908830a180a844a0620a10e003e08a) h3Z)
 (h3U 0x205164673567156487434531231209876543210c1d406619d50c842c3a4898675412039f49066195d0c84305a289875643102b8888625d950480f041818957634210c024a22595d0480ea7121c0922221430604a40a20e003e109) (h3N h3Z
 (h3U 0x605305474256145435761221309876543021f22c12a1d950c843c9a448a75634201f2649300d0290912218282450604a80e003e06b) h3Z)))
 (h3U 0x30682791456274654287368351715432009a765431204d581269d950c84135602a9675431204d5412a59d50c8413550289576431204cb212255d90c84132c8289576432104cf20661d590c48132c4498756432104cb10a61d590c84133c41987654312043109261d950c8410c4229876543210433086619d50c8413622498675431204d888a25d950c8413612489765431204d848980a884a0640a40e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x1950d161c99584d89cc50c51488402619d5084c30e3049876543210d74c0aa1d58c50835aa24a857641230c3488a61d95084c3589829876542013c26606619d4c90435e1449867543102d5a506619d508c431f9249876542130c6448a61d590c40b1a121c0342242442860a21280e003e169) h3Z)
 (h3U 0x6054375751432136474263212416009876532401b2f80a61d94c9006cb5029875643210a4a88a61d94d0842c81488967543210ad050a61d950c842c512290314214301520910c20e003e0c9) (h3N h3Z
 (h3U 0x65420543573256123365121409867532401f2780a44441860c0548248448610a10e003e02b) h3Z))
 (h3U 0x8a4d0e6c6aacec48ac6e6482428620134cea86402f7b024d33aa1180b10c0552eca84602f7a8454bb2a1900b10a0512eac24860f6e424c3ab190a02a590530aec28460f6e2444abb189202a588512cea84260f891244b3aa118831344530eca82460f88944c3b2a190831324508580a884a0640a20e003e188) (h3N (h3N h3Z
 (h3U 0xca0a80ca6ec2c88e2682642644a150eac48621d811244bb2a118873928912eac64821d589250290914214301510908c80e003e06a) h3Z)
 (h3U 0x64237654517754637362153212400a967530241d01822a59d4c0906a6508a967530241d03412615d90c482b0c289857641320cfd09261d950c842f92889876541230a764a261d950c482a012492110580a44444608a80e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLRLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x205637675654523712164141433200a875624310a7380a295d908c429cd029865743120bdf08a6195d0c8433f4219867543210ca690a25d94d08432998291114180a84450510980e003e0c9) h3Z)
 (h3U 0x3403a299082ba2ba93232b3a09920918452b38a19040ac2134aec68240d8f0244b2ba10982aa92112cae24860a52424c32b990a02a390312aec24860dd2224c2b3990a03f588330eca86420db1484c3b29a1083e150930eca6842114d4144b3aa118841046108980a48310540920e003e168) (h3N h3Z
 (h3U 0x8ea6a8ecacc82c24e248a66420130eca86403da510c4b3a9920875b28512eca64821b6091602a0321228428520910c40e003e06a) h3Z))
 (h3U 0xac2ee048c06ae8ca8ae4ec8a6842642130eca86420b95484c3b2992082c050930ace84620d01184c2bb1a10831d45112cea68420b94a444b3a91a082c028912eac86420c749844b2b9218834025122228424602908c10e003e108) (h3N (h3N h3Z
 (h3U 0x283383a029ab28b31aa1918910a0543b2a0189702c1150eca86025bcf024c3b2a1900f0091150ace62841bf5125018a108981290482610940e003e08a) h3Z)
 (h3U 0x605420754675326464732321134150a867514230b8340661d95080c68f3049876542301ad0c0a619d4d0482dba228a67532140b5a48a29d950c40adf12192110a12281490620a80e003e0c9) (h3N h3Z
 (h3U 0x11995d0950d5c8d94d0848c440261d94c8107cfa229876541230f2a48b0250890310a18301520920c20e003e04b) h3Z)))
 (h3U 0x181506181500d15d94cdc944a19cc88450261d950c8411ed08987653420147740a61d94d084114448896751432043510a259d48d0051244198756342102450a261d590c48086422987562430132f086a19d508c4120a50a86753142047490aa5d9508c4104230a9765324103d688a29d950c481229829a765432102f64c229d94d0840be9288a765431201f648b02490602a20a20e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x6430646054735572635725321211409875634210d7b0a2a19d508c0732241a875643102ce688629d590c483391828a76543201d4a522299d508c431f142c0540648444608a20980e003e0c9) h3Z)
 (h3U 0x1159cd5d61849510d9884488c50c02a19d508c427950298657432109e308661d950c8427398298675342109e0522619d50c8427514291114180a90488888920e003e0a9) (h3N h3Z
 (h3U 0x3082a02a312a193a099a291188b04c3b2a190878ac0350eac86043cb910cc3b29a08173d28330eca86205c2090d0490514214302520910c40e003e08a) h3Z))
 (h3U 0x302a203a9a941b3bc39b39b2990908a0452bb2099044cc0352cea84026f1682543b2a1188323a0330eca86403081814c3b2a18902ee60330eac86420ffd10cc3b2a19083e328912cea4628100ca14c3b2a1810baf28312eca68420e409244bb29a010b0024324224422508940c40e003e168) (h3N (h3N h3Z
 (h3U 0x2a0b01b93a0b243932190a918a84c3b29920870544930cea82641ceca24c3b2a091872c28530eca82641bbc9250890910611301510940c80e003e08a) h3Z)
 (h3U 0x605347375456847526263212143100a875640123c5f812a1d59040cb176028a75641023c6142261d590c483164289875641320c5b09225d95084c3142448976543210c4890a25d9504c830f94892110580a88460610910e003e109) (h3N h3Z
 (h3U 0xcaaca26868c86a46842420140642448844c0944241460640a20e003e00c) h3Z))))
 (h3U 0x651736735470534456125746282421130987652043132b82261d94810c4cbe02987652043131f42261d94810c4c950498756432103190a261d58c5080c6c2498765432102b694225d95084c0a424889765431202c490a61d950c840a3a3089765421301d28a261d9508c40ce18898765432102ac54225d95084c086948897654213030651248441602a10910e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d8150c40dd4994d895c58850d48502a1d94d004aced04a876534102c1140a61d58c9042ebc249875632140aa108a61d9504c82f91509876543210caa51261d9504c82df9309876543210a7849261d950c8428a92292110580a844848a0c40e003e129) h3Z)
 (h3U 0x39ab3029a03a30b193a43209120891a84c3b2a19084c8c0930eca864210c6124c3b2a188149284350cea864032b9225433aa18904cd48530cea68420b99124c33a9a09034c44514eca86403354c244bb2a190835124940a44450602a40a40e003e128) (h3N h3Z
 (h3U 0x1ba33ab3992a1bb0a0b11a920804c3ab1218871e84914eca68421c0490e0190512181288460640a20e003e04a) h3Z))
 (h3U 0xa8ce810a068ecec442ce2ce8264462a130eca86420f46884c33a9a1083cd89130eac24860f21424c32b8a1903cb45112eca46820e70a24533aa1018ac928312eac86420ee89844bab010a1ba924380641424604940c40e003e108) (h3N (h3N h3Z
 (h3U 0x202b18bab9b229b23919092b0a004c33aa189072046130eca68421c811444b3aa190872026112eca68241c809449089108580a82488610a10e003e08a) h3Z)
 (h3U 0x6014574605427361537263522131409876524310abb09261d94d080679421a875634210b3488a29d948d042f8984a0524224301510910980e003e089) (h3N h3Z
 (h3U 0x25470536657364354121341209876523410f4c88680c888a108981290488610a40e003e02b) h3Z)))
 (h3U 0x1d1a60c109958151d09d861e148454c48c2a1d950c4092f602a8765431204bd806259d5080c519442896754201346510625d95080c4b3c2289765420132cf086a1d950c8412ba44a96754203145090aa59d50804d14241a875643210502892a5d95080c4c5222a97654201331488669d950c085461829a7654301251860669d590c084f01229a756430123c048682488610a40a80e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x158119559d0d50859c4e0848d08c40261d9504c835e4249876542310da4c22a1d950c842fea28a976534210d90522a1d94c9043601448a67542103d8c50669d94d0482bd9289a76531420acc49225d95040cb17121c0340a44450508908c80e003e129) h3Z)
 (h3U 0x7051566054265373526714233211409876543210b09412a159d0c482a8a289867532410afc512a59d50c842b614189567423109d84926159d0c48284921c0310a18302508940c40e003e0c9) (h3N h3Z
 (h3U 0x605476216164345231451235008975634120f1c4a244441860c0548244444610a10e003e02b) h3Z))
 (h3U 0xc0a60a8e8d046ac26c4e268e824246a130eca84603217014c3b2a1180c83a0930eca84602df2814c33aa190846f45130eca86420de5114c3b2a190842031130eca86420a98c14c33aa190840428930cea86420e7ca14c3b2a190834e25130eca86420d10924c3b2a190830d24524224421602a11280e003e188) (h3N (h3N h3Z
 (h3U 0x806caecaea8ac448ae424266820114eca84063cfb024d33a98120f5aa1112cea68241bee1444bb298a106d684930eca84621d5512490882c0541248308508980e003e0aa) h3Z)
 (h3U 0x1c118141194d885d91d588d489044c261d950c843235029876543210aed4066159d0408f26421a867542301cea90625d95084c32e182a976543120c94606619d50084e84921c1121228304520888a40e003e0e9) h3Z))))
 (h3U 0xc0a9008e64a08ead0e86ccea26a2d042624130eca86402377024c3b2a18108ddc0530cae6482030a124c32b990a00c284530eca6482028d424c3b2990a00a350530eca6420833540cc33aa19080d14a130cea64820249224c33a990a009248530cea6420828520cc2bb219080a246130aec648201a5124c2bb190a006944530aec642081a110c4bb2992080da30912eca64280368c144b3aa19080d02a112cea648202dca244b3a990a00b728512aec8642031c9844abb1920806724912aec6428019c91501921121840e003e2e6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x65723570543563657134412346120a876534120d5180aa1d94d04831cd049876542310a5309261d94d0482ff4229875643210c6708661d950c8429912492112180a884888c0c10e003e0c9) h3Z)
 (h3U 0xd0840e8a06e8cc4ec244e2ca26a4268130cea846211aa184c33a9218838585150cea46820e21125433a8921847f44330eca486212bcc4543b291a084ad30950cea842612c4a84c33aa19083f426130eca68420ee894543b298a1031e24940641444604a41240e003e148) (h3N h3Z
 (h3U 0x2b1a2b9b3193121b221298890804c2bb2098176260530cea82641de980d42bb2081977948550aec82047d7d20cc3ab20091f6f30330ace82065dc091604a1120a284215108c0a20e003e0ca) h3Z))
 (h3U 0xc6ea0a80c8f04a2c6e85062c824246a130cea84620dfe814c2b39920837a44930eca86420ba8c44c3b2a11882ee30930cea86420d68a44c33aa11882e528530eca84620d04924c33aa118834024524222428602a09280e003e108) (h3N (h3N h3Z
 (h3U 0x2a339a1bb1b29228b908ab1a100543b29218871aa0530cae86241baa114c32ba19086fb84330cea68241c64a14888a0c0541248448610980e003e08a) h3Z)
 (h3U 0x10159cc09d594d14d4dd2048c490582299d50c04ab7e048a67543102a4380a299d50c40af3d088967543210bad0a2259d4c5082944249876543210b9ea0a61d9508c429da2492110580a48308540910e003e0e9) (h3N h3Z
 (h3U 0xd89559d0d48d1950504c8840261d948d043c85028957643120f3448a40c50850c0541248448640a20e003e04b) h3Z)))
 (h3U 0x120dd581945d95cc911550d0a1c484c8402695d848d0120601a9675421034ad40aa1d95048c10fd01987654213036508a61d95048c09742189765104234aac22259d45008d2cb04987652341044ec06a1d94d0840d7228a8765423103f4892a1d950c840c8221a87654231049e512619d4c8501369429a7654102349c50625d94d0840f3928a97654231029a492a5d95084c0b4922897654310229448642448504940c80e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x631056548756382731284252311409876534120d8f44261d950c84362d029876540132b030c261d94c050af1c22a876513402d5a89225d944d00b65944a967530142d8450a29d950c8431b930a876523401adc492a1d948c106b6922c0321224308504940c08e003e149) h3Z)
 (h3U 0xd459d94995dc84d5190d090c4480261d95008c6a3e0898765402319d94226159cc050aa35048956743120a8b0a261d9508c42a22489876542310a3262261d950c842a198492110580a82448540910e003e0e9) (h3N h3Z
 (h3U 0x22b2a3c19208b13ab129889a1004c3b2a190878bc0350eca68421c24c0cc33aa189070928330cae86421de090d0292111214304504921180e003e08a) h3Z))
 (h3U 0x31ba82a033c22931bba091b2210891a84c3b2a1180c6cc0530eca864031ae824c3b2a1180b7ba0530cae862411a5114c3b2a190841731130eca86420b1cc14c33aa190840629130cea86420b90a24c33aa19082cb28530cea86420f98924c33aa190831224524220c28602a11280e003e168) (h3N (h3N h3Z
 (h3U 0x8eca02ea86c68a8c82264a46420134eca68205c8701543b2a11886d6a0330cae48207d4890c9089109142241460620a10e003e06a) h3Z)
 (h3U 0x604357054627547757625123214130a967530241cb3822a59d4c09072fd08a967530241cbd412255d90c4827ec289867541320cb109261d950c842a22289876542310b9e62261d950c8432e98492110580a82488540910e003e109) h3Z)))
 (h3U 0x1611810da1c995cc9150d895099c8c444026995c4d080f4e01a9567103243fb422a559c850c0f6d01896754203131ac12259d508c04a8b028967541320214c06619d508c40fd24498675430123209066159cc8500a6222986574210320888625d9508c40c998489765421302b460a25d950804c8818189657342103cc4a22559cc8500ae122896574210329248648442848a20a80e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7205502684326771567314135132409876543201d7140a619d4d04835aa229876534120c7460a61d94d040b1d9819867543120b0c50a619d50c40ac39419865734120cf048a6195cd040b3c921c0322222430608a41240e003e109) h3Z)
 (h3U 0xc08e6ae8a6530ac46c2a6c2e2428640114eca80642e23044533aa0099479c0914eca80624e1b014533aa0091ce4a1112eac86420de61444bab2099038084912cae824611be114c3b2a190844451130eca8642125d414c3b2a190836e49130eca86421195224c3b2a190839645130eca86420e55124c3b2a190839d44524220b01308508980e003e1c8) (h3N h3Z
 (h3U 0x303a02b18b13929b8b0a299118a04c33aa190878749112eca86421df4c444bb2a098174130312eac84603de890e01a0924221428604a10a80e003e08a) h3Z))
 (h3U 0xc6a850eac28ae2ace46c68c2648240134aec0268504f084d2bb081a1413c1152aec02864b6e8854abb082192dba1112eac86240ace4844bab1a0902b391130aec82640ed6284c2bb0a1903b589130cea62481045184c33a8992041145130cea46820f88c84c33a992083e231108580a84484510910e003e188) (h3N (h3N h3Z
 (h3U 0xa066d0e8c4eac650a86424a228130eca86421d0a844c3b29892073828530eac68421cd49460490314211301520920c20e003e06a) h3Z)
 (h3U 0x53647561847652545726212134300a876542310c2140a61d95084c2934229876543210a2d086619d50c482e51429876534210a684a261d950c4827512292112180a824a0890c20e003e0c9) (h3N h3Z
 (h3U 0x1958c149d59891cd48490450c225d94d0483d56049876532401f28892814888a108580a90484610a40e003e04b) h3Z)))
 (h3U 0xe0ca864cac6e428e2e8ac64e42862a0150eac82460bc2825432ba09902efa0530cae64280bba114c32ba18902ed84312eca86240b40c44c3b2a19082dd30930eca86420ac0a24c3b2a189029e28524224301504890980e003e108) (h3N (h3N (h3N h3Z
 (h3U 0x328b1282a1b1309a3a1918a10a844bab1a1086ddc0530eca86241b76824c32b9a0906d944512cea86421b64a24818910c180a844a0608940e003e08a) h3Z)
 (h3U 0x5062674605315761557234311232409876543210b4d80a619d50c842d2c429867543201b47106a1d950c482cd2229876543210acc60aa59d50c48282122a0922218301520910a40e003e0c9) (h3N h3Z
 (h3U 0x1d8150c95d99d19448d505048c248441602a1121228310510910e003e00b) h3Z))
 (h3U 0xeace0a8606e4ac4aac6450ec4862228130eca86240f418244bab1a10844a60530eac426810e941543b2a0118bc450330cae24860b39124c3ab0190a2ca44314eca64820f54a244bb2918a044628512eac8264122c98453ab092183df24982280c84844940c40e003e148) (h3N (h3N h3Z
 (h3U 0x2b239a830b09311a39091a0a1a8543b2a118874da0530eca86241c5e114c3b2a190876684330eca68421b4c914888a0c0541248448640a20e003e08a) h3Z)
 (h3U 0x1d1580998151d50d95d58c8c4c50482615d8d0842fd428a876531420bc0892a1d9504c828c221a967534210d12522259d508c432a144a0321221302510940980e003e0a9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLRL : E19B.Tree :=
  h3N h3TRLRLL (h3U 0xe08c4ac086a06a8ceae28ca8ef02c626424130eca86042293024c3b2a19008a4c0530cea8462028e224c33aa10980a388530eca8642028a184c3b2a118806984930eca842601a611543b2a190809850950eca8624026141543b29a0810a150350ace6482012112542b3990a004844550cae682041a110c4bb2a19080a032112eca4682027cc244bb2918a009f30552cea84620250a254b3aa109809428552aec8642020098543ab11a0807224950eac462801c891501910c21280e003e2a6) h3TRLRLR

set_option maxRecDepth 100000 in
private def h3TRLRRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x19815118ddd49d4995d04d508844c261d590480f462819875641203b2a886259d50c482c21428a65734201d064a225d5904c833d122c0540642430608920c80e003e0a9) h3Z)
 (h3U 0xa80c6eac0e4682ce6a8a2e642682a4112eca684032862244bab1a00946260950eca68402de142543b29a0813f950330eac86402b09124c32b9a0813ee44312eca6842119ca24533aa189046828512eac86420d54924532b9a0903e824580a80c90850940c40e003e148) (h3N h3Z
 (h3U 0xab9a3b2b8a931a1b1b291208804c3b2a189072830530cea68241ca0a160492112211301510940920e003e04a) h3Z))
 (h3U 0x32a3b02a1822bc2b193ab391990908a04c3b2a1188332a1130eac48620cc6144c3ab2190833084330cea84620c4128543ab218902ce46130eac46820abd1244bb298a1032d30912cea84620ca4a844bb29a10832529180a48444602a20910e003e128) (h3N (h3N h3Z
 (h3U 0xac8e6ca8c6a8ac68a426422840134aec62805be3014d33a98210ef7a1130eca86421bd941490882c0522228308540910e003e06a) h3Z)
 (h3U 0xc1855d19d951048d609cc90944c40225d94d0482e1e02a876543120b8541261d948d042e04248975634120b55086259d50c842de14492112180a844a0620910e003e0a9) (h3N h3Z
 (h3U 0x10c159d589958955084c84c5026195d00c87cfa248975631420f326130450292111210b01504940940e003e04b) h3Z)))
 (h3U 0x1411e0c9918d8951d589054dd8d445c8c02a1d59084c104e04a8765421302df422a5d950c08490d0498756214302612126195cc8500b1c8198576241301e5122615d8850c072c4498567321401e3106259d4d08410a2249867534210430522259d508c40f194489675432103fc50a619d4c9040b9928986753421025249211301510940c80e003e1c7) (h3N (h3N (h3N h3Z
 (h3U 0x3062845761748715364531524312009a75612430bf7842695d8850c331e088975613240a6b2222595c8c502a24818957631240d331422559cc850314c418967542310d248c2259d490c4333228844c0541244320520920e003e109) h3Z)
 (h3U 0x2aa143381b3a1b30b9c3b0a18a109284c3ab2189048884530eca8642136d8244bb2a1180cd160550eca64821305224c3b2a09904c048530eca8260534920d43ab1920843d44930eca826410e9114c3b2a098149844314eca84621314a244bb2a11884c228514eac84620fe49244bb2a11883f724582280c848a0a40c40e003e1a8) (h3N h3Z
 (h3U 0x80ac86e4ae8a2eca46ac448226134eca64281e20a14d3b2a0091f3c28334eac80247cfc90e01a1121228304510888c80e003e06a) h3Z))
 (h3U 0x8eca0aed0c0a86a6ec4a64ec4624228112cea248610ff014c3b2909a043fa0930cea86420e7d284c32ba190831246130cae68420e9d144c3ab2189034544512eca68240e7cc444ab3a18903a726112ace68240c489444abb1a10834524924224421602a10a10e003e148) (h3N (h3N h3Z
 (h3U 0x6aec4ace8ece68c26822648a40150eca68421d2e814c32ba109872d84530cae86421d2610c90890c0544242448610980e003e06a) h3Z)
 (h3U 0x141c990191951c99cd58d4c4c844902619d5008c6826089867540231a674226159d008c7105049856743120beb0a261d950c8430fa889876541320c3c52261d950c4830e94492110580a42448608980e003e0e9) (h3N h3Z
 (h3U 0x240557166586713165343221408a76543210f5448700d0490514181288488640a40e003e02b) h3Z))))
 (h3U 0x1d8150cc195011c95d8911c4c59c4848d42615d8d0048b3e0498576341022cf80a615d8d0048b350498576341022cd40a255d908c408b424895764213022d08a25d95084c0b2a8489765423102caa0a25d9504c80b225098765432102c691261d950c480b1a4298765421302c461261d9508c40b118298765413202c24c225d950c8407892489765431201e248a484416028a0a40e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0xc5a1c91419191cd1d5cd48c514482a595d084c335e08a965742130d414126195c904c2de4889875621340d232122595cc850325c819856724130a071222559cc8502d5c41844c0541244460640940e003e0e9) h3Z)
 (h3U 0xc4ea0a88af30c62a4cc84ac62686240114eca8642135f00d432ba1810c6fa0950aec68420dea80cc2b39a100c6f60530eac86240de980cc3ab219083e930930eca68420c44c0d42bb1a0903e928550cea86240c44a0cc32b9a10840024950ace86241000914c32ba19083ac24320a24430520911140e003e188) (h3N h3Z
 (h3U 0x3a02a81a3323b92329192890a0984c33aa109877aa0930cea68403de52444b2b9a10877125112cae64821c589260291114210b015088c0a10e003e08a) h3Z))
 (h3U 0x302a22c39a9c3b121b213b22899108804d32b90a183bec0352eac82046e7682543ab211882bda0330eac86402ef5814c32ba189032860350cea84260ef1214c2bb218093bb48312eca68420ec0c244bb29a010b8e30312ace48260e3c914c2b3a189030324320a28428520890a40e003e168) (h3N (h3N h3Z
 (h3U 0xc0a8ae06aea2ac8ce46422c8846112eca68421cb220d4bab2118872644914eac46821c68926029090c180a884a0608a40e003e06a) h3Z)
 (h3U 0x6035054057156125676234212313409876543210c0980a6159cd0842ffc229856734201c03086a1d950c48301a829867534210b8650aa559cd04827a922a0922228301490890c80e003e0c9) (h3N h3Z
 (h3U 0x56746536617253243135412008a67534201f3848700c828890a1812844a0640a40e003e02b) h3Z)))
 (h3U 0x76842505643348572544267753631211008a57643021507812295d90c408f76028a576431203dd806a1d590c804c3d02a87564321030f40661d58c904141424987563421032708a61d58d0804c9c21987653420130ec0a61d94d0840c3b01a876523410504912a1d950c840c9a42a87654320132690661d950c480b494298765431022d2506a1d58d0480b4922a8756341022d2486444505208a0c20e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x5671656054357725723864231231409876541320d5f09261d9508c4366b08a876543210c748a2a1d9508c434da24a976543210d86522a19d5084c3631419a765341209de4a261d950408e90121c0340a44450520908c20e003e109) h3Z)
 (h3U 0x1d591598150c5dcd1d84d0484c894261d950c482bae029876543210ab288a619d50c842b294492112212301510940c10e003e069) (h3N h3Z
 (h3U 0xabb329ba1a9a121c31a311288804c3b2a0811ee286150eca28407b891454bb2a180977b26112eca68205dec94601a0521224304504940c08e003e08a) h3Z))
 (h3U 0x10a286ceaeb2c64a8a864e2c6484220114aec826411fb00d4b3aa0811bf8a0950eca84620dce80cc3b2a1900c1760530eca86240ba980d43b2a10983e944530eac86420eed10cc3b2a19083ec28930eca86240efca0cc3ab2190833924912eac46280ce0914c3ab2189030524324221428508940c40e003e188) (h3N (h3N h3Z
 (h3U 0x2ca6e0a8c88caec2886a424426112cea60249d6a20cc3b2a190874060552eca62085c8d1154bb29881275044334eca80265d4c91608a0920a18290488604a40e003e0aa) h3Z)
 (h3U 0x1814c150149dd59195d909048c844c261d950c84339e019865741032bab086a19d4d084336248a867543201cd090669d9500c87171819856734210c544a2699d50408e87921a0522222304520888a80e003e0e9) h3Z))))
 (h3U 0x4320129bab1a383a1ab8c310ba2ab2089118542b3811a08c0c2150ace4068230304542b3881a10ada2150ace026842b684542b3881a10d4a0930cae6248014a484c32b8992005291130cae4286015e4244bab190a00c590312aec6248023e2844abb0992008f89130ace4286027a2244abb190a009c88312cea684201f54844b3aa190807d51112eca684202f92844bb2a19080be49112eca864201b0c844bb29a10806c31112cea864202a8c24c3b2921880d726130eca8462035c94422602890a10e003e2c6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x15418419514d99c8c9c55084cc850261d590c483534829867542130c7890a619d50840f1ea41a865742130bc288aa195d0c40b232218967541230d2050a2995d084c339922c1140622430608a40c40e003e0e9) h3Z)
 (h3U 0x302a02939b0b9a321929b142118a0ab84c3b29a1084c3c1112eac86420be2184c3ab1a1082f685130eca486212bd24543b290209ca748330eca48620d6d14543ab10a1847744950eac40826f0d10c53b2a18904c22a114eac86240fdc9844bb289a1049a24940641444604a40c40e003e168) (h3N h3Z
 (h3U 0x18322bb22b2a39b39912890a18804c3b29a090773c0930cea86421dcf014c33aa190875844930eca68241d611149089108580a884a0608a20e003e08a) h3Z))
 (h3U 0x23ab132a32c39a29a0a8b12098919005433a99200b76c0550cea64802da2814c32ba109831d84530cae86420d1a10cc33a9a10837549130cea86420dd1214c3b2a190831a30512cea68420ac49444b3aa190829124522228301520890a20e003e128) (h3N (h3N h3Z
 (h3U 0x122b302a2ba1bb39a9a289188904c3b2a1188714c1150eca86025c41144c3b298120f0944530eca84261ba49150490310a18301520910c40e003e08a) h3Z)
 (h3U 0x1915c150159cd94559d84c4c84c890261d94d0842f25029875642310bb689225d9490c42b29448975634210b8049225d590c842e912290912218301520908c40e003e0a9) (h3N h3Z
 (h3U 0x14990054559cd5908c54c58902a19d490c07cda248967523401f2c492814848830a180a824a0640a40e003e04b) h3Z)))
 (h3U 0x7562483365274657816212535411432009a5760342144d8422959c490c12c6088a5671243045b4422595cc490072c9089657142301d92226195cc850075c81895764123044f1426159cc85012cc4198765432102aea4261d950c840b9a889876543210406a0a259d4c90411c23098675243104ca8a261d950c840f6990987654321041460a11301488520920e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x416056574356724682372351432109876543210d2708aa1d9508c0754a24a876534201d9451229d950c80761941a976524310b2449225d94d040add121c0321224302510940c80e003e0c9) h3Z)
 (h3U 0x726165604537573536474152341209876541320a5b80a61d95048c2965049875634210a508a261d950c48292a228975634210a024a261d950c8427e92490312218301520910c10e003e0c9) (h3N h3Z
 (h3U 0xa6ec08ac84ae8e48c86a424226130eca84621d85424c3b2a188170f50330eca64821c4d124c3b2a1900f6244312cae64821df892608a0324222422604940c40e003e0aa) h3Z))
 (h3U 0x39ac202b3029a138b09bba130a1118a84c3b2a1890462a0930eac86421186124c3ab2188145f84330eca68421149224c3ab219082f544914eac68402da8c2453ab1a0903fa30512eca68420b04a244bb2a18903ef28580a44450602a40940e003e128) (h3N (h3N h3Z
 (h3U 0x329a3282ba19bb1a321098910a8543b2a00996fac1130cea82047beb024c3ab21180f5090950aec86421d41245018a108981290442620a20e003e08a) h3Z)
 (h3U 0x180955cc9a1d0d514d9d48c50904402295d90c84328601a875634021c6741261d950c80719b02a876523401c4451261d58c81071112292110a142884a0890c08e003e0a9) h3Z)))
 (h3U 0x5031867464876435264525475732213100a9657203413bd822a195c84d00f0604a9657213402f7442a159cc09047c508987562314030922261d5884d00d3c84896571324031d206615d8c4900b9450985762314020f122615d884d008c44489567132402ad106619d490c40f0a28986754321039462261d94d0840d8950987654321033452211301520908920e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7305056842336776175324521123409876543210d6742261d9508c434d9849876543102ae0606619d4d0842cb9489867542310d2a512619d50c40aba1419867543210d044a261d590c806e4121c0324221424604a21280e003e109) h3Z)
 (h3U 0x6eca53028a8ecc6248aec464862a20152eca86402e130154bb2a19084e0a0952eca864031b6814c2bb1a09049e90930aec68420f5a414c2bb1a1083d790330eac8624127a224c3ab219083d688530eac86420f5e20c4b3aa190836c84512cea86240db610cc32b9a1084e2244c0548248448620a80e003e188) (h3N h3Z
 (h3U 0x3182a01b3b129b3b12a2909188a04c3b2a1908786c0330eac86403c4110cc33aa188177428312eac68403be090d0492112211302508940c40e003e08a) h3Z))
 (h3U 0x3a09abb2302a193ab9309b39a9108a044b3aa1900c0bc0912cea8640302b0144b3aa1900c09a0530cea86240b49214c3ab219083dc45130eac86420f99124c3ab2189031244512eca68421018c444bb2a19082e930512aec68420d389444abb2190832024520624430602a40a20e003e168) (h3N (h3N h3Z
 (h3U 0x4c4e60a8ecac4ca8ea68228426130eac68421c8a144c3b2a118873f60952eca84621b5d12602a0324222281490608980e003e06a) h3Z)
 (h3U 0x1e18150c8054dd0d084dd8508c58942699d50c4830560489756124309d52126195cc850283c8189576214309d51126159c8c50283c41844c0548248310540920e003e0a9) (h3N h3Z
 (h3U 0x653847251612564524311342009876543210f24606615d90c843d41419856734210f5048700d0290912218304504941140e003e06b) h3Z)))
 (h3U 0x31838a82902bb229bb9b122b120a19085432ba1180ac2c0550cae84602b06814c32ba18902c084530cae86420afe10cc33a9a1082be49130cea86420af52144bb2a19082b530530eca86420ac4a444b3aa19082b0285222283015088c0920e003e128) (h3N (h3N (h3N h3Z
 (h3U 0x302a029829b389292b109a10b1a0542bb219086d748314eac46821b60c250192110981288448540940e003e04a) h3Z)
 (h3U 0x181cc1500c54d59485d89508484d902619d4c9042cf4449867541320b39106a159cd0842cd228a867543210a844a2a1d94c9042b1924a0522218301508908a80e003e0a9) (h3N h3Z
 (h3U 0x620540163362671514332142509875642310f2888680c88885091812844a0640940e003e02b) h3Z))
 (h3U 0x282319439b13c2b392a293a18a089900452b3811a0c31c2114ace2468124b04452b3891a0491a2112eac62480aaa484c32b9892039590312aec62480c8e2844abb0a11843889130ace62480f1620cc3b2a190840152112cea648211311844b3a9218849045108980a44310508920e003e168) (h3N (h3N h3Z
 (h3U 0x23b28091b2a3a212308991ba90805433aa19086d9a0330eca46803cd18144abb1a09076524552aec48603d4490c828890a140a48460610a80e003e08a) h3Z)
 (h3U 0x6045527384671545675633211423008a76523410cff806a19d4c9042fa5019867534201b20c0a25d94d0482a4b01a876514230c4a88aa1d9508c0711a218976523140bda48a29d9508c06db92192110a142844a0620a20e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLRRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x642567647551472326373511342009876543210d3d80a61d94d048304c829876534201d29206a19d4d0483312228a67543120cb250aa5d94d0482a3922a0912218301510910c80e003e0c9) h3Z)
 (h3U 0x18b229b3b02a1c2bb143123922891884c3b2a1900c5984330cea684212b9244c33aa19084ad48550eca68402bcd145433a99200c2544930cea84620c951144bb2a1180cac30914eca684030e4944533a99200c6724940a44444602a40a80e003e128) (h3N h3Z
 (h3U 0x2b02ba129389b3398a18a9099204c33aa189076c45130eca82605d8cc0cc33aa190874e29130cea82407b88a0cc33aa190876b25130cae84207d8890e01a0922221430604a41220e003e0ca) h3Z))
 (h3U 0xc690ae0a820ace4c6ec8ce46244628a130eac84620d7282543ab2118835ba0530eac64280d6a114c3ab2190835984330eca68420d412444bb29a09033f29112eca86420d48a244bb2a189030728512eca68240b409444bb2a189029324522228301504890c80e003e148) (h3N (h3N h3Z
 (h3U 0xe40cac0a6a8e86a8ac82c646224130cea84261c33014c2b3a1900f0945112aec68421be0a450491114210b01520910910e003e06a) h3Z)
 (h3U 0x6574054064375263572651232311409867512430bab40a6159d0c84292a309856734210ab08a225d58d0842e59889876534120a7c60a255d90c842e895092112210b01508908920e003e0c9) (h3N h3Z
 (h3U 0x19d48150518c498850590cc94244444860c0542248444640a10e003e00b) h3Z)))
 (h3U 0x61547357647054325687586237322114089675401324b1822259d5040c92c60489675410324af80a259d5004c921508896754103248541261d950c480a8c2898765413202a3092259d4c8500d4c228967541320486922259d50c48121a4489675413202ac8a2259d50c480ab224896754321034488a619d504c812b18898675431204ac612619d504c808b928986754312022e49240c50602a40a10e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x664376054582457127655342211308965743201d610a2a1d9508c0745a419875643201d2088625d5904c835f9828a67543201b4c52229d950c842c2142c0540642450608a20980e003e0c9) h3Z)
 (h3U 0x1c58114818d5d8d51d5d09148c4c84225d950c8427e61098765432109e694261d94c85027ca4298756431209e68c261d58c90427ca2489765321409f450a25d58c90427d124a1120622422602a20c80e003e0e9) (h3N h3Z
 (h3U 0x1bab022b892b2092b092a1a1098453b2a091878830514eca80463decc0cc3b2989206de24514aec80265c0890e01a1121218304510908a80e003e08a) h3Z))
 (h3U 0xec06a8ca6900a8acea46c4e64242628112eca40286f0f0244bab0811a44fc0512eca402871268444bab1a09042185112eac62840e7e124c3b2a190830b4a130eca84620e992244bb2a11883f148530eca86420e51184c3b2a11882a544930eca86420f4ca844bb2a190843229124220b01510610910e003e188) (h3N (h3N h3Z
 (h3U 0xd00a80a6ee26ac4ec68a42462c8150eca60285b711144bb29a10873525130eca82461c949150490310a18301508920c80e003e06a) h3Z)
 (h3U 0xd9589581509cdc988dd0904c5054261d950c8431e6049867534210c73122a1d5904c82ffa24a876543120c6a8862595d0c84315928a0320a18302510940a20e003e0a9) (h3N h3Z
 (h3U 0xcaacc28a86c8a646842420140648448844c0942241460620a20e003e00c) h3Z))))
 (h3U 0x6407250540568723576816235171313240987654320138380a61d9508c04e0504987564230137f40a6195d08c40dd424987564213027308a61d590c840df421986753421037092261d950c480d9a42987654321037a60a61d950c840d3948987654321030a51261d950c840c214298765432102f24a261d950c8407612498765432101d448a44450602a11180e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7156056054367342772644232131509876543210d0f412615d8c904342c249856743201ccf086a19d50c84340142a956732401a724926995cd084282122c05242243014888c0c40e003e0c9) h3Z)
 (h3U 0xe8c40ea6c08ae266ac9026ac26a4824130eca286412f22144bab11a0849d84912eca26840f4211543b2a09904bc48552eac648212751254bb298a103d044514eca8642132cc1453b2a1900cda30314eac86240a7491453ab21900afd24380684490620a20a20e003e148) (h3N h3Z
 (h3U 0x2b3a00b02b1b10b9a110999220a844bb2a190873ac0330eac68205c5a10d43b2a18096ef44314eca86025e10a0d0490514181288488640940e003e08a) h3Z))
 (h3U 0xe8ca0ca686b0ec48ec84ea862644220134cea82046f8b024d33aa10983e1c0350cea86240aae80cc3b2a1900bdc60530eca86240c3980cc2b3920983e044550cae86042c4510cc3b29a010b0930330cea86240f64a14c2bb1a010aff28320a28428520920920e003e148) (h3N (h3N h3Z
 (h3U 0x1b12a2bb41ab098930aa0a119004c33a91a0871728930cae64821cb4924848910c180a884a0888c10e003e04a) h3Z)
 (h3U 0x191d415005d499d88dcd90c488c514261d94c490304c429876542130c11106a1d5904c8301a249876542310af651261d95084c2779429875642310aaa49261d59084c2dd122a1121218301504920c80e003e0e9) (h3N h3Z
 (h3U 0x1941501d94d954d90c48c844902619d50c807d0a448965723401f4e492814848830a180a82460620a80e003e04b) h3Z)))
 (h3U 0x55074620347861237574232815324116098756321404ff08a61d948d0414331098765324104c2c2261d950c80525302a87653421050e922a1d94d04813c242a8756432104ec8c2a1d5890c40e9228a8756321403a088a25d9508c414619089765214304a060a61d948500d37181897652431048252225d94490c11d142896752130448e50625d5908c410713089756243103e64a225d5848d00fa12289756123043f848700d04911141420e003e267) (h3N (h3N (h3N h3Z
 (h3U 0x205054736641647376154153231209867541230c3910aa195d084c30e2229876543210d7e60a61d950c8075f1819876541320c7c50a61d9504c0b1e941a875643120c7c48aa1d590c40b1e921c0341244430610a11280e003e109) h3Z)
 (h3U 0x760534035027473745312121243560a875632410b1b40a2559d084c2c5c228956743210b15086619d50c842c624891114180a82448510980e003e089) (h3N h3Z
 (h3U 0x4564175353465256133421200a875632014f20486824828830c1812844a08a0c40e003e02b) h3Z))
 (h3U 0xac0a60a82cee84ace850a2c8624426130aec6824121e214c3ab1218848451150eca68241205414c2b398a1048644512eac68421034c44c3b2a10983d130530eca84206f48c0c4b3a9a10842c29112cea84260beca14c33aa1081afd28312cae6428111c9144b2b9908244b24380688484850c11280e003e188) (h3N (h3N h3Z
 (h3U 0xc86cc0a8c4ae8ec4a68424a226130eca86421d87024c3b2a190876044930eca68043d7910d0192112211302510940c20e003e06a) h3Z)
 (h3U 0x751675605437422613473422131509856743201cf38126159d0c8073c6029856743201a5540a6159cd04828d2229876534210aee60a619d4d0842d494290314214301520920920e003e0c9) h3Z))))
 (h3U 0x3aa43102a1b41349a38aa1b2a3918c099080453b2a19008e3c0514eca8642038f00d4b3aa08190cfa0950eca8460225e81543b2a1188097a0330cea6482034a124c33aa099009984530cea8260426610c4bb2a00990cf61130cea8640225d814c33aa190809760350eca6842034914543b2a189009944550eca8620426510cc3b2a11880d530930eca8642026cc14c3b2a190089b30350cea86420354a45433aa118809b28550cea8460226ca0cc3b29a10807725150cea648201dc924c3b2a190806e24530eca864021b890c888a0a41220e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d58c158114d94dd498a1d0848c450261d58d0807524249875634210c7508aa1d948d00754a448976543102cc050625d590c40abd921c03222283025208a0c20e003e0a9) h3Z)
 (h3U 0xca904e6c2a0a88d0b042eca2648246134cae248612d7084d32b909a04b4c0952cae426812d68454b2b892184b4a0512eac826412ca484c3ab0a1184b291130aec84260b1a2844abb121882c689130aec24860e5e2244abb109a039788530eca86241121284c3b29a10836f48912eca68421120a444bb2a189036f28508580a82450610980e003e1c8) (h3N h3Z
 (h3U 0x60a0a8ce48a8c8e4284ac62426130cea68421df6245433aa118877a44312cea86241dc894604a0320a18302510940a20e003e06a) h3Z))
 (h3U 0x8cae0aca070e504ac28ee8a26242846150eac86420e26824c3ab2190838784550eca86402e11244c3b29920837830930eca86402cb8c0cc33a9a100b5129150cea64820dd8a24c3b2a188132a28330eac86402bd4944c32ba1081a9b24380644450604a41120e003e148) (h3N (h3N h3Z
 (h3U 0xec0a8620a8c88ecc2a426a48246150eca48603c8e814c3ab190a072084530eca86241c84a8490882c0542242450620920e003e06a) h3Z)
 (h3U 0x4765067214653541367421233521009a75621403a8780a29d58850c275601a8765432109d740661d9490c42f73019875642310b6888625d94d0842da941921122122884a0610910e003e0c9) (h3N h3Z
 (h3U 0x8159118d911c8d14c4c8449430150192112184281448608a80e003e00b) h3Z)))
 (h3U 0x1c144d981491518ddd20d96098dc904c842259d5004c917e08896754103245f812259d5040c92ee0289675401324f7422259d5040c93dd0489576431201ed0a2255d904c807b42489576421302fd08a61d9508c4110a889876543210442a1261d950c8412d282897654132029e8a225d950c480a7a2489765432102c888a61d9508c412b18898765432104ac61225d950c480b592889765413202d649248441602940a10e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x5810dd8151cc90d9c9a0d4d0884542259d490c4307428a876524130d388a2a1d94490c31f2248976512430d8861225d9410c87661818a765124309f649225d950c84292121c0344241444604a40a40e003e0e9) h3Z)
 (h3U 0x180d01500859585519d915484c850c26159cc5082a9c249867541320a9d086619d4d0482aa948a856734210a844a2a15d8c904276124a0522228301488888c80e003e0a9) (h3N h3Z
 (h3U 0x2ba21bb2aa0933389091aa118804c3b2a190878760530eac68241da5114c33a990a075b28512cea86241d68a0cc3ab190a06e624530eac68241dc090e01a0920a28428510910c80e003e0ca) h3Z))
 (h3U 0x10a8e0ae80ca644caeca2e28c6242846130eac862411da824c3ab21900c7584930eac862411d211543b29a100c7348930eca864210f0c24c3b2a188143d30350eca68421048a24c3b2a188141328330eac86420b68924c3ab218812db24380644450604a41140e003e148) (h3N (h3N h3Z
 (h3U 0x31ba2aaa393aa23930912189880543b292188754a0530eca86421d3e10c888a0c0542248444640a20e003e04a) h3Z)
 (h3U 0x18dd4151161d88994dd18d084c48402295d90c48333601a876534210bb740661d950c806fcb029876534120ab2c0661d94850c3291429876543210c42506a1d5908c06da12191114211290490890c20e003e0e9) h3Z)))
 (h3U 0x1419c920d9c549d8c91618c50d5c50c8402a1d588c50107608a87562314041b812a5d948c50100510a87653204138941261d5884d00dec8489657123403ff206615d9084c07845098576231401eb122615d884d007344489567123401df106259d4c904105228896754321040c892619d50c840ff15089765243103d0512619d48d04101930986754321039449211301520908c40e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7130746054537127565235326211409875643201d2f086619d50c84341a489865743210d3c8a225d95084c35c9828a67543201b1252229d950c842c1142c0541244450602a10980e003e0c9) h3Z)
 (h3U 0xa6e8c4c906eac6a42e8e2c44286a20130eca846211f5844c3ab219084de60930cea86420e11244c33a9920847348930eca8420720920cc3ab2190847345130cae8240739110c4bab21180ce330930eac82461220c144b3a9a100c9129112cea64803284a24c33aa091848e28530eac86421284944c32ba10984a024580a80c888a1091480e003e1c8) (h3N h3Z
 (h3U 0x281b43a1328bb092aa08921a19004c32b918a06f490312ace64281bd220c22602a1124230320510940e003e04a) h3Z))
 (h3U 0xa0e40e8c6c0a2a8cea28c86a8624264112eca864030b30144bb2a190842cc0330eac862410a6414c3ab2188142990330cea82460ff1214c33aa0901bfc48350cae84260f31115432ba1081bcc44312cea84260e64a144b3aa1081b9928314cae84260e84914532ba1081ba124342222430608a20c80e003e188) (h3N (h3N h3Z
 (h3U 0xb301b82a13312b3a9a1298918a044bab1a10871884952cea68421d0d20e02a0322228290450608a20e003e04a) h3Z)
 (h3U 0x6505460457378341676121423213509856732410c2e892619d50c8430aa219876542310bb0612619d4d0843019489875643210b344a2619d508c4279124a0324222422604a21280e003e0c9) (h3N h3Z
 (h3U 0x1581019d4d959cc8d049484c50225d94c4813cac21a976541023f489070450490514181284460604a40e003e04b) h3Z)))
 (h3U 0x32a1b42bab93229a3b09a41190a108044bb2a19082fdc2112eca68420bef00cc3ab21900afc90350eca84260b89284c3b2992082d548950eca82064b2520d43ab211882bb46150eac82604aa510c4bb291a082d328914eca46082b28a0c53ab12180aa724342221424604a20c80e003e168) (h3N (h3N (h3N h3Z
 (h3U 0x123281b8ab09bbb29aa310899204c3b2918a06e248530eac46821b891244bb2990a06e228512eac64821b8892608a2120622422602a40c40e003e08a) h3Z)
 (h3U 0x1d58114814d99454dd885d048c4c90225d950c842d46109876543210aac94261d94c850290a429875643120b288c261d58c9042c02249875632140ade88a25d94c8502911428975632410b0249225d58c8502b8122a1120a22421602a20c80e003e129) (h3N h3Z
 (h3U 0x11894195c91514d4c4d048498261d94d0807ce5029876534120f3448a44450842c0542242450640a20e003e04b) h3Z))
 (h3U 0x2829323a33a9bb1293b43aa192088984c33aa188149688330eca86240f498244bab1a10844b60512eac24860cc980cc3ab109a049850550eca6028512540cc32b892183a144930eac08426a9d10c53b2992083d428912eca46281114a1453b298a0133328314eac24860f7892453ab00a193a824382288484844940c40e003e1a8) (h3N (h3N h3Z
 (h3U 0x3282980ab33b2139a320991209a84c3ab11a0876044950eca68421da110c4b3aa190874c28930eca84621bb09250190910a14302510940c80e003e08a) h3Z)
 (h3U 0x180c415014998c9d959c4d148c4850261d950c843486019867534120d1d122619d50c08703c41a875642301baa88661d95080c71b9819867543120c404a2295d90c40a85121a0521218304510908a80e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRLRR : E19B.Tree :=
  h3N h3TRLRRL (h3U 0x338218ac03a2918232b42313c2a9a31099084d3ab190a00a0c2134eac62480247044d3ab190a0091c0934eac62480302844d3ab190a00c0a0912eac4628025a4444bab109a009690930cae264802f240cc2b3a10980518a130ace46280102244c2b3909a004088930ace2648014220cc3b2a190808b4a130eca684201c5244c3b29920807148912cea486202ad1844b3a9920809345112cea6842024d1244bb2a190807e29112eca846201f8a24c33a992080be25130cea684202f892422602a08c80e003e2c6) h3TRLRRR

set_option maxRecDepth 100000 in
private def h3TRLR : E19B.Tree :=
  h3N h3TRLRL (h3U 0x1b8293012432bb02a1922bb8b4338a8a091844bab18920061c1112eac642801870244bab18920060a1112eac64280182824c3b2a190805f85130eca8462017e124c33aa190805e84330eca64280175444c3b29892005d50930cea8426015d284c33a990a005249130cea624801492244b3aa109805146112cea642801011444b3a9892004044912eca64280170c444bb29892005c30912cea6428016ca844b3a990a005a29112cea62480168a2490884c04910e003e286) h3TRLRR

set_option maxRecDepth 100000 in
private def h3TRL : E19B.Tree :=
  h3N h3TRLL (h3U 0x1c114d88d65a11a094d1dd4d1d055a1c4c4840225d950084c1a608897654201306981225d950840c1a602987654021306942261d950804c1a504987654210306940a6195cd08400f428986573241003d0926195cc85000f4228957641320060a22255d90c480182848957643210060a0a25d5850c8013a50897564132003092225d590c4800c244897564321003090a259d450c8010230897654132001a8a225d950c48006a24897654321001a88a615d904c80181889857643120060612615d90c84018182987561432004e54261d5904c800c148987564312003051261d590c8400c14298675143200404c261d9504c8006928987654312001a49261d950c84006922921105808e003e3e5) h3TRLR

set_option maxRecDepth 100000 in
private def h3TRRLLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d4d91c54150d91d9c4d8508c88542299d4c4813446028a76523140cab80661d950c086bcb04a876523401b5c892a1d948c106dea22a876523014c4488629d9490c42f5924921112142884a0608a08e003e0e9) h3Z)
 (h3U 0x8f0ca0c6ec0a8e4a6e2cc2a42644268130eca864212730144b2ba190845f85112cae84260d8e11543b2a190831e48550eca84602fcd20cc3ab2190836744530eac86402ff110c4bb2a091849a30512eca684211a0a4453b2a190837228540642450608a20980e003e148) (h3N h3Z
 (h3U 0x3b01b02a1a391389a329a110b0a84c3b2a190876ba0912eac68403b74c0cc33a91a0873628930cea86205be0a0e0190512218302508940940e003e08a) h3Z))
 (h3U 0x39b42a0232992b8a19b8bb1a908932004533aa1890306c0352eca82046c2e824c33a9900a31488312eac60284a95844c32b9a100ac560552eac80462c151154bab1810a2ff44334eca60824c2492453ab1882130824520a14290488604a80e003e128) (h3N (h3N h3Z
 (h3U 0x32bb2902a0b3093a19208a199284c3b2992086ebc0530cae48621ba9114848910c180a90488608940e003e04a) h3Z)
 (h3U 0x605435847576225643736312124100a867514320a2540661d95080c6833048975642301a74c0a61d5890c42d9a248a76524031b6c50a29d948c052da94192111211281490620980e003e0c9) (h3N h3Z
 (h3U 0x20605426463436543132112509856734012f3b0a300d0292111182250444620908e003e02b) h3Z)))
 (h3U 0x78602534503460455173172667511232409a567043213858422959c508c1016049a6570423141b4422595cc850095c9089657124302592126195cc8500b2c818957642130207142255d8490c08cc4498567321402c510661d950c84094a5098765432102e691261d950c840d8a42986753241042a8c2619d50c8410a190986754321042660a11301510520920e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x645453178636163275243254121009867543120d66c12619d50c8435db02a867541320d6a89261d95084c3579829876543102cea606619d508c43359449867542130d1a50a619d50840ef39419876542310aa24926159d0804e8d921c0342242450844a41240e003e149) h3Z)
 (h3U 0xea4c0ac86690ec4a8cea4c6e6824220114aec2860524301452bb0a190490c0350eca486030e281543b292188438a0330eca46803091814c3b291a0842460350eac4682100111543ab11a00c0044330eca4862100ca14c3b292180c0328330eca46820f64914c3b291a00bd924321228428510910c80e003e188) (h3N h3Z
 (h3U 0x302ab3a193b0b91b2a1a91098a044bab1920871a30930eac68205cd4c0cc33aa19086db28912aec68403c04a0e0190514212302520920940e003e08a) h3Z))
 (h3U 0xea86aec8c0a86e2aaece2c66242448112cea684210c7014c3b2a1908431a0530cea84621091224c33aa19082ee48530cae86420d291144bb29218842430912eca68420bb8c144ab39a10834a24522228424602a40a40e003e108) (h3N (h3N h3Z
 (h3U 0x20a0ac8ac664cce4284a664228150cea84621c2d10cc33aa190874629112eca68241cac94604a0310a18302510940c20e003e06a) h3Z)
 (h3U 0x1dd51d8150c9951ccc95091584c842a19d50c8430c2229876542310c22612619d490c4308944a0524224424602a21280e003e069) (h3N h3Z
 (h3U 0x630540676547615152432142309865732410f4688680c828a10a181288488640920e003e02b) h3Z))))
 (h3U 0x5673486074170543625357162531223140987654321024581261d950c84090e02987654321024140a61d590c4808fc22987564321023d086619d50c8408ea489867543210232912619d50c4808024298765342101e08a261d950c48073222897654321023860a259d4d08408c148896754312022a50a44450602a40920e003e1a7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7660543037565237525764321211409867543102cd09066195cc9042ad2249876543102a9c88625d9508c43209848965743210bf64a225d94c90433c124a0324222422604a20a80e003e0c9) h3Z)
 (h3U 0x3a32832a3021ab8a133c3891891918a844b3aa19084d0a1130eca86403312814c3b29a10845f85130eca86240f36114c33aa09904d348530cea86420d3d11453b2a09184a230514eca824072dcc0c53b29a10841c25112cea86420b349144b3aa1900ba024380648444608a20a80e003e168) (h3N h3Z
 (h3U 0x1b8282b3a3129b3b11a2909188a04c3b2a1908761a0330eca68025d7d10cc33aa188177328312eac68403bc090e0492112211302510940c20e003e08a) h3Z))
 (h3U 0xa80cea4a0ec6ac824ece82a6284246130eca86240bed824c3ab219082fb60530eca46280dc1215433a99200b3348330eac46820dc1125432b99020b3344314eca48620d3ca444bb2918a037228514eac48260d3c9444bab11a0837224984280c44844a20c80e003e148) (h3N (h3N h3Z
 (h3U 0x2b2318b23aa2a190b118a92098054bab1a10872750950eca86241c9540d0190511181248460640940e003e04a) h3Z)
 (h3U 0x6042172756541734275363534121008a765301429df82229d94c050abee04a876540132be742261d950c4829d4288975631420bd309225d95048c288a288976543120a8689225d9508c42f914892110580a824a0610910e003e109) (h3N h3Z
 (h3U 0x40456624366723534212311509876531240f4850b0250890314211301520920c20e003e02b) h3Z)))
 (h3U 0x15d58e0901915ccd585e10e145c904c48261d950c8413f60298756342104c4a2261d94904c0ed28298765241033b2a06615d90c8413125098675421303b490a619d50840ceca41986574321038c8c26159cd0840e3228986574312027e88a6195d0c4089f22189756342104e662225d94904c0ec18289576432104e6542259d5084c0ec142896574321038a4c22559cd0840e2928896574312027a48a80c90891091820e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x1660540527346625836242453311709876531240d6308a61d9508c4367b08a876543120ac08a2a59d50c483641488976543012d8450625d950c482be1289a76531240d3448a25d950048f17921c0341244450508908c80e003e109) h3Z)
 (h3U 0x154098118dd94dc5545d8490d0c482615d8c9006af424a876534210ac0a0aa19d50c806a61418976534210a724926995cd080699921c0340a484484888c0c40e003e0a9) (h3N h3Z
 (h3U 0x24c86e0a8a8af04eaca6c824426130cea84261e12114c3b2a190878d61152cea68043d0d1454b3a99020f3e44534cea86241cb094601a0922228290488604a10e003e0aa) h3Z))
 (h3U 0xe4caa0cec0a86c4ee4a62aec8624628130cae846211861244bab21900c0a84350cea86403049245433aa1180c6748912cea86420d50a4453b2a19083f428512cae86420da09444bab219082ec24580a444506028c0c20e003e108) (h3N (h3N h3Z
 (h3U 0x318b81202b19b0bb2292a18aa0904c3b2a1908757c0952eac68241be110d0190514181290490620920e003e04a) h3Z)
 (h3U 0x189cc150158c9d8dd4dc991448c450261d950c84334e019876531024b3f106a1d584c812cfa218a76534102c6c52269d590c04b1b130a0521214304504940c08e003e0a9) h3Z))))
 (h3U 0x1823c10b3242bbb2a1a993192a11b8a90880542b3918820cac1114cae840261cb024532ba1081872c0514cae6420832a88542b392009872a0950ace482061ca8144b2b8a1900c591130eac42860152424c3ab109a005490530ace826403162844abb0921805488912aec24680152214c33a9920807648930cea642801d92144b3a90a180c945112cea462801cd1244b3a91a0807344512eca468201d8c244bb2918a007630530eca24860324984c3b2990a007324930eca648201cc91421602a40a40e003e2c6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6406544237634763537543521211009867542310ce6c2261d950c84351304a876532410d40a12699d50c482e19489867542031c60506a15d90c84282928a857642310c56492a5d950c842d6121c0340a444444a0888c80e003e109) h3Z)
 (h3U 0x2accae8ae8c646ee6a6c9046844220130eca864212ee884c3b2a19084baa0312cea8462102e1844b3a89a0132f84330cea804632d120d43b28921844544930eca86420ccd10c4bb2892184b730914eca0682529cc0c533aa11883fc26114eca62840b549244bb2a19082c924382241444604a40a40e003e188) (h3N h3Z
 (h3U 0xec4c8a0a866cc8c4886242624a134cea82407db701543b292188715a0330aec84207d9490c888890c142241450608a80e003e06a) h3Z))
 (h3U 0xcae2c0a8a10e64d02ea88c4e6844226112eac86420d9a814c3ab2189036584530eac86402d9210cc33aa190836149130eca86240c41214c3ab219082db45130cae84620a6d1144bab2118835c30512eca86420d30a444bb2a18902bc28581244450602a40920e003e148) (h3N (h3N h3Z
 (h3U 0xec0a0c6a8cee6ae4a68a4246228130eca84621c3e84543ab19020f0a44512cea68241c34a444bab1a0906ef25112eac82461bf49160492110a10b01510940c20e003e0aa) h3Z)
 (h3U 0x11d5815d8c995151d5cd90c84844c02699d4508c2ea601a967541203b9f40a61d950c086b5b049867524301b7a89261d949040ee82218967532410b6849225d948c502d9922921112142824a0604a40e003e0e9) (h3N h3Z
 (h3U 0x180901158d8d19094d0844c854261d58d0087ceb04a867532401f1e9130150191114212281460608a40e003e04b) h3Z)))
 (h3U 0x1c151810d41950dd5c4a095dc58c4c8850261d950c48131e0498765432104c780a619d508c413144498675421304c510aa1d950c804e0284a876543021380a0a61d950c4092fa81a865743210276892a195d0c4809da22a8657431023a688625d5908c4100184897564213040060a259d508c40bd94489675421302f650a2595d08c40f912489657421303e448a80c88860c21280e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x991591815058dd61d84cd444c890261d950c84360e029876542130c1308a61d95048c321c21a876543120c728a2a1d95084c307a22a976543120d8052261d950c842f9928a0922228301520910c10e003e0e9) h3Z)
 (h3U 0x5067234676453276353454131221008a76543210a2980a25d950084e89d088976543012a134122559d04c82884249876542310a2490a61d950c8428898892110580a84450540910e003e0c9) (h3N h3Z
 (h3U 0x2b81b022aa3ab9133a319092089844b3a9a09075729150cea84063dd8a0cc2b39a0906ed25152cea82047be890e01a05222223044a0888c80e003e08a) h3Z))
 (h3U 0xa0c46ee0c82ca82eaca8ae488264426114eca6028507304453b29882141cc0912cea8026515e8444b3aa0819457a0912aec86240ede1444abb209903b784930eca84620ed1244c3b2a19083b448930eca84620ad1144c3b2a19082b444930eca84621158c44c3b2a190845630924220b01504540910e003e188) (h3N (h3N h3Z
 (h3U 0xc60a80a4cec8eae2c42a4864286150eac86241cbd10c4bb29920874c28912eac68421c789250190512218302508940c40e003e06a) h3Z)
 (h3U 0x6770646045337224671245243131509875641320c7f09261d9508c4322b08a867534210c8292261d95008c717981a965743210a664a2619d50c8429e921c0340a44450520888a20e003e0c9) (h3N h3Z
 (h3U 0xc0a88c2ca8ca642a4268640124224421602a0922228308508980e003e00c) h3Z))))
 (h3U 0x150185c19cd18a1cd550d0d952048c485c22995c50c80e5601a867513042343412a5d948500cb2d02a876521430257406619d4c5080e644498675413203971066195d008c4bb30898756431201e6c06a15d90c480cfa28a85674301233288625d95084c0d01828a76541032336606a1d94d084088928986754231028a49261d59084c08912289576413201fe48644430508908a80e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x10d9d18150dd55c85c94d4c988450261d590c40b584219876534120d0690a61d590c482d32228a75634201d1e61225d94d084343944c0940a44450602a40940e003e0a9) h3Z)
 (h3U 0xe8c0a68a06c8eec624aee42c426a248130eca8642137b014c3b2a190847249130eca86240e15214c3b2a188138648330cae86420e0d144c32ba109837c44530cae8420720d10c4bab2109842a30530eca86421178a44c3b2a189036228530eac864212489444b2ba109844124540644444860c11480e003e188) (h3N h3Z
 (h3U 0xca0a808ac64e84cec648626242a130cea84621da9224c2bb2188172e48330eac64821e08c2501905142123025208a0a40e003e06a) h3Z))
 (h3U 0x31aa3b2c1a02a3a9bb1312b909089a044bb290218bf4c1112eca40862fcf0144bb290218bf2a1112eca86420d161444b3a9892034684530eca86240fc54444bb2a18903b64a130eca86420c59244c3b2a19083f048530eca86240e74984c3b2a19082a325124220b01448608a20e003e168) (h3N (h3N h3Z
 (h3U 0x6ce8aaacea864ca46424682280152eac86421cda814c32ba190873484330eca68421c64a1490890c0544244444610980e003e06a) h3Z)
 (h3U 0x198d1d5951c8d14c851d8d5088440261d950c843076049867543210b0a922619d504c0a7ca4198657432109ee8a26159d08c42cd2249875643102a38886255d8d084301128a0322221430604a40a20e003e0e9) (h3N h3Z
 (h3U 0x195195cd514990c90c8548c440261d94c104bd42848965731420f2a4930450292111210b014a0888c40e003e04b) h3Z)))
 (h3U 0x41760520537642368734226857325141098765243104c311261d94904c130c4298756243104c309261d58904c130c22a8765423104c2912a1d95084c130a42a8756423104c2892a1d59084c130a228a7654320151c61229d950c085471828a7654310251e60661d950c8412e14498765431204b850a61d950c4093314198756432104b849261d590c4812e12298756431024cc48700d08920c41440e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x101848e561d9d4d0d198d4c94449002695d90c8430d602a956743120c35412615d8850c3094818965734120ccd1126195d0c843334429865734120c9f106259d50c483334249867534210ccd08a619d50c48327c21602a1124230304540940e003e129) h3Z)
 (h3U 0x6032054056114845747264513212309876543210b2b8066159d080c68c421a876540312b28a06a19d4c4902be9428a67541320ad2506259d5008c684921a1121228304490888c80e003e0c9) (h3N h3Z
 (h3U 0x1018d589499d44d914c88c450261d95004cbc92229875631240f2248b0450490310a18301508940c40e003e04b) h3Z))
 (h3U 0xc04a708eea68caca84c6a64c2428620134eca86240ea3024d33a9a1083a8c0552eca24860ea28854b3a909a03a8a1130eac68420e524444bab109a039490530aec86240e522844abb0921839488912cea46280eb51244bb2992083ad44530cea28460eb4984c3b2a09903ad25108580a90490610a10e003e188) (h3N (h3N h3Z
 (h3U 0xc608a08ce8c4c64ec6a4824622a130eca84621d8f04543b2a1810f5d45130eac80265d791144b3aa091873828530eca84261d409150490510618301520910c40e003e0aa) h3Z)
 (h3U 0x5034827604657266376341312412509a65740132b8b8226995d004cb3ce049a65740132a5742225d58904c286c889875623410c4f212255d8d08428ac488967523140b8e8a2619d4850c33ea24842c0541250320510910e003e109) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRLLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x67536605437326757216425312140a865743201d0a892a19d50c8433c222a876534201d126066959d0c806a1121c0340a44430520920a20e003e089) h3Z)
 (h3U 0xa2cc0a6c0a8e84ab0e2ec848644226130eca864030364244bab21009b6690330ace864032761244ab3a1009c7c84350cea860430352154abb21081b6648350cae860432751154b2ba1081c7c44314eca84027168c0cd33aa1081c5a28382281450608a40940e003e148) (h3N h3Z
 (h3U 0x282139c330b09a2b228a109a99004d32b90a186e0c1152ace24861b828844bab2109872192130eac48621c864444abb211887218a130aec48261c8624421602a0922230308508940e003e0ca) h3Z))
 (h3U 0x8eb0c20aec4ca68a8628e84c4626420114aec86420a5f00d432b8a101b37a0550eac48260b7280cc2b3990a033984530cae86402c2a10cc33aa0811b3760930eca84620b7180d42bb11a0833948950cea68042c2920c53b2a188133b30321228282450520980e003e148) (h3N (h3N h3Z
 (h3U 0x3b01a2b00ba9a399a2891920a9305433aa0118eefa1150cea84063c06824c2bb218906fb85130eca86421bfcc2490882c0544242448540910e003e08a) h3Z)
 (h3U 0x1c4d0d58150dd095c595d5088584c2615d908c42e46029857642310a3b41261d950c842dc9889876543210b14612255d8d0482d894890314214301520910910e003e0a9) (h3N h3Z
 (h3U 0x19195cd9098d0d514488d44403014888a109180a904888a0c10e003e00b) h3Z)))
 (h3U 0x6054047350734654623416816271322150987654321046f80a61d590c840e3430987562314027f08a61d95084c11a242987652140346c906a1d5890c04e0228a87561324026a88a61d584c810e7a21987653421045e62261d95084c116182896754321046454261d95084c11294289756432102ce4c261d94d08410112889756321402a848a80c84890c11480e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x1d5814d011d95c9d155c98d084844c261d950c8435ee029867543120bb090a619d50c40b362419865743120a4e88a6195d0c40b00a218976534120d4060a2559cd048301122a0322228424608a40a40e003e0e9) h3Z)
 (h3U 0x180d5d115c98d1cdd94558844c9500261d590c84276c2198765432109d494225d950c4827515092112180a84444608920e003e069) (h3N h3Z
 (h3U 0x1832c123b2a29a1b310a10a891804d2b3918a0777a0930cae62481d5640c4abb109a071988930ace42681bda20c22602a1128228310508980e003e08a) h3Z))
 (h3U 0x3a31b3a2b02a2b9a933c1a9190908a04c3b2a190844bc1130eca8642112b00cc3ab1a100c3f84330eca68420fcd244c33a90a183dd48930cea60284ea520d43ab11a083a044950eac26804aa110c4bb282118c4930312cea62840f50a244b3a9810a33328344242442604a40940e003e168) (h3N (h3N h3Z
 (h3U 0x1b02a239893a1993a90a298a9305433aa1900f4c48334eac48621d2c91602a0324222284450620a80e003e04a) h3Z)
 (h3U 0x194dc0d51d1d89158d495885048c402a19d450c83135019876542031beac1261d9508c06b0b029875624310bd88926195cc850311a228a76534021c4450a259d4d040af594190511218281490640940e003e0e9) (h3N h3Z
 (h3U 0xa8ecc42c4ca6c6a844862201806814848910c1822824a08a0c08e003e00c) h3Z))))
 (h3U 0x4603573758670543346617446131212250897564321031780a25d590c840c5504897564321031340a61d58c9040c1424896574312021508a2595d0c840a8c21986754312031090a61d94d0840bca2898765431201e888a25d950c840c3988897654312030c60a259d50c840c2944896754312030850a48448602a10980e003e1a7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x671763465721636554233522411009876543210d0741261d9490c4342c249876534201c0b086a5d94d0806c91848a76543210afe60a259d50c48343142c0524224301510910980e003e0c9) h3Z)
 (h3U 0xa0c42ee0c86ca8eb0a2c6e8a6842624114eca6028509b04453b298821426c0912cea6028524e8444b3a98821493a0912aec86240d1a1444abb2099034684930eca84621229244c3b2a190848a48930eca84620e4d144c3b2a190839344930eca8462125cc44c3b2a190849730924220b01504508980e003e188) (h3N h3Z
 (h3U 0x3a0b2a02a19b2bb0aa9909190a0453b29a108781c0350eca82641c7280cc33a8a19071c60330eca68421d4890c828890a142242460640a40e003e08a) h3Z))
 (h3U 0xe0a4c0a86ea6cea4c50a46ec8624228130eca86420f43044c33a9a1083ce89130eac42860f29424c3b2a0190bc250330cae28640bc1144c3ab02109ac944312eca46820e68a244bab219083b826140641424604940c40e003e108) (h3N (h3N h3Z
 (h3U 0x2b3a3029ba89b1413a10991a8a04c3b2a1908730c0350ace86043cbd10cc3b2a188170030312aec86205bf8a0d0491114211302520910940e003e08a) h3Z)
 (h3U 0x504763671654515747325212433100a976532410c0d80a25d59084c2f7c228975643210beb08661d94d08429922898765432109ce88a25d950c842fa14891114180a90488608920e003e0c9) (h3N h3Z
 (h3U 0x567401654574565213432321008a76534210f4580641444860a1121228310540908e003e02b) h3Z)))
 (h3U 0x181515e10da1248c5d1c4d9594c8c84840229d950c805456028a76543210515806a1d94d0804dc502a87653421037140661d950c084dcb049876543201374c0a61d950c840dd3019865732410512892615d8d048126222985763410249888661d94c904141184987653412032660a61d94d0408c998198675431202e250a619d50c408b894198675342102be492619d4d0480ae12298675341022b848644444860a41240e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x15c5581950d9099e1d0c908c48c54261d9504c833ac219876543210d9cc2261d950c84360b01a876543120c768a2a1d950c086b82219a76534210da052261d950c807611419a76534210afa4a261d9500c4ab4921c0541244450520910c10e003e129) h3Z)
 (h3U 0x764546605347627561375322311409876541320b0380a61d95048c2c05049875634210a348a261d590c482a82228976534120ad652225d950c842a41449876543210a204a261d950c842a292491110618301508940c10e003e109) (h3N h3Z
 (h3U 0xaccac8ea6ca24430e6248664820130eca86241e1e144c3b2a189078c29114cea82407e34a0c4bb2a189073a25112eca80265dd490e01a0521228304510908c80e003e0aa) h3Z))
 (h3U 0xca80aac90e630c4e82ab04e6244826130eca86421212824c3b2a118846ea0530cae824611ea115433aa189048248530eca64820fe4c24c3b2a18903c830530eca86402f1cc0cc3b2a118845728930eca84260f54a14c3b2a1081bd428330cae82460b50914c32ba0901ad324380644450610a41120e003e188) (h3N (h3N h3Z
 (h3U 0x329a1282a0a38931b9208b199284c3ab2118871c44912eca48621c70a24848a10a180a88484640910e003e04a) h3Z)
 (h3U 0x815d901950ddd58dd8d10d4484482619d484c12f34419875621430ce2a12a1d94c104b352819875604213a4888625d948d0431e9448a76531042ae250625d580c50b27121c1144241424604940c40e003e0e9) h3Z))))
 (h3U 0xc9064eaa682f0c0a8c62f08caeeb024264114ace0248626308452b388121898c1114ace2046828702452b3881920cdc0514ace0268437288452b3881a10dca1112eac8246018e4844bab0a11806391130eac64820192424c3ab190a00b090530aec862402ca284c2bb1a0900b289130ace6482033e224c3b29a09007352130eca862401cd444c3b2a18900c950930eca86240215414c3b29a0900954a130eca86240255244c3b2a18900ba48930eca684202d5184c3b2a19080b545130eca86420359114c3b2a10980c332130eca4826030cc4421602508920e003e326) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x64735545387356527623212431100a876534012b41412a1d94d040b50d029875632410bef09261d9504c82e09509876543210c9251261d950c843441429876541320c3e4c261d950c8428692492110580a84490888c40e003e109) h3Z)
 (h3U 0x393302a2a31bb8b1ba40b298a2918904c3b2a1900cc9a0530eca86240d22114c33aa19084c549150cea82461309214c33aa190846845130eca86420f2d11453b2a09904b130514eca84603318c0c53b2a190842625112eca86420bbc9144bb2a1900c2324380644444608a40a80e003e168) (h3N h3Z
 (h3U 0xc48a6ec84cea4c8a4a42866220130eca86421dad814c2b39209877744530eac68241d90c0cc2bb120986e628530aec86043bdca0e01a0920a24430508940940e003e0aa) h3Z))
 (h3U 0x6cea8a4a8f2d0ac682d062a2428640150eca86240df282543b2a190837ba0530eca84260dea114c33aa189037984330eca86420dccc24c3b2a189032330530cea86420d40a44c33aa190837428930cea86240ba0944c3b2a189029424522228301520909120e003e148) (h3N (h3N h3Z
 (h3U 0xa08ce6cac8a8e6cc4a424682260152eca68421c63014c3ab190a071784530eac68421c5610c90890c0544244460608920e003e06a) h3Z)
 (h3U 0x573566045473342662744321211509875643210bcd08661d9508c42e3250a875641230aec8c261d58d084297a288976534120bca622259d50c842f0950c0541248448602a10910e003e0c9) (h3N h3Z
 (h3U 0x19595d14c5d1848514cc49080280c828a10a181290490890c20e003e00b) h3Z)))
 (h3U 0x18951d9d60c90151d49854da05c4c4c902259d480d051a608896751032446d812259d4408d13060289675203414f142225d950c84099c28897653142027109225d94c4900df422987654321043ca2261d950c8412aa8298765432104ac94261d950c4811024898765431204b291261d950c840f2a3098765431202908a261d950c480a5a2498765431202c488a61d950c8413a130987654312039a4a248441602610a10e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x1849d5950151d98dcd0a0d0c488542a1d950c04b616049867542103d8d80a61d950804f65d089876543210af30a261d9508c42b24249876542130ad708a25d95084c2e7a248976543210cc288a25d9504c82f912892110580a884a0610a10e003e129) h3Z)
 (h3U 0x1d810d4148114d9190cc9848c50854269d5884d0289e049a75621340a7b4226159cd04829d4289876541230a78a1261d95084c29d95092110580a48444608920e003e0a9) (h3N h3Z
 (h3U 0x3a8a9bb412b3122a32189121880543ab21018f3130550eac84027cb8c0cc2bb20118f2e28530aec80427cc4a0d0491114210b08520911110e003e08a) h3Z))
 (h3U 0x3a3282a30ab43992a20b392191899080452bb0a118463c0350eca6824116e80cc3b292018b4760930eca48602afd814c3b28a1902c060330eac48620fa5124c3ab120983bc44550eca68042eed10c4bb2918a03ec28512cea68420d60a0c4bab11a083b024930eac48260e409144bab1a09038d24320a22428510940c80e003e1a8) (h3N (h3N h3Z
 (h3U 0x2029bb2bb2a39a8a0b09099121804533a980a16fdc1114aec84261c8a8244ab3a18906d685112aec62841d2612490882c0522222310508980e003e08a) h3Z)
 (h3U 0xd949d9511d90d4c4a05c5048c9402699d4c49032b6049a67531240c6d422259d4d0482b0c2889675314209fb09261d95048c32aa849876542130bd04c261d950c8429f92892110580a48444608a20e003e0e9) h3Z)))
 (h3U 0x1d814d081914115cdd090d9dcc9884c454261d94d0840fb610a8567324103eb80a25d9508c40c5490987561324021720a25d950c804aac81895763124021910a619d4d0804a9c41a9675324103e4912a59d504c80caa42a8657423103e28c2a195cc5080c7a228a756234103e661229d584d080fa1829a657143203d648a84424602a20a80e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6104504567326475667232534132109876543210d7180a619d4d04830ba229856743201d6888661d94d04831c9829867543120b0a50a6195cd048295122a0322222430608a41240e003e0c9) h3Z)
 (h3U 0xc808ae6c68d0aa864ec2ec2424a6420130eca8620538e40cc3b2a190842f60350cea6804315d214c3b2a180937648350cae8604324d114c3ab1a00943944314cea6840324ca244bb2a188143928314cae8640315c9244bab1a08137624381281448860a20c80e003e148) (h3N h3Z
 (h3U 0x2b982b213230abb0909a112a0984c3ab1a09078785150eca86421e19244c3b2a0091f7528330eac80247d0090e01a0521228304520888c40e003e08a) h3Z))
 (h3U 0x31baa3a0b82a1b12c31b1388911a8a04c3b2a1908413c0950eca6840304b01543b29a100ad9a0530cae68420faa124c32b9a09030e84530cae68420f7210cc33a9a09040f48530eca68240ff8c14c3b29a0902cf245222283015208a0a20e003e128) (h3N (h3N h3Z
 (h3U 0x60a04c868e6ecce688a426422a150eca60843d054254b3a9081a74028312aec60843be892610a1120a22302490884c80e003e06a) h3Z)
 (h3U 0x460540572453721667131352231409876543210b08c0aa159d0c48302a28a857642130c1488a619d508c06e4941a976542130b1a48a6159d0c48285121c0341221430508940c40e003e0c9) (h3N h3Z
 (h3U 0x30505546724251245631421308a65743210f5248700d028890c182282450640a40e003e02b) h3Z)))
 (h3U 0xe0ca688cacae62a8264cee464246280150cae64802b9f015432b99200ae6a0530cae84260b96114c32ba19082e484330cea86420aa9214c3b2a19082de31112eca86420b74c144b3aa19082dc285242243015088c0920e003e108) (h3N (h3N (h3N h3Z
 (h3U 0x3282a032920b4390b189a1190a28542b3a1810edc44312eac48621b6cc250191114211302520910940e003e04a) h3Z)
 (h3U 0x724564605347671572635311322409876543120b4b40a61d5908c42cca248967523410aca512619d50c842a49428975634210a0449261d950c8429b92290912218301504940c40e003e0c9) (h3N h3Z
 (h3U 0x670605417436643531234221509876543210f2f40b024888a108580a90484610940e003e02b) h3Z))
 (h3U 0x3822a2bb3029a3a2ab393a131909089844bb2a1908495a1130eca864032528144b2ba190849285130eac86241106115433aa109848b48550cae8426108911453ab2091832d30514eac82406f24c0c53b29a10842629114cea82640ab8a14533aa1180b9b28380648444608a20980e003e168) (h3N (h3N h3Z
 (h3U 0x31923aab8ab0a3a310aa19091805433aa0118f2ca1150cea84063b6a824c33aa189073485130cea82641c7e124c3b2a091872125130eca86241bfc92490882c0544244444608a80e003e0ca) h3Z)
 (h3U 0xd5815914ddd0dd8891d908484c54261d950c84345d089857634210bf70a2a1d94c50831fa248a76541230c6e606a59d4d0842be1488967532410ace512a19d508c06b6141c0321221302510940980e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRLL : E19B.Tree :=
  h3N h3TRRLLL (h3U 0x43b029922821b013228a9bb8933ab18891a04d33aa091807fc1134cea842601ff0254bb2a091807fa1152eca842601fe824c3ab1209804491130eac428601124244b2b990a004c90312aec482601122444abb10a1804488930ace6428013220cc33aa190808c49130cea84620231224c33aa190808b48512cea648202091444b3a9a10808244912eca86420230c444bb2a118808c30912eca8642022cc14c3b29920808225130eca6842020892422602a40a80e003e286) h3TRRLLR

set_option maxRecDepth 100000 in
private def h3TRRLRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7660543063536227573514532211409867534210c20922619d504c0ace24198657342109e48a261d5904c0a8c2218975643210cf04a2255d908c4341124a0322221430604a10a80e003e0c9) h3Z)
 (h3U 0xa08650cece870ae2a62cac482244860114ace0468318308452b3891a045ec1114ace246812868844bab1892029492112eac26480afa444c32b989202b790312aec62481192284c2b39892046588330eca86420ef9484c33a9a1083eb51112cea648211f91844b3a9218849e45108980a44304520920e003e188) (h3N h3Z
 (h3U 0x2102832b99baa0bbb20b2992189044bab1a0816f030312aec86205bc0a0e0192112211302510940920e003e04a) h3Z))
 (h3U 0x2bb201b23b02a1ba98b2ba8b099091204c3b2a1908331c0530cea86420ab5244c33aa11882cc48930cae64820c39124c32ba190831d44512eca68420cb0c444abb1920832824921228428602a40a10e003e0e8) (h3N (h3N h3Z
 (h3U 0xcc0860a8e2aa8cca8a68424426130eca86421bcd82543b2a18816f251152eac82605bc142601a0524222250444604940e003e06a) h3Z)
 (h3U 0x756406534671216345425321214300a876514230b7f40661d95080c6dc3048975642301b14c0aa195d0c806dba249875643120b5e88a29d94d0086de94290511218288482640940e003e0c9) (h3N h3Z
 (h3U 0x53547664426462423512131009876543120f3ec12a19d4d0843cb144a865724310f3049300d02909142142884848c0c08e003e06b) h3Z)))
 (h3U 0x56384706271875432513465752421431008a7654302143381229d950c4090c6028a76543120431806a1d950c8048ed02a87654321023b406619d50c84092c22986754320124b086619d50c8048eb02986754321023ac06a1d950c84092a22a87654320124a886a1d950c84097982a87654320125e606619d50c84097942986754320125e50644450520920920e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x641575363475614232672324151008a67540132d35822299d5008c6e9d088967540132cbd412619d50c48274c288957641320a6d09261d950c84314a289876542310ba862261d950c8432d18492110580a82488508980e003e109) h3Z)
 (h3U 0x2b211c8bc283218bb9b1bb21a1090a854bb2a1900c73c0552eca864211d28254bb2a1900c75a0530aec86241242424c2bb2190844d90530aec8642113a40cc3ab1218841088530eac4862104620c4bb2920983eb84912eca48620f861144bb28a1183e284330cae64821398924c2bb1a0904d7244c0544244460640a40e003e1a8) (h3N h3Z
 (h3U 0xa8ce0ec0ac8906e46c62486242a112eca86043df3014c3b298a106e984930eca62481c121154bb2a009976744534cea62841e10a250890314180a84490608980e003e0aa) h3Z))
 (h3U 0x203ab02a1b43aa1b8c3223899890912844bab2190843ea0530cea86240cc62144bb2a1180bcf88330eac684210f544543b2a109843a50550cae864210d51144b3aa190842629114cea82460bbca14532ba18903f424581248428602940c20e003e128) (h3N (h3N h3Z
 (h3U 0x1b3c03a0298ba133b2289132a09844bab1920874ac0512eca86421d24a44818a10a180a90488610910e003e04a) h3Z)
 (h3U 0x194c15d9085d99d0610950d48448c2619d4d08430e2489865743210c388c225d9508c42d39908975624310b4e62261d948500e7e1818967534210c1c522259d50c40af31418965743210c1c4c22595cd040af3121c0341241450850c09420e003e129) (h3N h3Z
 (h3U 0x5959d098d891d4d4d0488d040225d94d0807d29419875634201f3c48700d0490514214302520910c40e003e04b) h3Z))))
 (h3U 0x19c14901d50d8e1148dd5a08959c4c84502615d890c04aae0498576243012a980a615d890c04a9d0898576243012a540a255d8c9040a8c24985673214021308a25d95084c0a8284897654231021ca0a25d95048c0a7a50987654312029c90a61d95048c0a5988987654321029060a61d95084c0a313089765412301da48a484416028a0a20e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7430646054573576223565321211409876534210d16922619d4850c33d244a875623410c8a89225d94108c7351818967531420aec512259d4c0852b8941c0344242442604a40940e003e0c9) h3Z)
 (h3U 0x281b2829233ba998b3abc0b218909204c3b2a1180c8784350eca6840335924543ab21900c7b46150eac684031b9144c3b2a19084d132130eca4286132cc14c3b29a1084b329112cea42681294a14c3b2a190847c26130eca684210f8944c3b29a10833224580a824888a0c05420e003e168) (h3N h3Z
 (h3U 0xaca4e08e6c6ecec86648228a24112eca82407e0220c53b2a190877560934eac62409dc490e02a1124212281490608a80e003e06a) h3Z))
 (h3U 0x32143a83aa1b12bb231221ab989089804533aa10983a5c0352eac82046e52824c3ab1881238d84312eca60284e99844c33a8a1813a460552eca82460ebd2154bb2a0901bae48314eca68024e3894453b2988213a324520a24290448604a80e003e128) (h3N (h3N h3Z
 (h3U 0x3b02a1b022bb21b8b2108a1199284c3ab2189072484312cea68241c64a44888a0c0542242460608920e003e04a) h3Z)
 (h3U 0x765435605434733727161431262509876543120bff40a6195cc9042ff2248957632410b80512619d50c8429894290912218301504940940e003e089) (h3N h3Z
 (h3U 0x5564476463532631242315100a865732410f38892814818890a180a90484620980e003e02b) h3Z)))
 (h3U 0x605452047606743753273653527321114089765341203f920a25d94d0408fe48198675431203f910a619d50c408fe4419865732410508c1261d950c804fb30298765432103ecc06a59d48d04140a44a96751432032490aa59d450c08c9241a86571342032e88aa195c4d008cba219a7653241050261269d9504c80c91829a765413023246062959cc5080cb9228a5673140232e48704510848a40a40e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x9815c18d0518909a051cd14c484d42619d44d0835d424a876531240d7488a61d9484d0369182a876513240d8a606a19d4490c3691449867531420d8a506619d44d08345924a876531240d1648a61d950c84326921c0342248442620a11240e003e129) h3Z)
 (h3U 0x194195148dd94d118cdd14d0848440261d94d0482b93049867543210ae2c0aa1d9408d06b82828967513402ad2512259d44c812b71418a65703412a26492255d808d0687922c11442424424a0884c40e003e0e9) (h3N h3Z
 (h3U 0x2830a231b123413a990a19aa90854b3a99200f5444334eca46821d5091602a03242242844a0620a20e003e04a) h3Z))
 (h3U 0x2812439b3a0ab221b8b1a9aa09b1090054abb190a0455c1152aec64280fef0254abb118a0419a2130eac84260b3e484c3ab118a029f91130eac42680a5e4244b2b899202a290312aec248611462244ab38992044088330cea486211f9144c3b2a190845332108980a824a0520920e003e168) (h3N (h3N h3Z
 (h3U 0x302ba1abaa2a32a18b0909a111804c3b2a190870384330eca86421c64944888a0c0548244444610a10e003e04a) h3Z)
 (h3U 0x1808c151ce19d9944d519c5508c508261d950c843386029875631240cdb08aa1d95084c2d0a42a876542130ade90669d94c50832c944a0322228308520890c10e003e0a9) h3Z))))
 (h3U 0x380b2a342ca192a419393b3a2b94319908804d32b908218abc0934cae428062af014d32b90a180abc0352ace240862ae8254ab3892018aba0552ace248602ae80cc3b2a19080cb84930eca8624032e114c3b2a18810cb84330eca86042279824c3b2a190089e60530eca8642027980d433aa19080d548950cea86240355215433aa18810d548330cea6842013d124c33a9a09004f44530cea6820413d10c53b29a1080d530914eca68240354c1453b29a0810d530312eca8642013c9244bb2a189004f24512eca8620413c90c888a0a40a40e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1d415d98114d95c94584dd04c84c90225d950c843535089876532410d4091261d58c90434da248976534210c0652225d94c9042ee1448976543102c8650625d58d0842fe1288975632410c7249225d590c40af1121c0321228422604a20c80e003e129) h3Z)
 (h3U 0xc50eae8ae0a68ecc870c268822644a150eca8462130301543b2a11884a6a0930eca84620ab6124c3b2a10982ea84530eca86420a9a10cc3b29a10840f45130eca86240dd11144bb2a19084a828930eca864211449444bb2a190833e24924224301508940c10e003e148) (h3N h3Z
 (h3U 0x302982a0422ba2b232a0919089184c3b2a1908772c0330eca68025d7240d433aa188175c48314cae86205dc090d028890c182282450640a40e003e08a) h3Z))
 (h3U 0xa04ec906c2ec8a6e2aa8ce6a2684240152ace02864dc30854ab380a19371c0552ace04826a6e8854ab380a11ad3a1112eac84260aca4844bab1a09033791130eac64280ad2414c2bb211883188a112aec64280d0a214c33aa091836f46130cea46820c4cc84c33a9218836d31108580a84490510910e003e188) (h3N (h3N h3Z
 (h3U 0x3201ab02a3212ba3931a9090a0984c3b2a1908713c0950eac86043c2540d01911142113024908c0c20e003e04a) h3Z)
 (h3U 0x119d41541d8d89dd1949d0c489044c261d950c842f0d029876543120bbf086a19d4d0842eea488976541230b9c60a6959cd048282928c0922228301520888a20e003e0a9) (h3N h3Z
 (h3U 0x14819015c4c518c84d90c85094261d950c807d1a448965732401f30492814848830a180a82460640a40e003e04b) h3Z)))
 (h3U 0x14da05c9951c10d99611c960dd5048c842a195c810c539610a8657024314e5822a195c08d04c0510a86572034130142261d58c49009649098756132402592222595cc8500d1481985763124030b142615d84c900c2c4889567321404a510661d94c904137a3098765234104de8a2619d4d0840f799098675432103de62261d94d084101950987654321040652211301504910920e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x105995d815099d161c94c94c508c4261d950c84364e049876524301c2309261d94d0842ee422a876542310c22892a1d950c806ee221a0322228302520920c20e003e0a9) h3Z)
 (h3U 0x1c1950d515d8d4dcdd905448490c802a1d9508c4293d029865732140a4d08a6195d0c84292c219867534210a06522619d50c8427f14291114180a824888c0920e003e0a9) (h3N h3Z
 (h3U 0x318281b20b3929b8b12092918aa04c3b29a10877d88550eac86403df510e04a0322218302520920c20e003e04a) h3Z))
 (h3U 0x392a1bab302a1b89c3b3123a18891284c3b2a1908461c0530eca86421182814c33aa19082f248530eac84620fa9124c32ba190834144512eca4862106cc244bb29a1082ea30512ace46820fa89244ab39a10832824522222430602a40a40e003e128) (h3N (h3N h3Z
 (h3U 0xc08a0a8ea6c88c446c46246228a130eca86241be3014c3b2a1890750a0930cae68241d3d114888830c180a90488608940e003e06a) h3Z)
 (h3U 0x19c480dd81509d44995188d148504c261d950c843276019857602431bbd092a15d880d06ef2228a76501432c9061269d9440d0b24182a1124221310510910908e003e0a9) (h3N h3Z
 (h3U 0xa2caa68c8e64864a24c682018128149089108580a824a0620a20e003e00c) h3Z))))
 (h3U 0xd590a1d9159215c5d0c5c954d0448c802a195c850c0ef608a8657214302fb442a559cc10847cd0898756142302572226195cc8500d0c81985764123035f142615d8508c083448985673214030710661d948d040eea28986754321032c622619d4d0840d698298765342102e654261d950c840ab94898765342102e050a11301520910920e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6505440657376227614731342213509857643210c2e8a2615d9004cb592219867534210cda522619d4c9042af9449867543210ab44a2615d908c4331124a0322221430604a11280e003e0c9) h3Z)
 (h3U 0xec680a0a70c48c628ec902ae4a22864130eca68421386824c3b2a1900c6d84930eca86241382115433aa1900b8444930eca684212f8c24c3b29a0814c130330cea864212f8a24c33aa18814c128350cea86420d80924c3b2a188136124380648448604a21280e003e148) (h3N h3Z
 (h3U 0x182b1a3b211a3ba3122909188a8543b289a0174248934eca86043df0a84c3b291a00f3c28930eac46803dd892601a05212243085048c0c08e003e08a) h3Z))
 (h3U 0xca870ae2a8e702e864cec464246820130eac80265017044c3ab20819405c0950cae60284d32845432b9882134ca0930cae86241012144c32ba099040484912eca82640e552444bb2a189039548930eca84620f6cc44c3b2a19083db30912eca84620cdca444bb2a190833728924220b015048c0910e003e188) (h3N (h3N h3Z
 (h3U 0x12b02a01ab9b299b3a9a309089204c3b2a118873c60934eac82605c9492602a0324222281450608a80e003e04a) h3Z)
 (h3U 0x18d5c14c4159d9d18d9c91048904d4261d58d0806fe421a876543201c22912a1d950c84307a428a76534210b2251229d58d0842c9124a05212283015208a0c40e003e0a9) (h3N h3Z
 (h3U 0xc98151d89d08545158d4508c280c908850a1812884a0890c20e003e00b) h3Z)))
 (h3U 0xe0c8a690c8ae6cc4ece62a48244a620130eac84620abf014c3ab211882aea0930cae64820ab6124c32ba19082ac84330cea68420aad244c3b2a18902aa48512cea68240a7ca444b3aa190829e289222283015088c0910e003e108) (h3N (h3N (h3N h3Z
 (h3U 0x8ace6ac2e6ca48c42424268a60130eac86241b5610c90890c0542250444608920e003e02a) h3Z)
 (h3U 0x1d49951814d1d91cdc85104c4c894261d950c842cf5029876532410b3289225d94d0842a49429876524310af049225d58d0842c592292111214301504940c40e003e0a9) (h3N h3Z
 (h3U 0x118d559c55198d094450c8c80242448860c0541244450640a10e003e00b) h3Z))
 (h3U 0x60a90c4eaecca848e6e64cca2428260152cae8624123f0254b2ba18903c8a1130cae48260c1e444c32b90a1843690930cae64280e9a40cc2b39209831789130ace64280c6220cc33aa190848d48512eca68420f58c444bb2a190844c30508980a90450510980e003e148) (h3N (h3N h3Z
 (h3U 0x301a82a03ba33a9230a09190b2984c3b2a19086dec0330cea86025d4e20d432b9a08175344314eca86205d90c0d029090a1822824a0520980e003e08a) h3Z)
 (h3U 0x1d49d198150dc5049990cd0448c94261d950c84342e029876543210abb40a6159d0c842cca228975643210af060a619d490c428114290914214301520920920e003e0a9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRLRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1c18c5594dd91d8c49949090854c402a1d590c48331504a857643210bf540a6195d08c42edc249865742130bfd08a6195d0c842eb4219876534120d3260a619d4d08432994492112180a844848c0940e003e0e9) h3Z)
 (h3U 0x48e6ea8cc0a8e6a2ed0ac2662a2448130eca684212970844b3aa091836586130eca864210fe10cc33a892184a248950eca84620d9d185433a98a102d644950eca42680e711144bb2909a04a430514cea248610d492453b2891a037024542242442602a20a80e003e148) (h3N h3Z
 (h3U 0x2992a43b0a3a32b20a1098a99004c2b3a189076ca0950eca84621da4c24c3b29a10875f30350cea48621da4a24c33aa190875f28330cae86421b8090e0192112211302510941120e003e0ca) h3Z))
 (h3U 0x302a1bac0bac3211a28ab231918a10804d2b38a190357c0352aec48026ade82542b392188294a0330ace68402d39814c2b39a09034160350eac68024d5940c4abb2190833928912cea84260cf0a144abb21810b0528312cae84260ce09144ab3a1810b0324320a28428490890c80e003e168) (h3N (h3N h3Z
 (h3U 0x38ab3029a3b39a313a11918a0a8543ab1a100f0ac0550eac68205c26824c33aa190870628930eac86421bb89249089108580a844a08a0c10e003e08a) h3Z)
 (h3U 0x465873065054655262367212311340a976532410ba780a25d95084c2e94229875643210ba3086619d4d0842e6a489876543120b9490a25d950c8429a92891114180a90448608a20e003e0c9) (h3N h3Z
 (h3U 0x670540537872715154332142609865732401f3688680c828a10a181290488620920e003e02b) h3Z)))
 (h3U 0x7654820135660543755437876433124120987653420147b812a1d94d084117601896753241044510a61d94c90050d441897562340138709261d5908c40c94229875634102217086a59d490c0521248a87651430244a906a5d5890c04b6a28a875623401404892a5d944d008aa2218a765432014a060629d94d0804f01288a7564310228448688488604a40a20e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x6752055074356176461351432341209875642310d7f42261d590c482c34289875642130b4908aa1d95048c358a42a876543120ba652225d950408f45141a875643120c0c4a225d590408f1b921c03212283045108c0c10e003e109) h3Z)
 (h3U 0x1895945d4d9491945d08d0c48d040261d95048c27de0898765431209f3206a159d0c84279228a8576423109ee892a5d9508c427a924a0511218301504940c40e003e0a9) (h3N h3Z
 (h3U 0x2192bb321a8ab13a1ab08a111804c3b2a1908783c0512cea48261ce6214c33aa189073e88352eca64281c79115049110c180a844a0608a40e003e08a) h3Z))
 (h3U 0x6c50ea2ca8aec6e48ace64a8426820134ace246810cf044d2bb099203cbc0934ace2468108a884c3ab118a041e91112cae24860a7e4244b2b899202fe90330aec84260ffa2844abb0921830c88912ace26480e9620cc33a9218844c45108980a90484520920e003e148) (h3N (h3N h3Z
 (h3U 0xce0a880ce30ee4684a4a866422c130aec64821cc9224c2bb218096dc48312eca68421cd8c250192110a123025108c0a40e003e06a) h3Z)
 (h3U 0x7025566045354746573464312131209876543210c7d422619d4d08431d448a875641320c64892a1d9508c431b1818965743210a004a26159d084c287121c0320a18302510940a20e003e0c9) (h3N h3Z
 (h3U 0xc0a882c4a8a6642a264ec80124224421602a0922230310508920e003e00c) h3Z))))
 (h3U 0x190d5e01509420dd9a15c4d8595c484c902a1d5908c04dbe02987654321036d41261d950c8409d502987564231036b09261d590c4809a4229875643210369086619d50c840d9a42987654321035062261d950c840c3182987654321035e51261d950c8409394298765432102ee4a261d950c8407912498765432101dc48a48448602a11180e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0xc119d81518549d51c5888514c48c2a1d950c40b4b281a875643210d3c8a2a195d04c0b4e2218a67543201c08522299d50c482ab9428a75643201d064a22595d084c332122c0540644424608940c80e003e0e9) h3Z)
 (h3U 0xc04ea80a4eca8648c2d062e8262684a130cea60285317044c33a988214c5c0930cea80265336844c33aa08194cda0930cea86240b92144c33aa09902e484912eca82640f151444bb2a18903c544930eca84621338c44c3b2a19084ce30912eca84620f689444bb2a19083da24924220b01504940a10e003e188) (h3N h3Z
 (h3U 0x32ba1a31aa29b13399090a9a0804d3b2901a0f39c1114cea40863d6e8444bb2a18906d585130eca86421db914490882c0541244308508980e003e08a) h3Z))
 (h3U 0xea4c0ac86690ec4a8e4a4c6e6824220114aec68042f5f02452bb1a0903d6c0350eca86240c9a80cc3b2a1900b9e60530eca86240b3180cc3b29a1083bc44930eca86024ead10cc33aa18903c028530eca86042eb8a0c4bb29a09030424324224422510940c20e003e148) (h3N (h3N h3Z
 (h3U 0x3282a022909b3b1a090a11990b284c2b3a188173144330eca86421c74c250190512218302520910940e003e04a) h3Z)
 (h3U 0x18148151914dd905cdc85850c4c894261d950c84304d029876542310bfc89225d9490c42bd1448975634210bdc49225d590c842f792290914214301520908c40e003e0a9) (h3N h3Z
 (h3U 0x657305451767641136524221308967534012f4ac12a1d9490c07c9a248a67524310f1e49301501921112142814a0608a40e003e06b) h3Z)))
 (h3U 0x115d981520195cc8dd44d5ce1c84c48490261d950c8414351098765432014c940a61d950c84139c3098756321403b108a619d4d084143a4898675321404f090aa1d58d08413aa2898765123403ac88a25d94c85012298289765421034f460661d950c841191509876534210484522259d4c850112942896753210444850625d590c840d313098765342103e44a261d95084c0ca922987654210332e48700c88888c11480e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x15d1481d18c558d20594cc9045948261d590c40a7e4219876510324d9890661d58850c35f2249875610324cd288625d9404c93661418975612430d7c49225d5804c9334921c1144241444604a40c40e003e0e9) h3Z)
 (h3U 0x643853564721654217631522431009867543210b0d10aa195d0c806af224a876534201af8606295d8d0806a0921c0322218302520920a20e003e089) (h3N h3Z
 (h3U 0x1508d459191d8c90c859448c02a1d9490c07c82248967523401f1e492814818890a180a824a0640a40e003e04b) h3Z))
 (h3U 0x3902b1a3b029a21b20ba8bb18a9a10904c3b291a0837c48930eca284071fd20cc3ab2118846a46130eac46820ded124c3ab11a00b7d44330eca864210a0c84c3b29218845929130eca46821108a24c3ab2118840a26130eac48620d24944c3ab11a083ce24940642450844c09440e003e168) (h3N (h3N h3Z
 (h3U 0xe8acc0a86c846ec4842646822a130eca68403d7f014c3b29a08175ea0930cea86421d60a249089108580a884a0890c10e003e06a) h3Z)
 (h3U 0x641376543573476272562523114008967540231b85822259d4c0906c7d089867540231ced412259d50c482c54289876543210b82a2261d9504c828612892110580a42448608a80e003e0c9) h3Z))))
 (h3U 0x29bb0bb2a101ba2b43aca3142c9421209884c3b2a18108e2c0930eca8640238b014c3b2a19080e2c0330eca48620286224c3b2920980a188530eca4820628620cc3ab121880a184930eac48260286114c3ab120818a184350eca8462028522543b2a10980a148550eca8420628520d43ab211880a144950eac8426028511543ab210818a144314eca86420384c2453b2a18900e130514eca86204384c0cc3b2a19080a728930eca8624029ca14c3b2a18810a728330eac8642029c924c3ab218900a724530eac8620429c90d08920c41440e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x5260542057375156772863164214309876543210ce0c22a1d950c482baa48a876543120ae090629d950c842c7948a976531420d3451229d590c8432a128c0540644450520890c10e003e0c9) h3Z)
 (h3U 0xacce0a8402a6e6caac6f046c6824248130eca682412821444bb2a18904bc60930cea684212e9814c3b2891a04c050550eca084632d540d433a892182af44950eca64280a6d114c3b2a19082a744312cea24861330a2453b29218841925114cea26840b5092453b2891a039a24584280c84884920c80e003e188) (h3N h3Z
 (h3U 0xeaacc0a86ace4ae6c4846246228150eac64821ddd1244b3a9a08174428312eac68403be490e0192110a14302510940c20e003e06a) h3Z))
 (h3U 0x2a3b011bb02a1b0aa2b998ab9188a3104c3ab2118838284930eac84602dee10d43b2a118838548550eac86402da8c4543b2a1180af328930cae68420da0945432b99200ae624940a48448602a11180e003e0e8) (h3N (h3N h3Z
 (h3U 0xae4c8ac6e4aa82a68c62264840112eac64821c07014c32ba190872044512cea86421c7ca44908830a180a844a0608920e003e06a) h3Z)
 (h3U 0x11d9415c4994d1149150d8c498c840225d584810e9f3049876521403a7cc0a61d94850c2743019875642301bd6892a1d588c412df2218976524031bd650a29d94c8052df141903112112884a0640940e003e0e9) (h3N h3Z
 (h3U 0x54070556365673263124312140a867534210f489070250190514181290450620a20e003e02b) h3Z)))
 (h3U 0xd180961c41d941a10de14dd95184904c82695d804d09146109a576103424518222959c4090d2be049a567012434834426959c4090d20d0889756412301e324225d58508c078c8898756324102c3212615d90c8412ac5098576342104ab12261d94d0840ac29098765432102b0a2261d950c840ba284896753124047c8c2259d44c9011f22898675214304ce89261d94d0840fe99098765432103fa62210b01484510910e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x140dd41194991059e058904c884d42259d508c434bc309867540231d8a906a1d94c508297a249876543210a4688625d94c5083669848a67542310d204c229d94c5082c2124c1140641444604a40a40e003e0e9) h3Z)
 (h3U 0x15c18c0951991c595d8504c90944c2615d8c5082a8c249876542310aaec22699d50c482aa9489867542031a3e506a55d90c842a0928a857632410a8e492259d50c8069e921c0340a44450488888c80e003e0e9) (h3N h3Z
 (h3U 0x2b02ba1ab909b3b10a10a9899204c3b298a1078b44930eca84207d1cc0cc33a9920878728930cea86205c50a0cc33aa118877e24930cae82407de890e01a1121221430604a21280e003e0ca) h3Z))
 (h3U 0x302982a321c2b910bb9b0b3a209099284c3b2a1908475c0530eca864211c6814c33aa190847044930cea68420de9114c3b29a10842430930eca68420ab4c14c33aa19082d828530cea68420fa8924c33a9a10830e24522222430602a41240e003e128) (h3N (h3N h3Z
 (h3U 0xc08a0a8ca4c8c66e4862446282a130eac68241d4e10d43b2918a075448534eca84261b989150490514180a88448640a40e003e06a) h3Z)
 (h3U 0x15cd809d8151d4cd590d94904c5048261d58d084331428a876531420bfe892a19d504c82a7a21a976542310cbe612a19d4d048330148a0320a22302510940980e003e0a9) h3Z)))
 (h3U 0x7546381673456542374172545322131008a567023412418426959c4c900b6e049a657032414134426995c4c90104508896573124024f2422595c490c0b948489657312402512062559cc490080450895761324033d122255d8490c08ec4489567312402b710661d94d08409225098765432102e0912259d4c904103a30986754321040c64211301510508920e003e1e7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0xd8158161d094dc8598dc5054848d0261d9508c435d5049857643210d6a8a261d9504c0ac09819867534210cde522619d4c9042b01449867541302a5a506619d50c843339289857642310cc649261d590c80726121c0322221430604a11280e003e129) h3Z)
 (h3U 0x8ca64aec0ca8c62c8f0e722624284a112eca8642137f0844bb29a1084cfc0330eac864210a6184c3ab218812fc84350eca8246131928543b289a104b748930eca0246929d20d43b2a091840746150eac26840f25124c3b28091a3c344314eca62841348a244bb28811a4b428314eac628412609244bb28811a44924342242442604a20c80e003e1c8) (h3N h3Z
 (h3U 0x321b02a3a93a0ba9329a110b09854bb2a099073c30312cea86241cf0a0e01a0922228308520910910e003e04a) h3Z))
 (h3U 0x23ab03ab1b02a13b390a9b0a899091a04c3ab21180c2ac0530eac846030a6824c3ab21180c28a0530eca6842105d244c3b2a189035948530eac68421081144c3ab2189042144512eca68420e60a444bb2a190834728912eca86240caca144bab1a10839e25112eac864210109244bab2189039f24522220c30602a10c80e003e1a8) (h3N (h3N h3Z
 (h3U 0x32932a02a338b390a0a189199284c3b2a1908745c0530eca46821c5d114888890c180a90490610a10e003e04a) h3Z)
 (h3U 0x1d4d4d1649a1589c544d849050c802a159cd08430bd029876534210ab860a615d8d0842ff1449867543210a4c50a6159d0c842cc92490914214301520921110e003e0a9) (h3N h3Z
 (h3U 0x195d518c9d8d09190d48484c40261d94c104bd5a849865741320f524930450292111210b014848c0c40e003e04b) h3Z)))
 (h3U 0x380b3029022b1ba2a3a9bab12118990844bab219082faa0530eac86240be64144bb2a1180af790330cea68420b6d245433aa09182ce48530cae84260abd1144b3a9a1082f429114cea82460bc0a144b2ba18902ec24581228428602a40c20e003e128) (h3N (h3N (h3N h3Z
 (h3U 0x2088aec6caa6e8e2ca8c646224130eca84621b8a844c3ab21018ee044512eca68241b68a444bb29a0906d725112eac64281b749160490310a18301510940c20e003e0aa) h3Z)
 (h3U 0x19559d0d5d945119c8851c904c4c80225d5908c06d3c819865734210b4c8a2259d50c482979428965734210b124a22995d04c82bb122c0541224430602a10c80e003e0a9) (h3N h3Z
 (h3U 0x3040554665445654123212130a875640132f32a0b00d0892109182250450604a10e003e02b) h3Z))
 (h3U 0xe8ca0ca866b0ec48e8ac64e86424220114aec2846123700d4bb28a011c97a0950eca486210de80cc3b29a100bc660530eca68240cb180d43ab118a03bc44550eca68420c7d10c4bb2a10983c028512cea86042c88a0cc3b2a190848924912eac64280f649144bab21810ba324320a28428510910c80e003e188) (h3N (h3N h3Z
 (h3U 0xca0a808ac68e4c6e4c42866422a130aec84621d81224c33aa188170548312eca64821c78c2501905142123025108c0a40e003e06a) h3Z)
 (h3U 0x3762065607156743165434152413209876543201d1f80a61d58d0482afc22a876543120b3c90aa1d950c807472419876543120ace50a61d590c482bf922a03212283045208a0c40e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRLR : E19B.Tree :=
  h3N h3TRRLRL (h3U 0xe0ca8680c4b0a7242ecac2c46f0ea442628114eca864022e701453b2a19080b9c0352cae8206419282543ab21180846a0550eac8462011a80cc3ab211880a684930eac84620266114c3ab2118089984312cea802642bd844c3b2a190085a60530eca8642016980d433aa19080b348550cea864022cd20d43ab2190808731150eac846201d4c1543ab2118087530350eca84620160a25433aa109804328550cea8420610ca0cc32b9a10807925150cae6482013c92543ab2099004b24550eac8260412c90c90890a11180e003e2e6) h3TRRLRR

set_option maxRecDepth 100000 in
private def h3TRRL : E19B.Tree :=
  h3N h3TRRLL (h3U 0x706541564932827196483654481585732321008a7654302107d81229d950c8041f6028a7654321007d806a559c4810c15d04a95671240305740aa559c490c015d01987654321006b09261d950c4801ac22987654310206b086255d8410c813b088957614032032c12255d850c080cb028957614320032c06619d4d08401ea48a867542310078912a19d5084c01e242a867542103078906a1d58d084014228a875642310034892a1d59084c00d222a87564210303488625d9508c401b984897654213006e60a25d950840c1b9818967534210054522259d508c400b944896754213002e50a259d50840c0b941897563421004a4a225d5908c4009924897564213002648a25d590840c09921911141480e003e405) h3TRRLR

set_option maxRecDepth 100000 in
private def h3TRRRLL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x180c4151161d895c8c50dd1488c458261d950c8074ae029876543201d2941261d950c807085029876543210bac88a619d50c842b59428975643210cfc49225d58d0482dc92290314214301520910c40e003e0e9) h3Z)
 (h3U 0xa6d08e2ce86acae48a8e26a4422680114ace24680d8b084d2bb190a0409c0914aec264812828444bab189202ab92112cae26480ba24444bab10a1829890930cae26480a9240c4abb109a040f88930ace26480dba20cc33aa190835752130cea684210054244b3aa118849f46108980a48304540920e003e188) (h3N h3Z
 (h3U 0xaec0a80a64aac264ec48c662248130eca48621c621254bb29a10874d48914eac86241d9c90e01a0522228282460610a40e003e06a) h3Z))
 (h3U 0x39b22b2a2b21c3931aa12a3891188804c33a91a08325a0530eac86420c9210cc33aa19083234a112eca68420c1cc44c3b2a189031530530eca86420a78984c3b29a1082c325124224301508888a20e003e0e8) (h3N (h3N h3Z
 (h3U 0xc0a8ae8ac2a286cc68642642840130eca64821bbe8144bb2a19086ee29112eca86241b54a14908830a180a82488610980e003e06a) h3Z)
 (h3U 0x54736654026548656527213211430a967542031b7780a699d50c0868fd089a67543021ad5412615d8c9042dcc248967532140aef08a61d95084c28412492110580a44450608a80e003e0c9) (h3N h3Z
 (h3U 0x45650654667463321314221509876542301f3180a44450842c0548244450610a10e003e02b) h3Z)))
 (h3U 0x18150dd52605da15090590d60c9cc8484026995cc481109e029a65731240427806a559c48c1105502a95671234041540661d950c084d4b049876543201354c0a61d950c840d5301986754312035c90a619d50c408d724198756423102be892619d4d04808d222986753410223488625d94c904102984897653412039860a25d94d0408e618189567234102be492259d4d0480a6122896753410229848644444860a40a40e003e247) (h3N (h3N (h3N h3Z
 (h3U 0xc14105d890ddd48dd0d51448c8582619d44d0835dc44a865731240d7688a61d950c84357181a867512430aae512a1d9448d0339942a867501234a4850661d58850c3399249865721340aae48a6195c40c9292121c0342241430620a11240e003e129) h3Z)
 (h3U 0x282b182a3933a2ba30c130ba18909184c3ab190a048784530cea48621395244c33a98a104ca48550eac68421211144c3b2891a048144512eca8426133cc14c3b2a1081cdf30312cea68421340a444b3a990a04ba28512cea642092eca0c4bb29a10849525130eca84261128914c3b2a1081c4b24380688488888c11480e003e1a8) (h3N h3Z
 (h3U 0x302882a1aa30922133a119188b284c3b2a1908788c0512eca48261bae114c3ab1a1086fd84352eca68241d312150491114180a84460608a40e003e08a) h3Z))
 (h3U 0x3b02a1932823a93c21b3938b108a19a8543ab2118843ac0550eac84620f2a824c3ab211882cc84930eac84260bba114c3ab219082c784330eca862410dd2144bb2a19083b128930eca864210549444bb2a19082dd249242243015088c0c10e003e128) (h3N (h3N h3Z
 (h3U 0x1040a0aec8cace6e82c28a646824130eca84621ccd1244bb2a1900f4328312eac68403c1090e0190512218302510940c20e003e06a) h3Z)
 (h3U 0x6505460572375256131764132132409876543210c39806619d50c4830ca289875642013c2a88661d950480ef11819867543210b46522619d50480e7c9419867543210c024a261d590c806ef121a0922221430604a41220e003e109) (h3N h3Z
 (h3U 0x14194d15458dc50518d48d048261d950c40bd51418975634201f3248700d0492112211302508940c40e003e04b) h3Z))))
 (h3U 0x1901cd4150195e0c9588c55c59cc484c90261d950c8049e6029875642310277412a1d5908c049d502986574312027308a61d590c8409c421986754321026e92261d950c84099242987654321026261261d950c84084182987654321023052261d950c84096144987654321020e50a61d950c8407a92898765432101cc48a44450602a41120e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x6501654573657254364274213321009876543210c7cc0aa1d5904c8301224a857631240cf088aa1d9508c432b181a967541230ac648a6159d084c287921c0342241430510940a20e003e0c9) h3Z)
 (h3U 0x1b3a02b93302a0b1aa3c0a399288a19044bb2a19084d1c0930eca846210ba1244bb2a1180c2a84330eca864032a9244c3b2a11884ae48930eca86241289214c3ab21900c3b45130eca84620da9124c3b2a189032d44514eca86403354a4453ab21900c5d25140a44450602a40c20e003e168) (h3N h3Z
 (h3U 0x2b82b02a2b91ab3139a1891188a04c2bb2180977a84350cea84603dfd20cc3b2a189077530330cea80427bcc90e08a0521228304520888a40e003e08a) h3Z))
 (h3U 0x33892aa33982a1b38bb2a32a190899044abb20118b9cc1112aec80462e6f0144abb20118b9aa1112aec80462e668244ab3a189032b85112ace62480e62114c3b2a11882fe51130eca86420e4d414c3b2a118839749130eca84620e58c44c3b2a190839530924220b01448508980e003e168) (h3N (h3N h3Z
 (h3U 0x301202982b8b318b290a9a1099204c3b2a190872bc0330eca86025caa40d433a9a08172a48314cae86205c1c90d028890a182282460640a40e003e08a) h3Z)
 (h3U 0x181141515d90c99d58dc9448c8c450261d5908c06fde029875642301bf540a6159cd0842fca289856743210a2c88a61d950c8429b18889756432109d260a619d50c842e894290312218301508940920e003e0e9) (h3N h3Z
 (h3U 0x5016425516752342315621340a976534120f2e887025019050c181290490620a20e003e02b) h3Z)))
 (h3U 0x70645156834348762543476721523211008a567213043df80a2959c84d00f7e01a9765410324a5412a19d508c04c2d02a86754231030b40661d94d08414148498765342103f520a61d94d0804fd48198576432012f2c0a615d90c840bcb01a8675342103cc88aa19d4d0804f3221a8675432103ce50aa19d50c804f394198576423105004926959cd0480c09229a5673410230248624430520910c40e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x6173054056736465863424523211709876541320da580661d9508c43374249876542301b41086a1d95008c6ca2219876542310da0512299d50048f611419876542310cb849269d950c04b25121a1120a28302508920c80e003e109) h3Z)
 (h3U 0xc1d51959c994dd19150d449048c402a55d9080c6b76029a57643021adb422695d90c086b65049856732410ad709261d950c842a22829876543210a7662261d950c8428618492110580a44450540910e003e0e9) (h3N h3Z
 (h3U 0xc42ee80a86ced02c68a8662442a130eca86421e368244bb29820974484930eca60285ce211543b2a0118f5a44514eca82641b689260191114184290488604a10e003e0aa) h3Z))
 (h3U 0x2ab21bb1ac3a28a13b0ba1191a089004c3b2a190847dc0530cea684211c9244c33aa109837b48530cea862051ad20cc32ba189046a44530cae862051e510cc3b2a190842d31112eca84260be0c144b3a9a10845f29112cea84260f34a144b2ba189040924540642450850c11480e003e168) (h3N (h3N h3Z
 (h3U 0xac0ac0a86ae4cace46864242628130eca82461c3210d42b3a099071344950eca82641d5cc2602a1124222301510940910e003e06a) h3Z)
 (h3U 0x180d41510dd589d8ddd0990848c454261d94d080737e029876534201cdd41261d94d080736d029875643120bac88a259d4d0482b59428975643210cb049225d58d04832392290312218301520910c40e003e0e9) h3Z))))
 (h3U 0x2c031383a43200bb2ba9939aa429219890b04c3b2a18108cec0930eca8640233b014c3b2a19080cec0330cea48620336224c33a920980cd88530cea4820633620cc3b29218806884930eca482601a2114c3b29208186884350eca8462033542543b2a10980cd50550eca8420633540d433aa118806844950cea842601a1115433aa108186844312eca648202d8c244bb2990a00b630512eca642082d8c0d4b3a91a080b628952cea462802d8a154b3a918820b628314eca8642032892453b2a18900ca24514eca8620432890d08920c41240e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x642246647551442376353511372009876534210d4b80a61d950c482f24829876543201cdd206a19d4d0482fd2229867534210d3450aa5d94d048315922a0914214301510910c80e003e0c9) h3Z)
 (h3U 0xe70c02cac0a86e4aac6d04ae8244628112cea648211821244b3aa1180c4284330cea684032f924543b29a100c1245150cea64802dd912453b2a11884af30512eca68420b049444bb2a19082bc24580a44450602a40a20e003e108) (h3N h3Z
 (h3U 0xc08e6a862c8ec6aca224a426840152cea80265d9e8454b3aa0819735a0930ace86241b66144c2b3a09906e784930eca86421db4c2490882c0544244444508980e003e0aa) h3Z))
 (h3U 0xc0288ea70c70e4aa8864ac286a44220114aec46028dbf0254b3aa0190b6ea1130eca84206b49814c3b2a109829960330eca82604d59124c3ab1882136b44550eca82046c4510c4bb2a180935829112eca60248c88a0c4bab2180931925112eac60284cec914c3ab20811b0324320621430510940c20e003e188) (h3N (h3N h3Z
 (h3U 0x8caae0ca6ecc862c862428464a130cae64821ba8924908890a180a884a0888c10e003e02a) h3Z)
 (h3U 0x18d5d15c114d1d88c9d18848d04542a1d950c482eee02a876543120bb941261d950c482edc229876534210bb5086619d4d0842e694491114180a90490890c10e003e0a9) (h3N h3Z
 (h3U 0x57663546264513145323421008a65734201f2c48700d0290912218282448620a80e003e02b) h3Z)))
 (h3U 0x60543072574698512261376234732141508a765432014d980a29d950c84136601a86754320126f40aa19d50c8409bd0198765430214d0c1261d950c804dab02987654321036ac066195cd084135a2298657342014d688661d9490c410298498765431202b460a61d950c408ad181986754231040a512619d4d0480ad14298675341022b450661d950c48092922987654310224a48648448848a21280e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x6372054065367673874151542314209876543210d8980a61d94c5082c2c249876541230c2108aa1d95048c2cf222a876542130a4288669d94c508340124a0322228308520910c10e003e0c9) h3Z)
 (h3U 0x1c55159814d19dcd1849d08c8c454261d9504c82916029876541230a4341261d950c8428d2289876543120a2c88a25d950c8428f1448975634120a204a225d590c8428312492112210b01508940c10e003e0e9) (h3N h3Z
 (h3U 0x301282b230a9b9398b21a89099204c3b29920876148930eca84207dfd20cc3ab1920877d44930eac84207d8d10c4bb29920878628912eac64821e2492608a0321228422604a40c40e003e0ca) h3Z))
 (h3U 0x28310231bb02a28b1baa38b28a1909904c3b2a190845ac0530cea8426116621543ab2099035c50550eac8460301d40d43ab2190841c45150cae82460bad115432ba098141844312eca68421014a44533aa10982ba28512cae68420fa09444b2ba10983b824540644424608940c80e003e168) (h3N (h3N h3Z
 (h3U 0xc0a0c6aac2c8a82e6286a48624130cea86403d3a20c53b29a10873a30552ace86241bb491602a0922218301520910a40e003e06a) h3Z)
 (h3U 0x305762476654463252637142513100a976504123c5d80a29d941048f255049876532410b9709225d95048c3142309876543210c9654225d9508c432494492110580a84490620910e003e0c9) (h3N h3Z
 (h3U 0x6c0c8ccac8a8a246482246140644444844c0942250442640a40e003e00c) h3Z))))
 (h3U 0x576426087436054387533157615123124089657420313b58122595d080c4ece0289657420313b141261d58d0480c6a889875643210318a1225d58d0480d228298576431202d8942615d8d0480a8a488956734120212912615d90c4808b24289567431202f48c26195d0c8407ea2489657341203a862225d58d0480ea984895674312037c5422559cd0480da148895673412026651248441850c04910e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1814ca11d5194589c595504508cc802a595c490c358e08a965712430b4944261d58c4902e6c909865714230be92222595cc850330c819856731240a651426159c508c29ac488956732140c4910661d950c84342150844c0541244460610940e003e129) h3Z)
 (h3U 0x2c460ea0a8ce4684aef046886a422c130eca286412ee214c3b28a1814bb88312eca26840f4a1144bb289a013d284350eca826412ed21543b2a09814bb48352eca62840f491154bb298a013d244314eca8624137cc1453b2a18814df30314eca86240bf491453b2a18812fd24381284490620a20a20e003e188) (h3N h3Z
 (h3U 0x18323c12b2a29a9b310a10a891804d32b92098769a0930cae42861e06424c32b909a076e90330ace62481c8620c22602a4122228310508980e003e08a) h3Z))
 (h3U 0xa0c40c86e80ecc2aace6e2a82864264130eca86420ff7014c33aa109834988530eac68420fe9444c3ab2189035b50530eac86204fd940d432ba10982ec44550cae86204ff110c53b2a19083ee29114cea82460b8ca144b2ba10983f224540642428608940c80e003e148) (h3N (h3N h3Z
 (h3U 0x232aba232a19333991189908a80453b29a10873ac0512eca46281ce62144b3aa190873888352eca68241cd9115049110c180a90488608a40e003e08a) h3Z)
 (h3U 0x505646051571574337643461213208976543201c1d10661d590c843022288976543210b12522259d5084c27d9428965734210c1a4a22595d084c2e3122c0541244430602910c80e003e0c9) (h3N h3Z
 (h3U 0x11d94194d095cd14c4c5088582619d48d007ca5029876534210f1c48a44450842c0541248448640a20e003e04b) h3Z)))
 (h3U 0x8c02aeacee0a68ac6ec424ac4642628130cae84260a6f014c32ba109829aa0930cae86420a6610cc33aa190829849130eca86240a51214c3b2a190829330912cea68240a5ca444b3aa190829128922228301520890910e003e108) (h3N (h3N (h3N h3Z
 (h3U 0x6015489723154621466354532321009a65734210d6f80aa59d50c8435bd029857634210cf920a615d8d08433ec819865723410cf910a6195c8d0433ec419876542310cf908a61d9508c433ec21602a2122230320520920e003e109) h3Z)
 (h3U 0x180d415019d5c99185c8d05088c4d426159cd080693c21a876543210b2ca0a299d48d042c8944a0522228301490890c80e003e069) (h3N h3Z
 (h3U 0x607304576427264234511521308a65732401f2648700d0292111214284444620a80e003e02b) h3Z))
 (h3U 0xc08a8b0e6ace70486e48c6a82644220134eac2486123300d432b9a09041aa0330eac48062d19824c32b92180bb760530eac28640c7580cc2bb11a0840048930aec46280ef1214c33a9a100b1f48330eac48260ec0c144bb29a10831930312ace486212249244ab39a090430243212244225208a0a80e003e188) (h3N (h3N h3Z
 (h3U 0x68cc06a6eac4aae4ca84624228130cea82641d09284c33a8a19071449130eac84261c311844bb28a11876331112eac84621d8898602a0924220c28602a10a10e003e0aa) h3Z)
 (h3U 0x1814415119cd5c9849d8d0d0884c54261d9508c07416029876542301b3740a6159d0c842a82228975643210cfc62225d590c842b09828957634210bd2522619d50c8429d14290314214301520910920e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRRLR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x18151cd0d1d89950d5d18885448c402a19d50084eead08a875641032bb3412a15d904c0afc5029865731420ccb0926159cc4903004229876541230b7e62261d95084c30f9849876541230c4c52261d950c8431494292110580a824888a0980e003e129) h3Z)
 (h3U 0x80ca650e0e2caa4e2ac8e8ac2648246134aec06842d9708452b380a1940bc1134aec06824d93014d2b381209ca0a2130eac86240ada484c3ab1a10839591130eac62480ade4144abb211884548a130aec6428115a214c3b29920831352130eca48620db5444c3b2992083e250512cea62480dbd1844b3a8a11841145108580a44308520910e003e1c8) (h3N h3Z
 (h3U 0x328b2c23931ba91319a8a1218804c3ab21180f1030930eac84207c14c0d42bb20109f6828350cae80643cbc9250892111211302510941108e003e08a) h3Z))
 (h3U 0x33aa0213ab02a1a0bb0a33919188992844b3a91a00b49c0512cea46802d22814c33aa19083474a130cea68420b81214c3ab1a10834645130cae86420d151144bb2a19082bf32112eca68420b90c444bb29a10829530512aec68420d109444abb1a10831c24520624430602a10a20e003e168) (h3N (h3N h3Z
 (h3U 0x302a2b2b90b092bb219891920a004c3ab20990705a0530cea86241c0ca14c32b9a1086fb25130eac86421b549149089108580a824a0890c20e003e08a) h3Z)
 (h3U 0x760453054175634374367123122450a967520431b9380a299d4c5082b65089857634210b150a2615d8c490274c229876542130b644c261d950c8428392892110580a48448608a20e003e0c9) (h3N h3Z
 (h3U 0x630540267426654451232115308975642301f40492814818890a180a90444620a80e003e02b) h3Z)))
 (h3U 0x11d5a0c1d6198150958dc56184c84848d0225d950c84123602897654321047f41225d950c8411850298756423102ff09261d59084c07bc2298756432102f508661d94d084122248987654321043e90a61d94d0840d4228987654312023888a25d950c84115948897654321045251225d950c4810d942897653421030e4a225d950c84098924897654312021048a44450602a10c80e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x1940dc81491c98e1d89d8d0d4844502259d44810ef33049876521403bccc0a61d950c84355b019867532410cea912619d4c841356a419867523410a3689261d94c85031a2228976523140cea60a25d948c053569818967523410c6849225d94c85028d922c1144242442842a40a40e003e169) h3Z)
 (h3U 0x60420540564136165637215332124098576341209e50a2a1d9508c4279a81a8675312409de50a619d50c48276128a0321228304490888c80e003e089) (h3N h3Z
 (h3U 0xec0aa08c6e2ec4ca4684a664228130eac68241e2a1444bb2a189075729112eca80265c38a0c4bab2189074625112eac80265d0090e01a0521228304510888c80e003e0aa) h3Z))
 (h3U 0x40213b1ab139b42bb122b2298a09890054abb09a10446c1152aec26840e6a8844b2ba09182c392130eac28460a7a444c32b990a02a190330ace64280eca20cc33a91a0844d45130eca86420f84c84c33aa190840130508980a844a0520920e003e128) (h3N (h3N h3Z
 (h3U 0x2a30b2ba1328a393192189a9080543ab1a09071044330eca84621d34a250190512212302510940c80e003e04a) h3Z)
 (h3U 0x1d5185d914d8d505490988c8450c02295d9040cb1ae048a75641302bbd80a295d90804f1a5088965731420bb50922559cc490319c229876543210c50a0a61d950c8430f24492110580a28308508980e003e0e9) (h3N h3Z
 (h3U 0x2a8ca8a4c26ac686284420180641450850c0944244460610a08e003e00c) h3Z))))
 (h3U 0x7564281065460483785765453741323120897563014234d82225d58c4108d3604897563014234b42225d58c4108d2d0489756341203490a225d58c5080d242498765432102bc94225d9508c40a5a48897654321029691261d950c840b523089765423101d68a225d950c84075a24987654231034662261d950c840d1984987654321034454225d950c840d0948897654231034251248441602a08910e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1810d5dd610545589188dc848d0c40229d95008c704e088a76540132d2981229d95004cb57d088975643120a9b0a225d58c508318c249876543210b9e92261d950c8432ea449876543210a328a261d950c842a1a2492110580a82308540910e003e129) h3Z)
 (h3U 0x309ba1b2a402a3ab31412b9929089a04533aa0190cadc1112cea8064331b024533aa01894d8c0512cea8024734e8444b3aa19082ed85112cea62840bc61244b3a989203c684530eca864212c9444c3b2a19084ce50512eca82460e951444bb2a18903b444912eca86420ed91144bb2a189034d25124220b014a0610a10e003e1a8) (h3N h3Z
 (h3U 0x21ab2aa30929a30938b112198804c3b2a189077ba0512eca68043b761444bb29882172584534eca82461cd49160190914182282460604a40e003e08a) h3Z))
 (h3U 0xe0c26a08ca6c8a68ec4f04e6484262a112cea80624b370444b3aa01893a0c0512cea80624f568444b3aa01893d4a0912aec86240e9e1444abb209903bd84930eca86420e95244c3b2a19083b648530eca86420a89144c3b2a11883d331124220b01508540910e003e148) (h3N (h3N h3Z
 (h3U 0x8ca6a8ec2e48ce642246a48260130eac64821cbd124c3b2990a072e44530cea82461c34a14c3ab2099072a24930eca82461c049150890511210b01510940c80e003e0aa) h3Z)
 (h3U 0x657105443687275562156234312100a876543102b3140a61d950804e78b049875642310aa0c0661d94d0806d99449876534120bd650a6195c90c06db924a865723041b6a48aa1d58c8052f6121909106182824a08a0c40e003e109) (h3N h3Z
 (h3U 0x19c04151d1c8518d450898cc543014908890a180a884a0610910e003e00b) h3Z)))
 (h3U 0x6243587637150541348767282612413509a5670134247f8426959c40d091fe088a567102434bb8126959c0490d465109a5671024351942225d59048c0b1c9089756142302c722261d58c9040b248498576432104b3142615d8d08412cc4889576324104b5112259d484d00fda9089675123403f6a2261d94850c141a84986752134047c942619d448d011f24889675214304ce91225d9484d00ef99089765123403be62210b01444508920e003e267) (h3N (h3N (h3N h3Z
 (h3U 0x15814158d1d499d85e04c904c884d02619d4d08075c428a876542310d7688a61d950c843689889876542301d88606a19d50c80760941a867534201d064a2a1d9508c06e3121c0340a42450608a41240e003e0e9) h3Z)
 (h3U 0x160d51d81511d89d5c490918c844c261d9508c42c1608a857643120aa68a2a19d5048c28ea219867542310afe5122559d08c42a3924a0310a18302508940c40e003e0a9) (h3N h3Z
 (h3U 0x47350754567164625314221309876534201f1f80a44441860c0548244450610a10e003e02b) h3Z))
 (h3U 0x31282a0ab1c3abb3a32c3a1a09918904c3ab1a090486a2130eca86421206814c32b9892048584550eca2684120922543ab2091845832130eca86421124c0d43b2a09183fb2a130cea24860d3ca24c3b2891a03cb28530cea02468cd4a0d432b98a1042224950cae62480ae8915432b9018a2a724380642448610a09180e003e1a8) (h3N (h3N h3Z
 (h3U 0x3a13301aa33a2bb3a18a9218890543ab2180972ea0950eac86205c16814c3b29a09072928530eac68421c7c924818a10a180a90488888c40e003e08a) h3Z)
 (h3U 0x1808de11514d84dd05d9504548d0802a595cd048320d049865721430caf2126195cc850324c819856732140a7910661d950c84333142844c0548244450620980e003e0a9) h3Z))))
 (h3U 0xca2924e70ca8ea69084c70ce8e64a42620152eca860422ff0254bb2a19008bfc0552eac8642031e8454bab21810860a0952eac864021828144ab3990a008290912ace6482020a4144ab390a1808590312cae428601ee2444b2b918a007088912cae468201c22144b2b892180c988330eca428602aa144c3b29209806a84930eca486201aa114c3b28a19006b84330cae86420379124c32ba18900de44530eac8462036cc24c3ab210980db30530cea6842034ca44c33aa19080b928930cea862402e4a1301510940980e003e2e6) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x3052674766542472327361425131008976542310cbf40a25d59084c29bc228975643210a8b08661d950c8434ca288967534210d2252225d950c4832b94291114180a82488610980e003e0c9) h3Z)
 (h3U 0xc4ea0a900ace6a4cca50e6c28624268130eca8642132b00cc33a8921847984930cea06284dfa10d43b2909a047944550eca60824df910cc3b2899204c630550eca2648129cc0d433a98a104c628930cea6284129ca0cc33a89a103f324950eca62480fcc914c3b2a19083a924342248442620a11240e003e188) (h3N h3Z
 (h3U 0x9302982a23123a33aa1ab0910984c3b29a10876485130eca86241ded8254bb2a098174448934eca84621b9492601a0521228282460604a40e003e08a) h3Z))
 (h3U 0x302282a032a392b10ab9b98b189099204c3b2891a037f88530eca24860df620d432b89a1037c44930eca68420d70c44c3b28a1902ec29150eca42860bc0a25433a909a029628530cae26840af0924c32b8992032524544242428602a09280e003e128) (h3N (h3N h3Z
 (h3U 0x33ab2b82a1331bb9209192098a844bab1a100f1dc0512eac68403c7a814c3ab1a1086fb44512cea86421c6ca14818910c180a844a0620920e003e08a) h3Z)
 (h3U 0x21478635046647825672532145130a965742103bcf822a595d0c04ab8504a965743102a4540a61d5850c82e0c888975613240ba920a615d8508c2894488957612430b65112619d50c842e3944842c0542242460640940e003e109) (h3N h3Z
 (h3U 0x630205416612465154234521308a67523410f2050700c88885091812844a0640940e003e02b) h3Z)))
 (h3U 0x855d98151ce19588d20dd9e108d084542a1d950c84133510a87654320147b40aa1d950c8411ed0189675423104af14261d9504c8111442987654130244510625d5908c40b743089765314202a708a25d94c5008a9c21a87652431048e90aa1d9490c0523a41a9765234103f888aa5d948d004fe2218a765431204f460a29d950c4093d1818a765432102f84c229d950c4807e1228a765431021f848702488610a40a20e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x558dd191d58d50c9a1d4d0894440261d950c8436660198765410239f30c261d94c4092ce421a8765142039f28a2a1d944c812ce221a976543021cac4c225d94d08072b128a0521224304504940c08e003e0e9) h3Z)
 (h3U 0x1d90d54499d4d9194cc9448d09040229d94c050aa7e088a75631042a9d8122595cc5082a6c248976543120a78a2225d9504c8286a848976543210a8894261d950c8429fa4892110580a22304510940e003e0e9) (h3N h3Z
 (h3U 0x3bbb02a19323a99a112a309928850291111218301520921120e003e00a) h3Z))
 (h3U 0x301a82a01b3a2bb132139b8a12089928543ab21900c6ec0530cae84260dfe114c3ab21900c6b84350cea842611a921543ab219083fa31150eac84620f28c15433aa10982d628530cae6842107094543ab209182cd24541248448602a11180e003e128) (h3N (h3N h3Z
 (h3U 0xcea4028a8c6a86cc426284a6240134cea84207bff01543b291a086eea0350aec64209d4490c9089109142241450608a80e003e06a) h3Z)
 (h3U 0xc099d559d9148d549cd1904850c402259d5008c6b3e088967530241ca9422619d5008c72e5048957643120a610a2619d4c50829b4249876542310a248a261d950c8433098892110580a84484540910e003e0e9) h3Z)))
 (h3U 0x4075862356743576854672372841231100a8756213043f9812a1d5884c10f5e02a8756123042a7442a5d948500ccbd08a97654230121940a25d58508c0fcc88897562134033920a615d9084c0a3c5089576124302f1112255d884d0074c4289675231403fa892259d4d0840fc22298675432103c8542619d4d0480f114298675132402b04c2619d4c4900cc128986753421021e48a10b01520920c20e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x199dd814d0d18dd49c8d4c9504904261d950c8075c444a875634021d7088a61d950c40b551819876543012b12506a1d58d040ac4921c0340a44430608a41240e003e0a9) h3Z)
 (h3U 0x302982821c392a0b11b3b3a0a10899284c3ab211884dca1130eca864211ee814c32ba190847485130cae84260e1e11543b2a11884e448530eca86421268c14c3b2a1900c9930330eca6842124ca4543b2a099044628550eca82605114a0d43ab1a1083ee25130eac86240e68914c3ab2188139924380642450608a21180e003e1a8) (h3N h3Z
 (h3U 0x302182a33bb232baa1289190a09844bb2a1908757c0330eac68205d2a10d433aa180970d48334eca68025bdc90d0490514181288448640a40e003e08a) h3Z))
 (h3U 0xae4c6a8c8d0e2c64e6aea8c2864240130aec82605067014c2bb209813fca1130aec82605062824c2bb20981367a0530ace6482105e124c2b3a091835984530eca86421059414c3b2a091833731130eca84260e30c24c3b2a190830130530eca82460fb4a44c3b2a190839728524220b014888a0980e003e188) (h3N (h3N h3Z
 (h3U 0x10282a309b8ab3391a0a99909205433aa118874248330eca84261ce8c1608a0321228304520888a40e003e04a) h3Z)
 (h3U 0x15909dc0d1590d459855c490d4c48261d94d08070a484a865734210bf688a259d50c806e99419856743210a7049269d590c80676121c0340a24430510910c80e003e0a9) (h3N h3Z
 (h3U 0x654756624536372243135112008a75641302f2a493015019210a184281488608a80e003e02b) h3Z)))
 (h3U 0x398a9b3a302a132a39c2339212891884c3ab21180af8c0530eac84602bde824c3ab21180af6a0530eca86240ba5214c3ab1a1082f145130eac86240bb51144bb2a19082bf28912eca86240ab0a144bab1a1082d725112eac86420b909244bab218902cb24520624430602a10c80e003e168) (h3N (h3N (h3N h3Z
 (h3U 0x3b12b029a3b29b8a1a0a91a30904c3b2a1900ee0c0530eac86205b7e824c33a9a1086d628930cae86421b58924818a10a180a844908c0c10e003e08a) h3Z)
 (h3U 0x554763654725317467121423213009876532410b4491261d950c40ad02419875643102b3a88625d94d0842cb9488976532410b0c51225d58d0842b0128a0320a28424604a20c80e003e0c9) (h3N h3Z
 (h3U 0x50367465754554621432113200a976531420f3142248441602a0922228308540910e003e02b) h3Z))
 (h3U 0xc08aa04c0d0eea64e64d04a66428228130eac42680cca4144bb29a100bd290312aec24680cca214c33aa1900bd288350cea468212552254b3a8a19044a48550cae2684111d11453b29920849530934eca82641128c1452b398a1044724582288424602a40a40e003e148) (h3N (h3N h3Z
 (h3U 0x302b2ba18b9132c33a2991188a04c2bb2190873348912eca68421bb0c244bb29a100eef30330ace68205d9c90e0192110a123025108c0a40e003e08a) h3Z)
 (h3U 0x605404276356764535741231153420a875641230d1980661d5904c0a79c21a876543021b3890629d950c40ab61418975634120d024a229d590c40ab5121a0920a243025088c0c80e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRRL : E19B.Tree :=
  h3N h3TRRRLL (h3U 0x10c802a4e6ce8a0e86a42ed06f08c486422a130ace0284627f084c2b38821189fc1130ace208462db01542b38819209aa2150ace0264826a84542b3882118a7a0912eac8246012a4844bab0a11804a91130eac648201364244bab190a007890512aec8624023a2844abb1a09008e89130ace648202722244b3a9209807352112cea842601cd4444b3aa189008550512eca482602552844bb2a109809549112eca84260124c844bb29209804931112cea642801acc24c3b2921880b526130eca846202d494421602890a10e003e2e6) h3TRRRLR

set_option maxRecDepth 100000 in
private def h3TRRRRL : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x35487215046673357647624131520a965731240b2f422a595cc850349d049875623140b7922261d5884d033fc849865713240b832066159c8c502c64489856713240b7f106619d50c84349148844c0548244450608980e003e109) h3Z)
 (h3U 0xaa0ce4880ec6a2ca4cee28a6284246130eca86241282214c3ab2190849d60912eac846031f181543b2a091847850550eca8260526540d432ba11882db44950eac86240a6d11543ab21900ad344314eca6482115ca244bb2a118845528514eac64820fa092453ab209903b824582280c84860940c40e003e188) (h3N h3Z
 (h3U 0x8e2e0a8c2846cce64a6482462a130cea86421d21244c33aa09816e248330cae86421b85144c32ba1180f0c44312aec68421dac94604a0322221430604a40a20e003e0aa) h3Z))
 (h3U 0x202b9b3143ab2a1a29aa231b8918908044b3a92018aa9c0912cea48062b270144b3a92018b35a1112eac68240c821444b2b9892030d84512eca82640c614244bb2a09902fe46130eca86420ac9114c3b2a18903342a124220b01490608920e003e128) (h3N (h3N h3Z
 (h3U 0xc0a60e0a8ecaa6c6ca824642428130eca84621bea8244b3aa0190ef988950eca80463bdd416019210a184250448604a10e003e06a) h3Z)
 (h3U 0x15d901d18150dc9594d89c48c8c45026159d0c482e2e029865734210a52892619d490c42e014490914214301520920910e003e069) (h3N h3Z
 (h3U 0x1d81014d98848d94914cc54850261d58c4813cf421a975631024f2e8870450490514181290488604940e003e04b) h3Z)))
 (h3U 0x10185d5c0d594dd18dd95885d4a08c84502259d480d0512e08896752034144980a259d480d0511d08896752034144541261d950c84084c28987653142023d092259d4c4900b6422987654321044294225d95084c11024898765432102508c225d95084c08722889765431202ca88a61d9508c410f188987654321031c4c225d950c48086928897654213034249248441602a10a10e003e207) (h3N (h3N (h3N h3Z
 (h3U 0x1009d9581d4d89e0915d18c914444c261d950c483563048976542310ce8c0a61d9508c43542849876542130bbaa0a61d950c04af3a819876532140a5688a6195d0840f1a2218967542310d785122595cc85031f922c1140648442848940c40e003e129) h3Z)
 (h3U 0x8ecae4c8ace6e43064d0a8626422a80130eca8642137e214c3b2a18814cb88330eac8642137e114c3ab218814cb84350eca4680336d22543b28a1814c348350eac4680336d12543ab0a1814c344314eca6480336ca2453b2a09814c328314eac6480336c92453ab209814c324382288484604a40c40e003e188) (h3N h3Z
 (h3U 0x3082a029b31312bb09a2991188a04c3b2a1908789c0330eac86403cc510cc33a9a08173728312eac68403bc890d0492110a14302508940c40e003e08a) h3Z))
 (h3U 0x300ba2b829a22bb1ba13213b119089a84533aa0091aaec1114cea80426e6f014533aa0109c46a1114cea804271168244abb2189032785112aec82640d2e1244abb189203dc84530eca86421101244c3b2a19082fe45130eca86420e45114c3b2a118844431124220b01508508980e003e168) (h3N (h3N h3Z
 (h3U 0x302a02a312b39b3a191909908a2849089109180a824a0620a10e003e00a) h3Z)
 (h3U 0x4765036726543435245641325121009a75614320c49806a59d50840f0f5029876543012a02c126195cd0807112248a67524301c42512299d4900c711942909122182824a0620908e003e0c9) (h3N h3Z
 (h3U 0xc0a8a4c46ac6642628482a0124224421602a0928224310510910e003e00c) h3Z))))
 (h3U 0xd9d49d51855258a185d50dc8d904c84022995c8410cba6048a657321042e780a2995cc8500b9e01a8765342012e540aa1d94d0840b950198675432102e310a619d50c804b8c4198756342011e0c0a61d58d084078301a8657432102be892a195d0c840ae222a8657432012b8886a1d94d0840b4982a8765342012d26062959d0c480889228a5674310222248644430520920a20e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x54687325064567248557132141230a965734102d5180aa595cd040b1dd04a965734201a5d40a61d584c903444828957621430c3b112255d84c90285c429876534210cfa51261d94d048328142842c0542250450620980e003e109) h3Z)
 (h3U 0xe28acc6a4e0a86e8c6ec508642842a134eca624092c3014533a990a04b0c0350cea860432ca824c3b2a1180c0284930eca84260c8a114c3b2a1081bbf84330eca806252c9845433aa190840245150cea82460efd115433aa0901b2244334eca68024d60944533a98210b58249242242844a0604a10e003e188) (h3N h3Z
 (h3U 0x138282b211b3139bab21a89098a04c2b380a11f6284950ace20487d8911453b280a11f7630934eca20487dd8c1601a1124221310510910908e003e08a) h3Z))
 (h3U 0xec0a864c80ae846eac6c46ce246a228130cea86402f1301542bb21900bc3a1130aec68204f0a824c2bb192082cb84930aec64280bb61144bb2a19083c150530eca82640ec8c44c3b2a18903a430930eca86420e5c984c3b2a11882c524924220b014888a0a10e003e148) (h3N (h3N h3Z
 (h3U 0xca0a8a0c46ce4cac6a846262428130eac64281c8cc14c2b39a0906d725130cae62481c949150492110a10b01510890a80e003e06a) h3Z)
 (h3U 0x141851d8d95d19d514594908c84c402619d50c80702e029867543201aa5412619d50c806795029865743210b3088a25d58d0482881829867543210bd2512619d50c842d894292112210b01508940940e003e0e9) (h3N h3Z
 (h3U 0x194d59c905951c485148c8d040225d950c807d21418975634201f2a48700d0490512218302508940c40e003e04b) h3Z)))
 (h3U 0x627053676054146584735874134312120986752431050d112619d4904c14344298765243103b909261d94904c0ee422a87654231050ca12a1d95084c143282a8675423103b8892a19d5084c0ee2228a7653241047a61229d94c85011e98289765421034cc606699d48d0411e9449a6752314047a50aa59d49040d331418a765432103ec49229d950c480fb1228a6573210450848700d08920c41240e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x5067310364656727812732424113508976540231d8782229d94c050b686048976540231d8142225d950c482b44289867531420b2109225d95048c325a288976543120cba89225d9508c42e092892110580a824a0610a10e003e109) h3Z)
 (h3U 0x1581951914dd0d494cdc98c8508440261d9508c42bb308a867534210aea922a19d50c842ba241a976531240acc60a6959cd0482b1928c0940644450520888a20e003e0a9) (h3N h3Z
 (h3U 0xb82023ab11a334139a9a11188a84c3b2a0190f4284350eca84063d0510cc3b2a1900f8d28352eca82605cf090e02a0922228308520910c10e003e08a) h3Z))
 (h3U 0xc0a60a808ce6a42ce6c46e82284462a130eca8642120300cc33a9900a37d88350cae46208df510cc3ab218903f632150eca68420fd8c44c3b2a19083c230330eca28461060a4543b290209ac828350eac82641060984c3ab010a1ac824340a42428608a09280e003e148) (h3N (h3N h3Z
 (h3U 0xc48a2c0acac62708e62a468824130eac68241d6610d43b2a18906ec44534cea84261d6ca150490514180a88488640940e003e06a) h3Z)
 (h3U 0x1d58150c0d94d589d61d8908c484502619d508c4336a449867543102b3e90661d590c40aa7a218976542310c74612259d50c84331928a0324221424604a20a80e003e0a9) h3Z))))
 (h3U 0x202b3881bab3b02a1a31aba923c2311189084c3b2a19008d9c0530eca8642036700cc3b2a18108d191130eca802642c6414c3b2a00918b190330cae8604228a144c32ba009906184530cae8024618610d433aa01908d148950cea820642c5215433aa08118b148350ace8064228912542b3a081906144550ace8204618510cd3b2a00990c030534eca80246300c0c533aa08190c028514cea82046300a0cc3b2a109808124530eca8420620490d048a0c21480e003e286) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x7260453025756721516734135123409876523410c2291261d950c84304a429875632410d4689261d58d0842f22228976523410d4851225d58c90434e924a0521228428602a40c40e003e0c9) h3Z)
 (h3U 0x33993a3302a3a922bb142a0a921889844b3aa11884c48a112eca84621032184c3ab19200c9c84952cea468212e921543ab19200c7c44950eac48621129114d3b29a100cc330314eca84620be8984d3ab1a100afb24380681488610a40a20e003e128) (h3N h3Z
 (h3U 0xecc0a80a6acac48c4a648242286130eca80247dc210cc3b2a190877560550eca62085dcd2154bb29881277448334eca80265d6491608a0920a28290448604a40e003e0aa) h3Z))
 (h3U 0xc0a86e90aa50e2caeec6c6a86424280150cea80426d36844c3b290821a9560930eca42806b81814c3b2909a02b960330eca62840c7d124c3ab1892035644530cea68240ddca44c3b29820931428930eca60428d60a0c4bab1a00933a25130eca60842c08924c3b298120b1924521221421510940c80e003e188) (h3N (h3N h3Z
 (h3U 0x382ab1ba3b339b98aa2890991204c3ab1a10871244930eca86421bac9260292111214301510940c10e003e04a) h3Z)
 (h3U 0x5647056083756725474253212411309876543210bcb41261d5904c82f1c21a876543120bba92229d94d0842e1148a976532410ba651229d58d0842b3928c0522228301520890c10e003e0c9) (h3N h3Z
 (h3U 0x56654742543612261415233009875624031f4648a8249088508580a844908c0c40e003e02b) h3Z)))
 (h3U 0xdd941e189158150d145e0495d9090448c22595cc05093160889657310424c58122595cc050939d0889657310424e74122595cc8500d4a90896573214023ca222595cc49008f28498576421304a29422559cc8500c6a48895673124031a9126195cc8500bd22898657312402f48922595cc8500dc99089657321402706222595cc49009c18489567421304d0542255d8c8500ea14889576312403a851240c42860c04910e003e247) (h3N (h3N (h3N h3Z
 (h3U 0x10555cd8151495d09e18c98c508c4261d94d080701c21a876542301d46892a1d950c842ec2229a76524301d9451229d94d0842f8924a0521228301520920c40e003e0a9) h3Z)
 (h3U 0x19455d151d989d49185ccd0884c40261d9508c4297e029867542130a59106a15d8c508295224a875641230a4e88aa59d504c8282924a1121218301510940a10e003e0a9) (h3N h3Z
 (h3U 0x388282ba32a9933b09a3191908a04c3b281a0977f88950eac60285dfd114d3b299200f0e28914eca46083dd4a14d3ab19200f7524914eac46083c3891601a1120a18310508920c08e003e0ca) h3Z))
 (h3U 0x280ba3b419ac3932a2b11b209a110880452bb109a0466c0352cea8402719682543b2a1188464a0330eca86402bc5814c3b2a18902f260350eac64280fa511543ab2190835644312cea68420fb0a244b3a918a03c028512cea68042efca0cc3b2a19083b024912eac46280e3c914c3b2a189038e24320a24430508940c40e003e1a8) (h3N (h3N h3Z
 (h3U 0x391b2382a1a1ba92a2a089190b04d3b2899026f4c0514cea62481bd300c888890c142250450604a10e003e04a) h3Z)
 (h3U 0x18150c1c949d949cd91d8cc8504514229d948c41324e028a67532140c9380661d950c087163049867543120c4288a61d94d040b10a21921122122884a0604a10e003e0a9) h3Z)))
 (h3U 0x15920dc099d21d50c9094d199d4c48c440229d950c804f26028a765432103c7806a1d950804cadd04a87654231020140661d9504c80ae4249856740231203086619d50084cadb089867543210200c06a19d50c480ae228a86574203120288661d9504c80ae9849a76540231204606a19d50c480ae9488a6754203120450644450520910910e003e1c7) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x30505647327667317325415223140a876542310d6690a61d950c843479889876542301ce0606a19d4d08074f1489876541203aec5066195d0c40ac1121c0340a42450608a41140e003e0c9) h3Z)
 (h3U 0xae0c824690acc6cae90ea626482a24130eac86204e2e10cc3b2a18904df60930eca86421369814c3b2a19084cb60350eca624812e121543b2881924b548350eac4286126512543ab189203c744550eac20648f1110c53b2899204b828514eca026492d4a0c53ab0921849924914eac26480f1c91453ab009923c424382288482888a40c40e003e1c8) (h3N h3Z
 (h3U 0x3282a022b13a31bb191a109188a84c3b2a1908787c0350eca68043c1510cc3b29a08173e28330eac68205dc490d0490514214302510910c80e003e08a) h3Z))
 (h3U 0xa0c2e0c688caea4cec2aea846844226112eca864030370144bb2a190840dc0330cae8426102e114c32ba1081c0b84330eac8624101d414c3ab2188140750330eca82460aed214c3b2a0901abb48312eca82460f78a144bb2a0901bde28312cae86240b4c9144b2ba18812d3243422424506088a0c80e003e188) (h3N (h3N h3Z
 (h3U 0xac04acc8a8e8a6ec68862462420134eca84621d0182543b2a190873f60350eca80625bf912543b2980926f844334eca82407cf8a0e02a1120622290490608980e003e0aa) h3Z)
 (h3U 0x18115c9c150dd159d8d45c4c84d1882299d50c04ac06048a675431029f380a299d50c40b09d088967543210b310a2259d504c827b4248957641230a5108a61d950c842ea2829876542310bd089261d9508c42d922292110580a48308508980e003e129) (h3N h3Z
 (h3U 0x70652456456253431324115200a976521430f4f42248441602a0922228308508980e003e02b) h3Z)))
 (h3U 0x3832a1a32b1aba21bb392a9210909880543ab209902cec0550eac82460b36824c32b992082cc84930cae86420b2e10cc3b2a18902bd48530eca86420b10c444b3aa19082c3289242243015088c0910e003e0e8) (h3N (h3N (h3N h3Z
 (h3U 0x301aaba23090a29b93210918a9804c3b2992086daa0530cea86421b651444b3aa19086d625112cea86421b50914818910c180a82488610a80e003e08a) h3Z)
 (h3U 0x754564605345671561731321322409876543120b4340a259d48d042bd1449876543210b1c50a25d58d08429892292112212301504940c40e003e089) (h3N h3Z
 (h3U 0x51250467236641643341212509867543201f2d80a48441850c0542248460608a20e003e02b) h3Z))
 (h3U 0x100ace468ae46cae2c424e68a2286840134ace682410f30254b2ba189043ca0912cae24680c564244b2b918a03b590330ace42680c56224c2b3990a03b588330cea86421135224c33aa190849048512eca68421134c244bb29a10849030508980a90450520980e003e148) (h3N (h3N h3Z
 (h3U 0x8cea0260a8aec42ec62644ca628130eca64821ca3014848a10a180a90488620910e003e02a) h3Z)
 (h3U 0x15814815cd0595519d84c490cd04826195cd08431fc229867534201d0ec0aa19d50c482fea429876534120c0c60aa1d94d080740981a965734120ac648a69d590c80710121c03412484485088a0a80e003e0e9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRRRR : E19B.Tree :=
 (h3N (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1409d859cd95094c9519d50c8504c026959cd084315e02a965743120c574126195d0c842e04248956734120b8108a6195d0c84323c2191114180a84460508940e003e0a9) h3Z)
 (h3U 0x30aba329a382a2b392b411b919098a044bb2900a1ca7c0912eca204692a70144bb2900a1cb4a1112eca68240d661444bb298a1032b84912eca62480b4a114c3b2a19084b24a130eca846212c1224c3b2a190831b46130eca84620c61124c3b2a19083f144530eca864211109844bb2a190845425124220b01510610a10e003e1a8) (h3N h3Z
 (h3U 0x3b29212ba3b2b129a189a08a9004d2bb18a016e8c0514cea82641dbe8444ab3a091871584530eca86421db941490882c0522228308508980e003e08a) h3Z))
 (h3U 0x2bb200b23b02a1b92b12a9b3899118a04c3b2a1900b64c0930eca86402d8f014c3b2a1900b62a0530cea86420b5d244c33aa189029948530cae86420d75144c32ba190834444930cae86240c351144bb2a190835930512aec68420d2c9444abb2190832124522220c30602a40a20e003e168) (h3N (h3N h3Z
 (h3U 0x183233aaa33229a193a9090a18804c33a9920870da0530cea86421bf11444b3aa190870625112cea86421c0c9149089108580a82488610a80e003e08a) h3Z)
 (h3U 0x18dd415181cd1cd0999c9108484c54261d9508c42eac21a876534120ab48a2a1d94c850293a229a76542130ba660a619d4d0842e7148a0922221301508940980e003e0a9) (h3N h3Z
 (h3U 0x630205476612645154234521308a76543210f3650700c828910c181290488610940e003e02b) h3Z)))
 (h3U 0x62547574367054361578686153311224089675341204a9812259d4d08412a60298765431204a941261d950c8412a502987654321030509261d950c480c142298765432104a3086619d50c84122244986754312048890a61d950c8408c224987654312023088a25d94d084122184897653412048860a259d4d08408c124896753412023048a44450602a40a40e003e1e7) (h3N (h3N (h3N h3Z
 (h3U 0x10d6189d59cc5945cd1084508c9402a595d080c70a604a965724031d3b41261d5848d032bc848965712340cb52066159c48d02754448956712340a8710625d94d084333144844c0548242450620980e003e0e9) h3Z)
 (h3U 0x760543054053617364316211322450a875632410a0140a2559d0c8427ec2189765432109fe62225d950c4827f18292112180a84444510980e003e089) (h3N h3Z
 (h3U 0xc2ca8acea48e6ce82686a446220130eca68403e2a40c4b3aa189078328552ace86421cac91602a0912218301510910c80e003e06a) h3Z))
 (h3U 0xa06c2e8ceeca864a2a86ce4a8446220130eca6842114b014c3b2a19083e7a0930eca68420d52814c3b2a11883ea84930cea86240d06114c33aa190834e84330cea86420ba11144bb29a1083e530912eca68240d4cc14c33aa190845128522228301520910940e003e148) (h3N (h3N h3Z
 (h3U 0x3182a0219391b2398b2a09099328543b2a118873244912eac46821c9c9250292111214301504940c40e003e04a) h3Z)
 (h3U 0x1d951598150dd8d1cd9c90848c454261d950c807216049876543201c8380a61d950c806ee5029876534210bf289261d950c482ed2229876543120c5850a61d94d0482d812292112210b01510940c20e003e0e9) (h3N h3Z
 (h3U 0x80a6ece4c62c8a6462a428180a824818a10a180a88448640a10e003e00c) h3Z))))
 (h3U 0x546254387647863735814366511231200896573014238d8222595cc4108e3604896573014238b4222595cc4108e2d049875642130352a422595cc8500a8a8889657312402a2a122559cc8500b624889567312402d89122595d084c0bf23098567321401ec8a26159cc49007b224897564213037264225d58c8500da1888975631240368612255d8c8500df148895763124037c51241450842c04910e003e227) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x1c5814d011d991495d9c84c914844c261d950c843586029867543120b4490a619d50c40ad1a4198756431209e488a61d590c40aa92218976534120d3660a255d8d048333922a0322222430608a40a40e003e0e9) h3Z)
 (h3U 0xe8ac06aec08a2e64c690e42c264482a130eca846032ce2244b3aa18904d088530eac846030fa1244bab2189049584552cea846213252254bb2a11883fd44934eca84621344c2453b2a18814db30334eac84620be892453ab2188142c24380684490604a20a80e003e148) (h3N h3Z
 (h3U 0x29b32232892a1bb108a11299880543b2a1908783a0312eac68025b5e10d4bb29a08175a48314eac86205b9490e0290914182288460608a40e003e08a) h3Z))
 (h3U 0xc082ae0a8cea870284c86e4c464622a130cea80264fa3044c33aa08193e8c0950eca80264f9e84543b2a08193e7a0930cea86240f9a144c33aa09903e684912eca82640add1444bb2a18902b744930eca84620d08c44c3b2a190834230912eca84620f90a444bb2a19083e428924220b01504940910e003e188) (h3N (h3N h3Z
 (h3U 0xcaea6c8ec42e8c4a8248a66420150ace84603ccd10c4bb29a10872630512cea86421c60a1602a0321228428520920920e003e06a) h3Z)
 (h3U 0x1cd15d18150e1d448cdd85488d850261d950c483066029876524310bdc612619d508c42f714492112212301510940910e003e069) (h3N h3Z
 (h3U 0x63605462745624352124151309876543210f51806814888a109182290490888c08e003e02b) h3Z)))
 (h3U 0x675294318574853325264357612413100a9756423014f980aa5d9508c4139d08a97564321038b412a5d5908c04e3d0298576413204df222615d908c40eec8298576423103bf2062595cc850109c44896573241042910a2595c84d010b44189675213404150a2259d48c500f642489675243103db08a259d44c900fec219876542310514512619d5048c13c94298657342105144a26195d08c4136124986574213049a48980a844908c0c80e003e267) (h3N (h3N (h3N h3Z
 (h3U 0x18151411cd9d1849d5d884c851448c261d950c8435c2489876543102c389066195d0c8430da289865742103d7688661d59084c3531829876543210d6052261d950c483071428965734201d7a4a26195d084c356122c0540644444860c11480e003e129) h3Z)
 (h3U 0x405637675561454723261212133400a875623410b2580a69d58d0806c8d028975634120a9308a6195cd0842c84219876534210a0690a25d950c842c614292112180a84460620920e003e0c9) (h3N h3Z
 (h3U 0x40105236561623231545321408a76543210f2260700d029090a1822824a0520980e003e02b) h3Z))
 (h3U 0x2b82b21301aa32a3a0ab893189209184c3b2a190842b60930cea8260515520cc32b99200c6744950eac862050cd10c53b2a1900c5c29112cea84261118a1453ab1a100b5125112cae64821048924532ba18903d524580a80c44860a20c80e003e128) (h3N (h3N h3Z
 (h3U 0xae06cc0a8e8aa4c4ca648242826130cea84261d8b014c33a9a08175e49112ace68421ba09450491114210b01520890a10e003e06a) h3Z)
 (h3U 0x476056574327176485623522411309876542310cf7422a1d9508c42e35019856743120cf30a2615d90c04ae4421a865740231a3688625d950c4833b188a976542130a3e606a19d5048c290141c0521228304520920910e003e109) h3Z))))
 (h3U 0x283a1cc093133bb1aa1b28c2922b8c0a190054bb2a18810d8c0952eca860243630154bb2a19080d0a1152eca860422e28254bb2a19008b8a0512ace462802a64244ab391a080a990512ace2486035a40c4b2b90a180ab89112cae462802b22244b2b91a080ac88512cae248602ea20cc3b2a099008b85130eca86240232124c3b2a190808c84530eca8642023610cc3ab211880de44930eac84260379114c33a9a1080e429112cea8462038ca244b3aa10980e328512eac6842034c9444bab211880b924912eac842602e491301510940c80e003e306) (h3N (h3N (h3N (h3N (h3N h3Z
 (h3U 0x10d19d81510ddd0989d8d4c848454261d590c8073a4219865734210d4a8a225d58d0807551888a75642130ce060a299d50c8431e142c0541248448602a10980e003e0a9) h3Z)
 (h3U 0x2b0c21b93283239a1c233bc118a10a84d32ba1900cb8c1134cae86403293014d32ba1900cd2a0934cae864033028144bab0a1184ce91130eac624812c2414c2bb0a1182d189112aec24860fb6224c2bb189202c588530eca68421139244c3b2a190833648512eca86421044a244bb2a18903d828508580a84460640940e003e1a8) (h3N h3Z
 (h3U 0xc82ca8cee4ca86cae4a42668420150eac82641dad12543b2a099077b30330ace86241be890e01a1120a18302510940a20e003e06a) h3Z))
 (h3U 0x26ec8a04cea86cee90c90a668a4242130eca86420e2b00cc33a9a10838649130cea84206df520cc32ba190838646130cae48206df510cc3b2a11882f732130eac48620bdcc44c3b29098229c30312cea68420d90a444b3aa1081b3028312cae86420d909844b2b92081b3024341241450850c09420e003e188) (h3N (h3N h3Z
 (h3U 0xe08cc6aca8ca6a882a426284640130eac86421c91184c3ab1a1086e345112cea68421c0ca44888a108580a82488610910e003e06a) h3Z)
 (h3U 0x1815c91c55194990d58dc4c4d084802a5d9508c42bf5029875632140b1708a61d590c842834218976534210a964a225d950c8427512292112180a82448610a80e003e0a9) (h3N h3Z
 (h3U 0x10d58985d59d5914c844910c0261d950c843d2e049867532410f36892814818910c180a90484620a20e003e04b) h3Z)))
 (h3U 0x36205487507640451873661535811232408a567023414398422959c48d0129e089a57613240465812295d848d013ed1089657321401e92422595c508c0bcc8889657124301eb2126195cc4900bc481895763214043f142255d8490c12244498567312404ad10661d950c840cd2909876543210362a2261d950c840f7a8498675423104808c2619d490c4138228987654321041e64211301484520920e003e227) (h3N (h3N (h3N h3Z
 (h3U 0x1d8d0598114d9dcca0c9d14848d054261d9490c074ec249876534210c8308aa1d9490c070a2248a76543201d9050625d950c40aaa921c0322228302520920c20e003e0a9) h3Z)
 (h3U 0x46715570653643761724232143150a867543210abd80aa19d50c806aed029865743120ab908a6195d0c842adc219876534210a6460a619d4d0842a594291114180a904888a0920e003e0c9) (h3N h3Z
 (h3U 0x382b239a9392a2bb09ab11208984c3b2a0118ee288350eac84063b8910d43b2a1081f7b28330eac82407dec90e02a0922218308508940c10e003e08a) h3Z))
 (h3U 0xc0860a8e4b086cca6ce262ec2a42468130eca864031eb014c3b2a1900c79a0930eca864031aa814c32b9a10846f45130eac864211a5114c3b2a19082d230530cea86420f18a44c33aa19082bf28930cea86420ab0a14c33aa19083bd25130cea86420edc924c33aa19083a724522220c30602a11280e003e188) (h3N (h3N h3Z
 (h3U 0xc6ea0a88e42c826a6c284642ac0150cea84207c0e81543b2a09186e3a0312cea84207d4490c888a109148241444610a40e003e06a) h3Z)
 (h3U 0x81d90e1559d4919d0990c504cc4802699d4850c333e089a67521430c7f44225d58508c2994889865721340a77206255d9048c329c509856731240c3d106619d48d04333228844c0548244304520920e003e0e9) h3Z)))
 (h3U 0x10d5e098991961c51c490de58d04d44802a1d58c850108604a8756231402cd442a1d58c8500d3508a97653204124741261d58904c0d448898756123402392126195c8c500b5c8198576421302ef142615d884d0079c4498567321402ed106259d4d084107a2489765432103fc542619d4d0840f414498675234102e04c2619d4c9040d6928986753421024849211301520920c10e003e207) (h3N (h3N (h3N (h3N h3Z
 (h3U 0x506283476536735617354112434200a965742130d1b822a595d084c34dd049865724130cff2222595cc85032dc8198567241309e11226159c850c2a5c448956732140a23106619d50c84342144844c0542242460640940e003e109) h3Z)
 (h3U 0x80c4ae0ca6e8c6308ea706e264a2824130eac68421379444c3b292081c8750330aec86421379284c33aa1081c8748330cae864211f5184c2b39a10847d45130cae86204e2910c4bab1a100cde31112eca4826121cc144abb21900cde2a112cea8426121ca144b2ba1900c7d26112ace684031f49444b2ba189038a24580a80c90891091820e003e1c8) (h3N h3Z
 (h3U 0x3b2102882a1ba1b92a2899a110b044bab21900f1ac0530eca68403c6a814c3ab2190871f44512eca68421c7ca14818910c180a88488640920e003e08a) h3Z))
 (h3U 0xe04a4b0c8a8e6ca2c8e6c24e8262640112eac860250b70244bab2188142dc0530eca680250b6824c3b29a08142da0530eca68421019224c3b29a09040648530eac68420f19124c3ab1a0903c644512eca86420f18a244bb2a18903c628512eac864210189244bab2189040624520624430602a20c80e003e188) (h3N (h3N h3Z
 (h3U 0x300a02ab99b312b138929a0990a0543b29920872644914eac68421bbc90e019050a1812884a0640a20e003e04a) h3Z)
 (h3U 0x194151c0594d89499cd59d04c88c50261d590c8070b2309876512430c0e61261d948c502ca1829867542130b40542619d4490c2ce9449875643120a2e4c261d58c8502fc122a1124220c24602a21210e003e0e9) (h3N h3Z
 (h3U 0xd8151d499c5d958d1488504c261d950c40bca9819867534102f3a50700d0490512218302520910940e003e04b) h3Z)))
 (h3U 0x6c0ea80c8eaea870ce8ea8ac4224426114eca20864a87044d33a8a011aa1c0952eac86420bfa80cc3b2a1810b0091130eca80246bfe40c4abb21180afe60550cea80624c01225433aa08192ff48514211290442610a40e003e108) (h3N (h3N (h3N h3Z
 (h3U 0xec0a86a0a8ec86ec2842284664a130eac86241b8e10c90890c0542242460608920e003e02a) h3Z)
 (h3U 0x5034764676543545635461232112008965743201b5980a2995d004ca87d088975641023a1d4122559d04c82d54248956741230b5308a61d950c842d598892110580a84450508980e003e0c9) (h3N h3Z
 (h3U 0x18818151d8d95589144cc48850261d950c483ced048a67534201f36513014908830a180a84490608980e003e04b) h3Z))
 (h3U 0x284339a133893231891a9a2b899228804d33aa10983e8c1152eca64280d570254bb299020c52a0912eac48260b7a444c3ab109a029390912cae24680b4640c4abb109a02b588912ace24680fb620c4b3aa11883eb45112cea86420d5d124c3b2a190845324908980a824a0640a40e003e168) (h3N (h3N h3Z
 (h3U 0x3a92b0229bb3a190a2098993128543b2a190876aa0530eac46821c5c914888a109180a904848a0c20e003e04a) h3Z)
 (h3U 0x654376140542675372611225331409876534120d1381225d94d0483306029875624310b8109261d58904c2814229875634120b5308661d94d084348a4492112180a88460610a10e003e0c9) h3Z)))))

set_option maxRecDepth 100000 in
private def h3TRRRR : E19B.Tree :=
  h3N h3TRRRRL (h3U 0x4a2ab1a413923c29b338a3a91aa0c18908044bb2a18090c2c0912eca8620430b014c3b2a18090c2a0930eca8620430a8144ab3a09900ae51112aec682401994244abb1a10806650512cae286402b92844bab2189006648912eac864201992144bb28a19005e46112cea826401791444bb2a189004744912eca8642011d114c2b3a09900ae31130aec68240198c24c2bb1a10806630530cae286402b8a84c3ab2189006628930eac86420198a14c3b28a19005e26130cea82640178944c3b2a189004724930eca8642011c91490891085808e003e306) h3TRRRRR

set_option maxRecDepth 100000 in
private def h3TRRR : E19B.Tree :=
  h3N h3TRRRL (h3U 0x3283a10394229a09c3b1c3b11c43b2098928452bb0920186cc0514aec248601b300d42bb0821906ba1150aec428061aa81542bb10a1806aa0330eca864201b6414c3b2a190086d90312ace820641418244ab3a118084060512ace8462010180cc33aa099006248530cea8260418920cc32b9920805844950eac8624014d11543ab2188105344314eca86420164a444b3aa109805528512cea84206154a0c53ab1a10804f25112cae64820138924532ba109804b24514cae8420612c90c44860a20c80e003e2c6) h3TRRRR

set_option maxRecDepth 100000 in
private def h3TRR : E19B.Tree :=
  h3N h3TRRL (h3U 0x201c9194d9465cd211cc9551cd188d61d84840269d58500c80e6049a7561430203980a69d5850c800e601a856712043059412a159c4900c16502a85671243005940625d9508c4017c44897654213005f10a25d950840c17c41897654321002109225d950c4800842289765431020210866159c410c814b08985672104302ac126159c8500c0ab02985672143002ac06a1d94d084015248a87654321002e912a1d950c4800ba42a87654310202e906a5d950c84012a28a976543210046892a5d950c48011a22a97654310204688629d950c8401b9848a7654312006e60a29d950c4081b9818a756432100424a229d590c840071248a7564312001c48a29d590c40807121910a40a80e003e3e5) h3TRRR

set_option maxRecDepth 100000 in
private def h3TR : E19B.Tree :=
  h3N h3TRL (h3U 0x1d900d4a08158d201d50e1c595095859d0448c22559c8410c17610895671204305d8222559c4090c17604895760324105b442255d8c090416d08895763204105b41261d950c84006490987653421001922261d94c9040064849876543210041206619d50c8400cc3098675342100330a2619d4c90400cc24986754321004f08661d590c84007a90987563421001ea2261d58c904007a84987562431005894261d5908c401624898756432100589122595d0c8400e23089657342100388a22595cc90400e22489657432100366422595cd08400d988896573241003661261d5890c4015950987564231005652261d590c84015944884c04910e003e3a5) h3TRR

set_option maxRecDepth 100000 in
private def h3T : E19B.Tree :=
  h3N h3TL (h3U 0x100a3286e492a6ec64ecb08ec3090eca67082420134eca2864001f084d3b2a0990007c1134eca8624001f024d3b2a1908007c0552eca2864001e8854bb2a0990007a1152eca8624001e8254bb2a1908007a0530eac86420012484c3ab1a10800491130eac64820012424c3ab190a000490530aec86420012284c2bb1a10800489130aec64820012224c2bb190a000488512aec2864000d4844abb2099000351112aec8624000d4244abb2190800350512eac2864000d2844bab2099000349112eac8624000d2244bab2190800348512eca286400251844bb2a099000945112eca862400251244bb2a190800944530aec2864000cc84c2bb2099000331130aec8624000cc24c2bb2190800330530eac2864000ca84c3ab2099000329130eac8624000ca24c3ab2190800328530eca28640024984c3b2a099000925130eca86240024924c3b2a1908009245085808e003e504) h3TR

set_option maxRecDepth 100000 in
private def h3pre : List E19Cert.Row :=
  [⟨[31],[],[(97,1,11649936536080),(98,1,11649936536065),(100,1,11649936535585),(104,1,11649936524065),(112,1,11649936278305),(161,1,11649684877840),(162,1,11649684877825),(164,1,11649684877345),(168,1,11649684865825),(176,1,11649684620065),(193,1,11649653420560),(194,1,11649653420545),(196,1,11649653420065),(200,1,11649653408545),(208,1,11649653162785),(289,1,11641631814160),(290,1,11641631814145),(292,1,11641631813665),(296,1,11641631802145),(304,1,11641631556385),(321,1,11641600356880),(322,1,11641600356865),(324,1,11641600356385),(328,1,11641600344865),(336,1,11641600099105),(385,1,11640845382160),(386,1,11640845382145),(388,1,11640845381665),(392,1,11640845370145),(400,1,11640845124385),(545,1,11448358285840),(546,1,11448358285825),(548,1,11448358285345),(552,1,11448358273825),(560,1,11448358028065),(577,1,11448326828560),(578,1,11448326828545),(580,1,11448326828065),(584,1,11448326816545),(592,1,11448326570785),(641,1,11447571853840),(642,1,11447571853825),(644,1,11447571853345),(648,1,11447571841825),(656,1,11447571596065),(769,1,11431465726480),(770,1,11431465726465),(772,1,11431465725985),(776,1,11431465714465),(784,1,11431465468705),(1057,1,7325189681680),(1058,1,7325189681665),(1060,1,7325189681185),(1064,1,7325189669665),(1072,1,7325189423905),(1089,1,7325158224400),(1090,1,7325158224385),(1092,1,7325158223905),(1096,1,7325158212385),(1104,1,7325157966625),(1153,1,7324403249680),(1154,1,7324403249665),(1156,1,7324403249185),(1160,1,7324403237665),(1168,1,7324402991905),(1281,1,7308297122320),(1282,1,7308297122305),(1284,1,7308297121825),(1288,1,7308297110305),(1296,1,7308296864545),(1537,1,6986174575120),(1538,1,6986174575105),(1540,1,6986174574625),(1544,1,6986174563105),(1552,1,6986174317345)]⟩,
   ⟨[31,97],[],[(385,2,11649936536080),(641,2,11585512026640),(769,2,11577458962960),(1153,2,9523927724560),(1281,2,9515874660880),(1537,2,9322601132560)]⟩,
   ⟨[31,97,385],[],[(672,1,9184676618500),(704,1,9184629432580),(800,1,9172597022980),(832,1,9172549837060),(1184,1,6092300165380),(1216,1,6092252979460),(1312,1,6080220569860),(1344,1,6080173383940),(1568,0,8149873734160),(1600,0,8149795090960),(1664,0,8153349763600),(1792,0,8133217104400)]⟩]

set_option maxRecDepth 100000 in
private def h3start : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3T : h3T.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
  have hh3TLLLLL : h3TLLLLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLLLR : h3TLLLLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLLL : h3TLLLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLLLL
    exact E19B.Tree.all_node_of hh3TLLLLL (by decide +kernel) hh3TLLLLR
  have hh3TLLLRL : h3TLLLRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLLRR : h3TLLLRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLLR : h3TLLLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLLLR
    exact E19B.Tree.all_node_of hh3TLLLRL (by decide +kernel) hh3TLLLRR
  have hh3TLLL : h3TLLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLLL
    exact E19B.Tree.all_node_of hh3TLLLL (by decide +kernel) hh3TLLLR
  have hh3TLLRLL : h3TLLRLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLRLR : h3TLLRLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLRL : h3TLLRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLLRL
    exact E19B.Tree.all_node_of hh3TLLRLL (by decide +kernel) hh3TLLRLR
  have hh3TLLRRL : h3TLLRRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLRRR : h3TLLRRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLLRR : h3TLLRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLLRR
    exact E19B.Tree.all_node_of hh3TLLRRL (by decide +kernel) hh3TLLRRR
  have hh3TLLR : h3TLLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLLR
    exact E19B.Tree.all_node_of hh3TLLRL (by decide +kernel) hh3TLLRR
  have hh3TLL : h3TLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLL
    exact E19B.Tree.all_node_of hh3TLLL (by decide +kernel) hh3TLLR
  have hh3TLRLLL : h3TLRLLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRLLR : h3TLRLLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRLL : h3TLRLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLRLL
    exact E19B.Tree.all_node_of hh3TLRLLL (by decide +kernel) hh3TLRLLR
  have hh3TLRLRL : h3TLRLRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRLRR : h3TLRLRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRLR : h3TLRLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLRLR
    exact E19B.Tree.all_node_of hh3TLRLRL (by decide +kernel) hh3TLRLRR
  have hh3TLRL : h3TLRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLRL
    exact E19B.Tree.all_node_of hh3TLRLL (by decide +kernel) hh3TLRLR
  have hh3TLRRLL : h3TLRRLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRRLR : h3TLRRLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRRL : h3TLRRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLRRL
    exact E19B.Tree.all_node_of hh3TLRRLL (by decide +kernel) hh3TLRRLR
  have hh3TLRRRL : h3TLRRRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRRRR : h3TLRRRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TLRRR : h3TLRRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLRRR
    exact E19B.Tree.all_node_of hh3TLRRRL (by decide +kernel) hh3TLRRRR
  have hh3TLRR : h3TLRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLRR
    exact E19B.Tree.all_node_of hh3TLRRL (by decide +kernel) hh3TLRRR
  have hh3TLR : h3TLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TLR
    exact E19B.Tree.all_node_of hh3TLRL (by decide +kernel) hh3TLRR
  have hh3TL : h3TL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TL
    exact E19B.Tree.all_node_of hh3TLL (by decide +kernel) hh3TLR
  have hh3TRLLLL : h3TRLLLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLLLR : h3TRLLLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLLL : h3TRLLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRLLL
    exact E19B.Tree.all_node_of hh3TRLLLL (by decide +kernel) hh3TRLLLR
  have hh3TRLLRL : h3TRLLRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLLRR : h3TRLLRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLLR : h3TRLLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRLLR
    exact E19B.Tree.all_node_of hh3TRLLRL (by decide +kernel) hh3TRLLRR
  have hh3TRLL : h3TRLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRLL
    exact E19B.Tree.all_node_of hh3TRLLL (by decide +kernel) hh3TRLLR
  have hh3TRLRLL : h3TRLRLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLRLR : h3TRLRLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLRL : h3TRLRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRLRL
    exact E19B.Tree.all_node_of hh3TRLRLL (by decide +kernel) hh3TRLRLR
  have hh3TRLRRL : h3TRLRRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLRRR : h3TRLRRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRLRR : h3TRLRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRLRR
    exact E19B.Tree.all_node_of hh3TRLRRL (by decide +kernel) hh3TRLRRR
  have hh3TRLR : h3TRLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRLR
    exact E19B.Tree.all_node_of hh3TRLRL (by decide +kernel) hh3TRLRR
  have hh3TRL : h3TRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRL
    exact E19B.Tree.all_node_of hh3TRLL (by decide +kernel) hh3TRLR
  have hh3TRRLLL : h3TRRLLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRLLR : h3TRRLLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRLL : h3TRRLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRRLL
    exact E19B.Tree.all_node_of hh3TRRLLL (by decide +kernel) hh3TRRLLR
  have hh3TRRLRL : h3TRRLRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRLRR : h3TRRLRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRLR : h3TRRLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRRLR
    exact E19B.Tree.all_node_of hh3TRRLRL (by decide +kernel) hh3TRRLRR
  have hh3TRRL : h3TRRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRRL
    exact E19B.Tree.all_node_of hh3TRRLL (by decide +kernel) hh3TRRLR
  have hh3TRRRLL : h3TRRRLL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRRLR : h3TRRRLR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRRL : h3TRRRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRRRL
    exact E19B.Tree.all_node_of hh3TRRRLL (by decide +kernel) hh3TRRRLR
  have hh3TRRRRL : h3TRRRRL.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRRRR : h3TRRRRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by decide +kernel
  have hh3TRRRR : h3TRRRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRRRR
    exact E19B.Tree.all_node_of hh3TRRRRL (by decide +kernel) hh3TRRRRR
  have hh3TRRR : h3TRRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRRR
    exact E19B.Tree.all_node_of hh3TRRRL (by decide +kernel) hh3TRRRR
  have hh3TRR : h3TRR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TRR
    exact E19B.Tree.all_node_of hh3TRRL (by decide +kernel) hh3TRRR
  have hh3TR : h3TR.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3TR
    exact E19B.Tree.all_node_of hh3TRL (by decide +kernel) hh3TRR
  have hh3T : h3T.all (E19C.rowD 11 5 3 2 1 h3T) = true := by
    unfold h3T
    exact E19B.Tree.all_node_of hh3TL (by decide +kernel) hh3TR
  exact hh3T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3pre : h3pre.all (E19C.preQ 11 3 3 [0,1,2] h3pre h3T) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3start : E19C.startP 11 5 h3pre h3start = true := by
  decide +kernel


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro L b hb hcard hle hsize hlin _hcov hs hex hf
  classical
  obtain ⟨x, hx, hx2⟩ := hex
  obtain ⟨l1, h1, l2, h2, ne12⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (L.filter fun a => x ∈ a ∧ a.card = 3).card)
  obtain ⟨g1, h3⟩ := Finset.card_pos.mp
    (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
  obtain ⟨hg1, dg1, cg1⟩ := Finset.mem_filter.mp h3
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have l1g1 : l1 ≠ g1 := fun h => by subst h; exact Finset.disjoint_left.mp dg1 xl1 hx
  have l2g1 : l2 ≠ g1 := fun h => by subst h; exact Finset.disjoint_left.mp dg1 xl2 hx
  have i1 : l1 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl1, hx⟩))
    (by rw [Finset.card_singleton]; exact hlin l1 hl1 b hb bl1.symm)).symm
  have i2 : l2 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl2, hx⟩))
    (by rw [Finset.card_singleton]; exact hlin l2 hl2 b hb bl2.symm)).symm
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 5 2 1 (L.filter fun A => 3 ≤ A.card) := by
    refine ⟨fun y ⟨A, hA, hc, hy⟩ => ?_, fun A hA hc => ?_⟩
    · obtain ⟨hAL, _⟩ := Finset.mem_filter.mp hA
      have hAb : A = b := by
        by_contra h
        have := hle A hAL h
        omega
      subst hAb
      refine le_trans (Finset.card_le_card ?_) (hs y hy)
      intro a ha
      obtain ⟨haF, hc3, hya⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haF).1, hya, hc3⟩
    · obtain ⟨hAL, _⟩ := Finset.mem_filter.mp hA
      have hAb : A = b := by
        by_contra h
        have := hle A hAL h
        omega
      subst hAb
      refine le_trans (Finset.card_le_card ?_) (le_of_eq hf)
      intro a ha
      obtain ⟨haF, hc3, hda⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haF).1, hda, hc3⟩
  refine E19C.solveW (by norm_num) (by norm_num) chk_h3pre chk_h3start chk_h3T L hsize hlin b hb
    hcard (by norm_num) rest hD [l1, l2, g1] rfl (by norm_num) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> assumption
  · simp [List.nodup_cons, bl1, bl2, bg1, ne12, l1g1, l2g1]
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show (l1 ∩ b).card = 1
      rw [i1, Finset.card_singleton]
    | 1, _ =>
      show l2 ∩ b = l1 ∩ b
      rw [i1, i2]
    | 2, _ =>
      show Disjoint g1 b
      exact dg1
