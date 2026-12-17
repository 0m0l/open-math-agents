import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1: a complete linear space on
11 points with one 5-point line `b`, all other lines of at most 3 points, and every point of `b` on at most two 3-point lines and one on exactly two, and no 3-point line missing `b`, has a proper
colouring of its intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of the parent reduction. New here (`E19C`): class-restricted catalogs. A class is cut out by
a part closed under subfamilies, checked on every candidate (`E19C.okD`), and a part closed under
adding lines, reached by witness lines added first in a fixed role order (`E19C.pre_chain`). Here:
at most two 3-point lines through a point of `b` and none missing `b`, checked on every candidate; two witness lines through one point of `b`. Each catalog row is checked by the kernel (`decide +kernel`); the covering hypothesis is not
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

private abbrev h2N := E19B.Tree.node

private abbrev h2Z := E19B.Tree.leaf

private abbrev h2U := E19B.unpack 11 11

set_option maxRecDepth 100000 in
private def h2TLLLLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2319a2b0292b8a3b1abb18a1108543ab190a04df30334cae426093c490c353a891824f118330eca642813d030e01a09242243085088c0a10a203e08a) h2Z)
 (h2U 0x30ba02a33aa02131a3acc2b11a9118884c3b2a18903abc052f0ca48620b36124bc329a09032d8454f0ca68042b8d1153c329a009274442f52ca86420e10923453aa1081baa183314ca48602e24523c532a1081b051434f2ca862409bc3153c32a188129f0c340644450610a412218203e168) h2Z)
 (h2U 0x3029829302a2a31bb39a43992091890844b3aa188127aa0312cae480629e61144bab1a00927884350eca8642099512543b2a189026b444f4d0a846029d0a254bab1a0092491430eb4c468029443244ad311820a580c582242450620904c112803e128) (h2N (h2N h2Z
 (h2U 0x184199414d951d0d4d0908c484302508903141882884846109106103e00b) h2Z)
 (h2U 0x18d5c4c815c150dc59950509094c4261d94d08064ae017a68542310810509e9a5490c06031418a6573124080e489e561884d0247862a1111218310504920c20a103e0a9) h2Z))
 (h2U 0x1d8105580d4815cc4dd61951d8908d048425961c8d040dee02965872340137b805aa15d08c40bf5026a857423012fd405a29d490c40bf48268a75243012fd20655ea108c40bf242957a8423012fc9065d62890c40bf2229758a243012fc88629e550c840de9428a7954320137a505e55a8d0840bf1227956a342012fc485d66990c840bf0c2759a6432012fc3061e964d0840de8a287a593420137a28624430610a40c206403e247) (h2N (h2N (h2N h2Z
 (h2U 0x338282b23a1a3b2c11a1a89098904b43aa0901ce58434cf0a2840739510e02a2121224308520910910c103e04a) h2Z)
 (h2U 0x752763586637505436723411242109786541320883809a25d504c0a2044186a751430287e305a295d04c82030a2a0922218284490884c814203e089) h2Z)
 (h2U 0x3422b3ac0132a8239a399ab20992108843b4aa1810b5288512aec86042ce611543ab1a08134d44314d2a68402d44a24534aa188135028314aec68402d1c924d2bb1908233f2434f2ca64802d3c6253cb299020b4e1854f2ac84602ba85253cab21018b4314581284481604940c806803e168) (h2N h2Z
 (h2U 0x756336074504726543572421315210987654321095660a61d950c80605181a8675234018465066195d08c062e121a6875243018b83065a15cc9006118a1c0341244430620a112406203e0c9) h2Z)))
 (h2U 0x23b2b02a2c1ba3031943a39a8acc091891084bc32a18900e191130eca8604236640cc3ab219080d885130eac8642029210d3b42a09900e148950cea8064236520d42bb211880d844950aec8462029110d4bb2989200da30534eca80246324c0c4b3a990a00da28514cea82046324a0c53b2a10980ba24530eca864022dc90d343a9a1080c81912cf0a64820320624c3b2a10980c31852d0ea8640230860d3c32a18900921512f0ca826402b0524c3b29892008c14530eca8604222c50d3b42a18900ac0d12ed0a82640248325433a990a008c0c550cea8064222c30e02a091418429003e346) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3b0329b9a82a1c32b1209a90920833c2c8811a4fa84352eca4286143180e10a1121221248444640920c103e04a) h2Z)
 (h2U 0x581d0d59c901d59a1d50d50c848c41e2558508c1f6c8289675124037d85062595c4900df592189675243017d03062595c90c05f18a1c0344222428608a40c406203e0a9) h2Z)
 (h2U 0x82eec640cea860e2ceaca866a42842130eca86204c0f00cbb4291820a7c8854f0ca64820a08c24d4329180a2523032ed0a48620be8a253b4291820ad228550cae86240bfc915343aa11882f318944244424610a092806103e108) (h2N h2Z
 (h2U 0x1d558e18148150cd1d9c950c8449041e619508c42554827986531204822605e5a14c841254941796582431094428a1d964c48124b8a169587243109121899d6250480e03061c0341228428604a20980c403e0e9) h2Z))
 (h2U 0x7516365706245746750543987314321210976854123040710a59e1504c80e8c2496785412303bd08a9a1d50c408ee228a7965304124046125e9950480d0098178695342014005221da950804cff941a86754320135a4a2a19d508c04a2924a8765421032864865e19500c48950a4a78654023138c28a9e1950084ca50a1a7685430122381a25da15080c4b2862976854201329a18700d10910c09220d003e227) (h2N (h2N (h2N h2Z
 (h2U 0x1b1312b812aa32433aa1908a1884bb429a090525482f12ca42681494c0e10a0521224421608a20a80c203e04a) h2Z)
 (h2U 0x154d818d54188dd9211c90c84904425e195084c23d602a8765123408cc88a259d490c063694186975324018ec305a1e550c841f9062a0922228421610a412218203e0a9) h2Z)
 (h2U 0xaf04c08a6ace08cea690650c68224420f2d0a48260e52214c33a9a010b9384550d2a86402db1225433aa1900b68448f50ca68024df8c0c53b29a08134c242f34ca84602ad06244d32a1018ac6184f52ca84206aec60bd4329920825b148f50ca64280950513d432a1081ab014380682490604a20a806803e188) (h2N h2Z
 (h2U 0xe60ac82e04aa2c4e6c2a844686212ed0a6284133a20e02a0924214310510910a10a103e02a) h2Z))))
 (h2U 0x202b302a0211c3aab418bb9b40c2299891084ac33992080a19092b0ce8062427640cabb4201890a484350aec6842028584542bb2180909d6034eb0c8602429120cc3b2a190807c3114f0ac846201f0c24c3b2a109807530530eca864201d0c0cc33aa11880822894ed0a84260138a14bac32118804d28350cae864202589453b2c2091808a2452ead08642022490cb43aa11880961892cf0a842602286152bc3211880891834d0ae86420208544b3ac2091804e1454aed08642013450cb2c3a10980990c52cb0e8642026030e02a211214822403e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xccaec280a88ac6e6a8a6462442114cea642813fca0e02a1121228310490890c10a103e02a) h2Z)
 (h2U 0x140c59419091d8591dd5904c894c429da148d041e0242a75863140277e906a159cc8501dca2289576314027805061da549040ddb8c1c1144222421608a40c106803e0a9) h2Z)
 (h2U 0x2b03a8ab239c323982a14138a09191884b42b9a1082ae8492cf0a64280b41214c3b29a0812c830330cea86240b2ca14c33aa18812bd28330cae46820934924c2b39209823f24512ace4820688090c2cb3990822961432cb0e862408a0314b2c3a1081a620c3806844828a0c41140c403e168) (h2N (h2N h2Z
 (h2U 0x4dd0181594d1d15950848cc84300d0290912184282448604980d003e00b) h2Z)
 (h2U 0x141cc05d1580d955cc5d90588d08842a1d5904c820e60189765431208d9406a615d04c81e92219a875342109445065e9944c901e40c179a561243080a28661d950c841fa86190512218310508908c412403e0e9) h2Z))
 (h2U 0x1810815011a0955185ca19cde0c44d4c84261d950c840f5e0298765432013d780661d9508c40f4c4298765423013d31069e15890c40f4a22a7856243013d28865e194d0840cf182978653420133c60661d9508c40c09429876542301302506a1d58c90408f122a87563240123c4865e1948d0408f0c2978652340123c3069e15890c40c08a2a78562430130228661d950c840d2062987654320134818682488860c414224803e247) (h2N (h2N (h2N h2Z
 (h2U 0x302982a32399aa13a8a1abb091084c3b2909a04dc6032f0ca402693dd20bcc2b0118a4f7242b2cf04860335830e04a05206244305048a0c215003e08a) h2Z)
 (h2U 0x56126560530615547843432143210a8765421038cb805a61d50840dff421a87951243076c88aa61d50840df12218a7653412082448a5e99450c82320a2a2122221308508940c086403e0c9) h2Z)
 (h2U 0x2a83082a31342b9b43a438a2189118844b3a9a10837788950cea64280b05215433aa1009b5b48330eac84260d95113cc329180a37a30314eac48602dd89244bb2a189036218512eca86204db860c4bab218902be14530aec46802d08324c33a918a02630c582281490842c414214803e168) (h2N h2Z
 (h2U 0x873460540273536574816634252110976852410398e906615d88d0065ea21798652413091060a2595cd0842341227698531240932309a1e544900e618c1879564123088e289e61588500e550a1975863124086e189e165848c11e8061c0540644450848c214814403e149) h2Z)))
 (h2U 0x181500d5c41d914d4985cd1a1d144c8904259e14d0840b1e01987563241021f0925e1590c8047642196785430122c4906559e0904c0af222a6587342102b2885a29d5084c08d98279865430211d4605a5e150c048b094159678241302a6489a95e0d04089b92167a85423102b4311da6150c048ab8c178a56324102a6291965e0c8500aa8a265a784301227028688488884c114806803e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc60c2eae2c0c8a8a86a8244664210ed2a6048345520cabb40982151344312cae8026538090e04a11206183025205106406203e06a) h2Z)
 (h2U 0x141d94dd959d0c21d8950904c50842699d45080e0db019865714302838886299d448d020894298675123407f630a6195c48d01f90a279658142037f82861d5a448d020b062c0542220c24510940c213003e0e9) h2Z)
 (h2U 0xac02cae08508a4ec70cb0c8e862464212d0ea68420ca5424b2bc1209832744512cea84620a98a23cb42a10982de284f2d0a862048c4a0c4bab21018ae524512eac84026c3490cb3c2a1900b201890cf2a84026c0060c3cab21009a341430ed2a84260a683143b4aa1009a6d0c380641448848c212819003e188) (h2N h2Z
 (h2U 0x19208981d5014dd51c9d8d450c8c4425619d048c25ea82976583214094a88a1e5950c8065518187695342017da5065d9610c40a4f921759863124088e30a55e184d00a2c8c1756893214081a18a55a1c4d00a14861c0340a44450848c11240b003e129) h2Z))
 (h2U 0x81941cd981510d609d619cda1090c48442615d8d0840ebc4298576342013af1062559cc9040ebc2289567324013af086a1d590c840eba82a8756432013aea06a595c8d040eba22a9657234013ae88629d9508c40eb9828a765423013ae606699d490c40eb9429a675243013ae50661d950c840d60c2987654320135830625d5908c40d60a28975642301358286a55d890c40d6062a95762430135818702508920c412412403e247) (h2N (h2N (h2N h2Z
 (h2U 0x1411919521c9c55850d48cc84300d0490512181288448604980d003e00b) h2Z)
 (h2U 0xc1409858c55d5d0e1d191484c8502699d450c824014289675132048ea506259d4c900610921987653421090c30a59e14c90063a0c197865241039062865da148500de0061c03412484486209111118803e0e9) h2Z)
 (h2U 0x102e6ca0c86ec06a88ea4f024846a42212d0ea84206e5940d2b4392081b8644312cea84260b84a144b2b990a02aa24512cae84206aa090c33ca91a00b84188ed30a64280da8614bc3291a082341492f0ca482609ac514bc329a0812951430eb2c64802da03243b4a990a02a00c580a44441860c112419003e188) (h2N h2Z
 (h2U 0x2828312aa31aba3390a191920884d3ab190a04e230334cea84063360a0c352b92180cd814350eac4268138030e01a09242243085048c0910c403e08a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLLLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xe808cec8aaec0c8a86a26424462112cea462093f180c3d3292081cfd502b50ec6208538090e08a0924220a50448620a10a203e06a) h2Z)
 (h2U 0xc2e6c8c0a808e6a46d10eb22a648422130eca86420e96124bb429a0813b448350eca86204ca510bcc32a18903b430514cea68240ca4914c3b2992083a8188ed12a46280eb06133cc2990823ac1830f2ca64802ad45243cb2a10982c71450f2ca84206d4050bc34a91a082b50c8f0d2a48260d40313c34a92081ac70c380a80c888a0c114814803e1c8) h2Z)
 (h2U 0xaac4e2a0ec6440e2cec8a86286486212ceb068420abb00cbb42a18902ac4852ed0a86402aa920cbb2c1a100aa8442f12ac48620900c13c4ab12180a1b302f0b2c68420a60a13c2cb1a100a92282f0cb264802a1490bac4b2118829c184eb12c846029b060bac34a1900aa114342242450844c414406403e188) (h2N (h2N h2Z
 (h2U 0x5d415949dd218d8d150c8484302501911141882824906109106103e00b) h2Z)
 (h2U 0x630542046357684765673541231210a865712430936889ea1948d042021828a756324018d4606299d4c9006491416897513204896305a255c4c902278a2a0922221421610a112813003e0c9) h2Z))
 (h2U 0x1d18a059d2148106081d950da1ccd44c841aa1d508c40c7d026a8754230131f4055e9a08d04082c8257a682340120b2059e16908c40df4226785a4230137d0866961d08c40df3029a5874230137cc0661a9c8d04082a42986a72340120a90655e2908c40c7a229578a4230131e88625a950c84082942896a54320120a5061ea54d0840ec8c287a95342013b2305d69a50c840828a275a694320120a287044505206109406403e247) (h2N (h2N (h2N h2Z
 (h2U 0x30b903b032ab1bb2a2a1218990843d32a19084f890334eac846213e180e02a11111422283045405806103e04a) h2Z)
 (h2U 0x181141499418950dd9119cc4904c8425da150c40a2b441a89652134085ca0aa595c48d022aa229a87541203894505e5a948c501fa862c1140a18310488610640a103e0a9) h2Z)
 (h2U 0xe8caac8ec08e40a86ae4ce68264462210d2ea86402a2e40c33caa1900b6888352cae68402a2d80d3b2c9a100b68442f52ca46820d00c13d4b29a1082f630350cb286420a28913cab411a08289242ed12a68420a286152cc3192082891834cb2e86420d9c314ab5391a00b660c380a84424520910a80a803e188) (h2N h2Z
 (h2U 0x140d509d0dd99ce0a1d450c859484269d9508c063c1419a7564321098c48a69d5908c063a92197a65243018f03065e958d0842630a297a56243018ea2869e1590c805e0861c0344244442610a411218403e0e9) h2Z)))
 (h2U 0x357606547670513475128453876421213098657432102650a21e594c410896a828796530124256a061da54c500896a448769530214256905a61d4c8104849826978532401212511e5a14c50807b12479865312401ec4895e6190c0848c8a865a78410322422895a9e0c4090888a157896432012321a195ea104c0890864567a83120422218680c84884c21180d003e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xce2ec40ca0ac4a88c6a82486642134eca2860544580cabb4081a1510442d30ae8406337890e08a0920618290488608a406203e06a) h2Z)
 (h2U 0x60740540263567671347552313241069785413027fd1069e5610c481ff2227a658413207fc48a5aa150c409ff0c1568a7432107c218a255e90c805f0861a2120a12301520920a20a803e0c9) h2Z)
 (h2U 0xa0ca6ca86e84eca06aef0688642422112cea68402c568253c329209827a5054f0ca48206b0540cb2c39188230244312cea84260c4ca144bab11a0830f24912eac86204c4490bb4c2990a03071852f0ac46820bbc5243cab2188129114384244441844c212219003e148) (h2N h2Z
 (h2U 0x624703574630365468567513142210697853412095b08a9e6150c40a56a21698a51420396c505ea59504c0a51121789a54123096c30a2699450c82510a2a2120624302510940c206403e0c9) h2Z))
 (h2U 0x1c5955d1818c9d8dd50150d65208d08484259e14d084107c4197685423103eb0925da150c804e7421a96754310241cc06a19d50c408afa21a97653241041661269d950c481089829a8654320140260669d948d04097924897652314032e48a25d950c08497121867a54312041630a19e950c805010c187a65342103222921e9948c500c90a2a7865342103142861da55084c0ae862a67853412024a18701508920a212215003e247) (h2N (h2N (h2N h2Z
 (h2U 0x149d941d9195c4d85090d4c843025109050a180a48460610a10c103e00b) h2Z)
 (h2U 0x205581194c191c9d19d8550c9484c426159d0c40a1f421986753214090050a6195cc508231122a8675314028fa306a1d94d08062e8a197586124307ca18aa15d908c05e0061c09442414486029411418403e0e9) h2Z)
 (h2U 0x2302a22c1b023a99933c3b1192890884c33a99200b9ca094f0ca46028d6d40cb2bc120983634452caf048026c0d10c4b3aa109835828512cae46820c909244b2ba109827c24512eac86204d5890c3cab192083461490f2ac84206a1050c3b4a918a02850c584241441850c212219003e168) (h2N h2Z
 (h2U 0xca0a08e284ce6af0ec8426c64a2130eca4208733a20cd3b2a0811cd428314eac8206536490e10a0920a14302502920c806403e06a) h2Z))))
 (h2U 0x302a041b22a00ab3abb1a1ba93c9430991083cb429a1080ca89130cea8602431620bc4b2a19080b98510f2ca864022ae10d3c32a18108c95032d0ea84260321214c3b2a08190bf4832f0ac6248024911543ab21009860442f30ca6482031cc23cc32a19008c6302f50ca64820304a244b3a990a00c328514cea820462f8a0bd42b2118806624914eac8426023091453ab21881059242f12ca864202085443cab209900831490f2ac8042613450b3c4a9a0900800d0cf12a846201b83233c4aa109804b0c4cf12a8402612830e04a21209840d003e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x38302b1aba2ba123b2a09989108543b2a109850950314eca648213d460e04a1124221310490888c212103e04a) h2Z)
 (h2U 0x185808dd58c150d9461d0950c850841e2558850c1e842297865243107a8889e5a150840de89418975634201772485da6148c411e98c1697854321079018a5da150c805e2061c0341244450620920c10a403e0e9) h2Z)
 (h2U 0xc0a80a6086a26a4eae8cd0e4462284c150cea84620ba300cc3b2920982e790530eca86420b8640d42bb192082e5442f4d0a84620ad4a0cd33aa190825d24312f4a26840b64613d44a91a082b31830f2ac82460a2851543b2a11882581432eb4c862409303154b3aa11882190c342222430604a212818403e188) (h2N h2Z
 (h2U 0x15620371534687746675365241210978654312078260aa1d590c409e0981a8675431028c25066195cd048230922a6875341028c23065a15d0c482308a2c0942248442620a211086403e0c9) h2Z))
 (h2U 0x141a150d5cc99021c88da1d18d490c444225d95080c4ceb0289765420133acc061e59508c04cea8487965421033aca065d960c90048c2249675832041230889e5a14c8104cc94279685321043a4505e5960d0408f9128697583204134c489da614c9004cc8c476985320143a4305da560d0048f90a8679583240134c291d5a60c904087064765983214021c18b085049050852419003e207) (h2N (h2N (h2N h2Z
 (h2U 0x20182b3ab223b19bb28992109084c3b2918a051f30314cea264093d4a0cb52b989024f514330eca6428140430e01a09242243085088c0910c203e08a) h2Z)
 (h2U 0x1814c195015895114ddd889044cc8421e594c49023548289657123408b508a9da148500e34a416a8751340289a506616984c901f8862c0942228302460610640a103e0a9) h2Z)
 (h2U 0x402bb1ba82a22b9b32b9c3a0a19091083cc329209836d9052f0ca84620c1640cbb42a118838988352eca64820e2980d4bb29a09035744552eca684209ed10cd3b291a08324243530ea86402b1860cc3ab1892034014530eac84602bc050c533a921882fd0c382288424508940c414203e168) (h2N h2Z
 (h2U 0x15747384623705348495636422511097865432017b3086a1d950c841eca228a7654231097448a69d9490c065d12187a652431097428a5e99508c065d0a1c0942248442620a212098403e0c9) h2Z)))
 (h2U 0x546548366304750284576436871322110967853240131d81261d590c840c2428967854203131a90a5da150804cc6241978564203129888a61d590804cc5a217a865403212fe611a9e14c8050c51418a756421032f2485da6150c084c50c86798530142312309e2594d0480bc8a8579863124031028a814818a0c214806403e1a7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xccac6e40a88acf04a4a62826241512ca4026945cc0cc3b292180cf52430f2ca0426936050e10a0922211308508904a80c203e06a) h2Z)
 (h2U 0x5716053264041654873643212531096875421037f9086a1e550840e1a241a87651423086688aa61950480e192219a785241307f648a5e99450c82150a2c2122221308508604a806403e0c9) h2Z)
 (h2U 0x30ab1c302a01ba124193ac38a1a9108844bb291a00b3288950cea64082b39215433a9908223748330cae64082ccd114c3ab1908230444314cae64280ca49144bb291a00b201890f2ca84206c2060c4bab11a00ada1490f2ac842068bc50cc2bb1920829a0c912aec64280c60314c33a918822920c382280c82860c114814803e1a8) (h2N h2Z
 (h2U 0x1c418dd8dd55d8150de05150c848841e6194c50824cc419786542310984a0661d94c50820222189765342108de50625d9508c4254121789654132079628661d950c841e5061c0942248422620920c20c203e0e9) h2Z))
 (h2U 0xcae8c280cea6e042c4c8a682a6446212cb0e864208e3024bb42a18812364832ecb0862408d9113cc329920821c308f30ca86240880c13cc2b21881220302f0b2c862048a4a0bc2b4a1890229244eb12c682048a460bac349a09022914544244442842c214806403e148) (h2N (h2N (h2N h2Z
 (h2U 0x9415d99480d190514d0c488428248888508588282482890a40b003e00b) h2Z)
 (h2U 0x560350544576335767644321122109a7651243084ac0aa5d585080e12b01a86751420391a9062995c490c24692289675132049143066195c48d02450a2c09422214215108c0c215003e0c9) h2Z)
 (h2U 0xa8cc06a6ceaa90c490f0e46426824212f0ca48260dfa214bc2b1209837e84550eca48620df922543ab1218837e448f52ca84062b24a1453b29900a2b7282f52ac84062b2491453ab1900a2b7243134ca84602b24624bd32990822b7183134ac84602b24524bd2b190822b714380682490620a08c406803e188) (h2N h2Z
 (h2U 0xea8ac0a60a8ac826ecc86424642130cea064833ae20d4bab02190cea2434b0ce2068539030e08a2120a12302502910a40b003e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLLL : E19B.Tree :=
  h2N h2TLLLLL (h2U 0x1815011e095609d90c0d9e051d4ca145a4c48421da55048c02044287695412030811065d961084c01cc229765842103073086619d5084c01fb02986754210307ec065e194d08401f288a68754213006aa0a9a1d50840c1aa8198756342100768a295e19084c00fa22a57864210303e8861e594c90401b984798654213005e609e61950840c17981876954231007a511e1a55048c01a1427869541203068506615d908c4014124895674123004e48a2559d0480c13921768953421007a321da25508c40190c47689542130060309da2550840c180c185967342100502a21659cc90401e0a4859674213004428a1659d0840c110a186597342100661a215a5d08c400e864865974213003818a1965d0840c0e061c094224825003e425) h2TLLLLR

set_option maxRecDepth 100000 in
private def h2TLLLRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2a832031a933229b910a198920844ab39a0904fa84352eca246813b980e02a1124222288448540910c103e04a) h2Z)
 (h2U 0xa08ca06ecc2e8ab084ec5302846462130eca86402e46124bb42990a03b048550cea64820e39124c33a9a0902d0444f30ca48206eacc0c4bb292018a7724512eca480269f490cbc329a0813aa1830f2ca46820e2c5243cb2a1081acb14330cea68240a88314c33a9a0812730c380688482890c214814403e188) h2Z)
 (h2U 0xe420ca88ac6e602ecce4a866a82442130cae64280a62814c32ba1908297a030ead286420a5a10d2b43a11882704834caf286420a5510cc3b29a108288304f50ac68402a08c0cd33aa1180a182832d4ea84602a5060cb52b91a00a9314384242448608a209806203e148) (h2N (h2N h2Z
 (h2U 0xd4181195499d8d450908c4c42884818850a180a844908c0c114403e00b) h2Z)
 (h2U 0x595cdd90c150d15a1d0514c84884219e5490c424cc42a7865421038f2a069e194d084246a2297865142038b08861e594d0806490a1978654231089e18a5e194d040a4b861c0940644430620920c10c403e0e9) h2Z))
 (h2U 0x1cd4d1d598150c0dd15609a19c89048442619d4c9004e7e04897653421039f4229da54c8500c124296875314022b689259d61040c89fa229685732014316885ea594c4810c118169785341202b64a1a561cc0904c5922695784012327e485d661904c08e20a475968421032082855e2590c480e2068576984123020818a41441860c414414403e1c7) (h2N (h2N (h2N h2Z
 (h2U 0x8282b0993a32943b2129990a083c3529a10851828334eca4026939890cbd329009a4fb1434cf2a2406934030e01a1124221310488888c20c803e08a) h2Z)
 (h2U 0x64576572054506273476331214321096758341028970869a6150c48224242a685943120802889ea61504c81fb94287a95142038283065e96050c0a250a1c2120a243015106109806403e0c9) h2Z)
 (h2U 0xae0ac0ac488eac6cae50862864264212ad0e48620d7a10cc3b2891a035a60530eca46802c5180cbc32891a035d5052f0ca46802d6d40cbb4291a00b5028312cae86420ce89144b2ba1900a612432cf0a46802d4c60cb42ba11883491452b0ce6480299450c2b4ba1900a410c3842844848849111419003e188) (h2N h2Z
 (h2U 0x1995951c09d0d05da1cd5094cc4842a1d588c50234222a87652140398c606a59d50840e40141a6785214308e230a9a1d48500e328c1a8765341208a628a9e158c9006548a1986754132078e18a9d618c900618061c0340a42450608a412412803e129) h2Z)))
 (h2U 0x47536746250567365240541687121323097856432101ed805e61590c8407bd01675a8341201eb1095a29cd08407a44197a56342101eea0655e28d08407aa249867a341201e8885e6958d08407b1815968a432101ea492255e90c4807a121769a8431201ea3099669d0c8407a0c15689a432101e6191e1aa50c48079862875a9432101e418642430604940a40a803e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x301a9b2382a2a38b9a229b1091084b3ac20091d0d442f2d0a460293aca0b4c2b881a14e52430f2ac2864135830e02a1120622430620920c10a403e08a) h2Z)
 (h2U 0x1d4c195119c99419d514c9044cc841ea1948500dfcd018a795341207c6509ea61448c11f214169a85142307ec309e9a14d0481f8862c05212243044a0620980a103e0a9) h2Z)
 (h2U 0x302982a2a1b3813a333a99ba8921188852b3c11a00aa94494aed0462089ed10cc53299200a8930930d4a48206c2ca0c2bcb120982b0184eb0d246802980524b52c19020af21452cb5064280b0c313ab44990822250c320622428604a412413003e128) (h2N h2Z
 (h2U 0x716045537605434376671342512210978654123096520a5e1949040e582819768521304950906299d4904c257142796582430192e285a561c48c1256061c2140622428608888c40d003e0c9) h2Z))
 (h2U 0xdd580595c1919214d4a11e58e09084c84261d94c904106c44896753420140f10661d94c9040de424987654321033f086a19d4c850104242a8765431203fc906a1d95084c0eba22a8765431202a288629d94d0805061819a7562341039849229d94d08049612189a6523140416309ea594d0049008c17a8652413036c28a1e9590c408b30a1a967524310362192259d50c4808d8628a6753402122618704502920c414214803e247) (h2N (h2N (h2N h2Z
 (h2U 0xc0ca64aec8cae6f02a86244862130cea86403464a0cc3ab0819250a2432d0ea8640345860c3cab10821d031432f0ca8426139430e01a0922228422610a412218203e0aa) h2Z)
 (h2U 0x1580d515a11d4a19ce1d90c84844c261d590c48206c22a7685314208fa90a59e14c84123e24179685214038e650625d584c811f7121786952341080218a59e14c500a1f861c0942240c506208a0c10c403e0e9) h2Z)
 (h2U 0xea6caec08a06a8ca6e50e484826422150cea84620e6700cc3b2918a037590530eca68420c4240d42bb11a08325442f4d2a86402e50a0cd33aa190834624314f2a28640df4613d44a91a00b4f1832f0ca82640c7c51543b2a11882ec142f4d2a82640d103154b3aa11882460c342222430604a412418403e188) (h2N h2Z
 (h2U 0xb2281a33922b8ba9ab218991084c3b29a0904d330330cea68025350a0d343aa18814d418350eac4268135c30e01a0924224308504940910a403e08a) h2Z))))
 (h2U 0x1008a06aec8e8ca6c0a8642b08f04ec426240f30ca860242d640cbb429a1080b98912ed0a862042e220c4abb208118b760330aec648201f12253b42a090186348330ace846201e91253b2c21881060442f30ca624802ccc13d432a0091898302f4ad086420254943d2b42091807d24514ace8246019490b3c4aa118807b188cf12a84260188613b4c2a18090611830d2ae648201e052434ab990a005f1450d2ae8602415850b42cb9a1080900d0ceb308462019032342cba10980760c4d0b2e8420615430e02a090c14415003e2e6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2b2822b32a2ba1c39a0991909084bc329a1085058832f0ac80247388c0e02a1121218310510884a20c203e04a) h2Z)
 (h2U 0x6051746805426718465732431532107a8653120479f405da5609040de74218a7953241076c509ea254c9005db94168a7514230786309a695c508c1e40a2c05222283085026109806403e0c9) h2Z)
 (h2U 0x4a2c06a0a8a68cee2870a8c86c244212f0ca84620b32414bc32a11882ba90330eca8642098a10d4b3aa11882df60352cae684209e110cd33a91a082de282ed50a68420b646144bb29a1082b818330eca8462087850d4b4291a00ad20c382288444508940c412203e148) (h2N (h2N h2Z
 (h2U 0x8c5558119660d1d855108cc8430250292112180a824a0620a20c103e00b) h2Z)
 (h2U 0x650574586302465537746421313210a75682431094a88a9e15850c0a06181a7586143029345069d5a08d005eb121a5786243108a230a961d8c8411e58c1a5768342108d828a95da04c812120a1c0340a48428610a112806403e109) h2Z))
 (h2U 0x863705602647565372835424372143110967852413034f10a5da14d0084a0c41967582413034f08a5d960d0084a0c21a76852431034e91299e14d0804a0a41a76582431034e89299d60d0804a0a217a965432103de606a59d48c500d19429a765431021fa506a595c8c500d19229a756431021fa4861a5d48d040d18c487a65430121fa3061a55c8d040d18a487a56430121fa28704504920c414106803e227) (h2N (h2N (h2N h2Z
 (h2U 0x38b3832a2a302a1b98a99209910854bb29a010d1f30330eca608253f4a0d34ab9a08150c14330eca482613e030e01a2121214304504940910c803e08a) h2Z)
 (h2U 0x65054506231678564776214233214098657314028cc88629d94850c22898269875324017ba3059e164c90422f8a26795823104806285a55e0c90062a861a0324222428620a212112403e0c9) h2Z)
 (h2U 0xa0ac8a86ec06c4ecea70e84648224212caf0846029fa10cc3b28a11838260530cea48602c1180cac3b0a1183804454d0ea48602c0d10cbc328a19037c3052f0ca486029ccc0cbb4291a00a722832cf0a46802b2460cb42ba09903481452d0ae8460299850cab43a1900a700c384284484884a212213003e188) (h2N h2Z
 (h2U 0x10414c1499d0d461d20c98d949084425e15850c81ecc21a8765143207b2906a1d9450c825d14198756134209744869e1944d0825d0c1978561432097428661d950c841e6861c0541244450610a111818203e0e9) h2Z)))
 (h2U 0x1895c151c04d59961091ce1619c904c8c425e1950c480b9448a8756413022e4891e6159004c8b3182a8965410232cc60625d94c900494944a976541023256506a5d5908c409312489657402312c848a1e5950c804930c8a6975420132c83069e558d0840948a8879564013225628a55a1cd0840ac868a6578324012b219288484842c214824203e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xace0a80ac64c86ec2482664a82150eca06285420a0cc3ab01a095072432d0ae4206933430d04921122113105029111418203e06a) h2Z)
 (h2U 0x19814c1514dd19e10d1950c48488425e15908c4214c82a86754310284ac066195d08c0614221986754321083230a6195cc5009f98a1c1144220c24508940c412203e0a9) h2Z)
 (h2U 0xca208caa8cc02a70e4a50e8648426212f0ca48026b6e20bcc2b1a0812da843530ca86402ca1224d42b12018b2c245350ac48026cb890bcd32992082a51892f4ca46280bec613cd2b192082c71492f4ac462808bc51544ab1a100ab00c9152ca68240a1c31453b29a0812830c380a824905028a0c415003e188) (h2N h2Z
 (h2U 0x18dd540dd1d81515d059cd04898c841e2558d084260481986754132089f10669d950c84260301a68574132089e885aa55c50c822792189a751432089e30661d950c84248861c0940a182824a0610a40a803e0e9) h2Z))
 (h2U 0xe8ca02ee68cc6e8a0a68c4262a484212eb0c648208922253c2b118a02245052ecb08620488c90cac3b2188121e1832aed468042888513b42d21081a211430acf486402888324b2c512009a210c3806484284908c0c214203e108) (h2N (h2N (h2N h2Z
 (h2U 0x184190580d1d51d90c944c9484300d049110c142248444608a806103e00b) h2Z)
 (h2U 0x151880d9dc1199491e14504c94c48261d950c4824460198765431207aa88625d94d08423714189765432108204861e5950c842370c18796534210820285a61d50c481dd861a2122221424610a412218203e0e9) h2Z)
 (h2U 0x2ab1a831b8b83141b2a4239219092084c3b2a19083a2c032ceb086420e8510cc3b2a190838d30530eca86402afcc0cbb429218838d2852ed0a48602afca0cc3b299200a7c2432d0ea64820e34614b43a99200abf1832d0ea486029f050cbb42a1900a7c0c341244450844c214824403e168) (h2N h2Z
 (h2U 0x3301a8130aa2b23b1929a20990852bb4218094e8442f4d0a2640939c90e04a05222183084a0510608a203e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLLRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3b3ab0208232aa1b29a29918910844bb29a100cff2830f2ca6480336460e10a0920a24308508884c806203e04a) h2Z)
 (h2U 0xc20ac0482f02ae88e6d30ea68a6464212f0ca86402e8a10d3b429a100ba244330eca84620ec4c14c3b2a1180bb03032ed0a46820ec4a14bb4291a00bb028330eca68420e08914c3b29a100b812432d0ea68420ec4614b43a9a100bb01832d0ea46820e08514b43a91a00b811432ed0a84620e08314bb42a1180b810c380a844848a0c414424403e1c8) h2Z)
 (h2U 0xa4ec04a0a88cae46ead048e862624212ed0a48062ae6213cb42a1009abd88330cea68042a461154bb29a1082c260952aec86402aa512433d29a0092b4182f0d2a648209083253b4a990a023a0c584284484504920a812103e108) (h2N (h2N h2Z
 (h2U 0x8d44181515a18dd95050c88c430150190914188281490608a20a803e00b) h2Z)
 (h2U 0x18d14581490195a1c5d0c54908cc42a1d9504c81ea6018976543120909406a615cc5082152219a875432108d25065e99448d020b0c179a561432078628661d950c841f886190514214310508908c412403e0e9) h2Z))
 (h2U 0x57170547043566543231588763324121097856310423c920a5a15d004c8efc2296857401233710869a1d50c408eda48a6857431023868a2a5d5904c08f19849a67530412212512299d4c0490df9419a657304123a0492a595cc8410ed121a7865342102383225e194c90408e8c4a78653124025430aa1d94d00848c868a7856403121f81925e195080c47c86298675420131da187025088a0c09408b003e227) (h2N (h2N (h2N h2Z
 (h2U 0x33b3a901a02132a329a09909a9083c34a99020d1d8834b0ce4260946910e02a21212142884a0604a106403e04a) h2Z)
 (h2U 0x1d99d4981cc150cdc85194d14850842a1d9448c122e281985671240384c886255d8850c2271428967531402806306255d8c900621861c2140622428608920c80a203e0a9) h2Z)
 (h2U 0x293b02982a21abb339ac3a1218909084bb429920835088330cea68420d26114c2bb2190826584352eca84620dd980d4c329209837550552eca68420dd140cd2bb1920830d242cf14a46802aec60d4c329892036b145512ac64802d8050c533a9a10823e0c3822884844888c0c414203e168) (h2N h2Z
 (h2U 0x66054054345762657765234113210986751342098290a2595c50c0a6092178695143207f830a1da544d00a450c1786591432091428a1d9644d009fe0a1685791432091218a1965c4d00a44861c0340a244245108c0c215003e109) h2Z)))
 (h2U 0x704505436736456035445728762231211089765342102974229da55084c0a5242a785642103292885aa5d5008c48018279a653210422e6062559cd0408a39285a6874021327e4859e61508c049d0c4679a54213028430a1a55cc10849b0a456a87320141f42855a29cd04807c068586a74132022219248441844c114415003e1a7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xac20c68a8c8ea70e28264a464212d0ea2406936a20d432b81a094d92432ead00246944c30e10a0920a14308502890a10d003e06a) h2Z)
 (h2U 0x1d5815194dc150c9d15d9090c44c842295d848c11f61417a5682143081848a2595c4d00a0512187659421038062862559c90c0604061c03442224286088c0c40c203e0a9) h2Z)
 (h2U 0xa0c80aec0e2a6e8cc4a9042e2466482112eca46802b2e4244bab1a100a2a84912eac64208a8610d4b3a91820acb48552aec680428a91154abb1900a2a144314eac48620b4c52453ab1209826014534aec48620980324d2bb120982d30c582281450608a40940c103e148) (h2N h2Z
 (h2U 0x191958151c0d095885d8cd50884c426195c4c9025ee01985673421094888625d944d082169818967524130822505a61d4508c1f98c16985713240866285a55e04c90201061a2120a24424610a412212203e0e9) h2Z))
 (h2U 0x7560543751698053643847282673214210987654321042d8065da1490c40baa4496875421303d290a5e1950c048ba24198657243103d289259d61084c0baa2298756341022e8885e61950c408e518189765431203c250a25d950c048b594189756431203ea48a25d590c048e892187965342103ea3121e594d0408e88c187956342103c22921e558d0408b58a1978564321030a19261d94d0480c28629876543102308186824828910c18429003e267) (h2N (h2N (h2N h2Z
 (h2U 0x194094188d9d519cc509054c84300d02921091842844445406406103e00b) h2Z)
 (h2U 0x630562347660457458237451213210987651240390a90661d584900e05221897652140390a50625d588500e05121c2142240c44608a20c806203e089) h2Z)
 (h2U 0xa60ac0d08c8ae6a508f06e48642422130eca84620e7220d433aa109835a48550cea864029f520cc3ab2189038244530cae68402d9510c4bb291a00b9e30312eac28460d689144bab1218827d24312eca48602e2060c4bab11a00ac814330aec82640cf0314c2bb21180a690c381288482850c214814403e188) (h2N h2Z
 (h2U 0x38202ab39a23992b8aa319891084c3b2a19084dc90350eca2486136060c53ab109a04d814352aec6842134030e08a2110a12301520888c414403e08a) h2Z))))
 (h2U 0x2ca0c52e8e6a8ca0c648f04730cae64822130eca8642032a214c3b2a19008ca882f30ca684202c2113cc329a1008b084350eca8462034d82543b2a19080c760550eca8640231d80d343a992080d14892cf0a86420305214b3c2a19008c148330eca846201f912543b29a09007344550eca682041cd10bc4b2a18900da304f12ca86204368c0bcc2b12188084248f50ca68420138913d4329a10084e242f12ca6824033c613c4b29a0810cf182f12ca682401e8513c4b29a08107a142f0d2a486201e4323c34a9a09004c0c4f0d2a6820413030e08a212114814803e326) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x12333aaa3403b23a9aa099189084c3b2a190850a6032cf0a2046941520b4bac00992505242cf30a204693e830e10a11206224225048a0c215003e08a) h2Z)
 (h2U 0x10041589cd195189619c54c850c842615d85080ded421a8765412307b2a0aa1d5904c09eb92198765413207a630a61d58c9041e58a2a7856321047ac286615d904c81de062c0940a484486209051418403e0e9) h2Z)
 (h2U 0x302a0293a2b1b81ba2b9b3b11890a108433aca188126d84352cea48260a498153b4a921882f548950d2a462089a8a0bcab41a0902f824514cb284206bdc90bac5311a00af61890d4b2846029805242d34a1018a8f145822824425028c0c806803e128) (h2N h2Z
 (h2U 0x57258460164347656837415323210976581243094c88a5e1945080e4f181976854120393c50661d950c409ed121968754312091030a5a1d50c409ec8c1958761423094a28a561d89040e4e8a1957864123094a18a55e190840e4e861c0340a48448848c114425003e149) h2Z))
 (h2U 0x1849c10d8150d215c89a14615cd4d0844261d590c480ddc8898756421303c520a2595cd0084fcc28a857641320376912a15d9048c0f1242a9567304213f289269d950084cdb9818a6754201336e506a1d950c8049e8c8986754230127a31261d95084c0ed0c298765421032b0306a5d58d0804b08a8a97563142028a2926995cc4090d68a1895763412028a1a2255d8c9004b08648a5673012435a18700d048a0c214812203e247) (h2N (h2N (h2N h2Z
 (h2U 0xb0c8c80c64c6eaec686424a22a112eca4608349620d43b2901a0d2344352eca482613f030e02a1124212304510940c094203e06a) h2Z)
 (h2U 0x141591c95991d54d1a1cc50c8c8441e255884d01f6c2297865421308e290aa1d5890c422722289675341028e050625d584900e0d12186975431028e63061e55904c0a228a1c0342242450620a20c106403e0e9) h2Z)
 (h2U 0x42abb0b022823a9b21b94128a10999085433a992082df48930eca64280e3121543ab2118838a448f50ac84260e40c13cc2b12009b8f30314eac84026e3890bcc32a1900afc18930eca86042e10614bc32a188130018312eac86420af05244bab218812ca14312aec84620b50324c2bb21009afe0c380682488844c214815003e1a8) (h2N h2Z
 (h2U 0x28339baa03931a8a110a1a299084c3b2a18904cf602d30ea0468333090e02a2121214248460608a20c103e04a) h2Z)))
 (h2U 0x1815011c541d61050959d4da19ccc488c4261d950c840d5e0298765432013578065e194d084087c22978653420121f08659e14d0840d5242967853420135490661d950c840d4a229876543201352885e2594d0840919827896534201246605e5a150c840ad14279685432012b450625d94d0840a992289765342012a6485da614d0840d40c276985342013503061e5950c840bd0a287965432012f428682490890c414406403e247) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x80a6ce08ca4c90aec46a282642130cea2608546680c4b3a809925082430d2ea0462938450e1091110a12308504904c215003e06a) h2Z)
 (h2U 0x1418099150dd99cd21d4d0c85484426159c5080e1e421a876521340876a0aa1d9504c0a0d921987654132086830a61d58c90420f0a2a78562310485a286615d904c81fc062c0940a444506209051418403e0e9) h2Z)
 (h2U 0xd0680a6ce28aec41026e4e8ca86424212ed0a86240cdd214bb2c2190833744930eac86402ba4c24c3b2a1810ae930530eca862048e4c0cc33a9a010b3228530cea68204c54a0cc32b9a100b3224930cae68024c5490cb43aa1810b321852d0ea86204c5460cb42ba1900b321492d0ae86024c5450cb2c3a18812380c3806884888890898429003e1c8) (h2N h2Z
 (h2U 0x436760350574325768476542312110986752340198890625d94d04823d182798653210497c60625d950c8425e122896754231097e3099e25484c12618c18796542130844289e1a5448d0214862c0544242448842c214814403e109) h2Z))
 (h2U 0xea602ac6cf0aac8e06eca84824468210aed26824093a1153acb2190824e48952eca64028940c0c4ab512098249244f2ad08620491890bacd3211882491894b30c6802491860bb2cc19200a3e0c94ad12460828f8313b2d4a188123b0c3806824505048a0a40b003e148) (h2N (h2N (h2N h2Z
 (h2U 0x18c190c150d9dd1504d4948484301510911106123084a0884c10c403e00b) h2Z)
 (h2U 0x19c5595d015c150dc59950c9048c84229d588c4122bd01a76854213079490aa5a1450c0a2aa419a7581342079248a1d65884d0248862c1120a28310448610a40a103e0a9) h2Z)
 (h2U 0x6f08ace2048ac065048e90a64ca68220f12ca86240b72214bc32a190822c882f12ac86240b72114bc2b2190822c843530ca86240b7121543b2a190822c483530ac86240b7111543ab2190822c443152ca64802a8ca0c54ab19200aa3242f34ca64802a8c60bcd2b19200aa314381284490620a20c106403e188) (h2N h2Z
 (h2U 0xcc0460a8ce4a8ce64a62882426130eca026493c580d33c2882194f04430eb4c264813b430e08a0920618282488508940d003e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLLR : E19B.Tree :=
  h2N h2TLLLRL (h2U 0xe8c2ac80ea4e6ac80a86ac7030e4c642420f50ac684201fa8244bb2a189007da0512eca862041f680c3cb29a10807c9050f2ca684021f240bcc2b2190807b844f30ac864021ee10d3cb2a190807a5054f2ca864021e940d44b292188079489512ca6842013121544b29a10084c4834f2b0684201e11153cac1a100878442f4d0a864201dca23d342a1908076284f4d0a864021d8a0c53ab1a10804b24514eac6840212c90c353aa189005e1850d4ea8620417860ab44d2189005b0c4ad1348620416c30e088a0c40c40a403e2e6) h2TLLLRR

set_option maxRecDepth 100000 in
private def h2TLLL : E19B.Tree :=
  h2N h2TLLLL (h2U 0x21055d9d920958150c0c9d5161cc9a0a5cc8441e259508c401bc84798654132006d209e619504c081b481786954132005f109e1a5504c0817c418967532410051092259d504c80114228967541302045086a5d950c8401ab02a97654320106ac06a5a1508c401a242a968542301068906a55d8c904019a24a95764132003888aa55d904c080e2219a7654321006462269d950c840181829a7654320106060669d58d08400e9289a7564312002a48a69d590c4080a92186a75342100623222a595048c0170c28a9654120305c3065e958d08400b8a88a9563241004a29226959048c00b0a289a564120302c2869da150c8400d0689a6754231002818a699d508c040a061c114414814403e3e5) h2TLLLR

set_option maxRecDepth 100000 in
private def h2TLLRLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc6e82c0c2a0c8a8ea6a8244664214f2ca846213d940e04a11242113104906086206103e02a) h2Z)
 (h2U 0x422339b02a02ba19ba924893a99310884c33a91a00b9d84950eca64280e311144bb2a10983ad30514eca84026eacc0c4bb2a10982ce24512eca84206c5090cbb4291a00bae188ed30a48206ea860c3cb291a082bc1490f2ca48260d4c5143cb292081abe142f0d2a64820b6c323c34aa1081afb0c380684490884c114415003e1a8) h2Z)
 (h2U 0x2b0098123aaa31bb9a3409b219092884b43aa118827e84930eca460829e9814c3b29180a27d6032f0ca460289dd40bcb42990a027228512cae648209b89244b2ba189026224512cae8620499c90c34ab9920825d1490d2ae8420695450c2b4b918a02480c5842844828829111419003e168) (h2N (h2N h2Z
 (h2U 0x101514dd85d51cd518c8c488430150890314212304520920c112103e00b) h2Z)
 (h2U 0x67525683730674674435315241210976852310487d10661d9484d0222982975863124086c50a9da1484c1241941a86573410292a48659e1508c42188c2c0944244422610a052806403e0c9) h2Z))
 (h2U 0x671075657462604534823781254321310986752314036710a59e14d0084c3441968573214036708a5d9610c084c3421a875643021396c069e194d0084e5a81986752431038251229d94d0048b2141986572431039049229d590c048a512196875423103903121e994d0048a50c196857423103822921e9590c048b20a1a6587432101e619261d948c500de86298765340121e4187025089209211818203e227) (h2N (h2N (h2N h2Z
 (h2U 0x382a9a01b0b391baa1b2a20910854bb292009d072830d2ea6084343c60e08a0920a28284484884c812803e04a) h2Z)
 (h2U 0x647560520545627374753312143210769582410388d085ea61484d01fa14276a8513240884309e6a149040e038c167a584123087e289e6960c8411e20a1c05242243015106109806403e0c9) h2Z)
 (h2U 0x39aabb032bb1baa0229c3a1210989085433a9a10835dc0550cea68420d7300cc33a9218831388350eac86420c9911543ab21908311442f52ca46802d54c0c53b2992082ef242f530a86402d3860c3d2b10a1834b14530eac6480290850c533aa19082f20c342248424620a212214203e168) (h2N h2Z
 (h2U 0x19099c4151c0d9158dc9544cd08842a1d9504c822a6018a756431208a9406a615d048c22b2219a875421308ac5061e994490c20a0c178a561423082828661d950c841f086190511214302508940c413003e0e9) h2Z)))
 (h2U 0x1005d59c1949948dc149189d5d0cc84d0425da1508c4073604a6758410231cd805e5a150c840735086a758401231cd4061d6990840c72c4197a85423011cca129a561040c8732829576a403211ca891e6a150c804731886a958401321cc60965da90c08472928879a6421301ca30a48422620920a20a103e187) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xe4a6e80c8a02648a86c68a244e210f4ca4268143d40e02a11242223104506106106103e02a) h2Z)
 (h2U 0x5941d4994d5d81c9950d0c84c9041ea1589040df7d0176895214037e91066a15c8c501f992267a85134207e4309e165908c41f8862c0521218304490620a80a103e0a9) h2Z)
 (h2U 0x6c8c0a880c2ea6c8ea6b0c22a46442130eac8462097a1254b3a9180a2be48352cea86042bb91154abb2180929044314eca48260c20c14d33a9218830728950eca86240a24514c52b1188230614350aec68420a64323c2d3218092f90c382280c42620a10940d003e148) (h2N h2Z
 (h2U 0x74578560450524543468213162310679852314095b10a9e560c841256a2197a851324080c309daa149040e560c196a58421309582899e960c4812030a1a0322218302520920c206403e0c9) h2Z))
 (h2U 0x15605633604576854427598732423121096875423104112121a5d4d084102c8196875342102db0925a1d4d0804a7c21a67854213041090a99e54d048102a41a6785341202da88a99e14d0084a7a2187965430124006069da550c4090014198765432102b04869a5d4d0840e08a486a753412030628a9e194d08408b8a1967a53421030619219e54d0480e0862976853412022e187045028a0c11480c803e227) (h2N (h2N (h2N h2Z
 (h2U 0x20bb02b21b283ab423a8a19191084bc329a108505442d12ea06249458c0c4bb290a185022430f2ca2648143450e02a1121220c30620a20a20c203e08a) h2Z)
 (h2U 0xdd91c10d94951c085d50d44988d042259d48500e35c419a765324108b8c0a69d58c500a1ab016a8571234083a48aa55d84c901fe862c0944241250450610a40a103e0a9) h2Z)
 (h2U 0x2023aba12b03139a9b2409bb1a909084c33a9a0813956034f0ca86402e39425343aa18813965030ed2a84062e50a144b2ba109829b24530ace86024a3090cb3c2a118838b1890cf2a84062d54614ac33a19082341492b0ce860429b8514ac33a180925d1430cb2e84602d3032432cba109824d0c580a824888829211819003e1a8) (h2N h2Z
 (h2U 0x20ce2c860a884e6ea8a4c6a242130cea4602935180d2bb40109a4d5442d52ea2086533cc0e10a0922220a82490540910a403e06a) h2Z))))
 (h2U 0xa08eec08a406ad08850c64a8f070ec6422210f2ca864202c24443cb2a19080ab9030ed2a864202c22443b4aa19080ab8832f0ac624802b1414c3ab2101888e5032eb0c624802b1214c2bb2101888e4834ecb0824062a510bcc32a099007330912eac82460230c144bab20990059302f2d0a826401cca244abb2091808c28512aec82640164a0bcb2c18a100a7248f2cb08046229490b3cac1a090081150ed2b0648201b85233cac21009848142ceb3068240204343b2cc1920806e0c8ceb308402612030e04a21089840d003e2e6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xaccaa0c80a88ec6ce6826462442112cea842613f0a0e02a0922228310490890c10a103e02a) h2Z)
 (h2U 0x643706727516540543726521433210896574132078d08aa59d450c09e32418a675413027885066995c50c81e2122c0942228310450610610a103e089) h2Z)
 (h2U 0xc0a8ae4ccae208e2a8e6d064264864212f0ca48260b724143cb2a19082b790312eac486209021144bab1218821b8434ed2a64802b6d20d433a99200a5e442f4d2a84602b68a0c52bb21180ad4242f12ca84260b646143d32a1900a9f1832f4ac64280a20514c3b29218825a14382282450604a40c406403e188) (h2N (h2N h2Z
 (h2U 0x1d0140d190959d88914c4c5484308508903112113015088a0c115003e00b) h2Z)
 (h2U 0x653660543027576256433412214109756823104948885e61584900e4a98168975423107e83099e1648d042410a2679582310478c285a15e50c84251062a2121220c28604a212812403e0c9) h2Z))
 (h2U 0x687505476548201536453278673142321098765432103db80659e1490c40f4c4497685342012e91069d960904c0f4a22a6758340212e8885e6994d0840f1981a876543210364512a59d50c804c1141a86573421038e49225d590c4807f121968753412038e30a9e5950c8407f0c1978564312036428a1a55d0c084c10a1a5678234102bc1925961c8c500af062987654321027c18681490850c414224803e227) (h2N (h2N (h2N h2Z
 (h2U 0xe2c80a80ac268cae8ca6846424212ed0a4260943620d4bab11a00cfb2432caf00468339030e10a0920a14281488888c814803e06a) h2Z)
 (h2U 0x20c1d455a0d81c50dd50c905488d04261d9448d0224a228a765132048ca505ea194904c1e79228a7561420382e4861e99448c12328c178a652143079e28a1e9584900e0b8a1c0342242442608a20c807003e0e9) h2Z)
 (h2U 0xeac48caec06a0a866ead0e486822442112eca42680df24143cb2a19082fb90312eac48620d221144bab121882ee8434ed2a68420df920d433a9a100a4e443152ca86402c04c0c53ab21900afe2434ed2a82460df46143b52a1180a6f18350b2c62480d04314c33a921882520c381284450604a40a20a803e188) (h2N h2Z
 (h2U 0xd5581cc81849cdd05d5051490c84261d950c842646019875634210872606619d508c425d94197568421308724865a1d44d0821c8c1967582314097628655a1c84d021c861a1121221430620a212222203e0e9) h2Z)))
 (h2U 0x181501854d591c0d1d4a1d521d84c8490425e15904c80afc24a9765421302dec0aa1d950c480b5a48896753241023851229d94c841077141a9657314022dc4926995d040c8b112289657320142804861e994d0408b10c886a75310242903069a55d0c804928a8a79564203121628a9a55cc0850758a196785341202881a25d618c5080aa064987654201326e18700d08884a111819003e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x460aa82ec280ad068e8ca26424612ed0a2680540a10cd3b289021d082432f4ca0248733c50e10a0920a24284482888c415003e06a) h2Z)
 (h2U 0x519cd91d4d59c15c4dd54d0848841e2594d0842114829785623104840a05e5a144900e049418a567213407d448a259d44d00a0e8c1c1144222421608908c40b003e0a9) h2Z)
 (h2U 0xa06c28ae6c04ec2ce8708ae8462a42130eca48620aba12533c2918a032a444f30ca64820b68c23cc32990822cb302f2d0a64208caca0c34ba920982c9184ed30a482068b060c34ab992082d41492b0ce842608a4514ac33a1081a631432ad0e84260a84314b2c392081af50c380681490890a212213003e188) (h2N h2Z
 (h2U 0x840570265343865376764312541210965873241097910a995e08d0065e221a85763124088250a5d618c481258141a75681324096048a6159c4c81220921c0944240c28610a092806403e0c9) h2Z))
 (h2U 0x28634072376506545918762943154113208976543120427109e25950c08504c418975643120427089e25590c08504c21a796543210426912a61950c80504a41a795643210426892a61590c80504a217a8654321042651269d950c805049417a8564321042649269d590c8050492198a654312042630a1e9950c085048c198a564312042628a1e9590c085048a187965432103ee192a5d950c480fb86298765432103dc18704510908c094818803e267) (h2N (h2N (h2N h2Z
 (h2U 0x1885418d41c9d951144d88d084300d04911141422484446089806103e00b) h2Z)
 (h2U 0x63054521704313874687545213216098765421038ce88629d94904c2319428a75623140906489ea19508c061a92178956213048ba285a61d490c41ff062a1124220c24620a092418403e0c9) h2Z)
 (h2U 0x28ca06c0e86c4a9046c6b0e4a62842130eca86042e522143cab2109838b84552eca84620e2d2253c2b21900b94448f52ca68204e80c0bd4b29a100acd288f52ca86204b84a0c4d2b1a010acd145134ac86024b8450cd42b219082270c8f14ca8624089c313d4b2a188125c0c380684484604a20980d003e188) (h2N h2Z
 (h2U 0xec08a048ca86c8eca426862a4210ed2a8642139620e04a05242143084a0510610a103e02a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLRLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xca0cc68e0a8af02ec88264a6442152cea42087400a0c4b2b8a0194f12432caf04860335430e02a2111214308502940c10a403e06a) h2Z)
 (h2U 0x29b0b82b239a32342949438a190928843cab219082e984330eca24860ec5214bc3291a00bab48330eac24860ded11543ab21180b7944312eca42860ec4a13cc3299200bab28312eac42860dec91453ab12180b79242f14ca86402ec860bc52b21900b8f14330eca86420b70314c3b2a1900ad70c384284482888c114419003e1a8) h2Z)
 (h2U 0x2ae60e4ae8a6ca6808ea704c8c42642130cea86042ade214c33a92009a3f84352eca46028ae940d4bb2a1009a9744334eca46820ae4c24d3ab1a1082692490d2ea64820ae0623c2d321180a820c981284490620920a08a203e108) (h2N (h2N h2Z
 (h2U 0x1901d40591cd5195484d188c84300d029090a1822824605406406103e00b) h2Z)
 (h2U 0x1881140919951cdd4a19d14d04c844261d94490c24f602a87654321093688a5e15850c0a4e22189675324018dc50625d948500e469216978534210914189a1e54c8411f8061a2120622428608a212818203e0e9) h2Z))
 (h2U 0x1d4915cd98150c0d5d059d6099c4d04882619d50c804efe0189765342103bd40619e948c500e0a42a67953420125690655da08c500d4a22a765843102292885e6994d0408951815968742130352489ea158d0048ac921769a524310350311daa54d0804c80c178a654231037c2919661cd0408888a1875a6234102a41915a29cd048083862568a74301220c18641448860c114415003e207) (h2N (h2N (h2N h2Z
 (h2U 0x3982a3438329232a41a10a9908983c5328a11851730352eca402693a890d3cb29081a4ee1434cf2a2406947030e01a1124221310508888a20c803e08a) h2Z)
 (h2U 0x1585d92141849500dd0dc890cc54841e1a548c41225441a86573124086488a29a5504c82019428a695413028b4505e56984c901da862c11442413044a04a0620a103e0a9) h2Z)
 (h2U 0x38aa2bb02a182c3b13aa33891a1098852b4391a08372c0330ace26480d5e814c2bb121882a7a034b0ce84620dc540cc2bb2091828a284f4d0a84602960a0c4ab39a10826a2434b0ec86240dac613b542a1900a51182ed0b284620a6450d32cb91a0825b0c3212244306109111119003e168) (h2N h2Z
 (h2U 0x756485503705433467756341212210a785641302982a065d5a10c40a602218967513420956509e5960d04825992297685134208be309e5a144900e278c196578134208d6189a561c4900e07861c0540624424608940c40b003e109) h2Z)))
 (h2U 0x11d94cd9d1414d9d9d141cd150c84488425da1504c807de04a6785420131f7805e5a150c4809ad086a7584021326b405a1d690c4089a42897a584130226aa129a615080c49aa829785a40231268889e69610c4087d9886a958402311f6609e5a950804c9a141869a54132026831248442620920920a103e187) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3102a3c3031a3291baa0a99909084bd2b21180cdf30350cea2608543ca0cb43a818a14ff18330eac8462141830e01a0522228304504920980a403e08a) h2Z)
 (h2U 0x71537660320617543754432142510978653421081580a5e1948d00604e0168975142307d110aa615d048c1f4222a2121214304510940c106103e089) h2Z)
 (h2U 0x309302a2a31b983a093b1ba9aa0910844b2b90a18298a0512cae6482089280c3ab4a19082a18434b0ec84620b5140d33c2a190823048352cea68240c6ca13d34a92180af828350ace46820b1090d2c4b118a0317184ed52a86402b4c60cb42b9218831a14381244450610888c806403e168) (h2N h2Z
 (h2U 0x9d8151d0d814d4d05e0d8d518844825e19450c8255422a786532104972a069a1d504c8236a4296785321048f69061e5588c4124d0a1968754231082818a19e5504c0a03861c09406484486208a0c10c403e0e9) h2Z))
 (h2U 0x588c1d4151919c8ca195de60d10d4844225d9508c4104442897654230141110661d94d0840d04229876534201341086a5d9490c4104242a976524301410906a1d950c840d0222a87654320134088669d950c841099829a7654320142660669d950c840981229a765432012604862a594c9041088c28a9653240142230661d950c840da8a2987654320136a28661d950c84092062987654320124818702508920c414414403e247) (h2N (h2N (h2N h2Z
 (h2U 0xdc0811d58549d51589050cc84300d0291114188284490604920a203e00b) h2Z)
 (h2U 0x181481854145950dd51d88d0490c842a1a550480e322419a67521430784509aa2550c8062d9419a657124308b648a616984d081f0862c0542228310448610640a103e0a9) h2Z)
 (h2U 0xac0a86ac9004a6e8aed0ec66842422112cea68402e7680d3c328921835d5054f0ca468029dd40cb2c389a103804452caf048602c4910c4b3aa1900b9828312eac86240d5c9144bab21900a7b2432cf0a46802e2460cbc3298a1033a1452f0ca6480299c50c3b4aa1900a560c384242442850c212219003e188) (h2N h2Z
 (h2U 0xe0a0ce24868ad0e6a84c6642a2130eca8260536a10cd3b290821cd82432f4ca0428736c50e08a0924221310482888c40c403e06a) h2Z))))
 (h2U 0xe8acc0a8670aec804ad0e8e62ad0e224642130eac86420363014c3ab219008d8c0330eac8642035e414c3ab219008d790330cea6842027d224c33a9a09006a48530cea682041a920cbab4211880d444930cae6824028d114c32b9a0810a344314eac68240208c1453ab1a08108230312aec684202b0a144abb1a1008ac28312cae864202c89144b2ba19008b22430d2ea64820250624bc329a0900621852f0ca6820418860c34ab91a080ce1492f0ac86240220514bc2b2188108814330ace684201e4324c2b39a09006e0c530ace682041b830d048a10a18429003e326) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x32abb083a0228aa329a09911b1083c34a91820d058834b0ce246093c910e02a2121214290490604a106403e04a) h2Z)
 (h2U 0x4656075015654564772612343321098a56324017aca06a59610840de922189a65342107ac60a69a15048c1e9142a68794132076a189aa25d0c409da861c0540648310490490620a803e0c9) h2Z)
 (h2U 0x2039a213a98342a2bb09a43ab1190884c33a9a0902e86052d0ea68420ba1424bb42a1810ada2852ed0a86024ad8a0cc32ba109828e24512cae8420697c90cb3c2a1900ada1892cf0a86204ad860cb42ba118828e1490d2ae8402697c50c32cba118824e0c90ad2e8426093831432cba188121c0c3806824828909411419003e1a8) (h2N h2Z
 (h2U 0x61756054407235617328443522131098675432017b5086a1d950c841ed22296785431207a230a9a1d50c409e88c197856324108ae28a9e1588d0062b8a197586234108ae18a9d618c90062b861c0940a44450602a412412403e109) h2Z))
 (h2U 0x47660547564304752168258637132231089765431203f340661d94c8500f044298765431202d91069e5590c480fca81a7856321403c088a9e1590c480b6221a867542310368512699d50c084b2141a86574231035e49225d590c084a4121968754231035e3129e5950c084a40c196857423103682921a95d0c084b20a196587342102aa1925a15cc8500ec862968574302127618702490850c412418203e227) (h2N (h2N (h2N h2Z
 (h2U 0x2018339a2b1b2baba2899210908543b2a190852430314cae206493f490cb53a881924fd18330eca6842144030e01a0521218304504940a40a803e08a) h2Z)
 (h2U 0x62750540356547674685741313221069785341028330869e61504c81fa222698a5142308dc509ea5950c48228122789a5241038da3062699450c0a348a1a2120a24301508940c406403e0c9) h2Z)
 (h2U 0x2a82383b1920bab2bb1c3120a1911884bb2c21900b5f84350eca64802e3180d33c29a100b29482f30ca64280e14c14bc3292180b2b30330cae48260ce8914c32b92180ab2242ed12a64280df0614b43a92180afb1830d2ae62480900514b42ba1180a3c1432cb0e42860c64314ab4391a00ad50c380a84490888a211215003e1a8) (h2N h2Z
 (h2U 0x14189c1d44d5959245208508cd084261d950c8425fc218769512340992906619d44d0823a2217986543120992605a5e1508c423a12187965241308e8285da254c49023a061c2140a42448608a20a80c203e0e9) h2Z)))
 (h2U 0x215c1d18d1d95c19496588e18c4d08844261d948c500d0502987653402133f406619d50c480cd442986754302129d1069da1508c40c3a44a786534210230906a1d590c840c7221897654231033c6121e558d0840ce181a97564312032e48a6195cd08047f92197865342103223125e994d0048c50c186957341022282869da15084c0bd86298765342101f418708488848c214115003e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x4c0acae80ea68cc90e826a6424212ed0a642093a610cc3b292009d1830330cea486033d890e02a0924224308508904a80a203e06a) h2Z)
 (h2U 0x266043563705446878735543112210987564312084508a5e194d08061c281a78563124086c88a61d590c8061aa2189756432017f04865e19490c420a862c0942248441620920c10a403e0c9) h2Z)
 (h2U 0xc60a828f04c0ac6ec6ae9046a84264212ad0e64208cd510cc3b29920823130930eca86240b90c14c3b2a18812e630330cea86240cb8a14c3b291a00b0f24930eca86204aa490cb43a9a09032e1852f0ca64802c3c524bc329a0812a914344244441844c214824403e148) (h2N h2Z
 (h2U 0x53647620657343568725431252110987564312094b08a69d94c5082611828a76541203974606259d49040e3c94197865213048e03065e1944c902600a29785631402950286615d8c48122b861c0341248448620a112112803e109) h2Z))
 (h2U 0x4eacad020ce68810eaace8a6826644210cb2e6482090620c2b3c91a0824184352eca428609018154bb29920823f6034f2ac248609014153cab11a0823f50314cea648028f4a0c532b91a00a3e2430d4ea648028f860c352b91a00a3d143812844904908c0c206203e148) (h2N (h2N (h2N h2Z
 (h2U 0x10c1c4cc11989159d4d4508842824828830a184284484884c807003e00b) h2Z)
 (h2U 0x1cc58194995d91c1c511d50944c8c429e1950480e18e01a796541230840a09ea2544d00a0294167a8532140904309e1a54904c247862a05242223044a08a0c40a103e0a9) h2Z)
 (h2U 0x3221bb302a023a9ac1b93413a99090884c3b291a00ba588930cea86240dd9214c32ba189037344512eca86024de8c0c4b2b92180b9924912eac84206d7090c4bb2a189030718512eca86204c2060c4bab2189035014512eac86204bec50cc33a91a00b930c930aec46280958314c2bb118823470c380681488860c414214803e1a8) (h2N h2Z
 (h2U 0x32b82b2b223282a3b12118898990343ca88121ceb882ceb30064293bc30e02a1124212250450604a10c403e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLRL : E19B.Tree :=
  h2N h2TLLRLL (h2U 0xa8ec6c8f0a4e2cb0868a10e6ca4702464210f2ca8640214a40bb4c2a1098051884ed30a8426014220bb4ac2109804f8432f4ca846201394253cab2101884d5034f30a826401312253cc2a091804b4854f30a8046212920d3cac209900494494f2b08046212110bcd32a190804e310f52ac80462134c0bd4c2a189004c290f530a8426012ca13d4c2a101884a282f52b086240124943d4ac21018848242d0eb46824011c34433ad18a100470c930f4a8640210c30e08a08c40680a203e2a6) h2TLLRLR

set_option maxRecDepth 100000 in
private def h2TLLRRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xcaa4ce0ec6ac0a8eca264886422130eca064293d580d342b99020cf84430eb2c084633b430e04a1120618288484510910d003e06a) h2Z)
 (h2U 0xe8ca4e02caa0c8ce8692704624862414f0ca68420ed300cbc329a100ade8434f0ca62840dd51153c32992082e0442d4f0a84620ea0a0c54b2a11883002432f50a84620ecc614bd4291a083aa183314ca46820db4514c53291a0836214330eca86420b64315344aa1900ab80c340a42450608a412418803e188) h2Z)
 (h2U 0x2b0b02282a29a339338bc2311a099084c3ab1218828e84952cae46820aa11254b2b918a02a744534cea86204a98a0bb54a990a026f184ed30a64028a9060c3d2b190a021a1454f2ac6420892450c3b52a19082990c94eb2c86042a3c3143acb1900a2930c380681450520920c212803e168) (h2N (h2N h2Z
 (h2U 0x140981194d9c9d5950c48c9044300d10909122113085209091218103e00b) h2Z)
 (h2U 0x5266035035654674572341321421078695341028d71061d9650c40a35c21a76592143089e889e9a54490c22794256789324107cc18aa561cd040a47061c2142241301488490640b003e0c9) h2Z))
 (h2U 0x763585365304760634426753827421121097856340213ad2225a15d0c480e9428a68753014236090aa19d4c4090d3241a87563102430c88626958c5080ce1848a67532401244512259d5048c0df9429a657314203204925a9d4d0840948c8a78653240122e3121a5d50084c8a8c1a7685340121f01a2a19d508c047d8649768542013222187025018a0c21480a203e1e7) (h2N (h2N (h2N h2Z
 (h2U 0x32bb8aa83900b32aa0a1a1919084c3b2a1188501c02f52ac48621468c0d02909121842824484c06806103e04a) h2Z)
 (h2U 0x44062605457634735726512331210a7865341028a2a06615d88d00629a4189576234107c0509e55a0c49022712297658124308a0289e196450c0a278a19658712430890189a15e450c0a0c061c05406244246208a0c20d003e109) h2Z)
 (h2U 0xea8e866c08ae084eaa870ca4262c4212f0ca68204d8f00cbb4291a00b568894ecb064082d59114c3b2a18813433034af0c648029fc624b3c2a10983601854ceb048620d80524abb411820a7f14540a44430608a412406103e108) (h2N h2Z
 (h2U 0x4052306353744617872562534112087a651230498ca0661d9450c0a43241697851234098a50a29d58508c1ff92287a564213085a289e29949040e098a18697513420786189a5e144900e0a861c05406424486088c0c40d003e109) h2Z)))
 (h2U 0x191dd1459811cd4150959ce09c44c88c4261d950c84090604986754321023f8066195d0c84087c2497568432102050869e195084c08f282869754312023aa0619e950c4808e2417986532140236609a25d50c8408a181697a543012234505aa15cc90407a9247a568421301e6489e59610c048731218695743120210289969e0d04087e0a1568a74320123218684490884c41140c403e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc648ec0caa8c0a8ce6a82462624134cea286053d580d33ac101a0d10442ad12e820653b430e08a0920618290488520910c203e06a) h2Z)
 (h2U 0x181040d4144dcd119c94d9d4d084842a1d5850c81ffe0169857134207f7086a25d450c81fda4179a65432107c0606299d504c81fb94196a57431207ee28661d950c841fe861a0920a24302510890980d003e0e9) h2Z)
 (h2U 0xcc0a86ec8a0ae468ead046c684242214f0ca482609f54153c3292081ac25034ad0e48206c0d10c4b3aa109831028512cae84206c3890cb43a91a00afc188ed30a84260c14614bc3291a00a6e1492f0ca6820498450cbb42992082b10c984244441844c112419003e148) (h2N h2Z
 (h2U 0x1d94195159d1581d8514c5088cc841e2558d084259c81896571423091508669d950c84259b01a695741230914885aa1d5048c24514198a751423091430661d950c84247061c0940a242824a0610980a803e0e9) h2Z))
 (h2U 0x18dd41500de605c91955a12459210488c4261d94d0480f342896785320412e908a9e194c5008f3224a7685302142e8886a1d94c41090098297865301244026069da1504c8101144a86754031235c492a1d95008c4a4122a87654021332848659e150c409010c8968754302135c2a25e195080c4ca0a297865420132902869da150c048b106896785403212c419288484882c214824203e207) (h2N (h2N (h2N h2Z
 (h2U 0x19c581900c9951594c510c9484300d049110c142250444608a406103e00b) h2Z)
 (h2U 0x5051605463652674867121433421078965123408bd08a259d4c48123f9417a865142307ca48a25d5904c09df921789564130283c28625d94c500a2d861c03422484446208a0c20c203e0c9) h2Z)
 (h2U 0x3a82b0aa33b0229943a0c1bb211899084c33aa118832948950eca64280d65214c32ba118838c44950eac46280d711144b3a9a08139a28312cae86204e5890bc4b2990a032c1850f2ca64208cb860bc4ab190a03101450f2ac64208e6050cc3b299200b4c0c930eac642808f03144bab190822410c380681450850c214818403e1a8) (h2N h2Z
 (h2U 0x101281b32291ba22baa188b19084c3b28a1184da88330eca42609360a0e10a0522212308488884c80c203e04a) h2Z))))
 (h2U 0x28432181ba8b2342bb0138bc12aa1910a18843cb2a19080bd9090f2ca864202f24143cb2a19008bc902f12ca86420192213c4b2a1900864882f12ac86420192113c4ab2190086484352eca864202f58254bb2a19080bc60552eca864022f180d4c32a1908064485530ca8640219120d4c2b21908064445530ac8640219110cd3b2a190806428534eca86402190a0cd3ab2190806424534eac8640219090c3d32a19080641850f4ca8640219060c3d2b219080641450f4ac8640219050e08a20a40c406403e2c6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xca0ae48e2a0aea884c8426c664210ed2a6408342120d2bb419020d06442b2cf0406293a090e04a11206183025105106806203e06a) h2Z)
 (h2U 0x6375026170464655486574215332108976524301795086a5d9508c05e52217a965432107a260a299d50c805dd921c09442443085205106086203e089) h2Z)
 (h2U 0xc0a80ae20a8a6e8c4e2c8d0e4266842112eac48026b8a10d3c32a1180aa250950eca84602b5512543b2a188129644314cea64280b8ca14b53aa1018a9f18514eca8460293c5244d2b12018a471450eb4c46280b4c3154b42a18092c40c380a48444620920c092803e148) (h2N h2Z
 (h2U 0x9d8150d5d00d5059e1cd8d91484481e259448d0223c22987654132090e909e5a148500e3f14189756134027ca4861e5590c40a518a1697853421089818a59e14c5009e2861c03412484486208a0c10c403e0e9) h2Z))
 (h2U 0x60765324573660452285734378423111076895431023e912225d94c8104f9b02879653240133ea121e594c8500ea28298657340123928a259d60c9040c322479685420313a2509e5a150804ccc141796583201432c485da61508c04a70c4769854203139e309da6150804ca78c186957423012822921a55d0804cc70a185697341203841a1d966108c40c2064765984210320418700d049210892818803e227) (h2N (h2N (h2N h2Z
 (h2U 0x3201a30b818b1babaa09a92a110854bb289201cfc28314eac6240944490cbd32899025111830f2ac428073f050e01a0922218310508920c106203e08a) h2Z)
 (h2U 0x1941515c9811e09590d9cd0c48c48425d5a04900e332218a76524103850606299d484d023014269758234018b4285a15e50c84228062a2121220c28610a092812403e0a9) h2Z)
 (h2U 0x282b082a38b3122bb9a4339a18911884bb2c21900aae8434cf0a84602e1d20d3c329a100b864430f2ca84260b70c14bc329a100ab730330cea68240b30a14c33aa1900a2f28330cae24860a60914c32b91a00a242432d0ea68240e14614b43a9a100aa21832b0ce82460cf0514ac33a1180aa014380a82490890c414406403e1a8) (h2N h2Z
 (h2U 0x5815d59010998d5261cc90d488c4425e19504c8240c22a786524301876886a1d9490c426312287a65234019943065e99450c825c8a287965124038f02865e19508c0632861c0940644450610a412118403e0e9) h2Z)))
 (h2U 0x55638406385145762081732847432121098765432102ef80661d950c480baa4298765430122e690661d590c840baa2498756431022e6885e61950c840981847985643120260609e61950c4087898189765431202da50a25d950c048a794189756432102da49225d590c408a792187965341202da30a1e594d0048a78c187956342102da2921e558d0408a78a198765431021de186884888890898429003e227) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xea0cea68cc0630ea86624884a42130eca6042944580d32bc188214e74430f2ca8026537850e04a2122220a824a06109106803e06a) h2Z)
 (h2U 0x1c918dc1958150d4dd1cc94c5048842255d88c41217b01975681420385c886299d44c9021614278659132047ce2865d5a108c4200862c1144220c24504940c212803e0a9) h2Z)
 (h2U 0xe8a8e6c0a86070c848aef0c2c46a422130eca48602cca8252b43918a0327444f2d0a68240b34a13cb4292081a3528312cae64802b949244b2ba109823624512cae642089e490bb4c29908230c1832f0ac64820a385243cab190822281432ed0a84260c603143b4a918822f50c380641448860c212219003e188) (h2N h2Z
 (h2U 0x195d91415140d91d85d4d0c8c48842a1d590c48260e018a76541320983406a615d0c4822fa219a875413208be5061e994490c2078c178a561423081e28661d950c841f306190511214302510940c213003e0e9) h2Z))
 (h2U 0x23c2b29b82a193a8832bc21b11b209084bb429a010a2f88530cea860248a210d4ab39900a23244334eca684208c4c24b53a9218822b188ed52a860428b8614bd2b11a082231494f2ca4820689450cbb5291a00a180c981288488520920a092203e128) (h2N (h2N (h2N h2Z
 (h2U 0xd980d0118d51d95144c85488430450190514212310508908c406103e00b) h2Z)
 (h2U 0x11d59015d9d55181d8d50cc4848c842259d4c841244c419a76524310846c0a6a158c500a143016a7581324086648aa55d8c490245862c1144241244460610a40a103e0a9) h2Z)
 (h2U 0xe40aac4f08028ec90a46d06e826a64212ed0a84602e9220d33ac12180ba444330eca86420decc14c3b2a190837a30350cea46820d68a15433a91a00b5928330cae84620b44914c32ba1180ad02434d0ea48620b44615343a92180ad01832d0ae64820d68514b42b99200b5914330eca86420e00314c3b2a1900b7f0c380a82488860c414224803e1c8) (h2N h2Z
 (h2U 0xacea0ca88ac0ec6a8682646424212ed0a428613ae20e02a1121218310510910a10a103e02a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLRRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x30302b1aa3aba0bb22a1918910844bab1a1084fe90314eca4268138460d43ab211884e614352aec482613b830e08a2111211301504940c412403e08a) h2Z)
 (h2U 0x50751305752716467645412323410798564123077d20a5d9604c811de2217965824103772486619d490c41dc0c29865732410774289e19649040ddb0a1c1144220c24604a40c206803e0c9) h2Z)
 (h2U 0x280b04228313a3b1abb0a1b91a10918844bb2990a02cc9050f2ca48620b2e40c4bb289a1029884512eca4682098e10d3b42a19082c948350cea82640901115433aa118821f443152ca46802b28c0c53ab19200a6d24350cea68402a7860cd33a91a082940c381284450620a20a10a403e168) (h2N (h2N h2Z
 (h2U 0x10c190cd581d914494d50488428248888308984284484884a80b003e00b) h2Z)
 (h2U 0x195cd5d880581519c850d4508d08c421e55884d01e3c8189675412308c910669d94d0481e3b01a6857324108c8885aa55c8c5023212198a75143208c830661d950c84250061c2140a12284490620a80a203e0e9) h2Z))
 (h2U 0x181500d405949d4dd1921d8e15c8c85048261d950c408f460197685341203cf10a5da150c084b9441a8756432103cc88625d58c9040db1847895634201338606299d4d0840da1449a7654312024e50a69d94d00488b1419a7564312039048a25d58d08408012196875342103803129e194d04808a8c1869573420123a2869e194d0480d4862987654321027e18688488848c214125003e207) (h2N (h2N (h2N h2Z
 (h2U 0xaac0a808a6a4e64ec4c2664822150cea0648336ca0cc3ab1820951c2432b0ce042873b430d04911142113105029111418203e06a) h2Z)
 (h2U 0x5814c1514dd189cc5d188d9450842299d49040e313018a6754213086c509e961884c12309418769514230774309e1a5450c09fa0c1896571243088c289e1658490c1e1862c0542222421510940c812403e0e9) h2Z)
 (h2U 0xc4e60a8ec84a06c9046c70eaa826422130eca68204de300cc3ab218092e68434f0ca86204b9920cd432a1098354284f50ac48620d50924c53292098354184f14ac84620d50524c3b29a0812810c344244444610a411118103e108) (h2N h2Z
 (h2U 0x46146576035587238217524133210987651430298e90661d5904c0a62221897651432098850a25d5904c8263922879652431093c309e259508c065f0c1879562431097c289e255908c064f0a197865241307da189e61590840df6861c0540642448860c114419003e149) h2Z)))
 (h2U 0x76054303617554736062154775221423108795643210233205e1658d04808cc4187659432102a9086a5d950c84076b01968a7341202a690a59ea0d08409e2419867a241302a488a59e28d084090a2169a87432102a6611a69e10c4809e1818976a423102a4491a61e90c48090921869a72341020e311a2a5cc8500838c276a95432101ce307025025205205407003e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x13b239a82081b2a3b2ab219099084bb2c192085148432cf0a4680338d10e02a09222283085204886086403e04a) h2Z)
 (h2U 0x6053756305464753453764121232108a7651340283540659d60c84120cc21a86753214083090aa195cc850207a227a895243107e650a29e548d005ee941c2120a243085026109806403e0c9) h2Z)
 (h2U 0x3aa38a8313aa2a3181aa38b091992084b2c3a1810b248854d0ae46208c8d40c4ad312180b2228912cae48602a0c9252cb4190a02ff144eb2d046208a0050c2b53a11882d20c94cb306408288c31432d3a1009a7f0c340642428604921180d003e128) (h2N h2Z
 (h2U 0x1c4154190c9d1991e121450d4884c4261d58490c25e422a78652430197ca066195cc900658921a78651234096c30a9e15850c82100a29785612403946286a19d448d01f7862c09442444416049411418403e0e9) h2Z))
 (h2U 0x101851d5c90d814dd118d4e619cd484842619d500c4907304897654213041cc0a5a1d50c04907288879654123041ca0a5a1d50c048e4a28986754031239289261d95084c099a22786954032141c511a5e150840d07141896754031226649225d95084c0e49226978542103392485da2550c085070c8679854120341c3061a5d50c048998a887965412303922899e6150480ce48a176895430213921a1e1a5500c84e4864687954210326618700d089091092819003e287) (h2N (h2N (h2N h2Z
 (h2U 0x1d41811959c54dd4d0908c448280c848850a1822814908c0c115003e00b) h2Z)
 (h2U 0x766054651704547322386243531210967851240390c905e9a144d082381426a785143028ca50629d95048c1dc9227a865243017dc4861e95884d02420a27869513420828189a5e1450c0a26861c0541240c486108c0c80c403e109) h2Z)
 (h2U 0x2023aa392b0309ba9b23c11b1a910884c33a9a0813876032af0c46802ca9124abc311882386442f30ca84260b28c13cc32a1081adb302f2d0a86240e2ca13b44aa118837e188ed12a86240a8c61434aba1180a301492d0ae862409b45142cb3a1081a5e1432cb0e84620a34324b2c3a10983420c580a82488882a412413003e1a8) (h2N h2Z
 (h2U 0x1b01282a322a3b39920929899085433a989204d8602b50ce6042937890e04a1124211248460608a20c103e04a) h2Z))))
 (h2U 0x322b02a2403a991abc30a2b0bc1399891084b2c39a0900d88852cb0e6820436220cab3c218900d88452acf08620436210d43b29a0900d860550eca6820436180d3c2b218900d85054f0ac8620436140cbc2b219080843092f0ac8642020cc14bc2b219008833032eb0c864202d0a24bac3219080b32852eb0c864022cca0cc32b9a1080de24930cae684202b4914c32b9a1008ad2432d0ea86420378624b43aa19080ad1852d0ea864022b460cabb41a1080b41492aed0684202cc514abb41a1008b31434acf0864202103252b3c219080830c54acf08640220c30e04a212212822803e346) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x10cc0a806caa48eec84a4862642212f0ac8046342d10c4bab021894fe2430f2ac2804742450e08a0924220c22620a092218803e06a) h2Z)
 (h2U 0x7450456654546076345313232211087965342107bd20a2595c48d01eec22a9756432017bcc069a5d484c11eea41c0944224288460610a10a103e089) h2Z)
 (h2U 0xca8eeca806ac88a4e0ea48ec246642210cb2e462809c62142b3c9920827184952eca462809c58153cab19208271509530ca86204be8c0cc32ba18092f02432d0ea68204bc060bb2cc218812fa0c3806884884a08a0a20a203e108) (h2N h2Z
 (h2U 0x716045567305433476741342512210879561423095520a5e1950840e082819867521403950906259d50c842539428965732401880285a561c48c121f861c2140622428608888c80c803e0c9) h2Z))
 (h2U 0x405864337641401872876534562531120897654031236ec1225d95008c4eeb02879654301236ea221e595080c4eea8297856432013868a261d5908c04e1a2479685403212be511e5a15080c4ee14279685421032c050625d5904c08ed92479856412033e4485da6150c084af8c876985402313b8309da6150480cb00c187956431023b62a1e25590840cf90a176598431023841a1d5a6104c08e1064765984210326418700d089090892819003e267) (h2N (h2N (h2N h2Z
 (h2U 0x2a022b30229a93b3911a0990a884c3b2a1908526c0330cea6240948830d04905122183105109111118103e04a) h2Z)
 (h2U 0x75657103566025458462243432110a8795314207ba88a9e25504c09f4a21798a5132048ee5062a594c84122f921789a5431208ec30a269944c9022b0a2a0520628310508920c406403e0c9) h2Z)
 (h2U 0xc8e6cc0a8a70e4d064f08a2a684422150cea46280b41214c3ab2118838744930cae46280e0511453b292081b8f30312eac68204b7c90c3cb2990a03051850f2ca84206e2060c4bab1920838b1490f2ac64280ae85143cab190822dd14330cea64280890314c33a990822700c380681488860c214814403e188) (h2N h2Z
 (h2U 0x2caec80ce46c0caa844a862684210ed2a8642134620e10a1121211304490540610a103e02a) h2Z)))
 (h2U 0x1d05da0d18150c1149cd90a1c54d488442619d48d040dd604986753421037380625d950c804dc501976a53410223890699d610c840d4a24967582314034888a5a15cd00849fa2178a6523140368609aa5d4d08409698189756431202bc48969a1d0c048a3121679a53420135a305e295890c40bd8a4859672413020e28a1a55d0c0847d0a1576a84310223218644442860c214814403e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x93202a182a3299423ab1a0919084b3c2a1810d0d84314eca642813c490e02a0922228310490890c10c103e04a) h2Z)
 (h2U 0x1941504195d6119158dd8d0c84c8481ea19508c420f1827a8561240383e605e9a149040e1a94169875234017c8305a615cc9042090a2a2121224421610a412112403e0a9) h2Z)
 (h2U 0x3828b01a82a1a2b0b9abb3b22190910844b2ba091833aa0512cae86420aca80c3b2c91a0833f84352eac6840297d80d3c2b1a10834250334aec86420c7ca13d34aa1180b062834d2ea82460d04613b4c292180a521830d2ae8460292450bb2cd12180ab00c384242448488888c812803e168) (h2N h2Z
 (h2U 0x9815909c1591e114da0c914c4c84425e194490c21dc41a87562143087688661d944d0825c14198756134208f04869e194c50823c0c1a78563142097028661d950c84205061c0541244430620a112418203e0e9) h2Z))
 (h2U 0xea80c4aa60ec48ce6eaca86624824212b0ce460829a6414ac339180a2689032ceb04608299e1152b4392180a664894caf046802995124bc329a08125b3030b4ec48602910624ad4311820a3b18582282450604a405406103e108) (h2N (h2N (h2N h2Z
 (h2U 0x1941811cd5858dd14c8c904482824828830c1882844848a0c094803e00b) h2Z)
 (h2U 0x99815158dc0d121da1cd4d14484481e259484d0206c229867541320926909e5a148500e3814189756142037d44861e558d040a490a169785432108d618a5da14c900603861c03412444506208a0c10c403e0e9) h2Z)
 (h2U 0x2838b1b201b8923c1bab432a2299090843cb2918a03325050d2ea48206e4540c3b4a91a083324890cf2a48026e4520cbb429a10827e4492f0ca682409f9114ac3b21081a38442d12ea48260e7cc1343ca9218839f288f2b0c84620ab8923cc2b210982ae244b12ce46082ab8512bcc321009b5f142b0d2e46802ab8322bc4b21081b5f0c382280c848850c1880c803e1e8) (h2N h2Z
 (h2U 0xce6e8c0cece2082a4828a64a426112eca0648338580cc2b381a094f0442ceb30042873cc30e10a0920614282488520910d003e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLLRR : E19B.Tree :=
  h2N h2TLLRRL (h2U 0x3a31aa2bb0833ac302a1941ba0c2b9091884c3b2a1098099c0530eca8640226300bc4b2a18090979032d0ae826401ee1243cab209180938450f2ac8246018610d4c2b2018909760350cea862401ed2454bb2a109809348552eca8426018520cd43aa0990080289350ea8260413ca0cd42ba0990090249350ae8064223490b453aa1890090190d14ea8604223460b452ba1890080150d14ae8620413c50c4d2b1a09005b0d0d50ea8462016c324c3b2a109806d0c52cb0e8640215030d088a0a111818203e2c6) h2TLLRRR

set_option maxRecDepth 100000 in
private def h2TLLR : E19B.Tree :=
  h2N h2TLLRL (h2U 0x80564337065405248764635278362743821110859764132004720a165d904c0811c81957863241007911255e1908c4011442957864230104510655da0c90401e424957684231004508a55da108c0411421a957643120046c0aa55d90c40811b01a7586342100789229d6190c84011242a7586432010449069d5a0d08401e228a75684321004488a9d5a10c804112217a96543210042609ea5950c80410981985a632410074511e96590c4800c9427a59643102032506615a8c90401d1247a56943120032489e95a50c4080c921758a63421007432216a5904c800c8c285a9641302032305d61a8d08401d0a885a694132003228a169a504c080c8a1c214214207003e3c5) h2TLLRR

set_option maxRecDepth 100000 in
private def h2TLL : E19B.Tree :=
  h2N h2TLLL (h2U 0x8d06e2a84f0ac660ce4b0a0d0e3068ea86442212f0ca86420033044bc32a1908006c092f0ca8624001b014bc32a1881006c02f30ca86420032843cc32a1908006a08f30ca8624001a813cc32a1881006a030eb4c864200162243ad3218900058850eb4c8620401620c3ab5219080058490ead4862400161143ab5218810058432f4ca86420031444bd32a19080065092f4ca86240019414bd32a18810065032af4c86420015224abd3218900054852af4c8620401520cabb5219080054492aed486240015114abb521881005442f34ca86420030c43cd32a1908006308f34ca86240018c13cd32a1881006302b2f4c86420014a22cbd321890005284b2f4c86204014a0acbb521908005248b2ed486240014912cbb5218810052430f34c864200146243cd3218900051850f34c8620401460c3cb5219080051490f2d4862400145143cb5218810051432418806803e504) h2TLLR

set_option maxRecDepth 100000 in
private def h2TLRLLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xec0c6ec2aae804ca86a86284462112cea406293d980d343aa0901cf5502f4b0c206493a090e04a1124220a50444610a10a803e06a) h2Z)
 (h2U 0x31ba02a03ab389b2329b49428a9190a04bc3291a00ae18492f0ca48206dd210d3c32a10982a6444f52ca46208ea8a0bd4329a100b6e248f50ca68204da490b4d3a918a03ac185314ca48620c30523c532990a0388144f30ca86240a78314bd32a188122e0c340a44450610a052219003e168) h2Z)
 (h2U 0x8a68ecec06a808ca6e82ec2246a42412ed0a842609ed214b3c2a1081a784832ceb0642809d5113c4ab1a081241302f0d2a468209b4a23c34a9a090269284f0b2c68204990a0bcab41920825e248f0cb26824095c913ac4b2188127018342241450842c414206803e148) (h2N (h2N h2Z
 (h2U 0x19419915c1159551084c4c8c84300d02911111822824504c06806103e00b) h2Z)
 (h2U 0x81605437460532571534635262114087a654120392ca065da1484c1249a4169875312408e250a29d58850c20012287a561234091a289e29948500e4a8a1869751243080a189a5e145080e44861c05406444446208a0c20d003e109) h2Z))
 (h2U 0x745660543763584021557318762132214097685431023938065d9610c840e142197a6524310390a125a9d4904c0cba828697543210294a0699e1490c40e3a44867954321038c905e69950c480d198269875432012fe605a1e950c408df9418a756341202fc489a95e10c0487b92187a56243102fa2921699cd0480bd8a268975431202682861d6590c840e2864576a84310238818682488884c41140d003e227) (h2N (h2N (h2N h2Z
 (h2U 0x3202b92823211bc1b8aa1b1190884c3b2980a150b44312eca64029464a0cc3b2909a05092432f0ca6428133830e08a0520628424620a092218803e08a) h2Z)
 (h2U 0x6753041465730616755431423522108a96543102884505ea558d04822112289a6534102884305e69590c482210a2a1124221310510884c206403e089) h2Z)
 (h2U 0x3aa3b2822bb2ba102299c13118989085433a9218835ac0550cea48620d6700cc33a9218835888350cae86420d5d115432ba1908356442f50ca64820d48c0c53ab19200a6e242f350a48602b1460cc3ab1892034414530eac8460291050c533aa19082eb0c342242430620a212214203e168) (h2N h2Z
 (h2U 0x76646054407535726438253212131098765413028ea606a19d450c0a3a941968754321098a30a5a1d50c806428c1a78653240184c2865da148d00613061c0344242448610a412212203e0c9) h2Z)))
 (h2U 0x3b291ab3b82329b029214c20ab9cc0a099084bc3298a100e18892f0ca8264033620cbc2b18a100e18492f0ac8264033610d43b29a0900e149150eca8624033520d43ab1a0900e145150eac8624033510d43b2a09180e330530eca86042388c0d43b2a11880da28930eca8246031ca1543b2a09810c428350eac84620368924c3ab209180c724550eac8260431090cbc32a19080da1914f0ca8426031c614bc32a18810c41832f0ac864203685453c2b210980c71452f0ac8620431050cc3b29a0900b10d14f0ca628402c4324c3b2a10980a70c530eca8640229830e02a112418828403e346) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x1329a3a82a2ba3313a3188919084c3b28992050d88330cea62049430a0e04a0522218308484884c80c403e04a) h2Z)
 (h2U 0x550640365657427246471432231107a586321407de509e96184900df61417a568314207dc489e95a05080df592178695321047d2305e19650840df20a1c0344222428608a08c407003e0c9) h2Z)
 (h2U 0x28232bb1c202b1a13a9c39b190a10884c3ab2190827e84950cea46028c1180cabc3120983024452b0ec46028c0d10bcc3299208301308f2d0a64208beca0bb4c2918a02b71852d0ae64820bf8524ac33a10982711452ad0e862409b0314b2c3a18812ee0c384281481890a212213003e168) (h2N h2Z
 (h2U 0x1d44d9d80d4145950dd910c85088425e194d084255e0169875432107f9106a255cd0841fe2219a765412308d650629d58c49024492197a65132409123061e958508c2358a1a2121214304510940c106203e0e9) h2Z))
 (h2U 0x5166054736450456323579768132421108967543120407406619d4904c0e9c22986753402129708699e550c84104244a76953421040e9069da14d0840dd224a76853421029c885ea194d0049011818967524310364492699d4d008493121a68952314040c30a5a294d0480ff8c1a68754312035028a5a9d50c4809d0a186795342103681925da94d04808f062976853421022c187044848a0c094814803e227) (h2N (h2N (h2N h2Z
 (h2U 0x22b282a009aab39a3b09b121190854b2ba18815152430f2ca048273f460c352b809924fc14330eca8642139c30e01a0922218284490888c115003e08a) h2Z)
 (h2U 0xc140991d4d1918d61d8d1484c8442a1d9490c423d2829a675132048f250625d950c84212922a7865413028dc3065e194850c2350a2c09422484426209211098403e0a9) h2Z)
 (h2U 0x92b02982a2a1b39a3942bb21b091083cc32920983859052f0ca84620d5240cc3b2a189031984530eac86420a4610d4bb29920839660352cea68420cb920cd3ab11a00b0f242d12ea86420ad060d3c2b092183921454f0ac648028e850d4b3aa190831c0c382288444520890c414203e168) (h2N h2Z
 (h2U 0x24832838a3141b3b9a9b2920918844bb292180cd42830f2ca8460335060e02a2122222308520884c206203e04a) h2Z))))
 (h2U 0x1b22bbb01aa02329a9a4343a1143a90890843cb2a08190a99030f2ca826402a22243cb2a099008d8830f2ac826402a21243cab2099008d84352eca802642a580d4bb2a18900a849152eca8624023520d4bab218900a845152eac8624023510cd3b298a10078289350ca624801c0a14d3b2a091805628334eac628401e0924d42b1892007024534eac8246015890c3d329a090078190f14ca642801c06143d32a10980561830f4ac682401e0543c52b190a00701450f4ac8426015850e02a10a10c807003e2c6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x30202b238aaa399b3aa19189108543b289a1050350314eca864213c460e10a0521224308488888c812103e04a) h2Z)
 (h2U 0x1c4d19c94050d9dd5950d590c4884225d58c8501e1422a975623140784889e69590c805e0981c09422483105105085206103e069) h2Z)
 (h2U 0x3819032289abb023b12a1bb28a2991084ab4391a082d588952aec84260b518154bab21180a82308f30ca64082a50c143cab12081a2130350cae682048f490cb43a9a100ad31890cf2a68204b4860d342ba188129414380684490510890a806203e128) (h2N (h2N h2Z
 (h2U 0x158dc1cc0d595118508d50848430850890311211284450608a806103e00b) h2Z)
 (h2U 0x72517604650646435872341353221087a6541203900a069e1949040e422218a6753214090e50a29d58850c1e392287a5613240862289e29588500e308a18796512430888189e61945080e51061c0540644424620920c20d003e109) h2Z))
 (h2U 0x56053705418538624487312876432121098756341203d92065da14d0408f524197658324103d68926195d0c480f4221897652341039861225d59084c0981829875634102258606259d48c500eb94289675341023a85062595c8d040de124896572314034048a2595cd0048cf921968753214037430a5a1d50c408dc8c196857324103c22925a15cc8500cd0a296857431023322866159cd048090062985763410223e187015108890a18429003e267) (h2N (h2N (h2N h2Z
 (h2U 0x30bb03902a2b19322a92218990843cab2189050e90352eca8624143980e04a05141412303085205406103e04a) h2Z)
 (h2U 0x194119c55d8dd1419d099c508cd4841e25590c8422f482796852340179e505e5960c9005f292178695324108c830a1da544900e0e8c1685973241082c189d96604900e2d861c0341228428604910c40b003e0e9) h2Z)
 (h2U 0xce8aa0ce6d0e8a0e628eca86624844210b2ce24680d224142cb391a082579030ceb26482095a10d4abb109a034860552aec6482095d80d3b4a91a0825648352cea48602bfca0c532b99200afd2432d4ea46802bf460c34aba1180aff143812844505208a0c206203e148) (h2N h2Z
 (h2U 0x6476054302465173475321541326095876321408cc30a95e1848c12330c195768213408cc28a9619c8c412330a195687132408cc18a959e0c481233061a0522222430602a412422403e0c9) h2Z)))
 (h2U 0x1c144160d9cd915814d0915e1d848d0844225d94d0840b4d08a7695321402c890a9da15080c4aca22a7865402132b6885ea594c48108e98189765341022b24a1699e0c09049f92259678401232d04859e694c1084b08c475986413022ac2915a61d0840c908a1567a8341202081a1a169cc50809086486795321401ce18a41441860c114415003e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xcee2608a0a8cae24a8a246c6842152cea84207350a0cc3ab218814d02434eb0c2460943830e02a2112212308502940c20a203e06a) h2Z)
 (h2U 0x19815010cd51d99d45d0cd50848842255d90480e10b018a67534120840509e561848c120f94179685143027d2305e5618c90420a062c1144222421504940c412403e0a9) h2Z)
 (h2U 0x320b02a0213239aab9b390c1a90918844b3a91a00b2b88912aec864028921244b3a92081a8584352eca48260b2941543b29a010ad444534eca84206c84c0bd4ab192082f3148f34ac46280c705143cab1a0092c414352aec84602c78324c2bb19020b220c584281488608904940d003e168) (h2N h2Z
 (h2U 0x7204366375754054328655431122109786543201970a069e194c5082082228a6753140296a50629d94c904254122c0942248421620920c20c203e089) h2Z))
 (h2U 0x14158c1d95054dd9090e192605d0c8484261d950c804f6421976853214042e90a5a1d4d00490824198756421303d688aa1d950c804f4221897652431042661261d950c049061819867543210410512259d4c850106942987653401240e50661d58d0840eb92498756341203ec48a61d58d0048eb121978654321041a3125e1950c049050c197856432103782925e1590c048dd8a1976853241034e1925e194d0480d5862978653401234c187025089051418828803e287) (h2N (h2N (h2N h2Z
 (h2U 0x1818155199511cd50844c8c843025019050a181248460640a20c103e00b) h2Z)
 (h2U 0x18415118dc159099d61cc548d08c4425e158d040a33a2169875143028de505e615884c120992178a651324090c30a1e59508c42290a2697852431079c1899e254c8411db861a1120622430604a212818403e0e9) h2Z)
 (h2U 0x38b9b2302a182b192392c38b2a1910884c33a91a0839fa034d0ea68402e5540d2b4391a00b72442f2d0a48260b9ca13cb42a1900ae128312cae64280ab09144b2ba1900a322432cf0a26840dbc614b3c291a00b6e1832f0ac42680a74514bc3291a00a281430ed2a46280cf03143b4a9a100b3b0c380a42448860c212219003e1a8) (h2N h2Z
 (h2U 0x339a9302a30092a31a920a19908543b2a09904e3c0314eac8624138e80c828890a1812844a06209806103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRLLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc60c0a8eac66c8a4eca84262842130eac046293fa80c53ab11a084fb2432b0ce240873c830e04921122113105028a0c114403e06a) h2Z)
 (h2U 0x3ab31a39b132a382a1a4c10a192908853c32921883b2c0330eca28640b9e114c3b2921882e68434f0ca864028c510bd432992083ac282f50ca64820dbc913d43299208361242f14ca68420eb060bc5329a10836f144f14ca68420d8450bd4b292180a2b0c342242450608a212119003e168) h2Z)
 (h2U 0x392832a0a43aa83b11b3aa189a191084b2c391a082a08892acf064820aca1254ab3920982b160550eca86042ac0c154c329a08128230350cea4860291ca244b3a92081a3a2832d0ea4620896860cb42ba18812af143806884885089409406203e128) (h2N (h2N h2Z
 (h2U 0x1c5940d01c55950d148c4c9884302508903141882824906109106103e00b) h2Z)
 (h2U 0x1558d815080dd59d4d0dcd0488504261d58904c24ee02986572410393888625d950c806081816897523410914309a255d0480e4b8a1a2122220c24610a412212203e0a9) h2Z))
 (h2U 0x54645817027647086564518473231321098765430123b9806259d50c408ee501a687523410364a125a9d50c84085a81a6587234103528929e159084c0c9a229578643210292885a9e148c500d9142697a543120216505e961908c40c99246a85723140352489661d90c480a492176a95432103b43061e9950c840828a456a87431021f2285e1a950c48082862658a7430121f218641444850c212819003e227) (h2N (h2N (h2N h2Z
 (h2U 0x230bb832322831aa21992a9099083c4b29a10851390334eac8642144d80e04a050c1412503085205406103e04a) h2Z)
 (h2U 0x980d4150d5d19159dcc90c58488425e158c90422cc82a87654210385ec066195d08c062c221986752341089630a6195cc5009f80a1c1144220c24520910c412203e0a9) h2Z)
 (h2U 0xcea4c8ea06aca6e80a86d04e682244210f2ca86240dbe4143cb2a190836e90330cea64280db6213c34a91a0830888350cea64802ad520d433a91a00b3944314eca48602db0c0c53b292180a9a242f14ac26840dac51453b291a082511430eb4c48260c7c315433aa19082600c382288424604a40a20c803e188) (h2N h2Z
 (h2U 0x119e180d411d49499e05cd504c88c42619d48c41263a4198765143028d088625d94d084240982895761234087c48a2559c84c121e121796851342098630a25d944d0822f0a29857634210844189e165884c122f061c0544240c48848c214814403e129) h2Z)))
 (h2U 0x465705378410765275678648543312213096875432102678065d9610c84099421a68752413025ea0a1a9d50c84095281a67852431025e91219e950c480952416a97542130246609aa1d50c408891816a79542310246511a9e150c048891417a856423101ea491e9619084c07a92259876432101ca4861e558d0480828a256978340211f22861d658d08408286456798342011f218684484884c41140d003e227) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x28231bb02293a1baa12188a990854b2ba18815122432f0ca6028538460c352b881924f614330eca8642132c30e01a09222182844a0888c114803e08a) h2Z)
 (h2U 0x194dc0d59d195501591d8d08448c842a259484d0202282a96751234080690a9da550c806012419a7851240380250661698508c1fa862c0940a28308460610640a103e0a9) h2Z)
 (h2U 0x2983a832a2a3b194233ac39a190908844bb291a0831588950cea84260b01215433aa1081a7748330cae84260c111144bb292081b1630312eac46280c50914c3b2992083001890f2ca84206c3060c4bab11a00ab614930aec648029b4324c2bb218902f50c582288482842c114814803e168) (h2N h2Z
 (h2U 0x676053748605454367831453212210879563214095508a9e1944c8125c281987652410396a90629d94508c253922789562430188228625d948d00603061c09406484486108c0c20c203e0c9) h2Z))
 (h2U 0x59581500d589dd50d15da5a0c8d0848425da150c84106c42976854320141b10659e148d040cd42296785234013350869e194d084106a82a78653420141aa069a1d4c9040cd222a687532401334886629948d0410598298a6523401416605e1a94c904105942786a53240141650661d950c840d112298765432013444865a1d508c40938a2968754230124e28699e1490c4093862a67852430124e18702508920c41240c403e247) (h2N (h2N (h2N h2Z
 (h2U 0x4145149d9cd91d4850d908c4300d1091111211308520908c206103e00b) h2Z)
 (h2U 0x41c15898d5d11c9461d9508cc484261d950c4821ec21a876514230902a06619d48d0423c941987654312085e48661d950c8423e0c198765432108b8286a19d490c41df861c05422484446209211218203e0e9) h2Z)
 (h2U 0xe66aecc0a860d0848e6a704e8a42422130eca48602e768252b3c118a0372444f2d0a86240c4ca13cb429908227428312cae46802c949244b2b918a027624512cae46208c4490bb4c29908236e1832f0ac46820e5c5243cab190822551432ed0a46280cfc3143b4aa1081aee0c380641450850c212219003e188) (h2N h2Z
 (h2U 0x4ac2c06808a2a90ea682c6a6442130eca8640334610cc3b29a100cd92432f0ca8640336450e02a2122222308520904c206203e06a) h2Z))))
 (h2U 0x38b2a232c3832392ab9b02a1cc1b91909084c3b2a19080d1c0930eca86420343014c3b2a19008d0c02f0d2a86420322213c34aa19008c88832ed0a86420252124bb42a19080718452ed0a864021c610d44b29a1080c8505512ca6840232140d3c329a1080944494f0ca684201c51153c329a100871443152ca6842033cc1454b29a1008cf302f4d2a8642033ca13d34aa19008cf282d530a8642033892354c2a1908086244d530a8640221890cc53a9a10805e145314ea6840217850b43d2a190805e0c4d0f4a8640217830d08920c41240c403e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc5020a8608c8ec24ec82a66a442112eac4608340e80c4b3a820995072832cf0a402873e030e0890914211310502910c112803e06a) h2Z)
 (h2U 0x1518409cd81515c520dd90c8548c429e19490c05eaa217a865234107a6509ea19450c09e592178a65243107a6309e29944d009e58a1a1121220c22608a212819003e0a9) h2Z)
 (h2U 0xa0ea8c04aa28ce690e4ad086824246130eca48602ba6425432b990a02e844514eca642089dca0c53ab21018ace24514eac64208b0090c3cb2992082a61890f2ca482069d060bc4ab192082de148f12ac48260b345143cab218812bf14312eac64820938324c3b292081a1b0c380684442860c114419003e188) (h2N h2Z
 (h2U 0x1814091d85950dd5d1d8d148cc484259d6050c81ed421a7685143207b490661d9490c41e618197586413208b05069d5a10c4822c12195786431208b030695da104c822c0a1c0541244450610a111806203e0e9) h2Z))
 (h2U 0x1ce04991dc105a180c95610e1d49490c44261d94904c0d5c4297685430212c710661d58904c0d5c2297658430212c70869da150c408eda41a7658431023b6885e61948d040fb98498a65341023de606259d490c408d9449a7652314024650a69d94d040875141896572431023649269d588c500919229a756341021d44861a5d4c9040d88c4a7965340122123061a55cc9040d88a4a79563401221228702510910c214107003e247) (h2N (h2N (h2N h2Z
 (h2U 0x10202b1a2bac3a3a32a189891084c3b2a190852390330cea482613a860c4b2ba11884ea14352aec4286148030e10a11112113015088a0c115003e08a) h2Z)
 (h2U 0x118151c10914d95d0dd88d48448c429d6188d041fca42a8675312047b8906a159d0c80622a2179865123408d860a295d9084c22994289657132048d2285e165848c120a061c1140622422608a40980c803e0e9) h2Z)
 (h2U 0xe042ec6aca8e0a8662c890e486a2442112eca42680e164143cb2a190832b90312eac64820cf21144bab192082f584352cea68402df920d4abb12180a4d443152ca48602e2cc0c53ab1a100b422432ed4a62480b646143b4aa1180a2e18352d0a82460a20314c33aa11882220c381288448604a40a20a803e188) (h2N h2Z
 (h2U 0x5810149dd915158e1e4c950c8c844261d95048c23d421a7865142308f4886a1d94850c26514198765134208ea4865e194490c2650c1a7865314208ea28661d950c84242861c0541244450620a112418203e0e9) h2Z)))
 (h2U 0x7543645760543047255476873232121109867523410335812619d4d0840cce01897654321033140659e14c8500c0a42a67854301222a9069da14c9040c9a249675843012316885e29948c500cb98278a654301225c605699e10c840a31217698532140324309da6950c804c50c168a75342102fa291d65a10c0847d8a1685a7342011f818644450844c214814403e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x30b9b02902b0aa1421aa118a118844b3a91a0851828350eca648033e490d343a81218d171834f0ca648033f050e01a0521228304520920c406203e08a) h2Z)
 (h2U 0x766257605404534375576412331210978564213086f20a5e1589040e1b281986571240384e8862559c90c42001227968523401866305a15e48500e03861c2140622428608908c40b003e0c9) h2Z)
 (h2U 0xa082c064ce2ac86eec90ea66824a4212caf0864028e210cbb429a10833348330eca46280cc5114c3b29a10832f442f30ca86240b70c14c3b2a1900a2c30330cea68402a94a0cc32b98a1029c24530cae64802a4090cb43aa1900aa51832d0ae26840a70514b42b91a00a9014381288488884c214806403e188) (h2N h2Z
 (h2U 0x19415195d011d4c9cd99d4850cc84429d5a0490c252222a7568413028cc886299d5084c2609426879513204832305a1d6448c12150a167589143208a0189a55e050c0a07061a0320a24424610a412213003e0e9) h2Z))
 (h2U 0xa046ce08a26ec8ad08708ce86422a410f2ca864208e642543b292081a3748350eac482608dd11453b2a1081a3728314eac842608dc9143cb299200a311890f2ca862048d460c3cab192082311490f2ac862408d4514c3b29920821c0c984284442842c114419003e148) (h2N (h2N (h2N h2Z
 (h2U 0x14519c151589d1984c948d0c430150892108588284490510910c103e00b) h2Z)
 (h2U 0x72364506435670274543541123210978654231084d80aa1d9490c06136019a6751432091850a1a9d504c0a460c1a1121228304520920908a203e089) h2Z)
 (h2U 0xace0a8cc06a90a6c6e90e626842442112eca46280dbe4143cb2a118830c90330cea64280dbe213c34a9218830c88352cea46820e5120d433a91a00b4544334eca64820e50c0c53b299200b45242f34ca26840a2851453b2921882251432ed4a62840a28315433aa11882250c382288424604a40a40c403e188) (h2N h2Z
 (h2U 0x28bb2a039a83933aa3218992108543b2a09904d5c02f30ca6824139280c828a10a1882844846209206103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRLL : E19B.Tree :=
  h2N h2TLRLLL (h2U 0x1da084144dd89d9510dd941a44e2615090c8421e5950c84021484879654312008520a1e5950c408214817896543210065111e25950c480194427896543102065105e25590c840194247895643120065089e25590c40819421a976543210084c12a5d950c48021302a976543102084c06a61950c84019244a98654312006490aa61950c40819241a985643210064892a61590c48019222a98564310206488669d950c840191449a7654312006450a69d950c408191419a7564321006449269d590c480191229a756431020644861e9950c840190c487a654312006430a1e9950c408190c187a56432100642921e9590c480190a287a564310206428661d950c84015864987654312005618a61d950c40815861c114414818803e425) h2TLRLLR

set_option maxRecDepth 100000 in
private def h2TLRLRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xb3980b31babaa23a9aa12091084c3b292081ce98834f0ac428073a510e02a2121214308520910c086203e04a) h2Z)
 (h2U 0xae28646ea04c8ac90712e8c4862ca2130eca86402ba6124c3b2a19083b248930eca86420e3d124c3b291820ba6444f50ca46028eaca0bcc2b120983a024512eca84026de490bc5329900a3ab182f12ac84260e805143cb292009b7914330eca64820a8c324c3b2a188122c0c380688488884c214818403e188) h2Z)
 (h2U 0x32ba38208230a94321a3c1bb190a918844abb12180a8d84950eca68204a8d40d43b29a08124d44314cea64280a88a14533a921882a124914aec86240a809153cb2990a029f184f34ca64208a7860d3c3299208227148f14ac86042968513c4ab12009a9414380a80c90620910c406803e168) (h2N (h2N h2Z
 (h2U 0x188154190c9d9d5150c48c508430151090311214304520920c112103e00b) h2Z)
 (h2U 0x7160576625675054371232412431086795314028bf1069d964d04822fa227a895341208be509a2964c500a2f8a165a874312092218a695e104c0a48861c2120a12301490640940c403e0c9) h2Z))
 (h2U 0x746704554736605343482786523212110987563140233309261d58c4810e7421a7965431023a8a229e194c8410e8a418a6753204132850a6995d0c408e3128a86574123025c48a1a9d4c5008a68c487a65301421fe30a9e5590c408d70a896857413202802929e558c0508c60a295687324012f219255a1d084c09a862976854210339a18701490890c111818103e1e7) (h2N (h2N (h2N h2Z
 (h2U 0xea0ca2c8aa02ce6a86624884642150eca028473f180d2c3b180a14f24430f4ac0628546850e08a0924220a844846089407003e06a) h2Z)
 (h2U 0x57660540652544715672243133210786954210389b1061d9650840e24421a765914230824889e9a14d048227942657982431076a18a619e908c05fe861c11442413014884a0680a403e0c9) h2Z)
 (h2U 0xe6acace80c4a8e6c0a86eb042846422112cea64082d462144b3a92009b3b84352eca46082d454154bb2a1009b3b44334eca46802d84c24533a99200b61289512ac486209fc523c2cb2118827f0c981284490620920910c103e108) (h2N h2Z
 (h2U 0x1995ccd91c1511d58a0dd14c44884219e5490c4261c429786542103972a069e1950c84208a22987654120386a8861e5950c806518a1978654231082418a5e1950c40a19861c0940648428620920c10c403e0e9) h2Z)))
 (h2U 0x1d9441950cd41c59195ca1d20dd508c84425a1d50c80488601976584231021f0925d5a10c8408742186a753214021aa0a1e994d080486281876a534201216905a25d4904c0851826a875342011fa605a5e94d08048494159768421301ea489e95a10c4087292187a56423102102915a5e10c480838a2569783402120c2861969cc904082864568974310220818684490884c11180c803e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x201a1b0b2b9ab9233b289ba1108453b2899024ff28334eac246093fc90c3d32891824ff1832f4ac264093fc50e01a09222283085088c0c106203e08a) h2Z)
 (h2U 0x65476475041054367476113232251087695314207cf109e5a145080deec41a6759321047f8885a9e548c501fd94296578241307f418965a9d08c05fa861c11442122824a0604940c403e0c9) h2Z)
 (h2U 0x3a2aa30132a3a3b1833aa9a091989084b2bc2188130f8434d0ea46820c39424d42b21081a593030ed2a48260a1ca13cb2c1a0902f924534ad064208a4c90bacd312180a891894cb1284602944324ab4521018aaf0c541241448620905140b003e128) (h2N h2Z
 (h2U 0x21814c15150d9cdd19d950c844884261d950c842594819876543210962c06619d4850c24d2418965712340934486619d44d081f48c189657312407d2286615d90c84256061c21422224225088a0c115003e0e9) h2Z))
 (h2U 0x6374416760540475379238985625213210987654130241d11261d9508c40eec24a87653402141e922a59d5080c505242a8765341203c48a2a1d94c8500f9a229a8654201341860629d590c048e51289a765420133964862a59508c41000c48a965421303fa309ea5950048d010c179856324103b029261d58c8500a80a279856320142ce286a1d950c840df868897654032123419229d95008c48906289765401232fe18700d02910c114815003e267) (h2N (h2N (h2N h2Z
 (h2U 0x10a30281a2ab238cc32a3198910844bb290a185258430f4ca4802749c60cd3b299200d1814352cea4608346030e04a0524224301504940c414403e08a) h2Z)
 (h2U 0x1411955a1195c8d1e1c8cc50884c425e19450c81f6c22a6875321408e690a59e149040e3fa41a78651234088a88a5e1590c40a04a2186975431028fc3061e55884c12060a1c0940648448620a20c106403e0e9) h2Z)
 (h2U 0x203aa1b43a023b292319ac3990a90884c3b29a010b996054cf0a68042e692153b429a0093764832f0ca86402db0c244ab3a1180b4624930ace86042e5c914b43aa1900b521892d0ea86204c0460cac33a1900a4e1490d2ae86024d3450cb2c3a1900aef0c92ad0e86240d18314ab43a188125f0c381280c82890a411415003e1a8) (h2N h2Z
 (h2U 0x32abb0820a821aa329a18911b10833c4a99200cda8832f0ca4860332d10e02a09242143104906046206203e04a) h2Z))))
 (h2U 0x30213b009a022bb0a12c191bac1b43a9890843cb2a19080bb9030ed2a864202ee20d3c32a099007a5094f0ac64280249414c3ab201188605034ed0a826401e92253ac3190a009248530aec8046218120d432ba11880b14492ecb0842602a510bd432a189007a310f50ac62480248c144bab21018860302f4d0a862401e8a43d2c31892009228512aec84062180a0c532ba19080b1250f2cb0824602a490bb4ac21890080150cf2b082640200523b4ac2108184f142ecb30862402003433acc209900800c8ecb308420613c30e08a09089880d003e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc068a6ce08a8e6cceaa8642244212f0ac8620541140cc33a82091d05482d30ea028653aca0e04a05242244216108c0c20c203e06a) h2Z)
 (h2U 0x1427650637356468158754231321078956432107a1209e561848c11e61417a56834120778489e596048c11df9218967513402792305a55e084c11e2861c0344222428608908c40b003e0c9) h2Z)
 (h2U 0x302a0323822a1c32abb142391909089844b3a91a00ae08894f0ca64082b214154c3292009ad850352eca48026a1110cbc329a1082d61892f50a68042b186153cb2a1180a44149530ca6420891c50c4b5299200a800c982248422608940c414103e128) (h2N h2Z
 (h2U 0x19415d58c094591cd4619c490d0c842a159c8c50252a22a97654210392c606a159c4900deb921a68754312090e30a9a1d50840de98c198756413207be28a9e1584900df70a197586413208d818a9d6184900e4c061c0340a48424608a212814803e129) h2Z))
 (h2U 0x604575645043763684745287283321121096875401233e51065a15d0048cf9421a86753402132c92299e15084c0d8242a86573402132c8a299d61084c0d822279865304213de61225d94c9004c0144987653204137e50a25d58c9004c0124987563204137e48a5e994d0480890c8a7865324012283121e594c04908d0c197a56341202242a29e158c90048a0a4879563012423428702508904c054807003e227) (h2N (h2N (h2N h2Z
 (h2U 0xe2ca0c688ca0a86e2a8a642464212d0ea8024743620d432b9a0094fc2432b0ce2480735c30e02a11242123105028a0a10c403e06a) h2Z)
 (h2U 0x1941514188d21d99d155c9048cc8441ea1950c841e59827a856142038b8606299d49040e2c14169875234017b6305a615cc9042278a2a2122222421610a412112403e0a9) h2Z)
 (h2U 0x38aa2b9032ba283b0b9b2a19a10990853c329a108386c032ceb086420aa210d33c299200ae24834f2ac46280a20c13c4b2a1180a5a3034ed0a28460c5ca13c35291a00a8f28314ace64802b1090d2bcb18a10383184ed12a64802abc60c352ba1900a5914341248448620a211106403e168) (h2N h2Z
 (h2U 0x160545860645263787943432523110987651234097d08a9e19484c125f221897652310499250625d9450c0a40121a79653214099230a9e59504c82400a2a8675324108fc18a5a1d48d0063f061c0944240c48604a212818403e109) h2Z)))
 (h2U 0x14dd59158091c11d8c609d54e18c50848259e14c8500ba24296785321042e490659d60c9040ba22496758320142e4885e2594c904096184789563214025860a25d95080c4b4942897654201329650625d5908c04b492489756421032964861e594d0408b00c887965420312d830a1e558d0048b00a887956423012d82925e194d08409906897865421031d8186884818890898429003e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xca0ac4c0ea6aea88ce68242864210cf4a4682136d20d42b3818a1506442f30ac6042935490e10a11206123045045086806803e06a) h2Z)
 (h2U 0x756035456705433756764432112210a875641203846a06a15d904c0a132418a576143027d65062959c84d020d122c11442224216088c0c40c203e089) h2Z)
 (h2U 0xb02a21abb02ba1b141c389192a108853c32918822cf5034acf046280c0d114ab3c1180a32f44312cea84260cb0a144bab210982aa24512cae84206c8c90bb4c2992083211890f2ac64820a6c5243cab21081ad51432ed0a64820b503243acb210982240c584241441850c112419003e168) (h2N h2Z
 (h2U 0x720463635757405438672543112210a7865231408a488a299d4c48123e1417a8654231092848a29d58c481213121789564230185c28661d950c40a2d061c0342248424620920c20c203e0c9) h2Z))
 (h2U 0xeac208ecc026a508ec870ec6486a242130cea840268aa10d433a92009a2a442f52ca864208b4c23d4b2a189022c30514eac864208809253c32a190822b18950eca86402884523d4b29188222614381288488610a40a086203e108) (h2N (h2N (h2N h2Z
 (h2U 0x1580d19019559d19144c84c884300d0490512218310508908c406103e00b) h2Z)
 (h2U 0x514703426053483727865354126210987564320191088625d94d04821d94279856324108f4489e6158c500a409218796543120876309e25588d0423d0a27895613402902285e61590c841df062c0544244441848c214818403e109) h2Z)
 (h2U 0xca0a80ea42cac8e290c70e64864264212ed0a86420e9300cbb2c190a03a34452acf084602cd110cbc32921883753052f0ca486029d0c0cc33a92180b5828330eca48620ab0914c3b292180a792432d0ea64802b3460cb43a91a083571452d0ea46802d5850cb3c292180a760c342242442860c414424403e188) (h2N h2Z
 (h2U 0x3300902a132b2a38aa8a19a19084c3b28a1904ea602d30ea406833a090e02a1124212250450608a20c103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRLRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xca04caa8e8ec0a8eac842662624134cea682053f580cb42b901a0d01442cf12a620853bc30e08a2120612290488520910c203e06a) h2Z)
 (h2U 0x1d48194c55958819d114c50d08c841ea1950840dde5019a78512430776509ea614c4811db94167a8524130774309e9659084c1da862c0524222304490620980a103e0a9) h2Z)
 (h2U 0xcaec0a80a6c2e8e2a4ecea8286464214d0ae86420a8542533ac11a082954494ceb064280a591143d2b12009a27302f2d0a64280ac0a1452cb1a08129428314cb264280b1091452b4a18812c32432d14a468029286242d4b1a00923d183806824826209205407003e148) (h2N (h2N h2Z
 (h2U 0x8c14191d5861cd1908c4550c830150492112210b08508940c114103e00b) h2Z)
 (h2U 0x1d80d415119e0cdd491c50d944884261d94490c24fc8198765432107aec06619d490c42492418965742130924486619d4c8501ed8c189657234107b6286615d8490c1e2861c1144221424520888c414403e0e9) h2Z))
 (h2U 0x41660544075335467628718732325211087956341203c92065e158904c0dd42297856341202d3086a5d94d0840f2301a876524310374912a1d94d0840b4a41a96752413038050a29d94d040895941a97562413035448a69d58d0084ca12187965243103543121e994d0804ca0c186957243103802925e958d0048958a196578324102a619295a1cc8500a98629876543210270187045048a0a091818803e227) (h2N (h2N (h2N h2Z
 (h2U 0x31ba021bb1a82a42b92b218891084bc329a10851d442f12ca24087464c0c4bb2a09184da2430f2ca264813dc50e02a1124220c24620a20a20c203e08a) h2Z)
 (h2U 0x60454057045154576167212363321078965413028c12061da5508c4219c4278695423018ab105e9961084c22f922659874213076a189a965d04c09fd061c2142212301504540620a803e0c9) h2Z)
 (h2U 0xeaea6cc0a860c86a8ea5064e846242214f0ca68240d65414b2c3a1908372448f2d0a84260dd0a13cb42a1081ae628312eac64208aac90cb3c29a0903691852cf0a68204d8460c3cab1188226b1430ed2a64820d143243b4a990822690c380644450844c412418403e148) (h2N h2Z
 (h2U 0x1d4158115d610d158a08d9084cc8442a19d4508c262242a976512304984606a15d884c1258921987651243092630a99e149040e5b0c1a87564312095c28a9e1944900dfc0a1975864123083818a9d61904c0a46861c0340a42450608a211814803e129) h2Z)))
 (h2U 0x456760545836740638273454876321121097856310422a320a5a15d004c8a5c22968574012329f0869e1950c804a0a48a8657342102308a299d6108c0481a24a9756413022a0612a19d4c4090891419a6574031228a492a5d58c80509e921978653421029a3225e194c4900a50c2a75863402126c1a25d618c85009a06297586312041f818708508888c09408b003e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x804cc0a6ceaae6848ea8642264212f0ac6820542540cc3b2820994da482d2f0a024693b0a0e04a05222284216108c0c20c203e06a) h2Z)
 (h2U 0x602706453610545721674153322410896752310482b105e59608c4120a421a976543210826c09a9d608c5020912276598132407ea18a695e05080df8861c2142241244450604a80a403e0c9) h2Z)
 (h2U 0x302882a22c1b313a2839abb09921098852c3b11a00aaa50912d4a48206c78a0cd2b42118828024934cb084026b4c90cac53120982c4184eb2d046802b4c52534ac19020b1c1452cb5084260a50313ab45118822220c3206224286049211819003e128) (h2N h2Z
 (h2U 0x159d4115d8150c9d161cd90c848c44261d58c85025ec22a867543102970506a159cc500a1792196785342018f83065e15850c0a140a1a85762431095e18a5d618d0805f5861c03412444506209211218203e0e9) h2Z))
 (h2U 0x2158151619d0c0d9c51d48d6485cc90448261d590c0490b428986753104242a90a5e1950804d0824198756420313d488a5e1590804cbb2218796542301418612259d508c4101944896753204141e50a61d5908c40b792498756420313c448a5e194d0805070c8869753240140a3121a5d4c8411050c197856340123ba2a25e15908c04ea0a497856420133e6286619d4d0408f9068967853241031c19259e14c8500d8062968754201332c187025019051418429003e287) (h2N (h2N (h2N h2Z
 (h2U 0xdc155c105991d59194848cc84300d08921111882884846109106103e00b) h2Z)
 (h2U 0x1945cd5814815d950a10d08c508c4261d950c84238e016987541320775086a1e5490c41fb2218a7952431090e5062a5944d0824112187a952341090c305e29950c842070a1a0521228304520920c406203e0e9) h2Z)
 (h2U 0xc8ec06280e6aaec4702cae8a26844210ad2e84602a3620c32bca1900a8d84352eac84602a3580d3cb2a1900a8d503512ac86420e0cc13c4ab1218831e30330cae86420d00914c32b92180af62432d0ea84620d00614b43a91a00af6182ead1286420e0c3152b449218831e0c380a84484490890a80b003e188) (h2N h2Z
 (h2U 0x8e0e84c06aa8e5026cca8646422130eac8602537510cc3ab201894dc2432f0ac0862537050e04a2122220c22610a412118403e06a) h2Z))))
 (h2U 0x28322b92b11c0b824139b9ac0c1ab1a090843b2ca08118dc84330cae84620361824c32ba10098a46032d0ae86420361444b42ba01098a45032ad0e86420285244b2c3a11880a14892cb0e842061b120cc3ab210980b630530eac842062d4c0cbac3211880b928930aec842602c0a14c2bb210818ab282f0cb28462035c9243ab4a09180a0244f0cb28042627090cabc3219080b91912b0ec824602c0614ac3b209018ab182ed0b28642035c5442bb4a10980a0144ed0b28402627050bb2c49a1080a00d0ead1264820280323b2c4a109806b0c4ecb12842061a430e02a112122823003e346) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x328329302a1aba3892192990a084c3b2a190850bc0330eac462093cc30d10909122113085209091218103e04a) h2Z)
 (h2U 0x10430235657435847847654321621098765432017b290661d590c841eca2279865243017b2505e615890c41ec92278965423017b2305e255908c41ec8a2c0944244442842c214818403e0c9) h2Z)
 (h2U 0xaec8ae300c8e660e2cca8a86624844210d2ae4806299241434ab9180a29090352cea486029918254b3a9188229060330cea86240bc8a15432ba19082f72492d0ea86240bdc615342ba19082f214982288444520888c406103e108) (h2N h2Z
 (h2U 0x1d5814995cc150ce1d49d8d084508429e1948d0424c282a876542103882a069da14850c254a42a768512403950905e9618c49025394298657132049442861d65848c1207861c11406224226088c0c80c803e0e9) h2Z))
 (h2U 0x50647535716430571268478356234112069875340123f710625d9490c40de30489765341022dec061e594d0048f1281968572431036689261d590c048882217968542310374511e5a15084c0b694279685430122d2505a5d6090c40b8924896574213034e48a25d590c048a092176985421303c0309da6150c048ef0c1689572413035628a1e5590c048b18a1865974231030a1921965d084c087862856974310221c187015109090a12818803e267) (h2N (h2N (h2N h2Z
 (h2U 0x80aa66ce88aed04e66ca282442112eca2806545a20d43ab02118cfe44334eca642813fc30e02a2122212308520910c094203e06a) h2Z)
 (h2U 0x26604353760544763867554311221097865432018eaa0661d950c40a2e2218a765243108e050a29d94c5009f6121c0942248441620920c20a203e089) h2Z)
 (h2U 0x3b1bab302a1833a12392a9c0a29910884b2c3a19083864492caf064280dfd113cb42a109832d284f2d0a84206b90a0c4bab190a023224512eac642089e090cb3c29a0813881830f2ac64208a5450c3b4a992083420c90eb2c84260a5c3143acb190822640c380641450850c412418403e168) (h2N h2Z
 (h2U 0x620aa048c8e8ceae248c4a2646212d0ea0246933a20c533a9a010ccf28350ace2608533030e04a0524214308502908980c403e06a) h2Z)))
 (h2U 0x1c0958150c19145cdd514dc61d88c5084825e194c9040d9e0297865324013678065d5a0d0840c2c22975683420130b0865e1950c840d92829786543201364a065da150c840aea4297685432012ba905e61950c840d89827986543201362605e5a150c840d19427968543201346506259d4d08407a92289675342011ea4861e5950c840bd8a287965432012f62861da550c840a906287695432012a418682490890c41140c403e247) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x10c0a8c80ca6aceeac48a6264224112eca0248741210d4b3a8189251948314eca2468144430e02a11242223045108c0c094203e06a) h2Z)
 (h2U 0x19d1415d919d4c1d88951084c84c426195cc50821ee02975682140387288625d9508c061218168975243107f63099e560c4812010a1a2122220c24608a412412203e0a9) h2Z)
 (h2U 0x1bb2abb183193a83b141b2a1a090920842cb3a109833990550aec86240cfd8153b4a9920833b48934cea86204960a0c532b9a08133e2432d0ea84602cf862534baa1081b3d1832d0ae64802c18523ad342180927f143806824485108c0c806203e128) (h2N h2Z
 (h2U 0x5026247457635872867443215311097856312048f5086a5d950480e5c141897564132097248aa5d590480e3a921978563241098428aa1d590c8060b861c2142242442608a051419003e0c9) h2Z))
 (h2U 0xa8d080c6e06c84c870ecaae64262a4212ecb04806297e1152b4ba190825e4894acf0846029751244bab21009a5c302f0d4a64802924a254ac31a0092432834d30a4806296c613acd31908225a1830d4b246280964513ac34a188125814380642450604a209806803e148) (h2N (h2N (h2N h2Z
 (h2U 0x19d181501898e1cc50d4d4848430151091111180a904906109106103e00b) h2Z)
 (h2U 0x191d80558481511c8dcd4c4908d441ea1588c41249501a78951240382a9066a15c904c20112287a952413091830a9da550c481fe862c0511218304510640a40a103e0a9) h2Z)
 (h2U 0x3431a302a11c2babcb1c238a9a110884c3b299200b9f88930cea68240e39214c32b9a09038a444f30ac48026e98c0c4b2b92180ae824912eac84206b4090c4bb2a189038918512eca86204c3060c4bab2189035314512eac86204cac50cc2bb11a00a8d0c930cea462808a4314c33a918822710c380681490850c414214803e1a8) (h2N h2Z
 (h2U 0xecce0caeac80a686e2a6482644212cf0a2068539620cc3b2a08194f12834cf0a4028735430e08a0524212310502908940c403e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRLR : E19B.Tree :=
  h2N h2TLRLRL (h2U 0xe60ca80d0e62c8f0a0a86b02e4e46c428420f14ac8426023a40b44baa1098081884d12ea8026414220b3cac2081908d84352eca624802318154bb2a180908b6034f2ca86420229444bd2b20118889503530ac862402211454c2b2189008744334cea628401d8a24d33aa091807828534cea826401bca0cd32b98a1006e24934eac8264012090c3d329a1080861912d4ea846201c46243d32a19080571830aed46824021434343ac9920806d0c934f0a8260414c30e04a10940c80a203e2a6) h2TLRLRR

set_option maxRecDepth 100000 in
private def h2TLRL : E19B.Tree :=
  h2N h2TLRLL (h2U 0x87566150428780537426349752734642831210876954321007310a1da550c8041cc41876594321007308a1d9650c8041cc21985764213004cc0a615d90840c13301859763241005aa12561d9084c011a829587642103046a0615a5d08c4019a44865974123003c90a1965d0480c0f2418567942310066892195e5048c00f222865794120303c885625d8d0840169885987641230046609661d90480c119815869743210066521a165d084c00f142685974210303c505619e50c84019928685794213003c489a15e50840c0f121658973421003a3215a25cc90400e8c4658974213002a3099625d0840c0a8c1658793421003a2a15a1e4c90400e8a4658794213002a289961e50840c0a8a1c114124807003e405) h2TLRLR

set_option maxRecDepth 100000 in
private def h2TLRRLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x4c8e60a8c6468f0ec268aa4242150cea602493e580cabc30a0194f8442d52ea086253a8c0e04a1124220a824a0508920a803e06a) h2Z)
 (h2U 0x2ce86c0a8ec6ea408a7304eca684422130cea68402cca12543b29920839644930cea68240d711144bb2918a03ab304f30ca46028ebcc0c4bb292018a3724512eca480269e890c3cb2a1081bac1832f0ca46802d545243cb2a10983541450f2ca84206af450cc33a9a0812a50c380688488884c214814403e188) h2Z)
 (h2U 0xecb00a8cd06a02ec8ae870e42684642130cea68402a3a80cbb429a10828d88350eac84620a3180d3c32a118828b50334ace84620a289143b2d12180a892430cf4a6842092c61433d2a1180a1a1834b0d226840a205152c3492188287142ead3082460a18313b2cc21180a5c0c380a484244888a0c415003e188) (h2N (h2N h2Z
 (h2U 0xcdd5819515994d508c45088430150492110614310510884a10c403e00b) h2Z)
 (h2U 0x26573374605447568132453612210a7865132048f0a069e194c850216a22987562410383e885ea1588c50229922879563420190628661d950c40a19061c0940648428610940c20c203e0c9) h2Z))
 (h2U 0x754263467560543045215676341312270978654321039b805e61950c840e25016857a321402fb08995e28d08407c42197a5634210388a065629cc9040bea44975a8341201f0905e6958d0840e69815967a234102fa491e5a290c4807c121869a7231402fa3095a6a10c8407c0c16589a43210342191e16a50c480d0862685a943120310186424506048c0a40a803e1e7) (h2N (h2N (h2N h2Z
 (h2U 0x241bb02a02932a43b129098a1188602a0922228310508920c106103e00a) h2Z)
 (h2U 0x11018981515cd91d4dd894c844c841e259490c4223c8279685423017de505e596108c0622921786594231088828a1d9650480e200a1685794231080a189d96250480e21061c03412284286048c0c40c403e0e9) h2Z)
 (h2U 0xaac64e60ace440aecec8e862864822130cae46820d7f00cbb42a10983264852cf0a86402c8d20cb3ac120983574452ecb068402c3910bcc32a1900a48302f2d0a48602c60a0bcb2c19200b3f242ed12a84620d20613b44aa1180aee182ed0b246820cf0513b42c91a00af514340a42450850c414406403e188) (h2N h2Z
 (h2U 0x85810cd61c1512055e0d950d848841e259484d022cc21978654231098ca065e194850c23522189765342108e0505e6194850c1ee12178965324107a6305e259484d01e1061c0942248442620920c20a203e0e9) h2Z)))
 (h2U 0x1d151d854191d4d499c14d209844c88c425a1d4c90407860498657432101df0a25d96108c407642487965310241dca061da54c4108772426a975320141d4605a9e54c81047514269875304211ca4922595cc81047312289567320141cc4855aa1cd0804768a856978412031d02855a29cd08407686856798412301d018a88482882c21180c403e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xec0a0ae686cec6ace462a88244212f0ca6024939620d4bb288211d0f28314eac602853e490e08a0920a18302502910c806803e06a) h2Z)
 (h2U 0x19d01d4994d19c149d14c4c90c8441ea1584900df750176895214037ef10669d60904c1f812268a75431207ec309e165908c41fa862c0524212304490620a80a103e0a9) h2Z)
 (h2U 0x33a302a023123a9ab9b11c38a91908844b3aa1900a8b84952eca48206af140d4bb29a0812fe442f52ca68420c1cc23d4b2a189030530514cea46280c30a144d32a190826a148f52ac84062bb0513c4ab1180a2f214352aec84260c2c314d33aa1081b0a0c380a80c88620910940d003e168) (h2N h2Z
 (h2U 0x1d581d595cc150cd15dd18d084488429e194c90424d282a876524103808a069da14490c24a242a867512304950906299d44c9025794298657132048a02861d6584c81200861c11406224226088c0c40d003e0e9) h2Z))
 (h2U 0x1594191cdd814910e1854de249cc8c5048225d94d0840fdc288697542031414a0a19e5508c0505244968753240122089259e14c810488222689754203140a609a25d50804d03981687954230140a511a1e550840d039416987542310206491a5e15084c08192269875421031e04861e594d0408e18a8769854203123e289da6150804cc30a187695340123861a1da25508c048f864768954210330c18700d10909109840d003e247) (h2N (h2N (h2N h2Z
 (h2U 0x1201a31b82b1b2c39a32898a110854b3a8921851728350eca8640340090c34ba90a185171832f0ca6840340050e01a0922228310508920c106203e08a) h2Z)
 (h2U 0x64750540365528674586721313241067985231048170869e61484d01fba2267a95342108f830a1ea550c8063d8c178a651324088028a62994c8412010a1a0524224301508940c406403e0c9) h2Z)
 (h2U 0xe0acc0a80a8682caece6b0e42684642130cea84602e5e80cbac32190839388350eca48602e5d80d3c2b1a10839350334ace64820dac914bab521900b0b2432b0ec86240d2c614ad3b11a00a501834d2b082640d0451534ac19200aea142ecb3028640d04313b2cc11a00aea0c380a424284888c0c814803e188) (h2N h2Z
 (h2U 0x33818b3aa032aa338928a19211882cbc312180cd684352eca4286134180e04a0522228248444640920c103e04a) h2Z))))
 (h2U 0x28310b81ba32c31a213b2841b93b289a10884c3b29a1080b4c0930eca682402cf014c3b29a0810b3c0312eca862402ca8144bb2a18810b2a0312eca46820252224c33aa190806288530cea8640218a20d3cab218900b25054f2ac862042c940d3cab11a080944494d0ae86420189115342ba1900862442f50ca86420200a13d432a1900880282d50ae864202a0913542ba19008a8243314ea864202a0614c53aa19008a8183314ac86420200514c52b21900880142d52b04862023c322c4bd1a09005c0c4b12f46820417030c88860c212818403e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x182029aa3b23b2b39aa109891085433aa091850448314cea684213f460e08a0924221310508888a412103e04a) h2Z)
 (h2U 0x1810c184818555150de09d4850cc842a259448d01e5a82a96752134079490a9da550c805e4a418a7954130279050625a9450c81da862c0940a28310450610640a103e0a9) h2Z)
 (h2U 0xec2ac8ae0a8a4e2c06c870ae46862420f2d0a48026b6a20d4ab391820a75445350ca86402b78c2534c2a1180a2b188d314a46082ae061434d29a00929e1832f0ca84620a4c5253cb2a18902601452ed0a846208f8324bb42918a02190c581281490510940a412103e148) (h2N (h2N h2Z
 (h2U 0x15814109cd5a189d0d4848c45030451090910a10b01504940c414403e00b) h2Z)
 (h2U 0x194151159c14dd99c91cc884d0c84429d96104c821d222a75681340293688625d944900e291816897512430816309a255c4c902460a26785914302944285a15e4490c1e9062a0522220c24610a412213003e0e9) h2Z))
 (h2U 0xdd958115d491a014d89ca10e118850c4425da15040c8c7442967854012331d1065d961040c8c7422967584012331d0869da150c840c7248a67854230131c9129d9610c840c7228a67584230131c892a5d94c5080bf94489765320142fe506a5d58c5080bf92489756320142fe4869e594d0408bf8c887965302412fe30a9e558d0408bf8a887956302412fe28b08508908c094087003e207) (h2N (h2N (h2N h2Z
 (h2U 0xa6c0a804e6ace866e2c684a4282130eca04287370c0cc32b901a0d042432f0ca6408347460cb3ac08211cec1432caf04680336830e01a0524222428620a091214803e0aa) h2Z)
 (h2U 0x8580d4da1c1515d04e1d114d84884261d94d0481e8422a8765431208c288a5e1584c8122c22179685231048ca50625d590c805de121796852341089018a5da150c40a21061c0942240c50620920c10a403e0e9) h2Z)
 (h2U 0xc90b0cc0a880ea64ceb068e6424262130eca86420e0b014c3b2a1908381c0330cea846209f210d43b29218827c44334eca64802bf0c0c533a91a00afc2832d0ea86420df461453b2a19082d618350eca46802bc450cc33a99200af10c344242448610a412212203e148) (h2N h2Z
 (h2U 0x63476054047355372872653241211097685241039889066159c8d00652a21798654213098860a2595cc9042529228697541230932309a1e545080e4c8c1879564123081a289e61584c812590a19758631240964189e16585080e06861c0540644450848c114814803e149) h2Z)))
 (h2U 0x56360715746304716243588376421231098657341202d90a2a19d4c4108b1a42a6875401232e09069e158c40908fa218a956314202cc612699d4c904093144a87654120324a5061a5d50c804910c886a75403121d23125a1d5084c0848c2a6957341022ae2a25a95cc9040a10a4a6785340121d01a295e1908c047d0649578632014242187024818a0c214812203e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xa286c0a804eca90ec6c4862a46212f0ca6480333a10cc3b2a1180cff2432f0ca6480335050e08a0920a28310508904c406203e06a) h2Z)
 (h2U 0x19814c1514d2199d0dd150c8484482615d88c41212b01a86573412084888a5d5a0c481211a2197658413027ba2865d5a10c84207862c1144220c24508940c112803e0a9) h2Z)
 (h2U 0x3022830a02a213b0ab9b41ba1189a90844ab392009b2584352aec86402a31123d4329920832e308f50ca64280cb4c14b542a1018a2e1852cf4a64208b1460cbd32a1900b22149350ac84062be45154c2b12009af21430ed2a64082bd0314d342a1009a4a0c380a48444602a20a812803e168) (h2N h2Z
 (h2U 0x560506545472634788627431223110986573142097908aa159c4d00a5e2218a7653120496e606699d44c9025b9429875643102952286a15d8d048254862c0942248441620a092412403e0c9) h2Z))
 (h2U 0x39282b0ab139b0390b9a29220991a084b2bc2188121c84350eca4628086d8153c3291a0821b5090ed2a46280868a13cb2c1a09021924514ad28420686090c33ca91a0821a188ed2b0684208645242d34a1009a18143822824824828c0c806803e128) (h2N (h2N (h2N h2Z
 (h2U 0x1d40d89409991591144c84c904300d0490514214310508908c406103e00b) h2Z)
 (h2U 0x19c1511d940dc59589099c94d0c8442a195c850c1eaa22a7568134028ce88625d944900e36181689751423079c309a1d6448d02410a267859134028d2285a15e4508c215862a0522220c24608a412413003e0e9) h2Z)
 (h2U 0x60a084ec2eac8662cb10e8c8a2464214f0ac86420e3cc24c3b2a189038f30530eca68204de0c0d43b2990a039628530cea68204b08a0cc3ab11a0839624950cae86024b0890d3c32918a03961852d0ea86204b0860cbc2b192083961494d0ae68024b0850cc3b29a08132f0c380688488888c214822203e188) (h2N h2Z
 (h2U 0xecae064eac80c42ce88a6424682130cea0648339620d4bab01a10ce62434ed0a0246938c30e10a0920a14302502910a40b003e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRRLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x84c6e20a8a0248eecaa2c684642150eca6240940180cb43a88121cf4442af4d0024693c050e08a0924220a844a06089406203e06a) h2Z)
 (h2U 0x8ccaec0a6806c82ae64e433064a2248130cea86240cde11543b2a190833744930eca68024eb4c0cc33aa18093ad28330eca86204ccc90d343aa19083b21892cf0a86240ec8614b43aa18813af1832d0ea84620dcc525343a920983731452f0ca86024d9050cb3c2921883730c94cf0a84260dcc314bb429a0093640c3806824888a0c094824803e1c8) h2Z)
 (h2U 0x302982a022b1b23aabb1141b90a190884c33aa18812c0c0330eac86024a9e10d433a92180abf489350ca48062ad8c14bd32a19082b8188d52ea86240aec613c4b291a00a3b148f50ca4620891850bc35291a00a8f0c941248448620a211114103e128) (h2N (h2N h2Z
 (h2U 0x191d919c415950d14c94c84842824818850a1812844828c0c814803e00b) h2Z)
 (h2U 0x1a0d411a0c115c9d19d8d50c944844261d9504c0a4f281986754231093a889e5a148c5023d1428967543201876506259d508c421e92297685341029323061da548c5022c862c0942241450842c412418403e0e9) h2Z))
 (h2U 0x161859d500d895d1d8c1e05550c8d0848425e1590c084f148196857241303c108a5a15cd0084ef421a7865341203b690699d60d004899a21798654321036c6129e5950c840b39818a6754231021451269d948c500d1942a9675431201fa5062595d08c40c91249a756231402b448aa595cd0048a192186975234103643129a1d50c048858c196578234102f619295da08c500828629876534021208187025088a0c41410a803e247) (h2N (h2N (h2N h2Z
 (h2U 0xcac2806c0a8ace26e88264a6442134cea824073e4a0cc32ba1180cee24350aec246093e030e02a2111214308502940c20a203e06a) h2Z)
 (h2U 0x7653670476054347357214315122607a586243108ba509e561848c122e141796851340276e305e196448c11f10a1685974231089a189a55e04d00a21861c0344222428504940c412403e0c9) h2Z)
 (h2U 0x29331ba82a22b1bb3c1c3a1218891083cc329209836f9052f0ca84620daa40cbb429920830788352eca84620dcd80d4bb29a09032644552eca68420aa510cd3b291a0830f243530ea86402ad060d3c2b092183671454f0ac64802cf450c533a9a1082f70c382288424520910c414203e168) (h2N h2Z
 (h2U 0x181411d48d19d5d19a1c5094cc4842a19d5048c263a42a876521403984606a15d848c1231121968753124090c30a99e150840e370c1a78654321094e28a9e1944900dfc8a197685412307a818a9da150480e18861c0340a42450608a411414803e129) h2Z)))
 (h2U 0x6054053470743656275454387631322110976853240128381261d94d080481428876a53014228090a61d58c41089fa22987564201327c885e259500c487e9846987530124226605e9a150c0489e9488a756341022784a165e18c48109d921679a53204127430a1e958c81049a8a2789653102427028681490882c414406403e1a7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x32a32b81b080b2a43a0a1911a90852b43a1081ccb442f30ca2604944c90e02a09242143104906086086403e04a) h2Z)
 (h2U 0x756573054305462765763231414210798561243081b209e5a150840e02141786953421081630a5da14d0409f40c197658432017e02861965cc841203061c0344222428510940c212203e0c9) h2Z)
 (h2U 0xc4ac0a8a82ce0ae62e86ce42866442112cea24680a728144b3a91a0822aa030eb2c648208a620d34ab891a029c5054d2ae468208a940d2bb49920822944312cea84602c70a0cd32b99200af72430d4ea64802bdc60d34aba1180b1c14381248428620920c206203e148) (h2N h2Z
 (h2U 0x19180d5c188d1914de095c8d450448261d58c481259a217a96514320974609ea59490c065c9817a865234108dc509e29588d042080a278a56431027ac285e259448d0224062c0542242441608a20980d003e0e9) h2Z))
 (h2U 0x736457760543024613754691852511320987654321042b80659e150c480bac2296785430212e70869a1d50c840baa24a6875432012e68865e1950c48100181976853412040050661d950c840b712196785324104223129a1d4c8501088c296875432104083061a9d50c840ca8a496a753412032a28a5e194d0480c60a1867a53421032a19259e950c480ca8629768543120318186824888a0c094824803e227) (h2N (h2N (h2N h2Z
 (h2U 0x1891818d80c95151450c48d484300d10911111422504446089406103e00b) h2Z)
 (h2U 0x26074054456371672763135423120a86574312090888a255d8d040a4194197685431027c43065d960d0409f20a1685974321089818a5961d0c409e1061c0344222428520920c112403e0c9) h2Z)
 (h2U 0xc86e8cc0a80ae868eb04506ca642422130eca84602dde22543b2918a0399484f30ca48260e78c13cc2b2180937930312eac46208d6c90bc4b299200afc1890f2ca84260e246143cb2a1081b6218312eac46820d485243cab21081a7314312cea46820978324c2bb190822ee0c380688488844c114814803e188) (h2N h2Z
 (h2U 0x12983a820baa3b3933289a190904c3b28109a4db2832f0ca4026936c60d10911112113085209091098403e04a) h2Z))))
 (h2U 0xae4cc0a90ec62a084ea668d0512a426824212ed0a8264036620cc33a992080d884930aec8462027610d43b2a19080d651150eca8604233540d43b2a19080a145150eac862041b110c53b2a09900da30912eca82460348c1453b2a01098c430334cea6248031ca154b3aa09018c628330ace648202e89254b2b989200ae24512ace860422a890cbc329a1080cf1912ed0a842603046153c32a09810c01832f0ac684201e85453c2b18a100b21494f0ac624801cc5153c32a018907214330cea86240254344bb42990a00660c52ed0a8064219430e02a112418824403e326) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xb1ba1882a1b22b93231aa909084b3c2a0091d0288330cae420693d030e04a11242113104848a0c08c403e04a) h2Z)
 (h2U 0x6645026460534753185754233211098765431207b380a9e1590c481eaa2298756431027b088625d944d009eb12187965314027ac285a61d4c9041de862a2122220c24610a412218203e0c9) h2Z)
 (h2U 0x8ecaaf0c0c6e8c0ea6a86a86624244210b2ce480629a64142cb39180a26690352aec46208bb980d3b4a92180a6848934cea64280bb0a1434ba91a00af11892d50a46280bc0615342ba19082eb14982282450520888c406103e108) (h2N h2Z
 (h2U 0x3530654720876167475321541432097586342019365065d5a0c90064d921a57863241093630a95da0d08424d8a2a6587143207aa18a559e050c09ea861a2120622428604a412422403e0c9) h2Z))
 (h2U 0x181cd09919d498150ca14dd61c54c904421da550c840fdc4889765320413f2c0a1e594c9004fca8498756342102668a259d60c90408fa24976583214023e889e5a15080c4b594279685421033705062595d080c4b19228965742103360485da61508c04b58c476985420133703061a55d08c04b18a486957420133602861965cd08409906885697324102041921965cc85008106276598421031de18700d049050c12818803e247) (h2N (h2N (h2N h2Z
 (h2U 0x13b181aa02a2b1c0bb2b1a0921084c33aa180951d84314eca642813f490e02a1121228310490890c10c103e04a) h2Z)
 (h2U 0x366025605447375345862415231210a7865421038e4a069a1d484d0237242a7685134028de905aa1d450c823894289765132407be48a1e9588500e360a19687514230802189e1a544d00a07861c09406414486108c0c80c403e109) h2Z)
 (h2U 0x30a468eac1060a8b0e8c4c6ec862442112eca84620e162144bb2a11882b988312eac84620af610d4bb29218838548552eca48620ae520d4bab121882bd442f34ac86420e3cc0c54ab219082e4242f34ca648208c460d3c2b219082210c381284490620a20a20a203e148) (h2N h2Z
 (h2U 0x3029009b0a02bb29b20a1aa119084bc2b10a184ccc0314eca8624132e80c828a1091812844906209806103e04a) h2Z)))
 (h2U 0x526605430275546376784282733412110879563412034120a1e558d0480cec81978563412029f086a5d94d0840d0304a97653421033ac06a1d94d0840a7a41a97654312030650a259d50c8048b941897563421032a492a595cd0048c6121a79653412032a30a1a5d4d0408c60c187956432103062929a55d0c0848b8a1987654321027218704510888a411118803e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x4c80aca906a8f08e4a8626244214f2ca2804745c60e04a2122221302520920c212103e02a) h2Z)
 (h2U 0x6505450163682758467212413312409856731402874886299d5048c20e14269785423017d2305a5d6108c06190a167589423108561899d6604c811e5061a0324222428620a092412403e0c9) h2Z)
 (h2U 0xc20a8e0c824a30c686ed04eaa84664212ed0a86420cdf00cc3ab218903364452acf064802cd510cc3b2a19082e730530eca864028d4c0cc33aa1180b1328330eca86420c98914c3b2a1900b112432d0ea48602c4c60cbc329a1083261452f0ca68402c4450cbb42a1900a360c344244442848c214824403e188) (h2N h2Z
 (h2U 0x18c150119cd5d99d160dc95084c844261d94c850262601978652134087488625d94d08423b94189765324109604861e594d08425b0c18796542310848285a25d4850c1f4061a1124221424620a112418203e0e9) h2Z))
 (h2U 0x302883b1281a3b39222b1c3aa19099084c2b3909a0240a0512ace648208f280c3b2ca19082488434d0ea8642093940d2bcb2118824d4832f0ca24860930c13d4b292180a453034eb2c8246092ca13d34aa1180a432832d0ae8462092850cb2c3921882490c381248448610888980c403e168) (h2N (h2N (h2N h2Z
 (h2U 0x19598c1511599cc54c908c84430250892108588288484510910c103e00b) h2Z)
 (h2U 0x76603576840543463573143251221078956134208b320a5e1948500e16a8179658243018184866195d0c842410a28765942103792285e15a48d04225062c1144220c246048c0c40c403e0c9) h2Z)
 (h2U 0x3aaa3b302a1831939baa2c391a1090884c33a992083a5a034d0ea68402e6540d2b3c11a00b27442f2d0a64280dd4a13cb42a1900b1028312cae46280c989144b2b9a100a75242ed30a62480dbc614b3c291a00b0c1832f0ac24680d24514bc3291a00a551430ed2a84260d203143b4aa1900b470c380a42450850c212219003e1a8) (h2N h2Z
 (h2U 0x2bb31a81a18392b2a0a18a13108543ab209904f0c02f30ca682413a280c828910c1882844846209206103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRRL : E19B.Tree :=
  h2N h2TLRRLL (h2U 0x32a42329820bb2a9c12383b1943ab1891084c3b2a190806cc0330eca864201ae444c3b2a19080699032ed0a642801a92153ac3208118684832ecb0648201a91253ab42090186844312eca64820138c244bab190a004e304f50ca84206118c0c4abb20918066284f2b0c80642164a0c4ab3a0990066248f2ad08046216490c34ba9a10805e1910d2ea6428018861434baa10818581830d2ae6824017854434ab992080621490d2ae8402616050cc2bb1a1080510d130aec8620411430d108890898429003e2c6) h2TLRRLR

set_option maxRecDepth 100000 in
private def h2TLRRRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x301aa1b382a2b9b3b222989091084b3ac20109cf744312cea862053b0a0b4c2b882194e9242f0b2c248073e830e02a1120622430620920c20a203e08a) h2Z)
 (h2U 0x280ab02b2293b433a1a49c3a189118844b3a91a0837784330cea68240ec5214bb42a1900ba948330cea68240d69114c33a9a1082c044312eca84602ed0c0c4bb29a100adf24330eca64820ecc614c3b2a1900baa18312eca48620df05144bb292180ad814330cea86420b30314c33aa1900aba0c3812814888a0c214814403e1a8) h2Z)
 (h2U 0x10bb02182a2b3989ba3243aa9a109084bb429920827288330aec68240a761144abb1a10826b84352eca84620ab580d4ab3920982ac44552aec68420aad10cd43291a082a63032d0ea84620a7860cd432891a028a145530ac468029fc50c533a9a1082180c382288484520910a112803e168) (h2N (h2N h2Z
 (h2U 0x18c118c150d91c9504d5948484302510911106113084a0884c10c403e00b) h2Z)
 (h2U 0x630544026378655674263512432110a86574321087488aa159d0c806332218a76523104930606299d4c85024d14268759123048ac285a15e44c9022f862a1120a20c24608a412413003e0c9) h2Z))
 (h2U 0x604503754046375754362568427213121098756430213850a25da14c9040ca244976853214035c90a5a1d500c84a4a2498576410322b688a61d590408ca32217a86530214300605a5e14c8500e8142796853104239a489e6194c4090be121679853421035a3219e614c9040c80c468975342012a82a15a61d04c08bc8a465a784120327828682482882c214807003e1e7) (h2N (h2N (h2N h2Z
 (h2U 0xc40c0a8cae864ea4eca68262842112eca4086341280c4b2b98a0151c2432b0ce4208746830e04911142113105028a0c114403e06a) h2Z)
 (h2U 0x66012705454376524713513234210a7856413028a8a069d61908c0629a4189576143207fe509e55a0508c2249229765814320856289e59604900e090a19658714320898189a55e04900e0a061c05406244246088c0c40d003e109) h2Z)
 (h2U 0xac4c6ec0a860e4a4ead068e6284822130cea68204d9700cc3b2a1900b5684950cea68042d59114d432a1188362308f4d0a48260d88a14b3c29a08134f1830f2ca46820cf85253b4a990a033e0c544241448610a412212103e108) (h2N h2Z
 (h2U 0x1841501189d8d5491a05cd50c8c844261d950c84263e0197865321408cc88625d950c8423b141897654321086c4861e5950c842368c18796543210840285a25d5084c1f1861a0922228422610a412218203e0e9) h2Z)))
 (h2U 0x16507534753660542583728634423121097865420132211065d9610c4088fc2897658420132510869e15904c08962848a6753014225650a25d590c80495128a86574123025248a1a5d4c9040860c486a753104220030a1e9590c4088e8a8a68574132024c2921e559008c48b8a296587324011e819255a1d084c07306298675412031ec187015049209211818103e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xe40c2ee6a60e2aca8662a884c42150eca8420744580cb2c3a0109ccc4430b4ec2804739050e08a2121220a824a06209206203e06a) h2Z)
 (h2U 0x1018d5404d0d9d49d9c9098d504842a195c4c901ffa228a576231047f2505e95a0d0481f29227a658314027b8486619d448c11ff0c1796581432079c289e19644d009fb0a1c0342221424608a20c807003e0e9) h2Z)
 (h2U 0xc04a0ea40a8a84ec6ec90ca48626242112eca86042c528144abb1a010b0e84512ace48026c4610d4abb21900a5d448f50ca46820c4cc24b452990822b31832f0ac68402c285244d2b218092ec14312cea86240bb4313c2cb12081a450c382248444602a08a812803e148) (h2N h2Z
 (h2U 0x43075075652376647634132524110976851340294e9066159c8d00657221895762431095c509e596050c82539229768514230914309e5a144900e568c1976581423095a289e59604900e450a1c0540622428620a10c407003e109) h2Z))
 (h2U 0x50365056724754364168389271431212098756342013d90a25da14c81050824297856302413d088a5e1590804cf6a217896542301412611e2594c84110618189675324013fc51261d94c81050194298756423102a249261d59080c4ea92298756420133c84861a5d4d0085070c8869753240140e3125e158d0084db8a8978564231033e2925e1590804cfc8a197685341023b61a259e14c9004a086496785320412c618b025109051058429003e267) (h2N (h2N (h2N h2Z
 (h2U 0x940c554981919190d50c488428248888308988282488884a40b003e00b) h2Z)
 (h2U 0x1995d81481590dc921d050d48c844261d94490c240e02a8765432108ce88a61d9504c0a1ca2189675423018ee50625d9450c0a1692169785432107f6189a1e548c411db061a2120622428608a412418203e0e9) h2Z)
 (h2U 0xc08ac06a0830e6e8aace6e2c264484210aed248260d161153acb1218834548950eca46028d98c0bc2d321018b0a284f4b2c68204944a0cac3521180b0a1490b4d26802494450bb2cc11a00afd0c94ad1246082bf4313b2d49a08133d0c3806824505048c0940c803e148) (h2N h2Z
 (h2U 0x2102a839a30b93b3a98b29a19108602a09222283085088c0c106103e00a) h2Z))))
 (h2U 0xc02a9012ac0ac84eb0e644e8c670e24682210f2ca684202e64143cb29a1008b99030ed2a684202e62143b4a9a1008b98834f0ca648201f9424bc2b1a1080665052f0ac6840219940d3b429920807e4892eb0c68420199214bac31a1008664832ecb0648202f51253b2c218900a74454ecb08620429d10c4bab2190809530512eac86402254c0c4abb2190809528512aec86402254a0c4b2b9a1080b124512cae684022c490b3cac11a08079148ed2b068240124513b4ac1a081049142ceb30468201e4323b2cc1a0900490c4ecb306820412430e08a090c1880c803e326) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xce0c0a8ec8a8c6ae26864a62442112eca6408342680c53ab1a100d072432cb0e684033c030e0290912218308502890c115003e06a) h2Z)
 (h2U 0x18150590ddc95914e1d8dd5088c44261d948c411e6a21897651320479a4861e594c4811e68a1c0944244441610a40c206203e069) h2Z)
 (h2U 0xc06a0c820a868aec4ce30e6a4286a42112cae48062b9611543b2a11882b244950eca84260a55113d342a1180ae328914cea84206b90a0d33caa1009a9e18352eac6402892850c3ad311a00aaf0c952b0c48062b0c313cad3118822d20c380642450620920c112803e148) (h2N h2Z
 (h2U 0x6705404267564638287315342321109875623401874885ea1944c8123d9418a76542130946489ea15848c120f92187a56213408a8289a61d490c05f1061a2120624424610a412118403e0c9) h2Z))
 (h2U 0x746540573758660543582748632321211087956431203e72065e158c8500fac2297856431203a5086a5d94d0480f9b01a8765231403ea90aa1d94d0480e9241986752431032e512299d50c084a5141986572431032a492a595cd0048a4121a68754231032a3121a5d50c048a40c1a68574231032e2925a95cd0084a50a19658734210342192619d4c8500f80629867543021310187025088a0a411418203e227) (h2N (h2N (h2N h2Z
 (h2U 0xac04a0a8caeaed0e6862462428112cea0486348180cabb420118cf8442ecb300248748830e08a2120612282488520910d003e06a) h2Z)
 (h2U 0x5050536567241763487214322431098657431208d108a259d45080e1c1418a576314208c448a2995cc48121792197865231048c63069e15884d02290a29875634102882286615d8d0409dc861c03412484486209091218803e109) h2Z)
 (h2U 0x3a2b30ba83292ba181aa43391892118854bb29188235350350eca48602cfd1254bab2188127044334eca46280e24c14534a9a10837028914d2a68240e20a1543ab190a030a14514eca84206c8850d42cb1a1082590c912b4c86042bfc31542cb218092eb0c380a80c84620920940d003e168) (h2N h2Z
 (h2U 0x160546750246563798374435223110978651432093d08a9e19504c0a4f221a69754321099430a1a5d4d0806650c1a7965213408f228a1e59448c123c8a1a6875324108e018a5a1d48d00638061c0940648448604a212818403e109) h2Z)))
 (h2U 0x73654735620583660543745267121421098765432102f98061e5950c8407cc817586a231402f70899d628d084082421a9756431201f2c06616988d040bda44957a834120208905e6298904c0bc142596a834210222505e61a88c500bd1225a679432102f2485626988d040bd0c486a97431202f2305625a890c40bc0a47698a34120222286824505048c0c406803e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xe0aca80a8c6c90e8486a264224112cea8640345a80c4bb289021d122430f4ca240873b850e0890914211310504904c414403e06a) h2Z)
 (h2U 0x55061604547365834671412332210a87651342083ca0aa1d588d00617281a867523104860906295d88c411f71418a5673214081848a6195c4c902158a2c09422214216208a0c20d003e0c9) h2Z)
 (h2U 0x20a6e68cea4eac80e8cd02686a4422112cea68402cca80d3c328a1182d15054f0ca486028dd40cab3c0a1183314452caf046802c0910c4b3aa1900b2e28312eac86240c989144bab21900aa92432cf0a46802c1c60cbc2b1a0903191452f0ca68402a4450c3acb21900a290c384244442848c212219003e188) (h2N h2Z
 (h2U 0x141591409d15991ce0dc8d08448c41e6194c490261c4197865321408e4a0661d94c490220a2189765342108fa505e6194c490213921789654123083c28661d950c84201861c0942248422620920c10c403e0e9) h2Z))
 (h2U 0x8caec0eaa4f0c6082eeca6a8426864210ad2e682408c2214b2bc12018a348454b2ce864208c142533ac21180a34449530ca4802689cc0bcb42a1081a2728314cae642088cc90bacc319200a181894b12c46082860613ad4b2188121e183806824906049205407003e148) (h2N (h2N (h2N h2Z
 (h2U 0x9541cc1890d994514d0c848428249088308984284484884980c803e00b) h2Z)
 (h2U 0x60450350564563347676432114221068759421039150869e254904c2452427a6591423083248a1aa550480e0c8c165a973421091618a295e50c80645861a1120a283015208a0a20a403e0c9) h2Z)
 (h2U 0x60a0ec90a68ec2b2c85026e82a4642130cea48620e92225342b920983a44452f0ca86204e80c0cc3b29218838c28950cea86024d6ca0cc3ab1218839924930cae860249dc90d3c32920983991854d0ea862049dc60d3c2b1209838c1452d0ae86204d6c50cc3b29a10832a0c94f0ac68240ca8314bc32a18813020c380681490850c414224803e1c8) (h2N h2Z
 (h2U 0x2b1903b33a2aa3b1a22899091884c3b2a0190ce548330eac806433a510c4bb2a0118ceb28312eac804633b090e08a0520628424620a08c206803e08a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRRRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3123b0828b82b2a2132a0991990833c4a9a100d028832f0ca4680339d10e02a11242123104906046206203e04a) h2Z)
 (h2U 0x15772506545260534763342134210a78652341077f80a61d58c9005dfe01689573214076d08aa61d48c411db241a11212283045208a0908c203e089) h2Z)
 (h2U 0xc0a40aec0a8a6e8cc82f04e88266442112eca86240b3e8144abb21810aaa84512ace860249f210d4b429a100aca48952aec68402a6d124b3d2990822c618352eac64028b1050bd2cb12180a3d0c952b0c4608290c313cad312081a1e0c384242448602a08a812803e148) (h2N (h2N h2Z
 (h2U 0x18c0d154d81519c5590c84908430150892110612310510884a10c403e00b) h2Z)
 (h2U 0x74515706234760453762123432510687953140288d1069e164d0482232227a6953412088c50a1a964c500a230a165a874312094218a695e104c0a50861a2120a12301520920940c403e0c9) h2Z))
 (h2U 0x2098151604d9c1e4c98d1c95a108d054842a15d904c80f424497568413023ca8929d5a0c4090f4221897564203125860a25d94c8050e598189675340123ba522259d4c8104eb142896573402136e4a22595cc8104ce92289657320143764865a1d4c9004ef0c496875320412d230a5a15cc9004e70a4968573204129628a5a15cc8050ef8a196587340123861a2615d908c4094064985674213023018b015048830c18828803e247) (h2N (h2N (h2N h2Z
 (h2U 0xacc0a804e86c68e8ae86a424262130cea8042747920cc3ab01a10cfe30330eca8260547460e08a0924221421620a111114803e06a) h2Z)
 (h2U 0x15814414dd4c59158a19c90c50c84261d950c8421bc8198765432108c4c06619d4850c23024189657123408c0486619d4508c1db8c1896574132076e286615d90c8421f861c21422224225048a0c215003e0e9) h2Z)
 (h2U 0xc48e6cc0a80ae6450ae6870ca682422150cea86240d7121543ab21188373448f50ca84260de4c13cc2b1180a37830312eac48026b0490c3cb2a109836a1850f2ca84206d8460cc3ab19200b551490f2ac84206ae450cc33a990822900c380688488844c214814403e148) (h2N h2Z
 (h2U 0x1d58d81500d5091cd61d890d884844261d94c500a5ea217968513240876509e5a148c4124f141895674312093a48a25d584900e1e121986754321098630a61d950c842068a28957632410852189e1a5484c1255061c0542240c44860c412418403e129) h2Z)))
 (h2U 0x1161a15080dd950145d5c59d908c844c821a5d4c10849328496a7540213218a0661d5904c08aca24985764103228e889a1e54c090493142697a54012321850625d5904c08a392489576410322b2489daa550c840ac0c876a95402132ae3055a5e0d04088c8a856a87413021d029195e60d00488c868658a7410321d018a41444842c212819003e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xca04c6e20a8e8a4ca8e864a6242134cea2480743ca0d43ab1a100ccf2432caf04608338c30e04a0512218308502940c20a203e06a) h2Z)
 (h2U 0x11811415115d85a0dd0dc4d48c8842295d88c4120db018a67524130820509e961884c120994189675142307ec309e1a5450c0a0c8c189657132407e8289e165848d020c062c0542222421520920c213003e0e9) h2Z)
 (h2U 0xc0a40a80a2cc6e8a8ae2d04e8266424150eca84620ca700cc32b9209832684530eac68420c8e10d433a91a08328483350ca86420c04c0cd3ab21908234242d52ea62480b646134c3aa118822e182f12ca428609305154bb2a11882451434eb2c86420c7c3154b3aa11883060c342242450604a411414403e188) (h2N h2Z
 (h2U 0x141c091994dd11d4e19c50c8548c42619d5084c24ec21a87651423093ca06a19d50c8425c941986754213084a48661d950c8425a8c1987654321083e286a19d4d0841f6061c05422424506209211218203e0e9) h2Z))
 (h2U 0x15909d50dd9c190c1cd919490d44c48842619d48d040f860298675234013e1805d69a108c40e2c8275a684230138b205da16890c40e2c227685a2430138b0866961890c40e2b029a5862430138ac0661a9508c40e2a42986a54230138a90625a9d0c840e2942896a74320138a505aa164d0840f81226a859342013e0485e2a550c840f80c278a95432013e03055e9a50c840e28a257a694320138a286884485108c0c206403e247) (h2N (h2N (h2N h2Z
 (h2U 0x81900d5985d5d51950c8c9044300d1091110a123085209111118103e00b) h2Z)
 (h2U 0x9d80d0d9601515d060d1d50d84884261d94d040a0fa218a675324108ca509e5a1448c12429418a7651240377e4861da54c8411e1061c0944240c48610940c20a203e0a9) h2Z)
 (h2U 0xe682ecc0a80ae86d06a5046ea428642130eca64820ca5225433a990a02ad48530cae64820e1d125432b990a037344514eac86024e40c0c4b2b99200b9524914cae84206e5890c3cb2a10983211850f2ca84206c8060c4bab218902b514512eac86024b6c50cc33aa1180b680c912aec84260ac4314c2bb21081b390c380681484850c214815003e1c8) (h2N h2Z
 (h2U 0x3302902a32a232b92a0919899085433a98a104e1602b50ce6042938090e02a1124212248460608a20c103e04a) h2Z))))
 (h2U 0xc0a80ae860a82ec8e6cacf0651264264242130eca86240387014c3b2a18810e1c0330eca86240282114c3b2a18810a08432ed0a64820381224b43a9a0900cc4852d0ea6820433120cc3ab2118809f44950eca8624026d11543b2a188109b442f52ca68420368c13d4b29a1008da302d2f0a64820344a23543aa18900c1284d50ea86204304a0c53ab192080de248f30ca86420228913cc32a190088a242f12ca86240320613c4b2a18810c8182f12ca682401f0513c4b29a08107c1432f0ca684201dc324bc329a0900760c52f0ca682041d830d089091418828803e326) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc860ac0ae848ecac4ea8642426212f0ac8402742d40c4b3a90a01d0428330eca682053dc60e04a11242214216209211118403e06a) h2Z)
 (h2U 0x1c54194d5909941c5950c90c50c84229d948c411f2d01a8657412307c888a69e148d041f19429a785234017c4505e9a144c901f0862c0920a28310490610940a103e0a9) h2Z)
 (h2U 0xc084082cc0a86e4a502f0eaca62462810ed2a68402aea2243b4aa188127288312aec684029c61254bb292081b01502f50ca84260c00c13d342a10982fc2854f2ca46820bb0524bd32990a02ff1450ed2a48620bcc3253b4a990a02eb0c580a84490608940908c803e148) (h2N h2Z
 (h2U 0x36707246535470762543512312410789651342095120a619d4d040a4bc41a985613402950c069a15cd04824ba22c09422182884a0610a10a103e089) h2Z))
 (h2U 0x1d84d51a18811c414c9d8e11e0c8950c4425e1950c840b8c4297865432012e31065e1590c840b8c2297856432012e3086a1d950c840b8a42a8765432012e2906a1d590c840b8a22a8756432012e288661d950c840fb98298765432013ee606a1d950c84085142a876543201214506a1d590c84085122a8756432012144865e1950c840850c297865432012143065e1590c840850a2978564320121428702508920c414406403e247) (h2N (h2N (h2N h2Z
 (h2U 0xe8c0a8086a4ae86e4ca6c424262130aec04683424a0c4b2b9009a4fe2432ed0a4608341460cb3ac12180cf71432cb0e024873ac30e01a05212284286109091219003e0aa) h2Z)
 (h2U 0x581ce18d5d590114e1d1950c848841e255884d022cc2297865432018f0a05ea159048c1ee12289756413027d8485e255904c09e58a1c09422484416208a0c20c203e0a9) h2Z)
 (h2U 0xe8cc06aa028e68ec2ce4ca626a844212ad0e84620d3220cb2bc2190834c84350eac84620d3180d3c32a190834c50330cea62840e48a14d2bb12180b1d28330cae86420ce0914c32b92180af42432d0ea84620ce0614b43a91a00af41832d0ae68240e48514ad3391a00b1d14380a84484490890c807003e188) (h2N h2Z
 (h2U 0xca6e8c0c2aec082a842e864a64212b0ce6082532d10acc339a0094cb2430eb2c0648334830e08a0920618302488520680a203e06a) h2Z)))
 (h2U 0x1c104de199d0960150d6059218c94c848425e1590c084ddc8196857340213730869da150c480d5a42a76854302134c906a195cd00848fa21a97652431036a61262958d0084b3181896754231024851269d94904c0d8942a8765342102265066995c8d040d6124a9756340122844869a1d490c40938c4a7865342101d63069da148d0408386495678430121ce187025088a0c41440a203e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc0a06c88cec4850ea8462246a21512ca40629460c0c4b3a9081a50c2430f2ca0428739850e10a0922211308504904a80c403e06a) h2Z)
 (h2U 0x50302645437664378753432152110985762410387d086299d4c85021c1428a6571432084248aa55d90c40a10921a876543102826286615d904c81fc862c09422414506209051418403e0c9) h2Z)
 (h2U 0x3832b02a02a1a1b2c2b1bba3190891084c3b2a1098349a0512eca8462095680cbc32a09183489052f0ca84620d1e40d4b3a99200b466034ed0a64820d1520c3b2c99200b0a2432cf4a62840d10613b54a99200a46182ed4b24860295050d32cc1a100b430c384224424510888c215003e168) (h2N h2Z
 (h2U 0x181094de1cd819d591208d44c50884261d950c84262e0167895423107e5086a1e5490c41f92217a6954231092650669d94c50824612186a95243109263061e9944d082460a1a0922228310508920c106203e0e9) h2Z))
 (h2U 0xa06e0ac6c8eae508ca8706ec8244262130eac4820693a10d4b3a990a027348552cea684209b11254abb1a09026644534cea842069c8a0cd33a92180a7124934cea482069c090bcc32990a026f1850f2ac6480297052454ab1a010a5214584281444610a04c806803e148) (h2N (h2N (h2N h2Z
 (h2U 0x185994151591d1944c908c8c430250892108588282490510910c103e00b) h2Z)
 (h2U 0x1c50190d9d55181c4950d48c48d04229d58c500a4a501a76854123080690aa5a144d00a192419a7581432080448aa55d848d0248062c0920a28310450610a40a103e0a9) h2Z)
 (h2U 0xc2aac8c0a808ca4a6f30e26468642212f0ca68204ea700cbc329a100b588492f0ca68204cb210d43b2a1810b5844550eca86024cb110b543a9a1083a8288f50ca68420c849244d32a1018ba8185314ca86240c845153c32a1900ac60c930eca68042b18314bc329a08134f0c340a44450620a112418103e188) (h2N h2Z
 (h2U 0x32bb09b00901aabaa209aa11908543ab219084f4c02f34ca48621378c0d04905121812884484c06806103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TLRRR : E19B.Tree :=
  h2N h2TLRRRL (h2U 0x23b3b2a1830baa1abc31042129a439891084c3ab1a1080a1c0530eac6840228700cc3b2a19080a090530eca8640228240cbb4291a0809f48930cea6842026d214c33a9a10089b4832ecb086240279114bb2c2188109e442f50ac84620210c23cc32a189004e304f30ca86204138c0c533aa118807e28912cea684201cca144b3a9a100873282f2ad068420230913cab41a10088c2432f0ca86420250624bc32a18900711852f0ca862041c460cbc2b2189007b1452f0ac862041ec50cc2bb2189004b0c530aec8620412c30d088a10918828803e306) h2TLRRRR

set_option maxRecDepth 100000 in
private def h2TLRR : E19B.Tree :=
  h2N h2TLRRL (h2U 0x15da5214d19005d9581d4c8d0a1e590a0c484261d950c8401f604987654312007d80a61d950c4081f601986754321007b112619d50c4801ec42986754310207b106619d50c8400ec24986754312003b08a619d50c4080ec21a87653421007aa12a1d94d04801ea82a87653410207aa06a1d94d08400ea24a87653412003a88aa1d94d04080ea218a7654321006e61229d950c4801b9828a7654310206e606699d4d08401b9449a6753412006e50a699d4d04081b9418a7654321007849229d950c4801e1228a7654310207848661d950c840188c4987654312006230a61d950c408188c1a97653421002e292a5d94d04800b8a2a97653410202e286259d50c8400b864896754312002e18a259d50c4080b861a112418824803e425) h2TLRRR

set_option maxRecDepth 100000 in
private def h2TLR : E19B.Tree :=
  h2N h2TLRL (h2U 0x94121e01905415d0da0ca5910dd49a1c4c484261d59048c01550298756412030554065e159048c01548297856412030552061d965048c014c228765941203053086a5d950c84014308a86754312004ec0aa19d50c40813b01a796543210050a229a1d50c48013a82a68754310204ea069da550c48013242a76954310204c906a5a1508c40129449a6854123003650a69a150480c0d9417a659432100344a22996508c400b924a96584132002848aa596104c080a121a69854231004a3125aa15048c00d8c296a8541203036305da9650c8400d0a886a594231002e2929a56104c800a0a2a69584130202828659628c904012064765a841230042189d96a10480c10861c091211819003e3e5) h2TLRR

set_option maxRecDepth 100000 in
private def h2TL : E19B.Tree :=
  h2N h2TLL (h2U 0x42ca19a90243b4843a0a91b422329b9cbb0890843cb2a190800f9090f2ca8624003e4143cb2a188100f9030ed2a8642003e2243b4aa189000f8850ed2a8620403e20c3b2ca11880098490ecb2842600261143b2ca108180984352eca846200218254bb2a109800860552eca8420602180d343aa118800e5094d0ea84260039415343aa108180e5034cf0a8462003922533c2a109800e4854cf0a8420603920d2c3b211880054494b0ec842600151152c3b21081805442f12ca68420034c4354baa1188007308d52ea8426001cc1354baa1081807302f0d2a68420034a4353caa1188007288d4f2a8426001ca1353caa1081807282f4cb068420030943d32c2118800b248f4cb08426002c913d32c2108180b2430f2ac68420028543ad3421188004148eb4d084260010513ad34210818041430eb2c68420028343ab54211880040c8ead5084260010313ab54210818040c3822880d003e524) h2TLR

set_option maxRecDepth 100000 in
private def h2TRLLLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x28281ab13aab3a3238921a190883cc328a1184e230314cae280653b890cb53aa09814ee18350eac426813c830e01a09242243085048c0a10a403e08a) h2Z)
 (h2U 0xf08ace08c4c0a86e8b2430ca64642212f0ca68204eb700cc3b292180b1384930eca68204cba10d43b2a1018b1344550eca86024cb910cd342921883ac288f4d0a84260eb0a14d43291a08307248f50ca64280c1c91543b2a1900ab40c930eca68042ad0314bc329a08134e0c342241450620a112418103e188) h2Z)
 (h2U 0x3029810b02a3229b9a38ac3b2091a90844b3aa188127da0312eac480629f21144b2b9a00927b8434f0ca846209cd4254bab1a10826144952eac68240989113d4ab11a08247149134ac4602891850d4b3aa1810a590c582248444620904c112803e128) (h2N (h2N h2Z
 (h2U 0x8d015905c921d9914c494c84301510909121822884a06049106103e00b) h2Z)
 (h2U 0x55367765406527464587432121130a8675241308e890aa19d490c061a241a78652314084e889ea5948d0064b1817a8652413084848a61d9450c8241062c0942241421620a20a20d003e0c9) h2Z))
 (h2U 0x24634567076354478101659873153212096785430213878066195d0c048e142197a6524310382a125a9d4904c0da28286975342102c8a0699e148d040e024486795342102ca905e6994d0480d89826987534201300605a1e54d0804df941597864213037a489a95e0d00487b12178a56234102f02921699d0c480a90a2659784312026c2861d6590c840df064576a8431022ac18682488884c21180d003e227) (h2N (h2N (h2N h2Z
 (h2U 0x14028221abb3a8a43aa2b199089044bb2a0819503842f12ca8024746060c53b298120cd314314eca6428143c30e02a1121228301510890c814203e08a) h2Z)
 (h2U 0x1810c0d9c4189511cd9d9454914c841e5a150840e224418a67531240886509ea2548d005e21418a65741230884489e5a94904c1f8862c0542218310488610640a103e0a9) h2Z)
 (h2U 0x3b21b01ab1a3821bac11c2b91288a1084bb429209835588512aec68042d1611543ab12081b4c44314d2a86402d50a24534aa188135328314aec86402cec924d2bb12081b182434f2ca64820acc6253cb2990a02c51854f0ca64820a1c5253c32990a028314581288481604940c406803e168) (h2N h2Z
 (h2U 0x18415c0c498d618951d9d0d509048425da1504c821e441a67581432087888661d94c904204981a7586341208505066159d04c821a921a58761432086a30655da10c482140a1c0541244430620a112406203e0e9) h2Z)))
 (h2U 0xb00ac460aec846cea48902ed2506286242130cae8640237210cc3b2a11880e15092f0ca8420636540cbb42a09900d64892ed0a64280385214bb42a10818cd48330cae62840285124c2b3989200d844530cae8240627510c4bb2a19080e1310f30ca82406364c0bcb42a18900d6290f2d0a62480384a13cb42a09018cd28312cae682402849444ab3990a00d824512cae8420627490c33ca9a0900ca190d0f2a62840328623b4c2a10818c51830f2ac684202e4543c4ab192080b91490f2ac842062e050bc2cb1a1080b00d10eb2c648202c03243acb190a00b60c50eb2c842062bc30e08a0920a2831003e366) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x30a3b10193030aa2a32a1909a90843b4a8982150d88330ace248073e110e02a11212183104906046106403e04a) h2Z)
 (h2U 0x14194540dc95c59d911cd04c88d04261d944c901f6c8198675243107ca9066195cc9041f522189675342107de5062595cc9041f712189675214307ce3062595c850c1f10a1c1144221424604a40c206803e0e9) h2Z)
 (h2U 0x302a02b0b21103a9a30bc399118a18a83c4b29a08130090334cea86240c118154bb29a00927644334eca864209e49253c32a11882b8189512ea862409bc6153cb291a00af0149512ca48206bf450c534aa1180af80c981288422520920c414103e128) (h2N h2Z
 (h2U 0x195c81d5991c1512095d8504c8cc841e299508c4229c8198657142308250866a1590c84229b01a687512430824905aa5d50c4822214189a574132088828661d950c84248061c0542222284450608980d003e0e9) h2Z))
 (h2U 0x595cd9518dd5961c8150e5d0a10c8844261d94c490102d0298675314202d7092619d5048c0dcc22a7685342013a48a29da14c9004efa2489765342103fe621e6194c84110218198675431021dc4a2619d5084c09692298675421031fe4869a2550084d008c1a7865432013202a29e19508c04e80a4a7865421032842865da15048c085862976854120321818700c90890c414114403e207) (h2N (h2N (h2N h2Z
 (h2U 0x38b2821b3228438aa1a29909190854bb2a180952430330cea20865444a0d343a80a1951118330eac8642144c30e01a0521224304504940980a803e08a) h2Z)
 (h2U 0x50507545274647636853423132110a7865143208f4a0aa19d4c84123914198765431208e830a9a1d44d00a3b8c1987653142085c28a5da14904c1ef062c0940a444506209211098403e0c9) h2Z)
 (h2U 0xa904acc0a8082ce6ea30cea6422684150cea48620e5700cc3b29209838d90530eca86420cb240d42b399200b71442f4d0a48620db0a0cd33a9a10829b242f512a86240b646144bd2a1900ab31832f0ca28640c5c51543b2921882f31432eb4c26840ce03154b3a91a082470c344224424604a212818403e188) (h2N h2Z
 (h2U 0x2810228ab11abb38b09a131a1084d3ab02109cd330352eca4820733ca0e08a0524222310508884940c203e04a) h2Z))))
 (h2U 0x2429b93ab22031baa84133439aa191089884bc32a10980a7c052f0ca8642029b00cbc32a09900768892f0ca8264015620cbc2b209900768492f0ac8264015610d43b2a189007649150eca8624015520d43ab2189007645150eac8624015510bcd32a10980a7304f34ca86420298c0c54b2a1890076291152ca86240154a0c54ab21890076251152ac8624015490bcd32a0990076188f34ca8264015460bcd2b20990076148f34ac8264015450d10910c114806203e286) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x338302a32b8a439b1ba9909a11084c3ab10821d03a034f0ca240873a860e0890914211310504884c414403e04a) h2Z)
 (h2U 0x765736062760541274534453212310987654321077d20a619d44900ddfa41896752140377e506619d50c805dd8c1c2142222421608a20c806203e089) h2Z)
 (h2U 0xac0a20ace68ae848ec7042e826446212ad0e468209fa10cb43a990a02d15052d0ea86420b3d40cb3c2a1900ace482f12ca42860b30c14c3b2a1900abe30330cea86402b1ca0cc32b8a19024024530cae4860287c90cac3398a1029d1450b2ce648029ac50c2b4b91a00a950c381284490884c41140c403e188) (h2N (h2N h2Z
 (h2U 0x595155901145d918c848cc84300d048850c181284450640a40c103e00b) h2Z)
 (h2U 0x527561041504537648726463132210a7865231048d8886299d48c501e99426a785341028c650629d94850c2181227a865142038ae4861e5584c901ea0a289765134208ac189e61945080e34861c0542240c24620920c20d003e109) h2Z))
 (h2U 0x15951cc11d5854dd8820c9e1850d04884261d950c408f660197685324103d29125e1950c480f3a4297865340122e490661d590c480f4a2298756430123cc885e619508c40e6184789564310226260625d94d0840dd144897653412033450a25d94d0048a714189756341203a648a25d58d0048e792187965432103c03121e5950c408cc0c1879564301237028661d950c480878629785643102204186844828a10918828803e247) (h2N (h2N (h2N h2Z
 (h2U 0x38311b3a8132b1b1aa0a9a10a10843d329a0904d790352eac2486135d80e10a05091422483105405106103e04a) h2Z)
 (h2U 0x71076463754356053476134251221097586341208a6909e56184c811ee141895674130282e4861d9650840e2d0a16857942310790189d96608c41221861c03442224286088c0c10c803e0c9) h2Z)
 (h2U 0x11832822b9339a2c23b13c1a1a890884c33a9a100b1588350cea86240d75215433aa1900ac248330cae68402d9110bcc32891a037b30512eac84620de4c0c4bab1218827a24312eca48620dbc6144bb292180b6118312eac48602af450cc33aa1180a640c381288488844c214814403e168) (h2N h2Z
 (h2U 0x540541370376682737854361224150987651234090310a9e15848c1240a21897653140298450625d58c500a63121a79653142098c30a9e558c5082610a2a87561342079e18a5e1944d009e7861c0944240c28604a412418403e109) h2Z)))
 (h2U 0x190d815100985cdd95605d11e0c548c8425a15d004c8b0422a7865423102c691299d60d080488228a8756324012508929e1590c084b398898765321042cc606619d4c05088d142a8675301241d45066995d0c408b0928a9657302412b048a6195cc04909d12197865324012ca3125e194c8410b20c196785324102ac192619d5048c08c862978564120326c18700d04890c41410b003e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xac40a6a2ce8ec4c6e286486a4212d0ea4620941620d4bab219085152432caf04608333030e04a0524214281490888c215003e06a) h2Z)
 (h2U 0x1815014581855511d8dd4cc8508c842a259448d020f282a76954312079490a9da550c8060ea418a7954120382c506616984d081f3062c1140a28310448610640a103e0a9) h2Z)
 (h2U 0x8c0a8c8ae40ae86308b0e64246c64214f0ca68042b7d4153c329a0092ad5032caf048062ca91144b3aa1900ade288f2d0a84026ca0a0c4bab21900b2424912eac86240c9491434baa11882fc1892cf0a86204c8460c3cab21180a6e1492f0ca86240a6c514bb42a1900a300c981244442842c212819003e188) (h2N h2Z
 (h2U 0x47374558636470764543512312210987561430296180625d9504c825850278a65234019583061e958c9042560a290912218304520908c412103e089) h2Z))
 (h2U 0x19d04151018861461d918dd4e6094c8c84261d950c8410be02987654320142f8065e1950c840f3c2297865432013cf0869da14d0840f3a22a7685342013ce88661d9508c4103182987654230140c6065da148d04103142976852340140c50661d94d0840d2922987653420134a4865a1d4d0841030c2968753420140c3065a1d48d040d28a2968752340134a2865da1508c40d2862976854230134a186844848a0c414424403e247) (h2N (h2N (h2N h2Z
 (h2U 0x19d8980c8114d55104c944d084300d02921111842844445405406103e00b) h2Z)
 (h2U 0x14dd01cc901595d8ca1910c8548441e9a14c50823a1427a685314028f6505ea194c85022092268975423018fa3059e254c9041fb062a1124222421620a092418403e0a9) h2Z)
 (h2U 0x28328a9a3b323a9038a4293a190918844bb2a1900b9fa034d0ea64802ba140d2b3c12180b2a442f2d0a48260e34a13cb42a1900b2c28312cae46280d5c9144bab1a100aa7242ed30a64280db4614b3c291a00b081830f2ac26480ce8514bc3292180a841430eb2c84260a703143acb21900a710c380a44450848c212219003e1a8) (h2N h2Z
 (h2U 0x30281b1322ab923238a91a190883cd2b211884df30314cae8604338490cb53aa0190ce118330eca4862137830e01a05222283045048c0a40a403e08a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLLLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x30b202a02b1a1bab8b2a1198910844bb2a0109cfea030d2ea640833f460e1091110a12308504884c814403e04a) h2Z)
 (h2U 0x4c0a80ec4aeb0c4268cd0926826a624130eca46820e921253c32990a03a44452f0ca68204ea4c0d3b4291a083b428930cea68204eaca0cc33a9218838724950eca86024c1090cb3c2990a03b41854d0ea86024eac60d343aa10983871452f0ca68204c1050d33c29920838a0c92ed0a46280e28314b3c29a0813650c3806814888a0c414224803e1c8) h2Z)
 (h2U 0xae0a8046cacae8682af02ec284646212b0ec64802aba124c3b2918822ad602f2d0a462809cca13cb42918822a528330ace64820a6c9244b2b990a029124530ace86204a5890bb4c2918a02a21850d2ae46802a3052434ab918a02841450ad2e4628086c314b2c3a1081a480c380a884818909111818803e188) (h2N (h2N h2Z
 (h2U 0x184d90194059511908d4548c84300d029090a1822824905405806103e00b) h2Z)
 (h2U 0x19415015d9915dc916098d08c48c4425e158d040a4da2169785412038de505e615848c124a92167a852143092630a1e59490c42360a269785243108161899e2550840df4861a2120622428604a212818403e0e9) h2Z))
 (h2U 0x604103745056384648132478572253121096785430213b780661d590c04899421a76852341035491299e14d0084b1241a78562431035289295a1d084c0af22296578432012b2885a29d4c8500d89827a86534120212605e5a14d0048ed14159786421303b2489a95e0d0048be12167a8523410350311daa14d0084b08c178a56243102f429196a1d084c0a98a2569874312026e28682488884c214807003e227) (h2N (h2N (h2N h2Z
 (h2U 0x380b3039ab931abb2a2a1a1099083c52b21908506903350ca8462141980e02a11111422283044c06806103e04a) h2Z)
 (h2U 0x4dd5919d5a1d00dc550d0d48488429e15884c122c281a8657432108ae889e56185080e0b94187695241038aa305e165908c4224062c2142222421608920c10b003e0a9) h2Z)
 (h2U 0xe8ca02eaec4ab0c80a86ed046248462112aec48602da21254bb29188235450350eca46802c611254bab2188129744334eca46280da8c14533a990a036928534eac48062944514d3ab12009aaf14312aec84062a003144abb21009a8f0c380a80c90620920940c403e148) (h2N h2Z
 (h2U 0x1d815159c11cca194da1c5094cc844261d9448c1263c418a765413208f250a29d9484c12401418a7564231087048a29d5884c124b12197865423108e430a5e15908c42400a2987654213088a18a61d584900e27061c0542242430608a052419003e129) h2Z)))
 (h2U 0x181140d1d5c1a14c91595d90e11c4c884425a9d5048c097282a796541203252a0659e9504c8097244a769541023252905a61d50c4088d1886897530142244609a5e150c0488d1486879530412244511a9e1504c807a1246a875412301e84895ea19040c8820a258a76410231f02855e29904c0882064587a6412031f018680c84884c41140d003e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc606ceace40c6a8e8aa8242864210ed2a0486344920cac33a0118d0644314ace0428740490e08a21206123045045206806203e06a) h2Z)
 (h2U 0x60450350376457567374613242121069785413027f91069e56104c81fe2227a658431207f848a5aa150c409fe0c1659a7432107cc18a255e90c805f3061a2120a12301520910a40a803e0c9) h2Z)
 (h2U 0xc2e884ecc0a40a8b0e46c70ea642682112eca48260ad62143cab1a09030184552eca86420c052253cab211882b5448f52ca86204c58c0bd4b2a1900b13288f52ca86204c40a0c4d2b1a010b13145134ac68024c4050cd42b219082540c8f14ca68240950313d4b29a0812ea0c380688484604a20940d003e188) (h2N h2Z
 (h2U 0x1918150d1d814d589e1cc8d484845025e1948d04259422a78654210396ea069a1d448d025b242967853210496a9061e5588c4124c0a1968754231081e18a59e14c900656061c09406444506208a0c10c403e0e9) h2Z))
 (h2U 0x7146763406452734650543958725321210976854320141510659e148d040f0c2496785342013330869e194d080505281a6875324103c28929a1d50c804cca21a89653412042260a9e594d084100981786954312042250a1da550c841009418a765432103e249261d950c480d612298765430213124865e195084c0868a297865430211d62869da14904c086862a7685340211d618701508920c41240c403e227) (h2N (h2N (h2N h2Z
 (h2U 0x8415d019d8d6055950c508c84300d108850a184284460608a20c103e00b) h2Z)
 (h2U 0xc1415898d5d051ce1c985094c9042619d5048c23442298675143028f0506a159c4c8121092196785342018f630661d590c40a1a8a198675324107fe18a5d618d0805df861c03422484446209211218203e0e9) h2Z)
 (h2U 0x3022829b280b321b9baa43a08992110844abb12180b9384950eca68024d5540d4bb29a081342442f52ca86420e24c23d4b2a189036a30514cea64280db8a14c3b2a1188233148f52ac48062960513c4ab1180a2c314352aec64280a24314d33aa1081a990c380a80c90620910940c803e168) (h2N h2Z
 (h2U 0x10c029b2b1a3b0c33a8a11a19084b3ac0118a4da44312cea48207338a0b4bac00a11cd1242cb12e6082535830e02a2120624424610940c20a203e08a) h2Z))))
 (h2U 0xa8e70e8aa048ec80ec6ecb032c26862424130eca8602433700cc3ab1a1080a085130eac862041a610cbb42990a00cc48530eca8604232d20cbc2b211880a34492f0ac6248026d114c3ab21810867442f34ca8462031cc23d4b2a19080c430312cea62480304a134bc2a10980be282f30ca6284026492453ab190a008a24514eac8604216890c3d329a1080c81910f2ca8240630860c3d2b2190807c1510f2ac826402cc5243d2b201098741432f0ca68240240344c3b2a109805f0c52f0ca8602415430d109051118429003e2e6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xcacec8a0868ce6ae286a424642130cea0462940a20d432b9a0094f92432b0ce2480741830e02a09242143085028c0a10c403e06a) h2Z)
 (h2U 0x98151810514dd5d09c4c54d8c88429d6190c841dca42a867512304780906a159c8d005e7a217a856312407a860a295d884d01e394289657123047a4285e561848c11e1861c0940624422620a20920d003e0e9) h2Z)
 (h2U 0x28311b02a1bc232c2389c2121908a9043cab21900ae990350eca28640b4521543b292180ac148350eac486029e910c53b2a09902d128514eca84602b04a0c53ab21180a7a2430f2ca86240b9c6143cb2a1900ae61830f2ac86402b9050cc3b2a1900a200c384284444844c114419003e168) (h2N h2Z
 (h2U 0x460512073687645674563152343210987654321089260a61d950c805e6981986752430183e506a195c8d0060f921968752340183e3069a15c90c060f8a1c0341244450610a111806203e0c9) h2Z))
 (h2U 0x1594091cdd6091a1cca1d5a14d0d0844425a1d50c408fa44189765241303ecc0a25d94d0048eab018796524310340a121e594904c0eba8287965341022a2a065e158d0840c3a249785634102206885e5a15084c0fa942796854301239c50625d590c408d81217698542310334311da615084c0e98c276985430122963061e5590c840d38a4879564310231c285d9660c9040c28648569743012202187045049210892818803e247) (h2N (h2N (h2N h2Z
 (h2U 0x31b282a021b1ba2bab22909891084c3b288211d23a032f0ca8402748060e0491110a18308504884c814403e04a) h2Z)
 (h2U 0x147625760656075347673325413210a7985321047909069e560c841235a218a795314207b6509ea254c5009f214197a851324082c30a5e9604c902268a2c05206283105106109406403e0c9) h2Z)
 (h2U 0xa0c6eec84a08ca6ae8706e4864224212ed0a86402d7e124c3b2a1081b8a6034cf0a48206c9d10bcc3299200ab6308f30ca64280af4c13cc32a1081ac8302f2d0a64280d4ca13b4c2918a02c91850d2ae64802ac4524b42ba10982681452d0ae8420695850c32cba18903180c580a84490882a212213003e188) (h2N h2Z
 (h2U 0x620525760465136798732143532410978654231098f08aa1d9490c4263a22986754120399450661d9450c0a1c121a6875142039943069e19504c0a1c0a1987654321098a18a5da150c8063f861c0341244450620a112418203e109) h2Z)))
 (h2U 0x1815011d48149d191a094d9d61ccc484c425a1d50c840cb601978654231030b0925e1590c80487421867a53214032a90a99e150c480ca241956782413032688aa195cd0804a4a217986543021224605a1e94904c0c91426a78543120286505659e0904c0bd1228a7564320126e485da69508c40c88c476a8543210320305a255c8d040c78a465a78341022f2286844828a0c114806803e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x42a8c06a0a88c30e6cc86a2464212ed0a642093b210c53b2a009951730330cea4860344490e10a0922221308508904a80a203e06a) h2Z)
 (h2U 0x760746564764350712534534213210a87562130486aa069d9604d08218222a75681420384c8861da548c412190c1965783241082a189d96250840e04061c2140622428608920c10b003e0c9) h2Z)
 (h2U 0x10e0eca8ec6b0c04e2906a84682a4462130eca46208cc110cc3b299200aa330930eca862408b4c13cc32a18812d730330cea86240b74a14c32ba109826424530cae842068a890cb43a9a0902dd1852d0ae48260990514b42b92081a2a14380a88488882c214806403e148) (h2N h2Z
 (h2U 0x2058dd410d81519cd21d4514c848842619d50c48261c42a87564312092a88a5e1944c8121422179685132048da50625d94c48121812189765234108a018a61d950c40a20061c0942240c30620920c10c403e0e9) h2Z))
 (h2U 0x2b82881322b3a9a29bc40b2219091884c3b29218823884930eca460288dd80cbc3291820a37504f2d0a642088bca0c4b2b9920823424912cae842068a090bb4c2990a022f1850d2ae648028d052434aba10982281452ad0e6824086c314b2c39a08121b0c3842814818909111419003e168) (h2N (h2N (h2N h2Z
 (h2U 0x19d5811819095151054c4c8c84300d1091109142250444608a406103e00b) h2Z)
 (h2U 0x637570514530545763714412322610879562430184f2066195d0c48219c22a97654231084ec0a9a1d4d040a19a41c0944224288460610908c203e089) h2Z)
 (h2U 0xa8cc06a80ea2ac6ec3066e8264844210cb2e84602e4e20c2b3ca1900b9384352eca86402e4d80d3cab21180b93503512ac86420dacc13c4ab1218830b30330ace68240d9c914532b91a00b092434cf0a62840d9c614353a92180b09182ecb3086420dac31532cc1218830b0c380a82488490890a80b003e188) (h2N h2Z
 (h2U 0x311021bc2a2b02a192aa188b099033c4a80a11cec882cb14e604293b430e02a1124212248460604a10c403e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLLL : E19B.Tree :=
  h2N h2TRLLLL (h2U 0x9462786534027846437650763518951231120978654321008380a5e1950c80420e01987653241007b11261d9504c8018442987654130206110661d58c90401ec24987564132006108a61d5904c0818421a78653421007a9229e1950c48018242a7865431020609069e158d08401ea28a78564312006088a9e1590c4081822179a6543210082609e69950c804209817a9653421007a521ea5950c480181427a96543102060505ea558d08401e9287a95643120060489ea5590c4081812189a653241007a3122699504c80180c289a654130206030626958c90401e8a489a564132006028a2695904c08180a178965432100481a269d9508c4012064987654321004018a61d950c80410061a212218229003e405) h2TRLLLR

set_option maxRecDepth 100000 in
private def h2TRLLRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xe8c8e60c8a084c4a86a426246a210f2ca248613e540e04a05242243084606106106103e02a) h2Z)
 (h2U 0x2086e06cac4ae8ae8730e2ca864422112cea84620c5610cbc32918a03b15054f0ca68420ead40cc3b2a18902d144530eca86420b0510bcb4299200bad28312cea82640d749144b3aa11882c224330eca86402eb060cc3b2a190838514530eca86402ae450c4b3a99200add0c381284490884c412418403e188) h2Z)
 (h2U 0x302a380b02a1b29b8a392bb1118a19084c3b2a109829da0512eca864208a280cbc2b2109829c9052f0ac864209c640d4b3a9a100a9b6034ed0a48620a6920c3b2c99200a992434b2ec26840930613b54a99200a19182ed4b24860289c50d2b44a11882830c384224424508888c415003e168) (h2N (h2N h2Z
 (h2U 0x194180c5d099d94d14908c544280c848850a1812814908c0c814403e00b) h2Z)
 (h2U 0x1c590dc194c1514d1a1cc550c848841a25d484d024cc429786524310838889e5a145080e3b14189765314028ae4861e5948d0064c0a179865432108be18a61d950c80601061c0341244430620920c10c403e0e9) h2Z))
 (h2U 0x1d151cd598150c0dd515a1d21888c48442619d4c9040e9e0498675432013a580625d94d0840e8d01967852314030690a99e54d00487f241a7586234102b88925a15cd0480d22229685734012298885ea594d0804e318189756341203264896a1d8d0048a392176a95342013a0305e299508c40e28a485967431021f028615e58d0480bd862685a74310226818641448860c414414403e207) (h2N (h2N (h2N h2Z
 (h2U 0xc084c6cea2caf0ea42a8466482112eca28407458a0cc3b2a0091cfe2430f2ca8240745860cbc3282091cfe14330eca8642134430e01a2122222422610a412118403e0aa) h2Z)
 (h2U 0x191c5589c1518049d0dcd4d4850c84225d94490c22750196857342107fd086a1d950c8420aa41a97562431089a8862a5d44c901dc14178a6531240898305e6958c4902250a1c11212283045206089406203e0e9) h2Z)
 (h2U 0x6eca6e300c8eaa86c0e82a86824c44210ad2e46280d1e21432bc9920834784952eac64280d1d8153cb291a08347509530ca68204d80c0cc2b3a188133d2434cf0a68204cf460bb2cc218813600c3806844904a08a0a20a203e108) (h2N h2Z
 (h2U 0x730146647536505436857514232210a87564312082688a61d590840e11a218a675214038f650629d94c508254922897564130284c48661d950c409e3061c0942240c30620920c20c203e0c9) h2Z)))
 (h2U 0x595d0d5980e09414915cd91a1d0c848425a1d4c900481e0498567432012050a25d96108c4080c248796531042200a0a1e594c40907fa8187695310421fc909aa5d4c80507e98179685413021ee4922595d0840c7a12168975340211f82a15a61cc05087d8a265978301241f428561e98d08407c86856798412301f018a81490882c21180c403e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x20ac2c8a08c6a86ce86a446242130eca046293fd80d32bc082194cb442f12ac0428744050e08a0924220a844846209107003e06a) h2Z)
 (h2U 0x15c18c18549585d519cd050c890c41e615890c41f6c8279685213047f0505e596084c11fc92179685423107e830a1da544900df80c179658423107ee289e196484c11f98a1c0341228428604a40c406403e0e9) h2Z)
 (h2U 0xc0a86eaa0c48d270ac6f08e46248422130eca84620a9e124c3b2a109827584550cea68024c3510bd432a189030c304f4d0a68420c20a25343aa1081abb18352eac86240c24513c52b118822fd142f2d0a68420bd8323c2d31180a2f70c340648448620a112112803e148) (h2N h2Z
 (h2U 0x1c980d5159c150ce1d9d910d444884261d584c90206c81987561423092aa06619d48c5024a24189675231407f05062595cc90420612189657214308642866159c508c203061c21422214246048a0c20d003e0e9) h2Z))
 (h2U 0x181501161c9914151cc515a5a0dc4c88c421e5950c84106c8487965432104152065e1950c840f04249786543201331086a19d50c48107301a8765431202c0886a5a14d048105942a968534210404506699d48d040e3924897652314039048a29d950c08494921869753412040c30a1a5d4d0048fe8c186a75342103802921e9948c500c08a2879653402122a28659e14d0480ad062976853421027a187015088a0a212219003e247) (h2N (h2N (h2N h2Z
 (h2U 0x302993882b923ab3b1a8a19219084c3ab1a10850b30330cea84621498a0cbab42109850b2432d0ea2684142c60cb3ac118a05261432ad0e4268142c30e01a1121221430620a212222203e0ca) h2Z)
 (h2U 0x166034735605468355847543212210987563412088f08a61d949040e3da4189765134028fe50629d94c5081fc92289756143027d648625d944d009e2061c0944240c486108c0c20c203e0c9) h2Z)
 (h2U 0xb2b02982a2a31c1a33ac3b219091083cc328a11837c9052f0ca84620d4640cc3ab2189033a84530eac8642099e10d4bb2a118839a60352cea68420e6120cd3ab11a00b24242d12ea46820b1860cc3b29892033814530eca846208ec50d4b3aa19082ff0c3822884445088c0c414203e168) (h2N h2Z
 (h2U 0xea20ac0caca8a6e8c6864264842130cea6402936580d3ac3188124cc442d52ea02865360c0e04a2122220a824a0520910a403e06a) h2Z))))
 (h2U 0xc0a80a82cf0ac86608e2af084d0c6464242112eca682402e64144bb29a0810b99032ed0a862402da214bb42a18810b688314eac862402e981453ab218810ba6032ed0a648202d12253b42a18900994854ed0a8620426520cc2b39920807e44950cae68240199115432b9a08106644314eca68240258c1453b29a08109630312ace684202489144ab39a100892242cf12a486202506233c4aa1890093184cf12a8620424c60c34aba1188077148ed2b08624017c513b4ac2188105f142ceb30468201dc3233acc1a0900700c4ceb30682041c030e08a090c14814803e326) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x33282a322bac3a3b1a1891909084b3c2820995058834b0ce6402940430e04a21222112824908c0c094403e04a) h2Z)
 (h2U 0x6074263746573075125454231321079856123407a1209e5a150480de5941786953421079c30a1da549040ddd8c1976584320176c2861965cc4811e2061c0344224424510940c212203e0c9) h2Z)
 (h2U 0x41302a1bacb403aa2309b1b91a0a90904b3c2918822df48330eca64820b6cc23c4b2918a02d830530cea64820b28a23c34a918a02b9284f0d2a48206b74a0c4ab3918a021f24530ace4820690490c2cb3918a02d51452cb0e84260984314b2c3a1081a950c380a844818a0c41120c803e168) (h2N h2Z
 (h2U 0x650527563015646356827142343120a87561234093688a9e15848c12522216a8753120492650629d58d0409ea12176a854132090c30a1e994c50820e0a269785124307e81899e6145080dfb861a0520622428610a112819003e109) h2Z))
 (h2U 0x604554873705364438566276782213121096875430213e580661d950c084e1421976a52431032a91259e94904c0d7a42a7685342102909069961d0c840c9a24a5687431202b888a59d610c804a3a217a9653421037e605a1e948c500f89427a685341203a050565e19084c0f81226a7583401239a4859e2948d040c88c476a853421028a3061a9d4d0840c78a467a584310228828682482890c214807003e227) (h2N (h2N (h2N h2Z
 (h2U 0x38b181b222b02a1b38a2990929084c3b2a189051d88334eca0268547cc0e04a1124211310510884a20c203e04a) h2Z)
 (h2U 0x19159815141cd1885e1c8c91484c425d960c841233a2167895234107703099e6149040df38c167859234108ac2899e5608c4122d0a167589234108541899d660c84122a861a0324222428604a212812403e0e9) h2Z)
 (h2U 0x2aca0c8604ece8a8ce70e6468424a210f2ca86240e164143cb2a19082a290312eac68420a621144bab1a10829284352cea64820b6d20d433a91a00ab1443350ca68420e10c0cd33a9a108320282f34ac26840e0c5144bb291a082af14312b4c46280c5c3154b3aa19082d30c382288444604a40920c803e188) (h2N h2Z
 (h2U 0x266517064546503489713413532210876a5324019929065a1d490c0643a2178a6534210992609a5e148d0424392276a85234108fa289a29d504c0a5b0a1867a54312096c1899e29490c063e861c0540642448620a20a20d003e109) h2Z)))
 (h2U 0x625705470164565284784356283314231097865402132e9106a195cd0084b9228a6857421302e688a29d94c5008b39849a6753014225450a2595d04c80b29248a6573204124a48a9a5d4d0408a50c897a65320142183061a95d0c480758a8879564230125a2925a95cc0490970a1a8675341022921a2a15d8c4900ad862976853012428e18684482860c054824403e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xca6ec80ce4ac4eec2a82644682112eca46029424c0cc32b90218d0324330cea6208543460cb3ac082194ce1432caf08640340830e01a0521228428620a091214803e0aa) h2Z)
 (h2U 0x14c15d41191d959cd1d4d0c844884261d9448d0214c829786524103848a065da1484c1213a418a675142307bc509e5a1448c11f5941c1144222421608888c40d003e0a9) h2Z)
 (h2U 0xce8602e48d0ea60e2cecaa862a46842130eca68204cbf00c54ab21908221308f34ca86240884c14c3b29a08128130350cea86240c70a14c32b9a10831c2494d0ea68240c70614b42ba190831c14944244444610a411106103e108) (h2N h2Z
 (h2U 0x71602575360543362187634521421097856143028a4a069d5a0d0806602218a6751324089c509e55a0d04825a12297685124308ac309e5a144d00a220c1965781243089a189a561c4d00a00861c0540624424608940c80a803e109) h2Z))
 (h2U 0x82b23b2a823b1341bbb2a9a121989084c32b9920822aa0930cae642808a6814bb2c11a0822884930eca8604289cc13cc32a1081a2630330cea84602864a2452bb2180921d2832d0ea4820688860d342b9a08122514380644450610a109806203e128) (h2N (h2N (h2N h2Z
 (h2U 0x198c19c9591521d44d1048c84300d048a10a1882884446086206103e00b) h2Z)
 (h2U 0x181411d515c5899cce19d08d4c8442a19d4490c244242a9765421038e4606a55d884c120d921986751243090e30a99e144900e368c1987654132080028a9e1950840dde0a197586412308a218a9d618c500a08861c0340a48444608a211814803e129) h2Z)
 (h2U 0x2818093b22ba34241bb4329a190a8904bb429a0093a288330eac64820de4c24c3b2990a039030550cea86402b04a24c33a91820b8e28550cea84026b7ca0cc32b9a10827d24950eac84026e6890d343a9a100ac01894f0ca84062e54614b42b9a1082cf14930eca86420c0c324c3b2a18093860c381288488844c2140a5003e1a8) (h2N h2Z
 (h2U 0xcc0a604caa8ac8ec642688264210ed2a864213a620e04a05222183084a0510610a103e02a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLLRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xacc0a60a8cea8aee6c826442642130cea6280540180cb43a88121d01442f34ca08265384c0e08a0924220a844a0508940a203e06a) h2Z)
 (h2U 0x15d81d499d191c1c4d4d04c8d1484229d584d009dcd018679532104771106a595c50c81dba229a7581342076c489e5a1484d01da862c1120a18310488610a40a103e0a9) h2Z)
 (h2U 0xecc0a8ec690a0a46a68f048c628442212d0ea64082b09414b43a9900a2c15032cf0a64082b01214c3b299200abc308f12ca48206ae8c0cc33a99200ab528912cae482068f090c2cb39a0902651452d0ae862049ac50c2b4b920982b20c582281490882c41120c803e148) (h2N (h2N h2Z
 (h2U 0xc494101594615d195084d08c430150190914188281490620a20a203e00b) h2Z)
 (h2U 0x1d959cd8094150cd1d9c850c9449041e61950c8424fc8279865421037ac605e5a144c8124a14179658324108d2289e19645080e010a169587324108941899d6245080de2061c0341224430604a10940d003e0e9) h2Z))
 (h2U 0x1c995c0591a1498150d4a1ce1c510c48c425e158c5008dcc2497856312043bd086a1d94d0408dca48a8765321043bc906299d4c5008b29448a7653014225a50aa595cc9040b11249a7563024135c48a1a5d4d0840b10c887a653204135c30a5a95cd0408b28a897a563104225a28a5961cd08049e068a5678324012781925961d084c09c86298765421032f8187015088a0a111818103e207) (h2N (h2N (h2N h2Z
 (h2U 0xeaca0a808aca68c6e4862c6424212cf0a8240747620cd32b9a010cfb2432d0ae2084738030e08a05242122814a0888c214803e06a) h2Z)
 (h2U 0x55c9991d518dc1c4958d0d484c84261d94850c22f48198765124308baa066195c850c218221896753241088a5062595c850c1dc92189675231408b4306615d8850c22d861c1144221424604910c40b003e0e9) h2Z)
 (h2U 0x281b2b3c21a293b039ac321219090884c33a91a00b77a092f0ca64280dd9413cb42a1890358284f2d0a48206afca0c4b2b91a0837124912cae46208d5890bb4c2990a0370184ed30a64208d8860cbc3291a00b461490f2ac4620899c50c3acb21081a6c0c380644450844c212219003e168) (h2N h2Z
 (h2U 0x194150099595d114de0dd90c84c844261d58d040a522217a68531420868509e9a144900e5a9418a7653142093048a29d9490c06141216978532410832189a1e54c8411ee861a2120622428610a092818403e0e9) h2Z)))
 (h2U 0x7054043567563440653276583672312110986753240129f81225d94d0840a7508967a53124022c90a99e550804c7fa41968573140228c89259d60c81049f2227a9654120329a60565da0d0048a492869578302412984899ea550480ca18c185967413021f22919625cd00489a068586973014220c18a41450842c414414403e1a7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x28b382a020a9bb23b2a1b11909084bb42a0091cda8832aed06402944030e04a21222112824a08a0c094403e04a) h2Z)
 (h2U 0x1d09951591d21c1c9950c54cc488429e158c500a08e01a796521340820a09ea6144d00a0794167a951432081c30a1d69904c81fd062a05212283044908c0c40a103e0a9) h2Z)
 (h2U 0x42c60c8c0a88ae6ce2ae70aa68422410f2ca68402b764243cb2a18812a590312eac684028a61253b4a9a010add4854ed2a86024a9520d4abb1a010a294450f4ca68420c705253cb29a0902f21450ed2a68420bc8324bb529a09031c0c582281450608a40908c803e148) (h2N h2Z
 (h2U 0x19411415d9591dd8ca0c908d04c844261d94490c25f602a87654231094888a5e15850c0a5da21896753420196c50625d58c500a18921697853421095a1899e2550480df9861a2120624424608a212818203e0e9) h2Z))
 (h2U 0x2198151e18c5414d9091c94e0dc4d04884261d950c8050b4819758642310428912619d4d0408f6a4198657342103d68926195cd0408bb221987564312039860a61d590c408e598189675231403f450a259d4d0048fc94189657231403ec48a2595cd0048f992196875324103ea3125a1d4c8500e98c296875430123a43065a15cc9040f00a496857321402da28a5a15d0c048b60a19758623410366192595e0c8500c3862985673410230c187015048910c18429003e287) (h2N (h2N (h2N h2Z
 (h2U 0x18c09955901149cd50844d0c843025019050a181248460610a80c103e00b) h2Z)
 (h2U 0x1a191d5418c15091da1cd490c44c841a9e1490c423f142896754130290a50629d94c4811f592178965124038e83061da549040e21861c0342248444620920c20a203e0a9) h2Z)
 (h2U 0xa90cc0a40a8eac45068cf0c664282621530ca86204e7980d4c32a1180b58489530ca86204e6120cd42b12018b58245350ac68024e6090bcd32992082721892f4ca46280d40613cd2b192083501492f4ac462809c851544ab2190825b0c9152ca6824096c3154bb29a0813430c380a824815208a0c415003e188) (h2N h2Z
 (h2U 0x3203123029a3a98b92a11990a884c3b2a19084ddc0330eca6420934830d1091110a123085209111118103e04a) h2Z))))
 (h2U 0xc08a0d0a6f028ac0a8704ea8672ce846224130eca8640236e20cc3b2a19008bb84314eca628403698244bb2a01890c96030f4ca682403694443cb2a18090c950330eac68420209144bc2b1920808244930eca8642014910b53c2a09900cf288f4d0a82460320a13543aa00918bf282f50ac6482025492453ab190a00ac244f50ac8042623890b3d42a18900cf190ed50a84260320613453aa08118bf182f14ac684202545443d2b189200ac144f14ac8402623850c3b4aa18900810d10cf2a826402043243b4aa10980510c50ed2a8420614030e02a112112819003e326) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x4c080acb0886ead0e6a86262442112eac0264940e10d43ab0821950a44350eca6428140030e04a1124221302510940c092403e06a) h2Z)
 (h2U 0x57160642760354427175343251321098576432017b4c06561d90c841ed28297586431027a05065d5a0d0409e812195786431207a030a55da0d0481e80a2765984312077c189d5a610c409df061c0940a40c508509211818403e109) h2Z)
 (h2U 0x8acec90a062e8c0e244eaec824664a210d2ae460289b240c2bb492018a6384552cea462089b180d3acb12180a6348934cea64280bcca14532b990a02f82452d4ea64820be0624352b992082f3149822824505048c0c406103e108) (h2N h2Z
 (h2U 0x18148159d15815191c5c9504c8cc8421e994c508253c81986571423083308669d58d048253b01a687512430832905aa55d0c4822312189a754132088c30661d950c84247861c0542222284450608a80b003e0e9) h2Z))
 (h2U 0x6703654203655672447683872124351108976542031376c0a1e59508c04dda8496758324012508925d960c8104942227968532041372509e5a14c8410b614189657341023b64a1a5d61084c0b8122698574201334c485da614c9004dc8c476985320142d83061a55cd0048ed8a867958423102e0291a255d0840cd30a17659832401202191d5a60c81048086276598321041d818700d049050c12419003e227) (h2N (h2N (h2N h2Z
 (h2U 0x3a232b313a829a43b1a91898920854bb280a194fe44330eac2406947c50e04a2122211302520920c214103e04a) h2Z)
 (h2U 0x5216054035654415873234621123078965243108e7209e1a544c811f44219a875432018e8c05a9e148d00601921c1144222290444610a40c103e089) h2Z)
 (h2U 0xa0eacea8c68c4ae0ca502688624462130cea46820e46824bc32a1081b8e5034ad0e48206ca910c4b3a990a02cd28512eac64820b889244bab190a027c24512eac862049d890bb4c2990a03891852f0ca4682097c5243cab118a02621452f0ca48206a5850c3acb218902a10c580a44441860c212219003e188) (h2N h2Z
 (h2U 0x2c04e0ac2a8ce8e64a4688264214ed0a0246932d10ad3b40a011ccc242eb12c6028533430e10a0920614302488520610b003e06a) h2Z)))
 (h2U 0x1815011d4c1d4d191a09d8d60dc84c8844259e14d0804d8601987563241030b0925e1950c84080c21867a53214035e90a9da150c480d724195678241302b888aa159cd0048ada217a86543021234605e9a150c840d69418a657432012a8485da694d0840c90c46798532140358309daa150c480a10c165a87342102f42915a61cc8500d08a265a784301226a286814888a0c114806803e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xb32028232aba1b439aa1918910844bb288211d0984350eac2604937c50e04a21222213025208a0c214103e04a) h2Z)
 (h2U 0x194151419d90e1d5d05cd908c4c48825d5a04900e1d2217a5864132085c509e96184d00a11941675984321081c189a55e08d00601861a2120622428610a092812403e0a9) h2Z)
 (h2U 0x3a8b02a22b9b02a19bb2b0b992091084c3b28992033ca0530eca48620cee80cbc2b0992033a9050f2ca48620a1240d34ba91a00a5d5034cf0a46820ce520cd34289218338284f4d2a4680291ca0cd32ba1900a5b2430ceb248602c8850c2b54a1180a830c382228424620888c40c403e168) (h2N h2Z
 (h2U 0x320540253764285766458465132110a97652340197450625d58c90425d122a7965324019743061e5588d0425d0a2c0942248442620a211098403e089) h2Z))
 (h2U 0x38b032a3229b903a8bb2aa1921899084c2b399208257a0930ace6428095a814bb2c11a0825584930eca86042950c13cc2b2188125330330cea84602918a23cb42a1081a422832d0ea8420694860d342b9a08125114380648448610a109806203e128) (h2N (h2N (h2N h2Z
 (h2U 0x18819015d5d9509944d084cc84300d049050c1812884884a06806103e00b) h2Z)
 (h2U 0x180499cd151c1491855d8d50c48c841ea158c900618501a86951240385490669d60904c20e92267a954213090430a1da54904c248062c0524222304450620a80a103e0a9) h2Z)
 (h2U 0xc6eac8048cc06a8e7030ea6a846422130eca86420e9f014c3b2a1900ba6c032f0ac48620b9e114bc2b1218823584350eca48620b9d21543b292188235483152ca86420d54a0bd4ab21188355243134ca84620d5460bcd2b2190835514330eca86420a18314c3b2a19082260c341244450610a111818203e188) (h2N h2Z
 (h2U 0xe2ea0c8a8ac0a6870c864a2644212cf0a206853a620c4bb292018cee2834af0c402873c030e08a0924211310502908940c403e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLLR : E19B.Tree :=
  h2N h2TRLLRL (h2U 0x3b029230228812a3baa31a411ac38b099908543b2a1908084c0950eca8624020f01543b2a1881083c0314eca6842020a81453b29a100882a030f4ac8642020a4143d2b219008829034ed0a684201e52253b429a10806e4854ed0a684021b920d33ac219080794494ceb0864201b911533ac2190086e442f4d0a86240200a13d342a1881080282f4cb086240204913d32c21881081242ed50a68240204613b5429a081081182ed4b068240200513b52c1a0810801434cb0e864201fc322d3cc1a1080470c4b4f306840211c30c48860c214818403e306) h2TRLLRR

set_option maxRecDepth 100000 in
private def h2TRLL : E19B.Tree :=
  h2N h2TRLLL (h2U 0x76045208156460574345328247353968731210879654321007120a1e5950c8041c481876954321007110a1da550c8041c441987654321005308a61d950c80414c21a98653241006ea12a1d9508c4017a82a87654230105ea06a5a14c90401ba44a86754231005e90aa19d508c0417a41a97653241005a892a1d9508c4011a22a8765423010468866a194d08401b9888a7654321005e60a29d950c804179819a6853421006e522299d50c840179428a6754320105e50669d94d0840169288a7654321004648a29d950c8041192197a56432100302a1e695908c400c0a4987654321002628a61d950c804098a1975a6432100301a1e569908c400c064986754321002618a619d50c80409861c11411880d003e405) h2TRLLR

set_option maxRecDepth 100000 in
private def h2TRLRLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3b3182b382a2329bb1a8992109084c3b2899204f788312eca680433d4a0e10a0522212308484884c80c403e04a) h2Z)
 (h2U 0xe8ccaee46cc8ea0a873026aa648422130eca86204ebf00cbc32a1810a358452f0ca86024b9210d43b2a1900a3544950eca86204b9110bd432a118836a249350ca48260da8913c5329218836a149314ca84260da8514c3b2a18812a40c342248444620a212118103e148) h2Z)
 (h2U 0x39b032a21032b9b3abab2a190a189084ac339a0902859052ceb046820a12124bc32a1810a833050f4ac68204a08c0cd33aa1900a522892eb4c46028a04a0cc32b9a100a802490ecb2682049fc90cb53aa188124318380688448610a105806203e128) (h2N (h2N h2Z
 (h2U 0x118150158d9d5d5950c48c488430151090311214304510940c112103e00b) h2Z)
 (h2U 0x1581581510a1d595cd20dd0c488c4426159cc49021ec22a876513204878886619d4c84124b141a7685231408e630aa1d58d0482180a2a75863412084e18a5d6190c8064a061c0944240c48604a212812403e0e9) h2Z))
 (h2U 0x181441c9a115881950c91cd6145d0c84c425e194c9040c3c42978653240130f10661d588d040c3c22987562340130f086a1d590c840e6302a875643201398c069e194d0840e6282a786534201398a0661d9490c40da142987652430136850661d5890c40cb922987562430132e4865e19508c40cb8c2978654230132e3065e15908c40da0a2978564230136828661d950c8407986298765432011e6187025089209211818403e247) (h2N (h2N (h2N h2Z
 (h2U 0x320102a18bb233ab390a919a29084532ba11885072432d0ea2806539860cb52b8901a4d41432f0ca6842139030e0190914214310510888c114403e08a) h2Z)
 (h2U 0x56074054436757521256236413210798561243088f209e5a149040e20941786953421088c30a5da150c409f18c197658432017e62861965c8c41221061c0344222428520920c212203e0c9) h2Z)
 (h2U 0xccea6440c6eaa0e6ce488a68264282130eca86420d7b024bb42920983114852ed0a48206d5920cb3ac210983564452ceb084206c4510bcc329920834d308f0d2a68204ceca0bc32ca1881347242ed12a68240d1c613b42ca189033b14540a40c48860c214806403e148) (h2N h2Z
 (h2U 0x510456657405237648271234613210a86754210390c9065e1588500e29a2179a652413098c609e6158490c22a12287a56124308ba289e29950480e160a19786514230854189e61945080e32061c0540644424610a40a80c403e109) h2Z)))
 (h2U 0x751605634360517467527488376423211098657342101d90a21a9d4c049075a81867a5301421d6909aa1d508c407518468975401231d2605a9e1508c047514468795401321d250969e18c4108731225a876310241cc485629d8d0408740a886a57312041ce28561e98d048074068865a7312401ce18a88482882c21120d003e1a7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc2c0e46e2084ca8ecaa86426a42134eca2086543d80d342b8982150e442f50ca2064939090e04a1120618290484608a206803e06a) h2Z)
 (h2U 0x46575406545460453763132321210a7865243107d780a61d5908c05f5e0167958214307e708aa5e144900df9a41a09222283105088a0908c203e089) h2Z)
 (h2U 0x8eacc0a8a8e700ce64caea8c246462210aed268240a6a1153acb2190829a48950eca64028c24c0bc2d321018a99284f4b2c86204894a0cac3512180a991490b4d26802489450bb2cc19200af70c94ad1246082bdc313ab54a18092f00c3806824505048a0980c803e148) (h2N h2Z
 (h2U 0x181040d40d9d1595d919cd4c908484261d944d08257e01698571243095b086a25d4508c256a417a9564321095c606299d50c4820594196a574132081628661d950c84245861a0521224308504890980d003e0e9) h2Z))
 (h2U 0x4726617360540375252387928465312410987654123040f10a61d9504c80f242498765412303ad08aa1d94d084105248a8765342103768a2a1d9508c40fca249a7654210341260669d94d0408989289a75632104258485e6994c0904ff8c279a653120440230661d58c9040f18a48a7654023133828a29d950084cb30a1a9765432102121a229d95008c4750628a765402131fa18700d10910c094814403e227) (h2N (h2N (h2N h2Z
 (h2U 0xe80ca8a0c684ed0a64a48626422112cea86205464a0cc3ab081925232430f2ca2640949460c3cab188125041432f0ca642813a430e01a0922228422610a092219003e0aa) h2Z)
 (h2U 0x2510653451054536767446321231078695321047871062595d0840e26421a9756134208bac09a9e144c9023214275698132407e218a29a5d0c409f0861c2142241244450604920d003e0c9) h2Z)
 (h2U 0xe8a0ca8eac288ad002cea86264464212aed048062d1a1153ab421180b4644952eac64028d28c0d4abb118a0343284f2b4c84206948a0c2cbb192083431890b34c4802694860bb2c521180aff0c92ad1448062bfc31432bd218813600c380682450504920940b003e148) (h2N h2Z
 (h2U 0x33b011b028ac3aa3922921a0990843ab4a09904d68432cf0a4860335510e02a21212243085204886086403e04a) h2Z))))
 (h2U 0x30420a81abb0a923b381a931243b1a11a08843cb29a0900b19050f2ca682042c640c3cb2a1188077888f12ca8642017e213c4b2a190085f8830f2ac846201de123c4ab2190805f844f12ac8640217e10d4bb29a0900b160552eca682042c580d4bb2a1188077489530ca8642017d2154c32a190085f48352eac846201dd1254c2b2190805f445530ac8640217d10cd4329a108090285350ca68402240a0cd42b1a108090245350ac6840224090bc5329a108090184f14ca6840224060bc52b1a108090144f14ac6840224050e08a20a40c206803e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x32b282a022b2ba19b3a1909891084c3ab0901a504a032d0ea4602938460e1090910a14308504884c814403e04a) h2Z)
 (h2U 0x713547605406453741762635412210985672431078e889e56184900de094179568312047804861da549040de30c16859723410786189d96250840de1061c0344222428608920c10b003e0c9) h2Z)
 (h2U 0x3ab0b0193b2a018a32a1a143a190a9084c33a9a1082dd88330cea4862099210d433aa19082dd48350cea8462099110cd3b2a19082dc30534eca86420b5cc0cd3b2a190822024350eca864208ac60d3c2b21900a2114381284490620a20a206203e128) (h2N (h2N h2Z
 (h2U 0x8d1410159cd515d950448cc84300d0490514181284460604a40a803e00b) h2Z)
 (h2U 0x650545028438675726764413232110a856713420948889ea1950c842209828a75642301906606299d4c900651941689751230488c305a255c48d02220a2a0922221421610a412213003e0c9) h2Z))
 (h2U 0x866054581376043762375248657341221097856430213d92225da14c9004f6a4497658403213d08926195cc8410f5221897654203126260a25d950840ce518189675320413c850a2595cc8104ea92289657320143c44865a1d4d0084ee0c896875324013a23125a1d4c8104e78c296857341202c02a25a15cc9004cc0a4968573204129e28a5a15cc8050dc0a197586341203921a2595e108c4088064965783204120618b015048830c18429003e267) (h2N (h2N (h2N h2Z
 (h2U 0xccc0a80cae6a4ee42468a64282150cea482613eca0d432ba0190d072432d0ae024693bc30d08909142113105029111418203e06a) h2Z)
 (h2U 0x658107464750216546387243152310689753210477b086a61d4c8501dea227a865412308aa48a6a1945080e2a92178a65142308aa28a629950480e2a8a1a1124221310510904c206403e0c9) h2Z)
 (h2U 0xe8ae6c6c0ea808c4ea86ac44262a42130eca86420e03014c3b2a190837fc032cf0a468209da20d3b2c192082764432f0ca68420d04c14bc329a100a5330314cea84602baca0cd32b91a00ac32430d4ea64802b0c60cb52b92180aeb14341244430620a112406203e148) (h2N h2Z
 (h2U 0x56758420147346356827415233210986572143099088a5e1950480e5f181976852410390250661d950c40a1e121967851324098830a59e145080e1d8c195876412308d028a5619d0c40a1e8a1965872314097a18a55a1c8c4125e061c0340a44444860c114824803e149) h2Z)))
 (h2U 0x83447516406753602717355432152231098765432102e381261d950c804b860198756432011df0865da14d0084b724198765231402d488a9e1590c048b42217a96543210214611e69950c480921827a965431021d2605e5a14d0048ac14189756241302aa48a29d58d00489c92176985430122b03061e559084c0aa8a287a564301227228688488884c214806403e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc8c0e28e60c62a8e4aa24686a42152eca8026535180cc3ab10209ce3442b4d0e0248738c90e08a2120612290484608a206803e06a) h2Z)
 (h2U 0x766034635705435741746543212210a87654130283ea06299d50c8420b9427968513204814506259d48d005e50c1c1144222421608940c40a203e089) h2Z)
 (h2U 0xc06a0c420a8c7082906ef0a48426a42112ace48206c9210d4b42a189032b48552aec86420a111254abb218902d5444f50ca64820cb0c25344aa1009ac61834f2ac86402c7852454ab12009b1c14312aec86240c743144ad31188223d0c384241444602a20a812803e148) (h2N h2Z
 (h2U 0x260540576587237247846431523110985764231093b08aa15d890c064ea219a6752413097050a299d50840e5c141a85763421095018a615d90c80654061c0942240c50620a092412403e0c9) h2Z))
 (h2U 0x5e08105509d9814d624c9e5a0c5950c8425e1950c8410944297865432014251065e1590c841094229785643201425086a1d950c84109242a876543201424906a1d590c84109222a8756432014248862a5950c841091428a965432014245062a5590c841091228a95643201424485e69950c841090c279a6543201424305e69590c841090a279a564320142428661d950c840fe06298765432013f818702508920c414418403e247) (h2N (h2N (h2N h2Z
 (h2U 0x19901908d9151d544d0c49484300d048910c1882884446086206103e00b) h2Z)
 (h2U 0x151d9c98d9610150cc5e10c994844261d590c805eaa218a756421308d4489ea15850c0a2e12187a56241308d4289e295904c0a2e0a1a2122220c24610a412118403e0a9) h2Z)
 (h2U 0x30a31c302a02ba19c2b9140ba99210884c3b2a1180b9188950eca46280e5521543ab118a038744512eca46208e80c0c4bab118a02ce24512eac46028b3c90cbc3299200b841890f2ca84206db860c4bab11a0836c1490f2ac84206a8850c4abb11a082300c930cea46280a84314c33a9908226c0c380688482850c114814803e1a8) (h2N h2Z
 (h2U 0x3300a82a322a2b389a0929919085433aa09184e6602d30ea0468339090e04a2122211248460608a20c103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLRLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc0c86ac20a88cae6ca86424462114cea482073fd80c3d3292081cf1502d30ae084273a090e08a2121220a50448620a10a203e06a) h2Z)
 (h2U 0x80a0246ec6ac908d0af0ec66a2484212ceb048602cde10d3b4292180b3748330eca86420e9cc14c3b2a19083a630330cea48620d74a14c33a92180b5c28350cae46820d74915432b91a00b5c2432d0ea46820d74614b43a91a00b5c1834d0ae48620d74515342b92180b5c14330eca86420cc4314c3b2a1900b300c380a824888a0c214223003e1c8) h2Z)
 (h2U 0x4cad0a6ae8c806ecae6c6a886224420f0d2a86402afa223c34aa18812bd88330cea68402a4a124c2bb1a08126884350d2a68240af121542bb1209829a44534eca486208f0924d3b292098241245134ca64208aec60cc52b190822b014384284482602a10a806803e148) (h2N (h2N h2Z
 (h2U 0x41cdd9415c8d9d15048d90c84301501921112142844906089806103e00b) h2Z)
 (h2U 0x158158151195cca1d60d1d0c848c4426195c48d024ec22a78654230193ca062595c8d0060d921a7865413208da30a9e158c5082120a29785614203934286a19d504c81f7062c09422484416049411418403e0e9) h2Z))
 (h2U 0x1c550d59d8150c09d515cda19c4c908442619d48d040f0e0298675234013c380625d950c840f050289765432013c14065da150c840e02429768543201380906619d48d040c9a229867523401326885e61948d04097982798652340125e60625d950c840af12289765432012bc485da6150c840c88c276985432013223061e5950c840bc0a287965432012f02861da550c84084062876954320121018644450848c214814403e247) (h2N (h2N (h2N h2Z
 (h2U 0xecce0c688ca0a86e4a8a622464212d0ea802473de20d432b9a0094f62434ead04206941830e04a11242113105028a0a10c403e06a) h2Z)
 (h2U 0x1c94194d4084d45d9150c4d1098841e5a1448c1226441a8657132407c488a29a54d0842219429a685134028b650629d5884d022d922c09422413104906105087003e0a9) h2Z)
 (h2U 0xc6ea0a8aec804ce68a6d0eca4826242130cea68420dc6125433aa1018b2344550cea84026aad10bd432a109836e30534d0a48620dc0a24b43aa1009ab318352eac84260d98514c52b12081b3e14352b0c68402c68323c2d31a0092f80c340648442620a112412803e148) (h2N h2Z
 (h2U 0x40536063265434578274253141120968751430298a90661d9448c1257a217a8651324098460a299d4508c2379426a875241038ee505e2959084c2290a29768514230830189a25d450c09e4061c0542240c44608a20980d003e109) h2Z)))
 (h2U 0x15d90dd585018d1501c59cd950c48c884261d95084c09ce0296587421032718061e55908c407d48467a854102320d206159e9008c47e422a9765432101f4c2269d610048c83301965a7420311f8909a629508c049b1448976a4320126e4a15e69908c049b8c47895a4320126c2a288448520890c106103e187) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x1082a1bba3182b0b3aa32989190854b3aa10985082830d2ea048273fc60c3cab00a11cf114330eca8642138c30e01a0922228284490888c113003e08a) h2Z)
 (h2U 0x6047467505465483757433121232107a86514302819405da5609040e05c218a795234107e0509ea25490c05f494168a752134080a309a295c84d02008a2c05242243085026109806403e0c9) h2Z)
 (h2U 0x8ecaa0908d0e4ae6c042ea68624c462150eac68240c618153c32a1908318508f30ca642088ccc0c4ab52109831a24514ad286204bf490c2cd31218831a1890b52c68024bf460d32cc21900a930c94ad1268042a4c31432d4a18812230c3806824824908c0a80a803e148) (h2N h2Z
 (h2U 0x126053734605454328746453612210978651324093f08a9e194c48125d28198765421038f8905ea1588c5025a122789564230180828625d94c900621061c09406484486208a0c20c203e0c9) h2Z))
 (h2U 0xd5d91541d18840dd95d0e21890508c84261d950c8410a60298765432014298065e15890c40bac2297856243012eb086a1d9490c40baa42a8765243012ea90661d950c840fc18298765432013f0606a1d948d040c1942a87652340130650661d5890c40c192298756243013064869e19490c40c18c2a7865243013063065e1588d040c18a2978562340130628661d950c840b506298765432012d4186824888a0c214223003e247) (h2N (h2N (h2N h2Z
 (h2U 0x1d1d90184950dd5950854cc84302501921121882884846109106103e00b) h2Z)
 (h2U 0x559d1d89160d811cdc48d49048c42a15d8d0805f2a41a75684312088a88aa195c8500de0a21798651234090860a5d9604d082320a279658124039042861d5a45080e26061c1140621424608a40980c803e0e9) h2Z)
 (h2U 0xaca6ec08aa70e8870e44f0c8642422112eca86402e76225433a99020b1448550cea642089e920d43ab21018b0444530eac84206d9110c532b9218839a24912eac84260d649144bb2a188137018312eac86204b1c50cc2bb11a083450c930aec48260cec314c2bb118822680c382280c82860c414214803e188) (h2N h2Z
 (h2U 0x829a282a323b0bb1231a89190854b3a920984db2830d2ea4082736460d342b982094cf14330eca8642135430e01a21222222844a0888c112803e08a) h2Z))))
 (h2U 0x3a32b02a1b829b228a431c239494339188904c3b2a18810d9c0330eac8624035e144c3ab2188109c84330cea62840355224bc32a10980cc4852cf0a8240632d20cc3ab2118809e4492f0ac842601a9114c3ab20099068442f52ca86420324c0b4c3aa11880cf288d2f0a846022fca0bd42b1920809624914eac8640218c90c353a9a0900cf190cf30a6428034061434baa10188c01830f2ca862402585443d2b189200ad144f14ac8024622450cbc329a1080a80d130eca846201e0324c3b2a10980700c530eca860241bc30d029091418429003e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xec0a8cea4c80acb08684a264226130cea8240741610cd3b290821ce12432f4ca4028741c50e08a0920a28310482888c40c403e06a) h2Z)
 (h2U 0x1581c50d9411c589d91960904cd4842299d48c411ebb0198567143027a8886299d5048c1eb142986751324079c309e596048d01dd0a279658142037702861d5a44c901e4062c0542220c24520920c213003e0e9) h2Z)
 (h2U 0x382a0322baa1b02432aa1bb1989091084b2c3a1009aef88350aec48620bb98253acb121882654894eb2c4826099d21454b29900a25b3030ecb246820bb4923b44a9a0902ec1850b52c84206bac60c2bb491820aea14582281484520884a806803e128) (h2N h2Z
 (h2U 0x3520637450367174675351241432097586234019485065d5a10c80633921a5786342108ce30a95da0c9042520a2a65871324087418a559e0c48121d061a2120624424604a212223003e0c9) h2Z))
 (h2U 0x158420dcdd95099d14121da544d0c8844225d94c9040fd50289765324013f540661d94c9040b6c4298765324012db1069e558c9040fd282a7956324013f4a069e158c9040b6a22a7856324012da886a1d9508c40e0942a876542301382506a1d5908c40ca922a87564230132a4865e19508c40ca8c2978654230132a3065e15908c40e08a2978564230138228661d950c840aa86298765432012aa18702490850c412418403e247) (h2N (h2N (h2N h2Z
 (h2U 0x982922b82333a9a3aa329099188453ab21900d2430350eca206853d4a0cbc2b009a14f514330eac8642143830e01a05212283045048a0980c803e08a) h2Z)
 (h2U 0x6715646035041654823745313221098675231408e1809a1e54c9041edc2268795314027e1086a5e148c50225a22896a5231048de50669d948c41227921a2121224308502940c106403e0c9) h2Z)
 (h2U 0x130b02182a1b0aba43b439aa9a109084bb42a118835388312cea68420cea1144b3a9a10826184352eca64820e3980d4c32a189038d50552eca68420cb540cd2b399200b0d242d0f4a86420aec60d44ab18920383145512ac64802be850c533a9218823d0c3822884844a0890c414203e168) (h2N h2Z
 (h2U 0x159415198dd4945e461d0490cc904261d9508c42624228a7654213099250a299d44c812651418a765213408e448a29d9504c0a5b92197865341029923065e19508c064b0a1a7865342108e218a619d508c0639861c0342242450608a092419003e129) h2Z)))
 (h2U 0x1519dd59019148c1d19c611a05484c88c421e55900c48cfc849785631204331086a5d950c048cfb08a876532104330906299d504c08c1144897654203122c50aa5d590c408ca128a96573014231a48a1e59504c08ca0c4869753104231a30a5a95d0c408c10a8a79564023122c28a5961d084c09c06296587421032f818701510890a411218103e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x60a0c8a48cac9068e84a2642260f2d4a04863460a0e02a0922228310490884c10c403e02a) h2Z)
 (h2U 0x36540546605332747482245132110987654213087780aa1d588c5021d222978564230187288625d950840e089218796514302858285a61d490c41fe062a1124220c24620a112418203e0c9) h2Z)
 (h2U 0x3282a228c3382b3993a33439909a19084b3c29a0903354452eb0c68204cd110cc3b2992083283092ed0a68204c40a0cc33a91a082e524930cea682048c890cb3c2a18902e11852d0ea46802c94524b43a9a0902751452ed0a68240c8c314bb429a08130e0c340a40c48860c414424403e168) (h2N h2Z
 (h2U 0x65054052664573745876243213211098756234018cc885ea19448c125a9418a76521430934489ea1584c8121192187a6521340982289a61d490c05f3861a2120622428610a412118403e0c9) h2Z))
 (h2U 0x2bb03aa2329b9023b3b2a29899118884c3ab1a090248a052f0ac648208fe424bc2b190a024190534cea6820491ca0cd32ba18812462432d0ea846029146242cbb1a0092441832d0ae8460290c523b52c2188124214380628428608a20c806203e128) (h2N (h2N (h2N h2Z
 (h2U 0x1958581c804d5d51c50914cc84300d02911111822824505405806103e00b) h2Z)
 (h2U 0x605205615670543671762314243210786593412081708a9a2550c48205a426a759214038964861ea544900e258c15a8973421091c18a5961c8d00647861c0344224288460608a20a403e0c9) h2Z)
 (h2U 0xa64ce84cead0e641068ec8a86a4222130cea64820c558244bb2918a031560530eca86204e7180c3b4a921883774890cf2a46028e7520cb2c39218827e4492aed084062d79113c4b2a1098377304d12ea64208e74c0acb3c12180b5e248d30ae842609f8913b4c2a18813a5182cf2b068042d7c513b2cc21900b5f0c9822884848850854814803e1c8) (h2N h2Z
 (h2U 0xac0a40a8a4c6cac8e862462428112eca086253b980d2bc3082194d5442f0b2c462813bc30e08a2120612282488508940d003e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLRL : E19B.Tree :=
  h2N h2TRLRLL (h2U 0x8a10e20aec6c082aee86a50c6906ec6442214f0ca6248019b0153c32a1809065c0330cea82640192224c33aa091805f8852ed0a8064215620cc32b98a1004b84930cae8064211610cbd2b219080635034f0ac8624018914534aba1018861442f34ac84260180c0b54ba9a09004c290d52ea64280124a1354baa1810844282d52b06824017c94354ac21018856243134ca84620178624c532a098105d182f52b068420170342b53c98a1005b0c90eb4c8420615030d10910c11280a203e2a6) h2TRLRLR

set_option maxRecDepth 100000 in
private def h2TRLRRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xec6cc08e0c86a86ae886242a442130eca206853b220d4bb290209cf928314eac208653d890e04a1124211302502940c206803e06a) h2Z)
 (h2U 0xa0a8ce4b0a8ec62d08d302e286464210f2ac84620e6e12543b2992083b448930eca84260ec121543b299200b9044930eac84062de9113cc32990a03a9284f30ca64208eb4a0bcc2b190a031624512eac64208e7890c3cb2a1081bb41830f2ac84026e4050cc3b29920837e0c930eca86240adc314bc329a0812c90c3806844828a0c414418403e1c8) h2Z)
 (h2U 0x502c0680a8a86ce6ec30eaca68244212f0ca84206a9640c4bab12180a2884912eac68204a5610d4b2b921882aa44952cae48260aa5113b542990a029f184f34ac862408645153cab1a08124a1430eb2c68420a243253acb21810a800c582281450520904c212803e148) (h2N (h2N h2Z
 (h2U 0x98d599d4115c8d44d1084c84300d048850a181284460640a40c103e00b) h2Z)
 (h2U 0x1501595a0d5d8991e1cd090c44c8419e614490c24cc4297865243108a2889e5a144900e3b94189765412039284861e5948d0064d0a1798653421085618a61d950c805e4861c0341248428620920c10c403e0e9) h2Z))
 (h2U 0x54660544037655763483728627321121097856231403af20a5e158d0480ea48196857431203a708a5a15d0c084e7c21a68754321034e9129a1d50c804c7241a68574321030e8929a15d0c80481a217a856431023b0606699d4d04808d1419a6574301235a4861a9d50c840c08c4a69754312039030a5a1d4d0804800c195867342102f0192959e10c480be86298765342101f618708504890c09440b003e227) (h2N (h2N (h2N h2Z
 (h2U 0x2b0109a3ba0b12433a09929928854bb292018d00602ed12a2084747060e08a2121210a90484608a406403e04a) h2Z)
 (h2U 0x6604505445671286773623543121098567134028a8886299d504c822914287695134207fc309e1a5450c0a258c187659134207ee289e196450c09dc0a18657913420890189a165c50c0a0a861c0540622428520920c213003e109) h2Z)
 (h2U 0xe8c86ec0a8608ea4ec8d06a64242a2130eca68204d9300cc33aa1900b1184950cea68042c45114d342a1188361288f4d0a48260d84a14b43a9a08134e1832ed4a46820cf43243b52990a033d0c544241448610a112812103e108) (h2N h2Z
 (h2U 0x1414158959c50dd19c4a04c910c842a19d4904c25ea22a97651230498c606a195c4900e0d921a78651342092630a9a1d44900e1a0c1a8765431207c028a9e1589040df78a1975864132090818a9d6188c41249061c0340a42430608a212814803e129) h2Z)))
 (h2U 0x702460543015678473536478726315212098675432012518066195d0c80480c2187a653214024ea0a9e5950c40893281867a53402124a905e6994d08408d98468a7524130248609ea5950c408899816a78543210246511a1e94d00489114159786421301e6489a9e150c0847312158a764213020e289a29d4d00487d0a1687954310224218684490884c41120c803e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2cea20a8e904686ac86ca64242130eca0642943d80d2b3c098214e3442b12ce4082739050e04a2122220a824906109107003e06a) h2Z)
 (h2U 0x18114194d85c14961c4dd048d08d0421e59484d01efc8198657312407e908669d94d048200301a68754231079c905aa55c904c1e712189a75134207e830661d950c841fd061c2140a22284450620a80a203e0e9) h2Z)
 (h2U 0xea88ac8c0e4a0ace4a8706c264624212f0ca68204c4b00cb3c291a00b118894ecb064082c45114bc32a18812ea30312cea48620c18a24c32b921882582494d0ea8426096061534aba109830614540a44430620a112406103e108) (h2N h2Z
 (h2U 0x746035735606983254742213541210985761430295e9069d5a0d080659a218a5763142094e50a2559cd08425a1229768512430896309e5a144d00a230c19765812430832289e596050c0a058a1c0540624424608a20c807003e109) h2Z))
 (h2U 0x627505470452665842157369387134312098765432104218065a1d48d040f4c2498675432102e5086a19d4c8500f4a22a6875341202e488661d950c840fe9819867524310416512619d4d0804ff941a867543210354492299d50c084a0121a68754213041630a9a1d50c084ff8c1968753412035428a5a9d4d0804a00a1967a54321035e1921da94d0480d7862976854321031a186814888a0c414224803e227) (h2N (h2N (h2N h2Z
 (h2U 0x140541d185cd948850d950c84300d088a1091882884446086206103e00b) h2Z)
 (h2U 0x141c98145d950d5c6118850c8d0841e2594490c2114218796514320900a0661d944d0821722189765432108e6505e6194490c1e012187965432108c6305e2594490c221861c0940a48448610940c20a203e0e9) h2Z)
 (h2U 0x3aa80b3ab203229a4130bc19211899083cc2b2190839b90350eca64280d6921543b2a190831448350eac46280d7511543ab1a10835b44312eca68402dd8a0c4bab21900b8e242f12ca82640e346143cb299200b2d182f12ac42860dd45143cab19200b7414312eac428609003144bab19200a3f0c381281450850c214818403e1a8) (h2N h2Z
 (h2U 0x82ba0aa33992b439a3299891084bc2b218814d184350eca8620534520e02a1124222310510890c086203e04a) h2Z))))
 (h2U 0x382b23013a81b3aa14329abc21439899208843cb2a19080b89030ed2a864202e220cc3ab2091807d5052f0ac8240619540cc2bb2091807d4852eb0c8240619520d3b2c1a1080b14512ecb0642802f11153b2c208118a644312eac826401f4c23cc2b2081186530312aec826401f4a23cac320811865282f4cb0682402c4943cb2c192080bc248f4cb08240629890bb4ac1920804c148cf2b064280130513b4ac21081844142ecb30648201303233acc190a004c0c4ecb308420611030e04a050c1880c803e2c6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc40c0a8e6c884caeac8a6262442130eac0462942680c532b982095082432cb0e8640339c30e0292111214308502890c115003e06a) h2Z)
 (h2U 0x54217035164737536875341265210798564312077d08a9e1950c481e8a42a78564312078288a61d94d0409e6221897564120379e4861e5585080de78a1c0944244441610a40c106403e0c9) h2Z)
 (h2U 0x2b022839322bb18c1bac3120a119908543b2921882df48950eca68240b4121543ab121882ad44914eca84260b3ca1453b2990822c228314eac642089f490bc4b2918a02e11850f2ca48206b8060c3cab12081ae314330eac46820934324c3b292081a1f0c380684450844c414418403e168) (h2N h2Z
 (h2U 0x184150118d951c9cd5e185490c8c4425e1949040e5222169785421038fa505e615848c123092176a852413090e30a1e59490c42420a2697852341088c1899e254c8411f2061a2120624424604a212818403e0e9) h2Z))
 (h2U 0x1d159951d8150cc1d15d609218c8c84844261d58c8500fb50298756430213e74066195cd0480fac2298657340213a30869e194d0480f9241a675834210392885e6158d0840cf18497a56341022a0606299d4c9040c19448a7653412038e50a619d50c8047f14197865432103463125a9d50c480bf8c186957234103222929e558d0048a28a197568324102fa1929d5a0904c0e286298765340211f0187024888a0c414112803e247) (h2N (h2N (h2N h2Z
 (h2U 0x12031aa2982a1bb2bb0b1a9210884c32ba190852184352eca4286148180e10a1121221248448640910c103e04a) h2Z)
 (h2U 0x1559d814d411c9a1c49d1048c8d04261d58490c23460198657234108ce88625d9450c82161818957631420862505a61d448d01db0c16975812340880285a55e048d020e861a2122221424608a412412203e0e9) h2Z)
 (h2U 0xe28c6ce80cb08ace0a870e6aa642442112cea64820b2220c4b3a89a1033c84512cea468209a610d4bb291a082c850352eca62840cf11154bb29920826944334eca46820e20c0c533a9920838828352eca4862088c50c4b3aa11882230c381284490620920920c203e148) (h2N h2Z
 (h2U 0x1d195cc0d4415118e4609858d508841e6194c50824cc22a786541302994a069e19504c823722298765431028f888629d9490c4237922896754130296a485e2594c9005e98a1c0942248441620920c20c203e0e9) h2Z)))
 (h2U 0x1414d9d815049218d4e515e05d90c4884261d950c840bbc8897685321402ec90a5d960c9040bb224987563241026261261d94c85009898289765421031e2606259d4c8500b794289675321042a25062595cc9040b792489657320142a24865a1d4d0480af8c896875321402d630a5a1d4c8410a70c196857342102be2a25a15cc9040b58a4968573201429c2865961cd08409986896587321041e018700d108890898429003e247) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x31b102a00b19ba2b390a921a29084532b821894db2432d0ea6208536060d34ab9081a4f91432f0ca684213a030e0190912218310510888c114403e08a) h2Z)
 (h2U 0x560261765437460641475412335210987561324084520a5e194c841218a819765814203860885e596108c05f5121986753421085430a5d5a090c4202862c2142220c24604920c20b003e0c9) h2Z)
 (h2U 0x2b022ab241822b90bb12b9c09a1118853c32a1081ad05032cb0e86402ca9124ab3c21081b3044312cea64280cb4a144b2b990a027b24512eac842069d490cb3c2a18903051850f2ac64280984514bc32a18812d51430ed2a64802a343243acb190a022a0c580a48441850c412418403e168) (h2N h2Z
 (h2U 0x716054347605357128236352621140a796521403984a069a1d5048c23b242a8675214038fa905a5e14c508238942798561324094e48a1e5585080e608a1869751243082c189e5a144d00a02861c09406414486208a0c20d003e109) h2Z))
 (h2U 0xaad0e6e0a6c8408ac2cee82268442612cf0a842068c920cb3ac21098232444f30ca8624087cc13cc2b2188121f302f2d0a648028c0a23c2cb1a08122a282f2cb0648208c0923c2b49a09022a244eb12c8620489060bac34a189022414542248442842c414206803e148) (h2N (h2N (h2N h2Z
 (h2U 0xd9814c158d51d91504c85088430450190511218310508908c406103e00b) h2Z)
 (h2U 0x1d4995181141515c8d18c4d0c488429e15904c0a46e01a796531240848a09ea2544900e0c14169a8523140918309e5699084c245862a05242223044908c0c40a103e0a9) h2Z)
 (h2U 0x3029a40cbb0319423a99429ba1a891084b43a99020ba44852f0ca86024e8920cbb2c218093a4442f12ac48602ba4c243cab21018b9b30512eca84602c54a24c3b29a09039128530eca68204ddca0c4b2b91a0839c24930cae86204e7490c34ba91a00b771892f0ca86240e7c61434ab91a00b911492aed0468209f8324b3ac1a0092ae0c3812844818a10898828803e1e8) (h2N h2Z
 (h2U 0x2ce60c6eca80e6a8a6a8642484212ed0a428613b220e02a1124212310510910a10a103e02a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLRRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x30b2029822b29ba3b0aa1909190854b2ba18094fb2434d0ea208653a860c352b881924d914330eca864213c030e01a21222122844a0888c114803e08a) h2Z)
 (h2U 0x750726567160413724534143235210a857623401778906a159c8d041de2228a576243017785062959c90c41de122986751320477a3066195c4c901de8a2c1141221421620a10c407003e0c9) h2Z)
 (h2U 0x23ab02a02a2193aab0bb43911b0990854bb2a1810ace60552aec68042aa11154ab392009a76443350ca46820b34c24b452a1180a9e188ed12a64028aec60d3c2b19200a99149152ca842069a850c52cb1a100a3e0c930d4a8624092431542cb218812180c381280c82520920a812803e168) (h2N (h2N h2Z
 (h2U 0x154140d59591d1904c8d084842884818850a1842844828c0c114403e00b) h2Z)
 (h2U 0x19d0c5c81941511c599d44c9094c4261d94d080630e017a68532410784509e9a54d0806211418a7561234078a48a5d69848d0250862a1114212310504920c20a103e0a9) h2Z))
 (h2U 0x53574670254660354184758637312412096875421303cc90a5a1d50804cba24196758324103cc89259d61084c0b9a2296857420132e4885e255908c04e598489765420313be50a25d5908c40ef124897564213039c48a1e594d0084ee0c887965420133a43061e558d0804af8a887956423013722921e5590840ccc8a197856341023841a25e159080c480862978654210321c18680c828890c18429003e227) (h2N (h2N (h2N h2Z
 (h2U 0x3b012b30229ba2b3a2190990a884c3b2a190851ec0330cea6240946c30d04905142143105109111118103e04a) h2Z)
 (h2U 0x1d551c581500e195c4d9c9850cc884261d94508c1e848198765142308c2a066195d084c22ba21896752431079e5062595c8c501de12189675213408aa306615d8508c221061c2142221424604920c20b003e0e9) h2Z)
 (h2U 0xc0a8ead0c2e60848506b04ce64282a60f12ca46280de6413c4ab21810ae0844f12ac64028afe10d43ab12180b6c449152ca48206d44a0c53ab21180b53249152ac48206ae890bc532a1890374185152ac640829483144d2b21009a5a0c384284444604a04c80a803e148) (h2N h2Z
 (h2U 0x607505467263445838763435212110986751342097c90a6195d048c21f222985761430297888625d94c500a5f181897564132097848a2559c5080e1f121897651340288e286619d4c508223862c1144241441848c114814803e109) h2Z)))
 (h2U 0x637852207484057665871825564141323097865342102ad805e6194d0840a25018657a3214021108959e290c8407442197a5634210288a06559e88d040842249768a341201d0885e6958d0840ab181598a723410210511e56a0d048074141689a732140210309966a10c840740c1568a9342102aa191e1aa50c480aa862865a94312027618642448604940980a803e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x4c6e6280a8846ccea8c6aa2442114cea64281444a0e02a1124222310490890c10a103e02a) h2Z)
 (h2U 0x47650760463627453476521313251069785341207f710a9e560d0409fda216a98514302830505aa56050c0a0a92179a851432082a309e696050c820c0a2a1120618302510940c206403e0c9) h2Z)
 (h2U 0x3ac3a3302a1829b22392bb11189098852b3c11a08327c0330ace26480c9a814c2b392188275a034b0ec84602c9540c4b3a8a19031f284f4d0a48602bb0a0cc2b5121882332434d2ea68240a28613b542a1900a25182ed0b248620c2850d32bc91a082540c3212284286109111119003e168) (h2N h2Z
 (h2U 0x59cc15918150cdd49e0994c9085042619d5048c252c22a867543102974506a15d89040e12921967853420196a3065e1584d00a2c0a1975861243096618a5d618d0805f6061c03422424506209211218203e0e9) h2Z))
 (h2U 0x161c8d8115c904ca1de0c9a58d50d4484261d5908c04f6284978654012342ca06615d908c40f6244976854013242c90a5d96100c84bba2497658320413d888a5d5a0c8050f622189756432013d8621e61950408d0b18189576432103d8521e5a15040c90b14279658430212ee4a1e5960c0904f612279568302143d848661d950c084fd8c889765403213f631219d64d0480fa0a868759314203e8291da164c8410fd8a186579341023e81a1a15e4c5008fa06476589321403f618b045049051061831003e2c7) (h2N (h2N (h2N h2Z
 (h2U 0x15c14190d18c9d45915ccc488430451090310a12301520888c414403e00b) h2Z)
 (h2U 0x15c985951c10594d21d8d04c8d484261d950c841df42198765324108ca90661d9508c420ba2189765234108ca50625d9490c420b92187965432107a23061e5950c841e08a1c2142241444608a20c806203e0e9) h2Z)
 (h2U 0x2302a3a2b101a3a8c323143891a99084b43a9a00938c5032caf048062dc9114b2bc12009b86442f2d0a86420a98a244b3aa189032828512cae86420c3c9244b2ba10982e224512eac86024dc490bb44aa1180b841890f2ac846209745243cab21009a8c1432eb0c864209783243b4aa1018a8b0c581241441850c212819003e1a8) (h2N h2Z
 (h2U 0x83033932a22b9b89229909298853cab0a011cdf30352eca48207360a0e02a0924224310508884940c203e04a) h2Z))))
 (h2U 0x302a012433c29a3203a9941b3abb119908883cc329a0900b0904f30ca682042c240cbb42a18900b08852ed0a862042c220cc32b992080df60930eca864202b9814c3b2a19008ae60330aec648203792253b42a189008a4854ed0a8620422920d3b2c1a09008c4454ecb06820423110c4bab11a080de308f50ca68240228c13d4329a08108a302f4ad086240230913d2b42188108c242ed30a86420338623b4c2a1890086184ed30a8620421860bb4ac21890078144ed2b0862041e050b3acc1a0900780c4ceb30682041e030e08a210914814803e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2b822b11b42033aa3b21a89109884c2b39081a50b4432d0ea840273a460cc32ba0091d0214330aec0628541430e04a0322221430604a412412403e08a) h2Z)
 (h2U 0x55067036565742724746143223110a8675241307c090a6159c90c41efa2289576134027b85062559c4d009ef12187695421037ba3061d9650840ded8a1c0344222428608a20c107003e0c9) h2Z)
 (h2U 0x33a9818b2b213a00b943b2a1a0929188434ab992082979090d2ae642809c24154abb210982fe60550cea64802be4a24d342a18092d228350cae68204bf490cb43aa1180af81890d4ea86024bc460d342b9a0812c314380684450510890c806203e128) (h2N h2Z
 (h2U 0x1c580d5591c150cd1d85d10c944884261d58c490223c819875641230826a06619d4c490254a4189675312407f25062595c8d0420d121896571324078c2866159d048c1e2061c11442214246048c0c40c403e0e9) h2Z))
 (h2U 0x687507864563877026148235432423151097865432102e11065e1590c840b8421a8765432102e0906a1d590c840b82217a965432103ee611e6194c8500fe1828a765430123dc60661d950c48092142a8765431201d250661d590c48092122a8756431201d24869e1950c480920c297865431201d23069e1590c480920a297856431201d228701508920c414406403e1e7) (h2N (h2N (h2N h2Z
 (h2U 0xaea8c48ec60ca8e6c86a24462212f0ca0642949940cc33aa0118d232832cf0a4860343460e10a05212244216109111119003e06a) h2Z)
 (h2U 0x1415d01518d5991c8a11c850cc48425e9950c8423ca8297a65341028f0a069e1948d0063ba418a756312407c048a1e95904c82160a287a56243018482861e5944900e35861c09406444426108c0c80c403e0e9) h2Z)
 (h2U 0x2a80c03ab133aa1a343c2a0a189118844b3a91a0839188350cea46280b45215433a9a100acf48330cae46280e09115432b9a10830444312eca84620e40c0c4bab1a100aad24312eca28640db46144bb292180b691830f2ac64280b305144bab12180acb14330cea42680a60314c33a99200a970c381281488860c214814403e1a8) (h2N h2Z
 (h2U 0xa0a062e4ec8aecce22486864a212d0ea2048734620c4b3a9a0094d02834af0c8024732c30e08a0920a18310502908940c403e06a) h2Z)))
 (h2U 0x65160543075264375584177823342211087956342103792121e558d0840ddc819785634210371086a5d94d0480dbb01a8765340212c090669d9508c40d9144897653214024e50aa1d950c48093141897563214035e48aa595d0c408d712187a65432103543121a5d4c8500d28c2a7865431202803061e559084c08f0a296a574310223a2865e194d0480a9862987653420127818701510890a411218803e227) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x133181b202a231c3b2a09aa909084c3b29a0094f784314eca642813d490e02a1124222310490890c10c103e04a) h2Z)
 (h2U 0x21d8c0994d95d01d5914cc5090844261d950c8421f602897652430186c606259d4c90061014169875432107e43099e2550840df18c1a2121224421608a212812203e0a9) h2Z)
 (h2U 0xe86c06a806ea6ac8ee4c4c642a284210ceb248260d0a1153b4a92188342488f0d4a64082c88a13cad31a0812af28330cb464082c68913cab41a08133e242ed14a64802c686252cc31a00933e1832d0b464802c885242cb51a0092af143806824505048c0c406803e148) (h2N h2Z
 (h2U 0x19d810cd5d81512195e0c950c448841e259484d0214c21978653241092ca065e194850c241a2189765342108fc505e6194850c1ef1217896532410868305e259484d0204061c0542248444620920c20a203e0e9) h2Z))
 (h2U 0x3ab2232bb03a98122b9a2a33909899084ab43a1009a6e8832caf0842069b610d433a9209826c6054eb2c486209892253b42918a026b484f2ad06824091491452b4a1081a3e2430af4c486029a8623b4ac12188254149822824825028c0a806803e128) (h2N (h2N (h2N h2Z
 (h2U 0x1d5941941918d50c4c910c8484301508921111882814906109106103e00b) h2Z)
 (h2U 0x506124574036217587534321531609a765341208eac0a69d950c40a1c301a87654321086c88a29d948d0421012278a653420192630661d9450c8246062c0942241421510940c814403e0c9) h2Z)
 (h2U 0x10a2ae4c8c6e40e8f0c6a86484c26a212f0ca864208b620cbc2b2190822d84350eca864208b520d43ab2190822d443152ca864208b4a0c54ab2190822d242f34ca864208b460bcd2b2190822d14381284490620a20c206203e108) (h2N h2Z
 (h2U 0xcc06a0c62a86acae88a6442842130cae082653c910acc33a18094e7242ad12e620853cc30e10a0920614302488520680a203e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRLRR : E19B.Tree :=
  h2N h2TRLRRL (h2U 0x3a94302a1b40aa383c9c11ab92412b18a1084c3b2a181089dc032f0ca8642027240d42bb2109809b4852ed0a846201a120d3ab41920809b4492ead082460269114bb2c20811867442f50ca8264020cc23d432a018904d30314aec86240248a43cac32081188b28314cae684201e8943cab418a1007d24912ace846201c890c34baa10980931850d2ea8420618460cbc2b192080931490d2ae6428021851434aba108185714330ace68240200344c2b3a109804c0c530ace8602412830d028890c18828803e2c6) h2TRLRRR

set_option maxRecDepth 100000 in
private def h2TRLR : E19B.Tree :=
  h2N h2TRLRL (h2U 0x1d005941a0d5194921c414d0a21cc9d90c8c442561d90c84016c84958764312005b20a561d90c40816c81957864321005111255e190c48014442957864310205110655da10c84014424957684312005108a55da10c40814421a85764321005ac12a15d90c48016b02a85764310205ac069d6190c84014244a75864312005090a9d6190c40814241a7568432100508929d5a10c48014222a75684310205088661d950c84012184987654312004860a61d950c40812181a7685432100345129da150c4800d142a7685431020345069d9610c8400d124a76584312003448a9d9610c4080d121967854321003431259e150c4800d0c2967854310203430659d610c8400d0a4967584312003428a59d610c4080d0a1c114414806803e425) h2TRLRR

set_option maxRecDepth 100000 in
private def h2TRL : E19B.Tree :=
  h2N h2TRLL (h2U 0x6574238567704652820843517654837613120965874321003f80a5961d0c8040fe01968574231003d20a5a15d08c040f481957684231003b09259d6108c400e4229675842301039086a19d50c8400f302a86754320103cc069d6190c8400ea48a76854321003890a9da150c8040e241987654321003660a61d950c8040d981a869542310030511e9659084c0099427a596421030265069d964c90400d1247a56842130032489e95a10840c0c921867953421003432256a19048c00c8c295a8641203032305da1650c8400c0a885a694123002628a169a50480c098a1765983421002e1a295a24c90400b864965874321002c18a5961d0c8040b061a111414223003e3c5) h2TRLR

set_option maxRecDepth 100000 in
private def h2TRRLLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x32ab390212821aa3a9a18909b10833c4a92180cf78832f0ca486033c110e02a09222183104906046206203e04a) h2Z)
 (h2U 0xe8aa6c0ca8c0a24ea9308262464826130eca48206ca210d3c32a11883104494f0ca84260e61114d3b2a1810bae285350ca86042c80913b54a9a100baa1890f52a68204eb060bc53299200b08149314ca46208dc050d3c32a1900ab30c950eca86042b14314bc32a18092bb0c341241450602a412418803e188) h2Z)
 (h2U 0xaae8c660ca4e80e2ae6ca848c4624212eb0c468209fb024bb4292081a764832ceb0862409e5114bb2c2188127c442f12ac64820938c23cc329a09023f304f0ad2862409c4913b44a9a081256182eb0d26824098c513b42c9a08126814340644442860c214806403e148) (h2N (h2N h2Z
 (h2U 0x8c1459155d89d150c8590c84301508921106123044a0884c10c803e00b) h2Z)
 (h2U 0x50505673447652763542421313210965871423087b10a959e05080e1ea21975863420191a5065d5a04900e49121a57861243092430a95da0d0842468a2c0944240c28604a412406403e0c9) h2Z))
 (h2U 0x519815100c9d9cd154e1ca118cd4848425e194d0840e1c419685734021393086a5d58d0840e6304a975634210396c069e5590c804e52819a67543210364512a59d5084c0c19428a765431023045066995cd0840ae924a96574213030248a29d58d0408a6921a79652413038e30a1e9950c408e30c1a79562314038028a1e958d0408b28a1a5768234102fc192a159cd04807a862a7856342011e8187015109089411418803e247) (h2N (h2N (h2N h2Z
 (h2U 0x4201bb081232bbaaa38b192a190843b529018a507482f52ca840633e4c0e08a2121210b025205206106403e04a) h2Z)
 (h2U 0x76346506723026567543152312410a78654210388b806a61d4c4901f1a4298a6531420886309e2958508c2040a2a05212243045108c0c806103e089) h2Z)
 (h2U 0xc0a40ac40a884aec6ecaed088626242112eca86042d6e8144ab3a1810b2384512aec84026d5a10d4abb1a100b46448f50ca64820d60c2533caa1081b4f1832f0ac68402c885244d2b1a0092f314312aec84260d28313c2cb12081a430c384244444602a08a812803e148) (h2N h2Z
 (h2U 0x1d8159d50151cd09860d890c9484c42619d508c421f421a87652431087c88661d94c50821c181a86751342087050661d950c8423f8c1987653421084c286a19d50c84213061c0544242448610a412212203e0e9) h2Z)))
 (h2U 0x40bb02180b9b2aa13b1cbc12348a92a19084bc32a18900d68852f0ca8620435a20cbc2b218900d68452f0ac8620435a10d43b2a18900d648550eca8620435920d43ab218900d644550eac8620435910bcc32992080e430914eca8624038cc1453b2a18810e330330eca8642034ca24c3b2a18900d228530eca86204348a0cc3ab219080d324930eac86240348914c3ab218810d22434f0ca8642034c6253c32a18900d21854f0ca8620434860d3c2b219080d31494f0ac862403485153c2b218810d214330eca864202f4324c3b2a18900bc0c530eca862042f030e04a112418828803e346) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x13b0299828b43aa39aa32990a10832cbc182094d684330eac2480743910e02a21222223085204906086203e04a) h2Z)
 (h2U 0x15774506534760453576432123210a7865243107d980a61d5890c05f660168957213407e108aa61d484c11f8241a09222283085088c0908c203e089) h2Z)
 (h2U 0x39b220bc0322ab9b02a1a433a891910844b3a9218825784912cea48260a821154bb29180a2bd50352eca68042bd51154bab1a00926444334eca46820c14c24d3ab12180a25149152ac48206b4850d4abb1a0812930c382280c90620910940c203e128) (h2N h2Z
 (h2U 0x1d980c8d1d8150d95d21c5148c548429e194d048251a82a7856341028d4a06a19d484c1254a41796581324095648a5d96050c81e90a2876591320481c285e15a448c1226861c11406214246088c0c40d003e0e9) h2Z))
 (h2U 0x1419011940d1d99c91455d2561884c88c42619d4d048103d0898765430212d90a261d94c8104dc422a68753142040ea129e19500c84b6224a786530241370889e5a150408cff94198765432012564a261d9500c487f12498765402132004869a6150048cff8c1a7865430121fc2a29e19508c04958a4a7865420132002865da15084c0ed06297685421032ae18700c90888c412418203e207) (h2N (h2N (h2N h2Z
 (h2U 0x339b02829b239ac3b129a0a108904c3b290a01d19883134ca0246945c60d3cb2809a151f14352eca8642136430e08a2121211301520910c414203e08a) h2Z)
 (h2U 0xc140918d59d1159e19cd1484c8442299d5084c23a9429a675241038f0506259d508c4217922a8675234018de3065da14904c1ee062c09422414506209211098403e0a9) h2Z)
 (h2U 0x88ad0680c6ae610cae4ce4842a624212cf0a84602c91224b3c2a189030d4852ed0a84206c3d20cb3ac211883254492ceb084206dc510bcc32a1810b4c304f0d2a86420d14a23c34aa1890342284f0ad286420e4c923b44aa1810afe184ed12a86024ce460bac34a180936814340642448844c214807003e188) (h2N h2Z
 (h2U 0xe0c8a08e462ca8cea2c8664a4210f4ca2486135140e04a05222283084606106106103e02a) h2Z))))
 (h2U 0x2c233b02a19243281a433ab99243391188883cc32a18810ab90330cea682402c2244bb42a18090af88350ace648202b9824532ba00990aa60330aec62840229224c2bb1892007548530aec8026416920d42b3a10980734454ecb08420616510c4bab18a100ad308f30ac80624224c0c52b3a18900ac250f4ad08264022c90b3c4a99208088188cf12a842601c4613b4c2a18810571830d2ae642801c0513b4ac21081856142d0b2e682402a03433acc190a00760c4ceb30842061bc30e10a050914415003e2c6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x4c28ceaac60aece26a2864684210f2ca2086540d40cb3c2a0189502482d2f0a204693a4a0e02a11242224216208a0c20c203e06a) h2Z)
 (h2U 0x180859e11589c1521ccd1550cc848421da54c5081e1442769854320178b10625d58508c1e24226a78543102786505a29d44c901dd0c2c11442423024a06205086403e0a9) h2Z)
 (h2U 0x3022813b03419a32bbaa29c3989209085433a99200ad848950aec8640295d124d432a1018ad7304f52ca86024b24c0c53ab21810a3f244f314a48602b586243d4a92018ab8184f52ac4682094c523d4b2918a028214580a82490620a20a406103e128) (h2N (h2N h2Z
 (h2U 0x10dc0d018d90d50494d5048842824828830a184284484884a80b003e00b) h2Z)
 (h2U 0x6015605106755453717434322342107896521304947205e1a54c904220442786953240178d105e9960c49025112256897431207e218965aa09040e47861c1144212301504510680a803e0c9) h2Z))
 (h2U 0x1952015184115d0d61dda0950a1884cc8425d961040c8f342296758401233cd0869da150c840f3248a6785423013cc91229d94c104885944896753120438c506a595cc1048e31249a756312042164861e994d0084858c8869753214038c30a9a55cd0084e30a897a563214021628a9e194d0480a3068a87653140228c1925e158c8104a3062987563021428c186844848a0c0940a3003e207) (h2N (h2N (h2N h2Z
 (h2U 0xca0ac4c04a6aea90ce68242864210cf4a286053ed20d43b2980a14d7442f4cb0062853e090e08a21206123045045086806803e06a) h2Z)
 (h2U 0x5951d9e0c1509d0518e090d44c841e2558490c22f42297865234108a888a259d50c40a3294189756432017f24861a5d50c40a318c1697853421078618a5da150c8062d861c0342248444620920c10a403e0e9) h2Z)
 (h2U 0xc04e0e6cc0a88ea668eb0ac4862422410ed2a48620df22143b4a921882d888312cea468209a210d3cb2a118837c5054f2ca84620b6140d4bb29920826844314eca64802c00c0cd33a91a00b00283512ca48620b4850bc34aa11882d20c381284490620920910c403e148) (h2N h2Z
 (h2U 0xc40dd59499e11d8d961d50c84904261d950c8426398297865421038f46065da1490c426394298675142038f450661d94c90061f121968753241098e30a59e148500e3d0c1968752430187c2865da150c8061f061c0341244450844c214824403e129) h2Z)))
 (h2U 0x141d80d91d5a0d101a0c9d9615c48d08442619d48d040b6e0498675342012d980625d950c840b5d01967852314023c90a99e54d004877241a7586234102bc89255da0904c0b5222968574301227c885ea594d0804b298189756431202b84896a19d0c840a392176a953420128a305a25d490c40828a485967341021d028615e590c480a9062658a74310226c18641448860c214814403e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2bba028339a21329b8b21918a9084c3b2a190850a90330cea4826133c60c4b2ba11884cf14352aec4286143030e10a11112113015048a0c215003e08a) h2Z)
 (h2U 0x1580d415151d8cdd0595d0d8848841e6194508c211482a876534201842c05e5a150840e0f14179685423107ec30a1da54c4811f40c1c1144222421508940c412203e0a9) h2Z)
 (h2U 0x3b0b2a302a281b923389a941a1109884c33aa1180a3284930cea84206aa210d43b29a0902e5445350ca84206c80c0c353a9920822e188ed30a64280a78613d42b192082f8148f50ac48260bdc5143d32a180931a1432eb4c84620bd8323c2cb19020b1a0c540a44450608a412092803e168) (h2N h2Z
 (h2U 0x140d89009914de0d5a1490c85445825da14c90425fc42978653410296ea069e194c490258222796851340296c505e25948d04207062c0942248421620920c10c403e0a9) h2Z))
 (h2U 0xd9d4151951d9814c49e5224ca1c490c841e6194c0509064429786531024419105e6158c0509064229785631024419086a1d94d008506248a89653214041890aa1d58d008506228a89563214041888a29d94c1049061448a9653120441850629d58c1049061248a95631204418485e6994d0805060c897a6532410418311e6958d0805060a897a56324104182929e5950c840f78687a965423013de19261d95080c4f786289765402133de18702508920c414098203e287) (h2N (h2N (h2N h2Z
 (h2U 0x188141518d5c9d50d144498c8430250290314180a90490620920a203e00b) h2Z)
 (h2U 0x19c15181d4c91e161859d0950cc4842a195c4c90233a228a756412038a8606259d44900e4214169785132407ec3099e6144900dff0c16895712340824289a165c4c90232062a0521224421608a212813003e0e9) h2Z)
 (h2U 0xc26c90c0a80ae86508af06e2a648422112cea48620e7e22543b2a18902e848550cae86240e1d113cc32a180939030314cae68204e3090c4bb291a083211890f2ca84260c1c6143cb2a1081b7018312eac46820c045243cab210982721450f2ac84206a9450cc2bb19200a8b0c930aec86240a143144abb2188133f0c380681488860c114814803e1c8) (h2N h2Z
 (h2U 0x3b02a0120aa1b23b2931a18a90852bb41a0094e4442f4b0c2640938c90e04a05242143084a0510608a203e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRLLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xceec420ca0ac2a84e6a24886642134eca682053fd80cb42b901a0cf4442d2af00642939090e08a2120612290488608a406203e06a) h2Z)
 (h2U 0x29943822939a42c2133cc30a190b2884c3ab21900a3984330eca68420ebd20cc3b2918a03a744530eca68420de110c4bb2921883af28312eca26480e9c9144bb2921883782430f2ca84620ebc60c3cb2989203a71450f2ca84620de050cc3b2a1900a2d0c381288488884c214818403e168) h2Z)
 (h2U 0x302a3ab12943023a9231bb1c189209883cc32a1018ab790512eac680428f21144bb2a1009a488434ed2a86402ad922542bb21900ab1448f4d2a68024ad4a0cd2bb12009a8b242f12ca64820ad0623c532a1018ab3184f34ac8460296c523cd2b21018a8714582282450604a04c806803e168) (h2N (h2N h2Z
 (h2U 0x18dc8d95c15d50cd0494984502824818850c1812844828a0c814803e00b) h2Z)
 (h2U 0x50503652753672746574341214210975864132093b10a95da050c0a4ea2197586432018225065d5a104c0a4c121a57861432093030a95da0d0842088a2c0944240c28604a212806403e0c9) h2Z))
 (h2U 0x18150191d20994159c51d44dce084c8c8425a1d4c8500d5c42976854302132d10659d60904c0d9c229865743120221086a1d58d0084eeb01a8657342013b888629d58d0840db18498a56340122ce606259d4c9040e09449a7654213038050aa19d50c4809594196875423102463121a5d50c840890c186957234103502921e558d0480b08a196587423102f0192995e0904c0df062987654302122218702510910a092812803e247) (h2N (h2N (h2N h2Z
 (h2U 0x2c60a8e862708cec486caa424212ed0a246093de20d4bab2118851c2432d0ae0842737830e10a0920a14281488888c415003e06a) h2Z)
 (h2U 0x5506206544673576234743121321098756124308b320a5e1590480e1628197658142038ae885e5960d0805f712198675234108ac30a5d5a08d0420b062c1144220c24604910c40b003e0c9) h2Z)
 (h2U 0x38a323aa1b3ab9b02a1c3b09a90910843cb28a19036d9050f2ca48620da640cc33aa190837088350cea68420b1d20d433a98a1034844550cea6482099910c53b2992082b630314eca648209b490bc52b1892028a144f12ca846209fc50cd33a9a1082930c381284430620a20a10c403e168) (h2N h2Z
 (h2U 0x180c8191d5841511d4c9d95048cc8421e5950c4825a4819865741320897086a5d590c4825a301a687541320896905aa55c50c822592189a751432089630661d950c84250861c0940a28282460610a40a803e0e9) h2Z)))
 (h2U 0x1c10981501c92109c598c61610d4c5484c261d950840c99c41a875642301262c129e1590c80498a88897653241024a512699d4c81048a94289765421032385062595cc1048859248a657320411fc48a1e594d0840928c896a753024122a30a1e5950480c8e0c186957340122162a21a95cc09047f0a296857342011ee1a26195cc90047b86498756421301ca18b015089089411099003e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x320102a18b3a33ab390a919a2908453ab1a010d082430d2ea084273d460cb52b80a195001432f0ca4862133030e0190912218304510888c115003e08a) h2Z)
 (h2U 0x1d9018d581c5185d4d50c49508c8421da5504c8204442768952430180f10625d58508c2034226a7852410380a5059ea544c901f90c2c11442423024886205087003e0a9) h2Z)
 (h2U 0x3809302282a19ab38a133b9b1a2891084c32b918a0319a0512cae68420b5680c3b2ca118831884352eac864028d180d3c2b219082fe50334aec68420c5ca13d34a92180af92830d52a82460a20613b4c2a1180a221830d2ae4860292850cb2bd121882b00c382242450488888c812803e168) (h2N h2Z
 (h2U 0x1d18151d18c10cd09a1588d484845429e59508c425ba82a796531402970a069e19508c065b241897652314095c48a1e958490c2088a287a56423019602861e5944c81244861c09406444426208a0c20d003e0e9) h2Z))
 (h2U 0x2758754360540372548536962816342110987653420140b10661d94d0840fd424987653420133b086a1d950c80502a41a8765432103f4892a1d950c804cea218a9654312042460a2a5950c481049819a7564312026048a69d590c0847892179a6532140422309ea5950c805020c17a965324103f02929e1590c480da8a279a5643102336286a1d950c48085062a8765430211d218701508920c414414403e227) (h2N (h2N (h2N h2Z
 (h2U 0x10c0dc54190c9198dd545088428448488308982288484884c807003e00b) h2Z)
 (h2U 0x764317476765306215435134522109876541230907809aa1d504c0a4114169a752134081030a5aa149040e218c1a0922228284490884c812203e089) h2Z)
 (h2U 0x3a39b2302a182a1323a9b9342990908853c3292081b5c5032cb0e86402c9d124b2c39a08137f44312cea64280dd0a144b2b990a02a924512cae84206a9c90cb3c29a09036a1852f0ca48260994514bc329a0812b21430eb2c64802e4c3243b4a990a02570c580a44441860c412418403e168) (h2N h2Z
 (h2U 0xc806c2a8ce02ca8ecaa2644864210cf2a0268536d20cc2b380a194d7442b2cf04062933090e10a11206123025105106806203e06a) h2Z))))
 (h2U 0x302a01b9282b90b32a39a439914c30990a084c3b2a19080d6c0530eca8640235b00cc3ab2189006b84530eac862041ae10cbb429a1080d54852ed0a6840235520cc3b291a080d44494f0ac862402691153c2b2188109a442f34ca8642034cc23cd32a19080d2304f34ca86402348c0bcb429a0900c3284f2d0a6820430ca0c4bab121880b424914eac682401d491453ab1a081075242ed30a8624030c613b4c2a18810c31830f2ac846202d05243d2b218900751450f4ac862041d450cc3b2a18900640c530eca8620419030d109111118429003e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x328293031098b2a43a09a121a90852b43a1081cf0442f50ca6402941890e02a09242143084a06086086403e04a) h2Z)
 (h2U 0x64054501742867375676123153124097568142037aa886295d8508c1ea142697852340176e305a5d608d005e30a167589243107a4189a55e04d009e5061a0324222428610a092812403e0c9) h2Z)
 (h2U 0x8eb08ca0c68e8062e4c6e484ca624212cf0a86240b95214bb42a18812e24832ceb086420b95124bb2c218092e2442f30ac86420934c23cc32a189024d304f0d2a86240a34a13c32ca190828d248ed30a86042b50613b4c2a18092b1182ed2b086402b50523b4ac218812b114340644444844c214807003e188) (h2N h2Z
 (h2U 0x1d14d81500d8915cc9e0598d5088442619d504c0a52a2179685421307b2509e5a144c81240941895764213087a48a2595c4900ded121986754321093230a61d94d0841e80a289576324108b2189e561848c124f861c0542240c50848c412418403e129) h2Z))
 (h2U 0x18145811c0d1d494dd9d610e0590d08844261d948c500fd50298765340213f3406619d50c480f0c4298675430212d71069da150c408e1a41a7658431023e4885e615908c40fc18497a65431023c66062995c8d0408f1248a7564312025e48a6195cd08047712186975234103e23129e594d0048e80c197856342103622925a95cd0480c00a197586324102101925961d084c08286298756430211d018702488860c214115003e247) (h2N (h2N (h2N h2Z
 (h2U 0x32b982a01a3311bab911aa08a1084c3b2a19085236032cf0a2064947520b4bac0091a51d24330eca8642148430e10a11206224225088a0c115003e08a) h2Z)
 (h2U 0x26035054356471672736135424120a8657431208d888a255d90c40a3514197685341027ce3065d9610c409ed8a168597432108d618a5961cd040a04061c0344222428510940c112403e0c9) h2Z)
 (h2U 0xc0a40a80ac2c6a8e82eb0e4c8266424150eca48620e3300cc3ab2109835784530cae86420c3a10d3b4291a00b28483350ca48620e2cc0cd3ab1a10825f242d530a62480df4613543aa118826f182f34ac2846092c5154bb2921882431434eb2c68420c5c3154b3a921882f90c344242448604a411414403e188) (h2N h2Z
 (h2U 0x647671566472053492835325141230a78654321091088aa5d950c40a651419a7654321098448a69d9508c065c121a7965341029943065e994d0842610a297a65243019702869e1950c805e8861c0344244442610a412218403e109) h2Z)))
 (h2U 0x1d51859d41590ce15c811a1cd1c8c48904261d58c4810ced0198657412033330869e19508c04cb244a68574320130c8a26a1590c804ce188798654213033660aa19d4c41088b142a97653012425c5065a1d500c84c00c4a79654013222630a9e5590c804c80a896a573104231228a99e15040c883062a68753210420818701490890c414092403e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x33a30282a31baa43392a189891084c33a8190a516883134ca2046946060c3cab20109ce214352eca284613d830e02a1121218301510910c814203e08a) h2Z)
 (h2U 0x1c5814cd1d815095c614d894d8508425e1584d0821bc22a786541203870a069e19490c4218a229785614203850885da6148c4121a0c1968754231083018a5da150c40a03061c0940644450620920c10a403e0e9) h2Z)
 (h2U 0xca0a804ae8ccf06290ea306c286464212cb0e48260cd1114bc3291a00ade3092f0ca86204cb4c0cbb429a08132c28330eca46820b88924b43a9a0902e01852d0ea68204b8c60cb43a91a083241492f0ca862409ec514b3c29a0902aa0c540a48448842c414424403e148) (h2N h2Z
 (h2U 0x50504672554762736573431213210a56782341097a88aa1d584d00a0d181a75862341098250aa15d8c481202141a7568324108a448a9d5a04c81208121a5786134028c030695da08d006160a1c0344241428610a112806403e109) h2Z))
 (h2U 0xea40ac24ca6ee0c428ca8a6826648212cb0e462808f2214ab3c190a023c84550eca468208f18253c2b1920823c50930cea680248e8a0cc32ba180923b2432d0ea680248ec60cb42ba180923a143806884884a08a0c106403e108) (h2N (h2N (h2N h2Z
 (h2U 0x1d8cc1c961d50d9058d449084300d02921111842844444c06406103e00b) h2Z)
 (h2U 0x1405819518541511d8cd5cd0848c842259d4c8412244419a7653421083ec0a6a158c500a2c3016a8571324079248a9d65884d0247062c1144241250448610a40a103e0a9) h2Z)
 (h2U 0x2231c2ba41b0133a9b21439a899108853c32a1900b8a5094d0ea68204dcd40cbac311a00b274492eb0c46208dc910bc4b2a1018abc304f12ca84026ad4c0c3b4aa189037e28530cae86042a68914c32ba180928b242ed12a86402e50623b44aa1810b551852cb0e84620e4c324ab43a10983450c580a82488882c41240b003e1a8) (h2N h2Z
 (h2U 0x339032bb0b3982ba299a8920a1905433a8091a4ee6034d0ea402693a940e10a0922210a44444608a40d003e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRLL : E19B.Tree :=
  h2N h2TRRLLL (h2U 0x5160376257602544385611852799684243210986754321008110a619d50c80420441986574321008108a6195d0c804204219786532410084a129e195048c020a82a786541203082a06a19d4c90401f244987654132006a90a61d9504c081aa41a86573241007c89261d5904c801aa22987564130206a885e6194d0840211887a86542130082609ea1950840c209818a6753421007c52225d950c4801a942897654310206a5062995cd08401f128897564312006a48a25d590c4081a921978654321006e321e619508c401b8c4879654213006c30a1e5950840c1b0c1978564321006e2a1e615908c401b8a4879564213006c28a1e5590840c1b0a1985764321005a1a2255d908c4016864985764213005818a615d90840c16061c114124831003e445) h2TRRLLR

set_option maxRecDepth 100000 in
private def h2TRRLRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x1bba030aa039abb1aa2a31189108602a0922218310508920c106103e00a) h2Z)
 (h2U 0xb3a1b302a01ba92b21bc49329a110884c3b2a1900b9f84930cea68240ec1214c3b2a118839544930cea68240d6511453b292081bb230312eca68204ab490c34ba990a03aa1852d0ea86204eb060cbc3291a00b941490f2ca64280d445143cb2990822c814330cea682408bc314c33a9a0812720c3806814888a0c214814403e1a8) h2Z)
 (h2U 0x40b2bb1a33a98338bb22a1921a891084c33a9a1082a588330cea62840a72114c33a9920829084350cea86420a9520d433a89a1029c44550cea46820a4110bd4b2992082a330314eac6480287090bd4b29a1082a4182f52ca46280a18513d4b29a10828114381288488610a40a106403e168) (h2N (h2N h2Z
 (h2U 0x9014190d21d8dc5914c8c5484308508903112113015048a0c215003e00b) h2Z)
 (h2U 0x60516051051654371574643223421078965413029352061da5508c424bc427869542301865105e99604c9022812256897431207ea189659e90c40a45861c2142212301504510680a803e0c9) h2Z))
 (h2U 0x119d815101d4d4e119a0dca09d4c8484421e558d0480ebc8287956341203ad2065e158d0480e7c21a9765342103aac06a1d9490c40cd244a876534210296906a59d48c500e3942a8765432102525066995cd0084d7121879653421034a3129a5d4d0480d78c2879653410231a3061e5590c840c08a497a56341022002865e194d0840bd064987654321026a187045048a0a411118803e207) (h2N (h2N (h2N h2Z
 (h2U 0xac06a0a8c6aa6ce86862442428130eca046293f580cb42ba0118d1a442f0b2c0648346c30e08a0920618282488520910d003e06a) h2Z)
 (h2U 0x1815014995c15191c95d8c4c90c484261d5904c82296018a765431208a3406a615c490c2282219a875431208565065e99450c820c0c178a561342080228661d950c841da86190514212302508920c413003e0e9) h2Z)
 (h2U 0x3a1203b302a219393b1ab41a98908a844bb292081b5290352cea84206d4120d4b3a92180b47449152ca86420d88c2454b2a189036130534cea64280d88a143cb291a08258148f14ca46280d805143b529a0903060c580a88444610a40908c803e128) (h2N h2Z
 (h2U 0x53674620643557638247432151210986574312097b08a69d9504c823918289765312048f0606299d49040e5c94197865123048fc3069e1948c502298a2987562430184e286615d850c0a4a061c0341248448610a112113003e109) h2Z)))
 (h2U 0x562706834317865475604573528413212098765423102318126159d08c048742486a754023122ea0a1e9950084c8b281976853104222a909a29d50c4088a1887a86541023226605a9e550c084891485a786314021e849165e18c84107912157a86302411f6289629d8c0850830a1587963124022218a81490882c41140c403e1a7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xecac2e08cc042e6a8662a884642150eca028473d980cc3ab0190a4cb442eb30c604293c050e10a0922220a844846089407003e06a) h2Z)
 (h2U 0x60240645361054574627115332241087695413207c5109e5a149040dedc41a6759123047fc885a9e54c8501e7142a5679421307fa18965a9d08c05f8861c1144212282488604940d003e0c9) h2Z)
 (h2U 0xc06a0a4c0a8a8e6cc6e90e648426242112ace84206c3e10d4b42a18902fb48552aec684209551254abb1a0902b2444f50ca46820c40c25344aa1009ab41834f2ac86402c2c52454ab21009aff14352cea68240bd03144ad31908223e0c382241444602a40a812803e148) (h2N h2Z
 (h2U 0x604503505466533647574321142210687954120395b1069e165048c256a227a6954213095a50a1a9650840e568a15679a4231091e18a1daa508c0647861a2120a12301520910940c803e0c9) h2Z))
 (h2U 0x50516384275605763673493487431221098765432103e908625d948d041043049867532140410c0a61d950c408ff301967854231041a9121da550c40901a4197865423102408925da14904c0c3a229786543102230885a61d4904c1069827896534012406605e619508c40c39247968524130240489e5a14d00488c121769854310241e305e2594d0480d98a286975431022502861da550c840d98646879534012250187045109091094814803e267) (h2N (h2N (h2N h2Z
 (h2U 0x248a0a0c68ac92704ec8a662442130eca8264145a10d43b2909a051944352eca2084745c50e08a0924221310504910c414103e06a) h2Z)
 (h2U 0x15d815152040d4919e0d9c990cc48425e9948d006402817a865134208fc509ea15850c81e01227a865413027de4861e9588c502100a278a65123048ba2861e59448d0226062c05412444416108c0c80c403e0e9) h2Z)
 (h2U 0xeb0a8c0caec08a68e24b0e622864642130eca86420e6e425433a9a08139548350cae68204e6510c533aa189039928514cae86240e54913c4b299200b281890f2ca64280c4c613c4b2918823581830f2ac46820ca05243cab190a0358144f12ac46208c4c50cc3b29920834d0c912eac86240920314c3b29a0812480c380a80c48860c114419003e1c8) (h2N h2Z
 (h2U 0xc8a0d0042c8cea8cea4a268664214f2ca8462136540e04a11242113104906106106103e02a) h2Z))))
 (h2U 0x30228430aa2bb219822b9243b09a941909084bc32a10098bb902f2d0a804262ee20cc3b2a10980ba60552eca864202dd80d3c329a09007c5112f0ac64280259414c3ab2180906350350cae864202c91453ab420109897442f4d0a628401f0a23cac31892009628512aec8062418ca0c52b3a11880b2248f4cb08402625c90bb44aa190805e190cf30a84620178623b4c2a1098091184ed30a8420617460b3cac21890090150cf2b0826402a05233cac2081188d142ecb30862402a0343b2cc209900900c8ecb308024623430e04a110892819003e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc806e2a8e40c2a8ceaa264c864210cf2a2864141d20cc3b288219506442b4d0e0248739c90e08a21206123025205106106803e06a) h2Z)
 (h2U 0x1d0184951d9950c1cc5d49448cd0841e96190c481e7942795861420379a5062959c4c811df9218769541203794306255d890c05e1061c0344222428608940c40a203e0a9) h2Z)
 (h2U 0x2bb302a02a3129ba428c39b11a099083cb429a010adb88530cea48260a321154ab3a18812e2443350ca48620b84c23b44aa1180a9f188ed14a64028ad060cbc32a1180a89148f30ac6420896450bcac311a00a450c930d4a86240928313cac321081a180c381280c90504920a812803e168) (h2N h2Z
 (h2U 0x60505467342871637765425313210a7568423108d088a9e158c4811e7981a7586213049465069d5a0c900616921a57864231083830a961d88c4120f0c1a57684321090828a95da10480e100a1c0340a44430610a112806403e109) h2Z))
 (h2U 0x19cc214981514d0a1dc8d205891094c44261d950048cf9c8189675410323e710aa55d8c5008cfa44a85674031233a892a159d0084ceaa219a7563412033e6222995d0c084ce9288a657420313aa48a69d94d0084a18c8a9675304122863126995d0c4809d0a8a8657413203142926195d0408ce80a18a567431023141a2a559d04c089d06489567401323a018b04504860c414114103e207) (h2N (h2N (h2N h2Z
 (h2U 0x33a982a01ba29a139311ab08a1084c3ab118a04fe6032f0ca0426943520b4c2b90209d1d24330eac682413e830e08a05206284245048c0c214803e08a) h2Z)
 (h2U 0x1456605450743267176332452131079856214038ba605e56184900e3094167895432107743099e6150840df10c16985723410888289a561cc904232062a2122222421604a412412403e0c9) h2Z)
 (h2U 0x82cc8ec0a880ea64ce30e6a64a4262150eca48620e1f00cc3b2a18902ac84530eca86420aaa10d43b291a082e2443152ca68402e10c0cd3429a1083212832cf0a84260b64615343aa190829f1832f4ac26840d005154bb291a0833e1432ed4a68240c6c3154b3a921882f80c344244444604a412412403e188) (h2N h2Z
 (h2U 0x4991cc150cd9415261d89590c48841da614c490261c22976852130499490699e14c50823ba2298675341028f688625d950c8424312287965432018682861da550c80631861c0940644450610a40a20c203e0e9) h2Z)))
 (h2U 0x605305406428751736843723765142321098765432102ed8065a1d490c40bac4498675432102e9106a195d084c0baa22a6857341202e8885e6994d0840a8181a8765342102ba512a59d4d0804a6941a86573421025e49225d590c48077121968754312025e30a9e594d0840770c197856431202ba28a1a55d0c084a68a1a5678324102b81925961c8c500ae062987654321029818681488860c414224803e227) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x39831b2233a83b0aa1a2891a910854bb282109cdb2830d2ea6084344460e10a0920a24284484884c812803e04a) h2Z)
 (h2U 0x61246505407453876165354312210987653241085b80a25d58d080616501a97852413085690a69d60c4812151215a678341207cc18a95a1d0480dfa861911142123105028a0c114403e0c9) h2Z)
 (h2U 0xea88ce80cae4c0e62e4aa862466a42130eca86420cc7014c3b2a1908330c032ceb0486208da10d3b429218823648330eca86420a18c14c3b2a1900a2630334cea46802bc8a0c532b92180af22432d4ea48602bc860c352b91a00af214341244450610a111806203e148) (h2N h2Z
 (h2U 0x7201476457576054387625143322109786541203974a069e194c8501eb22298756421038b8885e61584c9026012287956432018d428661d950c40a2a861c0940648428620920c20c203e0c9) h2Z))
 (h2U 0xc0a88ae6a50206a2ec6f0e8c264c482112eca840628b24144bab21810a1f84512eca8602486e10d42bb12180a3044934cea842068bca0cd33a92180a2924934cea4820689090bd432990a022e1852f4ac6480289c52454ab19020a2214584284444604a04c806803e148) (h2N (h2N (h2N h2Z
 (h2U 0x1c0415159591c59448d0c8c843025109050a180a42460610a40c103e00b) h2Z)
 (h2U 0x74556460450456543736312132210697854312091510a9e560d040a452216a8951420381e505aa56050c0a4492179a8541320912309e2965048c2078a2a1120618302520920c206403e0c9) h2Z)
 (h2U 0x60a0ea86c82ec4d0a46e87082a4462130eca86420e9222543ab1a0903a44452f0ca68204e78c0d433a9a0092ce28330cae86204b3890d343a921882ad1892d0ea84260dd8615343a9a08127a1834d0ae48620dd8524b42ba10982ad1452d0ae860249e850cbc329a1083720c94f0ac86240dc8314bc329a0813630c380681488860c114824803e1c8) (h2N h2Z
 (h2U 0xa0206c8ac88ec2cae8264a4642130cea640833a620cd32b9a010cea2434eb0c2406939c30e04a1124211302502920a80a403e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRLRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xe26ec08e0826a86eca86a42c44212f0ca026493ae20cd3b282109d0028314eac028653f090e04a1124211302502920c207003e06a) h2Z)
 (h2U 0x704103503715464872367635421210697584310277b0869e614d0481dea427a6851432077050a5a96104c09dc0a16597a3421076a18a2569d0c805da861a1120a283015208a0920c403e0c9) h2Z)
 (h2U 0x39a322bb302a03391a29c3a10929908854bb299020ac950550eac6804290511543ab1900a24844314d2a68402b20a24534aa18812c728314aec6840295892452bb19082285243512ca64820b18624bd32a1018ac51850f4ac846029505243d2b21018a8314581281481610940c806803e168) (h2N (h2N h2Z
 (h2U 0x1598cc19411950d9084c549084300d02921111842824484c06406103e00b) h2Z)
 (h2U 0x63577516034054467176341232251097685421308b5109e5a144900de3441a6759231047a4885a9d64c490234922a659741320940189a56a09040e48061c11442122824a0604a20a803e0c9) h2Z))
 (h2U 0x603705405217674653386416875412321098765432103cb80661d590c480b9c21a7865432102e6905e69950c840da9848a9564312036a60a61d950c840cd9819a7654312038250a299d50c4088b9418a756342103824926995cd00488b92197a653412038230a1a9d4d04088b8c187a56432103822925a95d0c0488b8a198765432102d018688488888c214822203e1e7) (h2N (h2N (h2N h2Z
 (h2U 0xeca0a8a8ec6e8ceca86246424212d0ea6420947620d4bab219085122432caf0640833a030e04a05242142814a0888c214803e06a) h2Z)
 (h2U 0xd8099415919d5118de1cd0548c48429e1950c84230282a876512403796a069da144d0822ba42a76852410384e906299d484d01ef94298657142038be2865d6185080de4061c09406244226208a0c20d003e0e9) h2Z)
 (h2U 0x2832a1aba32a3398313bc191920908844bb2a1900b77a034f0ca26840d694153c3291a00ac05032cb0e48602d8d10c4b3a9a09037528512cea68402b80a0c4b2ba1900a782432cf0a46820db4614b3c291a00b621832f0ca6480298850c3b4aa1900a680c384242448844c212219003e168) (h2N h2Z
 (h2U 0x7575046565247045386324231312109a7651432092c60a25d944c8125c1818a7564132083648a2595d04c0a1292197865123048fa306a1d59048c2538a298756432017bc286619d4c90064a861c0341244430620a112114803e109) h2Z)))
 (h2U 0x2191815101cd4d2158a195d5cd8c8484421e5590480ca8c81978564130229d092a5d95084c0a8b02a87654312029c92269d9508c048a9448a765421031fc50625d5908c40a01249a7564023129048a9e5950c804a00c887a65420132903061e9590c8408a8a897a56412301fc28a959e0d04089b868965873142026e19308508884a111099003e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x31ab8b0230823aa1b2a289119908543b29a0094cc442b2ed04082741890e04a11242113104906086086403e04a) h2Z)
 (h2U 0x15d1919d54184185d8d50c4c88d08421e59484d020bc8298657214307cf08a9a5d504c0a0a2416a8754310282c505e2a54c4901fb0c2c21422223025086405086803e0a9) h2Z)
 (h2U 0xc0a8086a08a2ae864aed0c2e246c46210f2ca68240b324143cb2a190822f90312eac48620a721144bab1218826c84352cea48620b6920d433a9a100a30443152ca86402c84c0bd34aa1900b20282f14ca28460c5c51453b291a0828f14330d4a26480c7c314d33a91a082800c381284450604a40920c803e188) (h2N h2Z
 (h2U 0x141815910d9619d4a109d0c848c44261d94c85025e421a87651243097ca06a19d4d08425b941987653214084248661d950c8423d8c19876543210846286a19d4c9041f5861c05412444506209211218203e0e9) h2Z))
 (h2U 0x5617753660540473524863983714322110896752431041b11261d94d080501c4198765423103ed09261d950c804eac21a96753420141c906a1d94d0804dba217a86542130426609ea594d0481061818a7652413039848a69d58d0084989217a9652431040c3122a594904c1058c28a965340123fe3062a5588d040cf0a478a562314036c28a5e9590c048ce0a18a76534210246192259d4904c0d1862a87654321024418701510910c114814803e267) (h2N (h2N (h2N h2Z
 (h2U 0x18d9d5590159c9150c8450c8430150892110612310488884c10c803e00b) h2Z)
 (h2U 0x575064601578235476482346221310967852130490e905e9a1504c82399426a875214037a250629d948c501de1227a865423017d44861e5584c9020e0a2796851342082c189a5e145080e25061c0542240c446208a0c20d003e109) h2Z)
 (h2U 0xc084026c0ac6a68e8ce50e6ca268442112eca68420e2e4244bb29a10828d84952cea68240e2d2154b3a9a09028d44534eca84206e10c0c533aa1009b84283512ca84602b10523c52b190a026a1454f2ca8420696450cc2d31920826a0c8f0d2a84062b103143b4aa1009a590c380681450608a40940c803e188) (h2N h2Z
 (h2U 0x39ab382b38a3b13932a109921884bb2c09021cdd4432d0ea8602534460cc32b810a1cda14330ace4028736830e04a0324224422604a212812403e08a) h2Z))))
 (h2U 0x39b2a1a2c3823b2b02a1ac399413b1090884c3b29a1080dec0930eca682402b7014c3b29a0810adc030f2ca682402b24143cb29a0810ac9032d0ae8462033a124b42b9a1080888452d0ae6840222210d4bab218900ac60552eac862042b180d433a921880ce48950cea86420221215433aa1900888483350ca68420204a14d4329a10088128334eb0682402a0914d3ac1a0810a8242cf50a862402a06133d42a18810a8182f14ac86420204513c52b219008811432cb0e68420374322c4d39a0900850c4b134e6820421430d10890a211818403e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3281b3a831338a3a2aa192190884c3b282109cfb2832d0ea4620942060d04905142143085089091099003e04a) h2Z)
 (h2U 0x7250156653546076245341332241087965342107b920a2595c48d01edc22a9756342017b8c069a5d448c11eda41c0942228288460610a10a103e089) h2Z)
 (h2U 0x302a012b3029a1baaa1bc1bb190a089043cb29a1082fc909512ca86042ae541544b2a180927350350eac6804298d114533aa1081afb28314cea4860295892454b2921882c31490f4ac46082be8514c352990a02f90c584281421610910c80c803e128) (h2N h2Z
 (h2U 0x1d80d4150d5d19e10518d0d484884225d94c5082554819876543210836c066195c4c9024c2218967542130946506259d44d081ee8c198657421307c8286615d8c508203861c1144222422504940c412403e0e9) h2Z))
 (h2U 0x684346756054038972475318127125321089765430123bb206619d50c408eec41a975642310378a12a5d590c804b7a81a8657243103f4892a195cd0804f22219a5764213037850a695d90c084b79418a567241303f448a2959cd0084f21219a675423102b4312a5d95084c0ad0c2a9765432102ae3062995c90c40d40a4a86572413032228a2595cd0408c80a18a56724310322192a159c904c0d4062985673401232018701504850c212819003e267) (h2N (h2N (h2N h2Z
 (h2U 0x39ab9331ba02a1c3a33210989288543b2821894dc4432f0ac2408749050e04a2122211308520908c214103e04a) h2Z)
 (h2U 0x9d814d0dd815160c611d914d8488429e1944c8123aa819876534102846885e9a14c90423894276985123048e83061da54c841204061c0940648448610940c20a203e0a9) h2Z)
 (h2U 0x10cae8e6a8c4068ed06a8f026a84422112eca86402e4680d3c32921882ce5032caf026480e01114b2c39218830344312cea46280e34a144b3a9a100ae328312eac84260ab09144b2ba1900aab2432cf0a46802dc060c3cab21180a961430eb2c86240a603143acb21900a630c384241448848c212219003e188) (h2N h2Z
 (h2U 0x2b80b0293b21b0ba320991aa108434ba80a11cd0502d14ea4062933cc0e04a1124210b02490540610a403e04a) h2Z)))
 (h2U 0x16506377642840563583728734432121098765432103671125a1d4d0840944419875643210361086a1d950c408dbb01a8675432012be9062a59508c40db18478a652413036a60a9e558d0840b3181897562314036848aa195cd08049692187a65342103503121a9d48c500d10c2a7965340122743061e9588c5008d8a296a57342012282865da15084c0a9062987654320124218701508920a211215003e227) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2293382329a3b2c33aa190990884c3b2989205192832f0ca4286145860e08a0920a28421620a112118803e04a) h2Z)
 (h2U 0x866402654075356377634542132110987564320187b0869e19504c821da828a7562341084a48a69d588d00617921987563142080828a9e158c500a080a1c09422484426209051418403e0c9) h2Z)
 (h2U 0x38ab02b9b3aa28398ba32a19a10910844ab3a091833ca0512ace84620a8280c3b2c91a082858434d0ea4682097940d33c2992082b148334d0a42860d00a13d34a99200b3e28350cae8642096490d34c28992031f184ed34a46802a0060c34aba1180b1a14384242448610888c806403e168) (h2N h2Z
 (h2U 0x6205725604651852378361435324109786512304989106a1d5884c1262221987652431096e50a61d5890c423c922a7865423108f230a9e15908c425b8a2987653241081218a61d950c80655861c0541244430620a112418103e109) h2Z))
 (h2U 0xe2ac0a6a6e8c0ce28a868ae8642442130cea46082992814c33a9180a263a032ed0a4608298a21532cb92180a6148912eca4862094cc24d432a1009a5a30330cae862408f8915343aa190826018982248424620a08a406103e108) (h2N (h2N (h2N h2Z
 (h2U 0x158dc10d80d50d505894d0848430850490310a142844906089806103e00b) h2Z)
 (h2U 0x63431805420164637786512245310987561430286d80625d9504c821b50279a654130280e3065e95850c82038a290914214304520908c412103e089) h2Z)
 (h2U 0x2c23a9b02a01b92b141bc2a0b1a110884c33a9a10833288330eca46802e5920cc3ab12180b73442f30ac24860e9cc13cc3292180ba030312eac28460b449144bab121882372430f2ca84260dbc6144bb292180b6a1830f2ac84260e145144bab12180b5414330cea62480a70314c33aa1180a2a0c380a88488848c214814403e1a8) (h2N h2Z
 (h2U 0x323b022811b1a12aa10989aa10843d2b1a0904e090352eac248613c980e10a05111422283105405106103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRLR : E19B.Tree :=
  h2N h2TRRLRL (h2U 0x22bb1b020ababa43830a9431a41bb109908453ab1a108096a0514eac6840225a80c3cb2a18900959050f2ca8620425640b4c2b92188094848d30ae8642024e1134c2ba190089384352eac682402498154bab1a081092603530ea468201e52254c329a108049485530ca6840212520d4c2b91a08077449530ae684201c11154c2b9a10087044314eca86240244a1453b2a1881091282ed50a68240240613b5429a0810901830d4ae68240144514352b9a0810511434acf08642023c322bcd42189006d0c4af350862041b430e088a0a40c212803e306) h2TRRLRR

set_option maxRecDepth 100000 in
private def h2TRRL : E19B.Tree :=
  h2N h2TRRLL (h2U 0x1c0da158150d601d0c91ce18594c5e09504884261d950c8401de04987654312007780a61d950c4081de01956873421006711255a1cd048019c429568734102067106595e10c84019c24965784312006708a595e10c40819c21a875634210066c12a1d58d048019b02a875634102066c069e1950c84019a84a786543120066a0a9e1950c40819a81a7856432100306129e1590c4800c182a7856431020306065d618d084012944975863412004a50a5d618d04081294198657432100744926195d0c4801d12298657431020744865a1d4d08401d0c4968753412007430a5a1d4d04081d0c1957684321004a29255da10c480128a2957684310204a286559e10c8400c064956784312003018a559e10c4080c061a212212822803e425) h2TRRLR

set_option maxRecDepth 100000 in
private def h2TRRRLL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x23b01a9828b3a2a3a99329a091083c4b290a01cfa84350eca246093e110e02a21212243085204906086203e04a) h2Z)
 (h2U 0xa4c2ae0ca4c0a846eb30e868626482130eca86420ec7014c3b2a19083b0c032f0ca84620e36114bc32a11882bf84350eca48620e3511543b2921882bf442d530a48620eb8a0cd3b2921882fc242d152a86402eb860c3d32a11882fc14330eca86420df43143b52a1900ad60c341244450620a112418203e188) h2Z)
 (h2U 0xea40ca88ac6e60ecace4a866282442130cae46028a4a80cbb2c11820a918454ad0e48602a4122532bc92180a6b44930eca68204a1cc0cd33a992082452894d2ea86240968614b42ba189028f14582242450604a409406103e108) (h2N (h2N h2Z
 (h2U 0x190041a095d150dd44c9d90c84300d029090c1842824485406406103e00b) h2Z)
 (h2U 0x1c1a09d1995119c1d9550c4c8d48441ea1584900e4c501a78951240391290669d608c5024b92298a753214081c30a5d6184c901fd062c0514212304510640a40a103e0a9) h2Z))
 (h2U 0x754364576054304715547687313121220986753421039d80625d950c840e7501867a53214039090a19e54d004894a41a7568342102b6885a29d48c500e41826897543012252605e99610c840ad92176a9543210344311daa550c480d60c276a95430123123059ea150c840bc0a465a78430121f6285da294d0840bc064567a8340121f618644450844c114814803e1e7) (h2N (h2N (h2N h2Z
 (h2U 0x1302b018b8b23ac2b1a298918a103d34aa1018d1728350cea468033c490d3cb29009a5071434ed2a0246933c30e01a0922228308488888c80c203e08a) h2Z)
 (h2U 0x1d491d8195181c5c9550c50cd4884261d950c84224e01689574321077b086a61d50c841dea418a7651234089050669d584c9022412187a65132408903065e95848d02240a1a09222283085088c0c106203e0e9) h2Z)
 (h2U 0x2b03a92b1423a3390229bc1b209918884c3ab11a0835f8492d0ea64280d65414b3c2990a035c48530eca68204d44c0cc33aa188135428330cae46802d309244ab39188223f2432d0ae68240a10514b42b92081a911432cb0e86240954314b2c3a1081a670c3806814888a0c41140c403e168) (h2N h2Z
 (h2U 0x767520674540761836543435213210987562431089c60aa1d94c84120b981a7685234108a850a9da1484c1235141a86573420182648699e1508c41ea0c2a68751320485c3069a15d0c40a2e8a1c0344244422610a112806403e109) h2Z)))
 (h2U 0x1d098151c0d50d905d21855608cc54848261d950408c7844198756410321e108aa1d9508c4078b04a7865432101e2a2225d9508c04759448a675420131dc50625d5908c40759248a657420311dc48a1e5950c804758c886a75402131dc3061e5590c840758a886a57402311dc28a95a1cd008472868a6587304211ca193085089089091099003e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc4a8ec0c6c680a8ae428a646422112cea6048343180d33ac11820d0e4430ad2e604833bc30e04a1120618290484510910c803e06a) h2Z)
 (h2U 0x1c54194d5911941c5914d08c48c841ea1944900dfc5018a795431207d0509ea6148500df494169a75142307e4309e9a150c481fa862c0521228304490620980a103e0a9) h2Z)
 (h2U 0x33a982a3a2b1c013229ab33990a099084b3c2a109830d8854ecb0468029e112533ac118822ab44312d4a46802c28a23cb2d11a082992490b52c84260a4c613acc31a0813061832b4d064280bac513ac349188228f14340642428604a412407003e128) (h2N h2Z
 (h2U 0x19814c15151cd8d9c89d88c5450842299d45080e58b018a67542130960509e961884c124a94179685142307e4309e1a5450c0a568c1896571324095a289e16584c90202862c0542222421510940c213003e0e9) h2Z))
 (h2U 0x59560d98151d60d08d920d259d0c88442259d4d048101c48896754213040b10a61d94d0480b7c2898765321403a908aa59d4c500901a44a96754120340a906a1d94c5008b7a24a8765312043a888669d58d0804e59288a75632410396491e6994c4901010c289a6532104404305e2595004c8b38a2a8965410232ce28625d950c048c0068a976540321300192a1d95048c08a062987654210322818708501908c094415003e247) (h2N (h2N (h2N h2Z
 (h2U 0x2b91829830a3ab43b1b1a122890844bab0a0195098434f0ca0286545c60cbd2b00921cdf14350eca8462135030e08a2121221301520910c412203e08a) h2Z)
 (h2U 0x5624736053034654827641315221098675231408fd809a1e54c9041f242268795413027e7086a5e14c850223222896a5231048fa50669d9448c1222121a0924224308502940c106403e0c9) h2Z)
 (h2U 0x302a02b202a3213a9a2bc3b11189890844abb21081b7184350aec48602e5d123d43291a08398308f50ca46280dd0c1534c2a1018a6f1854cf2a84206d3860cbd32a1900b0a149350ac48062c185154c2b21009aeb1434ed2a84062bb4314d342a1009a490c380a44444602a40a812803e168) (h2N h2Z
 (h2U 0x33ab930338830aa2298aa1219908532c392081cd5442b50ce4062935c90e02a11212183104906086086403e04a) h2Z))))
 (h2U 0x3028832a391281bb1ba42ba11c430a1a108843cb2a19080b69110f2ca864202d640c3b4aa19080b68910ed2a864202d620cbc32a09180b250530eac8246025d40cbb42a09180b248530aec8246025d20cbb2c209180b144550cae864022a510bcc32a09900b230912eac8264025cc0bcb42a09900b228912aec8264025ca0bcb2c209900b124914cae860422a490bb4ac1a108051150ed2b06482012c5233cac190a004b144ed2b08420611450bb2cc1a1080510d0ecb306482012c3233acc190a004b0c4ecb308420611430e04a050c1840d003e306) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xecca0ac66ca0ec8a86628484242130cea48621400a0e02a1121228310510910910a103e02a) h2Z)
 (h2U 0x178406540562673765453253342110987654321079b80a61d9490c05e6601689571432077708aa61d450c81dda42a09222283085088c0c106103e089) h2Z)
 (h2U 0x302a02b082921b3ab0babc21190a109853c32a1018acb505530ca46028b7540d43ab21009a9644314eac846209ec924b43a992082d6189512ea86240a7c6153cb292180a1d149530ca482068f450c534a9a100ad30c981248422620920c414103e128) (h2N (h2N h2Z
 (h2U 0x1915c191098dcc908c54c9444300d04905122183105109111118103e00b) h2Z)
 (h2U 0x1dd8d815080dd4d9c5158d1488504261d58508c252e01986572431093688625d944d081eb181896752413091a505a61d44c901f80c1698571423092e285a55e04c901e4861a2122221424610a412212203e0e9) h2Z))
 (h2U 0x16188dd950195cc821961d1950c904c844261d9504c80d3444987564132034d0929e1950c480d3248a78564312034c8a261d95084c0f7982a8765412033dc60661d9508c04911448a6753201422650661d5908c04911248a657320142264869e1950c804910c896a75302142263069e1590c804910a896a573021422628700d08920c414206203e1c7) (h2N (h2N (h2N h2Z
 (h2U 0x32b98aa33900b9b93290a1a19084c3b2a19084dd30330cea48621478a0cc32b9209851e2432d0ea8462147860cb42ba109851e1432caf02486137430e01a2122221424610a412222203e0ca) h2Z)
 (h2U 0xd1c9cc599520150e085d04994c4829e158490c233a22a8756412038cc88629d94c49022892278a65213048683061e995048c2300a278a562140385c285a61d44c811dc061a0321221428608a212819003e0e9) h2Z)
 (h2U 0xeaa8f0a608ce0c6e4ec9064a628442212cf0a48260e05214bc2b1209837f4452f0ca46820df8c243cb2a1081ad730330cea68204ae8a0cc32b918822972432d0ea68240b60614b43a9a0812b91832b0ce8426095c514ac33a1081a6914380681490890c414406403e148) (h2N h2Z
 (h2U 0x2886402606751562787351543324109785614302911086a1d9450c0a44241a87652431097250a61d588d0425c922a78652341097230a5e15890c425c8a2987652431079818a61d950c80624861c0541244450610a111818103e109) h2Z)))
 (h2U 0x56160547453602653381756847342211098756341202df4066195d084c0b6c2298657430212d30869a1d490c40b8a44a8675432102829069a15c8d04090224a7658432011e0885e6994d0804b398189675324102ba512a19d4d004886141a69752314024630a9a5d4d0480750c1a6957321402b428a5e9590c084a18a195678324102a4192995e1084c084062987653421020c18708484890c094413003e227) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3281b13012ab8a323aa192190884c3b2a0901d122832d0ea6024945460d04905122183085089091099003e04a) h2Z)
 (h2U 0x1581d4d91d4d1d814d195d0c84488429e19484c1214281a86751432084e90a5d61848c121324179586312047bc5065d618d08420c062c21422224216088a0c10d003e0a9) h2Z)
 (h2U 0xc0a848eaa26e0a66f08d0cea642c28410f2ac48206b7a10d44b2a18902cb485512ac86420a8912544ab218902d8445152ca48206b20a0c53ab21180b2b249152ac48206b7490bc532a109832d185152ac6804288831454ab1180a2940c384281444610a04c80a803e148) (h2N h2Z
 (h2U 0x63755683054046576487342112321086795412038a11069d965048c2282227a895421308a0509a29650840e280a15679a4231092018a1daa508c0648061c2120a12301488640940c803e0c9) h2Z))
 (h2U 0xce8e0a4c8a2e062eaa48cea2646842112eac4820686e80cbc3292180a209090f2ca4820687e40d2b4391820a1f48534cea64280864a14b54291a00a1e1890b2ec46082874614b42ba190821814982228422608a40c406103e108) (h2N (h2N (h2N h2Z
 (h2U 0x1841995518151c49508c4d0c843025019050c188242450610a40c103e00b) h2Z)
 (h2U 0x6305464280563345772685421321107a865143028f8505ea1950c4820212278a65413028f8305e2994d0482020a2a2122222421610a412118403e089) h2Z)
 (h2U 0x3282a042930aa4339bb23c13219099084b2c399020ba14452cf0a46208cd110cbc3299200aa630930eca68204dd0c0cc33a9a09039828530cea46802c34924c33a9a09027824530cea68204aac90cb43a91a00b711492f0ca68204a9c50cbb429a0902a80c542241441860c414424403e168) (h2N h2Z
 (h2U 0x33931282a100b3b2a2a18a19908543ab218904e7c0314eca8264139e80c828890a1812884a06109806103e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRRLR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xa06c2ae808c8c2eca82644a642150cea8024736580cc2bb10209ce7442d52ea06825398c0e08a2121220a824a0508920a803e06a) h2Z)
 (h2U 0xc0a8b026ec086ce6e4a90ec46842a4212d0ea48620cdd224c3b2a10983a44852f0ac48620e91124c32ba1098337444f30ca86204e6cc0c4b3a918a039f28512eca48206cc8a0c4b2b990a03a524512eac48206e7490c34ba91a083a51890f2ca84026e7460c34ab9920839f1490f2ac84026cc850cb43a91a0835f0c930cae64280d7c314c3b2a188135e0c3806824828910c18429003e208) h2Z)
 (h2U 0xae4c06a0a8e6a8c8ca6f04c86224420f30ca84026afa40cc3b29a010a6784552cea68420b058254b2ba1900aab44934d0a86240afca1434baa18812b31832f4ca4682090c5253b4a990a02af0c584284444504920c812103e108) (h2N (h2N h2Z
 (h2U 0x114140d915921d89914c4c844830150892111210b10508920c114103e00b) h2Z)
 (h2U 0x650505645476287438376432123110987651234093d10a9e15884c124f22189765143028e450625d5850c0a4b121a79654132092c30a9e55904c82390a2a87561423081818a5e1950480e06061c0944240c28604a212818403e109) h2Z))
 (h2U 0xd1981509219d01d4da1cc605d4494c84225d58d0840eed0198756341203b90869e594d0840f1281a7865243103c29129e194d0840efa418a67542310354512a59d4c8500ca942896754310232850629d58c9040ae924a96573214021a48aa5d58d084086121a69752413025e30a1a5d50c804950c1a69572314035428a9e558d0840b10a1a57682341031e1929961cc8500bd06297865342012f2187014848a0c411418803e247) (h2N (h2N (h2N h2Z
 (h2U 0x3b0202b2a39aba34212a1898910844bab188215048434f0ca6082546060d43b298210ce214330eca486213e430e02a1121228301510910c812203e08a) h2Z)
 (h2U 0x2605403554376372416734652112079856143208bd209e5a148c4121a941896751430276c305e59610c841ff0a278659132047c6285a15e48c4122d861c0344224424520908c212803e0c9) h2Z)
 (h2U 0xa06ca80ae6cce4a8a6ed0e48264422130ace48620d7e124bc32918a037350550cea84260dc9113c4b291a00b6c308f12ca46208d50c0c4b3aa1081ab728330ace46802da0924c32b9188233b242ed30a46280b1c613b4c2918822be1832ad0e84260a14314b2c392081a920c380681490890c41220a803e188) (h2N h2Z
 (h2U 0x7164025665734045387415423312109a7651342098c60a25d944c8125d1818a765143207ae48a25d585080e1792197865123048de30661d59084c25a0a298756342017b8286619d48d00630861c0341244430610a112115003e109) h2Z)))
 (h2U 0x18150115cc11a0dd5d0999ccca144c8844261d94d08048742897856324102030925da14c8500a4242a67854203128e88aa1d950084ca322179a6532104228605a5e14c9040a2944796854130228849165a1d0840c9e12176985342102863219e614c4900a10c2789653402126e2a15a61cc05089a8a2569873012427228681490882c214207003e1c7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xc60ce420ec8eca8ae628a4a664210cf4a8264142120d2bb410218d1344314eca280473a090e08a09206183025205206106403e06a) h2Z)
 (h2U 0x67043605445365743637532112210789653421081b209e9618c5081fc14279685123047d85062595c48c12049218965713402804285e561848c1203861c0344222428608888c40d003e0c9) h2Z)
 (h2U 0xe4a0ca88ce2aa6ce02e4a86268464212aed048062a6e1153ab421180a9b44952eac64028c74c0c52bb190a0283284f2b4c84206888a0cad3b11a082831890b34c4802688860bb2c521180b1c0c92ad1448062c7031432bd218812fa0c380682450504920980a803e148) (h2N h2Z
 (h2U 0x18d15815101cd495cdd58c850858426159c4c9025e6029865724103976886259d48d00658141687954321095a3099d66084c1220061a2120624424610a412212203e0a9) h2Z))
 (h2U 0x50263064217567343847279851432151098756431022ef0865da14d08050aa4198765234104288929e1590c408f2a21798654321042661261d950c48109182987654310241260625d94904c104142987654310240a50661d590c840fd124987564312034048a61d590c408ce921879654213041030a5e194d0409028c197856342103f42925e158d0480d00a2978563410233a28661d950c480b886298765430122e0187015109111118429003e267) (h2N (h2N (h2N h2Z
 (h2U 0x158dc0590149cd511d94c48c84300d0492110a142844906089806103e00b) h2Z)
 (h2U 0x605404655360546258732321211430a9765432108fec0aa61d50c80642b01a6985412037c6885aa2545080df1921c2142211284490640a20c103e089) h2Z)
 (h2U 0x3a21b3b02a023a9a941b43b1299090885433aa109835948550cae64820e29124c3ab2189038144514eca86204de4c0c4bab12018ac024512eac48026b0890c3cb2a1081b6918330eac64802e505243cab21081ad814330aec84260a80314c2bb190822660c380688482850c214814403e168) (h2N h2Z
 (h2U 0xceec0a806acac84e2ca86462842130eca4026937280c53ab18210cdb2432cb0e6840332c30e0291111218308502890c115003e06a) h2Z))))
 (h2U 0xe2acec0a86c70a408e4ab0648c530e4862210ed2a8642031620cc3b29a1080b685130eca864202be10c53b2a10980d260512eca8406231180c3d32a11880d25090f2ca8460231140d3c2b18a1004e44950eac62480139114c3ab20190846442d50ea64280340a1453b2a10098c028314eca684202c8943d42b1892007d24514eac842061c890b453a992080d01890f4ca8420630060c3d329a0900b2150f14ac628401f45243d2b210098721430ed2a6482012432433ca990a00490c50ed2a8620411030e10a092092419003e2e6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x33c082a01b0a3b131392989a29084c3b290209d0aa034f0ca240873b860e0491114211308504884c814403e04a) h2Z)
 (h2U 0x7745056346753012754242632131098765431207b580a5d9604900dec221679853241077a3099e6150c409dd8c167958132047922859d660c4811e4861a0324224424608a212812203e0c9) h2Z)
 (h2U 0x3aa3012aa43181bb12a1b3a9890a10843acb2180926e8834ad0e4682098522532cb920982914854caf046820bd5123d4b299020a87304f0ad446802bd0923ac4b1a0902f31850d52a84206bc860c2bb51180a25414382242422602a40a806803e128) (h2N h2Z
 (h2U 0x1941498dc591601d8e150490d0c84261d950c8425360198765432107b0606619d490c424e14198657241309384865a1d508c424e0c19685742130938286595e0490c1ec061a2122221424610a412222203e0e9) h2Z))
 (h2U 0x57045623065147563568278136341212097685432103f710625d94904c0fd30289765340123c8c061e59490c40fd28487965341023c8a065d960c904090224967583214024088a61d58d04087822179685421303c2509e5a150c408ef9416975823140356489e6158d0048cb12176985423103c2311da6150c048ef8c16795823410356291e2558d0408cb0a1765983241021e191d5a60c85008786286597431021d8187045049050c12818803e267) (h2N (h2N (h2N h2Z
 (h2U 0x80aa6c06cac4708e464a248228130eca4602949680c4bb289201cfb2430f2ca0482748050e0892110a12304504904c415003e06a) h2Z)
 (h2U 0x1418d41951590915d21cd0c84844c29e59490c4239282a7865213048da905ea1950480e399418a765234107f0489ea158c4811ef12187956132408a228a1e5944c81225061c0942240c426208a0c20d003e0e9) h2Z)
 (h2U 0xc6e280c40a8d06ab0e26c48ea846242112eac86402e4280c4bab091a038d84512eac46820b8e10d3c3298a1037c4854f0ca648209cd20d4c2b0a1182cc4454f0ac64820af910bd432a1900aa6283134ca48620b2860c3d2b1a100ab614330eca86420a20313d42b219082820c382242450608a40c112803e188) (h2N h2Z
 (h2U 0x338319312aba02a389aa190a099033c4a80a194ce882caf306420933430e02a0924214248460604a10c403e04a) h2Z)))
 (h2U 0x685742562605740567154338273421310967852341034f81261d950c840d3601987563420120508659e14904c0d2a42967a5341022809065e158904c0d2222a78653401227e885a29d490c40d19847a96543021244605a5e150c0489e94179865341022784859e6148c500d10c2768a5340212743061e9588c500d08a2789653402126a28681490890c414406403e1e7) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xa0ac640ac28ed046e86422468a112cea8640346680c4b3a8091a5152430f4ca240873a850e0491114211308504904c814403e06a) h2Z)
 (h2U 0x64756054502376741732342521310986753142087980a6195c4c8121ca2167985243107f83099e2548500df40c168957312048662859d66048c120e861a0322228424610a412212203e0c9) h2Z)
 (h2U 0xa0a0cae84ad0828f047026e8264642130eca48620cde2253c2b210983374452f0ca68204c58c0cc3b29218832928950cea68024c50a0cc3ab121882e824930cae860248dc90d3c32a10982e81854d0ea682048dc60d3c2b210983291452d0ae86204c5050cc3b29a1083270c94f0ac86240c9c314bc329a0813120c380681488860c414224803e1c8) (h2N h2Z
 (h2U 0x50505266457317528637143232410978651432098920a259d49040e5b9418a6753241096248a2995c84c121292197865143028ec3069e158c4902608a29785614302960286619d450c09f5061c0341224430620a112118803e109) h2Z))
 (h2U 0x48c0c6aca3086e8a028ece626a484212ceb0482609361153b429218824d48952eca4602893cc0c4ab52109824a244f2ad06820491c90bacd32118824a1894b30c6802491c60bb2cc11a00a3d0c94ad12460828f4313b2d49a08123a0c3806824505048c0a40a803e148) (h2N (h2N (h2N h2Z
 (h2U 0x1d9841cc1c99d50cd451149884300d08921111882824906109106103e00b) h2Z)
 (h2U 0x657260515870543762671314243210786593412085708a9a2550c48215a426a795214038ac5061e9644900e2b0a158a973421092218a5961c8d00648061c0344224288460608920c403e0c9) h2Z)
 (h2U 0x2b32b9b02a0239a9c213b439219090884c33a9a10839d88330eca48602e6920cc3ab11a00b8a44312eca28640decc13cc3291a00b1630312eac28460d749144bab121882772430f2ca82460db46144bb291a00b051830f2ac84260df05144bab11a00b5114330aec62480d20314c2bb21180a570c380a88484850c214814403e1a8) (h2N h2Z
 (h2U 0x3b0243b92b39828a299a293089904c3b29009a4e66034d2ea648033c540e10a1121210a44444640a10c803e04a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRRL : E19B.Tree :=
  h2N h2TRRRLL (h2U 0x38132a302a1a013ab21abab9c1439b1890884c3b2a1098075c0530eca864021d300c3cab192080739090f2ca864021ca40c3cab189200718452d0ae8064216210d4bb29a10807361152eac846021c980d4bb2990a007148550cea8604216120cd432a118806e289350ca84620128a0cd3ac2190807025134eb0846021bc90b3d42a1188070188cf50a864021bc60bc52b2190806e150f14ac8642012850cb2c3a109806d0c530eca8642015030d10890a411218203e286) h2TRRRLR

set_option maxRecDepth 100000 in
private def h2TRRRRL : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x2b8bab0322823b22a1a0b11911884bd3299200cfc502d0f2a240693eca0e04a1124210b024a06106406203e04a) h2Z)
 (h2U 0xeac08aeca40a8c28ea712624286464214ed0a84062ed1214bb4292009bb248330eca64082ba1115433a9900a37644314eca86420ed0c24533a9920839a24912cea64280e64913c4b2a11883ae1890d2ea84026ea060c3cb2a11882da1490f2ca84026c0450bc34aa11883520c8f0d2a84260db0313c34aa1009ab60c381280c82890c214815003e1c8) h2Z)
 (h2U 0xc8d06eec0a68048ac6ea8e6264a42212ed0a64208a9d20cb3ac210982ab4452ecb084206aa510bcc329a09023c304f0d2a46820a2ca23c32c91a0829a248f0ad286240a5c913b44a9a0812a0182eb0d286240a40513b42ca188126614340644442860c414206803e148) (h2N (h2N h2Z
 (h2U 0x19d59804c151518c94d104c884300d029090c1822824905405406103e00b) h2Z)
 (h2U 0x167360543074526715373254214109765832104936885e56184900e0994168795243107ee309a1d64d0842348a269587324109181899d6610840e19061a2120622428604a212812403e0c9) h2Z))
 (h2U 0x1951d81141d0d94d15ca61521cd8c8448425e158c5080eac84968574132039d0925a15d048c0cc422a7856431023928a29e1590c084ec1889876532104338606619d4c0508bf942a8675301241fa506a5d590c480d69289a6573014227a48aa595cc0490c5121978653240138c3125e194c8410c10c196785423103881929da14c49007c862a78564021326818700d10890c11410b003e207) (h2N (h2N (h2N h2Z
 (h2U 0x30aa00b82b1b233aa19229099083c4ab2190851090334eca6842144180e04a05121412503084c05406103e04a) h2Z)
 (h2U 0x6074653764753052471654321321098675134208a290a2595c50c0a28921786951342077a30a1da5450c09fd8c178659134207f628a1d96450c09de8a1685791342089418a1965c50c0a25061c0340a244245088c0c415003e109) h2Z)
 (h2U 0x2ab3a0231bab91b1c3b2a41192089084abc312180b5e84930cea46280d91814c33a918823656032b0ec46280d8d114abc311882312442f30ca64802d48c23cc32a1081b51302f2d0a64280d40a14b42b99200b391492d0ae84206d1c50c32cb9209833f0c584284482882a212213003e168) (h2N h2Z
 (h2U 0x740625760365445678761531242310978651432098f20a259d48c4125c9419a6752341083648a29d588500e1092197865213048ee3069e1944c9022a0a2978564130286c286619d4c4811f2861c0341224430610a112119003e109) h2Z)))
 (h2U 0x181501c95c150cd5da12194618c8c84508225d590c84098d0197865243102612121e5950c84096481a67854213024090a99e150c0848c241a78563412020688625d948c50097942a87654321025c5066995cd004896921a69753421024e3121a5d50c4808f0c2a69754320122c3069e558d0840868a496a57340121fe2869da14c90407a86498765432101cc18704450844c114818803e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x102a2b9b238ba91b3a32989910844bb29009a50028352eac4082744490c3d329009a50f1834f2ac804273d850e01a0924221310510890c106803e08a) h2Z)
 (h2U 0x195c19595c40dd4550991c50c8d08429d619048c1f5242a7685341027bc906a159c84c11fc2218a6752134080050a5da14490c1fd8c278695143027e43062595c4c811fe0a1c0940624422620a20c207003e0e9) h2Z)
 (h2U 0xac08a6aec80ea864eac90c66482422130eca48620c568253c3292009b145032cb0e48260c491144b3a918a02bf28512cea682049d0a0c4b2b99200b0d24912eac842609e4913b4c2990823081830f2ac6482097c5243acb218902920c584241448842c212219003e148) (h2N h2Z
 (h2U 0x64523604653087648375312145210679853214091508a9e6148c4124522187a954321096a3099ea54d08065a8c197a654123092e28a1e9945080e4b8a1a0324224302510940c206403e0c9) h2Z))
 (h2U 0x1d510d59d8150c11c9560da19c8c848442619d490c40fae0298675243013eb80625d9508c40fad0289765423013eb4065da14c9040e3a42976853240138e906619d490c40ae22298675243012b8885e61948d040e3982798652340138e60625d9508c40ae12289765423012b8485da6150c840f88c276985432013e2305e2594d0840be8a278965342012fa2861da550c840be86287695432012fa18644450848c114814803e247) (h2N (h2N (h2N h2Z
 (h2U 0x1015c55a1dcd09d4850d8c90430250192112211310510908c206103e00b) h2Z)
 (h2U 0x50105463457662478712432125310985764321087908a9e19508c0640a81a6875312408ec30a5a1d48500e318c1a78563214085828a5e1584c812300a1a76851324077218a5d6184c811f5061c09406484486049411418403e109) h2Z)
 (h2U 0x3b3ab2021b2b01aa1ab9143b192090884b43a990a039a504f2d0a84260e60a13cb42990822e028312eac64208c8c90bb44a91a00b00188ed30a64280e20613b4c2990823611832f0ca468029745243cab118822651430ed2a64820ce43243b4aa1081a660c380644450844c112419003e168) (h2N h2Z
 (h2U 0xcec4e208e6ca0a8ecaa64886422112eca0468336180cc32b821894d54430ed2a4628133430e10a1120612288484510910d003e06a) h2Z))))
 (h2U 0x24032b81c3b031aa213b2ac31ba4c09910884bb42a10980c3c0530eca8642030b00b53c2a18900c1a1112eca8462030280cc33a9a09006285112eca642801ee114c33aa18900588432f50a826403054253cb2a19080c05034d0ea628401891253cb29892007b4454d0ea8264016110c53caa09180bf282d4f0a6842024c94353c299208088248f4d2a8640215c90b3d4aa10980bf1832f50a68420220544bd42992080931490d52a8460215c50b4c52a10980910c4d314a8426017430c90888c412418203e2c6) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3b02230b9b283a8aa189a12b110844b3a9a010cf62834f2ca0482742060e10a0920a24308484884c80a403e04a) h2Z)
 (h2U 0x60730761475056154823651432231068795421037a71065e194904c1e4c22798653120478d0869a1d44900ddc2216a7853412079c48a1e9950c481e90a2c0942248288484604a806403e0c9) h2Z)
 (h2U 0x22b302a0299ab4132a3c11b99090a084bb42a1018ac788512cea4802695610d4bb292180ae6509530ca48206b8140cb43aa19082b8188d0f2a86240b14614c53299200a7f148f52ca6420894450bcb52a1900a450c9822824904a0888c414103e128) (h2N h2Z
 (h2U 0x1841501189d5198e15e0c54d08c844261d949040e4da217a685341207a6509e9a145080e3e1418a7654213092448a29d9490c062c1216978532410896189a1e54c8411ed861a2120624424610a092818403e0e9) h2Z))
 (h2U 0x6054278683654075235638784623214110987654213034120a61d950c084a8c81896752413034110a259d4d0084a8c41a9576342103ec912a55d8d0804eb241a8567432013a888669d590c840fb1849a756432013ac6062995cd0804ea12198765432103e2312a5d950c480d10c2a97654312031230669d58d0480c90a2a875643201284286a55d90c480c90628a5763420128418704510848c094814803e227) (h2N (h2N (h2N h2Z
 (h2U 0x32b88322a3b0229b98a0991929083d4ab2190851f30352cea86025480a0c34aba018952014330eca4862146830e01a05222283045048c0940c403e08a) h2Z)
 (h2U 0x101858dd6009d455d199d14904cc842595e084d023422297865342018bc6065da14d08062394176985123407da30a15e590840ddf0c176859214307a0289d61a484c12110a176589214308bc189d5a244900e2c861c0340a42450850a412412403e129) h2Z)
 (h2U 0xc8ea0a8ec900a48c6e8ad04e4626242130cea68402c9612543b2a1018b0e44550eca840269e110cd34292188388288f4d0a84260da4a14b43aa1009ac518314eca84026c6850cd2c312180afd0c8f4b0c46082cf8313d2cb12081af10c340641450620a112412803e148) (h2N h2Z
 (h2U 0x7245670750146365968241354322109678524301926885a61d48d04249922769a5142309943099ea544900e650c176a85234108da2899ea1508c063b0a1768a5432108ec1899e29490c0636861c0540644444520920c215003e109) h2Z)))
 (h2U 0x1d849cd9418dd4959d0114e08590c8504259e148d040c3e04986754321030d8066195d0c840c2c2497568432013090869e195084c0c1a828697543120304a069da14904c0c0a42867954312029a905a69d50c048c0181697a5430122fe505a95e090c40bf12479568341021e84861a55d084c0be8a265a7834201268285d96608c500bc062687a54320126c18681490890c41140c403e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x84c8ecc6ea0a90caea46268224130eca8204745a80c4bb29018a4db2432d0ea640833f450e0892110a12310504904c414403e06a) h2Z)
 (h2U 0x56021054451676273734431235210a96751432085ec0a6995c84c1210b01a85671432086288a299d504c0a1694198675132048163062595c4c901fb8a2c0942221421520920c213003e0c9) h2Z)
 (h2U 0xcea8c6c0a8608ae4e2ce6b064842a2130eca86204ccf00cc33aa1810a3684550eca864028d9123b4d2a1900a2b1890d52a860428ac614b43aa18812a41834f2ca68420bdc5243cb2a18902f71454ed2a86420bdc3243b4a9a0902f70c541244450604a412412103e148) (h2N h2Z
 (h2U 0x2118dd404d415158de11d858c9088419e614490c261c429786523410982889e5a144c8123714189765412039524861e59490c06300a179865342107a418a61d950c8060e861c0342248424620920c10c403e0e9) h2Z))
 (h2U 0xc0a4084c0a82ae8cce464f062686a42112cea862048de80c4bab12018a3684512eac680248ca10d43b29a09023444514cea846028d4a2434baa118822e188f52ac8462086452453ab1a00921a1430eb4c468028943253acb21018a330c581244450620904c112803e148) (h2N (h2N (h2N h2Z
 (h2U 0x181415158d95d58d084508c84300d109090a182242460608a40c103e00b) h2Z)
 (h2U 0x756035457605436753374432112210789564132085320a5e1948c41246a817965842301834485e196490c42460a27865924103866285e15a508c4244862c2142220c246048a0c20d003e0c9) h2Z)
 (h2U 0x90ca4eac0c8660e4ed0aa86464228a2112eca86042b5e2144bab21810ad78454f2ca86402b5d2253cab21900ad7448f50ca86402b5ca23d42b21900ad7249314ca86042b5c614c52b21810ad714582288484604a40c406103e108) (h2N h2Z
 (h2U 0xacacc02a0a86ec2ec8286464842130cea460833b220cd32b9a010ce62434b0ce802653a030e08a0924211302502940a40a403e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRRRR : E19B.Tree :=
 (h2N (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0x283b038ab2229bb8b0a192919084c3b28921850288330eca48207398a0e10a0521214308488884c80c203e04a) h2Z)
 (h2U 0x75306145676240172534214533210789651243078120aa61948500de03016a795314027745061ea544d081dd0c2c09442242884a0610910a103e089) h2Z)
 (h2U 0x3ab323b029021baaa31c390a11989085433a9a1082d1c0550cea68420b4300cc33a921882cd88350eac84620ab111543ab21188279442f50ca64820af0c0cd3b291a0826e242f530a86420b1460cc3ab091a024b14530eac4680287450c533aa11882c30c342248424620a112414203e168) (h2N (h2N h2Z
 (h2U 0x1519810c9d0dd190944cc9444300d04905142143105109111118103e00b) h2Z)
 (h2U 0x5616052056154374676242331421078695431028991061d964d040a26421a765913420888889e9a54c50822214265798324107c218aa165cd080650861c1144241301488490640b003e0c9) h2Z))
 (h2U 0x605305404365751726678328475142231098765432103d58065a1d50c840f4c4496875432013cd1069a15cd0480f4a22a6857340213cc88629d94d0840ec1819a675342012385062995d0c0848e12196a753421021a3121a9d50c480cb8c2a7965342101fe3065a95cd0840cb8a486a574312021a28a1e5590c4807f8a1a56783241032619255a1c8c500c9862987654321031618681488860c114824803e227) (h2N (h2N (h2N h2Z
 (h2U 0x2823b32ba1baa433922990990884bc2b1820951e44312cea86025458a0cc3b2909a05042432f0ca468213b030e08a0520628424620a112118803e08a) h2Z)
 (h2U 0x74160320561457542386523413210876951243076f08a259d4c8411f3c21a8695231048c6906a1d94d04820ea22a8765342018b488669d948c50215922c09422283105106046106403e0c9) h2Z)
 (h2U 0xc06a0a88eacace66d04f0a84482642212f0ca68420def014bc329a100b7ac0330eca64820dd6214c3b2992082748834f0ac46820dd51153c2b11a08274442f50ca48602af0a0cd42b1a100b52242f14ca86402d4860cc52b21180abc14330eca86420d04314c3b2a19082530c344242428608a212818203e188) (h2N h2Z
 (h2U 0x650505645476387428276423132110987651432097d10aa1d5904c0a5f221a97651234087050a25d9448c125b941a97562134096e48a25d5884c121c121a87561324083418a61d94c48120d061c0944240c28610a092818403e109) h2Z)))
 (h2U 0x1815008dd4d459dc1519194619cc8c50482619d50c408b060189765431202bf40659e9490c4093a44976a52413021a90a5da94d004875a41a7685432102bc89259d610c804a32216a875241302ba609e69950c408929817a865423102b8491a5d610c804ad921769a5431202b43099e6950c8049e8c165978340211da28619e94d08408406465897432101f818642448844c214815003e207) (h2N (h2N (h2N (h2N h2Z
 (h2U 0x3010b28b82a1ab93b22a1891a1084c3ab0118a502442f2d0a64029394a0b4bac0091a4ce2432f0ca6482145030e02a0920624430610940c10a403e08a) h2Z)
 (h2U 0x1918151185c14dd5d05d0c54c8c88429d619048c20d242a76851340282e906a159d08c05f7a217a8563124083860a1da544d082090c2986751420381c3061d6584c8120a861c0940624422620a20a20b003e0e9) h2Z)
 (h2U 0x302a0289a2b3ab3a100bb43a9909218852b3c1218832ac0330ace24680ab2814c2b391a08232a034b0ec84602b9540c4b3a8a190317284f4d0a48602bcca0cc32b92180a6a2434b0ec48260c7c613b542a1900a60182ed0b248620c8850d32bc921882270c3222284246109111119003e168) (h2N h2Z
 (h2U 0x62502346845276576847451321310975861234093a90a55a1c8500e5e241965781243097888a55da084c124ea2197586413029545065d5a0c900659121957862341096430a55da050c82550a2c0940a40c48860c214806403e109) h2Z))
 (h2U 0x1d95815141d0d160dcda1ca1098c8484421e558c9040fb48287956324013ed2065e158c9040e9c2297856324013a7086a5d948d040fb302a9765234013ecc06a1d948d040e9a42a8765234013a690661d9490c40e4142987652430139050661d5890c40d7922987562430135e4869e19508c40d78c2a78654230135e3069e15908c40e40a2a78564230139028661d950c840d08629876543201342187025088a0a411418403e247) (h2N (h2N (h2N h2Z
 (h2U 0x18499804c1158d5108d544d084300d02921111842824485405406103e00b) h2Z)
 (h2U 0x54610326604551478762432152310a786541203874886299d4c9042319427a865231048e8505ea1944900e0f12178a653241090e309a25d450c09dd061a0920624422610a112819003e0c9) h2Z)
 (h2U 0xe2ea8c0d06ac0a686e8450e264a842214acf046280e19113cb42a109832e284f2d0a64208b8ca0c4bab190a02a824512eac64208c3890bb4c299208320188ed30a64208da460cbc3291a00a8c1490f2ac64208ac850c3b4a992082fe0c90eb2c842609c03143acb21081a900c380641450850c112419003e188) (h2N h2Z
 (h2U 0x28282bb2b233a1a39a09919090854bab1180a4e230352eca48207384a0e02a0922228310508884940c203e04a) h2Z))))
 (h2U 0x132829b3b00aa2b49a123c119c3c8a189084c33aa19080e188530cea8640238620cc2bb1a0900a184530aec6820428610d43b29a1080e150550eca6840238540d43ab218900a144550eac8620428510c4bb2a11880d330912eca8624031cc144bb2a18810c730352cea4862034ca254b3a9a0900c728552cea6820431ca0c532b992080df24914eca862402b891453b2a18810ae24330eca86420344624c3b2a18900d018530eca8620434060cbc2b2190807e14950eca684201f451543b29a10087d1434eb0c684201f8324c33aa190807d0c530cea864021f430e04a112418824803e346) (h2N (h2N (h2N (h2N (h2N h2Z
 (h2U 0xce80ca40aec6ec8e8a862a44622130eac62085428c0c4abb0811a5032832cf0a8420739460e02a2121224421608a212812203e06a) h2Z)
 (h2U 0x1c54194d5199141c5150d08c48c84229d94c5009f5501a8657312407d288a69e1490c41f41429a785243017ce505e9a144c901f3062c1120a28310488610940a103e0a9) h2Z)
 (h2U 0xac4e0e8e08ca4650caae8eca286624212f0ca86204c0b00cb3c299200a798894ecb0640829e5114bc329a08125c30312cea48620be4a24c32b921882ec2494d0ea48260bb061534ab920982f914540a48428620a112406103e108) (h2N h2Z
 (h2U 0x1d0815919150d81c9950c54cc88441ea1588d00654d01a86952140394490669d61084c22012269a851243081c30a5d618c490250062c0521224304460620a80a103e0a9) h2Z))
 (h2U 0x1c5181501189cd1cd4e19e45608d4848425da14c0850ff441967854130239f09259e150480cb4c21a7865320413fca0a9a1d50c480e7a28a6875421302d288aa2594c9004fe98478695342103fa52261d950c048b0928a8675403212c24929e19500c488e8a4a7865402312c828a9e1950084cc10a1976854302123a1a25da15080c4c106297685420132c818708502910c05220d003e207) (h2N (h2N (h2N h2Z
 (h2U 0x282b2323a921bc1bb211a8990884bc2b1820952644330eca06285494a0cc3b290a185032432f0ca468213ac30e08a0520622430620a112118803e08a) h2Z)
 (h2U 0x50637056162545718273431221430789562143085308a5e194d040a3ca81a7865312408ec90a25d584d009f792187956241038c02861e594c904226862c09422484416208a0c10c403e0c9) h2Z)
 (h2U 0xe0a4c0a80a868d0eaae6ce422684642112cea86402a3280cbac32190836888352eca68402a3180d3c2b1a10836850314cae64820e0c9143b2d21900b1e2430b2ec68420e48614ad3b19200a4f1830d4ae28640a20514352b91a00a871432cb4e82640a20314b2d399200a870c380a424284888c0c415003e188) (h2N h2Z
 (h2U 0x40c2c6ae0a2c8eae8ca2864864212f0ca4860333920bcc32a1180cce2830f2ca8640334460e10a1120a22421608a20c806203e06a) h2Z)))
 (h2U 0x1944119594d1dc14c8d609a1c50c9048425e1950c84090442978654320124110661d58c9040d3c22987563240134f086a1d94d0840de302a876534201378c06a19d4c9040dd242a867532401374906a1d5890c40db182a87562430136c60661d5908c4086922987564230121a4869e194d0840c90c2a7865342013243069e158d08408d8a2a785634201236286a1d588d04083862a87562340120e18702510910a411414403e247) (h2N (h2N (h2N (h2N h2Z
 (h2U 0xce6cc0860a88c6f0a48a6224a42130cea682053ae10c53b2a018951830330cea4860343c90e10a0522222308508904a80a203e06a) h2Z)
 (h2U 0x673376450657424578344213521109865723401878c065d61884d021ea42957861340287c9065d9604d00a06921967854132086e30a55da0c5081f68a29657813420844189d5a610480e14861c2140a40c44850a211215003e109) h2Z)
 (h2U 0xe4a0ac88cae44d0e0e6c8a6268642212b0ce86420d3640c33aca1900b4c84350aec68420d3580d3b4a9a100b4c482f52ca46820ce0c13d4b29a1082f43030ead284620d109143b2d12180aed2434af2c48620d10614b3d2a1180aed1830cb2e86420d2c314ab5391a00b4a0c380a84444520890a80a803e188) (h2N h2Z
 (h2U 0x45237036176586438754653241210987651423098a90a61d58508c255a226a875124308fc50a299d44900e381417a8653421081848a29d950c8060d12178a65132048e23061e594c500a270a1c0341241448610a10c807003e109) h2Z))
 (h2U 0xc0a60ac80a868eca4aed06ec4286242112cea862049de80c4bab19020a7684512eac860249d610d43b29a09025f44514cea648029d0a24353aa118826f188f52ac4862091852453b2a1009a501430eb4c46802980323d2c31a010a6a0c581248448620904c112803e148) (h2N (h2N (h2N h2Z
 (h2U 0x15814c118995dd189144cc508430451090310a12301520910c112803e00b) h2Z)
 (h2U 0x1c581c919cc150ce1d885cd490548429e194d048249282a785643102906a06a19d448c124a2417a6581342089c48a5d9604d082150a27965812403918285e15a44c81235861c11406214246088c0c80c803e0e9) h2Z)
 (h2U 0x102a0c60a8cce50890e6d264286a4422130eca86420e72124c33aa10983a948530cea84062b3d114c33aa1081b5b44312eca48206ea4c0c4bb29209835b24512eca48026b3c90bb4c2992083a81890f2ca64820b285243cb2a1081b2b142f0d2a46802b28323c34a9209832b0c582288482882c114814803e188) (h2N h2Z
 (h2U 0xc8a64c0c24c80a88eaea6482642150ace024873d110b4c2ba18094e3242d0b2e0648333430e10a0920614308488508680a203e06a) h2Z)))))

set_option maxRecDepth 100000 in
private def h2TRRRR : E19B.Tree :=
  h2N h2TRRRRL (h2U 0xca506ca80a2c8e8470ea0ec46eb0c62842130eca8604229300cbc2b219080a091130eca8640227240cbb42990a00a34852eb0c8064228920cc32b9920809e4492ecb08246026d11542b3a1900868442f50ca64820208c23d42b21009852302f2b0c8064225ca0bcab418a10095248f2ad08260423890c3cb29a1080911910d2ea8426022061434baa10818871832f0ac6824017854434ab9920807b1490d2ae642801c4514bc2b2180905814330ace68240204344c2b3a10980490c530ace8602412030d028890c18429003e2e6) h2TRRRRR

set_option maxRecDepth 100000 in
private def h2TRRR : E19B.Tree :=
  h2N h2TRRRL (h2U 0x37046570583404653529478138463698712210978654213007120a5e1950840c1c4817968541230071109e5a150480c1c441987654321005508a61d950c80415421a97654321007ec0aa5d950c8041fb01a98654321007aa22a5d950c4801a282a976543102068a06a5d950c84019a28a97564312003c88aa5d590c4080f2219a6854231007a512699d504c801a1429a67541302068506699d508c40199249a5764132003c48a695d904c080f1216a895342100623229a614c9040188c4a98754321005c30aa61d50c804170c189a56342100342a29e594c90401d0a4987654321003228a61d950c8040c8a17a695342100741a261698c90400d064896754231003218a259d508c040c861c094212819003e405) h2TRRRR

set_option maxRecDepth 100000 in
private def h2TRR : E19B.Tree :=
  h2N h2TRRL (h2U 0x50864304756143685272078168675543221310859764321005b222165d90c48016482859764310205920615a5d0c84013c42856974320104f106159e50c84013c22856794320104f086a55d90c84016b08a957643120058c0aa55d90c40816301a65974321004e90a9965d0c80413a41a65794321004e88a995e50c80413a217a96543210048621ea194c9040159849a7654123004060a69d950480c10181a86754231002e512699d5048c00a1429a67541203028506a195d08c400b9249a6574123002848a6995d0480c0a121968754231002e3121a9d5048c00a0c286a75412030283065a15d08c400b8a486a574123002828a1a95d0480c0a0a1c094414806803e3c5) h2TRRR

set_option maxRecDepth 100000 in
private def h2TR : E19B.Tree :=
  h2N h2TRL (h2U 0x12c2e8048b306830ecb0ae84c0e2ca72506e64210f2ca8462004a4243cb2a10980129050f2ca8420604a40cbb42a118800f8892ed0a8426003e214bb42a108180f8832ecb08462003e124bb2c2109800f8452ecb08420603e10d4bb2a118801260952eca842600498154bb2a10818126034cf0a8462003d22533c2a109800f4854cf0a8420603d20d33ac2118800f4494ceb08426003d11533ac2108180f442f50ca68420044c44d3b2a118801030934eca84260040c14d3b2a108181030334cea68420034a44c3b2a190800728930eca8624001ca14c3b2a188100728334cae68420034944c3ab2190800724930eac8624001c914c3ab218810072430d4ea684200346453c32a19080071894f0ca8624001c6153c32a18810071830d4ae684200345453c2b219080071494f0ac8624001c5153c2b2188100714330eca86420030344c3b2a11880060c930eca84260018314c3b2a10818060c38228829003e544) h2TRR

set_option maxRecDepth 100000 in
private def h2T : E19B.Tree :=
  h2N h2TL (h2U 0xc61159e158dd0809da614c5d9501261d8d50a48425e1950c8400160897865423100058125e195084c0016029786542103005805e61950c840015087986542310005411e6195084c0015027986542103005405da2550c84000c487689542310003111da255084c000c427689542103003105da1650c84000c287685942310003091da165084c000c2276859421030030865e9950c8400128897a6542310004a125e995084c00128297a6542103004a06a1a550c84000a48a869542310002912a1a55084c000a42a869542103002906a19650c84000a28a865942310002892a1965084c000a22a865942103002885e69950c8400118879a6542310004611e6995084c00118279a654210300460629a550c840009488a6954231000251229a55084c0009428a69542103002506299650c840009288a6594231000249229965084c0009228a65942103002485daa550c840008c876a9542310002311daa55084c0008c276a9542103002305da9650c840008a876a5942310002291da965084c0008a276a594210300228661d950c84001868987654231000619261d95084c00186298765421030061864831003e683) h2TR

set_option maxRecDepth 100000 in
private def h2pre : List E19Cert.Row :=
  [⟨[31],[],[(97,1,11649936536080),(98,1,11649936536065),(100,1,11649936535585),(104,1,11649936524065),(112,1,11649936278305),(161,1,11649684877840),(162,1,11649684877825),(164,1,11649684877345),(168,1,11649684865825),(176,1,11649684620065),(193,1,11649653420560),(194,1,11649653420545),(196,1,11649653420065),(200,1,11649653408545),(208,1,11649653162785),(289,1,11641631814160),(290,1,11641631814145),(292,1,11641631813665),(296,1,11641631802145),(304,1,11641631556385),(321,1,11641600356880),(322,1,11641600356865),(324,1,11641600356385),(328,1,11641600344865),(336,1,11641600099105),(385,1,11640845382160),(386,1,11640845382145),(388,1,11640845381665),(392,1,11640845370145),(400,1,11640845124385),(545,1,11448358285840),(546,1,11448358285825),(548,1,11448358285345),(552,1,11448358273825),(560,1,11448358028065),(577,1,11448326828560),(578,1,11448326828545),(580,1,11448326828065),(584,1,11448326816545),(592,1,11448326570785),(641,1,11447571853840),(642,1,11447571853825),(644,1,11447571853345),(648,1,11447571841825),(656,1,11447571596065),(769,1,11431465726480),(770,1,11431465726465),(772,1,11431465725985),(776,1,11431465714465),(784,1,11431465468705),(1057,1,7325189681680),(1058,1,7325189681665),(1060,1,7325189681185),(1064,1,7325189669665),(1072,1,7325189423905),(1089,1,7325158224400),(1090,1,7325158224385),(1092,1,7325158223905),(1096,1,7325158212385),(1104,1,7325157966625),(1153,1,7324403249680),(1154,1,7324403249665),(1156,1,7324403249185),(1160,1,7324403237665),(1168,1,7324402991905),(1281,1,7308297122320),(1282,1,7308297122305),(1284,1,7308297121825),(1288,1,7308297110305),(1296,1,7308296864545),(1537,1,6986174575120),(1538,1,6986174575105),(1540,1,6986174574625),(1544,1,6986174563105),(1552,1,6986174317345)]⟩,
   ⟨[31,97],[],[(385,0,6981644656900),(641,0,7239342694660),(769,0,7251422290180),(1153,0,10331719147780),(1281,0,10343798743300),(1537,0,10472647762180)]⟩]

set_option maxRecDepth 100000 in
private def h2start : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h2T : h2T.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
  have hh2TLLLLL : h2TLLLLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLLLR : h2TLLLLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLLL : h2TLLLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLLLL
    exact E19B.Tree.all_node_of hh2TLLLLL (by decide +kernel) hh2TLLLLR
  have hh2TLLLRL : h2TLLLRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLLRR : h2TLLLRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLLR : h2TLLLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLLLR
    exact E19B.Tree.all_node_of hh2TLLLRL (by decide +kernel) hh2TLLLRR
  have hh2TLLL : h2TLLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLLL
    exact E19B.Tree.all_node_of hh2TLLLL (by decide +kernel) hh2TLLLR
  have hh2TLLRLL : h2TLLRLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLRLR : h2TLLRLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLRL : h2TLLRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLLRL
    exact E19B.Tree.all_node_of hh2TLLRLL (by decide +kernel) hh2TLLRLR
  have hh2TLLRRL : h2TLLRRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLRRR : h2TLLRRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLLRR : h2TLLRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLLRR
    exact E19B.Tree.all_node_of hh2TLLRRL (by decide +kernel) hh2TLLRRR
  have hh2TLLR : h2TLLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLLR
    exact E19B.Tree.all_node_of hh2TLLRL (by decide +kernel) hh2TLLRR
  have hh2TLL : h2TLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLL
    exact E19B.Tree.all_node_of hh2TLLL (by decide +kernel) hh2TLLR
  have hh2TLRLLL : h2TLRLLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRLLR : h2TLRLLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRLL : h2TLRLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLRLL
    exact E19B.Tree.all_node_of hh2TLRLLL (by decide +kernel) hh2TLRLLR
  have hh2TLRLRL : h2TLRLRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRLRR : h2TLRLRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRLR : h2TLRLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLRLR
    exact E19B.Tree.all_node_of hh2TLRLRL (by decide +kernel) hh2TLRLRR
  have hh2TLRL : h2TLRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLRL
    exact E19B.Tree.all_node_of hh2TLRLL (by decide +kernel) hh2TLRLR
  have hh2TLRRLL : h2TLRRLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRRLR : h2TLRRLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRRL : h2TLRRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLRRL
    exact E19B.Tree.all_node_of hh2TLRRLL (by decide +kernel) hh2TLRRLR
  have hh2TLRRRL : h2TLRRRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRRRR : h2TLRRRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TLRRR : h2TLRRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLRRR
    exact E19B.Tree.all_node_of hh2TLRRRL (by decide +kernel) hh2TLRRRR
  have hh2TLRR : h2TLRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLRR
    exact E19B.Tree.all_node_of hh2TLRRL (by decide +kernel) hh2TLRRR
  have hh2TLR : h2TLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TLR
    exact E19B.Tree.all_node_of hh2TLRL (by decide +kernel) hh2TLRR
  have hh2TL : h2TL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TL
    exact E19B.Tree.all_node_of hh2TLL (by decide +kernel) hh2TLR
  have hh2TRLLLL : h2TRLLLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLLLR : h2TRLLLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLLL : h2TRLLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRLLL
    exact E19B.Tree.all_node_of hh2TRLLLL (by decide +kernel) hh2TRLLLR
  have hh2TRLLRL : h2TRLLRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLLRR : h2TRLLRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLLR : h2TRLLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRLLR
    exact E19B.Tree.all_node_of hh2TRLLRL (by decide +kernel) hh2TRLLRR
  have hh2TRLL : h2TRLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRLL
    exact E19B.Tree.all_node_of hh2TRLLL (by decide +kernel) hh2TRLLR
  have hh2TRLRLL : h2TRLRLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLRLR : h2TRLRLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLRL : h2TRLRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRLRL
    exact E19B.Tree.all_node_of hh2TRLRLL (by decide +kernel) hh2TRLRLR
  have hh2TRLRRL : h2TRLRRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLRRR : h2TRLRRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRLRR : h2TRLRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRLRR
    exact E19B.Tree.all_node_of hh2TRLRRL (by decide +kernel) hh2TRLRRR
  have hh2TRLR : h2TRLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRLR
    exact E19B.Tree.all_node_of hh2TRLRL (by decide +kernel) hh2TRLRR
  have hh2TRL : h2TRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRL
    exact E19B.Tree.all_node_of hh2TRLL (by decide +kernel) hh2TRLR
  have hh2TRRLLL : h2TRRLLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRLLR : h2TRRLLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRLL : h2TRRLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRRLL
    exact E19B.Tree.all_node_of hh2TRRLLL (by decide +kernel) hh2TRRLLR
  have hh2TRRLRL : h2TRRLRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRLRR : h2TRRLRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRLR : h2TRRLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRRLR
    exact E19B.Tree.all_node_of hh2TRRLRL (by decide +kernel) hh2TRRLRR
  have hh2TRRL : h2TRRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRRL
    exact E19B.Tree.all_node_of hh2TRRLL (by decide +kernel) hh2TRRLR
  have hh2TRRRLL : h2TRRRLL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRRLR : h2TRRRLR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRRL : h2TRRRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRRRL
    exact E19B.Tree.all_node_of hh2TRRRLL (by decide +kernel) hh2TRRRLR
  have hh2TRRRRL : h2TRRRRL.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRRRR : h2TRRRRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by decide +kernel
  have hh2TRRRR : h2TRRRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRRRR
    exact E19B.Tree.all_node_of hh2TRRRRL (by decide +kernel) hh2TRRRRR
  have hh2TRRR : h2TRRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRRR
    exact E19B.Tree.all_node_of hh2TRRRL (by decide +kernel) hh2TRRRR
  have hh2TRR : h2TRR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TRR
    exact E19B.Tree.all_node_of hh2TRRL (by decide +kernel) hh2TRRR
  have hh2TR : h2TR.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2TR
    exact E19B.Tree.all_node_of hh2TRL (by decide +kernel) hh2TRR
  have hh2T : h2T.all (E19C.rowD 11 5 3 2 0 h2T) = true := by
    unfold h2T
    exact E19B.Tree.all_node_of hh2TL (by decide +kernel) hh2TR
  exact hh2T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h2pre : h2pre.all (E19C.preQ 11 3 2 [0,1] h2pre h2T) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h2start : E19C.startP 11 5 h2pre h2start = true := by
  decide +kernel


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro L b hb hcard hle hsize hlin _hcov hs hex hf
  classical
  obtain ⟨x, hx, hx2⟩ := hex
  obtain ⟨l1, h1, l2, h2, ne12⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (L.filter fun a => x ∈ a ∧ a.card = 3).card)
  obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have i1 : l1 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl1, hx⟩))
    (by rw [Finset.card_singleton]; exact hlin l1 hl1 b hb bl1.symm)).symm
  have i2 : l2 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl2, hx⟩))
    (by rw [Finset.card_singleton]; exact hlin l2 hl2 b hb bl2.symm)).symm
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 5 2 0 (L.filter fun A => 3 ≤ A.card) := by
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
  refine E19C.solveW (by norm_num) (by norm_num) chk_h2pre chk_h2start chk_h2T L hsize hlin b hb
    hcard (by norm_num) rest hD [l1, l2] rfl (by norm_num) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl <;> assumption
  · simp [List.nodup_cons, bl1, bl2, ne12]
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show (l1 ∩ b).card = 1
      rw [i1, Finset.card_singleton]
    | 1, _ =>
      show l2 ∩ b = l1 ∩ b
      rw [i1, i2]
