import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1: a complete linear space on
11 points with one 5-point line `b`, all other lines of at most 3 points, and every point of `b` on at most one 3-point line, or some point of `b` on at least three, has a proper
colouring of its intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of the parent reduction. New here (`E19C`): class-restricted catalogs. A class is cut out by
a part closed under subfamilies, checked on every candidate (`E19C.okD`), and a part closed under
adding lines, reached by witness lines added first in a fixed role order (`E19C.pre_chain`). Here:
two catalogs: at most one 3-point line through each point of `b` (no witness lines), and three 3-point lines through one point of `b` (three witness lines). Each catalog row is checked by the kernel (`decide +kernel`); the covering hypothesis is not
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

private abbrev h1aN := E19B.Tree.node

private abbrev h1aZ := E19B.Tree.leaf

private abbrev h1aU := E19B.unpack 11 8

set_option maxRecDepth 100000 in
private def h1aTLLLLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x3a140aa38a9c0b3c1318aa42a32a1931900832c539908264490658a723104c8910cb14e42609912119629c840d322414c2d39908264310985a723104c861130b4e4260990c126169c840d32181620a80b00d006103e106) h1aZ)
 (h1aU 0x31ac3a03aa1aa1bb3024a91ca4439b1090884d342a0118c14a076a5804321826810f2ca6280502582a5d584c10a04705048a0a091418103e086) (h1aN h1aZ
 (h1aU 0x42c8aea68c8cea0ac8ca86730e2062442130eca864219d0865da14850c36d10bcc3298a106d9217896513240db1430ed2a86421b618720580610a40a10c403e0a7) h1aZ))
 (h1aU 0x1c1950d588e611d0e5886150c54dd9d09484401d66190c8417f80453b2a1900af6028a765432105ec02ad0f486042bb482a1d950c4094e81543b2a189029d0198657431205c84530cae86204b9085e6a180850d5dc03cc53100a1abb4089765431024060512eca8624080c0661d9490c4135414c3b292180a6a8198675423104d48530cea846029a90661d58850c120c14c3ab10a01a418198576124304828530aec24806905062595c84d01089144b2b9098221121921121120e003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x74650654375391682415364574232121009587643210dee00ed31442861bac8241444842a21280e003e047) h1aZ)
 (h1aU 0x32a1b29a0b9229bb429a1a392bc13090800843b4aa18905ac428769543102b58830f2ca4862144a0a1e59490c068940cbb2c0a11849a22976581420393442f12ca8462144609e259508c0688c0bcb2c20918499227965841203932430eb2c862411418a1d6590c40a2830e10a11281a00c403e186) (h1aN h1aZ
 (h1aU 0x614224565464873150354265703311205789642031eb1c1902c04216048c0a212803e028) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTLLLLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x63815643270376474265354612702511308a75623104d4640f30ca6482192c425da14c490349183c34a990a0699309876534210d01a0ed30a64281a22c340540842920c206203e0c7) h1aZ)
 (h1aU 0x86304275167450735456827278362812314085a69031429ed00cb34e86043419026159c0c90657082cd34011a0d35809856704231a3a2130cae64281032426159cc8502522844b3a99208462908976532410994a112eca846211064261d94d084294984226028a0a20e003e166) (h1aN h1aZ
 (h1aU 0xec864ca886acc84a6aeca86424006221822884c0640a08c206103e008) h1aZ))
 (h1aU 0xcaf20ce248b0ac8650e4070ae90ec8a866242134eca86402f0c819e61450c095d8833cc2a09812bb086798543102576092f4ca86402f0a81a5e1450c095d4834bc2a09812ba886978543102575092ed0a84206d08c25da149040da1144bb4290a01b422487965143026e2a10f2ca82604dc5221e5950c409b8a23cb42990823a130796852310474250f2d0a42608e849225d9450c09b86844bb2a0981370c889765431026e188ed30a64208e82c1da6148c411d0543b4c2909823a0a4c816021106103e2e5) (h1aN (h1aN h1aZ
 (h1aU 0x8ae6ac0308e6842cf0e6ca6a8a84026240f2d0a46821a6c41e1a5490c4331284c3b2a1188712306978514320dd32130eca86421c82c3405408424906106803e0a7) h1aZ)
 (h1aU 0x1382b1a42b23c3021abc091c091bb288992042d3499020e1680856a932041c2c8150cae480636f811629a48c1070ac02c35491820e15408a65742031b7a0930cae42681352126159c84d026a2244b3a9a10852a848976534210a548930cea864214a61261d950c84294a24226028c0940e003e186) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLLLL : E19B.Tree :=
  h1aN h1aTLLLLL (h1aU 0x181501a491c55605d18c1ca4e0d1d48656118c842a61950c840d63043b4a990a01a4428769532104348830ecb2642806908a1d964c8410d210bb2cc2190818b807685a430212c680ed14a8604258c8261d950c840a9814c3b2a1900953017865a403212c580f0d4a8064258a825e19508c40a9414bc32a1180952815a97604321264c130eca486204290a61d9490c048520cc3ab1218810a229875624301214430ecb408642587021da9410c84b0d03cc32921881518279865243012a3034b2ec806424c58225d9508c4084a144bb2a11809094189756423102124512eac8460242486a55d90c084987043cb2a1908108c28796543201211830f2ac864204228a1e5590c8048450cc3b2a1908100629876543201200c38428448403e464) h1aTLLLLR

set_option maxRecDepth 100000 in
private def h1aTLLLRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xc2eaea6c0ca4e8a0e8c24ec6a8686424212ed0a42861988925e194d084324a2343ca891a0659249876543210c9188cf12a426819629320580842c414406203e0a7) h1aZ)
 (h1aU 0x32a31022ba031c2ac39943aa191a39908883c2d309201c6aa078a56124038d4c10eb4c240871a6821e9584810e34b0604a05085840d003e086) (h1aN h1aZ
 (h1aU 0x2b139a3b23b283b2a1b13aa2a190189088534ba9a108748e08a65743102d418514cae86241a8306a19d504c0b50515433aa09906a0a19876514302d40c530eca28641a818710540920e012412403e0e7) h1aZ))
 (h1aU 0xe06ca810a68c68ecac0a864e8b23230ce2442152cb046820d7302a5a148d041ae5043cb29920835481a986541320648c10f2ca462809d1061e5588c5013a10bb4ac1920835b4076985324106b64152eca46820d4c05e259450c81913054bb2990a027241a9756321404e4430f2ca64280c858269d9450c8138a0cd3ab0a19027121a976523140641c10f4ca826409c3061e95904c813850cc3b2a190822061c094414418203e265) (h1aN (h1aN h1aZ
 (h1aU 0x84276357653812525635471647141320095a8603214e2d012b14c60429c590211301320520920e003e047) h1aZ)
 (h1aU 0x343a91ac3b211a33892a1b0243b2aa0819084c3b2a1900de4229876543210bc84312eca8264172c0a25d9504c0ae580c3cb28a1905ca828796514302b9502d30ea4628156509a61d48c412aca0b44ba990a0558c26897532104ab18330eca864217618a61d950c806ec30e40b00890980a803e186) (h1aN h1aZ
 (h1aU 0x2c68c6eb0282ea4a82ed0ec640a86421902c04214484c05406203e008) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTLLLRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x99181501850ddc8d5cd48d61d8d44850300d04920c09240e003e007) h1aZ)
 (h1aU 0x1158d5821c50d851c914e1dcc950994804c4259e14d04823d884b3c2a189047b08a679543021b04c10cf2a842610e94219e54904c21d244c33a99208562309867523410ac4512cf0a682414064259e150c48280c44c3b29a108550b09876543210aa15130eca684215e1c261d950c842bc34680a81084920c203e1a6) (h1aN h1aZ
 (h1aU 0x702e8a08a6ac2850e0eca6cac4246821a02a0250442620920a203e008) h1aZ))
 (h1aU 0x2151d8415d8911e09599d50c0d85e150c8c844219e548410d5e12433ca90a01abc228679521430578432f0ca84620e0a125e195084c1c1414bc32a1081b82819768532410564892ed0a64280ac90a5da14c84115920b42d3882193e96069785234105b288d2f0a46280b6509a5e148c4116ca0bcc329218833124798652413066244f30ca48206cc485e259490c41b4523c4b292098368a278965241036d1432cf0a64820b019259e14c850160314b3c2990822c061e013011818803e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x6054386174046586432457738252135210879a621043e66810f2d442087ccc8300d02908a20c80e003e047) h1aZ)
 (h1aU 0x3421b8ba8b1a234093aa181a0b1bb292810854abb21810e2c84a957643201c590552aec864218b20629d58d00870d22453ab1a100e1a428a75634210c348350eca8604386492a1d950c8070c91543b2a1908619218a76532410c60c914eca642818c18a29d94c84131830e20a80e00640b003e186) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLLLR : E19B.Tree :=
  h1aN h1aTLLLRL (h1aU 0x1ba40932ab1b920c0230c3c09aa32a19343a81083d432a19081e54068a593210437a20d14b2462086f421a296484c10de823452c9081a1bd0267a5832104308a0cf4b046208611219e96084c10c22233d2c1081a1844267a59421032e860cf4b2482065d0a19e9648500cba1233d2c90821974229a865432103c680f14b2642086ec41e29648c410dd843c52c909821bb0478a5921034376052f4b064208609425e9608c410c1244bd2c109821824497a5821034304850f4b2842065c8c21e9649040cb91443d2c90a019722487a59210432e444d34b0842064a541a69609040c94a434d2c10a019294469a582104325284f34ac286405e341e695904c80bc643cd2b21890178c479a56432102f185a00d006103e444) h1aTLLLRR

set_option maxRecDepth 100000 in
private def h1aTLLL : E19B.Tree :=
  h1aN h1aTLLLL (h1aU 0x12e68a46512aec88ed2430ec82b0604d06aa8642201530ea086422b0c2a61d500c84561454c3aa18108ac24a98754320115845530ea864202b086a559d0c840619032c4b821908a310658974032114610cb12e8604228c119625d0c804518132c4ba19080a301a59674321018540d0b2e0864228a41a165d00c845144342cba18108a284685974320114504d0b2e8642028a056a61810c845d182d4c3201908ba285a9864302117448b530c864022e8896a6190c8405d10b4ad3a19080c1609586704321142a12b0ce80642285225619d0c08450a24ac33a19008a1429586743210142834b12c086422e4c29625900c845c9452c4b218108b924a589643201172454b12c864202e4859669d0c84060704c2b3821908a0d098567403211419130ace86042283126159d0c80450614c2b3a19080a0c1a8596043211716150b2c806422e2a2a16590c0845c52542cb219008b8a2a85964321017143152ac086422e1c22a55900c845c34454ab218108b8648a95643201170c5152ac864202e1872058003e623) h1aTLLLR

set_option maxRecDepth 100000 in
private def h1aTLLRLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xc806ea0a80cb06e4ca4e2a66e2c2426480b30f4240699748248448602a09120e003e027) h1aZ)
 (h1aU 0x80ecc0a88046b0e2e6cb0b0e6cd068624421530ca8642113181d9660850c225c04bb2c21900c29c09768543021853414b0ec408630a582a15d8090c61470601a212212222203e0c6) (h1aN h1aZ
 (h1aU 0x6873525732645271637734256541403120a976543102e088952eca86025c110a61d94d048395424c3b29a10872a82a876532410e80c950eca64281d018b10580680484640b003e0c7) h1aZ))
 (h1aU 0x543728660743573564314981596764581212059a681032466b00b2d5020648cd50261d9508c4196884c3b29218832d0889756401234a92112eac0824695222255d90048d2a2844abb02091a544889657302146486112cae06428c90a26995cc805155484d32b9180a2aa889a56732014554a134ace46028aa9226995cc80518d184d32b9180a31a288a756421035a32114eac48206b4622295d90840d68a8452bb12081ad148c04c10908e003e285) (h1aN (h1aN h1aZ
 (h1aU 0x7014566583460548577532832763221140857a621043ddc80eb2d486043b588280c88604a40a20e003e047) h1aZ)
 (h1aU 0xd0a8e6c0a880704af0ca6e2a890ce2422640af14c46029735015e1a88c052e6904c3b29a0905c50498765234019c88930eac4680339092a1d948d006a122543ab11a00d4224a876532410b730930eca864212a51261d590c8425492601920c09440e003e146) (h1aN h1aZ
 (h1aU 0x2ace4d0eaf04c0e2a6a48ca68286421902c03014604a05106403e008) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTLLRLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x8aec4c8ac6a4e8b06828ec6eca460420212ead008643ab08695e1900c875520d43ab0a019679818756930412ca2434af2c068259430701540920c215006403e0a7) h1aZ)
 (h1aU 0xa870e4caced0e64330a62a84e8c6428420150eca862415b81166a1c1084eb2c02cc53a0109d6540a87654302186a0930eac2486107212615d8850c20e2244bb2a190853a2498765432108d30930cea684211a51261d950c8422092422602a41240e003e146) (h1aN h1aZ
 (h1aU 0x2ce68ac46a8cc90ae0e6caae04826241c02604215088c0a112803e008) h1aZ))
 (h1aU 0x421b1a328ba11bb2b8c3293298bc229909080043b2c992083cc248765932140798450ecb264208f30865e19490c41c9424bc3292098392829786524103725032ed0a48620e49125da14904c1c9214bb4292081b9241798654231072308f30ca84260e4609e61950840dc8c0bcb42a118839144796854213072284f2d0a84206e450661d590c8417c524c3ab218902f8a298756431025f14330aec86420be192615d90c4817c314c2bb218812f861c214226032003e2a5) (h1aN (h1aN h1aZ
 (h1aU 0xe8c6a28c6cb0e880e2cacea4a8604264212ed0a42861990865da140850f60a0cc33aa10986e1219678520143d81832d0ea48261b828720580620a211206203e0a7) h1aZ)
 (h1aU 0x57462138952639874613515275714143200a876543210bdc04b350e08625796016629d00c4af2a02cc3d218095e520a876543201b1a0512aec486214f20a25d5908c429e2144bb2a190853c229876524310b430530cea846216850a6195d0c842d091301520921120e003e166) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLLRL : E19B.Tree :=
  h1aN h1aTLLRLL (h1aU 0x100ca84e684f2a6c6a2c530eaec8865106c8422014b2ec6842075c02561a8d0840e710453b2a1810946048a7654320128c0514eca864205180565aa0050c8e2a02b44d1a1081bd20a9567120431ca0952ace248063940aa559c490c07280cc33aa118815c4498675421302b88530cea84206571066195cc90407e124c32b990a00fc2298657321041f842f34d02086470e01da6290c840dd9044b2b908218e30489657214031c60512cae4286038c06a1d9490c40ad42543b29209815a82a8765241032b50350ace468203e892a159c8c5007d11542b3918820fa218a765324102230914eca642804460a29d94c841088c0cd33a91a08111449a675231402228534cea46208445062995cc9040d8924532b990a01b1228a6573210436243241240e003e484) h1aTLLRLR

set_option maxRecDepth 100000 in
private def h1aTLLRRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x360475046878754325464627256211513085a7631420cfe00eb2d4628419d88248448508908908e003e047) h1aZ)
 (h1aU 0x1815d8150dc0dc95589d1e090d0a60490c442a6194c08526a302b4d38a1814cb20596a714032995410f4ca486032a58229d94900c65470601a092092818803e0a6) (h1aN h1aZ
 (h1aU 0x4c828c50aeea2ea8640ca84860a24621902c0421460508940c403e008) h1aZ))
 (h1aU 0x10728a4a906ed26af4c288a68ec4c304e422010d2ea84620e5c01961e908c41c710453b2a1900b66028a765432106cc02ad2f446820e1482a559c8c4114a8154ab3918a02950198756321405c84530eac64208b9085e5aa00850db9a0434bd11a083332089576431024c60512aec8624098c06619d50c481ad214c33aa188135a41a8756312404d44550eac624089a88625d9484d0188c144bb2909823118189675213405128512cea42608a250625d5848d01209144bab0918224121911141420e003e2e5) (h1aN (h1aN h1aZ
 (h1aU 0xc70ea2eac4a0c2e60e86c86caa88426420d0f2a26481c50865da148c4137120c3cb2990826d1819768541023d72830f2ca02649c6287804c05208909406203e0a7) h1aZ)
 (h1aU 0x39832a032a1a32943c8abb3a2a0c1389109842d3b18a10607007596a31420bfc4114eca864217d8055a1e8d0482ea90543b2891a04dd0198765123409f8432d0f42468174c8261d94d04826d80d43b29a0904fa219876513240a430330cea628414850661d950c8422c90c90890a11210e003e186) (h1aN h1aZ
 (h1aU 0x536234166875344756453014253210c41602213405023105407003e009) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTLLRRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x60374505456783427167536851221132409576a43210dbc40ad0f486421b548244450602a09220e003e047) h1aZ)
 (h1aU 0x3c31a8c132832ba1a83b0a1b932a192109884c3b2a188143c2298765431208784330eca862416688a61d950c40acd10cc33a9a0904e94298675341029d28330eca682413c48a61d94d040a7890cb43aa18904e8c296875431029d1832f0ca862413c28a5e1950c40a7850e40b00c414406403e186) (h1aN h1aZ
 (h1aU 0x84c6aea8e28aae8c0ac8c70402642461c0260282488884c415003e008) h1aZ))
 (h1aU 0x21338aa89b2383b10c2338a9c22c32a190190842bcb21081bf49085796241037e9110af2c42806fd21215e588410dfa4153acb21081bf310a7596241037e6114eb2c42806fcc129d6588410df9813d42b219083f9a097685143207d3212ed0a82640fa6225da150c481f4c24bb42a19083e982a678514320782614cf0a82640f04a299e150c481e092533c2a19083c1229768514320781612ed0a82640f02a25da150c481e0524bb42a19083c0a2c415016006103e2a5) (h1aN (h1aN h1aZ
 (h1aU 0x4cea8a0c24e084ec8eac6aec4a628642130eca86421cf08661d94c50838d80cbc3289a1071a817968542130e3282ed30a48261c6307205804484c05406203e0a7) h1aZ)
 (h1aU 0x8ae6608b0d0c48aad08e686c4ee46a40222130ace642098ec82619d50c84249824c33aa18904930267895321408f448cf12a648211e889da6148c5023c923b4c291a08479226589732104c71c0ed12a8642124311da2550c482486144b3a918a0478a489675234108f14530eca642811e19261d94c90423c31680a810852818803e1c6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLLRR : E19B.Tree :=
  h1aN h1aTLLRRL (h1aU 0x15891e0d95141d1a101c98ca1cd952244c4841aa6150c84147104c3b290a182860189a67123044f8c130cea082649d106615d8500c90610acb539081a27aa0a8765403124e50350eac82604828865d9610c84134e042bcb20189261a09a865341024b3034b2ec0826498581e9a150c0492ca0c53b2a19082312198765432104a1c0d34ea40268923065e9588c050fc50bc34aa09019f861a092418124803e245) h1aTLLRRR

set_option maxRecDepth 100000 in
private def h1aTLLR : E19B.Tree :=
  h1aN h1aTLLRL (h1aU 0x2b1c2402b21ab832192141bb1c9430a448b908854b2c1218815cc0a9685243102b9410f2ca426805520a1e59484c10aa40c54bb100a194c609768531240218852ed0a62408431065d960c490086114bb2c1890210c2176958423102b680ed30a8462056c82a5d9448d00a98154bb2891821530159a7602143294c14cf0a264804290a99e144c8108520d33ac0992010a22a675813204214430ecb486042507021da950c084a0d03d432909a0139827a86521304273032b4ec0248646582699d48c5006ca14d33a918820d9419a657231401b24534cae4620836486295d84090c8c704353a990a00d8c286a75321041b1830d4ae642803628a1a95cc84106c50cc3b2a18900d06298765431021a0c38128828803e444) h1aTLLRR

set_option maxRecDepth 100000 in
private def h1aTLL : E19B.Tree :=
  h1aN h1aTLLL (h1aU 0x2590d40d5d8651508e1da0525d8805d88d50e24842a59610c840426054b42a1908084a087965324100f9090f2ca642801f20a1e594c84103e40d4c32a19080846087695324100f8890ed2a642801f10a1da54c84103e20c3b2c9920807c2487659321400f8450ecb2642081f085d96610c84039c03b4ac219080734076985432100e64152eca648201ac12a5d94c8500358154bb29908206b015976a104320c580b2f4c2086418a829e1948d0402d4253c32918a005a82a7865231040b502b34ec20864189829da148d0402d2253b42918a005a42a7685231040b4834ecb046820168929d9608c5002d1153b2c1188205a219576a014320c3812af4c0286418681ea194c90402cc23d432990a0059827a865321040b3032b4ec0286418581e9a14c90402ca23d342990a0059427a685321040b282f4cb06482016491e9960c85002c913d32c190820592198765432100a1c130eca864201231261d950c48024614c3b2a1881048c198756432100914930eac862401228a61d590c4082450cc2bb21908048649857643120090c530aec86204121870850803e683) h1aTLLR

set_option maxRecDepth 100000 in
private def h1aTLRLLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xa08e4ce0906e6ca88caad08eca66242240caf14684039388248448602a10910e003e027) h1aZ)
 (h1aU 0x1518e1194195c5108e1d8261459cd0c84841629d8490c2213053b2c1a100c19c0a768534021833410b2ec0286508582615d8810c618705018890898429003e0a6) (h1aN h1aZ
 (h1aU 0x2485356872142075486467675540133210a976543120e8640ed30a86421a4c119e2550c8437d4244bb29a108722247698534210df28930cea86421c8493205808423085407003e0c7) h1aZ))
 (h1aU 0x10d28870cae0c50ae24ea8d00e86a922a646221530ca86240c51821da5484c118620cbb2c190823042176598432105c700ad34e40628a4c8261d950804d4180acb538118a292a097865240135050330eac86024868861d9690c08578e043b4aa18812d1a098765210434b3034d0ea62084aa5821da54804d138a0c4ab39009a23121a867513042551c10cf2a042689c3061659c084d11850c32cb9081a20861c094424424203e265) (h1aN (h1aN h1aZ
 (h1aU 0x20437951686476546317254234535121008596a20143dfc40b134c04827bf50180a844a0608940e003e047) h1aZ)
 (h1aU 0x5687254676045303265415823649873214107865a20431b4580f2d0a6280550a81e6194c410aa13043b2d01218da1c09768513402a83412f0ca260855058261d94850c2c870610a112122130103e0e6) (h1aN h1aZ
 (h1aU 0x5231766554503761476326374031221076a9543102eb1c1a02a03014848a0c213003e028) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTLRLLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x3823299b42a290c239a1ba0bb1a8910b0042d3b219086af005968a20314d0a40f2d5004269a0d02424505048a0c08e003e067) h1aZ)
 (h1aU 0x283b422403931b1439a92b9ab29b409908a03b54aa1908517006597a413209dc4134cae826413380559e68508c2769054ab38a1184cd01987654321090842ed3148642130c8261d94850c25180cc33aa01895224198675341208244312eca082654860625d950c8420890c84884a40a40e003e186) (h1aN h1aZ
 (h1aU 0x863467535344037653527665201141206598743210ea1c1a02a04214848a0c213003e028) h1aZ))
 (h1aU 0x1815145caa610e11c4d8a5518994c51a14c84019661d0c841e780453b2a1900b9e028a7654321073c0350eca86402e740aa1d950c841ce80bb54c02190b4380769a84032168680ed31486042d0c8261d950c80565814c3b2a19082cb0198765243105c50530eca48602b8a06619d508c4171214c33aa1180ae24198657432105c44530cae86402b888625d9490c4170c144bb292180ae18189675423105c28512cea84602b85062595d0c841709144b2ba1900ae121921122120e003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x215d81508d015d8d60591d4c4d9c8c5048281490891091808e003e007) h1aZ)
 (h1aU 0x1d158861cd81951ca119594d0a5144c0c844261d950c8064a114c3b2a1908494219876521340a944530eca4260952886259d448d02a49144b3a89182549216598743021c41c130eca826417e30a61d9504c0afc60c4bb2921884e8a289765243019d14330cea846213a18a619d508c067430e40b00c114814803e1a6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLRLL : E19B.Tree :=
  h1aN h1aTLRLLL (h1aU 0x6d04ae8840ed0a66d2e42e1082c508aa8642a214d2b0864206d5029a6150c840da9044bb2a19080d50289765432011aa0352cb0864206d302a5a150c840da5043cb2a19080d48287965432011a9030cb2e846203510a1965d08c046a20c32bca11880d42286579423011a842ed2b0864206cd01da6150c840d99054bb2a19080d302a9765432011a602f2cb0864206cb01e5a150c840d95053cb2a19080d282a7965432011a5034cb2e846203490a9965d08c046920d32bca11880d222a6579423011a442b512e48620345096a25c90c0468a0ad43c921880d1225a879243011a242b152e486203430962a5c90c046860ac53c921880d0a258a79243011a143840c406403e404) h1aTLRLLR

set_option maxRecDepth 100000 in
private def h1aTLRLRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x2c2303b18c22139ab2a32989ba2990908032cc390a1866f00769a821034cc680ed3144260998c8240c44844a40c40e003e067) h1aZ)
 (h1aU 0x1c5a11d194c18d1d49590150e25d588c4841aa614850c2531044d32a0901ca460687a523014945412ed0a60843286829e1940c90650b0504920c09240c103e0a6) (h1aN h1aZ
 (h1aU 0xce2aea86a0ce62c6ea86ca8608442421902c0421620a206206203e008) h1aZ))
 (h1aU 0x15c08d9211809e0d810d5c4a1461d51518448c1d69a4410c9b7403ab548821936e40896571034264c2112cae02684c9821669a0408d1c2c02cb540811a38540896570243163a2112cae40862c742261d9508c4132484c3b2921882648898675423104c8a130cea4862099122259d4904c13d4844b3aa109827a8889765241304f4a112eca842609e92261d95084c1bd184c3b29209837a2898675241305232130cea84260a462261d94904c148a84c3b2a109829148848c04910e003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x48125745065442587657362786103213106798513420d084330cea60249c2485d66190c40b94704bb428091a6d8c19786510234d91432ed0a20469b018720580610a111814203e0c7) h1aZ)
 (h1aU 0x540637581205387665735842876242143109865732104bd8430f52c0486378e021e698810c6f1a043cb510a185db209876543210b260330eca6820550a06619d50c40aa120cc3b2a188156a218976534012a830312cea860255050625d950c04ab490e04a05242240e003e166) (h1aN h1aZ
 (h1aU 0x104e8ca4e6e8aa8c68eaca8646c22042190290490610a80e006403e008) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTLRLRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x402587360725676551948672465131423085a7931042d7d00b350e84063b3602113014a0520920e003e047) h1aZ)
 (h1aU 0x4032b3922c9a1ac3b118aba923340a10988044bb2a190858e029876543210b1a0512aec4862108a0a25d5908c42112144bb2a19084222298576243108430530eac846210850a61d950c8421091490891091808e003e106) (h1aN h1aZ
 (h1aU 0x2e84cb0acea80ca8a8e46c8e06246421902c0304502888980c803e008) h1aZ))
 (h1aU 0xc6a28f0e8ca66ca48a0e86c86ec52502a4022130eca86042f709261d950c805ee114c3b2a19083dc21a9675432107e64130cea86420e2c12619d50c481c5814c33aa188138b019678542310564492cf0a84260ac88a59e150840d5910b4c3a921882b124698752413056244d30ea48206ac485da6950c841f8703b44aa1908388c4768954312071184ed12a86204e2305e259490c4158523c4b2920982b0a27896524103561430ed2a84620ac1921da55084c1583143b4aa1081ab061d015012818803e2e5) (h1aN (h1aN h1aZ
 (h1aU 0xcf08a28b0c0c8aa8ce6102ce4a84626420cf12a68241c908661d94410cb7120c4bb2980a1731817896512304d718312eca68025c6187405406088c0940a203e0a7) h1aZ)
 (h1aU 0x2a33aa108ab1a3aa3b192394191c0b1908004c3b2921885aa429876524301b548330eac486216a88a61d5890c06d510c4bb2a11885a9428976542301b528312eac846216a48a25d5908c06d490c3cb2a19085a8c28796543201b51830f2ac864216a28a1e5590c806d450e10a112123038003e186) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLRLR : E19B.Tree :=
  h1aN h1aTLRLRL (h1aU 0x3ab1a41a3282a1bb0b12c2380a41c39b109084c3b2a190821e01a986543210428c12cb0e4268083106595e0850c10610bb2cc10a1821380a876534210416034f0ca8642082a061d9650c40900e043b4aa1809201a0a9865104323e3034b2ec2086480582619d4904c0fca0cc32b921881f921a957601432401c12d0ea842607e3065a15d08c40fc50bb2cc218811f061a212212222203e225) h1aTLRLRR

set_option maxRecDepth 100000 in
private def h1aTLRL : E19B.Tree :=
  h1aN h1aTLRLL (h1aU 0x465930387645162453875487203765932182110a968543210229410f2ca862404320a1e5950c4088640d4c32a1908114608769543120218850ed2a86204431061d964c8500821143b2c990821042176598432101f700ed2b0864203ed01da6150c084799054bb2990a00eb02a9765321041d602b2d4e2048638a821e59490c406d4143cb2921808da8159a67102431c4c10ed2a486203690a1da5490c046d20d3b2c099200d222a7658132041a4432ad4e0248638681e259508c406cc13c4b2a11808d98195a67012431c2c0f0d2a8462036509e1a5508c046ca0bd32c189200d1227a658312041a2430f2ac862403228a1e5590c4086450c3acb218900c8628759643102190c3842840c403e424) h1aTLRLR

set_option maxRecDepth 100000 in
private def h1aTLRRLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xeca8c0a88a0470caf04c28e8e2a6242460b0ed4420879948301490890c05120e003e027) h1aZ)
 (h1aU 0x806cea50eb0c44d0aee8aca264846e262800cb34e608431f902a159c8c5023b022b54b81a10c7d808a657321408ea0930eac4286103212255d8490c206224c33a9920846a4489675342108c44912eca468211a61261d950c8423092422602a40a40e003e146) (h1aN h1aZ
 (h1aU 0x5368126243575726074363725540413210a956743021e590952ace86403cb20a2595cd0087952244b2b9a100f2a429876543210e818930eca86241d030b105407004845407003e0c7) h1aZ))
 (h1aU 0x3ac3124238ab012433b3aa190431baaa1989084c3b2a1810b442498765432016884530eca86420d10865e194c904199424bc32990a0332829786532104665032ed0a64820cc9125da14c850199214bb429908233241798652341066308f30ca46280cc609e61948c41198c0bcb4291a0833144796852314066284f2d0a46208cc5061e5950c8419c5243cb2a1890338a28796543102671430ed2a86420ce1921da550c4819c3143b4aa188133861e013011812803e2a5) (h1aN (h1aN h1aZ
 (h1aU 0x4318123a8ab9b02a32c3a431bab092099042d3ca09906e680957a813024dfc80b34d080247c360211301460510940e003e067) h1aZ)
 (h1aU 0x29023b303a1a822b438a128b3c132289909844bab00a11cbc8489576014239788912cae0462971092a5d584108e5d4254abb08211cba44a965720314b844914eac4280764612295d88500ec8a2602a20c20908e003e106) (h1aN h1aZ
 (h1aU 0x29b10bbab0b0aa22839b228ba011989054bb29a081754449a75632401eb0c9882c0340504484680a803e048) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTLRRLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x4aec8ad0ee86ac4b08c6ee70246248200b30d464803af48300c90604a20a20e003e027) h1aZ)
 (h1aU 0xe08ca4c0a80a4c870e48a8ce30a2ce622460b0f52208475f50161da9040caae904c3b2a19084bd0498675432019c88930cae648030b092a1d9490c06a142542b391a00d6a248976532410a330934cea468032a512a595cc90423892601920c09240e003e146) (h1aN h1aZ
 (h1aU 0xa68ca668ecf0a824ec6aca6224080421812814c0842c814814803e008) h1aZ))
 (h1aU 0x3c12a4b0821b28c2a3b192a0c1bb40b139908043d32a19083cf00759a64321075c80eb2d486420eb882295d90c409bf01452bb2189037e01579a64231075a80af2d484620eb482a15d904c09be81542bb2099037d0198765143206288530eca28604c510661d5850c818a114c3ab0a18131421879a624310756810f2d448620eac82615d850c09bd814c2bb0a19037b01a8765413206248550eca82604c4906a1d5904c818911543ab20981312218a765431206228514eca86204c450629d590c4818891453ab2188131121920a20c20e003e325) (h1aN (h1aN h1aZ
 (h1aU 0xa8ea86864aec4a8ec2ec6ad0284426002130eac860259a8861da54804d378a0c4ab39009a6a9218679502134de1830b2ce04269aa28702510911181c024203e0a7) h1aZ)
 (h1aU 0xa8650ca88d0a4ea0ec8664f0c308e4026420d0f2a862056d089a1e550c482da10ac3d301a10e29609876532410a928530eca648035250661d94d084308914c3b29a100e1121578a630421c51c12f0ca468215230a5e1948d006a460cbc32a1908610a29786543201c214330eca864216618a61d950c806cc30e40b00c414422403e1c6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLRRL : E19B.Tree :=
  h1aN h1aTLRRLL (h1aU 0x630eac928e3250cec8506a10c2a66e8ca86440212f0ca8642077881a269410c84e308344d2a01909c608689a54302138c08d134a8640271809e61950c840ee90434d2821909c510869a54032138a110d34a86042714121a6950c804e28143cd28219097c30879a5403212f8510f34a860425f0921e6950c804be114bd32a19081daa0687a50432138520d0f4a8064270a21a1e950c084e142343d2a19009c282697a5043212f460d2f4a806425e8a1a5e950c084bd1234bd2a190097a2279a65432103b3410cf4a086427064219e9500c84e0c4433d2a18109c184867a543201383052cf4a086425e4c259e9500c84bc944b3d2a181097924967a5432012f2450ed4a086425e2c21da9500c84bc5443b52a1810978a4876a5432012f145301a006103e484) h1aTLRRLR

set_option maxRecDepth 100000 in
private def h1aTLRRRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x10ce0a864ac8408eac6a6acee64c2642280b314e80247a550211301520920c20e003e027) h1aZ)
 (h1aU 0x7258460654313674985657725447323121009587643210a2e0114eca864214380565a2880c528290543ab118a041d0198756041329f842f2d500426940d0261d94c90420d80d43b2a01894fa4198765432109130330cea4026904506a195c08c520890c848a0a09140e003e166) (h1aN h1aZ
 (h1aU 0xa8a8a862cec486ea2e686aec64200421806884888c0e012222203e008) h1aZ))
 (h1aU 0x1420d25849d0a19dd914d15984a154dc604c8025629c9040ddb204ac3d12081bb6209a7653412063c0934eca68420c78096629d0840ddaa02cc3d21081bb520a97654312063a0952eca86420c740a615d90c481be424c2bb2190837c8298756431205488930eac86420a910a61d950c48152124c3b2a19082a42298765324106c48930eca64280d890a61d58c9041b1124c3ab190a03622289765234106c28912eca46280d850a25d588d041b09244bab118a036122602a40c40e003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x750437656752831275152466432243110068a9704123e2700d134e80247c4d0301501921121120e003e047) h1aZ)
 (h1aU 0x1d94851915d19cc955d0c80a1d8550cc04841da2544c812aa113b44a89920554219786542130c25052f0ca8420784a0561a9c10c870cb044b3a990a04f14289675321049e28312eca462817248a25d948c412e490cb43a98920530c29687531204a61832ed0a842615618a5da150840eac30e40b00c41140a403e1a6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLRRRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xc2ea490e86e8ca8e6c0ace2a86406244212ed0a86421930865e19480d076110bcc3298120ec9218796543102db182ed30a40269ac18740540610940c20a203e0a7) h1aZ)
 (h1aU 0x84eb08caaf026c4c6a8e10ec28a864602420d0f2a862416c891a1e550c842d9112c353882195816089675234109228912cea4628124509da254c850280923b44a9920850122568a701432b01c10d2ea64821243121a5d4c850248613c34a918a0500a47869523410a014530eca862410e19261d950c8421c31640b010858828803e1c6) (h1aN h1aZ
 (h1aU 0x4acec8a2aec6ce8a106e846a02864421c02604215048a0c213003e008) h1aZ))
 (h1aU 0xe708ca70a2f24ca8eae650882e6ca864242c014f30a08642ff0c29e61500c85fe1453cc2a1810bfc24a7985432017f8454f30a86420ff0859661c10c85fd8832cc3a0190bfb0865987430217f608cb30e86402fec099661d0c841fd80cc32b82190bf8d098657403217f19130cae86042fe3126195d0c805fc614c32ba19083f8c1c816015016003e1e5) (h1aN (h1aN h1aZ
 (h1aU 0x432b98a219343ab1098ab920b390aa18043d4b010a1f3b80879a620143e76810f2d442087cec8301501921122120e003e067) h1aZ)
 (h1aU 0x393241a3c29330b981933b2192aa1b8a810854b2b8a18158450a965741302b089152cae86205611122559c50c0ac14844ab3a0981582888956743102b050930eca84261862c261d94904c30c544c3b290a18618a4a867542130c30e150cea48261861a2a19d4850c30c32620b00d00908c203e186) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTLRRR : E19B.Tree :=
  h1aN h1aTLRRRL (h1aU 0x42328b102a3a0339aac1b93aa1b0cc11990884c2d3218092a4a087965213404b903314ac86024a91821da5484d012e20cc3b2909a023c21785a640312545414f2ca4628096a05e295900c49513053b4a918a025a41a876523140474430eb4c08624a8681ea594c85012cc0c3d2b021892a1607a695321404b28314eca642808e4861e958840d0f850c3ad31081a1f061c21421820c203e225) h1aTLRRRR

set_option maxRecDepth 100000 in
private def h1aTLRR : E19B.Tree :=
  h1aN h1aTLRRL (h1aU 0x24b2c0ac2314bb02298091b4c10a9ba2cc1b99084c32d2181096cc0986a5430212d94130eca862405520a61d950c408aa40cc532a181096c6098675431202a88530cea86204551066195d0c480aa114c32ba1881154217865a403212d580f0d4a806425aa82a1d9504c80a941543b2a09811528178a65403212d4c150cea826405490aa19d504c08a920d432ba099015222a8657413022a4430ecb4086425a7021da9410c84b4d0453b28a190151828a765143022a3030f4ca086425a582299d450c80a8a14533a8a181151418a657143202a24514cae286045448661d950c84090704c3b2a19080e8c298765432011d18330eac864203a28a61d590c8047450cc2bb219080e86298576432011d0c38428430403e444) h1aTLRRR

set_option maxRecDepth 100000 in
private def h1aTLR : E19B.Tree :=
  h1aN h1aTLRL (h1aU 0x14859ce5228d00a59c620559d1d8a0d550c90d580425e1950c8405f804c3b2a19080be80987654321016c8114eac864202b8821da9410c844b0843b52a019089608876a54302112c090ed4a8640225809ea1950c84052a043acb2108189d10875962410313a110eb2c42806274121d6588410c4e813c532a19080a4c08579642103139210af2c482062722215e588500c4e4242bcb1082189c82a7685043210c8a14ed0a80642191229da150c084322253b42a1900864428659742103108610cb2e48206210a21965c8500c4212432cb90821884229a86543210146814eb2c8420626c429d6589040c4d8453acb10a0189b04a75962104313605314ca8642028b0295e590840c4d4852bcb1208189a88a579621403135094af2c4208626a0a5da1410c8431284bb42a01908624897685430210c4892ed0a864021890a9965d0840c4118532cb9208188228a659721403104494cb2e420862088a1d6990840c38a843ad31208187148875a6214030e2890eb4c420861c50a15e990840c386842bd312081870c8857a6214030e1890af4c420861c308d006103e683) h1aTLRR

set_option maxRecDepth 100000 in
private def h1aTL : E19B.Tree :=
  h1aN h1aTLL (h1aU 0x339040ac9a0193cc0a2ac32190ca030c4b9bb2aa190843d32a1908037008a7654321006d00f52ac864200b901ea5950c84017104b2c3a108182610965872410304c112cb0e42806098125961c8410c1301543b2a190803580a79564321005a814f2ca864200b481a561d0840c128834ac39208182508695872140304a08d2b0e420860940aa5d590c840166054bb2a190802ca0659874210304920cb30e48206092219661c8500c124232cc39082182482765a842103038a0ecb504820607121d96a08500c0e223b2d41082181c427658a4210303860ecb1448206070a1d96288500c0e123b2c51082181c229876543210067010f2ac864200ad021e5950c840159054ac3a108182310a9587241030461152b0e4280608c12a561c8410c118144bab2190802ac08976543210055414b30e8420608a429661c9040c114452cc390a0182284a598721043045052cb508420606942596a09040c0d244b2d410a0181a44965a821043034852cb1484206068c2596289040c0d144b2c510a0181a249658a210430344530eac864200a70261d950c84014d02d4c3a1081821905a9872410304310b530e42806086116a61c8410c10c134ad42108181950695a82410303290d2b504280606511a56a08410c0ca134ac521081819306958a2410303250d2b144280606491a56288410c0c9132cd421081818d0659a82410303190cb3504280606311966a08410c0c6132cc521081818b06598a2410303150cb3144280606291966288410c0c5106103e902) h1aTLR

set_option maxRecDepth 100000 in
private def h1aTRLLLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x11c04d819c95814d115ccdd09194944c84248448602890910e003e007) h1aZ)
 (h1aU 0x11c14d81d48da18150d491d9055d8504848c1961e90c8061f1044bb2a189043604897654312085a0930eca864210909261d950c84205424c33a9a10840a4498765432108044912eca8624106612259d4d04820ca2490890c04910e003e126) (h1aN h1aZ
 (h1aU 0xa68cce8aac68ca8687042e270e424004210f2ac42861bd086a5d94c50837920cd3b2899206f14187a5643210de14330eca864219e18704510980c814118403e0a7) h1aZ))
 (h1aU 0x14119c09186160188d511d94c61d8d4e08c48421da550c8058220c3b2ca1900b0421765984320159700ed0b486024a6d01da2950c0494d904c2bb10821a3b017865a4031253580f0d4a80624a6a82561d88050d1d40c32cb810a1a0a418657902143414430ecb408624a67021da9410c494cd02cc3b010a1a3981685972014341282d0af240286824859625c8410d0460b2c3c90821a08a1c214224206203e245) (h1aN (h1aN h1aZ
 (h1aU 0x1654470518266275374656343543021210a867503142e064112eca8462192c4261d950c84341284bb42a091865a306978532140dd260ed12a62481be2c3405408426106406203e0c7) h1aZ)
 (h1aU 0x8547386502751685628430178654232314105769a43021a7700af2d4806434ed0165da810c869d6043b2ca1908589c09768543012ad3412f0ca806255a58261d9410c4ab470602a212222222103e0e6) (h1aN h1aZ
 (h1aU 0x34389aab0920bb2a181b0ab22101a9084c3b2a190875481a957643102eb0c390290380448508640b003e048) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTRLLLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x70542369485548736642457732532111007698543210d5e00ed31442861a6c8242442842a40a40e003e047) h1aZ)
 (h1aU 0x10ca4c0a90cae62064ea8e68a432490682421134ce802474b18165a9c1084e955043b2d10a18509c097685234019c3414f0ca640833858261d94850c25c70601a212118424203e0c6) (h1aN h1aZ
 (h1aU 0x54624285765736206544546730111230a867503142ea641a02a04214a06106406203e028) h1aZ))
 (h1aU 0x1c8d2198d215dd4c911a1c8541618c950c4084261d950c085d2124c3b2a1900ba42298765432107484330eca86420ecc1261d950c481d9814c3b2a18813b30197865234106d5092f0ca46280daa0a5e1948c411b540bcb42992083694479685321406d284f2d0a64208da5059661d0c841dc704c3b2a19082c0c498765431205818530eca86204b03065e194c90419c524bc32990a0338a2978653210467142f2d0a46820ce191e5a148c5019c313cb429188233861c816011413003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x6523477186657406347527454350132210a876542130d48a150eca48261a9122259d4c0493806844b3a81892700c88956732014e516112ace46029ca2a310580680a109106103e0c7) h1aZ)
 (h1aU 0x1c91855d0da1951195c8c214984d5080c84419e2544c812821133c4a89920504219867543120a948530cea862055290625d944d083089144bb289a01611217589634021c31c0f12ca246813a309e259448c127460c4bb289a105d0a28976513402ba14312eca468213c18a25d948d0067830e80a80c211818403e1a6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRLLL : E19B.Tree :=
  h1aN h1aTRLLLL (h1aU 0x865394125438769135a7644534823717628210085a764321033e00eb34c8642065901d65a90c840cb10453b2a181096e048a765432012dc0514eca864205b8055a69d0c840baa02b4bd2190817520a95761204329a0952aec248065340aa55d8490c0a680cc3b29920815c4498765321402b88530eca642085710661d58c9040ae124c3ab190a015c2298756321042b8430d34e684205cd021a5e8d0840b99044abb1082194b0489576214032960512aec4286052c06a1d948d040ad22543b2918a015a42a8765231042b48350eac4682056892a1d588c500ad11543ab1188215a218a765324103530914eca642806a60a29d94c8410d4c0cc3b2a19081114498765431202228530eca862044450661d590c84088924c3ab2189011122987564310222243241440e003e4a4) h1aTRLLLR

set_option maxRecDepth 100000 in
private def h1aTRLLRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x504287367466514738516734365132120058a9604123cbb00b134c802479750211301520920920e003e047) h1aZ)
 (h1aU 0x76435543876246839153672537154121200689572314093e0134aec82461198055a29c0c9064aa0543ab0921846d01986754310290882f2d14462091ec8225d58490c20580cc3ab18120c8a8198756042138244314cea82605045062595c04d0a2c90c84844940c40e003e166) (h1aN h1aZ
 (h1aU 0x2bb13a2c4311a1c28a9c3b312a39a0890044bb2a1908748648976543120e90c512eca86205d218710540920c21601a003e067) h1aZ))
 (h1aU 0x1408d259c61cd1a1d950d4d199490a055c8440195ea4410c9bb204ac3d21081b6e209a6753412055c0934cea68420ab8095a9e4050c9bac02cbc512081b6d20a97654312055a0952eca86420ab40a6159cc85013e424c2b39920827c8289657231404f88912cae468209f10a61d950c48116124c3b2a190822c2298675423106c48930cea84260d890a6195cc904179124c32b990a02f22289765243106c30912eca48260d860a2559c8d041789244ab3918a02f122602a40a40e003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x8567054350128377622856652372431140687a904132e46810f2d448063c6c8301501911141420e003e047) h1aZ)
 (h1aU 0x2b13c1b8b283b41933a99202132c2a209908343ca990a057a846879532410af504d12ea642815e911a25d4c9042bd21433ca918a0579848679523410af3050d2ea462815e5121a5d48d042bca143cb2a19085e0a48796543120bc1450ed2a86421781921da550c482f0317009810851812803e186) (h1aN h1aZ
 (h1aU 0x39ab09340ba9a31baa321aab20108990453ab21180f5c829a57624301eb485882a03802423105407003e048) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTRLLRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xe48ac68ca2a86cd08e40ce6aa68026442130eca42861a7086619d48c5036120c4bb2992086c1817986534102d71432ed0a86025ae187804c0520890a412203e0a7) h1aZ)
 (h1aU 0x1a42b8a3c18b3ac3181b2a32a193a28110884c3b2a1881564229876543120ac84330eca428615cc0a61d948500eb980c34ba892184f28286975124039e502d0f2a428613c509a1e548500e78a0b44ba98a10558a26897531402ab1430cf2a268415618a19e544d00aac30e40b008a0980c403e186) (h1aN h1aZ
 (h1aU 0xc684ea8286ceec8a0ea646a8026c4421c0260281488888c413003e008) h1aZ))
 (h1aU 0x87451703865454762838643764253537220110a9765432017d640f12ca64208f6c41e25948c411ed843c4b2909823db0485697210437e4c10cf2a84206ba94219e549040d7524433ca90a01aea4489675243015746112cea84602ae8a2259d50c8055d122c4b390821bf1a068975421035d320d12ea48206ba621a25d48500d74c24c3b292180ab93098765423015725130eca86402ae492259d490c05b85844b3aa1180b70a889675432016e14930eca48602dc1c261d9508c05b8344c3b2a1900b7064d01502110c103e305) (h1aN (h1aN h1aZ
 (h1aU 0x595159dd814d1945d486121d88c9048c300d02910c11480e003e007) h1aZ)
 (h1aU 0x39322c2b0b91bab18321943992b2a180a108543b2a1081e2450a876524103c489150eca428078911261d9490c06c1484c3b2a1180d82889876543201b050950cea6428186342a19d48c5030c645433a909a0618c4a876532140c516150eca462818a2a2a1d9484d031452620b00d009086203e186) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRLLR : E19B.Tree :=
  h1aN h1aTRLLRL (h1aU 0x20dd19558611d095cd81e1944d9cca1150c848402a61d410c84ee1854c3aa01909dc28a9875430213b849530ea864027708aa61d50c840ee10b4c2b821909da5069857403213b490d30ae8604276911a615d0c804ed2134c2ba19081da4196587043213b3212cb0e80642766225961d0c084ecc24b2c3a19009d98296587432103b302f30ca864207a3826195c10c84f0684c32ba01909e0c898657430213c18930cae864027830a6195d0c840f060d433a821909e0b0a8675403213c15150cea8604278292a19d50c804f0515433aa19081e0a18a765043213c0e114eca80642781a229d950c084f032453b2a19009e0628a765432103c0c3a02a032003e3e4) h1aTRLLRR

set_option maxRecDepth 100000 in
private def h1aTRLL : E19B.Tree :=
  h1aN h1aTRLLL (h1aU 0x6af230c828b04e6d0ce48ae50c26c86304a86420014b0f2086422d442961e500c845a8452c3ca18108b504a58794320116a054b0f2864202d406a15e410c845a48542bca01908b488a8579430211690950af2864022d20aa15e50c8405a40d43ac821908b450a8759403211689150eb2860422d112a1d650c8045a21543aca19080b441658790432116620cb0f2806422cc21961e50c084598232c3ca19008b302658794321016602d0af2086422ca41a15e500c845944342bca18108b284685794320116504d0af2864202ca05a1d6410c845928343aca01908b248687594302116488d0eb2864022c909a1d650c8405920cac3b021908b1309587640321162512b0ec860422c492561d90c80458914ac3b219080b12198576043211616130aec806422c2a2615d90c08458524c2bb219008b0a298576432101614330eac086422c1c261d5900c8458344c3ab218108b0649875643201160c530eac864202c187101c003e5a3) h1aTRLLR

set_option maxRecDepth 100000 in
private def h1aTRLRLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x159d10821d8dc10d5a04cd19c51884c494248448848c04910e003e007) h1aZ)
 (h1aU 0x2841b201ba2b133a2a033942b3aa1910898854b2c11a0845cc0a9685234108b940ed2b06482116d01da614c90422d90604a20a20c106103e086) (h1aN h1aZ
 (h1aU 0x57316276456573064832762554304132109876543120d490930eca86421a920a619d44108f94624c33a88121f28c28965701423e514912cae02487ca28b105407009409406103e0c7) h1aZ))
 (h1aU 0x2118554091e1d8114ca11845d49145e18c84c2a55d90c409964154abb2189032c81a9756431026588552eac86240cb106a5d950c409961154bb2a189032c2189576413026550512aec82640caa0625d5904c09952144bab2099032a4189765413026544512eca82640ca886615d850c0994c14c2bb0a1903298198756143026528530eac28640ca50661d9450c0994914c3b28a19032921c21421820e003e245) (h1aN (h1aN h1aZ
 (h1aU 0x1c051959160d5c8e115119e18d48c884401daa550c8437b8032cc5219086de205698a43102d8a40ed31468025b0c8241448508940c08e003e087) h1aZ)
 (h1aU 0x90cea20ae6cec0a86c8a64ea8906e4462420eb34c8642175901d65a90c842eb104c3b2a19085c60198765320149688330eac640292d086a1d948c4125920d43ab118824b2218a76543102b730330eca862054650661d590c40a8c90d02910c11480e003e146) (h1aN h1aZ
 (h1aU 0xc2e8ac0306e88ec64ace8a6c40a22641a02a04212483085806803e008) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTRLRLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x46587203765705435636152861713122409568a02143d6c40b30d440827ad48248448602a10a10e003e047) h1aZ)
 (h1aU 0xe06b2850490ace4c90c490628cec6a262a012b14e640835d90269d58d048257022cc5391820d7540a97564312095a0930eac4286135212615d8850c202224c3b2a118846a4489675342109944912eca486211a512619d50c8426492422602a40c40e003e146) (h1aN h1aZ
 (h1aU 0x32b909b3b8a2bb2a11b229aba188110854b3a8118a750c49a65720314ea149882a04827009409406103e048) h1aZ))
 (h1aU 0x2b03c10a9a839240a0c39b1b2c12cb122190843b2c990823d4217658a4320173700ed0b486042e6d01da6150c841a5904c3b2a190830b017865a4032173580f2d0a84620d2a825e19508c418540bcc32a109834a6097685421306148330eca28640c08861d96810c85cce04bb4292188349a07986524310613032f0ca48260d2581e5a14904c184a0c4bb2a0990301219876521430691c0ed30a42860c23061e5950c4818050c3b4aa190830061c214224244203e2a5) (h1aN (h1aN h1aZ
 (h1aU 0x5073198624676534425524625732314100576a802314e4a80aed1440629c948180a844a08a0c10e003e047) h1aZ)
 (h1aU 0x151898d1d61e10c91a1c854094e195040c841da6150c48305823b4c2a190860b027869523140aa508f0d2a4682154a0a1e594c8502a8a243cb2992085514276a9543210c51c130eca862415831261d950c842b0614bc32992085e0a49786532140bc144f2d0a4682178191e5a148c502f031640b010851413003e1a6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRLRL : E19B.Tree :=
  h1aN h1aTRLRLL (h1aU 0x21245d441d94e11161d88dd45a4c8e11a4c908042615d850c80e2484c2bb209901c48898576431203890930aec864207120a61d950c840f1c03c2cb190821cb10785962310439610f0b2c4260872c11e1658840d0e58153c2b219081daa09658742103375212cb0e482066ea225961c8500cdd424b2c3908219ba828657942103324610caf248206648a2195e48500cc912432bc90821992227a865432103b380d2af0842066e641a55e09040cdcc434abc10a019b984695782104337304d0b2e8420664541a165c9040cc8a4342cb90a0199144685972104332284ecb30642085c341d96608c410b8643b2cc10982170c476598210342e184ceb12642085c2c19d6248c410b85433ac490982170a467589210342e1459029006103e464) h1aTRLRLR

set_option maxRecDepth 100000 in
private def h1aTRLRRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x8340762560354067765357343561211420956a810423d1c80ad52e08643a160211301520520920e003e047) h1aZ)
 (h1aU 0xce50a86a0e490c0a86a4f070e2cc2a262480caf50860433d9022595d084c25b022bb5421810ced4089657421309ca0930cea648210911261d590c842514244b2b9a09040a4498657342109a44912eac68241366122595cd08420ca2490850c04910e003e146) (h1aN h1aZ
 (h1aU 0xaec24c0e46cacea480c842a88642a621c02604215089091812803e008) h1aZ))
 (h1aU 0x158dd0660995118a60de5c95c5514d0604c802561e90c409d710543b2a1900b4e04a87654302169c04b350e08426e96016629d0084dd2a02cc3d2188133d20a8765430215aa0950eca86402b540a2559cc85014a4244ab3992082948289657231405288912cae46820a510a61d950c4814e124c3b2a190829c2298657324107344930cae64280e688a61d94d0841b0c24c3b29a0903618298675432106c28930cea86240d850a61d950c84178924c3b2a18902f122602a41240e003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0xe6c86a28ecca30e0ce68ea846a6042482130eca86241a4c12259d50c4832d424c3b29a090659449867534210e214912eca86421c4193205808428a0980c203e0a7) h1aZ)
 (h1aU 0x5043196278476765432562645785232311009587a43102c2c4152eca86403518095daa41048f06a02c4bd0a101dcd20a9765423019ca0512ace468214b20a2595c8d04266214c3b29a10846c229875632140b444530cea862417c50a25d58c49028491301510940c20e003e166) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRLRRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xe4d0c0a880c4a70e2ce4a9082ea6a22460af0d440827b9483014848a0c05440e003e027) h1aZ)
 (h1aU 0x8456042763557639128674256354712131006598743210b5e0114eca8642169806a55d90c8429e80bcb540118a57b407968a20314af64112aec8642108c0661d94804d27d20cc3ab0109a4fa2189765210348930312cea40269205062595c084d24090c848a10a1410e003e166) (h1aN h1aZ
 (h1aU 0xc4e2a88c8b0cc6e4a084e2a8062a6421a02a0310488888908a803e008) h1aZ))
 (h1aU 0x51786978654367325406427383547543220110a9576043217d92152aec80642fb222a55d90c085f64254abb21900bec828a765043217846114eca80642f08a229d950c085e112453b2a1900bc222a875604321782a150eac80642f0522a1d590c085e0a2543ab21900bc1428a67532104771a114cea46208ee322299d484c11dc624533a9081a3b8c2a8657321047716150cae46208ee2a2a195c84c11dc525432b9081a3b8a2c81481c006103e285) (h1aN (h1aN h1aZ
 (h1aU 0xac4ee0c84ab0c828eac4104e6ca2686420ed12a64821c8c09e1a548d04391414b43a91a08711429867532410e218530eca86421ce18b20580842890980a803e0a7) h1aZ)
 (h1aU 0x21c13399323abb292313a9baa32a1900880843cab2190849c82879564320193902ceb3084621271099d66108c064e20d4bab1a10849b02a975634201936034af30486212690a95e6090c064d20b4abd19208499226957a32401932430b2f4468212628a165e88d0064c50e20a20a20e006403e186) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRLRR : E19B.Tree :=
  h1aN h1aTRLRRL (h1aU 0x13281a43a032bc183a1ac138b132a38a2889184ad3c08121ac6808597a4310257c4112aec4086295842255d8090c52b042cd3408121ab580895760243155a2112aec40862ab42261d9508c4102484c3b2921882048898675324104c86130cea46820990a261d59084c115484c3ab1209822a8898756341204f4a130eac862409e9226195d084c151184c32b920982a22889756421305332112eac48260a662261d58d048148a84c3ab2189029148888c04910e003e2a5) h1aTRLRRR

set_option maxRecDepth 100000 in
private def h1aTRLR : E19B.Tree :=
  h1aN h1aTRLRL (h1aU 0x1015c4a18e4c9a15e5d950c5a1090c560dd504802569e08410cc3404abd410821986406587a432102fc4130eca286044784261d9504c088f044c3b2a188111e0459a68210432eb00b2d50420865d50261d950840c9a884c3b29208193508987652140326a0930cea4862039242619d508c4072444c33aa19080e48498765243101c8a130eca846203912261d950c84072224c3b29218814c3098765423102985130eca864205309261d59084c0a1484c3ab120981428898756214302850930aec8426050942615d8904c0a1244c2bb10a181424498657421302d46130cae482605a8a26195c850c0b51244bab210981619089756241302c31112eac4286058612255d9084c0b0a844abb120981614889576214302c288c04910e003e464) h1aTRLRR

set_option maxRecDepth 100000 in
private def h1aTRL : E19B.Tree :=
  h1aN h1aTRLL (h1aU 0x341a9249c1023b2bac2130229b90c9b2a314c3888534ac2190809d40a69854321013a4112eca864201741225d950c4802e8144bb2a188105d01a9658432101398152d0a86420272821e5950c8402e4243cb2a189005c8287965431020b903530ec20864251821da54c9040262243b4a990a004c428769532104098830ecb264820130921d964c8500261143b2c9908204c21769584321013680ed30a8642026c82a5d950c8402d8254bb2a189005b02a9765431020b602f2cb08642026b01e5a150c8404d5053cb2a190805a84a7965431200b5054f2ca8620416a05661d8410c8493053b4a9920804a44a769532140094854ed2a64208129069d964c9040251253b2c990a004a22a765932104094430b4ec0286424581aa2548d04024a23544a918a0049426a8952310409282d50b24682012491aa1648c50024913542c91882049218a57601432121c0d152a4682012311a2a548c50024613454a91882048c168a592341009148d14b24628012289a29648c4102450bb2d49920808864765a932140110c4ecb5264208221870818803e663) h1aTRLR

set_option maxRecDepth 100000 in
private def h1aTRRLLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x5083644076352837646584363542121170a698541203cae00b12d4826419348242442490884c80e003e047) h1aZ)
 (h1aU 0x45076307836514238764871865675421213065987214308ae0114aec4286111806a15d8490c22280cc3b2a190844c81879a643012876810f2d4862050ec82615d8850c20180d43b292180c1241a8756240318244314eca846030450629d59080c60890c44844a40c40e003e166) (h1aN h1aZ
 (h1aU 0x73152657546236247502876154340312108967521340df84330cea20685c25055e2980d087a0704c3b2810a1ec8c19876521034e614330cea48207b818720580610a411212203e0c7) h1aZ))
 (h1aU 0xe8ac702ca470e900a864c8b0e4c308ce422610d4ea86420bfc01d66990c08577203acb5219082de208a7564310254c0514eac86240a98055a5e90c8415a90542b39890227d02a8567312404fa0330eca48620a310a61d9490c054620c4bb291a08244228976523401488430d2f468420acc826159c4c8113d814c2b38992027b01a8765423105148550eca84602a2906a5d94c9041211154bb299200a42218a765432106230514eca86402c460629d590c4810891453ab2188121121920a20a20e003e2e5) (h1aN (h1aN h1aZ
 (h1aU 0xac8686ecc86a70a2e4ec690e8a2024420130cea08265bd106a1d9500c4b7940c53b2a19086a921a895623014ca142f0b2c642099418710504920c09241c003e0a7) h1aZ)
 (h1aU 0x1d8150c09611854ca1d1d61cda4985c84c5021e9950c482d7803acb51209854e209a56741230a5c02af2d48426153482a559c508c29680cc3ab2188144c21876a943012b66810f2d48624166c8261d9484d026980cc3b29018a52241a8756203149144312eca046294850629d5808c524490c82888a40c40e003e1a6) (h1aN h1aZ
 (h1aU 0xca244ace82d08eaea8648eca06862241a02a04214604a06106403e008) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTRRLLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x42678364735626743506743543250121106798542310d0444ed12a48621a04899661d0c08750704c3b2a0990670c27968524310c91452f0ca846219218b20580842c114814803e0c7) h1aZ)
 (h1aU 0x76503248350248604568127173656211234065a8902341abd010b34e86025559022959c090c65b082cd3c0190a54d808a56713420a8a2112cae6248107242255d8c85026e284c3b2a1188462909876542310994a130eca864214a8c261d9508c429cc8422602510940e003e166) (h1aN h1aZ
 (h1aU 0x8ae2aec2ec6a06ec8ca8648a04684221902c04216048a0980c403e008) h1aZ))
 (h1aU 0x102a4ec0ca8ce826aec6a84b30842852266042130eca86042bb09261d950c80576114c3b2a19082ec2198765432107544930eca86240ea88a61d950c409d510ac35380a193c16089675234107128912cea46280e250a259d48c411c4a0c4bb2992083812489765321407024512eca64208e04855a29c410c9e070434ba99208388c48697532140711850d2ea64208e23061e5948d041c05243cb2918a0380a287965231047014330eca86420b619261d950c4816c314c3b2a18812d861c816018828803e2e5) (h1aN (h1aN h1aZ
 (h1aU 0x1d90189d5d814d1960cdc56144d0c85048302502921121808e003e007) h1aZ)
 (h1aU 0x39aa3aa1a139b29ba932b2409432189008804b3ac189205ac229675831204b58434ed0a264816a90a9da144c812d520d43ab0a19060182a875614302c030314cae642814448a2995cc84128890cb53a918a0510c296a7523104a218330eca862412618a61d950c40a4c30e04a81241842a003e186) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRRLL : E19B.Tree :=
  h1aN h1aTRRLLL (h1aU 0x39a293421a933c3042192c0abc8ac33ba1b08904ad339081a1be80956a72103437c8134eca486024784269d9508c048f044d3b2a190091e0459a672103437b00b2d4e420686f502a5d9490c048e8854bb2a118091d08a97654320123a0930eac842603d24261d58904c07a444c3ab10a180f48498576421301e8a130aec482603d122615d8850c07a2244abb0a1900e29089576413201c51112aec8624038a1225d5850c80712844bab209900e24889756431201c48912eca28640528c225d9504c80a51444bb2a189014a2498576143201c32130aec8264038622615d90c48070c24c3ab0a1900e15098756413201c29130eac862403851261d9450c80a4984c3b2a099014928987654312029249089808e003e444) h1aTRRLLR

set_option maxRecDepth 100000 in
private def h1aTRRLRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xa86e86cc8a2e664cea8ae82ec6a420042130eca864219b806615d84c90328a0cc2b389a10651219587631240ca1832b0ce6284194286884888c0e012222203e0a7) h1aZ)
 (h1aU 0x1c095198150c115a05c951d58a1185cc484c215da90c84263104c3b2a19084be0198675431029688330cae642090d086a1d94d004a5940d42b39180a4322189765420139530352cea482072a50629d950c40a3890d04920c09240e003e126) (h1aN h1aZ
 (h1aU 0x68cea8c8c6aca864e6cae8a64020422140a60428640a112818103e008) h1aZ))
 (h1aU 0x8ecaca8f04ec08a60650a84272f0b2d0264221314ec86204df182619d50c4098620cc32ba188130c217865a304216c580f0d4a60842d8a825e1940d049a940bd432980a131a60a8675031425048350cae06284a08861d9680d085b0e043b5281a10b61a079865304126a3034f0ca06284c6582299d4c050940a0c532b980a128121a957643012651c10f2ca42068963061e558840d12c50cc2bb1081a23861c214224230203e265) (h1aN (h1aN h1aZ
 (h1aU 0x65275607814271426465723545630131206987514320d16214cb0e46803ca981e61948d0432d2844b3a99208712307986513420df32130eca68421c81c340540842490610a803e0c7) h1aZ)
 (h1aU 0x8cac0a80b0c6886cae5126e2ea2d2624421530ca680256f181e619404d0add3043b2d219085f1c0876a543210be3412f0ca628417058261d944c902e070601a212218228203e0c6) (h1aN h1aZ
 (h1aU 0x641231677562736543754035421210c8148240b80448508640b003e009) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTRRLRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x47358607256605346737156815212132408596a03214d9c40b12d406249b348248448602a10c10e003e047) h1aZ)
 (h1aU 0x191d50161c8dd8150d461915ce4d85c8c4481961e90c086cf104c3b2a1908596049865732410b184930eca486212ca12619d508c4259224c3b2a19084322489765243109c30912cea846213851225d950c8421492502921121808e003e126) (h1aN h1aZ
 (h1aU 0xc28e4ce8a082c8ec6eac4a86a426421902c03085204885206103e008) h1aZ))
 (h1aU 0x33aa41a491bbb11a29a3290c1a922943b008804c3ab2190839604987564312072c0530eac86204e58059e254c90417e2233c4a990a02fc4267895321045f88350eb246820be892a1d648c5017d11543ac918822fa217a9563421072308f52ac68240e4609ea558d0409c8c0c534a91a082f9448a695231405f28514d2a46208be505da964c90417c523b52c990a02f8a276a59321045f142f30ca86420f8191e61950c481f0313cc32a18813e061a41241842c003e2a5) (h1aN (h1aN h1aZ
 (h1aU 0xd0a864eca8a8e26cea0e508ca862064420f30ca42861bb08661d94850c39910bcc32982096c1417896503142d818330eca86421b418720580610a40910a403e0a7) h1aZ)
 (h1aU 0xc4e0683226f052a0cea90ad0288506a86420ecb30864217ae01da5610c482f5a03b4c2a18815eb207965841320bd580f2d0a826057aa81e6195040caf5304bb2c0a1905e9c09768514302bd3412f0ca280657a58261d94410caf470610a112122142103e146) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRRLR : E19B.Tree :=
  h1aN h1aTRRLRL (h1aU 0x2c1a33201baa8389c231a438c391ab2109108542b498a10244c0a859631420489410b2ec068248f20655e1810c851a20cabb402190a3421758691342048680eb12c2684090c82a55d8c10491d80d3ac320190a3241a756840321464430ecb4862048a7021da950c40914d03d4329081a22181985a6034123f28330ad4068247e485d6298c1048fc60bac35182091f8a1c054414406403e225) h1aTRRLRR

set_option maxRecDepth 100000 in
private def h1aTRRL : E19B.Tree :=
  h1aN h1aTRRLL (h1aU 0x3865470157638454238764876217623594312100a9576430212690952aec864024d20aa55d90c8409a40d4bab2181093444a9756432012688552eac864204d106a5d950c0849a1254bb2a190093422a97654321026843314ec864204ae0261e990c84095a04c3b52190812b20a9765324102460952eca6428048c0aa5d94c84109180c52bb1082191a848a576214032350514aec4286046a0629d588410c8d22453ab10a0191a428a756214302348314eca420864689229d948500c8d11453b290a1811a21a8576120432330950aec248064660aa15d8490c08cc0d43ab0902191944a8756124032328550eac2486046506a1d944810c8c92543b28920191922a87651243023243842840e003e424) h1aTRRLR

set_option maxRecDepth 100000 in
private def h1aTRRRLL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0x10959d4d11405ce15c5a0d1d94d8c4848281490890c05120e003e007) h1aZ)
 (h1aU 0x1411815891e0d95101c98ca1cd9521cc84442a59610c84246603b4c2a19084832059a76142038c4c12af4c820471868261d950c40a3870604a050854814803e0a6) (h1aN h1aZ
 (h1aU 0x6845375637144376257465684532103210a976543201e884552eca86421d1086295d890c07a141452bb1218874281a875642301e828550eac84621d0507205806403105407003e0c7) h1aZ))
 (h1aU 0x1833a40aaa04133b02a3c1922939c24b2909883ad34a188133e80756a94310267c810aed486420d188261d950c48197024c3b2a190832e0289756014235590912eac02486ab20a255d80508d562244abb00921aac4289657014236384912cae02486c708aa5d584108d554254bab08121aaa82a9576104235548952aec20486aa90aa595c4108d8d1254b2b88121b1a228a756214036930914eac42086d260a295d88500da4a2452bb10821b4942a20c20908e003e2a5) (h1aN (h1aN h1aZ
 (h1aU 0x76451245637655634710724635403122109876521430d184330eca42861c2c059661c850c380704c3b290a186b0c19876534201d714312cea86043ae18740540490888c812403e0c7) h1aZ)
 (h1aU 0x3a3428ba32833a9a2341384298b2a199090833c4a8990257c226789513240af8432ed0a642816690a5da14c8412cd20c4bb2989205d1828976531204ba30330eca482617248a61d949040ee490c34ba989204c0c28697531204981832f0ca846215618a5e19508c06ac30e80a80c41140a403e186) (h1aN h1aZ
 (h1aU 0xca864e8cc68286ca10ae64a820a46421902c0302508884940b003e008) h1aZ)))

set_option maxRecDepth 100000 in
private def h1aTRRRLR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xe8300ac68ec0a6886c84ae4ed064a624210aed446029b1882814848a0c05440e003e027) h1aZ)
 (h1aU 0x1cd905515d9908d5c1d4d159c8e0984804c41a61d4c48123e1134c3a9892047c219768524130a94852ed0a4820752905625d84090ec0d03c4b290a184e98278965214039d30330cea628415c48a619d4c500ab890cbc32a11884c0a29786542301981432cf0a628414c18a59e14c500a9830e80a80c41140c403e1a6) (h1aN h1aZ
 (h1aU 0x62cea0c2eea8eac4cea8a8684646221a02a0242450610980c103e008) h1aZ))
 (h1aU 0x1591e4a0c0d1e05a1d50c95d920d458c9448401daa550c841f3804ac351a010bde208a7654310245c0514eca862408b80566298c1085eea0543ab2098122d02a87564132045a0312aec268409110a255d84d0092220cc2b38a19024422985671430248842f350c06842f6e02615d850c0915814c2bb0a19022b01a9756314204850552eac6280490a06a195d04c8121115432ba0981242219a765341204830534eca6820490606299d50c48120a14533aa188124141920920920e003e2c5) (h1aN (h1aN h1aZ
 (h1aU 0x2131a183c10b3a8b13123aba2a1a80989054b3a8a11872b208796534210d06094d2ea82461caa8225d950c843414243b4a909a0662247968512430df248ed30a42861be293205808425406406203e0e7) h1aZ)
 (h1aU 0x1d4d9091d9591e1d8e14842148d114c40c841da6150c40b06113b4c2a189060c219876512340c250530eca2460984a06259d484d0308a144b3a90982611417698543210c61c130eca426815c30a61d9484c12b860c4bb2a19085c8a28976543201b914330cea684217218a619d4d0806e430e40b00c111413003e1a6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRRRL : E19B.Tree :=
  h1aN h1aTRRRLL (h1aU 0xc8f242a6eac86430702a84430e6cea8ca8640020b2d4e642087544165a9c8c410ea842cb53909821d504596a7210343aa04ad34e64208752415a69c8c410ea442b4d3909821d484569a7210343a904aed1484206670c15da289040cce142bb4510a0199c245768a210433384512d4e6420874c4225a9c8c410e98444b53909821d304896a7210343a6050d34e6420874a421a69c8c410e944434d3909821d284869a7210343a5052ed1484206668c25da289040ccd144bb4510a0199a249768a2104333444d2b508420666541a56a09040ccca434ad410a0199944695a82104333284cb3508420666341966a09040ccc6432cd410a01998c4659a82104333185900d006103e404) h1aTRRRLR

set_option maxRecDepth 100000 in
private def h1aTRRRRL : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xc0aee8d04aa086c6e90eca66a2e648224130ed442087a6c8301501848a40a40e003e027) h1aZ)
 (h1aU 0xce90b2c6e028cac06a86ae8530e84642420d530a8642149881ea5950c40a8d304bb2c219084f9c0a7685432109b3412f0ca062492c58261d94c085258705029091058429003e0c6) (h1aN h1aZ
 (h1aU 0x4e8d0ca8e8a6c68a0eaca86460242241902c0421610a40a10c403e008) h1aZ))
 (h1aU 0xa8e705086b00ac86682ca4e4b2ec870ec02420cf12a24086dd0919e2544900dba1133c4a89218374219768532410754892ed0a64280ea90a5da14c8411d520ac4bb00a193c1a098765342107030930eca68240e060a61d94d0409c0c0cc33a91a083b12498675231407624530cea46208ec485da694d0841dc704c3b2a19082b0c498765431205618530eca86204ac30661d950c84198524c3b2a1890330a298765431026614330cea86420da192619d50c481b4314c33aa188136861d015018822803e2e5) (h1aN (h1aN h1aZ
 (h1aU 0xc4a2e84eac8c6aa8ec60eca5062602842130eca42861a508661d94c90436540c4b3a990a06c9418796543120d7142f0d2a86421ae18720580610888920d003e0a7) h1aZ)
 (h1aU 0xce82aec25086804cf02e62ca8aca8606442134cea4286186c81e2594904c23d883c4b2a109847b088976542130b64a112eca482616c922259d490c42a91844b3aa1188552287a85621034c434130eca482614064261d95084c280c44c3b292188579309876542310af25112eca64821822c225d948d0430454680a810846106403e1c6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRRRRR : E19B.Tree :=
 (h1aN (h1aN (h1aN h1aZ
 (h1aU 0xc248eaea68ac8e80aec2ec64a860624420d0f2a4268197086619d4900c77110bcb42980a16c9416978501342d618330eca86205b428720580610a409206203e0a7) h1aZ)
 (h1aU 0x8023619574546765436851274543272311006587a43021b6c4152eca864035b8095ea180850eaac02bc53100a1d5540a97654320185a0512ace468211920a2595cc904232214c3b2a1908444229865743120b444530eca486214260a619d508c4284a1301520920920e003e166) (h1aN h1aZ
 (h1aU 0xc88c6e68ac86cacae2502ea40246420188281484882c21481c003e008) h1aZ))
 (h1aU 0x7045831586434675827560476538762123105987643210804c12b0ec8640300582615d90c0860070450850c114118103e066) (h1aN (h1aN h1aZ
 (h1aU 0x40651298370656545747464758231221309587a12340e6c40b30f468241cd48180a90490610a10e003e047) h1aZ)
 (h1aU 0x15d911a099520c590c9d41d14e0945cc840422995cc90431c924532b990a0639228a65732104c72434d0ea68421903822995d0c08710624532ba1900e20c28a65743210c418334aec2408760292695d84900ec0514d2bb09218580a18a75621043b00c914eac428076018a29d58850c2c030e20a81241c024803e1a6) h1aZ))

set_option maxRecDepth 100000 in
private def h1aTRRRR : E19B.Tree :=
  h1aN h1aTRRRRL (h1aU 0x385764406825776054325816425778142211306587a431025bc4112eca86240b581225d950c8416b012b43d218812dd2098765431205aa0930eca86420b540a6195cc904166124c32b990a02cc2289576341204c50912aec6842098a0a25d590c481312244bab219082624289765431204044912eca864208088a615d8d048130c24c2bb1a1082618298756431204c28930eac864209850a61d950c48100924c3b2a190820122921121808e003e285) h1aTRRRRR

set_option maxRecDepth 100000 in
private def h1aTRRR : E19B.Tree :=
  h1aN h1aTRRRL (h1aU 0xc0ea86a6e3528510486f2c282acac68ca7044200ed30a8642067c01961e90c840cb10453b2a1810966048a765432012cc0514eca86420598055a1e90c840ca90543b2a181096504a8765432012ca0550eca86420594066195cc9040c6124c32b990a018c229865732104318430f4d2208645ee021daa4050c8bda03b4c52190812b2098765430211e60930eca864023cc0a61d950c8407980cc3b29a10815a8498765341202b50530eca6820456a06619d50c840ad224c33aa189015a4298675431022b48330eca864203e89261d950c4807d114c3b2a18810fa2189765342102b30912eca682405660a25d94d0408acc0c4b3aa19081594489675431202b28512cea862045650625d950c8407c9244bb2a18900f92289765431021f243242240e003e484) h1aTRRRR

set_option maxRecDepth 100000 in
private def h1aTRR : E19B.Tree :=
  h1aN h1aTRRL (h1aU 0x3145096287481276537256492673158698754320107a9564321017c80f52ca864202f8815da6050c804b082bb4c2099009608576984312012c08aed30864202580a9e5590c8405ea053cb2a19080bd20756981432012a20ead308264025421d5a610c4804a823ab4c2190809502a9756432101798152eca864202f281d966050c804a483b2cc2099009488765984312012908ecb308642025209d96a10840c2a283b2d41208185448765a8214030a888ecb504208615109d96290840c2a183b2c512081854287658a214030a848ecb1442086150895da2450c8031282bb44a09900624857689431200c488aed1286420189095da6050c8031182bb4c209900622857698431200c448aed308642018889d5a2450c8030a83ab44a09900614875689431200c288ead128642018509d5a6050c8030983ab4c209900612875698431200c248ead308642018489d962450c8030683b2c4a0990060c876589431200c188ecb128642018309d966050c8030583b2cc20990060a876598431200c148ecb308642018289c006103e643) h1aTRRR

set_option maxRecDepth 100000 in
private def h1aTR : E19B.Tree :=
  h1aN h1aTRL (h1aU 0x8c6434b30e0a6d122e530ea86424ce28e2c8a84a7000ed52a8642011c01d6a590c8401f403acd32190803e407596a4321007c40b530e086420d8416a61d00c841b042d4c3a1810836045a9874320106c04b530e864200d8055ea590c8401ec02bcd32190803d405796a4321007a414b30e086420d4429661d00c841a8452cc3a181083504a59874320106a054b30e864200d406a561c10c84164854ac3a019082c88a9587430210590952b0e864020b20aa561d0c8401640d4c2b8219082c50a98574032105891530ae860420b112a615d0c804162154c2ba190802c41a98750432105861530ea806420b0a2a61d50c084161254c3aa190082c22a987543210058430f52c864200ee021e6990c8401da043cb52190803b20659870432106620cb30e806420cc219661d0c084198232cc3a190083302659874321006602d2b0e086420aa41a561d00c84154434ac3a181082a84695874320105504d2b0e864200aa05a615c10c84152834c2ba019082a48698574302105488d30ae864020a909a615d0c8401520b4c3a8219082a30698754032105450d30ea860420a891a61d50c804151134c3aa190802a219658704321053212cb0e806420a6225961d0c08414c24b2c3a1900829829658743210053032d0ae086420a5425a15d00c8414a44b42ba1810829449685743201052852d0ae864200a5065a1d410c8414984b43aa0190829289687543021052492d0ea864020a48a5a1d50c84014908e003e8c2) h1aTRR

set_option maxRecDepth 100000 in
private def h1aT : E19B.Tree :=
  h1aN h1aTL (h1aU 0x7032c4ae8ae9052c2604f428d0ac8632412f06ca86420cb5308642005c01a96610c8400b40354ac21908016406a9854321002c40b530e08642038416a61d00c8407042d4c3a181080e045a9874320101c04b530e8642003806996610c8400ac0534ac2190801540a69854321002a414b30e08642034429661d00c84068452cc3a181080d04a59874320101a054b30e8642003406a59610c8400a6054b42a1908014a0a9587043210192152b0e8064203222a561d0c084064254ac3a190080c82a95874321001903530ca8642005182a615c10c84062854c2ba019080c48a98574302101889530ae864020310aa615d0c8400620d4c3a8219080c30a98754032101851530ea8604203092a61d50c804061154c3aa190800c21765984321002700ed2b08642004d01da6150c840099032cc38219080b10659874032101610cb30e8604202c119661d0c804058132cc3a190800b01796584321002580f2d0a8642004a81a561c10c84054834ac3a019080a88695874302101508d2b0e8640202a09a561d0c8400540bcc32a1908012606985704321014a0d30ae8064202921a615d0c084052234c2ba190080a42698574321001482d30ea08642028c1a61d500c84051434c3aa181080a24698754320101444d30ea86420028865d9610c84008e04bb42a1908011a09658704321013212cb0e80642026225961d0c08404c24b2c3a1900809829658743210013032f0ca86420045825a15c10c8404a84b42ba0190809489685743021012892d0ae864020250a5a15d0c84004a0cb43a82190809309687540321012512d0ea86042024925a1d50c80404914b43aa1908009219876543210021c130cae08642023426195d00c8404644c32ba1810808c498657432010118530cae8642002306619d410c8404584c33aa0190808a898675430210114930cea864020228a619d50c8400450cc3b282190808709876540321010d130eca860420219261d950c80404314c3b2a19080086103ebe1) h1aTR

set_option maxRecDepth 100000 in
private def h1astart : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h1aT : h1aT.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
  have hh1aTLLLLL : h1aTLLLLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLLLR : h1aTLLLLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLLL : h1aTLLLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLLLL
    exact E19B.Tree.all_node_of hh1aTLLLLL (by decide +kernel) hh1aTLLLLR
  have hh1aTLLLRL : h1aTLLLRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLLRR : h1aTLLLRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLLR : h1aTLLLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLLLR
    exact E19B.Tree.all_node_of hh1aTLLLRL (by decide +kernel) hh1aTLLLRR
  have hh1aTLLL : h1aTLLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLLL
    exact E19B.Tree.all_node_of hh1aTLLLL (by decide +kernel) hh1aTLLLR
  have hh1aTLLRLL : h1aTLLRLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLRLR : h1aTLLRLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLRL : h1aTLLRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLLRL
    exact E19B.Tree.all_node_of hh1aTLLRLL (by decide +kernel) hh1aTLLRLR
  have hh1aTLLRRL : h1aTLLRRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLRRR : h1aTLLRRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLLRR : h1aTLLRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLLRR
    exact E19B.Tree.all_node_of hh1aTLLRRL (by decide +kernel) hh1aTLLRRR
  have hh1aTLLR : h1aTLLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLLR
    exact E19B.Tree.all_node_of hh1aTLLRL (by decide +kernel) hh1aTLLRR
  have hh1aTLL : h1aTLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLL
    exact E19B.Tree.all_node_of hh1aTLLL (by decide +kernel) hh1aTLLR
  have hh1aTLRLLL : h1aTLRLLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRLLR : h1aTLRLLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRLL : h1aTLRLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLRLL
    exact E19B.Tree.all_node_of hh1aTLRLLL (by decide +kernel) hh1aTLRLLR
  have hh1aTLRLRL : h1aTLRLRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRLRR : h1aTLRLRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRLR : h1aTLRLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLRLR
    exact E19B.Tree.all_node_of hh1aTLRLRL (by decide +kernel) hh1aTLRLRR
  have hh1aTLRL : h1aTLRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLRL
    exact E19B.Tree.all_node_of hh1aTLRLL (by decide +kernel) hh1aTLRLR
  have hh1aTLRRLL : h1aTLRRLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRRLR : h1aTLRRLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRRL : h1aTLRRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLRRL
    exact E19B.Tree.all_node_of hh1aTLRRLL (by decide +kernel) hh1aTLRRLR
  have hh1aTLRRRL : h1aTLRRRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRRRR : h1aTLRRRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTLRRR : h1aTLRRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLRRR
    exact E19B.Tree.all_node_of hh1aTLRRRL (by decide +kernel) hh1aTLRRRR
  have hh1aTLRR : h1aTLRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLRR
    exact E19B.Tree.all_node_of hh1aTLRRL (by decide +kernel) hh1aTLRRR
  have hh1aTLR : h1aTLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTLR
    exact E19B.Tree.all_node_of hh1aTLRL (by decide +kernel) hh1aTLRR
  have hh1aTL : h1aTL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTL
    exact E19B.Tree.all_node_of hh1aTLL (by decide +kernel) hh1aTLR
  have hh1aTRLLLL : h1aTRLLLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLLLR : h1aTRLLLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLLL : h1aTRLLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRLLL
    exact E19B.Tree.all_node_of hh1aTRLLLL (by decide +kernel) hh1aTRLLLR
  have hh1aTRLLRL : h1aTRLLRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLLRR : h1aTRLLRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLLR : h1aTRLLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRLLR
    exact E19B.Tree.all_node_of hh1aTRLLRL (by decide +kernel) hh1aTRLLRR
  have hh1aTRLL : h1aTRLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRLL
    exact E19B.Tree.all_node_of hh1aTRLLL (by decide +kernel) hh1aTRLLR
  have hh1aTRLRLL : h1aTRLRLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLRLR : h1aTRLRLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLRL : h1aTRLRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRLRL
    exact E19B.Tree.all_node_of hh1aTRLRLL (by decide +kernel) hh1aTRLRLR
  have hh1aTRLRRL : h1aTRLRRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLRRR : h1aTRLRRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRLRR : h1aTRLRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRLRR
    exact E19B.Tree.all_node_of hh1aTRLRRL (by decide +kernel) hh1aTRLRRR
  have hh1aTRLR : h1aTRLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRLR
    exact E19B.Tree.all_node_of hh1aTRLRL (by decide +kernel) hh1aTRLRR
  have hh1aTRL : h1aTRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRL
    exact E19B.Tree.all_node_of hh1aTRLL (by decide +kernel) hh1aTRLR
  have hh1aTRRLLL : h1aTRRLLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRLLR : h1aTRRLLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRLL : h1aTRRLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRRLL
    exact E19B.Tree.all_node_of hh1aTRRLLL (by decide +kernel) hh1aTRRLLR
  have hh1aTRRLRL : h1aTRRLRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRLRR : h1aTRRLRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRLR : h1aTRRLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRRLR
    exact E19B.Tree.all_node_of hh1aTRRLRL (by decide +kernel) hh1aTRRLRR
  have hh1aTRRL : h1aTRRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRRL
    exact E19B.Tree.all_node_of hh1aTRRLL (by decide +kernel) hh1aTRRLR
  have hh1aTRRRLL : h1aTRRRLL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRRLR : h1aTRRRLR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRRL : h1aTRRRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRRRL
    exact E19B.Tree.all_node_of hh1aTRRRLL (by decide +kernel) hh1aTRRRLR
  have hh1aTRRRRL : h1aTRRRRL.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRRRR : h1aTRRRRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by decide +kernel
  have hh1aTRRRR : h1aTRRRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRRRR
    exact E19B.Tree.all_node_of hh1aTRRRRL (by decide +kernel) hh1aTRRRRR
  have hh1aTRRR : h1aTRRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRRR
    exact E19B.Tree.all_node_of hh1aTRRRL (by decide +kernel) hh1aTRRRR
  have hh1aTRR : h1aTRR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTRR
    exact E19B.Tree.all_node_of hh1aTRRL (by decide +kernel) hh1aTRRR
  have hh1aTR : h1aTR.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aTR
    exact E19B.Tree.all_node_of hh1aTRL (by decide +kernel) hh1aTRR
  have hh1aT : h1aT.all (E19C.rowD 11 5 3 1 4096 h1aT) = true := by
    unfold h1aT
    exact E19B.Tree.all_node_of hh1aTL (by decide +kernel) hh1aTR
  exact hh1aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h1astart : E19B.startQ 11 5 h1aT h1astart = true := by
  decide +kernel

private abbrev h1bN := E19B.Tree.node

private abbrev h1bZ := E19B.Tree.leaf

private abbrev h1bU := E19B.unpack 11 11

set_option maxRecDepth 100000 in
private def h1bTLLLLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x650675546043437423513121209768543210aec681e2594c8502af9827986542103a9a60661d950c842aa9219786543012a9c28615e58c9042b98649768541032ad018700d0491110a18310508888a40d003e0eb) h1bZ)
 (h1bU 0x20ac2c8a068ca90ec86a44624210ceb286204fa210c4bb2a09183ea60550eca84260e7d113d342a0901bae2830f4ca8246106451604a11242212814a06109806803e0aa) (h1bN h1bZ
 (h1bU 0x563563656423135121240c0940a40c48860c0548242450610a80e003e00d) h1bZ))
 (h1bU 0x65364507502565437764241123310a87564321057f811a5e150804d5f4419a7654312057ac09a9d61084c1131226a75842103578486a5d950084d5d8e087a65430215743225a96108c415c8a48a975431205701899e2550804ce6861a1120a182814a08a0c814403e149) (h1bN (h1bN h1bZ
 (h1bU 0x1753665406571451342423210a786534201bba5821da550c842c51427869543102ac4506255d90c482949228976534102b1a4865a15cc9042f00a49785643210ae628a5d618d0482970628759634201b0a18701504903142143084888c0c80c803e12b) h1bZ)
 (h1bU 0xcac0a60c4ea6e8e84482686422130eca864213bb00d3c32a18904eb2c114cea84621360a244b3aa109842628352cae824612ec90cc3ab209904eb1c10d2ea842612ec60c3d2b1a0904d81514d2ae8246109850d33c2990a04c50c52acf084620e9c30d02909122183085049411219003e16a) h1bZ))
 (h1bU 0x4ec88c6ec0a40a6c70ea4906a622482130eca842604be213c4b2a18900bd88330eac842604be113c4ab218900bd8434f0ca846204bd2254c32a19080bd4834f0ac846204bd1254c2b219080bd442f52ca846204bca24d3b2a19080bd282f52ac846204bc924d3ab219080bd243134ca842604bc6143d32a18900bd183134ac842604bc5143d2b218900bd14382288484604a40c407003e208) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x180955519158d8c8d04c4908402a1d950c04acbd04a867543102acf40a615d90c842b31249857643120b3848a48441850c0542242460620a80e003e08b) h1bZ)
 (h1bU 0x302a292bb1b2a32a1b18921188804c3b2a0109c8ba0950eac8042722a814c33aa190844528930cea86240f84a14c32ba189047f25130cae86421078924818910c180a844a0888c80e003e0ca) h1bZ)
 (h1bU 0x159cc0dd84915c58d595d108490c4019ea550c841b67008a765432106c7806a19d50c481b1d016798a024316d4c82259d5080c523304987654230148cc0a25d9504c8120b0198765432105ac892619d50c4815a222986754321056288625d950c8415a12489675431205ac48a25d950c48158921905112182884a0640a40e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xc8caa64c6caa8626284420130eca864217f28254b2ba1180dfa24980a40c48860c0542250450640a10e003e04c) h1bZ)
 (h1bU 0x10aa218b29b131ab219aa001090854abb1920851928912d4a846213cca144b52a1180cf32834b2ce6842146454434ad219084f31450d2b4864033cc50e10a1121230380490890980d003e0ca) h1bZ)))
 (h1bU 0xa8cf0c8a0ec4860e8ce8aac42644622152b0c8062442a5042cb3a09901079090ceb28246041a113acb42180910a68152aec8624041d8453b4aa109810648530d4a826403fca24c352a08118cd2832ead4860243ec9453ab4a10099092430af4c806243ec6242bcb20109909182ed0b4862403fc543b42d200918cd14380688448520890c107003e1c8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18c141519d1d98544950d0848c261d5908c42c3a248a67543120b2e50700c828a10a181290490610980e003e04b) h1bZ)
 (h1bU 0x32a80b1bb0328aa3aa209911a1083b452a098146064114eca8624102d8152c33a189039e4452aed086204e1910bd42b2091838f244af4d08240701850e04a1120a182884a0640a086403e0ca) h1bZ)
 (h1bU 0x15005c158dd15988dc99084d14c842619d50c80598424986754302166ac12a1d950c8059a284a876543120664a0a259d50c841951448967543012656506619d50c0498f92889576432104f8492255d90c04984121c0340a444504908c0c80e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x32b32983222a8a192109188543ab1a0905ed5030d2ae680437c050b42cba1810df10c380a80c888a109182248460640940c203e06c) h1bZ)
 (h1bU 0xe8accae6a426ae4c2428626480130eca8642143300cc3ab211884eb44930eca8642122910c4b3aa11884e428912cea842070dca0c4bab211884c124930eca862052e490d0890910a18302510940c80e003e0ea) h1bZ))
 (h1bU 0x24063064737655726843534121120a78564201345aa06a195d0c8051622487a5642301456581e56190c0851414289576421033dc505e59610c480e7122976854302144c309e5a150c049138c17659843210454191e1659080c514862c0544224421610940c20b003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1c0c19455d8d59148d1048c842559e10c842be421a658743210af8906a5d588d042e61849876534210b16606a19d50c482ac1419685743120ab028704502921111882824484a06407003e0cb) h1bZ)
 (h1bU 0xc4040a88ace46eae6ca62862c42130eca842612f68153b2c21081cbe44330eca8624111ca14c3b2a18814bb28330eca804632e0704b43aa1180cb21892f4ac864212d4544bc32a18904ad0c52f0ca86204f0c30e0490312218308504940c812403e12a) h1bZ)
 (h1bU 0x329b021231029ab228a1298990844bb2a1188395a08b0ed286420e721153cb2a19083955114f0d284620e71113d2cb21900b9c2830b52c84602e7060e01921121882443044a05207003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x230283aa28b9aa13b09919084bc2b1a090603502f2cb046281818913b4c291a086041890cf2a680257bc60cbac3218816020c382280c828a109182242460640a40a803e0ac) h1bZ)
 (h1bU 0x1cd9481440598d505948d090c4225d590840e9a98176a9541203a3430708508909085822824905405806203e04b) h1bZ))))
 (h1bU 0x1815015d0c119cd5518a219e0dc84c88441a2a550c8404a620976854312010380a5da150c40840e0197865432100a708a5e1950c80429c2196785432101269125da150c8402da4297685432010b69065e1590c8403a22498765432100ac88a61d950c8042b221957684321012470299e55004c8489a0689754321009c609a25d50c804271817a695431200ba509e9a550c4082e941597863421011c4a22995d0c480229228a6574310208a4859e61508c40420c467985432100b23099e6150c8042c8c157986423101202919e9610c4802a8a267a58431020aa28682490890c414407003e347) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x6536054363746741232411250a876543201b23812a1d950c806c85029857643120b1e48a48441850c0541248460610a80e003e06b) h1bZ)
 (h1bU 0x282a3383141bb2ab9192089218854bb2a118844260514cea86205098a0d4bab209904401c10f4ca842070b060d3cab219083d61454f2ac84206eb050cb2bc1a10841c0d12acf086402e7c30e01a11242212884a0890c213003e10a) h1bZ)
 (h1bU 0x1d95814411d588d951c58c5108c841e29950c84172c8179685423104b91066a1590c84172b01a6958423104b8885a9e550c841539426a975432014025061e9650c841538a289a5743201402285a269cc904180864a65974321060818a55a9d08c054f061c05412182844a0640940c803e169) (h1bN (h1bN h1bZ
 (h1bU 0x602c06a8c8ca842864a462181280c88860a0928221320508940c403e00c) h1bZ)
 (h1bU 0x2b82081b311baa2b110a1a992084c32ba18814fb84350cea860253f180d4abb1a010cfa48552aec682053e520cd3ab21900cfa30934eac860253e4c0e04a0524224288460540940e003e0ca) h1bZ))
 (h1bU 0x328bba9b1a11b3a12813b0aa201892883b4c2a18901ae608ed30a864206b98132c4ba19081af1c112cea24860614684c3b290a1818519130eca86240604624c3b2a190818118512eca486206885244bb2920981a214530cea84620688324c33aa10981a20c5902c04215028a0a093003e168) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x23605417275714351616422309867542310b68512a195cd0842b9128a865742310b52492814848910c180a884a0888c80e003e06b) h1bZ)
 (h1bU 0xc06a0a8cea4ce466c828446282a130eca86421276814c3ab2190849c44912cea86420fbca24848a10a180a90484620980e003e06a) h1bZ)
 (h1bU 0x185d180c91c4d59148995140c508c41e5a14490c1a931079685214306a4c21a5e1484d01bc30489675243106e28c2259d508c41b8a2898765342106f42c261d950c841bd0a8c8160210a812824886106403e0e9) (h1bN (h1bN h1bZ
 (h1bU 0xc046eaca642882a24a66840121224430602a4121228304540920e003e00c) h1bZ)
 (h1bU 0x18055d00d95199548d0d084842995e1004ca9a221a957643201a6c507014818a10a1822904906089806403e04b) h1bZ)))
 (h1bU 0xa06caa8c700c9064aed0ea8842642212d0ae8624054e145433aa081916b6052b0ec82064565114abc32100991c4432acf4280645b8e03cc32a1810941310f30ca84620454c23cb42a1180917288f2d0a84062510a14c3b2a10189601c0ed30a846202f4623b4c2a10099111832b0ce8642048c544b42ba11809071492d0ae842062e850cb2c3a11808f40c92ad0e84260508314b2c3a10818b20c381280c828a0a412413003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18c19c15958d85514490d0884c1e6958c8502c59828976542031b4e6069d5a5008c6961218579640231a5830700d10909109822904445205407003e08b) h1bZ)
 (h1bU 0x320232a3299329a32911a889890054b2ba109847860552eca824611d141543ab2109847050334ace826411d892608a0324211244460620a80e003e08a) h1bZ)
 (h1bU 0x1815cdd581511cc4d9d904c48490942159e80c509ace20a8675432106b180661d950c8417ec229857641302547086a15d908c0597a24a85764130250288669d9508c41aa984a9765423016a8606619d50c805a6941a1124222302510940980e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x2ce0a6c48eaca68464a82212f0ac864037b510c4bb2a1900df624330cea482617dc3133c4aa18815f00c3812814818a10a188282490620a20b003e08c) h1bZ)
 (h1bU 0xa06ec8c6eac64a84ea4242886200eb13402847453104533aa0118c3dc1134eca80265393024533aa0118d0fa1112eca8624107a1444bb2a099048684912eca6248134e1144bb2a09184c945130eca8264134512490882c0541250308508980e003e12a) h1bZ))
 (h1bU 0x60740517628654758274352343211098765421304f380a61d950c8413c601689574320136b086a61d50c804daa418a765423013fc50669d590c804ff12187a65432013fc3065e95908c04ff0a1a09222283085088c0c806203e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1589814118d521ccd084550c841e259500c4ae0c21a796543210b848a1ea59508c42e212479a6540132bae3059ea55084c2e006279a6542310af41870850290912180a82488620a80b003e0cb) h1bZ)
 (h1bU 0xca0ace8ec0d02a90e6826446a4210ed2a86420ffe20bb452a1180cd264114eca8246130181453b2a19083fb60350eca86240f0510c53ab209903c4242ed30a8462127860c3cb2a11884d7148ed2b086420f8850e04a1120a182884a0640a206203e12a) h1bZ)
 (h1bU 0xac0860a2ca8ce2e6426484a8620ed12a86402f7e20c3d32a19083d35034b0ce86240e91114ac33a1908392442d30ea68420f5cc0c4b2b9a0903dc24512ace68420f0890c33d2a19083dd0c50eb2c86402f3030e04a2120a143084a0510640b003e12a) (h1bN (h1bN h1bZ
 (h1bU 0x80ac226c68a26a8c46a824130cae8640383110c4b3a9a10860c28580a80c848a10a182290490620980e003e04c) h1bZ)
 (h1bU 0x65067425603457312354342110a786543201ac88861e5950c842af9828769543210ac450a5619cd0842948a28796534102a7828655e190c482ab8628759634201ac21870150190914214308520910980c803e0eb) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLLLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19ccd9540d99d154490c4908426159cd04829fb029576834210a5c88a5d5a10c806ad2215879643120b0a5095e2590c40abe0c17586934102ac228702501905122182884a06409406403e0cb) h1bZ)
 (h1bU 0x31028231ab3a1ba3a922898991084c33aa09903aa8854d0ae82604ea910cd33aa09813f628312cae826050c090d34baa09904301850d4ae82640fd851604a2120614302520920c207003e0ca) (h1bN h1bZ
 (h1bU 0x2a022891aa229909908604a0520628428620a2121221290490620b003e00e) h1bZ))
 (h1bU 0x14c1614191591d1cd99cd0c84488425e19508c0571481a8765413205c0a0a61d5908c40f6a8198675412305c290a619d508c4168a4196a75401235b6582299d5084c16d1427a685432103a65062595d08c056c12198657423105ba2926195d0c841080a197586342105881a25d61908c40f4061c11442224226088c0c40d003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x11958d19c99c8d494d044c8401e61a8108c6f0b208976543120bb2c12a1d950c842ea2289876543210b4089225d950c842b89248976543120b8e48700d02911112182824a0640a40e003e0cb) h1bZ)
 (h1bU 0xcea8ac648a4c4ea8c628600642212ecb4846212b09253b2ca10984f42454ecb28642126490c34baa18904f31850d2ea860433c460e02a21212303804a08a0a40b003e0aa) h1bZ))
 (h1bU 0x2a43b0832393a9b3218aa4129189908033d4aa19081a5e0134aec860424d7024d2bb21900935c0534aec864204d700d43b2a1810935a0950eca864024d681543b2a1908135a0312aec864206922244abb218901a488512aec8620469220c4b2ba181093560912cae864024d58144b2ba190813560350cae86420691125432ba18901a444550cae8620469110cd3b2a19081a430934eca86240690c14d3b2a18811a430322218290490540940e003e268) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x55374665612164143223451009876543120b61412a1d9508c42d0144a876543021b5650661d5908c42d21249875643201afe48700c828a10a1812844908c0c80e003e0ab) h1bZ)
 (h1bU 0x328391b02a2ba11b22918a189084bc2b2118848b2c152cea84602f90a0c4b2ba19083e424530eac8642122c70534baa1900be41830d2ae84620f90514c3b29a1083cc0d12f0ca64820f303250491114210b085089091819003e10a) h1bZ)
 (h1bU 0x51643014762576363754520354112069875143206aec41a25d48d041acb0869875143206d4c0a259d4c9041b6a3098765432106e288a61d94d0841b9870c8160210a81282490610a803e0c9) (h1bN (h1bN h1bZ
 (h1bU 0x1009b2a120932b220a999080543ab21900dfec0520624430602a2128224320510910e003e02c) h1bZ)
 (h1bU 0x518c80d01199551d8c84914c42255d900c4a919418697543210a3c30701510891085842844a06085806403e04b) h1bZ)))
 (h1bU 0x33922a2b0b829bb1a8bb22b0991a090452bb2009194ac1114aec8204652b02452bb20811949c0514ace8026452284452b3a0819148a0912ace8624051e1444ab3a099014784930eca84620411444c3b2a190810450930eca864204a94144bb2a109811249112eca824604492244bb2a109813048530eca84620518c44c3b2a190814630924220b01460540910e003e1e8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1114d95d0149cd958d044c884261d9504c0abc9219876543120b40381da2550840ea60c18796542013a6e28615e58c90429e0649768543210a3618700d0491110a182844a0888c814803e0cb) h1bZ)
 (h1bU 0xac6e08c0a82cc288c684224664a130eca864211ae814c3ab2190846a44912eca86421180a14908890a180a824a0620980e003e06a) h1bZ)
 (h1bU 0x40505624635717268473135242310987654321068b206a1d950c841802219786543201664582259d5084c17c94289675432015f0506a159d08c41679228a765423104c0486a19d50c805a10e0a6785432105ea30a99e150c8057a0c1a8756342106442a25e195084c1818a297865432104fa286619d508c4173064a76854231039218a9da1508c04e4061c0541224430610a112819003e209) (h1bN (h1bN h1bZ
 (h1bU 0x3333b18292a23890921a988532bc989025ee0c341240c50844c0544242460640a40a403e02c) h1bZ)
 (h1bU 0xe086acaac8e84a4ec64246822600af134024874429054bb2a11884e3a0530cea84620fc2124c3b2a109846084530eca8642108210cc3b2a19084f025112eca86240ff091490890c0541244460610a80e003e0ea) h1bZ))
 (h1bU 0x519c19409195a0d9cdd1548cd0844261d950840d2d601697854321038d1129e5610c480e32226a98543120412509aa5610c4811d92279a8543210476311e69610c841048a4a1120a18304510940c806103e0e9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xdcd89551590d8c85008090c441a29d50c482e8062a569742301b6c18701504941141a0288460640940c403e04b) h1bZ)
 (h1bU 0x313382903aa29bb3a1a9a0a1889044bab210984bd90350ace864212f510cd33aa09904bd28330eca8642132c704d33aa18904c319134cea82640ec860c4bab211884c314912eac84260ec850d42b3a09184c30c550ace86420ec830e02a0914214308520910c113003e14a) h1bZ)
 (h1bU 0x203a83b329ab182a23109899209033d42a1180bc890934eb086420f2184453caa1180bc4282cf4b286420f1051342cd211883b90c4eb15286402ee430d028a10a140a44460640920c803e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x6c4ac4c68aa8082428606421882844848a0c09482483804c05406103e00c) h1bZ)
 (h1bU 0x1014155904d9d8cc548850d082a559cd0806aba218a69543120abe50aa5d950c842ae0a47986534102a82286a16590c4829d0627a59634201a70187045018890c1822824a0640940c803e0cb) h1bZ))))
 (h1bU 0x33a9ba9303241239a8433aa0a09099904ac33a18900af9032ceb0842602b2114b3ac218900aa84350aec864202bd80d3b42a11880ac4894ed0a864202a920c4bb29a0900ae310f52ca864202b4c0bcab5218900ab244f2ad4864202a490c2cd3219080ab1890b34c862402a460c2b4d219080a80c8ecb52862402a0313b2d4a19080a70c3842824485048a0a80b003e1e8) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1d18c14dd811950c4d490944842619d504c0ab0421a856732410a52891a9e54c4902c60c28a57640123b0c18701510909121842814a0510910b003e08b) h1bZ)
 (h1bU 0x40c68ac40a88acec6a86242264130eac8620514610c4bb2a10984506050d4ea84260f35413543aa09183bc2450ed2a8260514830e10a1121221248448604a80b003e0aa) h1bZ)
 (h1bU 0x5672805644637753834243121521097865432103c508661d950c4818a242a87654320143090661d590c48165222a87564320141a88625d950c4818a9426a8754231044850625d590c4815a92279865432013dc4861e5950c805108c187956432106202a1e295908c050d0a1c0944241448610a40c207003e189) (h1bN (h1bN h1bZ
 (h1bU 0xa0c4e8caeac48a6228664210f2ac840277a850c3cb299200de40c98128449088308980a82460610a80c803e04c) h1bZ)
 (h1bU 0x32822b82b31a093309091a109a284c33aa1908507c0550cea8624127d214c33aa18814eb48330eac86241358c14c32b9a1084fa25130cae8624120491501921122123045108c0a80e003e0ca) h1bZ))
 (h1bU 0x15c04c1218985d1159cd504c894c41e25950c804f148497586420313b490aa19d50c048e9a4198567430123c8885e56190c480f01427a568432103c64a1e1a550c840e18c49768542031384309e5a150c048de0c178659432103b22922595d0804cea0a1c2140624422608a20c807003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1598cc1d409951cc850d145848219d6504c82dfc24a769543120b7e921ea558c8502dd9827a95642130ae86069da550c842dc9418675942310b7228700d10911109822904444a06207003e0cb) h1bZ)
 (h1bU 0x39322b31c2aa3129a1a0899108042cbb219084aae0134eca826052a7015433aa1810c6ea0930cea8624100d80c53b2a11884a824952eca8602529c90c818910c142250450640a10e003e0ca) h1bZ)
 (h1bU 0x7461631245735403466355230412108a7653240170419229d94c8105c1062c8148240b80442504640b003e049) (h1bN (h1bN h1bZ
 (h1bU 0x2823b2991b0a1ab11188aa04c3ab21900dff44381280c828a10a181290490610980e003e02c) h1bZ)
 (h1bU 0x3066540561546351422343210a965740123a94c06965d8d0842a00c8a675943021a9028701508921105422504506089806403e06b) h1bZ)))
 (h1bU 0xe0a6c90a48ae6c26ec2a64ec8422640112eca84620637014c33aa190818da0530eca864204f5444c3b2a19080e750530ace864205d5144c2b3a118815744930aec864203dd1144b3aa118813d28912cea8462039ca144b2ba190815725112cae846205d49244bab211880f724521224430602940c80e003e188) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x630540672436623542123114509876543210b598126195d00c86d42248a76541032b5650a844818a108980a90490610980e003e06b) h1bZ)
 (h1bU 0xae0c8aa8ca4648c628648c24260130aec864211a622543ab21900c3f50314cae8642120c91602a0324214248460610a80e003e06a) h1bZ)
 (h1bU 0x643458453726457465763013221010a6785432106c292259e1508c05af241698754132061e491e6159048c18912279856401235a84861a9d50c841a48a8879654123056e2899e615084c14e8a1c4142248442620a10e007003e109) (h1bN (h1bN h1bZ
 (h1bU 0xc0a8a8c26a6c64268244ca0124224424602a2121230304540940e003e00c) h1bZ)
 (h1bU 0x8ac6a8eceac84c42e428a662400f0d340268545d904c3b2a190850860950eac8460341912543ab21900d0944312eca84603448a244b3aa190850f28512eac864033ec944c3b2a190846924912eca8642110491602a0321224430510940c80e003e12a) h1bZ))
 (h1bU 0x650545746037682645876213432110986574213051a88a6159d0c40947a21a7568403124fe70225d590c805391847a685420313e650a619d504c81410e069875430213ac321a1e550804ce90c167958432104d6291a1d650804d030a167589430213ca189a15e50804d13061a0320a28428610a412213003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x610605425513432342521431609875643210b37406a195d0c842c8a218967543012b24507024828910c1812884a0640920e003e06b) h1bZ)
 (h1bU 0xb04ac80aacec686e268c462284114eca8624139f02453b2a18904e6c0312eca846213922244bb2a1180c3788352eca826413551254bb2a0190c2244334eac8042732890d089050c181290490610a80e003e0ea) h1bZ)
 (h1bU 0xaec02aa02e6cea8e8c48266844212ed0a84206fd920cbc329a100ba24514af0c84602f3910bcd32a10983fb304d4f0a84260ea4a1353c2a1081bbe2830b4ec84620fe851602a11206283045204c06406403e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x181491d945188cd1448c41a165cc810708062c1144241444842c09422502824a0640b003e02d) h1bZ)
 (h1bU 0x18d54151cc98d9104899044d42a1d9508c42b8e029856732410ae049248444850c0542248460608a80e003e04b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLLL : E19B.Tree :=
  h1bN h1bTLLLLL (h1bU 0x106857504767654204763534725233211096587432100938125961d0c8402460296587432010918069e5610c84023d406a7584321008d411a9d610c8401a5026a758432010694061d6990c84019c42875a643201067105a5e150c84023aa097a854321008ca125ea150c8401a28297a8543201068a0655da90c84019a229576a4320106688565aa10c84022142596a843201088505659e90c840229225967a4320108a4861a69d0c840228c2869a74320108a305da6290c840220a27698a4320108828644430610940c806403e2e7) h1bTLLLLR

set_option maxRecDepth 100000 in
private def h1bTLLLRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x60250362461765453231542108967541320b08381daa150840ec18c17896534120a822a2a1d590c04a8d0a17958640213a9e187044828890c180a844a0640a412203e0ab) h1bZ)
 (h1bU 0xc60e68a06c8eca86caa824244620f0d2a864030a220cb3c2a189042648550eac8246108d11433d2a018941f340d4b0e86240ee49134ac3a188139c242f14ca8640307054608a0920a183105025206806403e0ea) (h1bN h1bZ
 (h1bU 0x1959159cd5098450c8c842619d50c04b09921a697524031c2628a19e5508c0709864c0340a42448860c1148242450620a80c103e06d) h1bZ))
 (h1bU 0x1540d9411919c99cd095d048c84c425e15908c4168484a78564213057aa0a9e1950840d2a281a8675421035a29065a9d500c49669608a67542310590511e5961080c56492297658430213e828a6195d0804d5e0a168597430215741a1e15a50804d29061c1140621430620890c40d003e169) (h1bN (h1bN h1bZ
 (h1bU 0x118150dc9cd5c994d88484c50261d590c40aed2819857643120baa50a6159d0c842ef9289856743120b5e48b01501911142123044908c0c80e003e08b) h1bZ)
 (h1bU 0x23b29aabb3a21319290909a1880543b2a1890487a0952eac864213aa814c32ba190849c84930cae8624102a114c3ab2190849784330cea864213c0a24888a0c0542242460640940e003e0ca) h1bZ))
 (h1bU 0xa08f02c408cca66b0e50cc8a6246842134aec0468261b084d2bb101a0986c10ad50e8620467ec04d2b3891a013fa2134ace426804fe8444b2b989200e092112cae26480382444c3ab10a1813590912cae642804aa40c4abb1892015b8a112aec2648056e2444ab3990a019a88330cea64820679184c33a91a0819e45130eca8642065cc84c3b29a10819731108980a82488508920e003e208) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x151850c95d8d498904d4c98402a1d590c842c2224a875643021b1c88680c828890c1812884a0640940e003e04b) h1bZ)
 (h1bU 0x2ba1a3ab0ab310b2389229918804c3b2a190849060950ace8640323d10cc3ab21180c5830912eca86421054c144abb21180c6928912cea864211dca1602a0324224424510940980e003e0ca) h1bZ)
 (h1bU 0x701553660542535746237264142310987654320166712261d950c8419f442a875642310666892a1d5908c059f2218a7654320149c52269d9508c41951448a756432016544a269d5908c4127124a0321218302510940c80e003e109) (h1bN (h1bN h1bZ
 (h1bU 0x323291b092b12299aa08900542bb21180dfa24380641444860c0948248448620a80e003e02c) h1bZ)
 (h1bU 0xd419cd409119c558910c484c21d9690c4828d1219675a40123a3e286824908830a188284490888c107003e04b) h1bZ)))
 (h1bU 0x238b2c032b92b21b9b232a921189908042bcb2190812ee0134aec820644ab024d2bb211808e0c0534aec8462038300d43b2a19008d8a0550eca8642036280cc33aa190812d88912aec862404b22144abb2188112c88312cae864024818144b2ba190812060352ace862404a11154ab3a188112844314eac8642049cc1453ab2190092730322218290490540920e003e1e8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x5265756406476332144153210a965742031af288625d9504c0ace8e08a69531240ad430a6a1950c842ac0a87968540213aa6187014818910c1842844a0640a212203e0ab) h1bZ)
 (h1bU 0x323902a02b1a1b2b9329099a08905433aa1081c5c48334cae84261188914c3ab218814671c10f2ca82460e58614352b99200c1b1494d2ae862411785152b43a19083b00c54d0ae8420717c30e02911112183045208a0c095003e10a) h1bZ)
 (h1bU 0x1d4558d81509949d5cd190c8490c4261d9508c05a0602987654230167f41261d9508c059f50298756432106748a261d590c8419da2289675432105da522259d50c84123144896754312042850a61d950c8416112898765432105f449225d590c4815d92291110618301508940c80e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x40e0aa8acc4286a4862642130cea862057ca20d4b3aa19085ec0c984281484850c11442422904c0680a103e04c) h1bZ)
 (h1bU 0x31aa3282a3b30a3b1a10891992844bb2a1908501c0530eac84621406814c32ba19084f845130eac864211f11144b3aa11884f828912eca846211f0a149089109180a844a0620980e003e0ca) h1bZ))
 (h1bU 0x75062406168345726473453231210798654321049720661d9508c412528198675423014589061e9950c805249608a6754312039250a299d50c804db141796584213047c489e59610c805079219865741320486289e196508c41138a19758641320478189a15e508c411b861c0541224430620890c40d003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56471045537673453623212109687543120b9c8a1e259508c42e21847896540123b546066195d0048ede1218697543201b8230619e54c4902df8629768543120b2c18700d0291114212310504910a40b003e0eb) h1bZ)
 (h1bU 0xc608ce68ccea0a8e62a284464a210ed2a8642131e20cd3b2a09904c360934eca862411d580d3b2c219084ad442f52ca862412c4c0c2d33989204c4144ed4b0864210ac50b43caa18904c50d0eb14c82640eac30e02a11242122884a0508980c403e12a) h1bZ)
 (h1bU 0xac0e20c64a6e8c508428686a4210ed2a86420ee220cb43aa19083ae5032ed0a68420e91145342ba118839f442d30ea86420ed0c0bd2c3218903af242acf5084620e9830e02a0922218310488520680a203e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x3182a312332911a28a8a09184c3b2a190860960530eac68205820944c33aa18905fa24581280c888850c148248442610a80e003e06c) h1bZ)
 (h1bU 0x1858c141509851cc8d1505484c1e9a150c806ad9417896540231aa628629a550c842aa0687869542130a3418700d088850c188288488610910d003e08b) h1bZ))))
 (h1bU 0x84277465382531680327547676510324108a76543201144c819e61450c803931067985413200e4c219e6150c48039304679854321012ac0a5da14c850045a3097685231401168a25da1484d0045a2479685321401424c1e5a148c50050928796852134014249225d9450c804f0d0897654132013c32225d950c4804f0c4679853214013e2c19e6148c5004f8a8679852134013e29340540842904c086203e227) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x15810119591cdd4d14c84c48842a1d950c806caa418976543021b2638261d950408ebe8c17895641320b14292619d4d0482ad0688967542130a5c18b0150892111210b045108c0c115003e0cb) h1bZ)
 (h1bU 0x32303923a82932a3b1a918a089903b452a098144964152cea86241121815342ba18903bf444d2eb082640e78913542ba09813832430f2ca8260512850e10a1120a12288482640a207003e0ca) h1bZ)
 (h1bU 0xdd581d9155189510de08c49084c4015a5e10c84187f008a756432104db806a1d950c48183d0198765420315f4c1225d5908c053ab0298765413204e8c06a1d590c84159a24a86574312061c88aa1d590c0854c221896754213061850a259d50c40985141905112182884a0640940e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x4c0a0ace886862a68a224412f0ac6824179b00d3b4a9a010de50c344241444850c1144250444604a40b003e04c) h1bZ)
 (h1bU 0x2133aa83293213bb218921889a8543ab218904d4c0950eca8642135a814c3ab2118849c84930eac862410ea114c3ab219084b784312cea864213d8a44888a0c0548242450610980e003e0ca) h1bZ))
 (h1bU 0x7420416637562067145351332421078a564321037d211e19650c804dec249a8654312037cc0a9a2550c084dea426a759431023784861ea550c048de0c15798a432103761a161ea50c408dd061c0342228288460640a20a203e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x562703245655423134416321009587642310b6dc02a55d908c06d15028975643210b44c0640c50850a4121224308520980e003e06b) h1bZ)
 (h1bU 0x313a3082331a82a139a9a091928843b4aa19084a488334eca826411b180d2bb4211884a344950cae86420f9910bd4b2a099040d3030b4ce62481280513b52c21188419142ed14a82640e5030e02a09242142884a0508980c403e10a) h1bZ)
 (h1bU 0x83457356371504676754610242231097685421306ac8c25da14904c1ab22878695421306b24c1e1a54904c1ac9287968521430700491da255084c1a90b076895241306a42a1da614850c1bc0a4d0150210b014886086086203e109) (h1bN (h1bN h1bZ
 (h1bU 0xc60e0ec246a842a8c6a8642184281481890c05412443204a05207003e00c) h1bZ)
 (h1bU 0x65067360545413423523141209876543210a878069d618c90429c1449576834210a702a28848489108984290484890c087003e06b) h1bZ)))
 (h1bU 0x300a82a01ab13aa438ba3431211899084c3b2a190817dc0530eca864025f700cb3c2a19080f08852cf0a864023c220d3b2c219080f04454ecb0864023c110d33ac218109743812ed0a860425d0d04c3b2992081293092f0ca8462030cc14bc32a11808c330350d2a864203e8a15434aa19008fa2832ecb486420400914bb2d219009002430cf4a8642040061433d2a1900900182ed0b2864203e8513b42ca19008fa14344244424610a412207003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x190081518d9090d948c4d0449426195d08c42d22248a76543201b5050700c888a108981290490610980e003e04b) h1bZ)
 (h1bU 0x313283a00ab9b92a3b09a29a11085343aa189043b48534cae826411f89144bb2a189047d1c10f2ca82604f1c60d34aba098147a1434aed084602f08324c3ab218903840c530eac86204e7c30e04905122183015208a0c215003e10a) h1bZ)
 (h1bU 0x1951c15191e0c918d15588c8484c402561d9040c9af700a8765402314ff422a1d590c8059dd0298756420134fec1261d9508c419db01a876543210530522a19d504c8158944a8765412036145066195d0c40958928987564230153049261d59084c18512290914210a884848c0c80e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x3a82319b2312a0999208928452bb21810df824541240c42860c0542250450640a40e003e02c) h1bZ)
 (h1bU 0x102ab21bb8a0b9b228b2991a0904c3b2a1900c90a0530cae8624123d114c3b2a189044e30530eca86205298c0cc33aa189046728530cea86205304a0e0192112212304510940980e003e0ca) h1bZ))
 (h1bU 0x71373560524767354362425124310987654321051740a61d590c84142228987564231050089261d9508c410c944897654321048250a61d950c8413312898765423104ae49261d950c8413a12290912218301504940c80e003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x160305275647642435221541308976543201b59086a1d95080c6cca418a76540321b264870450490514181284460640a40e003e06b) h1bZ)
 (h1bU 0x281332b981b21ba3b118a92209084c33aa190849a4852d0ea8640334120cc32ba11884d04452d0ae8460326910b4bc2a19084c6290d30ea86403290a0b4c2ba1900cc7242d12ea8462131c6133cac21180cc6148d12ae8462129051610a0520622428608a20c807003e14a) h1bZ)
 (h1bU 0xc0c6862e0a88c6ceaa864244a2134cea82460fad814d33aa1180bea6034f0ca82460eb14144b3aa09903b92450ed2a84602fa432604a1124221248460610a80a103e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x57050164626543143322109678523410c1c885a61d50c84307921c2141241441850c09442443205205207003e04d) h1bZ)
 (h1bU 0x188dc14d1809a1d04d510944842619d50480eb6421a865742031ad68865e995048c2b50c29768534210aac1a301510911111842844a0504910b003e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLLRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x15c0dc055918d9d450d4908c8422595d0084ebc921a867543120b0e3825a1d50840ea28c18697531420a7e2925a15d0840e8e8a19568740132abc18700d04911142112824888c0c814803e0cb) h1bZ)
 (h1bU 0xa08046cac88cb0ec66842a4226130cea842070ee10d3cb2a188143d2c0f2d0a824610f0a1543b2a19083ec24550eca86402ea490c3d32a19083f41514d0ea8460301c50d33c2a11883cf0c94cf0a84620f4831604a2120a243084828c0c20d003e12a) (h1bN h1bZ
 (h1bU 0x248caca4828664218228848188509180a824888c0c21482443405406103e010) h1bZ))
 (h1bU 0x82704650636454763571254312312087956423105c50929e5950c4097c281a8765423015e49125e9950840d7816069785421305d2509ea195080c4e71228a756421035c64861e595080c55e8a287a56421034ce2865da150c0855d06876985432104c81921e595080c4ff862c05442444416108c0c20d003e189) (h1bN (h1bN h1bZ
 (h1bU 0x50995c5898d5194c1491044c821e594c8502f0b108769523140bc4c2320580842a05111412483085806803e04b) h1bZ)
 (h1bU 0xc608caac8a242ce864428a62460130eca8620505610d43b2a19084f560352cea8620519520c53b2a19084c124534eac862051d090e02a0924224284460620a80e003e0aa) h1bZ))
 (h1bU 0x302a22c0bbb429932b2192389099908042cbb219081ade0114aec2860467b01452bb0a19019ec0350eca8640260e81543b2a1908183a02f0d34024866b1904c3b2a181093c60930eca864024f5814c3b2a190813d60330eac846206a5124c3b2a190816a44530eca864025a910c4bb2a11881ab28930cea864205b0a14c33aa190096c28312eac86420690944c3b2a190812d24912eac864204b09144bab2190092c24321224430510940c80e003e268) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x21350467162254456324151309876543201b1d41261d950c806c95028967543210b1e49244441860c0542250444640a40e003e06b) h1bZ)
 (h1bU 0x2ab2bb203a239b329a1891188904bb42a18814348834d0ea842610a121433d2a1810c9834130eac8426125891534aba1180c1b1494d2ae8620503850cc3ab218903e20c530eac8620508c30e04a2120a143015108c0a20d003e10a) h1bZ)
 (h1bU 0x140d18a1d9cd59149d950c50844c802695d884d01b86109a57620341695822695d880d0598508897561324043722225d58850c18e48498657231405d9206255d8c49019445089576132403e11226159c8c5016dc4198765423106ec8c225d948d041b0228844c0541244320508920e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x1aa331ab192a8a31a1090804d32ba1810dfa24541240c42860c0548244450620a80e003e02c) h1bZ)
 (h1bU 0x41415158d59a1cd094490c842a55d90c48294a287a68540321a60505ea158c5082958a47968543102a5a187015088890c1822814a0640910c803e08b) h1bZ)))
 (h1bU 0x301a9382a33a41c39a31338a2089192832cbd011a0961c4150eca84602583014c3b2a118095fa0930cea8460257a814c3b2a118815784930cea862403de114c3b2a190811a84330cea864204ed144c33aa18900e444530eca86420574c444bb2a189015c30530cea8642056ca24c33aa190815a28524224301508940980e003e1a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x63054021243676454121326350a865742310b4a88a8149089109180a884a0610980e003e02b) h1bZ)
 (h1bU 0xc6a6ac0a82cc26ec884224864a130eca864211d2814c32ba190847344912eca86421158a14888890c180a824a0640940e003e06a) h1bZ)
 (h1bU 0x605205464537738627614413123250987564321069580a61d590c84197502986574321065a8926195d0c84140222897564321068e61225d590c840f4982986754321063c522255d90c8413314292111214301510940980e003e109) (h1bN (h1bN h1bZ
 (h1bU 0x23830321b29a0a29919289085433aa1810df6482f2d0a682417bc60c3cab121885f71498128848289108581290450620a207003e06c) h1bZ)
 (h1bU 0x211b30aa02b1b3a2a380aa1191883cc32a18905131452ed0a6842144c3270098108540a42450610a093003e04a) h1bZ))
 (h1bU 0x607505446760435742836321132510a8756423014d9805a1e550c80535c41a9756432104d4c0aa5d590c8050e3016a75842130486489aa15d08c0508921a8756403214d23825aa150c8412d8c186a59432013de2865daa10c840e08686985a412303b8189966a108c04d8861a1120a182884a0890c814403e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x650756810765443341224532109578634210ae71069d6190c842b9a41876a543201ba468261d590c482e6182a875643210a76606a195d0c842ab1219685734210aac287015089090c1822904505406406203e0eb) h1bZ)
 (h1bU 0x2b1baa311b2a391b12a1808108a053b4aa10984cf28550d2a860252a8a0c33aca11884cf148ed0b2862052a850e08a2130211320520910c407003e08a) h1bZ)
 (h1bU 0x6080ac84ca8caee6ca4822646212ceb084206f4610d33c2a10983b748514eac86420f4c945343aa18903cd1854d0ea86204f1860cc3ab218903c00c530eac86204ef030e04a05242243015108c0a80a403e0ea) (h1bN (h1bN h1bZ
 (h1bU 0xc46a0cad0e84ac64228648212d0ea8246181d1144bb2a1180e07248cf30a8024781c50bc34aa18096070d1806814888890c1842844a0640a08c203e08c) h1bZ)
 (h1bU 0x8181595d499cd150c4490c8425e194d0806b1481a876543120ac288a1e594d0842938a297a5643201a822861d6990c8429c862a769543201a50187045028890c180a844a0640940c803e0cb) h1bZ))))
 (h1bU 0xac4c0a20a8c8a4e68eb0e2c8626424134d0a8064239a504bc32a19008bb90330eca8642036a124c3b2a19080d484334eca862403c580d4b2ba11880f044952cae864023bd10cd33aa18900ee28534d0a860423b4a0d4bb2a11808e91c10d2ea86240314614353aa19080b718330eca864202b8543cc2b210980ab144f50ac8620429450d4ac3219080d70c952b0c842603783154ac3218090cd0c380a84450520920c213003e248) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x159559098d490dcd084850c40261d950c842ccd089876542130afe88a25d950c842cb9288976542130b2048b024818850c180a884a0640a20e003e08b) h1bZ)
 (h1bU 0xe0ac68c40ca8ea6ec8a6224624130cae8640314610cc33aa109845e6054cf0a86240f2d113453aa10983b13050ed2a8260517430e10a1121221281490540920b003e0aa) h1bZ)
 (h1bU 0x4766042041754786162512353321098a654302163b1825e1950c841624429786543201589105e6158d08416242279856342015890869e5590c84191282a795643201644a06a595d0c8416ea22a9657432015ba885ea594d0841911827a96534201644606699d4d08416e9429a675342015ba506a19d508c418d064987654321038218a61d950c804e0861c21422423044904c0680a803e209) (h1bN (h1bN h1bZ
 (h1bU 0x2b2023b1aaa32920899118843ab4a0901deb0c3812844818850c180a90450540910c403e02c) h1bZ)
 (h1bU 0x32b2a83082a18bb3aa09a1219108543ab192084ff4490f2ca84621404b04d3b2a091842f28534eca82605258a0d4b2ba109842e24552cae86204f5890c34ba9a100cfe1912f4ca824611f861532bc2190839c0c550aec8240704030e02a2111214308502940c20b003e14a) h1bZ))
 (h1bU 0x159d189814c190d520c9d04854c841e629500c850a62067895431023ad0a19e255084c0ecc22a7985432103a48929e6150c049062218a79543012426505ea5950c840fa1247a965430123ca4861ea550c085090c289a6542301422292269950c085080a2a2120622302520920c407003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x53150646362421246241313509876543201b9181261d950c806e35028965743210b8a4a244441860c0548248444610a80e003e06b) h1bZ)
 (h1bU 0x292b1ab229a3b12ba1980a08110844ad3218904ac28512b4c864212a8a0bacb5219084ac148eb2d4862412a850e10a4120a243045808a0c807003e08a) h1bZ)
 (h1bU 0x3900b0099b923b2b299a28aa11084b42ba189038e84550cea82604e3920cd3ab2189038b2450f4ca82604e2c60cc3ab219083890c54f0ca84602e2430e10a03222223045048a0a80b003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xc4ac4aa86ca6620802468421812814a08a0d0140a303204a06406403e00c) h1bZ)
 (h1bU 0x19014d994c1491c94904c48d04255da10480ea1a219876542301a9860661d95080c6a59219568732410a7e1930150890910618304520920a80a203e08b) h1bZ)))
 (h1bU 0x180ab229b3b1ba10392b43a2289118844bb2a1881193a02f4d0a8640260d504bc32a109814f5052d0ea860243c540cb2bc2109817d4452caf08602447110d343aa10189922c112cea84620538a244b3aa188114b28312cae846205309244bab2189015124512eac862043ac90c4bb2a101898b1c12d0ea86420590624b3c2a18091621830f2ac84620414524bc32a18901211452f0ca8620434850c3b4a9a0901380d10ed2a8642031c3243b4aa18090ba0c381244442860c212819003e2a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56445634263725235411321008976543120b5ac12a1d950c842d22448965743012b5648700d0291114212282460640a40e003e06b) h1bZ)
 (h1bU 0x3282b3a81b338aa3a198a121118843b4aa190844f8832cf0a8462101d20d43b2a18904004430cf4a84063218d03d432a190841230314eac82640ee890bc532a11883a4148eb2d086420e0c50e04a1120a183105105106806203e10a) h1bZ)
 (h1bU 0x50342547638311766754124365120986754301250f08661d950c409b4b01a8765432016ce892a1d950c049b4221897654312062c60a25d950c40926181896754312062e50a259d50c40927141c0541244450520920980e003e109) (h1bN (h1bN h1bZ
 (h1bU 0xc806ae02c6a8a2648c44682114d2a682057c4a43b52c98a015f114984281488888c11412283024c06806103e04c) h1bZ)
 (h1bU 0x12b302a392b1bb931a18a9188a04c2b3a0901d0b84350cae8420742d10c4bb2a09904e730514eca84603110c0d4b3aa18904e728534cea86403110a0e02a0922228308520910980e003e0ca) h1bZ))
 (h1bU 0x653705403287642716413142132650987564321054740a6195d0c84151228987654231053e61225d5908c413a18298675432103d2522619d508c412794491114212301520908980e003e0c9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x604735457463516211523342009a67543210bbb80aa5d94d0842eed029867542310bb909261d950c482b7c229876543210ba508648448602a2122230308540940e003e0ab) h1bZ)
 (h1bU 0xe8ac0408ea6ca90ec46a4282462152eca8620520910cd3ab2189042724550eca824073947044d32a10984de1852f0ac86420ed4514c3b2a0901cdc14312eca86402f9434453b2a1180c1b0c914eca8642102c31602a1121218304510940c814103e12a) h1bZ)
 (h1bU 0xa0ca80c8aa8c6a8e624686424210f2ca6480303e124bd32a0901c0e5034cf0a8240703520bcb42a0918402284b4f0c82640f54912b4bc209183c4144ad2f082406e7050e02a03222283044606406206803e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x71060356445623253142109567834201c20885e5a14c904308921c0542242441860c11482483045405406403e04d) h1bZ)
 (h1bU 0x1d411181959ccd144c914c84842615d904c82abc24a965740123aaa88669e14c8502b50c29a57640123ae818701510903121842844a0510910b003e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLLR : E19B.Tree :=
  h1bN h1bTLLLRL (h1bU 0x14051d99e10d51e0c8d5109cdd948c48402965d90c8403ef009a567123040f580a6959c48d003d6015978a012430e5482a559d040c827d04a85764230106b40aa15d908c401ad0198576423100cb0926195d04c802f42298657413020bd08625d95004c83ab0898675432010d6c0a619d50c84035b01a8765432100f8a0aa1d950c8043e28189675432100d4522699d50c480301429a675431020c050625d590c840239289a5674231008e49225d590c480209228975643102082486444504888c0c80e003e2c7) h1bTLLLRR

set_option maxRecDepth 100000 in
private def h1bTLLL : E19B.Tree :=
  h1bN h1bTLLLL (h1bU 0x28148c301ba013b22a9bb0c21bcac31a0908354ac21908024c80d530a86420093104c3b2a190801ac0930eca8624006b014c3b2a188101ac0330eca8642004a224c3b2a189001288530eca8620404a20cc3ab2190801284930eac8624004a114c3ab218810128434f0ca864200492253c32a18900124854f0ca8620404920d3c2b219080124494f0ac862400491153c2b218810124432ecb086420090e04bb42a1908024340f52ca86420068c23d4b2a189001a304f52ca86204068c0bd4b2a1908012288f52ca86240048a13d4b2a1881012282f52ac86420048923d4ab21890012244f52ac8620404890c4d32a1908012189134ca862400486144d32a1881012183134ac864200485244d2b21890012145134ac8620404850d10910c214807003e446) h1bTLLLR

set_option maxRecDepth 100000 in
private def h1bTLLRLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56350645352425241241313609867543120aff812619d50c482bf5029867543120af048a44441860c0548242450610a80e003e06b) h1bZ)
 (h1bU 0xc0a804a2c88aa6e4686426284ac130eca8264108b014c3b2a0990421a0930eac862410811144bb2a190841f29112eca86421078a24908830a180a844a0608980e003e0aa) (h1bN h1bZ
 (h1bU 0x1410d9dd8c55090854c8426195c8c503099229786524301c263125da148c05309061c2141240c42850c0541248448620a80b003e06d) h1bZ))
 (h1bU 0x603505454763568647763142312210978654231059580a5e19508c0564e01697854123058f109a61d50c804ea441a79584213058e88aa255d08c04ea2219a67542310588511aa1d50c8052d9416a759432105724861ea5508c415c8c186a57432105882a26295d08c052d8a1a1124212310508920c107003e189) (h1bN (h1bN h1bZ
 (h1bU 0x25640563563724354612342109876542301bbc892619d508c42da2228967534201bba4a2814848910c180a884a0640a20e003e06b) h1bZ)
 (h1bU 0xc2ec0a8c06aae268c4a84662842130eac8264110a80d3c2b2091842844330eca82461090a0cc3b2a11884ef1c12d0ea86241288645343aa09183ea1834d2ae86240e5c50cac3b209184a30c550eac82460e7430e0890511218302508940c812803e12a) h1bZ))
 (h1bU 0x100846cae84cce62e6a2ce64a22a6480152eca640825df0454bb298120977c0934cea640825de844d33a98120977a0912eac4628032e4444bab109a00cb90912cae642804c240cc2bb118a00cb89130aec4268032e224c2b3990a013088312eca846205e91444bb2a190817a44930cea846205e8944c33aa190817a24908980a90484608a80e003e1c8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x194141159d8d0d88c490904c542a1d590c842d02248976543102b2e50700c828890c1812884a0640940e003e04b) h1bZ)
 (h1bU 0xa4cac70e8a22eaa4c862264840130eca8640323f014c3b2a188148ea0950eac86205236814c33aa190848628930cea862411b8a14c32ba190845524930cae8624100c914818a10a180a844908c0c80e003e0ea) h1bZ)
 (h1bU 0x46712570653656435274351423210a8765432106df80961a6804d09b7520a876543210663412a1d950c80599d02987654321065b09261d950c481404229876543210675086619d50c841a8144986754312069850a61d94d08418e128987654321049249261d950c4810f12291114180a844908c0c80e003e189) (h1bN (h1bN h1bZ
 (h1bU 0x100b91a2c231a8a22931908433caa09815f0849806844828a0c09422303205106406103e02c) h1bZ)
 (h1bU 0x19d8980d4049510d50c850c944255a1d08c068dc4176a8540312a34307015109090a180a884a05085806403e04b) h1bZ)))
 (h1bU 0x302902a01ab942133ac3b233a09899084c3b2a190811cc032cf0a8462046e224b3c2a19080ef8834ecb08426046d1153b2c218900ef4434ceb080642468e04bb42a011891a34130eca68420404c44bc32a19080b630330d4a84260438a153b4aa18900b42832ecb484260464914bb2d218108ff2430cf4a8462046462433d2a19008ff182ed0b48462043852433aca19080b414344241428608a412407003e228) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x716306054618325542314235108976542310ac5092a2595040ca982218a96543021a5e48625e94c4902c6062a896543210aea18701510903121842844a0608a20b003e0ab) h1bZ)
 (h1bU 0x31830ba3ab030aa21aa0a911990843b4aa19084178832cf4a8462119120cb3ac218904464430ed4a8406318cd034d3aa19083f6302b2d0e82640e90924532ba09183862430d4ae86420f2c50e04a11242113105105086207003e10a) h1bZ)
 (h1bU 0x27053065858363467724431512210897654320167320661d9508c419ba81a7568432106488a26195d0c80584a2187a5643201650582259d508c415a9428967542301532505e59610c481721228a657432013c8485e1a54c9041900c497685423105e6309e5a1508c410a8c1965784231054c189a561d08c4105861c0544224424608940c40b003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0xa06c08cac6aca842646822414eb0c806257b4a24abb4218095ed1518068848489108984290484890c087003e04c) h1bZ)
 (h1bU 0x3a81b128323123baa29892118884bc32a19085052c112cea86241188a144b3aa188142428352cae826410909154b2ba098146224330eca82065428704b43aa11884fe1892f0ac684213f8544b2c3a19083940c54caf084602e5030d04903122183085049411219003e14a) h1bZ))
 (h1bU 0x601205456713467746275453312210978654231047d80a5e19508c050ee0169785412303bb109a61d50c804d9441a7958412303ba88aa255d0c804d92216a7854231047a505a9d6108c411512197a85423104543065e96108c411e8a1a0924214310508920c107003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x70605564632473345112432108976534210b85206a19d4d0842dea218a67543120b88506a5d94d0842e68a4a976543120a7c286615d8c8502e68629867534210a8e187045028890c1822824a0640940c803e0eb) h1bZ)
 (h1bU 0xc40a0a8ae2c6d0ec82268a68442130eac846211e680d43b2a118840548334cae8426111c90cc3ab218904c11c10f2ca82460f1860c352b98a104c01494f2ac862410b050cac33a09184bf0c530eac86420ec030e02911112183045208a0c115003e12a) h1bZ)
 (h1bU 0x2b82b02a31aab0b9a1920a1099054bb2a19083ae6054f2ca86420eb54153cb2a18813ac502d2eb086420e88942bcb4218813a8142b0f2c84206eac30e08a0324211244460610a80c803e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x10a0ae8c0e664286ca648422130aec4680381920c4bab192086063052ceb0486217dc5134bac1a100e041432caf0864218103134abc21180df70c380a80c9089109182288460540940c403e0cc) h1bZ)
 (h1bU 0x58d80c4d961d51148c85508425a1d5004caa54817859641230aac509e15a8d0842ac1287698540312aa6307015048910c180a884a06405106403e08b) h1bZ))))
 (h1bU 0x121d89414dd9895d0d0dd9510d884c84402965d908c404d7009586a0342113388229d9450c08406028a76514320101806a59d5040c848d04a8765423010af40aa1d9508c402bd01985764231012509261d5908c402f42298756423010bd08625d95004c848b0898675432010aec0a619d50c8402bb01a8756432101248a2a15d90c8402f222a8576432010bc886a5d9508c404a18489765423100c060a25d9508c04301818967543210128522a59d50c84030142a9675432010c050644450520910980e003e2c7) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x194094c5c0991950d0499148c429d961004caca2219756a42301b1e702a19d50c04a98941957a641230b1630b01510903121822884a04885806403e08b) h1bZ)
 (h1bU 0x2b3a8283291aa343922189118a084c3b2a109844284552cea846030d920cd3ab2091841624550eca84621110703c532a0901c4318312eca84620f8052543b2a18813d014352eca86421074344d3b2a19083fb0c534eca86402fb430e04a03222283085048c0c814403e14a) h1bZ)
 (h1bU 0x56475660540637237554621433121098756420314eca0a9e1950840d7da81a86574302161288a1e9590c085839608957642301434511e9a150804d541418a657432015ca492259d508c414a8c4896754203154030a259d50804cfa8c198567423014c81922559d080c52d862c0940a28421620920c40b003e189) (h1bN (h1bN h1bZ
 (h1bU 0xe2680402cac8ca682a48642184281481888c05422223204a06407003e00c) h1bZ)
 (h1bU 0xcea0e8cc8a9062ca6864a2644212d0ae68043366115432ba1900cd94490ecb4864213d8e04c3b2a18814db30314cea864212c8a24533aa18813e52832d4ea682412c8614b53a9a0093e518350eca86420fc8324bc329a0903f20c530eac862052e830e01a1121228302520920980a803e16a) h1bZ))
 (h1bU 0xa8e86cac86c684a8e6c2ae24240604212f0ac864206b5444bc2b210981965052f0ac8420665940bcac3211881ad288f2b0c82460658a13cac320901996282cf2b0864205ec54344aba11881aa148d12ae862405bc51344aba188116f1430cb2e864206a8343b2cc2118817b0c90cb2e826405bc31432cba098116f0c3812844c0860c812819003e1c8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1841d1d8c1d9955094d054c884255da0d0842c6c21a758643210b1a90669d590c482da982a875643210adc6065da14d084295941a675843210a5628701508909141822904504c06406203e0cb) h1bZ)
 (h1bU 0x3182a0193b2118a38b28920993284c33aa190849f49130eac84621274c24c32ba19083f125130cae846211ac9250291111218301520888a80e003e08a) h1bZ)
 (h1bU 0x195cc15194e0214d19dd190844c8841aa6150c841bee20987654321064980a61d950c805926016895743210641089a255d0c80590421a98573421064088aa615cd08059022197658432106fa701ea5590c841921827a95643201648606699d50c841901429a675432016405061a9d4d0841900c286a7534201640306a19d508c41be064987654321061618a61d950c80585861a1121228304520920980a803e229) (h1bN (h1bN h1bZ
 (h1bU 0x80caca2e2ca84622a466840122222430602a4121228304540920e003e00c) h1bZ)
 (h1bU 0x141951980d54d90490cd0848422559d0c8429fd028a65743102a704861a9d50c40a9f0c196a5734102a7a28700c848a10a182288460640a406203e08b) h1bZ)))
 (h1bU 0xa4e02accae66e8af0652d086288442112d4a860425ce5043cb2a19081329090f2ca8640232640c4bb2a19080c084912eca864202ca10bcd32a19009734c14ed2a862404c92153b4aa18108c948352cea862403011154b3aa18900b2442f52ca862405c8c0c534aa1908172282f52ca86420478523d4b2a1890100144f52ca8624033850c534aa19081000c914d2a86240478314534aa19080ce0c384281448608a20980d003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56137646152354432254131009867542301b0f80a619d508c06d4d028967543210b3848a44441860c0542250450640a20e003e06b) h1bZ)
 (h1bU 0xca0a2eca2ae806c8e68642648420d12ea82460fa210c4b3aa190840e60350aec64820e91124abb421908384442f50ca86420f48c0bb44aa118847a182f0d4a84620f2830e02a1121228290490510980a203e0ea) h1bZ)
 (h1bU 0x1815d1015c9599cd60dd0c90448c41e1a9508c05a7aa097865430215eea0a9e15908c0536224a7856420314fa88a9e19508c41aa1606a875431025e8505ea19508c05849247a865421033e2485e2959084c1288a287a564210340a28661d94d0084f5068798654302140818a5e1950c0491f861c0340a44430610940c80c403e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xa6860ecc46c6c2a82a844212ead0804637a8914b43aa18815ea191842824828830a184284484884c807003e04c) h1bZ)
 (h1bU 0x3193aa82a0b313b0a2089a111a82c3cd0091a516a4150eca862411968254b3aa1908466a0530eca864211aa124c3b2a189047384530eca8642129610c4bb2a190845424912eca8624104c91490890c0541244460620a80e003e10a) h1bZ))
 (h1bU 0x19815021190d5c95c5cd88d144c8429d9610840d3b2218a576432014fc512295d90c0853e94298657432104f83825da150c084da0c278695430123883061d9650c085008a279658430123b62861d6590c805320648657943021476189a165d0c048ff061c0540624430508940c812803e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x20554765367364345121431209876543210bb089225d94d0842b91288967543210b2448700c828910c1812884a0640a20e003e06b) h1bZ)
 (h1bU 0x33a9b3a032a8b19ba1a920a11084bb2c21900cd08434cf0a864213412144bb29a1084db31134eac826412c49143d32a09814b118350eac648212b832543b2a19084190c52f0ac8640306430e10a0920a243015088a0a80b003e10a) h1bZ)
 (h1bU 0x28282b1a9b13c22338a119218884b43a9a010bdf88550cae86402f7d124d3b2a18813e030314eac86420f5c92453ab218813cf2432f4ca68240f5c614bd329a0093cf18350eca86420e88324bc2b1a0903a20c530eac86204e4c30e01a1121218302520920a80a803e14a) (h1bN (h1bN h1bZ
 (h1bU 0x64ce4cea86a8082a26406421882844848a0c41442443804905806803e00c) h1bZ)
 (h1bU 0x670260143752454321554632108576a41203aca7029e1950c482ae981a867532140a7a50b01508909141822904904c05106103e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLRLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x506437657554713211432324009a67543210b0f80a255d9084c2c14229856743210af108648448602a2128224308508980e003e06b) h1bZ)
 (h1bU 0xac0ac4eac6e0a906e882466428212d0ea8620501610d3c32a09184365054f0ca804630dcb0543b2a1180c1a24950eca86402ed090d3c32a11884321454f0ca8460309850c3b529a1083cf0d14cf0a84620f5831604a05222283084828c0c80c403e12a) (h1bN h1bZ
 (h1bU 0x2b828b2b12189922190854bb289201e1614312cea4286185831604a0522220c30602a0928228320520920c403e04e) h1bZ))
 (h1bU 0x1895185810c15d950e1c850d4c8841a62950c08576e2098675423105d5805a5e1504c8163c2269785423013a1086a5e1508c4162a24a78954320138688629e550c8417a9428a795432105e8505ea595084c1799227a965432015784859e6950c841790c179a65432105ba2a26299508c414a8a1a1124222310504920c207003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x735461655303465012254432107869512430bc418b40540842c0920a30302490620a803e02b) h1bZ)
 (h1bU 0xaa8abb12a1b392321a1810118885434aa11884ac28550d2a846032b0a0bb42ca11884ac144ed0b2846032b050e04a2130214320520920c207003e08a) h1bZ))
 (h1bU 0x33a102a123b023b2ac1bb411a9898908354c2a19081abc4130eca86420667014c3b2a1900999c0330eca86420532114c3b2a190094c84350cea84620531115433aa118094c4432ecb0864206a4e0453b2a118816430514eca84602590c0cd33aa190816428534cea86402590a0cc33aa11881a81c12d0ea86420500614b43aa190094018350eca8462068c5254c2b21908126145530ac8640249850cc33aa19081a30d0f2b0c84620498313cac3211809260c342248444608a212813003e2a8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x605437521133456213421654007698542301b63c02619d50840eb2b028976541230acac0640c42860a4124224308540940e003e06b) h1bZ)
 (h1bU 0x302a030c12293a8a23909a19b0a854b2c21908494980ed30a8460324d904ab3d21900be2442b2ed484620f88913b4d4211883e3184cf53086402f8c60e02a030c1482483085405406403e0ca) h1bZ)
 (h1bU 0x65740265413670853748614523321079865431026ea982619d50c481a2a42987564213068888a619d50804da322197685431206de681e61950c80548984798654201368a60625d5908c4180124896754210352448661d950840dba0e086975423016b4311e2595080c5ae0c287956423014c2291e2559080c5680a287965421035ec2861d6590c409928689867543201440192259d50c08525862c0940a44441860c214815003e249) (h1bN (h1bN h1bZ
 (h1bU 0x3029b1b2321a9a10a108928453b2a0118dff2858228249088308980a844a0620980e003e02c) h1bZ)
 (h1bU 0x655650730634654241314322109657843102a5308695a1cd048294a428975634210a54611e1a550c48294142a685934102a502870250890514180a904504c06406403e0ab) h1bZ)))
 (h1bU 0x29baa32b013a0231bba92b198a109084ac3b21900953c032ed0a86420531224b3c2a189011b4852ed0a862043e120cb3ac211881514492ecb08602454110d3b2c2190093b3814cf2a80426518d03cc32a1890110304f30ca860242bcc0bc34aa190810f288f0d2a862403f4a13c34aa18810f4282f0ad28642050c923c2b4a1809142242ed12a862404ac613b44aa1809106182ed0b2862404e0543ac34a180912214344242448844c214807003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x360506657245764154243213109a65741230a964866a1950c40ac18c187a5643102a4828700d0492112181284460620a806203e06b) h1bZ)
 (h1bU 0x301a82a31ab121bb11a109188a284c3b2a0990470c0530eca826411be824c32ba189046144512cea864211b8a44818a10a180a90488608980e003e08a) h1bZ)
 (h1bU 0x356457638287307466544152321109785643210688a12561d90c04980281967854320168c91255a1d0c841981a097856430215a0609e25950804d1018197865432016785825d6190c0859294898675431205ec50a6195d0c480f112278569431025ce4861a55d08c41710a4958674203153828a1659d0804cfe8a1865794230167219255a1d0c08571062c0541244441860c41140d003e209) (h1bN (h1bN h1bZ
 (h1bU 0xaac4e80a846e648846ca220f530a602857d4a13c52b20901df40c340641448860c1140a50444640940c403e04c) h1bZ)
 (h1bU 0x299332a9a93a01b2b1a0089912083c4b2a18905101450ed2a6824144031640b0108581281450504980c403e04a) h1bZ))
 (h1bU 0x181cd4d5d9915c9d1a14d08c4490421e5950c84130c8478a65432104ba982615d9080c4eba42975864201337c9066195d0c4092d22179856420314c4609e5a150c4811a14297658432104b22922595d0804d2a8a198567432103f0191e16590804d17861c1140628422608a40980c803e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56756746752415432214331009867534201ba980a61d950c40ae9d049867534201ae540a6195d0c842e91249865743210b8a48a44441860c0542250450640a40e003e0ab) h1bZ)
 (h1bU 0x321382a2b399222a1b2989890900433d2a18814cde0114cea8604332702543b2a19084b6a0330eca864032dd81542bb218094cc25152eac860432a0914888850c148248442610a80e003e0ca) h1bZ)
 (h1bU 0x60a08ca2c8a8ecec682a44626414f0ca86204f1520c54ab211883d030530cae68420f3c9443d32a19083a91850f4ca86402eb060d3c2b192083c80c94f0ca86402f2830e10a0321224304510888a80b003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0xeac28ca6a6886246482a40130eca8642183300c53b2a190860824340a44444860c1141250450640a40e003e04c) h1bZ)
 (h1bU 0x18181d94958c91c850d504c842a5a150c806afa419a67534120a7e48a62958d0842a88a289a6543201ab028661a950c842aa062796a534102aa2187015018910c182290450620a80c403e0cb) h1bZ))))
 (h1bU 0xceb0c0a8a04e6e86ad0850a2486262412b0ce8604237240cb3ac218108db84350eac8642031d82543ab219080ba6034f0ca846203694253c32a19080d95032d4ae86402360b054b3aa18900c328552cea860242d8a0cbab5211880ab2494ead2842602a09153ab4a19080a52430b2ec8426035c6142cbb218900d6182ecb1284260354313b2cc218108d00c380a884444a08a0c40b003e208) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x47650655247245321241313609876543210b3181261d950c842c85028976543120acc48a40c48860c0548242450610a80e003e06b) h1bZ)
 (h1bU 0x32820bb8232b0aa33910a1a9990843b4aa190845c8832cf4a8426116d20d3b2c2190845a4430cf4a84603154d034d3aa1890411302f4cb082460ef090c2d33989203dc144ed4b086420e2450e02a11242123105105086207003e10a) h1bZ)
 (h1bU 0x1d8580d54581499c9150c90d04c84229d950c841735028a765432015cd4061a55d0c84162c22869574320158b086a25590c84173282a8956432015cca06a595cd084162a22a96573420158a8866a1d4d0841629429a8753420158a505a29d50c841628c268a754320158a3069d65908c418d064987654321060218a61d950c80580861c09242243084a0610980a803e1e9) (h1bN (h1bN h1bZ
 (h1bU 0x13182211aaa22b19289b0904bb42a18095eb88384281484850c11442423205205087003e02c) h1bZ)
 (h1bU 0xaae6c0a8a4ae8e4c64c6828462130eca86403415124c3b2a190849f44530eca8642140ca24c3b2a19084f925130eca864211a09250290912218301510940c80e003e0aa) h1bZ))
 (h1bU 0x605438776510361654475321251420678594213038708a9e6150c04900a416a98543012400505aa1650c840fb1246a859430123ce485e6a15080c4f40c279a58423013fe291e69610c084ff0a2a21206223025208a0c407003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x306465705633546512431242109857643210b86c1215da50c40adfa215879634120b7e509d66190c842ab8c25689743201b7a305961e4d0842de8a25796834201aae28701501909142142904906209806403e0eb) h1bZ)
 (h1bU 0xce8a0a4a8c6a86e84c64228642010b2ec846212b380453b2a190844dc0350cea8460321a815433aa0990460a0330cea8642102980c52bb219084ab24534eac864032a090c888890c141250448640a40e003e0ea) h1bZ)
 (h1bU 0xa0a2e8a604ca24e6c6482842c6152eca84602e3180d3cb2a1900b8b502b30ce82460e18912bcb421890389144b0f2c84260e1c31602a1124210a44460610a80c803e0aa) (h1bN (h1bN h1bZ
 (h1bU 0xc686ac08c6a624a8a8244214f0ca820657ecc14bc32a0091dfb3034caf0864217ec344b2bc21180dfb0c98428248888308984284484884a80b003e08c) h1bZ)
 (h1bU 0x50605654563743341221431208796543210a992061e594c85029c0a2a768534120a7c1a3025088850c1812884a0640908c403e06b) h1bZ)))
 (h1bU 0x28132a1b2bbaa0c0328c3a3219089903d342a19081805414f0ca8204653540d2b3c210189594452cb0e840265f110d343aa10819822c0f2d0a846023b4a23cb42a101894b28512cae846203e09244b2ba10980ec24512cae8420654090c4bb2a009918d1c10d2ea864025c8643b4c2a11809631892f0ca864203705443cab211880d41492f0ca8420638c50c3acb218811230d12ed0a846203183243b4aa10188b90c581241441860c212819003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18d54151d99104d0484c988d42a19d50c842d2d028957643210b4648a48448848c0542242460620a80e003e04b) h1bZ)
 (h1bU 0x3b3282809a3ac3139b09aa21910854bb2a0901c8250334cae82641108914c3b2a11884851c112cea842611b06144b3aa1081bd218350eac86240ed051543ab2188139a14334ace86402f5c344d2b3a099038c0c534ace82406eb830e02a03222183084a0890c814403e14a) h1bZ)
 (h1bU 0x62357837054166347163411243250a9765432016cb809661a80904db35209a7654320162f41269d950c80527502987564231060b09261d590c4812bc229875643210585086619d50c841b1a42897654321046249225d950c840fd12291114180a84460640a40e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x3a923b032b09209aaa19890543ab1a1085f91c0d0f2a684217c860bb4ac1a0905f71450ceb2862417ac50b3acc21810df50c380a80c848910c144250448640a112803e0ac) h1bZ)
 (h1bU 0xab12038ab131a3b22982128899033c4a9218850e620cf30a8462144d8434bc29a10851660530eca8642145d11640b01085409412483085806803e08a) h1bZ))
 (h1bU 0x405765740547653465476321123120a965843021531301e29950c8054bc84876954201340f1059e6150c8054b320a67594320140889299d650c085032226a7584201352a485e2a550c085088c2a987543120528189e96590840d49861c1140a182814a0640a20a803e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x624561545326643350402132105a89732410bb61919ea150c482dc062a569742301b6418701504941141a0284460640940c803e06b) h1bZ)
 (h1bU 0xca0c6e8ec40eca88a68264a264210ed2a864213a620cb3d2a091847e4834aed08462135d125432ba19084234430cf4a84603380d034d3aa0990402302d2af084260f0c90c2d33989204bf144ed4b084620ea050e02a09242143105105086207003e12a) h1bZ)
 (h1bU 0xecca0a4c0a8d0a6e64486262824130cea84206ffe20d3c2b218813fe2c152eca64802f3ca244b3aa10983be28514eac82460fdc915342ba19083f41510f4ac82460f9051532c3a19083b90c550ace82406fe830e02a1121218310490890c08d003e12a) (h1bN (h1bN h1bZ
 (h1bU 0x305450432451134325120c0324224424610941111842844c0608a803e00d) h1bZ)
 (h1bU 0x68066051375544634122453210876a543120ade681e69950c8429d9829875643201ada6062995cd040a9992196a5743102a6628700d089090c1822904505406406203e0ab) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLRL : E19B.Tree :=
  h1bN h1bTLLRLL (h1bU 0x5347624765648731455368651721132008569a014320e588225d590c48038e0489756432100e380a25d590c4803850489756432100e140a25d5908c4037c2489756421300df08a2595d0c8403742198675432100c8922619d50c8402ba4498675431200ae90a61d950c84026a28987654321006a89261d950c4801aa2289765432100da61225d950c4803698289675432100d8522259d50c8403594489675431200d650a44450602a40980e003e267) h1bTLLRLR

set_option maxRecDepth 100000 in
private def h1bTLLRRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xdd9418158551d9055090c88c4229d5900c868e9218796541203b022870450492110581284460620a806203e04b) h1bZ)
 (h1bU 0xc0c6a8ca0a8ac8ec6846242264130eac862050b610c4bb2a109842f6050d4ea842610b94134c3aa1908393250b30ce84260f0c9133d4aa1180c1d1890ed4a8240704030e10a0922221248448604a80b003e0ea) (h1bN h1bZ
 (h1bU 0x1c0c0589589154510cc841e1964d08430a421a689543210c289062a594904c30a181c0944241448604a21181442503405206203e06d) h1bZ))
 (h1bU 0x637556370260545473762142243110a9685432105ad281e295908c411a48189657432104b3085da56108c416b3409a86543210468c069a5d508c412ca416a79543210466509aa5d50c8051914187a594231046628a2695d08c05190a1697a5412305aa18a95a5d0c80556861c0542228284460640920c803e189) (h1bN (h1bN h1bZ
 (h1bU 0x14151994cd9d9c90c94484c502259d50c842c41489857641203b265062559d0c842cd9289856741302b5848700d04911142113024888c0c80e003e08b) h1bZ)
 (h1bU 0x2b39823b828a1abb2a2091319908354c2a19084f2c4130eac8642135f014c3ab219083f3c02acf1468420fca10cbb45219083f24432ecb0864213c8e03d4b2a19084d7304f52ca86420fccc0bcad41a1083f2282cb35086420fc860d08909141822904904c05406203e14a) h1bZ))
 (h1bU 0x10c24cea6e7024ae6806a4cca80642820d0f2a2486067d48343ca918a0189508d0f2a4682062541434ba90a1819f2910d2ea64280624a2434ba992081892850f2ca684206885243cb29a0901a2144f0d2a86420688323c34aa18901a20c5902c04216028a0980c103e148) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x9581518dd50d9cd45090c448261d95008c6b3942a875642013ace486824888830c1842844a0888c80e003e04b) h1bZ)
 (h1bU 0xc8aecae64aa262ce4428626480130eac86241235144c3ab2099048c44930eca846210f4a24c3b2a190847d25130eca846211d09250290912218301504940c80e003e0aa) h1bZ)
 (h1bU 0x71046536054374627273525461231098765432106e980a619d5084c19f242986754210367e9066159d0c84197a28985674213050288a6159d0840d9ea21897654321066462225d95084c14518289567432106ce4a22559d084c17f122a0321224430608a40a80e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xacc80a0c8ac624866a4284210f2ac860257a610d4bb2a18095e948384281488888c21412243024c06806803e04c) h1bZ)
 (h1bU 0x61360504526176423454152130a856740321a42885e2559080c68f0a17869541230a3e187015018890c188284490620910d003e06b) h1bZ)))
 (h1bU 0xe0c40a2e68cea0d062a4cea6628844212ad0e84620442214ab43a11809108832caf086420442114b2bc2190091084350eac8462044181543ab211809106034f0ca864204414153c32a190091050314cea648204cca244b52a118811f28512d4a8460247ca0bd32ca1908102244f4cb28640240890bb54aa1188102184ed52a8460240860c352b9a1081331510d2b48642047c51434ad2190091f14384284484490890c807003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x75646035672765351414223109856741320a6f0866a1950c40aba8c179a5642103a6a2870150492112180a84460620a806203e06b) h1bZ)
 (h1bU 0x6c2a0c28ce4ead0eaa462884620f30ca864031a5304b3c2a18903b74852ed0a86204e3520cb42ba189038a4452ecb082604ea910bcc2b20990417244d12ea8620513c60cab43a190840c0c50ead28460314430e04a0320a24430610a40a80a403e12a) h1bZ)
 (h1bU 0x36746025025337511487164531240987654312068688a61d950c409522219786543021666582299d508c05229447a865421035e850629d590c8417d924897654201348e48661d9504c099f0e0689754312066c309e29950c481908a878965420314942899e2550c8412e06469785420313881899e6150c048de861a0520624430610a112819003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x32831b20292a23ab1990a10843ab4a1009df00c3822824818850c180a90488540910a803e02c) h1bZ)
 (h1bU 0x398282b219b3a9b3b122909098a04c33aa118850ba1112eca84621050c24c3ab2188142230312ace8642121c9444ab3a118844024930cae862051c090e01921112113025108c0a80e003e0ca) h1bZ))
 (h1bU 0x705326634265325713764141524300a87564231049d80a29d5908c4126502987564213048308a6195d0c84123421987654321046292261d950c84115a42897654321049252225d950c8412414291114180a90448610980e003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x40105652736173631543212408975640231b93206a159d0c086e4a219a67542301b92507015048a10a184290488608980e003e06b) h1bZ)
 (h1bU 0x60cea8aeca6c8c464a424288620114eca840271bf024d3ab218814b8c0514eac8246132a8444bab218904a585112eac846212da124c3b2a11884c948912eca846212a521490882c0544230308540910e003e0ea) h1bZ)
 (h1bU 0x60c80aec8a8ac06ca64a224862414ad0e84602ef702353aca1180bbc2430f52a84620ef061342cd219083b00c4eb15286402ec030d028a10a140a48460640a20a403e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x1aa83223b2b3ab118a1890904c2bb1892060a24530eca82065824704b3c2a09906071892f0ac86241814544c33a9810a6030c3806824828910c184290484890c095003e0ac) h1bZ)
 (h1bU 0x62475062064545654131323210a576940132abc886299650c40aa3121957a632410a8231308508903091822824905405806203e06b) h1bZ))))
 (h1bU 0x26531065275374665378426743240132109865743201144c81e2594c85004cb107896523140132c21e259484d004cb047896532140136c0a25d9490c403923089765423100e48a225d950c84039224897654321012a88a619d490c403913098675423100e44a2619d50c84039124986754321012a48a619d490c404f0b0986754231013c2a2619d50c8404f0a4897652431013c1c225d9508c404f068897654321013c19340540842904c08c203e267) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19dd941c805d5195450d0c8c84295da50c482cb221a765943120b124a256a1908c429f0c476a9541203a5a30708501911091822824905405806203e08b) h1bZ)
 (h1bU 0x3821b2a1b2bb2b239189118aa08054bab2118844ea0530eac84261126114c3ab2190844584312cea86421134a44888a0c0548242448610980e003e08a) h1bZ)
 (h1bU 0x154099815190dd15c9d4d04c8c484261d5908c05104819785643210606a0a5e1590c80550a8197685413205c290a5da1508c414ba4197a6540123622582255d90c804f014179658342106204a1e95a10c8413292179658413205be28a5d96108c41020a1785694213054c18a5961d08c40f3061c1140a284246088c0c80c803e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x300a83213b29a28a291189834c2ba1810de9842ed52a4628179c6134c529a0095e80c380a84490888a1124230302540910a803e06c) h1bZ)
 (h1bU 0x2b0232b2a1baa1393191a089908044bb2a18814d484350eca8642141180d4bab21900cfa45152eac8620521d10c533aa19084e428534eca862050f4a0e02a09242242844a0620980e003e0ca) h1bZ))
 (h1bU 0x14598145d4c14989d10d50c88d0441e61950c840ec501967854312038f10a5a1d50c804dec4197a56432103c0a069d960d0840efa28a9657423103bc88669d610c840ec92167a95431203ba309a69d50c804e90c16a759431203b818a295e508c40e6861c09222183024a0640a40a403e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x159c818d509d18d44d1048c8401a2569048c2dc7008a57641230b05806a1d590c842c15018976542130b3ec0644442860a1128228320510910e003e08b) h1bZ)
 (h1bU 0x32a4328123039aa3b1918a09a9083c352a01894a55410f4ca86421285444ab43a1900c01442f2d0a82461188a13cb42a0901c47282f2ad0824610009144b2ba0901c5a242cf4b08462104051602a11206183044a06406206803e10a) h1bZ)
 (h1bU 0x57260426756437554763243131120076a9543210703c02299d508c05a86028a675423106a1806a1d950c805a8502a8765432106a1405da62810c85c03209876543201652c0a61d950c84194b0198675423106fa89261d9508c4187222987654230161c88625d950c841be928896754321061c48a259d50c8058712191111218290490610a80e003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0xc60a8e8844ac46ac22a8426130eca864217f180cc3b2a1081e0024380a824818910c142250450640a10e003e04c) h1bZ)
 (h1bU 0x194149980915184d4910c484c2695d904c829d1448765a41320a904861a568d0842a38a89675a40123a8c2868449088309188284490888c107003e08b) h1bZ)))
 (h1bU 0x1b412b2a03a329b3b9a4209208919284c3b2a1188182c04b30f402846606904c3b2a118814aa0930eca846203a2814c3ab2118817584930cae842603de114c32ba190815884330cea86240601214c3b2a190817131130eca86420570c14c3b2a190812025130eca86420380924c3b2a19080d1245242243015088c0a80e003e1a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x63054027234661454121326350a875643210b52892814908890a180a824a0620980e003e02b) h1bZ)
 (h1bU 0x32b38a810b01a2a2b1918a21a9083c352a0190c7f5414f0ca86402e95144ab43a1900bce442f2d0a862410c8a13cb42a1081be4282f50ac82460f8891453ab20901c46242b14ce82640fe851602a11206183044a06406406403e10a) h1bZ)
 (h1bU 0x158159d140951d158e0dd90c488c4426159d0c80580424a85674213068c88a15da850c81b01c08a765420135f0606699d50c4819c1429a675431025ee506a1d950c481ac0e0a7685423105d431299e150c4090c0c198765431206462a2a1d5908c40fe0a4a78564310252e2865d61908c40f9064975864213061218a5d6190c04968861c0342241450608a412413003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0xca0c0a86ecac826a46424820d2eb0846217d4524b2bc21900df50d1822824828830c188244442620910d003e04c) h1bZ)
 (h1bU 0x40133aa1a30a318aaa08a919a1004d2b3891a048fc2152cae4268123e8444b2b9892044d92130cae26481152444c32b918a04a990312ace62481152284c2b38992044d89112ace642812a620c22602a0922228308508980e003e10a) h1bZ))
 (h1bU 0x650547546043652637567214332110976584312051a88a9d9610c841401c089756423014e261225d590804d3e9818a6754301245a506615d904c09408e068975420313a03099e6150c048ea8c167958432104d0291a255d080c4f60a269578430123d41a1a165d080c513862a0522228421610a412213003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1d581518dcc9098c904904c54261d590c842ed601a867543102b8c50661d590c482e99289865743102b20486824888a1089812844908c0c80e003e08b) h1bZ)
 (h1bU 0x2339b0298293aa419329098b12084b43aa10984a484550cea824612911144b3aa09814de28314eca64821074924c33aa1900be72434d2ea8620537860cbd329a10841d1514d0ea84602f9c50e01a2121224308520910c107003e10a) h1bZ)
 (h1bU 0xcaae820ec086aa8a6c6824c44620f0d2a86402fd620b3c52a1180bef64150eca86240fa98152b43a10983a14452ad0e86204f1110c53ab209183e6244f14ac86402fc854604a1120a18290490604a806403e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x7303052641645352412310c2141241441850c0940a483104c06806403e00d) h1bZ)
 (h1bU 0x746506047354653356241223108a76542310ada2930450292111182282460620a806103e02b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLRRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x364705056475647541213223109865743201a5d0862959d0c842b0922a987543102b183061e5950c482c58a2a895634201a7a2870250892110980a88460610a806803e0ab) h1bZ)
 (h1bU 0xc08ea688aca8c2a6ec24246a640152eac846210fe814c32ba109843984530eac864210c610c4b3aa190841329112cea86420ff0a14888a0c0541244460640920e003e0aa) h1bZ)
 (h1bU 0x65054702654863674237141323215098567432016018065d961084c17fa22a75684321051a8869d5a10c0857e1c0897564230157e605e9a15048c170142895764231040a506619d50c4817e8e0687954231058a311a1e5508c40e10c168759342105ba2a1a1d6508c41038a168579421305e6189a15e50c8415e061a1120a28424608a412413003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x620a0acac8c2a2864c484621806814848910c188244444620908d003e00c) h1bZ)
 (h1bU 0x329a2902a093b239b2108b1992844bab21908457c0530eca8462115e814c3ab2190847344512eca846211cca14908890a180a844a0620980e003e08a) h1bZ))
 (h1bU 0xc6504c2f08a40ae6628c8eca8026a240cf12a428605e11433c4a92098178448cf12a486205e1113b4c290a18178250ed30a482605e0923b4c29218817824512cea428605e05444b3a9209817814912cea486205e0514c3b290a181780d130eca482605e0324c3b2921881780c5a02a0421602940c80c103e188) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xd191954d19cd594d08448840225d95004cac9b089875641023b26c12a1d9504c0acc2448a75643120b304a300d0292112212282460604a80e003e08b) h1bZ)
 (h1bU 0x2029b383aaa1aa9ba409189120b04d2bb21809422c0914cea8420708701452bb20190c9ba1112ace8642125e1444abb2109843384512eca8264126142490882c0524230304540920e003e0ca) h1bZ)
 (h1bU 0x6436545376214732741515223140098765432016f380a61d950c841bce01987654132051310a61d9504c0944c41a87564312051288aa1d590c40944a21a8765421305e250aa1d950840d7894198756412305e248a61d590480d78921a0922218308508940c80e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x202b9322930b1a9210aa0985433aa19085ff48381280c828a10a181288460640a20e003e02c) h1bZ)
 (h1bU 0x159941c091d4c9d850c890d444269d950c4829794187a5641320a5e285ea559048c29306279a6542310a4818700d0890514181284460640920c803e08b) h1bZ)))
 (h1bU 0x22b3842ab3a01ba3212c4339109990883544aa189016cc4130eca862405af00cc3b2a189011b84530cea862403e210d433aa190815144950cea864203ad10d3ab42189016a381350ca86402588c0bd342a118816928934d0a8640258ca0cc33aa190815f1c14cf0a8624044c615343aa18900b818330eca86420554543d42b210980fc144f30ac862043cc50d4b42a11881250c934cea862404983154ac3218811090c342242450604a412413003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x46254572036374361241532108967541320b4a3821a9d508c06c18c18a95634210aa22a2a1d5900c4a8f8a17958640213aa018700c828910c1842844a0640a212203e0ab) h1bZ)
 (h1bU 0xac0a80a8e8a6cee8c42686242410f4ca842071d540c33d2a189046d4850ed4a862050f920ad43b1a1083a525114aec84620e64912bc4b210983cb0c4af12c842070ac30e08a0320a28310448510640b003e0ea) h1bZ)
 (h1bU 0x5064170366547675447352314232108596a013246a5882a1d9508c41956028a765423106a340a61d9508c418f42489756421304e908a25d590c8417d42198765432106508a261d950c840f822289675432106a0522259d50c841a794291114180a90488610980e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xe8c086acace62a84a426420f50ca864037d894344ba990a05f50c58228149088908580a82460610a80c803e04c) h1bZ)
 (h1bU 0x2b3903202ab1abbaa198a118a0904ac3501a10d11c4112eca8642139f02453b2a1890444c0312eac846213be124c3b2a1900c6f84352eac8264129912543b2a0118c2144334eca82407454a0d0890514181290490610980e003e10a) h1bZ))
 (h1bU 0x5405660545637237567421433121097856430214e2a0a5e1590840d3928197685430213e490a9da150804d1624187a65430124da581e56190c804e29447a586421033b0505e59610c8413292489657423104d62922595d080c5340a298567423014541926159d084c0f7862c0940a284216108c0c80c803e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x66375055614473542314232109875634102b850869e1590c482e12227a96534120b8450a269950c40ae10c18975634210b7c191e29590c842b7062a976543201adc1870250890514180a90490610980a803e0eb) h1bZ)
 (h1bU 0xa082ec08cae82c66ec64624482a114cea80462fc7044d2bb200994d5c0934cea804633528444ab3a189043185112ace8246134e114c3b2a10984c951112eca8264134542490882c0521230304540920e003e0ea) h1bZ)
 (h1bU 0x8c0ea0824a86c4eac4c6268a2414ead084260e79114c2b3a188139044314ace82460f689144ab3a1180bbf242f0d4a82460e1c31604a2120a143084a0510608b003e0aa) (h1bN (h1bN h1bZ
 (h1bU 0xce4aeca284a8086a28606421882844848a0c11482483804c05406203e00c) h1bZ)
 (h1bU 0x6050476572176515343422130a875643210a4a6069d5a5008c6a11218579640321a8430700d10909109812904485205407003e06b) h1bZ))))
 (h1bU 0xcea8c0a8a46f02e8606ea8a6624428c1512ca802463d63042b4ba00918f48830caf2820643d2113b2c4a11808f570152eac846023d18253cb2a19080f4511134ac802642d0c1454b2a08118b430312ad4806423cc923d32ca09180f32450b34c860243cc643b54aa10818f3182ead34864022d0343b2d4a11880b40c984284484484884a80b003e1c8) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x11c0d955181d5d91504c88c44829da1508c42cd1a09786540132ab66066195d0840eb61218695731240aae28a5619d008c69a0a19658732410ae619301510909106143045108c0a10d003e0cb) h1bZ)
 (h1bU 0x23b19402a28093a3b2a931a09890543b2a099042a6052d0ea82460f69113b44aa1180c53182ed50a82640ec051610a09222212844906409087003e08a) h1bZ)
 (h1bU 0x45617570653365574746231423210a87564321066180aa1d590c84197d04a87564320165d40a6159d08c4196c24986574312054508a6195d0c8417e421987654321065061261d950c481939829867543210638522619d50c4818314291114180a904888a0980e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xce04ec0e8aa8a48686c264210f2ac862417ae10d4bab1a0905eb44380a82490890c21422503024c05406203e04c) h1bZ)
 (h1bU 0x8caaa6d0e8a84cea4462462820130eac8460322a824c3ab21180d0aa0530cea86421294a44c33aa190842028930eac8642125c944c3ab2190846124930eac862410c4914888a108580a844848c0c80e003e0ea) h1bZ))
 (h1bU 0x1599161815011c9cd60dd884d0c4841e255908c05104248796542130446a0a9e1950c804fda2498756420313e688a5e9950c841111608967543102442505e61590c408f192889756421033b0485da615080c50b8c27698542013424305e61950c840f7864687954302141618a5a1d50c048f4061c0340a44450620920c20b003e1a9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xc0d40990d9159c9451054c84225d950c482e5d01a857632410b9489225d9504c0ae30e06978541230b80309ea1590c842dd0a87958640123b72187014848910c1842814a0640a212203e0cb) h1bZ)
 (h1bU 0xc6ea0a808ac8c6e6844824622ca112eac824612e70144bab209184b8a0930eac862412dd144c3ab2189044544512cea864212d8a44888a108580a90488608980e003e0aa) h1bZ)
 (h1bU 0x31aa813031339aa228a121899083c4ab218093939030ad2e68420e4a224d3b2a18813936034cb2e86420e49223543c9a090392244b14f286240e4851602a110c1482283085406406103e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xc60cca0c6aa8a8242644682112eac8604380a10d3cb2a1900e0248334cea84261810a14352ba118860414984284482888c11442223024c06806803e08c) h1bZ)
 (h1bU 0x1880c40955d98d514d058850c81e29950c842999829a85643201a666062559cd08429c922a597634201a7230704504921109882844425205407003e08b) h1bZ)))
 (h1bU 0x4300ab2432b02b92a391b9a32189118844b3aa1810993890f50ca86204629304c33aa118815248930eca842603c5214c3ab2118817e44930eac842605ad1142bd30992019534112eca84206650c0c53ab2098115224912eac8420653490c4bb2a019098e1c0f30ca864025c86443cb2a10189621850f2ca8420659460c4bab218091411510f2ac840622ec5143cab210818c814330aec8602436c344c33aa11809220c912aec8426034c314c2bb210819060c380681484860c214815003e2a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1195440d9d51d18d9490488c426995d0c842a5121a976542103af4306269590c842b70a89786543102a6a28700d0492112184284460608a806203e08b) h1bZ)
 (h1bU 0xa6e8cece4ca4a8c2442286a680152eac846031a70154bab21180c89a0530eac86241182114c3ab2190848684330eca8642104ca1490890c0544250448610980e003e0aa) h1bZ)
 (h1bU 0x17673425463671853746503421201097685431206d890a5da150c409b624169785432106c4491659e10c4815b922596784310256e485e255908c41898a478956431205ae289e25590c4096b8a1c4144244444610a40e007003e109) (h1bN (h1bN h1bZ
 (h1bU 0x1a82832b21b0a92211899084c3b29a1085fbc10ad34e804637d03144bb2a0901de50c340641450848c0940a44460640940c803e06c) h1bZ)
 (h1bU 0x1239a8b13b223ab32980a9a119083b4c298a10517610cf12a8462145d8144b3a899205171a130eca4826145c62640b0108540a242824c05406203e08a) h1bZ))
 (h1bU 0x62504565745620736347341123210a79854320156348229d590c4815850276859423014ab091e59610c84157ac0a968542130556909ea1650840cfa12167a95432104843119ea550c049130c1859674230155c192a255d0c04956861c0322228304460640a40a203e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x54146564213326321542631009876543210bbec12a1d590c806eea24a865743201ba888629d94d0842ee9448a67534210ba850b0150190914214290490620980e003e0ab) h1bZ)
 (h1bU 0xaca0a8a6ce4e8ced0468226842130cae826053a610c533aa091842428514cea82407278a0d43b2a09814ea1c12d4ea684212846443cb2a09184301854f2ac842610345152b3c219083af0c52d0ea82604e6430e02a11242222814a08a0c213003e12a) h1bZ)
 (h1bU 0xac88e6a0c64ed0ea84826a2642112eac8460305a80cd3b2a109840428534eca8620501ca0c4bab209814141c12f4ca842610446143cab1a1083d71514d2ae82460f1c5152b43a19083ba0c52cf0a8260504030e0292112212308502940c213003e12a) (h1bN (h1bN h1bZ
 (h1bU 0x607374653152442513210a678523041c2218aa19d48c05307861c2140641448848c0940a44450620980d003e04d) h1bZ)
 (h1bU 0x1d1941411855194c59490c88c42a59d50840ea6a419a76541203aea3066295908c429d8a47986541302aba2870450192111182282460620a806203e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLLRR : E19B.Tree :=
  h1bN h1bTLLRRL (h1bU 0x653016556847809265437287344122310987654312011340a61d950c40844d0198675431200ed10a619d50c4083b4416a97540132110982a19d50c8402a242a8675432010a8906a195d0c84040a22a86574320110288615a9c4810c439a0798564231010c611e61950c4803c98279865431020f2606a195d08c4028924a86574312006e48aa195d0c4081b921897654302110a3825a9d508c40420c496a75431200b230a5a9d50c4082c8c1a7956432100942925e9590c480210a297a56431020842869d6190c84026068a67584321008c19299d610c4801a062a67584310206818702488860c214815003e367) h1bTLLRRR

set_option maxRecDepth 100000 in
private def h1bTLLR : E19B.Tree :=
  h1bN h1bTLLRL (h1bU 0xc339bb28c42392983b29340ba2920a0190854bb29908202d640ed30a286400ad883b4c2a099002b610ed30a862400ad823b4c2a190802b604cf12a2864009d1833c4aa0990027450cf12a8624009d1233c4aa1908027444ed30a2864009c983b4c2a0990027250ed30a8624009c923b4c2a1908027244ed52a642080b4704c3b28a19002b1a130eca826400ac644c3b2a189002b18930eca864200ac6144b3a8a19002716112cea8264009c5444b3aa189002714912cea8642009c514c3b28a1900270e130eca8264009c344c3b2a18900270c930eca8642009c31680a810852098103e346) h1bTLLRR

set_option maxRecDepth 100000 in
private def h1bTLL : E19B.Tree :=
  h1bN h1bTLLL (h1bU 0x2b3a1b9ab4023289023b3b2c2418a9089184c3b2a1908018c0530eca8640206300cd342a19080179410f2ac8624005a4143cab218810169030d2ae84620056124bc2b209900148452f0ac8260405210bb52c2118801768152eca826400598154bb2a098101660352cea8642005524543b2a189001448550eca8620405120c3cb2a18108132c1350ca84620040a24d43aa099000d285350ea82604034a0cd42ba118801224934eb082640044914d3ac2098101124352eac8064204c703453aa1908012190cf50a862400446133d42a1881011182f14ac86420040543452ba189000d144d14ae8620403450b52c4a190800f0d0eb5308462003c324c3b2a190800e0c530eca8640203830d088a0a111819003e406) h1bTLLR

set_option maxRecDepth 100000 in
private def h1bTLRLLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x65650540536456324313142120a679543120af8922295a5048c2ac1227865a43201a5848699e550c842bd8c18596743021aee28700c908850a188282448620a207003e0ab) h1bZ)
 (h1bU 0x339a3b032b2a02a38aaa118909184d3b2a09903ec6054ceb084621061114ac33a1180c19442eb4d084602fa4523b4c2a09814081430cf4a82640eac31610a0920a14288488504980d003e0ca) (h1bN h1bZ
 (h1bU 0x180c159188551144c848c19e2950c0870944297a8534201c24a12259690c04b09121c0344244424610941111822883045806803e06d) h1bZ))
 (h1bU 0x1d0585c1188c1599509d548cd084425e194d084163601697853421058b1119e254d0084eb441a79583412058a88aa1d64d0804eb2216a9854312058850a69e14d0805011416a9584312058248a69d610c8055d12179a85432105823119ea150c0855d0c179a58432105882919e960d0085010a1a1120a18304510940c806803e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x650540576314463342113226509876532401bbc912a19d50c842d72428975643201bba4a28149089109180a88460610a80e003e06b) h1bZ)
 (h1bU 0x328b81b312831a12a121a289908453ab219084a3a0514eac86420fa680c32bd2190841c843512ca8642128d41544b2a19083e95032acf46842107110acc539a10841c282d134e8642107060e04921121842503084c05406203e10a) h1bZ))
 (h1bU 0xa0ac66ae8c0cea88c4f06e4842642212f0ac8624054e10cc33aa189019960530eca860245ad80cabc3218901904454cf0a8602456510cabb50902199738130eca86420458c24bc32a18090bb30312cea84620460a23cb42a10981452852ed0a862042f0a0cc3b2a18901981c12cf0a864204bc624b3c2a18811111832d0ae684204e054434aba19081141492d0ae862042e450cb2c3a118810f0c92ad0e8426050c314b2c3a18810b10c3812844828a0a412413003e288) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x620540676435361347523114209876543210b5f81261d5908c42d4a249875643201b2088680c828a10a181290490610980e003e06b) h1bZ)
 (h1bU 0x3182a02b1a1ba89b890a92109a304c2bb20109c8a48312eca84621138c244ab3a190848325112ace8462122092501921112113025108c0a80e003e08a) h1bZ)
 (h1bU 0x25376715154546205364640132231098765431206a6c1261d950c841b230289675432106da29261d94d0841b6864c8160210a81450504980c203e089) (h1bN (h1bN h1bZ
 (h1bU 0xcc8026ca8caa486624a842184281484890c11412283024c06806103e00c) h1bZ)
 (h1bU 0x3b2a212133b21aba918298989008543b2a1188519149530ac864213d05154c2b21900cf414330cea86421464343cac3211884f40c4f2b0c846033d030e20a1124222304510940e013003e0ca) h1bZ)))
 (h1bU 0x22bc3083a9333a1a9a0a2a31118990803b452a118810de0134aec82406413014d2bb209180d1c0350eca8402641282543b2a11880d1a0330aec842604322144b3aa180910a88312cae802464118444b2ba18900d160352cae8642043114542b3a098110a44314eca82640430c24d3ab2009910a30322218290488540910e003e1a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1914d911d095498944d0c4840225d590c482cdb049876543210aec9122995d08c42cd1248a65743120b3048700d0290912218290444620a80e003e08b) h1bZ)
 (h1bU 0x302a2139b2a392a8bb1890a992004c3b2a190844945130eca846211591244b3aa190845625112cea84621124924848910c180a90484608a80e003e08a) h1bZ)
 (h1bU 0x50745054745623566873312421310879654301264b0a29e19508c419c284a76854320166c91299e150c409792418796543201658581e9a150c085751426a7854301244250629d590c084f01227a85643012590485e299508c059b8a487a65420315bc28a61d9508c055c86498765420313f018a61d950804cfb861c0541240c506108c0c80c803e1c9) (h1bN (h1bN h1bZ
 (h1bU 0xcc2aac08ac8a8468644622152eca684037c120bc32ca18095ee0c381248442850c2141230302540920c803e04c) h1bZ)
 (h1bU 0xc40ac08b0e6a6c4e2a86a224648130cea8640342e10d43b2a19084f531134eca86421394c154bb2a1900c8525112eac826411e091602a09242243015088c0a80e003e0aa) h1bZ))
 (h1bU 0x18dc8150149990ddd14d9d144c844825e1950c4091c60169785420133a31069e5610840ce8a219a6754302146e50a6995d0c8051792486a754302145e30a1a95d0c8051b8a4a1124211310510910c087003e0e9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x720505416371673136434221509876543210b5b4066195d0c40abfa218a67543102b3a507024888a108981290490610980e003e06b) h1bZ)
 (h1bU 0x60ca2a8e082cc8e6a82a4466420b2d0e8640303e10c4bb29a0904c060512eca6842106d80d2c3b1a0903dc4454d0ea68402f0910b4bd2a1900bd3282ed12a8640328460c3d2b218904bf1450f4ac86402ef450e10a09222212844906409407003e12a) h1bZ)
 (h1bU 0x312301882bb22b129a9892219082b3cc1a1083a5882caf1286420e9610cc52b1a1083a4505314ac68420e8d40cbb45219083a2443134ca86420e90c144d32a19083a3302f2d5068420e88a0e10a11211822482603405406203e10a) (h1bN (h1bN h1bZ
 (h1bU 0xeac0a8ca6cea2864842642130cea6082581d223d432a1900e052510f2ac8420780c50bcc32a1018e020c58228149088309180a82460610a80c803e08c) h1bZ)
 (h1bU 0x198cd1818c5521d50c8491484261d94c5082abd04a769543120aaa90656a1900c4aa40c196a5742130aac28b014888a108584284460640a106403e08b) h1bZ))))
 (h1bU 0x115d86018dd60d1d8920c95161048c48402965d90c8404c7009a5671204310f8126959c4900c43e029a5671243010f80565e28050c84ad20a85764302109b412a15d90c80426d02a85764321009b406619d50c84049424986754312012508a619d50c4084942198675430210d8c12619d50c8043630298675432100d8c06a1d950c8404ba84a87654312012ea0aa1d950c4084ba819867543210128512619d50c4804a1429867543102128506615d8d084047928a86754321008e492a19d50c48023922a86754310208e486444504908c0c80e003e307) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x55367535564643342142112009876542310b27812a195d04c82c92248a76542031b2250a8449088308980a884a0610980e003e06b) h1bZ)
 (h1bU 0x3220b0290298aa4139a8919b12084c33aa19083de8454cf0a86402f7d145433aa1180c4328350cea84621044915433aa1180bf72430d2ea846030f060cb43aa11883f61452d0ea846030bc50e01a0924224310508908c407003e10a) h1bZ)
 (h1bU 0x15814814d9261d60c5c98508cd0841e619508c057b481a8756432104e6c066159d0c8417da218a5764321060650a295d90c8415094198657423106103821da550c480e38c2786954321037a3062595d04c81538a279658432103aa285a165d0c841528687859641230478189a165d0c840ff861c0542222430510940c812403e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xa602a0c2c6e82a486c846421812884828830a1812904906109087003e00c) h1bZ)
 (h1bU 0xaca4ace08a6f0cce868422846212cf0a864033fe2253cb2a1900cf92c112cea68042f5ca144b3a9a00941a28330cae68241284914c32b9a00941b2434f2ac684213f8524352b9a0093f41434f0ca68420e943253c329a09041c0c52f0ca68024e4830e01a2120a143044908c0c40d003e16a) h1bZ))
 (h1bU 0xace40c6270cacea8608e4ca8826a4420d2f0a248606b1483c34a918a018f508f0d2a4682063d414b43a90a181ac2910f2ca6428063ca243cb29920818f2852f0ca64820688524bc32990a01a2144f2d0a46820688323cb42918a01a20c5c02604214828a0c093003e148) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x959180d5dc9d94d4505088c422595d0c482c2c228a56743102af8485e2694d0482c60c2768a534201ad43062a5950c842a00a28796543201a4c28700d0892111181288460610a806803e0cb) h1bZ)
 (h1bU 0x32ab02a281333a1b991892120988533ac20901bf544330eca82407278a0c4bab2098149d1c12d0ea86420f94645343aa091844b1854d2ae86240eb8514c3b2a09903e60c530eca82604e8030e0890311218302508940c812803e10a) h1bZ)
 (h1bU 0x195cd0d19d4c9590449d84914c84021e5a80490dbdb2098675423106e8c2225d950c805ba30498765432106dea2261d950840dbaa81985674321050e8a26195d08c41982249867542103678886259d508c05b794489675412306ea50a2559d0c80598128896574230150e49225d95048c19e122c0540642448860940c80e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xce0202688ca868244caa642180688482890c09482443024a05207003e00c) h1bZ)
 (h1bU 0x19dd004d00498d5050d588d4842a559d040ca9bb01a697542310a6631301504911141482484486089806103e04b) h1bZ)))
 (h1bU 0xa4ea02c60ce8aec4ce6308662884421512ac864205c23042b4ba11880c08850ad2e8460230220c32bca19080c08450caf28640230210bab44a190817070152eac846203018154bab211808c06034f2ca864203014153cb2a19008c0503134ac864204d0c144d2b21900934302f4ad28642042c913d2b4a190090b242eb52c8462042c613ad4b2118090b182ead34864204d0313ab4d219009340c384284484490890a80b003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x11954dd8909d1584c88d05440261d9508c06d45028967543210b444a244441860c0542250444640a20e003e04b) h1bZ)
 (h1bU 0x6c8ea06c0ca4ec8e6aa8462422812f0ca842611e5414bc2b21081c724430f2ca862411dcb044b3aa09903d128512eca86204e60a0bcc2b20901bb72430f2ca862411706134bac21180c0f0c8cf12a8240714430e04a1120628422620920c20b003e12a) h1bZ)
 (h1bU 0x65325347314505644527610462231097685312406a68c219e5484d01ab22479685321406ae4c1a5e148c501ac928769853214069c2c19e6148c501a90a8d0150210b014906106086203e0c9) (h1bN (h1bN h1bZ
 (h1bU 0x3aba2b031b2a89a121091884c3ab1a0905ea5032f0ac682417c050cb2c3a1900de40c382280c828a109182242460640940c803e06c) h1bZ)
 (h1bU 0x2c32239b22a3933ab101099908084c3b2a190850d150f50ac842612b0513cc2b2188149914352d0a846213cc324d33aa18904f40c552d0a8620533430e20a1121228302520920e013003e0ca) h1bZ))
 (h1bU 0x5506206456473473552741233121097865430124faa065d9610c408f8a2187a56423014f4582259d508c053294479586421304f0509e55a10c480e4122976854302140c309e5a150c048f60c19657843021452189a561d0c048f3861c0540624430610940c80a403e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x180c8115d99485904d5091484c225d950c482d7b04a876542310bb091225d5908c42b89248975643021b2248700d0290914214282460640a40e003e08b) h1bZ)
 (h1bU 0xce0cc8ea0a8a870ec6862446224130eca864210ee20d43b2a11883f54830cf4a86403344d04bd2b209903d030330eac84620f9c90d34aba09184c01454d2ae86420fb450cac33a11884d70c94f0ac86420f8c30e02a21212143045108c0a10d003e12a) h1bZ)
 (h1bU 0xe0c0e86ce4ae626c862a8a844212f0ac86240f6210d43b2a09903d8482f34ac86420e6cc0cd3ab210983cd2430f4ca82460f3460d43ab190a03dc0c530eca86420f6830e10a05222223045048a0a80b003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0xa6c246a8c8ca048c8a266421a02a0421602941141882603045106403e00c) h1bZ)
 (h1bU 0x67555734561316132132424009867541320acf40a619d50c842b31289867543120aca48a44441860c0548242448610a80e003e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRLLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x15181991551dd8c50c948c484225d58c9042b0c248a96543012a5e605da6150c806c18c1975a640132b0c18700d10905121842844a0510910b003e08b) h1bZ)
 (h1bU 0xac0a80ac68aca8ec668242446210ed2a864030d220cbb52a091842648530cae84260f891143b52a180943334114cae824610ac912b4c3a1180ba3148f14ca84206f5450e04a2120a143015205106407003e0ea) (h1bN h1bZ
 (h1bU 0x3032a9209b0aa199108604a0320a28428610a41212213084c06406403e00e) h1bZ))
 (h1bU 0x5327875640463456368743121521079856432015cf092a19d508c057524498765431025d6906a1d590c841542249875643012592885e6195084c17414289765431025d250625d590c4816c12289756431025324861a5d50c481750c2879564321058c2a21e595080c5540a2c0544240c48610a40c207003e189) (h1bN (h1bN h1bZ
 (h1bU 0x641236645102635053214314209786514320bc418b40540842c05242243084c0608a803e02b) h1bZ)
 (h1bU 0xa068ce0c2a2ee484ec42468862a114eca80463277044d3ab200994efc0914eac804631068444bab2189042085112eac8264134a1244bb2a091849849112eca8246134522490882c0541230308540910e003e0ea) h1bZ))
 (h1bU 0xca86eca6e80a84b0ec6c46e2442628114eca8204657f04453b2a009195fc0912eca820466a3012b3cd021909a7a4114cea82046662844533aa0091998a0912eca862405621444bb2a099015884912eca842606121144b3aa099016651112cea862405994244b3aa190819a50530cea862405b5244c33aa099016d48930cea82640518944c33aa189014624920628301460640a10e003e208) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x141194ddc9949cc8d51850c84261d5904c82d82249876543102b3250625d5908c42d79248975642103b5848700d0890511218302510940c80e003e08b) h1bZ)
 (h1bU 0x2b921823aaa1b43b0a2909b19084bc2b210984924452f0ca82641244b04c3b2a188143628312eac82641208914c3ab21900c7124330eca86241244704bc32a09814361830f2ac86241208514bc2b21180c711432cf0a68402f7c344bb4299200bdf0c930eca86402e3430e01a1121221430608a212819003e18a) h1bZ)
 (h1bU 0x1409e05d18e14c9494595d0c8450c02561e8108c5b8e208a67540321517822299d50048d9fe048a6754021351380a299d50084dbad0889576431204ff0a2259d504c8141c2489576412305f908a61d950c841aea8898765432106bea0a61d950c48166a2898765431205d889261d950c4816622292110580a50308508980e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xc60a8caec8caa6482824246130eca864217fd80cc33aa18095fe243812814818910c148242450610a80e003e04c) h1bZ)
 (h1bU 0x555d81d01d54d918d085088c42255d900c4a92941a597643201a3e307015088a1085882844906085806403e04b) h1bZ)))
 (h1bU 0xe02a0e4ca8e08ac2c6e904a68646242134d0a860424f2504c3b2a118811690530eca8460245a40cc3b2a118810584530eca8460241610cd33aa190814f60534cea8640253d80d4b2ba190811b44552cae8640246d10cd33aa118814e28534cea84602538a0d4bb2a19081491c10d2ea8642044c61434baa190091318350eca846204cc523d42b219080a8144f50ac864022a050c3acb219081370d152b0c846204743154ac32118091d0c382282450520910c413003e288) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x36245606565752524311413208965742301a42c061a5d500c86af2815968743210a965070850890511210a42450610980d003e06b) h1bZ)
 (h1bU 0xc4ac810a08a64ecec886a24622410f2ac862411acb04d3b2a190843828534eca86402fe0a0d4b2ba09813ad2432f4ca84621190615433aa1180bbb0c930eca86204e3c30e04a2112211308502940c20b003e0ea) h1bZ)
 (h1bU 0x18c15119d414dd8dd0899c8550c84426195d08c41a360198657432105fe88a6195d0c80552221a765843021674701ea194c90419118489756423104d8606255d90c8416f141985764230165e381a25d5048c1638c267985432103a8305a255d084c16f8a2678594321057c2859d6250c8416e86868579412304861899d6250c84108861a0522228424610a412213003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0x8cecaa08ae6a642482286414d0ae682417c110b43d29a0815f30c382288442848c11412503024a0640b003e04c) h1bZ)
 (h1bU 0x2b2ba022939ba93a199208918b044bb2a1900d128892f0d40428744d9054bb29a1084f945152eca8640321110cd3ab21180d0124914eac86420ff891602a03222182844a0640a40e003e0ca) h1bZ))
 (h1bU 0x506437627156756245453214313200a8567421304bf80a699d508c412f50489567423104af0926195d0c84129c21986754312049090a25d950c8412e98892112180a84460540910e003e0c9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1411d8d95d950e148504c8c8402699d508c06cd6029a67542301ae340a61d5908c42e94248957641230acb08a48441602a1128228310510980e003e08b) h1bZ)
 (h1bU 0x3b03322b82a329a39aa1891188904b3c2a1180cbc88350cea862412f9214b3d2a18094c93412f4ca82641320c14c3ab218814b02434d2ae846212d0524ac33a19084ba0d130eca8620500030e04a21222113085028c0a20d003e10a) h1bZ)
 (h1bU 0xc6c4ea0e66c80a8cae84a226284134eca86420ec5814abb4218813bc442f52ca86420f34c142cb3a1180bcb1430cf2a86402f3034604a11242112884a0504980c403e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x6c8e6c0c6ca624a8a8244212f0ac8204780cc0cc2b3a0118e032452cf0a8620580c644ab3c211886030c9842824828830a184284484884a80b003e08c) h1bZ)
 (h1bU 0x566015036154764145323422109785642301a86886619d504c82af9449857642103aaa4865a15d0c482ad0a89786543120abc2870150892110612310508920c107003e0ab) h1bZ))))
 (h1bU 0xc2804ac60e28ecaac6f08e66a482421314ac8460232e303cb42a18900ca8850ed2a860422f620cc33aa18900ac84530aec8604229a10d4bb2a19080c950352eac846203011254bb2a19080bf44334eca86420320c0cd3ab211880c724914eac8640231890c3b52a10980c51850ed2a8620431060bc2cb211880c30c90eb4c84260308313c2cb218810c10c384284484604920a80b003e208) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x604544565474615132125332009867541320b2f40a259d50c842bc1288967543210aca48a44441860c0541250448640a20e003e06b) h1bZ)
 (h1bU 0x8ae4c6eace428ac26262a48640150eac8460316301543b2a1900c57a0530eac8624115a114c3ab2190845584330cea86421150a14888a0c0548248448610980e003e0aa) h1bZ)
 (h1bU 0x1858109945c1510dd61c8d50c8c484261d950c80530c218796542310630a065e159084c156222a8765432014a28861e5950c8418b160796854123062850a259d508c410c1418a7564123039248a29d5908c04df121879654320148a305e5a14c9041528649876543120460189e5a1508c4114861c0942241450620920c20b003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xc2020282caa8a8644c6a6420cf0b2806437a6123b54aa09185e918580a80c90890c41442443084885087003e04c) h1bZ)
 (h1bU 0x2b1aaa3b3890b2b9192188921804c3b2a1908508c0550eca8642123111543b2a1900ceb44330eca86241388a14c3b2a19084fa25130eca862411009150190912218304510940c80e003e0ca) h1bZ))
 (h1bU 0x1540e1015d0dd95d8dd8d0c4884482a1d950c048f9a8198675423013e4912619d50840cf8a4187a65423013e0582255d90c084e614289576421033a6505e55a10c480f712287659430213d42a26195d080c4f28a276589432013de1921d659080c4f3862c05442244216108c0c20d003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1d18c14190919d0c8c5505484c1e6194c4902e1482a957632410b7e891e9a150c086e09417895640132b7228629a550c482dd0687869542310a9018700d088890c188288484610910d003e0cb) h1bZ)
 (h1bU 0x31ba82a13b23b21b1a90a1908a803b452a1900caae0150eca8624129680cc33aa1018c6160930eca84603115814c2b3a11884a824930eac8406329c914848850c148248442620a80e003e0ca) h1bZ)
 (h1bU 0x283a01330aab20092993089a1a103542ca1900b86242f152a84620e1861342cd211883850c4eb15286402e1430d028a10a140a44460640a40a403e08a) (h1bN (h1bN h1bZ
 (h1bU 0xa8ae8a2cc88a42060866442180a80cc0860c81482483085405406403e00c) h1bZ)
 (h1bU 0x3476335605476161255234210a975640321a968869e15904c82a30a19a58634210a821a3015088830c1822884a0640910c403e06b) h1bZ)))
 (h1bU 0xa02e0ec68c0a8ec46ae904a648c2462130eca8642063b024c33aa118818d88930cea8620462e20cc3b2a118098750930eac84062621414c32ba190813e45130cae846203a1124c32ba109814a44514cea864024fca44533aa11808ea28914cae860245dc944532ba118096024940a44430602940c80e003e188) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1d0140d191589c98914c4c54842a19d50c806c02418976542031b5838261d9508c06d50c19875631240b1428a61d94d0482ab8689867542310a521930150890914210b045108c0c814203e0cb) h1bZ)
 (h1bU 0x282ab382a33392391909a218908543ab2190844f44530eca824070c8a0cc3b2a18904831c14d0ea82406fb460d34aba19083d21454d2ae84206ecc50cabc3192083a20c94af0c84602e0c30e0190910a18304510940c812803e10a) h1bZ)
 (h1bU 0x65237654475655247613411322300a8765432106cb809661e80508db25209a7654320162d41269d950c80526502987564321063709261d590c48127c22987564321055508661d950c481b1a4289765432104f649225d950c8412e92292112180a84460620a80e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x3202a39931b299328a8909a0542bb1a1085f925180a80c888890c148248448608a80e003e02c) h1bZ)
 (h1bU 0xc26aa8ec48e6a02a8a4082662c4112eca2684144d883c4b28921851461130eca6842145c38640b0108540a22282490610a803e06a) h1bZ))
 (h1bU 0x15d5c0995a10858dd0e150c484c902619d50c84148c44a85674213052488a5da1504c81451a08a76542013446606a15d90c0853992298567421034c0486a1d95084c1460e0a76854231048a312a19d50c409098c198765431203c62a2a1d9508c40f00a4a78654310236c2865da1508c413886497685420314d818a5da150804d2b061c0342241430608a412415003e1e9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56644554635273131040253210a796543210b6219225d590c482d88629876543102b6e18700d04941141a0282460640940c803e06b) h1bZ)
 (h1bU 0x323882182932b233891a910aa0984c3b2a19084e7c1130eca8642139700c4bb2a190848085112eca864031c210d43b2a1018c3548314eac8402726c90d0490514181284460640a40e003e0ca) h1bZ)
 (h1bU 0xaacce8a08e8ce6a6c86244622410cf4a84260ff0d053cab209813b530330eac82406fe090d34aba19083fb1454d2ae86402fac50cac33a11883f30c92d0ae84602f8c30e01a21212143045108c0a10d003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x1511811590494cc854c84161e59080c708062c2140a40c44850a0924224310504980d003e02d) h1bZ)
 (h1bU 0x18c1501858d1d85150484c88d42a1d58d0842b92288a76543210ae25128149089109180a824a0620980e003e04b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRLL : E19B.Tree :=
  h1bN h1bTLRLLL (h1bU 0x5483645754076302746865387413221106a895432100c18825da150c4082fe0197856432100a70a25e1590c0481c421a6785423100b691259e150c8042d241a7856423100ac8925e159084c021a2297856432010788865d5a10c8402f1c0a7685432010ae681a29d5084c0211826897542130060605a1e550c4802e94879685401230b8505a61d50c48022928897564213009048a29d590408c1f92176a85423100b23119e61508c402c0c176985413200aa291e2595048c01e8a2579864023107628682490884c414407003e2e7) h1bTLRLLR

set_option maxRecDepth 100000 in
private def h1bTLRLRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x17105672347564643234512109867542301abd0861a5d50c40ac18c1975a640132a461870451090511180a844a0520910b003e06b) h1bZ)
 (h1bU 0xe6c0e40a882ad0e8a684ca62624130cea824610a9814b43aa0918429444d14ea84260eccc13b4c2a1900c12182eb14c64802e8c32610a0922221284490540908b003e0aa) (h1bN h1bZ
 (h1bU 0x15c98d8c890d44d85449026159cd00870a928c0940644442860c0948248442610a80e003e02d) h1bZ))
 (h1bU 0x653705636520543726847142243110a9758430215a7301e29950c84168c84786954302157d1099e6150c80569b209a856431205a2c0a9a1650c8055f2246a759431025784861ea550c0495e0c178695431025a41a1a1ea50c40957061c03422182884a0640a20a203e149) (h1bN (h1bN h1bZ
 (h1bU 0x194dd194988d59150488d0440261d950c842ed5049867534210ba8522619d508c42c39449867543102b30506a195d08c42bb124a865743102b8e48700c888850c1812844a08a0c80e003e0cb) h1bZ)
 (h1bU 0xac0a80eaf0cc68e8a686244622412cf0a864213a6214b3d2a19084f03412f4ac86205370c0cc3ab2099040224530eac824070e090d34aba098147b1434d0ae84620fc8324bab4218904060c54ceb08460308c30e01a21212143045048c0a40d003e12a) h1bZ))
 (h1bU 0xf0ae2cc0a808e6ac90470a248426642130eca8624064e20bd432a10189a04c130cea8642053d225433aa190094d48330cae84620665125432ba190096b4430af4c28604678d03cc2b2109819d304f30ca86024650c0c53ab2109814f24514cae860423c490c4bb2a188119c1c0f12ca846205906243cb2a109816918512eca8602458c60bc4ab211881161490f2ac842604c45144bab2180911514330aec862404e03444abb211880e20c930aec842604ac314c33aa18090e10c380a82488860c214815003e2c8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x630305471734325152424531608967543210b0850b014848910c180a884a0640920e003e02b) h1bZ)
 (h1bU 0x2322a9b38b230baa112988992004c3b2a1908491c0330eac82641239124c3b2a1018c8b44330eca862050d4a0c4bab2118848024912eac842071c090d0890511218302510940c80e003e0ca) h1bZ)
 (h1bU 0x216430147656263546345503241120697851432069cc41a1e548d041a930869785143206ccc0a61d9508c41b6a3098765432106dc88a61d950c841b98b0c8160210a812824906106803e0c9) (h1bN (h1bN h1bZ
 (h1bU 0x338302b0a21a192922889904bc2b1a0905fdc02ead34682417b03153b4a9a100de80c344241444850c0944250448604a40b003e06c) h1bZ)
 (h1bU 0x18c99411818d5195485050cc8429d5a5004ca90a2186a5943102a3e28708501911091822824904c06806203e04b) h1bZ)))
 (h1bU 0x102a0ac2c6ea8a8c4ee850ec864462214b0d2864204b6a044abb219080c7a0512aec8640231e80cbb42a11880e28852ed0a8460238a20bc2cb2190812d5414b2ce8642031d4152cb3a19008c75034ceb08462038911533ac211808e2442f0d4a84620478a13c352a118091e282f0cb2846203f0913c32ca11808fc2434d12a846203f0615344aa11808fc1832d0b484620478514b42d2118091e14381248428620920c207003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x63235743426613154154223009876543210b3e49242448860c0548242450608a80e003e02b) h1bZ)
 (h1bU 0xa6e2c6ec8428a64ca844a28620150eca864211a701543b2a1900c68a0530cae86241126114c3ab2190846384330cea86421134a14888a0c0542248460640920e003e0aa) h1bZ)
 (h1bU 0x604305405626716157426152321430987654320168580a61d950c841a160198756431205fb08a61d590c4097ec21a86754132067e90aa19d504c099fa41a8765413205de60aa1d9504c09779819a6754231059c48a699d508c0567121a11242223045108c0a80e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x8a60ac2ae86ac864264482114eca682057b4944bb42988215f20c580a80c888890c182290490608a80a103e04c) h1bZ)
 (h1bU 0xae8a6aecca8ac866c2640802424152eca68241434c43d4b2a19084f13030ad52864213d0323b2cd218904f40c50cb528624133430e10a0930214320504920a80b003e0aa) h1bZ))
 (h1bU 0x616042638705445718725543213210897564230146d092a1d590c84125224a78564301248e8861e5950c80527160698754203149a50a29d950c0491214189765430213b448a25d950840cdb921869754312048a309da2550c8411e8647968542031472189a5e150c0491b861c0544240c48610940c20b003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x101d88d9518c8d1544c54890402a59d50c40ae3e02a967543102b9141225d590c482e2c289857642310af109248441602a1124230310540910e003e08b) h1bZ)
 (h1bU 0x3182a1bb0232a9babb22890991084b43aa1081cc788350cae8240731d10cd33aa09184b028530eac648032d09244b2ba189046d2454f0ca684032d064534baa099046d1850d4ae842612c051602a2121214308520910c087003e10a) h1bZ)
 (h1bU 0xe0c04cae688ec2ac6a8466242a130eac82460eaa10d3c32a19083b74832f4ca82640ed8c0d433aa11883ad2832f4ac82640ec450d2bc3211883a40c94f0ac86420e7830e02a21212243045108c0910d003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x80acaa464c66842a42c628150cae824618251144bb2a1018e09285812844828830c180a884a0640920e003e04c) h1bZ)
 (h1bU 0x65063157306445543242132108a96534210a7c609e69590c8069f181a956834120ab0489d66190c40aac0c1765a934210ab8192824888a1085882844848a0a40b003e0ab) h1bZ))))
 (h1bU 0x18150dd6610619149d4d9d8dd04884c8401da6150c84051f009a5671320411580a6959c4c90045601a96571230411540aa595c48d00455017698a04321142c82619d500c843730889765430210dcc1261d950c80437b0298765432100dec0661d950c8404ba8898765421300f8a0a61d950840c3e28198567432100ca8a26195d08c404922498675421300bc88a619d50840c2f221896754231012e512259d5048c03e14289675412030f85062559d0c8404912889657423100ca49225d95048c02f12289765412030bc48642448860940c80e003e307) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x677660520156554514343232109876543210aee606259d4d08429f148a695732410a7c29308502911111822824504c06806103e06b) h1bZ)
 (h1bU 0x431b902a1a0bb23ab21b2a890904c33aa09903f86052cf0a84260e79113b54aa1180c4b182ed30a82640e8451604a21222212904906109087003e08a) h1bZ)
 (h1bU 0x41656106426035573724523342110978653421062180a5e194d08058860168975342103bf109a25d4d0804efc41a9857342103be88aa615cd0804efa219a7654321054a50a69d950c805529418a7563421058248a29d58d08056092197a653421058230a5e994d0805608c187a564321054a28a1e9590c805528a1a1121218304510940c806803e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x2b02832321a98a1a919210884c3b29a100de6502cf12a8642179060c3acb1a0905e70c580a8249089108584244460608a80a803e06c) h1bZ)
 (h1bU 0x33ab1a82a318b389a0a10a111a844bb2a1188503c0530cea8642140e814c3b2992084f844930eca846212711144b3a9a1084f825112cea86421270914888890c180a90490610a80e003e0ca) h1bZ))
 (h1bU 0x5941d498d5498119d14d0c84d084229d950c480ebd02768954230138d111da255080c4e2442a9657341023ac8a1ea1650840cea12167a95432103a23119ea550c048e80c195a684231039a1925e1690804ce5861c03222183044a0640a40a203e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1c0d5194919891948504c8d440269d95080c6bfe049a76542031b57422255d90c482ce4288957641320b4509248441602a2128222308508980e003e08b) h1bZ)
 (h1bU 0x329a81b033ab222b08a1121909843cab211884a09090f4ca8264113240abb4c2091841088352eac86421281844d3b2a189044c6034cf308426104120b52c4a1098410242eb5128246104050e02a210a1482243045106407003e10a) h1bZ)
 (h1bU 0x19d0815115a08dd89950dd4c4c48402561d90c841c0f008a576143026ed80a295d850c81bb601a87564230165b40aa1d5908c4196d01987654320165ac0a61d950c84196b01a8765423106fa512a19d50c84186942a86754320161a50661d590c841be928986574231061a48a6195d08c0586921911142122844908c0c80e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xca8c46c2a4c4a8668422a0140641444860c0948248448620a80e003e00c) h1bZ)
 (h1bU 0x180c14d1984d5d14d090488541e9a150c40aa29417a86534120a742a1e5698c90429c0647869541320a84187025088850c188281490610910d003e08b) h1bZ)))
 (h1bU 0x8231b39c2018baaa314393292190884b42ba18810f284330eca862045f980cabc32190817d4492b0ec862045f110cabb50a10197a3812f0ca862404c4c14bc32a18090c83032ed0a862404c8a14bb42a18090c928330eca864205dc703b4c2a118812f1890d2ea86240328614b3c2a18090bd1832d0ae8462031c524b42ba18901081450d2ae8620431850cb2c3a11880c00c92cb0e842603f4314ab43a18090bf0c380a824888a0a412413003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18d55909918494c494d108c402a195d08c06c3a218967543210b4050b01501909122182884a0640920e003e04b) h1bZ)
 (h1bU 0x3189bb02a13918a2ba2910a18b044bab21900c81c0512eac864032028244bab21900c3fa0530cae862411fd1144b3aa190846328912eca864210cca14818910c180a844a0640940e003e0ca) h1bZ)
 (h1bU 0x195c18811599514d1e1c8d08c4c4482619d50c805ad441697a5401236bea821e59508c419c28198765431205c088aa1d590c804f6a2187965432106aa582299d504c817a9428a6754230142e50629d95048c1709228a765423015a2485e2594d0841910a887a56432014e228625d94c90416e86489765423104ee18a25d9508c4103061c0942241430620920c20d003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0xe2ce0c02a8c6a486264a842112eac860257d610d3cb2a18095f548384284482888c09442243024c06806803e04c) h1bZ)
 (h1bU 0x3200b02a3a91b8ba91a98911b0a04c33aa1900c9084950eca86043241114d3b2a18814f530314cea860253d4a0e01a0522228304520920980e003e08a) h1bZ))
 (h1bU 0x605304504626524677516142312530987654320151980a61d590c84143428987564312050508aa19d50c48145a42a867542301512906a1d9508c41111829a675432014e04a2699d508c412f922a03242223045108c0a80e003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x64566053572867531424312108965742310ae64926195d0408eca121a876542310bb03825a1d50c40abe8c18795641302a9428619e54c4902be0629568740132a8818700d02909142142824888c0c814803e0eb) h1bZ)
 (h1bU 0x132b1c2829b2193c218a2a091084b43aa10984d084550cea8240734110d433aa09184df28512eca648212d092543b2a190847a2452d0ea8420737c60d3cb29a100cb41512f0ca846031e850e10a0321224308504910c807003e10a) h1bZ)
 (h1bU 0x2b3982382a33a0b31a21089199284c3b2a19083f1a0530cae86420fc11444bb2a11883ef28912eca86420fb8a149089109180a824a0620980e003e08a) (h1bN (h1bN h1bZ
 (h1bU 0x11cc055919490c54908c42299d490c4307924c1144241444842c09422303105046806803e02d) h1bZ)
 (h1bU 0x19dd980dc1058d5094d054c8841e69950c842b71829a75643102ada606299d4d040aa394196a5743102a8e28700d08909141822904504c06406203e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRLRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x67035672017547551344623210a576941320ad8886a25950c842b718876a9541203a90307085019090a1822824905405806203e06b) h1bZ)
 (h1bU 0xc6aca60a8eccee82682424864a130eca864210f6814c33a9a1083f045130cea864210291244bb2a190843a24912eca864210e4914888890c180a824a0640a40e003e0aa) h1bZ)
 (h1bU 0x605305452770654536762421123310a8756423014e58059e2550c4816fc42698754320140910669d9508c057db016a758431205e6489aa15d08c04f2921a8756420315f43819ea54c9041608c496a754321041c3065a9610c840fb8a185697423103b8189da6290c804e6861a09222182824a0890c814803e189) (h1bN (h1bN h1bZ
 (h1bU 0x125435265361643065413202109786542310bc619261d950c842ed8629876543201bb61871050890914182290490700980a803e06b) h1bZ)
 (h1bU 0x329b81b030b3a22a9120aa1909843d32a1908452902d0b2e8426114a20cd3b2a11884526034b12e8246114920ad33ca10984522430d4f28246114850e02a21091482283045106407003e0ca) h1bZ))
 (h1bU 0x64eaae4c84ce0ca6e7090c6480262240cf12a4286069d1433c4a990a0161448cf12a64820585113b4c2892181a7260ed30a46280584923b4c291a0816124512cea2486069c5844b3a918a016114912cea46820584514c3b290a181a70d130eca64280584324c3b2992081610c5a02a0421602940c40c103e188) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1c545511498d590cc814090c442a61d50c482d90627a59642103b62187045029810c1902814a0640a20a803e04b) h1bZ)
 (h1bU 0x3a82a9bb02b19a333a18a12091084b43aa189049a88550cae8260526910d4b3aa099049628550eac648210749244b2ba18904022452f0ca6840307464534baa09814021830d2ae8620525850e10a0321214308504910c807003e10a) h1bZ)
 (h1bU 0x6205602752784483678534531312109867543210689086a1d9508c41a22218576a143026ec70269d950c4817c982a976543201446606299d504c817c9428967542301446506619d508c41bb8e0968754321062830a5a1d50c805758c1a8765423106482925e15908c41708a297856423013e2286619d50c84192068a7586432105c218a9d6190c804f8861c0542248444608a212813003e209) (h1bN (h1bN h1bZ
 (h1bU 0xacc8cac6846e6a842428620130eca842617f11144bb2a10985ff245812844818850c180a884a0640a20e003e04c) h1bZ)
 (h1bU 0x1941541d0d9dd9144c9090c4481e6958c49029318279a5641230a4a6069d5a5080c6969218579640231a5a30700d10911109822904445205207003e08b) h1bZ)))
 (h1bU 0x4ac8ad0ad060c6e68eb0ec868242241314ca8460256e303cb42a10981188850ed2a860422f220c4b3aa18900fd84512cea862403d210b43d2a010996654152eca8642051140d4bab2118814344952eca864202c510cd3b2a1908165302f4d0a84620590a24534aa190816328330eca864204d854454b2a1890119145152ca8624037450bd34aa19080d70c8f4d2a86240474313d34aa19080cd0c384284484604920980d003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19418d9d411951c8d08455084c21da950c842d19a09875643210b426062595d0c08692121a695740321a4828700d109050a1812904485206207003e08b) h1bZ)
 (h1bU 0xc684ec0e606c8a8ecaa24826a420ed14a846211cd90453b2a09814536032b0ce82460ef1114abb420901b90442b50ce8460314890bb4c2a091845b184b14ce8462116451608a05206182844a0640a206803e0ea) h1bZ)
 (h1bU 0x56545037627865467543413221310976854203168910a9d5a10c085a51c0957864123069668261d590c80554184987564310241a6069da150c8410f94498576431204ec50a9d6190c0492a141a86574302166e48aa195d0c048f692196785432013f631259e150c409028c195867431206422a295da10c049338a1c0342248424620a092407003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x88c4ec046a8e6a4a4c68220d50b2802657d4913c54aa0811df518341241450842c0544242460640a40a403e04c) h1bZ)
 (h1bU 0xc2a84c6ece840a2c8a064286a4210f2ca64821438524c33aa11885100c930cea842614503170098108541241450604a413003e06a) h1bZ))
 (h1bU 0x18119dc9194dd0148dc58d508844c1e25590c84125c84a8567431024e2886299d5080c50e14289675432014de3825da150c084d90c278695430123843065d9610c840ef0a4876594302138c289e19650c048da8a18657943021400189a165d0c0491c861c0540628428520910c413003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x57645467034723413653212109786534102baca069a1d4d040aea1609768543210b8450a619d508c42e19249875643210a7848a561d8d0842e50a28796534102ae628655e190c482ad0628759634201b7e18701501909142143084888c0c80c803e12b) h1bZ)
 (h1bU 0xc2820ce08cca48a826a48a642610f4ca862412be40ac353a19084c4890d0b2e86420fea20d4bab211884c460934eca84620fe980d2c4ba19084af482b4cf2824612bc90c2cbd209184c41450d4f282460fe850e02a21091482283105086207003e12a) h1bZ)
 (h1bU 0xc0a4e6ca0c8e4a824826a6c482152eca86420f5d8453cb2a0901bd6502d2f0a86240f54912bcb4218903d4144af2d086204f2850ac3cb210983a60c4b0f2c84206e5030e02a0324214244460610a80c803e0ea) (h1bN (h1bN h1bZ
 (h1bU 0xce0ac84cea84864a24a2286130eca8642182510c4bb2a189060c25181280c888850c181290490610a80e003e04c) h1bZ)
 (h1bU 0x60437567363735351421422109658743012ac68862595cd0842971288975640213a884865a1d5048c2b10c28795640132ac02870850491110611302508920c807003e0ab) h1bZ))))
 (h1bU 0x2ed068046cea8ae2cd0708e86a424212b0ec864203cb00cb3c2a18900f04852ed0a862043b120cb3ac219080f04492ecb0860243b110d33ac219008e53814cf0a86042394d03cc2b219080ac308f30ca862402b0c13cc32a18810a6302f0d2a86240300a13c34aa18810b2282f0cb286420300923c32ca18090b2242ed30a86240388613b4c2a18090d3182ed2b086420388523b4ac218810d314344244444844c214807003e248) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1810959519558490c54508c8c022595d0c842b79289867543210b0449244444860c0548248444608a80e003e04b) h1bZ)
 (h1bU 0x6c0c84ac480eaecea8a8422662412ecb08420714610cc3b2a091843e6054cf0a82640e251133cac209903b0144d12ae82604e4450e10a09222212844826409407003e0aa) h1bZ)
 (h1bU 0x10645754457160623372235431210987654321064b206619d4d008593301976583412064488a5d960d004990a217968543210644511e5a150c40990941985764321063e3825da150c840ef8c4786954312058a30a259d50c840eb0c1876593421058a291e5960d0480ef8a298657341203ac286195e4d084160864685974312058218a615d90c8415d061c0940a28428520920c413003e209) (h1bN (h1bN h1bZ
 (h1bU 0xa0206aac68c6824ac442861530ae680437ad10c3b2d21810dee0c381288442850c2141250302490640b003e04c) h1bZ)
 (h1bU 0xa0c2ec620a670ecea86a82484420f30ac84621409304b3c2a099049a48530cea86204f6520cb42ba09903d94452ecb08620526910b4bac21900cff250d30ae864213a49133cc2a11884ff188d12ea846033a460cab43a099042d0c52caf0862050b430e10a0320a24424608a20a80b003e16a) h1bZ))
 (h1bU 0xd02198150dd955cd19c54850c84825e1950804d0e281a7685423013f8912a19d50c408f8a4187a6542301436582299d50c480e29427a6584213043448a5d961080c5080a2786594301242a285e56190c8050706496587420313fc189a15e50c04904861c05406244306208a0c20d003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x470530565524264321521641309876543210b93812a195d048c2e32228976542031b9050a844828830c180a884a0640920e003e06b) h1bZ)
 (h1bU 0x2832983899bb2a4328921a1290843cb2a11884b38494f2ca864032c944533c2a09184b1484f2d0a82460fdca13cb42a0901cb028312cae824612b4913cab420901bc1242b14ec846032bc50e01a1120a283044606406206803e10a) h1bZ)
 (h1bU 0x3292821a29031ab228a1b1099082bc34a118838f84550ed286420e3d11452cb21900b8f282eb52c84602e3c60e01921111882483044a05207003e08a) (h1bN (h1bN h1bZ
 (h1bU 0x6ac8ec0aca6a428286464212f0ac6842180f043542ca0189602248d350a60483808613c532a1009e010c340642450844c0940a44460640a40a803e08c) h1bZ)
 (h1bU 0x64054166013735413254235210a857640123a9cc06a59d508c429c144a695743210a8e2a301508909141482484486089806103e06b) h1bZ)))
 (h1bU 0x3ac423302980b2a91c23a31091918a04c3b2a1908194c0330eca8642053a224bc32a19080ed8834f0ac8624053911543ab218900ed4434f0ca86420620b03d432a1098145285350ca862402f0a0bd42b21098132245350ac8624045c90cc3ab218901881c1314ca846204c8623c532a1908117183314ac84620514523c52b219080bc14330eca86420404344bc2b219080d50c950eca86240354314c3b2a19080cf0c342241430608a212819003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x57505462634763423513211409875643102b0088661d9504c82d68e08796543210abe321e6195084c2980c17895641032a982866159d084c2be0628965740123a961870150190914214308520910c113003e0eb) h1bZ)
 (h1bU 0x832193ab3a3393a2a311a990884bc2b2099038d84350eca82640e3520cd3b2a099040b28314eac8246102c90cbd32a091840b1830f4ac8264102c50e08a05212283045048c0c806803e0ca) h1bZ)
 (h1bU 0x5167454693825465152332423110095867432106d9c022959c490c1b5e01a876543021507412a1d950c841425019875643201506c0a61d590c4814230198765423105ac51261d95084c159942987654320155e506a1d5908c4159924a8756421305ac48aa1d590c08557921905122182844a08a0c80e003e189) (h1bN (h1bN h1bZ
 (h1bU 0x3aa0131b3ab1a2890aa190844b3aa08195fa1c130eca628057c4623c2b49a0815ef0d1812844828830c144250442640a112403e06c) h1bZ)
 (h1bU 0x310282b20b1ba2bb1898aa1209904c3b2a099049188550eac8624124511543b2a10984e528550eca8420739ca0cc3ab209184e524530eac8240739c90e01a0922218308508940c80e003e0ca) h1bZ))
 (h1bU 0x1810c1515d88da1d1da0d4548c4904261d9508c0554601697584312054f089a615d08c04eac21a7895423013b2905aa615048c1531428a765432013cc505aa561048c1319229a756423014a4485a6a1508c41528c489a75432014c83061e9650c804fb8a1a0924224310504890c407003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x620450525713374314513242609865734201bbc892a195cd0842b92228967534201bba512814848910c180a884a0640940e003e06b) h1bZ)
 (h1bU 0x3c2b010232b1aa43919a90a091884c3b2a189043688350eca846211c510c53b2a099042724350eca8246139c70454b2a09184de18352eca8426137451543b2a19083b514312eca8624128834453b2a09904c00c914eca86240fac30e02a1121218304510940c814203e14a) h1bZ)
 (h1bU 0x1029a33b2ba3aa33922898991084c33aa09903d88854d0ae82604f6110d4b3aa098141128312cae8260502490d34baa09904091850d2ae8264104451610a0920614302508920c807003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x656321353542215443100c0524222428602a1124230310540910e003e00d) h1bZ)
 (h1bU 0x41016705465473565234321210a875640231aaa8862a5950840ead9819a57631420ad219304510909105822824a0520910b003e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRLR : E19B.Tree :=
  h1bN h1bTLRLRL (h1bU 0xa15d9d4dcc11941509a1d51a4c904c84425da1504c8040c4497685413200bf1065d96104c8040c2497658413200bf08699e150c48040a48a6785431200be90699d610c48040a28a6758431200be8861d96850c08401c0876a514302100682a1d95048c03f98298765430210fc606699d508c4027144a96754123008450a699d50480c181419a6574231009c492a595d048c0211229a657412030604861a9d50c840270c8869754213008430a1a9d50840c180c186a574321009c2a21a55d084c0210a286a574210306028701508920c414207003e307) h1bTLRLRR

set_option maxRecDepth 100000 in
private def h1bTLRL : E19B.Tree :=
  h1bN h1bTLRLL (h1bU 0xc0a810c86ab08c660ea848d02eae4224642152cb0864200aa604bc32a109801d9052f0ca8420607640bcb42a091801d884f2d0a8240607620bb4c2a190802964130aec842600a1814c2bb21081828602b2f4c20486095504bc32a19080225114f0ca842600614153c32a108181850350cae8642006d145432ba091801644550cae8240605910cad3b090218252c0f2d0a84620088a23d342a0918018284f4d0a82406060a0c52b3a118801b24914ace8426005891452b3a108181624330eca864200987033c4aa1908015190ed30a84620054623b4c2a1098014184ed30a8420605060b3cac21908012150d12ae8462007c52344aba1098011144d12ae8420604450c32cba190801f0d0ecb308462004832432cba09180110c50cb2e8240604430e04a110c12819003e466) h1bTLRLR

set_option maxRecDepth 100000 in
private def h1bTLRRLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x199514188dd951d4d048d04482a1d950c40ac03019857643021af2486a19d500c4abf8e09685743120aae2a25619d0840eb00a19768542130af818b01508921106122844908c0c115003e0cb) h1bZ)
 (h1bU 0x282ab2032a239b3a9a19099089044bb2a1180c27a0334eca86421098a14d3b2a1900c2528330eca80427088704bd32a11884021850f2ac68421068544abc3211883c80c930eca86204e7030e0492112211308502940c213003e10a) (h1bN h1bZ
 (h1bU 0x1814d911850c94d1488442a5d588c10709922a796532401c263125e1950c04b09061c0341241450850c4144242448604a40b003e06d) h1bZ))
 (h1bU 0x240560dd95d188191d951144cc848261d950c84168481987654213059ec0a259d50c80530301a85674321057e886299d5048c161942895764231057a506259d50c841670e0986754312058e30a619d50c840e80c1896573421058a2a22595d0c840e20a17859642310588191e16590c84105061c0942228422520920c213003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xcd81519cdd0d4494505158c8261d9508c42ef1449865734210bbc4a280c848910c1812884a0890c80e003e04b) h1bZ)
 (h1bU 0x1b3903b02a0a2119aba8a09299304c3b2a1908489c0530eca864211a2814c32ba118846a44512eca86421028a14848910c180a884a0640920e003e08a) h1bZ))
 (h1bU 0x6aea86ceec8ac24a48ce26a2844260130eca86240673024c3b2a190819cc0512eca846206322244bb2a109818c88550eca8640262142543b2a181098850530eca8620466d40cc32ba11880e944930cae842603a5114c32ba108194944314cea84620520a24533aa109814828514cae86402660924532ba181099824540644430610940c80e003e1c8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x10140d5c594858c58d50c88502a5d950c806d7a819a65743210b3648b015019090c182250450640a40e003e04b) h1bZ)
 (h1bU 0xc60a860ed0e842aa644a822468c130cae86241235114c3b2a190845730912aec84621224a250292112212301510940980e003e06a) h1bZ)
 (h1bU 0x61757356234642501625440312513089675124306acc42259d4850c1ab30898765342106e22c261d950c841b88a898765342106dc1c261d950c841b7068c8160210a81444504920c203e0c9) (h1bN (h1bN h1bZ
 (h1bU 0xe60a0caa628ca84c628464212f0ca680437ed40c3b4a9a0815e41830cb2e8462179c32432cb9a0095f50c382280c848a108982242460640a40a803e08c) h1bZ)
 (h1bU 0x50667306147354124343252109875641032a3b407014848a10a1822904906089806103e02b) h1bZ)))
 (h1bU 0x3ab302a28239b213a3a931a89199088544ab218901288c10cb2e8602448e20c32bca18090db842ead128642049dc0543ab2190811460952eac864022e580d3cab21900922503314ca8426035cc14c532a18810d63032ecb4846203f09253b2ca10981262454ecb2864203cc90c34baa1890125184eb50c8602449060bb2c5219081190c8ecb1486240378313b2c5218090dd0c380a884844a08a0a40b003e228) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19d551cd8c4989490c90c4540261d9508c06ced029867543210b384a244441860c0548244444610a80e003e04b) h1bZ)
 (h1bU 0x42066aecae60a90e82ac8624c42130eca8624117211543b2a118846424550eca8460318890d433aa18904661c0ed34a8640310c60d3c32a118839a1454f0ca84602ec450c33d2992083d70c94ed0a86402e2c30e01a09222282844848c0c814803e12a) h1bZ)
 (h1bU 0x5053606275633764847223414112097865432105c50869e59508c059c28198765431205ea90a61d950c8410ba418796543210656581a61d508c418a94269875423015d250625d95084c16d12279865432013a6485e25590c841910a878a56423014ec285e5a1508c416206486975423104c6189e5a1508c4104861c09442414486108c0c20d003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0xc024e8aceac48a62a86642114eac804637b491434ba9a1085ef0d18228249088508580a82460620a80c403e04c) h1bZ)
 (h1bU 0x2ce6a0ca4ae870824a48268642130eca862053b910cbc32a19085082c112cea824610d8a144bb2a1081ce828330eca846212f49144bab2188147924330eca82605430704b43aa19084e81850f2ac86403400544bc2b219084421452cf0a64821318324c33aa11883b70c52f0ca86402ee030e02a0920624430610a112819003e1aa) h1bZ))
 (h1bU 0x74651760530461546832153432210698a54023148d88261d950c84110e0169785432103bb089a5e150c804e8c21a8975432103be8a29e25508c40d9a216a8954231048a505ea59504c81199227a9654230144c485a2a5508c41220c189a654231048628a2699508c05210a1a0924224310508908c407003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x65506306463271735412432109876543210b9d8065e1950c482dd1817a59634120b9a50a615d8d0482c494175a6943210b9a2925619d0c842c48a1a568743210b7418684490889089822824a08a0980c803e0eb) h1bZ)
 (h1bU 0x28293ab101b32a3a19a09209890343caa1900cc688330cea6824130d814c33a9a10841a6032d0ae684212fd114b42b9a100cae442d34ea864032d4c0ac4bb211884c2148b14ce8640307050b43d2a19084c50c4f0b2c68402f2430e10a0920a14288488520980d003e14a) h1bZ)
 (h1bU 0x80a04c6c2aae2c68e2a46864281512ac82640ed8c1544ab20901bb530350cea82604ea4a0cbd2b211883b41452f4ac84602ecc50d2bc3211883a50c94cf0a84602e8030e01a21212213045108c0940d003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x60c8ca6a6c844a2482a2860150eac6802582301452bb21881608a0924224421602a2122230304540940e003e04c) h1bZ)
 (h1bU 0x19d0194158d91d150c5488c4481e61950c842ad9817968543210a8a5061a5d50c482ab8a88769541230ab418b0850890511210b02508920980d003e08b) h1bZ))))
 (h1bU 0x1811e094d611cd950c5d459098d0448c80255ea08500c4fe409a657023410e18426995c80d04386089a6572134012d8115aa1d0c4084f5809a657023411194426995c80d044650889657312400d72422595c4c90035c8889657213400d921261d58c85003ac8189567312400af1422559c4c9002bc4889567213400c9112615d8c850048c4198765342100f494261d950c8403d248987654321010e912619d4c90404ea30986752341013a8a2619d4d084045190986754321011462211301504508920e003e2c7) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19c95c19184d20cd509054c842259d5084c2c70e08697543210af43069e5950c8429f0a8976a542310a8e193044848850c1822824a0640a412103e08b) h1bZ)
 (h1bU 0xa08e8ec0ac64e84e6c64242682a130eca864211130444b3aa190843788352eca862410fd14543ab2109844044534eac84261054915049050c180a844a0640a40e003e0aa) h1bZ)
 (h1bU 0x1915d81212141514dd9d8cc4884c842a5a1508c41864a078a5643210613205e596108c41344217695842310618d026a1950c84184b01a6985423104d0905a9e550c841799426a9754320142a5061e9650c841798a289a574320142a2856a25cc904185864698a54312056418a95a5d08c054a061c0541228284460640940c803e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xee2048e6cca6ac88a42642180681490888c41422223024a06407003e00c) h1bZ)
 (h1bU 0xe8ac08ac0a8a64f0e44628c6242130eca8620540180cbc2b1a0904d94452f0ac682053fd10bcc32a19084d9288f30ca860253fca0cc3b2a18814fb1c0f12ca86402f7c623c4b2a1810cc61850f2ac684033185243cab1a010bdf14530eca6840303c3244bab21810c0f0c530eca862052cc30e04a0520628428520920c413003e1aa) h1bZ))
 (h1bU 0x1560723365635054276442315412078a564320136d2125d96108c40da424976584301236b08699e550c084da2426a75842013366485e2a550c084d90c2987a542130362189a965d0840cd8061c1140a28281460640a20a803e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xd9d55d88cd5909484904c5002a1d950c482ced04a867543210b5140a2559d0c842d11248956743120af048a48448842c0541244460620a80e003e08b) h1bZ)
 (h1bU 0xe0ac2c8a086ca8ce686a44624212acf06842103e10c53b2a18904a260514eca86420f9580cb2bc1a0903a44454caf068402e4910bd342a1900bd7282ed52a6842128460c3cb29a0904a01450f2ca68420eec50e04a11242212884a06109806803e12a) h1bZ)
 (h1bU 0x1099d59c5059c958d5150c0c4c80841a25d50c841bf48468975431206fd209a25d50c409bf481a9875342106fcc12a61d4d0481bf302a9875341026fcc06196a50c841bf064865a9431206fc18a196a50c409bf061c4142228290490700980a803e129) (h1bN (h1bN h1bZ
 (h1bU 0x8ac86cc6a4842a66482a20140641444860c0944250448640a40e003e00c) h1bZ)
 (h1bU 0x50357660173564124345232107865a34201a74486166990c482a08c27598634102a7c305da9650c482a00a27586934102a7a28700c848a10a181288460640a406403e0ab) h1bZ)))
 (h1bU 0xa02e8f06ce70ac484aca2a86684242012b0ec864205ef804d33a8a10197ac0534cea284605eb00d433aa19008e5a0550cea8642039680cc3b2a181097460930eca864025d5814c3b2a190817560330ace862405e5114c2b3a188117944312eac864205c0c244bb2a19080fe30512eca864023f8c0c4abb2118812d28912cea86420430a144b3aa190090c28324224424510940980e003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56534615367152124324135009867543210b4a89261d950c842cea218967543210b0e49280c848850c181290490620a80e003e06b) h1bZ)
 (h1bU 0xaaeace480cae6c6e426488642214f0ac82406ee110c53b2a091847b28534eac82640fec9143d32a09903ed1850f4ca8260503860cbd2b209183ea1452f4ac8240712c50e02a0321218304510940c806803e0ea) h1bZ)
 (h1bU 0x75647507560545634638224313112079685423016b9111a5e9500c49aeaa0a87564321066e89261d950c048f9a2187965432016a2582299d5084c1091426a87542103426505ea195084c1581228a7654210352e485e2594d0841908a887a56420314e4289e25950c80535864897654302140e189e61950c0492a861c0542240c30620920c20d003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0xc0a8a6ca868a42686422c40120624430602a1128222320508920e003e00c) h1bZ)
 (h1bU 0x1b02a39a8b131a09910a31892284bc3500a11d1664130eca864213d58254bb2a190845744952eca8640305110c53ab21180c8924934eca864211d891602a0321218290490620a80e003e0ca) h1bZ))
 (h1bU 0x11885d5c194d915c8e1d0d4490c842a19d50c84143e02a86754321050d412a19d50c80542d02986574312050908a6195d0c84141c2198765432104f661261d950c4812e9829867543210462512619d50c480fd14292112180a884a0890980e003e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1081015cd8d15c584d9494d048225d950c842d7c289a75641230b2648700d0490514181284460640a40e003e04b) h1bZ)
 (h1bU 0x3abb02ba12b03219b289a111a0884b3ac219084a4845314ac86403370c0d433aa099040d28550cea82604fb0a0cbd2b209814751434af0c84621070324bab4218904080c54cf0a84602f9830e01a21212243045048c0940d003e10a) h1bZ)
 (h1bU 0xca070c80cad0ea8ae886424226412ed4a86240f91214b3ac209903e34454d0ae82604f8910c3b52a0109be134114ace68402ef4943d32c209183ca244f14ca82406f3850e08a2120a123045205046407003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0xc1140d504914d490844c2299d4d008707d02c1120628424602a41111882884c06106803e02d) h1bZ)
 (h1bU 0x64760704655465351324122310a965734201ab48866995d0c4829e1226897543201ad43069e5950c482b48a27a95634201a66287045019090c182290484620a806803e0ab) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRRLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x45653643265624245311321008976543120b10c12a1d950c842c3a448a65743210afe48700d0292112212282460620a80e003e06b) h1bZ)
 (h1bU 0xce0c2a68c082ca8eb0846246a240ed14a826050e59054b3aa09184386052aed082641061114ac33a1180ba8442b2d0e84260e80913ad3421180bf3148f12ca8260501850e10a0920a14288488640a087003e0ea) (h1bN h1bZ
 (h1bU 0x3131aa32a0920a999080601a0522222430608a0928228320520908e003e00e) h1bZ))
 (h1bU 0x5076505463676245827421433121078956423105ed0929e195080c57ba8296785421305e890a5e19504c817716069785421035d6505ea15908c05729247a85642103390485e2995084c0f68a287a654210341028625d950c0850106869785430213cc18a5a1d50c048fb061c0340a444506108c0c80c403e189) (h1bN (h1bN h1bZ
 (h1bU 0x26435675744576542313112009876a02143bc4c82619d5004caccb088976541023b32c1261d950c04ac8a289867540321b5689225d950c04ad59288967540321b2249300d0290912218290484604a80e003e0eb) h1bZ)
 (h1bU 0x130281a4329bb9c3b21a8a0a11084b3c2a18903c58434ed0a82640f1510d433aa091843c28312eca6482130092543b2a109842a2432d0ea842610f060d3cb29a1084c01512f0ca824610a850e10a0521224308504910c807003e10a) h1bZ))
 (h1bU 0x70e8a04e6ce846a2ce8caca8204862412d0ea4862069d884b43aa11881a76112d0ea8642069d8244b3a9218818546112cea846206151444b3aa190818544912cea486206b05844b3aa11881ac15112cea864206b0524c3b29218819f0e130eca8462067c344c3b2a190819f0c9902c0421502504910c203e188) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56470625446524531214323100a587642310b65c02a5d5908c42c7d018957643201b1ec0a48442850a0528224308520980e003e06b) h1bZ)
 (h1bU 0xa0ecaa06cc8ec868a4862264240f0d4a8064325d504b53aa1900c965032ad0e864030711434bd2a1098425284d2f4a86403090a0b4c2ba0918423244af2d0862410ac51602a1124210b104886106407003e0ea) h1bZ)
 (h1bU 0x141060dd9995189c9cd5508850cc402a595c4c901bae08568a7412036e7502a595c4c90145510a9657231406814126195cc8501a649098657132406c72222595c8c501aec8198567321404bb1426159c4c90136c48985671234060d1122559c8c50165c4198765432106c0542619d4d0841b5944844c0542242460608940e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xeaac8e0c66a8a6482862424130eca802657fc704bc2b211885fd1492eb0c680257b4344c33a988125ea0c3806824888850c184290488888c095003e08c) h1bZ)
 (h1bU 0x630530644766354415221352108567943120a5d08a9965d0c40a97241a876524310a546129d9650c482959228679543102a5630704501921111882824485205407003e0ab) h1bZ)))
 (h1bU 0x20343022823a9b1aba9bb39a19089090542cb218901569410b2ce8604250a40c2bb4a109810f8450aed2860422c610bac34a190815668152aec8640250980d3acb2118810f4894eb2c864022c520d4bab1a090155310f52ac86420490c0bcad32189010e284f2b4c864202c0a0c2cb52190810e1490b2d4862402c050c2b4d219081260c8ecb5286240498313b2d4a19081090c3842824485048a0980d003e228) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x65434757452365312254113009867542301b4980a619d508c06d2d029867543210b4448a44441860c0548244450610a80e003e06b) h1bZ)
 (h1bU 0xca0a4ca0c46cea8e8c68242864210ed2a864031ca20cbb42a109840448550eac824611691143b52a018946e340f30ca86420e489444ab3a10983c02450b2ce8260504050e08a0920a183015205406406403e0ea) h1bZ)
 (h1bU 0x14da011d95cc1510e199d50844c8841aa6150c481a46209876543210647805a1d64d04816ec2267958341023d50869e1650c8416ea24a9758430123d48865d9610c841a41c07a95643120646605e9a54d08416e9449a685340123d45061aa550c4816e8c276a85431023d43059669cd084185864895a743120616189ea5950c48169061a1121228302520920980a803e1e9) (h1bN (h1bN h1bZ
 (h1bU 0x6ac0ecac8c8a2864842462112eac820657d8c13c2b498210df50c9806824888850c188284444520908d003e04c) h1bZ)
 (h1bU 0xae08caa4ca8c866ec4684224620130eca8620543e20c4bb501920d1464152eca8640341180d4bb29a100cfa45150eac8620520d10c53ab219084d524534eca86204fc490e02a09222182844a0640a40e003e0ea) h1bZ))
 (h1bU 0x4615470653201667473525313241098756423014cb8059e1650c804ef421a89754213038e90aa61d508c04da2418a6954320141c506699610c8413212186a754213047830a1e99508c04ff8c196a57431204c628a5e95908c05000a1a05222283085088c0c806403e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1941c151598c958d0c48c54850261d950c842ead01a875643201b8e88625d94d0482e99488a76543021b2e507024908850a1812884a0610980e003e08b) h1bZ)
 (h1bU 0x1b3a8238298a31aa3b210b2910983cc2d218904cec8130eca8642116700b42cba09184598834b12e8426116520d32c3a10984ce340f52ac86421164c0ad33ca09184592430d4f28426116450d109050a1812904485206207003e10a) h1bZ)
 (h1bU 0x310b3a01b2a302a213aa189189284bd32a1081bd25032b0ce82460e75115342ba09813a044314ace68402eec943d32c209183bf244f0d4a84260e9831608a2120a123044a0504640b003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xc0acac6eca6a8624624428150eac8640382510c4bb29a09060c29181280c908850a1812884a0610980e003e04c) h1bZ)
 (h1bU 0x10154d981150d90854d0c4848299e550c842b0a487865a43021a5a4869a2550c482990c17586942301aba28700c908890a188282448620a107003e08b) h1bZ))))
 (h1bU 0xc8e2670ce0a84a6cec84cae4a28462150cae846023ab01543ab219080e9a0950eac864023a2814c32ba18900e784530cae8642039a10cc33aa19080e549130eca86420391214c3b2a19080cb30930eca864202f8c144b3aa19080d829112cea86420380a244b3aa18900d128522228301520890980e003e188) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x91580d9d95cd594d0484d048261d950c842cce049876542310ace89261d95084c2bf2228976542130b3048a844818850c180a884a0640a20e003e08b) h1bZ)
 (h1bU 0x3120980a82a2b3a133aa09b1910843cab211884572c134eca84261140a14d3b2a188140928352cae82460f349154b2ba098138b2432f4ca8426116c61532c3a190838f0c530aec8260514830e02a2112212308502940c20b003e10a) h1bZ)
 (h1bU 0x1418c5009995115d8a1cd49c4d0c842a595d0c4098fe04a96574301263f80a295d90c8058fd048a5764302163f40a6195d0c8418f424986574312063d08a6195d0c8418ec219867534210638912619d4d04818e242897654321063861225d950c4818e18292112180a88460540940e003e169) (h1bN (h1bN h1bZ
 (h1bU 0xce04820cae8a8a26ca66442181288482890c09442303024906806103e00c) h1bZ)
 (h1bU 0x6e06c0a8e68c4acae4c4a824862130cea8602541e10d433aa190850848914eca86241410c14c32b9a100cfc25114cae8624121491602a09242243015108c0a80e003e0aa) h1bZ))
 (h1bU 0x181514e191d4158cd1dd8cc849044825e1950c40906e0167958421303790899e5610840ce8421a7985420134189062a594d0049011488a759423013f04925a9d5080c5058c296a57432014142925a95d080c5048a2a21222223025208a0c087003e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x727505546063632143532421109876543210b87092a5a14d0806e22419a86543210b8860a5e9590c482ac0a279a6543102b74286616990c842dd062795a634102ab01870150192112182288460540940c403e0eb) h1bZ)
 (h1bU 0x3ba9b38a81b33a2a19aa12091084c3b2a09903d98834f0ac86240f6510d4b3aa091842f28350eac648212889244b2ba10984382432f0ca6842128864534baa09184381830d2ae842610bc50e10a0521214308504910c807003e10a) h1bZ)
 (h1bU 0x3b2bb10321a300aa919a920a118843b4aa1900b8d8832eb0c82460e15113cac321098385244acf3084260e2031608a0920a18310488520680a103e08a) (h1bN (h1bN h1bZ
 (h1bU 0xc20cca0e86a868a448a26420f12ac6482179e10d4c2b11a085e744334eca6482179ca0c3d3291a085e718380a844848a0c11482483044c05406403e08c) h1bZ)
 (h1bU 0x73050656376464545211324210a976541320a9a906a5d94d0842998688976532410a7a1930150491114184284460640a10a103e06b) h1bZ)))
 (h1bU 0xc0ae28e86b0ca884ac682c4e644226012af14086426171044b3aa00990e9c1112cea820643a70244b3aa0819149c0512cea8026464a8444b3aa0819192a0912aec8624046a1444abb2099011a84912aec842605d21144b3aa109816d49112cea824605b52244b3aa099010445112cea862404111244b3aa190812a44530cea82640644c44c33aa189019130920628301520508980e003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x40507564365476352112432108a67540213b54505ea59504c829d0a4a785641023a5a285e9658d0482c48687968542103a8c18700d088890c1822884a0640910c203e0ab) h1bZ)
 (h1bU 0xc0a8ae4a826a4c886c462682c40112eac8460321f0144bab21180c83a0530cae864210c51144b3aa190848629112cea86421078a14818a10a180a90488610980e003e0aa) h1bZ)
 (h1bU 0x18dc815101d960dc85560d50448c98261d950c841b4602987654321050b40a6195d0c84142222897564321063661225d590c84127982895764231060a512255d90c8412b94292112212301510940980e003e0e9) (h1bN (h1bN h1bZ
 (h1bU 0x1b80812a2a3b328a2193190844d32a01895eb149812844828a0c0940a303205106406103e02c) h1bZ)
 (h1bU 0x232a1bb2a928bb8930921a9908034bc500921d1764130eca86241431824c3b2a190849160550eca8264123d124c3b2a09184ec44530eca8246143ca144bb2a0190d1528330eac82641384924c3ab2091847724512eca8264132890e01a1120a22430510940c80e003e14a) h1bZ))
 (h1bU 0x18114c521c9d595194cdd0c849450021e995004c94ef009a67542130537806a595d0480d4dd029875640321406c2225d950c04901b04a87654310252c922a19d50084d4c2418a7564132052c4922995d080c54c12292111214282460604a80e003e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x10151cdd90d5c58854cd059482a5d950c806c42219a76543210b5a48b015019090c182290490620a80e003e04b) h1bZ)
 (h1bU 0x28383a922b2b1c11892189a30904b43aa10984bc8434f0ca864213a140d343aa18904e42c0f2d0a8264137ca0c533a98a104c324950eca86240eb090cb43aa19084d81514d0ea8246109450d33c2a10984c30c54cf0a82640ecc30e02a21212243084888c0c10d003e14a) h1bZ)
 (h1bU 0xca048c08ecc6ea90ea2486a62420d0f4a84621029504b53aa0901c095034f0ca8460302110b4bd2a0918407284f50ca84621018912bcb4218903cb144af2d086204efc50e02a03242143104886106407003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x19418199510548c84cd0841e9a1490c4308924c1144241444842c09422503105045806803e02d) h1bZ)
 (h1bU 0x19415911d8151cc5094d8c484825da150c842b89a07986541032a92606619d5080c6b59218795631240ab428a5e19500c869b8a19678543210ae61a30150890910618310510890a10d003e0cb) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRRL : E19B.Tree :=
  h1bN h1bTLRRLL (h1bU 0x1410c091d9da0d50d45c15861d518844c8261d950c4803be0298765431020ef806259d50c8403b50289675432010ed405a9e150c084362a096a75423100a2a125a9d50c8401ba8296a754320106ea06595e108c4033a24965784312008688a595e10c40821a21a7965401320ea581a5e950c84029142697a5432010a4505a5d6108c403a1246a758431200ac489a9d610c4082b12189765403210dc381da2950c8402e8c2768a5432010ba3056259d08c40230a4589674321007c2896259d0c8041f0a168795432100981a21d6990c48019862875a64310206618644444860c212819003e347) h1bTLRRLR

set_option maxRecDepth 100000 in
private def h1bTLRRRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x4050664556474315324322110a957632410b0a891e9a15080c6be9417a95643120a562a1e2559080c6ac8a17869541320a5a18700d088890c188282490610910d003e0ab) h1bZ)
 (h1bU 0x281b1a3a2c33a9b3a20992891084c32ba098139884314cea826050bca0cd32ba118842c24534eac846030a890cbc329a10841b1912d4ae8462104451604a11242213105028a0c207003e0ca) (h1bN h1bZ
 (h1bU 0x541662542154343135200c0540642450850a2122230320520920e003e00d) h1bZ))
 (h1bU 0x45611566542563442564302330211096587412305af80a5961d08c416a6015a896431205ae5216a259048c16a14178a69413205ae291e29a5084c16a0a1a41222283045808c0c806203e0c9) (h1bN (h1bN h1bZ
 (h1bU 0x67524554532664303211340210659a734210bb61922569d0c482ed8629876543210b9e1871050890914181290490700980a803e06b) h1bZ)
 (h1bU 0xc84e0a8aec684ca68ca626242400ed12a864213d3804d33aa1180cd1c0534cea82460ff300d43b2a11883efa0330eca864210e980d42bb219084f225134eac8460324c90c888890c148248448608a80e003e0ea) h1bZ))
 (h1bU 0xca30684ec6708ea0eacc28e8a426420ed30a862046859044bb2a118099360930cea8206464d813cb42a09811a15410f2ca8640264d444b43aa00991935052ed0a8604254d144b3c2a01909534492ed0a842603c9114bc32a10189a12c0d2f0a8462064ca23c34aa0811993282f30ca806243c89234c3aa0918153244f30ca8240654c90cc3b2a01189a11c0cf30a8642064c643b44aa0091993182f12ca860243c854344baa1098153144f12ca8420654c50c3b4aa18091530d10cf2a8062454c3243b4aa10818f20c3806844848850c12819003e308) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x95159cd5d8c498c550508c802a1d95084c2d29429875642130b0848a824828a10a180a844908c0c80e003e04b) h1bZ)
 (h1bU 0x6a60ca04c8ae8cec64a288642212f0ca82605228b044b3aa118847e28512eac86402fd094543b2a190848c1c10d2ea846210c861434baa1180c251834d2ae8260511c50cabc3211883c90c94acf084602e9830d01909122183045109411119003e12a) h1bZ)
 (h1bU 0x3804765605438764232752456123109867543210666922619d50c84145a42986574321050a8a26159d08c4197224987654321054688a25d9508c419a18489657432106944a22559d08c41b4124a0522222430602a40a80e003e109) (h1bN (h1bN h1bZ
 (h1bU 0xec0aca408a86286ca684422130aec862057f520cb3ac118a05e7144ed0b2860437c850b3acc21810de90c380a80c848910c188288448508940d003e08c) h1bZ)
 (h1bU 0x217045053654673531246432109567842103a4088625d950c0868e9218796540321a3a2870150890910618304510940c806203e06b) h1bZ)))
 (h1bU 0xc0e28a0a4a8ec66f0a4ce8ac4628642150cae860424ff025432ba190093fc0550eac860424fa82543ab2190093ea0530cae864204f6124c32ba189013d84530cae864204f210cc3b2a190813b48930eca862404ed2144bb2a190813a30912eca862404e8c144b3aa190813529112cea86420480a244b3aa1890120285222283015208a0980e003e1c8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x50467364543662521234115300a976543210b4180a255d9084c2cfc228956743210b3908648448602a2122230304540920e003e06b) h1bZ)
 (h1bU 0x33bab02a0122b8c121a1a910b0984b3c2a1900b8e8434d0ea86420e39114b43aa190845e1454d0ea8460317850cb3c2a118845e0c54cf0a8640317830e10a0521224301510910980d003e0ca) h1bZ)
 (h1bU 0x141415854dd1989d2049c904cc50826159d0c805a2424a786543201668582699d50c4818c142a9675421035ee506a59d50c4813992289576431024c0486619d5080c5a08e0a76854231066c31259e150c0490b8c198756342106422a29e1950c8053f0a4a7865420135422865da1508c40e286497685421305ca18a5da150c048df061c03422414506089211819003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0xe80a0a6a2d08a68c42644820cf30a680257c0344bb42980a15eb0c580a824888830c184290488608a80a103e04c) h1bZ)
 (h1bU 0xca4e08a0acaec6ec686284628240eb2d40428743b1044bb2a18904e6c0530eca824612761144bab210984b884350eca826413591254bab2091844e44534cea8264143ca250890914180a90490608980e003e0ea) h1bZ))
 (h1bU 0x1cd8415194951d81d9208509448cc42a1d5908c052b60469785430124ab10669d590c4812a3026a7584213048448aa5d950084d298e089a75430124a4305e69610c841058a4a6859430213761a2259e90c084e6862a1120a182884a0884c814403e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18cd58950d5198945008090c4421a9d50c086e7868578a943012b6e18700d08941141a0288460640920c203e04b) h1bZ)
 (h1bU 0x282393031a9ba92a9389920a09b04d2bb21809470c0914cea842072e7014d33aa0118ccaa1112ace846212de1244ab3a109840384512eca8264132542490882c0528228304510980e003e0ca) h1bZ)
 (h1bU 0xcae60a86ec0c6ec4ae248264a820b0f4c84602f0e20cd3c3211883c260914cf286402f0490b3d4aa11883af1850d2b484620f00515029090c140a50450640a406403e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x40103aaa3322a188a19910843cab1a10860484352eca8642181120c54ab1a10860630314aec4628182c314c3b2a19085ec0c381288482890c09442302884a0680a403e0ac) h1bZ)
 (h1bU 0x64360505442676223154152130a856741023abc885e2559008c6a80a19a67534120aa21a3015088830c188288488610910d003e06b) h1bZ))))
 (h1bU 0x982141365372103765264577643543021086975432101483822995c410c8510c88a657140321443122995c50c08510c28a65714320144306259d4410c8510a88967514032144292259d450c08510a28967514320144286a5d94410c851068a976514032144192a5d9450c0851062a976514320144187105808a0d014813003e1a7) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x637205406556127524364113208965743201ac0c061a5d5008c6cb2817968543210a5252165a1d048c2a51416597831240b1a28b0850291111210a42450610980d003e0ab) h1bZ)
 (h1bU 0x3ab202a0131a329abb11a0a898904c33aa1081c4f88314eac8246111c91543ab2098144e1c10d2ea84260f1861534ab9a100be51510f4ac824611205152b43a11883a10c54b0ce8240713030e02a1121218290490890c095003e10a) h1bZ)
 (h1bU 0x140591e1899cd54550d49108cc484019e5610c84189f008a756423014f780a29d5908c413de01a87654320149340aa1d950c84124d01987654320160ac0a61d950c84182b01a86574231056888aa195d08c055a221896754321056650a259d50c80559941909122182884a0640920e003e169) (h1bN (h1bN h1bZ
 (h1bU 0xa0cc0aca828824664a86420d14b2860257905434d2c189205e80c582281481860a0928221320520920c403e04c) h1bZ)
 (h1bU 0x2312b2c398a9a3b121a88a119004c3ab21180d06c0530eac84603416814c3b2a11884f828930cea84620fbca14c32b9a1084f825130cae846210e8914888a109180a844908c0c80e003e0ca) h1bZ))
 (h1bU 0x19d419455851580dd48dcd0490c841e5961084c0ef422a6985423103bc911aa1650c480ed9226a859421033aa485e2a550c840ed8c478a95420133aa3069a5d50c840e0064896574312038018a61d950c408dd061c0341228282460640a40a803e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x656330650357654412321542108596731420b7b21299d61040cade221a769542130b7650a5d5a90c482dd1287598640321b72307015018910c1822884a06405106403e0ab) h1bZ)
 (h1bU 0x2b39019312b82a29a289a20b1908354c2a19084a7c40b0ed28462116a1153c34a1900c5a4432ecb08462129ce03d2cb2190845a2850b52c8460316860d01921111882824904a05207003e0ca) h1bZ)
 (h1bU 0x4554452664735761247311023302108967542310702512299d50c481b09428a675431026c25069a55d08c41c08a496a57431206c228a5a95d0c409b08a196785342106fc1a25961d0c84189864965874312062418a5961d0c40989061c0948244450610b011819003e149) (h1bN (h1bN h1bZ
 (h1bU 0x282a311a319219309188a284c32ba18815fc44381280c888a108981290490610980e003e02c) h1bZ)
 (h1bU 0x6030565456173453424122130a856741320a8888661d94d04829c8a87869541230a8c187015088890c188284490604910d003e06b) h1bZ)))
 (h1bU 0x23ac0b032b0291baa293ba31918992084c3b2a190098ac04b0d3402684626904c3b2a1180988a0930eac8460261e814c3ab2118813d84930eac8426039e114c3ab2190814784330eca8642060d244c3b2a190818048530eca864205cca444bb2a190815b28912eca86240568a14c3b2a190813a25112eca8642032c9244bb2a18900be245222283015088c0c80e003e1e8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1cd9015158158d5150844c8c842255d90408ecb4218a96542310b54605e5a14d0842a00688a57631420a4c1930850491110984284482540910b003e08b) h1bZ)
 (h1bU 0x302a392232ba99331a1898a91080543b2a1890484a0952eac8642120e814c3ab2189047c84530eac862411fe10c4bb2a190844d28912eca86240ff4a1490890c0541250448620980e003e0ca) h1bZ)
 (h1bU 0x632754570546786272144123613508a765421036b781229d950480da6e025896a041236ad482a1d950480d77d08a87654210344540a25d950c8415542889765423105b909225d95048c101c2289765421306be91225d9508c41aea4298765412306224a261d950c8416592292110580a88460610a80e003e189) (h1bN (h1bN h1bZ
 (h1bU 0xce0ac4084aa84a688c62642180a844848a0c11482483044c05406103e00c) h1bZ)
 (h1bU 0xab9a3093ab021b2a2812299889043b4aa1908510608f0d2a6842145981640b0108540a302824a06106403e04a) h1bZ))
 (h1bU 0x199141c99814c5d4d5208490cc49029e159080c546a22978654210351c8865e1950408d459608a76542301488511e61950c8053b124897654301243848661d9504c09440e078a654213042e309e2595080c52c0a287965420134ce285a1e54d0084eb06867895432013bc191a25d5080c4da062a0522220c30610a112819003e1a9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x15810dd48d95c991448c8c4502a159d0c482ed2288975641203b92606255d90c842ea9488957641302b2650700d0491114211302520910980e003e08b) h1bZ)
 (h1bU 0xca66ca0a84ce6e84c84242862a130eca86403393024c3b2a1900ce3c0530eca8640338a814c33aa19084e044930cea864212dd1144b3aa19084d325112cea8642125c914818910c180a884a0640a20e003e0ea) h1bZ)
 (h1bU 0x28180b229a239b3a9a1892891305432ba18903f54450f2ac86240fc4b04d3b2a09813e728352cae84620fb09154b2ba1180bac2432f4ca68402fd0645433aa1180bc80c930eca86204ee830e04a2110a14308502940c20b003e10a) (h1bN (h1bN h1bZ
 (h1bU 0x18155199150c48508c8c425d6188c05308061c0940a40c48860c0548242450620a80a403e02d) h1bZ)
 (h1bU 0x310505648754756645213223108957643021a6f08629d59008c69a1218976542310a762930450292111182281460620a806203e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRRRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x195580818c951d0cd0485094c425da14d0806c5441a867543210b0a88a2959cd0482c6922986a534201b1830625d94c9042950a49a76543201aac287045049050c180a90488620a806803e0cb) h1bZ)
 (h1bU 0x2302b13a0329ab9baa0a919a10884b43aa1081bde88350cae84206f7910cd33aa18903f928512cae862410b091534baa189042c1850d4ae86240fe451602a2122212308520910c087003e0ca) h1bZ)
 (h1bU 0x180d415159d411921cd9c908448cc42a1d59048c181e02a8756423014fb805a61d50c80503c419a7654321043ec05a9d650c8054a921a976540321604382269950c805050c186a574312054c28a5e95908c04f38a186957432106021a161ea508c04e0061a11212182884a0890c814203e169) (h1bN (h1bN h1bZ
 (h1bU 0x6c280eccaa62a4688a46421822824818850c180a90444620a806403e00c) h1bZ)
 (h1bU 0x30bb1a82a343b221b91a8a1190844bab218094fac0912eac862053eb014c3b29a0094faa0930eca682053ea814c32ba19084d344930cae8624134d1144b3a9a1084d328912cea6824134ca14818a10a180a90490620980e003e10a) h1bZ))
 (h1bU 0xa0490ce6e8cca828ace26b0822466400eb52c824066bb404d32b918a01a0c2134cae6428062b022bcd30a1019aea8152ace642806828454ab3918a018aa0930cae642805c64844b2b918a015d91130cae24680572424c32b918a016d90330ace642805762844ab3918a017189112ace426805722244ab3990a016d88330eca86420679484c3b29a10819550912cea68420678a444b3aa190819528908980a42450608980e003e248) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x194150149988cd90c5088c5054261d590c842da2248a67542310ae2512814848a10a180a90484620980e003e04b) h1bZ)
 (h1bU 0x22aa0b1a11ab329a1b1908010aa044ad320189499288f4d2a82407264a0c2cb521810c99150ed4b28426126451610a1121230380484884980d003e08a) h1bZ)
 (h1bU 0x4605102776545684383723512421309785643201523086a1d950c80548a4197856423016f2582a1d950c8417c942a8765432105ee50661d5908c417c92298756423105ee48661d590c805bc8e0a7865423105f230a9e19508c417b8c197856432105f228a5e1590c8417b8a198756342106201a25e158c90418806498765421304f218a61d950c8053c061c0541244450610a111819003e209) (h1bN (h1bN h1bZ
 (h1bU 0x2a93319b322a1099a108a80453ab21180dfa24940642442860c0948248442620a80e003e02c) h1bZ)
 (h1bU 0x189d818c185d51cd44d10c94842a5d590048e9a301a685731240a6628b015089090c144250448640a106103e04b) h1bZ)))
 (h1bU 0x2b402a3302a11baa31bc3b190a189084c532a019096d8c130cea8624050620cc33aa190813885130cea8642036e10d44b2a18901645054f2ca8624058940d434aa189016948550d2a8604259520c3b52a181095d341152ca86420458c23d4b2a19080bb30334eca864204ac924d3b2a190090624352eac846203e8524d3ab2109810e145530ac862042d050d433aa190810e0c94eb0c86240550315433aa18108b00c3812814906108c0a80c803e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x616260720733154532414351208a76542310b4e6069d5a5008c6a31218579642031a8c30700d10905121812904485105407003e06b) h1bZ)
 (h1bU 0x6ae8caaec6ac48c46424862280152eca862411df02543b2a1908476a0530eac846211ce124c3ab2190846e84330eca86241150a1490890c0544250444610980e003e0aa) h1bZ)
 (h1bU 0x101a1cc1959519105d04e04848cc942561e80c491ab620a87654321065980a69d950c805aad049a765432016a340a61d950c841a3c2498765431203d308a25d590c8416e42198765432106388a261d950c48136a2289765432106a051225d950c841a614292112180a844a0620980e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x338302ab2322a891989211883454a98a015f018981288482890c09442503024905806103e02c) h1bZ)
 (h1bU 0xc0ae6408aaea6a4e6882624482c10b2f40286544f104d3b2a1809437c0914cea842070d701453b2a0118d15a1112eca864211fe1444bb2a118846e84912eca8426107e114c3b2a118849844930eca864212a511490882c0544250308508980e003e12a) h1bZ))
 (h1bU 0x1815015158c4195951d0dc4c88c50819e2550c480f6442678954310247f105aa5610c4810a922a8756410234e83819ea5508c40ff0c467a9542013400305a296508c411d0a4a7859423013801926995d0c480d8862a09222182824a0884c814803e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x710276055814643542614332108975634210b150869e5590c842c52217a86534210b14506629950c842c50c19876543210b6a19261d950c482e60629876543210ada1870150890914182290490608980a803e0eb) h1bZ)
 (h1bU 0xc606d08e6c0aea8c8a8a24244620ed12a8640336620d33c29a0904d84852ed4a68402fd120cabb4218904d74452aed0864212e910c33d2a1810cd3340f30ca684212c8c0c4b2b9a0904c424512cae68420f2090abd43219084c2148eb4d086402e8850e04a2120a143085205106407003e16a) h1bZ)
 (h1bU 0xc4aec20ce68c0a8c4a86a24648210ed2a86420f7a20cd3b2a190839a6032aed086240f0110bd4b2a19083c73030d4ae86420f5050b3c4aa19083dd0d0eb14c82460e1c30e04a11242112884a0508980c403e0ea) (h1bN (h1bN h1bZ
 (h1bU 0xce08aceacc48486a2a86642150cae46803834924c3b2a1900df924380648444850c0942248460620a80e003e04c) h1bZ)
 (h1bU 0x61064363405225254352341109876543210ac980661d950c842aa1819856743210a4e486561d8d0482938c1a658743210aa818688488889089822824a08a0a40b003e0ab) h1bZ))))
 (h1bU 0xc4e80caa0e6c6eca8ec48a66282442152b0c862403fa5042cb3a18108b29030ceb2842603f61142bb4a18108bf842eb2d0864203f9a054abb219008b26034ed2a846203f52253acb219008bf482f2b4c862403e8a13cad3219080cc282f2ad4862403f0913cab5219080fb2430b34c864203f06242cd3218900fb1830b2d4864203e85242cb5218900cc143842824485048a0c807003e208) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x5654057346731436121234250a876543210ae48a261d950c842c22248976543210b34492814888890c180a824a0640a40e003e06b) h1bZ)
 (h1bU 0x33023822b22ab139a2892189908453b2a109839a6050cf4a862411792143b52a188142c4830b4ec8460317c50abc4b210983d40c4af12c84206e2430e08a0320a28290448510980c803e0ca) h1bZ)
 (h1bU 0x195cc1480dd18d991d9c4849050c94261d950c8419a602987654321066740a61d5908c4196a24987654321054488a25d9508c4194944896754321043250a25d590c8418f128987654321060a49225d590c8414f92290912218301510940c80e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x238302ab323aa918891a1890354c2a18815f028384281484890c11442423204a05087003e02c) h1bZ)
 (h1bU 0x3282a023b1b3b21bb11a109098a84c33aa118850bc0330aec8042742920c4bb2a11884a630930eac86205084c0c4ab3a11884ef24930cae862051bc90d08921112113025108c0a80e003e0ca) h1bZ))
 (h1bU 0x5378665470263547863413422511087956423103c5092a1d9508c0510a44978654320143489261d590c0490ea216987543120448509ea159080c4f712279856421033f24861e595080c50c0c2879654203141a289e25590840d078a1c0544244441610a40c207003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x6055674367272424315314210a865743201b9688625d9500c86e59419876543021b9238225d94c4902e10c29875641320b882922559cd0482de8689867542031a941870150890311218304510940c812203e0eb) h1bZ)
 (h1bU 0x10339a0232aa31b9322988919084c32ba09814bc84352eac846212f5814533aa09814bb28352eac806432e4704b53a9a1084b41914f2ac846212c45152c3b211884ae0c930eca86204ebc30e04a11242212814a08a0c213003e10a) h1bZ)
 (h1bU 0x2b029829ab122b13b1209a090984c33aa18903976054cf0a68402e491453b2c21098391444d12ea86204e68c0c2d33a0901b99142aed5084260e5031604a1120a18290482540920c803e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xe8c0cac8668826a46424a2130aec8640380d20c53ab21810e0530312eac46281810513c2cb1a1086040c98428248888508581284450520980d003e08c) h1bZ)
 (h1bU 0x19015949c049d950854d0c4d081e29950c8429e9829a85643201a7a606a55d8d0806a89418596734210aa228b04504921109882844424a06407003e08b) h1bZ)))
 (h1bU 0xac6e6e8f0a428caa684cec860422046130eca8642065b014c3b2a1900996c02d50ea846205eca2353c2a091816f284d4f0a824065bca0cc52ba190817b1512f4b0842605bc514bd2c2108196f142f4d30864204b8342b544a118812e0c930eca84620434314c3b2a118090d0c348242450610b011819003e188) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x914c159c9d5c58c51449908c2a1d5908c42d72248976542310b34512814848910c180a824a0640940e003e04b) h1bZ)
 (h1bU 0xcec40a8c06aae2684ea84662842130eca82461094a14c3b2a18814881c14d0ea82460fac615343aa1180c7b1834d2ae82460ec8514ac3b21180be90c92b0ec84620e783160290912218304510940c812103e0ea) h1bZ)
 (h1bU 0x20140c91d91960559dd51148c4c84255e190c80549441a75684320152488699d610c805b39c097685432016ce6825e19508c4188184987654321047c60a61d950c8410e981a75864231055850a9d61908c4116941a75684321058648a9d5a10c84123921957864321058630a55e190c841238c1957684231055828a55da108c41168a1c0544244424610a412207003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0x22302aa338b32a19091990843cb2a1009dfb1432f0ca806257a4323cc32a00995f50c5812814908830a180a82460610a80c803e06c) h1bZ)
 (h1bU 0x33a182a231ab4439bb29089910804ac3b21908519e0114eca864033df01453b2a19084f7c0350eca864033e281543b2a19084f8a0330cea684033e1814c33a9a1084f860350eac84621460924c3b2a19084f224530eca864033c890c888890c142250450640a40e003e14a) h1bZ))
 (h1bU 0x1463756843576047371553241221097856423013fb2069e195048c15628298756423104a2a065da1508c415824196a754021356c582255d908c40ed141796584213056a489e99610c840f7121976584231048628a5d96108c41210a1785693421054a1a1e15a508c411d061c11442214246088c0c40d003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x650754578606142124343532109876532410bc1406a19d508c42f03018a76543201bb8382961d8c9042da8c295a7642301a543065619c8d042da8a285a6724301a5428695a1d0c842da862956a734201a54187014888890c148248448610a812803e12b) h1bZ)
 (h1bU 0x3282a381b329ab1310a109909aa04c33aa11884edc0350ace826413ad125432ba081948a44312eac84621354c244bab21081c2230312aec842072e0a0d0892111211302510940980e003e0ca) h1bZ)
 (h1bU 0xc82e0a8a0c268ececaa68246442130eca8620505980cc3ab2109840544512cea8640305ca0c4bb2a18814151c0f12ca84260f14613b4c2a1180bd9182f12ac82460f6051342cba1180c0f0c8d0f2a8426103031604a0524224421510940c213003e12a) (h1bN (h1bN h1bZ
 (h1bU 0x65560465451423431223109658734210c2019299e150c40b07061c0341244450844c4142242450604a40b003e04d) h1bZ)
 (h1bU 0x50462765587627513241334100a967543210aed80a619d508c42b84248956743210acd08648448602a2122230308540910e003e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTLRRR : E19B.Tree :=
  h1bN h1bTLRRRL (h1bU 0x15c1194cc19459d4d14a11e0858904c48261d950c80446c41569a713024114c8225d9504c8044b0489765402130f6c0565a9c40c90452a08796543120112a221e5950804c3da8198756431200a88a25e15904c802a22498756421030748865e1950c0484616079685413200ec511e5a15084c03b94279685420130e650625d5904c8034924897564213010248a25d590840c2f9219876540312118381da6150c4803b0c876985412300ee309da6150084c398c187956431200d22a21e559048c0408a287956412030be285d96610c4802986875698413200a6191d9661084c01c8627659842103070187015089090c12819003e387) h1bTLRRRR

set_option maxRecDepth 100000 in
private def h1bTLRR : E19B.Tree :=
  h1bN h1bTLRRL (h1bU 0x559d8d5141891c18c90dd615ccd0848425a1d50c8401d60198657432100730a26195d0c8401c42187a654213006ea0a1e9950840c1b281876a54231006e9121da950804c1b241a75864320106a681ea195084c0189827a865430210606069e1590c0841a9607a68542310062511e9a150c80418141796854132005e491e6195048c017922598764032105c485e25950c480198a858a7642130068289629d90804c190a178695432100661a161e9908c401a064587a64210306418688484884c21180d003e2c7) h1bTLRRR

set_option maxRecDepth 100000 in
private def h1bTLR : E19B.Tree :=
  h1bN h1bTLRL (h1bU 0x8cb128eca60c2f040ecab268f086224426130eca8642008b024c3b2a1890022c0530eca8620408b00cb52c21908021a8112eca8642006e8244bb2a189001ba0512eca8620406e80cc3b2a190801588930eca86240056214c3b2a1881015882f4d0a864200855053cab2190801b5094f2ac8624006d4153cab2188101b5034f0ac864200551253c2b218900154454f0ac8620405510d343aa01908202c0d50ea86420040a23543aa1890010284d50ea86204040a0b53ac2190801f248d4eb08624007c91353ac2188101f24330cae80642080704bd42a190801f1892f50a8624007c614bd42a188101f183314ae86420040524c52ba1890010145314ae8620404050cb2c39a10801e0d130eca8642003c324c3b2a189000f0c530eca8620403c30c88860c212819003e466) h1bTLRR

set_option maxRecDepth 100000 in
private def h1bTL : E19B.Tree :=
  h1bN h1bTLL (h1bU 0x58072403654714258760743687652843513210a856943210015302a16590c840054a08597642310009212165d9084c002482859764210300920655a1d08c4004c44956874213001310a55a1d0840c04c419567842310013092559e1084c004c229567842103013085d61a50c840053407589643210014c82a55d908c4002304a957642130008c0aa55d90840c02301a6587423100129129961d084c004a42a658742103012906995e108c4004a24a65784213001288a995e10840c04a218765a104320107021da94410c8041a09a7654321000e62269d9508c40031849a7654213000c60a69d950840c03181a85964321000a5226169908c4001944985a64213000650a616990840c01941a85694321000a4a2615a908c40019249856a4213000648a615a90840c01921758964321000a321d629908c40018c4758a642130006309d62990840c018c1758694321000a2a1d61a908c40018a47586a42130006289d61a90840c018a1c114414807003e585) h1bTLR

set_option maxRecDepth 100000 in
private def h1bTRLLLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18c05961c115510d5048c988c429da55040cabca41975a642301af068229d950408ebb98195a6741230a8028b01510911085842844605086806403e08b) h1bZ)
 (h1bU 0xeac0a20a2ace68ca8686244684210ceb28620503210c4bb2a09903ed6052acf082640e15114ab3c2098139f442f14ca82460ea051608a09242212844a06049806803e0aa) (h1bN h1bZ
 (h1bU 0x554535343421514232100c0340a44444860a0928224320504940e003e00d) h1bZ))
 (h1bU 0x564806453606754357872213321410a8756423014c5805a1e5508c0555c41a975643210586c0aa5d590c80523b016a75842130466489aa15d08c04fa121a875643021584382269d508c41608c496a754320147a3065a9610c840fc0a16985a42130580189966a10c804e5861a0920a182884a0890c814803e189) (h1bN (h1bN h1bZ
 (h1bU 0x1941541188d9dcd08c5150c484261d590c806eb2218976534210bac50a61d950c842ef8e09786543120abe309e61950c40ae20c19785634120b88289e6158d040aaf8a19857643210b861926159d0c8429f8628957634201a7e1870150190914214304520920c413003e14b) h1bZ)
 (h1bU 0x2ba1322bb18329339a2918989084bc2b21081cee5032f0ac862053b0b04c33aa190842728512cea82605368a0c4b2ba09184bd24530ace842073b4704bc32a10984bc1852f0ca842073a460cb3ac1a1084d915130eac846210a0514c2b3a11884c60c92eb0c84260ea831602a11212284216089211819003e18a) h1bZ))
 (h1bU 0xa08e4c70ce46caae68c4e48a2826420152eca460826630454bb2990a0160c0934cea64082662884d33a918a0160a0930eac462804ea4444bab091a00be90912cae4628044a40c4abb190a013a8a130aec426802fa224c2b3990a011288312eca8462065d1444b3a9a10816e44930cea4862065c984c3b2a190816e24908980a90484608a40e003e1c8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x30256756764625512434121309876543210b5f40661d590c806cc2218a76543021ace507024828a10a181290490610980e003e06b) h1bZ)
 (h1bU 0xa2cae0c68eaca8ac6864264842130eca86241232814c33aa118847c28930cea86420fb8a14c32b9a1083f025130cae86421124914888a109180a824908c0c80e003e0aa) h1bZ)
 (h1bU 0xdd589551a1d4cc58985450508c80161a680490db6d20a876543120511412a1d950c8419f502987564231054509261d95084c1424229876543210677086619d50c841b1948986754321069e51261d950c84183928987654321049049261d950c4810d92291114180a844848c0c80e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x6aa0c4ce8a8eac862862424130cea804637f0704bc2b218905f61512f0ac826417985253b42988125fb0c3806824828910c184290488888c095003e08c) h1bZ)
 (h1bU 0x21b8b39ab3a1838b2a02909192084bc3291a085111492f0ca46281444513cb42992085110c8f2d0a642814443170098108540a48460640a092803e08a) h1bZ)))
 (h1bU 0xc50106a4ac8ea68ecec70e48624228150d2a862404325042cb3a18901089052b0ce8624031a40cb3ac218900d3842ed0b286420431a054abb2190810860950aec8642031980d3b42a19080d348330d4a86240400a14c352a18810ce28330ad48462042c925432ca18810fb242eb14c8426042c613b44aa18090fb182ed0b486420400523b42d218090ce14382288444520888c407003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19c0d01588985914d50885504c261d590c842cde04a865743210b2088680c828910c1812884a0640920e003e04b) h1bZ)
 (h1bU 0x4233b02a02b8aa4b9928b19a11084c3b2a109838a8454f0ca84206e2910d433aa190845024550cea8640312090cb43aa19084481452d0ea8640314050e04a1124220b10510908c207003e0ca) h1bZ)
 (h1bU 0x995521814c115d51e0d904c4c8841a62950c80594e20987654321062980a61d950c84175e01679854213054f0899e6150c804de421a97854123054e88aa5e1508c04de221796a54231066c50669d94c9041901249a865432015404861a6950c8419b0c187a65342106402a1e299508c05500a1a2121224308520910c107003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xc48c0c06caa62a866a428420cf2b0684037c610d44ba9a100def483812814888a0c21482223024c06206803e04c) h1bZ)
 (h1bU 0x38828329a2b132a139921a89a1084c3b2a190850ca1130eca846214251244bb2a190846529112cea84621388a244b3aa1081c3528312eac864212109444bab2118847624930eca862052e090e0190910a18302510940c80e003e10a) h1bZ))
 (h1bU 0x24671051835764725687543132210897654320146d20661d5908c411aa8198675432014689061e9950c8051896089576432103c250a255d90c804db941795684312045c489e59610c804fc9219765842310466289e596108c41190a19657842310460189a55e108c4117861c05442244246088c0c40d003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x219d941519d1d0d50484c88c42619d4d0482ad421a867534120abe90669d94d0842ab921a867543120ad430629d9508c42e60a48a76534120a7a2870150892111182288460608a806803e0cb) h1bZ)
 (h1bU 0x31ab2b82a01ab21b121098a10a84c3b2a1908401c0312eac8246100680cc2d3a18904bf49150d2e8642117d20c4abd210984bf24514cf28246117c90b2d4c21908401182ad5128246100450c908850a188282448620a207003e10a) h1bZ)
 (h1bU 0x302a302983a9aaa3311098a219084ad33a1900ba050314cb284620e7c913ac4d2118839e0c4b0f5284602e7430e02a030c128228320510640a403e08a) (h1bN (h1bN h1bZ
 (h1bU 0x4aacca084e886a22846462130eca8642181f00b54c2a1890602242f14ca64281810514c35291a086040c940a42448860c1148242450620a80c103e08c) h1bZ)
 (h1bU 0x614660410535436534221352109758641302aab1061da950c482aa1489576a40321aa6287015049210a180a884a04c06106403e06b) h1bZ))))
 (h1bU 0x180d51d60dd091d950da2865945c4848c02615d90084c4b608985764201312d812615d90840c4b6025896a0432112b482615d90084c42d08985764201310b412615d90840c42d0289576432100dd0a2255d908c403742489576421300dd08a259d504c803aa8889675431200eaa12259d50c8403aa82897654132011092225d950c48044244897654321011090a619d504c80489889867543120122612619d50c84048982987654132009e4a261d950c48027924987654321009e48a484416028c0a80e003e2c7) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x60544356755467232121354100a867542310b2540a2559d0c842c79288956743120aca48a48448842c0541244460610a80e003e06b) h1bZ)
 (h1bU 0x1323822b239c22abb28992189084bc2b218814425032d0ae862410d1114bb2c2188143b4430f2ca86205104b034c3a99200bdf28912cea84260ee0a13cc2b209903de244d12ea86204ffc60cac33a19083e80c4f0ad2846030b430e04a0320a24430610940c80a403e14a) h1bZ)
 (h1bU 0x34617654675423531265522134100a8567432104dd80a699d50c805845049a675432014f940a2559d0c84182c24986574312053f08a6195d0c84181421986754312060e90a25d950c8418318292112180a84460540940e003e109) (h1bN (h1bN h1bZ
 (h1bU 0x6e8a0c428caca6e848622418068848888509184290488888c087003e00c) h1bZ)
 (h1bU 0xcae04cac20c64a8e868624a684210cf2a684033fe20b3c52a1900cf864112eca864212898144bb2a190841d6034b0ce8624128d1152c33a1900b93442d30ae864212809134c2ba1900b95242ed12a864033f860bacc3121884fd148ed4b068402fc850e04a1120a182884a0640a206803e16a) h1bZ))
 (h1bU 0xa8ea0c8c08aea266ec442ec6422468112eac862046724444bab2010998e90330cae86024672144c32ba009198e84352aec826046712254abb2100998e48350ace8062467112542b3a081198e44314eca80264670c1453b2a090198e30334cea82064670a14d33aa108198e28380a82450610a40980e003e188) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x185d9805c1d5895148d104cc842559e10c842c2c21a658743210b0a90625d948d042da984a875634210ad2606a195cd0482941219687534120a5030704502921111882824485205407003e0cb) h1bZ)
 (h1bU 0xecc8e40d0608aacea6a862264240d0f4a84621271504b53aa19083e75052d4ea84206fe140cb2c3a0901be6442d2f4a86421278a134bac219083f2250af2d08620506450e08a03242113104886106407003e0ea) h1bZ)
 (h1bU 0x3617055076436682327452541432105869a021436f548261d5908c41bcd0898765432106e540a61d590c84199428987564312051508aa1d9504c81baa42a8765432016aa52261d95048c1aa14289765421036b6506a1d590c8058b128a8756421305dc48a25d590840d77921c03212283045108c0c80e003e189) (h1bN (h1bN h1bZ
 (h1bU 0x2aa332b1b1211a288a1908044b3aa19085fa243806814888890c141250448640a40e003e02c) h1bZ)
 (h1bU 0x767743401332544563125621075a9632140a6630a1669904c0a9a8c195a6842310a6c287014848910c180a884a06409106403e06b) h1bZ)))
 (h1bU 0xce90a606ae84c8a908ce6aec24426200cf52a846205bf804d3b2a011896dc1134eca8624057300abb450118a161a4152cae8640244a8154bab210980bea0330eac864204a21444bb2a091812c84512eac8240642a10c4b3aa100996660912eca8462056980d433aa099016c48952eca820465a120c53ab2118815624914eac842603f8914d3b2a10098f524321228282460640a40e003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x53250641627763461134223508956742310b0449248444850c0544242460608a80e003e02b) h1bZ)
 (h1bU 0xa0c0aca84e6e24ce884626a428130cea826411c621543ab2098147950330eca864031e07054bb2a18903b318552eca864031d460c532ba1180bcf14914cae84260e5c514c2bb21900c1a0d130aec82640ec431608a0924210b024888c0c415003e12a) h1bZ)
 (h1bU 0x535675046786375227364213211409857642301661092619d50c841ac308a8756432016948a2a1d950c8417f222987654230165861225d9508c05771819867543201654522a59d50c40978141c0340a44450520910980e003e109) (h1bN (h1bN h1bZ
 (h1bU 0xc20260c8ec8aa8246648a4212ead0684217991444bb29900a5e918380688482891091812904886209087003e04c) h1bZ)
 (h1bU 0x2821b0c3b2a93392b0910a198a0054b2b989204ecc1152cae642814268244bab210984f692112cae4628104e4444b2b990a049890312ace46280ff62444ab3909a04f088912ace6428132620c22602a1121230304540940e003e10a) h1bZ))
 (h1bU 0x141d8d1d9194514549898c848c4d002a159d08c413e6029a675423014df40a2559d0c4813a42298657432104eb086619d50c8410da4289765432104f662225d950c8413d18292112180a84460540920e003e0e9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x181c95951894d05cd14d0484802619d50c806ec6029867543201b5d40a2595d0c842e91289867543210b1e48a44441860c0548248448610a80e003e08b) h1bZ)
 (h1bU 0x3b2aa3b02a3239b99209a9909084c3b2a19084be8834f0ac8462136940d3c2b218904d52c152eca6482130ca244b3aa10983a928314eac824612c090cb42b9a1084d81510f4ac826410c850cc32ba09184c40c52f0ac84620ee430e02a1121218310490890c10d003e14a) h1bZ)
 (h1bU 0x282829b2b1b3a113a0921a118884bb2c218903de8454f0ca68402f7d2454bb2a1081bd030334eac86240eb8914d3ab218813972434d0ea82406f5860cabb4219083d50c54eb0c84602f0430e01a11242223045048c0a80a803e10a) (h1bN (h1bN h1bZ
 (h1bU 0x1a882321bb28a129ab119084c3b2a190860d1c0ed30a4682179c6133c4aa1900de7182ed0b26842179c5133cac19200de7142ecb308462179c3133ac492180de70c380a80c848a10a144244460640a412403e0ec) h1bZ)
 (h1bU 0x710606653741654342514232107985634120ac508aa25590c482b12228a76534102ac45065e9950c40ab10c18a76534210a54191e69590c8429d862a876543201a7618700d0890914182290490608980a803e0eb) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLLLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x636530650465453125442311208769541320b0b112a5d950c482c31817869542301af6505d69a4c8502940a2a576942130aa628700d029210a1882844844906407003e0ab) h1bZ)
 (h1bU 0xc608ceae2c08ca8c6aa8424662412ed4a842610c92153b2c209183e344530ace8260500110c33d2a0109c3134114ace842610a49144ab3a1900bca242ad30e86402e9454608a2120a123045205206087003e0ea) (h1bN h1bZ
 (h1bU 0x18332a899210a1a2908601a1120a22430604a41242243085405406103e00e) h1bZ))
 (h1bU 0x14149d814d4dd18dc9d90c5090484261d590c84173c8198576432105b490a615d90c8054d241a7568432105c888aa195d0c80571a218957643201590505e95a10c8417312889567432015ca4865da1508c41628c4796854231054e30a5da1508c41008c1796584231058e28a5d96108c41060a1c2140a24424608a20c807003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x1948dc9949994d09004c5448d03804c0842a0521224308504980a803e00b) h1bZ)
 (h1bU 0x3b3aa8398213b1a2b10929a190884bb42a19083df8834ceb086420f7d10c53b29a0904c028514eca6840306ca0d4bab1a0904a224552eac68402f9490c3cb29a0904a21850f2ca68402f9460cbd2b1a0904c01452f4ac6840306c50e02a0924214310508920c407003e14a) h1bZ))
 (h1bU 0x8d0c0a8a0e86870cca6e6ea62424421530ca8642069a30432cba11881438850cb2e8460250e20c2b3ca19081438450acf28640250e10bab44a19081a670152eca8642050d8154bb2a19009436034f2ac8462050d4153cab21180943503134ac86420550c144d2b2190095430352ace6842068c9444b2d2190812524512cb48640249490d2cbb192081a31890d34a8462049461434d2a1180925182ecb5286420550313b2d4a19009540c384282488490890a80b003e288) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x754576126631652135242341009865743201b6088661d950c482c41829867543120b5a50b0150192112212304510940980e003e06b) h1bZ)
 (h1bU 0x34323992b3839ab38a9a11209884c3b2a1908492c032f0ca86241238b054b3aa091840428312cae8264101090cc3b2a190848e1c14d2ea8264101060c34aba09184041432d0ea62840f74324c33a989203dd0c52cb0e86420e2030d02909142143045049211819003e14a) h1bZ)
 (h1bU 0x30507345654827634762421513210956874320168d106995e108c05a3221a5768423016e07025d6190c805b81a0987654321059460a61d950c84164981a8576432105c050aa15d90c840f994198567423106444929d5a10c84135122a756843210438486961d90c841910c895786423104d430a55e1908c410e0c195867423105c028a5619d08c40f98a1c0544242428610a412207003e209) (h1bN (h1bN h1bZ
 (h1bU 0x2b02b1231322190920989a84c3b2a19085ffc0940a40c48860c0548242450610a80e003e02c) h1bZ)
 (h1bU 0x18d5cc1041d550d9144988c904229d950408e9218176a8542310a3e30701510911085842844a05085806403e04b) h1bZ)))
 (h1bU 0xea4c0a604ec28eaae48506c8264268134d0a864024f6504bc32a1098131904f30ca8604245640c4bab2189012184512eac8624034a10d4b3aa190814d60352eac864205311254bab219008f844334cea8624052ca0d4bb2a181094a1c0ed30a84620500623b4c2a19008b818312eca864202a0523d432a109811f144f50ac8602429c50c3acb219081360d152b0c846204783254ac3218108f60c382282450520908c413003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x5040d9155d1cd990c948c4842619d50480e90c219867541032b4218702510905121842814a0510910b003e04b) h1bZ)
 (h1bU 0xc604ce68c0ce6a90ea2a48862420ed14a846211a990453b2a098144b6032cb0e8640302110acb3c209183ba244b2cf082406e3c90bb4c2a0918464184b12ce8642101851602a11206182844a0640a206803e0ea) h1bZ)
 (h1bU 0x19415181154e09de191218d04884c42a195d0c08546a2297568421036868869d5a100c859d9c0798564201366e605e9a14d040990948987564301265c381a5e150c840ec8c46897542031418309a5d610c8414a8a468759420314842899e1650c049080a16759843201556191a15e5080c502062a0524220c28608a212813003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x3331b2029aa09a12109a908434baa0091df30c340644450844c1140a42460640a40a403e02c) h1bZ)
 (h1bU 0x2b193a8323b312389a089a111a8543b2a1908512c04b0f3406429446905433aa1900d03a0530cea846213e2124c3b2a18903ee84530eca8642134a10cc3b2a19084f725130eca86420ff491490890c0544244460610a80e003e10a) h1bZ))
 (h1bU 0x19d00d59d6140989911d484c50c841da165080c52e422a86954230147a912a196508c052da247a98543210388511ea6150804cde94197a854213041430a5ea150840d1b8c197a584312047228a5e9610840d290a1c03212283025206209806803e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19414dcdd8159d0cc55090848425d9610804ee8a217896542310b8260661d5904c82de9248957641302ad84861a5d50c482e10c89658731240b7e18b0850290910614308504910a80b003e0cb) h1bZ)
 (h1bU 0x2b1ba13023a12c1bb228991098844bab209904bd60512eca826051c580cbc2b21081cbe44312cea82641014a144bb2a18814bc28330eac802653287043cb2a18904c71850d2ae68403318542bc34a11884b30c8d0f2a824070b430e04a1120628422520920c213003e14a) h1bZ)
 (h1bU 0x31a30b81b1b282a38a28a11192884d3b2a19083b260534eca86204ecd80d3b2c218813c3442f52ca86420f18c142d3399200bc81490ed2a86402f2434604a11242112884a0510980c103e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x6eca866cc2a80a482840426188288482890c09482443804a05207003e00c) h1bZ)
 (h1bU 0x677102053724465453232541109876531420abf1129e55904c0aa4a219a75641302ab6486a5d950c482ab0689a86541230aba187015089030c1822884a0640a10a403e0ab) h1bZ))))
 (h1bU 0x302a3b22a9bb021b12b9c3a298910a084c52b219080be8c112cea804262f620cc2bb209810af84930cea824062aa10d4bb2a10188bc50552eac860422c91454bab210188b144534eca846202ecc24d3ab219008ba25134eac846022e49243b4aa10980b81850ed2a842062dc60bc2cb219080b60d10ed2a842602d43143b4aa10818b30c384281488602910a80b003e1e8) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x65643075452673453112362108957642031a890861a6950c40aba8c1975a640132a4a1870850890511180a84490540910b003e06b) h1bZ)
 (h1bU 0x3baa0b2390231ab39b29a19090833c4aa09904518434f2ca8624114d40d43b2a190838f442d2f0a86241024a0c53b2a0918390242ed50a86240e2c60e02a11212283104906085806403e0ca) h1bZ)
 (h1bU 0x603854547263736415716121324500a85764310262f812a15d90c0498be028a5764310262d412295d90c0498b502895764231048d092255d9084c123422897654213056ca1225d9508c415b282987654213059861261d9508c416618292110580a50450520980e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x8088c6aceca6a4822a46420f12ca8024779850b3c4a9a0095e90d1806814888a109184284460640a08c203e04c) h1bZ)
 (h1bU 0x86cace864c6c4aae8a48622420130cea8642141d825433aa1900d0648930aec864033b120cc3b2a1900d0230930eca86421350c14c32ba19084fb25112cae8642138491602a03242244245108c0a80e003e0ea) h1bZ))
 (h1bU 0x60350437106554743656314225321078a56432103db211e5a1508c04f644478695430213d710aa595cd0408f522897a65431203d2581a9e550c480f41426a785421033ce505aa15d0840cf312196a584321039e1925e1690804ce5061c03422183044a0640640a203e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x746305376064354135242512108965741320b7b092a195d080c6de2218a96541023b826062a5d4c4902e00c29a57634120b761a301510911105842844a0510910b003e0ab) h1bZ)
 (h1bU 0x3b31023b329029a1baa8991a09084b3c2a1081c058834cf0a842611c92143b52a08194a934152cae84621284924bc2b2189042f1452f0ac86204fdc50cc3ab218904460c530eac8620516830e04a05242143015108c0a80c403e10a) h1bZ)
 (h1bU 0x39a82a3302a391a0b90a18929b04bb52a1900b844832ceb486402e0d10bcd32a1188384304d2af484620e0c91602a030c1882882883405206803e08a) (h1bN (h1bN h1bZ
 (h1bU 0x8cae462ca62426a48486a20150eca864037f0a0cc3ab21810dfc243806814848a10a1822824908c0c80e003e04c) h1bZ)
 (h1bU 0x1990d1541099d51450c4c988422595d0408ea5d01a697542310a7a313014888a1091822904906089806103e04b) h1bZ)))
 (h1bU 0x3b1b02a31b929c2a28c30ba10a89a102c35480a1918fa8130eca8624063a8244bb2a190818d88930cea8620463220cc3ab2190098a50930cae86420619144c32ba118818244914eca864024f8a4453b2a19008e828914eca862403a4a144bab2180917625112eac846025789244b2ba101895f24580a44430602940c80e003e1a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1d0140d989518990d48490454c261d950c842d65088a76541032afc50b024818a108980a90490610980e003e04b) h1bZ)
 (h1bU 0xac02e0a8ea6a8286464824a26c112aec8620510620cd3ab21900c8560350eac864212014154bb2a188147d50334ace8620521090e04a0524214248460610a80e003e0aa) h1bZ)
 (h1bU 0x140991a1c59d4c554d150904cc88401e299508c41b17008a7564320146380a29d590c84118e01a87654230146340aa1d9508c4118d019876543201636c0a61d950c8418db01a8657432105ac88aa195d0c8056b2218a675423105ac50a299d508c056b141921112142844a0620980e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x2028b29322b21b11289a18804c33aa19085f9c0521228428602a2122230320520910e003e02c) h1bZ)
 (h1bU 0xc60aa0e866cece4c4a84a242628130cea8640341e814c2bb2189050948530eac86240ff8c14c3ab218814d530312ace864213e8944c32ba189043f24530cae8620520090e01921122123045108c0a80e003e0ea) h1bZ))
 (h1bU 0x65054064254176382776113423215098756432105258066159d0c84148222976584320151c8869d9610c085419c089756423104c4606255d908c40fd941986754320150c3819e61508c40ef8c468975421303ba3099e61508c40d90c168759412304ee2899e16508c412a8a168579421304661899d62508c40fa061a0522228424608a412413003e1c9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x180dd08d58dd05954449510c802a5d9508c42ec5028957632410ae10922559d0c482c14228956743210b1f08648448602a0922230308540940e003e08b) h1bZ)
 (h1bU 0x84c6e80ac6ce8ae6262a4ac824130eca8642139b044c3ab2189047d85130eac846212e610d43b2a10984e248514eac842613509150490514180a84460640a40e003e0aa) h1bZ)
 (h1bU 0xa6e8cac6eb086ec8a248624420152eac84620ffa814c3ab192083f084930eac86420f8610c4b3aa19083fd29130cea86240ff0a14888a0c0548244444610980e003e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x655605645421332113240c2141240c42850a0924224310504980d003e00d) h1bZ)
 (h1bU 0x6735045366771414214232350a867534210ae540a25d58d0842b81248957643210ade48a42450850c0544242460640a40e003e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLLL : E19B.Tree :=
  h1bN h1bTRLLLL (h1bU 0x52773645016754456305767832314212096785431200a980a59e150c4082a60198567431200a708a6159d0c40829c2187a65431200a4a0a1e9950c40829281876a5432100a29121da950c48028242876a5431020a09069965d004c8279a07a8654312009c609ea1950c40827181a78564302109a581e9a150c840251447968543210084509e5a150c804211415987642310096491a9d610c480179226a7584310205e4861a95d0c840260a876a5843120088289da9610c408220a1587a64231008c19161e990c4801f062587a64310207c18688484890c21180d003e327) h1bTRLLLR

set_option maxRecDepth 100000 in
private def h1bTRLLRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x766503606435415253441321207865a40321a8c4869a2550c482a78c176a5843021b0228700c9089108988282448620a207003e06b) h1bZ)
 (h1bU 0x282ab202b223b1b9b21891891084c3ab21081c27a034ecb0862410a1114d3b2a098142428312eac8062508470434ba9a10841d1914d2ae84621034515343aa11883950c930eca86204f1030e0492110a14308502940c213003e10a) (h1bN h1bZ
 (h1bU 0x954c90d0d09450544c802615d90c40b0ab01c0541248448842a2122230304540940e003e02d) h1bZ))
 (h1bU 0x8406250713756624774554323121098756432104c32065e1950c48161a8298765432104b0a069da150c8055824196a7542013598581e9a1508c04eb941796584123059448a2559d08c4106921986574312046628a6195d0c841130a17856942310582191e15a508c411c861c09422214306208a0c20d003e189) (h1bN (h1bN h1bZ
 (h1bU 0x1cd51d85588548d9490c4490c02a1d590c806ed2219867543120bb250a25d590c806ef9289875643120b3648b0150190912218304510940c80e003e08b) h1bZ)
 (h1bU 0xac0a40a846cec6c8226848624a130cea8620538620d433aa190848560350eac862053a940c532ba19084ef24534ace8620527490e02a0924214244460620a80e003e0aa) h1bZ))
 (h1bU 0x31c3a9b12b82a21338b38a4090a192842cb50219099fc4114aec8204662304452bb20091988c0912aec8204666f0144b3aa00991a0a1112cea820646828244abb218900e685112aec8264039a1244abb2109813c84530eca84620599444c3b2a190816650930eca86420669414c3b2a189011245130eca82640449124c3b2a109813044530eca84620644c44c3b2a190819130924220b014a0508980e003e228) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x620305467416635153424531208967543012b1c50700c828910c1812884a0640920e003e02b) h1bZ)
 (h1bU 0xaca8a6ece442c82ea268442680150eca8264123512543ab21018c8a44330cea86421194a44c3b2a190848725112eac846210fc9250190511218302510940c80e003e0aa) h1bZ)
 (h1bU 0x191d1954dd949c98455d084c4c9002a1d5908c41b9601987564321067f08a61d590480d45c21a876542301662912a1d9504c09442419a7654231062e51261d950840d781419a7564231065649261d590840d12921a11212283025108c0c80e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x302b9b28b1aaa31918910a05432ba18905fc44381280c90891089812884a0610980e003e02c) h1bZ)
 (h1bU 0x26043660525315534624131209876543210a418068848888509184290488888c087003e02b) h1bZ)))
 (h1bU 0xa8e8f0aca87040aecf08c86264462214d2b0862404b2a044abb219008baa030ed2a846204ae2243acb219008e1882f2d0a862404b15052cb3a19008ba5034ceb2846204ad1252bb4a19008e1442f0d4a84260474a13c352a18810f6282f0cb484260498913c32d219008f32432d14a84260498614b452a19008f31832d0b484260474514b42d218810f614380a48428620920c207003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1c4159c151944d5194904c8c842a195d040ca8da21a867541032b3c18702510903121842824a0510910b003e04b) h1bZ)
 (h1bU 0x2b3a190b3932329ab892298990054bab21188467a0530cae8426115a114c3ab2190846184312cea86421150a44888a0c0542242460640920e003e08a) h1bZ)
 (h1bU 0x160583437264736525647452312100986574132067908a619d508c41a13089867543201682c0aa1d950c481a0282986754320162e522699d50c841781429a675432015e2506255d90c8053812889576413204be48a255d904c0967121c03412444504888c0c80e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x80820a8acec2a6446a84620d0f2a620857ca213c52ca18095ef15182282481860a0928221320520910c403e04c) h1bZ)
 (h1bU 0xce6a08eac86b0a86ec84226442012b0ec8642143780453b2a19084f6c0350cea6840334e81543b2a18903f0a0330eca8604334d824c33a9a1083f060314aec864213c89254b2ba18904f224514aec8620533090c888890c141250450640a40e003e12a) h1bZ))
 (h1bU 0x664851567054673473821435322107985642310497092a1d950c8411aa24978564201345a8861e5950c805261608967542130480509e9a150840d0c1417a856421303ae48a29d590840cdb1218697543120488309e61950c841150647968543021474189a1e550c04917861c0542240c50620920c20b003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x191181c14d5d9d0854c8c950441e2558d0842e2428a986532410b8891269d950c842e094187a5642310b82285ea559048c2dd8627a95643210aee18700d0290914184282460640920c803e0cb) h1bZ)
 (h1bU 0xe0a0ac4d0a8e6cea628646842212ceb08642131e11543b29a100cc64914f2ac86403320c0d433aa09904b128550cea826050b8a0d34aba11884b51492f4ac862051b050cbab4218904010c54d0ea846032b430e01a21222223045048c0940d003e12a) h1bZ)
 (h1bU 0x30282b131aa3933a98a119a1088533c2a11883b84852f4ca82406ed4c0d433aa09813ac2832f4ac82604ec850d2bc3211883a30c92af0c86402e7430e01a21212243045108c0910d003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xcac8a66a68ca4826824240130eca8642182680d43b2a189060825181244442860c0948248442610a80e003e04c) h1bZ)
 (h1bU 0x30505476437516415221332408765934102ab5085ea194d0482ab1827856a43210a7048a699610c806a39218697523410ab831304504921109882814485205407003e0ab) h1bZ))))
 (h1bU 0x21915d1a1815101d4c560588a1cc48cc84261a9c410c84eca0987564321011322261d590c4083dc8189657431201130a22595d0c0483dc2158a671403213a982a15d908c4044a44a8576413020f6906a559d04c8044a24a9567403120f688615da850c084e9c09a7654123011260a69d95004c83d9818a6754213011250a299d5040c83d9419876543210140382259d50c8402e8c8a9765423100ba31229d95084c0310c298765432100b83066195d0c840310a8a8756413200ba2922995d048c02e8a2a9657413200b8286615d90c4802e868a8567423100c41926959d084c02e86289567431200b8187015048a0c214813003e387) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1591cd590151cd914c844c88425a1d50840ecaa819687541320b2258225d59048c2971228976540231a9c4865a1d5080c6ca0a19768543210b1a1a301504911106183084a0890c80c203e0cb) h1bZ)
 (h1bU 0xab018ab239a1bbb29b2920910844b3aa1180c4828352cae8642112091434baa1900c481834d2ae8462112051610a1121221304510884c807003e08a) h1bZ)
 (h1bU 0x18151161cd8dc8d90d491c48c854401e29590c48187f008a7564312060d806a59d50480d76502a87654213043740661d950c08534b0498765432104ccc06a1d5908c4186224a87564321061488625d9508c4186944897654213056850a25d950c0854b141909122182824a0640940e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x3101ab28131aa9a09208a19044b2ba18095e4842f4d0a6824179ca14c352a18095e50c384284482888c11242223024c0680a803e06c) h1bZ)
 (h1bU 0xc08e46aca8c4e68a2c2a2846640150eac8640340b01543ab21900d01a0530eac648213e2124c3ab2189043984530eac8642138210c4b3aa19084f729112cea864213c0a14888a0c0548244450610980e003e0ea) h1bZ))
 (h1bU 0x6476024052361487617513253412078a5642310393209e295908c40e4481876594321038f08a6195d08c04e34219a8654231038ac069a1d508c04e22416a75843210386486269d508c04e10c1a5869432103821a1e5aa10c840e0061c0942228288460640a10a403e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x60254573654625331413225100967a543210b6fc02a5d9508c42bc5019857643201b38c0a48442850a0522230310540920e003e06b) h1bZ)
 (h1bU 0x3b02aa33a039b39329a0a99891084c32ba09814a484314cea82460f9ca14533aa0901c9628334cae842611b4914d3ab2188147a2432f0ca684032846443cb2a091847a1852d4ae8426100851602a11242223105028a0c207003e10a) h1bZ)
 (h1bU 0x101d9d958151d090dd908cc488c4542159e80d085c062098765432106ef80a61d950c805bbe01985764132067b08a615d904c099ec21a87564312067a88aa1d590c4099ea2198765413206b660a61d9504c09ad981a8675431206b650aa19d50c409ad941a0922228308520910980e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x1ab131b129a20a91920a880452bb2190860024940642442860c0944250442640a40e003e02c) h1bZ)
 (h1bU 0x56681065056674514322433210a756941032a88886a25950c8429d98886a5941302a6c287085019090a1822824904c06806203e06b) h1bZ)))
 (h1bU 0x3b0b21b02a182b9238b41929a110a883544aa190817fc4130cea864205fb00cc33aa19080f084930eca864203b210d43b2a18900f044550cea862403b110cbab42190817938134eca860425c8c0c533aa190097228330cea864205d8705343aa11880c51892cf0a84260314614b43aa19080c418352eca864203f0524d3ab2109810b14552eca860423ec50bcb42a190810b0c912cea862403f03144b3aa19008fb0c340a48448608a212813003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x2647055352634736451234210a865742310b5288a814848910c180a884a0640920e003e02b) h1bZ)
 (h1bU 0x32b830830a21b2a39aa18911a9083c352a118847c5410f4ca862051ed40d43ab209183c34454f0ac82406e8110bcb42a109847e284f30ac68420fc8942d433a118844a244b14ce8260513050e08a0320a183044a06406406403e10a) h1bZ)
 (h1bU 0x60547548232565465642723131140076a95410326bdc02699d5084c1aee01a9765412036bb409da62810c85abb209867540321428c2225d950c0490a304987654301252c8a2619d500c8557a24986754102361488625d950c04957928896754032152c49225d95004c98512290912218290484604a80e003e189) (h1bN (h1bN h1bZ
 (h1bU 0x22ab3a033aa2a18909191884c33aa08195f81c112eca684217c0644c33a99200df0189812844818850c148241450608a812403e06c) h1bZ)
 (h1bU 0x1b82833a29bab89431a32889192044bab2118845730912eac864211acc144abb2118846828912aec864211d0a160292112212301510940980e003e08a) h1bZ))
 (h1bU 0x603505404537634317126142213650987564321050b0a261d950c80540c21a86754231051090a69d9508c05261849a675432014de4a2699d508c053e124a05242223015108c0a80e003e0c9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1580c1d49952090c950c50c448261d9504c0ae5a218967543210bac4a261d950c482ec8e07986541230bae3061e594c9042e20a49876543210a922861da54c8502e10628967541320a981870150191111218304520920c115003e10b) h1bZ)
 (h1bU 0x312b302981b2a1a3c11a0a8a11084b43aa091849a8454d0ea8420726910c4bb29a1084a125152eca64803284925343aa09184de1852d0ea8420737860d343aa190846d1452d0ea846031b450e10a0322222302508920c807003e10a) h1bZ)
 (h1bU 0x281abab38322a3ba3209910990844bab21081be884352cea84260fb58152bb4210983b94452b0ce86204ee910bd432a10983ec304f0b4c86402e8834604a11242212884a0504980a403e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x1819409904d14d490844c2299d4d008707502c1120628424608a41111882824c06106803e02d) h1bZ)
 (h1bU 0x1418c1918d4d19d44d1489084422559d048c29a3019587642031ad8a05a561d0c482a71416759841320a781930250292112210a50450610980c203e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLLRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19d8d8114051510d08d4548c842a5d94d0482b69889875643210b02607085029090a1822824905405806103e04b) h1bZ)
 (h1bU 0xec4cc08608caa90c6a8264a2642130eca86204f4610d433aa11883aa44534cea826050f0a0d433aa11883f924550cea846030e090c3d329a1083e51512d0ea8462102451604a1124221310502920c207003e0ea) h1bZ)
 (h1bU 0x80d1d4d8119595d1e08d50c48448261d9508c414e421a9765423105f2c0aa5d9508c057bb01978654321042490629d5904c813512289756423104a848669d95084c1788e067985432015d03061e559084c1720a287a564230139828625d94d084160868897654231054a19225d950c840ff061c09422484425108c0c215003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x7641012542776655324533210086a9542310bc7c02299d508c06ee6028a67542310bb9806a1d950c806ee502a876543210bb9406619d4d0806ee3029867534210bb8c0644444860a1128228320520920e003e0eb) h1bZ)
 (h1bU 0xb3a8282a391b243399a1290a18844bb2a0901c7984314eca826410589154bb2a1180cf51c0f50ca8264110c613d4b2a098143c1834f0ac86420ed851543ab20901b9b14334eca86421284344d3b2a11884530c534eca8460312c30e02a11212283015108c0c814403e14a) h1bZ))
 (h1bU 0x2439b9b3aa0ba129a8b22329009100984c3b2a19081adc0930eca862406b7014c3b2a18811adc02d4f0a864206a8a2353c2a18901aa284d4f0a862046a8a0cbd2c219081aa1492f4b0862406a8514bd2c218811aa14314cea86420694344c3b2a190812e0c930eca862404b8314c3b2a188112e0c348244450610b011819003e1a8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x158d1d59954d4d084c50908402699d50c40acc6029a67543102b23412255d908c42b34248957642130b1f08a48441602a1128228310508980e003e08b) h1bZ)
 (h1bU 0x32a382a1bb23aab232989118890042d3b21881499e0150cea8402707a825433aa1188420a0330eca8640325d81542bb21180c9524952eac8406324c914888850c142250442640a40e003e0ca) h1bZ)
 (h1bU 0x55763307647568276532421321140987564320167908661d9508c41bbb04a8765432016b0c06a1d5908c05b8224a87564130269688669d950c841779829a76543102444606619d508c4195944a9675413205e250a699d508c0512941c0542242450520920980e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x88caac8cc6aa4626824240130eca864217fe81542bb21018df824581240c48860c0548242450610a80e003e04c) h1bZ)
 (h1bU 0x119815011558cd9d44d08c848421e595040ca981818976532410a524921a5d50c806978c19678532140a5c18b0450290914210b10504910a40b003e08b) h1bZ)))
 (h1bU 0xd04a08caea6c6ac8086eae4c68242241314ca8642056a3044b3aa010991788312aec8062450a1244abb201098bf842f0d4a846025695054bb2a101891750552eac860425091454bab210188bf44534eca84620588c24533aa1900962291152ca8062435852454b2a00990f6145152ca804263fc50bd34aa18108d60d0f4d2a840623fc313d34aa08118f60c384281488602910980d003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19491584cd485944d5090c8402a19d50c842d22428a65742301b4848700d0292112212284460620a80e003e04b) h1bZ)
 (h1bU 0xa04608c8caaec8ec48426a622410f2ca862411d0b044bb2a09813cd28334cae846210f89154b2ba1900c2a2432d4ae8462116c514c2b3a11883bd0c930eac86204e4430e04a1110a183105028a0c20d003e0ea) h1bZ)
 (h1bU 0x19cd41500d15989dc998d05088c4542615d908c05a5e02985764230167b412615d908c0540d02985674312067688a61d950c8418118898765432104ea61261d950c841299829867543210554522619d50c8410194290314214301520910980e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x3a931282a31b2909a08a1905342b9a1085f144334d0a482617dca13c32ca1900df40c382288444844c11412503024a0640b003e06c) h1bZ)
 (h1bU 0xe808c0a8ea4e6ca4c6a46262428130cae8460341e12543b2a11884ed44552eca86205398c0cc33aa1180d0428912cea82605394a0e01a0524224308508940980e003e0aa) h1bZ))
 (h1bU 0x306517675654435271723242143100a8567432014e1812a159d0c84137e029a675432014dd40a2559d0c4813342289567432104d3086619d50c84124a44986754321043c90a25d950c8413698292112180a88460540920e003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1cc1d541199d14c950844d0c84261d950c842e5421a976543210bacc06a59d50c842e98e0a976543210b803061e594c8502e68a2a976534210a702861d69890c42e68649a67543120a701870150491114142248460640a112803e10b) h1bZ)
 (h1bU 0x4282831b9abb2bb3a198a12091084c33aa18904d088550cae8260534110d4b3aa09903e728552cea826052c0a0c4b2ba18904b024512cae86204f9c90cbc329a100cb21914f0ac648212c852610a0920614308504910c807003e10a) h1bZ)
 (h1bU 0x282011b32babb23a18a192918884b43aa18903b8884f14ac84206f40c0cc33aa18903c728530cea86204ef8a0d34ab9a1083d31510f4ac82604f4850d3ab4209183ce0c52d0ea86402f0c30e01a1121218310504920920d003e10a) (h1bN (h1bN h1bZ
 (h1bU 0xaa8cc6cac2828466a84420134ace684217e494543ab219085fe24380641448860c0944250448640a20e003e04c) h1bZ)
 (h1bU 0x18d9c41094d8e1cd590914484259d610048eb1a217896543210a5e606255d90840eaf1219568732410ac21930850890910611304504920a80b003e08b) h1bZ))))
 (h1bU 0xa6cb0ec4108a0a86eeac6e8628424212cf0a840623bd214b3c2a10818eb4832ceb0846023bd124b3ac210098eb4434ecb086402390e053b42a18108e4340f30ac846202a8c23cc32a10980aa304f0b2c842602fca13c34aa10818b1282f0ad2846202fc923c32ca10098b1242ed12a8640236c643ac4b210980e1184ed0b28604236c543ac34a11880e114944240c44844c214807003e208) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x610156046365754532443212109867542103a89085e561908c42998648a57640123a4618704510909109822814a0520910b003e06b) h1bZ)
 (h1bU 0x1882a1bc0230b2bbb2a3290991084d33aa1180c5028314eac84621178914bd32a1180c5e1830d4ae8462114051604a2122210b08520908c207003e08a) h1bZ)
 (h1bU 0x85046605446372375763214531210879654310264b206a1d94d048191282a876534021642a06a15d90c48192242a8576430126469061e9950c0858e1608a576432105cc512295d90c408f194189657342106204922595cd04096312197658342105ba291e59610c481900a289657342103d42865961cd084152864685793412058818a6159d0c84101061c0940a284286108c0c80c803e209) (h1bN (h1bN h1bZ
 (h1bU 0xac0e0aa28c824c6a864642130eca680257b700bcad3211885ec0c940a42450850c1144242460640a40a103e04c) h1bZ)
 (h1bU 0xe20a4c06ac8c710e2a8a4c62482112eca826053a220d4bb2a1180d0044914eac824613689154bb2a1180d041c1134ca8246137c6144d32a0901c3c1834f0ac86420f40514c3ab20901cc814312eca864212c834453b2a19084120c514eca8640303830e02a1121218301510940c814403e16a) h1bZ))
 (h1bU 0x191c995811415cd5211ccc4850c841e62950c8410ce209786543102431805a25d50c480ea42268975431023ab0869e61508c40e1224a7985420134028866a1950c048f51289a865423103ea4921ea550c0850b8c287a654230142c2925e995080c50a8a2a2122222302520920c087003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18c1c1519108c98d4850858c54261d950c842e4d08a865741230b8e88a25d950c086ce9488976542031b8c50b024828830c180a884a0640920e003e08b) h1bZ)
 (h1bU 0x301281b902a12b2a33a098b19208453ab211884aea08af0d2864032b610cbd2b21900cae51150ed2846212b511452cb219084ad284eb52c846032b460e1090512180a443204a05207003e0ca) h1bZ)
 (h1bU 0x100a21ab82b8b3aba328a19319084c3b2a0901b8a48330eac82460e291144bb2a1081b8a28312eac84260e289143cb2a1900b8e1830f2ac86420e3851608a0924221421620a10c407003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xac4e82c48aa80684a620426188284490884c41412443804905407003e00c) h1bZ)
 (h1bU 0x63618024667754521434325109867543201a92506255d90c8429f9288976541032a684865a1d50c806a68c19687540213a9428700d0290912218304510940c806203e0ab) h1bZ)))
 (h1bU 0xf088ca0a4cc0a26f0a248d02646428130eac8206452e114bc2b2009194b84350eca8642052d2453c32a118094b4892f0ac8406261cb03d432a09810c9289350ca80426510a0bd42b20981144249350ac8042632490cc3ab201099871c0f14ca86240324644c532a1018944184f14ac86240510544c52b210188c91454f2ac862403403454bab209810d00c90f2ca840623403144bb2a01098d00c342242450604a051819003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x14180c49854994d08c44c95902259d50c842d6441a875642130b5aa0b0450492108980a44460620a80e003e04b) h1bZ)
 (h1bU 0x3a02901b233aab3c218a91a190884d3b2a18813eb28314eac82604fac90cbd32a09813eb1830f4ac86204fac50e01a09222283085088c0c806203e08a) h1bZ)
 (h1bU 0x73640327316575462765410245231097685321406c88c25da148c501b222879685312406d44c1e5a144c901b512876985312406cc2c1da6144c901b30a8d0150210b014886106086203e0c9) (h1bN (h1bN h1bZ
 (h1bU 0x3022a3232a13190909aa898054b2ba1180dfac0520624430602a1128228320508920e003e02c) h1bZ)
 (h1bU 0x2990b28b0329a9ba1920319092084bc3291a085141492f0ca46281450513cb42992085140c8f2d0a6428145031680a8108580a48460640940c103e08a) h1bZ))
 (h1bU 0x650548041253764765813341221360975684213054888a9d9610c841511c079856420313da609e61590804d289818957643102542506615d9040c9518e06978543201386311a25d50804d008c16975843210540291a255d080c50a8a267598340123d41a1a165d0c84128064a1124221421608a212813003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1808d59518855cd051450c8c802619d50c806eee029867534201bbd40a6195cc9042ee1249876543210ae048a42450850c0544244460640a40e003e08b) h1bZ)
 (h1bU 0x34339302a2ba1b1189a922091884c33aa10984e888550eac862052f510cd3b2a09904da24550eca8462139870454b2a09814df18352eca8462136c52543b2a18813b614314eca864212d034453b2a118847b0c514eca84602fa830e04a0322218308504940c814403e14a) h1bZ)
 (h1bU 0xa0c6a0caea6ca8e8684262484212f0ac8460303e124bd32a0901c125034cf0a82460f1921533c2a0901b96482f2d0a82461044a12d3c321188401244b12ec8640304050e08a0320a283044606406206803e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x151435433451224532100c0340a44444860a1128222320520908e003e00d) h1bZ)
 (h1bU 0x20c814dd185d21d8d5105484821a5d50c842ba8c1976a542310a6619304510909109822824a0520908b003e04b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLLR : E19B.Tree :=
  h1bN h1bTRLLRL (h1bU 0x159d011959145cc11d9d660a09448c44c82a5a150c8403e4a087956423100f72065e15908c403b42497856413200e7085da56108c403e340a9765432100f6c06a1d950c8403b248a8765431200e69065e1590c0483816089765413200a451225d95048c01b942897654123006c506a595d08c4034124a9756412300b648aa595d0480c2d121a8765403120e03821a5d50c840340c887965421300b630a1a5d50840c2d0c1a7956431200a42a29e559084c01b8a2a79564213006c28695da10c84022868975864231008a1925961d084c020062965874320107e187015088a0a111819003e347) h1bTRLLRR

set_option maxRecDepth 100000 in
private def h1bTRLL : E19B.Tree :=
  h1bN h1bTRLLL (h1bU 0x38131a2c22c132329bbb0a8a9b93a188990032cd3a1900827c8150aec4208609b08542bb09021826c1150aec2048609b022b54ba1900827b0114eac4208609a88453ab09021826a1114eac2048609a824c3ab190a001392130eac4628004e444c3ab109a001390912cae6428008240c4abb190a00138a112aec4628004e2444abb109a001388930ace6428008220cc33aa190801c4a130cea68420071244c33a9920801c48912cea486200951844b3aa118802545112cea864200951244bb2a190801c32112eca68420070c444bb29920801c30930eca48620094984c3b2a118802525130eca8642009492422602a08a10e003e386) h1bTRLLR

set_option maxRecDepth 100000 in
private def h1bTRLRLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x40250426347756351241532108976543210b01406259d5008c6bf0e07a85643120aa82a225d94c9042938a47a68541023af6187024828910c1842814a0640a212203e0ab) h1bZ)
 (h1bU 0xca0a6e0c8a4aca90e646282846212cf0a84261091215342ba18903e34452ceb08620508d10c33d2a1009c20340f50ca8460306cc23d42b2091839c244ad30e84602f5450e04a1120a183105105046806403e0ea) (h1bN h1bZ
 (h1bU 0x9d9411914d04858c94c421e59508c4309a818967534210c24485e165850c830a062c0541244441860c4122228304520680a403e06d) h1bZ))
 (h1bU 0xc185d595d914d1de088d490850c402a159d0048d2f608a85674013259d80a699d50084d2fd089a6754021359d4126195d0c8415dc28895674132058509225d95084c166a48897654312059890a61d9508c416598892110580a84460540910e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x640305611267235125342531409876543210bbf0a2a5d590c806eaa219a76543210bb250b0150190914182290490620980e003e06b) h1bZ)
 (h1bU 0x31ab830831bab2a3110a1aa109843cab2118845d9030ad4e8624102220d4bab2190845d6032cb4e8264102120b4c3d21890408242b12f48264102050e10a05091412283205106407003e0ca) h1bZ))
 (h1bU 0x2caa0900ca68c6e6b090aec68424421314ea8026466a3044b3aa190814588512cea8640251620c4b3aa118810f84512cea8460243e10b43d2a081919a54152eca846205154154bb2a118094550352eca8642043d1154bb2a190090f44334eca846205a4c14d3b2a118096930314cea864205a4a14533aa190096928330eca846204dc52454b2a11880de145152ca8460237850d433aa19081370d0f4d2a86420378313d34aa19008de0c384282488610910980d003e288) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x650350562643426412324131509865742310b5c8926195d0c40ab3a218a67543210aec51280c848a108981290490620980e003e06b) h1bZ)
 (h1bU 0x84ea6af0c8ace842c2a6264840130eca86241236814c33aa118847328930cea86421180a14c32ba118840a24930cae86421158914848a10a180a824908c0c80e003e0aa) h1bZ)
 (h1bU 0x1810c1519d0d605e18d85c8544c8902615d90c049b860498576431026e180a615d90c04997d04985764310265f40a6159d0c8419d224985674312067488a61d950c8418e98889756432104d261225d590c4813498298675432105b8512619d50c4816e14290314214301520920980e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x2ac6c8c684a84a64682a20140a44444860c0541250448640a40e003e00c) h1bZ)
 (h1bU 0x19590054c185d950490cd4908425a9d5040ca8e0c18675943021a34287014848a10a180a904906089806403e04b) h1bZ)))
 (h1bU 0x4ac0c8aca90eea860ea8c62268644210d2ea8602437240cabc32181092388350eac8642048980d3c2b211881215094f0ac8642038d40c3d32a19009202c112cea8624047ca13d342a18090ad28334cae84260354914532ba18090d02434d2ae8462047852534aba109811d1454d2ae862403d850bab54219080f90c8ead5086240308313b2cc219008b30c380a824304a08a0c80c803e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x50567632462734432121341508967543210b33106a1d95084c2cda228a75641230b1048b045049050c180a844a0640a40e003e06b) h1bZ)
 (h1bU 0x40aae6086c2cb0ec428a648624130cea8642105e115433aa118845b24550cea8460311c90d4b3aa18904651c0ed50a864030f060d3c32a11883c71454f0ca84602f3450d3b4aa11883d30c94ed0a84602e3030e01a09242242844848c0c415003e12a) h1bZ)
 (h1bU 0x141d14095951ce1921d0490c4d848225d5908c059cc24a86754230166c91261d950c4097a2418796543201654581a61d50c48174142798654210344850629d59084c0ed1228976542103534485e25590c841908a887965420315f6289da2550c8412d8647968543021414189a5e150c04929061c0544240c486108c0c20d003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x32b032a31a2aa091892190834bac21018deb145812884818850a1812904906109087003e02c) h1bZ)
 (h1bU 0x320132aa33983a33a9aa0991908853ab421900d0638112eca824611c4c144bb2a0901c4230312cea8246109ca144abb20901c1628330ace8420742c704bc32a10983981852f0ca8420729060cb42b9a1084ff1512f0ac84620fd4514c2b3a11884ff0c92eb0c846210ec31602a1121228421608a412413003e18a) h1bZ))
 (h1bU 0x21745660340571548673543132210698a5413204838825e1950c409206016897542310365091a25d50804cedc21a98754213036488aa61d50840ceda218a7654320144e49229d950c0851912297a65432014642925e9950c085138a2a2122221308520910c087003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x614750720766554543261332109567843120b7f0869961d0c842dfa41a875634120b76606a595c90c42e6924a756834210a744861a5d4904c2e68c29578634120a7430704502921111882844445205407003e0eb) h1bZ)
 (h1bU 0x2831ba2b0312b23a1a09928990833acc219084b384352cea684213018154b3a9a1084b46034b0ec682413111152c3b1a100bc8442d14ea8642130cc13453aa19083cf302ed50a864032c860ab3d4121884c20c8aed3068402e9430e10a0922221284490540940b003e14a) h1bZ)
 (h1bU 0x3231ab83929302a38b0a99211a084c33aa09903b260530cea82604ec580d432ba09183b044530cae82604ebd10bb4c299200ba5148aed5082460eac31608a0920a18290488540940c103e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x38332a31b9a99228a0918904bc329a010e07482f30ca8620581490bc4b2a118860614930cea682418103143b4aa18815f10c3812814818a10a184282460640a20c803e0ac) h1bZ)
 (h1bU 0x1d19415901855950548d08cc8426195cc5082ad504a765940132a9c8869a5d4d0482ab0c8a576940123ab2287014908830a1842844a06089806403e08b) h1bZ))))
 (h1bU 0x50276143876638527254618648534121008597643210139c01d61a810c844de209a7651403210781269d9450c0841e029a76514320107806a19d50c08432504a8675432010c940aa19d50c8403250198765432100cb09261d950c48032c2298765431020cb08661d950c0843230498765432010c8c0a61d950c84032301a8675432100ca892a19d50c48032a22a8675431020ca88661d950c8403518498765431200d460a61d950c40835181a8675432100d4512a19d50c48035142a8675431020d450648448510940980e003e2e7) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1635427601637525344153210a865742031b28886259d504c0ac90e08796542130b1830aa1d59040ca968a1a867543210a561a3014888890c1842844a0640a092203e0ab) h1bZ)
 (h1bU 0x6c0ac48e08aa8cd0e88a4226462130cea84620f6611533c2a1900bd844312cea6480306c924c3b2a1900c302430cf2a8624110c6153b42a118843e0c52cf0a864030b030e10a1120622302508920a80b003e0ea) h1bZ)
 (h1bU 0x191d5015dd9415150d8dc4c4898c842a5a150c805854a079658421304d7089da5610c08585340a6985423104d6911aa255084c1081426a895421033ca505e296508c41080a478a59420133ca2869e5950c84149864897564312052618a61d950c40957061c0341228282460640940c803e169) (h1bN (h1bN h1bZ
 (h1bU 0xca680202aca82684ca44862184281488888c11412283025405806103e00c) h1bZ)
 (h1bU 0x2c02b02baba241b3b1a1908991084b42b9a1084ff84350cae864213fd10c3b2d21900cf738130eca86421374c14c3b2a1900be030314cea86421288a14533aa1900c1d2832d4ea68421288614b53a9a100c1d1832ceb0846213f4324c3ab219084d70c530eac86402fcc30e02a1121228304520920980a803e18a) h1bZ))
 (h1bU 0x48e26e2a26c8a24c84a6ec64ca64802190290490620a80e007003e008) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x141518d1d1d5d890558cc848421e595040cad51818965742310b1a4926195d0408eb59218697543201afa30619e54c4902c28629768543120ad818700d0290914214310504910a40b003e0cb) h1bZ)
 (h1bU 0x22b029822b13aa3b1918aa118884bc32a188149f2c112cea64802fd0a244b3aa189046428552cae8264127891543ab2099049f1c10d2ea8620527860d34ab9a1083f41514d2ae8260519050cb2c3a19083ab0c54acf084602eac30d01909122183085049411219003e14a) h1bZ)
 (h1bU 0x47350576256435447632712631210078a65432106fdc0229d58d08058e6028a75634210639806a1d950c8058e502a87654321063940661d950c0858eb04987654320163cc0a61d950c8418f30198657432106fa8926195d0c841a4222986574320169088629d950c841be9448a7654312069050a29d950c409a414190914214290490620980e003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x322b189193292a19a289080543ab2190860024380641444860c0944250448640a40e003e02c) h1bZ)
 (h1bU 0x70664130626554514334252109857634210a7f4069d618d08429e2419765834120a7248699e14d0482a08c19586743120a80287014848a10a182288460640a406203e0ab) h1bZ)))
 (h1bU 0xc064ae0a90e86c26c850ce28822464a0cb2f4048625e310543b2a1881177c0950eca860245df014c33aa1881176a0930cea860245da814c3b2a190817584930eca862405d6114c3b2a190817484330eca86420395124c3b2a18900e544512eca864205c4c244bb2a189017130512cea864205cca244b3aa189017328524224301510940980e003e1c8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x50260562465763413253142108976541320b523821a9d508c06ba8c1a875641302a8c28629658d08429c8687958640213a3c18700c888850c1842844a0640a212203e0ab) h1bZ)
 (h1bU 0x3030ab02a2a2319aba11a990890434baa1081c7b5032d0ea82460ebd115343aa0901b84442f0d4a842611e8a13ac4b210983bf0c4eb12c8420706430e08a0320a28310488490640b003e0ca) h1bZ)
 (h1bU 0x1d5814951c195114da09cd0c84c448261d950c805ae441678a5432016a0c8225d9504c817cb028a76542310446c0661d950c48156222a87564320141088629d590c481819228a756432014ac48669d950c481ad8e0879654320166c305e25590c841920a887a65432013e428625d9508c419006489765423105be18a25d9508c40f6061c0942241430520920c215003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0xca468c0c8ea28a4664a822150eca864217d8c0cbb2c1a0905e62432cf0a8642179860cb2c3a19085f60c380688488889089822824a08a0a40b003e08c) h1bZ)
 (h1bU 0x118b312b32920231a9282218918843cb29a108516148f0d2a8642145832640b0108581281450504980c203e04a) h1bZ))
 (h1bU 0x56347546387625754253122314100a876543120505412a1d590c84140d02985674213050108a6195d0c8413fc21987654321045661261d950c480f818298675432104da522619d50c8413d14491114180a90484890980e003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x815591598dd0c4d158850c482619d50c842ecd019867543210b90886259d50c482e99288967543210b1c487024828910c1812884a0640a20e003e08b) h1bZ)
 (h1bU 0x4ea60aeec8a68c4c662a884242130eca8642126a20d3c2b2190849a44352eca68241374c43d4ab219084dc30314eac826410b890cbd32a099042e18330eac648212fc32543b2990a04a00c530eca8642106030e10a0521214304504920a80b003e12a) h1bZ)
 (h1bU 0x313aa81b031a19339a98a2a109084bb2c209813d98434cf0a82640f652154bab1a1083e031114eca82640f58a14bd2b209813d614350eac64820e5432543b2a19083a80c52f0ac86402ea030e10a0920a243015088a0980d003e10a) (h1bN (h1bN h1bZ
 (h1bU 0x11814195955048c48cc9042a19d5084c307222c1144242442842c05482443044a06407003e02d) h1bZ)
 (h1bU 0x6765605454726351344213210a865743210ad0886259d5008c6b38e09a86543120aa22a269d5908c42a08a47a68541032aa4187024818910c1842824a0640a212203e0ab) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLRLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x630450747526524254132116309876543210b11812a195d08c42c2224a865743120afc88680c90891089812884a0610980e003e06b) h1bZ)
 (h1bU 0x3831b1aa32ab1a8b91a1290a18804c3b2a0990437c0530eca826410d6824c33aa189040345130cea86240f851144bb2a190843325112cea864210c4924818910c180a844a0640a10e003e0ca) (h1bN h1bZ
 (h1bU 0x381b2892a1aa190a1084533aa19086162832d4ae4682185850e01a1121221430620a21222223044906806803e04e) h1bZ))
 (h1bU 0x1d5d619409c118d9508dd050c8c844225d950c8417b48169a75410235d8982619d508c04ec2419856742310550885e6195084c13518279865432104ce606299d50c481709428a6754320152e5062595d0c481798a279658423103ca285a561cc90416086479586431204c6189a561d08c4100061c0541224430620a10940d003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x461257566402615053134341209786514320bc218b804c0842a0524224308504980a803e02b) h1bZ)
 (h1bU 0x33ab30218232aa3c1922898991084b43aa109839884350cea82460e6110cd33aa091844328314eca64821288924c33aa10983f82430d4ea8426110c60cbd329a1084a21514d0ea82460fe050e02a2121224308520910c107003e10a) h1bZ))
 (h1bU 0xae904c0c86eac86a86ea6ec462422400d152a864206ab804533aa081919ac0914eca8460256f01453b2a118815bc02b2d140248669e9054bab2190093aa0552eac864204ea80c4bb2a19081a684930eca8624055a114c3b2a188115684312eca864025758144bb2a190815d60350eca864206ad22543b2a189016c48550eca862045b120c53b2a19081a425134eac8624049c914d3ab2188112724324224288460610a80e003e248) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x6457045655446742131323210085a7643210b63c02a1d9508c42b35019875643201accc0a41450850a0522230320520920e003e06b) h1bZ)
 (h1bU 0x2b238312b3902322aa099209990834d42a1188495c40af0d28642108e11543b4a1180c234434ecb084621254e0452cb21908423284eb52c8460308c60d01921121882824884a05207003e0ca) h1bZ)
 (h1bU 0x680505747165325488762312424130987654230168b1129e159080c5a2a2297856423106e458261d950c0859c142a87654301244650661d590c0858c122a8756430125f0486a1d95084c1b90e0a7865432016303125e1950c4097c0c1a7856432016702925e1590c409118a1978653421058c1a25e19508c0532864a8756420314ca18a61d950840d2d061c0342241430608a212819003e209) (h1bN (h1bN h1bZ
 (h1bU 0x32ab3a03222aa18909191884c33aa0091dfe1c0d2eb0846217a4524b2bc21900de90d1822824828830c148244442620a812203e06c) h1bZ)
 (h1bU 0xd4188d4191891549050c484c21da9504c82969419a65841320a5049259e950c40a960c196a5734120a562a28449088908588284490888c107003e08b) h1bZ)))
 (h1bU 0x20ca6e6c840ae6884cad02e8a4624212ecb08620454e10d43b2a189014f60530eca8602453580d3c32a18109525032f0ca860244fcb04c33aa1908118288f2d0a842604c8a14bb42a188111728330ace86420414924c2b3a18900da24530ace8620435090cc3b2a10189481c12cf0a86420514624b3c2a18811441832b0ce864204e454434aba11881211490d2ae8602438c50c2b4ba11880ac0c90ad2e842604403142b4ba18090aa0c3812844828a09211819003e288) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x45763564536724212341153009a76543210b4980a615d90c482d1c229856743210b4508648448602a2128224304510980e003e06b) h1bZ)
 (h1bU 0x40aa8c80c6cae6e4886a242624152eac846211c5814532ba1180c0424350eac804631c07053cb2a118842e1850f4ac846031b450d32c39a100b920d14d0ae84602f0832604a11242112884828c0c215003e0ea) h1bZ)
 (h1bU 0x1814c18dd501588dd161d890450c841ea1950c8059bd0176958423106410921a55d0c805344219a8564230166ec069a6150c84190248a6975423014d090669d590c805a38e086a954231054c309e699508c05058c176a594321054c28a269590c805058a1965874321055218a95a1d08c04df861c0522228284460640a212803e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xc4040a8cac6a842862a264150eca864217db00ad4bb219085f40c344244444844c1141250450604a40b003e04c) h1bZ)
 (h1bU 0x31b90182a33b39a38a8aa12318902cbb50091a510a4130eca862413968144bb2a189048185130eac8426122211453b2a109846b24534eac8246108890e0190914182282460640a40e003e0ca) h1bZ))
 (h1bU 0x1880558dd011e09d196195144cc84826959d0804d30301a8567432104c4892259d5080c52a1427a685421034b0506259d50c8052f8e098675430213a2309e1a550c049060c197658340123ac2a22595d080c4de8a279568432104b6191e1659080c504862c0542228421520920c213003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xd91950dd5190d54d08448840261d590c482eab04a876543210b34912a1d950c086e42418a75634210ba84a30150192112212288460608a80e003e08b) h1bZ)
 (h1bU 0x2a23a13b1a32ab132a09810118884bad3201894aa2894ed2a80427334a0c2bb5218094aa1510ceb28402733450e01a2130212320520920c107003e08a) h1bZ)
 (h1bU 0xcaeca806ac840a884e48622642a10ed2a86402f4620cbd32a1180bcf5094b0ce82460f05113cb2c1a1083c8250f4cb082460f2c913c2cb211883a70c50ed2a86402eac30e08a2120a123014a0510640b003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x3202a1bbb321a8991a1090a84c33a9a09060ca0934aec684217e4925432ba1810e0824380641450850c0944244460640a40e003e06c) h1bZ)
 (h1bU 0x72656051051462414352433210a756943120ac0885e9a550480e96141a675943210a4e2a308508903091822824904c06806203e06b) h1bZ))))
 (h1bU 0x294082b23ab1031bab2a21ba09990904c2b3a19080b9a030ead28640238e10d32cba11880e24894ad0e8642038520d32bca19008d94430caf484602380e044bb2a18900c230514eac864202ccc0bc2d3210980a8284f0b4c86402294a0d33caa19080d51892af4c8426037c6152c4b218090cf1834aed2862403785152bb4a18108dd14380a48448620a209207003e1e8) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1119595cc151cd94d0488c4482a1d9504c0acab019856740321ad0486a1d950c086cc0e09586742103b2c2865da1508c429f8649768542130ac218b01504921106142844908c0c115003e0cb) h1bZ)
 (h1bU 0x132029b32a23a9c392a189098904b3c2a190845c8850cf4a86421150d04bd32a1900b9b30330eac82641044914c3ab209814502434d2ae8260514c50cc2b3a18904590c54d0ae8460316830e01a21222123045048c0a40d003e10a) h1bZ)
 (h1bU 0x180d418c5501c595d0d8c890550c841ea19508c051ad0176958423014b30866a1590c8051ab01a6985432014b290629d950c8058d8e076a9542310460309e699508c05178c186a594321046028a269590c805178a1697a54312063218a95a1d08c04dc861c0521228288460640a212803e169) (h1bN (h1bN h1bZ
 (h1bU 0x328302939bb220b11989228844bb299200deb189822824818850c180a90448608a806803e02c) h1bZ)
 (h1bU 0x302b2ba1b2ba1313991aa0a19084c3b2a1900d0644912cea8462140ca244b3aa190843d28512eac684213e4944c3b2a190848924912eac864212749160290912218301510940c80e003e0ca) h1bZ))
 (h1bU 0x6053037654057446756374122131208a7654310241140659d610c84103c24967584201340d08669d590c48102b02a67854203140890a69d5900c49018e086a75430214043221a95d08c40fb8a4987a54213039e189a25d50c408df861c1120a28281460640a212803e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xd9901811c9519d451494c84c422595d0c842dfc22a869534120b8890a295d8d0806de921a769543201b8030669d58c9042df0a4a875643102a8028700d0892111182288460608a806803e0cb) h1bZ)
 (h1bU 0xc0a28eace64a82cea64686422a00ed14a864212b3804d33aa1908413c0350eca864211aa80cc33aa1180c6360530eca8264112580c4bb2a10984ab24512cae846212a090c828890c148248448620a80e003e0ea) h1bZ)
 (h1bU 0xac08604e2a8ac2ec62648a486212eb0c84260e111134c3aa098138c302d50ae82640e14913542ba0981384242caf5082640e1c31604a1120a18310482510680a803e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x2ab229909aa1b2112188a8044bb2992085f924940a42448860c0548244444620a80e003e02c) h1bZ)
 (h1bU 0x181815914d895d0d144490c8421e5950c806a6c81a785641203a84285e1a950c482a08687968542301a6c187025088850c180a884a0640910c403e08b) h1bZ)))
 (h1bU 0xc0860a8086ceaa8c4ee6cec442a2642130eca86420643014c3b2a1900990c032cf0a84620546214b3c2a11809518834ecb0864205451153b2c219009514434ecb080642610e04b3c2a18109843412f0ca8462040cc14bc32a118090330350b2c86420438a1542cb2190090e282f4cb0846204dc924bb2d219080d72452ecb48640235c90cb542a19081371910cf4a8462035c61433d2a11808d7182eb0d284620438513ac34a118090e14344242428610a412207003e288) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x74054053741614331261234250a875643210b4a892814888890c180a824a0640940e003e02b) h1bZ)
 (h1bU 0xac8e08c0a6ec8c6c2842626484a130cae86421181144c32ba11883ee44912eca846210e4a24848910c180a824a0640910e003e06a) h1bZ)
 (h1bU 0x60250543754617662447141312325098765430126cf81261d950c409b3e02987654301250d41261d950c4094350298657432105068926195d0c48141a22897564321055461225d590c481551828957643210584512255d90c4816114292112210b01510940980e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xcaec0202aca82486864a6420f4d0a602857bca14b52c182095ef14980688482888c11482223024a06407003e04c) h1bZ)
 (h1bU 0x8cec0a84e86ace46a46a8c2642130cea8420743120cc2bb2190850745130aec8620542d10c4bb2a1900d0831112eca84261244c144ab3a1900c9025112aec862413b491602a0321224430608a40a80e003e0ea) h1bZ))
 (h1bU 0x14c195411d51d919cdd8d0c84488425e1950c8414e4849785642031410a0a5e1590804d02a81986754201352e9065a9d500c494d9608a67542013534505e5961084c14c922876594320152a2926195d080c5088a276589430124041a1d96610c840fb864c11442214216088c0c40d003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x99150951518d8c4d410048c4821a95d0c842ed868586a942301b62187025089810c1902884a0640a10a403e04b) h1bZ)
 (h1bU 0xa0c04caca8a6d0e8648626822412d0ea842613a6115343aa18904e32c0f2d0a84603378a0c533a9920841a24950eca86402eb490d343a9a100bf41514d0ea8460309050d33c2a11884750c54cf0a84602ec830e01a21212243084888c0c10d003e12a) h1bZ)
 (h1bU 0xea046ac0a86ae688ecc6422842a10ed2a8640301620cbb52a18904044854b0ce824610011143b52a0189403340f2ad068420f08943d32c209183d4244f14ca8240700450e08a2120a123015205106407003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x100815508c495144c850c2259690c40b08921c0344244424610941111842843045806803e02d) h1bZ)
 (h1bU 0x5035016456473612344523120a965734102ae688625d950c40ab90e09786534120ad430a9e5590c842a38a279a6534102a742865d698c9006ae0649768543120a7218b014848a10a182290490620a093003e0eb) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLRL : E19B.Tree :=
  h1bN h1bTRLRLL (h1bU 0x705804652567431568404768327321132098765430120e7806259d50c40839d016a785430210d6a825a9d504c802828496a754023106ca06595e108c403322495687412300ac88a595e10480c1e221a6875432010d6581a5e95048c028142697a54032106c5056619d04c802b12469758421300cc489a5d610408c1e12198765403210de381da6150c840310c876a95403210b8305da6150c840220a858967423100682916259d08c04190a167895431200881a215a5d084c01a062856974203106418641444860c212819003e2e7) h1bTRLRLR

set_option maxRecDepth 100000 in
private def h1bTRLRRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x467103605346561514322325108956743210a3ac06561d90c806a22816958742130a6e5070250892110a10a50450608980c403e06b) h1bZ)
 (h1bU 0xc4e2c60caaec0a8c6ea62884246134eca862410b9814b42ba11884294452b0ce846030ad10bd4b2a1180c1a308ed30a8260500450bb2cc1a100bc90d10af4c82640e5031610a1120a12288488504980d003e0ea) (h1bN h1bZ
 (h1bU 0x151c9899091944c51484c261d950c8430a921c0340a44444860c1141250450640a40e003e02d) h1bZ))
 (h1bU 0x70563682557643754262343114210067985431205afc0229d950c4812ee01a96574210359940aa1d59084c1245019875643021584c1261d590c8412bb01a8765432105ac912a19d50c04958a4189657421305ac48a2595d0c0495792191114212282460640a40e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x654576631677231231541432009876542310bb489225d9508c42ec9448967542103b3250625d5908c42d69249876543102b9248700d0890910a18302510940c80e003e0ab) h1bZ)
 (h1bU 0x322b82a2bb1a43a9a319089910804353aa11884f3e0114eca846213c300d433aa118847ca0330cea86403381814c33aa189043960334ace864213c894543ab218904ab24514eac8460325490c828910c144250448640a20e003e10a) h1bZ))
 (h1bU 0x2982b3a201438b19b42ba0b10a18a904c3b2a11881a18892f0d408246689904c3b2a190819c61130eca8604263982543b2a118098a50950eca8620468140cc3ab2190093f45130eac864023a9124c3ab2188114844314eca86402618a4453b2a190098228914eca86240648a144bab2181097725112eac864205809244bab2101899824580a80c88860940c80e003e1e8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1558150d9c4d850c508508c942a1d950c482d7142a875643120ae44a2824888a108980a844908c0c80e003e04b) h1bZ)
 (h1bU 0x60a0a4c8e4acece8282a462486130eac86403242145433aa118849148552eca82605110c0cc2bb21900c8525150ace824071e090e01a05242223045108c0a80e003e0aa) h1bZ)
 (h1bU 0x7765453467621615275424311320098765432016e940a619d5084c1a024298567432106e08a26159d084c1a5a22897654321066262225d95084c14418289765421035126062559d0c84143128895674213050448a2559d0840d7e921c0321224430608a40a80e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x9332280a3aa9218a19a90853c4aa18905e4442f4d0a864217a490cc352921885e70c981284442860c0948248308540608a803e06c) h1bZ)
 (h1bU 0x2030146565273114355243210a865741230a3a8869e15900c868f8a17968542103a34187015018910c1822884a0640910c403e06b) h1bZ)))
 (h1bU 0x33928243a1b20bb28293b2989a191084c2bb21908139a0530aec864024e680cbb429a1081388852ed0a684024e220d4bb2a189013960552eca862044e580d3c32a19081385054f0ca864024e140c3b2d219081372490ecb4862404d89143b2d2188113624314eca860424d47052c3b219081331892b0ec862402b8614ac3b218810ae1834d2b0864204a452534ac218901011454d2b08620440450bb2cc1a1081290c8ecb3068240404313b2cc1a0811010c3812444304a08a0c814803e2a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18c1115d814d89514490d8484c1ea558c8502b4982a975642031b3c60661a950c842a99417685a43210aa628700d10909109822904444a06407003e08b) h1bZ)
 (h1bU 0x1b031a22b209bab893092a1298804c3ab2118846984952eca8640319520cd3ab21180c5724914eca8642113891602a0322228284460640a40e003e08a) h1bZ)
 (h1bU 0x65054071656472486337143123125098675432016898066159d08c05a1a21a75684230165a70229d9504c81561828975642310410606255d90c4818194289576432104ac50661d590c4819e8e0687954213054e309a1e550c840de0c16985732410640291a615d08c410b0a168597432106401a1a561d08c40f5861a1124222422608a212813003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x8ac0aca6e86a6824264482130eca802657b51133cc29a0095f10d1806824888850c184290488608a80a103e04c) h1bZ)
 (h1bU 0x32b91c02a32b23a1b2091a8899054bb2a189050fc08b30f40426943a905433aa19084e2a0530eca846211f2124c3b2a10983ef84530eca864212da10cc3b2a18904f625130eca8624113491490890c0544242460610a80e003e10a) h1bZ))
 (h1bU 0x18094115c149950dd9591cd0448c841e29950c84128c84796584230147f092a5a15084c12824297a564312049e581aa1d50c4811d1426a87542103452505a9d610840cfb12176a5843210394192a615d0c048dc861c0342228304460640640a203e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xd9d418950994d0d048514c8401daa550c482e7f008a76543210b8b806a55d90c40ae2d029865743021b8ac1244444860a0928228320520908e003e08b) h1bZ)
 (h1bU 0x2031ba9b3aa2b39122909288a1804533aa0190c74c1134aec8062530701452bb20190c77a1112ace864211161444ab3a091845584530eca862412a544490882c0528224304510980e003e0ca) h1bZ)
 (h1bU 0x3982b00a23aab8b321a2891189903d4b2a19083b5305134ac86402ed4c0cd3ab211883be2450f4ca84602ef860cc3b29a1083bb0d150eac64802ef432610a0922221308508884a80b003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xce06ac0ae4a8a26842c86420f12ac864217de10d4c2b1a1085f744334eca864217dca0c3d329a1085f7183812844828a0c09482483084c05406403e08c) h1bZ)
 (h1bU 0x95418810d9cd94d505084c482255d8d0806a0941a965834120aa2489da614d040aa88c1a596734210a8228a82490891085882844848a0c407003e08b) h1bZ))))
 (h1bU 0x1095d8dd054d21891d95d50e18c840c8042595e108c4051c24965784213014708a595e10840c51c21a56874231014691295a1d084c051a42a56874210314690669d590c8404e1889a7564231013461269d59084c04d1829a75642103134605e19650c8404c12878659423100fa491e1965084c03e92278659421030fa4869a2550c8404c0c8a6895423100fa3129a255084c03e8c2a6895421030fa30704540920c415007003e247) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x560664045475763413252132108957641023ac10862a59504c82981818a57631420b161930850490512184284482540910b003e06b) h1bZ)
 (h1bU 0x420132b982a239b3b12918a098904b3c2a099044f8850cf4a84621134d03c532a1081bb630350eac86240fd891543ab218814482430d2ae8620512c50d42b3a091844a0c52d0ae8640311830e01a11212183105048a0a20d003e10a) h1bZ)
 (h1bU 0x5476064736852675243451322131007698543120625c0229d590c4810f601a97654120362340aa1d95084c13d5019876543021604c1261d950c8414fb01987564321061c8926195d0c4094c2218a6754231061a512299d50c4814b14190914214290484620980e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xc0a60aac8c62a6446884220d34b0682417a45434d2c188215e50c582281484860a0928221320520920c103e04c) h1bZ)
 (h1bU 0x32b01a82a30893391a09219218a84c3b2a19084fb85130eca864214118254bb2a190850144952eac8640335910cd33aa1900d0328934cea86421388a1602a0321228290490620980e003e0ca) h1bZ))
 (h1bU 0x14145dc0d9099c594dd91048c8d441e615908c04f1481a8675432013b4906a195d084c0f0a22a75684321039c885e561908c40eb941895674123039248a2559d08c40df12189675423103be312259d508c40ed8c179658423103ba289e596108c40e88a1c2142221424608a20c807003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1595108d5588518cc0904098c42a255d084c2dc062795a842301b6e18702520911141812c0460640a40a403e04b) h1bZ)
 (h1bU 0xe2ce0a80c2aa68c8e6a68464242130eca864211ca20d43ab2118841660314eac8246118890d43ab209904a61c10d2ea84260e5860d34ab9a0904a21510f4ac82640fe450cb42ba10984a00c530eac84620e8430e02a1121218290490890c115003e12a) h1bZ)
 (h1bU 0x1c991584c0d91d895d510c055088c425da14490c1acb1097685214306b2c2259e1484d01c030498765243106dc4c261d9508c41b712889675243106f42c2259d508c41bd0a8c8160210a814445046106403e0e9) (h1bN (h1bN h1bZ
 (h1bU 0x2821329b311a1a909188aa0453b2a08195fc285812844818a108980a90490610980e003e02c) h1bZ)
 (h1bU 0x60305564615743534241221309786543120a932061e9950c8429c0a89768532410a8e193025088850c188282490610908d003e06b) h1bZ)))
 (h1bU 0x2b90b32a383219b2baa2314218919084c3b2a1890186c0930eca8642061b012c4b500a19185a4130eca862404fa824c3b2a190813ea0530eac8642055e124c3ab2189015784530cae8642061210cc33aa190818348930cea8624060d2144bb2a190815d30912eca86240574c14c3b2a190813525130eca86420360924c3b2a18900d8245242243015108c0a80e003e1e8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x6050767423673532511243410a976534120b1a8a1e9a1500c4ad51418a95641320a502929e1590408ea40a17968543102a5818700d088890c1822824a0640910c803e0ab) h1bZ)
 (h1bU 0xa0c6ec0c8aaec884e8246a6242112eac8460320a80cc3b2a091842628530eca82605190a0c4bab218814811c14d0ea82460fec61534aba09184751454d0ea84602e883252bc3211883860c54caf082406f5430e0290912218304502940c812803e12a) h1bZ)
 (h1bU 0x15d90118a0d9155d1a1d488c4c448019ea550c481b0f009a675412036bf80a299d5084c1a7e01a8765431206994059e6280d049acb2098675430215dac1225d950c8410cb01987654321061a892619d50c4818622298765431205a688625d950c841a4128897654321056649225d950c4814c12191111218290490608a80e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xcea08ec46ca284c66a8242130cea804277bc60b4bac20118df2145806884848850a1812904886209087003e04c) h1bZ)
 (h1bU 0xb22aa2b11a3a8b9b101a110980854bb2a19084ac149530ca8426133c5154bb2a1810caa142f2d0a8462133c3244b3aa18904ac0c512cea864032a830e20a0524224304510940e013003e0ca) h1bZ))
 (h1bU 0x650548036627354871716142321350985674312051c88a9d5a10c841421c0798564201346a606255d90804d3f141987654301250a381a5e150c840d98c468795420313a23099e2550804ced8c169758432103ea291a255d080c5190a268597432104b2191a165d080c51f862a0524224421608a212813003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x55374625162614124353421009876543120bb4c12a1d950c842ea1489867543012b22506a1d590c842ec124a865743012b9048700d02911112182824a08a0c80e003e0ab) h1bZ)
 (h1bU 0xa06c4e08ca68ae64ae28642428c114cea804631f7044d2bb20099480c0914aec804633868444ab3a18903e185112ace82641382124c3b2a109849851130eca8246134542490882c0528222304510980e003e0ea) h1bZ)
 (h1bU 0x32882b3b20231aa329a18911a9083b452a09813ee64114eca86420fad81453b2a1900bed60330eca86240e751144bab209183a12450f2ca84602fcc52604a1120a182884a0640a206103e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x1c0815894c9185510cc841ea594d084308181c0944241448604a21181442503405206103e02d) h1bZ)
 (h1bU 0x1985955180d5d0d4d090c88442a159d040cab6221a985643210a8e2a1e2559080c6a78a1a958641320a74193025088830c188282490610910d003e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLRRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x4057455063643612353421210a769543210b1a909e55a90c84295922a856943102a8e4869a254d0806c48c1a675943201b1628700c828a10a182288460640a406403e0ab) h1bZ)
 (h1bU 0x302baa28318bb1b2a09219a10905433aa1081c1748334cae862410c8914c3ab2098143f1c10f2ca84260ea461534aba189043e1454cb0e68402e8c3452b43a19083850c54d0ae82406f6c30e0291111218308520890c095003e10a) h1bZ)
 (h1bU 0x505056843457266374724213132109658742301601112959e1080c580222a6758412305fc7025da1504c817f1a0978654321058c62261d950c4090798197685430215bc50a5da150c0490414197658430215f648a5d9610c0495e921a6785432015f631299e150c4095e8c1a6758432015bc29299d610c409040a1c0344241428608a412407003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x8ceac0a468aa26c4288642184280c84890c21412443204885087003e00c) h1bZ)
 (h1bU 0x28993a8320b0b93b1a3091a1928543b2a19084fbc0550eca684213ea82543b29a100cf9a0530cae864213e2124c32ba18903f084530eac6842134e10c4bb2a19084f728912eca862413d8a1490890c0542250450620980e003e10a) h1bZ))
 (h1bU 0x42cac48ea8e66ca30e6cea486082042112eca864205ee2244bb2a189017b88512eca862045ee20d3cab2190817b4494f2ac862405ed1153cab2188117b442f50ca864205eca23d432a189017b284f50ca862045eca0cc52b2190817b149314ac862405ec514c52b2188117b14384290488610b00c807003e188) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xc854118ddd8dd151890c4548261d950c842da5028967532410ae049242448860c0548244444620a80e003e04b) h1bZ)
 (h1bU 0xc868ce6eac08eaca6a68422442130eca8264109d8144bab2188142760330eca824070d120c4bab2109843424530eca8026526c703c4b2a1081c9a1830f2ac82461268512cb3c1a10840f0d12ad0e6480303c32608a09242214215088c0c415003e12a) h1bZ)
 (h1bU 0x195811411945c9c90d8c5cc50884d4225d9508c05ba44498756423016e4a1261d950c409bca8198657423015188926195d0840da12218a7654230168251229d950c481a114289657432106b049225d590c085bb922c0540644430610940c80e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x30213a1b192a0a99920a8900452bb219085faa0520624430602a1128222320510940e003e02c) h1bZ)
 (h1bU 0x15d9419140d98d50c5085088c42619d504c82975048967540321a6450615e590480e988c196a5843120a562a301490891085842844a06089806403e08b) h1bZ)))
 (h1bU 0xb02e0a2ccea8086e8ac44ec68466422112d4a804265725044bb2a180911591112eac862043861444bab21081922842f34ca840265713054b3aa018911548952aec826043851254abb2090192244314eca8206458cc14d33aa009916328514eac86042330543cc32a01890b414912eac840622c05154b42a18090b40d134aec806423303254abb201188b00c580a82450610a40980c103e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1580dc119498dd5890d4450c8426195d0048ed3121a876543210b483825a1d50c40a978c18795643102a9628619e54c4902b08629568740132a4218700d02911142122824888c0c814803e0cb) h1bZ)
 (h1bU 0xc04caa6e0acca8e86826462842112cea862411b181434baa1881475502d2f0a68421070942d433a118845d244b14ce8260517c50c2b4ba18903940c50ad2e86204eac30e08a0320a18250448640a20c803e0ea) h1bZ)
 (h1bU 0x1015d899d5195510d48dd8c4c84480269d950c481aa6025987a024136a748269d950c48177504897654231049f09261d59084c0f4c22987564321040708661d950c481a7a42897654321060c4a225d950c8413d12492112180a84460608a80e003e129) (h1bN (h1bN h1bZ
 (h1bU 0xe64c0ae08c28a84228664ac10ecb2846037de10d33ca921885f7484ad34e846217b03144b3d12180dec0c3812844828a0c05482282884c0640a403e08c) h1bZ)
 (h1bU 0x3421ab2a33823bc12aa118988903b4c2a1180d1264130cea864210d98144bb2a1180c366032ed0a862410a1114c3b2a188147244312cea826411c8913cc32a098142824330eca8206545470434ba9a100cff1510f2ca86420ffc51343ca992084ff0c8f0d2a84602ffc30e04a1120621430520920c215003e18a) h1bZ))
 (h1bU 0x6603404545617257637652342131089675420134e6c066159d080c50fa22a765842103494886295d90c8413614498657431024dc382259d508c40ef0c489675420314b830a6195d08c04e18a4986574213036628a6195d0840cec8a1985764230147a192615d9084c107062c0940a20c30510940c812803e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x67505675374236315442132109a75643210afa4861e9950c842be8c17a96542310b16191ea595084c2b48627a96543210b0218700d029090c1822824a0640a40a803e0ab) h1bZ)
 (h1bU 0xca48ce0a8cac82eac86246a264130eca86403357024c3b2a1900bfec0530eca8640335a814c3ab219084d244930eac864212d91144bb29a1084d329112eca864211fca14908830a180a884a0610980e003e0ea) h1bZ)
 (h1bU 0xa0e60cea6cc0a8eac4248862426130eca86420f5700c4bab209903cea0330b4e86420f71245434ba19083db48314cf282460e6490b2d4c218903d5182ad51282460f3850c908890a188282448620a107003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0xc08a4ae42cc86422a868640150cea6842183701453b29218860da0521228428602a2122230320520920e003e04c) h1bZ)
 (h1bU 0x70306525463564513441232109567843120ac30869961d0c842b0a419876534210a4c606a19d50c482a89419685743210aa228704502921111882844444a06407003e0ab) h1bZ))))
 (h1bU 0xcea40a8e026accb08468a8ec826462412ed0a862403e224533ac209810f84494ecb0862403dce04b3c2a09810f734130eac820642ccc153c32a00918b330330d4a846022c0a24c2d3210818cc2832ecb482604374924bb2d200990f62450cf4a8624037464433d2a08118f6182ed0b4864202c0543ac35209180cc14544242421610a412107003e1c8) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x376101054267285254143523107896542310ab7086a2595084c2a2a219a76542310abe49219e94c8502b50628a96543210b061870850290912184282488604a80b003e0ab) h1bZ)
 (h1bU 0x38310b2182a21939aa2931a8908344baa109840c84312cea8642112d80d3b42a1890391442f50ca84620e30c0b3c4aa19084301830ed4a86420efc30e04a0522228290490510980a203e0ca) h1bZ)
 (h1bU 0x19d14148194d05985dc8d0c8450c94261d950c04999604987654310266580a61d950c04998d04987654310266340a61d950c8417e22498765431205f888a61d950c8417694498765431205da50a25d590c8418e928897564321060449225d590c4818112290312218301510940c80e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x2382832ab19b2899218912084bc2b1a0905ed502cf12a684037ac60b3acc21810def0c380a80c848910c184250448640a10a803e06c) h1bZ)
 (h1bU 0x39aa13b1b1b9a3322a2891908804c2bb2109850b60930eac846213b581542bb2099050948930eca82461104c14c3b2a0118cca30312cae82641350924c2b3a091841524530ace8246126c90e01a11212214305208a0a80e003e10a) h1bZ))
 (h1bU 0x5746575830462645836724311321087956423103fb0929e5950c40911a81978654320143e8929e1590c0490e22197a654210344a581a9e15080c5121427a856420313a648a29d590840cf2121769854203142630a5da14d008501068768954320141c1925e195080c500062c0544244441610940c20b003e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xd5d180d4d5d19d4c509084842a19d5004cae5b019876541320b94492a19d508c42e40e09687543102b823065a1d4d0842de8a88769542130b7a18b0450290914210a824888c0c814803e0cb) h1bZ)
 (h1bU 0xe8b06c6ea0a8a6e84c8624224c10ed2a842072f220cb3d2a11884bb4854aed0864032e914433d2a18094b7340d34ea864212c0c134abc209814ad2430b4ce648212b852604a11242113105025106407003e0ea) h1bZ)
 (h1bU 0x32ab238232b182a3a191a089891043b4aa1081b9888334eca86420e5d8152bb421900b93450f52ca86420e58c142d33992083951490cf2a84602e5030e04a11242112814a0510980c803e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xc60e0a868cac286a4a48422130eac8042781540c4abb21018e05284f0cb2648218085243ab49a100e020d1822824828830c188244444620908d003e08c) h1bZ)
 (h1bU 0x63463064065546351422135210a675840132a9688661a94d0842a8948a586940132aa0287015019210a1822884a04c06106403e06b) h1bZ)))
 (h1bU 0xace8048ec8f06a2caa2e8ac6642264010b2ec8642065b80452bb09920195c0352cea8042664684543b2a1890180a02d2f140246863d904c3b2a101894760930eca84602399814c3b2a09900e760330eca846205e512543ab2109816a44530eac8604259d10cc3b2a190817f29112eca824605b0a144bb2a019096828330eca8642049c944c3b2a099012824930eac824604309144bb2a019090a24320a22430510940c80e003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x6525054674621441313262350a867542310b5d40a2595d08c42b81248957643210b3e48a48444850c0542242460620a80e003e06b) h1bZ)
 (h1bU 0xac0a806a826e6cec442c82648a152eca8640321d40c532ba1900c8924914cae8642122091602a0324214244460620a80e003e06a) h1bZ)
 (h1bU 0x1c4149921c40d51d20dd951588c48429d9610c805b41c096785430216d068261d590c8410d184a78654312043460a5e1950c4091c181985764302149450a615d90c0492c141a86574320146a492a195d0c40928921968754302146a30a5a1d50c049288c1a5867432014942929619d0c4092c0a1c0342248422620a212207003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xce0c06a8acc68246a642842130eca682417ed40cbc2b1a0905f11430caf2468217dc32432cb9a0095e90c382280c848a108982242460640940c803e08c) h1bZ)
 (h1bU 0x3b208090a1383b32aa2993219908354c2a1908518c412ceb0846213f7014b3ac21180cfdc030ecb2864213f61143b2ca1900cfd8434ceb2684213f511533ac9a100cfd4432ecb086421460e03d4c2a11884fd304f530a846033f4c0b544aa19084fd284d512a864033f4a0bc54a9a1084fd184f152a684033f460d08909141822904904c05406403e1ca) h1bZ))
 (h1bU 0x504760546825734726735321124310a798543210569481e61590c8411650186759413204ef08a1a55d08c051fc217965842310566b025e9950c840fe281a9675423104a090669d610c840fa92167a9543120486309a69d50c805138c18a75942130564189e56a108c0557061c0922228302460640a40a403e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x70504362436625325414253108975643120bbf20aa159d0c806efa249a67543012bbe50700d048910c1812884a0640940e003e06b) h1bZ)
 (h1bU 0xe8ca8ad06a44ea68c624486220150eac864033b301543b2a18814eba0950eca86205232814c33aa19084e028930cea862412dca14c32b9a1084d325130cae8624107c914818910c180a884a0890c80e003e0ea) h1bZ)
 (h1bU 0x2b280b3ab1a39abc309a12119084bb42a18904178850ed4a8642104cd054bab21081bb630352cae826410489154b2ba098140b2432f0ac8240702450d2c33a10984060c54ead08460300030e01a11242123045048c0a80c803e10a) (h1bN (h1bN h1bZ
 (h1bU 0x574246522456131542130c0541240c48860c0542250450640a10e003e00d) h1bZ)
 (h1bU 0x151d8d591d14d588504c8c840261d59084c2b7c229856743210acb08648448602a0928224308508980e003e04b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRLRR : E19B.Tree :=
  h1bN h1bTRLRRL (h1bU 0x5062843736776452154136557421124300a875631240119822a1d58c850046604598a742103117502a1d58c850042d10a8756302410e3422a1d58c810438d0498756231400db22261d5884d0036c848965713240111206615d8c850026c50985762314006b122615d884d001ac44895671324009f106259d4c904045228896753421011489261d950c840419508967534210100522259d4c904040144986752431010e4c2619d4c90403d12898675342100f449211301520908c10e003e2a7) h1bTRLRRR

set_option maxRecDepth 100000 in
private def h1bTRLR : E19B.Tree :=
  h1bN h1bTRLRL (h1bU 0x3a140b23289b90bb29b2a0c1b93b2a01900843cab2190802c9110f2ac846200b24243cab2109802c9050f2ac842060b240b3acc2190802c890ceb30846200b22233acc2109802c884ceb30842060b220d4bab2190802c61152eac846200b18254bab2109802c60552eac842060b180d2bcc2190802c4914af30846200b12252bcc2109802c4854af30842060b120b4abd2190802c250d2af4846200b09234abd2109802c244d2af4842060b090c2cbd2190802c1510b2f4846200b05242cbd2109802c1450b2f4842060b050e20a20a40e007003e306) h1bTRLRR

set_option maxRecDepth 100000 in
private def h1bTRL : E19B.Tree :=
  h1bN h1bTRLL (h1bU 0x13ac1b428b82b9ca22c3b012418932a0990843cb2a190801d9050f2ca8640207640c3b4aa190801d8850ed2a8640207620bc2d30a01901c5412f0ca8462006d424bc32a11880165052f0ca8460205940bc52b0a01901c4c12ed0a8462006d224bb42a11880164852ed0a8460205920d432ba118801a4494ecb0824600651153b2c209018194430eb4c20864070d03cc32a190801b310f30ca86420058c13cc32a19008163030f4ac20864070b03cb42a190801b290f2d0a86420058a13cb42a190081628314cae86420068943d32c21098019244f4cb08420606490b3cac21908010150ed2b084620040523b4ac2109800d144ed2b08420603450b3acc219080100d0ecb3084620040323b2cc2109800d0c4ecb308420603430e08a090c1880d003e446) h1bTRLR

set_option maxRecDepth 100000 in
private def h1bTRRLLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x55667054365746132443212108975632410af90922a595040cabe98186a7542301af4305e5698d0482ab0689768543201a6218700d10911109842844a0510910b003e0ab) h1bZ)
 (h1bU 0x2822b033a29b2a339892199089043ab49a00940f8430cf4a68043075214bab421810ba34452ead08602507110bcd32a1900c1b308f0d4a68403068a2434baa19083c81490d2ea86042e5451604a05222283085204c06086803e10a) (h1bN h1bZ
 (h1bU 0x18c1415d508518d054c88429e19508c43092247a68524130c244899ea550c40b098c1c1144242442842c05412503105105806803e06d) h1bZ))
 (h1bU 0x60540456537052672574312332411078a5642310591205e1964c904162c2489657432014b90866a1950c84164301a68953421058a9229a5d508c052e2416a7594321058e489aa55d0c8050612187a954231058e30a269d508c05060c167a954312058018a1969d08c055c061c0542228284460640a20a803e189) (h1bN (h1bN h1bZ
 (h1bU 0x180d01155909c9908d1445484c2a19d4c9042eea44a867543210bb090a2995cd0806ee9288a65742301bb048700d0292112212288460610a80e003e08b) h1bZ)
 (h1bU 0xc0620a86ec4a84ea628a446228c112eac864031030144bab21900cefa0912eac86403222814c32ba189049744512cea8642107ca14818a10a180a90488620980e003e0aa) h1bZ))
 (h1bU 0x42860a28e704aced0eb068cca64822112eca8642032a2144bb2a19008ca88312eac8642032a1144bab219008ca8434f2ca864203292153cb2a19008ca4834f2ac864203291153cab219008ca442f50ca86420328a13d432a19008ca282f50ac86420328913d42b219008ca243314ca86420328614c532a19008ca183314ac86420328514c52b219008ca14381284490620a20c207003e208) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x52603475764176416323215409875643102b2a88661d9504c82d78e07986542130b54305e2559040caa68a19865743210a781a26159d084c2b08629875640132a3a1870150191114212308520910c113003e0eb) h1bZ)
 (h1bU 0x3282a403a1bb231190990a109b28542b3a099048c44930ace8206522d10c4bab211883fe30930cea86421210a450192111211302510940980e003e08a) h1bZ)
 (h1bU 0xc18814151d9a0cdd5c85914448c901661e80c491b6d20987654231068342261d590c841b44289876543201697086a1d9508c41b29849a765413206a860aa159d0c8413e128a8567423104dc492a159d048c12f922c05242223015108c0a80e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x604acaace42628c24a88640121224430602a2128222320508920e003e00c) h1bZ)
 (h1bU 0x23b191a8ba932a312280aa319908620b01109a02822443105407003e00a) h1bZ)))
 (h1bU 0x132832428399b23abc341ba1a0891083c4b2a18901189050f2ca8604245e40c4bab2189010f84512eac860423d210b452ba01909124c152cea8642044520d42bb2118811044950aec864022a910bd432a1188116309152ca86420454c0cd3ab2118811424914eac8640241c90d434aa109811318530d4a860242dc60d3acb1a1081010d150d2a862403e4314c2d3218090b30c384284444604a20a80b003e228) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x25050643574673164532314210a867541203b2a90661d950c482cd8e09876542301a603065e158c8502b10a28795642103a922866159cc9042c68648975641023a6818701501909142143045108c0c814203e0eb) h1bZ)
 (h1bU 0x3182392ba30132a1b2a9209889904b3d2a11884624852ceb08620516910c3b52a1009c61340d34ea864210bcc12d343a1180b922490b2ce84602f5050e04a11242113105105046207003e0ca) h1bZ)
 (h1bU 0x56356760540476473573643121221087965432105c52125e1950804d6f281a7568432016468a21e9590c805939608a675430213dc509e5a150840d6c14189567430215c648a1da550c805500c49768543021578309e1a550804d0b0c17658943210572191e1659080c4f3062c0544224421608940c40b003e189) (h1bN (h1bN h1bZ
 (h1bU 0x102b02ab2388a9b11a211883ac4d210985ee0c581281488860a0928221320520920c103e02c) h1bZ)
 (h1bU 0x3882b021392b9b1ab0a2991890a04c32ba10984ed84550cea82641431214d3b2a11884e630534eca8460339cc0cd33aa118847824530cae8460332c90e01a11242223045108c0a80e003e0ca) h1bZ))
 (h1bU 0x18e08151809cd585d15d195c4c850829e15908c410d60169857432013b70869e25508c04d9a416a9754132046050a29d950c805149419a75643201472485e6a1508c411e0c287a65432014763065e95908c051d0a1a0924224310508888c407003e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1901551c14d0c5d84d4908c98421e59490c06e1c81a975642301b86c061d9688d042e69228765a24301ab848659e94c9042e68c2967a542301ab83061969d0c842e6062956a734201b7c187015088890c148248448610a80a803e10b) h1bZ)
 (h1bU 0x31ab2b82a1319321ba0910a18a844bab21900c76c0512eac864033068244bab21900c67a0530cae864212951144bb2a190845528912eca8642100ca14888830c180a844a0640940e003e0ca) h1bZ)
 (h1bU 0x339b2b82323b02a38aa29189091843b4aa0901baa88334eca82640ea5815342ba09903a84450b4ce64802e8852433caa09903a70c4ed12a86402e9830e10a0920a14281488520980d003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x33a82ab1b1a298a1118a0904b3c29a081607482f30ca8620580c90c3cab1a108606148f0d2a482618103144bb2a18815f20c380a884818890a182288460608a40d003e0ac) h1bZ)
 (h1bU 0x18080d91951499508c544c49021da54d040aabc417a86534210a8060aa559cd0806ac1217589643120aa830b04504921089882814885205407003e08b) h1bZ))))
 (h1bU 0x15198151d5a0811cd5a104de08448cc8429a5610c8404bd40897654321011340a25d950c80444d0198765432100ef10a61d950c8043bc41796854321012ea829e5590c84044a82a795643201112a069e1590c8403ba22a7856432010ee8869e1590c0844b160a9765432100a2512a5d950c84028142a9765432010a05062595d08c40499248a657431200b648a2995d0c4082d921987654302112c3829a5d508c40498c496a75431200b630a5a9d50c4082d8c187956432100a22921e5590c840280a287956432010a02865a15cd08404706896587432100921925961d0c48024062965874310209018702488860c212819003e387) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56554675634354432132112009876542310b27422299d50c40ac71488a76542031b2050b0249088308980a884a0610980e003e06b) h1bZ)
 (h1bU 0x3822a3282b219313b19909188a2844bb2a1890444c0530cea824610f6214c33aa189043588350eac826410511254bb2a09183fe44534eac82641104925089090c180a90490608a80e003e0ca) h1bZ)
 (h1bU 0x56065405763476275884721433121078965432015ed2125e1950c0493628197658431026128861e9590c805831608a576430214ca509e55a10c4817292279685432014a03125da15080c5038c278695420133d6306255d90c804fb8649657842031474189a165d0804cf4061c0540624430608940c80a803e189) (h1bN (h1bN h1bZ
 (h1bU 0x602a08c64ac6682caca844218428448488308982288484884c807003e00c) h1bZ)
 (h1bU 0x382a01b32a2bb1239a2988991084b3c2a19084d98834f0ac8642140140d3cb2a1900cfa2c112cea6842130ca144b3a9a100bcf28330cae68421300914c32b9a100cb42432f0ac684213605153c2b219083f41432d0ea486213083253c329a1083a40c54f0ca68402e8c30e02a21212143044908c0c40d003e18a) h1bZ))
 (h1bU 0xe4270e4aa68c04c86e6ca8ac80a2642134cea642086bc684d33a918821af19134cea426086bc6254b2b990821af16152cae462086bc5454b2b909821af14990290482700888a106103e0c8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19dd40415cd510d8d4491888c42619d4d0482b1441a967543120a5c886299d50c482949218967543210b1830669d9508c42da8a49876534120a66287045049050c181290488620a806803e0cb) h1bZ)
 (h1bU 0xc68aa906eca82c2c624a286440130eca8642127e814c33aa118849c28930cea864210e4a14c3ab219083f025130cae846211a8924848910c180a884a0888c80e003e0aa) h1bZ)
 (h1bU 0x53265641764645207543501423321076895213406f4c21da254c9041b9b0289765132406e2342619d48c501b70c498675324106da30a25d948d041bd862d0150210a41448604980a803e0c9) (h1bN (h1bN h1bZ
 (h1bU 0x203132b1a32a28998a921080543ab21180e00c0520624430602a1128228320510910e003e02c) h1bZ)
 (h1bU 0x65755023067243524131346210a679543210a7890a629590c40a9d981a756943201a74485d6698d04829c8c2a589643102a7030700d02921121842844605405406403e0ab) h1bZ)))
 (h1bU 0xec50042c0ae26ac88e4b2d0ea62864212f0ca862045ca40bcb42a1809172882f0d4a860425c550544b2a1908131509512ca8640232140d4bb2a19080e244952eca8640234d10c3d32a19009712c114d2a862404c4a14534aa18108c828334cea86240388914d33aa18108d32432f0ac864204d052543b2a18900fa14550eca8640233050c533aa19080fa0c8f2b0c862404d0314533aa18108cc0c380a82430610940c80c803e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x4075046236475635124153210a865742031b4c886259d504c0ad40e09a86532140b1830aa1d59048c2960a1a968534210a501a3014888830c1842844a0640a212203e0ab) h1bZ)
 (h1bU 0xc6e80a8608c4e8cc6a4a2862a42112eac864031e680cc3b2a189040428530eca8620516ca0c4bab209814761c14d0ea84261048615342ba19083d31514d2ae82460e685152c3b219083bc0c54caf08240700430e0290912218308502940c812403e12a) h1bZ)
 (h1bU 0x78052668454560543763242313112076895432016b5111a1e950c805a62a087965421305f0a0a9e1590c8056f224978654302145a88a5e9950c841a696089675431025e4505e61590c4099192889765421034584861e9590c085508a287a564201357e285e25950c80534064798654302157c18a5e1950c048f5861c0340a44430620920c20d003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x10ae0a8acce6a2864842642130eca862057a910bcc2b1a0815e624330cea8624179c314bc32a18095eb0c3842814818890a182282490620a80b003e08c) h1bZ)
 (h1bU 0x30939b8aa9a332931a1a1002090844b52a11884cf28512d4a8460333ca0c34ad219084cf1450d2b48640333c50e10a0922230380490890980d003e08a) h1bZ))
 (h1bU 0x705817628356447258764532321109875642301497205e29950c8053da60975864132039290a5d61908c40db24197568431204f288a5d9610c8052d22179856423104fc606259d50c804fe14179658413204ee28a5d96108c411f8a1785694213046018a595e108c40fb061c1140a28424608a40980c803e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x110d8158991c854d49885504c2619d50c842ece049876543210b5c892619d50c842e32218976534210ba84a280c828910c1812884a0640a20e003e08b) h1bZ)
 (h1bU 0x1bb32283a9abb241a29a10891084c3ab21081cda60330cea846212f1214b43aa1081c3b482f2cb086421364944c3b2a18814d41c10d2ea82640f14613b4c2a0901cd01830f2ac86241340512cb3c211884b30c90cf2a84260fa031604a05242244215108c0c215003e14a) h1bZ)
 (h1bU 0x102332ba0329a3aa39a8a19189084c33aa11883984852d0ea84602ea920cc3ab210983d144512cea86402f78a0bcb2c219083df250cf30a86420f1461434baa1180bd81830f2ac82460f6451604a0524224421620a20c207003e10a) (h1bN (h1bN h1bZ
 (h1bU 0x2c68c2acc84640a6a8286421c0260421502941141882824c05106403e00c) h1bZ)
 (h1bU 0x19409410d9c94d50c5098508c42559e10048eb44219756a42301acc701d6a58c85029e8c2859a641302aba3070151090912180a884a04885806403e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRLLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xdc0415509c99d9549910c84c42a59d50840ea62419a57632410a7e49269d950480ec18c18796541203aee2870450192111181284460620a806203e08b) h1bZ)
 (h1bU 0x40806ca8aeac90e4ca8624622412f0ca842070d210d3cb2a09904365054f2ca806430d4b0543b2a190842e24550eca86402ef890d343aa19083e41454d0ea8640301050cbb529a100bd30d14cf0a84602f5c32604a21222213084828c0c20d003e12a) (h1bN h1bZ
 (h1bU 0x3032a90a1b28a1991085433a8a1816162834d0ae8264185851604a0520628428610a41212213084c06406403e04e) h1bZ))
 (h1bU 0x568473650644716268242324113508a576431025e3812295d90c4097860298576432015df422295d90c8057750289576423105db092255d9048c10a42289765421305b6a1225d9508c414da8298765412305d862261d950c8416698292110580a50450510980e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x652704576657643325414113207698a03412bc4c82a1d9508c06eea249876542301aec886299d50c842ee9288967543210aec48b0150191111218290490610a80e003e0ab) h1bZ)
 (h1bU 0x3b2bb2a12a31a12b1a09810118884c352a10984f428530d4a86403264a0bb42d210984f4144ed0b48640326450e02a2130214320520920c207003e08a) h1bZ))
 (h1bU 0x302a2bc21a1c339293a1aa43190890804abb4219081aae0134cae2480665f014d32b89218197c0350eac864024ee81543ab2190813ba0330cae86042611824c3ab2190095760530eac8642055d80cc33aa19081a948950cea862405a9215433aa188116a48312eca86420698c24c3b2a190815630530eca86402558c0cc32ba19081a425112ace864204a09144ab3a1900928243242244245108c0a80e003e228) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x305206475726174562434312109786543120b60582a19d5048c2c01419865741320b0048661d950c842d80e0a687541320b003065a15d048c2c00a19687531420ac8192619d4c4902b20629658743210a4018700d02909142143045049211819003e12b) h1bZ)
 (h1bU 0x3283a2a2b8b0139a19211ab190884c2bb219084924854ed0a8624123cd04c3ab21180c7930330cae8640305890cc32ba1900c901c12ed0a8246113c614b3c2a1180c7218330eac84602f7c524bc2b210983de1452d0ae84602e2850cbac32109845c0c52cb0e8460301430e01a0522222430608a411415003e18a) h1bZ)
 (h1bU 0x101881415cd985151c5d8c54c8d0481661e80850db7520987654321068542261d950c8414650298756432106cf0a261d590c4817f422a8675423106ea90a29d9504c81a69828a765423016b6606a159d0c80584128a8567413204bc48aa159d0480d67121c03242223045108c0a80e003e169) (h1bN (h1bN h1bZ
 (h1bU 0xab2099b12a12299920a880452bb219085fe24940644442860c0942250442640a40e003e02c) h1bZ)
 (h1bU 0xc095198094d591450850cc84215e58d080694c419756a34201a50485da254d0482938c28675943120a4c28b025029110c140a50450640a406403e08b) h1bZ)))
 (h1bU 0x22bb02902a0ab9b3422c139899219084d342a0190947940f30ca8620450640cc3b2a189013985112eac8642037210cd33aa189015260352cae846205451254bab2190815044334d0a84260538a14d342a181094b28352eca860244f8703b542a1188113188ed50a86240314613b4c2a19008b718314eca864202ac5244bb2a109810214514eca860422a450d4ac3211881000c952b0c842604643154ac3218090ff0c380a82450520920c413003e268) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x420535740624665165324311209a75643201b426069da55084c2a81418675941230aa028700d10905121812904484a06207003e06b) h1bZ)
 (h1bU 0x39ab43813882b2341a8a12a198904bb2c21900c2d84330cea842611b581533c2a18903d4444d0f4a842071b0a0bacc31a108392150cf4b084260ebc51610a11212212814906409207003e0ca) h1bZ)
 (h1bU 0x50505625386417264687143232410978654320168b212a1d590c481a32229786541320680582259d50804d9c141a85763421064c4a26959d0840d39921a86754320166a3829a1d508c41220c496785421305e430a99e150c409090c197865432014e42925e1950c085310a2978654310257e2869da1508c416406497685431203b018aa19d50c408eb861c0340a24430608a212819003e209) (h1bN (h1bN h1bZ
 (h1bU 0x2cc84c0a8c2486a2648a620f4d0a624817cc3144bb2a0901dee0c340641450850c0940a44460640920c803e04c) h1bZ)
 (h1bU 0x826c4ca6ca840c288aa0482642610f2ca6482144c524bb42992085100c930cea8426144431640b0108580a82450520980c103e06a) h1bZ))
 (h1bU 0x181d4d4d8d9d141c98950904c50841e615908c0530c848a765430124c0c06a195d0804d23a218a576431204ac50a6195d0c8052f0e079685432104b8312619d5080c4e30c28965742031378289e59610c048ea0a186597340124041a21d5a5080c51b862c0542220c30510940c812403e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1814d559195cd189084850cc402a1d9508c06bb602a876542301b6940a61d950c842e91288956743210acc48a48448842c0544244460610a80e003e08b) h1bZ)
 (h1bU 0x1b3a8133b41029aa21a090a29908354ac218904ccc8130eca862052eb00b2c53a1810cba8854eb30864212e9224bb42a19084cc340f52ac860252e8c0c4b3d21900cba248ad512862412e8515089090c1812904505406406103e10a) h1bZ)
 (h1bU 0x3121b3832aba02a313a98a1090984d3b2a18903be6054d0ae86240f29113d4b2a18813b4302ed30a82604f3850b3acc1a100bcc0d10af4c82640e9831610a1120a12288482510980d003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xe106ca268aa4c424a688260134cea864037e70154bb29a100df9a0524224421602a2122230308540940e003e04c) h1bZ)
 (h1bU 0x181c15d908d98d4c944490d042a195d0c8429a22198a6541320a722929e1590c0868d0a17968543102a84187045018890c1822824a0640910c803e08b) h1bZ))))
 (h1bU 0x2930832a392b032b9b22a1ba099909044ab3a09180c6a052ecb08046235211532cba11880d34894acf08640234914432bd211880d138114eac864022d4c444bab209018c13030ed4a802642a4a143b4aa00918a72834cf0a826403406252bcb210098cf1834aed2860243385452bb4a10098cd14380648448620a089207003e1a8) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x6065056465437251344213210a875642310af288625d95080c6cb8e098a5634210a7c2a2a1d59084c2a10a1a957631420a74193044848830c1822824a0640a412203e0ab) h1bZ)
 (h1bU 0x3283391a302132a42ba11889a8903b452a098145664152cea86241141814b42ba11883da4452b0ce84602e2510b542ba09183902450f2ca8260516450e10a1120a12288488640a087003e0ca) h1bZ)
 (h1bU 0x9915dd584114d8521c9850d4c88425e1950c840fec21a796542301630a069e1590c48161a22a8756432014b08861e5950c8418b960796854123062a509a5e150c8051214189765421303c2489e61590c804e71218796543201488305e5a1508c41608649687543210478189e5a1508c411d861c0944241448610940c20b003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xca0a0c8caac8426286464212f0ac684217ab0443cb2a0811de80c341240c50844c0541244460640a40a803e04c) h1bZ)
 (h1bU 0xc20a0ae68ca48cce4646a828642130eca8640342281543ab218904ec44530eca8624138ca14c3b2a18814e428312eac684213e8944c3b2a189048824530eca862053bc90e0190912218304510940c80e003e0ea) h1bZ))
 (h1bU 0x155a1014d919cc915de1890c44c8421e5950c840fec8497856420133f6a065da150c408fe24187a65432013f4582295d90c084e71427a685431023b45062595d0c480fc92287659432013ea2926195d080c4fa0a276598432103f01921d659080c4fb062c05442244216088c0c40d003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x650456026354736321415243108769534201b85106a19d50c482dfa229a57642301b864919e2550c482e00c2869a534102ad4305e25590c482ab0a2a796543201b76287045029090c180a90488620a806803e0eb) h1bZ)
 (h1bU 0x2b39838b81aab12a0b0a131a10982d4bc209184abc814f0ca8246101b00b2c4ba189044a8834eb308642101920d2b43a19084ab340f52ac86421018c0bd344a0918406242ad4f28426112850d08921091882824505086207003e10a) h1bZ)
 (h1bU 0xce0ca4c6e8a40a8e2a8a642642810ed2a86402e2a20cc2b3a109838344514cae82460e24913c34aa11883880c50ed2a86402e1c30e04a2120a143014a0510640b003e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x8c4aa48c84a8026a8260642188280c90890c41412443804a05207003e00c) h1bZ)
 (h1bU 0x6030557435676454211243210a975640321a94886a5d58c9042a38a49857643210a7c1a3015088890c1822884a0640910c103e06b) h1bZ)))
 (h1bU 0xe68aa0650e4c86c2aea8c8ac204862412d0ea68240585884b43aa18901616112d0ea862405e1814c3b29920818146130eca46820605144c3b2a190818544530eca6842063c584c3b2a190818f15130eca68420624384c3b2a19081890d1902c0421502504920c203e148) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18dd19d48151195590c4c4848261d950840ec03019876542130b4c486619d508c42d58e09785634210a522a21e5950c086aa8a19758642130b0a18b0150890910618290490890c115003e0cb) h1bZ)
 (h1bU 0xca0a0a68ace50cee6c42688624214ceb082604ffd10cc3b2a18903e428530eca862051f8a0c4bab209814841c14d0ea84261038614bc2b1a1083d31514d2ae82460ed05152c3b219083c00c54caf082604f3830e0290312218308508940c812403e12a) h1bZ)
 (h1bU 0x640471256056135749867532132410768a5432016c6c82a1d95080c58c302a8756423014c4892a1d59080c53f2227a8564213046a48a29d590840cfd92189765431206ca3819ea150c805220c476a854310248a305e29950c8051a0a487a65431023f828661d9508c0528064978654203155618a61d950840d2c861c0341241430510940c814803e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x3ab231ab28a09219a09290054ab3a19085f924940641450850c0944244460640a40e003e02c) h1bZ)
 (h1bU 0x282a31bb130baba9098a110a2984c3ab21900d0885150eca846214312144bb2a190850429150eca82407110a0c4bab219084f525150eac8240739890e01a05212283045108c0c80e003e0ca) h1bZ))
 (h1bU 0x10d8c145d8a1519d4e11d5188c84425e1950c4814928297685432105249125961d0c805439a0798654203149660a61d590c04930981968574302150e581e5a1508c052594498576431024c25062595d08c04f112489567420313c448a2595d0c408dc121857694213046c28a5a15d0c408fe8a1856794231046c1925961d0c048fe861c0342242442860c41140d003e1e9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x567304154573546412263321009587643210bb7c0229d950c806e96028a76543120adf806a1d950c842b85019867534210ae0c0644444860a1128228320520910e003e0ab) h1bZ)
 (h1bU 0x3133a9b32a029bc20a921a18890434baa19084e89054cf0a864033651443cb2a18904e22c134d0a8640337ca0cc3b2a11884b124530eca84602f1890cb43aa118847e1452d0ea846032ec50d3b42a1180cb50c92cf0a86402eb830e01a0912218310508908c40d003e14a) h1bZ)
 (h1bU 0x3282a3c2833aba1a1b2189118890543b2a19083ff4852cf4a86420ff4d0544b2a09903d0305314ca82604ed4c0cc3ab20901bf92434d2ae82604fa850cb3ac192083f20c94ceb084602f8830e01a21212113045108c0a40d003e10a) (h1bN (h1bN h1bZ
 (h1bU 0x1c19195585148cc9048c421e594d0087080a2c2140642442850c0940a483104c06806403e02d) h1bZ)
 (h1bU 0x19411509c1849950850d8d4c84299d650c842b9a229567a34210ae0702629590c40ab7181975a643201ad250616a58d0842ab0c2a589643102a6630700d02921121842844a04c05406403e0cb) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRLL : E19B.Tree :=
  h1bN h1bTRRLLL (h1bU 0x60510783404657253716763542834212106a985432100d588259e150c84034e0296785432010d380661d590c4801cc2298756431020730865da150c4803424297685431020d090661d590c84033a2498756431200cc88a61d590c4083322197658432100ca70299e150c084321a06987542310094611a61d50c840189826987543201062605e5a150c4803194279685431020c650565e1908c40309246a5784312007a489a95e10c4081e921768a5431200c4309da2950c408310c187956423100922921e9590c480200a287a564310208028688488888c214807003e327) h1bTRRLLR

set_option maxRecDepth 100000 in
private def h1bTRRLRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x10d9559d8d15851448508c8c02619d50c842c25028976543210b0448a42448860c0548242448620a80e003e04b) h1bZ)
 (h1bU 0x3b01ab313baa023322a2988918904c32ba0901c2d84330eca842610b181533c2a189042b444d14ea84260ec8c13453aa1081b97302eb14c6840307034610a1121221288482540920b003e0ca) (h1bN h1bZ
 (h1bU 0x4625737665143451232109867543120c2a382619d50c40b098c18965734201c26292a559d0c08709862c0341241448860c0948244450620a812103e08d) h1bZ))
 (h1bU 0x151d80dd9195c99115d09448c84c401da5610804d6a7009a6754123059b806a5d590480d65d029875640321576c2261d590c08529b0498765413025a691261d950480d58a418a7564321055e4a22995d00c856992490912218290444604a80e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x1d4959d1558cd190c48c90440261d950c842d41489876542310b24512a1d590c806c9128a875642301b5049280c848850c1812884a0884c80e003e08b) h1bZ)
 (h1bU 0xc8ea0a8ce468c8c68a642264a2010d4ea864033c7805433aa180947fa0930cea84206f85814c3b2a109843160312eca8640324c925433aa18904a824550eca8620525090c828830c142250450640a40e003e0ea) h1bZ))
 (h1bU 0x20328c39039b2a939ab23a2b1892190842d3c899021a2d0114ace04682637084d2bb091a018cc1114ace2648062f02452bb091a01a1a2112eac642803924844bab0992013b91112cae24680396424c32b9892014690312aec642806022844abb091a018388930ace6248064620cc3b2a190816e52130cea684205e9444c33a9a10819750912cea648206551844b3a9218819e45108980a42304520920e003e228) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x55654753512237324624311009876542310b1c512619d50840ecb941a865741302b3a492844848850c1812884a0884c80e003e06b) h1bZ)
 (h1bU 0xe20a0ca86ca4ace468486a26842130eca86421246844c3ab2118848f44930cea86421198a44c3b2a188143728330eca8642120c9444bab2118848124912eac842071bc90e0190511218302510940c80e003e0ea) h1bZ)
 (h1bU 0x194dc14c1c90d9855d1d8485050d48161a6804c91b9d20a8756432106e541261d5908c059a424987564231068108aa1d950c805b7a48a9765432106ca522a1d9508c05a8944897654210369a506a5d590c84196128a87564230149849225d590840d11121c03222283025088c0c80e003e169) (h1bN (h1bN h1bZ
 (h1bU 0xae0c0a6ac8e46a28c482624150eca860257ed10bc4ab1a010dfd1430f2ca4682179c3243cb29a0905f70c5842814848830a182282490620980d003e08c) h1bZ)
 (h1bU 0x470253607153765512436324109786542301a408866159d0840e8d9219786543120a422870150492110614310508920c107003e06b) h1bZ)))
 (h1bU 0x82c0e4a60c2cea8a68f0c646a482421314ae806424c23044b3aa190812f88512cea864024be20cc2bb211880ac84530aec846022b210d4bb2a118813250552eca846024c940d4bab219080fd44552eac864023f510cd3b2a118813130534eca846024c4c0cd3ab2118810824534eac8460242090bc34aa19080c5184f0d2a8640231460c3acb1a1081290d0f0d2a86420308313c34aa19008c20c384282488610910a80b003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1900d81cd1d5505854c909484c21da950c842cf9a0a875642310b3c6066959d00c869a92185a6743021a6a28700d109050a1812904485106407003e08b) h1bZ)
 (h1bU 0x31009b3a82a2b9338a28a1a1910843cb2a11884682c112eca82460eb4a144bb2a0901b8b28334cae84261178914d3ab218814302432d4ae8426119051532bc219083910c550cae8240717430e02a11112183105028a0c20d003e10a) h1bZ)
 (h1bU 0x603505404657626247316241132350987654231068380a6159d048c151c22987654320167b086a19d504c819f2429a7654230162c61269d9504c81771829a67542301610492699d50c8412f122a11242223015108c0a80e003e109) (h1bN (h1bN h1bZ
 (h1bU 0xca0686e02ca88ca46246a42130cea680437c86443ab4a0811df10c3822824818850c180a90488540940a203e04c) h1bZ)
 (h1bU 0xc40a0ae866ecc2ac4e8a6224648130aec846034192244bab2118850130912eca86420fc4c144ab3a19084f925112ace864211f491602921122123015108c0a80e003e0aa) h1bZ))
 (h1bU 0x15317647307627342856653224110987564320137108661d9508c0520241978564132047c88a5e15908c051c2218976543201480505e61590c4811f1227985643201470485da61508c41268c1879654123045c289e29590c805140a1c1141248442620a10c407003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x54736273364562351242141008976540132b92c2261d590408ed63049876541320b8e91229d590c806bf9288a65740312b904930150190912218290442608a80e003e0ab) h1bZ)
 (h1bU 0x3382821b2b3a239ba922898991084bc32a11883d188350eac86420f4510cd33aa09183f728330eac648213009244bab2189043e2434f0ca684213006453cb2a099043e1830d4ae84260fdc50e02a2121214308520910c107003e10a) h1bZ)
 (h1bU 0xc06a0a8ca6ac60a8ce42826482414ad0e84602eef023d44aa1180bba282d14b284620ee851342cd219083a10c4eb15286402e8430d028a10a140a48460640920c403e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x3a82311ab339a2908a298904c32ba1900e0a60330cea86421820703b4c2a1890602182f30ac84261810514bac3121886040c980a824888a108542248460640a112803e0ac) h1bZ)
 (h1bU 0x76427560155354546213234108975642103aba605e9a5504c0aa1141a695843120a822a308508909085822824904c06806203e06b) h1bZ))))
 (h1bU 0x743865056437658125445263471122130085a7643210147c02295d850c084ee028a5761432013b80561aa40850c4f540a967540132111422a1d950c80436d02a8765432100db40661d950c8404bc4898765431200f910a61d950c4083e4417869a0124313cc822595d040c84430498756423010dac0a61d5908c4036b01a87564231012e892a1d5904c803e222a8756413020f888669d950c840351488a76542310128512a1d95084c030142a8765421030c050669d590c8404a1288a756423100d449261d59048c03012298756412030c048642430510940c80e003e327) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x9cc15909c520d9914c854c481daa550c842c18c1a786542310a7a29308504911109842824886409087003e04b) h1bZ)
 (h1bU 0x3a3018980a33aaa211ab099229084bb42a10984484852ed0a86204fe520d43b2a09183c04454f0ca82406e0d10b53c2a10983c72850b4ec8460313050e08a0320a283045204c06406403e0ca) h1bZ)
 (h1bU 0x65437561754154264326212343100a856741032611822a159d004c9846049a675410324e1422699d5004c93850489567431205f50a22559d04c817d42489765423105d892225d950c84176244987654231062262261d950c8418898492110580a82460540910e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xca06ac06a88c84262a48642130cea8640379e20d342ba19085e7444d52ae6842179c9144d3a9a100de718384282482850c05422483105405806403e08c) h1bZ)
 (h1bU 0xac8ea08a4e68c4ec664822462a130eac8460340a1254bab219084f945150eca864033a910cd3b2a1180d0328914cea8642138ca1602a03242242844a0620980e003e0aa) h1bZ))
 (h1bU 0x5057260454756372534641323121097586431023a69066195d084c0e72229756842013398886295d90c840ec144895674231038a4922559d084c0e412278695430123ac322259d50804cea8c197658430213a4289e59610c048e80a1c2140621428610a10c807003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1c951509d14d8d94c104408c841da96108c42db864a895743012b6c18700d20911141822c0460640a40a203e04b) h1bZ)
 (h1bU 0x329b2b822932131a3a0910998a844bab21900c14c0512eac8640329a8244bab21900c4ea0530eac862412951144bb2a190848628912eca864211b8a14908830a180a844a0620980e003e0ca) h1bZ)
 (h1bU 0x1514dd90d95509dd0dd8c804c88404259e150c841c0a4497685432106c290a5da150c805b0a4169785432106fc4a22995d0c481879228a6574310261e4859e6150c841bf8a46895743210692289a255d0c805a48a1c4141248448620a20e007003e129) (h1bN (h1bN h1bZ
 (h1bU 0x30a02b1bbaa0b121aa119083c4b2a0109dfd142cf30a86403790343cb42a1180def0c9806824888a108984284460640a08c203e06c) h1bZ)
 (h1bU 0x1d819cd8d40949514904c48d042619d500c4aa1a218796542301a8a606619d5084c2a21219658731420a781930451090910611304504940a40b003e08b) h1bZ)))
 (h1bU 0x2a134381bb0b4298ac1a3aa318a110803b54aa190817be012ad14042865e3104532ba1810930c0914eac8460232f01453ab211880cbc0352eca864025ce8154bb2a1908173a0312eac864205c21244bb2a18900fe84512eca862043fa10c4bb2a190097160512eca864205c580d4bab2118812d44952eca862404311154bb2a188110c44334eca862405fca14d3b2a188117f283242242884a0610980e003e228) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x194d41505988c510484d188d42a1d950c842d4d029857642310b0448a48448848c0541244460620a80e003e04b) h1bZ)
 (h1bU 0xe04ca8a0c684ece6aa26468242130eac8642120a80d43b2a118843448334cae84260f9090cc3ab209904801c10f2ca84260ef860d3cab2189046d1434cb0e68420e90344ac33a09183dc0c530eac84620e1430e0291111218308520890c115003e12a) h1bZ)
 (h1bU 0x657305463874256437265214321100a5867431206c3c026959c50c81b0601a87654320167540aa1d950c4814050198765430215f8c1261d950c84151301986754231061c51261d950c4818614298675431025a6506a1d590c481a4128a865742310568492a195d0c4094b121909122182884a0888c80e003e189) (h1bN (h1bN h1bZ
 (h1bU 0x3809b2a3bb2a29911aa090854b42a18905f5443350ca864217bc90c4b52990a05f70c581281448860c2141250320510608a803e06c) h1bZ)
 (h1bU 0x1232a89b33a982312a009a1912884bc32990a0516144f2d0a462814583170098108540a44450610a093003e04a) h1bZ))
 (h1bU 0x570546643572845321376326412100985764230150f092619d508c4146308a876543210514a0a619d50c80527148a96754310244a506255d90c8413792889576423104dc492255d90480d2f121c0340a444504888c0c80e003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x650504563624326213434121509865742310bb0892299d50c842da1448a76543201b2450700c848a108981290490620980e003e06b) h1bZ)
 (h1bU 0xecc8c0840a886d0a46a264642a2130eca8624131e115343aa1900cc645134eca8624137cc14d3b2a1900cde30350eca8462100891543b2a1180cb02430cf2a8460337c60c3b52992084b20c92cf0a8640325830e01a0922228310508908a40b003e12a) h1bZ)
 (h1bU 0xca0ac4026cc84a90e6246886a240d0f4a68024fc15043cb29a100be55092ecb086402fa5124c32b9a0813a2442f2d0a86240fd0a13cab421810bf324512cae68024fc890b44ab9a1083bb148af4d068042f2051602a09242143104906206087003e12a) (h1bN (h1bN h1bZ
 (h1bU 0x141919559450c9084cc8425a1d48c05307061c2140642442850c0940a48448620a80b003e02d) h1bZ)
 (h1bU 0x516505035654746364241223108957640231a9d086a59d50480ea4a419876543210adc2a30150492112184284460604a806203e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRLRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1c14198d5519d0d0c4884d048261d94d040ac5481a876543210af888a1e594d0482c48a29a85634201a7c286615d908c42ae064a968534201a56187045048850c180a844a0640940c803e0cb) h1bZ)
 (h1bU 0x280baa1b2389a2bb120993299084533aa188143828334cae864210c09154bab2188142a2430f4ca842070f860cb52ba19084091452d4ae86204fe050e01a1124221310510890c207003e0ca) h1bZ)
 (h1bU 0x18148151d18c4d9595e11d04c84d48261d9508c057f60298765423015fb41261d9508c054150298567432105f88a26159d0c4813fa2289756432105b862225d590c4810198289576432105f4512619d50c8415d94292112210b01508940980e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x20ec06ca846c64886aa422182282481860a0928221320508940c403e00c) h1bZ)
 (h1bU 0x31ba80b03393092a990a1a219082bb54121884c2884aed504860330a20bab45211884c2844ead148460330a10d44ab921884c2505512ae4860330940cac35219084c24452b0d48640330910c54baa11884c2305152ea84603308c0b53caa19084c2284d4f2a86403308a0e10a11211822482603405406403e18a) h1bZ))
 (h1bU 0x48ecc84a8c6e6ca8aec6ea8460220420f30ca846206aa223cc32a190816f884f30ca864025be20d44ab219081aa451512ac846205bd11544ab2118096f44314eca864206a8a4453b2a118816f28514eca846025bca0cbd2b211881aa1492f4ac864205bc514bd2b2190096f14384290488608b00c807003e188) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19c1d4cd18194d14c55090848425e159008c6d9a219786543120b14621e25950c842be9818957643102b2c48655a1cc9042be0649658732140b0a18b0850290910614304504920a80b003e0cb) h1bZ)
 (h1bU 0x382829b3299ba33aa18a12109084b3ac2118849a8454ed0a8640326920d433a9a10841a29114eca82641034a14b42b99200c1a1492f4ac8620503450cc3ab2190842b0c54f0ca846030ac30e10a03222223045048a0980d003e10a) h1bZ)
 (h1bU 0x5067240366548546743753121431209568a021346f1882a19d5040c995e08a867540132657812299d5040c9aad088a675401326ab412619d50c4813ac2898675413204eb092619d5084c18ec2289765423105b68a225d950c8416da2498765423106be62261d950c841af98492110580a824a0508980e003e189) (h1bN (h1bN h1bZ
 (h1bU 0x3ab232a31322990920989804c2b3a19085f925180a44444860c0548248448608a80e003e02c) h1bZ)
 (h1bU 0xc0c09914dd95d05149490c442299d50048e98141a785641203a58285e9658d0482938687968542103a3e18700d088850c1822884a0640910c403e08b) h1bZ)))
 (h1bU 0x339282a302a3a9c11322a41b1a090988354c2a0819168c4130eca86042542144c33aa10980ef84550cea8062454112543b2a09018ef4432ecb08206459ce03d432a118096530934d0a86420594a44c33aa190815e1c12d0ea820642dc61533c2a00918b718334eac82604490524d3b2a01188f3145350ac842063ec50bcb42a19081240d0f4b0c824603ec314533aa10098f30c340648444604a212813003e228) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1941991d40d58d50c508854c84299d61040cad32219576a42301b447025d699048c29314285a7640321b0c30701501921121822884a04c05106403e08b) h1bZ)
 (h1bU 0x282b2c1a93b21bba321098992084c33aa09903b78854d0ae82604edd10c53b2a098141228334eac8240714c90c3d32a09184531852f4ac8264104851608a0920618302508940c806803e0ca) h1bZ)
 (h1bU 0x180d49c1518d1921cd1d94508c54482561a80850da762089765413205e180a61d9508c41a6d0489756423104cd09261d95084c14fc22987654321057708661d950c48193a28987654312045688a259d50c841a614891114180a90488608980e003e129) (h1bN (h1bN h1bZ
 (h1bU 0x332232828aa229b1091918853c2b21900ded502f2d0a682417d460cbac3118a05f70c58128848289108581250450620a20b003e06c) h1bZ)
 (h1bU 0x22b382391b2832bc1312a18988903c4b2a098150f4c12ed0a862413a1214c3b2a18903f544530cea862052f910c3b4aa189050f340f30ca826053a0c0c4bb2a09904be24512cea82604fd490b3cc2992084d9148f12ca8460313c50bb44a9a100cd90d10ed2a8642113c31604a1120a20c30620a20a20d003e18a) h1bZ))
 (h1bU 0x1c811858d50149961cc59d504cc8481e615908c4110481a9576432014e6c06a159d0c841392218a675412304d450a299d508c053394189675423104e0382619d50c480ee8c278695432103a4305e1964d0840ef8a8796584123038e289e19650c840da0a187569421304c6189a165d0c84129061c0542228424520920c213003e1a9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x11815019558ddd8d50c48c48842a1d590840ee5a218967532410bac51261d9504c82ea8e08976540213b823065e1590c842e10a89875640132a8a2866195d084c2df8629857640123a9c1870150192112212308508940c113003e10b) h1bZ)
 (h1bU 0xe0a06c2ca6ae8ce686a8484242130eac8462134210d3c32a19084d0482f52ac86421320c0d433a9a0904c329114eca82640fb0a0cb42b98a104c31492f4ac86240fb050d43ab190a04c40c530eca864210a430e10a05222223045048a0980d003e12a) h1bZ)
 (h1bU 0x20a08c66aeac2ee6c6a482844212ecb082406f6210d433aa10983d948534eac82640e58914d3ab209813ad2434d0ea64802f5c62543b2a19083cb0c530eac84602f5030e10a0920a24308502890a80b003e0ea) (h1bN (h1bN h1bZ
 (h1bU 0x32ba1b229131a990a12188804c3b2a189060c29130cea862057fca0d432ba1881609243806824888850c1812844a08a0c80e003e06c) h1bZ)
 (h1bU 0x656260270135754714245332109876543210a4860708502911111822824505405806103e02b) h1bZ))))
 (h1bU 0x10cc108e870ac64e80a64a2ce64a824212ecb0864203ca145433aa09180f16054d0ea826403c5424bc32a11880ea2c0f2d0a84260324a13cb42a10818bc28312cae86402370944c2b3a10188d924512cae8420634890cc3b2a10980ea1c0ed30a84620324623b4c2a10098bc1830d2ae86042370544ac33a11808d91490d2ae8402634850c32cba11880af0c90ad2e842602bc31432cba10818a60c3806824828a09211819003e248) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x119541959d19c90c84904c4d4261d950c842cd6029857643210ae04a244444860c0548248448608a80e003e04b) h1bZ)
 (h1bU 0x408e4ae806ac8cecaa6822642412ecb08420703210cc33aa18904386054d0ea82460e191133d2c218903a1144d12ae86204e3c50e08a21212212904826209207003e0aa) h1bZ)
 (h1bU 0x760154564053867463675321234210a97564320165980a69d590c80595d049a7564320165540a25d590c84194c24987564312043308a2595d0c84176c21987653421063892261d950c84183a42897654321065051225d950c8419394291114180a84460640940e003e149) (h1bN (h1bN h1bZ
 (h1bU 0x302283b298aa91a3090a19043cb2a18095ef8834acf2842617b0312bd4c1a1085ee0c384281488848a0922228302520980d003e06c) h1bZ)
 (h1bU 0x230ab8329ba9a323b1a90a119084c3ab21900d09c0530eca864033ae82543b2a1900c9fa0530cea86421348a24c33aa18904b628530eac8642134c944c3ab2190846324930cae862410cc914888a108580a844908c0c80e003e10a) h1bZ))
 (h1bU 0x1501954120d95c9d915d884d0c4841e25950c84110484a78564210343ea06a19d50c408f924187a654320143c581e9a1508c40f01448a67543120390509e5961080c50e9229765843021422289e59610c0490b0a196587430213fe189a15e50804d05061c0540624430620890c40d003e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x194094098d9d5118d048514c8425d6190c40ae5441a578634120b9490a1da950c086e29a08976534210b7c6121d5a90c842dd9229576a34201b76287025089050c180a904505406406403e0cb) h1bZ)
 (h1bU 0x341b2382b11b022b9a90a1a892084c32ba18814b384330eca862052d580cb3c2a1810cb4484d30ea684032d0c242cbb1a1083c21490d2ea680432b851343caa1900cae0c8b0f2c86240f0831604a0524224288460540940c103e10a) h1bZ)
 (h1bU 0x32a28310392b21b299890a1a10842bb4a1180b918434eb2c84620e45213543ca1900b90242b152e86420e4061604a0514140a303205205406403e08a) (h1bN (h1bN h1bZ
 (h1bU 0x640e0a6c88cc8a2862a244150eca8642181700cd32c1a0906042452d50a8642181062343caa1900e010c344244442848c1141250450604a40b003e08c) h1bZ)
 (h1bU 0x56636051016745414232453210a765840123a6e8869d5a50048ea792196a8534210a72323015108830a1842844a06085806403e06b) h1bZ)))
 (h1bU 0x280b1c3a1bb322a91b924322912098804d2bb01920982c2134aec2648064b022b543a1081989b0134ace246803aa884d2b3891a0148a1112cae624803464844b2b8992012091112cae246803624244b2b9892010490312aec6248056a284c2bb091a017388912ace6248059a20cc33aa118819546130cea684205b8c84c3b29a10817a31108980a82490508920e003e1e8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x15d0c15019588dd9904c494c84225d5900c86b6421869a543102af43061e958d0482a00a8a876543210a382870850890511180a844906409107003e08b) h1bZ)
 (h1bU 0x29b23ab23b412a39290909a188054bab21188488a0530eac84260fba114c3ab2190841e84330eca86420ff0a1490890c0541250448610980e003e08a) h1bZ)
 (h1bU 0x3064827576453121565431152432009a675302416d1822699d4c4901b3e049a6753024150f42225d588c5012448889756213404932126195c8c501664818957623140457122255d884d0118c44985672314056d10661d948d041b5a28844c0541250320508920e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xe0e64a2ace8ca64286c84214ed2a862057c5143cd32a09815f214981284482860c0940a503205106406103e04c) h1bZ)
 (h1bU 0x3190881233a3a8b9b2a82191a10834c3a8a190510620d2f0a268414458434c3a8a19051460912cea4682145d18640b01085409412443085406403e08a) h1bZ))
 (h1bU 0x602505670526546743732341143210879564231055920a1e55908c0516c8197658412304ef08a6195d08c052ac2197a56423013f6a06a59d508c4155a4197a5643021554581aa1d4c9041529448a675432014545062995d0c804fc12168a9541320552189e56a10c804e5061c0942228302460640640a403e189) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18411415c4c9dcd0d5088c5058225d590c806efe029875643120ae488a6195cd0806e9a218976534120ba850a80c848910c1822884a0640940e003e08b) h1bZ)
 (h1bU 0x339322829baba31a389a918a09044bab21180c84c0512eac846033aa814c32ba19084d245130cae864210811144bb2a19084e029112eca86420f84a14888830c180a844a0640920e003e0ca) h1bZ)
 (h1bU 0xa8e6ca8eca6c4ec4a424862260152eca8624105702543b2a1908414a0530eac8462102a124c3ab2190840384330cea8624104ca14888a0c0548248444610980e003e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x656136343451224532100c0540642448860a2128221320508920e003e00d) h1bZ)
 (h1bU 0x657630570766554314242121309876543120ae860629a54c90429d144a869542301aa4505da964c85029d0a27685942031aa428700d10909109812904484a06407003e0ab) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRLR : E19B.Tree :=
  h1bN h1bTRRLRL (h1bU 0x81280930654275376123747246534121096785431200d310a59e150c40834c4196758431200d308a59d610c40834c21a7685431200d290a9da150c40834a41a7658431200d288a9d9610c40834a219765a140321067025da94500c8419a0a87654321010461269d950c4803f9829a765431020fe606299d508c40251448a6754312006250a299d50c408189418a657423100944922995d0c480189228a657431020624865a9d508c40250c496a754312006230a5a9d50c408188c196a57423100942925a95d0c480188a296a574310206228702510910c214807003e327) h1bTRRLRR

set_option maxRecDepth 100000 in
private def h1bTRRL : E19B.Tree :=
  h1bN h1bTRRLL (h1bU 0xd0ea840a90e4662eca886e50caa4ec262400d12ae864200b3804d2bb09021825c0934aec24806097014d2bb09218025c02b2d50028640aea0543ab0a01901ca0950eac2860407281543ab0a19001ca0330eca846200a6224c3b2a109802988530eca842060a620bcb4500a1902764130cae806420818444bab2181081360912eac8640204d8144bab2190801360330eca846200a9424c3b2a109802a50530eca842060a940cc3ab2190802145130eac8642005d124c3ab2189001744530eac8620405d10c533aa190802129114cea8462005ca24533aa109801728514cea8420605ca0c53ab2190802425114cae8462008c924532ba109802324514cae8420608c90c88860940c80e003e3e6) h1bTRRLR

set_option maxRecDepth 100000 in
private def h1bTRRRLL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18c1419cc99d51d491444d084c21da950c842c11a087a6542310a46606a1965008c69a9217695843012b0228700d08921089882824485106407003e08b) h1bZ)
 (h1bU 0x32831bb82b2b22a21ba1890911884b3c2a09904254852f0ac84260f8d11433d2a1009c1e340f50ca86403038c0bcc2b209183b9244f14ca84602e8c52604a1120a183105105106806103e0ca) (h1bN h1bZ
 (h1bU 0x306742545146343122510a965723401c264861a5d4c9007098c19768531420c2818a5e1590c84308061c0340a44450848c4141244450610a40b003e08d) h1bZ))
 (h1bU 0x56065287563476024565441323121087965432105a12125e159084c15fa8297856430124aca06619d5080c55824297685420135a29065e99500c49659607958643120590509e5960d08416312889657432015562926195d0804d5f0a189567432105721921d6590804d05861c11406284226088c0c80c803e189) (h1bN (h1bN h1bZ
 (h1bU 0x994dd145509d8d4c5050c880261d94c9042ee9449867543201b345066195d0c842ee928a865742301ae248700c848910c1812884a0890c80e003e08b) h1bZ)
 (h1bU 0x31b922ab9b1a310ab288a19120054bb2a18904e1c0950eca86421206814c3ab2118846a84930eac86240fbe114c3ab2190841f84312eca862413c0a1490890c0541250450610980e003e0ca) h1bZ))
 (h1bU 0xc686f020c40e8c8d0af064aa248426130eca86420677014c3b2a190099dc032f0ac864203ba114bc2b219008ee84350eca864203b921543b2a19008ee4832f0ac8462066cb04d3b2a118811828534eca84602460a0c53ab2190811824514eac8640246090cc3ab2190819b1c12f4ca86420460614bd32a19009181830f4ac846204605143d2b211809181432f0ac864204a4344c3ab211881290c930eca8642037c314c3b2a19008df0c341244450610a111819003e288) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x60545561713663432134122400a867542301b4180aa19d508c06c25029857643210af048a48441850c0544244460610a80e003e06b) h1bZ)
 (h1bU 0xca08ae06cc6824cc2424864268a130eca8642124301542b3a190848d44530cae8640323910cc3b2a189041430530cea862411d8a150192112212304510940980e003e0aa) h1bZ)
 (h1bU 0x4016050653763246572542531432105896a014326e348261d950c8419ad04987654321069509261d950c409b8421a8675432106de912a5d950c805a8984a9765430216aa60aa595d0c0498f928a8567432104de492a159d0c08538122c05242243015108c0a80e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xc88c0a0ccaa8a42626486420d530a60285790a13cd2c182095e414984280c82888c1140a223204a06407003e04c) h1bZ)
 (h1bU 0x19009915c090d4d944c8c50944299d650048e8ea21a856940132a3c487015109030a1822884a05085806403e04b) h1bZ)))
 (h1bU 0xc4ae0a2a8ce40e6c8a2ca868266424112ace864204528144ab3a1900914a030ead2846204861143ab4a11809218434cb0e846204ad21532c3a118092b4834caf28462036911532bca11808da4430caf4820644a8e044bb2a19080f930512eca864023e4c0bc2cb211880ab284f0b2c846022aca0d2bcb211881291892b14c86420354614ac53219008d51834aed2864204645152bb4a190091914381248448620a209207003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1940941d8d9d1950d048514c8425d5a10048ebcc219576a42301b38701e1a55084c2a014295a7640321ae83070150492112180a884a04c05106403e08b) h1bZ)
 (h1bU 0x2032b391ab0b8a13a291889aa1004c33aa1180c66c0530cea84603196814c33aa190845545130cea864211151144b3aa190846325112cea86421184914818910c180a844a0640a20e003e0ca) h1bZ)
 (h1bU 0xc1d951d46194d591888d484910c40229d5900c8551e088a5764012367b812299d50084d7ee028a756402136794222595d0c4819dc28896574132067509261d950c84165a889876543210622a0a61d950c4814da4898765431205b691261d950c4815b24292110580a30308540910e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x83982b2a29b29911a2108834d2c180a15ee0c581281488860a0928221320504940c403e02c) h1bZ)
 (h1bU 0xac08ae8ac4b08646e8462c6422130eca846213b94153c2b209905092c130aec86403400a44c2bb21180c8228330ace8460336890cc3ab21900d071c12ed0a82460ffc614b3c2a1180cbe18330eac84603364524bc2b210984171452d0ae846030d050cbac3210984c70c52cb0e84602f4430e01a05222224306089411419003e1aa) h1bZ))
 (h1bU 0x2406250613476675174554313122078a6542310490982a19d50840cdf241a76584213041a88a5d9610840d1c221798654302148e60a299d508c411a144876594302146428a2595d0c049210a1975864320147a1921d5a50804d1d861c1140621430620a10940d003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1d98150150d8989448d50c90442a1d950c806e72218976543210b88609e1a550c482c51427968543102b845061a55c90c06e18a49785643210b1a28a1965d0c482de8628759634201af81870150490314214308520910980c803e10b) h1bZ)
 (h1bU 0x3c3b3029812321ab2a0929a190884bb42a1900cc68894ceb08604331911453b29a100ca128914eca682052d0a0d4bab1a100cb224952eac6820507490c3cb29a010cb21850f2ca6802507460cbd2b1a010ca11452f4ac680252d050e01a0524214310508920c407003e14a) h1bZ)
 (h1bU 0xce0e686ecce4026a4848a62a42810ed2a86402ede20cc33aa11883b36052af0c82460ec1113b4c299200ba3148aed3082460e9c31608a0920a18290488540908c803e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x860a8cc4c4e64a24a28286130eca8642182702452b39a010e0825140644442860c0948248442610a80e003e04c) h1bZ)
 (h1bU 0x180c15591951d0d4c4904884c25e1950c40aa6481a875641320ab48921e9590048ea98a18a57643120ab01a3015088890c188288482610910d003e08b) h1bZ))))
 (h1bU 0x6054506371704367543536247252134210987654013211920a61d950048c46481896754103211910a259d50408c464419876a04321142c82615d9084c0503029857642103140c06a1d590c0844b288a8756401320e0a0aa1d590048c38281a96574302110a8a2a595d004c838a22a9657401230e2886295d900c844b1448a576410320e050a295d90408c381419a5674032110a4926959d040c8389229a567410230e248702508860940c80e003e267) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x50560536654743413232142108976542310b2b40625d95040cac80e08976534120b122a1e561908c429c0647958640123a64187044848850c1822814a0640a412203e0ab) h1bZ)
 (h1bU 0x3182b924328392a3b221288998904b3d2a11884474854ecb08620511910c33d2a1009c45340d34ea86420fdcc13d32c209813c02430d4ae64802f0852604a11242113105105106087003e0ca) h1bZ)
 (h1bU 0x657365380750543467746421123120a97584231061d301e299508c4170c8278a65423103e3206619d50c804f5c41679854321061ac826a15908c40f9301a6957423105be88a9a55d08c04f62216a75843210540486629d508c050b0c186a57432106161a161aa508c0549861c09422182884a0640a10a403e189) (h1bN (h1bN h1bZ
 (h1bU 0xcc60aac6ac8a264824468212f0ac6804379210d43b29a100de448384281488888c21422223024c06806803e04c) h1bZ)
 (h1bU 0x20a0a84e6ca2cece646a882642112aec86241402215432ba1900d0044934eca86025400c0cc33aa19084fc1c150eca864032d46244b3aa18903d318514eca68204f4c60d4b2b9a1083d314912cae862412d4514d3ab218093d314350ace86402f4c324c2bb1a010bd30c534aec860252d430e01a0922218302520920a812803e1aa) h1bZ))
 (h1bU 0x15c144190c91c599154dd04c88d441e61950c840dc484a86754201336e906a195d080c4dba22895764201336c5062559d080c4db1227869543210366312259d50804cd90c178659432013662922595d080c4d90a2c2142221421608a20c807003e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x670105416342643531234621509876543210b11406a195d0c482d5a218a67543102b5050702490891089812884a0610980e003e06b) h1bZ)
 (h1bU 0x38298b2981b2aa3a33211a10908343caa099042d84334eca846212898254bb2a189047b60350eca86420e7110bd342a18903d6282cf30a8624125860bc4b2a18904a3150cf2b084260e8050e02a11212282904906089806403e10a) h1bZ)
 (h1bU 0x15c58118dd590d50dc4d94d08488401e29950c841bff008a7564320165180a29d590c84194601a87654230165140aa1d9508c4194501987654320168ec0a61d950c841a3b01a8657432106fa8a2a195d08c4186222a865742301618886299d508c41be9448a6754321061850a299d50c80586141921122122844a0620980e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x2aa831a3b319a092a0911884c33aa0091e001c0d0eb26284179052432bc9a0815e40d1822824828830c148244444620a812103e06c) h1bZ)
 (h1bU 0x6505646053346124533214120a856941320a7249259e950840ea10c19675a40123a6c28680c908890a188284490888c107003e06b) h1bZ)))
 (h1bU 0xc6e40a82e906c0a4cec8aec6a82462412f0ca864205f300cbb42a19008ec8834ceb0860423b110d33ac219009753812ed0a860425d4d0543b2a11880c23092f0ac84260308c14bc32a19080c13032eb4c862404d0a15434aa18090cc2832ecb486420478924bb2d218108ce2430cf4a8624047861433d2a19008ce1830aed4864204d0523b42ca18810cc14344244422610a412207003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x33664543167512125425413009867543210b48892259d50c842d49248976543210b5048700c848850c181290490620a80e003e06b) h1bZ)
 (h1bU 0x3291aa02a2390a43b09a09319284c3b2a190847da0530cae864211f11244bb2a118843a28912eca86421124a14848910c180a824a0640940e003e08a) h1bZ)
 (h1bU 0x1805d4c11515cdd9888d1c9084c594255e280850da96208a6754031244b822259d500c8578e0289675403126a9422619d500c85add0498675432104a70a2255d904c8134c24986754123060508a25d95084c14da28897654312056c88a61d9508c41ae98892110580a844a0508980e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x283232a9b21a918989220900452bb21180df8a0520624430602a0928224320510940e003e02c) h1bZ)
 (h1bU 0x13a0b29b32a182312a029a1910884c3b2a109851614512cea4826145831680a8108580a44450610980c103e04a) h1bZ))
 (h1bU 0x73138660542655377642425124310987654230151580a61d9508c0544d04987654230151140a61d590c84141a2898765432104fe88a61d950c84123144987654321042850a61d950c8413492889756432104ea49225d590c4812992290312218301508940c80e003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x616556357437214432521341009875642310b93086a19d5084c2eca428a76541230baa48b0450490514180a84460640a40e003e06b) h1bZ)
 (h1bU 0xeccaa04e0c8ac86e6426488642212d0ea6842131a20d432ba19084c644334eca86241374c14d3b2a1900cdb30314eac8624130c91453ab21900c1a2432f4ca6824130c614bd329a100c1a1834cb0e86421308324c3ab219084a30c530eac86402fa430e02a1121218304520920a80a803e16a) h1bZ)
 (h1bU 0x13301a02a1abb32b39a9a08910a04bb2c21900be884330cea84260f9d81532bc2109839d4452acf086204f9910bb4d2a1180be5188ed50a82460f1051604a21222212904906049207003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x1851c19d4d4d8910c48944299e150c40b07861c0341244450844c4141244450604a40b003e02d) h1bZ)
 (h1bU 0x65570545063466312343421210a765840132ad6885e561908c42ac941a679541230ad230b014818910c1822884a06409106403e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRRLR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x46054053687173554632312210a875641203b0088661d950c482c40e08796542310ac431225d950804ead8c19875641023a5e2866195d048c2c28628956741032a6e1870150192112212304510940c113003e0eb) h1bZ)
 (h1bU 0xcca6e0a868ece8e2686a44224c0f0d2a864030ee20b3c52a1180c3a64134cea82460fe581532c3a189039d4452cb0e86204f0510b542ba0990419244d14ae64802fc852604a2120a14290490604a207003e0ea) (h1bN h1bZ
 (h1bU 0x642134556134322109a67540123c2e1870451090310a1230150491118184290488680a803e02f) h1bZ))
 (h1bU 0x5052754606544673783243123121098765432015a108629d95048c17cb028a765423105f0c065e159084c170222a87654320140a885e5a15048c17a942798654231042650669d950c481778e087965432015d4305e25590c841730a887a564320138a286619d4c904162064987654312054c18a259d508c40f3861c0942241450520920c213003e1c9) (h1bN (h1bN h1bZ
 (h1bU 0xd49849195018d5405150cc884340540842c05212243044c0608a803e00b) h1bZ)
 (h1bU 0x6c0e4aac842ca6e28424a88c620130eca862051de10d4bb2a1900cf560350cea8620519920c53b2a19084a624534eac862051ac90e02a0922228284460640a40e003e0aa) h1bZ))
 (h1bU 0x1bc0b02a02b3a21ba132b99312a099082cbd400a191aca8130eca86042672824c3b2a190099ca0512eca8462062e2244bb2a109818b88530eac84620681424c3ab210981a050530cae84620649124c32ba109819244514eca86420528a2453b2a189014a28514eca86204524a0c53ab2190095f24914eac8604257c9144bab218811a824380644430610940c80e003e1e8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x77305346672483135442512109867543201b2d086a1d590c842c6a2867a8542130b18309daa150840ebd0c1a867542310a621870151091111180a844a0520910b003e0ab) h1bZ)
 (h1bU 0x2030abb13b1aa28a1b91a9908a003b44aa1900c99e0134cea8604326302543b2a1900c1fa0530eca864210cd80c53b2a109849424552eca8602525490c818910c148242450610a80e003e0ca) h1bZ)
 (h1bU 0x57547853146552436764220311032089675423106d851225d95048c1b094289675412036bc5069a55d0c841b60a8a7956421306c228a9a55d0840daf0a1957864321061e1a29d5a108c418786496587421305ae18a5961d0c8056a061c0548242450610b011819003e149) (h1bN (h1bN h1bZ
 (h1bU 0x33282b229a32a09189219084bab41a0905fd450d2f0a820657c4614c3b2a0901de418380688484891089812904886209087003e06c) h1bZ)
 (h1bU 0x180c15951591d0d4c4904884c2a15d8c5082972247a68542013a5e50629d58d0482940a87869541320a58187015088890c188281490610910d003e08b) h1bZ)))
 (h1bU 0x301282a02a3390ab9b233bb18a19909053c32a1890159c032ceb08604254210d3b42a118814c4894cf0a864023ad20cb3ac219009573814cf0a80462560d053c2b210980f930550eac862402d4c0bc2d3210980fa2850eb4c860422d0a0cd32c219081362510ecb48604235890cb3d2a11880de1892cf4a86240474614b3d2a19008cd1834ceb2864205505252c34a18810b014341248448620a211107003e228) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x56434671615653321154223009876543210b4649244444860c0548242450608a80e003e02b) h1bZ)
 (h1bU 0x32bb02a3029ab91b21120998a1084c3ab20901c71a0350cae826411c9114c3b2a098146228312eac860251bc704b43aa190841d1914d2ae864211b0514ac3b211883930c930eac82604f0430e0890910a18304502940c812803e10a) h1bZ)
 (h1bU 0x181151e14cdd59218d119cc488448019e5610c841a4f009a675412035b780a29d95084c0f8601a87564312064f40661d590c0856e30489765432103d2c06a1d950c84186a44a87654213061c90aa1d950c08569a418a657431206904a22995d0c8058512192112212288460608a80e003e169) (h1bN (h1bN h1bZ
 (h1bU 0x32832b82312a091a2298990833cac1a1085f2843512ae680437d510c533aa18905f728580a824888a0c21482443024c05106803e06c) h1bZ)
 (h1bU 0x231aac2ba931832a231008a199084c3b2a118850e1490f2ca86241444514c33aa11885130c90ed2a8624145031640b0108581281460504940c803e08a) h1bZ))
 (h1bU 0x60540545677036485273632113241068795420134d1106a5d590c08533b026a9584213044e489aa1650c4090b121a8756430124cc3821aa5508c41320c486a5942310454292169d908c40e0064987654312039a189e25950804cd8061a0920a182814a08a0c814803e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1941141590c9988c8d04c84514261d950c842eae04a875642310b68892a1d590c806e32218967543210ba852280c908850a1812884a0610980e003e08b) h1bZ)
 (h1bU 0xa8ce0c4cea68c6aa4824668242010d4ea8462133f804d3b2a1908454c0350cea864211ce80cc33aa1180c5560530cea8264115980d43ab209904ce24512eac8460329c90c828890c144250448640a40e003e0ea) h1bZ)
 (h1bU 0x32a813a3b2b101abb198a12099084c33a9a0093d36030d2ea68402f3d42452b3a1810ba324514ace86024e9490b44ab9a1083bd148cf4b068042f08512c34ba1900bc90c90ad2e68042f3031602a0924214248460620a80c103e10a) (h1bN (h1bN h1bZ
 (h1bU 0x3b3ac20299b1298b221909084c3b2a189060a24330cea86421830704c3b2a19086071832f0ac84261818514c3b2a18095ed14330cea46821818325433a9a0815ed0c3806814848910c1822904848a0c415003e0ec) h1bZ)
 (h1bU 0x60605645561734534241221308796531240ac520aa159d008c6b02217895640132a64286a1a54d0842958687869543210a6c187045018890c188284484620910d003e0ab) h1bZ))))
 (h1bU 0xa4cc08a0a8c8e4a2ae70ce62686424134d0a8462039e504bc32a01098c890330eca806243661244bab209018e384352cae864203ad1454bab211880ec44934cea820643b4a154bb2a01890e81c10d4ea864202e0643b4c2a09180c418512eca86024294543cc2b201188a914512eca802462b450d4ac3218090ce0d152b0c806243583254ac3208190dd0c580a84450520904c213003e208) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x55602636547834435212134109867542031b0088625d95008c6ca9219876543201b323825e194c9042c50a48976541230a9a286259d4d0482b10688967532140abe18b0250890510618302510940c814403e0eb) h1bZ)
 (h1bU 0xac206a28c6ce4a70e6ca8284420f30ca86421161304b3c2a189038e4852ed0a86204f6120cb3ac209903d84452ecb082604e3910b4c3aa190845c284d12ae8460317050cab3c209904510c52cb0e8620514430e10a0320a24424608a20980d003e12a) h1bZ)
 (h1bU 0x56277063605452174637543112234098a654320163d181e1a550c48152c4276895341024051061d964d048152c2267859431024050869e5590c84190a81a765934210640892a19650c084f52217a96534210642605e9a550c841901448a695340213d450596a610c840e08649a5874312060218a1d6a50c084dd861c21422423024904c0680a803e1c9) (h1bN (h1bN h1bZ
 (h1bU 0x230333283b09a89911a21288343ca988215eb88581280c88860a0928221320520910c403e02c) h1bZ)
 (h1bU 0x20281b123ab3a412b9a90a090985343aa1900cff4510ed2a8640340cd0544b2a1098443305350ca86205378c0cc33aa118840d24530cea84602e5890cb43aa190846c1452d0ea86402e5c50c33caa11884fe0c92cf0a8640327830e01a0922218310508908a40d003e14a) h1bZ))
 (h1bU 0x18094151521995cd1cdc9850cc488425e1950c40907e0167985432103851119e6150804ce9441a97584312038488aa5d610840ce92216a7854231041c511a9d6108c40f792497a85421303de30a5e961084c1070a2a0524214310508920c087003e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x18d50150999108d0848c584d42a1d950c842e3e04a876543210b8d40a61d950c482e29288956743120b3848a48448842c0544242460610a80e003e08b) h1bZ)
 (h1bU 0x231ba99333aa2921b90aa0899004533aa0190c6bc1134aec8062529b01452bb20190c15a1112ace864211861444ab3a091846384512eca842612a544490882c0522230304540920e003e0ca) h1bZ)
 (h1bU 0x8202b1aa1a30bb932a319098904bb2c2188138a8434d0ea86240e35215433aa109838b2852f4ac82406e3050cc3ab218903830c530eac86204e1830e04a2120a243015108c0920d003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xc46caca8a68a02688240642188280c90888c41412483804a05207003e00c) h1bZ)
 (h1bU 0x118040d19a15dcd5448d0c94842a5d950c086a62418a75643201a8a486a5d590c842a00689a86541230a6a1870150890314182288460640a10a403e08b) h1bZ)))
 (h1bU 0x2a343a81a3b20293b8a922b089b111884c33aa1810993a02d4f2a80426645504bc32a18811525032caf084620641124b2c3a19009594434d0ea86024618b03cb42a190814e288f2d0a862403b8a144b3aa18090ed28312eac846203c09244bab2109811b24512eac862043bc90cc33aa118098c1c12cf0a862405a4614b3c2a18091651830f2ac864204e45443cab210980da1450f2ac8620436450cbb42a11881140c90ed2a842604203143b4aa18811070c380a42448860c212819003e2a8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x620540446357345354123116209876543210b5b8126195d08c42d2a249865743102afc88680c888a108981290490610980e003e06b) h1bZ)
 (h1bU 0x281381b2b0a2b1b392109a98a1043cb2a09904872c112eca84206fb0a0cd32ba190847a24534cae842070a890cb52ba19084071452d4ae8620509450d2b439a1083a50d14cb0e86402e1030e01a1110a18310510890c20d003e10a) h1bZ)
 (h1bU 0x436652605457364187152151433208567a024316d588261d950c841b4e01986754320150d092619d50c04942c21a87654302150c88aa1d950c40942a219a765431026ca606299d50c049b2941a0522228304520920980e003e109) (h1bN (h1bN h1bZ
 (h1bU 0xc608a4eecc4846a8282a246114cea846217e4924c33aa19085f8243806814848910c148244444620a80e003e04c) h1bZ)
 (h1bU 0x2823439932ab9a12a30a109899004d32b990a0506c0952ace4628141a824c3ab120984f791130cae24680ff2424c32b918a04d190312aec842613de2844ab3909a03fc88912ace6428134620c22602a0924230320508940e003e10a) h1bZ))
 (h1bU 0x18d58d41501588dd49d18904508c42a1d59084c150e0267985421033d7105a9d650804d50121a97654301253e3819ea550c804ff8c468a5943201452291a29650c084f30a28a9754321053c191e96190c408e0061a09222182814a08a0c814203e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x301647653573724252415143009a76543210ba980aa59d4d0482ea5049856734210ae10922595d0c482b84229876543210b8b08648448602a2122230304540940e003e0ab) h1bZ)
 (h1bU 0x381a88322c332b9b9422891909a04bc2b2109848250530cea84260fd5214b3c2a1081c284830f2ac86241384b034bc2a09813b828312eac8620529090c3cab218904e9144b0f2c6480303c3234ac3a09903e80c50b2ce8260503030e04a05206244306208a0c20d003e14a) h1bZ)
 (h1bU 0x20c6a6a20a8ac68ec8c6424482130eac8640303210cd33aa109840b6054f0ca84260eb5413d342a09183ba244af14c8240702030e04a1124221248460604a80a403e0aa) (h1bN (h1bN h1bZ
 (h1bU 0x18151598c50c9550c884425e1950c40b08861c0341241450850c4144244444604a40b003e02d) h1bZ)
 (h1bU 0x204118c151185cd9508c4c94842a5d94c50829e2248a96542103a8a605da6150c806ba8c1875a640132ae818700d10909121842824a0510910b003e08b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRRL : E19B.Tree :=
  h1bN h1bTRRRLL (h1bU 0x67301564736550267387426854412231098765420310f7406619d5048c03bc4298675402310e7105ea195008c436a60a7685432100a89229da150c0481d241a8657431200d28a2a195d0c8042fa21856a7130240f468225d9504c803c98479856432010f0606a195d0c48029128a8657413200a0492a195d004c81b12189765431020e23829e59504c802c8c4a6975421300c630a5a9d50408c2c0c1a7956413200622929e559048c0270a2a795640132060286a15d90c48022068a67584132007c192559e1084c019862a67584103206418702488860c094815003e327) h1bTRRRLR

set_option maxRecDepth 100000 in
private def h1bTRRRRL : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xddd814115991d9550484c88c426159d084c2a74218a56742310a7e492a619504c0abd0c197a5641203aba2870450292111180a84460620a806203e08b) h1bZ)
 (h1bU 0x2b02a022aa0b28a3990b2189910453b2a1081bb46030ed4a842070c120b4c3aa18903fb3050b4ec84620f6c512bc4b210983a80c4af12c84206f2830e02a1120628290448510980c803e0ca) (h1bN h1bZ
 (h1bU 0x1281b0a1b2ab2109908604a0320a28428620a2121221290490620b003e00e) h1bZ))
 (h1bU 0x1810c0d9d4119519cc51d544890c841e25950c8417048278965432013e7205e5a15084c16fc42986754320157d1065e99508c056f281a7658342105ba8a2a595d08c4135a2187a56430215b8581a9e54c9041621449a675432103de5066995d0c8055c92178a95412305b2189e562908c04e7861c09422183024a0640640a403e1a9) (h1bN (h1bN h1bZ
 (h1bU 0x651245425301645304162532107869512430bc218b20580842c0940a30282490620a803e02b) h1bZ)
 (h1bU 0xc6ea0a8ce82ae6c8a68246424a010af4c846213d3804533aa19083fdc0350eca8460334a81543b2a09903eea0330eca8642127180c4bb2a11884f224952cae8462125090c848910c148244444620a80e003e0ea) h1bZ))
 (h1bU 0x8ecc0a8a0e86904eeac4c6a24664221530ca864206923042b4b9a0901388850ad2e682044e220c32bca18901388450caf2862044e210bb2cc219081a470152eac682404e18154bab1a0811386034f2ca862404e14153cb2a1881138502f30ca864204dcc23cc32a1908136304f30ca864024d8c0cd2b39a1081a324934ace68240554914d2b39a0811552432b4ec8642068c624ad3b218901551852b4ec8620455460d32cc219081370c94cb30864204d831532cc219009360c3812884884a08a0a40b003e2c8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x25605436753471354624131209876543210b61806a1d950c806bf1419875643021afc486814848a10a1822824908c0c80e003e06b) h1bZ)
 (h1bU 0x2ac0ae06ec4ea2ce8648a4862214f0ca86421234b044b3aa098140728352cae8260516c90cc3ab21900c8d1c10d2ea8264116c61534aba09904071452cb0e84620f30324ab43a11883870c54caf084602e1c30d04903122183025089411419003e12a) h1bZ)
 (h1bU 0x76605406352574165271432151243098675431026e9106a1d950c085b9282986574312066a8a26195d0c481a0a228a7654301266a52229d950c8054614489756431026d24a229d5908c05ac124c0940a44430602940c80e003e109) (h1bN (h1bN h1bZ
 (h1bU 0xaac428a686a86c46482a20141244442860c0942250442640a40e003e00c) h1bZ)
 (h1bU 0x614013053636732361545422109875643201a4488625d590840e909218795641203a422870850890910611304510908c807003e06b) h1bZ)))
 (h1bU 0xc8ee0ca0a706ac84ead08e662442821134ac864024ea3043b4aa189012f8850ed2a8604244620cc33aa189011084530cea860422be10d3cb2a19081455094f2ca8640251140d4bb2a190814344952eca8642050910bd4b2a190094130334eac682404e0944d3b2a18901232430ed2a864205006243b52a1890113184f0d4a862042e060bc2cb211881030c90eb4c842603e4313c2d3218810b50c384282488604920a80b003e248) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x19c141509c915d0c94c4d044982a195d08c42d02248a76543201b3a50700c90891089812884a0610980e003e04b) h1bZ)
 (h1bU 0x28b02a01a32a10943b1923108a984c3b2a1900c5884950eca8640319920cd3ab21180c6824914eca8642119c91602a0324224284460620a80e003e08a) h1bZ)
 (h1bU 0x155195d89d944188ce0504d08c850261d9508c05a2e0198765413205fe88a5e19508c0546a219786542301662581ea195048c17a9427a6854230142650625d95048c1619228a7564230157a48661d950c4819f8e078965423015e4305e299508c41910a487a564320143e285a5e14d084162868689754231038e189a5e150c840e3061a1120a22430608a212819003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0x8c0a8ec0caaca8462264462112eac642817b4c143ab4a1009df20c3812844818850c180a90444540920c803e04c) h1bZ)
 (h1bU 0x298932aa018b192322a0318910a83cc32a189050e1452ed0a6842143832680a8108580a42450610980c103e04a) h1bZ))
 (h1bU 0x1916015118d891c0dd5d9484cc854419e2550804d2cc41a9856430214b0c09aa561084c119122a8756430124ae382269d508c411d8c489a7542013472305e696108c41178a496a57423103741926995d0c480e5862a0920a182884a0884c814803e129) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0xd9d4119511ce14c850548c84021e6950c482e87009a57641320b47806a5d5908c42d1d018976542130b46c0641448860a1128228320510910e003e08b) h1bZ)
 (h1bU 0x2b02082a11ba39aa111a0a9893044abb200994ca88350eac8264132d814c3b2a190847860350eac842613054154bb2a1810cb950314cae804632e090e08a0924211244460620a80e003e0ca) h1bZ)
 (h1bU 0x13ab0229ba2b23b2120a99909085432ba1180bc5443152ca84620ed8c1453ab211883c72452f4ca82604f1860d3c2b192083c20c94f0ac86402efc30e10a0321214304510908a80b003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xe06c0a8ca684a86422486a214f0ca86241814c0cbb42a18906062852ed0a864217f4a0cb3ac1a1086061492ceb0682417f450cab43a19086050c380684490889089822824a08a0980c803e0cc) h1bZ)
 (h1bU 0x185181500dd9958494d0c548482295a5048c2a89227865a42301a8448699e5508c42a90c196a5740321aba28700c908850a188282448610a407003e08b) h1bZ))))
 (h1bU 0xea40a6c8ca6e20ec8ceaa48826424612cb0e8204629a20cb2bc208190a684550eca846202998253c32a19080a651112b4c80624294a23d34aa09018a528312ad480642294923d32ca09180a52450b34c86024294643b54aa10818a51830b2d486042294543b52ca10980a514584284484484884c807003e188) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x40605564456673531241221307896531240b1520aa159d040cacb22178a6541032af6286699d4d0842ac068a967542310a50193025088830c188288484610910d003e0ab) h1bZ)
 (h1bU 0x382a1b8baa32c13b22289b191084bc2b2099038e84350eca82640e3920c4b3aa099045028352cae8246114090c34baa09184501834d2ae8264114050e10a05212243045048a0c807003e0ca) h1bZ)
 (h1bU 0x1885514595d14d8949d90c10cc084425961d0c84189e04965874321062580a5961d0c80589601596a74321061e50965a9d0c805879418697a4321061e28a1a5e90c805878a1a41222283085808c0c806403e0e9) (h1bN (h1bN h1bZ
 (h1bU 0x32b832322a2aa18909191883cc2b1a100dea302f2d0a862417a460bcac3120985e70c5812844828a108581290490510980a803e06c) h1bZ)
 (h1bU 0x3282a0229b9b10a3b11218891b284c2bb21180d0548930cea86241231214c3b2a190850130930cae684213e494502921122123015108c0a80e003e08a) h1bZ))
 (h1bU 0x1d8c19498954d81e111445090c4c81e25590c480f1c8178659342103bf0925d960d0048eb4219a765432103c6c069a1650c840efa24a6758430123ac885a9e54d0480ef9426a985341023ac5061ea550c480ef8c279a85431023ac305661e90c840e0864865a743120382189ea5950c480dd861c0542228290490610980a803e1a9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x676340760563551423151232409576834120b7b08a9d618d040adea41a876524310b7c612a16590c482dd1427586943102b7428704501921111882824484a06407003e0ab) h1bZ)
 (h1bU 0x31ba8341ab102a399310a0a9a1084d3c2a19084a8940f0ad48460311a10b3d2c21900ca86812b14c84621119213544ba1900c00282b14f28642100051604a0514140a303204a06406403e0ca) h1bZ)
 (h1bU 0x990519d4c80dc59191d5014c48c84269d950c085c132076985342106acc419e2550c841ab30876985432106a6c11da6150c841b230289675432106e6892259d4c9041bd22298765342106e649261d948d041bd122c8160210a812823085407003e129) (h1bN (h1bN h1bZ
 (h1bU 0x32b21b099aa0a291920a90054abb219085f925140641448860c0944250448640a20e003e02c) h1bZ)
 (h1bU 0x11cd814195499d8948c4490d0421e5950c806a4c81a875643210a788a29e1590408e9b0a17968543201a90187015088890c180a844a0640910c803e08b) h1bZ)))
 (h1bU 0x2823b243921bb2b288a2a933918899004c3b2a180918cc0930eca86204633014c3b2a180918ba0930eca8620462e814c33aa190814748930cea8624051d214c3ab2190818445130eac86420561124c3ab2189015844512eca864204f0c444bb2a19080e630912eca86240398c144ab3a190817425112ace864204689244ab3a189011a24520624430602a40a80e003e1e8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x6355054676262324123141350a867543102b57812a19d50c40abf5029857643120b4448a48441850c0544242460610a80e003e06b) h1bZ)
 (h1bU 0xb01b3aa313aaa3392292190898044ab3a1900c8560952eca864211a14254bb2a1900c4050334ace8642120491602a0324212248460620a80e003e08a) h1bZ)
 (h1bU 0x4062857306553277462741213413509a7563124069782269d94c85017f6049a5763214067944225d588c50193c8889756213403f52126195cc85014dc81895763214060f142255d884d010f444985673214059b10661d9490c41b0228844c0548242304520920e003e149) (h1bN (h1bN h1bZ
 (h1bU 0xc284080ceca8a486c266a420f12ac860437ca10d4c329a010df248380a82490890c21422303025405406203e04c) h1bZ)
 (h1bU 0xc6a2a4e88ce06ac2ea048266284112cea26841439883c34a8921851161130eca8642145c58640b0108540a222824906106803e06a) h1bZ))
 (h1bU 0x64051623704767453816552134321098765432105238065e159084c148222978564320151e8865e19504c81449607a8654230142450625d9504c81351228a765423014a848661d950c481448e078a65432014243061e5950c481350a287a65432014a8285a25d4d0840ef86869875324103be191a61d50c840da861a1121221430608a212819003e1c9) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x140d815899d0c9d14904d0c84429e1590c482ed1609867542310bac512619d50c482ca941a865742130b9648661d9504c82ed0e09687541230b963065e158d0482eb0a8a685741320b2a28699e14c8502e70629567842310a8618700d02909122183085049411219003e14b) h1bZ)
 (h1bU 0xae04cca8ec6ca68e264288a624130eca86421386144c3b2a18904e560950eca8462138d224d3ab211883f124934eac8246108490e01a0521228282460640a40e003e0aa) h1bZ)
 (h1bU 0x3b03ab39982333a21a98a9209108533c2a0901bc548312cea84620fd8a14c3ab1a1083e52510d2ea84620fe461434baa1180bf81834d2ae82604fdc50e10a0321224304510888c807003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x306506461562324421130c1120628422602a41121882884c06106803e00d) h1bZ)
 (h1bU 0x605454636546563321143225009876543210ade4a248448848c0544242460608a80e003e02b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRRRR : E19B.Tree :=
 (h1bN (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1815154d995150d8c8504c88402a19d500c4ac75029857643210aca48a48441850c0541244460610a80e003e04b) h1bZ)
 (h1bU 0x86ec2a0ca8a4e8a4e4a426862c152eca8624110702543b2a1908440a0530cae842610ea114c32ba190843384330cea86240ff4a14888a0c0541248460640920e003e0aa) h1bZ)
 (h1bU 0xd458dc150085551d9d8c991084c42a1d5908c053f60167895423014a1106a61590c805253016a759432013ea486a1d5908c05828e076a954312047830a269950c8051b8c176a584213046028a5e95908c04fb0a1987a541320608189a56a108c04dd061a05212182884a0890c814803e169) (h1bN (h1bN h1bZ
 (h1bU 0xac0e04ce6a8c68448a6a22140a44450842c1140a42460640a40a403e00c) h1bZ)
 (h1bU 0x2b1381b02a3930a39b09a0a1192844bab219084f9c0530eca684213e6814c3ab1a1084f844930eac68420fc11144bb2a19084f828912eca86420fc0a14848a10a180a90490620980e003e0ca) h1bZ))
 (h1bU 0x1329a9309bb392401ab2a21a80ba19084533a90a181af6410f2ca482605858843cb2a10981616110f2ca8624069d8243cb2a189017860512cea4862063d1844b3aa118818f45130eca864206b1114c3b29218818926130eca84620624944c3b2a190819f24530eca648206b8584c3b291a081ae151902c04215025046106403e1a8) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x1dd14c9d8185a10950cc550842a1d590c842b9a288976542310b683819e255048c2b50c276a8542103aea306a1d59040caa40a17958640213ab2187014888890c180a844a0640a412203e0cb) h1bZ)
 (h1bU 0x1b24102382b32baa22a8909a11882c3b4a1180be68434f0d286420f99113d2cb219083e62850b52c84602f9860e1090511180a483204a05207003e08a) h1bZ)
 (h1bU 0x145a09cd4191d89c4d0590508cc942a595cc8105b7e04568a7134026f5502a595cc850199508a9657320416694126195c8c501a8488986572134069f2122595c48d01afc8198567321406391426159c8c5013dc4898567213404f51122559c48d0188c4198675342106ec522259d50c841b0144844c0548242450608980e003e1a9) (h1bN (h1bN h1bZ
 (h1bU 0xca0a0c62eca862844c8a642180681490890c41412443024a05207003e00c) h1bZ)
 (h1bU 0x6656072374546541533124210a785643120a6a60701508909141822904504c06106103e02b) h1bZ)))
 (h1bU 0x3b2a02a1b2142b99ac21bb22891908804ac33a118816fe0134cae286405bb00d4bab20109946a1150cae8624039280cc3ab2101895860930cae84602469814c3ab209900f760330cea826405a9224c2bb2081196748312eca8624049cc44c3ab2091812c30530eca82460428c0c4b2ba099015624930ace824603f89144b2ba01188f5243212214305208a0a80e003e1e8) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x144181191d515cd9188d448c84225d59048c290c219876540132b4e28708504911109842844826409107003e04b) h1bZ)
 (h1bU 0x3301182a3392b0aa329a12089184c33aa099047788914aec862411e181543ab2091846750534ace862411bc90e01a1124211248460610a80e003e08a) h1bZ)
 (h1bU 0x191d415181511c8d1c9cd8c488c4542159e80850dabe20985764320165d0a2619d50c84141422a87564231065c892a1d9508c05412218a765432016a2622699d508c41a8944a0321228302520920980e003e0e9) (h1bN (h1bN h1bZ
 (h1bU 0x3282102b2b2a128a18a1990834bc2a00995f018581288488883089812904906109087003e02c) h1bZ)
 (h1bU 0x32aa2a311aa92321b901a090980854c32a1180cf114934eca80463264514d42b21081caa142f2d0a864213c4343d2c3209184aa0c514cea8402726430e20a0324222302510940e013003e0ca) h1bZ))
 (h1bU 0x1814815099d009995c51d504cc854c2a1d590c84138e0169875432104ef109a61d50c80503441a9856423104ecc05aa15d08c0508121a9765420314ea381daa550c841318c289a65432014123061e95908c04f40a16a9754231038219259e2908c40d8061a09222182844a0888c814803e169) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x627406044638523345112532107896540123afb0869e1950c482c52287a96540231b54485a29d504c82b506469a7542130b1818b0850490512181284482620a80b003e0ab) h1bZ)
 (h1bU 0x32ba82a302a2939b19118a18a10844bab21900cdaa034f0ac64821365124d3b2a09184bb28534eca82605278a0c4bab209814d61c10d2ea684212c8644bd32a09183f61854d2ae842612c45152b3c219083c40c52b0ec826052bc30e0292111214308502940c213003e14a) h1bZ)
 (h1bU 0x303139b8829232bab229918a10844b3aa18813d2602b2f0c82460e7c912cc3b20901b91242b14ce82640f6c5142b4ba18903870c50ad2e86204e9830e02a1120618250448640a20c803e0ca) (h1bN (h1bN h1bZ
 (h1bU 0x3382a9bb31293a1892a21884533aa1180e0d24940644444860c0942250450640a40e003e02c) h1bZ)
 (h1bU 0x753057065246654124534231109678543210ac88a1e25950048e981818965741032aaa4861a5d50c806ad8c19768543120ac018700d0491114211310504910a40b003e0ab) h1bZ))))
 (h1bU 0x40b0cae2e90ca086aca2ece68266424130ace84260422814c2b3a1890107a032ecb0842604161143ab4a18108d28434cb0e8642041920d32bca19081054494caf28640235110c32bd2010990438112eac8642040cc23cc32a19008b5302f0b4c84260408a13c2cb218090a92834af2c864204046442cd3219080d01834aed2846204005252bb4a19080ff14382248444620a089407003e208) (h1bN (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x324605507474856541612332108975641230abd085e69590c8429e8a88a75641023a4a28708504905121842844826409107003e06b) h1bZ)
 (h1bU 0x1029aa3b238baa13b23298991084bc32a118838a88350eac84620e2910cd33aa109844828312eac8624117890d3cb2a189045e1830d4ae8426112050e02a2122212308520910c107003e0ca) h1bZ)
 (h1bU 0x361705660543746527235254124310987654312066b81261d950c84197424987654310265f086a19d50c80599a44a86754312066290a29d950c841961848a5764302163e4a2699d50c80537124a05242243015108c0a80e003e109) (h1bN (h1bN h1bZ
 (h1bU 0xcaae0ca0c8a8486228664421512ca862057c520c52bb192085ec0c980a844848a0c11482282844c0640a103e04c) h1bZ)
 (h1bU 0x1323b01aab38aa38989a2909a10543ab2118849f44930eca8642142910c4bb2a190846629112cea8462138ca244bab219084ea25112eac8462119c9250190910a18302510940c80e003e0ca) h1bZ))
 (h1bU 0x46753386675364275524212411300897564132044b80a61d5908c4111504986574213043308a6195d0c8410a42198765431203f492261d950c480f8242897654321043c52225d950c8410d94491114180a90448608980e003e109) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x50647346568874425313121209786541203b96a065e1950c086e39609867531420b8851261d95084c2de1219685734210b942a21e595048c2bc8a19578642130b7e18b0150890910618310490890c10d003e0eb) h1bZ)
 (h1bU 0x32832bbab102b2a3a19a090a19083c34aa1900cbe8832ed0a842612ed214c3b2a19084ba45130cae842611191143b52a18094b6340f14ca846032d0c2453ab209184ad2450b4ce824072bc50e04a1120a183015205406406403e10a) h1bZ)
 (h1bU 0x1820312a32aa3939b2a109890984b3ac21180b988434f2ac82640e6cc15433aa18813962832f4ac86420e68514abc3219083920d130eac86204e4030e04a21222213085028c0920d003e0ca) (h1bN (h1bN h1bZ
 (h1bU 0xeb08e0aacc82a64486264210ed2a4860381220d33ac92188604444d512a84621810a13c52ca1180e0414384282482850c05422483104c06806403e08c) h1bZ)
 (h1bU 0x40c155919451cd4d0904884c25e1950c40aa6c8178a6541023aa4286295d90c842a88688a57642310a72193025088850c188288482610910d003e08b) h1bZ)))
 (h1bU 0xa4ca6ec6ecac0a4508ec90428648220f30ca82064446214bc32a0091911882f30ac82064446114bc2b2009191184350eca8624044524544b2a101891148550eac8624044514544ab2101891144514eca82604444a2454b2a010991128314eac8260444492454ab20109911242f34ca86420444644bd32a1180911188f34ac86420444544bd2b2118091114981284490620a04c107003e208) (h1bN (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x158d45d5819214c50c9094c842a5d94c5082b9a248967541320b5c381da6150c806bd0c18a95634120ab02a2a1d59004ca9b0a18a57640132aa618700c848910c1842824a0640a212203e0cb) h1bZ)
 (h1bU 0x30ba02a20339b8b3129a9210a9884c3b2a109840728530eca86421224705343aa109840b1854d0ea8420714c60d34aba09183b11454d2ae82406e3050d2bc3219083900c54caf08240702030e0290912218301510940c812403e10a) h1bZ)
 (h1bU 0x21985815141d088d85d14d4c5c8d04261d590c84149424a85764312052488a159e8490c1b59c08976542013630606a59d50840d8c14198765432106d238299e1508c41108c4968754213044230a5a1d50c409200c1a7856423104682925e1590c481160a2a8756431025602869d6190c84116064975864213046818a615d90c04958061c0340a44450608a412413003e1e9) (h1bN (h1bN h1bZ
 (h1bU 0x1202b1b1ab21aa090a9a0904c3b2a19085fcc0541240c48860c0542250450640a10e003e02c) h1bZ)
 (h1bU 0x33aa211b29b9392b218aa00190884d2bb2190851928934aec86241434a14d2bb2188150d2832b4ce68421464524ad339a09050d1452b4ce6820543450e04a11242303804a08a0980c803e0ca) h1bZ))
 (h1bU 0x572603762546354275637341142100859674312056fc0229d950c480fd601a96574210356d40aa1d59084c115d019875643021554c1261d590c84127b01a876543210568912a1d950c08558a418a6574213056648a2995d0c8415792192112212282460620a80e003e149) (h1bN (h1bN (h1bN h1bZ
 (h1bU 0x154100a1958d9d0850cd08544229d9508c06f01249867543210bbc3829a254d0842c60c27698543201b18306629590c482940a287a5634102a562865d6990c48295862785a634102a5018680c848910c1812904888a0c415003e10b) h1bZ)
 (h1bU 0x232a2b9b3090b19228a9191a0804c33aa11884eda1150cae846213b11244bab211884d630912eac84207084c0cc33aa19084ea29112aec842072e4a0e0192111211302510940980e003e0ca) h1bZ)
 (h1bU 0x3030ab2a0231aa1aba1a911890844bb2a09903eb60512eca8460302d80d43b2a0918385444f12ac8426106051608a09242212844a06209806103e08a) (h1bN (h1bN h1bZ
 (h1bU 0x654646545413221332100c0340a44444860a0928228320504920e003e00d) h1bZ)
 (h1bU 0x65060542732646323413411250a875642310aec892259d50c842b91488a67543120ace50700c908850a1812884a0610980e003e06b) h1bZ)))))

set_option maxRecDepth 100000 in
private def h1bTRRRR : E19B.Tree :=
  h1bN h1bTRRRRL (h1bU 0x541865476106274706438355272332110968573421011d8125a15cd048047602968573410211d8069e5610c84047d407a58643210099411e96190c480265027a58643102099405a1e550c840264446879543120099109a1e550c40826441697854321011ea82569a10c8402628495a6843120098a0a569a10c40826281a7859432100988929e1650c48026222a78594310209888565a9d0c84026144596a74312009850965a9d0c408261417a8594321011c491ea1650c480471227a8594310211c485a2a550c840470c468a954312011c309a2a550c408470c18697a432100982921a5e90c480260a28697a4310209828644430610940c806803e3a7) h1bTRRRRR

set_option maxRecDepth 100000 in
private def h1bTRRR : E19B.Tree :=
  h1bN h1bTRRRL (h1bU 0x115d85946100e115815c909dd188cc84425961d084c020602965874321007f806a5e1508c4020ca067a854123007d2099ea1504c8019481865794231007d092195e50c840194216795843210082d0269d61084c01f3029a75843120064c0695a5d0c8401f248a5697423100649056629904c801f144598a641230064505ea16508c40201247a8594312007e485a2a550c840200c868a954132007e305e25a90c4801f0a87896a42130064286844505088c0c806203e287) h1bTRRRR

set_option maxRecDepth 100000 in
private def h1bTRR : E19B.Tree :=
  h1bN h1bTRRL (h1bU 0x2c02130341a012b23a1bb2bb29a43918890834d2c21908023c80d350a8642008f104bc32a1908019c052f0ca8640206700cbc32a118801f8892f0ca84620046214bc32a11808118832f0ac8462007e124bc2b211880118452f0ac8460204610d43b2a190801f49150eca8642004521543b2a190081148350eac8642007d14543ab2190801144550eac8640204510cb3ac219080233812cf0a8642008cd03cd32a1908019304f34ca86402064c0c54b2a190801f291152ca86420044a1454b2a1900811283152ac8642007c94454ab21908011245152ac8640204490bcd32a118801f188f34ca84620044613cd32a1180811182f34ac8462007c523cd2b21188011144f34ac8460204450d10910c114807003e406) h1bTRRR

set_option maxRecDepth 100000 in
private def h1bTR : E19B.Tree :=
  h1bN h1bTRL (h1bU 0x6275189401754384387657652451662433210076a9543210019c02561a810c8405e208a7651043201182229d94500c8046048a7651430201180a29d9450c8004601598a604321017502a1d58410c804508a875614032011412a1d5850c0804502a875614320011406255d90c840054488957642310015112255d9084c00544289576421030151066159d0c8400542898567423100150926159d084c0054229856742103015085e6a1810c8405b809857610432010c22615d8500c8043049857614302010c0a615d850c8004301a975643210014a22a5d5908c4005284a975642130014a0aa5d590840c05281a8657432100148a2a195d08c4005224a86574213001488aa195d0840c052219a7654321001462269d9508c40051849a7654213001460a69d950840c051818a67543210014522299d508c40051448a6754213001450a299d50840c05141920940980e003e505) h1bTRR

set_option maxRecDepth 100000 in
private def h1bT : E19B.Tree :=
  h1bN h1bTL (h1bU 0xc09052e2208a70e8e6ca30410ecb306ceca46420d34b08642000b2034d42a1908002c412f0ca86420007044bc32a1188001c092f0ca84260007014bc32a1081801c032d4b08642000aa04b542a1908002a40f30ca86420006843cc32a1188001a08f30ca84260006813cc32a1081801a02cb12e864200062432c4ba1188001888cb12e842600062132c4ba1081801882cb0f2864200061432c3ca1188001848cb0f2842600061132c3ca1081801842d2eb0864200096034bc2a19080025412f4ca86420005444bd32a11880015092f4ca84260005414bd32a108180150350b2e8642000524542cba118800148950b2e8426000521542cba108180148350af28642000514542bca118800144950af28426000511542bca10818014432ceb086420008e04b3c2a1908002340f34ca86420004c43cd32a1188001308f34ca84260004c13cd32a108180130314b2e86420004a4452cba118800128914b2e84260004a1452cba108180128314af28642000494452bca118800124914af28426000491452bca1081801242cb52e864200046432d4ba1188001188cb52e842600046132d4ba1081801182cb4f2864200045432d3ca1188001148cb4f2842600045132d3ca10818011432418807003e704) h1bTR

set_option maxRecDepth 100000 in
private def h1bpre : List E19Cert.Row :=
  [⟨[31],[],[(97,1,11649936536080),(98,1,11649936536065),(100,1,11649936535585),(104,1,11649936524065),(112,1,11649936278305),(161,1,11649684877840),(162,1,11649684877825),(164,1,11649684877345),(168,1,11649684865825),(176,1,11649684620065),(193,1,11649653420560),(194,1,11649653420545),(196,1,11649653420065),(200,1,11649653408545),(208,1,11649653162785),(289,1,11641631814160),(290,1,11641631814145),(292,1,11641631813665),(296,1,11641631802145),(304,1,11641631556385),(321,1,11641600356880),(322,1,11641600356865),(324,1,11641600356385),(328,1,11641600344865),(336,1,11641600099105),(385,1,11640845382160),(386,1,11640845382145),(388,1,11640845381665),(392,1,11640845370145),(400,1,11640845124385),(545,1,11448358285840),(546,1,11448358285825),(548,1,11448358285345),(552,1,11448358273825),(560,1,11448358028065),(577,1,11448326828560),(578,1,11448326828545),(580,1,11448326828065),(584,1,11448326816545),(592,1,11448326570785),(641,1,11447571853840),(642,1,11447571853825),(644,1,11447571853345),(648,1,11447571841825),(656,1,11447571596065),(769,1,11431465726480),(770,1,11431465726465),(772,1,11431465725985),(776,1,11431465714465),(784,1,11431465468705),(1057,1,7325189681680),(1058,1,7325189681665),(1060,1,7325189681185),(1064,1,7325189669665),(1072,1,7325189423905),(1089,1,7325158224400),(1090,1,7325158224385),(1092,1,7325158223905),(1096,1,7325158212385),(1104,1,7325157966625),(1153,1,7324403249680),(1154,1,7324403249665),(1156,1,7324403249185),(1160,1,7324403237665),(1168,1,7324402991905),(1281,1,7308297122320),(1282,1,7308297122305),(1284,1,7308297121825),(1288,1,7308297110305),(1296,1,7308296864545),(1537,1,6986174575120),(1538,1,6986174575105),(1540,1,6986174574625),(1544,1,6986174563105),(1552,1,6986174317345)]⟩,
   ⟨[31,97],[],[(385,2,11649936536080),(641,2,11585512026640),(769,2,11577458962960),(1153,2,9523927724560),(1281,2,9515874660880),(1537,2,9322601132560)]⟩,
   ⟨[31,97,385],[],[(1537,0,10490295296260)]⟩]

set_option maxRecDepth 100000 in
private def h1bstart : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h1bT : h1bT.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
  have hh1bTLLLLL : h1bTLLLLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLLLR : h1bTLLLLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLLL : h1bTLLLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLLLL
    exact E19B.Tree.all_node_of hh1bTLLLLL (by decide +kernel) hh1bTLLLLR
  have hh1bTLLLRL : h1bTLLLRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLLRR : h1bTLLLRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLLR : h1bTLLLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLLLR
    exact E19B.Tree.all_node_of hh1bTLLLRL (by decide +kernel) hh1bTLLLRR
  have hh1bTLLL : h1bTLLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLLL
    exact E19B.Tree.all_node_of hh1bTLLLL (by decide +kernel) hh1bTLLLR
  have hh1bTLLRLL : h1bTLLRLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLRLR : h1bTLLRLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLRL : h1bTLLRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLLRL
    exact E19B.Tree.all_node_of hh1bTLLRLL (by decide +kernel) hh1bTLLRLR
  have hh1bTLLRRL : h1bTLLRRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLRRR : h1bTLLRRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLLRR : h1bTLLRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLLRR
    exact E19B.Tree.all_node_of hh1bTLLRRL (by decide +kernel) hh1bTLLRRR
  have hh1bTLLR : h1bTLLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLLR
    exact E19B.Tree.all_node_of hh1bTLLRL (by decide +kernel) hh1bTLLRR
  have hh1bTLL : h1bTLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLL
    exact E19B.Tree.all_node_of hh1bTLLL (by decide +kernel) hh1bTLLR
  have hh1bTLRLLL : h1bTLRLLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRLLR : h1bTLRLLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRLL : h1bTLRLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLRLL
    exact E19B.Tree.all_node_of hh1bTLRLLL (by decide +kernel) hh1bTLRLLR
  have hh1bTLRLRL : h1bTLRLRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRLRR : h1bTLRLRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRLR : h1bTLRLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLRLR
    exact E19B.Tree.all_node_of hh1bTLRLRL (by decide +kernel) hh1bTLRLRR
  have hh1bTLRL : h1bTLRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLRL
    exact E19B.Tree.all_node_of hh1bTLRLL (by decide +kernel) hh1bTLRLR
  have hh1bTLRRLL : h1bTLRRLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRRLR : h1bTLRRLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRRL : h1bTLRRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLRRL
    exact E19B.Tree.all_node_of hh1bTLRRLL (by decide +kernel) hh1bTLRRLR
  have hh1bTLRRRL : h1bTLRRRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRRRR : h1bTLRRRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTLRRR : h1bTLRRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLRRR
    exact E19B.Tree.all_node_of hh1bTLRRRL (by decide +kernel) hh1bTLRRRR
  have hh1bTLRR : h1bTLRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLRR
    exact E19B.Tree.all_node_of hh1bTLRRL (by decide +kernel) hh1bTLRRR
  have hh1bTLR : h1bTLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTLR
    exact E19B.Tree.all_node_of hh1bTLRL (by decide +kernel) hh1bTLRR
  have hh1bTL : h1bTL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTL
    exact E19B.Tree.all_node_of hh1bTLL (by decide +kernel) hh1bTLR
  have hh1bTRLLLL : h1bTRLLLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLLLR : h1bTRLLLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLLL : h1bTRLLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRLLL
    exact E19B.Tree.all_node_of hh1bTRLLLL (by decide +kernel) hh1bTRLLLR
  have hh1bTRLLRL : h1bTRLLRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLLRR : h1bTRLLRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLLR : h1bTRLLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRLLR
    exact E19B.Tree.all_node_of hh1bTRLLRL (by decide +kernel) hh1bTRLLRR
  have hh1bTRLL : h1bTRLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRLL
    exact E19B.Tree.all_node_of hh1bTRLLL (by decide +kernel) hh1bTRLLR
  have hh1bTRLRLL : h1bTRLRLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLRLR : h1bTRLRLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLRL : h1bTRLRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRLRL
    exact E19B.Tree.all_node_of hh1bTRLRLL (by decide +kernel) hh1bTRLRLR
  have hh1bTRLRRL : h1bTRLRRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLRRR : h1bTRLRRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRLRR : h1bTRLRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRLRR
    exact E19B.Tree.all_node_of hh1bTRLRRL (by decide +kernel) hh1bTRLRRR
  have hh1bTRLR : h1bTRLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRLR
    exact E19B.Tree.all_node_of hh1bTRLRL (by decide +kernel) hh1bTRLRR
  have hh1bTRL : h1bTRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRL
    exact E19B.Tree.all_node_of hh1bTRLL (by decide +kernel) hh1bTRLR
  have hh1bTRRLLL : h1bTRRLLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRLLR : h1bTRRLLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRLL : h1bTRRLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRRLL
    exact E19B.Tree.all_node_of hh1bTRRLLL (by decide +kernel) hh1bTRRLLR
  have hh1bTRRLRL : h1bTRRLRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRLRR : h1bTRRLRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRLR : h1bTRRLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRRLR
    exact E19B.Tree.all_node_of hh1bTRRLRL (by decide +kernel) hh1bTRRLRR
  have hh1bTRRL : h1bTRRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRRL
    exact E19B.Tree.all_node_of hh1bTRRLL (by decide +kernel) hh1bTRRLR
  have hh1bTRRRLL : h1bTRRRLL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRRLR : h1bTRRRLR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRRL : h1bTRRRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRRRL
    exact E19B.Tree.all_node_of hh1bTRRRLL (by decide +kernel) hh1bTRRRLR
  have hh1bTRRRRL : h1bTRRRRL.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRRRR : h1bTRRRRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by decide +kernel
  have hh1bTRRRR : h1bTRRRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRRRR
    exact E19B.Tree.all_node_of hh1bTRRRRL (by decide +kernel) hh1bTRRRRR
  have hh1bTRRR : h1bTRRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRRR
    exact E19B.Tree.all_node_of hh1bTRRRL (by decide +kernel) hh1bTRRRR
  have hh1bTRR : h1bTRR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTRR
    exact E19B.Tree.all_node_of hh1bTRRL (by decide +kernel) hh1bTRRR
  have hh1bTR : h1bTR.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bTR
    exact E19B.Tree.all_node_of hh1bTRL (by decide +kernel) hh1bTRR
  have hh1bT : h1bT.all (E19C.rowD 11 5 3 4096 4096 h1bT) = true := by
    unfold h1bT
    exact E19B.Tree.all_node_of hh1bTL (by decide +kernel) hh1bTR
  exact hh1bT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h1bpre : h1bpre.all (E19C.preQ 11 3 3 [0,1,1] h1bpre h1bT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h1bstart : E19C.startP 11 5 h1bpre h1bstart = true := by
  decide +kernel


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro L b hb hcard hle hsize hlin _hcov hcase
  classical
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have onlyb : ∀ A ∈ L.filter (fun A => 3 ≤ A.card), A.card = 5 → A = b := by
    intro A hA hc
    by_contra h
    have := hle A (Finset.mem_filter.mp hA).1 h
    omega
  rcases hcase with hs | ⟨x, hx, hx3⟩
  · have hD : E19C.Dset 5 1 4096 (L.filter fun A => 3 ≤ A.card) := by
      refine ⟨fun y ⟨A, hA, hc, hy⟩ => ?_, fun A _ _ => E19C.card_le_big (by norm_num) _⟩
      have hAb := onlyb A hA hc
      subst hAb
      refine le_trans (Finset.card_le_card ?_) (hs y hy)
      intro a ha
      obtain ⟨haF, hc3, hya⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haF).1, hya, hc3⟩
    exact E19C.solveD (by norm_num) (by norm_num) chk_h1astart chk_h1aT L hsize hlin b hb hcard
      (by norm_num) rest hD
  · obtain ⟨l1, h1, l2, h2, l3, h3, ne12, ne13, ne23⟩ := Finset.two_lt_card.mp
      (by omega : 2 < (L.filter fun a => x ∈ a ∧ a.card = 3).card)
    obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
    obtain ⟨hl3, xl3, cl3⟩ := Finset.mem_filter.mp h3
    have bl1 : b ≠ l1 := fun h => by subst h; omega
    have bl2 : b ≠ l2 := fun h => by subst h; omega
    have bl3 : b ≠ l3 := fun h => by subst h; omega
    have i1 : l1 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl1, hx⟩))
      (by rw [Finset.card_singleton]; exact hlin l1 hl1 b hb bl1.symm)).symm
    have i2 : l2 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl2, hx⟩))
      (by rw [Finset.card_singleton]; exact hlin l2 hl2 b hb bl2.symm)).symm
    have i3 : l3 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl3, hx⟩))
      (by rw [Finset.card_singleton]; exact hlin l3 hl3 b hb bl3.symm)).symm
    have hD : E19C.Dset 5 4096 4096 (L.filter fun A => 3 ≤ A.card) :=
      ⟨fun _ _ => E19C.card_le_big (by norm_num) _, fun A _ _ => E19C.card_le_big (by norm_num) _⟩
    refine E19C.solveW (by norm_num) (by norm_num) chk_h1bpre chk_h1bstart chk_h1bT L hsize hlin b
      hb hcard (by norm_num) rest hD [l1, l2, l3] rfl (by norm_num) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
      rcases hB with rfl | rfl | rfl <;> assumption
    · simp [List.nodup_cons, bl1, bl2, bl3, ne12, ne13, ne23]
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
        show l3 ∩ b = l1 ∩ b
        rw [i1, i3]
