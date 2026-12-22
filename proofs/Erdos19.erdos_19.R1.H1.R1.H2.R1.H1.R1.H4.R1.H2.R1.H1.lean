import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1: a complete linear space on 11 points, a 5-point line `b`, all lines of at most 5 points, another line of at least 4 points, and either a second 5-point line, or every point of `b` on at most one 3-point line, or one on at least three, has a proper colouring of its
intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. `E19C`: class-restricted catalogs. A
class is cut out by a part closed under subfamilies, checked on every candidate (`E19C.okD`), and a
part closed under adding lines, reached by witness lines added first in a fixed role order
(`E19C.pre_chain`). Here: three catalogs: a second 5-point line (the `E19B` catalog of the parent steps), and, with all other lines of at most 4 points, at most one 3-point line through each point of `b` (one witness: a 4-point line) or three 3-point lines through one point of `b` (four witness lines). Each catalog row is checked by the kernel (`decide +kernel`); the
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

private abbrev n11cN := E19B.Tree.node

private abbrev n11cZ := E19B.Tree.leaf

private abbrev n11cU := E19B.unpack 11 8

set_option maxRecDepth 100000 in
private def n11cTLLLLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0x65242334255106354432e3139140a222844844905101e009) n11cZ)
 (n11cU 0x84dd145890d95d8d0994150c842595e08d0056a064b2bc11820ad40aa6587234015a4194cb0e46082b482b08520980d01501990ce087) n11cZ)
 (n11cU 0x4156635417544526462373603220178562493013c818f0ac4920627902a5d94e10840ed4853c2a131881c284a785426130385052eb084c620749125d610984c0e921620b01141841171d20e6) (n11cN n11cZ
 (n11cU 0x5841589591950d09148cc84259c90160c5d9064c290831a3baa0996721045837540d84282488806e013015a16a068) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLLLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x40595c0d14c8d09191950d48841e4410c9a15c201cbc1a0b128342889870231456645032e708c24a0d0942601c84d1599120cb1a4390a831a309643827150634513020e648acda887025209211218111d1cc107) n11cZ)
 (n11cU 0x115841dc055909514c9914d0c8c84261d950c8415700ca1c10abb024c4494362175804981550c8ae426092c429a11d484c12550520920921031c307a0a6) (n11cN n11cZ
 (n11cU 0xc28206eaa86aa8c64a864c42130eca840630300e5d51860c09f104cabb209c103e206a68750243176407842a04a0818e013013a1aa088) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLLL : E19B.Tree :=
  n11cN n11cTLLLLL (n11cU 0x1058d5cdd1855518d5d908d4dc8088425611cc588082424ac23989301048296354872101f8312e68a50c023d0325cd14a01847a05542a1b8b1010304a8543712602060546cb08e4203e8a28dd0961804790651ba12c0308f20ac81481481c906e145) n11cTLLLLR

set_option maxRecDepth 100000 in
private def n11cTLLLRL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0xd98919959148d50c84300d0892111211320508921091c307a00b) n11cZ)
 (n11cU 0x35235325024153140105443298764532016a18330a8ce6420d40cb4c564484884c111101e047) n11cZ)
 (n11cU 0x2e06ca0ca8e4a8aa70ec6848464200f30ca46949d8301e619490e93b054b43aa19081de0896874315203ec092d0e8624a07d80a5a1d50084d3700cb3aa409812341496754810324682530ec8a64028303261d914c0850605532bc2098123224a6578410324644550cea8640282832a19d50c0850505540940e012813918e1c6) (n11cN n11cZ
 (n11cU 0x766051464345623645423321098765321047ec032ed08a2640f6852595e1084c1dd094c3ab121883ba0c94867152307b41540a48448848d015013918e0a8) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLLRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0xd920959d89d4d14508c1950c841a54d20409dc088b49aa0c013b810969324108577020acb2708204ee02858e5452009dc044b1c90a042bb80856539814027700c2c6b230804ee01458ca441215dc022b29940824bb8023635218049770026c64a21092ee002f00d20921122033c2478187) n11cZ)
 (n11cU 0x156061574456345526342332109726138450598914ec4306a80b2a4310510908c21211e103e047) (n11cN n11cZ
 (n11cU 0x1900558d150950c95cd0c84261d950c40a1300cab941b20841a06a0521224430640b010c155156049) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLLR : E19B.Tree :=
  n11cN n11cTLLLRL (n11cU 0x1041d5952090dd5949d0cdcd850c8409521e4c8418a210c3aa1c90b01441276543298103281930eca814646302e1d94ca45007a0532c391c8820f4097698231054308072cb086e4204c9220d5c9a40508d04b4c2a1b90813188387526901423212af06c5208246229d4e18a41048c252a439b48109780bd01501930d50701c5) n11cTLLLRR

set_option maxRecDepth 100000 in
private def n11cTLLL : E19B.Tree :=
  n11cN n11cTLLLL (n11cU 0x18550e0590d5d0c55d9d58500d611cd88804842550e1a83a209082ca1c3507421210549386a0e822420a8730d41d025c42550e1a83920b882ca1c3507221710549386a0e422e20a8730d41c8245c2550e1a838a08b82ca1c3507121170549386a0e2222e0a8730d41c42441e550e1a83860883aca1c35070a1107549386a0e12220ea8730d41c227c207a00e203) n11cTLLLR

set_option maxRecDepth 100000 in
private def n11cTLLRLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0x1190d891915948d50c84261d950c8421f00d0892111211320508921091c307a02a) n11cZ)
 (n11cU 0x615561045476547326442332109726384510638a1302c4e0a86bf0466058941d0d9202d3b141aa0831aa0a8617250435f44350c2a4e086c882701520910c41221c307c0c7) n11cZ)
 (n11cU 0x230b81b882b322a39a1b2a12919084c10a1bb281be02983254760143c03302e6a4c808510a5cd5209805060a4c0a9b932020412a871536240425054ea708c402828a2a145cd89010111520910c412210f1e2106) (n11cN n11cZ
 (n11cU 0x2c0284aa8ac8c4a6a84664212ceb026084f508661d914c409e108cab41923883ca0ca6574281037541380aa0488828e013013a18e088) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLRLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x65432535245604631106543287964523106e064f12c8a4602dc0c7944d4502908c114101e047) n11cZ)
 (n11cU 0x180d9d095a50960d98508d5d50c8421d950c86415e01cbab419200a82219576382401504232a8c650e02a0825e5618c900540a0acb9b41200a8111594362870150212eb306c4802a03055e4e1890054050aa49934380a808975483269015008aae8704d202a009551cca1a405400ae40a41242063860f41a6) (n11cN n11cZ
 (n11cU 0x62156352646235054343210c0944244460640a41241c5076009) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLRL : E19B.Tree :=
  n11cN n11cTLLRLL (n11cU 0x118541d5210944d18c1d5d0d588c88425941e08d28ae264b283c121d15c4a87693452101f8910cf26a48204111219e4d485008221433c9a9082154419643850712298492c870a02e45308a59c8d21404a2064b391a40289440a6859473210272a13074a80c244c51260e950058898a14b539a8a01128c496a735104225184ead27084204816211a949cc408c2642352938981184ae0124130217352245) n11cTLLRLR

set_option maxRecDepth 100000 in
private def n11cTLLRRL : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x8a464a4a80862a082208a664f30c8a4602dc30754554602908c103101e027) n11cZ)
 (n11cU 0x2a1292a032091b228982881a194c33aa1900a71419586473210511252ad08e64029614651961cc8051c18f189c8a052112201e086) (n11cN n11cZ
 (n11cU 0x616104564355242535234321098765432107a8072ce904a603008325d5906080de504caba3094183ca06987650432175407842824888c0c816015a16a0a8) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLRRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0xa8ab2292229aa13182191900ca439289b038a1294861253707241581281490890d015013918e048) n11cZ)
 (n11cU 0x144d91855d58d48d51890090c80661d8d49005720a4c3b1a9020ae412a7865324015c4494f0ca64082b888b04520980d01481870f2087) (n11cN n11cZ
 (n11cU 0x19c055898c8d550c9510c84261d950c40a1b00cac1b3920842a06a05212304187009411414d166049) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLLRR : E19B.Tree :=
  n11cN n11cTLLRRL (n11cU 0x1d55d0189511449054c18d9040cca61d518c804ad08c4aba319081591275986423012b142af12c846205618a15925cc840c4192c234b990098831e513514114101e0c5) n11cTLLRRR

set_option maxRecDepth 100000 in
private def n11cTLLR : E19B.Tree :=
  n11cN n11cTLLRL (n11cU 0x385476565435370376418341625722102754a60218313884ea94c0427027106515a820c844d144a2b501c1089a24497a6083211329092f4c07042265115e5a80860c4c512bcb50109c098a1765a9432101c0e0cf00346a48361a99e0068d5086c34a2bcd031908786867801a53241b0cccf0034a6843619515e680d8843c323c24d010b1878627849a021360f0c2c9146522e02e1299228ca441c5c24b245190cb80b846648a3219071708a8ca74522e02e0a9194e8a441c5c14a329d10cb80b8264653a219071704b4824e313580324) n11cTLLRR

set_option maxRecDepth 100000 in
private def n11cTLL : E19B.Tree :=
  n11cN n11cTLLL (n11cU 0x18960d1611c8cd9c5090c98549d14d96004084210d69a42222108421ab54844422104835a6908848420906ad52110888410e169a4220a10821c2b54844127108435a6908488e21086ad5210909c4120d69a42112388241ab54842227104385a6908428e20870ad52108485c210d69a420a20b8421ab54841421704835a69082482e0906ad52104885c10e169a4208a0b821c2b54841121078435a690818820f086ad521030841d20d69a42052083a41ab54840a21074385a690812820e870ad521024bc407900e303) n11cTLLR

set_option maxRecDepth 100000 in
private def n11cTLRLLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0x145098990d4d51950c8c8425914ca041e1904cb22990c3843206c215025040a80ae013013c1a6049) n11cZ)
 (n11cU 0x605150174256435534624233210987653421063c0530eca68402b380659d610840d8a10cc231b9280b0a14a6574821035d42330ec86a204c0826a0490818e013013a18e0c7) n11cZ)
 (n11cU 0x38932ba2b9ab0a2291b9329a18100c4b9928a031e40589732510463c806af2c9004267e341daa0d00854ec60b3d1ac02091f09467a35801423e124f1268c042a70215e24d180494e041e10a81281c024e272106) (n11cN n11cZ
 (n11cU 0x8cec2aca84aac6686a4864212a90ec4260e380a5521d8c805e700ca32b9c1083bc0aa6475328107740d50248424620a812418d0e6088) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRLLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x323212992b230b022881aa1944bb229188370c196745832106a122f0ad286420d418754554602908c103201e067) n11cZ)
 (n11cU 0x8a4a8c84604a2c68a082206a652ed0a8642096905e61950c8412cc0f289a8a08a103101e046) (n11cN n11cZ
 (n11cU 0x14153425454532053224310c1148241450608a41301c906e009) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRLL : E19B.Tree :=
  n11cN n11cTLRLLL (n11cU 0x5414672565431776452537672332100a756940213214614ead208426428a2a518d45c80810a54a31a893810212a94631572020419528c62a4e040829e96590084c84a83d2cb02109909489a43651720202293486ca24e04044a690d855c8080864d21b0a9381010ac814824cb800ce185) n11cTLRLLR

set_option maxRecDepth 100000 in
private def n11cTLRLRL : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x1405819c5148d50d5491108cc84261d94c8411b700cb43a90a18364609681372450664252d0264ea80cc832c0414814c816015914e087) n11cZ)
 (n11cU 0x1584d9909a1145dcd158d490c88426150c9d8414a064c3b2a051928c0b98536471203c815126a8ce2047902661d908414d4201bc329a4900a50c8856347921046130f0c847220a822259d160e4841183443a31948a82084a6823749105440530c648f22a08806a1d0c8641950005e40b010c1842a62aa1a6) (n11cN n11cZ
 (n11cU 0x3143a809912b2b121aa1a19084c3b2a1908406040987654a327fc0730ea68c042e780a515da0c049cf00cc3a329810ba403a7864530217440744250448680a411418e0ea0c8) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRLRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x151456265453432650423320195682147307141980aa0488828e013013918e028) n11cZ)
 (n11cU 0x54594d1d50c9d499194c0d088425e0d0589416d444b9c2309282da509634872150594612c8704e2a0b28a3025209211218111d1c6087) (n11cN n11cZ
 (n11cU 0x58419499514d0950c890c425a10d5c0861204d432298390c2205c0548242450610a41301c307c049) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRLR : E19B.Tree :=
  n11cN n11cTLRLRL (n11cU 0x566237245035124556046131043297685432102d48330ca8e642056845e61950c840b4c0c4ab2399081591165987423102b142ad12e8462056185da61508c40d0194c3b2a190818831e513514114201e105) n11cTLRLRR

set_option maxRecDepth 100000 in
private def n11cTLRL : E19B.Tree :=
  n11cN n11cTLRLL (n11cU 0x2a03b2a094243b18ab941a2a2b193990808439b29250b324108736542a1664530cae8642022c80421d8d4928598a0843b1aa150b312986547321011620210eca64942cc30421d94d0a859854c32a1b90808b08a9764325101060952ec8642a020c0aa5d90c84145580c2b4b990820a2608569372104144a10ad264e208289229a15085cc04d125342a109b809a22a685241730134294d0a4826e02684a9a14851cc04d06534290a1b809a0a589673210414340b12c6e4208286416258c9c41050c4352c210b98099246a5842137013244d4b0482e6026451a960904dc04c89352c10a3980990c6a5821437013215a02a043918e3c4) n11cTLRLR

set_option maxRecDepth 100000 in
private def n11cTLRRLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0x158c88d1551188d50c84261d950c8422300d1090912211320510911091c307a02a) n11cZ)
 (n11cU 0x5815854115510c9988d108cc84259cd214841a2094b39a42900b44119764358210688152ec86b0402d102699e14d0841a121533c29a100b4241a765843210684454ecb086402d088702540940c41441870f8107) n11cZ)
 (n11cU 0x2a220b38283ab0a1329a2991189903d4ab21900a41848107654a3247306f52a46c0827460a2a4958c050e8c0bd4a1ab108231187a942651304422515248ac20688425ea50d580850881bcd329a108230e089a654210344182f34ac4826088289e6994d00850841d20921139a028846a186) (n11cN n11cZ
 (n11cU 0xe8ce2aa68446a8ca4a6864212a90ec4260e580a5521d8c805f300ca2c318b903dc06a5486371207b41544250448640a412218d0e6088) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRRLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x19441814550d891094d1908cc8424ca0415d91b6224993083ac236c0aa8635710246d6214d06ea2048daa8300d20920921031c307a087) n11cZ)
 (n11cU 0x2eac6ad04e46824680ce8aa864212a90ec6042af00da55208dc414892349a142b882911428457639014f20acb30846e20a43118e49215c41484a1243ab1c80a78856538249710520984af086d2209e1198d4a125c41481613aa41b4882782627643859104f02c486ecb12029e0361d950ca4415803e04a812820c38a4e21c6) (n11cN n11cZ
 (n11cU 0x8092aaa2991a29a1219085342ba180941218c0342248460640b0103155156029) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRRL : E19B.Tree :=
  n11cN n11cTLRRLL (n11cU 0x1d808545d814d1915d50cc89d910c841e52194c840ba283ca431a9081744879486325102e88930c68a20e45504a618d14409caa08cc31a0a8391540a98634150272a81330c6820ae45501a618d04149caa02d4c232990817290a9846352102e5115308c64a205ca12a0d91441c8a909541b22881395211a8364150722a415506c82a04e54826a0d90415c8a903541b20829395205c41601a013c1c6245) n11cTLRRLR

set_option maxRecDepth 100000 in
private def n11cTLRRRL : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x580d81059158990cd549490c84261949d0c41ae0a4c3293a09835c1297683512046380b2ed06a2048c700e9a15c90c41ad125342b9209835a22a6785312046340b4cf0a62048c680f04520980d014818e0f2107) n11cZ)
 (n11cU 0x1588c909140d45581184c4150ca5a1d50c8054c60c3caa31900a709178596423014e0c330eca86420a20ca61d950c8412c18ea8aa8c052118201e0a6) (n11cN n11cZ
 (n11cU 0x58104954d58c911550c8c8425a1d5040ca06304b40983922bea0996813027547d40d842c040a80ac816015c166068) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRRRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x20b30aab3921b22a992a19084c3b2a19083ae01a6857431207443142248460640b0103155156048) n11cZ)
 (n11cU 0x595055191550dc99490c08cc84259cd2148416e094bb21ac1082dc0aa6785342105b4854ecb086420b688b02540940c41441870f2087) (n11cN n11cZ
 (n11cU 0x404954d5508d150c8d08425619c104ca1a0553b42a018943214c0350248424604a812413918e049) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTLRRR : E19B.Tree :=
  n11cN n11cTLRRRL (n11cU 0x6054726116352755315373122632140659874302136814cb30e860246d0259661d00c84da0332cc3a01891b405d015021831c1c6085) n11cTLRRRR

set_option maxRecDepth 100000 in
private def n11cTLRR : E19B.Tree :=
  n11cN n11cTLRRL (n11cU 0xea2c9086a2a86ec0a8470c4a6c4e64212d08e20a64350925a11c40d486a114b423881928d42196841705321a8292d082e06a43504a5a105c0c946a08cb42083a990d40c96841073521a8152d0820e64a3502561a90c9c4054a22c352190b80a942586a43210715282ad14e208642a3815a285c10c854682b45083a190a8c8468a7105321c0c88d14e206a4381891a29c40c947030a3450b82990e054468a1703521c0a48d142e064a381451a2841d4c8702623450839a90e04a468a1073251c093902c033850e304) n11cTLRRR

set_option maxRecDepth 100000 in
private def n11cTLR : E19B.Tree :=
  n11cN n11cTLRL (n11cU 0x7526543735270672635056441334110259847632010c484b308ec642018905661d18c80431112cc3a319080622159876432010c424b30ec86420188465611d8c80430a14ac23b19080614195874632010c2452b0e8c642018486561d90c80430894ac3b219080611198547632010c18530a8ec642018306615d18c80430514c2ba31908060a198576432010c12530aec8642018247c447401e243) n11cTLRR

set_option maxRecDepth 100000 in
private def n11cTL : E19B.Tree :=
  n11cN n11cTLL (n11cU 0x1e5894e5dd51a089d941150d0d8c8486181442a61d950c401a019cc132a38802a432981654703044845302ca8e6008904e618951c40151194c30aa38182222298615473004442730ca48e200a84ca619451c0c110914c328a39802211398654271005416530ca82e0608828a619505cc01104832d4c3a1081a039382654710052872502ca8e060850a4a05951cc010a0c9c312a38802923928615470304245250c2a8e60084864e19491c401489c94328a38182112928651473004223270ca84e200a42e4a19505c0c108549432a0b9802109605a987421032073064ca8e200a30e6085951c0c10614c10b2a398020c1983625471005147304c2a8e060828a6098551cc01050cc1b29238802893982651470304125304ca28e600824660d9509c401445cc132a0b818208a982654173004112ca1530e8420620e61c9950c401423cc38b2a1018204698716542300408b5300ca8e420610e61d8950c401413cc3b0aa1018202698761542300404b530c0a8e420608e61d9490c40140bcc3b28a1018201698765142300402b530ca08e420604e61d9508c401407cc3b2a09018200e98765412300401b530ca80e420602d952a61c0840c03f848f0722) n11cTLR

set_option maxRecDepth 100000 in
private def n11cTRLLLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0x19854c954d5109490d0c84261d194c8420a01d3c322990841203c0944250448680a411418e0ea049) n11cZ)
 (n11cU 0x1459d585189d19114d4908cc84261d94c84117f00cb3922c1882f21898521634705d4252ce428b060ba8328449080ce0130155156087) n11cZ)
 (n11cU 0x6105710356543642735564243221079436280513c81530ca642e807301a61c950c580e9414ba34298901f260a827543160384852ecb0468207a892a04d9509c0dd03610a812818413319a0e6) (n11cN n11cZ
 (n11cU 0x10598558959915cd548d0c84261d950c841e300cb39c212883bc14a63782415077415502444227009411213918e068) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLLLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x18d51949208dd8d158510d488426150c841d9c201bc3290a1c8360c28563427190621150ac6482f20c42199d1608c641883133a29409c83105268137245906704cd0264ea920ce06b20580851051812b129a107) n11cZ)
 (n11cU 0x5166245536424853756303324102765432109856807086e24cb208090a08c5d19641011124398932c82018228137465904024484e270cb2080248905ce196410029680a810c18c8e501c0e6) (n11cN n11cZ
 (n11cU 0xd8dd5c190588c8d1550d88841e2519440ca045842ca3118b83d0a285946213077a142cf286b0240f42619e50d46009e84a344a01389abf08968940217537e10d842904c0815015c026c2a60e8) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLLL : E19B.Tree :=
  n11cN n11cTRLLLL (n11cU 0x41562865413754274637423765032017948562103218a0f290a4c20643121e52148580c86224c39aa10b00fc1298735241601f81530e6a428c03f01aa61158840c854854c229308190a88a98452160321509506ea842c03e84aa0dd4905807d05541ba90a300fa06c41601a011d1c6185) n11cTRLLLR

set_option maxRecDepth 100000 in
private def n11cTRLLRL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0xc88d15519148d50c84300d1090912211320510911091c307a00b) n11cZ)
 (n11cU 0x18054594119914d4908d108cc84261c8d59005ae0c4c38a32901b441197841562306881530e46ac802c900ea1d588d005ad30543b28a101b4241a7856412306844550eac46802c880f02540940c414412d1ac107) n11cZ)
 (n11cU 0x20aca86246ae4ae8ecc8b06684241264ca9020ea10261d950c64813e0343b2a18c811cc057834265910442290e2684b20c84415ce11896441105240b9922c83210856438725910410c8c6904eb22082152085d0d64192422e40a4124119a0c394146) (n11cN n11cZ
 (n11cU 0x16015465456342344532321098765324017e843290e6a42c0f284aa1d914c049f508ca4311a8b83e20a97582160347841381281490890d015013c18e0a8) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLLRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0xd048494c8514d451094d50c84031051091111201bc107c007) n11cZ)
 (n11cU 0x1b0aa8a329229bb3292182119084b40b91aa02dc22a6853274015a4914d0e42a860b290b08508980e011217111e067) (n11cN n11cZ
 (n11cU 0x4058d8951154948d10c84259ce10540a120a531bc0a0294220ac03502444227009411213918e049) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLLR : E19B.Tree :=
  n11cN n11cTRLLRL (n11cU 0x15840958d59258a11c4dcd595090c8421d950e4408d604cc3b2a51901a40765987413203380d30ca8e2604450159661d040c88a01cbb422908194a419564872103294432ad0e820645080de61914840ca4c0aca343908194921598674103228206eb08d2420652245a2551c4c08a042aba43490819485186594713022808b0ea92c260450095521da440c8a009cc3b2a019098007d015021831c1d4245) n11cTRLLRR

set_option maxRecDepth 100000 in
private def n11cTRLL : E19B.Tree :=
  n11cN n11cTRLLL (n11cU 0x754136542776541438625433727650210586439271012828b0c87242e0250496190e4841c4a08ac32194b880940c586432917012814b0c865220e25025e96410d88444a23d2c821930889427a5904321611282ad140e2864203415a2805d0c8406433a5041a9087854674a0832510f0a4ce9410642a1e1459d280e14843c2633a501c1288784a674a0382150f093902c033814e224) n11cTRLLR

set_option maxRecDepth 100000 in
private def n11cTRLRLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0x59555098d54918d0c84255ca0d81061d01e04a0320a24430640b010c15615a02a) n11cZ)
 (n11cU 0x2bb3b2a0a9222b1921aa1919084c3b2a18903460298765431025bc0330eca86204cf0865d94e09005850a543b229881332119764238501654192eb042c608c082682490890d015013a18e0e7) n11cZ)
 (n11cU 0x1540677650445563425426323321098765432103dc0930eca862407b80a61d950c4091700cb39a42900a24149673485021448252ec86b0402890325d90d600851205533c29a100a2244a678534021444854ecb086402888929d9610c0851111540940c41441870f2166) (n11cN n11cZ
 (n11cU 0x2c20a8cac86a84868a64642130eca86420f5182a1d0c19485d5064ab210409bbc20996524018737840d84282488806c816015a16a088) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLRLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0xc4941059c99914cd095950c84261d950c481be054c3b2a188137c0998765413206f80d30eca82604df016a19d50c481bd055433aa188137a09a8675413206f40d50cea82604de81708540940e013013c1a6107) n11cZ)
 (n11cU 0xce64c84c6a8c64ac82a020a8652ed08a6420a290655921cc8414510bcc322990828981594687321051242eb08d26420a22455d21a4c8414428f189c8a08a103201e0c6) (n11cN n11cZ
 (n11cU 0x330ab1929b22a2a19219084c3b2a188141601a413020c406620a812418d0e6029) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLRL : E19B.Tree :=
  n11cN n11cTRLRLL (n11cU 0x208d415185d1d4c54a08d95d9210c4822951d8c840b89840bb051a921692a81760a35422d253348ce6a042424a205d8294c90b49340bb0529a1169259a467305212124914c8e642a04248a2991cc84148490c53b1928a01490a8a763251042921314ec642a805241a29d8c85410a482d343aa0819160e08974a021532714512e940426a4e285a51e814c849c3434a3d01a90938648a657241302605514cae482064c0a62995c850c098134532b90a0193025c415024e3804a62c5) n11cTRLRLR

set_option maxRecDepth 100000 in
private def n11cTRLRRL : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x318b082a3a339a1a32922919084b40993a823440998631257406880d30e648ca20bf00e9a1d508c05bd305343a89201b1a41a8657142306344550eca84062da80f08520980e010615a16a0e7) n11cZ)
 (n11cU 0x18d9cd51809d85590dc548915040c9d96a50c84150383b40851a922986a76810a3542530d2caf52086427e1a1da04294c914c333b408529a129865657a9034213f0c90eb52042867e18a1d6a4084d0fc30bb2d4920982504a765a9241034a092ecb524286094119d96a48500d2822b3acd120982502a6759a241034a052ceb3442860940999d6688500d2812e20a8127189ac0340226) (n11cN n11cZ
 (n11cU 0x1995c5090990d4d5150c8c84261d94c84120700cb229c10b83da1296453287107b41950250414814e013013918e068) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLRRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x288b22aa29932229901219900ca1bb2c100b9a18954671830271413812844c0860d01501930dc048) n11cZ)
 (n11cU 0xa2c6aee862ca68ac484c8604420d12a68e420b8321a25c50c8156c60abc9b421082e0b067935482105a150f124c8620ab228704520909141c02662360a7) (n11cN n11cZ
 (n11cU 0x5441149195890d0d8894c425d158c60821a02d3aa31c09043209c0542248460608a81281c307c049) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRLRR : E19B.Tree :=
  n11cN n11cTRLRRL (n11cU 0x760415576041463365433427523221098735410622aa0530e6a8204c554064d61d18840aa2449ac3a1308154449342687150328152684d0e20a650264d09a05d40ca0349a1340b8299405a7853462102a5114f0a684c2054a1294de104188a911529bc2081315221a624387150324154c4870e20a648269890e05d40c90353121c0b8299205c21281a013c1a6205) n11cTRLRRR

set_option maxRecDepth 100000 in
private def n11cTRLR : E19B.Tree :=
  n11cN n11cTRLRL (n11cU 0xcec4a8606c4e084e8a86a2ae8220652ae90c642036a0a55d218c8046540caa3c319080da4295478632011948308caf246202c84965d218c8406cc12cba4319008c98159478632101b284b28f0c6402325052195e48c40588932c24b99080b0a26548973210160c5ca26a03101e184) n11cTRLRR

set_option maxRecDepth 100000 in
private def n11cTRL : E19B.Tree :=
  n11cN n11cTRLL (n11cU 0x25a549920c9519dd9094215050dcc40d440950c841a1e836049cc13b0aa006249810a3259760b490e4328610d414904e61c9855003114c081d12cbb05a28721493086a0a442730ec42a8018866040ca965d82d0c390a1c84350521172154396a809415286420d0f4108264e09d8550030a48c05192cbb05948271943086a0a283270e4c2a80184a4600e8965d82c94138a4984350512193876215400c232300654b2ec164609c50e421a82888938aa1cb540490a493210687a082133064ec2a80183244228c965d82c6410bca18435050c198372615400c152210744b2ec162a085d24c21a82850cc1bb10aa00609910832a59760b13042e87210d41424485d50e5aa0244521c908343d040895437219a6809098421286cf141012550c9c669a02416108249b3c5040295432179a6809038420872cf1410067c247200e503) n11cTRLR

set_option maxRecDepth 100000 in
private def n11cTRRLLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0xb1929b22a32a1921908604a413020c403620a812418e0ea00a) n11cZ)
 (n11cU 0xa02c0ec288aa8a6a4846468642130eca64208c980661d950c8418a30543a1b29082ea189564281370604252ca4830e60c08328449080cc81601551560a7) n11cZ)
 (n11cU 0x14595cc9d9190d54494d1a090c8042558e109c40f1124b29a413881e21484357629013940ab2d0684e2078511a550e09c40f08a241bab14809c90556984327103c188cb29064e20782910e1d94a404e442e40a412420638a0e6126) (n11cN n11cZ
 (n11cU 0xccea28ec8c6ac486a684642130eca64208f580651d618c481d10c4c1a2b09383ba129476325810774194224846080cc8160155156088) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRLLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x26c6cec02a84a686a84a86442130eca84062e100de251948c05bc5842ca311b88358a4789163240563142cf286b0420d62621e44d909418c49344909ba02b408986923147506810d0f286420cabe20f08520981031c026a2aa127) n11cZ)
 (n11cU 0xca2ec2a086a4e6a648cc866844212486ed020a9f02649d90c61413e034c2a3b00992b40394865732104c521230ea6c40886a0651a1d4c841313048bc1ab10221a41915387264043445226af04c808684a41521cd8855501f00941141061ca26a146) (n11cN n11cZ
 (n11cU 0x14155423453254035224310c1141248460604a81281c906e009) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRLL : E19B.Tree :=
  n11cN n11cTRRLLL (n11cU 0x467147564365512367278542343201087543219602280d0ea864320c4501611a55cc084852842b3a4809910212856749012320422912cae60424264161d92404c880892c3b2480919011176845903211f128ce90b206423e1521d95244c80780b43b2a489810f015d015021832c196185) n11cTRRLLR

set_option maxRecDepth 100000 in
private def n11cTRRLRL : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x158585cd18d1cd5595090c9484261d94c9041bf0204c3b2a5193760396785341205ac052ecb086204b580661d94c4109b201cac3a3180932a119854736021654154d0ea48062bc80ea04a0830e013013619a107) n11cZ)
 (n11cU 0x3082a8b9b0231b32122a9922191083c921b4028a940a79243680155281330ca642e809f01a6194c85c113e02cbc2b11820a42829785623014485032ead0680429a982a09cd14185312154139a280b262419765823410454495048c2a6e08681aa091854c1d0d02e10a81281841331b8186) (n11cN n11cZ
 (n11cU 0x652552324540311034435278596423107f063aa2aa241424604910c201e028) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRLRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x5114633265564235404325201954672830172413812a04a0830c81601930dc028) n11cZ)
 (n11cU 0x145c055919514c9918c908cc8425618c9d00572244bc3092a182dc42a5836247015c4494f02c48a60b688b08504940c216017111e087) (n11cN n11cZ
 (n11cU 0x2c8ea8a64a8c6ac684642128eb04c6030483260d149805e1104ca3b190ac042206c2141244460806c816015a16a069) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRLR : E19B.Tree :=
  n11cN n11cTRRLRL (n11cU 0x18145a10854d9d155d008d88d9d0c84259e14900c4d6054b3c2920099ac0996785204313580d2cf0a408266b015a6115cc840b8c8243b2c88191511248765910232a2228f0ad26420542611e15a48c40a84a32a44b99081707046587932102a0b08cb0f2462054151159e2440c8a81922b3c48811950318745693120320350e8ad26204640661d15a44c80c80b43a2b4898119015c215025032c586245) n11cTRRLRR

set_option maxRecDepth 100000 in
private def n11cTRRL : E19B.Tree :=
  n11cN n11cTRRLL (n11cU 0x19c0551c92591514a14c0908cd9d84c8421d964c84106a10cb3c51a9200cc157896351420188292cf146a8403304de258d4490062094b3c1a9082094119678a532401981af12c62a8403103259e294d0806605bc4b18a9200c40a967832510412812f12c620a4825015e258c409504a01d4b3a190828a30197840215361340b2f080426ac2680de52014c8584c88bca401a90b09909769a43210514183092e0a642c26246125c0d48584c44a43c810a9b098454879021356130872cf04a28062e05659e094410c5c09cb3c10aa018b80d967821504317017a02a027834c364) n11cTRRLR

set_option maxRecDepth 100000 in
private def n11cTRRRLL : E19B.Tree :=
 (n11cN (n11cN (n11cN n11cZ
 (n11cU 0x5494c8d5514c9910c842560d9c81062101e04a0320a304187009411414e16a02a) n11cZ)
 (n11cU 0xac2e2c8a8cac64ea864468642130eca64820d7810261d9528c9ab01cac339a0902e60298576431025cc0330eca86042c500e59d214c805a50c4ac23b1009b0a1198574260316141530eca86042ba80e844908c0c816015615a127) n11cZ)
 (n11cU 0x517366247754613546234542310287965324104c909300eca94649720e1e58d48104e2413c49b1280a1c4816892375104448230d264ae2808902a1e50d940850201b453a9a100a50e068a7523104411830d4ae642808228a1e994c41092441e20a80e012b12d130166) (n11cN n11cZ
 (n11cU 0xc59855498d48d115094d084261d950c841f700cac338a1183dc0aa7685413207b42950248424604a812413918e068) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRRLR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x1764150243235633564354221094832701655f521290240e6cabea2250e1c805957d304a0c0139b2afa4894317028655f44928260e50cabe853804a08a1031019c62720c7) n11cZ)
 (n11cU 0x1498c45188c5189990c490d0c854150e61d88416201e40a41242063860f2026) (n11cN n11cZ
 (n11cU 0x1102345423554562343210c035025040a640b010a1930da009) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRRL : E19B.Tree :=
  n11cN n11cTRRRLL (n11cU 0x572523565241436056046311043298675432012d28330cae864025a4865a1d50c840b4614b42ba1908168a296784532102b0a52ed08a64025614659d214c840ac194bb242990095831cd16518128101e105) n11cTRRRLR

set_option maxRecDepth 100000 in
private def n11cTRRRRL : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x64242523641451350105343279684532016a0a32ec90a6420d40cb8c4e4502908c112101e047) n11cZ)
 (n11cU 0x985d9d5c58150c9518c90d50c84261d950c4814a054c3b2a18812940998765413205280d30eca82604a5015e2519440c950583b51c210a8268a276a38421054d142cf4690a0429a2619e8d201485344a43ca3298902608a87946531024c1130f28ca26409821a1e51944c093042e10a41301c026c2a61a6) (n11cN n11cZ
 (n11cU 0xc846468caca08220ca86659a2ca3015045086083201e008) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRRRR : E19B.Tree :=
 (n11cN (n11cN n11cZ
 (n11cU 0x1046605235662364552343210987654321076c035025040a640b010a1930da028) n11cZ)
 (n11cU 0x54d9905551589d0d4d88090c842559c920c0572064bb409a9202cc06a6572843015c4294cf02a6480b281b10510980d01441a50b6087) (n11cN n11cZ
 (n11cU 0x605142347542644652332109768425031864152caf0482070882661d58850c211034a43390289c3205c2140644444844d015013c1a6089) n11cZ))

set_option maxRecDepth 100000 in
private def n11cTRRRR : E19B.Tree :=
  n11cN n11cTRRRRL (n11cU 0x19458055d0dc8d58959114cd0884250dd8a0414e604cc31ba29009c3209874256103376032d0e68a40270b025e0915840cdd40e10a812810619a0ce0a6) n11cTRRRRR

set_option maxRecDepth 100000 in
private def n11cTRRR : E19B.Tree :=
  n11cN n11cTRRRL (n11cU 0x76054346716727451462125214756213078965104321d848f12ca206843b089e259440c907610bc4b0a82190ec1478961503421d824f12c2a06483b045e2584150c876063c4b0829a10ec0a78961053241d813a02a027830e124) n11cTRRRR

set_option maxRecDepth 100000 in
private def n11cTRR : E19B.Tree :=
  n11cN n11cTRRL (n11cU 0x14dca121891cd08d82098515d519c54c040951c840e69836412a39081cb506c8154271039a60d884a84e2072d41b1055085c0e69836112a10b81cb506c2154210739a60d824a8420e72d41b04611c840e69835414239081cb506a8184271039a60d485084e2072d41a9061085c0e69835114210b81cb506a2184210739a60d42508420e72d41a84521c840e69834c12439081cb50698148271039a60d284904e2072d41a5052085c0e69834912410b81cb50692148210739a60d22490420e72d41a4450dc8422698344521b90844b50688943271089a60d094864e2112d41a1250c85c2269834152190b844b50682943210789a60d03486420f12d41a067860f400e403) n11cTRRR

set_option maxRecDepth 100000 in
private def n11cTR : E19B.Tree :=
  n11cN n11cTRL (n11cU 0x9d18e4d895e215909d09cd5994d14dc904042a605950dc01e20d4c30aa1b803c21a98651437007823530ca826e00f026a61950c5c01e0294c0b2a1b803a41298615437007442530ca286e00e844a619504dc01d0494c32a18b803a05928165437007283250c2a86e00e4864a19450dc01c88c9432a09b80390992865431700720b3042ca86e00e3066098550dc01c50cc1328a1b803891982654137007113304ca862e00e21661c5950c801c21cc3b0aa1900382398765143200702730eca826400e02e61d950c4801c03f820f8322) n11cTRR

set_option maxRecDepth 100000 in
private def n11cT : E19B.Tree :=
  n11cN n11cTL (n11cU 0x1c0cb12ba2ba414b09813d0a342b218c904bc1b2a19082a19054c38817c054302a987102f40a8621530e403e4150c426a1c807c42a1884c53900f8454310987a201f04a862130e5403e05500caa61c40bb02a09854c3900f50541309a87201e90a8261314e403d11504c261e8807a12a0984c39500f4154103a987201e60a8207350e403ca15040e629c807922a081cc3d100f22541039872a01e42a0865530e205b81450c2a61c8076828a184d43900ec85143098a7201d88a286130f4403b09450c261ca80760a8a01d4c3900eb0514039a87201d50a2807314e403a914500e61e88075128a01cc39500ea151043a987201ce0a2087350e4039a14410e629c8073228821cc3d100e62510439872a01cc20a865530e205780550c2a61c806e80aa184d43900dc81543098a7201b882a86130f4403708550c261ca806e08aa01d4c3900db0154039a87201b502a807314e4036905500e61e8806d10aa01cc39500da115043a987201ae02a087350e4035a05410e629c806b20a821cc3d100d62150439872a01ac220a87530e4033c04150e6a1c80674082a1cc53900ce410543987a2019c420a8730e5403385950caa61c409f032a1854c3900bd0654309a87201790ca861314e402f11950c261e8805e132a184c39500bc165403a987201760ca807350e402ea19500e629c805d232a01cc3d100ba2654039872a01742ca087530e402dc19410e6a1c805b432821cc53900b6465043987a2016c4ca08730e5402d858150ea61c80578302a1cd43900ae86054398a72015c8c0a8730f4402b898150e61ca80570832a1d4c39009f0065439a872013d00ca87314e4027901950e61e8804f1032a1cc395009e103ea21) n11cTR

set_option maxRecDepth 100000 in
private def n11cstart : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_n11cT : n11cT.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
  have hn11cTLLLLL : n11cTLLLLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLLLR : n11cTLLLLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLLL : n11cTLLLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLLLL
    exact E19B.Tree.all_node_of hn11cTLLLLL (by decide +kernel) hn11cTLLLLR
  have hn11cTLLLRL : n11cTLLLRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLLRR : n11cTLLLRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLLR : n11cTLLLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLLLR
    exact E19B.Tree.all_node_of hn11cTLLLRL (by decide +kernel) hn11cTLLLRR
  have hn11cTLLL : n11cTLLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLLL
    exact E19B.Tree.all_node_of hn11cTLLLL (by decide +kernel) hn11cTLLLR
  have hn11cTLLRLL : n11cTLLRLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLRLR : n11cTLLRLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLRL : n11cTLLRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLLRL
    exact E19B.Tree.all_node_of hn11cTLLRLL (by decide +kernel) hn11cTLLRLR
  have hn11cTLLRRL : n11cTLLRRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLRRR : n11cTLLRRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLLRR : n11cTLLRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLLRR
    exact E19B.Tree.all_node_of hn11cTLLRRL (by decide +kernel) hn11cTLLRRR
  have hn11cTLLR : n11cTLLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLLR
    exact E19B.Tree.all_node_of hn11cTLLRL (by decide +kernel) hn11cTLLRR
  have hn11cTLL : n11cTLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLL
    exact E19B.Tree.all_node_of hn11cTLLL (by decide +kernel) hn11cTLLR
  have hn11cTLRLLL : n11cTLRLLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRLLR : n11cTLRLLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRLL : n11cTLRLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLRLL
    exact E19B.Tree.all_node_of hn11cTLRLLL (by decide +kernel) hn11cTLRLLR
  have hn11cTLRLRL : n11cTLRLRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRLRR : n11cTLRLRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRLR : n11cTLRLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLRLR
    exact E19B.Tree.all_node_of hn11cTLRLRL (by decide +kernel) hn11cTLRLRR
  have hn11cTLRL : n11cTLRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLRL
    exact E19B.Tree.all_node_of hn11cTLRLL (by decide +kernel) hn11cTLRLR
  have hn11cTLRRLL : n11cTLRRLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRRLR : n11cTLRRLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRRL : n11cTLRRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLRRL
    exact E19B.Tree.all_node_of hn11cTLRRLL (by decide +kernel) hn11cTLRRLR
  have hn11cTLRRRL : n11cTLRRRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRRRR : n11cTLRRRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTLRRR : n11cTLRRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLRRR
    exact E19B.Tree.all_node_of hn11cTLRRRL (by decide +kernel) hn11cTLRRRR
  have hn11cTLRR : n11cTLRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLRR
    exact E19B.Tree.all_node_of hn11cTLRRL (by decide +kernel) hn11cTLRRR
  have hn11cTLR : n11cTLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTLR
    exact E19B.Tree.all_node_of hn11cTLRL (by decide +kernel) hn11cTLRR
  have hn11cTL : n11cTL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTL
    exact E19B.Tree.all_node_of hn11cTLL (by decide +kernel) hn11cTLR
  have hn11cTRLLLL : n11cTRLLLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLLLR : n11cTRLLLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLLL : n11cTRLLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRLLL
    exact E19B.Tree.all_node_of hn11cTRLLLL (by decide +kernel) hn11cTRLLLR
  have hn11cTRLLRL : n11cTRLLRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLLRR : n11cTRLLRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLLR : n11cTRLLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRLLR
    exact E19B.Tree.all_node_of hn11cTRLLRL (by decide +kernel) hn11cTRLLRR
  have hn11cTRLL : n11cTRLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRLL
    exact E19B.Tree.all_node_of hn11cTRLLL (by decide +kernel) hn11cTRLLR
  have hn11cTRLRLL : n11cTRLRLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLRLR : n11cTRLRLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLRL : n11cTRLRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRLRL
    exact E19B.Tree.all_node_of hn11cTRLRLL (by decide +kernel) hn11cTRLRLR
  have hn11cTRLRRL : n11cTRLRRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLRRR : n11cTRLRRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRLRR : n11cTRLRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRLRR
    exact E19B.Tree.all_node_of hn11cTRLRRL (by decide +kernel) hn11cTRLRRR
  have hn11cTRLR : n11cTRLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRLR
    exact E19B.Tree.all_node_of hn11cTRLRL (by decide +kernel) hn11cTRLRR
  have hn11cTRL : n11cTRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRL
    exact E19B.Tree.all_node_of hn11cTRLL (by decide +kernel) hn11cTRLR
  have hn11cTRRLLL : n11cTRRLLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRLLR : n11cTRRLLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRLL : n11cTRRLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRRLL
    exact E19B.Tree.all_node_of hn11cTRRLLL (by decide +kernel) hn11cTRRLLR
  have hn11cTRRLRL : n11cTRRLRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRLRR : n11cTRRLRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRLR : n11cTRRLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRRLR
    exact E19B.Tree.all_node_of hn11cTRRLRL (by decide +kernel) hn11cTRRLRR
  have hn11cTRRL : n11cTRRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRRL
    exact E19B.Tree.all_node_of hn11cTRRLL (by decide +kernel) hn11cTRRLR
  have hn11cTRRRLL : n11cTRRRLL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRRLR : n11cTRRRLR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRRL : n11cTRRRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRRRL
    exact E19B.Tree.all_node_of hn11cTRRRLL (by decide +kernel) hn11cTRRRLR
  have hn11cTRRRRL : n11cTRRRRL.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRRRR : n11cTRRRRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by decide +kernel
  have hn11cTRRRR : n11cTRRRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRRRR
    exact E19B.Tree.all_node_of hn11cTRRRRL (by decide +kernel) hn11cTRRRRR
  have hn11cTRRR : n11cTRRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRRR
    exact E19B.Tree.all_node_of hn11cTRRRL (by decide +kernel) hn11cTRRRR
  have hn11cTRR : n11cTRR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTRR
    exact E19B.Tree.all_node_of hn11cTRRL (by decide +kernel) hn11cTRRR
  have hn11cTR : n11cTR.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cTR
    exact E19B.Tree.all_node_of hn11cTRL (by decide +kernel) hn11cTRR
  have hn11cT : n11cT.all (E19B.rowQ 11 5 5 5 n11cT) = true := by
    unfold n11cT
    exact E19B.Tree.all_node_of hn11cTL (by decide +kernel) hn11cTR
  exact hn11cT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_n11cstart : E19B.startQ 11 5 n11cT n11cstart = true := by
  decide +kernel

private theorem solve_n11c (H : Finset (Finset (Fin 11))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 11)) (hA0 : A0 ∈ H) (cA0 : A0.card = 5)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 5)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 5 ≤ A1.card ∧ A1.card ≤ 5) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin 11, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19B.solve2 (by decide) (by decide) (by decide) n11cT n11cstart chk_n11cT chk_n11cstart
    H size linear A0 hA0 cA0 rest first

private abbrev b1aN := E19B.Tree.node

private abbrev b1aZ := E19B.Tree.leaf

private abbrev b1aU := E19B.unpack 11 10

set_option maxRecDepth 100000 in
private def b1aTLLLLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa029310438a0aaa32a19a9209844b3a982094c7106a5d940d04a6350314eca42681399819a675123409cca0c53b2909a049248702508960c41340c203e0a7) b1aZ)
 (b1aU 0x60eac4c8a0e48ea2c4e6a8c628642130eca864210c4d0896753241085e614c32d0218942730261d94490c1a890530eca26804d9c8189675123406c2214c32b8a19039b08aa19d48c501e248514eca62480f018289675213407f461604a10c415416103e146) b1aZ)
 (b1aU 0x93031880a2a9912a2a1a190854c3aa1908285085a615d08c41424832cb0e48620a1181d21521920e203e065) (b1aN (b1aN b1aZ
 (b1aU 0x230ab39920093aaa330aa0190a11843cb2a190853ec11e5a14850c2a4249902c04215505206806203e048) b1aZ)
 (b1aU 0x150195c990d5c584d1de0c484c9094380c82888a40c40e003e007) b1aZ))
 (b1aU 0x228343a289a2938b42c09b9b3b41a1189043cb2a189017120aa61950c840e67410ed2a864024d3828769543210265c0bb2cc219081cae021e5950c80495684ed2b08642072340769854321027d923b4c2a190094ac89da6150c084e364152eca8624071302a97654310238580b4bc2992081c0aa1e1a5508c04df544b2d4e204866f2a087a65134203754143d3291a009b8a061da5490c40b348550cae26480462229678523410380d843b4a921809be68a55a9c0490cde340f14ca628406e98278a6532401370c0bc34aa118816650a2995cc49008c2450f4ac86240448a2c21422308c403e365) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x4aac2c0a68ea22ce68ac2684864148a48448602a09120e003e008) b1aZ)
 (b1aU 0x3990b03b20b192a9a30aa3b2a10984c2bb21890461212615d90c8423090512aec2460918b0489576120348c581620a80b40d406103e086) b1aZ)
 (b1aU 0x405603745805454636798122534132210987651243078a314c53b218813bf182619d50c805da88330eca68420e6ac87865a304217156044bb2992083609a225d94d0841b44c8f50ca60284cf260a86750324162d20e10a11211811a103e126) (b1aN b1aZ
 (b1aU 0x1585c940941450d4599c8cd0850c304510982c854118403e007) b1aZ)))
 (b1aU 0x62145740162856751432578764543321089756421301a24844bab120980d122225d58850c06890912cae8426024c3089657241301261444b2b90a18093092a5d59084c06852152eac4826034288a9756214301a14254b2ba10980928c2a595c904c04945152cae4286024a248a756421300f8c8453ab1209807c62229d58850c03e309d00910e103e1e4) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x302a21baab3a19231a90b9a30990900453b2a19084fd806a55d90c84255a0330eca2048748241897651023490cc0cc3b288121d3250642448860ca1410e003e0a7) b1aZ)
 (b1aU 0x3aa298233823390c2b231a92a18991083b2cc21908452e025e194c9041a7650ad34e4062914320987654201387180e04a21221210e103e086) b1aZ)
 (b1aU 0x2093b20ac028b221b3121ab9299884c3b2a189032380a5e194d0481885054f0ca28604c4a8197685431206212153b42a098131290661d950c48151444f30ca68240c69827968543120634a1521921121820e403e106) (b1aN (b1aN b1aZ
 (b1aU 0x275143237551646143046152320d0150210b284a06106406203e009) b1aZ)
 (b1aU 0x3930328a0339b28b8a2b21baa0991904c33aa1900cdb112a1d9490c067150950aec468032ba248976532410998c24d33a91a00cdc51300d28920c09240e003e0a7) b1aZ))
 (b1aU 0x4761575012686057424524634532331098765432104d3223cd2c21900a679029e19490c04aac094f0ca4820657601986753241029622544b29a1009e0a12a2594904c0f150552d0a486208ea44a9685230414292154bac1218091e8922699508c04bc30914cea648206f944a45241840e103e185) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x80c508d55995585590c904261d944108ea3603822824908c2a91211c803e028) b1aZ)
 (b1aU 0xca0e42c2a082a48c8ca4886466214cb124862125580978560341292640cb3ac01a10c9108701450682a20920e203e067) b1aZ)
 (b1aU 0x2b2328b832b8c11299229a311a1883b2cc219083fce0225d94c9005ab602d52ea48620fe982697a5342107d0a1622a09241240e103e086) (b1aN b1aZ
 (b1aU 0xec6a8a086c0a8e50624ca6ca244268130eca6842143e8885a6932041a174044b3a9a1084caa12a24226028c0940e003e067) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLLLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x19d41490115899091c50d884c4d42914848a0d05440e003e007) b1aZ)
 (b1aU 0x408606547176248538353576374312210976852130477220cc32b918822fb08661d950c84172702ecb308642111b8097865423106b5944bc329920835cc855a69c80c522264130eca8402710b01978652401365540d42b38901a2ba88625d94840d1ef302f0d2a42068f9141895672103486890e04a21221210e403e1a6) b1aZ)
 (b1aU 0x10abc30338aab232832a11a39a109843cb2918822e9206a61950c841738c10ed2a86240b944289567321045c610e10a10d04d10c403e086) (b1aN (b1aN b1aZ
 (b1aU 0xc8a0a80a8e6a4cec24ca62644268148a48448602a11210e003e008) b1aZ)
 (b1aU 0xc14d9c5019cd49cd8d1509d054884308508909109808e103e007) b1aZ))
 (b1aU 0x19149c14919518d95011cc8d9c4c4481e25590c480cb904f12ac8620465c8189756432013fa3144bab219081fd1866a1590c841168c10ed2a842605844287695421032c220c3b2ca11881630925d961084c0ac8452ecb0842065642189567320413fd8144ab39900a1fec066159cd0084f144530ace6802478a2189576320413a4a144abb1900a1d25062559d0c4810a0c512ace8620485061c21421621b003e245) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x484c08cd09551914d4904261d94850c2a3c0341244462604a91281c103e028) b1aZ)
 (b1aU 0x1d9055d855100985ce18914cc8c944228428602a10c10e103e007) b1aZ)
 (b1aU 0x51634724735851662435316241300a95763104273e8254abb18a0139f40a61d9508c41d388930eca84260e9c42a9765243017a8c254bb292018bd460aa1d588c411ec30330eac86420bb92498756431205dc91621910d21480e003e126) (b1aN b1aZ
 (b1aU 0x1959c515498c59114c948484cd00225d94850c24e4a130eca6248143a309876521340a25124c33a909a04a864341544850c04910e003e087) b1aZ)))
 (b1aU 0x6841552476604531732883157652732140a9576430212a64254abb2190095320aa55d90c840a890352eac8604254c44a9756432012a62154bab21908151106a5d950c084a784952eca8640253c228a5762104329942452bb10a0194ca0a29d588410ca648914eac4280653242a857612043298c2542bb0920194c60aa1d584810ca628950eac2480653142c21421908e003e205) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x53166145751628476753432504232108a65732410a70924532b990a053848b10540920e01240e103e047) b1aZ)
 (b1aU 0x80e2a0a2c884ae0a4c8c4ca2466260f12ac86402b2481685974230159220cd3b2a1900ac8c069625c90c0564482b4cf284602b212186a792430159050e22a20a20e106403e0c6) b1aZ)
 (b1aU 0x2b893328b12b80aa391a1a32199084c3b29209836940a61d949040db3a032cf0a68240d944296785341026c620cb42b990a02ed08a9a1d448d01914850f2ca28460d6182a7865143206ac61608920c115097003e106) (b1aN b1aZ
 (b1aU 0x311a308291bb213ab1a2aa099084c3b292180cef10625d58c48125984330cea408633624189765201439d4c0cc3b28109a4e630702508920c095416403e0a7) b1aZ))
 (b1aU 0x5073168437546627364317554316542102067a58421034c68833d2c12081a634219e9608500d31a08cf4b0642087d45067a58231043ea2433d2c109821f51119e9650840d28860cf4b2482069442867a59214034a21233d2c90821a2b08a1e9650840cc84610f4b2482066422887a5921403321123cd2b0a1901f2341e695904c80f9190f34ac862407c8c4d00d08d006103e205) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x2aecea8ca8a24906a86c46482460180681484648a20c80e003e008) b1aZ)
 (b1aU 0x14984dc55d95094d991d4dcd100c8481a61d4c4812478452ed0a482612b242976852410394d20cb3c298a1049a18b405406208a0d08c403e087) b1aZ)
 (b1aU 0x647385205427054562741652674131230986753421071f2232bd48821941d902699d4d0481a0c0930ace64280fcc84896572314064e224c33aa118841a912619d5084c20c48530eac84620e1a24897652431082cc2522602a40a40e003e126) (b1aN b1aZ
 (b1aU 0x746550264760741454355367132321079865430219d19132cd3a098151cc8302501904a40a40e103e047) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLLL : E19B.Tree :=
  b1aN b1aTLLLLL (b1aU 0x540625417848753165391827674348263210879653241012a4243cb2990a009520aa61590c84049781530ca8642024ba098576430210f5c24c2bb2190087ae0a615d90c8403c702ecb30864202438098756430210e9a24c3ab21900874d09da5610c8404768130eca860421d32498765432010e9913b4c2a190808ec82a5d950c8404660952eca8624023302a97654310211580c4b2ba1908088b222595cd00844358912cae6840221ac25976a104321096044b3aa1908088aa2259d4d00844354912cea6840221aa2597a6104321095053c3291a08082a129e1948c500415054f0ca4820620281a8675234100c9225433a918a006490aa195c8d0403244950cae46280192229865734210110e84c32ba18108867126195d0c804433852aed402864211c09867534210110d84c33aa1810886692619d50c804433452af4c02864211a07a86532410104c23d432990a0082609ea1950840c4030314cea64820191448a675321400c8a14532b992080644922995cc85003224530eca864201f8c498765431200fc614c3ab2190807e29261d590c4803f1458428446103e664) b1aTLLLLR

set_option maxRecDepth 100000 in
private def b1aTLLLRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xe88ca4a86c48c84a2c6a426260114eca86403436029875642130a49114c3b2918a04bc60a944848a0d05440e003e067) b1aZ)
 (b1aU 0x3830aa22830b9abb21b2bb40aa199109053b429a1082bf306a15a4c90421b9812b0ec48602b0c81856971340286a20cab3c12180ac108659e150c8415f682eb0d2468210db40a85764230158580d32cb98a01434906995e108c05604434ed2a08624aa941867954031255460e02a20a20d106403e186) b1aZ)
 (b1aU 0x30485676054364354867375246537212210978652143052a414bc3290a01a952065da14c4901478852ed0a62408a3c41976583124051e114bb2c1890228f086a1d94490c14a60550eca24806a5301a67851324051d21533c28990228e90699d604c901474454ceb026408a3a21c09441441e003e185) (b1aN (b1aN b1aZ
 (b1aU 0x8cceaac468c26a844a42662801a42a24226028a0980e003e008) b1aZ)
 (b1aU 0x2ba1022ab8b231939bb0ac309991204c2b382118ccd442255d9084c2608a112eca64821312508967542310908c84c3b29a1084ca4c3424226028a0a20e003e0a7) b1aZ))
 (b1aU 0x54415287639635827472564174536132008a765430213db02453b2a19009ed80a619d50c8410471130cea6804280b849867534201405c143d34882191f2e0261d94d0841046a130eca8604280b449876543201405a143b5480a191f2d0261d950c084e360930eca8640271b0298765342103d5424c3b29a0901eaa0a61d94d0408ed50330cea864207aa4498675431203d5214c33aa18811da90661d950c840e444930eca86240722228976534210300c244bb29a09018060a259d50c840c028912cea8624060142a43242240e003e305) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1c8511490d850dd959d15814c4c88261d94d08429f1a1a02a0421660920c206203e028) b1aZ)
 (b1aU 0x4677605435641473563541735623112097685214038ea20cbb2c1908247308661d950804e366032f0ca480271b28198756430128d110e04a21221211e003e0a6) b1aZ)
 (b1aU 0x60345275746054325737652718612134098765432107a3124ac3d118823cf882a1d950c805a4c0912ace64280b5c8498765431205b6124c32b992083cc89261d590c481e344530eca68420e2984987654321070c92542602a41240e003e126) (b1aN b1aZ
 (b1aU 0x32a180b012b2890bab29910a19a044b3a9a10850651342522602920c80e003e027) b1aZ)))
 (b1aU 0x1d950e4d852108d8d1585c849195d4c848402a59610c0844998952cb08640224cc2a96584321012660d4b2c21908109302a5a150c0844994952d0a8640224ca2a96854321012650d4b42a19081092821e5950c840839090f2ca8624041c82879654310220e40c3b4a992081051121da54c8500828850ed2a6420841441876593241020a1243b2c990a010508a1d964c8410828432f0ca4862040a849786524130205414bc3292081902a05e619508c4081308f30ca84260409827986542103204c0cc3b2a190810031261d950c4808018530eca86204400c19875643210200524c3ab2189010028a61d590c408801438428436003e3a4) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x140985cd19d0d594585d5cd14d04880242442642a40a40e003e007) b1aZ)
 (b1aU 0xa046e8c0c8c0a864ae6e2caca4e24268150eca86402d360489567321408a24244b2b918a045111261d950c841e644930eca68421069849867543210834a2522602a41240e003e0c6) b1aZ)
 (b1aU 0x2b23903a1ab00ac3a1889aa43ab09921044bab00a11add212255d80508d6e88952eac20846b7284a9576104235b922453ab10a01b4861229d58840d1a330514aec42806d21448a5762103468ca1622a20c20908e003e106) (b1aN b1aZ
 (b1aU 0x181481158d481451095d9050c8c4308504910a912116103e007) b1aZ))
 (b1aU 0x32a0b00aa0229a9a3230b939929910843cb2a18811892065d960c84109a84352eca6820462301a67582310426910b54c29900a134505e6a148c0509a182f52ca8602498061c89441441a203e0e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa4c4a0a6c2aa48c862868624141241441620a21311a103e008) b1aZ)
 (b1aU 0x1945c0595d9594900d51208e508cc842a1d94c0492508d1134ce80247264609867503214941582cb5382109c98a8300d10908c21211c103e087) b1aZ)
 (b1aU 0x1a3ab283420b0239aa213aba9910990843cb292188407205e25948d005f2882f12ac46802f942198756432106b1a0bb4ac12188404d0261d950c841ac642ed30a4862101320a97652431080580d4bb2a0981324906a5d5904c099244334eca28064c31419a7561403261890e02a20a20c20e203e186) (b1aN b1aZ
 (b1aU 0xca268eeac0ea268ec6e4a8a60486420d0f2a2680540c229876542310958a14c3b29218850a48b20580608a21180e103e067) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLLRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x14c0d81150d545091504884c302510984c215096403e007) b1aZ)
 (b1aU 0x30abb2a129b2310aa09a11a920980453b2a1810c2981229d950c80614c0514eca864210a6019875642310822124c3ab2109841108a61d590840e0884350eca4862104244a87652413082121543b292081c1090629d950c841ec30914eca86240f61828a765431027b0c0d50910ca1480e003e186) b1aZ)
 (b1aU 0x1915e01d0d55c98d950150ca60584c8842a61950c481828c12ecb086204be42197865324105e9942b4d39018a2d6c8261d948d0417a560b2d4e04628b5aa0976584302156910e04a21221211c103e0e6) (b1aN (b1aN b1aZ
 (b1aU 0x28992a133a9ba1390b09a8320a19033c4aa1908548a11da614d0842a4289902c04216443085407003e048) b1aZ)
 (b1aU 0x5d00d85894d49d8d9145d2150c884301510911111109c203e007) b1aZ))
 (b1aU 0x10c15d9c1914c19450e0d5951c9cc90488425e194850c0f490530cea824608fc42986574123047e114bc2b21180954d09da56108c41266812f0ca846025532276985423104999054bb2891a024ac0aa1d944900d126034cf0a2648051a42a67581324028d114c3b2a09901dc60a699d48c5011b28534cae462808d922c09441440e103e1c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc20a8806acec42eac2e8a64a8246180a80c888a0d21120e003e008) b1aZ)
 (b1aU 0x1c55818550151520dd988c9d490cc84280c44844c414416803e007) b1aZ)
 (b1aU 0x381ac09332c2231aa8abc091321a09900543b2921883d9922a5d588d041eac8552eac46802f5641759a63421079320452bb209813bd80a295d904c81dec0314eca84620f65509a756324107aaa14d3ab19200bd55055e6990c841e4a8150aec28604ef502a85761432077a80cc3b2a189033310a61d950c4099988330eac86240c0c22987564310260610d43b28a1903b690aa1d9450c09db48314eca82640ed9428a7654130276ca0c84648a40c40e003e286) (b1aN b1aZ
 (b1aU 0x409501458a05d8d950d15094cc425a1d40850e8d5032d0ea628412f9d08765a034219f4e03b4c290a01cc6307085219051118426203e087) b1aZ)))
 (b1aU 0x41955c0da04a189da10c95e4d1d1590c84261d950c804d88c530eca864206c461a98654321035e3043b4aa18901ad10a1da550c408d68832ecb06428068c22976583210434610c4bb29218819cd21e61588d040cb684f30ac4680265b417685a40321319a04c3b2a118817cc0a61d9508c04be6030f2ca84620672d0789563241032d613c4ab19200996b05e196810c84c65812f0ca486205f28297865243012f940c4bab192081629c21e5588d040b14d130eac648205626298756324012b130ad4bb2181095098261d950c840a248530eca86402512419875643210259114c3ab2190092c88625d9490c40b928512eca486025c94187965423102e46143cb2a118097230661d950c840910c530eca8640248861c09442441a403e445) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x76167254246754365436514235211009867540312a7920c4bb28209953c60790484884a40a40e003e047) b1aZ)
 (b1aU 0x30a2aa013b409932309baab22299810904bc32a1081c5ac425e1949040e2d61130eca84621182b098765243108c15442cb390821c5ea821a5d50840e2a5210d2ea482071528886975213048814244bb292180bf88c225d9508c05fc45130cea48602e48b0986754230172454640b01088b20c103e186) b1aZ)
 (b1aU 0x720516057562474346571746433210978564231075291534c2a11883a748225d94904c1cda0530eac46208e95019876532410746324c3b2a19083a118a269d8c4109cf8c12cf0a68240ba44296785431025e620cb3ac190a02e508a9da1484d018348530cae82460b3122976584132057c31608920c11509c803e1a6) (b1aN b1aZ
 (b1aU 0x11b81b0aa2932b39b9322a189084c3b2a1900cf3085a25d448d0259302d30ea246812c121679851243097060b3c4a892184b618701508921111a82a803e0a7) b1aZ))
 (b1aU 0xe0a906490c6ac6e4a86a8eaec2864c2420114eca860428a6048a7654320145301453b2a1908229806a1d950c08514a0950eca864028a502a87654321045280cc3b2a118823109261d95084c11884530eca842068c4219876534210491424c3b29a090248a0a61d94d04092450330cea8642089a44986754312044d214c33aa188122690625d94d08412430912eca68240921828976534102490c0c4b3aa1908226512259d50c4811328512cea8620489941921121940e003e2a5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x202804aa82c6c886aa864642182288484884c055816803e008) b1aZ)
 (b1aU 0x18104d901490858594958c944cd02a159c4c8124ea0512eca42681254228a76543210978c1453b2a1900cba60720c88650a40a20e003e087) b1aZ)
 (b1aU 0x301b92a038a9aa30bb2430bb1a28921904c3b2a190842994225d58d084213c8912eac6824109e42958a74210384b204d3b2a189033b81269d950c8419dc0530aec86240ef484985764321077a414c3ab218903f511261d590c841fa88530eca46821062449876523140831214c3ab11a0838889261d588c501c444512eca64821021448976532140810a1528602a20c80e003e206) (b1aN b1aZ
 (b1aU 0x2a2b39a22b39b3909231a42899108044b2b9a09051e61322490850c04910e003e027) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLLR : E19B.Tree :=
  b1aN b1aTLLLRL (b1aU 0x38229933381922a940ca0a2c14c3b1b22899053c32921880dd5429e19508c406ea914f0ca86420375447a965432101aea043ad3190820c34421d6988c41061a110eb4c4260830d04a8765243101ba68543b2a11880dd322a1d950c8406e988f34ca8642035cc0857a6321041864842bd3118820c322215e9884c10619094ed0a0864219c50a7685403210ce2453b42a18108671125e19490c406e6a12f0ca846203734897865432101b9a2454b2a19080d6d025d698c8410616212eb4c4620830b08975a621304185824c3b2921880dcb4261d9508c406e59130eca86420372c489a65432101ad604abd3190820c2a4255e988c410615112af4c4260830a8497685043210cd284bb42a01908669225da150c084334890eb4c842062d150875a624103168a443ad310a018b45121d698840d0512850af4c842062d0d0857a6241031686442bd310a018b431215e98840d051185888d006103e544) b1aTLLLRR

set_option maxRecDepth 100000 in
private def b1aTLLL : E19B.Tree :=
  b1aN b1aTLLLL (b1aU 0x2098dd540c9d19d8150c8d8921094de159d0442a561c10c841992152b0e806420cc88a9587430210664254ac3a190083320aa615c10c84198a1530ae806420cc48a9857430210662254c2ba190083310aa61d410c8419861530ea806420cc28a9875430210661254c3aa1900833089a561c10c8419520d2b0e806420ca8869587430210654234ac3a1900832a09a615c10c84194a0d30ae806420ca4869857430210652234c2ba1900832909a61d410c8419460d30ea806420ca2869875430210651234c3aa190083288a5961c10c84193212cb0e806420c9889658743021064c24b2c3a190083260a5a15c10c84192a12d0ae806420c9489685743021064a24b42ba190083250a5a1d410c84192612d0ea806420c9289687543021064924b43aa190083248b808e003e483) b1aTLLLR

set_option maxRecDepth 100000 in
private def b1aTLLRLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xd95d5814521411cd91c8a0dd084c84261d590c842753830ecb4864214b1c098765432109d4d0c3b52a190852c68300d02908c414426203e087) b1aZ)
 (b1aU 0x9a312810bb41a1bb28b3a2aa118844ab3909a03c308a2559c84c11e184352aec24680f0a42a95761230478520c53b2a18903a460a29d950c409d230314aec648210c9649876543201860b14c3b2a19084305861e9950c086142c114aec64280d79428a576321046bca0cd2b3918a035e48a6959c8c411af24330aec86420ff86298576432017fc30e04a11341882a803e206) b1aZ)
 (b1aU 0x605456034827427657437543227865132109768532140536214bb429908229b1065d960c85014d8452ecb064208a6c219876532410529814c3b299200a94c065e1948d0414a5052f0ca46802a5281987654321051d214c3b2a1900a8e90661d590c8414744530eac86402a3a21c09442441e003e185) (b1aN (b1aN b1aZ
 (b1aU 0x6a8c46acc84ca284ca248a620188aa2301508920c80e003e008) b1aZ)
 (b1aU 0x1260175647372544531454532310978654213097d942b4d3900a1ca8c82a1d94c49025060330eca482612fab0596a7021439515053c32899204a0a0701510911185221c203e0c7) b1aZ))
 (b1aU 0xaa81b8b41339220a9bb13a9a2a19084bb4291a081b7112615d90c408cd708ecb308642080b80896574231040182543b2920981fec0a619d4d0408fe59130cea864027eac45967a104233f160543b299200954a12a1d94c8410af5034ed0a4682078244a7685241303a5215432b91a0816c89229d948d004bc3090f2ca486206f8c4c214225116103e1e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc4a8cea08a6c82ec4c64268264a121220c22642a40c40e003e008) b1aZ)
 (b1aU 0x5376476543653134521346426521210098765432108d300cb2c3909a0467106595e0850c23384350eca6842119b01a7865432108cd40d10910911111e003e0a6) b1aZ)
 (b1aU 0xe2a04ea8ec40c286eca2a84c8642612d0ae64208c0421a86752310460120cc3b2a098137e606699d48c411692830d4ae64208b48a1987654310259030e04a213099128803e0c6) (b1aN b1aZ
 (b1aU 0x46085727560543427436364113122506587a43021a07104c32ba189050088aa1301520920920e003e047) b1aZ)))
 (b1aU 0x8d1d96181d0c95061d4dcd20949a094d840429e55850c8071aa14f2ac8264038d48a7956431201c6a23d432a19080f75021969cc84106aa210cb4e4620835508865a7213041aa8253b42821908b11429da1500c84588914ed0a860422c444865a73210417218432d3918820b90a21969c84c105c8490f2ac2864038b5087956413201c5a443cab218900e2d126a1950c8407b6812cb4e6420835310965a7231041a9844b2d3909820d4c125da1410c84584a12ed0a806422c2489768543021161224b2d3990820b88c25969c8c4105c4512cb4e426082e224875a6421031e8a843ad3120818f45221d6988500c7a2890cb4e420683b942856a7321041686842b53918820b432215a9c84c105a189a08d006103e424) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x300aaba1a311abb288b991b21a10900453b2a1908501806a55d90c84251a0330cea42069482418976512034910c0c4b3a9081a53250642450850c91410e003e0a7) b1aZ)
 (b1aU 0x301aa81bb0822b1b9b229b939232091084c33aa188131f1066195d0c4098f84350eca0462900a81987650423187120cc3ab02118c3888629d9480c520130312eca804630e141897564023187090e10a11211810e203e106) b1aZ)
 (b1aU 0xe08a80ca6e0a4c68caa308c48e6264421530ca86240cdc60976852140366220e04a21221211a103e046) (b1aN (b1aN b1aZ
 (b1aU 0x210634352145645352410c0344241468610ac1221c103e009) b1aZ)
 (b1aU 0xb242901aa30b9a2b1bc30a992a0904c32b990824e508661d950c40a5250330eca862052ba218976543012948c0c4bb2a18094ae48702502911141a40e003e0a7) b1aZ))
 (b1aU 0xdd1581950d165861c94c5cc5190c9448802a1d94d00853aa8950eca684029d542597a8014324dea054ab3890219bd412a559c4900cdea0530cea84620604449867542130302214c33aa1810a74e12619d50c8053a704d34f0208649bb8089657210433798244b2b90a019bcc0aa1d9490c40c050950eca48260602828a76532410480c2453b2990a024060a29d950840d0e30334cea46820901449a67523140480a14d33a92081a1c50629d950c8412c24914eca8624096122c43241240e003e2c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x208a2e40484ac2a86cca846261806884848d0c20d08c203e008) b1aZ)
 (b1aU 0x1195c114c18dd1195d94d4d1c4c8884380c84844940c40e003e007) b1aZ)
 (b1aU 0x431832398ab02a18a3a8923c12b09291844bb2a1890339812255d8d0481f750912aec68420f828289756431207dd2244bab219083e090a25d950c4815044930aec68240dc98498756431206e4a2522921121808e003e106) (b1aN b1aZ
 (b1aU 0x1b13a2aa2bb1ab93190bab2090a180543b2a19084e580a255d890c425590512eac8642128c4298765243109f8c14c33aa190850050a92301520911140e003e0a7) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLRLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xce8a8ecac4a646c2864ac426280130aec8642143c829875632140a191144bb29209850650b28524602a20c80e003e067) b1aZ)
 (b1aU 0x3012a39a3aa29b93328ba312b1a188900453b2a1900c1980a29d950c8420cc0352ace4620911502a95672314088a80cc3b2a109844708a61d950840e2384330eca4286101242987652140380920c4bb2909a033260a25d9484c119930312cea426810e9428967521304874a0c888a0ca1420e003e186) b1aZ)
 (b1aU 0x594150d949dd4d91061589e0e4d084825da150c481808c3530ca86240bfc6087695214035fa20cbb2c218812f70865e1950c841762d12f0ca68420b9164a6875310425b8b04c3b29a1082ec3c261d950c841721c950cea26084b70e0865972104355c30e04a21221c0a4203e166) (b1aN (b1aN b1aZ
 (b1aU 0x28932a31b0911aab211a0a180453b2a190854b80661d950c842a030348a42448688a09180e003e048) b1aZ)
 (b1aU 0x32a3982a28238b11bb930a8b09119a04c3b29a1084d64c3484226028a0a20e003e027) b1aZ))
 (b1aU 0x1c1a14850d1a115cc99945205c99cd4c480261d590c084cfc8930eac8640267e42987564321033f20bacd32190823390229d950c084f7c0914eca864027be028a765432103df00cc3b2a190822f542a1d58d084116a8950eac682408b542a87563410245aa0ab4d39a10822b502a55d88410d10a0952aec4280688502a95762143044280cc3b291a0822711261d948c5011388530eca4620889c419875623410446124c3ab118a022308a61d588c4111184350eca6482076a44a8765321403b521543b2990821da90625d94c9040d730912eca642806b982897653210435cc0cc3b2a190821c51261d950c4810e28530eca8620487141910ca1480e003e3c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x31b8a930a8b23a1b1aa1ba01a910833cc289a1053f086619d440d0aa1243902c03085088c0a10e803e048) b1aZ)
 (b1aU 0x1901149d8114d1949d514d9c4c8c84380c44844a40c40e003e007) b1aZ)
 (b1aU 0xeac708c4eaa6e8c2ac42703084e28640130eca28640bfc4298756143205fe11543b2a09902fe90aa1d5904c817f44514eca86240bf9428a756431205fc91701920a20c20e003e0c6) (b1aN b1aZ
 (b1aU 0x55909d518d459891054c90c4c02a559c4900e54a0512eca642812d1828976542103974c0c4bab1209849448b10c84890d11480e003e087) b1aZ)))
 (b1aU 0xd189d594dd145d9104a1c8dda151848c02619d490c40c9b2130cea8462064d8859a6821043322c04c3b29218819354261d9508c40c9a90b2d504208664540987654210329e884c3b29208194f422619d490c408e92130cea8462047488987652431023a284c3b2a118811d12225d58c8500b552112eac462805aa8889576321402d52844abb118a016a92225d59084c0c732112eac48260639888975621340318c244abb2109818e542255d8904c0c729112aec4268063144c48c04910e003e2c5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1c10d8150d9054991d1495d8544884c280c44844c21481e003e007) b1aZ)
 (b1aU 0x4625705160456127417424361323509a6754301271f024c3b2a190841f21261d94d040a1090350cea64802ff224a9765243105ccc25228a0d05440e003e0a6) b1aZ)
 (b1aU 0x5460541064756457287184323581233206a985432106ecf04c3b2a19082d27065d9610c841ba38130cea82640c69a885796403126e4d03d4b2a1908370606a1d94508c18d2e14b2ec08264dc9608a695341206e0a0d4b3a918a035639225d94c9041ab1c530eca86420d10e06a9854321061060e21a092418124803e1a6) (b1aN b1aZ
 (b1aU 0x302902a012a2b0ba919a30a1990844b3aa18814ed10625d590480e5c84330cea804633424179865201349d4c0bc4b2810a1ce830708508908c095416403e0a7) b1aZ))
 (b1aU 0x7365671540564250842166474522133076598431204ca423b2cc2190826520959e60c8500c9448acf306482064a226578923140324a232bc491a081925099d624850c0fb190ceb12462807e0c467589234103f0613b2cc092181f62c1d9660c8500fc148ecb30648207e0a2ca14a1c006103e185) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x40ec0280a4e88ca8a6a826426180a82481610a90b10d003e008) b1aZ)
 (b1aU 0x1b22a3932a322a8b122b1089980453b2a1900cb460720c90644a20a20e003e027) b1aZ)
 (b1aU 0xa300ec2a6a8c8650e2a6c5048e86c42130eca86402ee441987564320177210cc3ab1920835eb4261d58c9041b0582f0cb406843062c098765324106bd584c3b299208360a85e1a940d0860c5412f0ca6028504a81987654023165520cc3ab20118b2a88625d940490e033032f0ca40286fb0c197856201437d850e08a212118116803e1c6) (b1aN b1aZ
 (b1aU 0xae68c402ec08aca8eac28ec2246846130eca8642127650659a743021a47204c2b381920cdd8426159cc4902608a112cea6482122a908976532410a39284c3b29a1085184c2c44226028a0a20e003e0e7) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLRL : E19B.Tree :=
  b1aN b1aTLLRLL (b1aU 0x853071246924756364318726745436153102089756243101c78844bab211880e3c2225d590c84071e0912eac864203870197865432101bf804c3b28a1900dd8c261d9504c806ec5130eca862403762489756432101b71043b52821908bd8421da9500c845ec110ed4a860422f60498765421301b2a84c3b2920980d952261d94850c06ca88f50ac8642035d4087596421031aa8843acb120818d54221d6588500c6aa090eb2c4206834d0285697421031864842b4b920818c322215a5c8500c619094ed0a0864221450a76854032110a2453b42a18108851121965d0840c5c8610cb2e482062e428865972140317212432cb9081a0a708a9d6590840c636214eb2c4820631b08a75962140318d82532cba10818728c29965c9040c394514cb2e428061ca24875a64210311ca843ad31208188e5221d6988500c47288b08d006103e4e4) b1aTLLRLR

set_option maxRecDepth 100000 in
private def b1aTLLRRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x4a86eca8ca4ec6ae6c26a48268420130eca6482141d48576a904123a62a044b3aa190852c50b11301510940c20e003e067) b1aZ)
 (b1aU 0x3203893809b01323a0b12a29a990983c4b2918a0363209e25948c411b19030ed2a64280d8c4287695321046c620c3b2ca18902eb08a1d9650c4097584352eca86240ffb02a9765431027fd80c3b4a9920831290a1da54c900589482f12ca46820c49827896523401624c0e08a20ac0b40c403e186) b1aZ)
 (b1aU 0x159c51d84d58c0a05d50921550cc9084261d950c8415dc034d30a86240ae520986572143056e80c90890c09120e103e066) (b1aN (b1aN b1aZ
 (b1aU 0x82981932a0b31232a1a1084c3ab2009954688625d94104caa3283822884848c4c09681a803e048) b1aZ)
 (b1aU 0x45775468545061423467263123321098675031249a1582cb5382091ccaa8300d10904c212216203e047) b1aZ))
 (b1aU 0x706541045261876473038154367354321209687532401382514b43a992081c1286a5a150c8410e9410f2ca8624086c82879654310243640c3b4aa189017310a1da550c408b98832ecb06428048c22976583210424610cc33aa1900920e0a619d50c84090702ecb308642086380a87653214038581543b2990821c2c0661d950c8410b56112cea68420852a2896753420142950acb5380921a12a821a9d4c5081085050d4ea6280484281867954132037121433caa09811b89069d960c4901074454ecb06240883a21789652341026cc13c4b291a009366061699c84d008a1450b4ce42608450a1c11440b40c403e385) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1a8bb2a23b28ab0b99a2a10991004c3ab1a09054151165aa0804d29fa8120a18322508920c08e003e048) b1aZ)
 (b1aU 0xca8ce84ac850ae2a86ae648c42e64220130cea862411ea4298675431028f520c4bb2909a047660a25d9484c123b30312cea426811b94289675213048dca0f20911141420e003e0c6) b1aZ)
 (b1aU 0x5263760345475235761762441321078956243107ae30d4c32a19083d518259e15084c1b78852ed0a84206d544198756431026da10bcc32a1900b9a605e615890c057a242f12ca84602ba0c198765432015c430e04a11241a82a203e126) (b1aN b1aZ
 (b1aU 0x3a0132282a131b98b2bab09198a044b3a90a1850e89348544850c04910e003e027) b1aZ)))
 (b1aU 0x2ed08a6ac862f10e4c6902eca6ca8a86440210eb2c842064451087596241032228443acb10a019114121d6588410c88a050cb2e8420642430865972410321214432cb90a019090921965c8410c848454eb2c8420644310a7596241032218453acb10a01910c129d6588410c886054cb2e8420642230a65972410321114532cb90a019088929965c8410c844450eb4c8420643150875a624103218a443ad310a0190c5121d6988410c86285b00d006103e284) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xcea2406acca8ee6c8ce4a868624420cf12a264094ac2298675431209592144bb289a1050a48b405406108c0c20e103e067) b1aZ)
 (b1aU 0x23a90b289c300a93b22aa1b91bb01a1084c3b2a1810c5509261d950c8062a84530eca46820f3a24987652314079d1144b3a91a08458512259d48c5022c28512eca648211592489765321408ac91640b00c41440e103e106) b1aZ)
 (b1aU 0x7513065401575146563246324312079856321046a610e04a21221311c103e026) (b1aN b1aZ
 (b1aU 0x5633072560716252645341244310a9865043129d140d4b42821894e690708521910c08a20e203e047) b1aZ))
 (b1aU 0x7214657045268138545642376134573012098576143204de484c2bb2099026f222615d90c481379092eb0c842069cb1097586241034e5844bac310a01a72c1261d95084c13f5a130eca482609fac898765214304fd6253c32a190827cb021965cc8411315210cb2e4620898a8886597213044c542432cba1081a569421965c9040d2b4910cb2e4280695a4486597210344652133acc190821903419d6608c410c8190ceb3042608640c4c41500d106103e285) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc8e68ac6caa48c4e6ac224462801a2211301460510940e003e008) b1aZ)
 (b1aU 0x72640654356438126675723152314059a780321495ac04c3b2992084aa64328422602510940e003e047) b1aZ)
 (b1aU 0x2b83289823ab09a8b42392b421921909044bab18a103c2b2225d58850c1e2582f0cb460843022c089765314207855444bb290a183c4a85e1a94c10860454150eca0862501a81a87650413275520d43ab020993aa88661d584d081e13a130eac24860f11c18765a03421810e04c3b289a103c26c261d94490c1e23430ed4a06843021a08a7654031280cc0c53b2a00993aa50629d59004c9d52430f2ca42068c28c1879562103461450e10a112123130203e286) (b1aN b1aZ
 (b1aU 0x103219329a1aa9238a28a189044bab19200d10c0702510911185611a403e027) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLRRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc8e24ca8668eaa28eca268c6a2440134aec8264122e01987653241092aa0ab45381a10d35502a1d5848d0246a0330cea862054cc41987653041292d40c533aa081948250641424644940c40e003e0e7) b1aZ)
 (b1aU 0xc8a2e6ae2c0eca248ac68b06e4648420d530a8642113e20987652143088700d04920c09240e103e046) b1aZ)
 (b1aU 0x604157458718545076128438326233210a87654123063710b54c2a190831988261d94850c18bc0330cea80264c5441986754023155a10cc3b2a1908312a92a1d95048c188542b2d4e24068c3aa0a78652340161940d43ab09a012ae8866a1950c409853034d2ea40628c20c197a563102455450d04910c092816803e1a6) (b1aN (b1aN b1aZ
 (b1aU 0xe2acc6a80c6aac668ca8608424421902c0421608a40a40e203e008) b1aZ)
 (b1aU 0x10194dc1948d195185d9091cc484c94241444642a40c40e003e007) b1aZ))
 (b1aU 0x11d59cc095200a1055d90dd51958c84c842619d50c480d988530cae862406cc2287965432102b5c13b2cc21908254e021e594c9004ac6890f2ca8640255b427685a4302149da043cab19200958c921e5590c804ab644ed14a8604293b209876543210495814c3b2a1900a46c065e19508c40f450530eca486208fa42987562431047d113cc32921881e860a25d9508c411f28512eac846208f922c21422420e103e245) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc40c88a4c0c626a4a826a8462184281484890b091096403e008) b1aZ)
 (b1aU 0x41581951d4805d918d1d4d510c8c84280c44844c21480e103e007) b1aZ)
 (b1aU 0x148118dd6014dd4919c58d51c50c8421e558c9005eb690ed0b460842f434098765241307898144bab11a00bd6b41e19680d085e85812f0ca84260f1282976854320164520e04a21222311a103e0e6) (b1aN b1aZ
 (b1aU 0x150d5c5a091d59459c4d0c944c908026959c508c28cc0330eca864212eb429876543210979a0c3b54a18094fed0261d9484d027a60350eca0264935241a87650132492d10c4bb29018a4d250694482888a20c80e003e107) b1aZ)))
 (b1aU 0x219d50d51d9d0ca1950555849c509e04c80261d94c9040c288930eca6428061442987563241030a124c3ab190a018508aa1d948d040c248950eca4628061242a87562341030912543ab118a018488a29d94c9040d330914eca64280699829876543210260a24c3b2a189013050a61d590c8409824930eac862404c122e03241440e003e1c5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x65462571457626327351425632141009876520314a7920c4bb28118a53c50790482888a40c40e003e047) b1aZ)
 (b1aU 0xa92ab399009b39aa290a1a10a04bb42a1908464681ea5950c049d4302d4eb284620bc12487a59241305e051621a21311a128803e086) b1aZ)
 (b1aU 0xd951d421d904114a05cd8c94558488d0261d9508c41cbd2130eca84620e7e8275a691043271b4044b2b881a134384261d9508c41b992112cea48260c9a90896754213061d4444bb2920982ca94261d95084c1df46130eca46280ef2289867524130758c8548848c04910e003e166) (b1aN b1aZ
 (b1aU 0x18480d85404d599150d49914c884390484884a40a40e103e007) b1aZ))
 (b1aU 0x38aa319c3b139b2a302192a91a323a810884c2bb0a19027b242615d904c813d91130aec862409ec8476589321044ad183b2c4918822568a1d962484c112b448ceb30642089595067598231044aca433acc10982256511d9660c8411281a0ecb3046208940c876598213044a06233ac4990822502c19d6248c41128150ceb1242608940a4c81481c106103e1e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x301a2b9018ab8b32b8bb18a2919204c3ab1a09054b912166988104ea4c8148980a82460610a40e003e048) b1aZ)
 (b1aU 0x8605424368717365035715643542120986753214096cd44c33aa18904b068a5da1500c4a5734130eca462812d9709876534120960b14bc32821894ae583015049211216222103e0c7) b1aZ)
 (b1aU 0x63406714052465124561572213430987653421073e184c3b2a190839f0a2255d8c4901c84a112aec26480e4248986573124084d184c32b899204268a26195c84d021444912cae84260f29908965724130794c4682a88c04910e003e126) (b1aN b1aZ
 (b1aU 0x31a398ab3a2b12893a33b1a891218044b3a9a10851c892a2422602a40c40e003e027) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLLRR : E19B.Tree :=
  b1aN b1aTLLRRL (b1aU 0xace6484608eac6ec8a084cecaea862240d0b2e4280633d04685972104319e8132c4b90a018cf2119625c8410c67904aed14028461ec245768a012430f611542cb90a018cec12a165c8410c676054b12e4280633a84a58972104319d414bb4500a1187a8925da280490c3d444d2b50208461e944695a8102430f4a132cd40821187a311966a04090c3d185940d406103e204) b1aTLLRRR

set_option maxRecDepth 100000 in
private def b1aTLLR : E19B.Tree :=
  b1aN b1aTLLRL (b1aU 0x82a130ec650ea2c6e4c8b0c8642ea86464a8020d52b0086420fe506a9584032107f24354ac2181083f911aa5610c8041fc84f52ac8642015e4086597421030ab08432cb920818558221965c8500c2ac090cb2e4208615602a69580432107ea8534ac2019083f5229a5610c0841fa894d2b0864020fd42a7956432100aea0342cba1081855441a165c9040c2aa10d0b2e428061550468597210430aa8154b2c0219083f342a596100c841f99152cb0860420fcc4a96584320107e6154bab219080573019625d0840c2a920cb12e482061548865897214030aa4232c4b90821855209d96a10840c298a0ecb504820614c48765a8214030a6223b2d410821853109d96290840c28860ecb1448206144287658a214030a2123b2c51082185108a596a10840c274a12cb504820613a48965a82140309d224b2d41082184e909a56a10840c272a0d2b504820613948695a82140309ca234ad41082184e509966a10840c271a0cb35048206138c8659a82140309c6232cd41082184e309d006103e5e3) b1aTLLRR

set_option maxRecDepth 100000 in
private def b1aTLL : E19B.Tree :=
  b1aN b1aTLLL (b1aU 0x5421098763643a92732685056437435887611207a95614320077283d4ab2099003b921ea5590c4801dc88f52ac864200ee427a95643210087203d4b28a19003b8c1ea59504c801dc50f52ca862400ee247a96543210077113d4b2a1908043881d96610840c15c20ecb30482060ae087659821403057023b2cc1082182b80a9e55850c801daa14f2ac826400ed48a795643120076a253cab2190803b50a9e5590c84021a814f2ca286400ed30a7965413200769453cb2a189003b4929e5950c8401da454f2ca8642010d2067598421030568833acc1208182b4219d6608500c15a08ceb30420860ad02a9756143200766854bab2099003b322a5d590c4801d98952eac864200ecc2a9756432100866054bb28a19003b2c2a5d9504c801d95152eca862400eca4a9765432100765154bb2a190804328195e610840c15920caf30482060ac8865798214030564232bcc1082182b209d96a10840c208a0ecb504820610448765a821403082223b2d410821841109d96290840c20860ecb1448206104287658a21403082123b2c51082184108a196a50840c104a10cb524820608248865a92140304122432d49082182090a196690840c104610cb3448206082288659a2140304112432cd10821820889a16a50840c102a0d0b524820608148685a921403040a2342d490821820509a16690840c10260d0b3448206081286859a2140304092342cd10821820489962a50840c101a0cb15248206080c8658a9214030406232c5490821820309962690840c10160cb13448206080a86589a214030405232c4d10821820289c086103e943) b1aTLLR

set_option maxRecDepth 100000 in
private def b1aTLRLLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x151981141505d9508d1dd88c48cc84300d02920c11440e203e007) b1aZ)
 (b1aU 0x153462576543125724615632431008a765430217a3024c3b29218841ea1261d94904c20750530cae48620ff2248976524310738c2522921121a08e003e0a6) b1aZ)
 (b1aU 0x1d590d951d0a0d9550c94d884d1c58844029a56090c04c5a854d2b04862062d41a69582431052ea0534c29218098b48a9a61490c40c5a434d30a48620a5d20897652134052a8144bb29098229540659e14c4901468852cf0a62408a3441967583124051a114b3ac1890228d085e619504c8149304f30ca82604a49818a67532140510a14533a990822885062995cc85014424514cae64208a2121c09241842e003e245) (b1aN (b1aN b1aZ
 (b1aU 0xe26a46a8c06ecace6a8a808422461902c04215485406406203e008) b1aZ)
 (b1aU 0x82ecaa6c4cae6a268c4e708642840112eca864212ee28897653421096b10bacb5120984a78826959d048c24cc0330eca684212ed30987654321096a90abcb5210984a7482a559c508c24ca0330eac8640322421987562041392d10c4bab01209c9648641444684a40c40e003e167) b1aZ))
 (b1aU 0xe090a40a88a6e4d0c0702a468eeca46242150eac486025e4c2a9658243103d660543b29218097928aa5a1490c40f59410f2ca426807a48287965214033ce40cc33aa091817510a6195d048c0ba84552eca246807930298756423103c4e24c3ab219009e070a1d9690c084ef38130eca84620789a498765432013c0d143b52a18109de681ea194c8500ee304f52ca86402739819a76523140374a14d3ab118a01ba48a1e595048c0a01850f2ac82460500a2c094414426103e2a5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x8ca0c2aec8a6a82a288c6264644014a242442490884c80e003e008) b1aZ)
 (b1aU 0xa8c28c4aca2668c46aa426420810af2c0284719484a7596104238c982622aa0b20d006103e046) b1aZ)
 (b1aU 0x2ca04a0a4c8c2a908a6e84728642612d0ae46802ebc21a86573241075d114c3b2a19083a86921da950c085ca34152cae48620c6922869574230163450e04a21309a0a8803e0c6) (b1aN b1aZ
 (b1aU 0x62473565176417343576537132420098567423109f6c42bd43010a1cf96026195c90c427daa0af14c402873e54089765234109ecc144b3a992084f650b11301520920920e003e0c7) b1aZ)))
 (b1aU 0x24339a9102a31b8c3b29baa1332a198ba081053cab0a1900e15429e55904c8070a914f2ac8624038544a7956432101c2a13d432a19080f15021969d0840c69a210cb4e4820634d08865a7214031a682432d3908218d340a9da1410c844e8a14ed0a8064227448a76854302113a2253b42a190089d10a1969d0840c538610cb4e4820629c28865a72140314e12432d3908218a708a1e55850c80706a10f2ac826403834887956431201c1a243cab219080e0d0a6a1950c840786812cb4e8420634b10965a7241031a5844b2d390a018d2c125969c8410c696052ed0a08642272509768540321139244bb42a181089c9125da150c8044e4852cb4e8420629a30965a72410314d144b2d390a018a68925969c8410c534450eb4c842063b950875a6241031dca443ad310a018ee5121d6988410c772850ad4e84206288d0856a7241031446442b5390a018a231215a9c8410c51185a04d006103e544) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1a0581500d59c8d519d491ccd08484300d10908c21210e103e007) b1aZ)
 (b1aU 0x756340635440536187262457475122130986752431072ec82cd340811a4576022595c090c59ea2130eca84620fbc9089675241307e54844bb2990a03be8c2619d4904c22832130cea842610f18898765241305aca8648848c04910e003e126) b1aZ)
 (b1aU 0xc02a0e46aa4ce88c6af0e24a3088642610ed2a86402cbc41876594320165e10e10a11211c086203e046) (b1aN (b1aN b1aZ
 (b1aU 0x543167161764523464204533210d0150180a48444640920e103e009) b1aZ)
 (b1aU 0x85404551076471625367635213223408a765431029bcc0cc3b2a18814cc50710d02910c11480e003e047) b1aZ))
 (b1aU 0x1004d61da1d4dd50c994d211958509c8480261d950c4813ac4930eca864209d6226587a432104e710453b2a181096b81229d950c804b5c0530cea864029c58498675430214e2c12c53480a1926f602a1d950c84135a5130eca8624099d2498765432104ce912b43d21908263482a595c4810c8ea0952cae2480647502987654231048a424c3b2a109824520a61d950840d1190330ace648208f424985673214047a114c2b3a1081a19086a195c8d040e444950cae46280722229a76523410250c24d3b2918a012860a2595c8d0412c24912cae46280961228a0d05440e003e345) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x2ec4c840a2ae4268ca482866140a54450660a112418103e008) b1aZ)
 (b1aU 0x10656301850455374854743643221209876534021925513c2d31098248ca8300d02848c40b08c803e047) b1aZ)
 (b1aU 0x260eace0ca2408ab08c68aee46884624112eca48620ffca8a8765231407f650cc2d3201893f52825e194900c5f690330cea48062dc441987651403258610d4bb2a11883feac261d94c8501fd542f0b4c08624fd2a0a7865420317d940d433aa1018b70906a1d95040c961442f52ca42680c298187a562103453c50e04a20c20b20c203e1c6) (b1aN b1aZ
 (b1aU 0x581d04949909d459cd4d150c8c4261d94904c28b59112eac46281442c17865a30421a1160543b29a0814eaa06a1d944c10a6c48350eac26085282218976510342a34a0cc3b292180cc630701508921191821a203e107) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRLLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x558d19c61544d9d508cdd194810c841da6150c48298608ed30a864214bb0278695231409f14243cb2990a04f8513205808428a0980e203e087) b1aZ)
 (b1aU 0x18105d5d50d14dc999454d060d88c8480261d94c9005d3c4530eca64820e9e216587a4231089710453b2a1900b8980a29d950c841c4c0330eca64821045249876532401842914c3b2992084214855a5e88d04224a4152ace46208b5502a9567231405aa80cc3ab190a044708a61d58c84122384330eac82460f8a2298756412037c510c4bb2909a030260a25d9484c118130312eac426810d922897562130486c90c888a0d21420e003e266) b1aZ)
 (b1aU 0xca2ce60502b0a84a86c2ce8a868642410ed2a86402be44187659432015ee10c4bb2921882ead21e61588d04171682ed0b480624b6340985761203458580c3cb2a11882eab41e2558c904171582f0cb408624b62c0958762103458540c32cb90821ab6906195e48410d52442d0b2e42086ab141658971204355860e04a21220d206203e1c6) (b1aN (b1aN b1aZ
 (b1aU 0xab22b21b92a02b098b2290189a104c3b2a190853e941da254c4902a4161a02a04216506106406203e048) b1aZ)
 (b1aU 0x4207456056146372643451253310a6875314209a140d33c289a104d090702521921121810e203e047) b1aZ))
 (b1aU 0xe02ca84d0a86aec65082cf0eab08646420112eca860428262489765432014131144bb2a1908209885961e90c84119c4114eca86042636048a7654320131b01453b2a190818d80661d950c08504a4930eca8640282522987654321041290ab43d21908233482a1d950c084c6a0950eca8640263502a87654321031a80cc32b992082310926195cc85011884530cae642088c4219876543210445424c3b2a1890222a0a61d950c4091150330eca86420862249876543120431114c3b2a188121888625d950c8411130912eca86240889828976543102444c0c4bb2a190821849225d950c4810c24512eca8620486121911141a40e003e3a5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x6ea8a8c6ea4c8e46aac22442860191211301320520920e003e008) b1aZ)
 (b1aU 0x6570521760531524673462344310a68753420190140d33c2a1900c8090690c90890c09120e203e047) b1aZ)
 (b1aU 0x920318c3bb29a93b1b228c2492a190843b2ca1900bdd085e61944c901b7650f2d0a24680dbb2469875132406a990bb4c2a1098346c8261d95084c17e602f12ca62480dbab076985213406dd52344ba98920354a85e5a14904c1a35412f0ca48260bf28178695321406dd383b44a918a036e9a1a1e54c8501aa4c2f30ca42860d1a6097685214305f920cc3b2a190832e88625d9450c817b2430f2ca82640bd8a187695431205ec30e02a21222221c203e286) (b1aN b1aZ
 (b1aU 0x840c548d95995059150d084225d94490c288a0530eac2460945d01a86752134097d2144bab0992049e48b024888e0c41509c403e087) b1aZ)))
 (b1aU 0x5068476045374561374453273251321087965431202ca4143cb2a1881165205e5a14c9040b188930cea862405844298675431022c220bcb2c192081630926195d0c480b084530cae862045842197586430212bd214bac32180915e9065d5a10c084af4452ead08602457a2179586340212b8a13cac31a00915c505e55a0d0084ae244f2ad06802457121c11441c20f003e205) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x313988ba12b3210b2a29aa190984c3b2a190853b08740540610990d10d003e027) b1aZ)
 (b1aU 0x61534770416536514672476554320321078695120437f2123c34a89201bf908a25d9490c422b60912eca4826115b02897652410389180cbc32a118838c8925e195084c1c6444d2f0a46820b794469785231405bca1640b00a40940e103e126) b1aZ)
 (b1aU 0x281301ab0ba29329a339b922a1890843b4aa190836f10a1da550c805b788330eac86420dac2298756432016d610cc3ab1920835ec0a61d58c9005af60330eac46820d6a2298756234016b510bc4ab19208366609e2558c9005b3302f12ac46820d88a278956234016c450e08a212116816803e186) (b1aN b1aZ
 (b1aU 0x2839032aa1301b09322a189a11884b3c2a0901cf110661d590840e5b84330cea840273430178965012439ccc0c33ca90821cce30708504910a912116803e0a7) b1aZ))
 (b1aU 0x3a0192b42ba1021a8ab2132bb21899082c33ca1081a67241619e49040d33910d0af28042694c5068579042134a6242c33d08121a2d109e996010c84fc860f4cb0806427e4286857a3201440518342bd1180a2028a1a55e8c8410cc2a0d2af44620866148e08b00d106103e165) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa0a80a86cc8aec4248ac6428246180a80c888a0cc1420e003e008) b1aZ)
 (b1aU 0xb932b300ab811a32a32121a909833c4a89a014b110702508920d415086203e027) b1aZ)
 (b1aU 0x630257052573404152764346413120a8756234017426154b2c211884213021e594c8501a89050f2ca86204d7c8198675241306ba214c32b920982e908aa1d94850c1e060550cea42860fa142968754123065061608a20a11309a803e126) (b1aN b1aZ
 (b1aU 0x14d85d509a11cc55915c4d15084c80229d950c8427bc0330eac6824149d44a875634120a4aa0acb541009a523502a1d948d0423fa0330cea2860548441987654321092cc0d433a8109a48250641430644a11240e003e107) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRLL : E19B.Tree :=
  b1aN b1aTLRLLL (b1aU 0x8045367320564803487541269843563721210987564312010e624c3ab2190808730aa59610c8405c98130eca8624021ca4987654321010e5154b42a19080b92821e594c90405b9090f2ca642802dc82978654310214a40cbb4291a080711125da148c500388852ecb0468201c42497658231400e21144bb29a100868e1225d94d008434704ecb30864202d380a87652341011982543b2918a008cc0a255d8d04084f59130cea864022cac49867543021165612cbb5082190b0b022559cd04084f55130cae864022caa49865743021165512cbd3082190b0a829e1948d040575094f0ca462802ba82a78652410315940d3b4291a080aa9129da148c500554854ecb0468202aa24a7658231401551144bb2a118808261225d95084c04130530eca864202a0c49876543120150614c3ab219080a829261d590c480541458428416103e4e4) b1aTLRLLR

set_option maxRecDepth 100000 in
private def b1aTLRLRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1589805411a14990dd49c90d04cc84300d02910c11480e103e007) b1aZ)
 (b1aU 0x3a3142039b3020a9ba28abb2b0b89919044abb01218b3f442255d8810c59fa1130cea64820f843098675234107c2144c3ab1a09030e94261d590c4818749112cae84260fd23089657241307e91444b2ba10982d86422595c904c16c31130eac682410f1509875643120878a4682888c04910e003e186) b1aZ)
 (b1aU 0x564175447082160371582465643232109857621430552c0d32cc10a182a760261d94d084152a032f0ca86420a9481a765843210544e153b2ca18812a07029da150c481513494ed2a86024a81a0798652143053cc0c44844c414426103e126) (b1aN (b1aN b1aZ
 (b1aU 0x2bbb22931a0b2992091099aa0044bb29a108544912619d50c842a2309a42a44226028a0980e003e048) b1aZ)
 (b1aU 0x3238928b1180aa212a9b29a11884c33a8901a4d18065da15004ca6788330cea80265204217a8651302498cc0c54ba81a094c230682488604a912816803e0a7) b1aZ))
 (b1aU 0x562180517302153675467432365432109876532410316224c3b2990a018b10aa1d948d040c548950eca4628062a428a76532410418c2453b2990a020c60a61d950c840e628930eca8624073142e41241440e103e105) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x204cc2e0a48ca4a88aa866426180a82421610a90b10d003e008) b1aZ)
 (b1aU 0x7046356054354747671524671521221306a9584231070320b54ac2118847b901aa61508c41c0c42d530a846211ee2098765432108f300cc3b2891a046b10661d5848d023584350eca682411aa41a8756341208d510d10910c11411e003e126) b1aZ)
 (b1aU 0xc6a8a0c8204a830e4a84c2ca42686130eca68420b8490986573214071d484c32b89218390a12615d9084c1ca4a112eac82460f41908975623140794c4628a88c04910e003e0c6) (b1aN b1aZ
 (b1aU 0x19d05900d61c50c9dd505955080c4c81e2594904c24762112eca8426140a5089765231409fd2444b3a921884f88c3405408426a06106403e087) b1aZ)))
 (b1aU 0xc1219e1d80d50950da15891d094c98dd448425e1948d040839092f0ca4628041c82978652310420e40cbb4291a081071125da148c500838852ed0a4620841c41976582341020e124bb2c118a010708a5d9608c4108384350eca4682042b04a87652314021581543b29188210ac069e1948d040875094f0ca4628043a82a78652310421d40d3b4291a0810e9129da148c500874854ed0a4620843a41a76582341021d1253b2c118a010e88a9d9608c41087443842841e003e2a4) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1815151cd0995cdcd5185d6104c8480242450850c85410e003e007) b1aZ)
 (b1aU 0x201ab81bb02a1aba20b2b2a1108918453b2a190842d80661d588c4120f84350eca6402907a418a765431027a4c0d44920c89440e003e086) b1aZ)
 (b1aU 0x14189c190d581521c4915188951c4c84c225d580508da090912cae02846cf424a9756104236814254b2b88211b3c89229d588500da630914cae42068d29828a56721304690a2642a20c20908e003e0e6) (b1aN b1aZ
 (b1aU 0x1414d9141c4d0d989114c508c84304504905141980e103e007) b1aZ))
 (b1aU 0x100ae284c86ae486ecaad02c2e68a646240114eca86042746048a765432013a301453b2a19081d180661d950c08535a8930eca864029ad4298765432104d6a0acb5408219279502a559c8410d09a0952ace4280684d02a95672143042680cc33a92188249112619d4904c12488530cea48206924419875623410432124c3ab118a021908a61d588c4110c84350eca8462076a84a8765421303b541543b2a10819daa0625d948d0410e30912eca46280871828976523104438c0cd33a9920813c512699d4c85009e28534cea642084f141910ca1280e003e325) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc6408a8ae702a22c6c48628a6440188641448508940c08e003e008) b1aZ)
 (b1aU 0x5c184094c9951499d9448d10c4310d04920c09241c103e007) b1aZ)
 (b1aU 0x76024545605624526153743713321098765432107326154b2c2190840f3021e59448d01b490530cea24860d3c4298675124036c620cc32b892182f508aa1d950c481e260514eca62480fa14287a653124062061604a10a41341a103e126) (b1aN b1aZ
 (b1aU 0x150c1518119d94c55d8c9484c490321521908a40c40e003e007) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRLRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1403106245642554365342109865714320a2e114c32b8a181517086a19d504c828b48550cea8260545a418a76543120a2cc1453b2a1881516607025089a0c415416403e0c7) b1aZ)
 (b1aU 0x30ba9900b3923b28c21a9bb1b92a019084c3b2a1810c4109261d950c8062084530eca86421104219876532410791124c3b2990a03c888a61d94c8411e444312cea64821129448967532140894a144b3a9908244a50625d948d0422424912eca4628112122897652310489090e40b00c21480e803e186) b1aZ)
 (b1aU 0xc2e08ac26e4ceca404a828ca4866210ed2a86420c044298765243105a5814bc32a11882d2a0969da04c90164244af4d062480b20a2576984312055031621a21221221c103e0c6) (b1aN (b1aN b1aZ
 (b1aU 0xc0a88e6aa68c68cca28ac2642440121220c22642a40a40e003e008) b1aZ)
 (b1aU 0x3832992a43231aa89339a293a0899004d2b3a09184d7806a559c508c26ba0330eca862052242198765204139a920c4bb281209cd450641444644a40c40e003e0a7) b1aZ))
 (b1aU 0x228bb032a0b2a1a1b80b9aba191910843cb2a188119520661d950c840fd8c3530ca8642094c6097685321402c2213cb429900a157105e59608d040b08492ecb04620855c21a97654310240180cc2b3920819e0886255d90804cf028330aec862048e861c21421621a203e165) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x4c0c402a68ca8eace8a826624180a824888a0c05321c203e008) b1aZ)
 (b1aU 0x2b038a13238229b28b38aa9b1909920452bb10a18485806a15d8490c242a0330eca8620521c81a87652403190520c53b2a1018c8250621424644a40c40e003e0a7) b1aZ)
 (b1aU 0x281323a9c43990ab233a9a3a930a190843cb2990a0354e09d96290c805e67010ed2a64820d53447685a43021799a04c33a99208352c9261d94c8501a9644ed30a86420d3320987654321063d80e10a11212210e103e106) (b1aN b1aZ
 (b1aU 0x59584d5c1848d14d0c9590c8944390482888a40c40e103e007) b1aZ)))
 (b1aU 0x42567064536589321715417348564213200a87654321033ea4543b29a090199512a1d94d0840cca84ad34e8642064540a9576120432ee8254abb0920197740a61d94c9040c088930eca6428060442987653421033da84c3b2a1890198d1261d950c840cc6850d34e684206434089576210432ed8244abb10a01976c0aa1d948d040c048950eca46280602428a76543210368c2453b2a18901b460a29d950c408d730330eca86420521449876543120290a14c3b2a188113c50661d590c8409424930eac862404a122c43241440e003e305) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1dd8150d855115cc4d15950c8c5848301510911111109e003e007) b1aZ)
 (b1aU 0x1328a4280a33a09bb239a2c39b29811084c3b2a1810c5b09261d950c8062d8450f2ca6820518b2487965340128c59154bb2a190845ec8261d950c8422c60930eca8624116302987654310289580cb43aa11882de8925a1d5084c16f444d2f0a48620b792469785241305bc91640b00a40a40e103e186) b1aZ)
 (b1aU 0x71605435218677685638418543342120976852143075e30d4c32a18903b71821da5484c11da88330cae64208bdc21986752301475580cc3b2a11882f271261d94c90417a3830ecb486042e11c079865201346e0c0cc3b2992083625c261d9508c41ad2c930eca64820d3961a68751304267cb03c34a9009a324506255d8804d1602430cf2a40268c50c1865971023455830e04a112415424203e226) (b1aN b1aZ
 (b1aU 0x56416048370545726235716513223409875643120981424c32b9a0904f4892a2490850c04910e003e047) b1aZ))
 (b1aU 0x480ad0c068ae0eac28ea68a4c68ce42642130eca8624092c829867543120496214c32ba189024b08aa1d9504c812550550cea8264092a42a86574132049511453b28a19024a60a299d450c812528514cae2864092922c21421820e103e125) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xe80ac628ac40ca6c68a862442180684490889089a82a803e008) b1aZ)
 (b1aU 0xc2e40c2ce48ac048aae868a6462130eca864212fc61a986541320976304bb42989024b91066195d0840e5884330cea4802728301985760213492090c32cb9081a48018704504920a91211c803e0e7) b1aZ)
 (b1aU 0x17547264340358167436561355402312067985143027f18833cc2a09813f8c221e59450c0a0e2a10f2ca82605071488796543102818a23cb42990824224c1e5a148c4121125112eca28604e48d0897654130272464640b010895206103e126) (b1aN b1aZ
 (b1aU 0x5673820746054675454174651231230659a743021a572044bb299208528942c84226028a0a20e003e047) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRLR : E19B.Tree :=
  b1aN b1aTLRLRL (b1aU 0x108064ac0a6ce90c864ea04cf06a86eac822410eb2c8420632d1087596241031968443acb10a018cb41215e590840c659210af2c4820632c88857962140319642432cba10818770c21965c9040c3b8510cb2e428061dc24a7596421031958853acb120818cac229d6588500c656094af2c8420632a90a5796241031954452bcb10a018caa129965d0840c3b4614cb2e482061da28a6597214030ed1243ad3210818905421d6989040c482910eb4c4280624144857a6421031206842bd31208189032215e988500c48189908d006103e304) b1aTLRLRR

set_option maxRecDepth 100000 in
private def b1aTLRL : E19B.Tree :=
  b1aN b1aTLRLL (b1aU 0x6e8c4ae0ca486640cb0e50c88eaca86422152b0e860420dc84a95874320106e4154ac3a1908037206a615d0c0841b889530ae864020dc42a98574321006e20d4c3aa1810837092a61d50c8041b845530ea864200dc21695874302106d4234ac3a1900836a09a561d0c8401b502d30ae860420da44698574320106d2134c2ba1908036905a61d50c0841b448d30ea864020da22698754321006d10cb2c3a18108366125961d0c8041b3052cb0e864200d981968574302106ca24b42ba190083650a5a15d0c8401b2832d0ea860420d924968754320106c914b43aa1908036487880e803e363) b1aTLRLR

set_option maxRecDepth 100000 in
private def b1aTLRRLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x281a31382302a31ab3a89ab9098912054bb2a1900ce380a2559c8d0426590512cae468214744298765321409f9114c33a891a052c50a98301510940c20e003e0a7) b1aZ)
 (b1aU 0xaa8c650e4a70ec826d0e24ca82e28640130eca48620ec2829867542310761214c32ba19083b088a25d9490c41d830512cea84620ec142896574321076091701921122120e003e0c6) b1aZ)
 (b1aU 0x5268776045346853642287346437513210987653142052a414c3b298a01295206619d4c50814a88530cea62804a5441986573142052a114c32b98a01295086a1d944d0814a50550eca26804a5281a867513420529215433a89a01294906a195c4d0814a44550cae26804a5221c09441841e003e185) (b1aN (b1aN b1aZ
 (b1aU 0x2c46eca0c866c864eaa88a246421902c0308520890910e103e008) b1aZ)
 (b1aU 0x18619d1411d95815c60d0d5c8c9048c1e25944d00a63644ad34e2860531320798651304298d522cb538a0194c4a8300d049051a12818803e087) b1aZ))
 (b1aU 0x1815c481d854d5188e521c558d1209d0c842259d490c410399152cae846027fcc2a9657423103fe60cc32d201909ef3022595c90c410395152cea846027fca2a9675423103fe50cc352a01909ef28261d9504c80f390530eca8260479c8198675413202fa214c33aa098117d1066195d04c80be84530cae826045f421a96754231040d6844b2b921809feb0a2595c90c40ff582f0cb4086427bac0a96574231040d5844b3a921809fea8a259d490c40ff542f0d4a086427baa0a8765143203cd41543b28a1811e6a06a19d450c80be48550cea286045f241a8657143202f9115432b8a18117c88629d950c480eb30514eca86204759819876543210384614c3b2a19009c230661d590c840e114530eac86402708a1c094418416403e445) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x159cd01501851d4519545848c890c15aa5c10c869fb0191211301520520920e003e028) b1aZ)
 (b1aU 0x80257564164573017365432637431421087695432018e620c3b2ca1900c710861965c0850e33482d0b2e402871994165897210438cc60e10a11211d006203e0a6) b1aZ)
 (b1aU 0x1458184d41854c9d51d14c99d0c8842619d50c481c048512eca42680ec98289675213406eca1720911141420e103e066) (b1aN b1aZ
 (b1aU 0xca64e88ac0a88aec8ad02e4262446130eca84621436249587a43102a17104c3ab210984fc88aa1301510940c20e003e067) b1aZ)))
 (b1aU 0xed080ec86a2846eca62f0846c30a864201530ea8604236424a9875432011b21154c3aa19080d9086a595cc90407e64952cae642803f322a9657321041f990bcc351a1080fac819661d0c08473608cb30e8640239b0265987432101cd80b53ac108218dc911a9d608500c6e484d4eb042860372415a796104321c1142d3cb090218e289169e584900c71444b4f2c2486038a21a6578120431b8c2532bc092018dc60a995e0490c06e3034b2ec0286438130a5976210431c49252cbb10a018e248a965d8850c071243a42a40e003e304) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x27561301654851684637537640322109876543201a6a114c3b2a190853508661d9484d025344530eca4260929a21896751234094c9144b3a891824a648720580608a40a40e403e0c7) b1aZ)
 (b1aU 0x3a1aa183ab28398a41bb122929b0b1108610a11211810e103e006) b1aZ)
 (b1aU 0x549159c61c145158c958d9090cc4261d950c8059ac034d2ea46820ca282a67953241065121522921121820e103e066) (b1aN (b1aN b1aZ
 (b1aU 0x543612612253541215344300c4551180a84490608980e003e009) b1aZ)
 (b1aU 0x2812a330239ba293ab0b13a190a0984c3b2a1081ce508661d94d040a7150330cea862053824189765340129c4c0c4b3aa18094e050702502921121940e003e0a7) b1aZ))
 (b1aU 0x2114d018d4195cd095c5945d10499c488c2619d508c40c288930cea84260614429865732410396124c32b990a01cb08aa1d9490c40c250950eca4826061282a85672341039512542b3918a01ca88a29d94c90409830914eca642804c1829a67523410260a24d33a918a013050a2995cc90412e24914cae6428097122e03241240e003e1c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc06a8c4a0a850ce28eaac24684261a1211301460510940e003e008) b1aZ)
 (b1aU 0x19149194551d9d4ca0d159044cc880261d950c8424eb10b34d00468326d808976532410908c84c3b29a1084984c3284226028a0a20e003e087) b1aZ)
 (b1aU 0x8ac068e04aec68ea26a2cec27024648130cae86240ec42298765243106e9414c33aa118837490a61d58850c16330530aec24860b1942896572134054c91701921121120e003e0c6) (b1aN b1aZ
 (b1aU 0x10d9c49951dcc588d44d5084d50022559c904c25490930eca64821419849876532140a10c14c32ba11884fa49311548602a21280e003e087) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRRLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x6c42e08c40a6ce4cac864a8a826420ed30a862054c4229876512340a154144b3a909a050a50b205806088a0980e103e067) b1aZ)
 (b1aU 0x33a98a20b2a03b28993b329bba181190833c4a89021c0d0919e2544900e06844cf12a24861034219867524310791224c33a920983c890a619d49040de448330eca68421121849876534120890c14c3b29a081448606619d48d0421224930cea4628109122986752310484890e80a80c41140f003e186) b1aZ)
 (b1aU 0xa9228bb43b29813aaa18b22191884c3b2a1900b07805e25950c84178650eb34c20648b8320a976523410599813cc329a1082f0ac1e569804c91705414f2ca64820b3282976584320154510d10911189221c103e106) (b1aN (b1aN b1aZ
 (b1aU 0xe2c86cae84ac0a2ec2aa840626841a02a04216606106406203e008) b1aZ)
 (b1aU 0x567110658640246573477543423321098675032149b1582cb5382109cd6a8300d10908c212116103e047) b1aZ))
 (b1aU 0x860aecc0a691286b0ca68a2c4ee64c2442150eca684205b4c2a96582431048a604bc3290a1817f20a9e1950c840e98d14f0ca68420784628a97620143486304bb429892023f10a5da150480d0d8832ecb0624804bc2297865432102d9a13b4ac21188244d02a1d94490c0bf60530eca6842074a7098765432103c1312cd3b010a1a4298299e144c9011f4854cf0a2840686a41a67581324025d1154b3a8a1181ba50a1a5d5048c0dd18530eca862408d062c09441441a103e2a5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x6ca8ac8e6ae42cc8aae62448620192211301310540920e003e008) b1aZ)
 (b1aU 0x3b28a32a38a00bab21b3aa199191083b52c02118c82d02814505088a0c08e203e027) b1aZ)
 (b1aU 0x29031a8213b1b2a3b2a3b929a19088610a112123138103e006) (b1aN b1aZ
 (b1aU 0xc26ae8102c6a90c2acee6848a4642130cea6824146cb0896a704123a32504c3b29810a4a07061d968850c27b38130eca60429341a498765302149b0d0d3b4291820cda68300d08888c414126803e0e7) b1aZ)))
 (b1aU 0x148185dd51c55819cd055d8c94d10c8422559cd0408d098512ace68240684c19a5683402133e6044abb1a0811a128a255d8d0480d094334b0c6804267ca097865421302ca414bc32a1081965206619d4c9040ce8892eb0c8426065c42975864210332e20cc32b9920819d0925d5a1084c0cb8452ead08420665c2179586340212dca13cac31a00916e505e55a0d0084b7244f2ad0680245b92189675340212406144b3a9a0091203062595cd00849014512cae68024480a1c11441c227003e2c5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x3a31b02a1a0b233baa113b0aa909098354c2a190853d88281484882c21481e003e027) b1aZ)
 (b1aU 0x4056165270473127551623562313408a67534012723024533a9a08139180a619d4c90420084930cea6428100422a87654321081d42543b2a189040ea0aa1d94d040a0850312eca46820bb98489765231405dcc1541910ca1280e003e126) b1aZ)
 (b1aU 0x752436804516054137447537581132260986754321072b4232d3c88219393a02259d4d0481c8c5112cea86240e3e249578a4210371b104d3b29a0902dd8122559c8c5016590930eca86240af4249876542310715424c3b2a1098388a0a6159cc9041c344930ace84260e1222896572341070492542602940c40e003e1a6) (b1aN b1aZ
 (b1aU 0x2829b0ab21031a321bab218910843b2ca19084f308661d950c842776032cf0a264813b24169875314209d8c0bb4c290a184f0307045109091095816803e0a7) b1aZ))
 (b1aU 0xba0231021aa193ab312aa31908832bcc10a01a6921219e6840c90cd448d0f520264866944578a9041233f8642bc548118a1fa311d62690048cfe160eb134406287e8a4ca14a1c106103e0e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc484c2a8caa46e6a8a628624180681484620a21311a103e008) b1aZ)
 (b1aU 0x310b1a818b33a128a212aa1909833c4a891824b7105a1d6484c125b842b30ec4208724981586790124390090ab44b88121c8030702508920d415406203e0a7) b1aZ)
 (b1aU 0xa868ce4b0eac904ac4e62c8a4626420114eca8640305e029876532410841a44c3b2a1180c1ed09e5aa00850e0e68112aec86204fbb02a876543120829215433aa1900c04906a1d94c4901f844530eca42860ee9829876512430658a1521911141420e003e146) (b1aN b1aZ
 (b1aU 0xa2c4c20e4a04a6ac886c684826130eca4286146e01987654321093ce0cbb2c2190852670269d94d08427430314cea862413a1418a7654321092090cb43a90a184c2306824888c4c095225003e0e7) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRRL : E19B.Tree :=
  b1aN b1aTLRRLL (b1aU 0x28a01c3b381c32083b2a1c1b2b291b92a110844bab218108c191225d590c80460c8512eac86420306417a958432101a72044bb2a18108c189225d950c80460c4512eca86420306217a985432101a710543b2a19080ad812a1d950c48056c0550eca862042b6019875643021182a24c3ab219008c150a61d590c84060a834f2b08642034d409876543021182924c3b2a19008c148a61d950c84060a434f30a8642034d208a7654321015a82453b2a18900ad40a29d950c40856a02ed12a6482016c4476895321400b6213b44a9908205b105da164c90402d848ed0b26428016c2276859321040b610d44b2a1908080a12a25950c48040505512ca8620420281a96852341012d2254b42918a009690aa5a148c4104b48352cb04682025a24a96582314012d1154b2c118820968862a5950c84040309152ca86240201828a96543102100c0cd34291a0809651269a148c5004b28534d0a46208259419a6582341012c924d32c118a009648a699608c4104b243241840e803e5c4) b1aTLRRLR

set_option maxRecDepth 100000 in
private def b1aTLRRRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1815c8d01141518d4dd84d9484c4890291301510940c20e003e007) b1aZ)
 (b1aU 0x605463487507548125465436237132210976852140376a20cc32b990822f908661d950c84176702ecb30864210fb8097865234106c5984bc3291a08364c855a69c08c521e64150cea260490e301978654102362d40d42b39081a2b488625d94804d1f63030ed2a20486f9141985761024386890e04a11241210e803e1a6) b1aZ)
 (b1aU 0x76185305164265435705343786942321098765432105a710b54c2a19082d188261d94850c167c0352eca68420b346289a6712304596304c2bb0a1182ad086259d50c48166548b2d4e42068b2aa0a87564132055910d04920c09241c103e126) (b1aN (b1aN b1aZ
 (b1aU 0x92883b10311b2a21b29a120984c3b2a19085467061d968850c2a5381806884828d0c215824403e048) b1aZ)
 (b1aU 0x16501602567542825365323443108a9651243098cc0d434a900a1cc230710d088a0c114116203e047) b1aZ))
 (b1aU 0x765141407655073846437365254233221097865213403ce414bc32909821e7206619d5048c10f88530cea8240687c41986574123043e114c32ba0901a1f0865e15908c04ae6852f0ac8462057341769584231044da04bc32a118095cc8a5e19508c40ae642ed30a8462089b20a9765123404498154bb289182224c0699e144c900a24854cf0a2640851241a67581324028911533ac0990214488661d950c480e730530eca86204739819a67523140420a14d33a918822105066995c8c5010824534cae4620884121c09441440e403e305) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x18c49c05905599d14d915508cc84261d950c842a1603a02a0248444640920e103e028) b1aZ)
 (b1aU 0x5350267848652246756433457614321097658321048fa10cc3b2990a0474c065e1948c5023a5032ed0a426811d24198765432108e510e02a21222221e003e0a6) b1aZ)
 (b1aU 0x4aa06c86ae8c64c48a282864210f2ca86240f5c82a78562401373140e10a11185911c403e046) (b1aN b1aZ
 (b1aU 0xc4a08eac4a886e2c64ae286642130eca864214446298a7643102a1e3044b3a8a1814b910704510908c09681a103e067) b1aZ)))
 (b1aU 0x51037680352083643764145937672542120768954320127e513b44aa190813f286a5a150c8409e9410f2ca862404ec82879654310227640bb4c2a190093f189da6150c8409f8c3530ca864204f46087695431202762143b4aa188113b1061d964c85009c8450ecb2642084e42186a751432026d414353a8a181136a0619e9450c809b4850cf4a286044da4168a754132026cc13453aa0981136605a1e9504c809b284d0f4a826044d9417698543120228513b4c2a1881114285da2550c4808a0c4ed12a8620445061c21421920c403e305) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x65144015765136747354843630222108796534120a75924c32b99082538c8261d950c8429b60930eca862414d302679853214091d123b44a918a048e49320580842a40a40e203e0c7) b1aZ)
 (b1aU 0xe88ec2a0a4c084ca2ca8a50c426660ed30a68403173209578a2340157d10acc3d192082be48a61d94d08422e1c0f12b446820af8a28759a3240157c30e42b030914415003e0c6) b1aZ)
 (b1aU 0x40aca8ec62a086ceca864eb068242130eca64280d544298756321406aa11604a21221c126103e046) (b1aN b1aZ
 (b1aU 0x2831028a31283299321a321891884b3c2918824ed10661d58c84125884330cea480273630198765012349d0c0bb44a9081a4ce30704504920a912116803e0a7) b1aZ))
 (b1aU 0x426315876082751234545687614543031209a76532140503184d3b2918a02818a269d9484d0140c4930eca864209f620698a5043214f70834c52a0190a7b821a62950c0853dc08d314a864029e602986a5043214de484c352a0190a6f22261a950c0853790912f4a086427cc30897a5403213e61444bd2a18109f3091da29410c8537620ed14a806429bb08768a5430214dd8233cd2821909f28c19e69500c84f9450cf34a860427ca24a80b00d106103e285) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xaace2c8ae62e8ec4248a68246460180a944848a0c05440e003e008) b1aZ)
 (b1aU 0x2a398b2b229b938a11b3b1a8911a0044bb2a19084a2892a2422602a41240e003e027) b1aZ)
 (b1aU 0x4228233a89a29bb13288b9b2a13899100453b2a1900c0980a29d950c84204c0330eca6482104348987654230181da14c3b2a118840ed05e5aa00850e0668112aec86204f830289576431207c180d43b29a09040490aa1d94d040a0248350eca64280f8a22a8765321047c510cc3b2909a03b660a61d9484c11db30330eca24680c61429876512304630a0d24911141420e003e206) (b1aN b1aZ
 (b1aU 0x550190c54c99059491950c841e61950c8428a304f30ca8640345981798562341097c913c4b2992084be30b02508921185a82a803e087) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRRRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x2b3a1231ab9a32a1b28a99209891004d32ba099051d806a559c508c294a0330eca864034cc2198675304129a920c4bb282118cc860642442644a40a40e003e0a7) b1aZ)
 (b1aU 0x8402cec02a808462cac8aa686a4260f12ca64208d748187695231406ba21610a10a88b08c403e046) b1aZ)
 (b1aU 0xc6aea06c8a64c8c6e70ec2a8e42844212ed0a86420c8c61a9865432106423043b4a9098231f1065d960c84118e84350cea64028c5b01a68752301462d40cbb42a18092b48861da54084d1862830cf2a40268c30c1865972103456030e04a21221211a203e146) (b1aN (b1aN b1aZ
 (b1aU 0x24c8ca248c8a42c88a0a664261a02a0421610990d10d003e008) b1aZ)
 (b1aU 0x2a3032883b1a2b88c321212b98912184c3b291a00cdb112a1d948d0067048950eac4680329224a8765324109bcc24c3b2a19084dc51300d28920c09440e003e0a7) b1aZ))
 (b1aU 0x810c6a2e2c10ea6a68ed106eec8a8644420ed52a864029870276a95432014bf80b2d4c2190825dc02165a8d08052dc44d530a8642096620968754321046b014b43aa1900a0f80562698c90052da854d2b08462096540698574231046a8134c2ba1180a0f40619e550c8408c884d0eb2846204642278a96234014b5c13b2cc12188258e02a561c90c411a60552b0e4860283b01a69753421023141542bc92188118889aa55cc90408c30514b2e4682046142920920920e103e2a5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa99322b892a332289218a9804d2b38992054580661d9404c92a04434a241444684a20c80e003e048) b1aZ)
 (b1aU 0x200b302a031b92c1ba1a12329928908534c2a190848948300c90890c09120e103e027) b1aZ)
 (b1aU 0x1159cd51c1914a004d58d58dc9048c842a59d4d0841f494512d4e24608fcca098765132407ca40cbb2c219083f0702a19d4508c1883614af2c08264fb9a07a965341207d8c0d048a0c094426103e0e6) (b1aN b1aZ
 (b1aU 0xa8a846ed068ce8ae2acca68264240130eca864212d342876a943012a05a0543b290209cc890690c82888a40c40e003e067) b1aZ)))
 (b1aU 0xab82290321a9a8b12899393a31920843b2c992081ab0925e19490c40c45092ed0a48620622447986542310310c23cb42a11881885121e5590c8409a1490eb2c864204d064c214226132103e0e5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x57665456847216434355146231221009876513240a78c0cc33a98a1053c50790490890a11210e003e047) b1aZ)
 (b1aU 0x38b2232b9baa313192a0133aa1a8190883b44a99082454941da2548c4122a490cf30a642091519067985231048a8c444b3a92180c1c2c2259d508c060e15130eca4860307070987654230183834680a81089920c103e106) b1aZ)
 (b1aU 0x5589d8521d48095114dd4d90c8c4225d9508c41e2a0512eca86402f0d01a78653412075d214c3b2992083a2722a1d5908c05cc3852ceb460824e41c09a865231406b0c14d3b2990a032850a299d50480d8928334eac64280b312297a653214063461608921191822a103e166) (b1aN b1aZ
 (b1aU 0x465054513862797144756254123320098765132409a4c0cc33a98a104d250710c90890a11210e003e047) b1aZ))
 (b1aU 0xce24a0ac62e4a80a6c4c82ea8686421530ea86042a0424a9875432015021154c3aa19082810859625d0c0853f608cb12e864029fb0265897432104fd80cc2b3a1810a7e3126159d0c8053f18530ace864209f8c1d01501381a803e125) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x15d0c40959445d888d8850d4d02615d8d0842a5285a0a923014888c0c40e003e028) b1aZ)
 (b1aU 0x15411c5980ca1d148cdd9914c5088425da1504c8258710aed346084328b809786514320961a82bcb501a10ca2d0301504921121108e203e087) b1aZ)
 (b1aU 0x52503640236357415524143210a97654310285d80e10a11185621a203e026) (b1aN b1aZ
 (b1aU 0x22831381302992b20b22998a091843b4a98210ce910701508608a84b10d003e027) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTLRRR : E19B.Tree :=
  b1aN b1aTLRRRL (b1aU 0x28821b39b3aa0c03b1241ab93a2b1290983d432a10980e9541ea194904c074a90f50ca428603a544a7865432101c2a0352cc210818c1441a96609040c60a10d4b304280630504567a93102413e282b3d48981209f12159ea440c904f888caf5042068284426759a421031121833acd120818890a19d6688500c44849350ca842603a3509a865241301d1a44d43290a180e8d125e1950c84070680f4b3084206303107a59824103181843d2cc10a018c0c1219ea4c40904f4a10cf522604827a48867a91032413d224abd41081a0a090a1d6690840c444610eb3448206222288759a21403111122cbd41881206254165ea04c09031290b2f502064818944579a8310240d4682bcd40981206a3215e6a040c9035189a04d106103e444) b1aTLRRRR

set_option maxRecDepth 100000 in
private def b1aTLRR : E19B.Tree :=
  b1aN b1aTLRRL (b1aU 0x283765437682455642837714685432183572100a9587043210ae4854ac3a0190857222a561d0c0842b90952b0e8640215c82a9587432100ae40d4c2b82190857142a615d00c842b891530ae8604215c44a9857432010ae2154c2ba1908057105a561c10c842b520d2b0e8064215a8869587430210ad4234ac3a1900856a09a561d0c8402b502d30ae0864215a5069857403210ad2434c2ba1810856911a615d0c8042b484d30ae8642015a4196587043210acc84b2c3a01908566225961d0c0842b3092cb0e864021598296587432100acc0cb42b821908565425a15d00c842b2912d0ae860421594496857432010aca14b42ba1908056507900e003e3c3) b1aTLRRR

set_option maxRecDepth 100000 in
private def b1aTLR : E19B.Tree :=
  b1aN b1aTLRL (b1aU 0x402583761932857676543216854431786243100a87564210309748543ab1208184ba22a1d588500c25d0950eac4208612e8275a864321009340542bb2108184b942a15d89040c25c9150aec4280612e44a857621043097213ac53219080499016a61c10c841cc20b530e806420e6085a98743021073022d4c3a190083980a29d590840c25b2114eac4820612d888a75621403096c2453ab1082184b6095ea190c84024b0114aec8420612d508a57624103096a4452bb10a0184b512295d88410c25a84af14c8642012540a5987043210728852cc3a01908394229661d0c0841ca094b30e864020e502a95870432108e4854ac3a0190847222a561d0c0842390952b0e8640211c82a95874321008640d4c2b82190847142a615d00c8423891530ae8604211c44a98574320108e2154c2ba1908043106a61d410c8417861530ea806420bc28a98754302105e1254c3aa190082f089a561c10c8413520d2b0e8064209a88695874302104d4234ac3a1900826a09a615c10c84134a0d30ae8064209a48698574302104d2234c2ba190082690a5961c10c84133212cb0e8064209988965874302104cc24b2c3a190082660a5a15c10c84132a12d0ae8064209948968574302104ca24b42ba1900826509908e003e743) b1aTLRR

set_option maxRecDepth 100000 in
private def b1aTL : E19B.Tree :=
  b1aN b1aTLL (b1aU 0x642598713987654321724351725631564431720065a980432102b8832d4c20190815c2196a610c0840ae08cb530864020570265a984321002b80b2d4c2190801bc01a966010c840ad20d4b3080642056886a5984302102b42352cc21900815a09a96610c8400ad02d4b308642006e806a9580432102b28354ac20190815921aa5610c0840ac88d52b086402056426a9584321002b20b54ac2190801b901aa61410c840ac60d530a80642056286a9854302102b12354c2a1900815889aa6150c8400ac42d530a8642006e205a98704321033082d4c3a01908198216a61d0c0840cc08b530e86402066025a9874321003300d2cc3821908174429661d00c840ba114b30e8604205d04a59874320102e8152cc3a1908017406a561c10c840b92152b0e8064205c88a95874302102e4254ac3a190081720aa561d0c8400b903530ae0864205c50a98574032102e2454c2ba1810817112a615d0c8040b885530ae8642005c41a98750432102e1854c3aa01908170a2a61d50c0840b849530ea8640205c22a98754321002e10b2cc382190816c419661d00c840b610cb30e8604205b04659874320102d8132cc3a1908016c05a561c10c840b520d2b0e8064205a88695874302102d4234ac3a1900816a09a561d0c8400b502d30ae0864205a50698574032102d2434c2ba1810816911a615d0c8040b484d30ae8642005a41698750432102d1834c3aa01908168a1a61d50c0840b448d30ea8640205a22698754321002d109e003e8a2) b1aTLR

set_option maxRecDepth 100000 in
private def b1aTRLLLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x509194150c5959c4d49894c4d0229d950c8067dc0550aec68421492429857634201a4d20cc33aa189049450ac0c44860c91440e003e087) b1aZ)
 (b1aU 0x3a2b22821abb1b20298bb2921891084c3b2a190842e5921e9950c086162c114aec86204da1419a567341206d091604a21309842a103e086) b1aZ)
 (b1aU 0x302a13c3a8b3a32982a19342289bb21890854b42a19009cd28aa5a150c840e694352d0a86420a44a0879654312051e4143cb2a188128f2061da550c481468850ed2a86204a344187659321405161143b2c9908228b0861e59490c41445050f2ca48602a22817896542310510c13c4b2a1180a886061e5590c481431450f2ac86204a18a1c21421b00c403e1e5) (b1aN (b1aN b1aZ
 (b1aU 0x64ea8cac8eac28e6a6c82682440149180a844a08a0c10e003e008) b1aZ)
 (b1aU 0x5c95805141c8d5188d905094cc4301521921121822c103e007) b1aZ))
 (b1aU 0x7654105446375185781634832842532210a8756423012f661543ab2118817b306a596108c40ed98150eca846025eca2a8765423102f650d4b42a11881db2821e59448d00ec9050f2ca246087648198675132402e6214c33a899021731066195c4c900b984530cae264085cc21a9765213403ad8154bb2909821d6c0661d590c840ea38930eac86402749c298756432103a4e0c3b2d218109d070261d950c840ea34930eca86402749a298765432103a4d0c3b52a18109d0681ea19484d00e7304f50ca42608739819a76531240370a14d3b2989021b850669d58c4900dc24534eac624086e121879651324026c6143cb2899021363061e5584c9009b1450f2ac264084d8a1c094214826803e405) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x42c2ac460ac882aa6a688642140a20c24610a41311a103e008) b1aZ)
 (b1aU 0x2b18ba3191b932ba28b2892a210818344d2a1810c61811a26950c80630c050cf4a8604318184867a5432018c0c1540960ca16006103e086) b1aZ)
 (b1aU 0x11941950e0dda4495058551cc9184c8802a559c8c411d6a0530eca64820e9b489876542301739a13cb54010a1b92d02255d90c409b960530cea86240dea428976521340774c144bb290a01bb6606259d484d019628512cea42806c6141897561234058891621911141420e003e166) (b1aN b1aZ
 (b1aU 0x1459855405d8c91950d89508cc84390490890a11210e103e007) b1aZ)))
 (b1aU 0x3b024182139b2c2a1b438c993429ba93209084c3b2a11880a521261d95084c05290530eca8420629481986754231014a224c33aa10980a510a619d50840c5288330cae8462029424986574213014a114c32ba10818a508661d94d08403170930eca6824018b8298765341020c5c0bb2cc219080eee02619d4d08403168930cea6824018b4298675341020c5a0bb4ac219080eed026195cd08403164930cae6824018b2298657341020c590bb4c2a19080eec82a5d94c90407660952eca642803b302a9765321041d980cc3b291a080aca1261d948c5005650530eca462082b2819867523410159224c33a918a00ac90a619d48c4105648330cae468202b2249865723140159114c32b918820ac88625d9508c404d30912eca84260269828976542103134c0c4b3aa118809a512259d5084c04d28512cea842062694189657423101349244b2ba109809a48a2595d0840c4d243842840e803e544) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x153661455072167533624543042321068795431209fd12343caa19084fe88a259d4c90429a28912cea642814d1427689523140a44923b44a91a0852248b20580842c21480e803e0c7) b1aZ)
 (b1aU 0x30547628467565433457613235611220098765432015cf213acd321810c5590229d590c409fbc0550ace62408fcd02987652431089e214c3b292180c3b10625d948d0422684550eca84620cb2428a76543210774c1490642a20a20e003e126) b1aZ)
 (b1aU 0x6041574715884550671263453622332106a9854321065b104c3b290a1832b806259d50c48194548b2d4e42068c9aa0a78654231064940d04920c092416103e0a6) (b1aN (b1aN b1aZ
 (b1aU 0x14255421452541253143300a45212243445048c0c08e003e009) b1aZ)
 (b1aU 0x12b00a82b9a390a93b0b2a118a1218543b292180ce0a1300d24920c09240e003e027) b1aZ))
 (b1aU 0x823282c3213a33a8bb2a139a9a119884c3b2a1900a6d91261d950c08536c84f52b0864209ae40a7865243102bf0253c329209815f80a619d4c90409f88930cea642804fc42a8965432103a542544b2a18901d2a0aa25950c408ea50350f2a4860285244a8795240314292154b4291882216906a5d608d0409044952eb0462804822289a65423102f4c244d32a109817a60a69d9508c40e028934eca8426070142a43241840e803e265) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xca8068e20a8ce22caea4c2644a68148a48448602a08a20e003e008) b1aZ)
 (b1aU 0xc2a0c6e2aa8a9062e6e8ed0864442152cb08604325cc09867534012921512cbd30a18148aa8300d02848940c416103e067) b1aZ)
 (b1aU 0xa22ec104a60eac84c48a8a6846620f12ca64280ebc8296785243015e1a133cac1a108400d0269d94c8501ab6052f0ca68240fa28286975432017d540d3b42a10983fa90a1da5448c11ff48350aec46280afa227a68542130634a1604a43120c80e403e146) (b1aN b1aZ
 (b1aU 0x4086c4e0a6a2c84c6e8eaa86224130eca48261452c87865a30421a0d6053c32a1900ceaa0701508921185821a203e067) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLLLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x4aa8c66ac8a4cc2884c6286420114eca8640341e02a876513240a49114c3b2a10984b460a90c84890d11480e003e067) b1aZ)
 (b1aU 0x19cd0dd1945195d4921c9cd8514488c02619d490c41cfb2130cea84620e7d8859a6810234892c044b2b81218b3b4422595c810c59da1130eca84620f849098765243107c24444b3a920983e6a42259d5084c1f351112eca84260ef2308976524130779144c33a92098444642619d5084c22231130eca48260b515098765421305a8a4642848c04910e003e1e6) b1aZ)
 (b1aU 0x24eacc02a68ca48a8ceec868642610f2ca64280bd48287965421035e640cc3b2a19082f118aa61950c841778c10ed2a86240bb44279658241305c61144ab3918822eb0865a1d504c81665052cb0e82460afa22856a72134054431608a20d04d40c403e146) (b1aN (b1aN b1aZ
 (b1aU 0x6aca88a50ceac4c6286e2842640121220c22642a41240e003e008) b1aZ)
 (b1aU 0x22b399b29329b9abaa091b2090a1004d2b3a09904cb806a559c50c8265a0330eca8640321c21987651023499120c4bb28091a4c850642442644a40c40e003e0a7) b1aZ))
 (b1aU 0x24eca0730284ec6900ca6eeca8864210f2ca8642067484879654312033a4143cb2a188119d20661d950c085028c930eca8640281462987654321040a30d4c32a190822f182619d50c840b188930cea8624058c4298675431022c620c4b2b9a1081630922595cd0480b184512cae6820458c21a97654321040d8254bb2a1890206c0aa5d950c4090360330ace648207522498567321403a9114c2b3990821d4886255d88d040ea28912aec462807514289576231043a8a0cc2bb21908216192615d90c4810b0c530aec8620485861c11441681a803e325) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x3830bb2929321a9b8a29a219084c33a818925472a225a9d0048ea294184280c44610a09309d003e048) b1aZ)
 (b1aU 0x754053646051453711726625123234089765431208fcc244b3a9a09047e51312490890c04910e003e047) b1aZ)
 (b1aU 0x42806c2aea46eca8cc82a864212f0ac64820f5c8489756231407b6414bc32a1900ba0a125e194c8411d15034eb0c64820ea24498756432015e052608a21185911c803e0c6) (b1aN b1aZ
 (b1aU 0x19013289b0a9aa3212a0a1904c3ab11882515407044908c4c11509c803e027) b1aZ)))
 (b1aU 0xe40c2aac26e08ca26a8ec86ae64864210f2ca8602456c8187695321402b22143b4aa18811571061d964c8500ac8450ecb28620455c2197586341022a920cbab41a081154885e56190c408aa282f2ad08620455121c21421c10e403e125) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x3920a18bb29b1230b122a281909844bb28918253ac1320580844ac0b40c103e027) b1aZ)
 (b1aU 0x32299833a0323a29b21a9ab091090622a20a20e086403e006) b1aZ)
 (b1aU 0x11958114c15904d510d9d8c84c88419e25508c05b6882f2cb064280dac2276859412036a610cbc2b12180b68a065e158d0805b2442f30ac48602d818179856432016b890e08a21211a10f003e0e6) (b1aN b1aZ
 (b1aU 0x182b028822a9b23b121a321099084c3b292180ced10702508920c095096403e027) b1aZ))
 (b1aU 0x350416761735734565242614524201305867a421034d6482c33d12081a6b221619e88500d35908d0af2620488b450685791302445a24342bc8819222d111a15e4840d117884f4cb0086427dc307a658403213ee143d32c218109f7091a15e90840d04460d0af448206822286857a214034111234abd2108199e541a55e89040ccf290d2af44280667944e02b00d106103e205) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa08c0ce68ac2e84a4ca86482246180a80c888a0ca1420e003e008) b1aZ)
 (b1aU 0x37506410521726456216521434309857641320939424c2bb209904a864318544910c04910e003e047) b1aZ)
 (b1aU 0x1589d19d41491891504dd51c4cc842a5960d08420f9810f2ca82640d848298675214036ca20e04a20a21311a103e066) (b1aN b1aZ
 (b1aU 0x3c33a298a3b2ba12a9930b2099118044b2ba10984db4122595cd08426050912cae684213d2248975643210a3cc244b2b9a10847e51321490850c04910e003e0a7) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLLL : E19B.Tree :=
  b1aN b1aTRLLLL (b1aU 0xeca8204c8b02e6ca88ad22f1046b2e46642130eac86042224c49875643201112614c3ab21908089306a59610c8405398130eca86042224a49876543201112514c3b2a1908089286a5a150c840539410f2ca6482029484879653214014a4143cb2990820a52065da14c9040378892ed0a642801bc4297685321040de20cbb2c1920806f0925d960c8500378452ecb0642081bc2189765342100d5c244bb29a09006ae0a25d94d040835702ecb308642028b80a87653241011582543b2990a008ac0aa1d94c84104560330cea86420282d0986753421013d624c33a9a09009eb0a619d4d04084f582b2ed402864272c09865743210141584c32b9a10809ea926195cd04804f54530cae6820427aa1597a6014321395053c329920809aa129e194c85004d5054f0ca6420826a81a7685324101312253b42990a009890a9da14c84104c4834ecb06482026224a7658321401311153b2c1908209888625d948d0404030912eca46280201828976523104100c0cc3b2a190809631261d950c4804b18530eca86204258c1987564321012c524c3ab2189009628a61d590c4084b1438228816803e684) b1aTRLLLR

set_option maxRecDepth 100000 in
private def b1aTRLLRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x5165245463612546173524313008a76543201a1301453b2a190850980661d944c9029344530eca2640949a219876532140974c14c3b2990824ba60698484890d11480e003e0c7) b1aZ)
 (b1aU 0x20cae880eca0eac82ca486c4e8646642112eca64820d5e216a98543210877104c3b290a18439806619d4904c18688330aec28064ac421a87653240164940d43ab209812b688629d950c805ef30334cea68204fb1418a7654320186890d04920c09240e203e146) b1aZ)
 (b1aU 0x74385345674635871725654327614321100986754231052e224c33aa109829710a619d50840d4b88350eca48620a5a84a87652413052d41543b292081a96a0629d94c90414830914eca64280a41828a76532104520c0cd33a91a08290512699d48c5014828534cea46208a4141e41241240e003e185) (b1aN (b1aN b1aZ
 (b1aU 0x40a60466a82a8a42a868421822884848c4c09681a103e008) b1aZ)
 (b1aU 0x122b932021a3128b3aa1a8989905433a9a100cce906844a18a0c114116203e027) b1aZ))
 (b1aU 0x1501518dc9016619d895dd0d89cda04c8426195cc90410584930cae6428082c229876534210309424c3b29a090184a0a619d50c840c248930cea86240612429876543210395124c3b2a18901ca88a25d94d0840c230912eca68240611828967543210308a244b3aa189018450a25d950c840e524912eca8624072922e03242240e003e1c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x85d81049419515195150cc84c2a59610c842a098181281421510988d215003e028) b1aZ)
 (b1aU 0xea8c2c8ea6ec68aa48a8650e62c46220130eca486211bc4298765243018de20d43b2a118846e90aa1d9508c063748314eca864211d9828a765432018ecc0f20920a20a20e003e0c6) b1aZ)
 (b1aU 0x61534761744767632505841345302321067895120437261233c4a89201b9308a5da14d0841e74892ed0a68240f3a42976853410279120cc3b2a19082de31261d950c4816f18530cea86420e3064986754312071831680a80c41141a103e126) (b1aN b1aZ
 (b1aU 0x1d50c05814985484d98d488514d026195cc90424e88530eca462813ea228967543210a10a244b3a9a09050c50b42530602940c40e003e087) b1aZ)))
 (b1aU 0x150c04d21d95508e1d90ca605d94958c5c8401d96610c0843e708ecb30864021f38276598432100f9c0bb2cc2190810ce01da5610c0843e688ed2b0864021f34276958432100f9a0bb4ac2190810cd01da6150c0843e648ed30a864021f32276985432100f990bb4c2a190810cc82a5d950c8408560952eca8624042b02a97654310221580d43b291a08102a12a1d948c5008150550eca4620840a81a867523410205225433a918a010290aa19d48c4108148350cae4682040a24a865723140205115432b9188210288629d94c90408130914eca64280409828a76532104204c0c533a99208102512299d4c85008128514cea64208409418a65732410204924532b990a010248a2995cc841081243842844e003e424) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xd951590dd58dc90dc984dd4489040348422602510940e003e007) b1aZ)
 (b1aU 0x32298ba33ab830a43212b9ab2a181190833c4a89021c1d0919e2544900e0e84530cea48620f3a44986752413079d214c3b29a10845661261d94d04822b30530cea468210a924986752314085491680a80c41140e103e106) b1aZ)
 (b1aU 0x33a14183b20328c0a2ba29bab0989921044bab00a11b3f21225d580490d9f90512cae02846cec2489657012436761154bab08211b3ea12a5d584090d9f50552cae20846cea24a96571024367511453ab10a01b4a61229d588410da530514ace42806d19448a5672104368ca1641a20c20908e003e186) (b1aN b1aZ
 (b1aU 0x1409dd19948105498d0d5850cc84308504910c095216103e007) b1aZ))
 (b1aU 0x641570157650712646345434562322109867542310316224c33aa109818b10aa1d9490c40c550950eca4826062a828a76532410398c2453b2990a01cc60a699d48d040e628934cea4628073142e41241240e103e105) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc48a06484acc2a86e2a68642184280c44610a09309a403e008) b1aZ)
 (b1aU 0x219412159814d0d5d1d8dd89450c884380c84884a40a40e003e007) b1aZ)
 (b1aU 0x1195cca01459c1520551d059099c4c88c2619d4d0841c8c8930cea68240e4642657a90143281b204d33aa189033f812699d50c8419fc0530ace46280f9c8498567234107ce4144b2b990a030f1122595cc90418788530cea4862102a449867524130815214c3ab11a0838489261d588c501c244512eca84621021848976542130810c1528602a20a80e003e1e6) (b1aN b1aZ
 (b1aU 0x1aa2a03129bb111ba09b1098a284c3b29218850c61312542602a41240e003e027) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLLRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x840c6064a2884aa862a6842130cae2864144422a867541320a2121453b2a189051460b025089a0c415416103e067) b1aZ)
 (b1aU 0x302a2943a1a39ab11b93320aa1b899080453b2a1900bc780a29d950c841e3c0350eca86402f1d02a87654321078e80cc3b29218843ea0a61d9490c061f50330cea8642111a42986754320188d20c4bb29218843e60a25d9490c061f30312cea8642111942896754320188ca0c908890a1920e003e186) b1aZ)
 (b1aU 0xca84a68cec0a86e2a26ce4e2b026448130eca48620b4442897652341058e11543b2a11882d090aa5d94c90416344514eca86420bf9828a7564312054c91701920a20a20e003e0c6) (b1aN (b1aN b1aZ
 (b1aU 0xa26cc6e848ea6c8eaca6a04822641902c04216483085407003e008) b1aZ)
 (b1aU 0x140d195d814dc4951519c98c50c884308508909109808e803e007) b1aZ))
 (b1aU 0x194091cc190d4c15d18609dd4d8c9d448502619d490c40fcb2130cea846207e58859a68210434a2c04c3b2a108195344261d949040ca9a1130cea486208e4909867542310472444c3b2921882430c261d9508c412185112cae6428077a9089657231403bd4444b2b990a01f08c22595c8c500f845112eac8426093990897562413049cc444b2b909a02286122559cc8500c72a112ace4628063948c88c04910e003e245) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc402a64c808ca8ca488a264621812814888a0b091096403e008) b1aZ)
 (b1aU 0x1d51819450109d95d0cd9551c48cc84280c44844c21480e803e007) b1aZ)
 (b1aU 0x240c70e820a6c84ca62eaa8ea8642112eca48620f6b4897865342107ada13b42d20190bcad0261d94d0481e060530eca68204f0b0187965423107b5684c3b2a19083d6b09e196810c85e55812f0ca86240f0282978654310278540cbb42a189033490a61d590c48183444f2d0a84260eb942769852413075c61604a21222309a403e1c6) (b1aN b1aZ
 (b1aU 0x14d9d51d15a08d055d458c5c84c9080380c848a10a1410e003e007) b1aZ)))
 (b1aU 0x2c2310322b9c42a31a3280a493931b899084c3b2a19081b718aa61950c840da8c10ed2a426806cc42976854320135a20cbb2c190a01a508a25d9490c04cb69112eca46820653427685a3042131da04c3b29920817ec0a1e59508c04cb5a10f2ca64820652c27865a0342131d604bc3291a0817ea09e25590c804b04e0f30ac684025826898756432102ad312d4bb2181095298261d950c840a348530eca864024ea41987564321025d1144bb291a0817450a1e594c9040ba18530eca8642049062c09442441a103e2e5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x20d95dc98559d148059d1508c9054c4301510911111e022103e007) b1aZ)
 (b1aU 0x30aa2b2102a192b0b293c189189a04c3b2a1908465885d61a8d084231c4114eca86420e56019857643021802114c2bb218813fd086a1d58d08060044950eac68024ff2218a765431028b890d44920e09240e003e106) b1aZ)
 (b1aU 0x1518055c0d855e1d604c9590dc90c90482a61950c481d97412ed0a86240c03817659843210761c04b3c290a183aeca15a69c80c51d664150eca82046eab01976851243075d582cb538118a3aca829e1945008dd550330eca86240c19c48765a43021704e04bb42a18903346925da150c841913450ed2a86204ce1a09876521043614c0e04a2122230a4203e1e6) (b1aN b1aZ
 (b1aU 0x3b0a80abb14322a022b1921ba1198904c3b298a104c71c2629940c9067a8c112eca6820539a6487965430129d1313d432a1009cdc98300d04904c40d08c803e0a7) b1aZ))
 (b1aU 0x2617537852335247054736765113644012098576143204f2484c2bb20990279222615d90c4813c90930aec864209e4827658942103465183b2c492081a328a1d96248500d19448ecb12420868ca226759842103464a833acc12081a325219d6608500d19288ceb30420868c9427659832104454683b2cc1188222a321d966084c1115188ecb30420688a8c267589321044545833ac49188222a2a19d62484c1115148ceb12420688a8a2c81481c086103e285) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xac8ace80a628a46c82486642184284482888c055216203e008) b1aZ)
 (b1aU 0x165036134263154254532140879654210397e40c3cb29920849ea0b045108c4d04d40c403e047) b1aZ)
 (b1aU 0x8b0e4c8ea6c0a8cea6c30ec8a624264130eca6824109e48987654321085b224ac5392081c2b90269d94d04819ec0930aec86240efc8498756431207ee224c3b29920841a91261d94c85020548530eac64820e2a24897652341082ca2522602a40c40e003e146) (b1aN b1aZ
 (b1aU 0xca84ea8a8470e8c4e62ca48262640130eca8624149542596a820314a56a04c3b28992052110642430642a09240e003e067) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLLR : E19B.Tree :=
  b1aN b1aTRLLRL (b1aU 0xa8ec62c9062aea68500c6e4a8ec42426112eca864203952489765431201ca9153cb2a19080d9481a169c84c1062a08d0b4e420683150287965432101ca5243cb2a18900e528aa5d950c8406c940cb14e4260831484658a72103418a413b2cd1208186b0a1d966884c1034848ecb34420681a422a9765432101c99254bb2a18900e4c8a1e5950c8406c64130b4e4260831304985a7210341898153cb2a19080e4a929e5950c4807254512eca86420362a0958a721304189424ac539081a0c4a0a196689040c354510cb34426081a2248659a210340d1112c3cd2108186a4c161e6848c1034248b0f34240681a1225789a421030d4582bc4d091820682915e268480d034145940e406103e404) b1aTRLLRR

set_option maxRecDepth 100000 in
private def b1aTRLL : E19B.Tree :=
  b1aN b1aTRLLL (b1aU 0x1d1944d814c5d109cd4d509820d89d944842961e500c841aa114b0f2860420d504a58794320106a8152c3ca1908035406a15e500c841a91150af2860420d484a85794320106a41542bca1908035206a1d6500c841a89150eb2860420d444a87594320106a21543aca1908035105961e500c841a610cb0f2860420d30465879432010698132c3ca1908034c05a15e500c841a510d0af2860420d284685794320106941342bca1908034a05a1d6500c841a490d0eb2860420d244687594320106921343aca1908034906561d900c841a2512b0ec860420d1249587643201068914ac3b21908034486615d900c841a15130aec860420d0a49857643201068514c2bb2190803428661d5900c841a0d130eac860420d0649875643201068314c3ab21908034187181d003e483) b1aTRLLR

set_option maxRecDepth 100000 in
private def b1aTRLRLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x18d149d551d854c45d18dd884d0880261d94c904284a9130eca8462143542576a904123a5ea054bb2a1180cdb40a2559c8d0428c90512cae46821314428976534120a58a144bb2990a04f648b12301510940c20e003e107) b1aZ)
 (b1aU 0x172743653564651725415432431008a7654302179702453b2a1900bcb80a61d94c90421050930eca6428108282987653210482140cc32ba11884008926195d084c20044512eca64820e9984897653214074cc1521911141a40e003e126) b1aZ)
 (b1aU 0x85164254766487215543367511462732100987653241052e224c3b2990a029710a61d94c84114b88350eca46820a5a44a87652314052d21543b29188229690629d94c90414e30914eca64280a71828a76532104538c0cc3b2a190829051261d950c4814828530eca86204a4141e41241440e003e185) (b1aN (b1aN b1aZ
 (b1aU 0x32298ab1120a310a1b10a2998044ab39920854520a61d944c902a52458c2a2301508920c80e003e048) b1aZ)
 (b1aU 0x55da0811d9581c515d154c990cc88429a2544c09261c50f350a80643306206a98531204986984bc5282118cc148242442602a40a40e103e087) b1aZ))
 (b1aU 0x28819438ab3922a8c2331ba231a19084bb42992081b11125da14c8500d888530aec86240683849857643210341c13b2cc21908208e02a59d50c840ff60952cea862407fb02896572310440d80cc33aa1908204b42255d8d0840fe58912aec682407f2c25967a014323ed60543b291a0815ca12a1d948c500ae5054ed0a4682078a44a7685231403c52153b42a10819d4906a159c8d040b744950ace462805ba228a765324102f4c2453b2990a017a60a5a1d4c9040e01892d0ea64280700c2c114425096803e2e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xe0c28a4c68caa2ae2c4c88462640120621424642a40c40e003e008) b1aZ)
 (b1aU 0x1808dd1c150dd850994991d1c5594484c1aa6150c841bbc42d530a864211be2098765214308db00cc33a8209946b106615d8500ca3384350eca806251aa81a8756413028cd10d04920c09241e003e0e6) b1aZ)
 (b1aU 0x3a2822a83219bc222b139ab1189108604a85241842a103e006) (b1aN b1aZ
 (b1aU 0xd1d588595a11855cd160c9c4d0880261d94c904284c4930eca6482141e229587a43102a0b1054bb2a1900ca580a2559c8d0424c90530eca68421234229875632140a01114c3ab209184f648aa4301510940c20e003e107) b1aZ)))
 (b1aU 0x3b1a8a21b3892c400b39a992322b3aa19010854c3a821908db0c2a61d500c846d851530ea8604236c24a9875432011b6113c4b2990820facc1e25948c4107d650f12ca426083eb2478965210341f59154b2ba19080f8c819661c10c847b620cb30e806423db0865987430211ed8232cc3a19008f6c099661d0c84078602d30ae0864235a5069857403211ad2434c2ba18108d6911a615d0c8046b484b512c0864237a305a896403211bd142d44b218108de8916a2590c8046f4452cb0e086423599096587403211acc44b2c3a18108d66125961d0c8046b3054b30c0864237930a5986403211bc9452cc3218108de492966190c8046f245a02a00e103e3c4) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x56734141670516325765373402324106789513204a461133c4a89920523086619d50c4825348530cea8620529a418976513420a089144bb289a01504487405406108c0c20e803e0c7) b1aZ)
 (b1aU 0x3042b93c1a2139b2b29a8a31a13898900453b2a1900c0b80a29d950c84205c0352ace462090f502a95672314087a80cc3b2990a043f08a61d94c84121f84330cea2468101242986751230480920c4bb2891a032060a25d9448c119030330eca248610e9429876512403874a0c888a0cc1420e003e186) b1aZ)
 (b1aU 0x109d941914dd60499054551c8dd84c8c02a159cc481193a0512cea26840cb442985671320464d8154b3a98a1032c90a29d950c8419b30514eca86402cc9818a7654321057091621920a20a20e003e0e6) (b1aN (b1aN b1aZ
 (b1aU 0x714257611762345467305422310c8160210b02460510940e203e009) b1aZ)
 (b1aU 0x2baa1301b2a192a3a990ba4190a0b04c3ab218814e508702502921121a08e003e027) b1aZ))
 (b1aU 0x38aa32290292320b28229c1498990984c3b29a108277885aa614d048138c4130eca6820460e0176859430213821133cac1a0811bf086a1964d0804e044952eb0860246fa217a965341204ecd0cbb429a108270681ea594d0048c130314eb286402701249a6583401237c90b3d2c9a0109c0289da9610c408df1430ed4a8620496861a11311a129003e1e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa0702eec6ca82a2a88c4a8c26440121224328504940c08e003e008) b1aZ)
 (b1aU 0x1c41c81099505595859490c84cc301510982c854406403e007) b1aZ)
 (b1aU 0x8aa6ce83084d06e2acf028a8a624640114eca86402e0e029856742310801c44c2b3a1180bfce09e6a180850dfc70130cae486210035098657243017f9a13cc53100a1bf8d0225d950c4095060550eca26840fc282a8765234017c540d433a98a103f090aa19d4c9005f148330eac42860b11829857612430588a1521921121120e003e1c6) (b1aN b1aZ
 (b1aU 0x541763153076515746542436024321068795143029fe11343ca8a1904ff08661d9508c425328530eca84603299419876524310a08914c3b292180d0448720580608a21180e403e0c7) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLRLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x35646145622714316543221354009857643120a26424c2bb2190851320a61d5908c428444930eac84261422228976524310a10a244bb29209850850b28528602a20c80e003e0c7) b1aZ)
 (b1aU 0x29431a32a18323c133b8ab29940909a0543b2a1900b4b812a1d950c085a5c0512ace642810f484895673241087a4144b2b918a04451122595c8d0422288530eca84620f1a24987654213078d114c3b29a10840a61261d94d04820530530cea86421061449867543120830a1528602a41240e003e186) b1aZ)
 (b1aU 0x104a8cea8c6c0a8262aec70306ec26448150eca86420bbd28a8765342105ce912b4bd219082df482a159cc481165a0512eca46820b142298765342105dd984c3b2a19082e6c8a1a5e8d08416f64130ace26408b2b02a97653241058911453b2a190830460a29d950c8058130314eac86240ae1228a7564320156490e41920a20a20e003e1c6) (b1aN (b1aN b1aZ
 (b1aU 0x60e8a0a80ca4c6842c8c6244682a1a22113014a0520920e003e008) b1aZ)
 (b1aU 0x12b8b3390a82b20a9b219a2099044bb2909824d940701450608a84c416203e027) b1aZ))
 (b1aU 0x1c194501592049cd51820519d0c9cd4c84821e59490c40df94552d0a86420904a0879654312047e4143cb2a188121f2061da550c480ba8852ecb04628049422986754320123dc13b2cc2190823ce02a1d948c500e260530eca68402852a89876543210475512cb5388121a38a821e59490c411b5050f2ca486028428186795243103752153b2c09920234889e259508c40a03050b4ce24680458a2c21420b08c403e245) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x15151c5898d08c5498484cd140261d950c842a2451942c4422602510980e003e028) b1aZ)
 (b1aU 0x184980d855895010995048d504c290c90890c1160a2203e007) b1aZ)
 (b1aU 0x286e4c0e6c4c084a2ae6c2a8a864212ed0a28640c02429765814320601113cb42a0990300509e596104c8180244ed30a86240c00c2769584312060051610a1121230b8103e0c6) (b1aN b1aZ
 (b1aU 0x2610315625461753765432410976584130297e10d33ac0a1904be88b02510984d05441a403e047) b1aZ)))
 (b1aU 0x151a60950c1158118dc49d9549ccc48422559cd0480cd98334ad068024664c0895763412033650cd2c31a00919928261d948c500b29052f0ca4620856c81986752341032e224c33a920819951066195c8d040cb84930cae482066542179685421032d8a0bcb2c2108196c486259d4d00488f18312cae68024478a1c21421c226203e1c5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x141d98151509d851505d89950c4884c300d10910911111e003e007) b1aZ)
 (b1aU 0x2aa0c240a2c664c4c86a8648821314ac84062e828289a6542301740c2644a45241840e103e046) b1aZ)
 (b1aU 0x504716107648457456524393527233210976854321070330453ab18a1037f905aa56108c41bec80d530a84620dee2098765432106f300d4c32990a0359192a25948d041ac8c5152ca68240d0c60987651234062a20bcc328a1903589c1e2595048c1ac4d0f52ca24680d0a60a87653412062920d10910c11411a103e1a6) (b1aN b1aZ
 (b1aU 0x202b3a2aba0230b291a9a09199084c3b2a18814f110708508908c095096403e027) b1aZ))
 (b1aU 0x485042704352376545615163214065798214034da4232bcc10821a6d20a19e684108cd04490cf342048668222687a901423340a2343d4809219a05095e2a41084d02190cf350046287f0c4679a8021343f8613ac4d20109a042c1da62880c50fe148ed314402687f0a2ca14a1c086103e185) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa0c402ac40a64c8a868624682180a82481548920c816203e008) b1aZ)
 (b1aU 0x257762054347415657364131320a98651342096a304bb428a1814b310708504910a85211d003e047) b1aZ)
 (b1aU 0x6546704530545438176234257313221098756423106a1643c32d18210c1ab0261d9508c41a8550f0d4a6084306aa0a78650324180540e10a112118116103e0a6) (b1aN b1aZ
 (b1aU 0x5760312764542714654641353207a56834120a496053b4a9a010ce6907014a18a0c10c416203e047) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLRL : E19B.Tree :=
  b1aN b1aTRLRLL (b1aU 0x41a29a032b882b932314a89bba0a32909832bcc10a018c521195e608410c6290530eca862403ab8498765432101d5c14c3b2a19080e8e0661d950c8407370114b2e24608323048a597120341918153c2b11a080e4a929e1588c50072544f50ca42860372a0869a70321418144434d3881920bea121a69c408d05f5052cf14028461d2249678a012430e9113d432992080e4711ea194c8500723854f0ac24860371c06897a30214180c8344bd009920be611a25e8048d05f304d2f50208461d144697a8102430e8a13b4d40190a088321da6a04108c43188ed35020486218c26798a302141105833cc500a118862919e6280490c431459429406103e3c4) b1aTRLRLR

set_option maxRecDepth 100000 in
private def b1aTRLRRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x3193a2932aa3298ba1331ba09a090054bb2a1900ce180a2559c8d0426b90512cae468214a4429876542130a01114c3b290a1852c50a94301510940c20e003e0a7) b1aZ)
 (b1aU 0x1c055914d1991cd49049d1cd9cd4c8480229d950c805c2c0514eca86420e16019865742301802914c32ba11884014855a1e90c08620a4150eca86204b6502a8765431205b280cc32ba189043f08a6195d0c40a1f84330eac82640f8a8298756413027c540cc3ab10a1843660a61d588500e1b30312cae42680ac922896572130456490c888a0d21120e003e1e6) b1aZ)
 (b1aU 0x22b0bc22b40812bb0122c3b1a299198904bc32a19082c9506961a4c508163a814b12c62840b1520895762431058680c3acb11a082c11065d9610c8415f3850ecb486204af1c0785a630421554a0e02920c215086403e106) (b1aN (b1aN b1aZ
 (b1aU 0x233a90bb229ab23a9b18891a92004c3b29a10854592255ea04c092a4c8164211301460510940e003e048) b1aZ)
 (b1aU 0x23283a8b4132a1a8a2a0a19309199004d32b8a1904c580661d94850c26060350cea0682532241986754312090510c4bb2a00994d260694484884a20a80e003e0a7) b1aZ))
 (b1aU 0x6475141076506373674785942532632210a8756243012de61543ab1218816f306a596090c41119812f0ca426805f48297865213042fa40d3c32a19081d51a29e19490c04f18c54f0ca4862078c618a97620143442304bb429892021f10a5da14c48110f8832ecb0624804b422976583120425a10cbc2b2118096ed0a5e15908c40b7682ed2b08462088b40a8765123402f981543b28918217cc0661d94d0840ea4e130eca8460278a6298765423103c530acd3b010a1a2098299e144c9010f4854cf0a2640887a41a67581324025911533ac0990212c886a59d4904c0dc28552cea482066e141869754213037061434baa10819b830661d950c481070c530eca8620483861c09441441a403e405) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x122b4230b29b3a2aba30899912004c3b29a108545641669a080d06a1b0192211301460510940e003e048) b1aZ)
 (b1aU 0x5617232645113546354629857443210087659432108fa10cc3b28a19047088625d9504c82382430f2ca862411c0a187695432108e030e10a11212213c003e0a6) b1aZ)
 (b1aU 0x34655454723624726543516211300a95761304272e824c3b291a00b9d112a1d5908c05e930950eac64028f518198756432105cc92621920d09440e003e0a6) (b1aN b1aZ
 (b1aU 0x12829ab19290a31aa0a1a108543b2909a0510c0b02508984a41341a103e027) b1aZ)))
 (b1aU 0x230c3abc2a101a32a89b402a194ba31909043cb2a190813528a1e5950c8409994352d0a864204c4a0879654312025e4143cb2a188112d2061e5950c840958c5530ca864204a460876954312024e2143b2ca189012508a1d9650c4089184312eca86420482a8897653421023d512cb538812191ca821e59490c408d5052ecb028460462229876534210240d84c3b2a190811e68a55a9c0490c8e340f12ca84620469827965841230230913b4ac21908116289da5610c8048a142caf304268044862c21421a08c403e2e5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x8c24ae0ac8c86a86eea8a6e4602442130eca864034dc2298765213409591144b3a891a04ac48b20580608a40a40e103e067) b1aZ)
 (b1aU 0x3020c3a9b9ac32a1a98b9b22ba3109100542b391a0845d9099629cc10862dc8114eac62804af6028a657324108bac12b54381a10c5b602a15d84d0095ea0512eca6824113482897653420186e40cc33aa189044d10a619d50c8061b88350aec26840b12428a75631420588c1424642a40a40e003e186) b1aZ)
 (b1aU 0xea40a4c86ac2068ca868c4a682240d0f2a86402d544169857432016a610c4bab12180b50c061e5588d005a850312eac48602d3921879562340169c50e10a11211311d003e0c6) (b1aN b1aZ
 (b1aU 0x26547061465255763435312431087965243109d640bc4b291a084cf10701510642a20c20e203e047) b1aZ))
 (b1aU 0x1ab8b23121aba398c312aa3b20908184c3b2a189028389261d950c84141c4552eac68420a0620876a5430214cb0243b52a1900a6580a15a5c4108d3a9090ad2e204869d482856970321433e1442b4b80a1199909215a5c0490ccc8454cb2e028469d304a6597012434e981532cb9810a19e8c29965c4108ccc4494cb2e2048666222aa0b20d006103e1e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x402c2ac40ca8c62a68a688642184280c44610a09309b003e008) b1aZ)
 (b1aU 0x3029a028b1ba290b992323b089121a8543b2a18904af81261d58850c23f90912eca864212aa249876534210918c24c3b2a1908484492a4422602a21280e003e0a7) b1aZ)
 (b1aU 0xc8e8e0ac60a86ad0e284cae86426442130eca86204ed441987564310276a10cc3ab21908366b2261d590c841b4582f0cb46084302ac098765432106cd544c3b2a1908368a85e1a94c1086055412f0ca0826500a81987650413262d20cc3ab02099316885e6194804d2033032f0ca42086f78c197856210437bc50e10a112118116403e1c6) (b1aN b1aZ
 (b1aU 0x46061534265125631532421543009857643102a25814c2bb21890512c06a5d58c50825d44552eac628052ea219a76513420974a14d3b289a014ba50728528908a20c80e003e0c7) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLRRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x19518150115c5914994cc9d048cc84300d10908c21210e803e007) b1aZ)
 (b1aU 0xd95d180d51c061990a11c5491c44894c2255d8090c5a0a2130cea64820fbc30987563412064d2844b2b990a03f68c22595cc85016d32130eac68241141509875643120888a4688888c04910e003e0e6) b1aZ)
 (b1aU 0x3018a1c310391aab21bc3898ac22a109043b4aa1900b1d1061d9650c8058e8430cb2e04268aba41865790213455d10b42cb9009a2ae505a15e4804d157242cb12e42068ab8c1658792103455c50e10a11211c106203e106) (b1aN (b1aN b1aZ
 (b1aU 0x6a2cc28a2caea8ee6ca8608464421882a0490700920920e103e008) b1aZ)
 (b1aU 0x740635510764867157264265132423089765243109b4c244b3aa11884da51312502921121808e003e047) b1aZ))
 (b1aU 0x200c95d91194dd94d08d15c4960d19c4480261d590c084ccc8930eac8640266642759a6432104af20453b2a18109f181229d950c804f8c0530eca682048b54898765432014a6a24c3b2a1810a535095a69d0c84128a8152aec2408690d04a957612403486814c3b29920824d11261d94c85012688530eca6420892441987563241048a124c3ab190a024508aa1d948d040f548950eca462807aa428976523410368c244bb2918a01b460a61d950c8412028930eca8624090142920c85440e003e2c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x404aac8682ceac4e882a6624180a88484890c05321c203e008) b1aZ)
 (b1aU 0x23029bab930229b0a9339b2989099204c3b2a189048920622422642a40c40e003e027) b1aZ)
 (b1aU 0x298bb2a0310aba39b40ba9c322a119084c3b290a183ab806619d4d0481f594912eca86420fa4a1896a7120347ce504bc328a1813e520661d5850c095284312eca86420b31c197658432107c4e04c33a9a0903126c225d950c841943434af2c08624f81a07a965341027bcc0bd342a188137050629d950c40960242d14ea82604c20c1789654201355450d028a0c114426203e206) (b1aN b1aZ
 (b1aU 0x2a818b382a213c31a9b33aa218910844bb2891a04b2b41e1968090c68058130eca864213bab098765432109d9513cb4289a014e0a83045109091098096803e0a7) b1aZ)))
 (b1aU 0x1c5c18941c9515904d144d8dd890c8421d964c9040d48490ecb2642806a422a78562340130d4253c2b11820986a0a9d6188d004c34894eb0c4608261a427a8563240130cc23d42b19020986609e9618c9004c3288f4b0c640826194287956432102645243cab2189013228a1d6590c840990c90eb2c862404c862c2142260b2103e1c5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x115981519d1195c914d95cc848cc84300d10910c11411e003e007) b1aZ)
 (b1aU 0xb29a993b192328328bb389a29a2010903b44aa1081c40941da2549040e20490ed12a42807102446798542103880c833cc292081c406219e6148500e2030912cea48603030b089675423018185444b3aa1900c0c29261d9490c06060e130eca8460303068987654320181832680a81089908c103e186) b1aZ)
 (b1aU 0x25715526418706146543735431320897654320178280cc3b2a19083a072259d6900c49c7381152ca64820d61828967543201620a0e08921189822a103e0a6) (b1aN b1aZ
 (b1aU 0x561506167585431274974264233210a8765431209d63253c329a1084eb18aa6194d004a6f8c130eca248613aa7097865213409d5343cc32809a14de98300d10910c11411a103e0c7) b1aZ))
 (b1aU 0x64175851627473514682566743543232010a9875043214fa1854c3aa0190a7d0a2a61d50c0853e849530ea864029f42269857043214f92834c2ba0190a7c921a615d0c0853e488d30ae864029f24296587043214f8c84b2c3a0190a7c6225961d0c0853e3092cb0e864029f182d01501900e103e185) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xd459895cd484dd9c50d55008508c1e61944d082a4321a02a04214e0490610a803e028) b1aZ)
 (b1aU 0x1959c10d54c09e0609995150c50c88425da14c49025b710aed34806432ab80978651324096da82bcb502190caad0301504921121108e403e087) b1aZ)
 (b1aU 0x638760245015652447155271123430987653421072e1844abb2091838e9426195d084c21646112ace2486109a2489657312407a0c8688a88c04910e003e0a6) (b1aN b1aZ
 (b1aU 0x1585109d95449d819d04d5114c084c8259e14d0482476212cf0a682414a9909678543120a44c44c3b29a1084f82c3405408429a0920c203e087) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRLRR : E19B.Tree :=
  b1aN b1aTRLRRL (b1aU 0x422993b03218ba983ac30bb4298b242a189104bc32a10980e79425e194904c073c912f0ca4286039e447a956432101bf202bb4c0a1900bd8415da6104c805ec10aed30862402f60479865421301cea83cc32920980e7521e6194850c073a894f2ac8642037d40756981432017a883ab4c209900bd421d5a610c4805ea08ecb508420617c50765a8241030be243b2d410a0185f1115da2450c80584a0aed12826402c2485768943120161222bb44a190809c9095da6050c8042460aed3082640212285769843120109123ab448a1900b0541d5a2504c8058290ead12862402c1447568943210138a13ab4c0a1900844c1d5a6104c8042250ead30862402112476589143200cc683b2c4a0990066321d96250c48033189289c006103e444) b1aTRLRRR

set_option maxRecDepth 100000 in
private def b1aTRLR : E19B.Tree :=
  b1aN b1aTRLRL (b1aU 0xa18dd515cd892019094dcc0a19d61d1950c8441d96a4c8410298a0ecb524620814c48765a9213040a6223b2d49081a053109d9668c841029860ecb344620814c287659a213040a6123b2cd1081a05308a196a4c8410294a10cb524620814a48865a9213040a522432d49081a05290a19668c8410294610cb344620814a288659a213040a512432cd1081a052889a16a4c8410292a0d0b524620814948685a9213040a4a2342d49081a052509a1668c841029260d0b3446208149286859a213040a492342cd1081a052489962a4c8410291a0cb15246208148c8658a9213040a46232c549081a05230996268c841029160cb13446208148a86589a213040a45232c4d1081a05228bc006103e403) b1aTRLRR

set_option maxRecDepth 100000 in
private def b1aTRL : E19B.Tree :=
  b1aN b1aTRLL (b1aU 0xc40a93026e106ea460a8d0ec864ac4904a6e220f52ac286400f6507a9564132007b243d4ab2189003d911ea5590c84023c80f52ca286400f6307a9654132007b143d4b2a189003d891ea5950c84023c40ecb30842060b610765982410305b043b2cc10a0182d8129e55850c801eaa14f2ac826400f548a79564312007aa253cab219080475029e59450c801ea614f2ca826400f528a79654312007a9253cb2a19080474819d6610840c16a20ceb30482060b508675982140305a8254bab0a19003d342a5d5904c801e99152eac862400f4c4a97564321008e6054bb28a19003d2c2a5d9504c801e95152eca862400f4a4a97654321008e5032bcc2108182d24195e609040c16910caf30428060b484765a84210308a283b2d412081845121d96a08500c22888ecb5242068104427658a4210308a183b2c5120818450a1d96288500c22848ecb344206810422865a93210404528432d491882022922196a484c10114890cb346420808a308659a2310404514432cd10982022891a16a4c8410112a0d0b524620808948685a921304044a2342cd190820224c1a16688c41011250d0b344260808924658a9321040446832c5491882022321962a484c1011188cb13464208088b06589a231040445432c4d10982022291c106103e763) b1aTRLR

set_option maxRecDepth 100000 in
private def b1aTRRLLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x21bb2aa3b2c19230a2992a31089900453b2a190852d806a19d4d08428fa0330cea684034842198765234109a8c0cc33aa09184c850641444644a41240e003e0a7) b1aZ)
 (b1aU 0x7606147523635446154254321087965432107b64243cb2a18903db20aa5d950c8421860952eca862410c302985763210486580d432ba11883a2892a195d084c1d144514cea48620e89448a67524130744a1608a21185681a803e126) b1aZ)
 (b1aU 0x32a40922b8c1b312399caa0923a909908054c32a1900a0d18aa61950c841068c3530ca86420a746087695432105362143b4aa1900a9b1061d964c85014c8450ecb264208a64219876524310519214c3b292180a8c90625d9508c414628512eca84602a314187965432105186143cb2a1900a8c30661d950c841450c530eca86402a2861c21422423a003e1e5) (b1aN (b1aN b1aZ
 (b1aU 0x30aba10babb0a2b19322281a1190844b3a909a0549086619d4c0492a1283902c0308520890910e803e048) b1aZ)
 (b1aU 0x3ab1a12a3329a2b232ba09c090990044bb2a19084bd8a1d65a8904c256c4130eca684212f5305796a4213095a904c3ab2189048708641444682a40c40e003e0a7) b1aZ))
 (b1aU 0x32b91c22180ac382a43389b3a420b2891904c3b29a1081f9a4261d950c840fcd1130eca864207de8295a78210433eb404c3b29a1081938c261d950c840c9c50cb0f4864207ce20987651430229b084c3b2a098114d822619d490c40de92130cea846206f48898765243102ee184c3b2a11881770a261d59084c0ef52130eac4826077a8898756213403a1424c2b3a109816a9426159c904c0b549130cae842607c23098657241303e1144c32b909a01ee89225d59084c0f632112eac482607b188a88c04910e003e2e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc0a860a24ca2ecac6eea22486468152211301510940920e003e008) b1aZ)
 (b1aU 0xa90298a922298a11a190a8624aa0b20d106103e006) b1aZ)
 (b1aU 0xea86ae8cc86a50e2a8ae2cc285026440130eac64280ec42298675431206f921543ab1892037488a25d9484d017f30512cea42680b4142897561234058c91701911141420e003e0c6) (b1aN b1aZ
 (b1aU 0xa4d0e6802e0a82ace8ac8e2a268446130cae846213ee226587a430219ff1054bb2a1900caf80a2559cc90424590530eca864212142298657431209f9114c3ab209904f660aa4301510940920e003e0e7) b1aZ)))
 (b1aU 0x1bab22403192b9b8340a92b24b242a1909084c3b2a19080b721261d950c4805b90530cea864202dc44986754312016e214c32ba19080b70926195d0c4805b84530eca862041838498765430120c1c13b2cc219080f4e02619d50c4083068930cea860241834276958432101e9a04c32ba1881060c926195d0c04830644ed30a864203d320a9765324101e58254bb2990a00f2c0a61d950c4087660330eca486202ba84987652413015d414c33a921880ae912619d4904c05748530cae486202ba24986572413015d1144bb2a11880ae61225d95084c05730512cea846202b944896754213015ca144b2ba11880ae4922595d084c057245842840e103e3c4) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x329ba0329a022b11a93b18ab89109a0452b389a104e1442255d9048c28f8a130eca846214725098765432109ad184c33a992084a264344422602510940e003e0a7) b1aZ)
 (b1aU 0x201abb4329aa391b1a41a2ab0938909004c3b2a118839d889961e908c422cc4114eca86402e2e02987654231081e924c3b2a118841f4895a5e88d0422ba4152ace46208b5d0298756321408a6114c3ab21081c3f08661d59084c1f844512eca42680c11828975612340898914888a0d05420e003e186) b1aZ)
 (b1aU 0x20cac0a2e60a8eeca88a70cec648644212ed0a86240cd461a9865431206663043b4a909823311065d960c84119784350cea62048cab01a68751302465540cbb42a18092ba8861da544810d922830cf2a42086c90c1865972103456c30e04a21221211a403e146) (b1aN (b1aN b1aZ
 (b1aU 0x565612426345112214433500ca162211301450510980e003e009) b1aZ)
 (b1aU 0x654054105476657213577362123324089765420139b8c0d4b3a92081cdc50710d04920c09240e003e047) b1aZ))
 (b1aU 0x191c0518819151966055c58d1cc884cc25e1590c0853b542d4f0a680249d2a098a56420312dd414c532a188116ca069e5608c41095442f30ca864029d9c1a6758341024e8e044d32a118096e612269590c048b6302f530a460284a94198765432104d8744c3b2a1908268386615d8410c9321c0cf52a84062480c267a953201423c60bb52ca1180920291da964c84108f142f2b0c4602896861c8948a4830803e245) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x6c8a6b02e884aeac2c2824c84601642113014a0520920e003e008) b1aZ)
 (b1aU 0x11941461d8d91485190d5491c48c8c0261d94c85024a648f2d144620923b20a87564023192d40cc3ab02109c82886a0c84844940c40e003e087) b1aZ)
 (b1aU 0x2c0ea8804c2e0c8ce6b0708a8e664a24152cea42680feca8985a6304127ee504bc328a1183df206259d448d01fd560f0b4c06824fdaa0a7865412307bd40e04a20c20b08c203e0c6) (b1aN b1aZ
 (b1aU 0xa08eac404cac48e26c86a286462130eca42861442c47865a43021a1960543b2881a14d0907015049211a1841a103e067) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRLLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x6274101260615457274635453432107698543102a5e113b4c2a189052f08661d9448d028250530eca24609412818967521340a08a144b3a90982504507205806088a0980e403e0c7) b1aZ)
 (b1aU 0x302a03b229a02b389b2aa1911a38991084c33aa18813311066195d0c4099884330eca0284700a81a86750314287120d432b818a143888625d9440c920930314cea60285109418a6573014288490e10a11211810e803e106) b1aZ)
 (b1aU 0xae2cec2084b086ac0a470ec66a86482410ed2a86402bec4189765243105c5a43b42d182092dad021e59508c41715a0f0cb406824b6ac0865972104356120e04a21220d086203e0c6) (b1aN (b1aN b1aZ
 (b1aU 0xa84c68caa4c28a8a44262860151241430642a11240e003e008) b1aZ)
 (b1aU 0x300a82c0b82930baa31a239b2191908354c2a1810cd588280c82888c41440e103e027) b1aZ))
 (b1aU 0xc0a840e8b0c700a8c2e68aa864e64c2642130cea462806b442986752310435a20cc32b918a01ad08a6195c8c410d68430f2ca648205938287965324012c9c0bb2cc21908230e01e619490c40b169130eca648205834298765324012c1a0bb42d20190a28d01e615890c40b165130eac648205832298756324012c190bb452a0190a28c8261d9508c411260530eca846028930197865432103b1414bc32a19009d8a0661d9490c410d48530eca4860286a419875624310435114c3ab12180a1a885e619490c40f3304f30ca4860279981897654321043ca144bb2a1900a1e50625d590c8410f24512eac8640287921c21412440e403e3a5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x10208a0c68e2acc484ea82648a246180a80c888a0d21420e003e008) b1aZ)
 (b1aU 0x1459501d94858d05e1095d510c8c84261d590c806403854ecb0684031f9c09876543021900d253b429a010c7e68280c44844c214826103e087) b1aZ)
 (b1aU 0x15d808e15194c949d0d9145d22450c8425d9610c841ee84312eca28460db32889675124306d9923b4c2990a0348c821e595048c1b65610d2ea42860db2a479685231406915043b4aa109836c9c219e54904c1b64d0f30ca42680d2260987654321063910e02a21222221c103e166) (b1aN b1aZ
 (b1aU 0x41891c40951cdd951d49950cc84261d950c8428b8c530eca864214546198a7643102a263044b3a89201cb31066195c8500e5984330cae08463282218967540231940a0cc2bb1081a49218704510908c09681a803e107) b1aZ)))
 (b1aU 0x47516054465173836572981574386322107968542310316b04c3b2a190818950a5e1950c804c3a834d2b04862061540978564321030691534c29218818148225d9484d00bfa0512eca428065f50198765423102f6344c3b2a118817918a269d88050cbb8c12cf0a624805d44296785412032e620cb3ac1892012708a9da144c900b848530eca846205b9c498756432012d8e143b2d2181096a701e619504c80b430530eca846205797098765423102b8b24c3b2a118815458a169d84090ca62c114cea64280501428a6754210326ca0c532b990a011a48a5a9d48c500b318530eca8624046062c09241842a103e385) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x549558d14c94c44990c90500310d44920e09240e003e007) b1aZ)
 (b1aU 0x6a028ecc084aa82eac48cea442866112cae48260b8244896752143073d1444b3a920983968926159d084c17030930eca24860e7930987654213072c92690a91089808e003e0c6) b1aZ)
 (b1aU 0x30291b2a3b183a28b91a11b2a099084b43a990a036f10a59e150840db68832d0ae64280dbc2296758421036da10bcc3299200aec505e6158c900576242f12ca48602b90c178956243015c850e04a11241c127003e106) (b1aN b1aZ
 (b1aU 0x102b02bb21381a8b22ab209a118843b4aa0901ced10708504910a852116803e027) b1aZ))
 (b1aU 0x15184109cd9d0541c9194c494c85019625c0490d3b90550b2e204869db027a85621340508d14c3b2a18902826816629c84c1136308b314e420689a1826978a130243409434bc50902199a4895e628c4090d0160af31442086668a2c495416406103e145) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x8a4cc06a86ea8ec26cea642a824180a80c908890a1920e003e008) b1aZ)
 (b1aU 0x265051634754727465474132310876953420196620cbb2c1a100cb108702510910e05210e403e047) b1aZ)
 (b1aU 0xa04eca6c804eaa9026e70cea46c86422112eac62840f02c87865a3042182d6044bb298a103c0aa1e1a94c10860b5414f0ca0684301a819875613420780e843b2d01a10c1670261d944d081e03610ed4a06843059a07a8653042180cc0e10a1121230b0203e146) (b1aN b1aZ
 (b1aU 0xecaa8a08e4cc0e62a8446ca28664212ecb086421481c0987654320199cd153b42a1900d1e68282481884c414426103e067) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRLL : E19B.Tree :=
  b1aN b1aTRRLLL (b1aU 0x50c161d981d4d2251d61d4d58509d0c9888425da150c84068cc130eca8640233e44987654302119f214d3ab1a0810cd905aa5610c84065c8134eac68204326249a7563401219311354c2a19080c788261d950c84055c0930eca862402ae02987654310213300bc5329a1008c5311e2994d00846298552cb06842030cc087965432100ca4243cb2a189006520a6a1950c840608d1350ca860422fc649a8654320117e314d43b082190bd181e1a54c904054888f0d2a642802a442786954210312e20bc32c99208059091e1964c85002c845350ca86402313449a86543021189a13b4ac219080c2d02a5d94d08403260952eca682401930278a6534210181383c5329a0108be991e2994d08045f4c4b14ec028642f260a689523410151225344a918a00a890a9a2549040c4b4834d0b24682016224a6859231400b1113d34a9920807e511e9a54c85003f2850d52a468201f8c486a95231400fc61432d3992080ba1921969cc85005d0c5441441a103e5a4) b1aTRRLLR

set_option maxRecDepth 100000 in
private def b1aTRRLRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x118d5d5159e08c5191cd08d4844c80241444642a21280e003e007) b1aZ)
 (b1aU 0x15019c9c14d0109990589550c4c84c1e2594904c1ad904f12ca46208d3c8187695321046ca20c3b2ca18812e3086259d44d009fd6030ed4a24806c42416987514302650c0e08a20ac0b10c403e0e6) b1aZ)
 (b1aU 0xe30ac80ac828410ecaa6c90eac646642130eca86420ad601987654321054690d34c2a19082b34826195c850c158a032ecb042860abc21a68753410255940d33c2a18812ac906a1d588d0415530350aec64820aa941896574310253c90c90890c09120e203e146) (b1aN (b1aN b1aZ
 (b1aU 0x604a068ac8c4ca8ca822641822884848c2c09681a803e008) b1aZ)
 (b1aU 0x19d444151d5181149a1ccd5188d0c841aa6150c84269c4130eca6824133a64978654321099d313d4b2a18814cc98281484882c21481a103e087) b1aZ))
 (b1aU 0x28812c39b2b834121b420bcaa3391a2190854c2b2190820cf02a61950c8410674130eca864026ab829876543210351c0bb2cc2190820ae021e5590c840d86890f2ac864026db427685a430213d9a043cb2a19081b0c921e5950c804db644ed14a860427b32098765432103c9814c3b2a19009d6c0625d5908c40d859112eac846026dac27865a403213d96044bb2a11881b0aa225d9508c04db544f0d4a806427b2a097865423103c9414bc32a11809d6a0661d9490c40b848530eac486205c2229875624310360e84c3ab121809b670a1d96810c84f638130eca486206c1b0987652430136cd143b52821909ec681e619490c40f2304f30ca486027598189765423102e0a144bab2118817048a1e5950c840b81850f2ac864205c0a2c214224246103e465) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x185414919098505891890c4cd4261d58d0086a050350641430644920c20e003e028) b1aZ)
 (b1aU 0x4767604535476534327457635213221098675431028ea20cc32ba18814750865e1940d04a3c50350cea062851b241a8657031428d910e10a11211811e003e0a6) b1aZ)
 (b1aU 0x1951d50c151811951c54d8c9cc48842a61950c841e98c12d0ea46208db44198657321406da11604a21221a12a103e066) (b1aN b1aZ
 (b1aU 0x654351602526565117382214334098576431209f51144bab1a1084fa49322582602a40a40e003e047) b1aZ)))
 (b1aU 0x90e1d961d950c9890d0dd8d58849c5504401aa5610c08468c88d52b086402346426a958432101a320b54ac21908111901aa6150c08468c48d530a86402346226a985432101a310b54c2a190811188261d950c84087c0930eca8624043e02987654310221f00c3cb2a19081032121e5950c480819050f2ca8620440c817869532410202223c34a990a0101109e1a54c841080882f0cb264820404247865932140202113c32c99082101086a5d94d08408160952eca6824040b02a97653410220580d344a91a081009129a2548c500804854d12a4620840241a685923410201125342c918a010088a9a1648c41080443441441e003e3a4) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xec28c8a680a4ecca846caa860642420d0f2a8624140a248967523410a6ca23b44a990a052a49320580842c41440e203e067) b1aZ)
 (b1aU 0xc0b06b048e4cea68eac8824ea8626420114eca86402f3602a87654320179a814c3b292188452a0a619d508c422948512eca486211498289675423108a4a1490891091908e003e0c6) b1aZ)
 (b1aU 0x4a02ecc2a8cea02ac864eac886642130eca68204d4501967853410269e20e08920c115096203e046) (b1aN b1aZ
 (b1aU 0x8d50d85c150d9895c919144c84301508909141c826103e007) b1aZ))
 (b1aU 0x1c1584921950c91cd955c504d9c915cc480229d950c084efc0914eca8640277e02a8765340214cea2543b29a100a6750965aa0050c93da8152ace240868e504a956712403472814c33aa118824d112619d5084c12688530cea8420689c41987564231047a124c3ab2109823d08aa1d9490c40f550950eca482607aa828976542310480c244bb2a109824060a699d48d040a428934cea4628052142920c85240e003e245) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa04ec64c6ca8a24ca6ca88226840120a28322508920c08e003e008) b1aZ)
 (b1aU 0xc6a8e80ca602a4d0e2ec862c24468a130eca684212a59059a780321494ec0452b389a104a54422595cc49023f92130eca8462122a909876543210931184c3b2a11884a264324422602510940e003e0e7) b1aZ)
 (b1aU 0x1841d481c5891c14911cd558d0cc842a1d58d0805d198550eac68420e8cc1a9658342108226043cb2891a036720a1e59448c11b390330cea24680d6c4298675123046b620cc32b891a02f308a6195c48c117984350eca84260f0b02a87654210378580d4bb2989203ea50aa5d94c4811f52830f2ca26480c48c2879651320462460e04a10a41341a403e1e6) (b1aN b1aZ
 (b1aU 0xac0a6c88ca44a6ca2c846428260130aec8624143b01a97563140297910cd3b28a1814b450728522908a20c80e003e067) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRLRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x202b02b21bb2ba09ab9b223989911083b4c2a1908532c8302501844a40a40e103e027) b1aZ)
 (b1aU 0x3280a380b2b921b2839943b19aa192090542b498a1044d30255e1850c821a882eb0d22684113340a75864132086920e02a20a20d086403e086) b1aZ)
 (b1aU 0x33a01b22a32932a3821a929b899108622a21221221c103e006) (b1aN (b1aN b1aZ
 (b1aU 0x1b28b0a283109ab231aa18211928833cc2a118853e889da25490c429f245902c0421608a40a40e403e048) b1aZ)
 (b1aU 0x1024617501642635463755243310a6875312409b140d33c2899204d890701521921121820e203e047) b1aZ))
 (b1aU 0xc0e70a6b084e4ce6a8aec88c6628502420112eca8624080e2489765432104071132c3d2190825788229d950c084c7c0914eca8640263e029876543120406924c3b2a19082034895a1e90c8412ba4150eca8604263d04a87654320131e814c32b992082550926195cc85012a84530eac862048c4219876534210489424c3b29a090244a0a61d950c8411e44930eca862408f2228976534210488c244bb29a09024460a25d950c8411e24912eca862408f122921121a08e003e2a5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa46a8c8c4ac2848ac2864260148641444684a40c40e003e008) b1aZ)
 (b1aU 0x321bb02a29020c39ba3219b28929908534c2a188148748300c90890c09120e203e027) b1aZ)
 (b1aU 0x863025475426045356768125732113240a8765243017ab24543b291a083d3909d6698d0841e7c8114aec62804efe028a765423017aaa8453b2992083d35095e6990c841e7a8150aec26804efd02987654312066e214c3b2a1900b2110661d590c4818284550eca26840eea428a76531420774a1484642a40c40e003e1a6) (b1aN b1aZ
 (b1aU 0x298322b82a293438bb1a29b89a110844bb2a09904b8b21e1968810c67e58112cea864213b2a898765432109e1523cb42988214e2a83085089051118096203e0a7) b1aZ)))
 (b1aU 0x2a6e4acc04ea30ae492ca86e86864210f2ca864206dc84879654310236240c4bb2a19009a0b2225d94d0804cd588b2ed42084664ac097865342102f1424bc329a09017aa0a9d6188d004c148930eca68402681d09876543201334e24abb500a11992701e61950c840bc308f30ca862405e9827a58632401304a23b4c2a190814a311da6150c4089f1830f2ac864204a8a4c214223132103e225) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x119d8114d1d9950cc51dd8c548c5448308508909109809e003e007) b1aZ)
 (b1aU 0x20ab2a32921b892b93223099189804c33aa1900c65611629a40490e30b0152eac26048b8504987654321073a424c3b29a0813a720669d948d0417330934eca48260bb982a9567324018b8926228a0d05440e003e106) b1aZ)
 (b1aU 0x382a02a1ab3924022b21c0b12b998909054c32a18903bb1821da548500ddc88330eca46820ba1c48765a4302170ce04c3b291a083645a261d948d041ae2c94d0ea62084d01607869512043618a0e04a2122150a4203e106) (b1aN b1aZ
 (b1aU 0x1181501189cd5059849c5d0c48cc94380c848a0a09140e003e007) b1aZ))
 (b1aU 0x1cd1591c994d8150c8c9e0c5921d904854229d950c08527c0914eca8640293e02a87654302149e82543b2a1900a4f40a61d950c8412a84930eca86240954229876534210499424c3b29a09024ca0a619d50c8412648930cea86240932428976534210498c244bb29a09024c60a259d50c8412628912cea8624093142921121908e003e1c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x8626ecaca82c64e884ca24a4860148a48448602a08c20e003e008) b1aZ)
 (b1aU 0x7625054526435052443171342310a98651432097a304c32ba18814b708708504910a91211c103e047) b1aZ)
 (b1aU 0x716250751625741646256237544332109876543021846124c3b2a1900c2308a61d950c8421560930eca862410ab02987654310284980cbc3291a0838ca125e1948c501c6504f2d0a64820e31447968532140718a1640b008a0980e103e126) (b1aN b1aZ
 (b1aU 0x329a32b90b2a09aa3a91ba0891a1004d3ab218904dd81261d58850c27a90930eca48621232448967543210a51124c33a9a1084c4492a4422602a20c80e003e0a7) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRLR : E19B.Tree :=
  b1aN b1aTRRLRL (b1aU 0xe80a27006a2c8e864ac04ecaca2e844260b4d2e46208335085a6972130419a822d34b9081a0cd4095aa5c8c41066910ad52e426083348456a972103419a412bb45021098790a15da280904c3c848aed14042861e4228a69723104199844534b909820ccc1229a5c840d0666050d52e462083328886a9721304199424354b9081a0cca0a5da281084c3c4512ed14048261e2249768a021430f11134ad402109878521a56a00904c3c288d2b50042861e142659a8042130f06432cd401209878311966a00850c3c185940d806103e304) b1aTRRLRR

set_option maxRecDepth 100000 in
private def b1aTRRL : E19B.Tree :=
  b1aN b1aTRRLL (b1aU 0xdd95060190c55d01c58d4995d50c8de10842a55d850c801f92152aec826400fc88a95764312007e4254abb2190803f20aa5d5850c801f8a152eac826400fc48a97564312007e2254bab2190803f10a255d850c801f52112aec826400fa88895764312007d4244abb2190803ea0a25d5850c801f4a112eac826400fa48897564312007d2244bab2190803e90a615d850c801f32130aec826400f988985764312007cc24c2bb2190803e60a61d5850c801f2a130eac826400f948987564312007ca24c3ab2190803e50b900e103e303) b1aTRRLR

set_option maxRecDepth 100000 in
private def b1aTRRRLL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x741543657423650517665147203132079865421309fd283cc32920984fe92261d94904c29132130eca84261489888976532410a5c5844bb291a0852e2a340540842c886106403e0c7) b1aZ)
 (b1aU 0x1884d509458d4591615c99cd010c84261d9450c81d988550eca82640eca428a76543120764a1720920a20c20e103e066) b1aZ)
 (b1aU 0x65467482155687421318735421287632100987653421052d424c3b29a090296a0a61d94d04094b50330cea86420a5a44986754312052d214c33aa188129690625d94d08414b30912eca68240a5982897653410252cc0c4b3aa1908296512259d50c4814b28512cea86204a5941e41242240e003e185) (b1aN (b1aN b1aZ
 (b1aU 0xc8a6aa4ca8484ac862428266018a2a1301508940c40e003e008) b1aZ)
 (b1aU 0x282302338829323aa1b2439a8991908354c2a1810cc988281481888c21480e803e027) b1aZ))
 (b1aU 0x1032ba23829b02a29cc30ba319123a89908543ab219081ff322259d48d0410098530cb4608427c4c0a8765432103fe5444b2b91a0820128a61a94c1084f894130eca628407a48298765314023b240cc33a98a1017f10a6195cc5080bf84530eac684207fad0a967532410401613c32d01a109f0b0261d94d0840ff56152cae64820802a2786a5034213e150543b289a101e8a0aa1d944d008ec50350cea268405fa42a8657134202fd11453b2a18901e460a61d950c840e218530eac86420710a2c094418416103e2e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc0a860a2a6c2acc6aec622486448154211301520920c20e003e008) b1aZ)
 (b1aU 0x2158d9d5d948589d50150c9c8518904c42a61950c481d98c3530ca862411dc6087695213048ea20cbb2c190824710861da54804d2352830cf2a042691a8c186597210348cc30e04a21221d024203e0e6) b1aZ)
 (b1aU 0xc9d5905955a10d84a09d560d1c490c0261d950c481e5c4930eca86420f2e229587a3210479310543b2a1900b47812a1d950c085a3c0512ace46280b548489567234105aa414c3b2a18902d909261d950c8416c84530cae64820f1a24986573214078d114c3b2a190838861261d950c481c430530eca86420e1124987654312070891548602a21280e003e1e6) (b1aN b1aZ
 (b1aU 0x5cd495c5951c104dcd94951188c481da2544c8127c8452f0ca8426142a829786542103a0940cb43a9892049a30b205806208a0b08a403e087) b1aZ)))
 (b1aU 0x3a0b339202298a2bb1029a3931a990854c3aa19008e508aa61d50c84072842d30ae846023924269857423101c920cb2c3921808e460a5961c90c4072302cb52e642803f8e265a97321041fc70cc3b2a19080fc3826195d0c0847418930cae862043a8c298657431201d460d433aa01908e82a2a19d504c087514550cea826403a8a18a765043211d038453b28a1810ea18a29d9450c80750c3a42a432403e244) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x5017467346465341576533573212200568a703241a6ea044bb29a10853310642422642940c40e003e047) b1aZ)
 (b1aU 0x80ca4eac6e84ec6aac6e28c4a8626240114eca8640306e02a9567231048a2814c3b2a109845308a61d9484d020a48512eca42680cd982896752134089ca14888a0c85420e003e0c6) b1aZ)
 (b1aU 0x301a383b0a2c33ab920932a22b890991844bab20091b452422595cc0851a186134cae64028d02909a6572301467d444d2b39900a2dc9426995cc80519e46134cae46028cea288a75642103670c8602a90c10908e003e106) (b1aN b1aZ
 (b1aU 0x148195c15cd1d518859d1894c8504c302502921121908e003e007) b1aZ))
 (b1aU 0x11459949d409d01184c5d15d948c84c261d94d0480c3c0530eca6820461e0167958230412661133cac1180a133086a5e14c81049948552f0a640284ca417a9563412030cc13d4ab1a08118660669a148c1049928534d0a460284c94176a5832041264513b52c1900a13228669d94d04812f0c534eca6820497861a113119229003e1c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa4ace20cae8a28e66ea4286644c189280c88604a40a20e003e008) b1aZ)
 (b1aU 0x149d859449418514cd15cd108c4225d9484c1250a0312cea6824127ca4986a71203493a5044bab1218848108701450608b04c416203e087) b1aZ)
 (b1aU 0x18551c0589011854d950d8914c9484261d9490c41bb88550eca84620dda428a76543210764c1720920a20a20e103e066) (b1aN b1aZ
 (b1aU 0x11a0c954d59d095d9c48c9504850c0291301520921120e003e007) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRRLR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1cd01941159155185950884c48c322522602a40c40e003e007) b1aZ)
 (b1aU 0x329a23292a339231b0aa291908980453b2a1900c2780a29d950c84213c0330eac6408303c22987563201481e10d43b292018c2090aa1d949004e1048314eca86240f51828a765431027a8c0d50910c91480e003e106) b1aZ)
 (b1aU 0x30b820bb29ba902b1a9a314bc21a11084c3b2a1890307186a61950c481818c12ed0a42608bf44197658431025f610cbc32a11882f2ca25e194c904174642ad34e40628b5320987654201359d80cc3b2921882f2ac261d948d04174542b2d4e04628b52a0978652401359d40cbb2c21810aba8866159c4810d602432b0ce42086b00a1865972103454830e04a21221211c403e206) (b1aN (b1aN b1aZ
 (b1aU 0xac470e6acae828a6c84a2842640148980a82488640a40e003e008) b1aZ)
 (b1aU 0x32b83aa18c1b2a0ab0b221b90a191005433aa0190cd490690c84884a40a40e003e027) b1aZ))
 (b1aU 0x7305643654784061857536492537421221097865124303b2414bc32892019d9206619d44c9010d88530cea2640886c419865713240436114c32b8990221b0865e15890c04af6852f0ac4862057b417695824310491a04bc329218095ec8a5e19490c40af642ed30a4862092320a97652134048d8154bb290982246c0699e14c49009d4854cf0a624084ea41a67583124027511533ac1890213a88625d94850c0e730512eca4280673981a976541230420a154bb2a0901a10506a5d59048c10824552eac8240684121c09421480e803e305) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xac642eac8ea6a486aeec680264421902c03085088c0a10e103e008) b1aZ)
 (b1aU 0x10750674584634657615252424332109876543120901322c53b09021c8498282441844c21481a103e047) b1aZ)
 (b1aU 0xa60ea490c40cb0e2ac8c868e6428642130cae64208f742168975142306ddc433cc28992036ce05d9628c1085e3700d0f2a82460dbb5067895312406d9a0bb42d01a10bc6d01e6195048c1b5660f2d0a28460dab2876985321406a590bb4c290a1834ac8261d94850c1986032f0ca64820ed281976852341076920cc3b2a18902f8885e6195048c1dc302f2d0a28460ee14189765432105f490e04a05242240e203e246) (b1aN b1aZ
 (b1aU 0x10d5d144da1d5c8d5c85958c488d00261d94d084254c910b34e860253e6409876542310989284c3b2a19085188c2c8422602510940e003e087) b1aZ)))
 (b1aU 0x300a81b292b123a39ab0cc39929424a19084c3b2a19081ab18a61d950c840d48c3530ca8642069c60876954321034a2143b4aa19009a31061d9650c840d28450ecb28640268c2197865243012c9344c3b291a0096499261d9490c04ad4c4b52ec0864253a60987652431024d214c3ab12188126889e619508c04b22e112eca648025916489765423012b4b152cbb2019094e58225d9508c409328512eac846204992278965432012c87843cb29a1009643a21e5950c804ad1c552aec86042538e0879654321024c6143cab2190812628a61d950c840a10c530eca864024e061c214224238103e365) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xd9d8151944dd1594d05159c904c48300d10908c21211e003e007) b1aZ)
 (b1aU 0xa20c42aa0c26c64a8c6a8648821314ac68042e8a82a89654310273140d4bac118822f088626994d0805d1309152ac86024e61819a785230145e0a0e44a45241840e803e0c6) b1aZ)
 (b1aU 0x480caea8c0ca8e8c2ae6486e2664214d2b068420e7540987652134073681543b2a19083991a22699cc0491cb8c12cf0a82406bb44196758314205ea11604920c21611a103e0c6) (b1aN b1aZ
 (b1aU 0x29b031aa212b2ba1b389a0991084b3ac21081cf308701508921111982c103e027) b1aZ))
 (b1aU 0x1d80d4940d9c4150d9d890ca0d15c990484261d950c4812390530eca8620491c81986754312048e214c33aa18812471066195d0c4812384530cae8620491c21a87654132044941543b2a0981224a06a19d504c811248550cea8260489241a865741320449115432ba098122488629d9450c811230514eca28604891818a67514320448a14533a8a1812245062995c50c811224514cae2860489121c21421820e403e245) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xa02a08aa6ecc4886e8426642182288484884c055116803e008) b1aZ)
 (b1aU 0x2065546031754765426471432310876953240197220cbb2c19200cb708702508920e05210e803e047) b1aZ)
 (b1aU 0xac4e68a62aec902e4ca48f04c624860130cea86420f2d8898675341207a2c22cd4382109c2360261d94d0841e5aa130eca86240f4544598a740213846a0543b2a1810b394122559cc8501d690912cae46280eb444987653421082cc24c3b29a09040860a619d50c8420b28930cea8624102142987654321070492622602a41240e003e1c6) (b1aN b1aZ
 (b1aU 0x306507215656437475647345412321097865342019cd9232cd3a0811d28c8300d02908a40a40e103e047) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRRL : E19B.Tree :=
  b1aN b1aTRRRLL (b1aU 0xabb21cc2182c3b4038a31bb1a3291a92110844bab218900bf91225d590c8405fc84f52b06842035640897654312017f1244bb2a19080bf889ea614d08406ac4150eca684202be04a87653412015f01543b29a08109b80661d590c4805fa8930eac864202fd42a7958342101aaa04c3b2a18900bf49261d950c8405fa454f30a68420355208a7653421015e82453b29a0900af40a29d94d04084da02ed12a648201744476895321400ba213b42c9920805d091da164c85002e845512ca6842020a84a8965341201054154b42921880a8912a5a14904c05448552cb0486202a224a96582413015111454b29a1080826122a594d04804130534d0a486202a1449a68524130150a14d32c121880a849269960904c054245241840e103e444) b1aTRRRLR

set_option maxRecDepth 100000 in
private def b1aTRRRRL : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xae8206c8aa46e80c8e22ae8a4c62640f30ca6428140a509876524130a54c844bb2992085302c340540842ca06106403e067) b1aZ)
 (b1aU 0x1015e05898dd5950d4511cc4d098c4880261d950c80577c8530eca86420bbe41759a64302188320453ab218813f580a29d590c481fac0350ace26408f9d02a8567132407ce80c4b3a98a1043b10a259d4c500a1d88312eca628410dc22897653140286e10d43b291a0831890aa1d948d0058c48314eca86420ed9828a7654320176cc0c88650a40a20e003e1e6) b1aZ)
 (b1aU 0xe6ca8e086c0c28ab024c6ae24ca24468130cea48620b859059a68102435bec044abb01218add44261d9508c415092112eac64280af29098756341205952844bab210982da64225d588c5016c31130eac68240b595098756431205a8a4628888c04910e003e146) (b1aN (b1aN b1aZ
 (b1aU 0xae688caa2c84e642cc2a24468601a12113014a0520920e003e008) b1aZ)
 (b1aU 0xcd8115d2188c95d58d21c58550884301510911111109c103e007) b1aZ))
 (b1aU 0xc850e6ae68c28eca8470ea64cca302460130cea486207dd9098675423103eec44c33aa19081f7611669a08410d15b0130eca842065451098765241032a2844c3b290a01951412619d490c410992130cea8462084c889867543210426424c3b2921882210c261d9508c411085130eca864208842489657421303a14844b2b920981d0a222595c850c0e850912cae842607ba3089657241303dd1444b2b90a181ee89225d59084c11432112eac482608a1888975621430450c244ab3a109818c5422559c904c0c629112ace4286063144c84c04910e003e325) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x118058148d94985588484d14d0261d950c842a2261942c44226028a0a20e003e028) b1aZ)
 (b1aU 0xd042aa26ce6ae4ca902e844ac6286420130eca286411dc4298765143028ee20d43b2a099047690aa1d9504c0a3b48314eca862411d9428a765431028eca0f20920a20c20e003e0c6) b1aZ)
 (b1aU 0x4188d994c5c09518dd15d08d50c84261d950c805ed8c530eca86420f6c61a9865432107b2304c3b2a189036f10a61d950c409b78832f0ac68240dbc2297856341026de10bcc32a19083a4609e61950c805d2302f30ac46820bc92279856234015e490bc4b2992082f2309e2594c90057918330eca86420ba86298765432015d430e04a11241a82a803e1e6) (b1aN b1aZ
 (b1aU 0x2a2a32939a22912b0a31909898044bb2920984bc60b114848a0d05440e003e027) b1aZ)))
 (b1aU 0xa8233a02b103a299ac3b309a4123a990903b44aa190814b28aa5a150c840a49410f2ca8624051c82879654310228a40bb4c2a190814b18aa61950c840a48c10ed2a8624051c42876954310228a20c3b2c990a014308a1a9d44d080a05050cf4a268405024268a7531420280c1343d298a10140509da6150c4808b144ed12a8624045862c21421908c403e1e5) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x8c082ca4ca884aa282ace42666012f0d4680434eb20a95674320192910cd32b9a10849448b21581848a40a40e003e067) b1aZ)
 (b1aU 0x60ec80c684c0a866a2e2ec4e2a624a48112aec26840b1c42985671432058e1154bab18a102c6a0aa195d04c816344534eca68240b19828a6754312058ca1701920920920e003e0c6) b1aZ)
 (b1aU 0x1b92b028a93231ba3a12a29a099084c3b2a109836140a61d950840dafa032cf0a68240d744296785431026b620cb42ba10982e508a9a1d484d019a4852f0ca82640d618286a75412306ac61608920c115096803e106) (b1aN b1aZ
 (b1aU 0x283080aa32982b092329a21191884b3c2990824ef10708504910a852117003e027) b1aZ))
 (b1aU 0x2182b38b9a2909ac313aa32a20b108184c3b2a118828354261d9490c4141a90f50ac426809fd40875a6321044ce8843ad3118822674221d65884c1135a090af2c802469c49085796041234e24453b42821189931429da15008c4c98912eb4c642089d310975a6231044e98443ad321081a025421d6989040d012910eb4c4206882142c44b10d006103e1e5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xae80c820a8c422ec646ae4266a48180694490604a20a20e003e008) b1aZ)
 (b1aU 0x5266015036451457548478164132320a87652430194942542b392180cae89300d44920c09240e003e047) b1aZ)
 (b1aU 0x150dd9d810540d591508dd1d94884c841da560850c20a680ed30a4286105320a97652143082580e08a20a08c20e103e066) (b1aN b1aZ
 (b1aU 0x2383129c190438b3292b21a28aa1908344ba82091cf2e21a255c0508e79708ecb30620853938068795401239e5a8342cb88211cf2d11da5604c10a72680d0eb2820473cb3068579140239e5943b4c2881a14e4c8301501921122120e103e127) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRRRR : E19B.Tree :=
 (b1aN (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x339aa01b3a02293398932abb09118a0452b389a104e34422559cc85028f8a130eca846214a2509876543210995184c33aa11884aa64342422602510940e003e0a7) b1aZ)
 (b1aU 0x6015745843452736612874563473212008a7654320170f014c32b921883fd4895a1e90c0862aa4150eca86204b6d0298657431208a6114c32ba188144708661d5890c41f850530eac4286113182896572134057091490890d05120e003e126) b1aZ)
 (b1aU 0x4329901b2b8abb219b2ab8a1a130a1100542b39890230f40aa159cc490187a0312cea28640c6442896751430263220cc2b38990230ec0a6159c4c9018760352cea82640c6242a96754130263120c53b2a189032060a29d950c4099030314eca86240ac9228a7654310256490e24920a20a20e003e186) (b1aN (b1aN b1aZ
 (b1aU 0xe2aca6a6ec4a868cc6a2486442201c8241448508940c08e003e008) b1aZ)
 (b1aU 0x3a282bb029ba232b1420a3391891098543b291a00ce291300d24920c09440e003e027) b1aZ))
 (b1aU 0x3b1ac228309c0321aa940b933a0a3a891184c3b2a1188265a4261d9490c4132d110b4d24208698e809a7652430129b084d3b2a118094d82261d59084c0e392130eac4826071c8889576143204714844abb20990238a22255d90c4810950912eac286404725089756413202392444bb28a1902428c225d9504c812145112eca86240882249857614320378c84c2bb209901bc62261d9450c80bb26130eca826405d928a89089808e003e265) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x8a6ca48ac44aca28c426286014a241444682a20c80e003e008) b1aZ)
 (b1aU 0xa86cc2ae88ac68e2e68ec6a2464400cb52e6084323e8098765324109194244bb29a10848a892a2422602940c40e003e067) b1aZ)
 (b1aU 0xea48c680d02a08ae8caace228ce26464130cea84620b86308597a431027f31044abb10218b45842619d4c9041b986130cae84260af29098756341207e5284c3ab218903e69226195d084c1fb46130cae46280fd2289875634120758a8588888c04910e003e146) (b1aN b1aZ
 (b1aU 0xd51d95cc5158609d498d0584890c0261d950c84289d2112cea6842143e8485a6923041a0b405432ba1018cdf8126195c84d027a90912cea8642135a848976543210931224c33a9a108518612a44226028a0980e003e107) b1aZ)))
 (b1aU 0x176065321720173656454537562432109876534210315424c3b29a09018aa0a619d50c840c548930cea8624062a428976534210314c244bb29a09018a60a259d50c840c528912cea8624062942e41242240e103e105) (b1aN (b1aN (b1aN (b1aN b1aZ
 (b1aU 0x1094da61d88dcc595c8510558550c80300d10911112111e003e007) b1aZ)
 (b1aU 0xa462d04c28aeeac684ec2caea860862410af2c8420717c9085796241038be4442bcb10a01c5f2129d6590840e2f6214eb2c4820717b08a7596214038bd82620a80b00d106103e0c6) b1aZ)
 (b1aU 0x20caa06ec2d08ec86912a644eac86442130eca62840f0c62987653142078230cc53b218813bd182619d50c409dc88330cae86204bf42198765432107496844bab1a10839ab05e19680d085c45812f0ca60824de28189765234106bd3844bb2a190836699225d9508c41a84c2f50ca06284cea60a86753014265520d432b980a12ce886259d40c905d528330eca40286dc0c1985761024358430e08a21211811a803e246) (b1aN b1aZ
 (b1aU 0x1194151814c91d51d1599c8e048cc84380c90890a11210e003e007) b1aZ))
 (b1aU 0x15d01098114d49858c5558c8c8502a61d50c40941845530ea86240a0c2169857413025052134c2ba09902829065961c50c09413052cb0e28640a0981d21521920e003e0c5) (b1aN (b1aN (b1aN b1aZ
 (b1aU 0xc46ae8a0a88aece2ac90262844614a180a844908c0c10e003e008) b1aZ)
 (b1aU 0x71603517645023446379821543522109867521430965584c33aa09904b8a89e5a144d00a5254130eca426812ca709876541230971323cc32898214a498304510909109809c803e0c7) b1aZ)
 (b1aU 0x2550346063236454154214321089756241307ae4144ab392018c2ec0a615d8c80521860330ace64082e62228a67532140740a1608a21185681a403e0a6) (b1aN b1aZ
 (b1aU 0x2b329229a330a90ba12991a09804c33aa189052490ac1444860c85440e003e027) b1aZ))))

set_option maxRecDepth 100000 in
private def b1aTRRRR : E19B.Tree :=
  b1aN b1aTRRRRL (b1aU 0x10d5a098c0951d4c5d010d58a1dd144841ea195084c075aa0f50ca482603ad48a7865432101c6a0352cc210098bf441a96609004c5fa10caf50804262cc50657a8042131662432bd40812189f1099d668c805043860ceb344602821c289a865421301d5a84d432920980ead225e1950c84071680f4b30840262fb107a5982401317d844abd4201098b294255ea01084c594912af502048627a428759a3201410d1843acd1180a0868a165ea10084c302a0b2f500842618148587a9104230c4a22bcd4200918683415e6a01048c34191a10d106103e324) b1aTRRRRR

set_option maxRecDepth 100000 in
private def b1aTRRR : E19B.Tree :=
  b1aN b1aTRRRL (b1aU 0x107485475260647323598768135492465321076985432100fa704c3b2a189007b31261d950c8403d98530eca864201e4c1a9658432100ee604c33aa1890075292619d50c8403a94552d0a864201cca087965432100e24243cb2a189007120a1e5950c4083790330eca862401d46498765432100ea3154c32a19080731821da550c840388890ed2a862401c44287695431020de20c3b2c9920806d0921d964c85003684530cae682041aac898657431020d1624c32ba1809068b0965da8410c8335812f0ca486201928497865241300c9414bb42921880649125da14904c03248512cae862041a9d089657341020d0e244b2b9a00906870a55da8050c833380f30ca846201918479865421300c8c13cb42a1188064511e5a15084c03228512cae86204188f098657341020c4744c32ba19008603926195d0c084301c530eca86420178e098765432100b8624c3b2a189005c30a61d950c4082d18330eac86420160a498756431200b0514c2bb21908058192615d90c4802c0c58428432103e5e4) b1aTRRRR

set_option maxRecDepth 100000 in
private def b1aTRR : E19B.Tree :=
  b1aN b1aTRRL (b1aU 0x106e8ec69230608aec208a4ce648a32ca4421530ea860420c424a9875432010621154c3aa19080310869a55cc9040265494d2ae64280132a2a69573210409950bcb42a190804aa81a561d0c08414508d2b0e864020a282695874321005140d32cb9920804c9929965cc8500264c54cb2e642081326179865432100953034c2ba1810828911a615d0c80414484d30ae864200a24158a9610432075142c54b0902183c89162a584900c1e444b152c248600f2216a95732410098d2354ab990a004c689aa55cc8410263432ed0a86420129a09658743021050c24b2c3a190082860a5961d0c84014302d4b2e64820131646a59732140098b1352cb9908204c5865e1950c840252c12d0ae860420a1449685743201050a14b42ba190802850616a58410c81d2510b52c240860f12485a96124030789142d4b0921803c486a5618050c81d16152b0c420860f0a4a9586214030785154ac310a1803c286a6158050c81d0e1530ac420860f064a9856214030783154c2b10a1803c187884c803e5e3) b1aTRRR

set_option maxRecDepth 100000 in
private def b1aTR : E19B.Tree :=
  b1aN b1aTRL (b1aU 0x24c03190ba993040acba12bb2b9b20bc1aa18904b3c2a190083fd025e19490c401ee212f0ca846200f708978654321007b824bc32a190803bc061e9950c8401ce012ed0a864020fec0987652431007b484c3b2a118803da2261d950c8401ed0930eca864200ee818a76543210073404c3b2a109803794261d94904c01bc9130eca428600de44987653214006b213d4ab2190803390261d59084c018c6130eac482600c6289875621430063123d4b2a190802f8821969cc841016c210cb4e462080b608865a72130405b02432d39081a02b809ea195084c014aa0f50ca482600a5487a86521430052a253cab21908027501a165d0840c12a20d0b2e4820609508685972140304a823c532a1098029341e2994904c014990f14ca428600a4c4a97564321004e6032c4ba10818252419625c9040c12910cb12e4280609484765a842103046283b2d412081823121d96a08500c11888ecb5042068084427658a4210303e183b2c51208181f0a1d96288500c0f849350ca842600a3509a86524130051a44d43290a18028d121e5590c8401368150b2e8420609310a85972410304984542cb90a01824c1262995084c0145a1314ca482600a2c898a65214300516244bab21908026b029625d0840c125214b12e4820609288a589721403049424b2d421081822942596a09040c114912cb504280608a44965a821034041214b2c52108181e8c2596289040c0f4512cb144280607a24695a842103038a834ad41208181c521a56a08500c0e288cb35084206070d0659a8241030386432cd410a0181c310d106103e923) b1aTRR

set_option maxRecDepth 100000 in
private def b1aT : E19B.Tree :=
  b1aN b1aTL (b1aU 0x3257691485876432194209168776533846543210985764321002bc04c3ab21908015d0261d950c8400ae4130eca8420604f109876524103027844c3b290a01813c1261d948410c09e04ed52a642080470165a984321001f8042d3b2108180da42169d89040c06d110b4ec428060368485a762104301b41352cc2190800ba0215e990840c06ca10af4c4820603648857a62140301b2242bd31082180d909aa5610c84005c810aed484206036308576a2410301b1442bb510a0180d89215da88410c06c44d530a8642002e205a98704321013082d4c3a01908098216a61d0c08404c08b530e86402026025a9874321000f00ac53b2108180d641629d89040c06b10b14ec428060358458a762104301ac1532cc2190800b60161e990840c06aa0b0f4c4820603548587a62140301aa22c3d31082180d50a9a5610c84005a80b0ed484206035305876a2410301a942c3b510a0180d49161da88410c06a454d30a8642002d20a5987043210128852cc3a01908094229661d0c08404a094b30e8640202502a59874321000e80d4ac382190805242a561d00c840291152b0e8604201484a95874320100a4154c2b82190805142a615d00c8402891530ae8604201444a98574320100a2154c3a821908050c2a61d500c8402851530ea8604201424a98754320100a114c53b2108180ce42629d89040c06711314ec428060338498a7621043019c13b2cc2190800ae0261e990840c066a130f4c4820603348987a621403019a24c3d31082180cd09da5610c8400568130ed484206033309876a24103019944c3b510a0180cc9261da88410c06644ed30a8642002b2065987043210118832cc3a0190808c219661d0c08404608cb30e8640202302659874321000d80b4ac382190804a41a561d00c8402510d2b0e860420128469587432010094134c2b82190804941a615d00c8402490d30ae860420124469857432010092134c3a821908048c1a61d500c8402450d30ea86042012246987543201009114b2c3821908046425961d00c84023112cb0e86042011849658743201008c14b42b821908045425a15d00c84022912d0ae86042011449685743201008a14b43a821908044c25a1d500c84022512d0ea86042011249687543201008910e103ed22) b1aTR

set_option maxRecDepth 100000 in
private def b1apre : List E19Cert.Row :=
  [⟨[31],[],[(225,0,11649936536080),(226,0,11649936536065),(228,0,11649936535585),(232,0,11649936524065),(240,0,11649936278305),(353,0,11645910004240),(354,0,11645910004225),(356,0,11645910003745),(360,0,11645909992225),(368,0,11645909746465),(417,0,11645406687760),(418,0,11645406687745),(420,0,11645406687265),(424,0,11645406675745),(432,0,11645406429985),(449,0,11645359501840),(450,0,11645359501825),(452,0,11645359501345),(456,0,11645359489825),(464,0,11645359244065),(480,1,11649936536080),(609,0,11517060985360),(610,0,11517060985345),(612,0,11517060984865),(616,0,11517060973345),(624,0,11517060727585),(673,0,11516557668880),(674,0,11516557668865),(676,0,11516557668385),(680,0,11516557656865),(688,0,11516557411105),(705,0,11516510482960),(706,0,11516510482945),(708,0,11516510482465),(712,0,11516510470945),(720,0,11516510225185),(736,1,11585512026640),(801,0,11504478073360),(802,0,11504478073345),(804,0,11504478072865),(808,0,11504478061345),(816,0,11504477815585),(833,0,11504430887440),(834,0,11504430887425),(836,0,11504430886945),(840,0,11504430875425),(848,0,11504430629665),(864,1,11577458962960),(897,0,11503424254480),(898,0,11503424254465),(900,0,11503424253985),(904,0,11503424242465),(912,0,11503423996705),(928,1,11576703988240),(960,1,11576641073680),(1121,0,8424684532240),(1122,0,8424684532225),(1124,0,8424684531745),(1128,0,8424684520225),(1136,0,8424684274465),(1185,0,8424181215760),(1186,0,8424181215745),(1188,0,8424181215265),(1192,0,8424181203745),(1200,0,8424180957985),(1217,0,8424134029840),(1218,0,8424134029825),(1220,0,8424134029345),(1224,0,8424134017825),(1232,0,8424133772065),(1248,1,9523927724560),(1313,0,8412101620240),(1314,0,8412101620225),(1316,0,8412101619745),(1320,0,8412101608225),(1328,0,8412101362465),(1345,0,8412054434320),(1346,0,8412054434305),(1348,0,8412054433825),(1352,0,8412054422305),(1360,0,8412054176545),(1376,1,9515874660880),(1409,0,8411047801360),(1410,0,8411047801345),(1412,0,8411047800865),(1416,0,8411047789345),(1424,0,8411047543585),(1440,1,9515119686160),(1472,1,9515056771600),(1569,0,8154403582480),(1570,0,8154403582465),(1572,0,8154403581985),(1576,0,8154403570465),(1584,0,8154403324705),(1601,0,8154356396560),(1602,0,8154356396545),(1604,0,8154356396065),(1608,0,8154356384545),(1616,0,8154356138785),(1632,1,9322601132560),(1665,0,8153349763600),(1666,0,8153349763585),(1668,0,8153349763105),(1672,0,8153349751585),(1680,0,8153349505825),(1696,1,9321846157840),(1728,1,9321783243280),(1793,0,8133217104400),(1794,0,8133217104385),(1796,0,8133217103905),(1800,0,8133217092385),(1808,0,8133216846625),(1824,1,9305740030480),(1856,1,9305677115920),(1920,1,9304418824720)]⟩]

set_option maxRecDepth 100000 in
private def b1astart : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b1aT : b1aT.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
  have hb1aTLLLLL : b1aTLLLLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLLLR : b1aTLLLLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLLL : b1aTLLLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLLLL
    exact E19B.Tree.all_node_of hb1aTLLLLL (by decide +kernel) hb1aTLLLLR
  have hb1aTLLLRL : b1aTLLLRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLLRR : b1aTLLLRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLLR : b1aTLLLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLLLR
    exact E19B.Tree.all_node_of hb1aTLLLRL (by decide +kernel) hb1aTLLLRR
  have hb1aTLLL : b1aTLLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLLL
    exact E19B.Tree.all_node_of hb1aTLLLL (by decide +kernel) hb1aTLLLR
  have hb1aTLLRLL : b1aTLLRLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLRLR : b1aTLLRLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLRL : b1aTLLRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLLRL
    exact E19B.Tree.all_node_of hb1aTLLRLL (by decide +kernel) hb1aTLLRLR
  have hb1aTLLRRL : b1aTLLRRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLRRR : b1aTLLRRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLLRR : b1aTLLRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLLRR
    exact E19B.Tree.all_node_of hb1aTLLRRL (by decide +kernel) hb1aTLLRRR
  have hb1aTLLR : b1aTLLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLLR
    exact E19B.Tree.all_node_of hb1aTLLRL (by decide +kernel) hb1aTLLRR
  have hb1aTLL : b1aTLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLL
    exact E19B.Tree.all_node_of hb1aTLLL (by decide +kernel) hb1aTLLR
  have hb1aTLRLLL : b1aTLRLLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRLLR : b1aTLRLLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRLL : b1aTLRLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLRLL
    exact E19B.Tree.all_node_of hb1aTLRLLL (by decide +kernel) hb1aTLRLLR
  have hb1aTLRLRL : b1aTLRLRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRLRR : b1aTLRLRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRLR : b1aTLRLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLRLR
    exact E19B.Tree.all_node_of hb1aTLRLRL (by decide +kernel) hb1aTLRLRR
  have hb1aTLRL : b1aTLRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLRL
    exact E19B.Tree.all_node_of hb1aTLRLL (by decide +kernel) hb1aTLRLR
  have hb1aTLRRLL : b1aTLRRLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRRLR : b1aTLRRLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRRL : b1aTLRRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLRRL
    exact E19B.Tree.all_node_of hb1aTLRRLL (by decide +kernel) hb1aTLRRLR
  have hb1aTLRRRL : b1aTLRRRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRRRR : b1aTLRRRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTLRRR : b1aTLRRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLRRR
    exact E19B.Tree.all_node_of hb1aTLRRRL (by decide +kernel) hb1aTLRRRR
  have hb1aTLRR : b1aTLRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLRR
    exact E19B.Tree.all_node_of hb1aTLRRL (by decide +kernel) hb1aTLRRR
  have hb1aTLR : b1aTLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTLR
    exact E19B.Tree.all_node_of hb1aTLRL (by decide +kernel) hb1aTLRR
  have hb1aTL : b1aTL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTL
    exact E19B.Tree.all_node_of hb1aTLL (by decide +kernel) hb1aTLR
  have hb1aTRLLLL : b1aTRLLLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLLLR : b1aTRLLLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLLL : b1aTRLLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRLLL
    exact E19B.Tree.all_node_of hb1aTRLLLL (by decide +kernel) hb1aTRLLLR
  have hb1aTRLLRL : b1aTRLLRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLLRR : b1aTRLLRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLLR : b1aTRLLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRLLR
    exact E19B.Tree.all_node_of hb1aTRLLRL (by decide +kernel) hb1aTRLLRR
  have hb1aTRLL : b1aTRLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRLL
    exact E19B.Tree.all_node_of hb1aTRLLL (by decide +kernel) hb1aTRLLR
  have hb1aTRLRLL : b1aTRLRLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLRLR : b1aTRLRLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLRL : b1aTRLRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRLRL
    exact E19B.Tree.all_node_of hb1aTRLRLL (by decide +kernel) hb1aTRLRLR
  have hb1aTRLRRL : b1aTRLRRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLRRR : b1aTRLRRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRLRR : b1aTRLRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRLRR
    exact E19B.Tree.all_node_of hb1aTRLRRL (by decide +kernel) hb1aTRLRRR
  have hb1aTRLR : b1aTRLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRLR
    exact E19B.Tree.all_node_of hb1aTRLRL (by decide +kernel) hb1aTRLRR
  have hb1aTRL : b1aTRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRL
    exact E19B.Tree.all_node_of hb1aTRLL (by decide +kernel) hb1aTRLR
  have hb1aTRRLLL : b1aTRRLLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRLLR : b1aTRRLLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRLL : b1aTRRLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRRLL
    exact E19B.Tree.all_node_of hb1aTRRLLL (by decide +kernel) hb1aTRRLLR
  have hb1aTRRLRL : b1aTRRLRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRLRR : b1aTRRLRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRLR : b1aTRRLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRRLR
    exact E19B.Tree.all_node_of hb1aTRRLRL (by decide +kernel) hb1aTRRLRR
  have hb1aTRRL : b1aTRRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRRL
    exact E19B.Tree.all_node_of hb1aTRRLL (by decide +kernel) hb1aTRRLR
  have hb1aTRRRLL : b1aTRRRLL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRRLR : b1aTRRRLR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRRL : b1aTRRRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRRRL
    exact E19B.Tree.all_node_of hb1aTRRRLL (by decide +kernel) hb1aTRRRLR
  have hb1aTRRRRL : b1aTRRRRL.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRRRR : b1aTRRRRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by decide +kernel
  have hb1aTRRRR : b1aTRRRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRRRR
    exact E19B.Tree.all_node_of hb1aTRRRRL (by decide +kernel) hb1aTRRRRR
  have hb1aTRRR : b1aTRRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRRR
    exact E19B.Tree.all_node_of hb1aTRRRL (by decide +kernel) hb1aTRRRR
  have hb1aTRR : b1aTRR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTRR
    exact E19B.Tree.all_node_of hb1aTRRL (by decide +kernel) hb1aTRRR
  have hb1aTR : b1aTR.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aTR
    exact E19B.Tree.all_node_of hb1aTRL (by decide +kernel) hb1aTRR
  have hb1aT : b1aT.all (E19C.rowD 11 5 4 1 4096 4096 b1aT) = true := by
    unfold b1aT
    exact E19B.Tree.all_node_of hb1aTL (by decide +kernel) hb1aTR
  exact hb1aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b1apre : b1apre.all (E19C.preQ 11 4 1 [4] b1apre b1aT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b1astart : E19C.startP 11 5 b1apre b1astart = true := by
  decide +kernel

private abbrev b1bN := E19B.Tree.node

private abbrev b1bZ := E19B.Tree.leaf

private abbrev b1bU := E19B.unpack 11 10

set_option maxRecDepth 100000 in
private def b1bTLLLLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x604acc468aca248c86a621530ca860258c281a968543012c6520e04a4322228302460640a40e203e04a) b1bZ)
 (b1bU 0x2c0c24aeaca8c7048ea8466824130cea862411dc4898765431208e9324c3b2a190846a989ea1950c40a314c130cea84621132449876542130889214c3ab2118843489261d59084c20d4452f0ca86240f70c88796542130768614c33aa19083361a2615d908c41b80c930aec84260c7062c0340a42430610a40d095003e1a9) (b1bN b1bZ
 (b1bU 0x206aa8cac86a68482442610d2ea86421b9482a786543210dc1144b43aa11886c628b00d048910c188284484620b08d003e06b) b1bZ))
 (b1bU 0xc14d9c89410598914c50950c422959d048c17a60512cae86402beac45967a120345cd604bc2b21188260a12a1d950480cf850350cea8462097244a8675421303dd21434baa19082223221a5d508c40c5189822824a28a08c0c816103e128) (b1bN (b1bN b1bZ
 (b1bU 0x3329832a39312a122989a1084c3b2a1900e9d212259d50840f4528350cea862059d1289a56742103bb490e01a0512218304510940c80e203e08a) b1bZ)
 (b1bU 0x59490c858d55908d050d402295d850c0aa6c0514aec2864153601a49222283485088c0c80e003e049) (b1bN b1bZ
 (b1bU 0xc15cd9159094c508c84261d950c84382485806814848910c182290450620a80e103e02c) b1bZ)))
 (b1bU 0x23a0b2bab98b1ba9312289191a004c33aa0901a59822619d50840d2cc0912cea8264095a8889675431204ad4244b3aa1908254a0a25d9504c812949112eca8624094a4489765432104a1214c33aa0990220622619d50c4811030948a484416028c0a80e003e148) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xcc0a60a4c2a4ea646822886414f2ac864219c282a795643201cdd40d4b2ba19085ec889ea594d084338304f52ca684039b9819a67534210bd8a1610a1121230b044904c0680a803e0ca) b1bZ)
 (b1bU 0x4625616054254373613534221089765432107ff10bd4c2a1908523882619d50c84290c0330cea8624108421a86754321085512543b2a190842688669d950c805f330334cea86402f7941a0922228302520920980e203e109) (b1bN b1bZ
 (b1bU 0x3b3089a0a9aa0a119a12900453b2a0901f005071250890514181290490610980e003e02b) b1bZ))
 (b1bU 0x81b10320b23ab9b92212a989904c33aa18903f1292a19d50c481f794312d4a86042fb4a078965423107d64243cb2a1900be920625d950c841e484912eca86402c44217a865431027ccc0c533aa18813dc505ea5950c841a7148f52ca86240c60a1c2140a24304510988980d003e169) (b1bN (b1bN b1bZ
 (b1bU 0x640562251564152334143208769543210d7e20cbb52a09186bc907015109090a1822903425206107003e04b) b1bZ)
 (b1bU 0x4a02808c848c6a62a8c4642150eac8642176b018a57643210b90a1602a11112182884a0640920e103e04a) b1bZ)))
 (b1bU 0x602ecaa8ec8a5028eeca7064482460134aec2408637e049a576124031bf014d2bb092180df80661d950c08482a8930eca8640241542987654321020aa0acb5400a19129502a1d58500c871a0950eac2860438d02a8756143201c680c4bb2a118812711225d95084c09388512eca8420649c419876542310241424c3b2a1098120a0a61d950840c9050314cea84620269448a67542130134a14533aa108189a50644430650940c80e003e267) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x293300a9b9a3a30a119a2908542b3a1180e4889229d950840efe30350aec86403769249856742013b2490e01a1121218302520920a80e203e08a) b1bZ)
 (b1bU 0x40e2cca2e4a02a66c8a6286484152cea864213bb01a97564321099d1254bab21900c0688669a150c08676282ed30a84621300c4769854320172060c3acb2190847a1a2a561908c41a70c952b0c86042d0061c1141251450520908c413003e129) (b1bN b1bZ
 (b1bU 0x1306765544551432423210a867542130dd52144bb2a09906e260b00d08921112113045108c0a80e103e04b) b1bZ))
 (b1bU 0x1804c099dc514d5159d4910c8c4261d95084c195a0512eac86042c9d0197865431206424154b2ba190832ac12a595d0c8059460352aec84620c6944c1114212290484620980e103e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x308282b1b29a32121298992084c3b2a1180e51106a1d590c8072844330eca8640381141a875642301c0890e02a1121218304510940c80e203e08a) b1bZ)
 (b1bU 0x185cd4055959d1d114884d0c829e1950c842dba834f2b084621705407a86542310b7e813d432a11885bd4065a1d50c806dd883350ea846036e1418956743210b4c346049110c1842a14a0640920c203e0ea) b1bZ))
 (b1bU 0x50360651357647372564221443210879564321059e4143cab21900acf2065e1590c480fd8452f0ac862047ec21a8765432104bda1543b2a1900a5ed05da5610c8416468152eca86420b1302a97654320158980d43b2a18902a690aa1d950c4095348312eca86420729428976543201394a0cd32ba189027848a6995d0c4093c243812844505108c0c80e403e1e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x191951590c550d44c8c48900229d950840f43c0912eca84261a42448976542310d052152292110580a88460610a80e003e06a) b1bZ)
 (b1bU 0x101585d954d945190dcc848d080229d950c805d3c0552cea820652d504a8765423017468144bb2a190853d11225d950c4829588512eca8620547c419110c190a844a0640a40e003e0c9) (b1bN b1bZ
 (b1bU 0x2ca864a8c2a868a44621806814908890a144242460610a80e103e00c) b1bZ))
 (b1bU 0x13202b301b8aa1ba2b0a9a119084c2bb219084390a2a19d5080c61f604f2d0a84620e514479685421307e4a14c2b3a1900b664a22595d08c059324930ace84260da922c09406414504908c0c80e103e0e9) (b1bN (b1bN b1bZ
 (b1bU 0xac0aacc2e88a284668424612ed0a84261b5441a768541230dad20cac33a11886c4193015109090a182288460684a10d003e06b) b1bZ)
 (b1bU 0x3282b1aaa28bbb18a19120990433caa118861f105e61950c8430e4c4f30ca8462185260a687543120c05215343aa1900dfa9069e195084c2df4452f0ca684217b0689876543120abc31604a0522218308520684a80c403e10a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLLLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc82ca68eea8ceaa28464642130eca8642190b049875643120c7d814bb2c2190864489261d950c842f930912eac842615e1829867543120b94a1601a1124222422510940980e103e0ca) b1bZ)
 (b1bU 0x3029a823b3a0ab229b2091189903c4b2a10984b320a1e5950c4825090312eca86241254227a96543210970c0c53ab1a1084824a25da950c841cb1894ed2a86241308c2c2141224302510984a80b003e0e9) (b1bN b1bZ
 (b1bU 0x36145675756514322432107896542301dd19133c4aa18816e6c8225d9504c837260530eca64821b82249867541320d5d1144bb2a19086d648b00d0890910a182884a0640a20e103e0cb) b1bZ))
 (b1bU 0x507651445762453577323124231087965431205dd922b4d3898122dec8225d9504c816360912eca80426a2b0187965431205a1444c32ba18901d28a26195d08c4127448f2d0a826409a94479685421303f8a144b2ba099029c4922595d084c15e24580a84484860940c80e103e168) (b1bN (b1bN b1bZ
 (b1bU 0x1804cd51cd944d915085088c02699d50480f46c0514cea8426183e01a876543120c1680c888890c192290490608a80e003e06a) b1bZ)
 (b1bU 0x44188d915c951d59090c84c29e159080c6c550550cea8462160a447865943021af851601a1110a18310450610b08d003e06a) b1bZ))
 (b1bU 0x140d959cc09d851d5d18d450890c421e5590c481489032f0ac862409942897856430213ea10cbc2b211881f0d05da5610c4814668152eca84620a2b01a87654132050920c4bb2a189024052225d95084c0de28512eca842606e941a9756431204fc9454bab2109827848aa5d590c0493b24380a824505108c0c80e403e1a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6601535474663435124221309786542310d022234bd2a0190e82a82a1d590c8073c44930eca860437aa227896534201cd454601a1120a18310490610b08d003e0aa) b1bZ)
 (b1bU 0x7046533462325163461215243008a765432017ef01543b2a1900be540a25d950c4829788512cea8640348c419090c190a90490620a80e003e089) (b1bN b1bZ
 (b1bU 0x5057466463263524143210a875643120dd5114c3ab1a1086fe4a300d0290912218304510940c80e103e04b) b1bZ))
 (b1bU 0x38828b21bab2a3a0a32129918904b3c2a1180c109125da15084c2044852ceb08462105a247869542310704a23c34aa109830c509d62590c4819b190ed12a84260d10c2a2121220c22610a40d087003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0xc808c6a82a6c264a4a286410ed2a84621b2441976a541230d8d20d3ab4211886c4893015109090a1842903425106107003e06b) b1bZ)
 (b1bU 0x14185151991590cc509488c42a5d9508c430460552eca84621813018a75641320bbc91604a1124221288460610a80e103e06a) b1bZ)))
 (b1bU 0x59404c159c8908d9148d114c41ea19508c04f3a0350eca8642062a487a965423103c8c1354baa19009e2521ea1950c480f028588a44450608a40980e103e0a8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3656542554162314221343009867543210c20a252291114180a844908c0c80e003e02a) b1bZ)
 (b1bU 0x204ca0a8a46cc86648a286214f2ac8642144282a795643201a2940d342ba190847088a9a15d0c8063444352cae86204ec921c0950a44430610940c80e403e0a9) (b1bN b1bZ
 (b1bU 0xc8082ce82aaca4e664286410ed2a86421bf4418679534210df120cbac3121886f0893015049110c1842903425406206803e06b) b1bZ))
 (b1bU 0xc4a406a08ac8a62688264412cb0e86420d7e04a8522218308542940c806403e029) (b1bN (b1bN b1bZ
 (b1bU 0x640462241565152335143208769543210d5e20cbb42a10986ac907015049110c1842903425406106403e04b) b1bZ)
 (b1bU 0x110320299aa2a8a198a110604a8524214310542920c207003e00a) b1bZ))
 (b1bU 0x8e6cca82ca4cea65082e2446860130cea68420b6d9098675432105b6c42b543a18812d96026995c08d056ba2134cae40682b5d0889657312403aa4844b2b899201d522261d58c85012a90312eca84620b523089765243105a9144c33a9a1082d2642619d50c8416931191211301504508920e003e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1044567356453752341322109867543201d3680d3b42a1180e449069e1950c8433731130eca8462177181a756843210bd490e02909122183045208a0a80e203e0aa) b1bZ)
 (b1bU 0x2b21b22a932b122288911a098044abb091a045f1126159cc49028488312cea4862151228d2108980a42304520920e003e069) (b1bN b1bZ
 (b1bU 0x18115915144c898d0c842a5d950c8438260380a824888a0a1124230320508940e103e02c) b1bZ))
 (b1bU 0x8c02aae882eca686e262ac4864130eac8640318a8498657432108c1144c32ba118845889225d590c049fe25112cae84062ea122c0551244430602940c80e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x301a3291a9312a18a299084c3ab219086db407014888890c184290448608a80e103e02b) b1bZ)
 (b1bU 0x220c46ce4eaca8a86486a4212f0ca860438cb22768a543201c5990543b2a109862ac0aa1d5908c06c744950eac8406374a227a85642130c4091601a0920a182884a0640a40e103e0ca) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLLL : E19B.Tree :=
  b1bN b1bTLLLLL (b1bU 0x4d89dd45198d409a14d191d148c48269d590c4086ec8934eac86024376429a756431021b720b54ac219080d990269d590c4086bc4934eac8602435e226a985432101ab104c3b2a19080d381261d950c48069c0530eca86204346019876543210146224c3b2a18900a310a61d950c4084a88330eac864201542498756431200aa1153c32a19080a29129e1950c480514854f0ca8620425241a7856432100a91253c2b21890054889ea5950c84028288f52ca862401414289a65432100a06244d32a189005030a88488610a40d087003e307) b1bTLLLLR

set_option maxRecDepth 100000 in
private def b1bTLLLRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x809ab3b232c2a291a2118904ab3c2189064108a9d61908c431f4894ed0a860437b9429678543201b4062601a09242243105048a0d087003e08a) b1bZ)
 (b1bU 0x1b013b129822aa0a121899043cb29a081489206a5d950c40a44602f0b526802522061c4942228290490708980a803e069) (b1bN b1bZ
 (b1bU 0x1191584d4d504c8d448900291490890c0541244460610a80e003e00b) b1bZ))
 (b1bU 0x2a821302b218a3a8a3891899219304c3b2a1908270a2261d95084c10050530ace8642063a289865742310449124c33aa109817488a259d508c413828912cea824608014289567432104489444b2ba118818e49225d95048c0ba245c0642448860940c80e003e148) (b1bN (b1bN b1bZ
 (b1bU 0xa0a08a4c8c624c642686284a150cea84621a82428a76542301d0cc0e01a45242223045108c0a80e003e04a) b1bZ)
 (b1bU 0x128322a38b2a310a1a9198904bc2b211885792069e195048c2bb50530eac846215c2819765841320ad051608a2110a12304460620b08d003e08a) b1bZ))
 (b1bU 0x1191409c14d58d118848cc490261d950c4093ac02d4eb0862048a12197a854301245060cb53aa189020e1a261d950c408af0c351244430610a892819003e0a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc028082ca2eca866a44a86420f50ca864039dd019685742310cba12434aba1900da90866a15908c073b6034d0ea8642197248a697542301b5120e0291114142230320510940e203e0ca) b1bZ)
 (b1bU 0x1491990558c8d845504cd490802695d80c9062cc2134aec26481436048957631240742284c2bb091a03ed1122559cc49025188330cea8462149a30b1108980a82490508920e003e0c9) (b1bN b1bZ
 (b1bU 0x60464345354354215223109875642130dc611453ab219086fe4a30250192112181288460610a80e103e04b) b1bZ))
 (b1bU 0x4a8cc8ea62a642c28e28a64640130ace86241002228975643210798c244bb2a190831260a255d908c41ad28912cea86420c8942e0324224424510940980e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x10446543653352412532108975643201d8280cc3b2a18816bc507014848910c1842814a0640920e203e04b) b1bZ)
 (b1bU 0x480589814855490cc510c2a5d950c842fc3110cb52864216d8647569a43120b6c31610a43212243025828a0a80b003e06a) b1bZ)))
 (b1bU 0x57461064756035715437412433220a6785423102dd224c3b2a11881767065d5a10c840ba3812ed0a846205a1a2a7685432012ccd03453aa1098164609a29d50c480b1302d4f2a864205c9486a785401322e0a0b4c3aa189014e4a1ea195084c0a3244ed50a846205b0c467a85432102d460abd4320990160291a29d5048c09c14588682490884c414407003e1e8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x28082b122bb31a18922291884d33aa1900e2a512a59d50840f0228352cea86421789248957643012b2490e01a11212283024908c0c80e203e08a) b1bZ)
 (b1bU 0x4c0a80a28eca8684c268a4642150cea864033fb01a7685432109f9224c3b2a10984b260a6195d0c4824625112ace84260df922c05412484485108c0a80e103e0a9) (b1bN b1bZ
 (b1bU 0x2a6ac8eea4ca62c88464212f0ac84621bb2829687541320d7c614b42ba09186ae28b00d02911142123084888c0c816103e06b) b1bZ))
 (b1bU 0x198054415d194dcd5908d050c8825da150c8419e702ead1286420ddb80a9756432106e98254bab21908372c069e5950c841b8503314ca84260da18298a65431026c0c0cbb2d21188306492a1965084c19f2450d4ea86240cc8c2c05442424614a08a0a40b003e149) (b1bN (b1bN b1bZ
 (b1bU 0x30a99a12b2232a28120a98990640b01085922812823085407003e00a) b1bZ)
 (b1bU 0x3208b1032b2a31992a9a2108543ab21180dcf805a61d508c06b5883530ac86403733016a75943201ab490d029090c144250448640a40e203e08a) b1bZ))
 (b1bU 0xac6ca80c608a6a886c482264410f2ac864208a428a976543201451244d432a1180a28511e295908c4114149812884c2642a40c407003e088) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xce0a26c6aa8ce28a84684624130ace84603a5601a756842301d2510b43ac9920865c291a615d08c42dc142ceb1286421970686958742310b7430d0892111211304510940e113003e0ca) b1bZ)
 (b1bU 0x56550610674263425323144312089765430218ee20cc3b2a190851068a61d950c8428a3430af4c28605509a07986543120a7cc13d432a180953460629d59084c27d24514cae860431112179865431209586144bb2a18093b8305e61590c481ea14512eac86024e60a1c0541244430610a413215003e189) (b1bN b1bZ
 (b1bU 0x18419894548d5150c50c8299d650c8438144580681490890c21422503824c05406403e02c) b1bZ))
 (b1bU 0x19080c59195499dd1544d08c84261d9508c41cd90530eca84620cac229a675432108a9814d33aa1900c52c06a595d0c8420544534cea8462112942c1141228290488620980e103e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x310200a9299a09a29a921084c3b2a10986ac50b014848910c180a884a0640920e103e02b) b1bZ)
 (b1bU 0x240264804a2ca4c6c28860f52ca8460361981865a942301b0c30e10a45222223045848a0a80b003e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLLRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x62015556237674634514321209856742310c9f00cbb2c2190864a88a5d5a10c84323442cf0b284261578a26758943120afc3150291114212304520920e093003e0aa) b1bZ)
 (b1bU 0xc02a028ea86ecae28c48664a2414f0ca862413660196758431209ae10d3b42a11884d4912699610c8423e2514ceb286421240a4a0924224310510888e087003e0a9) (b1bN b1bZ
 (b1bU 0x51504d590c98c9945094c03015019090c192290490620a80e003e00b) b1bZ))
 (b1bU 0x62e8e648ca0c4864aca8ca042862130cea48620b90b098675423105c85444bb2921882e41c225d9508c41720d1a02a0421648904c08c203e088) (b1bN (b1bN b1bZ
 (b1bU 0x20329329b1233a289909aa1004828890c190a884a0640a40e003e00a) b1bZ)
 (b1bU 0x181480558d1891cc4d10c89442a1d590c842cec02d2f0a8624157c42a985642310b3580d049110c142250444640a40e103e06a) b1bZ))
 (b1bU 0xe0c8a0c82aca64e68a4e84266824130eca84062add0198675412304ce214c3b2a18901e469215a9c4c0915a340f50ca82640ab1847a8654123050cc0d432ba18901c84a2a195d04c81222494f2ca82640850c497a65421303006153cab209901842925e959084c10f14581244430604a413095003e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x382b21bb2b223b0a9911a1083b4d2a0811e90c8229d9508c43476032f0ca648219c2247986541320be091602a11212182884a0640a20e103e08a) b1bZ)
 (b1bU 0x19409594059d0d1d8d44c910c84261d950c8069889130cea846213fa44a875642310a4112453b2a1081d3460629d5904c0a8024912eac8420714121c0340a42430610a40a80e203e0c9) (b1bN b1bZ
 (b1bU 0x2c8a6ca8c2a848464621806814848910c148242448620a80e103e00c) b1bZ))
 (b1bU 0x74657134606217554546323120976854310287300cb3c2a190842a9125da150c04a134832ecb08620508a217869543210790a23c34aa1881310505da6150c841a9188ed12a86204c70c1a2122221424610a40d107003e109) (b1bN (b1bN b1bZ
 (b1bU 0x126706251524331454305a89742310da4324b2d3a19086aa18b01521909141822c1460640a40a803e04b) b1bZ)
 (b1bU 0xc4c042e8a2a868a4a2866134eca82065861828a67540132c30a1602a1124232304550940980c103e04a) b1bZ)))
 (b1bU 0x2c4a046028a8c4c62846268a130eca8640280e019a85743201320944d3ac21081976485a29d508c04c8188cf50a824065d8c186a97432102b8342d33ca118815c1919ea150c408a10c341251450684a211819003e108) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x2356062463613544521308697543210c346260490512218308520988d095003e02a) b1bZ)
 (b1bU 0x3b3392aab20409a1a90992218904c33aa189051710661d950c8428a4c8f50ca8406342a6098675432109f9225433aa1900cee9066195d08c42724492f0ca84621290c4987654312077c614c2bb218904821a2255d908c41aa0c930aec84260d1862c0541244430610a40d095003e169) (b1bN b1bZ
 (b1bU 0x602cac86a8ea82448662412f0ca86403b8441a786543201dfd40d3c2b219086dc287015109090a182248460620b10d003e06b) b1bZ))
 (b1bU 0xaaa02c20ec8c6eaa8626488644130eca86420f09c1a756843120780e04d432a19083b460629a550c841df28934d0a86402ef1418a76543210764714c33aa19083a838299e150c481cb1854d0ea86240e40c179a6543210710543d42b2109830428a69a1508c41990c934d0a86240cf862c4342242450604a412413003e1a9) (b1bN (b1bN b1bZ
 (b1bU 0x29ab20ab23098a1912a19004c3ab209906a848b80c888890c141250448640a40e003e02b) b1bZ)
 (b1bU 0x181195944994d8c4d14c90842259d50804ef16034ecb084207732218a57643210bc0a2604a05106182884a0640940e203e06a) b1bZ))
 (b1bU 0x80c6c6a0c6a2c48a6c24a84260f30ca84206bac8197685412305d6214bb42a118825c911e61950c8052e31182282430620a88b08d003e088) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6ea4082ca4cca62a4886462130eac84603a5424a768542310d08624b3c2a18095fa30661d58d0843351514f0ca86403738a4a786542013b8450e01a1120a283044908c0c816203e0ca) b1bZ)
 (b1bU 0x80955958d0998cd055048c261d950c84289610ed30a846211b8c4c0541244430520984d115003e049) (b1bN b1bZ
 (b1bU 0x338228b1291aa2b1a19084c2b3a1900f07406a15d8d08078360380a44444860a4124224308540940e203e04c) b1bZ))
 (b1bU 0x60523524625163613445213098765412308de214c3b2a0118c6d1069e59504c81d61894d2ea84260fb8c2c09222183025209a0d095003e089) (b1bN (b1bN b1bZ
 (b1bU 0x20cac8a8c8aa846246642112eac86403b8d01a865732401dc1124d3b2a09816ca507014908890a1842814a0610980e203e06b) b1bZ)
 (b1bU 0x32027556543651263414308a96543201c64c0e10a0529224304510984980d003e02a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLLR : E19B.Tree :=
  b1bN b1bTLLLRL (b1bU 0xa70026e8d04ca8ca88e6a2ec248460134aec2408639e049a576124031cf014c3b2a1908104ca261d950c0847d64930eca864023eb227968a014321d5904c32ba019087ec2225d590c0842e60912eac8640217302a87564231024542543ab21098122a0aa1d590c4089050330eac864202ea289875643210159124c3ab218900ac88a61d590c4084d44314eac86420351288a6574231018c924532ba10980c648aa0c88860940c80e003e267) b1bTLLLRR

set_option maxRecDepth 100000 in
private def b1bTLLL : E19B.Tree :=
  b1bN b1bTLLLL (b1bU 0x602e80e62a846e0a4c8c4ca24a82610f2ac846200e48487956421300724143cab210818392059d66108c401c888ceb30842600e442675984210307220d4bab21188038c12a5d59084c01c60552eac842060e301a5798423100712252bcc2109803890a95e610840c1c482d2af4846200e1246957a421300709134abd21081838486165e908c401c1490b2f4842600e0a28597a4210307050e28a20a40e407003e246) b1bTLLLR

set_option maxRecDepth 100000 in
private def b1bTLLRLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x61015265473214343523241509765843120c711134bac219085b0291a255d080c6cb144ceb1286043798686857943210ad43250892110a10b04510940e093003e0aa) b1bZ)
 (b1bU 0x18dd81451c5499cd889150cc842259d50c48245a0512cea8620522d019768534210902214bb429a100c81106a5d94d04824560552eca6820522b01a7865432109014153c32a1900c80a061d9690c4823d2450ecb4862051e921c0922218250450640a40e403e149) (b1bN b1bZ
 (b1bU 0x10556364463435212342109867542130dca214d3b2a09906e248b025019110c1842824a0640a20e103e04b) b1bZ))
 (b1bU 0x4a2026ac84a8c6a86c4a8212ceb086042c042297658420135f610d32bc21900b008929d5a10840d7d443822c2450684a40980e803e088) (b1bN (b1bN b1bZ
 (b1bU 0x1895194518d48d44d0c885002299d50048f51a1130eca86421a22889876543210d194162492110580a50308508980e003e06a) b1bZ)
 (b1bU 0x158054c5d15cd99104c88d508261d950c842b2582f2cb0846215bac097a6543210ad940d3b4aa118856a9059ea550c842b4184d34ea86403598c1a789542130ab031604a4322228302460640a40a403e0ea) (b1bN b1bZ
 (b1bU 0x652533164552443210c0340a48444850a1124230310540920e103e00d) b1bZ)))
 (b1bU 0xe2c04c2aeae6c3068e8aa466824130eca862409b50298765431024da80cc33aa189026910a619d50c4093488330eca8640296a6298765432104b530b54baa009925098299e150c481264854cf0a8620493241a7856431204711153c2b218812388865a9d50c481091852d4ea86204848c1a75864321040c34533ac2189015418a99d610c408aa0c381244430610a40d215003e208) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3100bb2012a8992a28a198543b29a108666612a1d94d040afc3032cb0e68421998649658734102bf030e04a45242243085848c0a80a803e08a) b1bZ)
 (b1bU 0x30a23b01b132b123aa918992084c3ab209904f309261d59048c22484550eca860253b2487a865432107e4a44d432a11884a8511ea1590c84250251350ac84620fa124a03222283025088c0c80e103e0e9) (b1bN b1bZ
 (b1bU 0x2a02b9b0a31a0a119b109284d33aa018970050710d0890514181290490610980e003e02b) b1bZ))
 (b1bU 0x283190321230bb2a29a092989903cc32a11883f5209e619508c05f590312eac84620c3c227a965423107c4c13d4b2a1180bd460629d9508c419024550d2a84620fe8c2c2141224308508984a80b003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x9090120a9922a8a31983543aa09906ba18b01521911141822c1460640a40a403e02b) b1bZ)
 (b1bU 0x3504656714435414522331208796543210be640d43b2a09905f0a0a61d5908c42f450330cea824616fa429865742310bd852608a2111211304460620b08d003e0aa) b1bZ)))
 (b1bU 0xe8026ca48ac82ea64ec8642a860152cae842604d322a96574210326990bcc3501a10932c8261d9450c087660530eca286403b301a9657403212091254b2ba08190fa88aa595d0408c7d44334ace86042411289a567401321f4914d2b3a00918fa48744544860940c80e003e167) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x100410d94d90959448c90d442619d508c432888950ace8426193222a857643021bc491601a1120a18304520920a80e103e06a) b1bZ)
 (b1bU 0x6605301565257424632413413209a675432109f9814d33aa1900cfac06a595d0c8420644534d0a864213e1429a685432019eca0c34baa190839630a1d6590c8423f0d152b0c84620d0862c1141250c50520910c413003e109) (b1bN b1bZ
 (b1bU 0x2160456436214533524210a967541320d78a144b2ba09906ac48a824828a10a180a844908c0c80e103e04b) b1bZ))
 (b1bU 0xa02ca20c8eca66ea8a4866284412f0ac86420d3541a695843120696a044abb219083494061da5508c41a38890ed2a86420d1441786a542130684a13c352a1881340505e15a5084c19a2452cf4a84260cf8c2c0524214310542920c207003e129) (b1bN (b1bN b1bZ
 (b1bU 0x15191598498d09d48d4504c802619d50840f5148312eca86403951888976542130d40c1602a0321224430648a40a80e003e06a) b1bZ)
 (b1bU 0x65503650714564512434231208796543210b9640cbc2b219085c8a0a5e1590c806e15032ed0a826416fa429865741320b4451608a0514212304460640b08c803e0aa) b1bZ))
 (b1bU 0x1b282a22b38c0b289b1a38921910054b3aa0819221412a1d9508c04b3a0512eca802648830898675432012cd81453b2a11882be61229d9504c814b30514eca846029f1819a6754321057ca44d33aa189029650a699d50c8053e28388644450520910980e003e148) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xec40cac84aa848a6268620f52ca84621869828a69543210c34a1622a1124222304510940980e103e04a) b1bZ)
 (b1bU 0x65056270565454332613244321098675432108a9224c32ba118853a89225d95084c2a030514eac8426115122c0541244430610a40a80e103e089) (b1bN b1bZ
 (b1bU 0x41959115094c4c90c842a5d94c50838144980642448860c2141250320510910e103e02c) b1bZ))
 (b1bU 0x181945d4d1950d918904d48c842615d90c8421d85150cea8246111b02a687541320889423cb42a10983e850a2595d0c805b725112cae84260d8922c03412414504908c0c80e103e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x40d1599958d48d0508c843014848910c1822884a0640908e203e00b) b1bZ)
 (b1bU 0xc02808242a4acc86a4ca86420f50ca8460388d019a85643201c4580e0290914144230320510940e103e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLRLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xe20c804c286caa66a84a46820f30ac84027889818957642013ba4a0d0292112210b04510940980e203e04a) b1bZ)
 (b1bU 0x419549c099498508d510c4c259e150c842654892ed0a86420f0a42896753420190c943d42b2189033c48a1e59508c064c148d14ae86240e38a2c4341248448620a20e087003e0c9) (b1bN b1bZ
 (b1bU 0x20154662763315445223109867542130d66115433aa11886bc48b00d0492112142242460620a80e103e04b) b1bZ))
 (b1bU 0x1418d9c9114d9944d14dc88504c8026995c48c116ec0534cae24680b7601a9567132045a68154ab3899202d3406619d5084c14648530cea84206a32418976543210590c444bb2a10982b060a25d950840d5830321224430648a40a80e003e128) (b1bN (b1bN b1bZ
 (b1bU 0x29233ab189b12a099928a10054b2b918a06a38226195cc85030592130eac462818dc888965723140d0640d44844c0542242460608940e003e08a) b1bZ)
 (b1bU 0xc144d95149d0d9855108c84261d950c806c890914eca8602564b019856743012b1510e02a11106182884a0640920e203e06a) b1bZ))
 (b1bU 0x601570542456374556632324132109876543120553014c3b2a1900aa7806259d50c84152a0512cea86402a8d0196a754231048d424b53aa19081c0a0a995e108c40d54494caf08624066222697a543210390a1353ac21908230491a9d610c480cd24522222430610940c80e103e168) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6563750165454313424221308697543210d022234bd2a0189688a82a1d590c8433b448f12ca684219b0a887a5642031b4851602a1120618310490610b08d003e0aa) b1bZ)
 (b1bU 0x160424537654652635324132108976543102a6680cbc32a11884faa125a1d50c40a2250330cea846210c224a65784310281d10c4b3aa188144850625d590c8426d24912eac8602504121c0522222430610940c80e203e109) (b1bN b1bZ
 (b1bU 0xc2022a4cc48a6c8a6482180644450844a4121224308520980e103e00c) b1bZ))
 (b1bU 0x3021828b1ba2938ab22b92190984c3b2a190842580659d610c806118434ed0a8604308241875a643210788a23c34aa188130850659e950c841a71892cf4a86042c60c1a1124221310510890d107003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x167305636156524243143208a75634210da720bd4ac219086d1902a1d950c84362c0550eca86421b0e01576a843210d9e20cb3d41a1086ce90682490850c21422303425406406203e0cb) b1bZ)
 (b1bU 0x11959149058d09454884cd002a5d950c8070ac0930eca86421842449876543210c152152292112180a88460610a80e003e06a) b1bZ)))
 (b1bU 0x302a28389ab03123a93a1899121884c3b2a18901fd80a61d950c804fdc0312cea864207e50289675432013d5524c3b2a19081e2a89a9e150c084ec5412d4ea8462073a8496a7543210389414b53aa19009bca0655a1d08c40d54492ad0e864206622276a85431202e4612c4b3a11881582921e5590c8409f14522222430610940c816103e1c8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1125043145332544521308976543021cae80e0291111218308520984d115003e02a) b1bZ)
 (b1bU 0x1959c515d8c094d508904cc5082259d50c4828ca0330cea864211a164a687542031a1cb03cb42a19084f8511e5a150c04a7628312cae8462135124897564312083091433caa19084a43121da54d0482410d10ed2a86420d6064c0922221430610a852819003e149) (b1bN b1bZ
 (b1bU 0x68710155235241544330a976542310de8324c3b2a1900ed2187025109850a1912884a0610a40b003e04b) b1bZ))
 (b1bU 0x86a8a2cec4226c84a2a446860130eca84602ea504897654321074cc444bb2a19083a460a259d50c841d128930cea86420e8142c4524224301508940980e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x3099828a0aa322990b112183b4c2a09816a42870850890509191288482640a207003e02b) b1bZ)
 (b1bU 0x1818959458c915051490c8c426195d0840eed60312aec84603711447a68542013ba0a0e04a0514210a90490620980e203e06a) b1bZ))
 (b1bU 0x1cd14551d95890994c518488d0c02619d50c84173ca130cea86420b6e44957a8214035d3204d32b811a09df8426959c80d052cc0912ace6248059c508956721340312224c2bb190a022110661d94d08415a4a130eca86420a3a489876543210599224c33aa11882e08c2619d48d0416a45162211301504508920e003e1a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x19b2aa3b18ab8a30aa12111804c33aa118866489261d9508c42e044512eca86421991288967543210b809170191111218290490610a80e003e08a) b1bZ)
 (b1bU 0x8c4ac8648a62c8a24668a20112cea4862152a28d2152211301484608920e003e029) (b1bN b1bZ
 (b1bU 0xac8a626a8682a42486401806814888890c1922824a0640a40e003e00c) b1bZ))
 (b1bU 0x2611250133464545332541089765423108d680cc33aa1188467112619d508c42328830d4ea84620ff8c4c0522218304542940c816203e089) (b1bN (b1bN b1bZ
 (b1bU 0xc20ecac82aa886a446284612ed0a68421b7244a856743201d85124c32ba18816ce887015049110c1842903445406086803e06b) b1bZ)
 (b1bU 0xa06c2a4c4a8e8c8264a486212f0ca860438c322768a543201c6d9054bb2a1890634c0aa1d5908c06b94494f0ac8406388a228a75642130b9c91601a0920a18290490620a80e103e0ca) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLRL : E19B.Tree :=
  b1bN b1bTLLRLL (b1bU 0xa0a2e8ceac28086cca844e70462864130eca8640244b22987654321022190bb4c2a190810ec82a595d0c8408660552cae8640242b0189576423102115444abb219008fea8965e984090c7354150eac8642024288a8756421300e5415432ba19080bc8a2a195d048c05744550cae82406272219875643210210b24c3ab211808fe58a569d84810c732c114aec84620241448a576412300e4a1452b3a11880bc4922959d084c05724514ace842062712167958432100a054344aba1188076291a255d084c0271450cb2e864201d86876598423100a032432cba091804e18b025089830c12819003e367) b1bTLLRLR

set_option maxRecDepth 100000 in
private def b1bTLLRRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x61015354675316452434321209765843120c751133cac219085a8291a255d080c6cc144d0af268043798686859742031acc3150291114210b08520910e093003e0aa) b1bZ)
 (b1bU 0x15c9541911c59519c904c8c4c82619d50c8065b94530f4a802652d4a07986542310966413cc32a1180cb120625d9508c41c3844f52ca846212b9827a96542301958c0bd342a19083be50aa1d950c8423f150f52ca86420cb8a2c2141224308508984980d003e149) (b1bN b1bZ
 (b1bU 0x10a92b2a30a19299a083c34aa1180ee911300d089050c191290490610a80e103e02b) b1bZ))
 (b1bU 0x5754405625743681726531241230697854312060620c4bb2a099026ec1225d95048c1762c912eca82460ba96297865430125c4b03cb42a09902a4511e5a15084c154284f2d0a84026a114189756413203689244bab2109823a489da6150c480fc190ed30a82460998c27659843120340343b2cc20990236191d9661048c0d80c580a84484860a852819003e1e8) (b1bN (b1bN b1bZ
 (b1bU 0x56273607415452315324432108967543012cb1513cb42a1900ea2a825e1950c4834e50530eca86241a52228697542310c3c6243cb2a189068030a1e558d0843391510f2ac84621728a49786543120bac51604a0520624430610940c816103e12a) b1bZ)
 (b1bU 0x185d5404dd5d18d88d104d48829e19508c42c3a834d2b086421615407a86542310b0680c33caa1908581105ea2550c842bf285152ea846035f1417a58643120af4316029110c1822a14a0640940c403e0ea) b1bZ))
 (b1bU 0xc0a2a0e26ec2a84cc486a8644862130eca86024a1601896754310250a80cb53aa099023ea125a9d5008c4dc5034caf08264069a24956874123045911532bc20109996885a5e95048c11f284d2f4a806426e141598674132045892353ac209181a6489a9d610048ccb24320a22430610940c80e803e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3b3a22b0a8930aa0a299199005432ba19086648a2a195d08c42d644514cea84621991448a67543210b58a1701921122122844a0620980e003e08a) b1bZ)
 (b1bU 0x615474753156543463212342008a7654032197f0454b3aa1081cab40a619d5048c29588530cea8062546c419090c190a824a0640a40e003e089) (b1bN b1bZ
 (b1bU 0x65654375364531424232109786532410df8624b42ba19086fc2a300d08905142123044908c0c816103e04b) b1bZ))
 (b1bU 0x1805005588d1949c4d148d0c854259d6104c82038494ed0a8620501248786a542310700a23c2d32109830850a59e950c409961912cf4a82064d00c2a1124220b10508888d087003e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x6165071415255324134623075a6842301d845233cc2a09816a6287085049050a191288488640a087003e04b) b1bZ)
 (b1bU 0x66605306541545312344231208a79543210c04a1453caa19086005062a595084c2cf244cf34a864217f8c179a6543210bd854621a1124222310504920c207003e0aa) b1bZ)))
 (b1bU 0x6124617535607614752445323120968754310237f00cc32ba19081af0a26195d0c408cf8430f4ca846206f28487a654201337540c3b52a10819b8905ea19508c40c1308f30ca84602589817896543210294542c53b21188154291629d90840c9e143442414446108c0b10d003e168) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x8ca8c6482ca4a62644268a0130cea864218b1489867543210c1ca252291114180a844848c0c80e003e04a) b1bZ)
 (b1bU 0x755631562561364251322443008967540132a1e8444b3aa10984be922619d504c828431130cea8624140984c4920628301520508980e003e089) (b1bN b1bZ
 (b1bU 0x58150d50cd0495490c430150491110618308548940c816203e00b) b1bZ))
 (b1bU 0x6736012535465214752443123097658432106f210d32cba1188354912959e10c841b14434aed286240cb8a2c05242243105107049207003e089) (b1bN (b1bN b1bZ
 (b1bU 0x992b22b2229b312a08602a11292283045908c0c816203e00a) b1bZ)
 (b1bU 0x8831923b29bab2b21a1189043cb2a1900dd720661d9508c42e850330cea84603582417865942310acc50e02a0912218310448620b10d003e08a) b1bZ))
 (b1bU 0x2684a68c40a28d0ecaca428660cf2b08604263422679584310231610d4bac2190098c892a5d610c048c544334cb086402631249a6584301231490bb52c2181098c289da9610c408c5143822884c4684a40c407003e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x5459804cd51591508d08c842a159d084c349444f30ac840639e1827a68534120cd8a450192110a14304510940980e103e06a) b1bZ)
 (b1bU 0x2ccaea8c248e68c4a664a82460112eca8460351c44a8765423018c542543b2a1881504a0629d950c8062c28914eca8624143142c0540644430650940c80e003e0a9) (b1bN b1bZ
 (b1bU 0x194145915050d4908c8c42619d504c838124982280c848850c148244444620a80e103e02c) b1bZ))
 (b1bU 0xd558d158d5898494c490850c02619d50c8422d48530eca86420f9188a45242243015088c0a80e003e049) (b1bN (b1bN b1bZ
 (b1bU 0x31930a9299a0a312aa190844bb2a19086ae50b01501909122182884a0640920e103e02b) b1bZ)
 (b1bU 0xc6ac2a4cc62e8a2a4486680150eca864218be029876543120c592152492112180a84460620a80e003e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLRRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3a392b18931b18b8aa11aa1004c3b2a1908584892619d50c482b144512eca86421589248967543120b0891701905112182884a0640a40e003e08a) b1bZ)
 (b1bU 0x2ab8b2031a32b9b2a2109918904bb42a18904eb80659e1508c426e4892ed0a860253424197658432109a9124b3ac2189040c889e16590c8424a288ed12a86241208c8a2121221428610a40d087003e0e9) (b1bN b1bZ
 (b1bU 0x10d94c491094494944d0c02914888a0c0541244460640a40e003e00b) b1bZ))
 (b1bU 0x2426868482468e64c2a1886884c8688a40d107003e008) (b1bN (b1bN b1bZ
 (b1bU 0x1589114d894d9044cc4950802a595cc490350c2130cae624818b4908965732140d1240d48844c0542242450608980e003e06a) b1bZ)
 (b1bU 0x71031655416646552344231209786542301b49424bc32a189059ca0a9d96108c42b04492ecb0862416ca228967542130b5061601a05112183084a0640b08a803e0aa) b1bZ))
 (b1bU 0x8c2c0466ae8caee6a8e4a462842130eca86240b0502987654310258280cc33aa18902a310a619d50c4095188350eca8624074242a8765431023a120d43ab218902ba88aa1d590c4095d44314eca86240a21828a76543102510c0d432ba18901bc48aa195d0c408de24381244430610a40a80e403e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6e40ecca2aa6a284628861152ca86403871817a69542310c38a1610a0922230b08544910980d003e04a) b1bZ)
 (b1bU 0x1941585895cd0d5d18904cd048225d950c8068c89130eca864211a9a1857a614230a6cd03cc2b20901d3460629d5904c0a2624912eac842073d12179865432017bc6443cb2a1081ca6305e61590c8065c1510f2ac84206f48a1c0340a42430610a413115003e149) (b1bN b1bZ
 (b1bU 0xc2022a88a8a644c66482180648442850a0928224310510980e103e00c) b1bZ))
 (b1bU 0xa6c4e08c4cc8ae8a6284a6642112eac86420f342489765431206261154bab2118835a892a5d950c4819144534eca862410d942e03242242884a0610980e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0xb090290aa91a209a9a04b42b9a1086d21a302521911141842c1460640a10a403e02b) b1bZ)
 (b1bU 0x40d8555d951d194d090884c25a1d50c8430f8892f0ca8642185aa2687a543201c155043cb2a1098606a0a9e1590c806f74492f0ca860435d22287a5643021b8451601a0522218310490610b08d003e0ea) b1bZ)))
 (b1bU 0x2b2a0823b2a839b20ba9b892199104b3c2a190822a9125da150c840b748530eca864028a1c2987654321044ce0cabb42190822470259e150c805113454cf2a80264881a068a754312043cc13453aa1900a1c605a9e550c8410d284d4f2a86402861416a87543210408944532ba18901444899ea150c8410b188cf30a86420850c2679854320142460b453aa1908210291a29d50c840b014588682490890c414407003e248) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x4c2ec68aeaeeaca62488642130eca8640395aa49876543021cb1513cb42a1881654a825e19508c43285092f0ca8426194a829875643210c81124c3ab2189064e88a5e1950c8430f1892f0ca86421640a48795642130bc851601a0922221430610940c816103e14a) b1bZ)
 (b1bU 0x191d40558150dd1994c48cd08841ea615040ca8dc4130cea8062534424a8765431209ad14543b2a109840888a6a19508c424f308f4d0a8642129948a0522228301520910980e103e0c9) (b1bN b1bZ
 (b1bU 0xc40ec02a84c828a648662414f0ac84621bea248796543210df0644bd32a09186c630b015108890a1842814a0610b08b003e06b) b1bZ))
 (b1bU 0x202aa4c0844ac8246a8862614cf0a86420f0a488976541320678923cc32a091834c48a1a5d50c481c7150f12ca82460c50a2c4342248442620a10e087003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x10330a922aa0a29a191908543ab211886b4c07015089090c148248448608a80e103e02b) b1bZ)
 (b1bU 0x119154d85450d450498cc90802a1d590c842b744950cae86241702228967542130b58a1701905112182884a0640940e003e06a) b1bZ))
 (b1bU 0xc0480acc8a84a4a66c62a486210f2ca86402bbc8178695423015de20d43ab21900a60a22295d908c053028981284430642940c80e203e088) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1546605323562425431324109876543201d3b00cc3b2a1900e3a885e61950c806ff282f50ca864219b9288a75642301b8890d0290912218304510940c80e203e0aa) b1bZ)
 (b1bU 0x205345561246346135412309687543021aa220cc3b2a0901c74c05da61508c4238188ed30a82407190c1c05412444305209a0d115003e089) (b1bN b1bZ
 (b1bU 0xc44caa2648a862864188a844848a0c41442443824905806803e00c) b1bZ))
 (b1bU 0x6036154654275274651322431098675432018c9513d342a1900c5aa829e195048c2285054acf084621052249568741230851114b43aa19083e63221e5590c805b31510f2ac84260de0a2c0321221430610940c816103e109) (b1bN (b1bN b1bZ
 (b1bU 0x755466415146153224332008a57643210da09254b2ba18906d048b80c888890c141250450640a40e003e04b) b1bZ)
 (b1bU 0x3456452346142515221343009867543210c592152291114180a84460640a40e003e02a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLLRR : E19B.Tree :=
  b1bN b1bTLLRRL (b1bU 0x2c3281bc01232a3c39a3329b89211884c3b2a118810f11261d95084c08788530eca84620462849876542130231414c3ab2190808a8a261d590c8403644930eac862401b2228a67543210114a44533aa118806c512299d5084c03628514eac86420361288a65742310194924532ba10980ca48b80c88860940c80e003e1a7) b1bTLLRRR

set_option maxRecDepth 100000 in
private def b1bTLLR : E19B.Tree :=
  b1bN b1bTLLRL (b1bU 0x1941d045e1501d589ce0d9094c88d04261d950c8404fc0530eca8640227e01879564132013a4143cab2098109d2065e1590c840418512f0ac8624018c2297856431020c610d4bab21900860d0aa5d590c84030682ed4b08642026b40a9765431201318154bb2a1881098c06a1d9504c804b48550eca8260425a419a865432100f4a44d432a189005650a6a1950c4082b283350ae86420251289a75843120124914d3ac21881092486824505108c0c80e403e287) b1bTLLRR

set_option maxRecDepth 100000 in
private def b1bTLL : E19B.Tree :=
  b1bN b1bTLLL (b1bU 0x60c4ea04ea8ca8d02ee6c4caa862864212eb0c8640208d449758643021046a15342ca19080435026159d08c4020a0930ace8426010502895674310207a80cbac32190802d1125d6190c480168852ead0864200d424975684312006a1153c2b21900822e129e1590c08411704ecb128642010b80a865742310081825432ba1098040c0aa595d0c4081e6034f0ac864200b284a7856431200594153b2c219080348929d9610c4801a44552eca8642006988a976543210030c254bb2a189001860a259d50c8400d29112cea86420061448967543120030a1608920940980e103e346) b1bTLLR

set_option maxRecDepth 100000 in
private def b1bTLRLLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xb1229011ab092b221a89854bb2a1908564292a5d950c482c314512cea86421618648967543120ac831621a0524224304510940e093003e08a) b1bZ)
 (b1bU 0x9311b0a82a1218a29189aa054b2ba19084024a2a5d59084c1e12450d2ea84621008c48796541230784614b2bc2190833c1a295a1d08c419e0c92cb0e84260c9062c0541250c50682a211819003e0e9) (b1bN b1bZ
 (b1bU 0x5063564536434125422130a786543210dc940cb43aa19086de2a30151090912184244460608b08d003e04b) b1bZ))
 (b1bU 0x716207156052364534345421309876543201602614c3b2a1908301306a59610c8417f98130eca82460bc48298765412035e240c4b3aa10982f110a259d50840d7888352cae86420bf302a9657432015f980bb4c2a10981e8309da6150840cf418382282430520990d415003e168) (b1bN (b1bN b1bZ
 (b1bU 0x8a8c6a6ca2448c2464a2860114cea80427a85089876543210d054462292110580a50308508980e003e04a) b1bZ)
 (b1bU 0xec490c68e2a8ca4ae2a4686420f2d0a82605543247896540123aa59133c4aa1881546c8261d9504c829860930eca842614cb029768542130a2d214c32ba11884e88926195d084c21c444f30ca862411d9887986542310a30c244ab3a190841e4a22559d08c421d24912ace842613a922c1140641444860a40a80e103e1a9) (b1bN b1bZ
 (b1bU 0x616551534223442310c0540642448860a2128224320508940e103e00d) b1bZ)))
 (b1bU 0xa2c2cea68ee0ac44ae688644862130eca862409960298765431024cb00c4b3aa189026340a259d50c40931a0330eca864207aaa298765432013d550bd34aa0099254a825a9d50c841245052d4ea8640292281a65784312045911532bc2188122c885daa150c4810c184ed50a86204860c1869754321040c543c52b2189014a289e29590c408a514321224430610940c816403e208) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xe80c6eac82a6ee824a68462410f2ca684219cc81a876534120ce141543b29a010e6aa06a19d50c483314852ecb0684217b0a49865743120cbc51604a0514214308460640b08c803e0ca) b1bZ)
 (b1bU 0x1019c558d48995054d0c85490c0229d950c805f6c0514eca86420fb601a8765432017ae81543b2a19083d740661d950c4829188530eca8620548c419090c192290490620a80e003e0c9) (b1bN b1bZ
 (b1bU 0x2b2a32099a28991920a9004533aa099070142311490882c0544250308508980e003e02b) b1bZ))
 (b1bU 0x283b088212bb23b229a318a919054bb2a1900bf2a06a5d5908c41e444952eac86402c32219a765432017c0c0cd3ab2118835649269d590c8058f2430ed2a86204fe0c1c2142242462604920a80b003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x11545576463654232412309768542310d7e214bac3218906b618b00d1091109182282460684a40d003e04b) b1bZ)
 (b1bU 0x8832333aa23a2aa11991098543b2a1810deaa0a619d508c42d948930cea842616f2429765834021bcc54601a2112211308460610b08d003e08a) b1bZ)))
 (b1bU 0xc0a46eae688ca48c46e2c4ca282460134aec24086386049a576124031c3014c3b2a18900fb51261d950c8407da84b2d50028644bd40a8756140321ca82543ab0a1810e540a61d9508c409688930eca842604b442986754310224e20cc3b2a1908122a1261d950c4809150514cea864202e9488a67542310158a24533aa10980ac50a44430642940c80e003e1e7) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x199481591d51c8cd49050c84261d9508c4328c0330eca8426192a228976541320bbc9150890910a18304510940c80e103e06a) b1bZ)
 (b1bU 0x2064575641533442613452321098756432019d210d433aa18094f0c065da150c04a7748330eca846212c1849786543102950c0cc32b9a10848a4a22559d08c41bd24930cae86204de121c0940a484485108c0a80e203e109) (b1bN b1bZ
 (b1bU 0x13056266246214534532108975641230d68c144b3aa09186d850b00d0892111211304510940980e103e04b) b1bZ))
 (b1bU 0x20818a1012918a91aaa09a03cc32a091832540aa1a5d08c4192488cb4f286420c90a8c43242243105047049207003e069) (b1bN (b1bN b1bZ
 (b1bU 0x15d18d588c990544885510c02a595cc81072ac0930cae4268183c848965712340d1a40d48844c0548242450608980e003e06a) b1bZ)
 (b1bU 0x1815005558d9158c4c88d10842a1d59048c2e4c0550eac8460371e019a76543210b8980d089090c144250448640a10e103e06a) b1bZ))
 (b1bU 0x20c608c2c8eeac6b08e6aa48642412cf0a84620aec44976854130252a20cb42ba11882390925d96104c08d18434ed0a86420aea48a67854310252920d432ba19082388a299d610c408d144352cea8462087144a9675413022c4a0c34baa190821c3221a5d50c408b118380a84490620a10d107003e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x32300a02098ab298992131a903cb52a118867c5062a594c90432f2490d34a864219f0c179a6534210cbc54621a2121224308520910c107003e08a) b1bZ)
 (b1bU 0x1805011558dc9cd909494c4c904261d950c842a0c0530eca864034fe01987654321088621543ab2118844288a29d9508c41cf28534eac86420e7922a1121218304510940c80e103e0c9) (b1bN b1bZ
 (b1bU 0xc40eca4aa2a866c84862180684484860c11482283425406406203e00c) b1bZ))
 (b1bU 0x60ac0a4cca2eae88c42848646212f0ca80426f4c8198765403126d6124c3b2a0109b79086a5d5908c421044934cea8026510142c0542228290482610980e803e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x64060153544312353524210a865743102dad10cc3b2a0901eca507044818890c1812844a0640940e203e04b) b1bZ)
 (b1bU 0x30b2b9012320921aaa18984d3b29a1085f82a1ea159084c2b214552cea846216b864a967543120b6c31621a1121228302520920e093003e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRLLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6701554675267134532324160a756843120c8d1134bac2190855a291a255d080c6be144d0af286421600646859742031ab83150292112210b04510940e093003e0aa) b1bZ)
 (b1bU 0xcc2a40a2ec84aa848a66862130eca8642131b048a6754320176580b44baa1180cb6611a25d50c841d6304f0d2a86240ec142c4542248444510940980e103e0a9) (b1bN b1bZ
 (b1bU 0xc08959190d5949104cc48301510891091842814a0610b10b003e00b) b1bZ))
 (b1bU 0xc0ae288e6ca4ac28cea484626480114aec28604b860298765423015f2a24c3ab21180af350961aa40490d72a8152cea8206494d04a8765423013ba814c3b2a11882cb11261d9504c815988530eca84602a3441987654321057ca444bb2a118829e51261d95084c14b28522218321508940c80e003e188) (b1bN (b1bN b1bZ
 (b1bU 0xc08a486c82a4ca66242a6480114eca864218de01a876543210c5a80c828890c191290490620a80e003e04a) b1bZ)
 (b1bU 0xe6c88ac28c2a26c2a844a640150eca86421612448965742130b089170191114212282460640a40e003e04a) b1bZ))
 (b1bU 0x326645177360244357654512312097685432103171134c52a190829f8825da150c8414ec052ed0a86402a6e019876543120362114bb42a189029890a59e150c8053f4832f0ca864206aa249786543210351113cb42a1908180509da2950c480be18544244444610a40d087003e168) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1155184595ccd184c8c914802299d500c4b09a1130cea806439fd049876542310d04c462292110580a844a0508980e003e06a) b1bZ)
 (b1bU 0x140266347567545625324132108976543201a6280cbc32a188144ca06619d508c426f4492cb0e864030522189675423109eca244b3aa188144050625d5908c421524912cae8620502121c0521224430610940c80e203e109) (b1bN b1bZ
 (b1bU 0x554635621263231451432009876541320dcca244b3aa099070050700d0890910a18322510940c80e003e04b) b1bZ))
 (b1bU 0x160416747540533658532432120956784312083e145433aa091841ac0a95e1908c42074492b0ec82461052229685743210670544b42ba11883482925961d08c41880c92cb0e84260e2862c0341241450520920e093003e109) (b1bN (b1bN b1bZ
 (b1bU 0xc808aca82aec24a664286410ed2a86421b34419768542310d9520cc3b2a11886c4893015049110c1842903425406206203e06b) b1bZ)
 (b1bU 0xc88caac624c84a24a426860130cea86421842489867543210c1d2152291114180a84460640a20e003e04a) b1bZ)))
 (b1bU 0x300a882b9a382b93291b2219121884c3b2a18811f5806259d50c804f9a0312eca862407a2a489675431203c150b53c2a18109d4a825a9d504c80e55092d4ea8046270a81956874231034d124ab43a0981196885da6150c840bd190ed52a806425c0c176985432102a0542c4b3a11881542916259d08c049e14320a22430610940c816203e1c8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x180595058dd058d4c514950c82a1d950c8072a49152eca864218b9488976542103c18a0e01a49222283025088c0c80e003e06a) b1bZ)
 (b1bU 0x2cacf08e6a0c26a84a8466284112cea8620545d0198675432108e0b24c33aa190846e5869a1d5080c6862c0f2d0a864213d94479685431029e4a0c4b2ba11884ce49225d590c40a0b2430cf2a86421270c4967854310276860c3b4a9a0904801a21da550c841ab0c90ed2a86204d2061c0922221430610a892819003e1a9) (b1bN b1bZ
 (b1bU 0x1d815d985515050c890c4c8259e150c8437d8834ed0a68421bea419678542310de0324c3b2a19086c418b015089090c182290450684a80c803e08b) b1bZ))
 (b1bU 0x3038a8a3b022ba19ab219118a9044bb2a091839520a25d5904c818884912eac82460e0c228a76543210724c4453ab219083724a229d5908c41a42494ed2a82460e40c2c2140624302508984a80b003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x212328aa33090992a29918054b2ba18906a848b80c828890c148248448620a80e003e02b) b1bZ)
 (b1bU 0xc086cc2a84a8c6286aa4642130eca8642175c848a57643120b38a1602a03122182884a0640920e103e04a) b1bZ))
 (b1bU 0x150d90599d588490dcc54488d5002a1d58c49016bc1150eac64280b5e0498756231403b6444c3ab109a01db2122595c4c9012890312cea64820b722889675342105b9124c33a9920828e4a2619d4d08414724954211301520908c10e003e128) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x2cc2a06eac88f06a68484624130cae86403a5c21a856742301d2d10d43ab211886602925e15908c06de14330aec8642198068a758643201b7830e02a1124222304510940e113003e0ca) b1bZ)
 (b1bU 0x504543672456712563214125309867543210a8e22543b2a188150aa0629d950c8063029114eca8624143942c0540644430648940c80e003e089) (b1bN b1bZ
 (b1bU 0x1805951145148d48cc842259d4c90438228980a80c90891091842844a0608980e103e02c) b1bZ))
 (b1bU 0x4189909404c8d1550cc95042619d50c40a34c0312eca8642119d0291111218308544940c816103e049) (b1bN (b1bN b1bZ
 (b1bU 0x8282a331a1122b0a1990854bb2a0901edaa07015019110c184250448640a20e203e02b) b1bZ)
 (b1bU 0x6062e8accae4c642a88a642114eca846218d3018975641230aec91602a1121228288460640a20e103e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRLL : E19B.Tree :=
  b1bN b1bTLRLLL (b1bU 0x6e0c4ea66a8ac24a8e6c24a82612af0c862043fc41a6857431021f950bc34aa18810faa829619d084c07c5054b0ec840263da81a5786423101e92252b43a10098f290695da108c40784494aed0862043ba2185a67431021005442d33a108185e28704584860c40b10d003e167) b1bTLRLLR

set_option maxRecDepth 100000 in
private def b1bTLRLRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x15058190cd51d58508d48c84261d950c84321c0314eca826415d9828957643120b90a150892111211304510940980e103e06a) b1bZ)
 (b1bU 0xc55d9810411d55d8d11484c88c261d950c841d6542d0f4a8042728aa0a97654320194140d4bab21188492892a5d950c805c144334eca86403279819a67542310938a24534aa19083bc50661d950c8423d151152ca86240cb0a1c2142242462604920980d003e149) (b1bN b1bZ
 (b1bU 0x595c5919518d14c848d080300d049050c1912844a0640a40e003e00b) b1bZ))
 (b1bU 0x2a3a82383299233a9b118a09904bc32a1908274a21e5a1508c413a288cf2b086420648a8689574231045052432cba19082281a1d966108c40c90c9812844c2860c852819003e0c8) (b1bN (b1bN b1bZ
 (b1bU 0x2765634266334155412309786542310c3462602a0922218308520984d115003e02a) b1bZ)
 (b1bU 0x668c8ae2a82c2c628a44a640150eca8642158a448a65742130adc9170192112212282460620a80e003e04a) b1bZ))
 (b1bU 0x15c59805d11940dd5c514c90cc84825da1508c40b4c42d314a864209f62097685431024f700cbc32a19082350a25e1950c804cf8434cf0a846209e244a6785432014ed20d3c2b2118822c89261d9508c04cb442f0d2a864208614879685401232e0a0bb542a1188212311da61508c04b518341248442620a20d107003e1a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc220c9008eaae8ca8464662412f0ca864039ec819876542310cf140d3b2c219086608a26195d0c806d54432ed0a64821970c47968542310b2c60e02a21122123044a0620b10b003e0ca) b1bZ)
 (b1bU 0xace6028e08a8aa6a68248c64420d512a862414ae209876543120a5300cc3b2a189040b08aa19d50c8426e44934cea864212b944a1121228302520920980e103e0a9) (b1bN b1bZ
 (b1bU 0x61605164365435235242109867542310df0a24c3ab1a1086f84a2814888a109180a844908c0c80e103e04b) b1bZ))
 (b1bU 0x8190d5809115914514c8c482259d508c41e82490f2ac84620d78a4c4544244444610a40e087003e049) (b1bN (b1bN b1bZ
 (b1bU 0x28280a99a2a09a12119288543ab209816c0a070450492108581244460620a80e203e02b) b1bZ)
 (b1bU 0x46501650464765332154231209786543210b961243cb2a10985fca0a9e1950c806b944930eac840637aa227698542031bf461601a0522228310490610b08b003e0aa) b1bZ)))
 (b1bU 0x1459d0595d900d550d86090cc848261d9508c40bbc42d512a8642069620976854312034700cbc2b219081a10a25e1590c840cf8434cf0a8462067244a7856423103351253c2b2109819888a9e1590c840cb442d30ea8624051128897564213028c91434aba11881602921a55d084c09c14541248442620a20e087003e1a8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x8102b1a332b122a1189a1084c3b2a1900e53206a19d50c8071f44312cea86403819418a76542310b2490e02a0912218308508940c80e203e08a) b1bZ)
 (b1bU 0xc8c6e8ac26ae4a84a24648260112cea8026542d089876542310955444c3b2a19084b4a0a61d9508c428431130eca8642141984c4924220b014a0508980e003e0a9) (b1bN b1bZ
 (b1bU 0x40c8a6aca46c6a4828642130eca84261baa228976542130dc8a144bab218906c048b00d0490512218308508940c80e103e06b) b1bZ))
 (b1bU 0xc0a6a04cc4e2a8c6a82848662412b0ec86042d9c81a7856423106fd4253c2b2190837ca069a55d08c41a81494d2ae84260d08a2c0541218250450640b08c803e0a9) (b1bN (b1bN b1bZ
 (b1bU 0xa24a0a6a8866842a8426130cea8426195b028976541203cad80e04a11206214305209a0d215003e04a) b1bZ)
 (b1bU 0x9081aab3a29a32b21a189103cc2b21180dd5205e615908c42e930312cea864035b1419765842310ab850e08a0514212304520988980c803e08a) b1bZ))
 (b1bU 0x391a832329a13c18b9b20a2918904bb42a189029d10a5da150c805408832ceb0862406d422a67854312053921533c2a1900a809069d9610c480da44512cea86420619448a67543120308a1534baa19081863125a9d50c480c218581288488610a40d087003e148) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x5650455633671412433241209658743021d2a215432ba1810e7648aa195d0c04af42432b0ce862419a8a89675843012bb050e01a1124212310504920e207003e0aa) b1bZ)
 (b1bU 0xc6a8a8cac4648a28c24468260114ace2648151d1089576321408ae284c2b398920507106259d508c429b46112cea4862150a28d0908980a42304520920e003e0a9) (b1bN b1bZ
 (b1bU 0xce4224864a26aa8861812884c1850c85442503085205806203e00c) b1bZ))
 (b1bU 0x1894119c18514d0d5084d148c842a19d50c4822a60530cea8604313b01987654321073cc244bb2a18903f460a6195d0c8419524930cae86240db122c09422484425108c0a80e103e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x18191589ccd4d490514c843014848910c180a884a0640920e203e00b) b1bZ)
 (b1bU 0x80d94985551d18550d08c4821e55908c42ea84950eca86421882248697543120c4c61602a1120628310490610b08b003e06a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRLRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1409d854d51188c48d10d484261d950c84324a0350eac8462163182a856742310aec91602911112183045208a0a80e103e06a) b1bZ)
 (b1bU 0xc2e602a66caa8d0e8ca8484624130eca8642133622987654321099710b54c2a19084e788261d950c84272c0530eca8640338e0198765432109aa114c3b2a1900ccf086a19d508c426a44550cea8460333a2198756423108f05254bab2190833e28aa15d90c8423c0d112aec84620cf862a1124222304510940e093003e1a9) (b1bN b1bZ
 (b1bU 0x8c919591904d49184c3015049030c1842a44a0640b10c803e00b) b1bZ))
 (b1bU 0x6842e26c6a8a4a8cc8c0a84261a02a04216029c0d40c103e008) (b1bN (b1bN b1bZ
 (b1bU 0x5266031545432615234432109867542130d311144bb2a190865061225d95084c34f30512cae846218f9248967542130c9891604a0322221430610a40a80e103e0aa) b1bZ)
 (b1bU 0x30b9a80a9bb2a23229109a19053c32a19085af5069a56108c42d6a80f50ca864216ad017698542310b5220bd44aa190859e50a2a5d50c806cb282b4f3084621698647a58641320ab0316029090c1822a14a0640940c803e10a) b1bZ))
 (b1bU 0xc08a0aec84acea86cec6a624486212f0ac846209ac247695842310565a054bb2a19082aac06a1d950c8415249112eca82640929448976541230388a154b2ba1188298492a5d59048c14924580a844505088c0c80e103e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x141d1959191590cc509488c42a5d950c843456032f0ca8264180a427985642310ce092608a0524222284460620a80e103e06a) b1bZ)
 (b1bU 0x30219b932a3229b1a328909218054b3aa0109d0942261d950c8429729112eca824614a94290511218321510940c80e003e069) (b1bN b1bZ
 (b1bU 0x2c8a4ca8c28a6a646421806814848a10a144242460640a20e103e00c) b1bZ))
 (b1bU 0x10145763472648536645323120976584310287610cb3c2a188143490655da10c8421844950eac862050a2219856742310790924c2b3a188130c4865619d08c41ab1492b0ce86204c78a1c0544244444610a40e107003e109) (b1bN (b1bN b1bZ
 (b1bU 0x16617607545454233421230a768543210d99214b3ac192086ce19300d1090908982288460684a40d003e04b) b1bZ)
 (b1bU 0x81858594915114c8d50c4225d950c8070b90312cea86421874447968543201c3220e08a050c190a844a0640a40e203e06a) b1bZ)))
 (b1bU 0x28b30b2ba029193b43a29a110a184bc2b211882035069a5610c84100a8112eca846207fd0198765423103f2224c3b2a11881f310661d950c840f82d130eca8642079962a7856403123bcb054bb2a18901c8522a5d95084c0e028552eca842606e14189657432103589444bab2109819c48a9a5d508c40ca1894f2ca824605b8c2a75864321029c344abb4211881441925d619084c09d0c580a44430608a852819003e248) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x664a068286a24a88a426112eca86043965018679542310c386260491110a18308520984d115003e04a) b1bZ)
 (b1bU 0x3101280b99323289a128aa1854b2ba1180cca4926995d0c409e12430d2ea84603328c486a754310278460cb43aa19084861a25961d0c841ae0c92cb0e86204d3061c0942251450684a211819003e0e9) (b1bN b1bZ
 (b1bU 0x180c41515198d448d108c84261d58d04837f60530cae86421b82249875634120df91144bb2a18906fa50b00d04905122182884a0640940e103e08b) b1bZ))
 (b1bU 0x1418c1cd551c599594c49108c48225d950c481d894530d4a86402e9ca08796543120736413c4b2a189039320661d950c481a38454f2ca86420eea84a89654321076d40d433aa11883be91261d5908c41c214950eac84260c28a2c1141228302460640b08c803e149) (b1bN (b1bN b1bZ
 (b1bU 0x10556446335352412432108975642301d6a80cd3b2a18816ac50701490891091842814a0610980e203e04b) b1bZ)
 (b1bU 0x881b2bb2a312a29a32110984bc32a1018ddca0a9da1508c42b648950cea862416f2427865943021b2c51601a0512218310450610b08d003e08a) b1bZ))
 (b1bU 0xd1d814d5018945950c495084c2a59610c8417998130eca86204bb48189675413205da2133cc2a19081e2321da25508c04f118981284430520984d115003e0a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x32b23011a9ab122921899208543b2a1890692889a61d50c4833e284f50ca862419b1287986542031ba09150190512218304510940c80e103e08a) b1bZ)
 (b1bU 0x53544343325145214123500a43212283425108c0c80e003e009) (b1bN b1bZ
 (b1bU 0xc6b06ea2c2486a4886401c0644444860a1128228320520920e003e00c) b1bZ))
 (b1bU 0x17360547062752146354322143098675431208d8b24c33aa190846458a9a1d50804e2c2c0f2d0a84621121447968542130880a144b2ba11884224922595d084c2032450cf2a86420f70c876985420317786143b4aa19083381a21da5508c41b90c90ed2a84260c7862c0521220c30610a852819003e189) (b1bN (b1bN b1bZ
 (b1bU 0x8c2a8ca8ccaa284646642112eac82461b8b029875642310dc11244bb2a18906d450b00d08921112112884a0610980e103e06b) b1bZ)
 (b1bU 0xc9405181910919590548cc4825e1950c8431284950eac86403742249786542031b1511601a2120a243084a0610b08b003e06a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRLR : E19B.Tree :=
  b1bN b1bTLRLRL (b1bU 0x30ba283b0bab98c2329232911a19084c3ab2190090930a61d590c8408498352cb086420484c0978654213023a414bc32a108191d206259d5048c08a88512cea82406454419876542130215814c3b2a108190ac06619d508c408155112cea846203d2a289675423011e950acbd3081218dea829e1950c8405f5114f0ca842602c282a78654210316140d432ba19080868a2a195d048c03444550cae824061a2217698543210104643b4c2a1098062309da6150840c31182cf2b086420250a8689574213012451344aba108189228702508860940c816403e327) b1bTLRLRR

set_option maxRecDepth 100000 in
private def b1bTLRL : E19B.Tree :=
  b1bN b1bTLRLL (b1bU 0x705614451573605272468634322134098765432100e7014c3b2a190807150a5e15908c0437a832d4b0864201b54089765431200d68144bb2a1881069406259d508c403388912cea826401944289675423010c620d3cb2a11880605a29e59508c042f2c54f2ca80642171606a875432100b4a43543aa1890058509aa1d50c8042b282d50ae86420151286a758431200a4914c53aa11880503125ea1504c8027184b0f2c8642013068695a742310098322c353a109804a18a44430608a852819003e2c7) b1bTLRLR

set_option maxRecDepth 100000 in
private def b1bTLRRLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x19951810dd14d1d490c4c8842615d90c8431fc0350cae842618f2227a68541230be0a150890514212304520920980e103e06a) b1bZ)
 (b1bU 0x1c80d415119d8484d84d090c942255d90c8424288912aec8624121442a865743210909125432ba189048488a69d950c8424230934eca8624121182e0322218290490540940e003e0c9) (b1bN b1bZ
 (b1bU 0x32a2a3189aa09918a9120054bb2a18906e781291490890c0544242460610a80e003e02b) b1bZ))
 (b1bU 0x20aceac2aa0c906e486e44688642112aec84260bf4c889675412305ea60cc3b5082192d530225d950c4816791112eca86024adc8198675432104da244c33aa18811ff106a559d048c17e54952cae84260bd2a1587a6140325a95054bab209902cea12a5d5900c495b50350cae846209b224a8657413023fd10cc3b2a190817a322a1d9508c410c18952eca826405c0c1987564321043054543ab2118817a29225d590c480b814380a82430610940c816203e288) (b1bN (b1bN b1bZ
 (b1bU 0x18150d9c95d84994c5088514c2a1d9508c435148550eca86403851488976542103d0ca0e01a45212283045108c0c80e003e06a) b1bZ)
 (b1bU 0x301a023198ab2a30a912a099043cab2118857720a1e55908c06ba90330cae8426157c2297a5642301ae540e04a1114181230320584640a403e08a) b1bZ))
 (b1bU 0x94150114d9c518ddc4984d08c942619d50c8411284930cea8624089422a8765432104e142543b2a1890270a0a619d50c8411e28930cea862408f1429857634210414945433aa190815a492a19d50c480ad245c06444504908c0c80e003e128) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6065365162453414354232108975634201ce640d433aa1900e74c065d9610c04b35442f2d0a684219b9447968534102cd8a0e04a05122182884a0640940e203e0aa) b1bZ)
 (b1bU 0x32812b280b39a1ab2a0a119a1084c33aa09904f091261d95048c21f48530cae82641482249875641230a3911453b2a0901d2460629d5904c0a7f24912eac8240713921c0340a42430610a40a80e803e0e9) (b1bN b1bZ
 (b1bU 0x60656345634435212342108976541320dca21543b2992086fe89300d089090c1812884a0640a20e103e04b) b1bZ))
 (b1bU 0x182b213b2939aa310ab1a18844b3aa1900bfec05e25950c481f7304f0d2a86240f6142c4541248448510940980e103e069) (b1bN (b1bN b1bZ
 (b1bU 0x180a32a9b12b0a299211884c3ab209816bf0870150892111142250450604980e203e02b) b1bZ)
 (b1bU 0x61041655417656454322331209785642310be6424bc2b21018deea0a9d6190c842fa4910ecb2864216c0a47865942031b7051601a2110a14304460620b08d003e0aa) b1bZ)))
 (b1bU 0x6502170713576145425533424321078a954312028780bacd421188141c02a195d048c09fc054aed0826404f601895764231027e822cb43a190813d405e1659084c09d88534eca862404fb089a8764213027980d3b2ca190813a8a22a59504c809d30922218290488540910e103e168) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x32a3831a92b23912a18992084c3b2a118865380661d59048c31e444f50ca82461809428a75641320b189150890511218304510940c80e103e08a) b1bZ)
 (b1bU 0x506205377562654463143423210987654312091a144d33aa1890500c06a595d08c426e44934cea862413e142c0541228290490620980e103e089) (b1bN b1bZ
 (b1bU 0x130231aa9318a1aa9a11084c3b2a19086ed806824828910c1812844a08a0c80e103e02b) b1bZ))
 (b1bU 0x389030a9a2ba0b1931aa121098434aba180936720655da10c8059b84350eac86420d5b04a87564320169180d3c32a1188364a129e5590c805b15030b2ec86240d80c1c0544222250450620b10b003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x2a29218a99129099a0aa00690a8908980a42450608980e003e00a) b1bZ)
 (b1bU 0xa0a80a62c2c62c824866484a130eac86421702248a67542310b68a270190914214290484620980e003e04a) b1bZ))
 (b1bU 0xa700a880caeeac6ca8c6e2486442130aec846208942498756423102ea11543ab219082248a2a15d90c840ba44552eca846208f1848976542310348c144b3aa190823c522a59d50c840d2285c0644450520910980e003e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3b1312012aa09229a9a098453b299200e662926a1590c842db14534cea68403998687a58642310b6c31621a1124222304510940e093003e08a) b1bZ)
 (b1bU 0x5017264653751563623241432008a57614302a8b01543b2a1900c5f40a25d9508c429e28930cea864214a94290912218321510940c80e003e089) (b1bN b1bZ
 (b1bU 0x141451514490d0c94c842a1d590c8438145180a44444860c0542250320520910e103e02c) b1bZ))
 (b1bU 0x381b033a1b0a932aa18aa19210844bb2a18903d5209e61950c085cc90312eac86240dec22897564312064e10d4b3aa189044ec06a5d590c8060244334cea8604312141c1141228290484620980e403e0e9) (b1bN (b1bN b1bZ
 (b1bU 0xce268cc8c8a824a664a42112eca82641b63029875641320d991144b3aa19086d450b00d0890514212290490610980e103e06b) b1bZ)
 (b1bU 0xd41889851d4dd455090cc4821e5950c8431290330eac84621882819865743210afc51602a2112212304460620b08d003e06a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRRLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x902b01a893b232b229a191084c3ab21900e49806a195d0c8072344312eac84621639818957642310ae4a0d0291114212304520920980e203e08a) b1bZ)
 (b1bU 0x1a80b1a9b8b0323a2b8aa1211904c3b2a1900ccc70a61d950c842653832ecb086421321c07a96542310948c13d4b2a1180c9c60629a550c8425228514d2a8640327141987654320198c714c33aa11884c43825a1d50c842611852d0ea86403300c189a65423108f0524d432a1908334289e5a950c8423c0d0f4d0a84620cd062c4342248444608a212813003e1e9) (b1bN b1bZ
 (b1bU 0x31008232a39aa8a1992290844bb2a09186c108b00d0890914181288460640a20e103e02b) b1bZ))
 (b1bU 0x382b023a82b212a3119b291a099084c3ab219082c72222595d0c4816385150aec84620b1a44a95674132058d124d3b2a09182c660a299d5084c16328580a82450610a40980e103e0c8) (b1bN (b1bN b1bZ
 (b1bU 0x50463654655445331214223009a67541203d23014888890c190a90490608a80e003e02a) b1bZ)
 (b1bU 0xd80481514d189944910c8c4261d95084c2ca60512cea8640364b018957641320b18a1604a1114211290490610980e103e06a) b1bZ))
 (b1bU 0x65740256501477663446512334210987654203155e80cc33aa09182a910aa1d950c4812749150eac86240a72288975642310558c25432ba189024a4a2a195d04c80e624981244430604a40a80e103e0e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x8cac8aa82c6c68264648240130cea80643a1d049876542310d10c462892110580a844a0508980e003e04a) b1bZ)
 (b1bU 0x190188151950dd48d94c904c842259d50c4829989130cea8462140244987654213088d214c3ab2118852c89261d59084c29444514eac846033c124c0340a42430610a40a80e103e0c9) (b1bN b1bZ
 (b1bU 0x22444246c8a86286a188688482890c09482443824905407003e00c) b1bZ))
 (b1bU 0x301200aa93233b9b2a1a8a1189052bc32190843380a95e190c80618c032ecb0864210bc22a67854321085921533c2a1900c2a905e1a550c841852852cf4a86420c68c2a1124222310510890d087003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0xec2ca8a2ecaa84668424612ed0a84621b2442a685742310d9c324b2c3a18906a618b00d109090a182282460684a40d003e06b) b1bZ)
 (b1bU 0x2440a2caca8aac64826681350ca86421859887a68542301c2ca2610a0521230b01544920980d003e04a) b1bZ)))
 (b1bU 0xc8aa0c48a06a86e30a4c2466824130cea824607f44298675412303ea20cc3b2a19081ee9a1ea195008c4ee4c14cf0a8642074a48a76854321037d20d432ba18901b48a29e59504c80b61894d2ea82460600c2a8576431202a43452b43a099013e192559e1084c0a60c581244430604a40d095003e188) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x4c4c068a8ce66a288a246130cea8604395c488976543012c6464601a0521218308520988d095003e04a) b1bZ)
 (b1bU 0x1415895d584dcd9c90508cd0841a9e550084e845412f0ca864033c281a6857432109c112434baa10984ae30a1e5590c842461510f2ac84260db0a2c0521224430610940c816103e0c9) (b1bN b1bZ
 (b1bU 0xcc8c02a86a82a644a682412d0ea68403bec44a695743201df0524352b9a0096dc28700d109050a182248460620b10d003e06b) b1bZ))
 (b1bU 0x6c2ac082a28eaee8c8a464246130cea84602eaca2986a5432017425044bb2a091839d20a25d9504c81c584912eca82460c34228a7654321076cc44d33aa11883b4511ea5950c049b0150f52ca82064d00a2c2140624302508984980d003e129) (b1bN (b1bN b1bZ
 (b1bU 0x610613431545452325134209678541230d61214bac3219086a688b00d089050c1882843425106806803e04b) b1bZ)
 (b1bU 0xc0ca862ca4ce8a2a8664842112eac86421754848a67542031bb8a1602a0314214290488620980e103e04a) b1bZ))
 (b1bU 0x558da1091c410dd9590dc8104d48225d9450c81721a112eca82640b90c889765431205b06233cc2990a02e82c19e6148c50174151a02a0421648904c086203e0a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6415463736565451423232109856743120d35814bb2c211886408925d9610c4834b44530eca842619e9829867534210ce4a4601a0924221428510940980e103e0aa) b1bZ)
 (b1bU 0x181aa92b18a3230a12a10983c34aa180955110661d9508c428a608ed30a824611c8c2c05422424305209a0d095003e069) (b1bN b1bZ
 (b1bU 0x151d994d98d49050c8842619d50c84382291806814888890c1822824a08a0c80e103e02c) b1bZ))
 (b1bU 0x6424651023344551331542098675431028e700c4bb2a189047140a25d950c40a37a02cf34a86402ec0c190912218308544940c816403e089) (b1bN (b1bN b1bZ
 (b1bU 0x40154564665531242321309786542103d9a20d342ba19086dc2a3015089090c188248448604b10d003e04b) b1bZ)
 (b1bU 0x182b1328b22b1a0a292199084c3b2a1180d7908661d9508c071a6034f0ac84603622218976542301c4ca0e08a05242222844a0620980e203e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRRL : E19B.Tree :=
  b1bN b1bTLRRLL (b1bU 0x701314067204763854536725524312087965432102364143cb2a190091b2061da550c8408a8850ed2a864024544198765432102015444b3aa11880f0a8a259d508c0478542f0b4c2086438aa0978654321016d444bc32a19080a8a0a5e1950c804545032ed0a8642021a4897685432100d1214bb42a1900868906a195d0c840684514ecb08426030a22a76584210318510bcc32a118809c609e619508c044e302ed2b0864201e8a876958421300ac513b4ac2108185628702508860c40b20d003e2c7) b1bTLRRLR

set_option maxRecDepth 100000 in
private def b1bTLRRRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xcc2a6caa8ce290a84668424130ace8462190424a865742130c89114c3b2a18905f42a2a1d5908c42b61492eb0c846216c8649758642130b5431601a1120a28304520920e093003e0ca) b1bZ)
 (b1bU 0x753660535014536643124423120986a54023197e5043cb2a18904bd20661d950c482418514f0ca846212ba84a89654321093d40d3b42a19084a49129e1590c8424814950eca86240e10a2c0541228308460640b08c803e109) (b1bN b1bZ
 (b1bU 0x89189515054d4c48d03015049110c1882844c2688a40d003e00b) b1bZ))
 (b1bU 0x3057364427614757663515242310986754203160620c3cb2a09902f6ca21e595048c176642ad34e20648b732089765431205818444bb2a1009aaac061e5950048d4850330cae8624090a28987564102337d10bcb42a1890268521e5a15084c0fd284f2d0a820467d94189657431205349444b2ba10982ba48a25d590408d4a24380a82488860940c80e403e1e8) (b1bN (b1bN b1bZ
 (b1bU 0x8ca6ecaa2a886c624284460134cea84261a0e01a976541203d12814848910c192290484604a80e003e04a) b1bZ)
 (b1bU 0x302980a9a31a3328922192908543ab21180d8f80669d9508c42c660534eca8460362b016a85743120afc915049050c144250448640a40e103e08a) b1bZ))
 (b1bU 0x293838b21aa320ab28a3909a119004d2b38918228f80a6959c48d0147c0312eca802649530898675432013a9814c33aa19081d4c06a1d950c4814650550eca86204a3281a867543210504a454b3aa189027c50aa59d50c4093e283492444504888c0c80e003e148) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xca08a08ca8a8824642664152cea864039a1488695742310cd052610a45222223045828a0c807003e04a) b1bZ)
 (b1bU 0x1c1505d0d594d898d185148c84261d950c8061d84330cea862054b301a875643210861124b3c2a1900c288865e1950c409f93032ed0a86204f8141c0541248448510940980e203e0c9) (b1bN b1bZ
 (b1bU 0x65063657453513244322109876543210dd5414c33aa19086fe52300d02911112183044a08a0c80e103e04b) b1bZ))
 (b1bU 0x1815005495951d91d14c850c84c29e1950c4820ac034ed0a8462104a44a67854320182120bc2d32109830a50a59e9508c41971892cf4a86240d08c2a0924224310510888d087003e0c9) (b1bN (b1bN b1bZ
 (b1bU 0xb00a0312a12a992121a8984b52ba19086ac28b00d088850c188288448610b08d003e02b) b1bZ)
 (b1bU 0x2018b322ababa32891a11908453b2a0918608c0a29d9508c43036032f0ac842617c2227968541230c04a1604a1120a28290490610980e103e08a) b1bZ)))
 (b1bU 0x536546170527462756344123213097865431203a7014bc32a19009d18066195d0c480d08450f4ca8642073a8487a65431203994143d32a18811caa061da950c480e4484f30ca846206198479865432102c8c12c53b211881582921e9950c4809f145442444446108c0b08d003e168) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3436546142362512525143009876543210c6ca452291114180a824888c0c80e003e02a) b1bZ)
 (b1bU 0x256215034564363144512309876543120a26814c3b2a188151140661d950c482338852d4ea86240eb0c2c0922218308520984d215003e089) (b1bN b1bZ
 (b1bU 0xb3901b0ab12aa1baa219084354aa1180ef7c0a1aa5508c077ae02cb53086421bcf009867542310de3014c33aa1180eef80625d950c84378a0512eca86403bbd01a967534210de18154b3a9a100eeec0644444860a1128228320520920e103e12b) b1bZ))
 (b1bU 0x5203505416461213613424325098675432106b62244abb2189034b10aa559d0c4819d44514eac86420dd982e0322218290490540920e003e089) (b1bN (b1bN b1bZ
 (b1bU 0x61505146156323546142320697a541230d58a1353c2a11886a648b015019210a1882a14886106407003e04b) b1bZ)
 (b1bU 0x4a6cca8242a826c2a6884640150cae8462158a228967543210adca1701909122182884a0640920e003e04a) b1bZ))
 (b1bU 0x8606a8c4ca2a2ce48ca428660f12ac8604264422789564301232210d4c32a181099090aa61950c048c848334eca86042641429a76543012320a0c3d2b2181099028a1e9590c048c8143822884c4648a40c407003e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1645406356375452431322109865742301d3300cc2b3a1180e38885ea194c90433730912eac84621781818957643210bdca0d0291114212308520910980e203e0aa) b1bZ)
 (b1bU 0x19185490d8d4948484cd1500261d94c9042a546130cea4862153228d0952211301484608920e003e049) (b1bN b1bZ
 (b1bU 0x802ca68a2a4866a4842180a80c888a109184290488608980e103e00c) b1bZ))
 (b1bU 0xeaac268c422e8c4a8264486a0130eca8640318e0298765432108b9244c3b2a189045a90a61d950c841f629112eca86240e8142a49222283015088c0c80e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x8282ab299213228a199084d32ba09906d848b015019110c184250448640a20e103e02b) b1bZ)
 (b1bU 0x26c024e8ca8cc8a4a2866134eca864218c9818a67543120c64a0e08a0924231302548940980c803e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRRRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x2a09a32bab932330a29919084c2bb2189064cc0a5d96108c432744930eca86241891828957642130baca1601a0924224422510940980e103e08a) b1bZ)
 (b1bU 0x5056474745365841613243212095678432109d210cc33aa18904e4c0a59d610c482704454cf0a8602534a219685734210904544b42ba19083742925961d08c41c30c92ad0e8426125062c0942241450520920e093003e109) (b1bN b1bZ
 (b1bU 0x15605434563352414322108967542310d8ca144bab21900edc4a280c848910c1822884a0888c80e103e04b) b1bZ))
 (b1bU 0xc2e680e28ace68ea86a846424a12eb0c86240c9581a658943120646c044bb2a109832140a25d590c4818fa030f2ca86240c748178a6543210634c23c532a1809318605e19650c4818b2452d4ea84620c58c4c1114212310504984a40b003e129) (b1bN (b1bN b1bZ
 (b1bU 0x6c0ae0c6a6c88ca2a8484642134eca86241821828a67541320c10a1602a1124222304510940980e103e04a) b1bZ)
 (b1bU 0x159518dc5051544c48d0c94802a1d5908c42d644912eca846216d1448976542130ac4a1701909122182824a0640940e003e06a) b1bZ))
 (b1bU 0x14a00519cd9519505d51c84d08c8026959c4810d66c0934ace24806b360298675430213b1824c33aa19009d8c0aa1d950c8416550950eca86240b2a82a87654310259140d4b3aa19082be512a59d50c4815f285486444504908c0c80e003e128) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x23ab0ab08b19a28991a11200453b2a0901e7f82229d950840f06c0512eca82461a32488976543210d112152492110580a84460620a80e003e08a) b1bZ)
 (b1bU 0x30461653747547356514223210987654320183e10cc3b2a1908538c12619d50c40a9460350eac8462137a24a68754310282910c4bb2a19084b06125e1950c409ca3032ed0a86204e4941c0542248444510940980e203e109) (b1bN b1bZ
 (b1bU 0x224442468cac8286a188688482890c09482443824a05207003e00c) b1bZ))
 (b1bU 0xc06804c28ce6aac8aca248646212f0ca82406f848189756413026c61244bab20901b7d086a595d0c8420845152eac8462109a24c0542228290482610980e203e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x672604615175452315334206789542103dae20bc52b21900ece2a3025089050c191290490604a806403e04b) b1bZ)
 (b1bU 0x8062c8caae8ecaa2648446210f2ca8642186b22678a543201c219044bb2a0990608c0a29d9508c42fe60330eca862415da228a75643120b9091604a1120a18290490610a80e103e0ca) b1bZ)))
 (b1bU 0x1804c1d505d898550990d5094c84c25e1950c48121c052f0ca8620490e01986574312046a114c32ba18812350861e9950c481205050f4ca8620490281876a54312047d2143b52a188123e905e61950c4810e304f30ca862048718186a574321040c543b52c21890150289da9610c408a8143442424486108c0b20d003e1a8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc0c28c0a2e6ca84a8424668a14f2ac864219aa81a965834210cb91254b2c1a0095e6885ea594d08433530334d0a86421971449a68543012bcca0e10a11212313024904c0680a803e0ca) b1bZ)
 (b1bU 0x282b23b0a2a29b9b20992191084c33aa19084e90a2a19d5080c68e6052b0ec8206534a228976543210970c43cc32a1188398611e5a1508c41ce288f2d0a8426128142c0940641450520920980e103e0e9) (b1bN b1bZ
 (b1bU 0xc288ceeac8aa284646642130cae68421bf2289875642310d911144b3a992086fa51300d02921122122844a0620980e103e06b) b1bZ))
 (b1bU 0x2b08813132ba31a1a9a12a18904bc32a18813df2065da150c805ee88352cea86240f6aa49a675431207b150bc352a1810bd6a829e19508c41ea509512ca86402f4a81a9765432106a512543b2a1900b1c8865e1590c841e214950eca86402c20a1c05412183084a0640b10c803e169) (b1bN (b1bN b1bZ
 (b1bU 0xb3a0298aaa31929322190843cd2a18906bbc0596a6108c435ce0150aec82641ade018a75642310d6e80cd3b2a10986b6c0641448860a1128228320510910e103e0ab) b1bZ)
 (b1bU 0x30338b3a293aa9a89a21190844bab21180de5206a1d590c842f160330ace86421682218a57643210b84a0e02a11112182884a0640920e203e08a) b1bZ))
 (b1bU 0x43245656356614324215134009a567120345cf024c3ab21180af2a1261d95080c57c50550a44430642940c80e003e068) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1025564733652454233142109786543201d3e40d43b2a1180e4088699e150c8070018350eac684219b8a89786543210b8c50e02a0912218308508940c816203e0aa) b1bZ)
 (b1bU 0x404c6aac8c68826c2a84112aec8260555301c0942260c30544940c816403e029) (b1bN b1bZ
 (b1bU 0x3280ab3aa0a129a19190844b2ba190870649261d58d08438124580a80c848910c148244450620a80e103e04c) b1bZ))
 (b1bU 0x3030932322b9ab93aa8919a1084c3b2a1881477406619d50c4823854930cea862411a2a17a685430218b9504bc32a1188452a125a1d50c40a235034d0ae846210c224956874320181d10cb3c2a18813b63065e1950c841bd1492f0ca86024c98a1c0522222430610940c816203e169) (b1bN (b1bN b1bZ
 (b1bU 0xc8acc0c2a68a2a6486442812f0ca82605b542187a6543210db8545343aa1180eac2870251090512184241460610b10d003e06b) b1bZ)
 (b1bU 0x12b02901b20ab2a09aa2118903544aa11886285062a595048c2bf244d152a84621898c189a6541320ad051621a0924224310508908c407003e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTLRRR : E19B.Tree :=
  b1bN b1bTLRRRL (b1bU 0xd5d519814900d4990d194850c482595e10840c898434ad0e8402644a41a8756431201b8c4543ab210098ce605e15a50c84047250f0ad2862041c121967a54321011c644b3d2a108187030704544920c415107003e107) b1bTLRRRR

set_option maxRecDepth 100000 in
private def b1bTLRR : E19B.Tree :=
  b1bN b1bTLRRL (b1bU 0x80ace40c2aeace70a4e48870266482130eca86420306049876543120183014c3b2a18810bf8061e5590c8405e9090f2ac862402f48297856432100ce124bc2b2189006708aa5d590c4804068952eac864202034276a5843210175a054bb2a19080b8c12a5d950c4805c60552eca862042db01a87654321014d22543b2a18900a690a6a1950c8402d289350ca86240169429a75843210168924d3ac218900b448a844505108c0c80e103e267) b1bTLRRR

set_option maxRecDepth 100000 in
private def b1bTLR : E19B.Tree :=
  b1bN b1bTLRL (b1bU 0xe8b06c2084e04c6a28acec8642a86152ace8426012322a95674210309190bb44aa1908046c82a59d5084c01860552cea842060c301a65794231004912532bca109802288a995e50840c11442d4eb286420091286a7594123004491353aca09018224859669d084c0241c4cb34e84206120e1986754321008c703b4d2a1098030309da6950840c18182af4d286420090a857a6941230044512bd34a0901822285d5aa508c40120c8ead528426008862756a94210304430e48b090c14815003e2c6) b1bTLRR

set_option maxRecDepth 100000 in
private def b1bTL : E19B.Tree :=
  b1bN b1bTLL (b1bU 0x30a6ecca8a08e7004c82ef0c6ca4862412d0ae864020ed849685743021076c14b42ba1881039606996610c8401bb0112eca846200d504897654213006a8144bb2a188103340655e190c804189892af0c860420c4c2a95684321005e6043cb2a118802d2121e595084c0169050f2ca862040ac819768542310052224bb42a109802910aa15d908c401360950aec8426009b02a657843102048d4532bc21881022692995e10c048113450af4c20864081a07a86543210034c43d432a1188018611ea195084c00c304f50ca86204059819a65743210028944d32ba11880124926995d084c009244ed12a86420050c87689543210024623b44aa189001230a1a95d0c8400f150ed4b084620070a476a584213003851608860a413095003e446) b1bTLR

set_option maxRecDepth 100000 in
private def b1bTRLLLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3aaa3b18a90b0b18a1a9a11004c3b2a118858451261d95084c2b728550eac846215b924a875642130b0891701905122182844a08a0c80e003e08a) b1bZ)
 (b1bU 0x302982a13b2a931a338a19121884c3b2a1188400892a1d59084c1e044530eca864210d9488976541230838a14c3b2a19083764a261d9504c819d24930eac82460c8922e0320a22430510940c80e003e0e9) (b1bN b1bZ
 (b1bU 0x30155465634541234221309786543120d92115343a9a100edc2a300d1090912184244460608b08d003e04b) b1bZ))
 (b1bU 0x48206ece482aca8c6c6a84260f30ca82640bdc8279865413025ee40cbb42a18902f710a5da150c4097b8832ed0a862407b24297685431023d920bcc32a09901ec609e619504c08f630381284430620aa0b20d003e108) (b1bN (b1bN b1bZ
 (b1bU 0x1c18158d148d188914c4d084261d950c8434f90950eac86241a6a229a75643210ce894601a0512218304510940c80e103e06a) b1bZ)
 (b1bU 0x40c49919951514d948502a595d0c842aa60530aec8260555b01c1141260c30520990d415003e049) (b1bN b1bZ
 (b1bU 0xc8a2a66a86a824248640180a80c848910c1922814a0640a10e003e00c) b1bZ)))
 (b1bU 0x1650130256724635542344531089756432104c28244bab2180925f406a1d950c84111488f52ca86402971847a965431204b4c13d432a19081e2511aa5d50c084f528588a44450610a40980e103e0e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x5941c541d90dd0cc91508c4825e1590c04b3990350eca682419ba82a876534021cd940d433aa189066090aa15d90c04afa48330cae86241970a29865743120bcc50e04a0514214308460640b20c803e0ea) b1bZ)
 (b1bU 0x312032a83b09b1222989a2919084c3b2a1900c39086a19d50c04a906032cf0a860250922198765423107d4c24bc32a18813e8606259d508c41ea2892ed0a86204f4941c0940a48448510940980e203e0e9) (b1bN b1bZ
 (b1bU 0x1805551cd98d0c5509088c41da255040cb8064130eca86421bf2289876543210d991144b3aa11886fa49300d0290912218290488620a80e103e08b) b1bZ))
 (b1bU 0x2362602757143474641553132098765431207de5144b52a1900bf7281e2595084c1fa9050f2ca86240fcc818976543120796113d4b2a19083de605ea5950c8418d148f52ca86240d40a2c2141224302510984980d003e109) (b1bN (b1bN b1bZ
 (b1bU 0x610613461554425352134209678541230d792153ac3211886b688b00d029110c1882843425106806803e04b) b1bZ)
 (b1bU 0x3020830a30a93a29299aa09903c52b219085e9211e5a1508c06cc888f0d2a860436ec42a865743201bcd14601a110c182250320584640a203e08a) b1bZ)))
 (b1bU 0x736450617063753642457522143210987654312023e4144b3aa099011f10a61d950c8047b644ed30a864204b3209857642130255814c3b2a1900924c0661d590c8406051130eac862402ca82a865743210171145432ba09180aa88a255d908c406028912aec826402c9428a5674231017092452b3a10980aa48b02508860940c80e103e1c7) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xa2b3019312ab1a9a1091a08543b2a109864688a29d9508c4313288f30ca86421669248976543021bb89150191110a18308508940c80e103e08a) b1bZ)
 (b1bU 0x231302882a129b2b198aa119084c3b2a1900cbd20625d590c8424585112eac86420dbc219a675432109e180d4b2ba11884da892a5d590c8066b44334cea862413b141c0541228290490620980e203e0e9) (b1bN b1bZ
 (b1bU 0x2cc8a6e6aaca62848464212f0ac82641baa829687541320d90614bc2b192086e029300d04911142113084888c0c816103e06b) b1bZ))
 (b1bU 0x13831822b2a132a9b09a1219084c2bb2109832310aa595d0c8419145114eca82640c8984e0322218290488540910e003e069) (b1bN (b1bN b1bZ
 (b1bU 0xccaa0c64c8684a84a626482130eca8642182142a875642310c1091602a1121218304510940c80e103e04a) b1bZ)
 (b1bU 0x4118159854d914cd488d10842a1d59084c2e1c04cf30a842076ec416a75942013b6090d049110c140a50450640a10e403e06a) b1bZ))
 (b1bU 0x526605250417532366241344321087956432105a2414bc2b219081fd08aa1d950c84130684ed2b086420b2b40a97654321058d8154bb2a1900ac0c06a1d950c8415448512eca86420739448976543210398a154b2ba11882b84926995d0c48149245812844505108c0c80e103e168) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xecc0280c2aa2a862a48486640f2d4a84621a11418a96532410cb8924d432a1900db04861a6950c84342182f34ca68421970a878a6542301b6050e22a2121224308520910c107003e0ca) b1bZ)
 (b1bU 0xa031033a23329992a9920990844b3aa1881531106619d50c8422948950cea86403142419865742310a71125432ba1900d2888625d590c04a9230314cae860250f921c0541244430610a40a80e203e0e9) (b1bN b1bZ
 (b1bU 0xa02c6a8626a848644a2180a80c848a10a184290488608980e103e00c) b1bZ))
 (b1bU 0x38132b0a01aa9a3ba31a89209184d3b2a1890444c06a595d08c421744934d0a84261109429a68543120880a0c34baa18903fa30aa56190c841b40c952b0c84260cb862c0542250c50520920c213003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x32b3a1b0938a0aa1a19128044bb2a11886d049380c848910c148244444620a80e003e02b) b1bZ)
 (b1bU 0x32b29a3ab10a30989aa2191004c33aa11885c051261d950c482d628550eac862417d928a865742310ac492701909122182884a0888c80e003e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLLLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x18814501958c994c54d0c908426195d0c08723444f30ac84027881818957642013b9ca0d0292112210b04510940980e403e06a) b1bZ)
 (b1bU 0x22aa0b3a9b8b28b9a091992100453b2a0811ba982225d950408e62c0512cea826412aa8889675431209454244b3aa19084b4a0a619d50c4825f49130cea824612ea44a4920628301460640a10e003e0e9) (b1bN b1bZ
 (b1bU 0x3181100aaa298a9232198904bd32a10986bc30b01510891091842814a0610b08b003e02b) b1bZ))
 (b1bU 0x405761753652171746524231324008a576143025ab01452bb0a1902d580661d5908c417fa9150eac84620be542a8756423015f2a0ac354810a1ad9502a59d5004c928a1150eca8640276d02a8765432103b680cc3b2a19082c912261d950c4815888530eca86204ac4418976543210504a44c3b2a109827c50a61d950840d3e28321218324510940c80e003e1e8) (b1bN (b1bN b1bZ
 (b1bU 0x1c8141855908d0d850d4c90842a1d590c8072444952eca842078a981a867543102c68a0e01a0924224302510940980e203e06a) b1bZ)
 (b1bU 0x128319238b32a98a9a21189043cab219085912069e195048c2c650530eac84621622819768541230afc61608a0914211310488620b08b003e08a) b1bZ))
 (b1bU 0x1585c41d91d501959150dc90cc8481a62950c4814bc412ed0a86240a5601978654321046e14533c2a11882929125da1508c413b4834f0ac846208ba249876541230331113c34aa190821a521daa1508c410a18941248442620a20d087003e128) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1830a322b22b29aa091910984bc2b2118867b092a19d508c433e48930eca86241802427895643201cd454601a2120a24308460610b08d003e08a) b1bZ)
 (b1bU 0x5805d4dc5951909594c910c8429e195048c27a5054acf08462136224a6578421308511144b3aa11884f25122595d08c061324912cae8426135922c0321221430610940c80e103e0c9) (b1bN b1bZ
 (b1bU 0x2aa31893229191a8a0a19004c3b2a0190f0050700d0890511218322510940c80e003e02b) b1bZ))
 (b1bU 0x755041603574664365421323120976854321083f00cbb42a190841291259e150c482054852ed0a86205012419675842310831123c34aa1908386511e1a550c48187284ed12a86240d18c2a2121224422610a40d087003e109) (b1bN (b1bN b1bZ
 (b1bU 0x50145656354614225332109875641203d9210c533aa0901eca5070150892111140a50450610980e203e04b) b1bZ)
 (b1bU 0x8ca28c62c8a6a8246684a40130eca84621835048967543210c14a462291114180a90488608980e003e04a) b1bZ)))
 (b1bU 0xac028c4a2e46ca8e64866a820f50ca846207c502a876543210319245433aa1098168909ea59504c80f7304f52ca846027b1817a865432013d4a4354baa19081e0509ea5950c804f428388644450608a40980e403e108) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc0a0aee86ca26ca62a842864150cea8642195244a976543021c28c1602a49242243015108c0a80e003e04a) b1bZ)
 (b1bU 0x181b102312b19320922aa18853cab21908512a0a9a15d0c8423744512cae8462131924c0950a44430610940c80e103e069) (b1bN b1bZ
 (b1bU 0x59c5d415912150c890c4c8259e150c8077e8834ed0a68403bf2419678542310ddc324c3b2a1900ec2187015089090c182290450688a80c803e08b) b1bZ))
 (b1bU 0x5961415d91505dd11908c8c4c829d9610c841c7b034ad3086420e3580897564321071680c3cb2a11883872121e5950c841c1903134ca86240e118289a6543210700c0bcb2c218903884a1daa550c8419a188ed52a86240cf8c2c2112211304510984a80b003e149) (b1bN (b1bN b1bZ
 (b1bU 0x160155564763534262412309768542310d5e2153ac3209186a418b00d089090c188282450684a20d003e04b) b1bZ)
 (b1bU 0x300a828a30b39ab1a1121a908343caa1009da910669d950c086ec604d52b084261599226a85943102b7090d049050c140a50450640a40e403e08a) b1bZ))
 (b1bU 0x14d19914558919d88c550488d0c02619d4d084173b20ad50e86204b95809a657023415c68844b2b989201d72422595c84d00ec90930eac6428095c8189765324105c1184c33a9a1082de642619d50c8416e31192211301504508920e003e128) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x282398a322a3bb091a2991084c33aa19086994069e1950c8433831130eca8462177982a756843210be091602909122183045208a0a80e103e08a) b1bZ)
 (b1bU 0x345656456271245541223143009876534210a97443ad4b0a101d4fa026995cc850285c1130cae64280e9c9098657231407ca444c32b990a04bf20661d94d0842a251130eca8642149a84a8908980a42460608940e003e109) (b1bN b1bZ
 (b1bU 0xaa32aa328a1912199084c33a9a090704c0a259d4d048381245806824908850a142248460620a80e103e04c) b1bZ))
 (b1bU 0x858515818c8d5150cc95042619d50c08632c02ed52a86420f60c890511218308548940c816103e049) (b1bN (b1bN b1bZ
 (b1bU 0x610604554653523414232108975642301db680cc3b2a09816b0507014848910c1822814a0640940e203e04b) b1bZ)
 (b1bU 0x80c58991d15591584d08c4821e55908c42eb84950eca8640388a249785642031ae911601a1120a28310490610b08b003e06a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLLL : E19B.Tree :=
  b1bN b1bTRLLLL (b1bU 0x1e0d04d95dd189194c9d45184890c0261d9508c4076d2130eca486203b68865a97432011d740543ab108218e9842a1d584810c74c1112eac642801749089756231400ba444c32b990a007f20661d950c8407252130eca684203928898765324101c54244bb2921880e08c225d9508c407045112eca8642037a2498675243101cc984c33aa11880e64a2a2422602908c10e003e207) b1bTRLLLR

set_option maxRecDepth 100000 in
private def b1bTRLLRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x581d980c550d551490d0c884225d5908c06ce30912eac84027719818a67543012ae8a0d0291114210b08520910980e203e06a) b1bZ)
 (b1bU 0x204caa0ec8902ecec88a64626414ed0a8460326d82a768542301932c0d2b44a190849760225d950c8424aa0512eca8640324d01879564231092a4143cab21180c93205e69590c84248304f34ac864032398179658432108f0943d32ca1908332489da61508c423c188ed52a84620cc8c2c2112212304510984a80b003e1a9) (b1bN b1bZ
 (b1bU 0x10d5484d5890548904cd00291490890c0544244460610a80e003e00b) b1bZ))
 (b1bU 0x813b93230a80a99b11a128a184c3ab21900a72a2261d59084c10150512aec846029c9448957641230404a133cac219081902a1a255d08c4113148d12ae862405d8a2865974321044c343b2cc211881901921965d04c80bb0c5812844c1860c852819003e148) (b1bN (b1bN b1bZ
 (b1bU 0xc4c206a4a886682aa8246112eca8624195c418976543012c3060e02a0922218308520990d115003e04a) b1bZ)
 (b1bU 0x882b3ab23a9b19aa112189043cb2a19085792125e159080c6b95052ed0a862415b2428765943210ab452601a2112211304460620b08d003e08a) b1bZ))
 (b1bU 0xac30a20c6e08cb0e84c644688264130eca864209d54297856432014e6a0d34ac2190827150225d950c84137a0512eca864029b50198765432104ce214c3b2a1900a631069e1590c8052f2c94f0ac8640298162a7865431204b0b054bb2a1908246512a5d950c8412228552eca864028f9418965742310464924532ba189019c48a9a5d508c41151892d4ea862405b8c29758643210408344b2c3a19081481925961d0c480a30c581244430610a852819003e288) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x300a020b0abab2a29911a19083d432a1900e794065a15d08c432f849350ac846039e301a687543210cbd2460291114142230320510940e103e08a) b1bZ)
 (b1bU 0x393ab230298a29b2128919a09044bb2a1900d1712261d950c8423a3430af4c26841499a07985642013a48c0c4bab21009cee485e25950c805f31910f2ca84602ed8c4879654210393c60bc4ab21900cbc2a21e55908c05c91490f2ac84206f80a1c0341241430610a413115003e169) (b1bN b1bZ
 (b1bU 0x1909484d4d904c8d510480314490882c0541250308508980e003e00b) b1bZ))
 (b1bU 0xe0a28c40464aa2c4ac8682612ed0a8624100a42896754230179c922cb43a1890314489e259508c05ae148f12ca86240c90a2c4344244444610a40e087003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x53164525436615344232108975641230d81814c32ba09186be88b00d0890910a182884a0640920e103e04b) b1bZ)
 (b1bU 0x22601503141564514533642208a96534021bcc944d432a118855a4921ea550c086fd1850f4ca846036e0a497a6542031b2c51621a2122222302520920c087003e0aa) b1bZ)))
 (b1bU 0x102282b3898a133ba31ab8a2991904bb42a189019490a61d950c804c938530eca86420641c1976584321031ce04bb42a190818c6925da150c804c53454cf0a86042621a06a8754321030cc234c3aa1908184609a61d50c804c1302d4f0a86240601426a785432012fca0ad3c32190817849169e190c8409c244cf34a864205f0c2679a5432012f460bc532a1188148291a29d50c4809d14588688488888c214807003e248) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x15804815915cd8d0c491148c42615d90c8432184912cea842618d142a967543120bb491601a1120a283044908c0c80e103e06a) b1bZ)
 (b1bU 0x1190dc5954dd84891448c950c02259d5004ca82a1112cea82065415049876542310945444c3b2a19084a2a1261d9508c428131130eca8642140984c4524220b014a0508980e003e0c9) (b1bN b1bZ
 (b1bU 0x616043645523513242435109876541230dd91144bab218906da48b00d0491110a18308508940c80e103e04b) b1bZ))
 (b1bU 0x8318328a903a29b12122a19890434baa180936f20659e150c8059c88350eca86402dc301a7856423106f54253cb2a1900b78a069a55d08c41a71494d2ae86240d00a1c0541218250450640b10c803e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x6204aa88a86c624a842612cf0a84261962426987541203cb0c0e04a1120a20c30620aa0b20d003e04a) b1bZ)
 (b1bU 0xa0c40ce6c84a8ea268864a42150eac8460374e01a985643201ba180d029090c144250448640a40e103e04a) b1bZ))
 (b1bU 0x2064082b0a68506aed0cec8a462412ed0a86240a6c42976854310253620cc3ab218901b308a61d590c408d98434cf0a86240a6a42a67854310253520d3c2b218901b288a9e1590c408d944314cea86240609428a67543102304a0cb53aa189018230a5a9d50c408c118381288488610a40d207003e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x32828a832231b1a89921921085432ba1810e3a88a6195d0c04b49442f30ac840279d9817a68534102cd4a450292110614304510940980e403e08a) b1bZ)
 (b1bU 0xacac02a0a8e46c8c4646288624130eca86421449a2857a614302a88d03cc32a1890540609ea1950c0869230314eac842613f1227896542310774623cc32a18904ae309e255908c41cd148f30ac86240f88a2c0541244430610a413095003e129) (b1bN b1bZ
 (b1bU 0xcea6c242a2a864a886401c0644444860a1128228320520910e003e00c) b1bZ))
 (b1bU 0x26071054735645624514323210987564310283e10d433aa1908452c12619d50c40a286034ed0a864031324189765432107d4c24bc32a188139c6066195d0c841b224930cae86024ca121c05422484445108c0a80e203e109) (b1bN (b1bN b1bZ
 (b1bU 0x180915914d89490d850c483015088890c188281450610b10d003e00b) b1bZ)
 (b1bU 0x190121a022a2a0a9289990610a45222223045828a0a80b003e00a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLLRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x839ab3a22a331291a0b19084c3b2a1900e4d4069da1508c072748350eac8462162981a856742310ae890e02911112183045208a0a80e203e08a) b1bZ)
 (b1bU 0x605401553745673654231423120a5786423109c30152bc321180cdf8065d96108c420c8454cf0a8642137242a6785432019b520bc2cb21188384509daa1508c423f1892cf4a86420da0c2a0924224310510890d087003e109) (b1bN b1bZ
 (b1bU 0x90cd4915504d88d4503015049030c1882a4490620b10d003e00b) b1bZ))
 (b1bU 0xe6242a48826c4c8a4c68aca806421882c0450680a40980e103e008) (b1bN (b1bN b1bZ
 (b1bU 0x2565016744363513254432109867542310d39224c3b2a118864889225d950c4832930512eca84621a69248956742130c8491602a0321224430610a40a80e103e0aa) b1bZ)
 (b1bU 0x302a00aab1b2a3189911a2108543ab21180da5805a5e150c482d188534eca84603683016a85743120b3c915049110c141250448640a40e103e08a) b1bZ))
 (b1bU 0xa08c0ca28cae4c86ea46e624486210f2ac84620adc8197856423104d2124bc2b211809f70865e1590c840f3682ed2b084620ac340a97654321055d80d43b2a19082a2922a1d950c8055048312eca82640921448976541230384a0cd32ba118827e4926995d0480d3b24380a844505088c0c80e203e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3056446164737515423223108976543201be610cc3b2a1180e8ec065e19508c42fd482f30ac846219b9247a85643201b3490e08a0524222284460620a80e203e0aa) b1bZ)
 (b1bU 0xa02cc64ca82eac268a86424860114aec284614de01a967540213a0684543b2a190845b40625d950c8429129112eca806434694190511218322510940c80e003e0a9) (b1bN b1bZ
 (b1bU 0x2068ca8aa486284a642180644442860c2142250320510910e103e00c) b1bZ))
 (b1bU 0x91c594d1c189d5951504c8c4825da150c4821dc032cf0a864210b244976854301284120cb3ac2189042e889e1a550c841e5288ed30a86420d50c4a2122221424610a40d087003e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x61606145145435422153230697a543210d94a134bac219086ce4a304501921089882a14886106407003e04b) b1bZ)
 (b1bU 0x1080918551914c495504cc26a1950c4830d304f52ca86241859819a68542130c38a1602a1129228304520984980c803e06a) b1bZ)))
 (b1bU 0xc8c80a60a4a48c86c26442680d50ae864206492898a7542301324622b4d3a190815e1a1e962508c40af0c950a44430608a852819003e088) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x42ac0488aa6c6288a426130cea86241965019678543012c2c60e0490512218308520988d215003e04a) b1bZ)
 (b1bU 0x2813032a18b323b8918992219284c3ab211884c889261d950c841e044512eca84621399449867543210838a144bab219084844a261d950c841ad24912eac86420d2922e0321224430510940c80e003e0e9) (b1bN b1bZ
 (b1bU 0x3057764356414522433120a795634210dfd40cbc2b1a1086de28b015109090a182248460620b08d003e04b) b1bZ))
 (b1bU 0x20aca0ca2ace8e66c846886244130cea84620ebca8896a54012374a5044bb2a180939922225d950c049a285112eca84026dc4218a76541032770c14d33aa00993bc50a29d590c0858415112eac84062e00a2c0541228308520990980c103e129) (b1bN (b1bN b1bZ
 (b1bU 0x3281b00ab2228a192a110984bd32a11886b030b02510891089842814a0610b08b003e02b) b1bZ)
 (b1bU 0x6607154157735652434231208796543210bca424bc2b21810de0a0a5da150c482d54852ecb0864215a8a47865942031b7451601a0514214304460640b08c803e0aa) b1bZ))
 (b1bU 0x2031339812b28baa1b09aa10983cc32a09902f1209e619504c09779032ed0a84206bb44197685432013dd20bcc32a1180a5a611e619504c08f230381284430620aa0b10d003e0c8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x281028b2a21bb1099221a908543ab21900e98892a19d50c40b4728312ace864039d1289a56742013bc490e01a0912218302510940c80e203e08a) b1bZ)
 (b1bU 0x206551563264363415412309876540321aa620cc3b2a1908510c2261d950840e35602ed30a842071b0c1c0541244430520990d115003e089) (b1bN b1bZ
 (b1bU 0x31830a9b3ab92121a190844bb29a108707406a5d590c8438360380a44444860a4124224308540940e103e04c) b1bZ))
 (b1bU 0x48c84a026c86ac2a664a82112eca826411d50198675413208e6224c33aa099046d1069e19504c81ff1892f0ca82460ec8c2c0522218304542940c816803e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x6056614455412534323120a785642310dc540cb42b9a1086de2a3015089090c188248448608b08d003e04b) b1bZ)
 (b1bU 0x840a428aeca6a6c4c2886134eca864218c1818a67543120c60a0e10a0922231302548920980d003e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLLR : E19B.Tree :=
  b1bN b1bTRLLRL (b1bU 0x28c0a4ae0ac6248e6ed0864a28610aed2860424242285769421031fe10d2b3ca1900908892959e50804c7f44330eca86420418e898765432101f870c53b2882190ec3829a1d50c4806b1914d0ea84026320c17596843102100543acb421810860289d65a10c4082f1434ad308602420068a5698432010c03252b4c2180905e187045848a0d094813003e1e7) b1bTRLLRR

set_option maxRecDepth 100000 in
private def b1bTRLL : E19B.Tree :=
  b1bN b1bTRLLL (b1bU 0x281b38313ab29902131aa2a18a189043cab2109803b20a1e5590840c1d902ceb30842600ec42675984210307620d4bab2109803ac0aa5d590840c1d6034af30842600ea42a57984210307520b4abd2109803a489a55e90840c1d2430b2f4842600e8a28597a4210307450e28a20a40e207003e186) b1bTRLLR

set_option maxRecDepth 100000 in
private def b1bTRLRLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x591c10d94d9515508c48c8426159d084c31d444f50ca840637a9828957643201b48a250192110a14308508940980e103e06a) b1bZ)
 (b1bU 0x506306256417256354142433210985764321091a814c2bb1a100c8b4065da14d08424188552eca8624123302a87564320191580d3c32a1908482a0a1d9690c8423f2490ecb4862411f122c0922218250450640a40e103e109) (b1bN b1bZ
 (b1bU 0x194814d510d90d4858d0843015089090c1822884a0640a10e103e00b) b1bZ))
 (b1bU 0x20c42ae4a0ae8c686c684a862112cae84620bd30289567413025f980cc32ba1188300b2261d590c8417d584b2cf420486b6ac097856432014bd44543b2a10981e6a0aa19d50c8412d49150cea8426079242a8675421033d920c34baa190818c3221e5950c480b4185812844a18a08c0c816403e188) (b1bN (b1bN b1bZ
 (b1bU 0x5453656312625412324413009876543210d214162892110580a50308508980e003e02a) b1bZ)
 (b1bU 0x181041850c55d50cd489504c81e29950c842b8908f2cb08460357424a768542130ad521601a1114182230320584640a203e06a) b1bZ))
 (b1bU 0x159019499194d20c5d5c848cd048261d950c48137a0530cea862409ac4298675432014ca20cc3b2a190825c989aa5d5004c9294c14cf0a8624093a42a67854320148520d432ba190823a88a9a5d50c8410b1892d4ea86240850c2a75864321041034533ac2190815819299d610c480ab0c581244430610a40d095003e1a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xca0c66c0a88a428682644150eca684039a1849658734210cd032604a45242243085828c0a80a803e04a) b1bZ)
 (b1bU 0x647507160423254536123342510a875643210a4b00cc3ab21810c3d086a1d9508c427b48950eca86403102418a765432107d4a24d432a1900b9c50629d590c84258249350ac86402e5121a11212283025108c0c80e203e109) (b1bN b1bZ
 (b1bU 0x1b3aa8b221a8a1211989004d3b2a0118f0142312490882c0544250308508980e003e02b) b1bZ))
 (b1bU 0x68a8ae2c4ecc62c8a2a446860130cea86204ff50489765432107c8c244bb2a18903d660a259d50c841fb28912cea86240fb142c4524224301510940980e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x28322b0aa3189922a110984b52ba11886bc28b025088850c188281450610b08d003e02b) b1bZ)
 (b1bU 0x10655765664175434242312308a75634120bf320bd4ac219085f7902a1d590c482fac02cf12a862417b4426879534201bce20d43ca9a1085ec9129e2550c086f3482ceb508642169864a589743120b4c315049210a184282460684a80c803e12a) b1bZ)))
 (b1bU 0x1d5194d80548dd04950c9855026a1d508c049b1c330eca864204d0e076a954213020c613b54aa10818fc3061a96508c40831490d4b2840263f0a1685a94321020c34342d4a01098fc18744544860c892819003e107) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1546603255734653421234109875642130c71114533aa1188628511ea195084c30028514eac86403681248a75643021b149150190512218308508940c80e103e0aa) b1bZ)
 (b1bU 0x382902b1b289322b1a0a1a1190844bb2a1810cb920661d94d04824585130eca86240d9c219a675431209fd80d4bab219084d0886699d50c4827b28534cea860433c941c0541228290490620980e403e0e9) (b1bN b1bZ
 (b1bU 0x50513244576165344322109875642310d80c14c32ba19086b448b01501911112183045208a0a80e103e04b) b1bZ))
 (b1bU 0x30091082a39b3bb2a2aa198a1104c3b2a190835f50a5e1590c805aea834b0d286420d6d4089576432106b28144abb21900b574065da1508c41aa8852ed0a84602d4c41786a5423106a0a13c352a1180b4e505e196508c41822454d12a84620c18c2c0924214310542920c207003e169) (b1bN (b1bN b1bZ
 (b1bU 0xa9b1a12b2308ab0120a9a190640b01085912812823085407003e00a) b1bZ)
 (b1bU 0x8832ba31b9b9b1922a128904bc2b211885cb2129e159084c2e250550cea862416ca427965843021b7051601a0512218310448620b08d003e08a) b1bZ))
 (b1bU 0xec8a4c4c802a8a290c6a428660cf2b08642088c2876958423012d210d4bac21900a228a2a596108c40b444534cb084602889249a758432102d0913b52c211882222919e9610c804b4143812884c2682a40c407003e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1a9aa33b1b8a8a30aa1211900543b2a1188664512a19d50c842da28530eac86421991289865742310b6891701911142122844908c0c80e003e08a) b1bZ)
 (b1bU 0x8185d5194c5dc99cc8d5050c802295d850c0aa1c0514aec2864150e01a8765432018ba81543b2a190845d406619d50c8428f28530cea864034794190912218324510940c80e003e0c9) (b1bN b1bZ
 (b1bU 0x515995954508cd088c422559d0c843812518068149089109144242460610a80e103e02c) b1bZ))
 (b1bU 0x2605201526743676753415413209a6754312089980d4b2ba118841889269a15084c22528534d0a862411214176a854231072c623b542a18903fa30aa561908c418d0c952b0c84260cc062c0541250c50520920c413003e109) (b1bN (b1bN b1bZ
 (b1bU 0x281a0b32b29891a2a119084c3ab209906d9407044828890c1812844a0640940e103e02b) b1bZ)
 (b1bU 0x882932b3a29b3b2a12198904bc2b21180e2520661d5908c431150330cea8640360a417965842310af850e02a2112212304460620b10d003e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLRLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x40ca4c68ac8e8aa6c284624150cea8604388942a587643021ba061601a1124222310510888d087003e04a) b1bZ)
 (b1bU 0x282a32281b322a18921990904b3c2a19084cc912259d4d0842442510f2ca84621268a4c4541248448620a20e087003e069) (b1bN b1bZ
 (b1bU 0x20134665465513443252109867542130d7e11543b2a11886b048b00d0491114142242460640a40e103e04b) b1bZ))
 (b1bU 0xa1b1b939282309a8b32a2810a1904c33a921882d82c2619d508c416c15130cea86420b60a489765243105b03844bb2a11882d81a225d950c8416c0c9a02a0421644904c08c203e0c8) (b1bN (b1bN b1bZ
 (b1bU 0x1919c11950d594d4c904c8842615d90c8431f84950ace84261a6a228967542130d1ca1601a1120a28304520920980e103e06a) b1bZ)
 (b1bU 0xc1c491954d589944910c8c426959d0804ec960350ace8642163a247a68542103b10a0e02a1114210a90490610980e203e06a) b1bZ))
 (b1bU 0x2030b01902b39baa9a2132918a1084c3b2a1018aab406619d5084c15388530cea82064a8441a876543120499245433aa18109c6906a1d590c4814d45150cae86042a5221897564301250cc0d432ba18902404a2a195d004c8dd24381244430604a40a80e403e148) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1b3022b80aba22b0aa119109843cb2a190867b092a19d508c0742488f12ac864219b0a88796542031b4051602a2120624308460610b08d003e08a) b1bZ)
 (b1bU 0x160095980c5d915194c4c910c842619d50c48298a032f0ca842613f28298675421308651144b3aa118844a5122595d08c420924912eac8624137122c0922221430610940c80e103e0c9) (b1bN b1bZ
 (b1bU 0x48a24282a26a8a4686401c0641450850a1124230320510910e003e00c) b1bZ))
 (b1bU 0x601301567326415745254432130987654321085300d3b42a1900c269061d6990c481e32852cf4a86240d40c2a1124222310510888d087003e089) (b1bN (b1bN b1bZ
 (b1bU 0xc24082cc2acaa486628a640f2d0a84261b19427985634210d9c942d3c3211886a448b045019050c1822a14a06406406403e06b) b1bZ)
 (b1bU 0x1558055c50589890508c8d0d4269d9508c430a30934eca84603849819867543201c18a0e21a1124222302510940980e003e06a) b1bZ)))
 (b1bU 0x174061247756458637255233412098765420313fe80cc33aa10981fb10a619d5040c8fb88330eca862407b26898765431203c930bd432a01189da98299e150c480e84914ed0a8602471a41a685743120365145432ba18109a28869a5d5084c0bf1854d2ea820645a8c1a8576431202a0344ab3c2109814a18a99d61040c89e0c381244430604a40d215003e1e8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x5156063545332144521309867543102cae80e0490512218308520984d215003e02a) b1bZ)
 (b1bU 0xe04c2a8ca8e66ae8ca2466842130eca864034650198675432108cd50b53caa0109d02a825e1950c40a805034d0ae8642137a2496587432019b110cb3c2a188149e3061e558d0842451510f2ac86204da8a1c0521224430610940c816203e129) (b1bN b1bZ
 (b1bU 0x1ab282a21920a8a1991054bb2a1180ef6193025109850a190a884a0610a40b003e02b) b1bZ))
 (b1bU 0x2cae402aeca48c8486a8662134cea86420ecb0868a7541320760c2344baa08193ae605e1a950c841d6290d0f2a84620ea941c4340a44450520910980e203e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x640562521564125334143208769542310d6620cb3d2a10986b090701508921091882883425106107003e04b) b1bZ)
 (b1bU 0x302980aa2b331ab0a11219908543ab21180de1806a5d590c842ef60552eac86403773016a75841230ad0915089050c144250448640a20e103e08a) b1bZ))
 (b1bU 0xc02a084ce8e2a8286e6ac6482a64130eca80264b8c8298765401235ae40c4b3aa08192e310a259d50408d6b88350eca8624096288a8756401323bd414533aa0990258512295d9040c8ef28581284430642940c80e003e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc8aec28ac68a6e2684a4642130ace86241a63029756842130d291144bab211885f261225d590c4833d30512aec864219c9489867543210bc8a2604a0324221428510940980e103e0ca) b1bZ)
 (b1bU 0x144d9059d854d0995148114cc841da6150c482a7608ed30a8642152302c8160210a81450504980e203e049) (b1bN b1bZ
 (b1bU 0x8842a824ca6a642681822824828830c1882844c4684a40d003e00c) b1bZ))
 (b1bU 0x60217465062134645335214098765430128db00c4b3aa188146d405daa550c841ed190ed52a80642eb8c190910a18308520990d115003e089) (b1bN (b1bN b1bZ
 (b1bU 0x5056561465414232433120a785642310dad114bd329a100edc323025108850a1842814a0610b08b003e04b) b1bZ)
 (b1bU 0x18149898555190c55090cc4821e55908c431284950eac86421732248697543120c5061602a21206243084a0610b08b003e06a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLRL : E19B.Tree :=
  b1bN b1bTRLRLL (b1bU 0x300ac22bc3083aa1b2a1411b91a09904c3b2a190811330a61d950c8408898352cb086420464c0978654213022e414bc32a1881115205e5a15048c08b884f2d0a82604454419786543210121444bc32a1890072a09e5a1508c4048288f2d0a826401c94298675432011f07444bb2a11808f839261d950c8407b1c530eca864203a0e0678954321014c643b4c2a11880a6311da615084c052184ed30a84206258c167958432100a854344aba1188078291a255d084c0291450cb2e864201e06876598423100a832432cba091805218b02508860c852819003e327) b1bTRLRLR

set_option maxRecDepth 100000 in
private def b1bTRLRRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc802acca886cea664a286424130ace8462191601a765843210c791153b2c219086388859e165084c2d1144ceb12864217b0686857942130ad03150291114212308520910e093003e0ca) b1bZ)
 (b1bU 0x82b0328aab3a1bb219922118904533aa18903b128661a9500c865d9412f0ca862052e4819876543120902144c3ab218813370869e19508c4256509512ca8640329a81a7685432109392253b4aa1900bb49069e1590c8424714950eca86402e00a1c0541228308460640b10c803e169) (b1bN b1bZ
 (b1bU 0x85909551504cc9144c300d029110c1842a24a0640b08c403e00b) b1bZ))
 (b1bU 0x2a332a3129b8a8a1bb8aa091992004c3b2a190827112261d950c4810088550eac846209c224a875641320401114d3b2a19081b652229d9508c411e28950eca84260691429a7564321047894453ab211881b649261d59048c0d2245c0642430510940c80e003e148) (b1bN (b1bN b1bZ
 (b1bU 0x130ab29a3a2b9b298922190844b3aa1809656a89e5a150c807505412f0ca86241a7a829875642310c89124c3ab2109869688a5a1d5084c3401852f0ca864219c8a89786543120ba851601a0521224430610940c816103e10a) b1bZ)
 (b1bU 0x18054144d05c91948d10c99441a61d50804ec0883530ac86043623026a95842130af8915049050c144250442640a40e403e06a) b1bZ))
 (b1bU 0x7456052756416335442612334210987654203151680cc33aa0118a85106a1d950c8412149150cea864026fa41a875643210501145432ba1900a7a88625d5908c414430914eca84206a1981a865743120490945432ba09901ca492a195d004c8e124381244430604a40a80e203e168) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x4100b81312a8a91a18a21854b3aa1908666521e9a550c806d72830d2ae84621998a486a5942301b5c50e10a45222223045848a0c807003e08a) b1bZ)
 (b1bU 0x326578607353624761454232106a89543210a5f104c33aa190852d806619d50c8421684950eca862410b222a0524224304510940980e103e089) (b1bN b1bZ
 (b1bU 0xac02a6ce8a626a4886442112aec68421bf9489857642310db4a14c2b3a11886e248b01501911112183044a08a0c80e103e06b) b1bZ))
 (b1bU 0x181500555d9d150d9908c508c48261d950c84207c032ecb08426103422a6785423108152253b42a1908408905e1a95084c1c22852cf4a84620cc0c4a09242243105048a0d087003e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x3132829212b22a0991a318843cb2a1180ec2293025089050c1912884a0640a206103e02b) b1bZ)
 (b1bU 0x181b0aaa32b321a90a21189043cb2a11885e50929e195084c3025052cf0a842618024278a6542130bd051601a0522228308460640b08c403e08a) b1bZ)))
 (b1bU 0xac4aec2806ac68e8ae84826462412d0ea8642071e0198657431203621443d32a10981c4a0a1e9950840ce15030ed4a84620702447a86542130308c13c4b2a189014c2a1629d9084c0ab145442424426108c0b08d003e108) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6020c8a28a4246aa2484686c150eca846218b984a976541320c24c1602a51242223015108c0a80e003e04a) b1bZ)
 (b1bU 0x98055d51c50514dcd8c55890c8261d9508c068550930eca84207412819867542301a1d224c33aa1081d0c90629d950c841d428912eca8624131142c05486444506108c0c80e003e0c9) (b1bN b1bZ
 (b1bU 0xa02a12a1b109aa921883cc32a1009ee83070150191111218308548940c816203e02b) b1bZ))
 (b1bU 0x2b1a813a9ba2b38a30922189184c2b3a190837540a1d5a508c41bf8450ead284602dec21a65874231068d21532bca118836c88a995e508c05b24434aed286420cc0a2c09242243105107049207003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0xb390318a992aa192a2190843cd2a10986abc05966a108c4354e0130aec82461a9e018975643210d4e80cd3b2a10986a4c0644442860a1128228320510910e103e0ab) b1bZ)
 (b1bU 0x9418c9851d8d5c550d08c4821e5950c842ea90330eca84621732819865742310ad051602a0912218310448620b08d003e06a) b1bZ))
 (b1bU 0x6c4f08e8c6a26a42c2ac828a4640130eca8642063c24987654312031e115433aa190818e892a19d50c480c744530eca864206d984987654312036cc15433aa19081b6512a19d50c480db285c0648448510940980e003e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x4058d5519504dd48d108c48255a1d084c34b88550cae860439e1229586743120cd854601a1124212310504920e087003e06a) b1bZ)
 (b1bU 0x5159c8cd9c1059955c08c550c8261d94c9042a416130eca46821520a8c8160210b225025046106403e049) (b1bN b1bZ
 (b1bU 0x602cc6a82a4868a4642180a80c848a10a182288460640a10e103e00c) b1bZ))
 (b1bU 0x6365365435412532612421430098765431208c3024c33aa190845e912619d50c4822e48530eca86420e9984a45242243015108c0a80e003e089) (b1bN (b1bN b1bZ
 (b1bU 0x35606146554145224332109875642310daa114533aa09906c650b0250192112141250450610980e103e04b) b1bZ)
 (b1bU 0x33064256425461255413308a96543201c60c0e08a0529228304520984980c803e02a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLRRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x40653075165246416453232109857643120c91814c3b2a190857861225d59084c31230512aec84621641448957642130ba8a1604a0324224422510940980e103e0aa) b1bZ)
 (b1bU 0x202c8a6eacc8ae906a864462412ead0862053ac2197865432109c5424b43aa188141aa06559e10c8426f44950cea86205362219856742310924924c32ba188138248655a1cd0482400d12ad0e86204dc861c0544244444610940e10b003e129) (b1bN b1bZ
 (b1bU 0x2a0ca8a6c6a68a4264842152cea86241b29428965734201db89444b2ba09906b048a80c888a1091822824908c0c80e103e06b) b1bZ))
 (b1bU 0xc026aa02e8e82c8ac684a4626412eb0c86420c5581a569843210626c044bab219083114061e59508c41879090f2ca86420c348189a5643120614c144d2b21908308606259690c48183244eb52c86420c10c4c2110a14304510984a80b003e129) (b1bN (b1bN b1bZ
 (b1bU 0x308202329bab229a9a10919084c3b2a1900e43086a19d508c072144352eca864037f1818967542301bf8a0e02a1124222304510940980e203e08a) b1bZ)
 (b1bU 0x4107615516754435236423120a785642301b41424c3b2a109859aa0aa19d50c482d548512cae84621568a48965742130b6051601a0511218310450620b08d003e0aa) b1bZ))
 (b1bU 0x18151d589c10554d4d118848cd084261d950c48163a0530eca86204b1501986754312054a21543b2a19081d290aa1d590c8415e44512eca84620b09848a76543120558c15432ba11881ce492a195d0c480e224581244430610a40a80e103e128) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x46604105356453651233242109875643210ce614543b2a109868ac0a9da150c842ff4894cf0a862419f2427a86542130cec91601a0920a28288460640a40e103e0aa) b1bZ)
 (b1bU 0x675301530676754453142423210987654321098f11354c2a190853d88261d950c8429dc0530eca864034e6019876543210826115433aa118841288a29d9508c41dd30534cea86420ee942a1124222304510940980e103e109) (b1bN b1bZ
 (b1bU 0x48a242a28268aa4686401c0641448860a1128228320510910e003e00c) b1bZ))
 (b1bU 0x660170153574716652341542230a96574321082d1454bab2118842289269a15004ca1e2850d4ea86420e40c876985412307f06154ac3218093181a2a561900c49b00c952b0c82064cb062c0542250c50520904c213003e109) (b1bN (b1bN b1bZ
 (b1bU 0x167506146554245313423206789542103daa20b452b99200ece293025109050a191290490604a207003e04b) b1bZ)
 (b1bU 0xc0ae2a6aca8e8c862446824130eca86421862a2786a542301c1d504bc32a1890604a0a9e15908c06f04494f0ac8406371a2278a5642130ae051601a05222183084a0640b08c403e0ca) b1bZ)))
 (b1bU 0xc02a02ea8e8cd068f0a864866424130eca864208a622987654321044f10b454aa190823d8825da150c4811dc052d0ea864028e601978564321046e114bc2b21900a3508659e150c841194892ed0a8642067242a785642310461124c3b2a190822e88a61d950c8051644312cae86420811288a6574312029c913acb421908210291d65a10c480b014541248448620a20e087003e208) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x185d005619d5191494d0c84c8229d58d080734c8514eac6840399e417a95843210ccb20543b2a190866380aa1d950c80730c02d0f2a6842197c426879534201cba20d3c4aa190865e90a9e2550c8072e4832eb0c84621968649876543210b4c315049210a184284460684a80c803e16a) b1bZ)
 (b1bU 0xcae60a206ca8eecc6824886442114eca86420ece216a89543120a3f104c3b2a190851d806619d50c4820284350cea8642136a24a86754321082110cd432a1900bb6606699d50c8425628934d0a86402ee141a1121228302520920980e203e129) (b1bN b1bZ
 (b1bU 0x1017516464554232433120a785642301df9124353a9a100ef8323015108890a1842814a0610b10b003e04b) b1bZ))
 (b1bU 0x30990b3a103aa2321a12a98990533c2a1900bd160a99e150c805e7b034cb3086420f358089756432107968144bab21900bc94061e59508c41e59050f2ca84602f24817a9654321078cc13d4b2a1900bc4605e996508c418b244ed52a86420c58c2c2111214304510984a80b003e169) (b1bN (b1bN b1bZ
 (b1bU 0x502606165454145234332109876543120d698144b3aa10986b250b02501921122112884a0610980e103e04b) b1bZ)
 (b1bU 0x60ca4c2aa684e828a486462150ace8642173a247a68542130b34a1602a0314214290490610980e103e04a) b1bZ))
 (b1bU 0x6032736051253465341452431078965423105e2413c4b2a1900aeb2061da550c8417b8850ed2a84602bb44197685431023e120c53ab2118825e611e619504c08f330381284430644a40a80e803e0e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x19951418d98d490950c4c904261d950c8434fc0350eca862418f2227a86543210ce09450290912218304510940c80e103e06a) b1bZ)
 (b1bU 0x6c4a68c48a2ca6428286a0114aec2864152e01a9121218322510940c80e003e029) (b1bN b1bZ
 (b1bU 0x84058951518d0d488c4269d58d08438324940a48444850c0542248460620a80e103e02c) b1bZ))
 (b1bU 0x75750614053236765424133142089675431208ee80cc33aa1890472592619d50c842332c54d0ea86025181607968543210894a23cb42a1890442509e5a150c40a1e28312eac846210b9248975642130818913b44aa10983be30a1da5508c41ba0c90eb2c86240c8062c0521224430610a852819003e189) (b1bN (b1bN b1bZ
 (b1bU 0x626101552452315334406a98734210da432532c3a18906d218b015109830a190a884a0610a40b003e04b) b1bZ)
 (b1bU 0x11300a81a08abab09aa231910453b2a1900d6649229d950c086be2452f4ca864035f0a497a6543021acc51621a2122221308520910c087003e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRLRR : E19B.Tree :=
  b1bN b1bTRLRRL (b1bU 0x423ab1183a8813a20b312992a0984b2bc2101891108a595e10804c888434ad0e8406244242a56874201322120d43ab219080da622a1d59084c06630550eac842063318187659432101189443b2ca109806e48a1d9650840c372434cf2a86420230c8a6795421300dc61533caa108186e30704544920c415207003e1a7) b1bTRLRRR

set_option maxRecDepth 100000 in
private def b1bTRLR : E19B.Tree :=
  b1bN b1bTRLRL (b1bU 0xac068e0ce2864ecaa68aec8a244682130eca864202ce02987654320116300c3cab218900af20a5e15908c40428492f0ac8462019422a9756423100bda13b52c211880acd02a5d9504c805560552eca826042a301a96754321014d24543b2a18900a490a6a19508c403e289350ca84620161429a85742310144924d3ac209900a048a844505088c0c80e103e1e7) b1bTRLRR

set_option maxRecDepth 100000 in
private def b1bTRL : E19B.Tree :=
  b1bN b1bTRLL (b1bU 0x3012b98c2293a3298bab18b3c31209900542bb21881047922a15d904c0823c8950aec8206411e42758a60432108b20453ab0821902182229d58500c810c0914eac28604086028a7564310208ec4453ab2098104761229d59040c823b04af50c0864211580a85761043204284542bb0a019021412a15d850c0810a0512eca8642010c8889765423100864244bb2a109804320a25d950840c1f90330cea8642010c489867542310086224c33aa109804310a619d50840c1f88350aec864200ba48a85764231005d22542bb2109802e90a29d590c8401731114eac846200b9848a7564213005cc1430642a40a80e003e386) b1bTRLR

set_option maxRecDepth 100000 in
private def b1bTRRLLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x328b3020bab19b2992192108542b3a1018e38889e6159080c6f4304f30ac840275c1818957643102b84a0d0892110a10b04510940980e403e08a) b1bZ)
 (b1bU 0x595558c5c1d191d4c8d10c488299e14d080644b054cf0a6840321d81a65984321090ac044bab1a09048340a25d58d040a40a030f2ca8624120c82879654310290240d4c32a190847e612a61950c8423e305530ca864031e9817a658432108f0923d32c2189038848a1a5d50c8423c1890d2ea86420e20c2c0914214310510984a40b003e1c9) (b1bN b1bZ
 (b1bU 0x82ab32a231a1a9091a10854bb2a18906da88b00d089090c1822884a0640a10e103e02b) b1bZ))
 (b1bU 0x1d091958d459054c908d44d0026959c4810d6dc0934ace24806b6e02a8756432015f142543ab21810af8a0a61d590c4097f50350644430650940c80e003e0a8) (b1bN (b1bN b1bZ
 (b1bU 0x80591585c4d0d58c514950c82a1d9504c835048550eca82461849428976542103cfca0e01a51212283045108c0c80e003e06a) b1bZ)
 (b1bU 0x55d9418d994c51d0c884d508261d950c842b2a434f30a8642158d207985643210ac280bb42ca118855f08a1a55d08c06ae84334eb086421569215876a42310ab031604911141812c1460640a40a403e0ea) (b1bN b1bZ
 (b1bU 0x566456425314323210c0340a42448860c1148242450620a80e103e00d) b1bZ)))
 (b1bU 0xc0e8a0e268c0ce84a486a2644862130eca864209ae0298765432014d300c4b3aa189026740a259d50c804f1544f4d2a8026495aa096a7543210495414b53aa1900a40a0655a1d08c41184494caf0862408ba2276a854312043461434baa19082082a1e29590c480a614521224430610940c816103e188) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3329aa38ab238a9891a2119004c32ba19086648926195d0c842fb44514eca86421991448a76543120beca170190914214290490620980e003e08a) b1bZ)
 (b1bU 0x756035054615262374143224310a7865410239dd40d2b3c21018cd288a995e10408e1244312cea846210f14489675421309d8a144b2ba11884044922595d084c21024512cae8420734121c0920a20c30610940c80e803e109) (b1bN b1bZ
 (b1bU 0xcac86c02aa682864a4624814cf0a68403bea288769532401df0324b3c2a1900eca18700d049110c188284484688a40d003e06b) b1bZ))
 (b1bU 0x40ca6804cc2aee8e868a622464152eca86420fa281a975642310795124d3b2a19083d260669d5908c41ac2490ed4a84260fe8c2c2142242461604920a80b003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x29aa30aa3309891a2291900543ab209906b848b80c828890c144250448640a40e003e02b) b1bZ)
 (b1bU 0x60540546515466412332413207896543210be2413c4b2a1900deb206619d5084c2d18852f4ca846037ba81a765834210bd914604a110c181250320584640a403e0aa) b1bZ)))
 (b1bU 0x83121047263654776324552650432107896532140265983c4b2918a0132ca1e259484d009964952eca642084c320769851432025d883b4c2a099012ec21da6150c48097608ed30a864204a30267895143201d51833c4aa09900ea8a19e2550c48075448ed30a286403a93076985413201d4943b4c2a18900ea49340540842904c08e203e1c7) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1065635543762454233411209768543210ca2225433aa189064e88a9da1508c43141892ed0a84621670649768542031bc031601a1120a18304520920d095003e0aa) b1bZ)
 (b1bU 0x19804c055949049d58c904d14c82a59d50c8427a60352eac86421352249a685431209e4a0bb4c2a11884c23121d6590c8423e0d152b0c84620d4064c1141250c50520908c413003e0c9) (b1bN b1bZ
 (b1bU 0x54d591dd5194c50908c8429e19508c43755052d0ea84621b80c49786541320d64614b42ba09186cc28b00d02911142123044908c0c816103e08b) b1bZ))
 (b1bU 0x51941919d544ddd9094c50c8825da150c8419e8c3512ac86240cec60856974321067220c2b3ca19083370865d96908c41822492ead484260cd1227598643120664613b2c521908330191d96290c481970c4ecb1486024cb061c05442423814a08a0a40b003e149) (b1bN (b1bN b1bZ
 (b1bU 0x6c8a8a4c24c8ac244a62860130cae46281844888965712340d2240d44844c0548242450608980e003e04a) b1bZ)
 (b1bU 0x18880d94151d8d15450d04c8425e1590c086e35052ed0a862416f2427965843021b3051601a0514214308460640b08c403e06a) b1bZ))
 (b1bU 0x281b0322bb2b2b8a1c1aa092190904b3c2a09902bd1125da1504c813d8832ecb0826408ec24a76854312057924533c2a189027a90699d610c4811d45152cea8264087944a9675412302c8a1434baa189021e3221a5d5084c0b218580a84490620a10d087003e148) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1ab00a8b98a3a1b0a131a11284c3b2a099068660a61d9504c0b3f30350cea86241a1942a867543102cfca0e21a0922228308520910980e003e08a) b1bZ)
 (b1bU 0x2b02b13028a29b23118992219084c3b2a1810d33106a19d50c40a2748350cae86205472218976542130a7cc144bab21810d3460629d59084c22924514cae8604311921c0541244430610a40a80e403e0e9) (b1bN b1bZ
 (b1bU 0x32032a0ab09299920a1904abc31a1087031069d6190c8438148380a84484860c11482283425406406203e04c) b1bZ))
 (b1bU 0x5365062067535464214243231098765432106da124d3b2a1890446c06a595d08c421644934cea8624110942c0542228290490610980e103e089) (b1bN (b1bN b1bZ
 (b1bU 0x300aa333221a0a911a990854bb2a11886d8c0b00d0892110944250448610980e103e02b) b1bZ)
 (b1bU 0x300a0209289baa31a932a19083d432a1180e2140659d6108c06c0843350ac8640388301a678543201b0120e0290914144230320510940e203e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRLLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x202b11a2bb8ab20ab1a118905433aa1900e20512a19d50c40ab82834b0ec86403730c4a587643102b1060e01a1124221310510890d107003e08a) b1bZ)
 (b1bU 0x155d1518dd8dc59145850c88c802619d50c8426448950cea86240f0242897654321092cc24c3b2a190838c60a6195d0c8424225112ace86420ce922e03242244245108c0a80e003e0c9) (b1bN b1bZ
 (b1bU 0x28932a32a31b0a922199084c3ab219086be88b00d02921122122884a0610980e103e02b) b1bZ))
 (b1bU 0x2b1b03881b2a9a12332910a2190844bb2a009928b206619d5040c94588352eac86420b0288a97564310255540d432ba18902c48a2a195d0c0495744334aec84620b01449a57641302554a0c52b3a09902c44922959d00c495724381284430604940c80e203e148) (b1bN (b1bN b1bZ
 (b1bU 0x61055063242634542531324109875642301d3a124d3b2a1180e8e51261d950c40afe28334eac846038d1249875643102c0c90e01a05222283085088c0c80e203e0aa) b1bZ)
 (b1bU 0x840c802aa482ca462866c150cb286241619227689543210b0c62608a2128621341520890c407003e04a) b1bZ))
 (b1bU 0xc02aa0e24c62aec8a84ac6488642130eca86240a8601896754321054280cb53aa0990244a12995e108c40d44492ad0e824608ba22697a541230488a12cc33a099022e491a9d61084c0d424520a22430610940c80e103e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc6a6ec6a028ea8c2a848424610cf2a84621a044179a6543120d0d304c3b2a1900e849065e1950c843314512f0ca84621978649786542310b4431602a0922218310508684a40d003e0ca) b1bZ)
 (b1bU 0x15c0994c59d9591d484c910c842619d50c48299a0330cea846213822489675423109f0a244b3aa109844250a25d5908c421624912eac8426102922c0521224430610940c80e103e0c9) (b1bN b1bZ
 (b1bU 0xc2022a8c44a86c6a6482180648442850a0928224308520980e103e00c) b1bZ))
 (b1bU 0xe840ae06ac48ce6c8a2a664842130eac86420cec288976541230696115433aa099041c91229d5908c41c624914eac84260c4922e0321228282460640a40e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x1066745756352341423210a865741302d9910cc3b2a18816c6507014818910c1842844a0640920e203e04b) b1bZ)
 (b1bU 0x6ca2caca8c28a6284864460152eca8642184e049876543210c1d2252292112180a82460610a80e003e04a) b1bZ)))
 (b1bU 0x300a081bab203213a91a2a99121884c3b2a19081f780661d950c480f0544d4f0a8640275aa096a7541230399414b53aa01909baa0655a1d04c80cd4492ad0e824606a22276985431202f8643b4c2a18901522a16259d084c0ab14521221430610940c816103e148) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x2456062534664133521409687543012c606460290311218308520984d115003e02a) b1bZ)
 (b1bU 0x1595c919c14c54d890508cd084261d950c8068ba0330cea864211caa16a79540123a0d504bc32a18094fea065961d0c086694430d2ea846212b0c4967854310294c60cbc32a190848a2a21e55908c41b21492f0ca86204d88a1c0920a24430610940c816203e149) (b1bN b1bZ
 (b1bU 0x75654166512414352433200a875642310de4924c3b2a19086d048b80c888890c142250450640a40e003e04b) b1bZ))
 (b1bU 0x281b28322b0a3aba1aa091189903c4b2a189039f20a1e5950c481ce90312eac86240e1c227a86542310734c2454b2a190839860629d5908c41ba24950d2a84260e58c2c2142222302510984a80b003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x9090120aa92198a32983543aa09186aa18b02521911141812c1460640a40a403e02b) b1bZ)
 (b1bU 0x38130bb229ab32a8922191884c3b2a1900dcb206a55d90c806ed60350ace86421692218957642301bb0a0e02a1114212290490610980e203e08a) b1bZ))
 (b1bU 0x6437356754254263614512214300a8756312405c7044c3ab118a01dd2222595c4c9012990312cea64820b7a2889675342105a5124c33a921882cc4c2619d4c90415a25151211301520908c10e003e0e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc60aee6aa8d02682a8484624130ace84621a5421a865743210d2910d43ab211886622925e15908c42df14530aec8642198868a758643210b7c31602a1124222304510940e093003e0ca) b1bZ)
 (b1bU 0x2ea84c6c6a06c8a68c0462a824130eca64821538b0c8160210b285025046106403e029) (b1bN b1bZ
 (b1bU 0x19410d4d50d95085088c42259d50c8438225180a80c888890c182290490608a80e103e02c) b1bZ))
 (b1bU 0x2b112b01a2131a98a2289184c3b2a1180c6b40661d9504c82348892f4ca82640fb8c4c0522218304520984d115003e069) (b1bN (b1bN b1bZ
 (b1bU 0xc8e6c2acaae2a48664842130eca84261b6b029875641320dad1144b3aa10986c850b0250190514214290490610980e103e06b) b1bZ)
 (b1bU 0x4356452436142515221334009867543210c6d2152292112180a84460620a80e003e02a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRLL : E19B.Tree :=
  b1bN b1bTRRLLL (b1bU 0x90ac0e42e68e2c8ae6c464a82612af0c8406242442957864201321220d342ba1890106a8a9a15d0c40883542f0d2a86042412a0a5976431201f14152cbb218810f8a0695a1d0c840814894ad2e862403d242a5697431021e920d2bb421188100892959e50c480784454acf2862043c22185a67420310c05142d33a100986028704584860c40b40d003e1e7) b1bTRRLLR

set_option maxRecDepth 100000 in
private def b1bTRRLRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x833a31b28ab2a29219920904b3c2a109864310a9da150c842e228930aec86241669429678543201ae462601a1124212310504920d087003e08a) b1bZ)
 (b1bU 0x2ba9b302a00a2a3231a19089118343d2a0109caaa82a5d950c8425450352eac84621252249a7654321094cc0cd33aa11884a451261d950c8423e151152ca86240cc0a2c2142242461604920980d003e0e9) (b1bN b1bZ
 (b1bU 0x2b2b1ab0a1a2a189091a1004c3b2a18816e7107015049110c190a844a0640a40e003e02b) b1bZ))
 (b1bU 0xbaa0823132babc219931a9209183c34aa1009b0310625d950c4813661112eca840267fb0189765431205ecb444bb2a18902f058a25d950c481772c32f0ca80624b59607968543120544a43cb42a10982a6509e5a150408d50282d2eb0862406c92879658421304709144bab208119a2485da615084c131184ed30a820467c8c17659843120468343b2cc210981ae189d96610408ccf0c380a82488860a912819003e248) (b1bN (b1bN b1bZ
 (b1bU 0x464aec28c86286aa8426112eca86205964417986543120c3861602a0922218308520990d095003e04a) b1bZ)
 (b1bU 0x2c0a402a84a2a64c268860f2ad48642159124859a643120ac861610a05286243415088a0c807003e04a) b1bZ))
 (b1bU 0x10620674553662771445345323120976854320131b114bb42a190818d885a62950c84141c412ed0a86240a0602976854310250300cc3b2a18901af08a61d950c408d78434ed0a862409fa42a7685431024fd20cbc32a18901a688a5e1950c408d3442f2d0a862405f94279685431022fca0bb452a189017a309da2950c408bd18344244444610a40d207003e1e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x73045656145476314252331208795642310cf640cc3b2a1188676a069d9610c843314512ed0a64821978c49867542310b3c61602a21122123044a0620b08b003e0aa) b1bZ)
 (b1bU 0xc19055d8d119594d14490c8842619d50c8427585150cea824614a302968754132081d124ac3b209184d888a61d950c8425e310f2d0a842612a142c0341241450520920980e103e0c9) (b1bN b1bZ
 (b1bU 0x1d5981451158c54c910c88425a1d508c437d1892d0ea84261b58c29785634210df4544b42ba10986d428b01504903122183084a0890c816103e08b) b1bZ))
 (b1bU 0x189805441d48d19d95c50c8d148261d950c842013832ead086421001c07a965432107b8c0c534aa18903dc506259d50c481ff1c952eca86420ff8e298675432107f8705343aa11883fa31259e15084c1fd1852d0ea86420fe0c1a97654321060c524d432a1098316289e9a1508c418b0c912cea86240c1862c4340a48448608a212813003e1c9) (b1bN (b1bN b1bZ
 (b1bU 0x1808154cd158d1485188c43015048a10a184290488608980e103e00b) b1bZ)
 (b1bU 0x1b200b403b22b22aa0911989043cab211885790929e5950c482fe5052f0ca8642171224a785643021bb911601a21222213084a0610b08b003e08a) b1bZ)))
 (b1bU 0x12645617053624658473453231209876543210327114c3b2a1908191885aa6150c840dbc412cf0a864206d602987654320136700cc3ab219081b108a61d590c804d78432ed0a862406b242a87564321035512543ab218901a888aa1d590c804d3442f2ad0864205e12479568431202709143cab211881482921a55d0c8409d14544244444610a40e087003e1e8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xc0a0ac68ac6c4848a626842112cea8426182142a856742310b2891602a0912218308508940c80e103e04a) b1bZ)
 (b1bU 0x955919444d5184c9450cc89002259d5004ca86a1112cea820654350489675431209752444b3aa09904ba912619d504c828331130cea8624141984c4520628301520508980e003e0c9) (b1bN b1bZ
 (b1bU 0x2abb10b2192b1928a0a118044b3aa19086e650b0150190912218324510940c80e003e02b) b1bZ))
 (b1bU 0x4d980494d51dd59d14910c48c26159d0c805b9a030ead286402df421a6597423106a522532c3a1900b44906995e50c805b54434aed286042cb0a1c05242243105107089207003e0c9) (b1bN (b1bN b1bZ
 (b1bU 0x1192b21b20a9b312a08602a11292283045908c0c816103e00a) b1bZ)
 (b1bU 0x89418d851d4d15450d0c4881e615908c42eb902f30ac84621739818965742310abc51608a0514212304520984980c803e06a) b1bZ))
 (b1bU 0x13baa18a32c0b2a133398a2919005433aa1810989412a19d50c804c4a0530eca8604262304987654320131181453b2a190829e61229d950c4814f30514eca86204a09819a6754321053ca24d33aa189029e50a699d50c4094128388648448510940980e003e148) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3180a99ab32a0ba3a12a118904c32ba19086978065d9610c84349442d0eb264821978a46758943210cbc3450892111211304510940e093003e08a) b1bZ)
 (b1bU 0x918d58545cd891484548d10c02619d4d0842a6d2112cea6842152e8475a9641203a93404d32b918a05058426995cc850231c0930cae64280f5c90986572134074a424c32b990a04bb20661d950c842a152130eca864214da84a9108980a42450608980e003e149) (b1bN b1bZ
 (b1bU 0x1958511905148cd488c426195cc49038124582280c9088509141244460620a80e103e02c) b1bZ))
 (b1bU 0x6356165415462123512423430098765423108b3014c33aa189045690a61d950c841eb31130eca86240e9182a49242243015088c0a80e003e089) (b1bN (b1bN b1bZ
 (b1bU 0x289b2a122bb30a9a2119084c3ab219086b288b00d02909122182884a0640920e103e02b) b1bZ)
 (b1bU 0x31283083231aaa198aa2119084c3ab21900d9108661d950c8071560330eca846038a2417a86542301ae090e02a1121228288460640a20e203e08a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRLRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x22aaae4e8d0c68c86a68424130ace8462193c24a865742130c9d1153c2b211885822925e1590c482b01454eb0c86421580649758642130b0431601a0522228304520920e093003e0ca) b1bZ)
 (b1bU 0x228ecaec608eca86c846a462412ed0a862053a60196785423109b5224bb42a18814d69065d9610c842674492ecb08620501a217859643210924a23c34aa188138a505da2550c48240190ed12a86204dc0c1a2121221428610a40d107003e129) (b1bN b1bZ
 (b1bU 0x32982a2923192298b219084c3b2a18906b508b02501921121812884a0610980e103e02b) b1bZ))
 (b1bU 0x8a8ca62a486246864c2a801a22a2430644940c80e003e008) (b1bN (b1bN b1bZ
 (b1bU 0x3082b029b3a121ba1298992084c3ab2109869f08aa1d9508c432948950eca86241a2942a875643120c5491601a09222283085048c0c80e103e08a) b1bZ)
 (b1bU 0x185d1005591d595948cc4908c261d590c842dba834f2b0864216d5407a86542310b6680bb44aa11885a310a1a5d508c06cc88334f0a864216c141768a543210b4c346049110c1842a14a0640910c403e0ea) b1bZ))
 (b1bU 0x19d51459e11414dc59cd090cc848259e150c84111c44d314a86420afe20967854312057b014b3c2a1900abb8065e1950c840d08452cf0a86420ae2449768543210525214bb42a1900a7890661d950c8411844930eca8642066a2278695432102e4a13b4c2a11882163119e6150c840b618541248448620a20d087003e1a8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x19155185188cd504d4c904802299d5040cb0aa1130eca84621a41889876543210d18c262492110580a824a0508980e003e06a) b1bZ)
 (b1bU 0x526464553456325411332142009a57613240a1f024c2bb091a03f71122559cc49025588330cea648214da30b2108980a82490508920e003e089) (b1bN b1bZ
 (b1bU 0x40248aa828a46a86642180a80c90891091822884a0608980e103e00c) b1bZ))
 (b1bU 0x102a33221333ac09b89aa190904ab3c2189043908659d610c842194494af0c864030922196857423106b0524ac33a109832028a5961d08c41e50c92cb0e84260c3862c0541244450520920e093003e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x1ab22898b0a28aa12119180542bb219086d04a380c888890c148248448608a80e003e02b) b1bZ)
 (b1bU 0x31a830b30a3aa1a9a120911834bc2a118861f1125e1950c8070b2c52f4ca86403831608967543120bfca13cc2b218905f44a225d95084c2b0244f12ca864216a0649786543021b7431602a0322218310542920c20d003e10a) b1bZ)))
 (b1bU 0x5071261036767454725533424321067a954310241f8233d4aa180920fc099ea550c40906e02eb3508642082f00a85764321041302542bb2189020980aa15d90c40903c0312eca864208250489765431204128144bb2a1881207405e16590c84102888f0b2c86240814429a65743210411824d32ba1890208c0a6995d0c409036034ecb28642081224a76594312040911454b2a19082046122a5950c4810230522218290490540940e103e268) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x9494051950d984d11448c2619d50c0872c8910f2ca860258c0c87896542301c2c62601a0920a18308520988d095003e06a) b1bZ)
 (b1bU 0x550630545246632213441320896574231099892534baa1180ccc3129a1d50c806440d12cb0e86420d7864c0950a44430610a852819003e089) (b1bN b1bZ
 (b1bU 0x3060742655321545343210a967543120dfd214d3b29a1086fe6130250292112180a88460540940e103e04b) b1bZ))
 (b1bU 0xaceaa6c8e28e82aa2c24686440130cea82640f024489765431206ecc44c3ab2091834a60a2595d04c81c624930ace82460c4922e03212214305208a0a80e003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x180b229b2aa30a921191884c3b2a0901eaf107015089090c148248448604a80e203e02b) b1bZ)
 (b1bU 0x47506350716544312354231209785643210bca40cbc32a10985dea0a9e1590c842ec50350cea862416fa429765843120b3c51604a0512218310450610b08d003e0aa) b1bZ))
 (b1bU 0xc4606c4aa8c2e64c828a4862112cea84620becc1a9658432105f26044bb2a09182f720a25d950480d7790330cea86204bac419a567431025e980b3c4aa11881ea311da6150840cf018381284430550940c816203e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1032aa31bb1ba9298a2119084c3b2a19086970929da1508c433e18930eac684219b0a8a786543201ba452601a1120a283044908c0c816103e08a) b1bZ)
 (b1bU 0x12a831229b930a31a0a8921854ab3a11885545925699c500caa52c134aec84621451448a56741320a2492452b3a0190c74486a159d08c41ec0c950ace84260ec062c0942260c30604aa12819003e0e9) (b1bN b1bZ
 (b1bU 0xed3042486a6a82a86188a844848a0c41442443844905806803e00c) b1bZ))
 (b1bU 0xca0c68a0c2e4a4e6828644862130cea864031b2a27a685432018ad5053c32a1018c4ea0a55a1d080c6124450d2ea86420f78c87698542310770624bc32a1900b6e2a21e55908c05941492f0ca84260df0a2c0920621430610940c816103e129) (b1bN (b1bN b1bZ
 (b1bU 0x19c59d91545150c890c4c825d960d0483708454ceb086421b8224a876543210d9c324bc329a0906ce18b00d0890914181290490704980a803e08b) b1bZ)
 (b1bU 0x60ce8a8cc84a68428ca6642152eca864218ab019876541230b1911608a05242222844a0620980e103e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRLR : E19B.Tree :=
  b1bN b1bTRRLRL (b1bU 0x189d594109d500d1c61d598944d0c84261d590c8407f98552cb08642048cc0978654123023e414bc32a098111b206259d50c4808b88530eca824604330298765423011e9524c33aa11808f2a8965e984810c705414f0ca8462030284a7865412301654153c32a098109ea06a195d08c404444950cae842601aa2276985432100cc643b4c2a1188084311da615084c032184d12ae864202d0a8679584231014452344aba09180a028b04504860940c816103e287) b1bTRRLRR

set_option maxRecDepth 100000 in
private def b1bTRRL : E19B.Tree :=
  b1bN b1bTRRLL (b1bU 0x328a4228813a829a41b3ab111989204c3b2a190809181261d950c48048c0530eca8640223d44987654302111ea14bc2b2188108d5065a9610c84045a8112eca864202250489765431201128144bb2a1881087406259d50c8404288912cea8624021442896754310210620d3cb2a18108805929e5950c804402c54d0ea806421f9606a875432100f8a23543aa189007c509aa1d50c4083d282d4eb0864201e1246a758431200f0914bd42a19080763125ea150c4803b184d0b2e684201d0687a68543210098323d342a189004c18a44430610a852819003e327) b1bTRRLR

set_option maxRecDepth 100000 in
private def b1bTRRRLL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x63015654663573452414321209856742310c8300cbab42189063c88a9d5a10c8431d442d0eb2684217b0a86758942130b3c3150890514212304520920e093003e0aa) b1bZ)
 (b1bU 0x500d98d080954494d5050c21e594d0482439050f2ca6820521c81a97654312090d8154bb2a1881486c05e16a4d0482430c4f0b526820521861c4942228290490710980a803e0c9) (b1bN b1bZ
 (b1bU 0x3280b8b3a3228a129a129184d33aa09906e65131150890914180a90490608980e003e02b) b1bZ))
 (b1bU 0xa0c40c4aa8702ce4aeae42688642114aec86420bd4c89876a103425c26044bb2a18902d122225d950c0854890330cea864209bc489a567423105e9522c3d3098212e0a82a5d5904c816850952eac80642a4281a8657423104dd124c3b2a190817c322a1d9508c410d18950eca842605c8c2987564321043454543ab2118817c29261d59048c0b914580a82430610940c816103e208) (b1bN (b1bN b1bZ
 (b1bU 0x1985519885d4c8d084d0d14802a19d504c835148514eca82641831828a76542301cfcc0e01a51242223045108c0a80e003e06a) b1bZ)
 (b1bU 0x44115d1d95158d9094c884c29e195080c6ba50550cea86421582447965843021acc51601a2110a14308460610b08d003e06a) b1bZ))
 (b1bU 0x1d559908d84189d450c9050d4261d950c48139c0530eca862049ce019a7584302144c914d3ac218092264859ea150c08513184cf50a86024898c186a7543210418344c3b2a189015c18a61d950c408ae0c342252450688a211819003e128) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x81d5991499d14cc55108c842615d90c8433a6032ecb0682419c2227968543210ce0a2604a0514214290490620980e103e06a) b1bZ)
 (b1bU 0x18114dc951951945d8c4c8490c02295d84d08293c0352cea8024741d08a8765432108ae80cc33aa190852252225d9504c828f28930cea826414694190910a18322510940c80e003e0c9) (b1bN b1bZ
 (b1bU 0x32128b1aa1a8991aa209004533aa0118ee742312490882c0541250308508980e003e02b) b1bZ))
 (b1bU 0x22cac0a4ee86ae848ac6862152eca86240ffb0268a75432107dcc1344baa1900bf0605a1e950c841ec284d0f2a86402f6941c4341248448510940980e403e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x302232b12a310a1ab19908543b2a19086c0c070150892111142250450608980e103e02b) b1bZ)
 (b1bU 0x1559195158591054508cc88c02a1d950c842da48950eca84261702428a65743120bec9470192112212288460608a80e003e06a) b1bZ)))
 (b1bU 0xa83b183a9330a3b2a3a9a11a1908534baa190815fc0a966190c804aee02cb5308642056f0095678432102b3024ab3c2190815780a559e10c804aac02f4ad08642054d027a568432012a280c3ab52190814f08a6a1590c840a6605350ac8640252b01a89574321029142544aba1908146a096a25d0c840a228522228248460640920e103e1c8) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x204aca86eea84ca8466284212f0ca8642194c84a876543120c89115343aa118862631259e15084c2ff1852f0ca86403690a49786543021b1c51601a0512218304510940c816103e0ca) b1bZ)
 (b1bU 0x10320aa3399b2a392a8a1919084c3ab21900ceb086a19d50c806806034ed0a864213ea4497685431029e920cbc32a18814a06062559d0c8424525112ace86204df121c05412484485108c0a80e203e0e9) (b1bN b1bZ
 (b1bU 0x282b1922331b0a9a2191084c33aa18906ec90b00d02911112183045208a0a80e103e02b) b1bZ))
 (b1bU 0x20c4c026a6ec8aace4a864842612b0ce86042dbc81a8756432106b18253c32a118836ca129e1950c841b55030b2ec84260da0c2c0544222250450620b08b003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x22b11ab218891099a2aa00648b2108980a82460508940e003e00a) b1bZ)
 (b1bU 0x2404802aa4826a4828a66150cb2842616d9227689542130b6c61602a21286243415208a0c207003e04a) b1bZ))
 (b1bU 0xc2804e84c0c2c2a8a46a4286610f2ac8640289c2887956423012ee10d4bb2a1900a26922a5d9508c04bb483350ca84602899449a865432012eca0bc52b21180a26291e29590c804bb143812884c2644a40c407003e108) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x6a6c6a0c86a82a8484624114eca648039a0a49a67534201cd034622a1124222304510940e093003e04a) b1bZ)
 (b1bU 0xa6c8a8cac4a4e628c24462860134aec046831861098576312407462844ab3990a04b5106619d4c9042a246130cea4682150a28b1108980a82488508920e003e0a9) (b1bN b1bZ
 (b1bU 0x5159955944d0908c8c42255d8c904381249806814848910c148244444620a80e103e02c) b1bZ))
 (b1bU 0x20560567614743564313432521089765431207c64144bab2189037f08aa59d50c8422860352eac8642104a24c1141228290484620980e103e089) (b1bN (b1bN b1bZ
 (b1bU 0x3103100ab1a30a29aa118904b52ba10986b028b015088890c188281450610b08d003e02b) b1bZ)
 (b1bU 0xcac4cea2428a26c2a4886640150cae86421612228a67542310b08a1701921112142844a0620980e003e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRRLR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x48aea068e486ac28a6c6442130eac86421936019865743120c951150291114212304520920980e103e04a) b1bZ)
 (b1bU 0x605101575254627164324432130a7865431209a700cb3ac21810cd10869da1508c42674894cf0a8640305a419a658432108f49443b2d21810b6048699d650c842471494b0d286204e00a1a0924224310510888e107003e109) (b1bN b1bZ
 (b1bU 0xd154854d194548904cd00291490890c0541244460620a80e003e00b) b1bZ))
 (b1bU 0x103aaba32329a0b92b1b118a099004d2b3899022df80aa595c48c116fa0530eca86420b2a8898765421305654144b3aa11882ca512259d5048c15928521224430642940c80e003e0c8) (b1bN (b1bN b1bZ
 (b1bU 0x640a0a6ec46cca8c2a886442130eac8642193424a857643120c9911601a0522228304520920980e103e04a) b1bZ)
 (b1bU 0x181440558518955090cd094c419e2550c482cc884cf12a86205574416a95843120b2c915049110c141250442640a40e403e06a) b1bZ))
 (b1bU 0x536064372654415356567124123009a5671230456b0144bb2a0099256c22619d50c804eb60550eca86420aca82a87654320156140d433aa190829e522a59d50c8414b285486444504888c0c80e003e0e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1941859cd51cd5104c88d084261d950c8070f88330eca8642187321769a541023d19904c3b2a1900e8ac065e194c90433744950eac84603672217a85642301bd090e02a11212182884a0640a20e203e0ea) b1bZ)
 (b1bU 0x80acc2e0ac4c8a4c682466a482150eac862414d601987564312089611543b2a11884f891229d950c841fa28914eac864212c924a11212283025108c0c80e103e0a9) (b1bN b1bZ
 (b1bU 0x40a24ca828a6864a642182241444860c0542250320520910e103e00c) b1bZ))
 (b1bU 0x93a8b2821c2923b1a299920904c3b2a1908403885aa2550c8421bc4130cea864210d601986754321085e124c3b2a1908423086a1d950c4821744550cea8624108a21a9765432106085254bab2189031628a255d90c8418b0c912cea86240c1062a0524224304510940e093003e169) (b1bN (b1bN b1bZ
 (b1bU 0x655461536614145224332009a56743210da0944533aa10986a848b80c828910c144250448640a20e003e04b) b1bZ)
 (b1bU 0x84c0a44a2aa8a26482668134cea84621869448a69543210c30a0e10a1121231302542920980d003e04a) b1bZ)))
 (b1bU 0xa40ec0c86ec8aa6c48ae2684642130aec8462063c2498657413202ea11543b2a1908200a0a259d50c840db29134cea862406914289756432102b4944d2b3a118815a49225d590c480a0245c06444504888c0c80e003e108) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x48ac0c426a828a66a4280ed12a860258c8c87689542301c306260490310a18308520984d115003e04a) b1bZ)
 (b1bU 0x220c4cca8f086aa46a6488624130cea86205464419876543210a21324c3b2a1908512985ea195080c6824c130cea864213ea44a8675432019e920cc32ba11884e2892a195d0c8060d4432f0ca84621270c4897654301277860cc2bb218904801a2255d908c41a90c930aec86204d1061c0541244430610a40d115003e1a9) (b1bN b1bZ
 (b1bU 0x30655465364541224331209687534210dfa224bd2b1a1086f829300d109050a182248460620b08d003e04b) b1bZ))
 (b1bU 0xca6a0c8a8ca2e8e6882462446130eca86420eb46289a6542301746303cb42a109839f10a1da550c481ca88312cea86240c3c227a68542310774a24534aa19083b8505e9a550c841b40c8f4d2a86240d0862c2142242302542920980d003e129) (b1bN (b1bN b1bZ
 (b1bU 0x11764574662245353413209768542310d662152bc3210986a618b00d0892109182282460684a80c803e04b) b1bZ)
 (b1bU 0xa0c248ac6e6ce462488a462152aec8640378b018a67541230bbca1602a1114212290490610980e103e04a) b1bZ))
 (b1bU 0xacc824acc6a648ea824266a80112cea64820b6a2889675342105cd124c3b291a082da4c261d950c84173249a42a4422602908c10e003e088) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x661570162623544352243510a876543021c71114c3ab21009e92885a61d50c40b42282f50ca862059a9287986542013b9890d0290312218304510940c80e403e0aa) b1bZ)
 (b1bU 0x23031aa0290b2a1891aa10983b4c2a0901d53105da6150c84234190ed30a84261198c2c0542242430520990d095003e069) (b1bN b1bZ
 (b1bU 0xc08a6a846c6a48286a421806824828910c1812844a08a0c80e103e00c) b1bZ))
 (b1bU 0x2a42ac048c8ae6c688a426130eca826051d50198765413208e2224c3b2a01894651069e59504c81f81894f2ca80426ea8c1c05222183045209a0d115003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0x1901519d45518548c8c4d0821da550c843708834cf0a68241b7a42976a534201db920cabb4218906c488b025109050a1842903425106407003e08b) b1bZ)
 (b1bU 0x688c2ac6c42a8c24a4a6860152eca864038be029876543120c6d2152491114180a84460640a40e003e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRRL : E19B.Tree :=
  b1bN b1bTRRRLL (b1bU 0x5036056427854371644372751243120879654321023e4143cb2a190091d2061da550c8408b88530eca846023c2a498765432101dd513c2d30a0190e4a825e19508c405c5092f0ca846202aa82978654230113140cbb42a11880889125da1508c403548550cae8462034a24a765841230189113cc32a19080bc621e61950c84057304ed2b086420168a876958423100f8523b4ac2109805828b04504860c40b08d003e247) b1bTRRRLR

set_option maxRecDepth 100000 in
private def b1bTRRRRL : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3b9aa32b28b28b189a12111804c3b2a19085b4892619d50c482d644512eca864217d9288976543210adc9270191111218290490608a80e003e08a) b1bZ)
 (b1bU 0xace2a208c0ce86ea86864462a40f12ca846212c484879654320195240c4bb2a190849309225d590c805c5842f50ca862052f1818a7563412090094453ab218813384869da550c8426018930d4a86204e40c1c2140a24304510988a80b003e129) (b1bN b1bZ
 (b1bU 0x8b212aa2a1191a29883c4b2a11886e9107015089090c190a884a0640a20e203e02b) b1bZ))
 (b1bU 0x5605741405726453626331242310897654310260620c3cb2a18902f0c921e595084c175642ad34e26048b4b2089765413205898244bb2a0109aaec061e5950c481675110f2ca84026ada8198657432103a1144c32ba118824c89261d590840ce3442f2d0a846209914479685421033e8a0c4b2ba118828049225d590840d3d24380a84484860940c80e203e1e8) (b1bN (b1bN b1bZ
 (b1bU 0x2b02b00aa9a331a0a119a1108542b3a1180e9889229d950840f0330334cea86403a29449a67543102c08a0e01a1121228302520920980e203e08a) b1bZ)
 (b1bU 0x88232232ba9b19aa11298904bc2b211885912125e159080c6c75052ed0a8624160a429765843210b0052601a1114211304460640b08c803e08a) b1bZ))
 (b1bU 0xec242ae8cc0ea668a4e8a466824130eca82064a450198675412304c6214c33aa00991f310661d950c480f634930eca864207b9a1856a71302451cd03d432a0990288611e615900c854330350cae826408f924a86574013237090d3cb2a09902123125e995048c0bf1852f4ca802465a8c1a795641320304524bd2b2091821c28a5e9590048cb114381244430604a413415003e208) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x883abb2bb23219aa12109184bb42a1900e8110661d950c8430d4c2f34ca862419fa609876543201cf920cbc32a19086608a2a1d950c806d94432f0ca84621970647896542310b3030e02a0922218310508688a40d003e10a) b1bZ)
 (b1bU 0x256740416753623451345232109876543201a4180d43ab2190843289261d95084c1fa30512cea84260f8942c0541248448510940980e103e089) (b1bN b1bZ
 (b1bU 0xca80cae4c4a646ca828642130cea86421b91428976543210dfc944c3ab219086d848b0150190912218304510940c80e103e06b) b1bZ))
 (b1bU 0x832abb3232b29c18b9922190904c3b2a19083c3885aa2550c4820ec4130eca8624106e01987654312081a114c33aa1890407086a19d50c8420c44950cea8642105a21a875643120710543d42b2109830628aa55d908c41990c952aec86240cd062a1121228302520920e093003e169) (b1bN (b1bN b1bZ
 (b1bU 0x832a31321aab1a0a119085432ba18906ae88b00c848850c1822884a0640940e103e02b) b1bZ)
 (b1bU 0x18230aab23ab21aa091910984bc2b219085f30929e5950c4830350550eca846217fa448796542130bb051601a2122221308460610b08d003e08a) b1bZ)))
 (b1bU 0x8e6ac28eac4acc2ea4e82644860112eac8624077d049867543210311244c33aa190816691225d950c840ee30912eca862407698289675432103b0a444b3aa19081d6512259d50c480ea28588a44450602a40980e003e108) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0xae6aec2cc8664a2844a2860150eca86421956029867543120c14a152491114180a844908c0c80e003e04a) b1bZ)
 (b1bU 0x2b11928320a32989a2290984c3b2a189051540a61d950c806398834f2ca864032d8c4c0922218308520988d095003e069) (b1bN b1bZ
 (b1bU 0x19c1c50c94514950d9450c821da550c8077d8830ed4a86403be2419758624310ddd1253b2c1a100ece887015049110c1842903445406206803e08b) b1bZ))
 (b1bU 0x6123056014621542515433096587432106bb024b2c3a1900b4d805e61a90c8059e242b134c86402cf0c1a1128a283425108c0c806403e089) (b1bN (b1bN b1bZ
 (b1bU 0x3093030a0abaaa1189a29902b543a0901ea6287025089050c1912884a0640a086403e02b) b1bZ)
 (b1bU 0x6404c0c24a28ca4828a66150cb284603591217689542301ac860e04a2128a243425208a0c207003e04a) b1bZ))
 (b1bU 0xc468c40ae0c86ac86aa8226440f12ac8620464c21a98654301232520cd3b2a18091925061e9590c408c9143822884c4644a40c407003e088) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x1c8159814d08d990550d0c88426195d08c434dc0330ace846218f2227a86532410ce0c250291114212308520910980e103e06a) b1bZ)
 (b1bU 0xa68e6ca84c624cac82448a620134aec0468351d1089576312408b62844abb091a045d1126159cc49028188312cea6482149a30d1108980a42304520920e003e0a9) (b1bN b1bZ
 (b1bU 0x415591510d4848d08c42a595cd040b8144380a42450850c1148248310504980e203e02c) b1bZ))
 (b1bU 0x4656465725437125413221340098765432108bd244c3b2a190845690a61d950c841fb29130eca86420e8944a45222283015088c0c80e003e089) (b1bN (b1bN b1bZ
 (b1bU 0x832b2292b229a10a191885433aa09816b2907014888890c184290448604a80e203e02b) b1bZ)
 (b1bU 0x1102772465753634525412308796543102c653244bb2a1809630989e61950c04b174c14cf0a864218a244a768543120c4d2153c32a190856c892a1d950c482c144530eca84621600649876542130ad431601a0521218310510684a40d003e12a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRRRR : E19B.Tree :=
 (b1bN (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x74016036427264513522435109875642031c8d11543ab21009e3a885ea1950840efd28314eac84063761227986542013b1090d0890310a18304510940c80e403e0aa) b1bZ)
 (b1bU 0x14dd9511585455058dc508c88c0225d950c8424b84930eca86240e3422a8765432109cd22543b2a189041c90a29d950c8424225134eac86240dd922e0324224288460610a80e003e0c9) (b1bN b1bZ
 (b1bU 0x65506463645354214232109875643210dd700c532ba19086de4a2814888a1091822824908c0c80e103e04b) b1bZ))
 (b1bU 0x26cc0426aec8a4a8ca4886246130ace82460c7d02976584023165211532c3a118831c912959e10c805934514aed286024c60a8c03242243105047049207003e0a9) (b1bN (b1bN b1bZ
 (b1bU 0xc0a66ea86c2a6ac284284460114cea8460384602a876543201c22814888890c190a90490610a80e003e04a) b1bZ)
 (b1bU 0x481041889054c915450cc1e1a550c482d72852aed484621590a49576a42130b6c51602a43242223105828a0c407003e06a) b1bZ))
 (b1bU 0x546554617067324367522133412098765431205a2814c3b2a18812cf406619d50c480fc88530eca86420969a498765432014b8d142b5389021acc681e61950c84161308f30ac86420ab1827985643201510c0d432ba1188246492a195d0c480e02452f4ca84620858c496a75431202d8614bd2b211881862925e9590c480b214581244430610a413095003e1e8) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x64603105456454351234232109876534210ce61454bb2a189068ec0aa1d9508c06f74494f0ca840639e2226a78543021d08a1601a0920a28290490620980e103e0aa) b1bZ)
 (b1bU 0x141519d9450d55118c4d088c84261d950c4829d60530cea8604347301a8756421309c11144bb2a118839e61225d950c4825930530cea86420e6944c0942248442510940980e103e0c9) (b1bN b1bZ
 (b1bU 0x206a68a88a4624a8642180641448860c2142250320510910e103e00c) b1bZ))
 (b1bU 0x321b009022abbb12a2892191884bc32a1900b9320661d950c841b284930eca86420ca4219a7654321087d80d4b2ba118842a892a5d590c8060444334cea862410f141c0542228290490610980e203e0e9) (b1bN (b1bN b1bZ
 (b1bU 0x13012aabb23a2a099a090984ac33a11886c219300d109090a182288460684a10d003e02b) b1bZ)
 (b1bU 0x584159d91d5d0d0d4884d08261d950c8430c2c32f0ca84621849606a87543102c00a0bd432a1180daa491ea1950840ede24312eca86025798689786543012ab830e01a0522218308544940c80c403e0ea) b1bZ)))
 (b1bU 0x29b2328bb930312a2b9a209190984bc32a190824f80a5e1950c80526c0330cae862408dc2287a65431204954143d32a1881248a061da950c841234890ed4a8624091242798654321043cc14352ba19082082a1da9610c480a9145442424486108c0b08d003e148) (b1bN (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x3300a031b8aa9b21a10a9121853cab2190866ca06a5960d08432f448f52ca684219b1819a68543210cbca2610a1121230b024904c0680a803e08a) b1bZ)
 (b1bU 0x10195c594dc5855114cc848d080229d9500c865dc1114eca86420e9601a9675420139468254bb2a11883a1406619d504c828f88912eca8204746c419050c1912844a0640a40e003e0c9) (b1bN b1bZ
 (b1bU 0x3036556463465424211230a678534210df914433d2a11886f819300d049110c188284484684a40d003e04b) b1bZ))
 (b1bU 0x50630632241675337514254312087965431207ce40d4bb2a19083d8a91e1a950c085f25414f0ca84620f8a84a8965432107c140d4bb2a19083548925e1590c841e314950eca86240c28a2c05412183084a0640b08c803e109) (b1bN (b1bN b1bZ
 (b1bU 0x3099828a0abb2a1909231183b4c2a09816b62870850890509191288488640a087003e02b) b1bZ)
 (b1bU 0x80ca6c24c8eaa62a6448682114aec86403749448a57643021b8ca1602a03122182844a0640940e103e04a) b1bZ))
 (b1bU 0x291b22b321a12b09b12a08433aca1810afb08a995e50c8057d449822c2450684a40980e103e048) (b1bN (b1bN (b1bN b1bZ
 (b1bU 0x32813028a3a9a310a11a9a1084bc32a190869d20699e150c8430118550eac684219c0a89786542130b9051602a0912218308508940c816103e08a) b1bZ)
 (b1bU 0xc44ce28a06c8a26684aa286130eca86421559629876543210aa8b0c2d3b0a18154c582295d9048c28828514aec802651a9419a56742130a20914d2b3a081946a486615d9084c1ed0c530aec86420eb861c0542252450608b211819003e129) (b1bN b1bZ
 (b1bU 0x19519d5914490d0c8c842619d4d084383249806814848910c148244450620a80e103e02c) b1bZ))
 (b1bU 0x4601265054375362451233421098675432108dd513d342a1900c5ea825e195084c22a5052d0ea860430fa81a685742130865114b43aa19083ba3121e55908c41951492f0ca86240df8a2c0922221430610940c816103e109) (b1bN (b1bN b1bZ
 (b1bU 0x610606445534542313252109876542130db2114d3ab209186b448b0250191114184282460640a20e103e04b) b1bZ)
 (b1bU 0x8ec02ae282a6e6c26ac46884134eca862058b9818a67543012c5ca0e21a0522228304520920980e003e04a) b1bZ))))

set_option maxRecDepth 100000 in
private def b1bTRRRR : E19B.Tree :=
  b1bN b1bTRRRRL (b1bU 0xa0e68c0ea206ecac8486ea4c428642112eca8246046c82897654120323640cc33aa189011d10a619d50c4088e88312cea846203e32289675423011f190bb4c2a1908126c8229d59084c09260514eac8420649301985764321017d244c2bb218900b090a615d90c4085848350ace864202da28a85674123015111542b3a09018a888625d59048c04f30512eac82406279818a65742130130914532ba108189848702508860a40a80e403e267) b1bTRRRRR

set_option maxRecDepth 100000 in
private def b1bTRRR : E19B.Tree :=
  b1bN b1bTRRRL (b1bU 0x9ac33a83a3232829b38c21b9219090453ab211808cf90a29d5908c0466c82d52b08642032e408a7564230119311354c2a19080c788261d950c84062c0530eca8640230e01987654231016a224c3b2a11880a110a61d9508c044988330eac846201e42498756423100a61153c32a19080b49229e1950c840504854f0ca8640224a41a7856432100f11453c2b21908052889ea59508c403b288f52ca846201394289a65432100ec6444d32a190804e30a84490620a10d087003e2a7) b1bTRRRR

set_option maxRecDepth 100000 in
private def b1bTRR : E19B.Tree :=
  b1bN b1bTRRL (b1bU 0xce506eac8468eca2ac4a42e628c28640112aec864200dc48895764231006e2244abb2109803710a6159d0c8401b85130ace846200dc24985674213006e1154bab21908036a22a5d5908c401b50952eac842600da82a86574321006d145432ba1188036892a195d084c01b44534eca864200d9889a7654231006cc24d3b2a109803660a299d50c8401b29114cea846200d9448a6754213006ca1701920940980e003e246) b1bTRRR

set_option maxRecDepth 100000 in
private def b1bTR : E19B.Tree :=
  b1bN b1bTRL (b1bU 0x2b0b98823b29c3b2a2941231c39219084bac3219080255125d6190c48012a852eb0c8620409541a68594321007ea04c2bb2118803d412615d9084c01ea0530aec842060f5019758642310056224bac32109802b10a5d6190840c158832ead0846200cc249756842130066114bab4210818330869e1590c840127094f0ac8624009382a785643102049c0bb2c4a190803ee02a1d5908c401e60950eac842600f302a87564210307980d3c2b2118802aa129e159084c0155054f0ac842060aa81a7658423100651253b2c2109803288a9d9610840c1944352eca8462005984a97654213002cc154bb2a1081816606259d508c400b28912cea8426005942896754210302ca0e08920940980e803e406) b1bTRR

set_option maxRecDepth 100000 in
private def b1bT : E19B.Tree :=
  b1bN b1bTL (b1bU 0x38c011b2a04290b183b2c32924b9ba219083b54aa1081811c21daa550480c08e08ed52a820460470276a954210301f80b2d4c2190800dc02165a90840c05c510b2d48240602e248596a4102301711354c2a190800988261d950c84003c1130eca8462001e04987654213000f014c3b2a1081805805626990840c05a90b134c8240602d44589a641023016a1534ac2190800950225d590c84003a1112eac8462001d04897564213000e8144bab21081805405e16590c84001890f0b2c8462000c4478596421300062143ab4a19080030a21d5a508c40018490ead28426000c2278a9642103015c43c54b2090180ae11e2a590408c05704ecb308642002380a95764321000d8454abb21188006c12a55d9084c00360552aec8420601301a89564321000544544ab21188002a12a2559084c0015054ecb28642000a28a7659423100051253b2ca109800288a2a5950c84001311152ca84620009848a96542130004c13d34aa1908002521e9a5508c4001288f4d2a8426000942920940980e103e5e5) b1bTR

set_option maxRecDepth 100000 in
private def b1bpre : List E19Cert.Row :=
  [⟨[31],[],[(225,1,11649936536080),(226,1,11649936536065),(228,1,11649936535585),(232,1,11649936524065),(240,1,11649936278305),(353,1,11645910004240),(354,1,11645910004225),(356,1,11645910003745),(360,1,11645909992225),(368,1,11645909746465),(417,1,11645406687760),(418,1,11645406687745),(420,1,11645406687265),(424,1,11645406675745),(432,1,11645406429985),(449,1,11645359501840),(450,1,11645359501825),(452,1,11645359501345),(456,1,11645359489825),(464,1,11645359244065),(480,2,11649936536080),(609,1,11517060985360),(610,1,11517060985345),(612,1,11517060984865),(616,1,11517060973345),(624,1,11517060727585),(673,1,11516557668880),(674,1,11516557668865),(676,1,11516557668385),(680,1,11516557656865),(688,1,11516557411105),(705,1,11516510482960),(706,1,11516510482945),(708,1,11516510482465),(712,1,11516510470945),(720,1,11516510225185),(736,2,11585512026640),(801,1,11504478073360),(802,1,11504478073345),(804,1,11504478072865),(808,1,11504478061345),(816,1,11504477815585),(833,1,11504430887440),(834,1,11504430887425),(836,1,11504430886945),(840,1,11504430875425),(848,1,11504430629665),(864,2,11577458962960),(897,1,11503424254480),(898,1,11503424254465),(900,1,11503424253985),(904,1,11503424242465),(912,1,11503423996705),(928,2,11576703988240),(960,2,11576641073680),(1121,1,8424684532240),(1122,1,8424684532225),(1124,1,8424684531745),(1128,1,8424684520225),(1136,1,8424684274465),(1185,1,8424181215760),(1186,1,8424181215745),(1188,1,8424181215265),(1192,1,8424181203745),(1200,1,8424180957985),(1217,1,8424134029840),(1218,1,8424134029825),(1220,1,8424134029345),(1224,1,8424134017825),(1232,1,8424133772065),(1248,2,9523927724560),(1313,1,8412101620240),(1314,1,8412101620225),(1316,1,8412101619745),(1320,1,8412101608225),(1328,1,8412101362465),(1345,1,8412054434320),(1346,1,8412054434305),(1348,1,8412054433825),(1352,1,8412054422305),(1360,1,8412054176545),(1376,2,9515874660880),(1409,1,8411047801360),(1410,1,8411047801345),(1412,1,8411047800865),(1416,1,8411047789345),(1424,1,8411047543585),(1440,2,9515119686160),(1472,2,9515056771600),(1569,1,8154403582480),(1570,1,8154403582465),(1572,1,8154403581985),(1576,1,8154403570465),(1584,1,8154403324705),(1601,1,8154356396560),(1602,1,8154356396545),(1604,1,8154356396065),(1608,1,8154356384545),(1616,1,8154356138785),(1632,2,9322601132560),(1665,1,8153349763600),(1666,1,8153349763585),(1668,1,8153349763105),(1672,1,8153349751585),(1680,1,8153349505825),(1696,2,9321846157840),(1728,2,9321783243280),(1793,1,8133217104400),(1794,1,8133217104385),(1796,1,8133217103905),(1800,1,8133217092385),(1808,1,8133216846625),(1824,2,9305740030480),(1856,2,9305677115920),(1920,2,9304418824720)]⟩,
   ⟨[31,225],[],[(290,3,11649936536080),(292,3,11649936535840),(296,3,11649936528160),(304,3,11649936343840),(322,3,11649920807440),(324,3,11649920807200),(328,3,11649920799520),(336,3,11649920615200),(386,3,11649417490960),(388,3,11649417490720),(392,3,11649417483040),(400,3,11649417298720),(546,3,11585512026640),(548,3,11585512026400),(552,3,11585512018720),(560,3,11585511834400),(578,3,11585496298000),(580,3,11585496297760),(584,3,11585496290080),(592,3,11585496105760),(642,3,11584992981520),(644,3,11584992981280),(648,3,11584992973600),(656,3,11584992789280),(769,4,11649936536080),(770,5,11649936536080),(772,5,11649936535840),(776,5,11649936528160),(784,5,11649936343840),(1058,3,9523927724560),(1060,3,9523927724320),(1064,3,9523927716640),(1072,3,9523927532320),(1090,3,9523911995920),(1092,3,9523911995680),(1096,3,9523911988000),(1104,3,9523911803680),(1154,3,9523408679440),(1156,3,9523408679200),(1160,3,9523408671520),(1168,3,9523408487200),(1281,4,10619144385040),(1282,5,10619144385040),(1284,5,10619144384800),(1288,5,10619144377120),(1296,5,10619144192800),(1537,4,10490295366160),(1538,5,10490295366160),(1540,5,10490295365920),(1544,5,10490295358240),(1552,5,10490295173920)]⟩,
   ⟨[31,480],[],[(545,6,11649936536080),(546,6,11649936536065),(548,6,11649936535585),(552,6,11649936524065),(560,6,11649936278305),(577,6,11649920807440),(578,6,11649920807425),(580,6,11649920806945),(584,6,11649920795425),(592,6,11649920549665),(641,6,11649417490960),(642,6,11649417490945),(644,6,11649417490465),(648,6,11649417478945),(656,6,11649417233185),(769,6,11637337895440),(770,6,11637337895425),(772,6,11637337894945),(776,6,11637337883425),(784,6,11637337637665),(1057,6,10619144385040),(1058,6,10619144385025),(1060,6,10619144384545),(1064,6,10619144373025),(1072,6,10619144127265),(1089,6,10619128656400),(1090,6,10619128656385),(1092,6,10619128655905),(1096,6,10619128644385),(1104,6,10619128398625),(1153,6,10618625339920),(1154,6,10618625339905),(1156,6,10618625339425),(1160,6,10618625327905),(1168,6,10618625082145),(1281,6,10606545744400),(1282,6,10606545744385),(1284,6,10606545743905),(1288,6,10606545732385),(1296,6,10606545486625),(1537,7,11649936536080),(1538,7,11649936536065),(1540,7,11649936535585),(1544,7,11649936524065),(1552,7,11649936278305)]⟩,
   ⟨[31,225,290],[],[(578,8,11649936536080),(642,8,11649684877840),(1090,8,10619144385040),(1154,8,10618892726800),(1538,9,11649936536080)]⟩,
   ⟨[31,225,769],[],[]⟩,
   ⟨[31,225,770],[],[(1058,10,11649936536080),(1090,10,11649920807440),(1154,10,11649417490960)]⟩,
   ⟨[31,480,545],[],[(1089,11,11649936536080),(1153,11,11649684877840),(1281,11,11641631814160)]⟩,
   ⟨[31,480,1537],[],[]⟩,
   ⟨[31,225,290,578],[],[(1154,0,11649936466240)]⟩,
   ⟨[31,225,290,1538],[],[]⟩,
   ⟨[31,225,770,1058],[],[]⟩,
   ⟨[31,480,545,1089],[],[]⟩]

set_option maxRecDepth 100000 in
private def b1bstart : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b1bT : b1bT.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
  have hb1bTLLLLL : b1bTLLLLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLLLR : b1bTLLLLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLLL : b1bTLLLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLLLL
    exact E19B.Tree.all_node_of hb1bTLLLLL (by decide +kernel) hb1bTLLLLR
  have hb1bTLLLRL : b1bTLLLRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLLRR : b1bTLLLRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLLR : b1bTLLLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLLLR
    exact E19B.Tree.all_node_of hb1bTLLLRL (by decide +kernel) hb1bTLLLRR
  have hb1bTLLL : b1bTLLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLLL
    exact E19B.Tree.all_node_of hb1bTLLLL (by decide +kernel) hb1bTLLLR
  have hb1bTLLRLL : b1bTLLRLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLRLR : b1bTLLRLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLRL : b1bTLLRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLLRL
    exact E19B.Tree.all_node_of hb1bTLLRLL (by decide +kernel) hb1bTLLRLR
  have hb1bTLLRRL : b1bTLLRRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLRRR : b1bTLLRRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLLRR : b1bTLLRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLLRR
    exact E19B.Tree.all_node_of hb1bTLLRRL (by decide +kernel) hb1bTLLRRR
  have hb1bTLLR : b1bTLLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLLR
    exact E19B.Tree.all_node_of hb1bTLLRL (by decide +kernel) hb1bTLLRR
  have hb1bTLL : b1bTLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLL
    exact E19B.Tree.all_node_of hb1bTLLL (by decide +kernel) hb1bTLLR
  have hb1bTLRLLL : b1bTLRLLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRLLR : b1bTLRLLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRLL : b1bTLRLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLRLL
    exact E19B.Tree.all_node_of hb1bTLRLLL (by decide +kernel) hb1bTLRLLR
  have hb1bTLRLRL : b1bTLRLRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRLRR : b1bTLRLRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRLR : b1bTLRLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLRLR
    exact E19B.Tree.all_node_of hb1bTLRLRL (by decide +kernel) hb1bTLRLRR
  have hb1bTLRL : b1bTLRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLRL
    exact E19B.Tree.all_node_of hb1bTLRLL (by decide +kernel) hb1bTLRLR
  have hb1bTLRRLL : b1bTLRRLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRRLR : b1bTLRRLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRRL : b1bTLRRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLRRL
    exact E19B.Tree.all_node_of hb1bTLRRLL (by decide +kernel) hb1bTLRRLR
  have hb1bTLRRRL : b1bTLRRRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRRRR : b1bTLRRRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTLRRR : b1bTLRRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLRRR
    exact E19B.Tree.all_node_of hb1bTLRRRL (by decide +kernel) hb1bTLRRRR
  have hb1bTLRR : b1bTLRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLRR
    exact E19B.Tree.all_node_of hb1bTLRRL (by decide +kernel) hb1bTLRRR
  have hb1bTLR : b1bTLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTLR
    exact E19B.Tree.all_node_of hb1bTLRL (by decide +kernel) hb1bTLRR
  have hb1bTL : b1bTL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTL
    exact E19B.Tree.all_node_of hb1bTLL (by decide +kernel) hb1bTLR
  have hb1bTRLLLL : b1bTRLLLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLLLR : b1bTRLLLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLLL : b1bTRLLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRLLL
    exact E19B.Tree.all_node_of hb1bTRLLLL (by decide +kernel) hb1bTRLLLR
  have hb1bTRLLRL : b1bTRLLRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLLRR : b1bTRLLRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLLR : b1bTRLLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRLLR
    exact E19B.Tree.all_node_of hb1bTRLLRL (by decide +kernel) hb1bTRLLRR
  have hb1bTRLL : b1bTRLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRLL
    exact E19B.Tree.all_node_of hb1bTRLLL (by decide +kernel) hb1bTRLLR
  have hb1bTRLRLL : b1bTRLRLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLRLR : b1bTRLRLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLRL : b1bTRLRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRLRL
    exact E19B.Tree.all_node_of hb1bTRLRLL (by decide +kernel) hb1bTRLRLR
  have hb1bTRLRRL : b1bTRLRRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLRRR : b1bTRLRRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRLRR : b1bTRLRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRLRR
    exact E19B.Tree.all_node_of hb1bTRLRRL (by decide +kernel) hb1bTRLRRR
  have hb1bTRLR : b1bTRLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRLR
    exact E19B.Tree.all_node_of hb1bTRLRL (by decide +kernel) hb1bTRLRR
  have hb1bTRL : b1bTRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRL
    exact E19B.Tree.all_node_of hb1bTRLL (by decide +kernel) hb1bTRLR
  have hb1bTRRLLL : b1bTRRLLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRLLR : b1bTRRLLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRLL : b1bTRRLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRRLL
    exact E19B.Tree.all_node_of hb1bTRRLLL (by decide +kernel) hb1bTRRLLR
  have hb1bTRRLRL : b1bTRRLRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRLRR : b1bTRRLRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRLR : b1bTRRLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRRLR
    exact E19B.Tree.all_node_of hb1bTRRLRL (by decide +kernel) hb1bTRRLRR
  have hb1bTRRL : b1bTRRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRRL
    exact E19B.Tree.all_node_of hb1bTRRLL (by decide +kernel) hb1bTRRLR
  have hb1bTRRRLL : b1bTRRRLL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRRLR : b1bTRRRLR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRRL : b1bTRRRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRRRL
    exact E19B.Tree.all_node_of hb1bTRRRLL (by decide +kernel) hb1bTRRRLR
  have hb1bTRRRRL : b1bTRRRRL.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRRRR : b1bTRRRRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by decide +kernel
  have hb1bTRRRR : b1bTRRRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRRRR
    exact E19B.Tree.all_node_of hb1bTRRRRL (by decide +kernel) hb1bTRRRRR
  have hb1bTRRR : b1bTRRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRRR
    exact E19B.Tree.all_node_of hb1bTRRRL (by decide +kernel) hb1bTRRRR
  have hb1bTRR : b1bTRR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTRR
    exact E19B.Tree.all_node_of hb1bTRRL (by decide +kernel) hb1bTRRR
  have hb1bTR : b1bTR.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bTR
    exact E19B.Tree.all_node_of hb1bTRL (by decide +kernel) hb1bTRR
  have hb1bT : b1bT.all (E19C.rowD 11 5 4 4096 4096 4096 b1bT) = true := by
    unfold b1bT
    exact E19B.Tree.all_node_of hb1bTL (by decide +kernel) hb1bTR
  exact hb1bT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b1bpre : b1bpre.all (E19C.preQ 11 4 4 [4,0,12,12] b1bpre b1bT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b1bstart : E19C.startP 11 5 b1bpre b1bstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro L b hb hcard hmax hbig hsize hlin _hcov hcase
  classical
  by_cases h5 : ∃ a ∈ L, a ≠ b ∧ a.card = 5
  · obtain ⟨c, hc, hne, cc⟩ := h5
    exact solve_n11c L hsize hlin b hb hcard (fun A hA _ _ => hmax A hA)
      (Or.inl ⟨c, hc, hne, by omega, by omega⟩)
  have hle : ∀ a ∈ L, a ≠ b → a.card ≤ 4 := fun a ha hne => by
    have := hmax a ha
    by_contra h
    exact h5 ⟨a, ha, hne, by omega⟩
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 5 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have big : ∀ S : Finset (Finset (Fin 11)), S.card ≤ 4096 := E19C.card_le_big (by norm_num)
  rcases hcase with h5' | hs | ⟨x, hx, hx3⟩
  · exact absurd h5' h5
  · have hD : E19C.Dset 5 1 4096 4096 (L.filter fun A => 3 ≤ A.card) :=
      E19C.Dset_of L b only
        (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
          (hs x hx))
        (fun S _ => big S) (fun T _ => E19C.card_le_n (by norm_num) T)
    refine E19C.solveW (by norm_num) (by norm_num) chk_b1apre chk_b1astart chk_b1aT L hsize hlin
      b hb hcard (by norm_num) rest hD [q] rfl (by norm_num) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
      rw [hB]; exact hq
    · simp [List.nodup_cons, qb.symm]
    · intro B hB
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
      rw [hB]; omega
    · intro k hk
      match k, hk with
      | 0, _ =>
        show q.card = 4
        exact cq
  · obtain ⟨l1, h1, l2, h2, l3, h3, ne12, ne13, ne23⟩ := Finset.two_lt_card.mp
      (by omega : 2 < (L.filter fun a => x ∈ a ∧ a.card = 3).card)
    obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
    obtain ⟨hl3, xl3, cl3⟩ := Finset.mem_filter.mp h3
    have bl1 : b ≠ l1 := fun h => by subst h; omega
    have bl2 : b ≠ l2 := fun h => by subst h; omega
    have bl3 : b ≠ l3 := fun h => by subst h; omega
    have ql1 : q ≠ l1 := fun h => by subst h; omega
    have ql2 : q ≠ l2 := fun h => by subst h; omega
    have ql3 : q ≠ l3 := fun h => by subst h; omega
    have i1 := inter_single hlin hl1 hb bl1.symm xl1 hx
    have i2 := inter_single hlin hl2 hb bl2.symm xl2 hx
    have i3 := inter_single hlin hl3 hb bl3.symm xl3 hx
    have hD : E19C.Dset 5 4096 4096 4096 (L.filter fun A => 3 ≤ A.card) :=
      E19C.Dset_of L b only (fun _ _ S _ => big S) (fun S _ => big S)
        (fun T _ => E19C.card_le_n (by norm_num) T)
    refine E19C.solveW (by norm_num) (by norm_num) chk_b1bpre chk_b1bstart chk_b1bT L hsize hlin
      b hb hcard (by norm_num) rest hD [q, l1, l2, l3] rfl (by norm_num) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl <;> assumption
    · simp [List.nodup_cons, qb.symm, bl1, bl2, bl3, ql1, ql2, ql3, ne12, ne13, ne23]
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
        show l3.card = 3 ∧ l3 ∩ b = l1 ∩ b
        rw [i1, i3]; exact ⟨cl3, rfl⟩
