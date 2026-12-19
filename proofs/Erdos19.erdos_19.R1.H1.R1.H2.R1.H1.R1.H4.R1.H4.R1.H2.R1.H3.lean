import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, a point of `b` on at least three 3-point lines, no 3-point line missing `b`, and at most three points of `b` on two or more 3-point lines, has a proper colouring of its intersecting lines with 12 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563-570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` and `E19C` implement packed Braun-tree catalogs restricted by Dset.
Here: witness lines `[q, l1, l2, l3]` (`codes = [4, 0, 12, 12]`, `Dset 6 4096 0 3 2`); each row is checked by `decide +kernel`.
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

private abbrev c2h3N := E19B.Tree.node

private abbrev c2h3Z := E19B.Tree.leaf

private abbrev c2h3U := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def c2h3TLLLLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3a333ab0833ba32a2ba918909a18142d59cb0093c80b002350a1b89769ae6118051030a1050c08a229104604063cc03404b) c2h3Z)
 (c2h3U 0x10d895c5d894c1c915549844d010d0d6ae0185c9af9808229b13d8c53cc111325849a10b76c2123809251181006d40a808124bc30804a06a) c2h3Z)
 (c2h3U 0x301431bc32a3203ba91ba8b220190a990da1d430903aa80403318a2b076545324191748a0c32468e482a0dc2c9692452c08535924b9a8c01650c84321578ab604e80e076e482d52a0a2c14684edda1081530824bc8d14031da29e00d02a781964b5540017809743085030c80a2085028812c149) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xea0c22c268cc6a86480a8462ac5811403024d68a043802502221160c20b008c00c) c2h3Z)
 (c2h3U 0x765314654776638750351422140234a60391b82792c41b1206e4834d7254830ea01c551a4a45904b9b0a2d854146e205162093b745a92821ab12e654d6811e4432ac5e08e595246084d31a58bac8446a105a801945b7328e208ba014051110490229088468307e009402c12b) c2h3Z))
 (c2h3U 0x50dd59a15d591dc0c1621584090c88d059d46a4c9020c2a50313d4a081c598e48451b2349670a2fc88642eb34c11685b9108e12a6dc4158bda208dd298343ca16b403b012489a63731a540ec6960b4304630904ace581d2168c58c25842cb1398a16d142179a38640b5314095e3118104500a40c2421241120e8169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x80eca2c4c0ae8ae624c248a0867881121019006c14a409027004ea22421210c00c) c2h3Z)
 (c2h3U 0x55d990c1e0dd59045cd5480950590c98626d0d69c225e04298a304c5bd42dc04a549b382710890c40d6a0324e8710818058d2962c41e624a1442958d3c9a3335406284765a1b9368808d481346a209806084342900a206801a0ea) c2h3Z)
 (c2h3U 0x4ce8eac2ea60cc48c66a2842860a16a2ce91526d7a48229d18a4056daec880192428b4dbb5c12895b823041766b6213809501091006c30b046084441ea01c08a) (c2h3N c2h3Z
 (c2h3U 0x4a2eec4806a6ac08ac0662a8c284530d6f4082a52d3080e18126c5c9659430194d2b5b8a046f5200ba641853798d61c1317028c109088848224824642880b004a08b) c2h3Z)))
 (c2h3U 0x30a3b011a934130298aa0bbaa9a10a184214b881b2d0cd4908249713056a19a911084f2206cb4335142091e44c15a866a2448a195d43b00cc4147b821a935601a2824f1643472ca0345032504cae299c0662051ca93da35080d028839572b46a101a04914c7301642a834c828d649ed90680680c81acb95b20d00d0150a369802b5141a6229803409205070e404222121ce1c8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x30741637547644636542505612312764a23509b890e503809601181076c20a4091088444828a12802b) c2h3Z)
 (c2h3U 0x6caeca4c0480ae08a26cc022a866484ca56730f4290385089920284d5e6088834ac0b2583993ee04a2b0693a1785810065d072508888304a04483201c011802a08a) c2h3Z)
 (c2h3U 0x342338129b081b92bb438b2a00a99a2111bc22c93050a118687b45a9138203df0c1404836b26f07b61205ed81660928eec143c55a90b01a2ce2245b2061349a759a44252a86370c14ae41b2d60a90d9e414803202b4c1509bda2e0619b680a527414f60980d426856b308f00e2891ed640c59548163d158a2b481acd01a8125a06934b59e01da2b5049808446104a03402841121c9) (c2h3N c2h3Z
 (c2h3U 0x6caf02c0ceaeae6c8080a428642461052ac756292de018245a8d1ec9668c0292cc1a0d5834d2105684120ba39798404d4213d0c40a048a881248241810606203408b) c2h3Z))
 (c2h3U 0xeec642ae4ae62ce2c4a080462c868b2c962654a0e6e4941c2d61284a58c110a5404a13b1a8a07206946b132a5073722a0f60b094252c608452822509d8d45038835109c82c3a595e094421b63a97803fa10df030590248c483019008a062016109) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x11c41550949959c944d8d04c092c4e5c98116290580218314c0bad51fa402b58a396074a3a8a1901049023014c04a4081855042838e23006406c) c2h3Z)
 (c2h3U 0xaecaac8c9066a0ceca4682860244260b68550d315816040d6d0a2a5a2b02a59248430abd459019b42908651a78b202d821403205058c08a109c672041420a08a) c2h3Z)
 (c2h3U 0x22bc1abb0b24383239b32899010a1929d2b0c3905cb83e002b3a945061870540806b375024e8e859001e299650ec58e300ad4c31589ba36848129783b1406a740490471694a0ce2e7491105e2c94daa587104a5b850931caae520587304b619256e8113381023014a7852044420610c0c20a414a) (c2h3N c2h3Z
 (c2h3U 0xaec9020cae8ccec20a406284a8466b008436d3473d0c80ad0184e15e66309259b13cd420850510c513687b9a409f6119411386d008b084480a48842216005202c08b) c2h3Z))))
 (c2h3U 0x1d8614588d5d608d582011d9d618d08090c526de00698d447e421d04bc5b0a9085c806a32504b19711d809296f0034c6a23ea128c25e2d854842d40531928258cb88ea048592416b07311aa10070b2d748e223140a2a41c4d6d8845a424d38c5a2b1187f4825892416b07311a610610b2d748e2230c0aa241c4d6d884594254b8c5a2b1187f28221b9854306a11428486552e16ac22243115229e42d88442061193a05c354a888085541806ba3790ea107203091044ce232024815003c268) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3280bb2ab3a31b21aa2190919082bc4abb219558d17700ab52137689094cc034a722d0856f4494410629a4dd6ca88a092d18cb24593d123081486a973b52a224198815012410329108484a044438e1600d00cb) c2h3Z)
 (c2h3U 0x3a0a932ba13080813b010a299aa1958834d23a9bd58482b10964a7357ab0611620d348ea6f551222c425929cd5eaa181810c55b4babd904c3021a86b9577b2069f084a24542842422301c012411200e0ca) c2h3Z)
 (c2h3U 0xf0eacc4ca04c8a8ec6e0862a0a486426275620b2d0e8548905cae841a550cde108b24dc392d18a2e04c649b87253a145c09410b226496ce9a411421644c91add34821a5bb41c95282b00254b7683925a05600472486e2156d0a08072490dc429ae14100d053918a35ac29c0150a7231465b8538027d0d281060a208c08126503021a0189) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc8c6aa8062ec24a680c26a485a015010a10450189ca64049442231020612407000d) c2h3Z)
 (c2h3U 0x32832a1b1baa0b33b809920211a8911d420bb04aca4904294a10736b5967088ae116752843221060d81c50a96e256a05140dcd2b1a04b10588390526b74194c055c01111061006bc261048444842212c01a0cb) c2h3Z))
 (c2h3U 0x6184062402786835477654575321430126480b3a97512ed120c9016734ea25da2216c085a6290cc84412131d3da8849978114263a75b10932f012152ca36e8467308c02a5945ed08ce61145c548aa193b1ca2223a260b58479348422744c170a8f2690824126186dd48ce0058024c30bda919c00a8b9a07654281378145a01481048d088c08062bc2421821a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xce2ce6aa680c0a88426c04a8625811481225048c04bc282861050842209805400c) c2h3Z)
 (c2h3U 0x22b3bb281a8a33a9b832201a119090aa851b38cdc23fc608912b408a3577fa6104ca806f1572fb8c0a0add4c06a517b90355a9049c3b0c1d0a2431927a5086894071a4b5010a10148244c04223201980860ca) c2h3Z)
 (c2h3U 0x124033c18b3832311aba282898a912193a318c845d37e610247361098ab6fca11504e60c2936c589828a0dc0592e58b0d0439a80a155cae40a183705124a9b5c80c560f1810709048828485102a01280980ca) (c2h3N c2h3Z
 (c2h3U 0x4057656187467657463210231453263a9720b8459518804c94f2217073e301149ce90601a675c033c8b2d145a1cd2540a340798b21697c681421241110c5650830422a1821600c80a40ab) c2h3Z)))
 (c2h3U 0x4754675765026053634542712313204578032a9b14263808af0065523684c700886420d6da9c9782610c841add3392f04a491038b56a725e0689220716b4ce4bc0c855821d0eae49580e0ab043a1dd492b01a28975310ba6260033451121082aa091084270e1c0128) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x9559959d55c600845818d108c4d0811609d8ea6e8683c25d4c2b010bcf90703b9a85062719f20d0937500ace433e41600ca619ed16a878188149c3db2d250f02a09328b67a45a1e03988f421211140c10a409207804482241120eb) c2h3Z)
 (c2h3U 0x238a82bbb01a29b2ba32bb1181089219c83adb4210b0ca0227548093a6185b0616924b50e6c30d2089ca610ee9841f90b00415b5239acc331283607589ba2183c219a01089012d4a8144b030422208602c0ca) c2h3Z)
 (c2h3U 0xe64c8240ec468eacec0826a4a8264070d742ea8c2b00416e24d19c6980c10954da83a09b309403698a245170b5f824362cc80b008608185121a01480d408a08a) (c2h3N c2h3Z
 (c2h3U 0x7657064534621323051421654310a428736959c680bc01197060a308446c050842420c0a805802b) c2h3Z))
 (c2h3U 0x1a10d4809d51cd160595c21905c4d0088c4c96192429d246101bad230d841247c0251a0623b87934d2110ce122a685490e0a52e60855e8192bc141dba2b40d4825682118475b96023493022285746d00b258202d8ae851e40e12ac054851b215c2ba54803170546b29834a6412861362b44f0650430492569dae01290162c3b5248859a510294b39a6817054a0017409180a8291082876410a0b008c1e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x7564647565567102023415134230843a2b6197a445052051f0c10b0088484882268242821810a01602c) c2h3Z)
 (c2h3U 0x673574536620106747015125343424096b8a13528fd0902e8d21671451f4c22c564922981e3e1812302c91bdc54741182ba019638548e00b1d6120288281c4883082c018411204a0260ab) c2h3Z)
 (c2h3U 0x644a0ceca882ae6300cee2ac8866404403486b30ceee521080528d6619ddca22010d21ac4bb3b92880214a358976772490f360642d4a8d302a25ec0c869915a60523cd9810b52a34c06897b3021a6456980c9c2124101500aa108446084423a603810a) (c2h3N c2h3Z
 (c2h3U 0x74605260365714746330452116352671b3208495912d01841497221108a108226481421300e002c02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLLLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x343774546561467600502124152338a1297b46308d60538115c9022a609048824142842180b000e02b) c2h3Z)
 (c2h3U 0x8468a8468e2cac42a6c4ca083c01205189050a909048487620c401e00a) c2h3Z)
 (c2h3U 0x11b432843a0a9223ab1b2a8a18831903c31a89524aa4e0021847a5b0393e381105626e14cb2abd8829255c1a0cad573013b2c98c015598346004219863ba53fe815241087028a029087b020c06405a0c9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x33828ab1392b3b2a19008a99a121c4b53958a2d1c980389a6271b54a39281c0101300ca669806185024841481140b008a04c) c2h3Z)
 (c2h3U 0xeae42ac68608ceb04c0c624a82864f344d06a169284a22d5904ca42a24c140c20359ac90bca422828175304b9a8c6115c2d281140a129803202440c80b008606208b) c2h3Z))
 (c2h3U 0xc4eae48684a2cec0a6cc8626a20492b6f08c65406df80292c0da5461cdce0818c382d4b159b4a0806325479a8135521073162e548c06ce06106c0d95ea60bf1442340dc8511a9831885640192873b2ae151105083048a089028946661a801a109) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xea68c6c4a2c80c28ca2468460b425209180e009408228185024483202d610c00c) c2h3Z)
 (c2h3U 0x60558631274745867472013240325160397245b81a6431210c769442f2b0e92825d6c090d862002421b0d5a3c902c402a0381b549a26085e509805411089042ea23041120c407800e0aa) c2h3Z)
 (c2h3U 0x170618457037547153468042332521679b215468a05a8882852c0f66b50c309810a582dcd6a1861280a983cc5d123740a21530789ba246e81254b016c6e522db4190e1d86552c09a5830d2c059b3948b6d05438761594b026960a3a71409181006d0080c60441230a09412a) (c2h3N c2h3Z
 (c2h3U 0x14dd19d0dc054dd8988498950c541054aa6cdd8227b409398a30412cdcc9602934a5271b06964425849411280b008a06404882222181d612806b) c2h3Z)))
 (c2h3U 0x652754865407614863276385507430212311062378ba59220522e616a529430488a40c28a15065ec90940883193c5d2c9102517305b294a182444a061504a832f6484906c61501e89a463918ca8a1d8153b12023085621b0379423e442f4608d2a5023a4640c0905a6a15c6a8c43d1a034a9408e91503021469a8571aa290770208ca52e1e04489e629406cd88f048b4048dba511919089279a8501b3623c0a2d00336e94464641242d1948e85e48e818cbb19580c52918029a70431b982513e0278036011cd030c14a4082820a2a8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x32babab33a830922a38820991921b52cba418d904e8c40023857619a48cf0a1407358c4092081280c6205802820c406204b) c2h3Z)
 (c2h3U 0xd410c5959ccd591d95c14990410848e1c852c1a68e0fc049845a3148bac1844237ba605894184a80cd0486b20f7508d014c1e2d098569f9082aa50813cdb441d0c2b1984605a7262602d841481205108f304484060e20980540ea) c2h3Z)
 (c2h3U 0xa486cec0ea48c0ae62ce006248826a57006a5294e2bb30102a0ad1d46597bc44251abd894b02f6884a1659483b705d702446f2d0b6148bd4620165060deda97a0c22d9883453a12f30c88a7136b42095e41896c2a049408a081250443812205400e10a) (c2h3N c2h3Z
 (c2h3U 0x46c2ca8e60c08aece408aa2448627660944af1233709116e0de5a8906570914a89bd813254db11821ab6594037972215d25209042a8081a4503021901480e008608b) c2h3Z))
 (c2h3U 0x41bb092b228939320980002a1909aa1085d2bb24c211824310b5a946784228902616ec934b084484acde859422490c8a421bd30cc0292191244b7a8916502432225f030848604181a81540c203200e0c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe82c68c6acea0e86a4208a424c78056010a101add0a0882240c30424223006800c) c2h3Z)
 (c2h3U 0x68757831651044358657640524233126a54739018b80380268a0f25143718600de615acc4291e8340d358844ab993ca68059a3b6071427889037472a0c50831350269040d661ac9dc1408dc4b29183d3e024106349187b528ba017441398a4088482843040c22216404a12a) c2h3Z)
 (c2h3U 0x1c5941620d18551d9cc60108c148d048dc21952c4a56a42208493a1dc533a784261879530a2b65d049122d744e60ae9a089861e4d428ad9740a448b5953982ba68124b76a10239574a188a27714e408ce9029144ee1e88119d204a0b044939a2db770251608972345b6ee02ba01501012cf090280c60840631428216a) (c2h3N c2h3Z
 (c2h3U 0x340bb8a2a8bb3202b3811a2109929c01adba3154c718484379028a51b9fb0888030e52b74d35918096c251cea0682a220cc10252bb5c802607516943b0a8a02489d23044a1041434028222c18411807004a0cb) c2h3Z))))
 (c2h3U 0x4c8eca2e6286ae12e30c10ca8c4a26046844ce9472316a2c308189d28e462d4585100855c939c328a68284856b1a9230128a414a0e2530c68315188dec250859683da305d1cab042108c44447843b621950186884b314ec204962e908a115ac6a48c04a1902d03894c31a0c526273b0942165a0f64c15672ac108423109121d0ed886540619214ac53b081258ba222a92106354781360e575224f0c6a02001c2e99161c8e40498355d48b39a01287306832475981a6b1840a974250e8b26030414ae8095d920c46002510b8251c2b48b703232805a94b7116805522110d082d3238021820604a308) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x7014503246467265366231501432595a27186b03955501803209084c28b006561901481220e008a02b) c2h3Z)
 (c2h3U 0x8d06e6c6ac8aece610e2aa4208448622e409672ad0ffe8405c20dae895200c092b9cb085a1440421803825ba16497e63214ad3663048efa42499c56d208e4170814acc05ba319540301a362a704b598690033841211182e0e9108a05400c409806810a) c2h3Z)
 (c2h3U 0x42a02a39b2333b2ba2982909809a11409a815325babcc2071b8654230958314126c9162a04eaf50a24d2169c086d5f20a02310d4bd9aac0068678104b395a57e0a928103500ad866483202121180620c9) (c2h3N c2h3Z
 (c2h3U 0x67631456835470066401525243132a768312054b988d0093430f6c60b30d2049d8e005652e59a22329dd410a04cbf290695ba18240397e1438756031804c04183102a024810c09202a0ab) c2h3Z))
 (c2h3U 0x2c608f0c4d00b0ea48c6b02ca40686824e8c540270b2656211d18a804d624cac413d82b1cd10c1eb8588b129a037643bf0a100a5348ce367c6132014a69185ecf8c255b9c084a3511e0844b7381094a623c10847648ca210f454a0602a24dd14858bc40605449ba289317880a8074316a5b93ee14900e862d56b27dc2896de85200c98f402c125483c0a9b1ed04c24a907813563da095c01240a2e9808506105204c2112209) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa40a20c88a6ace6c2064824c68b80518107ac209088826064903202c01440a400c) c2h3Z)
 (c2h3U 0x3b223282b11abb11b901b2908a21d952c81a3c33cc520b2a95304876798a2181f6011210c0d804703082841420a204a) c2h3Z)
 (c2h3U 0x4573075606356146747452021341325415630a89275eda0034690af2164e5f010612d42a58ddc9944514318c82bdae3142b738510296a6542071050f2c0298084464042c3202181480aa) (c2h3N c2h3Z
 (c2h3U 0xe62c06c6ecae4a602e4088a6a284d48b26436f0d3ee061ca0e85815267aa22132b9a50844cfd05887a504193269860a9a014c7108c1090282460831422216001a08b) c2h3Z)))
 (c2h3U 0xe408c6ace4ecaec04c86aa28a6204286f42469316ca317401e884d225ad462e400c02995a4d30f99011850324ba961f310282a5735006c3b04486891ae0e55c89081a092dcc51830ec08c1a426b3859722410b0c1029014c7288c780248144108) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xaee46aa2688a0c0462802c846ad2051410a9012f2281449044411808607004a00c) c2h3Z)
 (c2h3U 0x191891dd00855899d50c40554cc91ce8812d8625f6b804312a3cd1d8bcd62060172ab39587664619014112c682c81258040a23015812206a) c2h3Z)
 (c2h3U 0x6e8c46c104ee60c6a2a8c0a828a2464a80556f12c6cba841e10804d5ae99d942159a40c82b533a2811b20845a793672428a52157068ecce0845856a1cac0e5900308bdc930421d32f054b8491357a2066a0a3a0f141090c8064041433018406405810a) (c2h3N c2h3Z
 (c2h3U 0x418b2bba29b382a3430122191188abd1b12c25884bec403869a2b04579c2cc094c24b6f2113299010209e4594ea53b103dc3180aa154e0260a5697b018439d60c570d051022a109028242822601b004a0160cb) c2h3Z))
 (c2h3U 0x6587140306585127542316542341067233b8a76251044d748016c8264b530a1a841c12da4a294542d009421d0cdbb014e84814a23b970584cb0884942730ea16902109a9526c60c9cdfc0c1b3ad0c85c2253805b24806a9135508c808c550e02b66a0d11118e5e80ad45412210d82bc9354222026024a869b571044c0c5a0114092085271c2a01820680261a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1aa3832b3b21b3889020999292a2543ac8901b51d888a4857921063a3b0a1207048f888604502301441220c209402c01a04c) c2h3Z)
 (c2h3U 0xaac08e8c6e6aa4e20c208644a62c8a864d016f432350920250c55eada3310c1d230b942d847f20c425ba63907191001dc8132b0508248125044422902440e008608b) c2h3Z)
 (c2h3U 0x1c9440c85da195e0d159d04d588d009e80e189146de4580532cbd99040bcba01b459a801627726a1095012e4ac62cf0c2049419e4e9216a905293d1b0c85c3c410c897ab21530677401d8050c9030c809408285084603a60520ea) (c2h3N c2h3Z
 (c2h3U 0x546316706575665340013423542124ab095316729409417a1048a1088882244440a24220c1160d002b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLLL : E19B.Tree :=
  c2h3N c2h3TLLLLL (c2h3U 0x42392b39b0a2b29b92028a3b300443811891a1943d8cb22d05a990542317a69b80b330152826eb040c1424426281d904ec82148254938435a2885389076492a0381b09f04974d00a8f2641260621eea550c804204060143d8cb22d05a590042317a69b80b2b0172826eb040c1414416281d904ec8212821c938435a2885349056492a0381b09e84834d00a8f2641250619eea550c804202061043d8cb22d05a390402317a69b80b270136826eb040c140c421681d904ec82118249938435a2885329065492a0381b09e44942d00a8f264124861daea550c8042010643909ada35002211298614072b3503820dc862c021215410a0a8062347) c2h3TLLLLR

set_option maxRecDepth 100000 in
private def c2h3TLLLRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6478513674366627723254151034a7432b9506194b881241108c10a0890486054048c3b205404a02b) c2h3Z)
 (c2h3U 0xaee4caae4c0242eca80c482666a8c5694ae2126c10a222c91685c24d820c80349d8a3ad435909129631b745a86b2113e071410989808684a025010c0c403408a) c2h3Z)
 (c2h3U 0x195cd05d60ca01195195811cc0491854c9e46961acc09117001b5138ca845aa7a80620354781a94d94092d0f4364608a160a150acea25c1949c0641b2b854958a2860283529a64b71296608ea3709240d4a98b00dc206d5a4a95294109bdd4134a8265244374850ba1623122192a6b4089082846041213010a04c169) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa6c42eae02c42c6026ac8848a65e0d1830309208908425104222a02121480c400c) c2h3Z)
 (c2h3U 0x20536776417436504714306352521870b5621a348c9c000530cf6742b23f012d20184de8a6385203ad10421db4c8e84448a0961573b922829225140a409966025204444183080e004a0ab) c2h3Z))
 (c2h3U 0xe200c48ecae64e8a1068cceaa86462205136b42804ce58a09226d6904099cb140a2c81d2140bb19e6205903a24817633cc2070ac420f356681806891a15e40c4b2212512343ac818964414b5a821096432b680a09142d664ae66098012286d8c95ccc1283950c82a1b599706872a1950436b32e0b1901601083014a10884518366288189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc62808ea08a8cc604462a28ac65257108c40a8090280c6285044901c01300a400c) c2h3Z)
 (c2h3U 0xf2f0ace68ec6ca82c0e6a04a4822864772cb50482104e1822e51a9c944209a50513db40ca01b8c1225276b8194307182420f4ca5282711442a2de958a5060e2883425bb1409ca842802aab726813905850053e3110300c88480a4063881240a206810a) c2h3Z)
 (c2h3U 0x106a8f0c4aaceece6c820860a24248616a4712ec34d9d90060159e692cdb1b100429351a0dcb6924245297ab16086c04476906c3214e4d4088862ca56900d96f910b83295a49c535d20b5480b293a766a641411564ac692ec2c82428a14e45d91b4081c13d29c830db4402317a82b460936860178035012f100c92481860818214802a18a) (c2h3N c2h3Z
 (c2h3U 0x101c59c81909958d4d14c98c550048c929add64425b601520c129c83b4c582262ab14758309e6305601109090c40a109028a058043e2c816006b) c2h3Z)))
 (c2h3U 0x1b0a9233920143aa1ac03cb333a80a9a099249c3d302d8913c823a092465b7120d900540c2b316863db00a50e1e81ad4489d425184922b3d8906a80a20615894b31ed4088e4d6150632402211d09ac2284e4804414233815d1c88d44c046a719283b519492522764a094f04112418a6c50c21e86f244120b2c3cd018f0412486702ab9311a85804d362806f14378a41929c660acd4651460c9d92a03d4104288421658970a31e0418b5620e4d2703a424a96c41d88e607484603891dc24d308d08570123b48a9611a1072b2c42a0860434008c0680542c8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa1919455d61d89811544c0d1088c44da4902de2a8ac02c958d41ab834f805437b685a90429ca0398113210c0c66a0898061028214811209406b) c2h3Z)
 (c2h3U 0x7641508836545626532673240521314b56038794a27d94881471648cb2f06290191e628ed449c5d1035d298813ca417904b40819675a382d0880c70e37524905610616ca5d0d841b7c10a3c34d009d9414244713b294568082640d811024c20bc480a61050222207801612a) c2h3Z)
 (c2h3U 0x8e0e30ae0c8a6508c4b0e084c46a62272ea0d64914b60980e5d42d892296c1281aa0c54bd902d70a2354189a7b205ae125410f6c6432ab5819005ace15289d6a830d043d9b10caad6054016b3584a275aa0a3a71409181006c0280c60451030a09410a) (c2h3N c2h3Z
 (c2h3U 0x70176573635504677634520121423203a196874b92b28084d0e072a37364a06a55c04918ee6c120ac8420d953b4d71419032741a68b9ac10b901411061006e4c8323101c01240a80940ab) c2h3Z))
 (c2h3U 0x18981509dd0dd895458dd454d0c4900294ca2e5c5101b10052995c4b8a203610620a5749831308a40c414a8f30626114420aa6c414dd0ae8e0528c9da143820b1a0a51934b28704163218854112031089106085062140fa0e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3647573704565162561413024320a146752b89a42909881421209141014e108244ce3022a019003802c) c2h3Z)
 (c2h3U 0x3506714566740613571862410253432a9b026753848bb8412168f42c46b1553806e8ca41e1520e2601bc315d28c843d4a0a6b2579438088c8c08e6d172b440f4838485224d9ec29d8060a59d2cc0903bb60a1206584791ba7780c3281109016e2a5103042500b008c06412a) c2h3Z)
 (c2h3U 0x66ca8e6ca8ca246a0024ac804286f2907416ac2c250325d228ec1945849095b4124a83d0b5d0926b829405a716ba119821411203085048dc22a825403200e08a) (c2h3N c2h3Z
 (c2h3U 0x195501c5a095c85d0cd00d88c5095a8095c524e1a5c0a24280d11a3cdd021143691045b2a79a021981150f2410a0a029808644c043009405206b) c2h3Z))))
 (c2h3U 0xe6acca28a210c4eca05090e6c2a482048664eb1492c7622c28409d6291a4ec45850443d49810db20af4c0b9408a7612315c88530ceb626480230852619d6cc490046106500a1abdc130ad0d0a01435b782615a190805674b0e2c2b0159dac64ca81603e02a2d98cd3a3010ab052402b3a8571615809ced6327440b01f01316cc6691d8085582559b4d290c020aa0470947ab653180e808af3680264d142a410c10d6685ed885400b021acd38db10a800e0a6b984317214e00f809281144a726045024c0308288) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x9d8419cd19cd5899154d0409054caad5c18490e268e804da83a543094c4c08052a683b914a2a41550108500ac8896660238025020c1180b006b) c2h3Z)
 (c2h3U 0x751576046537036547657312424023139b7a2081657eec81650a94c6e32fb9811869ec8e4215812123891c4a35583df3105b9a12364877d46098032c103100ca049205561880a402a0aa) c2h3Z)
 (c2h3U 0x748627326167464050436557104533221902187436ba2d30c050a0f43668c95c488500a6dd94e94d8831a8a134c3d829e1052805a7b13644ae1826a82c512e16a782185082e59d68d4d84293c2d9d0cb026704927583b1a9064ce065807730c08a809404844420a8058129) (c2h3N c2h3Z
 (c2h3U 0x1d00d8d54989814059049804d0d5088525428d9e23a6083b44d11a858c9f282019a238574696c04b2071090c0e989404603201820a405403206b) c2h3Z))
 (c2h3U 0xae70028ece85002a4c86a8c24286ac064904163346ac7828412082c6a4d58f0504192544bb0a81dfa01b85327a46093bc86170a64e94c127790a116ca8da5e00d8a0922d951cb3c01b140a5836b7a21093ba520b06d6e54212774a21c0a6ad94e04ee140cabb205d411977212957640ab8232ee415809341084e009804c02ba10c046189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x33bbab201aba2b1a901932209893b01ad44925d1e890297b6a10834a3a51180548125ac40b008908286044222a018c03404c) c2h3Z)
 (c2h3U 0x3433abb29a31b808a823b0190921a12c885b5213ac2e34414312765b89069284336346e50c0afd8522d18d6865c21ef060cc3a8d9a30544d032819a720b6547f6063f210c100a81c4844484122061500a80ca) c2h3Z)
 (c2h3U 0x76037814653756076744550422133216815297b3a0714a08631409724aee2d01619ceac09165bb91103dab1cd10a37e1446950231ab84662284d44b012862ee2448a9c92c4260d96c8250db2811d3a4378045b648579023165a0878417130a100cc809244281c006205812a) (c2h3N c2h3Z
 (c2h3U 0x1e155d841215dd98650414c908d08cca5d16e85a27e0c2422883dd11ccbe150845107ab23997c29090a2e1745272f84c12145c2aca4e5f09454bc21b5810cfa114a97843b60219f4219c091370c0a0494088260258044408c04a0eb) c2h3Z)))
 (c2h3U 0x26710456735677231956504874835412032b9a20546317255445364621508ae3b68809d2c59428e4795015d4902a318b92a92292b310a84571db24048f62ca14723ca4090cac205a69c6645131900adcbd20b48a09ba2076538418310572864af500c50180ad24c95ea018a02814815c1ba0ad13f230638b5927a1027c448c3124f6a61442088a482e0dd05689f898341dac93d0813e124681927b530a210244a870d2e174429c289cca986142d09981c343cd9a8d1013d02c4a91638b2571b60558110890229288c07920a400e2a8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xac0a8e28ceac0c4208462ac86478297150c0c029402822481a010a09807002600c) c2h3Z)
 (c2h3U 0x5811589c1894d1959ddccd490104c4aa146499ecc185c0c290db01cc23c36448b7630259841820680f080432b6c70e0c06e48c185d62a06930351c15a838a43722145a1807b92385a291c01209181006b645084141120aa0580ea) c2h3Z)
 (c2h3U 0xec8a2a90c04cea40e6ace064a28864246f340d68a2c5a4041c5a2ae4d49904281b3c8c5852a32184163a1820459b62ea4084cf1572a60c9940455a1ea42d0d92a20b2c9942038db071284b107a2598663821391d440c2060449040a3802280c806610a) (c2h3N c2h3Z
 (c2h3U 0x72467165366863427153342014527234659b8a09c7a045690e722d411f34019216a4c06de716414db1a1083d2c97c800b39a5468719b920546370a92c4137620a6015ced852a5c2812bd4a35c081cba482941763580b29ce8450c1029012c8082281877040e2881820a412b) c2h3Z))
 (c2h3U 0x640375057335662772317564240312154b9513670a484cac10c406f2b70289ad809968a0502ce51caa05c3a985130ca3e4422a598b613702c846126eb008c3449a88890a945e2e58d348e01c943a530ada680c263509b4a1824ce04784150123d0829226024881480d0129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6a8e0ce82c8ec8a4c242a6a80654110c102aa088908426024a044837418808600c) c2h3Z)
 (c2h3U 0x15c189195d1c051958848c0d8d49045e96024c92e404050b45b9a924d4852280a629b58374904151681121048a3a9805084063040c208c06406b) c2h3Z)
 (c2h3U 0x1c04d99d91d4c555990601094c04908c85ad254c1e9e34c0540593acb20ad3904b394826a50778b1106804ed43730cce031420e5ead099d49820a59451abc83c320c298a01473566ac01b841481006c02ab45442421821280c80ea) (c2h3N c2h3Z
 (c2h3U 0x76356746163403657002435122451ab4865709219460d1f110448a084248846022818214812401e02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLLRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x203943338aa293b23a31881a91a10bc314da5098514a809850a2614b3a2d2103152408c6eb2fe40851daa08d4268ac4449d20db103c51211891723b0a46897c225809083060cd4b008226024282881a010e0cb) c2h3Z)
 (c2h3U 0xa383093133aa12bb09299aa00a1b84db0c12d23d48485034ba961877af050f16ca212694f5a06200ca9d05659e9024984930ada53bd30194b16872a3057aa017c03209104a1098080c6e451830204a0ca) c2h3Z)
 (c2h3U 0x1a0d5cd81951cd50559d4dd804108c8904d0aa6041d94cfc030ab1204d1bda4e4a0516204a973b49c580a1036d4852e98010c1605ad2a49d30012bca9354598a2450139752a6b813448a01bc032f0a048886084443021281140e9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc68e8ca40e0a4cc0426ca4886a39c5420a206405024903082821300a806201e00c) c2h3Z)
 (c2h3U 0x5672316743077565414524306132a967843b52095790007568324d0b26704115c68d8ac26554c01458bca501b4a9940429b385a10694e30340b050c10a048888425e42482301180920ab) c2h3Z))
 (c2h3U 0x1a339bab3ab283b81b10a010a10a29a54dbc010b29aaa10457a19062b32bea10ad29446f7006d08498c6d1e24968bf88549a5ab1083c1c70d059a20138b6438a1258cd300d0060849226215010a0380c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe0c8a4e286cae6c2a0646c8a24994142109e8246105024443042422281a007000c) c2h3Z)
 (c2h3U 0x20b383931a3a2b1902baa29900909a32c254859338bf7d004603582b9a17c9402f62a60d3490c02026dc64e01914a1910898b12d405a3c3f0705a2b08697318600a3181045028c9c84264033020a1481060ca) c2h3Z)
 (c2h3U 0x63723671064307676255405435122418360514ba296051111602c494a72dee21060e9d8ad255bd112245bb2c8951b101284567b9803a161e213712c0f42864c6c2a2a1d41a4ec85bc85235c03a0a91d31a0899720863415b6f010b8c7600c10a089205804223042a003c12a) (c2h3N c2h3Z
 (c2h3U 0x1d194d941155d9d840c48d08084d15ac5c2528e163dc840a984dc53a14bb80ca20519684739eec219030a104485080c7c841222413008606206b) c2h3Z)))
 (c2h3U 0xe86a0d26cf0a860c30cceeaea6842024486a9032156c643c6411506026acd8878c412cb9d5b08410f78055937ba618021ef00728a460ed75048590250940ddaae090b101483db51ac09293203815a9b60721f660852e0d7470a24a4b00e1466ad9c087d9411883d944a5312824131702b89a46250442370c8f2a0542548506da1d2548284a90940ba4982b558fd20581473905a6b1fa4074110e0b3280c284148098054208) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x74653204656236506523443121b2563987410a31301c87049030a2094081846028825419012a02b) c2h3Z)
 (c2h3U 0x3a4328331a8b81b3293928812189b925b8b1d42ca042d8c0395ab60821762ed00c32a74480f70983068d4901c66da108343c85a45310ac2f0497201596a4b3830033811646a8086080a4a83202181481140ca) c2h3Z)
 (c2h3U 0x2647246244657185630541531320483ba25169602a80cb487712024bf14422dce44169897f28243d302c90da305460427135b680a6088498054b9301042d0081260225416010e0aa) (c2h3N c2h3Z
 (c2h3U 0x8ce2e6ca8eae68e0c00a642c248470af6d52640337e088842562dd18e6b908d88293b549c4c211114926a380579c0145791028a409028a481844820c0c207001608b) c2h3Z))
 (c2h3U 0x5194d5c1e0d594a1d50600800d1888d06c820d15c6991ee20451d8922b4ba2ec02312608ab45947ca809014d2af6468b14090541ea4dae0a8a281c04a5ad0b3a3d26040523b79a61478482b04f23674c88ec582d26885c158d1d0a0bdd01934a8a22012892504a8736b3460e1729042c1094080a18409804c036169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8cc82aa6c0ea0ec642a04826c858213010c9014d4641825022420a1901280a200c) c2h3Z)
 (c2h3U 0x1d948d95c494c2191dd04c1048d9499006e94e5ca375805bd482130c2c7032075830142a968da6030c1027018db080c30828414408a06805206b) c2h3Z)
 (c2h3U 0x102ad02e68ace68ac20ce004a4862847442170d26eae960306d0c1a8a255d3a142db3940a1cd3b412c57049b218a376425128f570a6042cec4920aae440d1d9d48865b94c51b2a036f1055b76281439a768158ae813643146ec82a2529ee14c0859d852415d4881a3b3a908cb7928a365406de10bf810450228288064424340e009208c18a) (c2h3N c2h3Z
 (c2h3U 0x310b890ac3392b002a19a11a0aa31d5c4b88150a2c0568249a7310a18381e1306090488824422814a1300d00a601c04b) c2h3Z))))
 (c2h3U 0xc0e650ae4668e06cac8e24aca282840752c602f6b0432f10aa58c05ed4a065e20c842a11b5d0897c0290854236b1a12f802ce837006b5226e1208d9ed06a25462c2111b3da0d42c8c5841519a762b04314a888e375246ac902b1109c6ea48d5a1056220b2593d4a8c00ca11264b27a95108194223441209120c30a4078015e0e0188) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6563050563727561242031453246184172b56a3992e4438212d5102c80b0080660851042422216802b) c2h3Z)
 (c2h3U 0x6737037566747405651260152441233846ba9017327c4610550c82616b2ff41a0ca250696c1d79019305bcd1209ac0c02ab512a68937081601d933241084c40a085044a83802061480aa) c2h3Z)
 (c2h3U 0x1d0819e159c8412115985c55854c0d088c1852e0ea49d65421384a18955b42c38223607b45a28159100c6b0e936d40486942a894d811ee2500a840bd04b5ac121d050201b9576a843404814f69002d2546b10700692418d5e09658c092dd1c3b4822bd14a916a057b3824fc2910c469374a209305091a2cc2454a9148913d2b09025c1a8d04a14936ba028550601dd012210128ea6084304061501241e9) (c2h3N c2h3Z
 (c2h3U 0x28ba0323b2bb1b2a1a19011b0a909bd029458ca4c920521b40569873998225881421209156c04a409087800c80a203804b) c2h3Z))
 (c2h3U 0x239b2830bc30b0ba9833a4229289902118b05a953a1c9d3d0016ab20589343c38082d5640b07287870092ae44c81960a428851043389da29c3484a20867134b53869049402c6b0f645b505128058d62dc8b6a0943a809db54920015084072359b6a4020a9080e46b2d74804148a58062e950ce781c4d102343a899f40349a2046871533e80654211110c2c4089061e5803401221c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xae0846c20c8ca6cc620a82a6845a01105052dc88228144243102822600b000e00c) c2h3Z)
 (c2h3U 0x13313182aa03aaa39b2a0989a1013a40acdd301455206384195b6a028aa215803421289110c50a209086021e603804a) c2h3Z)
 (c2h3U 0x527663736640674515042351142316932ba58706c311166a330f40c8e46028c6949826dd1ac05412da083d341b05098a319b6582477340958e3408e1090450244438820602c01a0aa) (c2h3N c2h3Z
 (c2h3U 0xce2806acc8e2c6eaec4a60268a4488372aec74053ca4124d149a2841e6dc01aa39480c535d030a1961732b845aa04047441181030f248d080a48241821208c06808b) c2h3Z)))
 (c2h3U 0x68a2c4ce842a0e6ecc4c008a64a286d6e4a34071255e500ec49e429618b0428592881d34ba15f8124b7251a03892aea809624f214b0c58114209440e9a5d0afa090dbb202c54995e0d0052487a9b632ba125d0a6044904603502220cc038016109) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa8ecc06e08a26ca0648226c448b353024c409208946085804222a010c08a03800c) c2h3Z)
 (c2h3U 0xecc6eae68e02caca0a48c0a68482426e562c126b14c9892029e1aca5146208c10c4dd21ba814400a239805ab71468120a39396010c088450244842428825200e08a) c2h3Z)
 (c2h3U 0x1d4d8c995d04155da11c1404918c4d092e4549e98e1a5500d9932502c8c3226047416a528b30658c0231740cf2a46d3d180e5e915804ada721155918cb203c34d0683a4196b5287698055b310486045404a028818606202c01a0ea) (c2h3N c2h3Z
 (c2h3U 0x1d85c0d2159e0d1559948d049004c9c4aa615acd25f3103b244d19580c636102804a659b1798294042c72b708e12a5241896e405d22a34a12510ab3dcc204eb3108401327b5a69d83218114032050c1028a8080659c2520a20640eb) c2h3Z))
 (c2h3U 0x1068aca6eb2e682060e88caca2c44842068f6210ac472a56a00da4569c22d11651000933d9cc25256a04b702946318a508c4030c72144af69f982061ce429896d3b3024ad3858b1a11b2340549321a608752661172c6b04820e908c1005d96e2a509431408b4528121cd9c2241493a026b7185142318a1205012b008064242421dc02a189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe906a8028cc86ca2a464c80a427851501084e0092088849046e2c021818211400c) c2h3Z)
 (c2h3U 0x26eac0ceca8c8e6ac0048264a6842ca62552f09723a01a4e92e1d94823114431c24d8d28149010689021a53647910017ab1102c089446024844601880c205802a08b) c2h3Z)
 (c2h3U 0x34765817208783766541406451532230b1678a239579981942f68ac6530f2b020ae5c060d591a060254a1c3b0d813678142061874ba597710188c366e5152ad7d130c6c25d92295e3a244b3d2818da12de444538097a46126c4858ce631340568f2d0a00a8ee59c561a2a124a8b3d40195bb904c641a978025b76a0597c0c20a0490241623020a10c0a20641aa) (c2h3N c2h3Z
 (c2h3U 0x43572064563156507616235024431807349652a192a01d829090c109048827c82221120a407004602b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLLR : E19B.Tree :=
  c2h3N c2h3TLLLRL (c2h3U 0x4b29ab8a33b1a0aaa3013a40c0342b8091a193b21d010cc583f84610432956a8b05d088206852cb1560ba109daea0550c801d4032d38321cc10846542a8142b650390d4a80720ceb451681b1409681d924ca0423262542095ab18486a4c03960752ab840d8908f4ca9730420185118592d40a60dc28a220b5a28491c38514426ba9784321508e80d4ae0c873042118d0a2850ad940e4351a049833ad145a06c302a507649328108c589148256ac6121a8b024d81d4aae103614253b2a5cc108061246614b50298370a2488c368a12470e14490adaa5e10c85423903329d4a3d9008381522164038a7950d62a06412294f0ca18c5221c9182a454c3288919480a3d3428630d065a394b7021070198428c07512ea1ac3221d09826944c328463b1c8592a4504f05276930b5284a09e099c713022481440c202a016447) c2h3TLLLRR

set_option maxRecDepth 100000 in
private def c2h3TLLL : E19B.Tree :=
  c2h3N c2h3TLLLL (c2h3U 0x411b380c33822b3ab9b123a830c2a42081919458bb1252c9825912b96321480a504922042f5300a96c08e40a2dc5892964c12c495c9b10a405282489021a798054b604710516ec2494b2609614ae4c985202941242810d4bc02a5b0238420b98746132a04500c281746f0d2a084c82d06a49c1a14101840a5851bc34a8212a0b4a19270685040510297406f0d2a084982d2a449c1a14101242c3549d883a01f130b7532a6148003c2240570ec95226074429629a4ec41d00f8585b9a9530a4001e092028b764a91303a114b152c7620e807c1c2dcc969852000f0290143db2548981d04a5ba9827046303801dc01052b8a844830428406347) c2h3TLLLR

set_option maxRecDepth 100000 in
private def c2h3TLLRLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x37657647164050653615420224331567432098ba8f0981807109091060e585022841441300c20a802b) c2h3Z)
 (c2h3U 0xe4a28c8c4eac4ce0aa0a6246868342410ceb672f360a052195ce4aadac4108928455cb21bb4128340b78a25615fc059728c80a029408344444121900e008e08a) c2h3Z)
 (c2h3U 0x33aa01292c30ba9b2831b02380a099a1118c5103a35ca6de0049ab258361047740948d624af306a858404968c19225cce1503dc48a011b29f022558b463729014d4442ed461290b6497885260dc996d02950102aa4133855c9a9306457048b9321651e04b3a3044a4091880661048420c070149) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xce220a8c8eca2ea8a644c62640984142130100ac80a208066424182141ec03200c) c2h3Z)
 (c2h3U 0x78565634254100362703264311245291a84376b591512150c2b2568611be04a4d585c10aea3caa02a53b5909c04913408a67492105b8e6425c4b0909045103022442381c00a208c0160ab) c2h3Z))
 (c2h3U 0x3c22b1002311b2a3b9c3238a89929a00912c4b020d9d18d9082589604b13a31b2085306c03748e65a0c02486a0d52dcc240d418b0252d9497a8180921a8345b730902d062c0956a525ea0500966c61ce98b1c05012cd8c1bd31638062940b5871a332889052816b02f466511106ae60d1d408b880d0d5cc1a2b811710161b287a0549331e027803480c20a4090460455a3a00c41c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xea08860acacca26264c408a6483a81411028c0884476248420c18809205803400c) c2h3Z)
 (c2h3U 0x15da10619c00c9154991d40cd509848504c99eae542121a001ad1234c58aef302971b236504889c491706a8e52c15128906098d5c6d2a5fc1140d4a921c5bb3a02039b82045a1637ba3818cd012d00a1082242826020a1421340ea) c2h3Z)
 (c2h3U 0xac6e4a68cec0a482ca2848c0266b70b4f248c62d713011ec8068e559afa40ad23d830c193610d0690ab8572136c412383114100ea048486d250822811406408a) (c2h3N c2h3Z
 (c2h3U 0x32b18380bb33aa29b20a2991211808259c92b3c54a26043159b8607a4906c0236d25480f073c101a0ac5d1640da79201d49a82143d8ce7248159ba4732069d4489a0144110508302898083060452035a0e40cb) c2h3Z)))
 (c2h3U 0x60521354680457395847746625614230321345926178ab1f5a01036c807344e252602014588ed2687cb8815432280dc98f8700789651a32b41eec2136c6214f04a3d9806e618e94051c7aa8810a051adcc38f4502a324709651b11c7016c2f2681054278c60611ac82964c4b98a49409d232d80f3308a9012b567341d460886d6e3520a43c88608d296e4601c7890a5d31a8a3c940f020996b387a12051de2a02f2b160c8743545088592e9624c07708c1029d8a43cd0ed1145b38970146a1be20d48106101500a9d84442421262a8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x29a0b1ba9303413ab2021ab89209925d318abc014f7094971283ba0569b8039867411209180a106a05403021140d008a04b) c2h3Z)
 (c2h3U 0x1b21ba8b2b232b0290a9122189823cc0510b1dbec9040951672b34a6bc1318154030a0f008224504282602121ce04a) c2h3Z)
 (c2h3U 0x1c329a3b432a433b18ca980b89212811a291b083d4a42c490813628b70a9559f0902ac0956506eb260a2cc9805e9261623044b2852591c3ac94484632b8709a559e8512956a10c462a14831e92c1618c85428855cc510821ab22f04a789a120453645e059068a20d3744860078e916d8a041cf100e4a52b59400b9e201aa985763410241802d823405108a089047e011208a0461c9) (c2h3N c2h3Z
 (c2h3U 0x5716756324648065730411363224572b15a3460899f500e714c0436a91c2222e9e0980e54664c412b139a4d5884ce28460129b7583497410d8e92029026244904423402180860540320ab) c2h3Z))
 (c2h3U 0x41766457574381867096435325122304b2784a039654196008cb4e307240826812014c5892a5cba4a0404ab98a1359898447b23981a46529508452e6ad156027b950119ec5482a24fb260259b03acc509da44272645b8910a4082c014683124cb6710542de965860c90df86809b5c13d482201064346b857a1923fc0c5803141030c5082848242431e0621a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x464630260161312205135564324194053286baa3f405a011ab050c489108847004902c020c06401602c) c2h3Z)
 (c2h3U 0x18b23438c283a0b1311ab10292198a29a503d944b2bd46c0a4b1283609775ed0004c86f0a3351599220c6aca55c1a13b045033c489a15bc64c032ba81579068a2890854c712b60f168c400d2c6194a69d416003a8954c59a41a248206317a845b8b843140331ca4082480a4482821620c40a814a) c2h3Z)
 (c2h3U 0x31a4392831ab3b29338ba0821a09129add4388311a2f8882956837241a0741085408c6a32f64e65840d01ade54629c6300bcad1a40db13254125a0162749385b88068b40f3662c4d4c24922c14dc5aa5bb84522d35c898393a3052b27840a956173e087a0107a9088906105c040c30228824414a) (c2h3N c2h3Z
 (c2h3U 0x5d0dcd419c8518551d80514d94c88adc185268d633c6005d2a138b49d07844342ba579861a0c0c9803654c28b008844822a020a16011802606b) c2h3Z))))
 (c2h3U 0xc28e106ae88f0c6ec4b06d0a06e64a024282ea40c715281ef082adc2492194c43600b8a9031c54a07ba20ba70924865310d40374462090ace1ce0c291c18cae6044ea813d2c1b158ca08b50103a4762895112c844b42c407728e28102529c18cae6044e98153ac1b158ca08b30130a4762895112c4454a2c407728e280825d8c426ca1504c8c121dc830ab9408918187a219b3465122145209111084da82d004a02601c208) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1805d5941149a1490d48d04c11849e14a4c2e98525454005cb51920bc516848871a3024b69a24807a0104300cc509806aa3402141241120c406b) c2h3Z)
 (c2h3U 0xaececac8aa88e04cc2042626a64854c2eb17208d62180adda2a5500d82a2220d39b29584bed07034a9216570b7d80a9a27508c5048238024814213009401a08a) c2h3Z)
 (c2h3U 0x726554766204738056313765042315142894a5b61273479601034ad268e0494e880da41ca1452d58c884a101b40adba38700128459736b0560a21520264d0eb68d540602d5058e9c91d1a02cb5d138a41a852606451809ba325642a0ad2f460429699c5054a1e810e584a608181ca3b2945d29206163140a528b932404798d01285050243431024816002a1a9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x752056267357016243432154645321ba9067a49c01387070a209108c080c6105404a040a24812809802d) c2h3Z)
 (c2h3U 0x6ae04c4eac6828eac0280248a64c71254a1668cf282902d80e5491c6a5a42400b3d492c1dcb680a43012b987568f880b243028d7088440c3042a02181820c802608b) c2h3Z))
 (c2h3U 0xcea02708e6c210ecac6ce8a248a2486052a30e9604d47628525461d2c18a8ec509148bda1852b193a042917b4305a632740547630124ec87460c1842a55ed0c8aa4141d3a5c013489d08143a74b8029613a10240b0636d284e62e030160c6da491cc5c05228d359843c9d74288a745901b323ac81914e8b202764759028422a59ed50ce79480b04d3ad9a11d52141609a75b4323aa425901280c80a226404123101ce0b0209) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xacacea0c2c0c8a80628684264a5a3348114098084464052040e3082840c205800c) c2h3Z)
 (c2h3U 0x5671073414626771304544056231523a187602395466e9206ac24952f16cad20419caa24c52e1d2183840ab5491dc483012610895a43788c06988155522100ac08a043880c20a40320aa) c2h3Z)
 (c2h3U 0x20958121cd815d1559c5d8d0454880d0ade8e144259b64180233c0cd952b76814ba541297308706940ac916214e46e18982c86a1a4dd01c29212a5491b03c5b192306053b24a1895e8425805411380c02a2089050825e1300a20ea) (c2h3N c2h3Z
 (c2h3U 0x476757660714554764512341320324a95670b3129003807364e0a3095304321421189ea4ee3984a3a53042d90ccf5034820965147a39e80658034c1105030d00a2088885061e1420a20ab) c2h3Z)))
 (c2h3U 0xd0aa30c926cf0ae208ec0ca2a6802446648a76d08042f2346509525ce1886e851ca01d02a413b588b690249b056a87211710842c605570e8a4e980a1c2da50c9448c2211341a0bdd481394418376a9510b22707016c625014eb2438c28ae9a4105cd49a9845b189403d2c90e3062ba6904713526a6084f00328ac764dc8289e0065194ec9b90332dba400d1912f14a328074915b61bc290cb6e90142644bc518ca01d2546d86f0a23a284b190c592910a7450963128b25220ca270813654c46c129926281ec4c89b024a89c20495d311b0466498a071b3226c08b939442a404a02221c0106064308) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1b239028b2a1b0100a0b129aa11b3d18ca42d951b58034981a76b02a3423168b050c4082c8125204141901481060c406204c) c2h3Z)
 (c2h3U 0x1180a1ab3c31a82ab23b922b0810a1905ab395409cc2ac403a6407951b2864c2094f032ac166f8d810a5060ded69a1a300b994d20c3582dc301846a51b397283c461411121049006b545802a810a0c20320ca) c2h3Z)
 (c2h3U 0x11c80185dc919618c14d90c554900c4906cea55d82168440d4d8a043ab1b178092987350b14a618a806ad7234490ec59421acc851e28158a88c430dd1c822bb14112a028963b157626071805641028c0292084859c20a0a20460ea) (c2h3N c2h3Z
 (c2h3U 0x115a1ccd85d815d159c48150904c8e6900ed4861a4b6842313dc50982cdfd002084971365b993810f504ad20769396502256918c85ee60c4451288259bb4ce48097b3a5814260930a11445028d8a8244303042482221600d001c0eb) c2h3Z))
 (c2h3U 0x18154918615d81cdd4d896190810c4d086e9d1884d421292029c85a410b53a4d2188ba4502196346e41506c164952a2960428ec9a605d280cc86458ac0194b25263062213584769ab468096e2774a4900c9841264060dd94ae93102195043c89ada24e019a2b971056844b60178057430a1018c80a2085028812c169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xac6c26c488ca086842caa643479301006c80a0a9146045022901880c40a200c) c2h3Z)
 (c2h3U 0x550dc194c8819d591481054590cca4d1884229ee3ba8843d12280b4dc7b43005a792618b38dc08b80943690489068054831024220c1a00c406b) c2h3Z)
 (c2h3U 0x59c4119944d1a114dd9c0c15490848d24ec95a9c61c4288140cd231bd8354508b836470129a5da850f34d68102a6f08445ea1590c6e49de8852843a5c931d3bf09102548731ba6750115803749090c049804a041208e0640380ea) (c2h3N c2h3Z
 (c2h3U 0x2a318bb03ab2b2b1a0009a1129209ab99054a5c0d106204ab096357218e69117a1018a0488882241440a2482121460d004b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLRLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x22bb3428b829a1a2b38099092b21954b2380929dceb602a94671025b39d6c02c712420f4a9451121a2adc40a50e89a222b8ca041db551240657914803ba6a2480b719006a209404e02842421821240540320cb) c2h3Z)
 (c2h3U 0x4a822e4a8c24a60c0a0a8cc646292e4c8b61034f49091e5892d40629e910930b994d2da43d006416372a954b87a00a5c9330106100ca2054025420a13810608a) c2h3Z)
 (c2h3U 0x8eca0e6c846eac28d08ea6a42284066a502d2174888ce01c9461a42ad1119a00cc32ba0559a10321a54760983215486024e6a83014d66dc892e9949ce600539910c9ba28c03559b712246a257390814e6243803411229140c24a108c019e070109) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xb9b2b1298b83310322a1a909921ad24900dbc52215065a49210b87a44291e4911108502292088281458030607002c01a04c) c2h3Z)
 (c2h3U 0x3164602536847075620515424321396b704a18259518088a14c632f0529e240e696da084124eb022d39a34015cc62190a98b426371094c059647090a109028848605101c010c0aa0340ab) c2h3Z))
 (c2h3U 0x1099d4dd09458d81d49c1c0548c4d11e066d518c08e0ca0489bad15b201b39026530b91a24830105150336a8c60470550204dd68ad900d9a813a985c8d1241804280783a649b252ba15192a6484824342121840e00980460e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8aeaca4cce8a624c40a826874053030c1018c12a6c9805084a015009408a00c) c2h3Z)
 (c2h3U 0x8dd81d0d959d181521d04515484c8c09065ec160ea29c0c290a1dbd404bfb8126871324a950861023036ac86552f0d4262c580d50aa617504a49c2502b13dbea032a90174532867c2063849601180a209025044a045034029e0ea) c2h3Z)
 (c2h3U 0x3765675735067465164700342142231052a83179b66ea80a56826f30a14ddca214618d282ca5b49143c0b5822994b72128025b81943a663a2422e4a68d2114dc04605082a0dae5d7d88895c39ad4820b3a02578094a6352167602b9e1409205012e0048242430810609c12a) (c2h3N c2h3Z
 (c2h3U 0x6ee8e6aec8ecca420aac428026486f2700ca34572e82614a90c22c5e67b82329c210d3b05c6e0387582ba016398d602d821601083045018d4aa904a030422201608b) c2h3Z)))
 (c2h3U 0x5376846432725674058650864511204323129a04361b781df8813020a956c4e35f0424a810d86de077d2044882a55b138d7a104315026b9a81ad030b0616f448d2485442d90d46281c891a420128a449b5d0fe444317094685b21ce8290a616f448d2484c41ad0d46281c8919421028a449b5d0fe244137094685b21ce428430a92d614e47c462ea0c251c9844903232b91dd04a4074034218706935a41b003934100cc5628420a1901240a2228) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x76254615602676405741320314253b2108745a698fa603405289060c08b545804301220c20a400e02b) c2h3Z)
 (c2h3U 0x20cd1809cdd9d90d9945d541054908c5a41162c48e9fc60401b214dad0c42e4485b02419368785a888a43536806d0f71108e2d525c29856da02da041b3d48ac2a244729b86045a36e840b4053c3028d0086062045011804c0360ea) c2h3Z)
 (c2h3U 0xf0c6ce28b08c60ea8eca428a6404274e6d36802b0bd78024eac95861d17be021a5bab0514c2efa0829a7184560b5e30196025472ec8ab4580a08d6e9c2591702031a0b541583caf80c8a486105b2935f4099105083060a8084283072a4c02540a410a) (c2h3N c2h3Z
 (c2h3U 0x637577568650714366043145212238352a07b1469bb0605282b6ec7153587018e096c2528669062520bcc0192dc74054a65910247389be06961d082c80a2090485080a5421300c40260ab) c2h3Z))
 (c2h3U 0x321c009ab810b12b120bb12a081aa1c9832b95d20a16e009036572ba4142da00d7420f0865287f082d521d84c825096011aa538c15b4a17a08345a7182b6942f2100cb6530274e87a028151e862c9a50bb02022bd0c5934a175044652b9831a743c80d10b0a09208926661841500c8038149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2ec6ce86a4eec8468aa820c24790141120500ae008a081656c48238025022200c) c2h3Z)
 (c2h3U 0x1cc159d5185519dc0d84900d08c854da296c49e523550418a104db3ac467340496a512370b8ca4853210c100cc6aa0491021818810609203406b) c2h3Z)
 (c2h3U 0xb3c3a2b00ab9b9c2ab209aa1108211c3a28d94b1d38c81287451b9263a71901504c97220e74e95211062c1d58ca5d7a1820c583b2994baf428827a461093b74a84277124ceb408ea1051ee10c06a49597a091dc4932bd023a840c7b8430a192565e815c013010c100aa806485b220614408c14a) (c2h3N c2h3Z
 (c2h3U 0x300abb291389330a190229a8a1d238cb145a850b9404718650ab32a1520541114102acc6a0883062050831212409804b) c2h3Z))))
 (c2h3U 0x1b2b82489ab84322b9c0b1398c110832a19203add0c11b0c18904075ba8126318311080f6b43046c30614101ed6a0498c60c24203dd28c11b0c1830407ba5812631830503096ecb4046264640612dda940c84c8c40541bb0a12d8bc1820a8376412b5178302308f6cb4046264540611eda940c84c8a405439b0a12d8bc1420a8736412b5178282308ed6b40462644c0611dae940c84c8940543b18a12d8bc1220a8763412b517824360100edc8822814424412038248) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x376536215275050476014645122332864b71530a93c245e130489085044c04283a014209407000e02b) c2h3Z)
 (c2h3U 0x31aa028b2bab9bb103a429012099a30acb385c50a13076049521ba6078481264048272cb56110288a05499ed00ea1fe890d5bc4930218c00029068b294715a7cc017403398a049408828305044a012206c0ca) c2h3Z)
 (c2h3U 0x6e1028cd0420c4c86c2eaae8a4208a66530e62c0a85684b80a8dac81661c4ecf00144dd09b2821dcc025ba3470612956f41550d264a096e9528216e8d1c058a55bd035434992a05ba54a0406138429a5b58f1100c2708552b6b1e211d6d0226898d544053ada0449531aa880660b158732a43d0c0540c902a724e9f082a81920564c9d3e103093285421bdac600b12650a8347b58c00f281022b028f8620540482244184209) (c2h3N c2h3Z
 (c2h3U 0x383298b22b2831bb2292082899211c835ba8d4214c881109463ba185298e04b809181044d166404a83082822301600d004b) c2h3Z))
 (c2h3U 0xce402472b108e6caa8cc0ee26a8280644a772850ce207ff210e94589262c0ff64029da49433881ffc443a5612498b03fd8806b2420f6c947f7019086a5cda16cfe6011945b523c829ba8843286ba47905375089256a8e103466f2019cda4ad042a0eea4239b14da08541dd444b2965a438103b880c722d700e4a87dc244ea4ad8421d4c30429c8db40392a1f70513a9b261087530c08b403241030e208425d4218206068209) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x139a1328239b28b0b29809aa12144959820d2bd1d80989236741a05a3a115981405240a1086e6085404824303022840d004c) c2h3Z)
 (c2h3U 0xdc918959d8cd19501d05411854488e6a098c56c1213a810bd9ab04d2144b5017362b15049a8408608172ad4642f0f50889812855e6e19f98249c025b90ad33a22491a546730827cc20b809437281140d8032025010c0c20a80ea) c2h3Z)
 (c2h3U 0xc2664c4ea8ce4a80ca4828a0627690e4b2c034d6b80102dcca69a05afe803c85ac18d322fec809506b432a177344510c102d01289484882278a23016004608a) (c2h3N c2h3Z
 (c2h3U 0x72664564520726641532034315a029b8134569260878034c1301014d10a6c6022901a010a03202b) c2h3Z)))
 (c2h3U 0x65387416543704776862085802543311232480761a5b29b50142610f364c85326002e90d85e148a5c4210bc82b245594a84452398746b1a29308324900ec34b6535a0144c21e6c990a62c04dd21b0bc2914b484317905648ab29488804730e8d63452510565d0aac060ca404624830d9d14394704c503a4798b2128c0938746104844484222c020e1a01421a9) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x5156634550604630246324311522108b93a465a368a1e131810450289048485204c034008e06203402c) c2h3Z)
 (c2h3U 0x1d9805159d49d0d8d588c514c1049a60ee9c4151f6a303d99082a5343ec444a496170582b722183813481109024c2090464e5102b016006a) c2h3Z)
 (c2h3U 0x248cea0cc64ea80f0eca60864a242686f704d4320ac5f20200ad8d4651d99cc05ac151b3c8a3449109b2145076a367f104d7484e62b00ca0e01eac8122454da11880c981343a2db3b282b92a864507165c34145ac80a0284482828c1821300e002610a) (c2h3N c2h3Z
 (c2h3U 0x1a144d195ce59d591c0085490c508c946a500d9ee5ec4144b8310d22dcea282867a305421b9281a5730c860af43378342d62849ce51a638614a81253b5c1cec0b03a42760895b8c40a54cb220c20a4090289080c3182060540320eb) c2h3Z))
 (c2h3U 0x99d0594d02095d594d9c189d4c40d1084d6c2449da914a58052481bc12db255920a520487b16946d210ca630e085349d4e0158c629ec8252298841a3b028c95293214409a81376b252440ae604c3530a853460812ca8d5e259230980a3402951bca401187a903521b864c6069809181026cd4a02920288142118169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6cae0a28acce68c4c82a628406581160112108300cc08a248c044435a1840a800c) c2h3Z)
 (c2h3U 0x1cd118855809d140d984115894c84da02915ce4863e1884da12bd00b1c872a0964b5a2387091e505b0149b0248a084880624220c1280c407006b) c2h3Z)
 (c2h3U 0x211d8e459621cd958405504808d510c91aad649c60de760413b55a8c4a03cd84c2453b70a186793090b208750cf62f0e1102a0e491c56d7f4072bc59ca50133c680a0a892b6451777900d44d6e63210ae92016caa24c05195b98a2434d3a180dab3f04c21b4639a8505a201d541220ca690861030224413006805216a) (c2h3N c2h3Z
 (c2h3U 0x323a39902bc23123b08a91ab0091a5a490d041bac71a027b926a540389b4c05881103061018a088426b25483040c400e04b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLRL : E19B.Tree :=
  c2h3N c2h3TLLRLL (c2h3U 0x45705630187321586725769416580413224030a297385b160d92081524e70b62c1b22116085e80e6d035b204d3402959ba06a5409a86052b3740d4980730e8d62414100911861cd50826831120a90cc1a358385d1549726a1b83400b82a2ead30426174158541942504ca2ac228a24548a5a8193069141802971546b309a2284d308b4f6061a04454a460d1ac1c2e86a4bb150dc1a005c0d1759682130ba0ac1a0cb20826515611431228652d40c9834860c04938aa35984d094268945a7b030d0122c8214b0652e0b41c60ea5018496c2983852c3a0811cd86206141769052a380760aca7740d0e4920b0149e90d80a25441382311cc285b0ba067031564387b102a06002d80742109084883075401a3a7) c2h3TLLRLR

set_option maxRecDepth 100000 in
private def c2h3TLLRRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6740516387656503640251322414310627a593b890438162b0c1014a5092080c5101481060a409802b) c2h3Z)
 (c2h3U 0x8d951941c59908dd8900c548550ce41205d8aadda6104a81c5158b3bcd4308970b564a216bc82540523ac0899068054224410c0c808606a) c2h3Z)
 (c2h3U 0x6eacaecb0660ca8cec0e268a28408464306a0436e8d2aaf0221cda9240495554048bc5b1d204aaa34482693a0b54172dc431280eca437465d085145225ca982d3f8834c1db250902a4c04a054a3b279184d6033681109024d46a203101a008a058109) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xececc44ec42268a40aa2688790160102501ace2a0851030623012809404c00c) c2h3Z)
 (c2h3U 0x31a29281b3b930230a8a129810b1a5b1c38cd022c9c680170a4283659936640caf43725081268c121688d026c5e4c950049a5d0ba934981212a89b64301592e20b483205109060a208dc4243101a01060320cb) c2h3Z))
 (c2h3U 0x3a2b1ac23243042b38a11b8391880a91a1398c32a4859b0c10b73019a465835ec806c8152eb6306b9880549e29180ecb7220d933c0cd1a819c411b6573198a0435a6813628750e04a6b0c82c409ce192a4d4960590d33c248196c0c10379284516b29608b4052030d0b1c4284121600a4046149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe2c8caceca8e0aaa68420646249c01211085049022b468285204c041c09207000c) c2h3Z)
 (c2h3U 0x1499ce181c55c8c115590c0509904d4992dd64284e1f37005ad1c4a03b0bf0c201403657a2b9830c02480b2f4276d0852818521ee9640e20a108d1a593c2b0320414861a920573485005330f030a808146105204c82601900a20ea) c2h3Z)
 (c2h3U 0x687585736065038456147201423421327830a164b96e1880a08ed457306dbe80529e2549806dada3212d3204c598b5744456a8421b07363a84908b3660f442d8c8155e0aa4c12c5b703852403dab18932e068b21a67384056680c924113cc20a0481261054048438204612a) (c2h3N c2h3Z
 (c2h3U 0x566376743516704560124303142522074368b1a99e8260c94f30a42173184862698acc15d277882b83094daa454bf0a198524731b6a9d606585112108300cf848224281180c80b00160ab) c2h3Z)))
 (c2h3U 0xdd9415ca25d51c199205e109961084c40c952d821cc8688c43054c21d8a93391b848a9843b12567237088294d6e0a704441160529adc0d6088822a55c31c8a8238ff448ab8639105471fe888f69432a650c261105ae0d14049e878a0c35c1a2810bd0f141489a730521461c02a0d714722a04e38c321ae28e44149c718623ac5cd0109a08a0c1a1706549b831e011542e0ca973063c0219aac26050dc86b038015258acb4390905802a4b1569872120a9c01301026a0494065a520484268) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1d8454189589d458cdcd5090c81851628c09c66d269640535821c148accb4c065a8419720ba2608748124101300ca0484283072a2901540c806b) c2h3Z)
 (c2h3U 0xaec8680eceae028ec8ca62644a02864eb02552d68705e089ad40dca606a0cc0182c094d3259c174144b50327918a83280a60b122d4e48cb4612c16258689d1968c1513cab040da42310532795068b14846207981221018a4081457240c2900c80a410a) c2h3Z)
 (c2h3U 0x1805d158d5418d9d1d591cd1484880c6c961a851ce5754088cc3ad91d232e9411360a82b71495c4418ac349172e46b58622a5cc216c91974084c2dd1231b84ad308c5b2019a67345c601b90128105100ca488906205c60a80340ea) (c2h3N c2h3Z
 (c2h3U 0x10d5dd4c418981519958480d0950c614ec91a685e6d411413b0cd2a1849e12215a496023789b20c3a01189012d7088480a40c30229022802606b) c2h3Z))
 (c2h3U 0x1a312321a93031a290881a932a09940dcd3a2b20f1c048b27513609420189d0125ca228844924241301060e0049) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1044643552632406045253261319b51260748aa440658056c3111028a088508225044301a014801e02c) c2h3Z)
 (c2h3U 0x84627365147026516813713552432408740123ba658b5300f08206556cb16a50260c8516e9822fc808db204943d2bf81a0b16042978a57f02a0a94f0c62164f544c849914c262ea2c098d9cd4302893ba41222b69a148530840242773140c2a4ee9044ac9aa50560c210088881dd22c4b93a603210b65348972836063c05049030a089208506104c042819e1aa) c2h3Z)
 (c2h3U 0xdd519d40d9099d1409c54118c89444e5c80ee1a851cdb0835a90c021bd339418a8692134b70744428ea047032d68e484920a990ec541d6a82c5d48b92b41a37f02c1a6985b430767803998d4032110608426045104c03220160ea) (c2h3N c2h3Z
 (c2h3U 0xdd40545d5a05990dd585488d0090d269d586ca025d21222b1c3dd0c84cf0642a148603b79a0804bc0112309100ca209808127544820a403806b) c2h3Z))))
 (c2h3U 0x10d5a1dc54d9905d405e158211d8840d088d2618d6dca845dec00cc33aa55810bad00074b916a325151901290c6b6e5422eee024619d52ac085d5803825c8b51928a8a80217a436098516f240210c4b674e828a208680ae12559c4aac01d083c2a5c907f4c0a4325b896711728a0d670152a2e82b5106840ae12559c4a9c051883c2a5c907f2c04a325b896711724a16c70152a2e82b4905520842ada5c3a86110cd9bd032c0a3061872b5463a011700a5089032c5c29022820616010a268) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x767146066532367054034521521437431680a92b96c05992d6010c0a8081248a44434023020609402b) c2h3Z)
 (c2h3U 0x415876036703255626373231456024161827509a437db68160d228b44e6fa6c0104ca965e0197e52809adb403a54bf8a204935a78b2107cd2810054ed28b62fc6405a9d020d646dc042111b538aa05cafd8035a7234091687ba681809110d0489084241227c1c012208a12a) c2h3Z)
 (c2h3U 0x6ea8c48c6aece060a46c004a8422870a6c365348eaf2422158ec64929d5e4485490b2a1bc5abb80607325698ba456e80dcc28306085043022a415802a016089) (c2h3N c2h3Z
 (c2h3U 0x18158d41dd58d5119844c91080c4948d904166a2e5c4303210448bd9acbc490725983b610495e831c01103029014a0888266629018c15001a06b) c2h3Z))
 (c2h3U 0x30b9c0093b2c1a132baa3ab292082191b4ab98420d91ef980a42357b10963dd22108e124a636c68e301224e8196c48d7c281b3d892d04c17d2509481a2560b32a2488c2eb74650807b488881cd296d864f61091da543493881e6051387a092b1463ba08bc0101300ca069786105022c0094149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3b329a3b839aa32a931a2109809390cb205d29d1e1428291640ab35a3c183c01203141091024a409048888227384460e004c) c2h3Z)
 (c2h3U 0x6705137176746031556742435140223823015b796a7e1500d46a097242ecce220d86900a615d9c40c53192cb8a45c1a0c412869b573a48920e188124100ab008588226964281421240aa) c2h3Z)
 (c2h3U 0x77546561436236580250601243732141a5869b47206124b09712e4a62c0c3c9418c86412de29c7924409cd12b58236f2411549823ba0671843090722e0a4d4e44360c2d866091e99006830cdd3a921c3900c82a16308b7456c618280d442a7136e3826141ca12e5869c103422d340398c92fd0611907a2486b56ee099d49213084a8082281460422806400e1aa) (c2h3N c2h3Z
 (c2h3U 0x53611677573166487020435123245a3078b214599fd083152a60c436f1fe00d81d4d2686e27f8609da8b3d01244d7083a78459b61029fa0a3809370d00a028c068844242409404c01a0ab) c2h3Z)))
 (c2h3U 0xcb10c8f020ae8ae4c08ac470c260264846ac8e34b00652332a051e0d65a886c57d4008192452bb58b3a013804b59a76117910234700964cae2d5245452421d8cac99a48385b2c1d10a11f48113025a6b87427a822d6e830a05464a8a151c2a544c9ac8214235ba0c2851192a283470a951362b2085046cf620a4934514910d9ec414a528a292112cdb42500991a205259b684a103234406f496a410d2243c2540e985e610949f84a3d25a9044b090f09303a6179824527e125004c74836b24942160098e9056e4928419c809532bc213e01539012a6587427c027a1d0e0c40430340282190052308) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x680aeacacac2860c24088664a43421305042dc88306024142602181220a409200c) c2h3Z)
 (c2h3U 0x5476450712747056756250263431132915728a6b436384482c4b0f277410b484aac821d6504df8060a0c992dd03c42408a5b89127a064874113a47500c809208186103080f008c02a0aa) c2h3Z)
 (c2h3U 0x19d15905540d9dd9940dcc088c51054aea501cc861989c10b5c239c9050b1f818158a4679b0364ac1164350ca8e06c7528080ead061659891845942d480b23af70a226513984b0a636047a8d5008224c042440a2601921280580ea) (c2h3N c2h3Z
 (c2h3U 0xaa4c86ee80ae06ec2c026c8a68245516a6124e2d398a21e50c69482da7494229031d24bd8ca42425a31b9408768cc113c63219104b008888142822441c00b000e08b) c2h3Z))
 (c2h3U 0x75617556365042606734572324201431163574ab0284e3408e0692ac37149c280656cde09a8051fc420c29924db53a41881a61540783b24c8114562ead069529b82262e41a84915d3a818d1dc3aa1048a3f02a1549b203a674d40538110c1024c20a8e7404901a0038129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1d8d4058d915d91c51490c80494c62add00958e8ee104d121ab05c3d224a0b981374a520a4090921112108300cc108848226e850619003401a06c) c2h3Z)
 (c2h3U 0xdd149585d5589818c588c5010d4ac1cea0654923b6025a4943a8831c82a203062514b7899070c0650940c2af31ae091441cc91a2e63e11431a0bdcac154790680143a57869b8c4059215102e009808608124ae3082421441300eb) c2h3Z)
 (c2h3U 0x62e6cc8cae0c42482ac84a2a8066ac630534e16d7c0d158c60a681edaf81921b0c154b85b5f02c436182a907b6be055803441291120ca0a4091070e1c003208a) (c2h3N c2h3Z
 (c2h3U 0x2b32bb3abb23ab209010a1a18a9905a4390d2c81ce444137048a2951b90a093821681103050c40b0081851040620a1ec04b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLRRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x16185c111c895d559588cd84110c8668410cae15a8ae2048d01a59432d15c2091085476a23a1f8085476832eac13b22408eac51e541a764443b515c24a985118487a628b94503a23061405202c10a209067c84222140a40520380eb) c2h3Z)
 (c2h3U 0xae202caa4c4ca4ec246886286a11684e0d4a32f4e422e0dc80569a5e9c821a5938530acbd3610438720516a97a6c058c1403120a0291074048828418207e08a) c2h3Z)
 (c2h3U 0xae8cc60ea90f080ccea82c6a208464624413694ce7028e2028c1d086a1964e4a4453dc2b109a4a81422074a893652155881cea34084d166a7903100de6e149a946a03244d131d80aa5a10aa1370b95268316131350a6216c4891c1c16ad805e24c94402a3b042a11cd8a4e01c1657a20983b55401d821748c02a80490424222186052189) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xeac8ac08cc8e642c042a846a74053010e101894e89060258045042828821413000d) c2h3Z)
 (c2h3U 0xea820a8ecc0a6e4e868ac0c624624c26a813750f26081ae992415c48e568c84b39ad08215ca3070154382a067b9600a988142120515ac02a0883464049028218408b) c2h3Z))
 (c2h3U 0x4c1cd15d9d5909189d50109814c44d6d92009e8e4c16205ab24013d1c982a4021b0937a5642bd0c12e10748b6c271d112d1cd5860a68dca08bc841d22db09c72444b73561829a372423203125018e543082a019206800e0e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc602c6c80ec8aac42a8a8646241881521209042c40a2081261034020610a0fc00c) c2h3Z)
 (c2h3U 0x7840605264754138675733121263045845103796ab64960040a2d5086f70de220696d1cc0a1a0832053c98b02412c2f60423b670a19588848498210c100ca145404304063aa0640520aa) c2h3Z)
 (c2h3U 0x60762575466165734503730114254326a2804713b96468a150ec8366a52c4d110698e025ed1581a20b59c8c3920537e412a76450b23986fe80c14e469316acdf100d51e0c268ad9759a00b3dd1a4014b20150925803a6b146fa01da0146b184c109403082442121300d012a) (c2h3N c2h3Z
 (c2h3U 0x18095d4c51dd58dd158d04085590c98ea5c82e1165a62020db4498512cf7c0469b84a2705399ea81421241110c5670022a18216010c0c80a406b) c2h3Z)))
 (c2h3U 0x1c2a90b23b824301aa3b392c9c2808932193ca5a9c310d07ba80749b536812a0f7300950e052636a3e1a0008d196e069c85b203c859a152c312660848a70239b151f0b000648cb1742e42d501c26cd28a15893288403a18db529108244b42698a70351ca4844c0e8752316490832c91a61e8c14728a2438218b5ad11081422067439a81b24822584f0b06404222121821281141c8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x702ec4c2a6ac6ae04aa480e8862c4e0ca875172542a0649c25946ce128340893c82b58c1a506809407621ba985a00033c01089044bc28248184a045040e22811408b) c2h3Z)
 (c2h3U 0x6c40cceaec02ea50a8ec6a088622447040ac742e930ad14162d01c9a685939504349051a5a8c32182a53179b682084404b80343d180a109088446822601120d008a) c2h3Z)
 (c2h3U 0x2c806ee0caae6eac48a4a84606824254ea10276c8b96088a9d4204ed1972c10c2135d2b9c8b022068426ba5731960440af50562d26a0c18309ea0ac5a4c1583060d5aa39cc0092f4026ab5473980215e804bc01301091028a369408886c052011810a) (c2h3N c2h3Z
 (c2h3U 0x20b932b2332b1391a9a0a881a3d4d8992a344e1c0857ab024361992d8037010a1044c04a4098082846229e15012404b) c2h3Z))
 (c2h3U 0xcee486ac68ca428b00cece0a0264a26490a2148d72e68f142214dd24ac42918a181482b58c1bd244421740ba359862450818e8c61630b24919025604291ae5cd1e1842c1ba49588523123092056b1837a4884428e1746b30c48a08311d8c2c6164923104aa0558bb1449470236530a472189322017d850510223022c022c1480b008a189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6404cac0c6a828c82ca26a08447a01103091048c8892081467250428411800e00c) c2h3Z)
 (c2h3U 0xce8a02cac88ac6f006066a4e84422696ec350a531d94400a966cd9e063902c418358a3cd147501976b089a15238cc01b46d300c8090884281460251028825018608b) c2h3Z)
 (c2h3U 0x901cd1958818d5849854c10d49055925c4e8821d9c1831aa0bcd8513b4814902537ab864722445d01083014a5a6804222241b010608c06a) (c2h3N c2h3Z
 (c2h3U 0x43763656064576150552110432432438709a2651906213811441228c02bc448841411807004a02602b) c2h3Z))))
 (c2h3U 0xe2aa4ca8c04e260ec6ce8426482860b0874ecb604234320210de996c08468620322d410b84d8cf3806458a21709b19e680a130f48d646338c086421d29acc867180921b3c58d4a8cd290243768b1a9519a4a0830652b60ec3308480d19ee06964668d001a3b5c0d2c8cd160a813259b067198243409231044c50a0882219e068188) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe46a68ac4cceea00e808286ac4427b91060c2060250845024822414208e03200b) c2h3Z)
 (c2h3U 0x2767601453650764526030142335214068b25193475ed440c765014922f03cc42e059ce49296071108bc8325a9953fb0648b796a235108000c3b0b0b0c1088486058040c2501440260aa) c2h3Z)
 (c2h3U 0xce710a32c8ae26c0aec2a8c0428086446426096b12f4b23200968e6c611d9614605b80c4992a52ca8a08a1943026b758c9052e42a6c97008c9205cc618092a556594130c9aa43d01217189a645981307b3a4311308b46c2e16784604a4de942186d04884c5853b2ca192530c8981a53b276457c15372e490c14629442a26c10c5a0a9d62851280d5bc124b27f0a17b09a21864351405341120d022ee081840a128086034209) (c2h3N c2h3Z
 (c2h3U 0x367514760537646750042324125318b52164397099aa1124a94210ec73210256d00d89c6a653a01d1858c3123acbe30868b023795a497e093da124101500a44240c3022882240c40780ab) c2h3Z))
 (c2h3U 0x28ec4e84a2eccc042b0caa46068286f6c8104b26280f0205aa5020ad4d02d04402da4d38992078189603742ab812ae8902c1356a50e65f89228810edd6064f9105232d1c1038d9d802a7a126839b043d40352091070c0d68a043102a208c01a109) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2088680870caaec60a8ca4462438055532090a0a0298084868042823012408e00c) c2h3Z)
 (c2h3U 0x329a2b2b29310201bb021a91a108dcb822d141b456013b907542a3868ac01bcc321112100c8306045083022a815404a) c2h3Z)
 (c2h3U 0x5340187687274760552456210543123a7483b2695073ba01426f6a50812be7081e6a14c0ad85ce4881ba05c54928b9b90106451892ba36430a160a286ed350c4610629e50d86d41a841824ab51d8438b51821935640b12877300a950100cc8093660445040a3482900c412a) (c2h3N c2h3Z
 (c2h3U 0x20e8aaa8c6e2ea68c26c4204684cb44208ac771336260126ac058d61e8248218bcd14305ad0181425b9a7834019181458054110c0c88a7260452019010a08601c08b) c2h3Z)))
 (c2h3U 0x4198091d15d95cd19a0d5d21148cc0844a10d419eac4b3c482d8d32139cc1752c07b830615a942e85400836d0e6b245cc9115ed0a2a4c40b911250a2c5b139c9712228497b25a1632e03203260e8d45705bc448d65e2900858b705852cd9b23c0116d034025b67891a42d8065841403209084e0091e8a04302c2169) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xca86028a08c8c6c406ca8a46225841516c8092080c6084602902422241c802a00c) c2h3Z)
 (c2h3U 0x1a0d161d041d91d4c0d8d85488d408514612c825e8dfb6402084b3a9545c45c020ba9624517381e8491608f254c2ad3d031261409a85edc9a04b2141d02cb8c024032081b5643a7886069231089042c20a806025d420c10a0a20ea) c2h3Z)
 (c2h3U 0x29c3ba30339aab028b32a092118a0118c35239029cb55d003047269581b6a9810a8ec4116734d5d045659042dca29a9204cc0228bd99333223047280b693516904455030a1048c0894088449033c24208a0ca) (c2h3N c2h3Z
 (c2h3U 0x1089cd5015d998d1858d44411488d848d26ac21e77412124558c81ab4a3406963b7852a4194480ba014211030848707982422241440a201606b) c2h3Z))
 (c2h3U 0x21180c99591d91c61c950d8144150c88c44add90168e4ab4c03013cc2da09a99520a0593816274530a10f1605294c2aa5d411ae884e025d11398452380c9c312a2130465974b032a84c83416e10b2c94469b86110a41d5868ed318585aa3c1d0834a9309403174a8b96250c02bc210dc9048825804422a0206112169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x293b0b128b0428b98a32921a01182509c592cb5224884368510a2b7a3e115821641181006c80a0484250240c2ba1600c404c) c2h3Z)
 (c2h3U 0xc04ae48a826c0ca6ec268086ca424752c4116ea924660062e6988115e3e8a8455b10cab81c88144218749563b08c60a3c8106100aa569205024484301c011802c08b) c2h3Z)
 (c2h3U 0x3041b83a0ab8b14313239aa111aa18820559ab38cc38bc0240ab356718971780209476ac2f30e2e808128ed585e25c5d00ac13b4a55883a5424926a43071b877e84524d4860e316efd0861499e52e841d291414b25180bdc3bf2222964a30178b77e443109091060e009108a05204883c023e14a) (c2h3N c2h3Z
 (c2h3U 0x657272461756540605314024323615b3261489708ee3218092c1024e164601821441180b008c02a02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLLRR : E19B.Tree :=
  c2h3N c2h3TLLRRL (c2h3U 0x11885d551d88c41c8e1d951141950c8552e58841e28394e014b2b88245d07098029675140b8a0e128052eca8217501c2300d2e58841e28392e01cb2b88245d07058039675140b8a0e0a8072eca8217501c130056e990e421c1c8c40adb5249c03839150156ba9438700721c1c7060250448824c12a096167) c2h3TLLRRR

set_option maxRecDepth 100000 in
private def c2h3TLLR : E19B.Tree :=
  c2h3N c2h3TLLRL (c2h3U 0xa24d530e80ea8d0a6d0ea210c8f26a0648624b44c6930f620d8e81e926c8c41a01b9c83d24d9098340373887a49b21036806e7086f64c953020070c80d0986e61d680e9881a130dc4bad01d30834261b8795a03a608b0ec08643740a4a80dd92056a6c0159481bb240d2cd802b288376481a95b0056508f452370ca600e09495e0d05aa480101283d148db429803824a578341a6920040490f45236cb0600e09195e0d06a58801012238992a54c58026222526190a43b704e424a4c3209476e09c8294986410eadc139033a8a145d4818311a02805b6743a9060320500b6c8e7520c0620a016d90dea4180c24c1d122bb5803a111983a24756b0074213307448ecb600e8415d5860d2a6c8178293ab0c1d24d902f04a756183a94b205e08d879403205180a809060c2407) c2h3TLLRR

set_option maxRecDepth 100000 in
private def c2h3TLL : E19B.Tree :=
  c2h3N c2h3TLLL (c2h3U 0x1a4c02b9c2942a3b03b0ac4b1a0cac3b210a1812d88394c5318198a43a046987251027140b620f2514c6066250e811a25c94409c482d883cc153181988c3a0468792510271100c96e642b1204a2081ad14a6284c0c412035a2c9450981881406b45982a13031018a0ec495227605c98141d8a9244ec0b928283b154a09d817248710839ba24502c3c0e210773448a058741c420eea49140b0e41b03a54c0da80a1c27ab3416520902a340f5668c2a412054641eacd19448240a8c43cd34190aa58141823ba625874910262c0774c50ae92204c540ee98a1d5244098a40533a990dc48121428a675310b920221c96d4e52208b0040382299d44c2e480886a5b5390c822c0100d08a675103b920221996d4e42128b00403226dd90842a0c06062829a15d4c3080f0c23b0a2876149010182056ead527020382900add69a4e040704a015bad4b1c080e08c9867a32154b01210a816aed5250203419102d5e9a4a040682a205abd4b14080d04cb079843265a01608b881602d00a0887640c546) c2h3TLLR

set_option maxRecDepth 100000 in
private def c2h3TLRLLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x32398bb29b3aa2b2b28911a0a101b9aa5035894cd4c10195267ab3808f48a1441089014c02a0481863048438016e0d004b) c2h3Z)
 (c2h3U 0x768487406154145780657035123342274962a18350741300ceb30406956efe409e0d492441add311449a543835a93a31c009b2a3781656622c16a474cf0802ef85091e2c854c2a56c8908d953201bc4baf1034065937182b79e0d1ca304894081c60850423012811206412a) c2h3Z)
 (c2h3U 0x6b0ec50acae8ea10e8c6c02a8242606486843752ce109aa208c5d149aa42137410d5c348829ba261806751693a40b853500a334ac970e469d50608c1e612e985380c1029d10c33dca410317b21958634a4c202b881620a089028445d82820a4016109) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe28c6c0a22ac8c6a4c68426408b841105083030c808288166044423d82220a400c) c2h3Z)
 (c2h3U 0x564216026475442104233155362841790b3a592c80720316cd00ac081862049444231018203202b) c2h3Z))
 (c2h3U 0x149a11c18dd5a0d8119515c840c485490c22d0a468d5ccae8021b5903c50c994c403a81964205b32721009512e6ca4262d44102ce85a61d4c7281544b922881d9874423812ab659043244186093642b4d0600470cae95a1e440bc08c02594309d3c95a1148631b70a9422fe21d35042a86cf65f042acda5d46a100b488341bb2128d5817301c4726b8a10352ea01d46710895080a6803021a00c80921e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8eeeca828acc80c2a46062846a54a1203109014f4488281840a29022808c06200c) c2h3Z)
 (c2h3U 0x8c6ceacd08f006e0a82a8a40842264680352e4770b05e049d0144a2ad8dcfa8102dd410b21bc4c40a283b59047a16e020c292f0ac415704c1919d2962e4c86238165abc009a354c4b01a75980a321b484601d841409392d008a080a66048414412810a) c2h3Z)
 (c2h3U 0x3009830ab13aa0b231aa1208191a8bac983215d361818a6809357b216c0609403241188c80b2085e5404242900e004a) (c2h3N c2h3Z
 (c2h3U 0x3921a8391b2a3082ab0b29a10192085d1caa4338cda8c024b1869a0539cd14152428b060f736e24150c81a46ea27941149ba852415b4f18129ba731024859dc183e010129108848225044f830824221400e0cb) c2h3Z)))
 (c2h3U 0x18340babc1bc2a228132b122833a1081189ba519404adb083d0006843b179251138056ac62490134376a086902e614c9c72d405ab0992404d0dda421a4b09853271cb48006f52370a48392841c6a4116e0c871cc038d04a2dc190e394010257a4963b1c5104204eb492c7638a109a1cc94246d07094134391a848da0e12426b72150a9841c040d0042b52e96c37c60600946a5d2d86f8a0d139aa0c8430de0a2a27534190861bc0c505100ac429b8610248224016248) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3074706527624667535122430531442ab3751690964c81821505090a0491084863a3401a00c206402b) c2h3Z)
 (c2h3U 0x613077257564605435676254103412358714092b6381d821500a96472cef930210e594841e2a06448541b92a30d841229076b1253490880c283481209006c029cc60441827011202a0aa) c2h3Z)
 (c2h3U 0xc30eb02cce80a068eac2ae8606464824a0f726c350a888a60269d218148c562c8213cd9b0c522a22580ba47860251358a9106d30e0b744286c7422d95c28850cf28c8059ac54b9232041501b07a89562450828292650162eb4b244146d4e2a49d91020681db8544b2a12840c2692380b71a55921158670908886045024c0438250148189) (c2h3N c2h3Z
 (c2h3U 0x45368675403765176802511243342650b794312a97b2086356c9012e519058065590c2de0a65092514c03b22d9cd01219b5a2817036982223d6108288481a6043101881060b005402c0ab) c2h3Z))
 (c2h3U 0x5764218245760414378590860213635240a5972b684141560084f562700ca5ca6022e4d45c9a90f7c6029b583a10d4a068889ab8632517038d10474b2e56d082829c0249eac4e0194b92c005c9a8b93521ef4c0836b07421a940c9109570c64a2e07192091c580e8a26ca38d045a3b028d191d90e093b846512073f815186a50249844428223020c0a40161a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x9d91d485950159c0590c54d0c89d46da2a4c928d8921d5ba0a84b45221217623980b451a3e063e2505094089080a58241831010c0c40a801606c) c2h3Z)
 (c2h3U 0x10eacec6886ac0a0eca46828620447128a2ce175160290a2515841eae2c04c1dd0392b0cc4590644ba075216898b20b1881409221054c10a4082a78646021808a) c2h3Z)
 (c2h3U 0xc8ecaeca6624a80cc042a6804287700e8d522a4c211822c1d9268495841301083cc5d1aa3600e0651098ba732734107805403209091060d382a225408c04a08a) (c2h3N c2h3Z
 (c2h3U 0xea042c24e6c6ea2ace86c0848264b012a4296cf541f8018a4514ee8226d6403a3289501c5cfea4012507ba9836a0544120503100aad282862050241c18414802608b) c2h3Z))))
 (c2h3U 0x1386476743854082750675636380532112437912685ba00fd601643500ac87227aa12d48ea461d804354022989343dcd09da048b21465730a129220a4f46d3603023622090dc6d96a004e44223c89342dd007e700721a805643913cd088a475230ec0219a0014c49a1ee684eb024d90a32b985094510427a369b01811a911286e36cb5002712124a1058dec143c9a010b583d424a8833019b64532078113650a944c0f6730221ca04ac561812a5c4d122354a5829940899205215a96780b413010b8c64604143042581a003202c2a8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xca6ea08acec082aac60842862c645408c32b056f2a503144225e892ce8808a54101ca3ab0d120c253108a4b679a2c0a92d300cc80a0490286053044440a14802608b) c2h3Z)
 (c2h3U 0x14d98dd055d95019d41a0c414884d092269adcd140581c40a398452c95b3e6680786390ab4527cab00148ea264d30f90a0566e90805a0df1904d094c323ad9be2068b385694a7017c209383168c84480a4602421a01481140260ea) c2h3Z)
 (c2h3U 0x6f0caca8e0ea2a8f0ec8a0c628464062521456a2d06ea7e440106609ecd95424811cbab1505a41c0890962b375a81053106104c34b296e6a0e089c5a815208ed342882542d8310b9a2c502602849a57312a6920812a2756f0c89d051e18ec49642916a032d398c14b25ab211191740ab8365562063c0109100a8828507c84301160a4189) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa2ec6c6c4ae00a8c62448286bf8104902301485080e4242422181300c40a809200d) c2h3Z)
 (c2h3U 0xac06c48ae402e8a6cc42808a66c2461684b142ed2a86220e49c518296478c09353ca8218dcb4098428a601357b95e123901261090c5aa048a05042881c008602c08b) c2h3Z))
 (c2h3U 0x1e0945985e148565a1cc0191c09150c4c9502c62a49cce7c905d120b04ac199690454b0819a27339f1817484c320b0665a210c8419ea6d60e740332058c549399cf5207a24160958332ca08c96103344e673d301e909864160ccb242210833d4dac1ce406460b18a927339e6414e482c12b06658c111ac206689cce796053a130c82c1996284241067a9b5839c40dc323022902241601140c60a80581e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc2e6ac6c08a0c8c80a24a424687a015170a096088481844828223020c1880d000c) c2h3Z)
 (c2h3U 0x15d98a159d0c191d48184c40d50850c914a40daea1dbfc0a01518b2dcbc3cc21c715b43a86208824315028d66e12503c84508255aae04e2010625cd03298bc3e1206014287539ba876039d010d6a1088886068022420a1a01480ea) c2h3Z)
 (c2h3U 0x7647341758056650736473011252342b06a2971384706e00255610b2c8ee094128e15840ad1db21903d1c5822cb137c2a015b0673842a70251126174a82ce4db45804a29cd5a6c1b30920155b0c2cba37b0e007ab82563947001918414ad21290488283032010a06205412a) (c2h3N c2h3Z
 (c2h3U 0x575776466454064175314201322350918b4a76259b2424e1144c863733a0844862e4d5902a78826593a80b451a48401cb28510673a49460358214c1301012a4e9106105082a01841600ab) c2h3Z)))
 (c2h3U 0x391b22a293b22b9bb02b03a3011a1908bb25128d9c012c450210485637ba25c884e8d4a4370604b10c08051618ede89721253b10a9ca5c12a25014b73a982652624854ec2a4729704bc8c299c494e6d20978a85339289cda412a1301b47a398625262249f1108904502240a20612c0d2148) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc82f04c2aaecae804aa640c886264e0ac8751365426064d45a9cac252824089ab0bd59482504809407621ba895a06033c01085048bc28248184a045040e22811408b) c2h3Z)
 (c2h3U 0x563760624534651760752014312534261802b935a7868842b16c07432e90b070091c6600da961880ccbb25594018c25016a70b45361898180274d520ac08a109048a06205021601180aa) c2h3Z)
 (c2h3U 0x339030a43129bab43aa1b298a12188130bad581a44b0a6a02a6138095b75c2d00c02f6b52490c218a15061c2a5acd84b10904d59b238c2d26085069784ab135aec0336e6043490cc1d28116484e019ed6ea1420b849c2d5b306421a9563784b025f4540c60556f08b2be48a0dc825452e197c110902339ac0d4aff0a4834607b1a255fa0598216010c101500aa0888442c3b22441ca) (c2h3N c2h3Z
 (c2h3U 0x736153264505645021231644535a1608b73299c614982f180b006185024c42a024211409207002b) c2h3Z))
 (c2h3U 0x4293c2b3899b2a033933aa31a0a11009c048ad23d991a5c406a7938520414bd8092d047680a2e92a092824de1914492ea8254812bc3218a5c50123a86105b492f4980aed085367408dd221ce2a4190ac52da4259bc54b2a10254098140a735698b4ac129421211102c4082470049e2e0144149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc286a86acec448a62c0a2487c03105089050a189806e451014212809200e00c) c2h3Z)
 (c2h3U 0x32ba9b22b3b01c0ba30992210091acba142b188547a700830b274951a900b00826f16540b3204c82e018a924dd63c182284bb0dc15247e18420b853617948e22458434212810188a080c5962301600c802a0cb) c2h3Z)
 (c2h3U 0x167513626786274055813245303261421907b583a673301508c4356a126f010916c9e4c51a016da1158bd0134229bbf2249a75164302b76a44314b6324e806e904846941dae50a1df01605bc1ca152b33202a8506a3b427977a053803301089060eb050420c1c012a08612a) (c2h3N c2h3Z
 (c2h3U 0x7462062464456750161535321302421a975b84308de04d82940310488484260454043039a0e002602b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRLLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xec6ce808ae6a2acec0204628648a5831788a028c044425022416008604a01c00b) c2h3Z)
 (c2h3U 0x2a8048ec2a4ace4c24206ca866966c8542f0a0f45110d02a5ee1885e82209db120d3ac03d12824309ab782617a05039214c121ec10a406203801480a407008a) c2h3Z)
 (c2h3U 0x323a93b322a43ab02b092081a1198aa18d135ac0397e8427983614a052446a801362a5490c67c91228a1e5ad40d13782941481da2bb0aac05143172609b5a40a093c0327892080c5144882061c010a0c9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x566456127465205043563231142469325a0b87a3402dac9405030c1092080660258046011a0a209402c) c2h3Z)
 (c2h3U 0xdc991411cd5849c1940495184c8d0c1055ade0aa5294858c9d133a02ca00a45936270ba48936119b85022c088428306024542280e009200e06b) c2h3Z))
 (c2h3U 0xb06c4c08ea8ece8246ead0a0022664a8562ca94e704051a805a0ee865c810df2a009bdb4812c21ad52068b3a19720437c980276ed204b086b528186e894224d0cb212434da380a9517330186b9470152a2e650291452f602c66f44a22d8e9094640b1890a4154bd80b19bd0a88b36a4251902c614332d0c0c148224884600b008601a189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x722314630736455601541325462ba983025467a36229a014731809028a081c48434029020612408a02c) c2h3Z)
 (c2h3U 0x23a9b9832ab3b0240baa3100a299118abd24b19458c1ca08ab6843952177381a14648122af70d483220d8482add16148314c0a51b5ab94010610387a15296b7de09588130ed40a208186804242500680320ca) c2h3Z)
 (c2h3U 0xf0c20e4cae2ae664ae08208ca68462540336e864acc449428065ed0c959889183d8c523192cb4a0d07b184a6325969416172d142860e4dd81314d19caa0425b30235cb40d2183937602c534627a81096cc04dac3501028c0490883060841231402610a) (c2h3N c2h3Z
 (c2h3U 0x31b0833a9a22b31102a28891a1dc2a3d300994e15023845602917b9269058517290848888224462901820e003401a04b) c2h3Z)))
 (c2h3U 0x203293ac331c242b118b03ba2aa0981189242132d818cb8dfb007958134b20a23544004d122a97463d250054e026dca988e4303aa01509c5c91b8245b671832490102a104cf74810a722810a2815862e5c8c949184c185b20d291001485304968b17a2280f10d56e8420724a01c2e1690819ce4938340c4d2815ba312605837b4a98510218c078f0d4b2605624940d0d40a9866e108f0162c34905389d92401c1b536840a27246035921012c8e510308244222142248) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1e18955d95095199c040d4490c508e28d5c65180a89c1231d2c4d90824df504495a30176829ea819d232810148c464049040c3102060a805206b) c2h3Z)
 (c2h3U 0x1d459a0e11c4d5159c501cc104894d89aa26dc5508e0b4120228b1cc59542980c5a7b361082481500d6a070f24c830808321c90e81a455990431a4d3958430b4108342b093768518320698037a0c0495088844220a0c40920340ea) c2h3Z)
 (c2h3U 0x1814a0119dcd584d89591cc50854108de269506d88d7d4185b9b010a44d2f98144a16035978b5ec9400a6d4496330bd12085962d08c1e57821443b10ad5c9a2e61a03671952a8045aa305881611102a088225204ce2a01900340ea) (c2h3N c2h3Z
 (c2h3U 0x188d1441d5094c1dd9c04c994d10482e05da568d26f6803949ac35a50caac049b58a3240679a10491a6c209108426045404884123082d001c06b) c2h3Z))
 (c2h3U 0x50710526157761472624524310343594538206ba743f0912748256e10a8720324e904ade0150e4053959cd0832c21e32097ab152364842e6092f562a468d085cc085966ae10c810e8541883152bca5a1a08c31062a5749b434115b01403060c308ce5802a0212122129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x726454014685767153602343152a58b7306491a43019823501240c40b946204121421280c807000e02c) c2h3Z)
 (c2h3U 0xc206cb0c88e6ceaaea4868246042b6054e9032d18a502add9601064e3426033854c210d9c671c016b8a9034258cc303805501051022c20a408126104ce22813408b) c2h3Z)
 (c2h3U 0x32943ab902c0abb0b283b091a219a01100da1abc34bac4842014b357869758888d3620650b48e95014086d0d61e59d6144010a59ac3cb3ac24896b1032584a74a4141362846f4acdc02a242c508e9d95b805204da091bd2b37006890b4123a7656e00c9c2124101300ca108446084423a603814a) (c2h3N c2h3Z
 (c2h3U 0x15277612650426162431350543024376a9b85a12033881425209110c18a209047c20a809404c02b) c2h3Z))))
 (c2h3U 0x41a0b3bb2c2119433ab44828a0002989121c381d5b092c8b883054203a97b8118f04b0e428a72c14246090c95e6e1869041c111950db424828a98213287b90a54618501574842e700b23020151c0ead849645c21832101d4bdc08c7425b721453960a12284804af370c34820d089ca86da1241454a108943dc852a30c240a6a42173805918080ae80756c24b22e08c11880ea5ee0463912bd90a29cb0509122420579b861a41064444f436d0920a2a4884861ee4295186110553210b9c02c8c0205a9403215786142243f8022421813210c0d00a80862c8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1d4d1d948d594918000049058d50c96e8c09da6128ba20dad01933ca4517282ab532067489a2e249e311c080c40a2061221180a809406405206b) c2h3Z)
 (c2h3U 0x33c2a01018bb232b3b1a10992a11a80ac81598d343c09c20b6a9047385169580366ac853502efea0a14c852ac1a25fb4115281c23c90b40762052a379601b45aec034810289108888246085044303e201e0ca) c2h3Z)
 (c2h3U 0x1195d5d809c80d598d95d0084c510ca615ae9cc8515bf001a2bc5814b52bfc044375b80926a57f410a82157264f0b058410d95e2486ad5db01350993c022dabe406a631728405b57c4153270c0a508825884420b006801a0e9) (c2h3N c2h3Z
 (c2h3U 0xc6a0e6ac8acc08eac224806244a68172d4e830a530e1810224a9d6cda63428133cd1dac084b0814ba610483279982611811405300d6248828624819010c03401a08b) c2h3Z))
 (c2h3U 0x74502185354167646770163536015242394b5a2706313f560092c1436b0646c2820dd081ae06a4f350215b23c841ad1f9902b29a16805733f1202e0c535702867520912280d46589cd24052b03a5149c09e4806327b69804a13bb00ad3608b14e466d88609255e840ed8f110a2a193b580d49de0344871093b2a63a402b821180d46a883202501180a40921a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3310b0302b13a228209aa990a1902c891b5a53d1d450509213b6a47a3a511c0f181070a109406204c030828424212209204c) c2h3Z)
 (c2h3U 0x1c594160814cdd9510dd9cd09810454920dcae455821c540051b3a0942cad1a109b0a827531483b1094526f702a08dd6051d854ee82521fc2221a543d9030cbf92c0849210b3a7589e189841205082e0093644240c2e020a0580ea) c2h3Z)
 (c2h3U 0xac2684a10c4aceeca0c8608286a62440f25747082ac88c81645a0d282c9cb912130bc029cd5b5222287419a3250b7304306c4813750aee14192c8524d4219d7703148d205bc329b87025b3250a69784698047d8306101ca048508283082a021212410a) (c2h3N c2h3Z
 (c2h3U 0x174656740656187751302134524328b65143702a9c9501172641482af401211c94186a4e2e7ea40a1598b0454bc81284245390a81679d012382109ec10a446024c04243802301500680ab) c2h3Z)))
 (c2h3U 0xc2ae08ae0cec8a0486ecaca864e46826402032c4ea7708406108425895ced2080c209dc3010d3ca8eb80ab386012a7591d7013432c4e6b168405112825894dd2e080a20a5c30150cba8eb414438601a25791d6822352c46eb0964049102a588d5d22c809215a430510cab8eb22434860a125971d6445841421108c109045023f020e188) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x80ea4eacce2ca8cc62682044a878414110849048828386665082901a01500c800c) c2h3Z)
 (c2h3U 0x64af0204a0c48ccace6e8c2886a460370068b2ec250e64822c0d255d8861cc88430cd9a2b904065106819b43570280c641803405180c0894088452048231e0f008a) c2h3Z)
 (c2h3U 0x11d8e21d0158d901145d5944808d0c86a0d892c41d596c605bc900c29a53368603104265a987684304f4770a0922cd044882dd4c4925a99e838228155b44b9b160616029a38154b65c0b1803621014d58a8082440621212208c0ea) (c2h3N c2h3Z
 (c2h3U 0x3421b200a9ba9bb438081929092228a1539b42d84668603295a7406b19d6c112369054c6e13b1222e1da946490e5f9303a12c5d184b4c20e0b508a72613494c185805728a808488224062520b008a06401c0cb) c2h3Z))
 (c2h3U 0x56723579450460686415723304251631256398b1a4073868a086d220f16a46a1060515c0a61acd419183d1ca0ac59328d21489b5a012364502424872210d564a92444416d8ca61e914504643d90ca81d328708aa031b4286575000a87520f048c2a8b40c61848c165ead3100e412b00cdd1a26301a73806b91a5451802ba4d481121012d026103800d00861a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xec8a6ca0ce2c6e8482a606e2845403301089051024a3a9806405144a028414800c) c2h3Z)
 (c2h3U 0xd0a8ca4caa24ce800e0422868646ae3730a1468d218832cc8669c1592339028c1d3caa35948b0a2a4259b308768ea08bda1209014a4280c6042301120d006802608b) c2h3Z)
 (c2h3U 0x1d1405d95d8c990990c8158cc5504521d425aac9b1242490a0339d42bcc40620913576a8b6b801dc03365088a808506085902120c202a06a) (c2h3N c2h3Z
 (c2h3U 0x1619950559dd819d4d040c90d49086692c04995e276c443d59a894a304932890831ab64597a22093a034e8c0498083032028425014402601c06b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRLL : E19B.Tree :=
  c2h3N c2h3TLRLLL (c2h3U 0x563854866384207540765347673241310229b6451378a0c3024536c8a26f5018604426d1855ce2830a1104da30ab9d406142175068ba21430c0580c0ea875304217ca42c1d168e24842f9303102ba1d48d85e0c26205743a9b10bc182a6c8f1420521742494d91e2842482e848d1342db881c85d062a2685b710930ba0c3c01281150b008a861e2601a7) c2h3TLRLLR

set_option maxRecDepth 100000 in
private def c2h3TLRLRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x67053506246677514510441232563513284a760b8e054142111f0c0c04b808486084822440a407002b) c2h3Z)
 (c2h3U 0xb431ba4380a2cbb2b9b29229811a1081d9538cac23448a084231a06b795a5109624e114728cdd16010e8656da009e724854298933d84ba6282b418392a5076823416ca2e469120f242c2add498c2521e2851031c5213a8cbb2094793852410ab78e10d805481211022c5a6202882061820b414a) c2h3Z)
 (c2h3U 0x7610845575635622737466052304314122036b517a4835312040cb6f092625e6206d1a46280c9d2dc282c539185b20aaa848a5971b843205410830ce268b7344a9a02855aa5c120c93e188012430dad49a891508a0754132b65180c3441208d8ca0283035006802601a129) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa24c2c84a84284c662aa860d90140b281024c40a0c8227004142121f810600c) c2h3Z)
 (c2h3U 0x323a9b2091a2b2010a9831218aba825d0b4494922419630287a51b92c2838a1409141006f1484810a0c409807202c04b) c2h3Z))
 (c2h3U 0xc40ec0e2a8e08aeaec66c84886246042ad2563410a6e69e051a4ac6a014dcd3c06491ad2583c31995109235a40b786332a1030947216ae45b51406128e6c15c8b6a2448251bb295c148442495018ba27332c48967012ce48346984c2ce02589d068d309441884a3db129a5054831094b762534a0999016010c2c4080a53638020c148189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x420c686cc0a4e8cc86a086a4225821203181048f5088880642228412c0c201a00c) c2h3Z)
 (c2h3U 0x3ab22b1b4083c32ba2982a09181909233850c4ad92390980a2785b916047d254102ed214696ad50622e24a99d05420b070420bda834d1c3c0c897a2b5184608a20958054110a1042e8a92085026410c0320ca) c2h3Z)
 (c2h3U 0x8c0c4e2aae88f0c0ad048406826a264e6d4a320490da1805961c492e825a49c055929b4ba0c3642886b28705194361a50404eb14c6368da870289255e0d805a30d009354ba059c3660c89401627b3a861c145a014e910301490885082423220c08610a) (c2h3N c2h3Z
 (c2h3U 0x2b3abb2881a3203b9b0229191098a2d9b0c39024c9f1888174a65093297a30526f0483614d1c444925c29a2d44a4108652ca5900bb44f40c85a93180674b9e6099969601083014c10a805024c424203200e0cb) c2h3Z)))
 (c2h3U 0x1519cc50d5a1e041d8195d1521e008c4c8916509e0c5ac06a54010428cdba518e8a401084763259a233440e4c72b1416243a542e5689ce118083ca04b02dd21b940ef91028497a0b6511f70a15284f062d60351a01821466dd28c7432058423b192cd1196204263958a0b121caa032b44e708c041d5005816e90dca077a881c24bd05b288fb450413a872b6090ea4910ec684b562039890899c425692e08c1114920b1b842d8e41422514ba069781340b181e6084223501881240c2068268) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1d95915d91d59901d44d448048d08e2900ac58d5e8a924215029dc4bb4c80c121b405a386799a1434412031150a0f288c040628406405803206b) c2h3Z)
 (c2h3U 0x18c3ab2bb03cab23402a1810a1a11890842949a33d421c403928b17a604837804ca1096654e3082122585eac120d60fc20d15a3042c98b71450017a4b6935283c888316f492c6a104d0199d20ae840e5fc0a42093501acc5b77051b65a821097482e099728c10a029404c040618411207404a14a) c2h3Z)
 (c2h3U 0x2054673867308573617461342515402150b632a4795b5480f4c2166b128b8e8806de2a50d499715008c131cb82a52d7940b846173a2095c3241436f2a8d064b808a0a19d2d442a56f91215cb842a1b52de2097349b206a815ba40b815108d00a0282862031020c1e609812a) (c2h3N c2h3Z
 (c2h3U 0x11d4d4191959500d904498c40c891418add64d2066dc413853420ca95cd326079504623ba194410b621089012a0298087c5104063402900a206b) c2h3Z))
 (c2h3U 0x19dd15914c0c59884c80d0958550e2a6c8415d90701a3b192dd084a20f03276325ba104941e06388f621050d408304903182c01a0069) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xea6c8acca608ee20224646488cb4ab2049428848185103802601240d004c01600c) c2h3Z)
 (c2h3U 0x5686736170568435574160154423223a27456138b97a7218d08b6052f46ec6420ac0d1a9e165e14820d3a1da83143c380c89a0273641589e248b612483470efac1315c2a5a086d22e01324c5b2918853e901c62397854b1a8b602d8e3504c0891060245032028410a01612a) c2h3Z)
 (c2h3U 0xec4804ae88e2a8e6a06d0206c42a864ace07703344b9e480a4de8558121bf2a05ad043b0c91b96444230785a4b1671680d51626408f2ccb8681a48416dcd299f0b025b9934d2883a3068b469a80721573e0558111a6d0084260446841223020a11810a) (c2h3N c2h3Z
 (c2h3U 0x82ca6e28e6caed080840ac82a4664a0d4508e6373aa08a9a10ca405ee3428154592a49b835023025b1a46897039f2485c012aa9808608125304423401060d001c08b) c2h3Z))))
 (c2h3U 0x45287686241876300754635817513534022820a713965416b2136c32f04087429e4220829c4da5505ac82db0cbc1201d0a7904820a713659416b2076c32f04861429e40ac695c124ca05a404d8d2b821c940b4805b1a57043298169007356ea1084262bd2226add420904c57a424d5ba8410a18af4822938b07154a108310527160ea294210610a4e2c1d5068420c148d903ad21c09010991b20754a3812020b23640ea875024040d148224c5dac598642290449b8b58b30c44520893761b1661858c1500e0082248247c2a01422a8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x20b038b9aba2bb18b2a99321100a1d3a9a348d814c5806b13782650a49a080d841301082a809028306085e421609802a04b) c2h3Z)
 (c2h3U 0x2011d915d519d95da1484144c08cd0861e4ec295891fc680405b91ca50b3f3908751a06428b95b2224c1368650a2efc8429ed51a6048e9ee04652581341cabb6d01698a1047b2367c601d4091a1006c729048887004842c020a0ea) c2h3Z)
 (c2h3U 0x106a8ca6ea082c06eca8f06ca24c064824c53014a966ead2a012e4d49805e958d02494032d598a2b3a02639a074b52137ae00c10832774ae64d88288c59d66d214c9c0513a1b5ac48a9e302412a5b0978349e445035724ae06ca0464262cc5a9c1493f08903db54a9c10a9503246a250178b94920638a120305091e4824302902481c0189) (c2h3N c2h3Z
 (c2h3U 0x40c15891d149cd599d5188c104c84a815ce2c51a5a406589ba40514b4ba248b0726841539972039a01441181024c089568a072028424808a06b) c2h3Z))
 (c2h3U 0x1d95805dd0d9854601cc95d8808d114c49589e44eae10d69242b13c89dd421ad2447ba618509343d2450f74c30b20687a48922d2a40c5948f20a445a5481b0a91e41448a1794b32603d0122842af4136d05e81250855e82e5a0bd022d5ca13ac1881e7019ab9427538103ce02b91d6010a1042c20a024062641c0169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x80d94dd08199d445950d508084c9e01ae9054e8ec21192ba5884d351b034712034ab895a3c04d821403141018c40a089808067344882c210a06c) c2h3Z)
 (c2h3U 0x567107643716771430565324021254303971a28b65679241440c962b2f0caa4041d1a4614cae004304091bd34a85c45203b3542a781098880c9901409024eb084430c18216005202a0aa) c2h3Z)
 (c2h3U 0xbac12032b932239a301b021a990a895b4039ca920b1eb0007b1a6358246695016610d4528a2e36481a96009e50edc840542d891a033d2e2290694a5b0278371e0178aac10b008444844422242181d010c0ca) (c2h3N c2h3Z
 (c2h3U 0x4c28aec308c2ecaa0e0486ca6624971234406ceb3821426c9da8e014664409158a4b298544fe80a621a48705399f4215e4883052049040638022214411a0c208c08b) c2h3Z)))
 (c2h3U 0x6513587265878302640547165860432124340197635b2827f0c172206b4c90435e0c291c6558eca09fa883d98832d2410d74180a971356b2827e5112e0634ca90435c8a15a691c482cca108942a4d13885994208a68a491270b32840c552c84a62f0033c0f260d89146e809681d39400cdb5218ab034308467a1b922180644a0316d34862ac0b0151a285ee48860152b8c034dd218ab01c5368417ab92218035c0f2109404a0388242122092228) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x38a312b3b03ab2382a099a11a90b13aca09d45d1b84215490b367a8a39045728c04a809428184c04122502061900a203404c) c2h3Z)
 (c2h3U 0x2357745753616067452600452311243a73841250b663430962b2684e1510dc321cd92804a5621d8622415b50b84ac3a0544759a2b06138040a5e8310484481854040c27012204a0160aa) c2h3Z)
 (c2h3U 0x684ec0af0490ac2cb0ce2a6648842136e90c744a2c2e242ca8e24519d58bc4245211a885b3b248444a2658019b763b084168f0d46a42c2d42008ea2505d958ba811d312c085cbb1d4449a2435016b7648885c412029026085044823402a019007e10a) (c2h3N c2h3Z
 (c2h3U 0x301a39a2b0b3833baa9288111a2098b8559424a9ccde00143897b60a29d144114e96a7240333a8402519d6c60aa3eb801041aa3d34dce5501ba74862139093462128110501a9f080c5024884143082440260cb) c2h3Z))
 (c2h3U 0x3a34192b0833ab1c202b3992a90209a10bc9b0520c2da0b642b51826047a34e8c807708ac0e3449cd84948e69dac611393081bc2d230c95a69442b4a853271964d0824d4b6712804e89d00ce05009659eccb9812c9b0a450592712425630a4b27184e042543640ce72909341891e8c6e596091801c30d1ca3da8126d0320596b3741284540478114412ab104b4050841219001c1c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x16067756574453024350121643237954286ba1a38099821211109082fc081441222a1301060a404c02c) c2h3Z)
 (c2h3U 0x5736236454604671401064523235112356047ba88fec1053462f0c08b19d2208dac245216a3da24128d245b183c6c1880261a45937b90a291a055e101284882260824210608c0540380ab) c2h3Z)
 (c2h3U 0x420e6a8ac68ceac042f0cc68a240486a60f6c51282e5280858a166cc1e9e0b01029421d58cb3c0403394b627085a78a46112482ed606acf48490aa414c6e1de383809d92cd3a033c6031b5239607a14696027809203141030a5092059a28422804c10a) (c2h3N c2h3Z
 (c2h3U 0x3b32a8b3833aa2a2bb109a2019190c584ab8951a481188b1724a683959aa305805503209030e009e881245042428201c04b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRLRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x119d54c59811d59dd4c050950c84c8e8925d946c28a8a20da504b29b94c01219b08a73142697a047d0b2048246204844503101c00b206801c06b) c2h3Z)
 (c2h3U 0xec42a028042cc8a4ec064268a6a90f2946a16c4f58a816d069ca024de811444ba1d02d933d61c054b17a820397a02a19390c0c82a4460842421210608c04a08a) c2h3Z)
 (c2h3U 0x2b43b39bb2203ac082a2b1bb01909091a3c09b48515aa03988a1b9853604754b300763093404cea0a421e0668c12c954c44409c504b92a5a5c38018056a3297445450292500ec2b46ab062adc40a4d6a19538c120abdc3549828410a9b6805a14733981183280e50a756a5c2296609ad1ce84aa842abb09c20515a6d083b506718329444a027c4d0829808124302a82421600d01c9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x70caaee8c6ac24ca648286418c1405203108c02a0890472048828418207e00c) c2h3Z)
 (c2h3U 0xdc9018d9458d00c0941845548910c9699041e24e511142d05bc4b091cae11447628a019b5936185b13089060c0c8c05204822440b004a02606b) c2h3Z))
 (c2h3U 0x15e0d1c41580c8d18d09d95e004d8885165ed505882a0a3f003128a3d4598172680625417a8b302e4c804b5203668ec675240968246cd1d8cea285d01cbc32909c62a0ba09378652138c4c0a6493714c2e6b0260d2e8a56005ce584a2994a5c530b9ac05834b2a9580173960a9387060a1084280c62041a248054169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x574606375736575034122164235810b6475329a36921635088c08a028845021d010c0a206804601a02c) c2h3Z)
 (c2h3U 0x33aa243bb00b29aa32381818aa11910d2824b4139dafb4846a12b58043983c34102b2c5480f714c2c15e0806e50da1284a05bc148d1b2c4a0381b76498a0257cc02be251108c250249044828821218401c0ca) c2h3Z)
 (c2h3U 0xeca6048c6c48ae02c0e8c202aa8664482e1525076abcb2010289645ecd9bc441084194d2a33adc700a5864b9713264ac024f70c872a20c51212d29e1814c4993a408b51ac013ca37e08305297386b1a6fa0334112ca8a485058044442831016001c10a) (c2h3N c2h3Z
 (c2h3U 0x11e18145da0d9118d5c8c854c1504ad69248d841e3b6023d29b5c92084eca404a0531b28799172802ed254b06093c2421ed518e086426ec212b04a1d0c15cf880c1403628b7a59e9015103060c10a2098080674c4221300d20a80eb) c2h3Z)))
 (c2h3U 0x6850348755327044677256563140112643227045ba3986101808eca057512861ce810e51e9ad480483a301ca3d5b290090745072831a946b51c8882b0e934c605648d0a0a2ad0e41d9479a122c3a4b5181592341828ab49307651e682900ce84a7356488a82019d148e6ac9114830c4921a85592028172016a3958b1b84c0e402c752b16370940d590aa602dc6d92084da2951c3b0ea22409b45a238761d4429267190c04b0061028810c01a228) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x312a2b328123c2b029a19208990aa054dc339d190e0a1039876542a300c3f030910490248848608184a825413010c04b) c2h3Z)
 (c2h3U 0x11abc0ab84382b29893438819232219050aa4b9b142d4a2001a549376825a9241608f04346b3078a80658149e12cdfc1415824390d1acc1e260196502784b37f0485680f054272b0786805a414a1d0edfc0c0da0439509cac1e1601695028743b7f02838071b8c10a2084860842221406405214a) c2h3Z)
 (c2h3U 0xed0a60ca8410e682cca4e4282648a60a134f0966c2bd70094269e12cc597ae0082d4c3a59b0af5a0205a9874b3165eb402ca94212f164b752099528425e0ad6ea40ab5200cbc592dd30256a4019782b5ba603241181030c18a205203082901500ee10a) (c2h3N c2h3Z
 (c2h3U 0x74652256605451651360433124136b0745a2992c1918051490a1012e8a92085050423006601c02b) c2h3Z))
 (c2h3U 0x53067268042655407675751314203432117a0632b9854490151207456e8a28aa00d688e25ac41ccc111453c831a8a11db13247016a59b82488260a34612ce90490c4a856881cd1a61210945a4938d1c282391126a95401738247c2150ad426416928f440d690c1e45a09180464dc2b950a3023f032154829760ba4820557010c1028cb294080c28818404a1a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xae8c0c2aec8ecae4268a6462841805431208c08a208126805043022141500ee00c) c2h3Z)
 (c2h3U 0xc2ea90cec8c8ae0ca468a622064452f4760d0831ce4116e9cca051a6392822a0c943859d46908a21b9854a0638e201d9014110430248448326045e830225008608b) c2h3Z)
 (c2h3U 0x6ae10e482a48ce682a0ec2c4066ca49424617128acec2842884c2e25159d8488109c53da4ab339290501423986b771e51006c8374e512eb8a088c629ed25599c8c8288211cc35bb8f18806341ba728975c305885109012e4a8301820d00a806401c10a) (c2h3N c2h3Z
 (c2h3U 0x1c5594a19e09d8490cc510c1560ae5d90c416877004aa118db43850cc109542316b870a19811243105088a0498284868054043e3080c406b) c2h3Z))))
 (c2h3U 0x13a880b1aa13aba3b1a8b21b290822dc4a3150838c98487309618b52a197088e612c3164b432e108ee611a8841c64a2821c830dc2950cb444439061b825a196885c01223140a4091278047c0c20c8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa4e0ac6ce8c02a4e86286c64842a1809281051024a0484283061056022819e00b) c2h3Z)
 (c2h3U 0x734736562067454074612015254132365930712a4b81a414f4d70802526ff8430d42a11c66d9f80341cc510da283b1803261a70b2593481805593324100cc40a807004a82061841480aa) c2h3Z)
 (c2h3U 0x306ca8a8c30ec08f0e602a8a064a44286acf6534682099ad018ca91ec42255fd881d4a2b143882b4b00ba057381269591480d3744a1028691e842c295ce08659644a035cd1280c1a247910867b29a34104cce80a6548f62112afdc42ea5158a1c415a3802502b9c0934ac864079ba250814348ec20814ae70432cb21501ee6894060d123a882a1c03dd490a1e3300a9458b32673f66400c6e48b3174b30911d498e42e904eb91801b3922c4d5acc1487256390ab143ae26195850441230220c1a00c603402a289) (c2h3N c2h3Z
 (c2h3U 0xd01c99409ddd8c595184950c4c10991cec6a254a67404dd32b811a48ccc128b571a846209964231c01205141028a8092084a60259c4600a206b) c2h3Z))
 (c2h3U 0x3b2c0ba329c342a082b3983a01289a111d944a89d3381d6822ba20456783140301356d02e0a86481d036542da9c4e10e02062093cb2d598206409b2659384a103c680ae10a6d749245602911e68ac16058ea042b1cbd890425185034a70845b32963ea064d2e365148a68140754ac24d861e8e400e24d8518c293a04019a3072b658143cc02bda1208a406064502901140c208c1c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc02e86ae860caaca0c84862642590161d0a1042a028888304c034019012a06400c) c2h3Z)
 (c2h3U 0x23b2b2a1aa02b031a3011188aa1904db3ad11c0c549014b97652a3188a8c059c9410a2064052229406405203800e04a) c2h3Z)
 (c2h3U 0x26572376536604725140615233415a3190842b6613048a6f12d69442d8a08561a49cc106982030d248d8341abb5d034b02a87953416b20638057a0c08a5090241620a14411808c0aa) (c2h3N c2h3Z
 (c2h3U 0x1cc58dc81051d1d4559585080d948d629e40d0ac65d90c3d590ab1c24d0321190a36b521479b823148130104b014a089e464040c20611209806b) c2h3Z)))
 (c2h3U 0x468cf0a68c2ce48b00ad0ec02a0644862470ea8214d658305096ce4691c18a8e08215c51c80b294ac0432875410a6b2c1428a5672348e0c54684092e28e40594a550210ca533ac1d95e83476b90a134282a1060a8e514c327651e090dc49016e9a0b0a840dcc03a352995849008ab65937242b8828e62480b74d0584c22c6601d1a94cac1484055b2c9b9215c21410698427b3a2b6069381012cc622220c15010a098034209) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4a0c8a8ea4e6e2c826c0ca4684382148114100cf188c08064442241840b006a00c) c2h3Z)
 (c2h3U 0x39343bb2298312882b1c30a9a01912082c38d59349b9b4841b724369a50698828ae356720c51110492e8821904e5e2105225cb851c128c4303875286109ab3880069a11501089024cc66204183041901220ca) c2h3Z)
 (c2h3U 0x9229b283383b2b03993a02119aa0893b2d840c9a1327d002a653b9817067d820d0574e02a68d52501850165e0eada9c4105c89c233d2b46418b607138549269a28345ac809028447004242282141e008c0ca) (c2h3N c2h3Z
 (c2h3U 0x6acc8eaace6c02a8e824a4064287086ea122c55278320ea1a4811ec6508453cc31ad10a5c84038417a362805b95e0559014190c0c40a108ae60450232024214808b) c2h3Z))
 (c2h3U 0x8ecaac0c20a8cea8486c660426824b750eac472089cf005a148e5282dd1a130448a31ad03da432303a025864b1938a1455012acc1492084840a252182118089) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x39292b2b08ba8308a9a23191a010dc930229bd51c0458b92065473aa38047e010910490228848608125024a045033c2c004c) c2h3Z)
 (c2h3U 0x1e01519d499d0c59d4848c10d584915804a6d0de247c223d89352a401c8c814327a1b590688f4099805211042f0a8c04242441841700a201606b) c2h3Z)
 (c2h3U 0x2e4ca6cae2462eae0ce80068428c6a4ed0817424b2e4a4099e012e84a55c9480bc48350a1a93c480a87960a143257890120ca65429712ee902a4d062c9429dd72049ca40d9283d3ae20a60523a14b98774413c68b006802301981421240c40a200e10a) (c2h3N c2h3Z
 (c2h3U 0x159890419519c81d55850c950c0c864549adc22928786423a91d8b454ce90644b5672a39818d0069909421083050c8084483061e5403200a406b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRLR : E19B.Tree :=
  c2h3N c2h3TLRLRL (c2h3U 0x2c8ec40ab06ee8a712c24ac8d006a48206475128f6a0c11aa00a8e251ed418234c003295a1c3d483888413a89475b6008cd00347128eb6c0119600594ad0de2681c2442a139cc085d070283b163780429a0b8504a2c6f004952170a0548104e6ade037101a9239cc085d070183b613780429a0b8304ac26f00495217060540904e6ade037081d10b4a821c38390c31324ba705960b4185064974ea0d2168306c4090dd669816844c08121bcab502d086a32504176890da08788104303484482a6d8160287) c2h3TLRLRR

set_option maxRecDepth 100000 in
private def c2h3TLRL : E19B.Tree :=
  c2h3N c2h3TLRLL (c2h3U 0x967503184537286130647876147356015243289b24a5610305ca11136494a2c060b941226c9294418c172815810b1acc3d0354d0b48a67921050689916914cf2240a0d1312d2299e440941a261302da11cc3882249002318b74a95046910046316f492a08d21008c62dea51411a41509049bb2a582a45027105836ba90588904e20b076d520b11109c4160ee9a416221389c92035d40214287139240b6a8042848e27248174d008508a24500e9d96c198683920985d32c0320c8724130b6a58064188e482616cb500c83095908062ea4c18848c0add03b21c830089815ba07463906010b02b740e86d20c020d42d8610ea4817814a85b0c251c902f02550b6184a93205e04743d283140c027004c02603a7) c2h3TLRLR

set_option maxRecDepth 100000 in
private def c2h3TLRRLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2b33a2c0bc1ab2331a1099902092b53992c480a4a4c101b7956203a8a22815409205181050d008484e634023811210c04b) c2h3Z)
 (c2h3U 0x189d19d949c05951895410d04c84ec0a5cd85521ad0925d2b91b480a3b302542150a6b87960a02d901687061018c08a3084455018812206a) c2h3Z)
 (c2h3U 0x1d161458219cd99d40d15949c8c508c05025d944c92ad4a7000bb5ad249811684038b92a5736014d8212c4214a736f0a80322dd9410e8a254e8623895259834aa5b0a864a17b285394ee05312108301cb008488306e450202a0e9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x86a8e4a02caec262cea64c86409b01405023018c088248126022a02501ce13000c) c2h3Z)
 (c2h3U 0x2ba0832b3ab2b211189a0190a298b2dcb95424937001980754b326928a058492110a492089051e4c038024222807004b) c2h3Z))
 (c2h3U 0xc46eac2e0caa90ca084c0ea606282644972540e8306a5ad881815c626cd08ce301152a3b1c80c19b44170163852b942d4842624972d0f406690480d1e6a1896cb315004a90d1dc23999282a764219530b2ac449730c842ea606608181688c59ee24b2850abd021cb594197049b70643a582129e053b194030c46804302602061a002a189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe024e80ae6cac8ec48a608a22476011050a1042c80a6c91052045038209803200c) c2h3Z)
 (c2h3U 0x48637365356276504157304562131423b461a0785289c9808e6c42b35010d91212da0d482a45f5930194bd230dac3e024198ba36402175d2290212d4648f0ada043152584caac1e2687010dca1bb50444f0c13a890471b628080d1a63411109084c087041300a804c01612a) c2h3Z)
 (c2h3U 0x4c6e8106e9028ae82ce0aa8602a4c472a50ce15686d956016d2419ca0c5acaa085122cdb89b3545408641509732a66e882c36a9301464cc50849d4dae25285b2202a5438109acb31b141b186a7590436c60658054032211d8c3064048420c12201610a) (c2h3N c2h3Z
 (c2h3U 0x10d19545e0188d59959484c490c1148e41d8612e796202bda4981530cd4260a71b620395495c48940521106100ac10a449086022281b605806b) c2h3Z)))
 (c2h3U 0x90ce6af0c6c4e2ac0e6a0c6a508240824875642aec0712436862cea195c4824865084894351a38290ba08a4269137b50215060b00e697254c2b2069d816252ca8484c094c031aba15090880a8b35a19246020f012c712a82f4041f9420e92d62405c845a0c05b4390a1cd0f43807b13a4958062066102ce691720a441894066ac99c11608290c433ca8559a110407041507869b231ce035981208c4e284222150128098208) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x33a21813bb21230baa8929ab01a1093455828bc9cba8146931b0a4287972829c011110c1006a0289078c2300a206405a04b) c2h3Z)
 (c2h3U 0x5347571464770536604650121335242813095b746a80703122c090b446ef8d2129a404d4a12e0520c49a2d9530bc40b24472943a108565c8017ac300cc045224502242181901440680aa) c2h3Z)
 (c2h3U 0x551c219e0188c4d915895d94c914050ca89e1a44150d5d72029d04490dbb2afe2080912a65b4356bc0126e57420ca88575002c960ea51d8fce8053043d9ca89183c3046087b935213078510b6204d48e6ac304256c40a990dd58604410db29a4bd296a400678913b24559f440572e86ad0207de501261da94c82d66c18498c3aa505b2c6828021b65439a752cc814cf123664a8b3d882ae5d0d96004fbaa0118c3ad2035ac643019876a352b059a85110300c90480a7382460c80a4092269) (c2h3N c2h3Z
 (c2h3U 0x11cd89d8d580581149c15094c44d0884d5ed01aa26a0494b81dd2a0b44d3091137a4520b8992e0a5c39280a049808424c040634821208a05406b) c2h3Z))
 (c2h3U 0x376556647232661074520124014335a28345079b13b7209342b61064ec7c2090e2c2509e9850592159c10b3d2a4a0d0620671a5b498238a04b403191024f6081c2821060a80320a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc28eca60ca6a8c8a4642c60843409203141024c04a808608185b225022804e00c) c2h3Z)
 (c2h3U 0x6551477186505665748680344312223a251869b7407d0520c92344106f71788c1d89262c4d41e98c8b012b9c0a55bf51824971835a26078a302ac7522096510b8461d09601a86e5d6888cab8d11c325bbd091273ba9461808b6071497241108a8091084a8246081c00a812a) c2h3Z)
 (c2h3U 0x18554c18959d90d5190c14c8490662cdd814851af2a045b1cd0a102b0a520a01287536b9722511c012111c702890883462244820c09806a) (c2h3N c2h3Z
 (c2h3U 0x10aed0aae8cc2ae2e0806864864a420c30ae7734936528140866e1ce928321438dc929c2504fe2286479b508a218d4445e8311100c8245083202482141060e003a08b) c2h3Z))))
 (c2h3U 0xc981c15c99855d0cc91d959514504c820cac6a551804be404190dd4aa30097c40530ba71284912780424737140ce827a21048ee62819d04f42235c54aa180b89b80609b8413265a0fad0013690264cb41f59004e6e82099d43bb101b844a90d2308f09437098521a4611e0a9411203060a2081a6084263d4168) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x65326743507604627504124353216b9673185420a2e20db51028c086805024302221881240c601a02b) c2h3Z)
 (c2h3U 0xd0ae8cc26a90c0a8a6ece04268264a4616b30e2494d61125a69ca0c056df2a241dd3aa0c8433e8441a30b42896717b481250a9674e032d6c926552860c09adfb92410c32d1bcd83f624119468052b737ea412470f20d496afd01c10c9462ea41df9830c48d1359aa02ff05454a8760193b702099c4d18103092062030a28425011402618a) c2h3Z)
 (c2h3U 0x3ac312b1b83b213b022389ac08218a9191c55ca938a02b0809b76a45381924f262102052c68f4a6e8a0692dcc654a19489180a944b51825a9b221612a849753b4a82a1568ca26f0125e030490068d66e194803814a42b5081da9d061476985a31b256a05348134cc04a02930888418094026149) (c2h3N c2h3Z
 (c2h3U 0x47632054656401423656041233125063b2a851749528854876b0c2e13239105d924e2ac04a599425430bca821dca804c7a24580136b96009390148122f050c308484443801421140e00ab) c2h3Z))
 (c2h3U 0x11d9cdc01049449990d49c049594d0d9d62e48500caf4c05084b9a32dc1d8214a10973645b83b0418682c124b6f076c640d058254ade0ed8c444d80d231299aa13089b01a642533542518b304cd04a086024c02841881420e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4cce6a80e26ac4c2ac8664a8043c012211110c1006a0894089082247c21218a00c) c2h3Z)
 (c2h3U 0x339c2380b2baa00b309ab20912819a13b4a5298c15c4f850b206784a39187852002e6c5374a8b4ca04c6d21d482a6181280dba8491c5336a241257198ba3407d0131409213140e0098086e4503082c00940ca) c2h3Z)
 (c2h3U 0x14c499200815dd94d99d00050d08c946460815a90edc4e2050a1c304badb30b001b427803a5664f205034ace40692e2204a05241e9896d6d1825a0b0511bc4af218285b472630a970e12515ac60a028145804062c02300a208c0ea) (c2h3N c2h3Z
 (c2h3U 0x19c1498549cd81861cc0d150850c95cd4851a42ea7e380248dad03c11cfb302491b5a078329f6603136a7448e0d2fc42a26d4e891d825f88493d009a5cc2ceb02a27a0134b9589d605382f4412811109408905884303202480e00eb) c2h3Z)))
 (c2h3U 0x2bc4b0bab12a3189892b234038280a1921928cc5bd31920d386237109a6482514d0c164ca068e3122ca10a04ca51a816c614112c08539c95b13845002ba64538190ee4a4a8657210e2c4cc9408eea518421c9c9225d21b014a8c12024276549b180a227842496e32d4a6404c45890656c81a8dc6f8b0540b13d982c8ec15210ba62847932682a116c3348406e4d851060c81d269ac920a13cadb0241508f01229a657312b04276224962f2d4a6404c43890566c81a8dc6f870543093d982c8ec0d210ab62847932681a1162d348406e4d8310608c1d269ac920613cdab0241508f00a29a567312b04276125f0303884881445009206200e348) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8a6aa48c006ac2ec06284264c8b80352d050a889408304423022441900a201a00c) c2h3Z)
 (c2h3U 0x6457750664576315623023121052434380ba6154927bd030550f2c82b66c38b0096285e4ed1a1a9282d41c8815b243615095136b8472a7ce035403305088c1096a88464040c2180920aa) c2h3Z)
 (c2h3U 0xec6aa0e8c0a6ceeae428c0248a8626542af0164728c624815d8492ac2617dc11231dabd4084b0f2883726815b4a0640412163126e4a8cc7c5055cee61890418a0925a1d433a900b1e12176405283ba963a04792b480e0088485046040c2341c009810a) (c2h3N c2h3Z
 (c2h3U 0x437657566564516300011332224544b6982513a79cd41054f68a306d330ca212dcd4209a866612450a93dc841b4e509175413ba968295a099b85028c428306084242121480e005400e0ab) c2h3Z))
 (c2h3U 0x41b0abab23b29302382a34118091a109acc135018dbaa5dc043647ab102894994086b142c124e8946242d9c8d2456293142802d3cc1589b2608445271b8493a64b48196d35064a2e892c81552e865e08c128048a5940509b4b97105236791a485202da08d256d048828604c0430228190148149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4657603715478561523401624326b8290a5714a3e00f885501209012c029786204884142902440c202c) c2h3Z)
 (c2h3U 0x101cc9cd991d590415c55944890cc25404d929eca42608513438824adc839101254ab086738fc06340505100ac08b028446805404122481bc06b) c2h3Z)
 (c2h3U 0x39ab228bb3830a00923b98a1281992b582b89c21353bd242b507314862a77a2494ec625360a8bc432299cc86e54117885849ab83589243c304a9537601b42878606980d1030a1050e328c050830408a0460ca) (c2h3N c2h3Z
 (c2h3U 0x4273505467351404621626303421548359a71b268f201d905050c10a028486e419014212808a03202b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRRLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x15d950dd961d805611c50988d080c610ae958e5c68912202592d349b8d122280ba943576829de0c5c0508304903089084282842231e2a016006b) c2h3Z)
 (c2h3U 0x3882133a8a9b0b992919320b229853a2859b410bd0608b2103864a977a4c049472c360eb0f4580691d40eda049e828421d4b5883c2bd1502b1203684a797a4a038817010450229604a04482c022819e0ca) c2h3Z)
 (c2h3U 0x465315654236645340032121654654980ba21742100dc7118280a4063242982421480c4029) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3b1b9b12882ab2928a102310a19bcd2188142b51f881b075128936aa4210bc01209091044a369408885204c240c18406804c) c2h3Z)
 (c2h3U 0x19418c58c141094915805518c88c50ec5d0a601aa551903d0a98345ca465224812370b49a593c095a0f4310c0d008a085048231018814406206b) c2h3Z))
 (c2h3U 0x3290a0ece68aeb0d06ecca806402446820ae496731425f3201491c26ea184e46084353d901a0c96bc0456714b238a932730050eb282760c54e2089aa06c11d64dec2854209b104ab9568447528b60439138102460d2e9025746c9030d69d244a02ce1204a29b8134d5c1c3109b4536a29108350099403050ec453022818214806200e189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x506e08ecc82c6ca2c2a860a4649289060c04a108a084853a4c024222418405400c) c2h3Z)
 (c2h3U 0x860cf080caec70a2cac8ea244626804d260e5634b114e30152dca80e18606c4253212883dcc395881731208ba95488f0c042b3416e8c6da4a0429d8c654a2e278c85ad0498a143c490d0563274981a087a129811601024c8090486244843029e15010a) c2h3Z)
 (c2h3U 0x3398224293b39a233c0828a90982a190244a8d9d3935cc28ba86702953469d84106e3608a4d4d7f029c42d0e29965a66014283d8d2134b248287b3209a14685e70150cb6427214edd94224146898e11d9521442885c931bd32840a1954372a6806ce04b209121082c229087c44181120b002c14a) (c2h3N c2h3Z
 (c2h3U 0x8ceaec8a042aeac40c0442a6688620cb425291672de01460e55829ed27c0150d059922b43cc802543b701865a28ce02b761084c08a069108c041221818210c0b008b) c2h3Z)))
 (c2h3U 0x6d0ec0ea80ae87303064c8e4cca2042a86460c930b564247e880c11a562ac848fd081341dad0c820f25022683b5a19401e4a024c7174a32083c920898e2e94650079240b145bc80aa189034080a1b6439721f860501436c8724e3f0c058ae1c24550c48160400d5a31cb90fc282801ab4639271f850280d2f46250a49488901a5e8c496092910a04b39d0942925212409673a125824a42330109ec108e0248230150128208) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6c8a8c8c8eeac6a04824266a588144f301030d208142d02281841180a200b) c2h3Z)
 (c2h3U 0x39ab0a8202b9339ab213380a1a9910a32584ab9d142d0a01320a68197548146210a8334e076d0b08469245420deca0f0d03a103451ad8c301304b892351a0683a0e1939284c80a0284450445018204a0160ca) c2h3Z)
 (c2h3U 0x31aa0b9b2c2c3a303b02b012190891a0931c252c85b0158476038b5a2195e2b0016b4e6530c8b8d411ed81506608d802424b01d38a95c2ff41236a512874095b460920c6f62a514bf86149e05a428d51770c0cac3385a09d2d31051602b7539a85ea10bc532051810285202b01440c808601c14a) (c2h3N c2h3Z
 (c2h3U 0x4aaca068e6c0ae2c4c2c866048a42c26e5009357380819d5a8c424ad26f101d951cc0b23acda1882069ab78341980309e011410850289048da58046024422203408b) c2h3Z))
 (c2h3U 0x4058546187077836267645433045122137b26514a0894569810d67452e8a0895209aa0855ec10cc2160c958a34182ba362c0a12b745398634854040728f156ca6a8a458a8115e2ce51a948349b8da412d23428319603284ab54665050922e4b60748c8904a994d006de4b09120d35c0394a9a31211b7581a9362446040ce648212cb168bc80d46c812a60dd17060814209cabb522d09176a90582413458107c012e511100a852828610308098229) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc28e0e02ccacca8046a4a8684638b9403241104a0461050848428216011204e00c) c2h3Z)
 (c2h3U 0x1881518dd5d5950c4184d148108d86c1591ce284a36c120c204ad9b3d46c428b9287a630458d6055981411024c0480a6e250831010608c03806b) c2h3Z)
 (c2h3U 0x73161787514663647556245034223186b4539a2015c53001172ec694a2cd2442c15a690c861b74844ac358a03953b288236724a0b1857630248c630a5740eec202864da092d429d60d03b45082a1d9369150531ba947862756261841403088d38a028846041820d004e12a) (c2h3N c2h3Z
 (c2h3U 0x5959489c49a1c48410cd10d54d16ca8659e28638021dad148b3c50c68065ab7843910a1ac0989146130e8428244824142a01500c403206b) c2h3Z))))
 (c2h3U 0x8cae20c48e0b0e4268aee46c6420ac68cb52e26417026e8209e616ad0c405fd02352cb89905c09b90829785ab431017f208d52ae26417026e220a61d6ad0c405fc4222d4b98958409b60867985ba413017ec0494b2e62561026d421a5e16e904c05fa81254ab98958409b48869875ba413017e9058030c48a876209205803400e188) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe4c8ac46c062acce080a86224a865d89211061006a224443400c209405802c00b) c2h3Z)
 (c2h3U 0x610755246062637754356235430141291b6a85047360d0496064290aed3022031299e608ed420210621b2cdbd410bfc2097ba542981607ee093803405221180a089746c020610a08c0aa) c2h3Z)
 (c2h3U 0x11d59d850120185618d4d1c58c8548c09129c4d5a482d6244441d5cb8b2902c280c6a98135420b438e10d6492350e60755c02686d51d820d5e344511b8a34a85a4a6802107b593a843eca112e102876c54a55222495a0dec690f218441dad481233ac92a090745a6128b55451150764ca0292b20891d829061648d639110289c3c9535aa620c76b39402a5147041580542124286080a4823ac0d00321e9) (c2h3N c2h3Z
 (c2h3U 0x68ace68c0aacecea0202a248486654ea2500d673321c01462dc10a98e6629041a128855bcccb301537ba6280949842c18ab20491056049040c30823018405804608b) c2h3Z))
 (c2h3U 0x68d0e84c20cb06e4822aca4260a8c6b1484360f267adc0295a0866c11cfeb40138520b2c599f1540270a14658b33e2a401316294c46e7fd300262d06988dcffa5038524b0c29918344170a469185323068438094233048244dc23020a128112109) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6ce240c0a84ca680828aa642c65c0f181070a209406104c030828424212209200c) c2h3Z)
 (c2h3U 0x33a99312a8b8982232b0a01a8a139918d5a48413ac2954005a93b14628888a400b356682c51111300c6ea52009d614a501d9280a343d3403043b52106487a6805098094c7211120c303022241140a80580ca) c2h3Z)
 (c2h3U 0x3656024167342768065571254430321239781b4a656cec08764ace80352dcd212996600d0add7fa028d2b931dc023892240294685173b6ba168c2b2474f690e642c0dea498412d5c985209d329423d831009480a6b1279457340e816ce2a91472e601c1ae05d524a8dca0321c8925d02bb2eb054635201a79b870604ba4142110501888483079220c0540261aa) (c2h3N c2h3Z
 (c2h3U 0xdc58595181d1815c4d48500d0d48a462e80d5d0a6e8861bdcc103520cc504c5248b037961a0209388160106300cd348483402a020610a0c406b) c2h3Z)))
 (c2h3U 0x2ab983a8833b23c1c233aa2b081a1109942d49bd923095842285a93b724612b0824b21164c2f4855c4b206c99c290e4a589411b8b2d04da1561245908b6217a42ae2390364c0f487252c4608dc5a9426d0ab08a0dc9d32ba101481094526b0a87192aa1448a4d7410e32554249944250de2e8aa0418a291b404d394e02c145238609a729c0399114e3204a8080a70040c1880941c9) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa8cccec202ae8e2640a866484b889403210c74b0068020c1901281060c201a00c) c2h3Z)
 (c2h3U 0x9181951cd59dc55894d8054cc81104a48061cd6992164442290cb83541c0681834286b597a08108488b6e344130d04822612cc4aa41961a042c533d9498aa4350254b678921053822033c032050889048907e021808605402c0ea) c2h3Z)
 (c2h3U 0xc0282ecae70cea26c48c04a68082a64a9526e5700cd06842c92a1459e4da1c0c44d1882a5b3b3441470ba493156868080c14270f6c48ac1d015281585cae4d9510a5399234ac00b3a20632671ba9504660039881203109044f504822a40c806201610a) (c2h3N c2h3Z
 (c2h3U 0x6e8cc6e0e6ac20c8a8a24c408a64300eac7362491a528255892a2cc5e74054324159ba8cd4e908ca6b91420357930099881701045028c08a364824602c01a004a08b) c2h3Z))
 (c2h3U 0x1b23b3c0213822c0aa331a930129a0891b14d9a43d2824aa802a5b70916432f6680e5060c963349b0c0948e41d2c6a122980d1ba40acdb028928108597a6143251a44506d2f4a0824a44886c5c0a28e594e20a2521b85b12c8a2f118621573a809b4a2225897240c20b008484181e010c02a149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x766543366107465023145251342238091a4b57a45083c2d3010509406805104422482321a010a09402c) c2h3Z)
 (c2h3U 0xdd8055819dd511d58d48510c84c086e5cd289a023ca1112042d39cd8c7720334219607a8590c00fa01501053028c109088226084603b40c806b) c2h3Z)
 (c2h3U 0x195e18c5161c4e1d51841811484cc909cd0056ada25ad426514818c3ab23c5848865a213b749777089344610f62acb8203091814eade45aca261c842b9525b3c8448094b21a375677a888a714162ec48d1d031c8e1a940525d58a24d3a85a11b0aff124a1b4237560879e095b254408426105824281500e003200e16a) (c2h3N c2h3Z
 (c2h3U 0x32c1b0b43821ab32a38090a1aa11905329dc9243c8b92024587691ba09e3209d070b0a808484604183201881500c402a04b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRRL : E19B.Tree :=
  c2h3N c2h3TLRRLL (c2h3U 0xa72d0ea8d066a80d08cf02c02e6af028464042e96b0604d41aa1405d2e14c09a83541805ca19340d3863811974b58320a60d48a12e970a6414c1a90c16e50c9861e831a0915aa43b185483c21c43b2a968715056430076552cf0a20ac851260995c42ac191063549d82429086e14c2017684ab950d0290602ed0974b21a0511aa4c2d2148437096100bc3255ca8681283017864ba590d024850cb5296260198425e196a506c0c330832d204d9b39085e05c9b856a402310980b0f70ad48402613015192ce82485e02b8262d205c9b39085e03c9b85a640231098070f70b4c840261300d192cc2a485e02b81629c15d4a3080490197382ba9640109202de0110901491080a5c6320387) c2h3TLRRLR

set_option maxRecDepth 100000 in
private def c2h3TLRRRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x64570536563057616430421124325072a8394b1593412542129ca209108467004824501c006803202b) c2h3Z)
 (c2h3U 0x9d9195d898d50dc09840c950514c48deada42118513048240b5951bbb31212a716308b597980c3861398d0080e6044284121441220a406a) c2h3Z)
 (c2h3U 0xd9d895d098dd85095c10008454d50c840d2dd65a0c0c035009da3acc31814052761ba980545481c1f110a2864488248106094052038069) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4e2c24ecec240a866842aa87c0f2109204c03042822681981420a405403200c) c2h3Z)
 (c2h3U 0xc4a6ce4e0c62c80ca80286aa46842cf2049662b51fa120c62c9d92966508c25cb5202b891ca0182a6203894b1593e20bd43220a108888246804281300e008605c08b) c2h3Z))
 (c2h3U 0x6e70ce808d0cee846a42b0c04a282a460252b096c0e66e5416618c542de88cba82531ab940dca1b85012153a6b470836e84a704d72814a266d092a09d94e442cdb210a0bd434811a9b52a04190b7256a3356520e40d36346a86346122c4de501498d6082c0b21ba905d1850a48571ab0246330c1288cf2162b464560231d8e9502e048d70129280bc49b5d1a70157a68b92154334201b82160118300cc109044884062f4209) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x76315673456475425143201263a96781b3245a39023601091044a1088484282851e4e034028222402c) c2h3Z)
 (c2h3U 0x211d95810995dc99142050804d0d484c04a8d5e25920a58030c5291d83cc51304a1564028b936ae340024eb472d70f8c492d5259e8ca01d185813b1da0ad04420068a03849b76517fe0c584111ed80a108224424302822240a80ea) c2h3Z)
 (c2h3U 0x3576186435846706058740113245322031b94a57866b113075692b0e24cd56242418d04a9ed589c4449421838d5ab7384437609b8a41566d030f056082b2d4db5062e004c95aa51b8848939aa435058b6f04608923ab576165a035c469086a041830425020a1c009206812a) (c2h3N c2h3Z
 (c2h3U 0xc640c6ec8ac248ea0ca860284a46270168e4d42b3d4a811842ca961ce7b111109a824d343ccb188a316972845b8fe2198414112031ace809028144222600d004a08b) c2h3Z)))
 (c2h3U 0x4c3b82a18ab23b2b02a1c212c3388119209d1bac13208488c8c052a47683190139140b04c96142f23d9901161ce5ae8808e1c01b548ac15821032c0b56204a81732285514ea2c873640408a819505e8a24c08614421d4c00dab90f722841670358ab9232308c316a748052468605cec495a01286c860ac158498b3d0be0aa125964b70a31fc144700cb442f7235c232521ccad80548504529455bca0188e108924a638157901e4055a1142e9208422842600c80b0248) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3b228b03bb2b22ab9a2918a1180b158c9529a3b04d3e00a79b23601458f6c0528106101300ca209028887584a220609404b) c2h3Z)
 (c2h3U 0x1d21d0d96194d905d58010409484c90d2298641ccadbc4090a825cb1b953ed492b9682403a178489207056ec3412908920a4de14502caa0f2018294d238c1b3f10c813ba679402884a12588974285043040c2140c40a206801a0ea) c2h3Z)
 (c2h3U 0x254774623056503774615163510234251390862ab45bb402770eb43208cb7e026e958c65e01168401d0d91bc24b2ae560159163ab20845d4a10d6b3054e086b714092e2a588d5c172204a30093d5c9c2d8403b6a041897255d62318613010889086085d428212204a02c12a) (c2h3N c2h3Z
 (c2h3U 0x559c118dc818dd1898c900854514e6821504cada5e680042590acbb1cb6c01182645b39079bad014111090848f868044242431422218200e06b) c2h3Z))
 (c2h3U 0xc24ea8c40ec4a8e2c2ea0a68408662a2704174f2887086011cc866a16d0d8c45d2a148839c21a148ba86905213442625056c6e81134a8642615204c1e49ad0c042c2820b59d492170452390475ab1842c071a010a1049016dc482281860222c109) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x64471656047576405323513224159241b63a78a3e017a2d501082c029108c04b044425018416004a02c) c2h3Z)
 (c2h3U 0x846374743548781665016152352023417054638ab98c2c212ec76900a4315094964a2c69d9022292848a01a955bb44324208526b937a488842461302e8ad74f44548115a1e684eddc8a802b8d4941b5bcb14247ba5096183774225a031050910288888447581220c200e12a) c2h3Z)
 (c2h3U 0xd91d91c0595d140d5d9914488cd08049aae0550e41c542213022cb8c51ae6580b3054197a26670a4144f2a3606c8cf5405c8eae452019be202b0a9bd4a045b9e1424a370286591738245811621006c808244484142181f210c0ea) (c2h3N c2h3Z
 (c2h3U 0x84cec04ac4c28ac206a42886a761112ec08a049508824443802420e009400b) c2h3Z))))
 (c2h3U 0xc0a2c0e48aeac46a6c2c902e64820a86694ce3016b223e018d299c602e5447c02d2c04a5b1908aa604897b4132a6516a8a029610ea47522ed10852c21d48e685da20cdb895034218a5414b5913a4206815880d6b22748410c2b1014a8d46dc12605f9825a4893d18340be106b49127a308617c20b811581220b404762901180c8188) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x383131a81322a33aa9a91a200b18923298543c8dc998c031824b6a079a20851a01403049014c8092e7104442840e009804b) c2h3Z)
 (c2h3U 0x1bb234331029893ab023aa82190a091d3ad921c4b03ff444a75632409187fc188ed3410a2696be0232c9c6520d429fe82a1cd28315c0a3f5051b238451a06970803990169506100ac208525023202481440ca) c2h3Z)
 (c2h3U 0x15d8d58d89188d518d400004550890dcaac500e2555c9143515a0c481aab91427ab28941305572129f030988644a02481140c203200e069) (c2h3N c2h3Z
 (c2h3U 0x45676564806106574421340332512b52439107a898102846f714d28212fe018d1825ea146e5f06458b143c9822cbd098205739ba1469500699016110c0c40aa681850448834010a0540ab) c2h3Z))
 (c2h3U 0x3a3298aba33180b3c02ab8bb010a1921908145bc9b229f5a01b63a24109853e5218e7080a4336c5f242249d0ead8414f2c823a59309c4ad18e901a74562109b83d9018e924a6c17507d10329c80654ed20f9940b02a40b91dd1d0184947503628b12aa3030cae46209727a8531c6e42158d28a98a430ac993c05a1e01444728a15096b3ce0999c4e004684142241300a205200e1c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe620c08acc48a6c8c2a6a424087811601149084d00a408824904283362880e000c) c2h3Z)
 (c2h3U 0xec60aec6e6c6aaec2442808842a6b120348e764bf24061424529ccad7e44152a40b3c815bed8065a8417690b27db00b821441090f188424242c41a207001608a) c2h3Z)
 (c2h3U 0x1a0b3ab3aa3a8333a9831009228992193dc302ca1d315a10468b3920a1772b40869174e4ca12e521086e694e1909d99c0c03229d0bc592d3418145b37628a0650131b42c805044122a021c0d008a0680260ca) (c2h3N c2h3Z
 (c2h3U 0xaec8ed0aeac082cc2e0642a846865470eac097233c60909526cd86a0280220ca5129830dbce607020b3a5619849fc0a3e3118094050648830828424205402c01a08b) c2h3Z)))
 (c2h3U 0xe286a46ec8e4a0c330acf08aca4286070e12344cb662d6182c54daa1e41087c1458a9b544b8210f82440719a265b316a9404a2c750f20843d0a09458ea25c1087a120240cd132d98b52a052b63a8790421e450a56c7512e0843c891e12468996cc5a8b00d91b543c8210f1281b236a8970421e249803421304c84a206021ba064188) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x68aeecece80a2c842c628aa44078094a1006d00a108828246024142c017a08c00c) c2h3Z)
 (c2h3U 0x19020d59c4d95d902115d8c94404d0888698c2e51d5bca01db89184c22d3cd24313895ba042787848448acf0347610e8905c8c24551aea1c901c549a033da8c330c2268b1790a547d408b41128104300cf488b02242121220540ea) c2h3Z)
 (c2h3U 0x18d1d44d5d8d1d9d81580c09510484c8e1caa559041995083b4d09dc012b31860b097a85164266105172306cf48a4c96048e1041ca6d95979088bb2925405cb2e128ab60972385165a0c3b0ac408848306044982a016004c0160ea) (c2h3N c2h3Z
 (c2h3U 0x2e0a8c280aeca830ecc46604a4268c2528eb407119b0099525cc2ac624ec144bdb21c28514da80a284935b670a9d4413501089022c08bb084264042420e14406808b) c2h3Z))
 (c2h3U 0x191cc96159e191c18905500d80450cc8944a1e68c152d18d10320a85bd4c127c5018b590a431624f680b3140e642d6a9e8891868cad65021230909c0b395d2ca2791116a327b5190838c0d0f263140c56a9e019180e0a45e914bb814c03dcb29d10a77025a462b8193574ec02b31d082c309808446804061600a4169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1062767353742642435501461329736a50b214a34283403105091028d0085e6304883081c01220a402c) c2h3Z)
 (c2h3U 0x9d988c11580d85dd150c54548108cc55241c9a2e45404b8229530c4dc8540923507a981b69164158416011050a0c28a045023d822206400e06b) c2h3Z)
 (c2h3U 0xc30ea090e028ec6a68e2c460a46a284414eca63730dda882a11c09944e5955044351bca900a2f990279605ab418277320224cf2070b56d420282d4aa190c65ddc048d45bca29b03cb2a0b64910857a3794511901028ad882462048440a1a210c04610a) (c2h3N c2h3Z
 (c2h3U 0x65021642667657434104533125528b31a6904927031881409304e629105804141480d00ac01a02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRRRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x303a8ba9a39b2b23b312180989212d31498d823c4628c0567248a90b3a22611403029014d6489048830a2a008605803204b) c2h3Z)
 (c2h3U 0x10b28c31038842ab930219a290a1cb2d43da180bd98602657ba843017b2921442ace97206f5c26288559d26c0deb84a410ba2b5c81bd706882174569b037ae0c981f421300c80a406025442a41820620ca) c2h3Z)
 (c2h3U 0x1891e1415d0d95cdd851994804c908414c50ee0a55da94c5200a1d944abb5298a2071a68520b4346d090e34cb0416868da0a010ee09659e94c320021d942cb3d29862091a685024b346c8a1234cb0049668d90c26d08421d94cac84c25b994548832710584b7382a91064e2071903220a106024244183cc02a016169) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x56304763714641210625435327083a26b541a49045403291108c08b625104c042420c18408a05801602d) c2h3Z)
 (c2h3U 0x7663173550660457455022144233101892b65a34953028265152ec8a129c92166c1e10d8865891842d909cb203c980493b14a70592693402d881707050c08a309402881a01180c404a0ab) c2h3Z))
 (c2h3U 0xdd95d1980d15da059014cdd104808c945c0c92196e84e4e01018da52c3931cd8123a1b90582672e2850e1706a42d48679089ae409d68c50e208c1cd3025c2891be1093169580ab7435c12416a8ed0265269c20cded90a41468ba01c41325b8a85499f0323508a12b694294059601191042caab005404142c020c169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x574635601355460123401462352513948ba602a3408d2251090c1012da281844841429020a07004602c) c2h3Z)
 (c2h3U 0x685147502673652667733241152043b65a91348076476010b7520c624914a208d5ed8920065f7b204c398832a15c40610932478b160a8568618110c1028a0c5404184063b205404a0aa) c2h3Z)
 (c2h3U 0x3ab021bb2a923b2039a90909821a90b04398aa4b55b7f81107831594a6b6ff01224c6ea95136b60888588dd69262d6c0922cba1d58130b2602557943a0b62164c047841409204f828248181281140f008c0ca) (c2h3N c2h3Z
 (c2h3U 0x1d009501dca1599145c58c04cc9509cc612698ad669c035aa5309c4904f220cb90654172a395e01d621181050aca9108245024443041600b006b) c2h3Z)))
 (c2h3U 0xe8aac88c46a04ce086eacac2466240940cb30e42864bb800e5180861eac969c0131ac80a3d592c320865391074ba258520965002734ac4ac621ee080c6a594958c20d22841b39492a124ba540387692254131225181050a8094282849e0e0108) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6ec2ec8aec702e8ea008a48442a66ac490e063574201545c968e6d2028102a1384209acd5d01051923ab1758069fe02bd312030c100c88444238026421814801608b) c2h3Z)
 (c2h3U 0x3810b2b00aa1ab1b239289aa1218b1020d3011abcdb30c80543062a8b798332414516ea2d280cf522052ce81e2499fea0c5b4d10a4283c270682831097a5468520b1421083018c40a0288478041221416e0ca) c2h3Z)
 (c2h3U 0xe0c4e2e4c8ac684ca6820a6264a86c408336b0ec21408d881066d5e184280c10b3a55984afe106821674ab3905fc20bc013810769408a08186405284900c808a) (c2h3N c2h3Z
 (c2h3U 0xab1a3321902aab01129b2098a14bc35d298a49688174b6825a0319c410b4ad050e0290484883051036021409204604b) c2h3Z))
 (c2h3U 0x674064103465257745365205312431a69b03752483091814f70128a26c5811226c0d298609521a211182b48d3a422320696082a4b713468185849236e009025504a03082c008a0a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xecca02cae48c48c0a64868264a3475203108c80a108225023402842281a009a00c) c2h3Z)
 (c2h3U 0x14d919c8119415c984c8114c58c508689502d8de63c8262128d5983cc47803447361a295088ee05988160ec40a209028145104a03c012403206b) c2h3Z)
 (c2h3U 0xc5d851d4119d19dd40d44159088c4ca9a48e12dc15dd25003cd45a8b21385421a78029b5463772620e696a521034ee0450658c20a92d5a7882c383192d0a5bb70a4923a04b786172e04bc1d3010c1022a805022501b00860640ea) (c2h3N c2h3Z
 (c2h3U 0xd1da0051d4dd914d994988411448cc5d22418a9687e0820c14b0529bc8d9402913a8754609e1091409044e009108c85a645026021420a03806b) c2h3Z))))
 (c2h3U 0x12856757281685617207463002314435874562a9b1019d30043674d300e834640484ee9a2411c68c414c5582bb2190d3818374562a9b1019cb00a3674d300e834540544ee9a2411c68a410c5582bb2190d3418734562a9b1019c7002b674d300e8344c0454ee9a2411c6894140d582bb2190d3218a95387426101a4341cc82942281a211806405200e1a8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3023933b92082a32b39a88120a99931d1085cc3acb7805b6480215a3999c08bc01241090b1684868046240c2281c00a404b) c2h3Z)
 (c2h3U 0x577456350406376456713124213025530289a71b67bf80294257060caef6c246514dae0289dfe024dc49bab20d12f4038756290a81b481c033411221109084a109c082464e4a01140aa) c2h3Z)
 (c2h3U 0x6cb0c8ac2448270f00ce08c280a624a652264eb0c9748508704aa50c2e158fe10c09549a045b29fc214b476a9532103be41810737428ceab3451020e6ac5915d6689432185d3cc10ab611cba0583742164f2231740a70e48c29e44519e42ea08551510860449dd0a33aacd0c40893ab1645759a150c80774f3042ad8272e9420dd08593c84c5d281c39230a790946709ba82154544119821707091048cc081480a0a4062209) (c2h3N c2h3Z
 (c2h3U 0x1d0049d5d901189551980548c4cd0a61410e9d86e600944b5a29c100bcd10e00254b1693789a0185881467308a029208484902a011208a01c06b) c2h3Z))
 (c2h3U 0x10f0cae8210486ca0ca6ee28c0a26c684468a4d35162e809240d096861825cfc2124c3b2d091859cc414b80916475233dc7006d742500f286b8c1214ec5ca8118ed14405ca95230c39e92816a98435270134240a86054f0cb62810640dc996e04290fd092353c1d8a9481cd114b06423798513fc131a93421144c044c01880a406201c189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x54761637660735420453142521392046a53b18a3e8238096e1105012b0089441820618813004a02c02c) c2h3Z)
 (c2h3U 0x15cdd15950d19588809848c410d4d160826e99e2c60814d8d03229bc562038b910a654738ac207441105092a8090284c7381c00a406206a) c2h3Z)
 (c2h3U 0x68ce0cec6c60e8a8c8e2a08a4442a272f16064d428e7d84260811cc69959da84542849935b8b9e2142a38157b6045a22510082ce536b4cfc4314c1a104ae69ca84a4d28c59b390371092ba4308279566261198cd4033010309026045404902a201610a) (c2h3N c2h3Z
 (c2h3U 0xc8c2ecae80a2ec820e02aa46466486420ca8f7131d46208dae2405e968308629c24b8315d48b0920869a253b41a0a059a63489014d0089080c6044301c010a08608b) c2h3Z)))
 (c2h3U 0x11d459d949581d00d8d588d41084d04ee0095185e8c20e058c3a0311cd183148415a93b27083041c0ec72843741060434169ecc590824c0050d4adc201bb097f091301245ba9672fc0b190148126d012c5088a6025081140e9) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xace6ca0680e2ca8804262c844a78091c6c80a1470042240c2a020a13009806800c) c2h3Z)
 (c2h3U 0x2ca70acf0e80c660ceaac082a4442682af516c520912250009261868dedff490529a49385c0b6558080246a15379728a410e248a0d6730cc640501e89660ee0d0a8052cb8db11c3e81444823b60715a88e13182f500c906024602141821480c405210a) c2h3Z)
 (c2h3U 0x57160276547563627307503324142152b67a8491536791200252c6b4e90c660494edea0a4519a81223901b2454adb4f10339b86a0457169216185b280c04a2098071042210c0c40b00aa) (c2h3N c2h3Z
 (c2h3U 0x1cc595d418dd9009188150908c454d6900ee461da53500ba0c29c9505cef6027a69381204b96cc0206d5304a96f2cd0869a4dec49522769094dbb5422918c8a2110872b3a41698ec04b939241084a806105404883060e00920540eb) c2h3Z))
 (c2h3U 0x4576670537664754380651540321341227a84603b2954858087615282c4b0989050dd2614ad805372094b8da1501ab16b40396054b8731253e604c708ea21654a7884a6c49c160d29340854021dcab8952800c42673b9a501449e115363084d00a808504c041a0b004c129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x24cea8a682ec42006ca846e824b6b1103048c40a089208145084063440c208c00c) c2h3Z)
 (c2h3U 0x43b338b01a2b1aa3ba8a81a109211cb3dc21018ac931c816875902a4b92238151660f2248b2486a2c80d5e1186a408a451b0d94284a46910a58ba271460391a1918196010e6c40a2090450243040c20a1280cb) c2h3Z)
 (c2h3U 0xe60a422684ea90ecca8c0c68a42742a4c6e9370d8921285498dd2e61b1241528b139a4dc362444a5162734b986c488548130106ec20a408126025502b018208a) (c2h3N c2h3Z
 (c2h3U 0x3457607554366704671262310543243b925a608791c0558312090848c080c64059a3042a016002602b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TLRRR : E19B.Tree :=
  c2h3N c2h3TLRRRL (c2h3U 0x342baa4011b9ab8b3a13282b0409009a21190aa5b18454884850603284b7a19107088870f40a4d2220a0c1e5068e1588040a823c8a51c2b1008148438ba54712901004444714ac08e361fc542480d6c5a1e83f0a200aa35193cd87d132127a540396b0f8260c64eb0813741ec48a4e2d4a9905c3d08911d42b0238d87f0d092305b1687a0fc188028ad464f361f42c84a9d500e5ac3e05831b92c204dd07b0a293b852a64170f41258057128d082242808604a01c248) c2h3TLRRRR

set_option maxRecDepth 100000 in
private def c2h3TLRR : E19B.Tree :=
  c2h3N c2h3TLRRL (c2h3U 0xd609d9058960c9919e55c2159025d5040c4c850a8de1ac24276500c8313a1add04dc801a3462580b709984082546f0d61213aa8244189d0d6e826d40509a312c05b84ca201078265ab3406f340650ead2940212e60086942d1a24c254905d0c831421b849860475386a12900909409664cf1420a11d206ea60c11c548232162c8a0193c530454284869317ba500888487452d0a36e010d031d14e1a84a40241505a1933c5082847281ab98304715208c4592a28064f14c1148a211a4c5ee940221125194b428db804320c98735420ab6084340ec42966114a1044a2a5a01d4ad0c0f85143b24d8a901840068ba07691845304204d029016ea420a188130062367) c2h3TLRRR

set_option maxRecDepth 100000 in
private def c2h3TLR : E19B.Tree :=
  c2h3N c2h3TLRL (c2h3U 0x10f26d0c830e0468c30a60a64ecace8042a86aec8420753002a481509d840ea60054305b392081d4c00a620b2467103a9801494064ce3012b7406c990c99c6026d680d93119338c04dd281b2613a10b74569803248874216e8b2d0064908e842dd166180c920c8c31903a5d01622491863207b4a02c445230c640f7480588851885e0256e80d8d22310bc04dad01b1a246217809ba503634243560e8ad3006461086ac1d165a00c8c110d583a2cc3019181581362074ba02c248b026c40f694058489604d881ee900b090cb18c103a5d0160a496318207b4a02c1452c63040f7480582854da0481d2e80b03229b40903da501606253681207ba402c0c381f520aa0610190070386) c2h3TLRR

set_option maxRecDepth 100000 in
private def c2h3TL : E19B.Tree :=
  c2h3N c2h3TLL (c2h3U 0xae73080a475208ac4e70ec22ca91530ec248640e2d1374a86402e421c5a26e914c805c8238b44dd21a900b90271689ba43250172022f0d374a86402e2205e1a6e914c805c420bc34dd21a900b88217869ba43250171020e2c476b5300293201c588ee966005262038b11dd4ac00a4c2071623ba9850149830ceb536864202522219d6a6cd08404a42433ad4d99208094828675a9b32140129036b4427290ec021122d6884e611d8042225ad109cc3a3008442b5a21398764010882e0c2476b530028d21c1848ee9660051a2383091dd4ac00a342706123ba985014682d0af5368642024c21a15ea6cd08404982342bd4d99208093026857a9b3214012602b65427290ec0209216ca84e611d8041222d9509cc3a30082425b2a13987640104836b2294050ec01c522d64528209d8038a25ac8a504393007142b5914a0876200e282b63294050ec01c3216c6528209d8038622d8ca5043930070c25b194a0876200e183c210c0a4054032007e506) c2h3TLR

set_option maxRecDepth 100000 in
private def c2h3TRLLLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x57616552734547306432142306157586931b4a091f821481211044c04a089108827622840b800e02b) c2h3Z)
 (c2h3U 0x432080ba2b2a438bb402a91a8192190821530d9c4ab2dd00851243096b779d8108054c36712acb6c0160490c25adde750421c083955caba784845916823b07780a20756b225008ee7d4055245a08ec1de018851dac894023b9f3011034ab7926574a26112104500adc83102841060a205203c14a) c2h3Z)
 (c2h3U 0x6eacc7030cae48aa80c04cae0842642864f606b52d088923026d8c22945d110c280422bd59318a4e4c02b6503a971441a8a410952e2a764a75141ce946d1a481382213902d0c9c2328b4124b21a96358733648476ae4130c94a8470211c4c82e595290c4521813b5c8aa4f1500b1398564a2524065e4901481252220610c0d008a038189) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xce22048a8cce24a846aca62640984150122100ac20a808066424182141ec03200c) c2h3Z)
 (c2h3U 0xec62c4c8ecae60c8a0046a8822a46a943164d2e11d2501c825aad0e16328a42154dc182b0c9508618a0495362790e093d31006a048888426084c430226005802a08b) c2h3Z))
 (c2h3U 0x673245135684076564827607053421213436a190285b2c5500368af0614c462a2824a069180decbb4484893b1c052598982409817352ab4325018e6d432050b6589a026d15e0c2988c52502940d2301bd97649051276380a4b312848d302e6a556864903166d005cca28c88704381a5a93509900d04936a20718b31e0c9a8662049044240c30811207402a1a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xceecea86aa20cc80642a8248c65c1d203120b808604c04222442281480b008a00c) c2h3Z)
 (c2h3U 0xca88e0cea8d0c270e870a8246a02644e1630d4a648c7d41116ce41868a2028a1208395d1cc2c34124710234ba896850244168462af314ff82501e6ca05a8d20f8465d193cb420ac4c0250b39416785289402b403221141089014cf090670040c21210a) c2h3Z)
 (c2h3U 0xc402cc4e6468aacee8a682864a208c36e04b350c2222260dc8116ac5b04242a0d844d1b3b5f0983ba481962076b40b1809405241022d00a1086462045838e08a) (c2h3N c2h3Z
 (c2h3U 0xe0ae48ac0ae50acc2862842066a85020a8534c773b621225a8d411c863328229b2058d394cd548426738940ba59e09038414032810308a47544882220c206800e08b) c2h3Z)))
 (c2h3U 0x10a4c20ee4c8aa86c30e6ab0c0d068260844a1628e52d0637744262ce85d88106e680280da394b418ddc90983ba1762041b990020874b250d62971422ea5d0c95846de203928cdc251b0da9108a03471b2691b3208e42b370946c36a24228c11c6c9a46cc425990a3cc2d30d885095320a761b81110236352b08e60c1e60141ee2454e8906ba8803c5c8a9d120d74905843b1076a21ac8a010c286f456a35449102d6a0ca5846a08c040b21bd15a8d50a4405ba8329611a813144101485280c786428098064288) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x156720730473766254304435215127895420ba61968b012091d5022c408a080668052826021204a02b) c2h3Z)
 (c2h3U 0x57487456507671536630513210223447ab813209548090a024700ed28b4f6c860625d592e88d728e0122d8bc81c341115079425b6308a7d4039509203014a1096688864048420c0920aa) c2h3Z)
 (c2h3U 0x8c90ac4690ceeb2702082c4e6a2406a48e614a93042cb3548126c4968219d63a503409bda8254a31421941b25a087658e6406f40a9304c2b34a8218c5ed412691891100d9bb24d12ace130103b7649a5259c160217512e4a86ae80ce98a41506dcd3d019354902a0d9ba7a03110892a3765442a0575262d08a5607780aa684da11482cef014d4bc030992a28e0133276b908154414017805403311048cb828220c18410a209) (c2h3N c2h3Z
 (c2h3U 0xe8c6420ea6a8e08c460c22a8c644ac96654a312f3140a8eea4918615e5d814bd2490d842b4cf00e28073945b169a001bd072090b08486104884602842221c012808b) c2h3Z))
 (c2h3U 0x4238ab342a38a2a80b49c03b00919192a4c28823d1959e9a805167a89430b413240a90ce2773405c628164add0c41a9014445b409a1384d1be8816851047a32b3d2d0042cf51286168254809219c4ee680b8a504495ba188352024885681342709a37c9029024d72e74073ca4068d219e42d5040b0203b18d145c98f0e094386b512704001918ac61848244430422207004a0161c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x63501726552605306452443123185741236a90a42033a1d4411030a0c028604904283201841500ca02c) c2h3Z)
 (c2h3U 0x4c80c90a8e8cac4ac26a4626480a4c83712f4116680a11c8e842da62bd009b120dc4d3845950457423a106b98aea038a1241108c409047104882841c007e08a) c2h3Z)
 (c2h3U 0xe8a602c88cce68af0ea0c04a4626284cb630547208c0b0200ed1ea61855c240c5a9c8d0313a34758060b34872a596eaa09202b66904d4c6d2200e5e921856dc304c2548c2b183dba1092ab82175946374002d5c9204c028a084441429026208601a10a) (c2h3N c2h3Z
 (c2h3U 0xa024eace28c2e8aed08026c84646a8f527020d6b301880de10ada406a7d2240db52849c13d06428758a6024b919f05419012e501aa0280c48242841431018810608b) c2h3Z))))
 (c2h3U 0x746235125364645808075756064023431126139a5704b812eb1076950c2a4121e96010ec49d628184b28458944ab1d238815018ab2190436712a91126a4370940e231212a2c5194de484a20a0b1cd2b825c097388b34a86152090f470069624eb140c258c206ca2558e91c40980d4590c821b389528839521b84a0711850915628ca6f24250852e8c5c9a6114498c52a51845c90b876182ba24190857312429020ce5316a861e05061c16c58e8a4488852195d3c032c89008a2197a4b038611410dcc52091030302601a005a0262a8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3671636412407571652514023456329a03b68745a2698012716ea428d441140d29485c26e28a96022d1b8415c8cc205884a0512963b982035805281119060e5242832020c1440c80860ab) c2h3Z)
 (c2h3U 0x5126746327645350867600451332142324a9051b767c1030ca2f3654906f7e0309d96d02a24def244213c34d59a8bdd48276158b4320a7b8830e5530b60682f6c62082a19c526d5ed0c1218135ac0d4af00c8240a5769b18706099ac3500c084a445022816010a04c01612a) c2h3Z)
 (c2h3U 0x1683768357245052416751070234631422a3b91760854b30880a34c53166e64030645ca8d96d00a30418c02129bb4dab10701804257369b5620d150a0d6286f2a94150c6ad58922412a828d42835a09bcaa504c31ab56428904aa09336c434a70088c8059e246acc19153a009cdb10d1ac0223200e7891ab036454e8017b31405042c0288468054824420a1a9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x510756276285264313540143258760321ba9a49181c01045023018a8084282881477040e0c80a409202d) c2h3Z)
 (c2h3U 0x11b2813aa82322bb188b2a1a0811955bb29a0144c91602159a02b874394e80670f242156cb2b0819ca612816cc659882aa5d1c4bb10ca9016967402a583196400f849221103014a109207004f22841441180cb) c2h3Z))
 (c2h3U 0x4c2aec8cea108e6ae84a0c86a862064420b06495362c66d601a0145d28cacb8280885a993ca341b048203a265174b839a8241270a82c54e7210440558ae6a11cb7890d3885ac4b1214c10920b83741a5934c184566a352cf0872c148acdc6a55920de828b0450b9da129c90326a59071b23437406342128114100ecd8604502228130189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2c6ceca808a0cc6048aa6842265e131810490249408884a04442c010e06203800c) c2h3Z)
 (c2h3U 0xa6c0ccae4402eeca8e6c82848606a250f52c62840b104c80c085e5612da1e18112a3b085cd431e1c05b089a617348a60a95212110c0c02a2095c49020a08603208a) c2h3Z)
 (c2h3U 0xceac086e106ca8ec2ec8a046422486a7160eb522c8c38848e2c1d6a4519871089405bacd0b230e20a280b759a14661c412f48a7021724dec419e914e042ca5bd882b52a1c00dc937b0866a543801b296f610b8c72110289208187804482601500b010a) (c2h3N c2h3Z
 (c2h3U 0xca08c2eec8ab0ce8ac620a4642468a8e114c25272c1811869cd602e4a34a882bd495b0841cd6504b12a54780939e044981148112e9808446044303502820e009408b) c2h3Z)))
 (c2h3U 0xce68a08ca6e4e6ec6850cae4228a460a7028ed45204aa4414e051e98a40954842a0c1bb514812a890541837a629025511170682ed52404a9842e0d05e9a4809530458a1c3b549012a450b14387a6920254891803488b046025402c018207e108) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x10ace46c630ea2e40ea0a86c488642756c42130e9466e029519e60840e8a5805232c3c9081d14a80a6549872103a29300b56c42130e9465e02d519e60840e8a3805a32c3c9081d14680b6549872103a28b00712e42174cb438e069525a1cc8427e180d24abb419084fc281a95487632109f83038e248844443028425022819014812401e18b) c2h3Z)
 (c2h3U 0x5767355046561750746360324421231ba0467832198430072680436af4cc58831da428e0550a13062391a8b4da4040a09427836549b1a8460c5ab150104880c64048242430420a1520aa) c2h3Z)
 (c2h3U 0x1855194981d0c144d454d008d04998612824d6c985084b0215d43ca9b081054ba5720916860a1159014032050f8c0ca8084274012208606a) (c2h3N c2h3Z
 (c2h3U 0x66166264570335402541354213387b610954a9c616191d423280c80a427004502300c80a409202b) c2h3Z))
 (c2h3U 0x4657605278503675827388162310434218934a21b6074b5019126944360ce96a0290e62c415d892cc0484929b425d3996148970a45162b84922492e148a2d6509244899e28252cc492c08633c504a589925810a90523864ba732c190f34082ac570924251e681055aca1248493b54024d98925808c76a8049b1324b01159016010e0c8ea208505404303021a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x71636774052365602563413542136b5a271804a425116a9012c04a1098084882244234020610c0d402c) c2h3Z)
 (c2h3U 0x630574716065637345254146130229210653478b8db402c2a5173460f202084a60d946902e3a901ac0d21c93b04791061580a6492b38fe00f809211181024a209048926805783020c40ab) c2h3Z)
 (c2h3U 0x1185cd585d05d80d18159015088d448e0d48065ead1a72903c249d1085abb8501860ab1574396a48610b6c8e21524eed048a4d9c5528217711813a582c0d49bbc212398b726a40576a283c9920514102270022813010e0c40520ea) (c2h3N c2h3Z
 (c2h3U 0x323b9a282b3a233ab08a9193009925245980b94ace7a0269a2b0451788d8c05881103061018a088426b254824418400e04b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLLLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x654754147032602453306722134158ab02435697936c419010f8a8082481260852041431024618202b) c2h3Z)
 (c2h3U 0x8ca8ac2ac4a6c6e0426ca42898d3424a2871040a20618814412201c00a) c2h3Z)
 (c2h3U 0x38228b19ba30293b1bb29991200a8a5204dc193ab2ada80418b3579a025594106f225608b148d2120e412dc5a294d542222b454958b995f1601ab578920434e6291221046c80a0497860a4241840a20c9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x304564656730657261514302234ba420397561a360698111050a1042a0c94082259a44432025003402c) c2h3Z)
 (c2h3U 0xb1ba833902c23a29b1b212881209905c2298b3cca51246430a582b1993c1491646c14a28f27c232d624d8429ca4b84512823d1b44dca2085261a9047b8392a107901481203045028c0c8f26105203802240cb) c2h3Z))
 (c2h3U 0xe84c10e8c68c0caca702ee4a2a6042684c2966e12b446c6141852cde41688d8c243518ab905a49668146a315702b492cd0183614c50e86a549812818a6150decde202952b1c20c839782142a5638149072f04194b2e46096306ec542965c8d02c60dd8a45a091b832d41ba015b41237605a837401ba0140504297464058230820608c189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc68ca6ec28c0c0e482a064a64838414090a3014f844604122422181280d004c00c) c2h3Z)
 (c2h3U 0x433b1a832313a8a0293b1a9810a09a153ac15a01cb350442b682a41509789a58148f0c1362a711092280ee45d214a0802c0dac1d2103cb9705239b1287a640886063809421316e0092085044c2c022808a0ca) c2h3Z)
 (c2h3U 0x42756876325715643060613025441326a2b07854916d54816922f00c54adae8218aac1e15245b54a05ca0bc03152b6b908b549a0712365a90a1452cf02a096c3ca2204d9668ad01ba92254933c0a825b0f188831659a2b406ea289849104e269801421280c409207001c12a) (c2h3N c2h3Z
 (c2h3U 0x6e8cca0e2c6aec6e6840862a4482a16d506248f32056011ee594e08066528115201c5b28bca1422680a95273b49ea04d8091a6c8081260a4604142c023015009808b) c2h3Z)))
 (c2h3U 0x159e10c9a149d944de1941411d90044d088c861ea40d6d86c48232d04498a5b91d884529a607184b1f6a41229670054ec3694116849182e5cc8f242193ada3548c0fe4221079634ab581d6828b29744ed0023cd048966981c612c7d9900ca59c0153b0da304a512460b97323c50846eb68d52303f888805e58d2ad607590a4aa5d13b4008f3212549763b1a280ec02bc930603062a01c013008c0581e8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x746756567441746550036214123321ba9876504390c0479c9403204c04a0260847032029002c01a02b) c2h3Z)
 (c2h3U 0xe68c6f0c6eae82cacea060248a2864454c860e371305c4924516d89e02a1406101d432d893a34208a2708469a3b184e0c956a4d282e070681502699cc8516e13023034a1b90dc54170158342a90b76565e01d693108c08a0490287054042432004610a) c2h3Z)
 (c2h3U 0xb040e48ececa8c2ea6a0e268604a842d6480e752a2be2221ac811cea5457c4242a431d00bd92ed28254836a017b25da48412546ce28b0b9c2c0ca5d6c05a29790490491d338a2c2e707032957b0168a5e40a5443205028c10b8a84462025003201c10a) (c2h3N c2h3Z
 (c2h3U 0x8a0cceeac8066acee242682a6044956aec85007337214205e8a582d16698c241b9350da4accf0858417650ba2393602b803511048c08a209408146c612409807008b) c2h3Z))
 (c2h3U 0x13388c391a930300a329b810a299aa0d12381db2c21744812a407b356842e8606a80ed524308450604acea25c1150c0640d91c53ca02a180b0710b986543243213036a6935004c85412856ce52288190a81a15b453a1882a1c01c26b87a3401543803590f4512a0e004884222442120c2149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x70e8a0e2c6cc8a8c28a40246a658034092111210c0b8c8706205102420a201600c) c2h3Z)
 (c2h3U 0x6ac0e84cac0a2468ea248068ac6252c02ea7744919628065d6e9900e2324485a2c49bb090463821a431b0578968c454140d280a409966024a02242180c807002a08b) c2h3Z)
 (c2h3U 0xc8e2062e8ac8e6ec20a84a08c46a2470e8402c736adc98829ec904d8225d5b00b3c1d02a495ba4411097ab2815646ae448e842112d46aea8830ca19c5296e5778920dabd240311ba910c357a90481b67500998116a514100ab0080c1281160c207010a) (c2h3N c2h3Z
 (c2h3U 0x20b80a93212893312b1a189822c4a5b1051abd09414873a5021649a10825851409301022c029805604142ce23011204b) c2h3Z))))
 (c2h3U 0x20176568474650847139667345135413202562b7198a0417fb010ac0f27425631b4421581e68c4ac6368434ba29dd1040c1c80a967152830b18782152ce2b0461630f0214d05e2ea588494c0530a0411bcd896910a614083279b12d210a03664ed4902b96002c525d96288522a040b3902a51c8ab51081672045a39156a1048c16f152263108449182dea244c62104d2109c3b4a80b3160b84517a96030f22820254f1692ca2e44c004a9e12e5945c8945c882291b5407e111b91045326a80fc21348104500ac488066041bc1422a8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x633176420526740676142502135341257693b8048ca425489301023014d52a082442301a010c08602b) c2h3Z)
 (c2h3U 0xce6b0e6270c084eac6e4a2480a624c88752c2ae056fd2412e5cc5420991f8c814b51c3d9028b7a5809ba36250874722720852f5606b0d020e001d259688c6dff18831dd2c49203c072904659270b31a6bc324a34d0076e5301860a469d0214dadef88a2d348b81421c0211240ab798261580a125831481102c4e2c02121881500a209418a) c2h3Z)
 (c2h3U 0x1923b2abb121abb3b280000891a2193884c5a11ad2c1821710985a4b32583028e2112a94764b0602984262d08d6960a10b084c2d25992c14146108954a3b2582815f8044c23215012410a0e00980860c9) (c2h3N c2h3Z
 (c2h3U 0x6cac88ca8e086a2ec804c4262a64304ac0f28752f5410414dae25e924701c0cc30559ba94c5029b284953a17698804b821599203044c408864223402a021402c08b) c2h3Z))
 (c2h3U 0x243057806173567617445856165430232972ab638501305c112f7508c602a7bf801eada6148050f862425cc18d2b811eec40a7b5902386436781474c4f2037087db011016e48c59e0f4e012c059b20cd39e1a088b31a5206473c5091143684a12ce77a028c161924a85cf9b801c014db8ad31766083a9584721b03eaa814a097124ec27dd41106c2a0d5da4b822445a0d3b02c994c40a27a1038496b36a1912231409208425024ec30425001a229) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x5604764056167580132314325244236798a0b5a361c149b221044c40a809066045203102420a406802c) c2h3Z)
 (c2h3U 0x312a393183b283b1aa0bb0098a91a21580aca5439b345a010b9258741a35bd202f62c4b00875134891814aa4c611e2911085b1938cc2d40112430a416872b986e2438e511881268052041430423018202a0ca) c2h3Z)
 (c2h3U 0xac02ec7064ea808ecacac4682a820642947056ed2aba6c01ee6145298099ac82049ad5b3c0932c902a40316895b772a310116942f2c4ae5c6128a164185d2dc68c1218a8415bb53920c854719b6208372c189811121082aa090284854043e2420c410a) (c2h3N c2h3Z
 (c2h3U 0x19e19c440d5d58c51140d1450898c804dd29a2e56649064d0158a3ac34ce10c7861a04b9239fe0598ad403240e0094258046030422213009206b) c2h3Z)))
 (c2h3U 0x84a68cca240cae6ec8a682c6a48030ae40273568454312441d1ad4a0c65860b2b9081cd259150a4a10764b5238196145921441284c80a4270043e0d0088) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe42aa806ece8c68062c4a264a8d58b204c04a029206202580e009404603202c00c) c2h3Z)
 (c2h3U 0x1a2b0a142b394383b02b18119922288c32db80a549c08814187069425ab8588c0f166842cb210ed08a1ecc859524212a0918acda453383ee122596a120b7837c8225f1108480a4a044840628818210c0720ca) c2h3Z)
 (c2h3U 0x15811a114d45d8d9140a1c4c80508d969a5c14acc61a04483d1c588312cb3f81289a1067b34267c129205036ad4e8cb019248050dae1699e82a141d82ca538b32026872135a960467802d419241082b9486062054040620a0320ea) (c2h3N c2h3Z
 (c2h3U 0x41076047226647655454303213512a95b286740397e882e8ad34570272c505284d25601d8a65a08d081922cdc3ceb2a00b69257a8419ca521c012091030f4a4091061248838010c04a0ab) c2h3Z))
 (c2h3U 0x4628acce0664ed2c8b0c0e6a0a28842468562ca6152e9cf140c19ead4a61145e201bb5c92028c28ac10364079185ab5130a0b217086c54ea22111a15ce81066d29420bcb20418a9515f6504782a361b954e8c803456b2d0e80a1d841a00ec55d268dc22412b0d9bd24027c2509138b7254a048e48944aed0287209243419e44e89422d13038323ad948d1822b0644982653b0a1356093554b0084280c60228423810a026209) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x716055465477563432015436122958436b71a2a39109841421280d92a2864040c3041600c405802602c) c2h3Z)
 (c2h3U 0x3706767610346556454053211422363b794058a291a8294ed6490a123231014adea41458d2360d00c32ba19584c891821b0385796a48e42618055a3211048e008d040c2881180460340ab) c2h3Z)
 (c2h3U 0x3180922b39b0132329229008a9a1858c33d1ca13cdc808410ab92376799103209085070e468a05183202901c002a04a) (c2h3N c2h3Z
 (c2h3U 0x65071465073522673442330612541ab412390857959121a01409082c2099c84274022421207002a02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLLL : E19B.Tree :=
  c2h3N c2h3TRLLLL (c2h3U 0x3aa431322c3198313829c3bac09a231821089184c3d5b29084a4a076b0912843a098904ed61225094613120552840ae61d820a1230523a9dc0c84540660a4753b89108a80ac372604f4a81648621184ded42a4118c8349a558a94381d114b08769a35210a815142536ea068c17026a84a6dd40d902e04cc2ba358190d05209285746b032a10a41234d62e4090b215822a9ac5c8122542b044d8d2bc9a413051046b1a579348620a208acb7284e703416c06996e509ce2842d80cda4b02909c3848016b496052137809002b821647181018a905080e02c7) c2h3TRLLLR

set_option maxRecDepth 100000 in
private def c2h3TRLLRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc6e2ea0c68ac08a44e40ac2868643c012e9110a1094088280c50849018403600b) c2h3Z)
 (c2h3U 0x29a42b39c389b80b2a4b2b20109121ac9382b4521dba7490b162a80953778c82962c550126aef19048a41d96290edd39880d934504a9bbc62141b268a0935778c424b6950e412c2d081516d2a1c81a45a10295ad23c104b0b42034b5a4782069168406588144130f030c12a405802901500c214a) c2h3Z)
 (c2h3U 0x876267856251644054073673315023124a86029b14355533012e4c90a6142aa228292c944dc260b6148182510b42cb972211b34107952a64ee3202ea0534d668a8c620069618e6d1d3d0a0b2539cda840a8f1114702b58639154415182149100ae4c8121881060e0038129) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa24a2ec4ec42c648862a086b811409207180c04a4090a7004f222812401c00c) c2h3Z)
 (c2h3U 0x67657463251634005232141435326947185ba928149f050a105089082a4c243021808c06401602b) c2h3Z))
 (c2h3U 0x86ec0c4a8eac2eae6aec02c246082a6846c97442f12a691028d92e8861e54d220335c53820ac91a32886b8a70451923465081028a72ec54688a04c1aa12dc564c510c18354258bac98a21473821b96540322422717402ad2e4684320e2e805659c8d0862195022cbd8b19801a32a0459b71633002d90140525b0a0e80860320144086189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6714240504246650231452156330ab68132745a34419257108c40a289048906805024241c013008c02c) c2h3Z)
 (c2h3U 0x84173607546366035367505232442115a41360729b841210eb40316c652c04ca0196a61cac4e1c190599283d0a344463089028a3756418a245054693016ac2d8c700e2ad851d4a5cb0b03a05319448dbeb118a923461b75888e055ca5109042a0291084850220c16009a12a) c2h3Z)
 (c2h3U 0x498d1d5c1811d4d411988108d944c492e0c059d4a98f6805bd4031498ab38c043125064a98b6cb3012f0048276cada61406a16582c8dd8c29024c283d9530b39424b9534a067816d480b456d0088483068042822220c1981600ea) (c2h3N c2h3Z
 (c2h3U 0x28a6c0e80e44c8a6ca0ca648e2642617314a8ce531300a4d4a1c42daa7a4a0429b5a5138848a43083ba74016298ea815553028e0098080a48842430c2220c40b008b) c2h3Z)))
 (c2h3U 0x1429bb422ba3138aa2032c31a83a081918923990d305c28e89408b36254710922f1810f6128c2a4640e222985c942cd248b4305bc81c2d3090e382869ab504312810c4886c4212b156836850ae8c65e015888906334ab8118d241010c441860597ab220a1845374d0a628040022559062ca9e4c7c04348a3c32995d0e2062a13985627b01e602d809406f608828142180b004a1c8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3b20231ba31bb0aab20a9192818a1118cad5b2404b888289b230a5147998905c012030c1028a208504b631024c16010a04b) c2h3Z)
 (c2h3U 0x281bb0c33b242ab2293a921098118b21525c9b80b4305e801b08549a72683bc0112ad74028e507320049a8122d5cdc5502358d2c4938241b89030a96b58142834d014a8cf256063064b004d026dea189ee1444bd02a315c0bf12416137b05928a6e640b241085012a028f862044430c14202614a) c2h3Z)
 (c2h3U 0x7661062647435524368070514532312902ab7513645b84a12054f6a26c8b708c2685ed200d896d8684d0ba5c01b12db0b0b47a93510865b4098b694c50620eb6411ad1e8e5442196d0162da51341883ad902679b85410a235a801bac3411028c0490883060850231402612a) (c2h3N c2h3Z
 (c2h3U 0xc208ec6eaacaa6c80ca68424064282c4147368b135584016e919e24866d20a2835a0c149d4d42126a5b01879249ae0a581122114100cb048826d850213006201608b) c2h3Z))
 (c2h3U 0x42e0c2c708c486eea4c2c68a0a48260974c652af083f0c01a6950de084c06100354a9a3c09180c1040ba632957841f460c134a86f04260288182a54d1e048c05083b0854c1da2a0e838106972835b42bb050212cf046a965760622841159ecc8f5218540822b3d991ea23021ba64307893d6071203105088c1e3102a42481c2128189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x36716504636047505425421231389125374b0aa42249c2b2811110449408846103061880c207001c02c) c2h3Z)
 (c2h3U 0x338a293c28c2b03ab33a4019220a991d1b900dacb4456d017123049ab85829a00b606284f12d12700498d5ec642920b48089cb1545a2845e88157b439106a27a8a137462520ead0ec9422694d02d85c9dfa04a031bcd12c0ba910929478b160a38b410707cc049208c060859044234028408a14a) c2h3Z)
 (c2h3U 0x1589cd811d214d50199d4450c958048e2504c2e9d95c42904d8410b9b2a38d501651327a498b744844a08d026f344e8d04901e2ae5885581884838d24ac1d92e00c8968425713ba674131909405221050c107004ea28410601c0ea) (c2h3N c2h3Z
 (c2h3U 0x2a700ad02e708ececa044c86286a55282d70406f1b504a9d66080ed863704890244add1b8d04032817603b542a9fe06321f0a0c02b008888506c050442819014808b) c2h3Z))))
 (c2h3U 0x2b3c12c133830b4228b809b2a1a8219091a538995842328b2228a68305b42191624154d060b685222c482685ceca01194590a85431a82590c8b1112a863504b2911622228370ca652f423824906e194ca69c47048a58c2b11cbd08e08a4b1856239a711c1130ea2415368629c150e6d9d4a1040510261dcb2bc12080a20348571029ab4314e0594d162092a4e2a005a9a2c41255c85400ad43580ca2938a800ea86b019457215001b8c7421211108e08830580340248) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x21d1a10d8c540d5d5d80548851188e615d18ec06a89282031d3c8a5ac4b31813057861b49aa242a1935042c408826045884222500c406800e06b) c2h3Z)
 (c2h3U 0x3222b831aa33babb18a028299a110892883a3151dc36624409432b8517a7c242816472e942caf808452c5a1ce40956b0265bc54b11aa03f60388a0473b25617de0399a521100ac40a088127004142c204c0ca) c2h3Z)
 (c2h3U 0x2c34202bc3b32b9aa0333a289209988110dab84c51b217c5026278a01b395518940a364c6114f288520a91da0cac0652b23044902d0b39a1c811275962ab04834ec0e100e57282ca6a340c408e5916a2c54b809809c3a2d4932b200e8b901a5362456600f803421249084c08830792444128149) (c2h3N c2h3Z
 (c2h3U 0x219d40cc54991d819c881450950c4e9502609c4ee5c3045903428a1cd4b7310869a2574b039544a1821547088a488823802121180d003402a06b) c2h3Z))
 (c2h3U 0x1d5805181e055d8de054d155908cc40909ea46c14a10cbdd405d040929a3b14ea04051b89a4763365120769402a4f2c798b0298906d40e24f2950290321dbc0d1e42442308614957b3c648224126f5708c74088890285e2e58cf0110943dc98aa531e2190457320b6a893c2225203085050c20ac091e6100b0068169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3a2b021b9b022ba1810aab21099241bd148832d1e488b2314875096a3a2254050f8c20a4280c61054040a30818412201604c) c2h3Z)
 (c2h3U 0x1331ab2b392a382883b21a18a8091218dba9b454a03280e0176284053b96721440712b4364c91041924c06dc95a92240260ac4dbd21b042f02631a0b25476887a02d441281131006f0a8844142600a20520ca) c2h3Z)
 (c2h3U 0x421536065385360777524025431461246928a7b35171d60062a116d4852d5e222e54d1da2809c6c420159ab3a0cd31f8821408a576b32718640874c530a036dc4312e5e994e0085b80540529a3db48c2ef089791026ab58370810b8e2d00a0881448443832029020604c12a) (c2h3N c2h3Z
 (c2h3U 0xec424c8c2ec082aec02046a8846a636a6e8d52413f41a252c94d8429e7d82c39355a0c01acc4029840b95713a29be047a8156901491082480a60448222221808c08b) c2h3Z)))
 (c2h3U 0x1d45921e05619518e1d14dd9424c890c0841ae51d4c6289668801a893cdd230f7d00b67a593482119b82285002ed4b2630f00482d05a5e96083d081caa533d89413ba024157a03b68921722032ceb07740850e4096cc229e58506e42858b9814b2c50a8811213a0b975461eaa20852e30cb4063bd0c2026c55c90e85d2089832290dcbd1372141b836529a40284230d42b6105268504450828c6e521d49a02c23c2818b51593e054a27416905b826a071111048c109088847c212401e268) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x353646706774541403561251223693a178502ba38191803655121088c08b008c08304a222810601a02c) c2h3Z)
 (c2h3U 0x2bb1ab23b022302b0ab9b89201892994a9c3a510b043883036a8529470b636c206a4950c172ef9c921e92d862408e1c9182851b38944a4242280426319875b7fc119a114091028ce6025043402241a00320ca) c2h3Z)
 (c2h3U 0x30293a2bb2b9a402bbb3098a018912298dd49303a4327e001509a2b346763d44076152e90c4ac8e0a12ea5c54098d93302011dcbd0a32b0d2444325b97160a5be3052211090849e281461242424803800e0ca) (c2h3N c2h3Z
 (c2h3U 0x21881d0dd9915d5861940d04550c88d8296505eca742303084515a3a9cd344879a2105346b9ac885480d71226e539d08650c842e1e963f20c1b9428c855b49c412524b80319a69c8813a0145d1810229086825203102601060a80eb) c2h3Z))
 (c2h3U 0x1ab383a2b1b2bc2b43ab2009920809121a95b848d231a409408a21640b5794df20c268b6d5012e9ae411204da41cae8cf4414db0d3a924026e80602ab865971349ac024692ec14a3097d409cda8921646d36902a9a05b3cd0926c106b0a7546123944804b8414210129b8740414222086064149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x10ecacaecee028ac6082a4484663809784a409108a08064504222282121600ca00c) c2h3Z)
 (c2h3U 0x2c0a8ce8ceaeac220a4a6826048648336e74ac112068122c41950ea5e35406394351a885a4854600419b8a32579080c5803205181060b088146b254010604a02c08b) c2h3Z)
 (c2h3U 0x4e2c0e4f0a8c0ce6a826c86a26a404868f6a14330cca1820d1ed42a46199430234480dd3921bc741868901ba274378e8288ae34c60530ef0828a8419d52e25a8904a2b8d31904c3bc2062a10675b4896a240ba014411030a48828445203d820606210a) (c2h3N c2h3Z
 (c2h3U 0x2b239b8339bab08232902289099a112d5b8c301a4e6221057a89b34218d404780523ac20a4098270040c2841481140d004b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLLRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x194dcc09c915d419459005d9088c4d84a8120dd668931049ad338d9244a70867815304ab69a2c05580561ab008908225804241421300e808606b) c2h3Z)
 (c2h3U 0xb0b302a38ba13129311a2a9a18832ba1c94500bd8308782b09654a17a6604e874a02d650f40c06d51ce60a841ec1484a51a830dc13d028238b2095641a7a6503c8122114100ca4091080a4483880f60ca) c2h3Z)
 (c2h3U 0x1955e195d960911c189815d0408c4d04cae88624dd8152cc40902bdc4a1b09544412ba965143803948430b4d686e420ab42a4508e02ad9e54185442d35a193882ad0a5142380a6b795061483748a52c6e0a982246e914a4d9c1530428d14831a43da2b04ab29a345876149a09234520c708f68ac11aca68d15e18526822d30a91cda03a99029a6152394b0753204ba39481044d046024602c01a00261e9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa6c8ca6a8cac0ca48644228781f481241120c20b008c06085442a219007000c) c2h3Z)
 (c2h3U 0x18d180094998dd4518005550c84d090dd882e16a64d108c1301d8a2cd4ad130a3728b5049695802d9b1449006e0084480a4143022842180c206b) c2h3Z))
 (c2h3U 0x537606378280637526813574403512412a10675382b4370a11420cea651686e1410ed25a8a01c4cca051da4b51043899940612930ba76452a0444d50a52e861672880eae615cc1058e185455cc2b9a00b1c30a45782360ba4132c06506c2ae417485e40aa0d855cac290bc8135591a2b8b449c900bab23457618939200f8414b9205102d008223202c21841a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x7745306436655170165222441337461ba38290a36c2194b681024a0489040c2602181841300a801602c) c2h3Z)
 (c2h3U 0x5463770646565761750341025413232b9678a241055eb44096025146d2b0e4891928c1c8656dfd90339423182cdd3e5025917ab0826348a002d807398d008c08304a04122221600540aa) c2h3Z)
 (c2h3U 0x46eca2cc0a8ec68ec400a06282a464960b246d1428c4a810412a5894e1dbe408c98833a15c537a80aa6037b9214563300a2156d0b2684c44910c61a5d16ac1bd848aa540c9db832f4085b0a7362598163008bbc0c0283862050445021220c0a404610a) (c2h3N c2h3Z
 (c2h3U 0x51c91d4218d5e18d580c8c5910496408e05ae9d279e1002a4db9509c4dcc012b10438a5679e4c40ce764920a3523180602494dda86e7ba50449a135d02bca5490a913760b8459bc903785028a088904302502221180ca0640160eb) c2h3Z)))
 (c2h3U 0xe8c6860c6a0ecca624ceea88a2442806c1062e574b2452222580deae1148884142041b8d954a9144901603a78b4252208a00e696d4a4303e4a425cd1ad68a047c9444380d59a1328972119701ba4325612e415809481224c40a126081ce038108) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x329bb2821aa3b32808a9211a19055bb1922cc5180e00ba76238954a301a1e6110c89250248841431028420a05802604b) c2h3Z)
 (c2h3U 0x1a0ddd854099499cd1159048d0854c0580d15e62ae18e0141ca290d583314c01450a1b9738683d0484e2a12916c70860889406a6cde1a0f20c53882a4dc31c214129b57643218083e605481211120d00a088c04623402a019e0ea) c2h3Z)
 (c2h3U 0xe15d185c1901599d1160c09144cc84929421d8ee4982e0a0c1db2b8249303c101276b450a985d180854336e680cabfe90228dca46d5197840a53ac210c85b3044940b456738a926049200e352568ad0b59212cc1866169d16ca034152c83a18dafd242094517b8a625da129156c40a1088260a4303802240e009816a) (c2h3N c2h3Z
 (c2h3U 0xb22b902b3388b2121a8998122d58ba9b4c024e1380a49801b2376928509849421205102c149204c02ba18415006404b) c2h3Z))
 (c2h3U 0x15d0d9589e1899cd55dc4150850c0c5086e994e248111ed020dd329c481223da02132b76a054848100a2656ed408b090200c52d9681ce49139820a5b2d03c9922730210685b7a43246a14820d0b6f46848d428a8a5a1d0c42cad830bb1ada5480923f0257635b4a910247e047841380d00a028bc450422260112169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa8caec6208cac62640ca846249829403210cd4b0062020c16011810608a03200c) c2h3Z)
 (c2h3U 0x108558c98141d8d1d5814c584d090a101e86d5a4e35e00aa093c1b4854709202354a6b79018df02319cc10a0496070048244842423020a04606b) c2h3Z)
 (c2h3U 0x7455147662675270522310435143a7482b1653076648362a4f006d34ed084628a4d6dd85182102c5b0929a03d35b0499b8732540a65f8033c05103058ba88426105402061140640aa) (c2h3N c2h3Z
 (c2h3U 0x1c588985c158594950c8c50150c529cae0255a8581a1a513c582cb50b032b9487210563a100638034211090d0c4093088461e5803402a006b) c2h3Z))))
 (c2h3U 0x2ecacea610684ca82c4b02ce06482a86f25620d0a683278101e4594ae9205af0043395d4aa18877c04a96054318b718f40953076420e8c32d911ad1d6480e045db2054c195883a30cb6246b479520381176c406ca42974f201f5110d94906e9e403ea1210dd4c02a1b0bf30469310a28b4518c488d263405168a3188911442a49ae1c64082b3a908521cd8ca045675201a439b19404b3e1006a1482251242410c038208) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x31b80ab033aa322bb9a8a11a100918d983a534a949862042b6053a897a20069821419203044b0089080a5a62c023005204b) c2h3Z)
 (c2h3U 0x2a32b13bb3238802ab3920099191a0ab054b98a2c5b6e8c0a0b754931625cf1084e926a0d742ffc4326e9c51418ca0586413523c05ca9c0d08c1580a2b43977d60b1c532249044844283402821220c800e0ca) c2h3Z)
 (c2h3U 0x1a1cc0544121cce0d55855d1909488410e28950ec41d92ce80309043ca9dd21fc902b6a981350758390456d53026ae0b07204152e6a1d8c8e760822b5c4d10b825ac02456b89a21074b5802772b0e94420b32420a18268c5d50e7c4832904ba09c5a49882652097413b849310312ca64356e0b2e02a2594c86ac1d65c04b5cabc215082cc504b860a93715439e9214a40f28631692520a9481e50c6e124a40ad3a190dcb02cb4065a74321b90659680b441088c808507004382e6190148269) (c2h3N c2h3Z
 (c2h3U 0x18495c5d18d1898c410c958d04095c6ea095180e56620192b205d0bccc3510043a82165b999a02b4093010310069028488146125e428811806b) c2h3Z))
 (c2h3U 0x19505c20e115d905cd9d5c1a0c881054ca44ae96118dd01d823853210ad9c1e4b0091b2a584637407508e0d4842b670792a0258c945201e8e7500aa55c10c9b018d920b45203a698137b208a97504326c0636282d0940e9a604dec4234ba8a40511a0230469571480a23404508e95236c406a8008512c59e2a4d40f989125b0bc549a81f30a2638740a951b3ae0658050a0c40b328884940c205800e1e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6a280eca8aceca6c064248a6429c012d312100ca2494088870048442211810600c) c2h3Z)
 (c2h3U 0x1a2b329a02033b32a281112889a183c59a5314ac55a08187b436a2598aaa2190f0a08507004884642922481c013004a) c2h3Z)
 (c2h3U 0x40a8323b2b1a01bb1133a992109828a31d3a80d92437dc0406239784a5169b2404c348a6f136e2e4404a628d51ec1b8c14144b9d82a0d354824b86219a53745db045670c2ea0492e5a052d4c429a1e51c040918d3835ac9238c160a71546392807320c9403180c40a0288483071c4a016209214a) (c2h3N c2h3Z
 (c2h3U 0x86cec2e0ac6a2ec2c842a864a084604a2d14e97340a412c068d49a1d282442410dcad1a03c7b504a3912b748069a89098114430a0c8084462040c3961600c802a08b) c2h3Z)))
 (c2h3U 0x6738428038035276514576655104241235ba298463102bb1a0534ac10e83657e308a695821d2c4afc609d04a3158c3952890486ba3950722a710490d7472a04e54e205c9282e06594a342838c4958523294984271892b0a456293083096b4462c0e58448a12d688c59c0b0890a145bcb1a881590d096ab83521472b41852d5706a42e85683064ae05a8150caa058598b92032cd1550a2b31724065a92aa143a01450c2e9108c0680308230098229) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xac6eea80ca628ac2484602c68a58451110288a08187c842241422421207000e00c) c2h3Z)
 (c2h3U 0x1d51959d99d48c5e0190cd14048c50a8945ae010e603b081c4a353ad90b224600384592ba76824850730c4af69410ac2a1ac496629d02010521900da3cb42c4202996a8073145287e04b9014412030bca088066105823042600ea) c2h3Z)
 (c2h3U 0xdd495195c5e09981518d904c85080e8ae551a041d92501452b8b2481db4c818a07945638b26a50150c6a416f294d14a1121dac80e865a01411902b48c25bb5103832179a6b8056a0055803301048c20a409904c04122ae1420ea) (c2h3N c2h3Z
 (c2h3U 0x8ea68cece806c8a2c00a42486642b60c70542a8f18e051485e8e11a6e768613d310425c89c9f05429b430715a89600a3ec111100690852041240c30221807404a08b) c2h3Z))
 (c2h3U 0x2786874043506715565846233063121249b5384027a64c580264f5316820c95ec0041a4c9229d53bc809cd2145b0baa8b40a127b40a386551e80609344ec366a8ccc41962448d1ec0b38e03a492d43581a6b11117293840ab54c02071110ecc40a08920504492250142129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x5456540176742657321436105233685b42a907a421a1881501049034c04a2091084269a4603040c402c) c2h3Z)
 (c2h3U 0x2151d5959d4dd81d0c4c48491900cac0ca921945e45c10a4b4581a950c8008989a10b7526391c053881305018c40a209088146104ae2481c006b) c2h3Z)
 (c2h3U 0x786401763745166745031013524322530ab269841576c2c0b6d14922e60e904a26c2996090dde109223480d145b9b8a10512a84376509780160a8527410ed6e0024421164ead9c9d78383834d41a8a13be03439a2871045b72c02b999445220e0084282448243030401612a) (c2h3N c2h3Z
 (c2h3U 0x6367537420371564671254045136273981b456028d2c0856ca3530e69199110a69856dd0e28891243083ad15ca50f0682573b6084a9a200c9815403281108b626045104a021818402c0ab) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLLR : E19B.Tree :=
  c2h3N c2h3TRLLRL (c2h3U 0x10e0a64c2e0aae288ca6ec8ac5313028246065720430f486a1be8c2960c6d0259c3451052c09a5834b868a10b092187a4350df26150a636812ce1a2482a144d2c1a5c344885bb4a1509ac025834b7649a2153804b065730942ae06c19e092ea5d8520c14334115d4b3a0c01a866814b98a45173060cf02407442caf3161858c2da84261cc9421b105b500c4b91a8436100a32165798b0c2a6174c2130e64a10d482e980625c8d421a885bb4c21a90803f4388a9b265743005e85115256ace6800bd062ea501e048d4361485d48243899286c26075a4398b2100b646173480f0246a1b0642e68121c4c94360b03d2a1cc590805b1305873261b9a00ca124b0e462d7520194191c42610e996c1401c12a39d4d884059034254379ab0180b206580319090888461e1420a2407) c2h3TRLLRR

set_option maxRecDepth 100000 in
private def c2h3TRLL : E19B.Tree :=
  c2h3N c2h3TRLLL (c2h3U 0x1ca161d8144e1459191609d151e1c1904c80c89d4411a6a0c17482138a8234d4182e88427105469a8305d088cb220e865740b548a10ee859c0a4162904a8190b5d24024502831a9b52670056a02ca320e865740b528a12ce859c0a4162504a9810b5d2402448283a19b52670056902ca212e865740b518a12e8c59c0a4162304a9900b5d2402444283a91b5267005688270ca84e21560a90c014c86d25e2814a08a52884359b9028122740a92658b103e20cca08635124e09c415285421acdc8140513a504932c5881f086654031a892704e10a9420b0d66e40a0189d2a409962c40f82332a180d449382704537a9824651004c02b811443024c087b0058016367) c2h3TRLLR

set_option maxRecDepth 100000 in
private def c2h3TRLRLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x610745665307563647243513202415147368a0b98fd2058114411030a0e808445043780c208c02602b) c2h3Z)
 (c2h3U 0x1959805d59062105d41d91048c08d4ca15d80e92449d08984881b3942d23c20b08921a5b604375a1426294ce12b64ec4130244ad5aa10db2015040d4ab591a2e8029807365a12b978a01da015090c1030ca691084861030420a0ea) c2h3Z)
 (c2h3U 0x73184686250365576246378254131042b6789a42031359a01486056f0d22a93109462dc90da814ee2001b90b5c24a9f1c1213876590b4a4d3821034b72ec46061a6011ee028d865550c6024384b2d990aa38422b7106439a554502460d290f42b68a201810c96059ee53da2103d14b0c1a2a7c41207163a4925b52c581403050c109088426442ba1601141a9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xcea02a8a2c2cae84686042c4a87481141012e009b484846241830225022800e00c) c2h3Z)
 (c2h3U 0x22930b03a932b2281a91b21a08d4b1bdc0210c9289081a492560b792c131699044c40a069088a05044222601c202c04b) c2h3Z))
 (c2h3U 0x752857106645086347236774431322051465037b812a30d2408ca076f025461a44055e2c18aa4cc1a34181528dc34a16c4601578b602a933068b06054b630d285b11426881d950ee0c8a211a5bab0451096642834b75068a212cc8306e4d42b6912654490dc9a946d224ca88a4a2c01d10db97706894580a321b72ee0b1c0111108aa029086805664182141a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc88ce8c02c0c8aa042a66a24685935481240a8084862054040e3081820c405200c) c2h3Z)
 (c2h3U 0xaea0ce6830acac80e6ce8826464204aeb08d344026e85a0214850e9adc2282421d21285bcb0af1281ab56107382489e1487134368c4e10b82890a1645e9acdf5044a9bb00cdc523e70832b7843a91057ea093a014c112100a88485082263c38024210a) c2h3Z)
 (c2h3U 0x184958194d1015d9cd5148cc4108586e0a9c164d84210cd3b421828935e4119460b28a1376b00a9a014090d1006c8081c76441220a18206a) (c2h3N c2h3Z
 (c2h3U 0x150ddc9d40819158d84588150cc509591eae4420e6bc089cb4538125acf121275681b0349a95a223c4130100c9b88066085022c021414405206b) c2h3Z)))
 (c2h3U 0x68354561485607324575762688213421030476893215b1f5a0032900f6c4b440e40a8c2e1e5459071c21109b248542d8d980a7a1268b43901f260c8c4610f6a34408c1284d8a5d6c208098118c154ada3010030106547a983b118a48d4c170eb24683fc9112c1aa085ce47592120543d992cb085222462b38a05911fc4287296d04142e3a484585d5022e68c7e8835011cdaba0b0fc04608265b31a791f601d50104ac109088828243f0106228) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xbbb0839a89ab2b323902229b1190c0bd21934d84cf460483ba0659219764c18033590a0e0092080c50442818209406604b) c2h3Z)
 (c2h3U 0x2306051543783565277641456423021a0b6738142980f405052a2f6d469049c001c869a16e4d88ac02a53c4b0598bef308a2953640b188206038092210830508908428245e82841160aa) c2h3Z)
 (c2h3U 0x6ecaaec306007028e2ad086a2c48846414b0e48620d286070aa1d086e594cbf0c4d8a8143539a2b218808472b169532fc30b220a4d0f468ac8612961c10c8658fd0c1389b22dcd102251500432581ba763ea2856d3482604eab104469a11e46cc1562884dd132820bc9ace10581634b5a92044a1c12846a3156ec7d430a1aa50c481d562050c5312a038c9ace08926487193b0558a10b807501241090e0092088848247c209) (c2h3N c2h3Z
 (c2h3U 0x6012687564562376374532135021463780b14a5993300a3146ed6048b2e0491a5ecd069422608864a192dd08344cd02613b867a40299a400f841481221014e048908285722821880a40ab) c2h3Z))
 (c2h3U 0x2b3a1a12b44b1b9380ac30b3818aa2111dcb095021c29f78c074325a1b9802c309084eb160c3467561105ec08e55928faa6059402a0cd39a0d46478912b604532ea8c108b520e436661d12289652041eccf622241b5a09052ca0c42432486a7105b3ac380c2487356b00600591450e628add8a48b01b505ca0b929ed1445391786b40a41224892c0b4246f06e41942dd468a4d20c90308995cc302539f4045082795a461b41404be070605284502301441120a401c249) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x40277612565640613502431435226b398a4057a3f205581049012c2eb006102822601421140c409802c) c2h3Z)
 (c2h3U 0x133280943b80a32b322ba9a8a219101ab51ca5c1083d8690b42309786a5782d0030a936e6145139810ed20425c995ffb0080cc2b51da3bab490916ba3054878bc84843668e0b0d31710889852e01e68e2ea10d0ac83dc1b23f341265147230ab979e521811481341028a8060445022219e0e014a) c2h3Z)
 (c2h3U 0xc8aec6ec8e2a0d0c6e8ea4a60628424620c8b73504d05302d289e44c21570a44355b990c4a2ba314239a4120785b738244682d2e16b04c343085501e4eda097205141950a5b82cb90023106872a45397120278056011030f8c40a0a50848241432010a) (c2h3N c2h3Z
 (c2h3U 0x55d99dd419451059480c8cc9059168d141ca5a063650255bb290241cd041145b9a06178439fe129b150608c080a6805024240b208c05804606b) c2h3Z))))
 (c2h3U 0x678015425760748563847546379243031129640b2587a3104a80d228e6114a41f1421a451cc2a1483e2824d39059b28c074501840b5276a131409110816a4f4c26281212d5e84810e604fa4084ab3da150988541809567b4a21310a8285120af686d4240d02c1d2249a8c44a984583a4495318895304175046a32891304848c7536e04a227082918ea6dc81444e10311c8b242d5b88e01a2391648a5b711c02d8055012210dac404223441a0228) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1baa1bb22b8a33b280093292009995049b13dc22d108821b362094a58960047849203030c049108227e041210a09402c04b) c2h3Z)
 (c2h3U 0x10c6ae4c8640ac02ea8cac40a282668572a410826f4fcb02005ed0a8e561f8d00dc9c2d1030a3db520903582b7a46766a18a08f4d16652fc14104a9e2c1658df7a061c38a5104b2b7c1888b6a12079547dc2192211ccc809226044504282820b001610a) c2h3Z)
 (c2h3U 0x1519cdd8e1d5840c15149d8c894104c90441ca996ce255a280b38944d1822ab34055a81734b6024a02a0972ace74502aa04445a690a0ed5cb98704b021928dbd28b0c47325684a0b92de1428414f2c36a695c214d149865ec293f82a2d35b990cc22ab015256b4a170834b402788140325d120c60904700484092169) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe48c4a8ce2c866a486c04a3e0104902501284483080a45042840639c2601420a200e) c2h3Z)
 (c2h3U 0xec8ac0e480ac624eca4802c6a4862eb42d73086525c81ae24e949d182550a82a184dbc310cb5148b7956480a139362238214111c6e4091088852030806803401a08b) c2h3Z))
 (c2h3U 0xa8ceed06c8824cea242e6c006420a8a65524ae876d02756112a4951ceda04eac12153c9822dc31d40c22a790345b863a814544ca96033066a41286a5e0d94810ed024c89b85ad241188046a265b401983352054352e70ca4087680a644dec169208c40135d083b1a4929a201a20a198534763b2033805411302ee091080a406218128189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x13507456735476545326011242317b38296540a34485803441281105018a6c8907024301500c201602c) c2h3Z)
 (c2h3U 0x1a1aba29330a03abb231288a1181c485d1a8923b61029690ab5321476c202b805431241102c48a2088260239c06404a) c2h3Z)
 (c2h3U 0x7460335665052127476651252144303a065b498273703a0096f1462d24ae0320218865d2cc29c34a051322b8c049b858c09846b2a53077090c0900b6d24e62de8c0a80a45a1d6cda40a11b48125c28d36b0c2564a39180b76940c5409025012c408b080651048236a01c12a) (c2h3N c2h3Z
 (c2h3U 0x1aa0b38b903b3218ba932081a929a25118b5cc03cfb610638b42a95179f46208334eb064d7198c05d8854eae1027c94823a8c01d954cc228118459a26b379d81838034050c1038b4c4884502900a40620160cb) c2h3Z)))
 (c2h3U 0x6570281750318801644755266534324320151876340ba91a5e00a30ec6813744c3811461d8d02e689870128c3b1a05d4930e0182043165ba9143a00e6d536a8042383011cdaa6d508047060139b54daa1080e0c0127043651ba914360070d52a96042382810e1aa552c804705011c354aa59080e0a01ab456392810271029568ac7243004e204aad158e484209c408bc021a8b5d48a17007869a5b40211c0c08f0d34b68402381809e1a696d084070300bda32994c0813840c7b465329180270814f68ca6522104e10269d1964ca0409c11253a32c990c0138222a74659321082704431110c09408a052049038e270328) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x67420375516634254063121354284293a1560ba36a098034812751089048a070041a2821901220c802c) c2h3Z)
 (c2h3U 0xcecae0c2ae4cac0a6846808a64428634f026128b64f909119c600e516c9f211211a8a05cbd4435105631504b97a886a10b83d501240e009804223102a01600c608a) c2h3Z)
 (c2h3U 0x58159d9cc89d40d1d1d58d5090484c1c215884e6ad85c40db3a41ca90531c484ab14765203861c80cd5046f608a2c6ce0006d0e99ca558d1902923d405c98b191841584b3a6279630249881411205028c20a1084248a2221f40ea) (c2h3N c2h3Z
 (c2h3U 0xe68c0aea8c88e26a0c0486242c4a7648d4b2106f3934024945a0d01ee6a8323014dbd18ac4a306254728306b1a9cc0594b3140c0498086080a70824221410602c08b) c2h3Z))
 (c2h3U 0x5816458751867270405714520632433211a7b05649284c69810cb2568742094d241d42c490e1a52fa22324951c05baa5c40c53921a7b86445280d42f60ac925098cb01a164ad0e841299482b858921c34a5f2444692a380b754b84186b2434f70c88a481952c669c18a0c7860b2d2483990c1480457639541a80b4b2059e431090903102842281440e00361a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xcc8e2caae8a0e6c6248a0628c45881441301025018d0e6102a81901600c403200c) c2h3Z)
 (c2h3U 0x8eacc88ce606c2ca80024a6a64824500ca96f4271e200ee5e8144c992398c81ad8315248bc8210cb4a837259068c8107d91240a0486080a6024441480c20ac03208b) c2h3Z)
 (c2h3U 0x5d1818dd85415d88d5c5094c810d186da5d2280945cad202bc0518cdb13c184149815b03a627810062aec5537006ef10301194eae44a1aa9221b8c5ca50293c304ca459b20768375201d211121048c02bc451042422810a0720ea) (c2h3N c2h3Z
 (c2h3U 0xac6e4eca0a4a2868c0022c86a6485ce101ab0081461050840628222418415000b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLRLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x19cd9c59d611d14d8140d04948508c9d2024d856e7a25035c823c1d28ce0424031b87a6259a2a251ea104300c81651030420a18812206403806b) c2h3Z)
 (c2h3U 0x2aa482640260acca4806cc8a4286f564862a12cf44261eac90c41659e884a3dd2109a84b3d10687ba421305967a20c981f481300c20a406025442a418206208a) c2h3Z)
 (c2h3U 0x65106754562364032275642303511424a6371580b2ff043640334d0ea86d08165ed0a0d8169570263a95850cc21aac04601a6b79582448601b809681030d54a028a02681820260a9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xca4e2cf0a4e0a50028a668c46820d0f2556a8748d1801e1a68ad14e91a283aa1dd349085200687345b6a9120a400b1f1106048444242828224822418814412201e08c) c2h3Z)
 (c2h3U 0x62756743602010453603145524321b37520941a88c7108c6ae520943118d40a4eac08519d6531049dd144bb280ca91034b2a879605195210b8e3600d0044442838024823015012409c0ab) c2h3Z))
 (c2h3U 0x3c090321ab232ab121b042bb9a81188a134b8add41a01c7c0a23961745a8038d810ae2804716d265301185014de4aacb160152389dcc2811c1a0a32b60a5781937d4102c68a53570e5368099c0c4952a6ce2c8532a0149c50d9c4908356a428179b30f20956e83260ac459e408caae0559e50dfc0c01b925b48ac161814304958b67a238681524f162a60946aca080d09e6a1584dd9053b4dc082d219b518234a25b017893842151030c0ea294044819806405200e249) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8acec48c2cca60a842624a87a0149b1050609288545403022c023020c02600c) c2h3Z)
 (c2h3U 0x29033bb33b39a2031a90a89a00a1291d295c48b9a02dfc01846702a593b809108f6c6814304b02601ae8a4104e19e2903843b1a290dd4c53064659b830417286408d481241030d54a2860229018202601a0ca) c2h3Z)
 (c2h3U 0xcaec062ad04690ae50a8c86244a8026821456b06f2c21701cd50aae6185a12c05d01c3ab120b5e542564971ab2836e8a10ce0b0852374d054091acd426a1c56826052dbc30218cb174422750a1849b66a23814cb283056e6ddc582c2a0ca5d915ab0a15435a89904bb6f0d010764589ab26e60a5841481223108c2080a60855609806818a) (c2h3N c2h3Z
 (c2h3U 0x653176740706453756045431223127b80142395a9710884e2750a92c11a8132da44e9d50a263823549c20a83b5cf803278651b390a493c02d715022c40a089808308064a040a2c21480ab) c2h3Z)))
 (c2h3U 0x8c0e4ae08b02d0ac4eeca6a68ce6240682472d08f56420382881a11d468e4ac774423423a8d194d8ee88271a362b8540215048e346c5708a042a0880858d5261ec48ac04d92a308439882520687a23b49051fe908d0f4476812a3fd20898628e6d1d471212130c51cdba28e24227156a0b9823248818e2ad41725064910282dc55a250e890204c854329db8912906490a8653b1722520c5821290c8062e5101a0142070208) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xacae08ac6cacc864628286440b803441309024c84a408184282141f204c00b) c2h3Z)
 (c2h3U 0x381c0ab143102bb3a2ba321081aa091b44a985b8d2351d0028a5641937070f8045300d4e36690ae4404ea01e592d614c484d3a1288431c2f812472658ba031838425411088d8087a6083102c02061440940ca) c2h3Z)
 (c2h3U 0x1d95984e1dcd0191d5854c950090c4851ce815ae097ec280a39d032dc12fd84837182654b905a89050e836a07254bf06490066a1cacd9778c843a0da984952fc18a4019a827b365de3100a4d6631492bec448149ace069257d88534598254928ae209268b3049a2515c411580350124100cc78a8060248418a04616a) (c2h3N c2h3Z
 (c2h3U 0xd018dd91d85d41915054891408cc41cd852e89666fd04184b5bd28a14c62411ab276498309aa0879032090a0c08a8085076421219004a01c06b) c2h3Z))
 (c2h3U 0x1e15958dc0558d201dc5952140908c904d02ace259c4915d805a195382b4c22aa8058b193726404531214072ed62a50761262cd4a90261851424805310cc25aba274881623840b95a44c83128ec3407056894c80a40d96a11c5121503b4d1d9240295828216520b973a84461709346c116e248882c19e8060d52c910854139aa4c50589a108ab71358429604400718c7018c084a041230229022c1881e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe660cca082cc8caa48224840a678032091050d0a048608185104ae38021214800c) c2h3Z)
 (c2h3U 0x39b83083422baa39b2a8810a1a1191b2c215cd0846942436584b29a108d2828ea92d70146318c889d525a2c28c6319090b834a52c59c6612217069a458b38cc225c0120b1f0b0088481261050848210601c0cb) c2h3Z)
 (c2h3U 0x2ec088aa0c290e4e2646c64a60a42c90a5526ce216d9640648d41ed8691d64051c8c303a295bab803258a91367b4708260940d2a2f704e3448661005ecc959d70384b90c52d81b3af068375912ba80475a0c3421141088a8093a84461058444820c10a) (c2h3N c2h3Z
 (c2h3U 0x409333a9090b0329a29021a8a1c3b1ad490d850c4149457a318260a1622981142118104ae8694050845013209806404b) c2h3Z))))
 (c2h3U 0x1033a2ba131aa1b83a93433889a9881213480d9ba540be90226901b3748a17d20252ca8260f1627a208a59504c1ee04f440d94c0b9832a0c7620409b852137a18c84481370a4274e3190855c5a4c10ae8498520cd81b23d428c50a219b03647a5818a143889060a2091070043e2d01a0148) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x37764350417076655406212315342a9304217b68a2e51183d4031808826044883602901060c405202b) c2h3Z)
 (c2h3U 0x2b3ab9b01398122329100a21ab188b45a2cd11bb0aa041b67280a3597da185a81076d4080a61048230220c1180a804a) c2h3Z)
 (c2h3U 0xbab1aa3b082c3b31b2a040a81120a19923101acc58ba26a0437a540268b958ae00c4628af7120aed9105c950e82e1955b20498abc2558328960442178b903a559298162064ea9512959110d8125d4a8616198085c548b12ba21626483104269ab73c64c08e76c10b254a94904ede485582a0f3912583cd1b2c10ac80c1307b29415a83b40c985728051042436021810c0b002a1c9) (c2h3N c2h3Z
 (c2h3U 0x1c81851859c55481918d14144c890c166886190ee65d20081a13d4c5b4ca2240943a52b176992069241019006e329088c450420c1a014208a06b) c2h3Z))
 (c2h3U 0x78251045768341204785376134126053298041a732563d14416a2e135064c7b60a2d45c268e098f6c1225c8b9032d419162060982b3a417376a10c130566942e6ed4102acde1a5094ef2240559bc324929de444813752a9b042d8851026ea5572085b109214052daa5c8fe15040ba984db151fe0a881753096b2a3fc14980522118292068043e3042420c41a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4e8c0684860aa8c60c2aae842654050f8c10a4280c62054040a30818412201600c) c2h3Z)
 (c2h3U 0x8caec80af06ce0aea62c820464a8624972c2f4700505d28201a50ee85499da222b4c39a100dc49428a139250874683081968d22f4704105cc8022590ee84959d92232c4b9a1058c492281a932508764830419c013b0a0282450442220c10a0c606810a) c2h3Z)
 (c2h3U 0xd19c105918d9094158150c884d45009d6cea5a1aea0c0da9b45123835c3801829340a5b6602541a4d48111102298242441a2901280e006a) (c2h3N c2h3Z
 (c2h3U 0x662016725247645420531341537b3481a26059c2911a014251cac408288066024182b020c05402b) c2h3Z)))
 (c2h3U 0xc04caea2e0cacc4a8e6a6e08602288464d40b249626e54d301a814a52c4dca9a50020dc39cab1152481470b156a8322a28848e16a2d5064545088d0adda05668a8201b8a9c58521314f2488194ba70325298488e2a7701484c53c8a20652adc0c94a611252a13c1c80b14e04aa542873901629c055c012e310ca1082870042413001a189) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8ec028e8a0a6c86462aa6824c41809481321042c20a1094080664040a1120fc00c) c2h3Z)
 (c2h3U 0x3392a82438b1183b22b31a099901228a81b1543a48c38c0141b35207a6883c888f01744c86330f1105d22cd9486a587a115458232b891c2c421a5293b7614080a0a3421285048e0092051e4c03402280700ca) c2h3Z)
 (c2h3U 0x24039b3b22a31ab240ba8190a8118a11a8a43c8595344c0195671a042b8662884826f0b2d740ce0c0961c0a450e9995921204d1c58932b3e10a43296085b7a63801d301091045028d70a0840a2a21881060ca) (c2h3N c2h3Z
 (c2h3U 0x10c6eaeca628ca0d08e024824846a6ec636a090553a96016e2841cc91a4c8d05b2b8d1a414cd919052b1960738a8d21256951090608c083280c40a1820a805804608b) c2h3Z))
 (c2h3U 0x320c312a29b3a83b283b2c19018a09219249039c50ab288882106b9785342303064f692c650b429fe0c1cc96a5a01054841138c20159ab52948124a19273b06850a86024ce80771346d08c90225c8ed9453d1185c2031c950ba8c222a120b6375944ce42448f4cb13602a5821a0de8842da50c3828c152ca398d829502691a658b0374360027c1b2808845803422282141300d01c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x82651470676675234150452231304b2315768aa3e4a1c012110c902493a84460845038026020609402c) c2h3Z)
 (c2h3U 0x118c09940dc0558991494410cd850a96059ed0e4244c02cc0d9b2a539490094954b2816703906099881421150e4c9028304823802220e001606b) c2h3Z)
 (c2h3U 0x58470678411673655738623130424521267ba0493876b44040734ed68a2ea28129cc250ae145ded015a830cc391a2da304b58913a62746606044a6d12e2814be0884518c2de4a29a990190d24c5b1abbce11476301984ba579e225a011030b0c8095c8225202c021208a12a) (c2h3N c2h3Z
 (c2h3U 0x180dc520dd8d59995cd1480948450ec0c9ea2505670b140591bd424a8ce162478a956b10349dcc219016010c103ea0288450448236029018806b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLRL : E19B.Tree :=
  c2h3N c2h3TRLRLL (c2h3U 0x1a164c9819505ce1141d89060da14dc4114c88c66c811d9681f4b0533c842190d8299406a79804321b0532402112694ecb60ce1815a4dc22885035a842b49b84150a06b504569370821a40d6a04cb260f144281acc21964c1e0a8503598232c983c10d206b30296a0785143b0c02d12d40f0a82761805925a81e150c6c300b11baa45d010b04a14837548ba20160942886ea9174420c128509cd52e2808582509439aa5c5100b04a1247354b8a210609424570a9520c6421b41a5524e1cac4282a8345c2a5481b1086d06554938721b0a0aa0c970a952064c21b418d524e1c842e82a831212b5881cc50670494256b10938a0ce08a84ad621307419c10c91586c0e62833814922b0d849c506702524561b0983a0ce047c0313c9408a05804603023e7) c2h3TRLRLR

set_option maxRecDepth 100000 in
private def c2h3TRLRRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc4006eac68cca84aa0a862c484207a0150108505090488283061040e3e811200b) c2h3Z)
 (c2h3U 0x32a39bab2b0a2b9b4348089192021929505cbb20a9bcf910350b47218a67951214164c6e2a92ec614202a6dd904d5e7b08458311b8aca3b14909054b72186a7948a00426b7530e8da08498494eea611db4088d389cb405922e109151793680b425c20a5819403044a048427d010c08a06801614a) c2h3Z)
 (c2h3U 0x104c068ac4a8a6ae0c8cce902022e48466cb2300e54965f700a989e4c6d600d7c415392284dc31a9050812394867a50476814b62c704920ea9c8489d0226d5a853d8700149abd8a4323e083532019764ba55202745b2a0d0088282830824413008c109) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x24ece324d042608a4a8266a9c013c2a1090882660452041a22811407004c00c) c2h3Z)
 (c2h3U 0x2e8ac6c0c8caa6ec0e0a64824264846f0ca9203526710019246d69e0e4f480aa0d45b498149d821721ba4965038c6223534c08a048608126c021810a0a808604c08b) c2h3Z))
 (c2h3U 0x38322b2b9a81330ac1202b9b08211990a5c8d192ba031b5508062473a5b8132a54146d2109624e6948c11e8d624ac18c7054248b59453a81550a23849b70a65136807920e2b0474d66bc0e0e1682c651c8d981ab9559a32c809a30321763042b9a535a0626c902124b6e5a80b1184c1caea14a781289d4a2c315b9b201c3041a52986736202b921497240c088c03022a020c1881c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4c2700ae84cec8a088a2c62446b31d042c109808688066405024240d008a03200c) c2h3Z)
 (c2h3U 0x1158951a05619c199d49d4048d0c4c909cd2295a46e27504153a9a0cb0443e403b639a2071456a6580268c0f516b2e34a09289ec0d6186259141d3b12c8a40432222420a8b659318a2047b49084c2040a2822141320e009802c0ea) c2h3Z)
 (c2h3U 0xca48e6a2c06ca8ceab00ee620268484b43216e8c46daf402c8e992006559acc009b52dba14832f90880ba573694163e308f528d70024adc824ac4da291c815b2848d933a4548983710511ba453762896e0035421089046dd082860240c28426001a10a) (c2h3N c2h3Z
 (c2h3U 0x3867817346570478361250253264165a9720b8439d7a0042c8170b52f3d6c01ec5a10094ea6f9a0021d38b492c4b330825a9041b8639d62c11a1051006d4c88283030222409406201a0ab) c2h3Z)))
 (c2h3U 0x21cda10d5cd5dd90d5816119c41805088c868994ede06403fc0a259b948d28409d80528b4a630759238c206134a4c830e445416ae195cc104885a8202a39d48c590f550153a4207698b20c920941270ea4c245d052248ed4529d87ea02900b5ca41ad11b2183916807a5b21b828974f30a46c0839443094c2e865a1c77081ab120cb9d840de09225896403ba11d00398d570044240c2601481120a21e8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1d19c85195d150998000514cd48c842a4855d8d2258c0c489d942d20351220a9312b8a5046a24229f8104c84282481846040a25020612209206b) c2h3Z)
 (c2h3U 0x2b0b8318a33a39318a03a202b11892992830a541dcb31504a279613804566ca0410a552d626f0910880c691a25c960d14110cb3842a1d4160a24937ba0216884001b881663109014c109023900c808602c0ca) c2h3Z)
 (c2h3U 0x724625736438506767150051443321265a912347b85a3220a852d16f426b5641114e46c1daa16dc02925b9ad3040ae051034a17906b285cca09286b6d43004ba5015914064e2de975a01c2cbb51209dade130341280b69755ce249dc101460242431028412210c0b805212a) (c2h3N c2h3Z
 (c2h3U 0x19c40c1908d9d51899550c0904d486858a25d500e5da443a29b4d1458cb540c0187a3692b59b8491c01209181076a208847044282c014808a06b) c2h3Z))
 (c2h3U 0x80e20508ea2c6cece4aa44206ca88691442b6072c855061228856cc2590aa0a2c3d5cb19202143402840975a61b42661050812ead43684cc12e8c19c95205090a14d3192b882421110a9a63257014842220da4142519ad008064422221440e0109) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x866ca8c0c8c0a284ac206826a45a01181049026d7088480a68024222810c09200c) c2h3Z)
 (c2h3U 0x9d945819d05d4590209504d9490c0c899525c206ea301063c90ac05d21bd9078971065b824374e0e08f74632ad011641a91ee8c6558222c834a9c3884d3594130625387109a62b8260c2f568a651220e94160a5a9206dd4e0b82514b5240db9ac170496a4b352891074a070134d0836ea705c0a8269a106dcd60b814c85d21b138ac5a00e90ba43627518b401b829441211180c80a409107262881481ea) c2h3Z)
 (c2h3U 0x2eaca6e8ce81048caa0c640c262a685690ad4e3204d2e501580aa0ee451bdc84513a59c828c381488ba01934756869238160e874502b2de4620c6c9259601db50a235214c2983dba10c29a12b58367473a08d805568a408a26024142240d004601a10a) (c2h3N c2h3Z
 (c2h3U 0xac408ec486ca4e6840a266ca838034493a4e0094080c4904060c205403a00b) c2h3Z))))
 (c2h3U 0x57384146715327601084569486703145322928b54a16371756008326b14ec162ae8048da26ac1d504e48243a318d812c8bd821924758a136b16300d4c02ea7097222e0140a2d52858dc5d38010c9ac53b058ab60113689ab0754138a094e8c63604b22f5084091d6284dac58a031300ba9c25c88b4052b814709a65168680b65521082e6290904902dd469a2454904b48d1a9045a0bc029294b06851a711001b9b05084643402222141060c8228) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x37025715266606537461524343021836b492a175a2e825a0142908304489084264048431e2a01c002b) c2h3Z)
 (c2h3U 0xcee0ca62ca6ae0a90ca8c084626482482b31606d4eff0d004c0ada295d1ee9409abc0234d90b862600295784b6a37f648280c36e7504afe8520dcaea0641917d03805093ca429b3df0521687524ba037f2093a47409181030c2088841432015802a10a) c2h3Z)
 (c2h3U 0x2477654706574562036450115343221b758a9046257c2882e4a1506c92af02a0dee106429955e831359500cc1a3abb038078ba923465570065da104aa1464041840622210c0920a9) (c2h3N c2h3Z
 (c2h3U 0xe410e48ca6c26ac0ec62a82a08645683274f0a412f1481e44c9a82e125ca5009ca84535b94bb128b9265483a7096e15180544120301889282878c1220e004a03408b) c2h3Z))
 (c2h3U 0x43707156063722464725625105341346a327b08953e521174268ead1247c60615288641e0d8f818098dc03acb2518222123561a87b04368303c05109082ae881252041815400e0a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x68ecac84c02a64a420682648adc01281034a4e9108a070048446041218812200c) c2h3Z)
 (c2h3U 0x195d1d585d514099190088d0cd4460ec541aa5d1ada24454d89b123abec3081297a540638602251d61012a0c4843802221181060ca03406a) c2h3Z)
 (c2h3U 0x1c909d184dc1950dc155d984d4c5008a086991cc255c9d0410a2dcbd31838f81807824961ab37246808e43356a070dfcc81851e2826d4d9b9144193a5acd0832903813b850674a25ac053805203141088a2099084852e2180c40ea) (c2h3N c2h3Z
 (c2h3U 0x62ca428ce460eca2e804ca28486a6cb205491663394462d06820de5967d8609cd22833958ccb09802ab1573849a001234e5208d00a8084a81441234020610c09808b) c2h3Z)))
 (c2h3U 0xd0e272eace8a6a0270490c06ccea8404863032e1668cb43572008e15a6c411c975c048db502bc190f6b002a415389b071e95004ec8612356a34260ae958850225c62481131d5a80ca40b08826793540128b26a980f356a426900515205e891ad60c64891e03a481b52c091263805913b70864a2866810a4f472d608508b0115e0268c86ca2140c4d1b010aa388f1c88406ab912530fa3894cb12e6562848c620942119ee84c910c20ca593b28540b1182940582b6a372802914a6f684d3024ec512a5e16c9018c99064011a8c3a55c93f0c46193470b85226c10b0c1029012c5ca202421600a6308) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xcacaac20a60e8c80426482ac865e6110909090288458040e30428221805403200c) c2h3Z)
 (c2h3U 0x536715466570604637575013423242127b5a3690188092212d5008264aefbd110ede2a5418861e2063cb50819422b0d103b8167430a95844059d4300c8246084143102c01841280b20aa) c2h3Z)
 (c2h3U 0x21ab0bbb239b2c038311a8120b0a9218cdd18322b932c92029148b5673a6432111344ce276a0cae21296dda40e0859542228144a3db0d329086b14a285637065008dc26b008906082821e011205404a0380ca) (c2h3N c2h3Z
 (c2h3U 0xace068ac0ece8a2eac42826064a84834d0b6072f24288142585cee0926a50414b455821bace9908762495a08b39d4a098030890249308447864282601480d001c08b) c2h3Z))
 (c2h3U 0x321bb12a03b113289a20328901aa18a59d2bc8b402661051927540b68a4e61c0a048c6f363090c3120ac518268d5058584010ac9b5d21db094b0698a574134de08b50104d032ea49028504424183100c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xb00e24aca68ca8e082ac624c684550c0a2872f46864118284dd60ae8e09259aa13c3048d211145b483a27901a3e20d87560108ac02a809085404a041821219010608c) c2h3Z)
 (c2h3U 0x3301a822b32baa0b1b918aa0a118139b5c80c22948a4282476391b8a5912812ce46a1302951d8b010a24ee994424402c124559cb288487038567389b420190c033881441103025018e209044143102ce1280cb) c2h3Z)
 (c2h3U 0x10d85d941d84d5a1851c14090c84d148d4ac629c251dc128033a94c218d3aa2302953861b47a7923416aec2087134f20622d5890e825e17189801954c5b3a2b6c1186ba934728015f40a38d960110302492050c41228420a0460ea) (c2h3N c2h3Z
 (c2h3U 0x26617654646520204535323114509b12a87349c220da93405141028c089047204c018807404a02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLRRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xaa3c3382a329bb1b3011929218a094bd20c5b02cf32181a486570b939bc429a27110d008888504422902481e010a01c04b) c2h3Z)
 (c2h3U 0x1660524725016274614235130543306b79821a57a6a116108b2474c2f5103201058ec9e69e9204a195d4ba8c03d8190609543178ab7ae129805511089060ca094064e1820d00340aa) c2h3Z)
 (c2h3U 0xc21891915cd95415861d1c985441088ceacc964061d11d64033d2d8a14c0205a840b1872a63954fd440094d17264e2a4681052ac189e0e555c4211cd02c5a38a5d881a469b57102853e508e3346d64a80734a082ce1492985cc704529a43584938a240893b895410a26490071225090c108ce6804223402181a0169) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6aac0e62ec8c42c882606a44b8096050a1042a208908445784822c021218402600d) c2h3Z)
 (c2h3U 0xcea04ec640e86c2ac86a8248206a4c274f296a11265049e4106d8e94a5806842038d9acd14af0c83a17b850462958119811481205141028d00a8867240c1060c408b) c2h3Z))
 (c2h3U 0x1106cac8eac08e04ea826cce420a4864272a643750ce0735050094c6a19e6ce6209055acc1a1309cb411831692b54a037649043308f4d60a620862d42a105ce48db0520bac82141db19c09446819302b75330122353164ce806708131ca85a12416cbe80e413521bda8095101aa5378120b942f403385160f0a0d00a803102601840c2189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xec6a2a80e8a6cce06442ca88625927411280c40a107004a040c26020a1c803800c) c2h3Z)
 (c2h3U 0x5742768435062605431470116532423b04a79516825e6a10ce80372a6510ec4a2d1ca181684e2909102b930d4a45c3f07040b6371a9288000d1c4b2209845104243082821220380160aa) c2h3Z)
 (c2h3U 0xd5d0d01d50810598d9cc004518948d6909e024d8557b4821418b55a3cab7980678021b3945663c308a3047572e8cc84606de6029098d58a8a250b94359a282ea109125b309864a6fe08d9d1402a2480a6405044180a20680460ea) (c2h3N c2h3Z
 (c2h3U 0xe086cace86c8a0e2c824a86462a0437004d28e6b3ce0865a8e106dc823d04c12845b23d49ca00323ba289047619a0035a114050a0c8084882262054041838e0d008b) c2h3Z)))
 (c2h3U 0x6472072653436651470568241534210326a31b90578229090d24f4a3661031a062ca1254e99c087b405394209b5ac91164029801736b451ba910ac6f0165528435120ec9226815845620c24db9a8854311206863b8495721a0fa05980b601140a404624143ac212128) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc48aec468ec306a2e0268a46c04a84cb734810e342c03d884262ad0d6838070a1adb4c1054fd00d73456b9802a9fa017911403085028a028488246f018814412208b) c2h3Z)
 (c2h3U 0x38230b28822bb29b89a3a11aa19030925d44b9b290adac205946a8b310786782020e492714cafce24229ae5d4c109a5a1212009b5bc2cc32414a9b1286734585c22960108300cd00a108064f440a3421180ca) c2h3Z)
 (c2h3U 0x1d18dd81594c0549d959d05490c8410e1e44ac1952981d8041548b3a859b0750873248b9a1505ba81248ed500b626bd8c0921428e45add791110c3ab1d0495ae418250b973182a65b0145885121050c209085024182ea1900340ea) (c2h3N c2h3Z
 (c2h3U 0x43604613425654616525230431a389105764b9c480d90148105102ac02a808307644180c809602b) c2h3Z))
 (c2h3U 0x2119e1d954d994191d45cd4c008850508d5c09850e2e514c602d48c21185b232806915647b3280470d01520650e8d629012810e8409e2d951d1442415b98acd32220c8904a8b61532314160d304e21668a9142a0dda606882d4a501a1d0cdbac31024202c9b24730156a45e01da334408884a440a3082441060c2169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xac68c2ceac86ce08024a624846b8034f1304c04a1092084828222811808c02600c) c2h3Z)
 (c2h3U 0x6ceace0e6a28cacce00242a868446e820d6b05271d9280ae4c5e90196398644293381ca5d47408a4968a3072158c6035729042c1088c8224824442502060e001a08b) c2h3Z)
 (c2h3U 0x46d0426ec0aceeca2c8ea28840a66460b568c4f12eda300c1692d89e25db4504b5380aa11db871c096a7105423b70e340c216b4e4692d34505842e95c8d25a68908a9349dd23c3b5051152639ba47876a063803429204d00a208dc61040613010a10a) (c2h3N c2h3Z
 (c2h3U 0x191850d5d9d159000d810d44884d4ace1e59429063909449a138d2c304ea10ca580273b649a1e143f0509106100a8488124c02a218813002c06b) c2h3Z))))
 (c2h3U 0x10e8a2ae484cea2ac24f00c80042666a8ca43060e9363451119484e026dd068a10ab10c185ca38d1242562138047b91a24512cae4751608334511a55c8e902e0668a134ab9955c200cd128965732a048b19a2432cea4751608334311a5d48e902e06686134ba9955c200cd0a8967532a048b19a143f2109304c81440a0e0038026188) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x670353675461076575052241321435932840b67a94210d63518100ad00a088463022c00a809205802b) c2h3Z)
 (c2h3U 0x22bb1baabb32b2398a03190a0289118124b9d0b2c3e0a20b7a681495326ed110c8eb120655703e0a26a1ad4851c16a84c4893c29da533fa07030251b7a486820071881205028c10b4a8245844220980160ca) c2h3Z)
 (c2h3U 0x38c31830ac9a2c3b1bb42b9a292211908425883b2d11abfe2084b10675a2357fc2021734caf08687b82014aae4e11d943e10029559cc23b287c1054378210ba9411810255016c72a89428804aa01ace551285080d403a1cb291d3a0872a08b639454a0c40e5410d6728a941842ea1c10e5894e9b0429d448823d92cc28253b9710482a598482d2a3166e408b0c88aa5606cdc90161910b4a8c1db9022c3212a95813b724058642328110300cb0088480a6082161f8249) (c2h3N c2h3Z
 (c2h3U 0x13393bb399a3282b089a30a1812941b900a354accfc02629475a8b139720d1581049030c20a4090888261e1441220a804b) c2h3Z))
 (c2h3U 0xe46904ec08a8102cc86a2caec2a60846487156c3240a7e66010e2e9864814fcca02598c2d034b9ef29093b752681a440c50496702b40d2e7bc9424ed5c9a06910312115bcc3185229d9218738a91b62053f841447013568ea26b0642d15880e9e44e58c111c4855a3a89ac150b452603a791396285821449006e0099a84425006202c189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe4c0a84ac0c2c8c62a88246046b8052131410889108a084250247c3082c008600c) c2h3Z)
 (c2h3U 0x118881d158d9415994c414d0c9085d0ae84da1422aa883d58c48192b456411859a367240b8ae08bc813469088506085204121900e003c06a) c2h3Z)
 (c2h3U 0x6caee086cac4ea428a0ce824a02486752cae043076e74982a595c8060edce9280521dbb4892b852220a43b67912570a424e54c129076ac680aa5ce82d18861a2814b953024c1dab1a01a973a04b621868a03381140b205180b6888451028210609810a) (c2h3N c2h3Z
 (c2h3U 0x9d5d1d859405d4491854d10098cc9e2cc429a50a6f092284350a5cb94b7034934560a81b7a04039c112051210c0a2098e7004a044229005406b) c2h3Z)))
 (c2h3U 0x10abcb3a84342b9b2b03a1b9021198a10db012439ac897d62041076935a282f8c0428ce052756a5c1142c1d924e8a14b5220a541adcb88317b421b84521a69072f464162054c8a6f05e4a8055224dd8aacbc14152c1cb03d8917712193a524678012ec0a9b194210c100649040a284122074149) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe6ce80ac84246ac20c4a8a86625883635108d004c040a3021a015008c06804600c) c2h3Z)
 (c2h3U 0x38aa04311a131b9b3b1bb9900aa22909d338942ca034dc04516b23a047871f8020d630694f2b11a842412dcc4962a20d021208354badc42ba015461829b37087c509281140e549a03022280c208c02601a0ca) c2h3Z)
 (c2h3U 0x15da0e1c101d959d4551d8090c4490c9418aea10de5a3a244895834252bb5731084109a3b25769c6030a86d24e156d4ca09e4d2d628589ab101bb0594a0ac1b001507218965a40b67e0b1963481209014a044583100c408a02c0ea) (c2h3N c2h3Z
 (c2h3U 0x463763541526020764021356432155a7b14289369db2414e4b221168727602500c96a6da0641a44103cc5d1a0b4ac2888a6491b7205940413ca5108a026083802301601060c205c02a0ab) c2h3Z))
 (c2h3U 0x674027856347682403775516015314223875296a403b2cd0070328e41674a9e1412d450c81a6a1220c10b1c2d104dba8f1061a4b59306274d20c2a14c4e26936a7411525ac49c14e14e018a8531b8a14da9b01580a4261937b53400f5592a0c80902844830424212094129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8eca646c2e4820a0ec4a86a8642eca69562413482881d90d6e88426905084329a558904d2062086435ba2109a40c21b826085044902442301501280c80a406201e08c) c2h3Z)
 (c2h3U 0x30aba233a3231291a0a9829909d0932da38449384837598420a16925083c05221108a809208487524881840e002e04b) c2h3Z)
 (c2h3U 0xe42a08a46ca8ec2cf006ac86064a8420654a292f16ca7402148c6411ed9e5e04181528a4bc5b29b00582319047b6797410cea21449670ee9440ead644a011dcda80bb28851259c3ba310a3b5912804773660312104500adc831028410609206203c10a) (c2h3N c2h3Z
 (c2h3U 0x46557366301604565701224532413703ab8149259212039694908146084422a024418208c02601a02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRLRR : E19B.Tree :=
  c2h3N c2h3TRLRRL (c2h3U 0x386707654861275274535803086142043215a9420167b80f3808820ed452b661e300696508059ee03cd020a03b514ad9878a01a95420167b80f3208208ed452b661e2405eea0e4099443ba6102a1db0c4938764c00542869ba370ea9080ca7291624e1d1208ee9e5504a0039a215bd41c813288772c25043b6189270ec580a0850d3746e1d4a11814e522c49c3a14159d3caa0940073242ba7839026510ee384a8076c3124e1d8701500a1a6e8dc3a8c23281ca45893874182ba3795412800e6285121091044e701420c80a201e2a8) c2h3TRLRRR

set_option maxRecDepth 100000 in
private def c2h3TRLR : E19B.Tree :=
  c2h3N c2h3TRLRL (c2h3U 0x30c3abb1313c18428833a20b1229a92081c81251c28bb03f8149024a38571607f0252049470aec20fe046c0a920d45d81fa125815241ab8b03f422b02a483576107e84256821530eca0f870049421cdaea41e8c8212c01bb5d483d16034a2056b98707818869440ad712e0f0308d28815ae1e41e060a90a4c5183b03b094521498a3706076124a4293146ec00ec246c8652a0c1d81d832590ca541b8303b062b2194a837600760c3a01481150d008b061e460247) c2h3TRLRR

set_option maxRecDepth 100000 in
private def c2h3TRL : E19B.Tree :=
  c2h3N c2h3TRLL (c2h3U 0x3a9a331cba9104232ac31ba493c33cc0890a1813d9a2b0c5480dc0427b34561a8901b8044f668ac3530037005c8ed15862a406d02391da2b0d4480da02723b4561a9801b4022500ec92b740592904a01d926d680b25109403b24dd28164a137b205618a901c9086f640ac3512039208dec81586a6007240ca59d09043b0074284359b27a61003484886b364f42c00690890d66c9e84180d21090843b24add01632421087649b5a02c6444210ec9374a058c85ccac15862a407182399582b0d4480e302732b0561a9801c602927742410ec01c8a0d256c9e98400d1121a4ad93d0b001a2223495b27a10603444284ae10c375203c4c1c98ed261440080923931da4c0a80101227263b49810502024248ea10c375203c2c09cdad26144008052139b5a4c0a80100a22736b4981050201433110c0c20a805800be446) c2h3TRLR

set_option maxRecDepth 100000 in
private def c2h3TRRLLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x42061425637056367635102412354b764850319295c4c180541104ab706045081840a209802c01602b) c2h3Z)
 (c2h3U 0x2ea80d070c688e28ceca44648caa207055686cea32e7b08109a816e244de0d1031d42bc8a593a4a085167439a0286db1215025668b2cecda0c2c54250da89dd908a50a921c34dbbc6094a92b0856734792069205088d008848228184a040e3d203410a) c2h3Z)
 (c2h3U 0x746546320567527750483641011523324b5a2893470147d40508756ea4c12a5e08a5cc496c1a29392604bb250458a9a78214783165ba4924bc40c0d24b1468f696c80ce6892145c18b50a1422b01c93d8a410433a87b15429053604731b0a0e408228144901240c8070129) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xce2eaaecece0c6206a68a4244895c5203028c20a048908486182a011208a07000c) c2h3Z)
 (c2h3U 0xc11d5d810d9d8558d854880910d46dd0d658482a4ac2121d45a903cb48940a047a6b98135908807829211102a8074c4302221900e008a05206b) c2h3Z))
 (c2h3U 0x10c84aece20ac6ca4e8ca0a6e80662428509744ace72265b101e96d2180e48c42a0041ba10d2cd98c5207ab5486039231098010e68434b3663128226c1585d28cb299022904b3d40996f301890b56174a32ca5408a052cf50265bca06de618c82854c81049822cc0d3591931503054981a6b23261a142131d042c0482a4880d0086064189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4c68aacc4062c8682a24c840a7421209141014c8492081851040a2f218804c00c) c2h3Z)
 (c2h3U 0x3b1a8322a0c2b01bba2bb101892128983a41d5ab0cbda4c015b934a8270874380166a48d3502bb86112285cd8a42e268a135bc9a9204543f1419513264a8b773a20b8034d8e0082c5044222301601120460ca) c2h3Z)
 (c2h3U 0x995cc41480d8951950118c4550c8dd504a24299aee801db954a820c359a04a56780432196c44491d2c109048a080a72048428824403c06a) (c2h3N c2h3Z
 (c2h3U 0x18211dd94cdd1855cd894450950c805d65208eac278d021db2054094acac904483617920ba9c8a09841181024d108846204443402141060fa06b) c2h3Z)))
 (c2h3U 0x59737805162442563756058706301214432b54130a689210f82068d4b00f2563b1845082a44ed9d475b084353a104da98ea601364a580792b1d8a2280552276cea3ad442299d0826d4c75280cb213809dad0e92481a2396b04581d0424b024e72d74039c84550e9c049ae06c9054a313809dad0e914812a396b04581d0224a304e72d74039c4454d29c049ae06c8852cc09823d930e603252148309ab71b006374908698085080c1300a801a228) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x473471765345742600014533625210a92157643896b031f8104c84282881446040a25020612209202b) c2h3Z)
 (c2h3U 0x14da190ddc0e059598c150508950840c5a550ee029df3d805ac0c931d383f2a1068401b7a9527f8e00af69224d50703582292406dca0d589150204a8db95344112888a6b741029580a0a984910309092088248440a38027610c0ea) c2h3Z)
 (c2h3U 0xc92e6a0eacae30a0ec86c30a402488664cb631286540b2b0111a6ae14c481654481922c38cb052a7884b816743a52959c88829156ca412eb3c640caa605ed915160c101c5d232893a3a0c451463b8290a43210e214ace8570679821589d00e45628f70418cd9c022b9322002671643a9b8023d800f4052d2c229408146085100a4038189) (c2h3N c2h3Z
 (c2h3U 0x3765746576104356782410315342225b40a1679398f088360f4526ad12fa050ec1ea0655925f2123955984234acab0c4865910372a49a20c9a01111046cb490260830425022216001a0ab) c2h3Z))
 (c2h3U 0x32cc2b0398a3819328b8b13c1021a09a941518d82a339cf3409a8076134b54164d13500ec2876a82c99260d1da842c8ae9312950bd821c49e724852a17b034893ce489730c94064e27a09099d4a128ee44b991433a942559c89732241a82b40659328c4456ca114462e8650862d9422884dd0ca10a2904d9c530b9f32095209b386a173e640a25726a10f4875c80d9e4c6e294910483433c98dc2d122090643480965217a4100c5c0131d0a1042a40982824222160249) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2280bb0b082ba2b3190918211aa5a298c4953b5210a8619085b7a23a44131c01241103098a1098086e5044a041230828204c) c2h3Z)
 (c2h3U 0x932a3b13ab382b38c42a0099219229832b9da44d1457948453b60829a788f2800e2ca49152706642018cad451ea62dc443950d81b242c4b8480a562847b317aea90c940e723056f395016600d89ec69d62845c49bb152083c044860294b731a88b4151c4c9225804123042422280e008603414a) c2h3Z)
 (c2h3U 0x6578067454673168485634125302321678293a40b56d29804c2e94716b2ba854094692dce1a5890a4522d93c0318b8e1144031b5829a76ac190cae15085726be83069015a5ec84dcf0295289a4dbb013a204a083945216ba7420874052031210c1018c72a0470048814c12a) (c2h3N c2h3Z
 (c2h3U 0xe62acca0e2e06c2aaca842084866477314a80c4f3556018aae4c1d506832900a49902bd45c8519049206137b8a9fa2c1403209181054cac81261054020611806208b) c2h3Z))))
 (c2h3U 0x193b032313ac2bb19c20b3a843a28a00911b3992d2458c89aa1097ba4851236125404c6e4b49163226a4426de921448d8494813193ad2458c89a8909ba74851236125104428615316ec27c98200c8699526c44128382a31c8d9408724416ba745893010040c482615316ec27c5820c08699526c440a83a8231c8d940871441b6a745893010020c486215316ec27c3820c80699526c440683aa031c8d940870c41ba6745893010010d809091042f1286408605802a248) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x256703610643772546305164241232961a85473b93e4454112e8c08a0489082260258015212408602b) c2h3Z)
 (c2h3U 0x11d8c91d941d0d51958554484d8c9020e6dd140985f5c880ac8433a515bea818258706b14936c9015661348b04ecfa5881c5aa12d480df430082093cc2d1dbe72282ba709614835d0415881409140b048186805202121900ee0ea) c2h3Z)
 (c2h3U 0x6aed0ca2ec0ec090c8644aae048264268344128f0cb6972441aac9144e02518c08c8341b922d5a943204013a579b6246c609046d7280ae25d8c084a2411d68ed39110a14d3ad980c149203b05297314a654e26144122c9706aac84a280ae4dd20555308a304ba2918dc2b010c2346a97b10545e0638cd410d00a024a038013410a092189) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2eac06ea6cea08c62a84446838d9205102c02b206105804602821140a403200e00d) c2h3Z)
 (c2h3U 0x6437107525062636541042335614279a65b1802395d8214e41168c72321f00a0d0655a9eca5b2183418dca3d284b54228b04216a57394a3114111cad00a028906404284062a403201c0ab) c2h3Z))
 (c2h3U 0x572608727615850615164754413302432a719b46803239d1084cb5062f680752018996a0c5ec10ea402b4580b94d219d33201036b9245a83a4604206d7248b14748c06a61854d1c2cd40a154c30a9a3d81a81419b8623154a731808d370c462a8f4630116288542d0dd8e881a59922b38d449d0016b3245671a983a002ba014310c0c089568a05803202181a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xac86ca8c0e60a2c048426ca2487999221006c046484122141441220c207002c00c) c2h3Z)
 (c2h3U 0x1323ab8231ab80b3b321909a9180a12aca1040b55bc4580339420186ba788a80b216f02b4c46ca461102de146898d948c148c3a5b2851c40105218746b5a03880207981241018a2081457240c2900c80a40ca) c2h3Z)
 (c2h3U 0xcee2a090a4ec6684c0ce8086a4a6422130c82e6a54db8e00261185cd4a9b71a0184ba10b45ab18284309472168b5630488d1404e29672e082c082d9244e295c2042b451038a59cb8207020b469138a570808b995441209022a2084842441224603810a) (c2h3N c2h3Z
 (c2h3U 0x8eac6e28ee86ca80ca044c2a82646164ed2a30693da10a10dc815a86e37c095c818a512bb4ce41854a2b0193868da039d4921080662049238024220c1220e005408b) c2h3Z)))
 (c2h3U 0xa6ecc4a0d0e8426ce8aeb0ca21028468046b04f63268d44d640561cac64d1a89ac40a285459498b13451045a08b2931626892114640922cb64cd0c25a1d0e82c946710ca0992b84dd30a921808657431a9214842254ec06309722b8824d824aa06d1c990a412b59d0c04a12b119871659402ab2122308c0506f5236384446281255cec48850849b481540da39320c825b63a180942561330ec2b28055642426118820dea46c70848c5204ab9d8910a08972431806ab91ac071c8102501881480a74c0c20a8288) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x7256566326031470345416251325b01287a396a3408bd852030610188126284503102c01420b002602c) c2h3Z)
 (c2h3U 0x2a39a98b2032bb22b043a9308190a11b09da12d3844218220839b561a277fb0434ae650212970a181006496e1e99211a3013a41b5ac883251288356a1402798480c3811421288b265404844120b006801c0ca) c2h3Z)
 (c2h3U 0x276500573681674755743342041136216493b20a78624c208a5702e06d2c4580a09c1a8ec56588208a9b95d4b00c30f4031b92374a86061c70102d72a086e4c34c40169ce6c99218618118a4b4015ad306184897a3624b506162298094112031e4a8091044a25009201c12a) (c2h3N c2h3Z
 (c2h3U 0x24563106623467501453561342a83526b41709c5881712c08a209048502882441e008604a03c02b) c2h3Z))
 (c2h3U 0x465752676703521786543506132430214487051b3a964af108d528e64a17095609164a8de2c50127a4414d09b2a3d82611845896b4a12304c0302c02a4f5172697c4454a8c5d90260b18834531200dc9ba5e08996b17328a054b0093807411280e008885e440a250038129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc8ac2a864cc664242a80c86b8111250c8c08a049408a067219010a08601c00c) c2h3Z)
 (c2h3U 0x18815e15d459d0191c904c08d490c6d5a5c82860e3ed102b039425489c7fa08578210a496b902503205121082ea885031024218414806401e06b) c2h3Z)
 (c2h3U 0x90ec2eac6ecae408c22ae0442ac8686e04d03686b2f12c00c99162ea41de1c843523c990c58348901360945b28a1756a10d706528a20ef08d0186c94224d1de09881d928b448253b81489831654ab025d22238e9104c0251844434020c18205203410a) (c2h3N c2h3Z
 (c2h3U 0x635707156743665657420312435211803a47b29691441388150124f0309228506204c03800a409802b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRLLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc4c6a42e60cc88ea0c0a62488a42794d403210a026084143202841820f002600b) c2h3Z)
 (c2h3U 0x82a048c04662ca842e64c2a08ac620512e96a74f4a09040a251ed4e9e940a30414ba2d9d3d242860829475b3a7a4831803511204e089044e630229018801c08a) c2h3Z)
 (c2h3U 0x374407457665753622405053411236372096514a855e5202ed047568b29bc861590ea1c66c91a048cd881a3d12b1f0013b036a15842941a00fb154090830608a86024c41480520a9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x341ba831b28bba282118a298931139c48dad0351d4a0974b2a56083a4607151d0c0c20a108888066804423222440a409204c) c2h3Z)
 (c2h3U 0x65764476730615035610323125424b10a4938725920c206c16a9450f3269050ac4e61a91d6519283900cab521dca41828a16b05972393a1a1a815590229028444062602120c208c0340ab) c2h3Z))
 (c2h3U 0x375416763542856276450076015423321750b6438a91381220b0c26f3681468e0c2a1892e5c144dfc10bb4aa14059d1648140b56431298a3250184a16c871522701440a184de6d028d1a181c3125cb8289bf42116954280b3a2c8828f6ac86253146490310ae1e440e98de0c830855a9449a1a20b00893a52674b2b6129d8465040a28220c1120c80b00261a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x82c4ecaacca8ac4682660825c01281115048b0088c8306045e241825022800c) c2h3Z)
 (c2h3U 0x67501456287662506733401235413427546a30b8295d7c01524ae2c0717021804c9901d6ea61f29501850cdaa13b3db2886b1a304829583a444eb5204702c9148884c0a46192ade079053b200d129cdc0b2099b834a61720854095327058a4098083080c6804280e008a12a) c2h3Z)
 (c2h3U 0x4103300bb3b1a9231aa2ba8089a121912d8ca3503c374488742536b08a16d081284cb34e3660c18909d0d48066e2985901ab050ca3d91b750a20952a8b73416ec1140d366b4f028d14189e4d82ac6151b70253dacc2081b13470232568931a4b06d8017c013a3058a0488886064050843002c14a) (c2h3N c2h3Z
 (c2h3U 0x67071455265743072602434563211a26738b941099850574a30c9240f2e490a1cd1582e486361054c38a3182dd4f70a29530a248b169ec0c5999421042c02a0486044832028225002e0ab) c2h3Z)))
 (c2h3U 0x85645763147264785503460785702342131236b47a80511f9220f34368604b038a4102c5c9690e587fc0c22984db10c50fd5105421b873a9020aa08f2374640a8c49d1100e615d286d88120c5a834951c238f840956b9830417a20280a36e806d4a5239c41add5a4e892043d042d239943085c91e046ab5137940281d4053d450826024a04183900680261a8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8676245362750013640141235243543a782196058f9141cb120c90884250231018406805402601a02b) c2h3Z)
 (c2h3U 0x3b211b0a943429bab38320aa1902190aa4b3d599403f140a5b18940327a7c48126e150ca9362c28525e0056ca8e52160a458d204bc19342814170325b168a982a214e356ac469210ac4249e1aac244d20f844a1d5ac3c90837d0583602975b81a85408b881403241105018f284844501c006614a) c2h3Z)
 (c2h3U 0xe6e84c064ac8c2aae0eac2a8406624942e4107692abb8d02d4e5e108185799885093841da4aaee2c0b59378420615e6520f72486c1142be4505ac2050de9656f0983d94a1b0450af90c16b801437a595bc1618c141102500ab1c8224484060b005210a) (c2h3N c2h3Z
 (c2h3U 0x19d450d59955d90c180084c950850d498de0052ae62d009d884c32953cd430156943b7810a9bc0d13a9014c3094088280c50444824406201a06b) c2h3Z))
 (c2h3U 0x128756732164465312000021345543ba98714653043f043752f0c2a08687e052ea61d94500d0fc05154c38a329821f4212a97861504343e8285530eca280687d02a8a61c5194c10f910d14bc30a821a1f214a298765140343e415f8024c23215012410a0e0098086129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2576166756470244310235125436b25093a841a4502384148101cf3088880640a2821440d00a406802c) c2h3Z)
 (c2h3U 0x10e8c62ea8ca6caf00c02868442a656ec0246b3511a92206d48da29c26322060dab4d1b920468409b82a73916058d2131ea105100c5084424143401860c806402a08b) c2h3Z)
 (c2h3U 0x6105741731673764576852430315242549307b12a86d7841416ad08724ecd6480284e09e6d19c748459b44d03a90bae4a05ab381267907528497280ceb1424eb08912adcda48205d68d02012cb9d0db3aa1248a7b19264537481c150108300cea481212a11409807004612a) (c2h3N c2h3Z
 (c2h3U 0x154026517421526326064433513425a8691b0a11025409283050d32a088846402141c009804e02b) c2h3Z))))
 (c2h3U 0x2cb3c0b3c231839aa031ab0c38a0110a921b143dd1c8828c090239a4761820b16d110ec2a654921626a2090a1eea4c54060280acd23b409580b64908615324a9b0134902472c30b409630c509ce5862942d0618a091cb40ad0258c3122739681a50b418624216e4702ac922f4342adc8e145a505e8645318925bcc289d0c20631247b95813a18216e5062ac922f42c2adca0d45a505e8545318a15bcc289d0a20631427b95813a143cc902281463040630802c01a248) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x576267043260676135302134155429b034256a788e88892091f0c10a4082262048644830410a02c02b) c2h3Z)
 (c2h3U 0x1cd8d5d51d8d94541d1a0c51489004cac5ce6140991fca051a5c3812d34bf818262a38b540917d0214d214628f70502806a24c542d929e0280c9298520cdbb36b0160b74982a6355a402ba094211030849208825d84062a02420ea) c2h3Z)
 (c2h3U 0x5e195cd185901e0d600559540c91084ca0ca4569add16328443211d482b8a2d5028142b65a9305787048476f02d34a974e00661016ca9cd62984558cb9c0232a8c30202a47b35891588541650f462d2a89f4a0820de5069ac90e0e1202db8d34c19d41c0642b57380a14b8302d28274eb1607a450acea5d0541a161884a8cc1a3db011f40c22b38a097465584143ca32091110449082600d803400e1e9) (c2h3N c2h3Z
 (c2h3U 0x82acec6c08eae6c0226024a4a68846a4102d297531b80060a56811ade62d202a318395c4d4c06013760b92a18598458124113aaa09408146104484243040d008608b) c2h3Z))
 (c2h3U 0x33c0c031b21a1413b2ba0ab002990a1a9448a993da301ce81146b7a3019253c22a0f2c024b50966e05211adce806494f08983cb010ad4259b812896b8432105a3a6228526cb034e0878c14682d84a61d50d3024dd24b92830c1f80432936851a7043c6063416c4330ea86980a6e9249d41860fc0119504b2a41db9dc01584a7105b2693f600fcc9301014a029246045024301181c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x84c2c08606a4cac62ca40a84287901609051024c208ce5402602141a011203800c) c2h3Z)
 (c2h3U 0x4acaeec8c84a6206eaae026c88024640c654368f311384459d260ac4d41f2882a42b118bdc83fa0b045276018a9385c122a8c4f611226ffc1c15225c2c8d85fb8322514ad81c38ae002c5429860ab1768e01b431109083044c08b9484264040602c10a) c2h3Z)
 (c2h3U 0xe8ac4c0c4a4cf0c8ea20a206a8286643012e48c6b4bc688166c8429da11c349023194db8d02b99442823469a015b6e44c0a56612ce294d388a0c2a549ed861ca8d03092dd48243b8812874a26315b985d81498091b2d00a2084260642828806401c10a) (c2h3N c2h3Z
 (c2h3U 0x2ecf10e80ca8a2b0ce48a662804473408364ec71336442d9e010e964a7d8a15b2881cc3954ca1184b5061298379fc225881409111006e0090c8505e241424809808b) c2h3Z)))
 (c2h3U 0xa246a82a684ac284c6e8642ca1821491308d04a826201a007e008) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x367404731055661504632125324a1956b27480a38185881339006d0086080c64449040a2821420c802c) c2h3Z)
 (c2h3U 0xc504acacc268e08aeeca6a820428640562728d50f01e301005ecc9661a112c05a011bb2c8c4375200ba3147582980ca094e2c6970a130cc7005ea580ee091ef0c8420dcd391ab3f71303972510ab64620219c012050430288b660255040c10a0c810a) c2h3Z)
 (c2h3U 0x3922a813241b233b818ab8b189812292c35210859cb3cc10815b493706267380486c5560b22ecdd440821ae8c655d94a81438312ca509b264507a1035b682468612920b141090d008484763102c018208c0ca) (c2h3N c2h3Z
 (c2h3U 0x571206807546647653041364512327b3a62940159d25116ca85142e733208605a40c9529ee4410901c20dd33a94c42093895a0426719d82c19a3601058c40a1080c4883042280940460ab) c2h3Z))
 (c2h3U 0x4ed06af2c0ccea82b04ce8082048a264707356a8c4206ee5005e194a50e80d8c242281c0b3d4da824c0a24065b39815228a162e050a872c9e510406095d2a6cd3c0a838458c992b522e0e09ba762045835200e0eb016c832649501855ae9ca04c254782c1ad1404d8b224404970516894b2a51c039849526c10a0464031020a08c054189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xeae6a2a0cc4ceea208a84c48627a014a701898084282881464030429017004c00c) c2h3Z)
 (c2h3U 0x14981900d19894c581c50c154c85098ee140529ca41410b2d124883c5c8a12462b397a048591c065829405210dd080662040a3022840a201c06b) c2h3Z)
 (c2h3U 0x1c959854911d99c19480ccc4951040c6e99e5161e6a302338d029dc4b0142865a2130784b6b21c1b290908066405124a428221406204c06a) (c2h3N c2h3Z
 (c2h3U 0x391a023122b2b3a00b0b29a9098121cadd08412351164012a965b743093a04d82940308490484260454043039a0e002604b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRLL : E19B.Tree :=
  c2h3N c2h3TRRLLL (c2h3U 0xa2e10c60a8c912c0ca4f0ca482ae6848260648cb006f75240f6a80a1c26ad9504155401bc2a085d4b031a20b9045a382170bf1517208b46502e17e292e41168c861c2fc51405b4a3a99505a89880b6947352a0b5129016d28e64b416a248e255aac08502a4441c4ab55900a05488438956ab21040a9104210d6e8a65212e0a0421add0d4a425c1208435ba192c84b82268042173a950cd030d00842f472a19a051a01085ea4d4334091dd312a4c380654283ba625489700ca848774c4a90f2019508add0c14aa618131502c3da4990830641900b78569a3240c619016f0ad2744818c3102de15a4ca90318610510ac4a3b18410a80a2158974630821481442b12ec8610428aa442d1961c83104c54885a342b9062094a910b4687520c4125a01082ca090261e2c0062407) c2h3TRRLLR

set_option maxRecDepth 100000 in
private def c2h3TRRLRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3b2a33ab181bb22b0080918a292194250c83db2946481470b68a43591a20a03d150c28a084860846032025009803200e04b) c2h3Z)
 (c2h3U 0x34ac3a28309a931b3b88902110a1b1aa13d8350c1abcb28873a05891642760509290cb4e0256f20a05ce942618509d812421385d3409abcb244948567a102b790482308164b4ed2b5c8921d2440ec969a19108c258293d34ad721887419302b5a68642321f1210c0c04b808508282601440a414a) c2h3Z)
 (c2h3U 0x3b19033a3ac40a8331ba93b281920a190c09a13db4ad1ad488372a65b841031090952d0768ae249f4861ced52498629540d01955acb3a40aab1900389b14762a54a30284cb36703408e42a1ee611481a855004c1bacc10b5a025e0940547a26b91852a0a9867501209090e8044821418401a149) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe24c2ce44cc264a882a6a80788140b301024d00a0c8226404142121f810600c) c2h3Z)
 (c2h3U 0x302473627765245651041233455432789160a9270318093010c4d52a804282262181a010c08a02b) c2h3Z))
 (c2h3U 0x195d962194841614ddc918d050c80c90558902ae25ccd5c062b12055c3c99ab80a51a809264372a8c807345162aec0689805d25440daea0cb180a11d48c03b29aa285b5261a437082ca50884752300cea6a8a0ed498690c1e0b2941229d40b859318b244453a81702b63164849250f4c616a6a481524a1e98ec14d490183b09d24ad91a808507613a49b52350107901421281042a6c4503101c00b21e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa0c4286c0a6c48a2684c8e604a3809281141024d00a208448124ea30225019400c) c2h3Z)
 (c2h3U 0x4b432280b3a29abab321b812911a089ada30d0194bc1ba108b4071a9365854e00a4730f6c34911d8828a41acd451dc7180ca95881bb254142a04a028913b6587c5201572506eca9014a21ee00968c659ee9120c1021b2d3dbf52142ba1036487573241390f2410908304843802242180e205414a) c2h3Z)
 (c2h3U 0x1805d8d01515cd9dd1559d508c48804d099ec4e166989411380b129d5a436e601962a8b714306dab0156e72a840d0d9140882a1ed8c651b6201ba185b2c54936b0a846a280573916900558812091030308608186405ac29204a0ea) (c2h3N c2h3Z
 (c2h3U 0x21b383932b1ba28328880992a21b10b3cac15021c72c0429360ba78149d8e0096b4304d2e73cd80a46d6898e1d261a03021ab15bc8d4c040586049327ba19da01b4112669c08305024a04483102881280940cb) c2h3Z)))
 (c2h3U 0x805714668743626753478053264230514121052948376b133600e064d136a8221288118842a2ce5c87ca223108545c9b90f9429ba480365271f92093749006c4ae3f240aa42d9c8d604844225485b391c2890884271584362a9b1b7082ac5297502e045a09158a52ea1c408b41139b2480d4158ed1447364901a28b1da2852e708b4c4204682925ce116984808d05104548b9aa3110402c08a91735642208055901030c2ea105903202420e0228) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x12392b013b13a230b2a1a8309a89948235ba89c151138072935406ab89102138094112411a6c04a2094089044a28811804b) c2h3Z)
 (c2h3U 0xcb08ce6ac02ac886ecea8482662a44010296eca744e25822c5580de6a11f99c00aa5c93043d41932091326875a4b8444488f06a5342c0d54831da80a5606d205902ba9b240515cc140343961ab5420883802b84148123100ca029088a04242881d610a) c2h3Z)
 (c2h3U 0xeac10ac8e60c6ee8acc282460a28464c6e1729144ab4a0442168d85e49170c02a4054abb158ad9310857a403691b5d06090b2c85406e2b9ca21e2d9054e4a9731423dd41930a4aae520a68429a73b505c840db014410848f880648224421214212410a) (c2h3N c2h3Z
 (c2h3U 0x8059d51d59500c8d94d9500c88504540eda5e09252c282c11dd233c84db03469230b547a19b003941120314100cd26a804c030825419008a06b) c2h3Z))
 (c2h3U 0x2b313ab123018b413ba9a9a10a8209a8c318153ca20f1c8865a3792b413e23804d0b46e216882c620990144ea62caf8a40134a5409ada100c9754932b0a863b0185014c6f2a8567c8305eac160ca590dc8543a302dd4941a0d089295834ab7062fe093881601129014d00a4e8304e0418149) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x5763456405371764123021235465208319b4a6a4404b21110d0c1022c968286403022882241a015002c) c2h3Z)
 (c2h3U 0x26517106645528468767504354231324083ba795627f3804d34eb036409176048c5d14aa62d9eeb0210821b4dbd43d6407a2b6379051479280a722a810e4d6ef900ce69d902c961ee083188544bdaa345f0928209165ba7375400f713048a209408904841880e205403812a) c2h3Z)
 (c2h3U 0x268740356642757406314513401253262871a54b395a850370a92c04e34e808c2e1525881c69d0114309bcd2945834621161379a258b068c4133491606e2a4e005426922c1cc549c00a4420db8532c9378051841b706a5926f009380360918104493c8c048434020604a12a) (c2h3N c2h3Z
 (c2h3U 0x167613846675847053340542122538a09b7236159a6848d370206a9451e905248159c6e90e73822d8532410c9bd0102cb904a618357a06039a01409166d008848126144c03082a01900ab) c2h3Z))))
 (c2h3U 0x14a18c2144c1d98dd21e0595c4950494090c9812ea604dc50c40d301c10bdca0b784815ab376824915d0834c06502f7282de0a056adcda092457410d30190c3dca0b781815ab763824915d02340c9264f162261120c6ac9961e405922245848a1d2b9089441a06439278b11308506356c4b0f202c90922c2504e95c844a10d032194bc5889841831ab652879016482916128634ae42250452254ddac4805b120a44ab9b58900b62214895763b12016c423805608d004143e421211800e268) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x183ac30bb22b2bb322a110aa188191a58514ab3c511c04931742ba5608ed441221180e009448a05084844302da12202c04b) c2h3Z)
 (c2h3U 0x159d118d9559d04c1c1da00d0c844894995e268c411da412c1b9205a8b537b224b3a859217647d814b36c862e1144f902912cd9e166881ef050da094533c82bf409873ab26405917ce10bf050a08888508224922602180c402c0ea) c2h3Z)
 (c2h3U 0x845024765577752460364321014523173809ba2455758056e855262c0aae50c2c54a921825d5c2140b583954ac22b707004621a973b556c0d1281043038d8a6443202121140260a9) (c2h3N c2h3Z
 (c2h3U 0x10c15dccd8195d10d848594144890dca058e696c25dd08059249abb40c8f818804316a59b797430990124108489086e6045824182a021211406b) c2h3Z))
 (c2h3U 0x499c0d98d9d4580904914c0951054ead0de254858f5f000832d91cbd21ea6041065b239a743d4c0574860c4af226cc432e90c18965c4d9885559a0132bc89b308cab3402659713661153010eca229808506805424300920e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6ce80e64c08ea2e42a8a084626d82164111100cc088d643030421818812206800c) c2h3Z)
 (c2h3U 0x62376556170416734501213544220638230b9a167588ca02e433610b487059014c82e86151d99f1412ba5041b4d93342811a4782930b689601d911409085042c808446103e80920260aa) c2h3Z)
 (c2h3U 0x6e0708c60c68aacc4224a8a482076075092ec2ac262042ae615c850dc8c20a3c01c9328db5b2444a90315827b5f8429821411209044c049488126423b400e08a) (c2h3N c2h3Z
 (c2h3U 0xec2e80ca2c26e8ea6c608aa8464430156a8f26c5235411501ae4a069e7c9505b09a154482ce91908ab630572199fe16184143b205180c049108a068024210c0d408b) c2h3Z)))
 (c2h3U 0x6785562341458318721570476060453212342960a3785126482204a37492f063510261ecd16580688888adcd20813b1c1411145960b8427a1284222e156c8b02464b043422854ace51c8e0862d18a10345b94410a842165a793b20c212f6700ca28544a04166dc594ca01066846bc24dd029890b908ca4b5762089315a112031746e48b22f421565a80ae0dc49b82a4b0955c01a391904c62158b4a90326c094b1294e076c22ec0d5ea2cc0851a49f01a5a5280bcb4113403123875914b0a24204bbc140903100680c5244824502a8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc28e4c0a6e8ceca0462a848ac631b5042c20a0694081861050240c30808a06800c) c2h3Z)
 (c2h3U 0x46255730240731654646006343121256781490325a81ce003360c8f4a510e5481429924ac60e061c0481bb252c10c35248a157b0692348763419a54032090508124682822141180460aa) c2h3Z)
 (c2h3U 0x1159d8dc1898c15d8541d00c5149084e8861d164c198cd00cb29d810bd43009016412593870a64454169210ec634ac54a0602c8d5c659193920ac5359948ba324141a21538b964762003998d060e108224243202440d004a0160ea) (c2h3N c2h3Z
 (c2h3U 0x1804d50d99d8dcc15d1148c09490464ee9e11404a50c124535a1b9482ce602cb895630217a9d002b411221105082e8c8125024603401b004606b) c2h3Z))
 (c2h3U 0x9950c4c1d9409d961cd9195c150850c84d9c52caa165213105590b3caa1c272610431870ba5924eaa02a4334c696109b108566c6180a90d33a04cdd2298813c2442600457268b31a4e84a0946c3204eb058840d606898d1e6d2f830a1c828dc53b26502530b74968a5246a01b98d411241022608502320290074169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x675686571065764302441213352136b70924a8a3800f8054b9203140a8092284860444230826011402c) c2h3Z)
 (c2h3U 0x4730665773652406161250313542430b67a285948ee5203664f2d490b2108c0a529e0ec542328c8253b05acc09c6f13015b863907428fa1299412030a0e988224061841120c204c0340ab) c2h3Z)
 (c2h3U 0x28aec44ce0a2c248cc06a88a6642eb092c20476d69901d611a4482cdad3104c0598b5293afe2c0980b1365a725fc541b1942108304441240c2c01060b406a08a) (c2h3N c2h3Z
 (c2h3U 0x16455664077560657502433142213a07b4658129908069b8942085082464040e22221414213009202b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRLRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8cc11959d50d85881d9410550848d662ce99081e8a9505480a5ab9944c30833a570281b9498e00f9014092d5022c248428184123081a006806b) c2h3Z)
 (c2h3U 0x217616250766582510034543214361245380a7b7a88062c846b0156ef5080c86e99c0e115ec0c843a1ab15854bd518410a923584677ac027c392051030c0a4058029215408c04a0aa) c2h3Z)
 (c2h3U 0x864071278565603644762553530432121764902ab15832b141620f0a9344c72e22196ade248c4150c111354b82d9a09ff81c96380ab257455d034136e6c83054aa205129e04095a4d54c09500bcdb242923c811097a186425b5390188030774a4eca6e02a6dc69940d094b0314b5d1a438a827901c5219a74b3604ec035881600d0ea108604903a02480521a9) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xa2ace60e88aa802ac464c2487a0146d1129088c083080658032028420a0a209800d) c2h3Z)
 (c2h3U 0x1d154d5c9819d890c41848c1108d4419d0cad68625740a01218bb5d2cc9713052ab483091695e02b8056011030c0db084230428821208605c06b) c2h3Z))
 (c2h3U 0x70164568768837534487653023541021275ab628109334114016750c4a8e263e20a01d0ea58854cf414403a1d4930a99e8248b25473690a313015164a8e72c1462601ac69c9a10e54e525002cda1d13b09cc428059b43a7261398848682d6e053146840e0d05adc24a28d081a3229c4d95389bf00b645389ba27137e00fa01421082c028a47984442421221a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xac86802ca0cea6a40c6246a84834112acc04a1090882258046040a34013005600c) c2h3Z)
 (c2h3U 0xce8020ca86e4e8ee6ca4c46a28602a430b26d7404f0ee1106254daac81e1dc2118c05295a33c125083108a5b2647824921c0122111084c6045084f238020a10608a) c2h3Z)
 (c2h3U 0x11b82b13b439823ab0b328aa219018925b844ab0d1b7a901102467ab3956fb012560f12ca274de920a01099ee8d65bea0952105c2b09baec3019402b8651735d8505036f2c4a074c88848522a5d580ed8f90892544bb2859b1f20a417b96520a3644413c410a100c89080a48837828418204614a) (c2h3N c2h3Z
 (c2h3U 0x1980d858c95d15900950550c84c852c1a1d6a64a1a01a0db042bd4c94320387954610ab9c66039c340d220c20a145103081240b006801a06b) c2h3Z)))
 (c2h3U 0x11c20d1d459d494d991c2189004d50c842258e8add5087124044b1d13daa10e2449835624ba170ee261207642f0ca83b046240ec85da1507608a4152c9b20bd8dd05882a5936147b1ba0a8d2e257086b42941452602d59cc488800d24c05ab1b891100163971a6854b018e02785b421204c04a809207021c4168) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xeca6cb12e246cae0220ac8846268506520c8356b43017066816d0dda27d02c05acc1d38924fb05465b9837a1249f60994eb220c90474600f2c41e150da4a8981c0acb0413d9a515034a9560872b34a2a0598c7411209120c08a2091078042221210c10b) c2h3Z)
 (c2h3U 0xace026eae4c8a6e0ac48c86402648a202cb3094e46cbb040185662909cd97604182db48923c421811350b69217488430122d4b2096e4705c148699642d09ce0b8261ac0490b3dd42001338509261b7a84001b4052090c0f8284c45042826021413010a) c2h3Z)
 (c2h3U 0x4ea80ac0e2cc686ea84f02c668440a2551726e2a8cc022209a6e8e0551d7bc40baa4500dc9b2fb8281249b037a685e7042af2c3469016c1d2209d0215aae458320c338254d9928adf181468710ab2395a0243805409220c02a808486105e420c09a10a) (c2h3N c2h3Z
 (c2h3U 0x62462175640266551430433125b59678012a39280e1c0108d043030b2a89084468054041605802b) c2h3Z))
 (c2h3U 0x7645651038557062746265372132430140817649ab5246d841500a562ec728cf008d64582d0a1cae22083da2b190d4a414035a824097b3146e701670d2ea1484918a056052c8e9c251d8c13b29dc2094822111236290b758a148a1072111a100ac20a089104dc242032129) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xaacc8a0ceeac26020c48664a82580b6e1110b0089084450241821220c18402600c) c2h3Z)
 (c2h3U 0x119d5458d80d4414518811c4cc950992ea421449e3aa14101a4dbc0d3471109867430a12b98e8071803599221044b048a04062c012204a02c06b) c2h3Z)
 (c2h3U 0xea606f08c6ecc6e20ca828240a644a8aec20649730eca411842ae6090ddd8c0648dbad432013af1818613ab720956d420a728f6434d0aeb42258c2505ca16dc1030a00959cbd32b9002919486b3527a67001b841521006e9482244826018814402c10a) (c2h3N c2h3Z
 (c2h3U 0x1b3b3ab301a3a8c32a2a091809121b540a59483acf22501903276b8459182a1a01501087060c049d864040a30421212204b) c2h3Z))))
 (c2h3U 0x1c22b3b213a8413c8a80ab30ab389182219393280c1cd58ca984258ab76301415b300e4c0a30735632a510962e9d8c05056ca020ad481db940c892460b218437a915f24081642af26d028e440a582ae14c506244214b505c298a0c4844679328154ba18504884ca1032756329622562ad9c0c5056ac021302c0c9d58ca548958ba67031415aa8141642ea72d028d481856a4c1eca06428c28590a439d48af5107960a8b3514188910f2d41166a283111201e4c86116e86120c52c48a5b10388118835891b426071023094b03296c40e204520d6066d0981c408a25cb88123451878124597104286a30f0231c0301480c5e441820605202a348) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4517037430257564656235141603217b8345209695f00ba01411044c2090c8426025402f812208602b) c2h3Z)
 (c2h3U 0xd61c19559d9d19cd45140508108c48c4c0aa62d59dfcd20102a18bcd5c401940574b92a60837f92088b2e026c516b9a2129c602e50c99ee101b44b988229536c086a768b5123947b602d805051022f608884182141920c404a0ea) c2h3Z)
 (c2h3U 0x3c2a122b0c130ab8323b8340a0298919948992bc3255a1d21c12a9340b856400430255286116ca800852d1daa548c40e89060515a3b41acac21480a2b7463895584248c86174f3042b00472600d52886d94088c4c01a2d0935a811146790ab8215449621815648ed06b2b083202ac9d18e255610523201dd3cc10ac009c983054a21b650213130608b424d6a042519c26ae08551258465a0851329cc2cc049b4102a6358959804d821707089050cc081480a0a4062249) (c2h3N c2h3Z
 (c2h3U 0x61216557644707516324503136428051a479b2698350102f68652b4d33a88245d6e0c1a8a65b80593a04d1ab0c91502ab5102794369886418212090830149d84844323022a01240460ab) c2h3Z))
 (c2h3U 0x102ca68e0c3008e6c8eeaacac0846a2644a16d1424e68708d0182d51ea6084b71604a41ab5b90820429026084a791353d85084c30152e76878892186e9660c11cc50612859a4c513894b0c1246b89150373aa1482b4d704068e8182481692e0649cd010488985923cad41e70864835b9702a63a4093c47221111088b0083821420a0e0189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2c68ceaeec8a60a0ac844664823f8105102300c8244424302442181601160a800c) c2h3Z)
 (c2h3U 0x4e8c06a8aec6cace8e26a4c28065126d6a34e8115280a28a5ad1d4062ad009d14b5ba2884556022936b5a17048a8c03889211060a208505304c034e0a409208a) c2h3Z)
 (c2h3U 0x2619d809d51d85d4d4c1180514cc8491ed2a0c85a416f41820c3c905ab1b23260510623ba74972e49134c836b04e6e1c826559c210ec85a003832d10a1dc4839c04a5b49a68207173601798b404c20a0485070024223812404c0ea) (c2h3N c2h3Z
 (c2h3U 0x15a0dc14585c5d14d901048d89490cdaa4541d2e25c9505140b582c9bd04290286047b3a919ee341987601038c10a0840c2222140c806405206b) c2h3Z)))
 (c2h3U 0x9cc595c15901561d89d4d8100c504908d1c498160e6cb5e102c58d4811a396ac0469305a84b712d342170e8062d24a5a20c194c8421d26cb3c0345320cd929b96642161ba48573922ca80b6432c10874a568c4200d1a6c4a94b209825b94a83450963031a27b59860312c401d392d00a048304c84061441280a4169) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc8ec6eccc8aa062246a08a84643c41221181014b1a8846805204062440c80b000c) c2h3Z)
 (c2h3U 0x1c590959505d9d80ca05d4119484cd0a61159e8840e233105d32821cc39409428201a398645b888848e0771528a43114982c6009e8e519a18453a2b5599480c3d0648a0b75943616580558a7411241108b0060c50229016001a0ea) c2h3Z)
 (c2h3U 0x1b23a92bb1a33832838b282108a99a114b1d8a0543b3dc04a7635420b916ad20262af7014c92c562120c528195ee5aac411200bc9d45b34b604549a60172836a22434f0a1094088670028822411202a01c0ca) (c2h3N c2h3Z
 (c2h3U 0x15cd809c419955109cc510c809458e5d8d056ae0256e2042ca585389b4aec206705934b2a89138030568a2d4073296121a0e9066c14a5241459b8d04b212ced4307b5310a89249dc823429204c10b0080c5c62a02482121180340eb) c2h3Z))
 (c2h3U 0x99d11d591da0c861c159160c54cc81084521e4d8a82d294485d0c843a9232308185478963a20b4a4a4075220f04a8c8c1092950c8421e58cd118480ad9d33a11c5132a98762345014ea2612c2774a48109e0489e8d64a1902d400894028dd1bb211c50b2b97863254014ea16034a73048c16a00289d8c6d6908213c04942d4a38db01286026359a4176b0250c035c052030c09028a079808605202a1e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x3a0b12c3322b80b809a291a921b01424d1adb0d2189020849a536b1a431112ccc42a1090882462050441818207002a01604c) c2h3Z)
 (c2h3U 0x67457036136575465621354240312b49a210378691b120412e3670b491a1840592141ccaa636b02151cabc05a3477490346279a185b92090984160300ca048125804442f81421140260ab) c2h3Z)
 (c2h3U 0x10ea4a0ac2e82e40e6acc224a88c660426972150acef04521e498212ce95d68a21d102c8c3a5bb71428917b36245070221247692114caef04341a80966051eddb8620cb1045a51abad0c2a971b326540702123c8122114100aa4091080670047c0c210a) (c2h3N c2h3Z
 (c2h3U 0x23b082b23babb23aa19a920930190b04a139d2dc46d888432a96105b79b1103881405220c10b0480a6025e825009403204b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRLR : E19B.Tree :=
  c2h3N c2h3TRRLRL (c2h3U 0x37647056273854669560723574813803241210a95416873203c8196c2ea069530108a1142d0ca865a022109285a1950cc304421190b4813625709040d2169026c4ea120816c595c0e9260210a42d81a1548b40441125b0342a918608822336108264cae12042a6c2104c99d42408480c1dba92548500a4081b37542a90a00d130e86d643401bc0ba61d0dac842837816bc18ab2015d05202a783156402ab0a4052e70a2c84174148099ce1459082ac29012c10a184dd2b07100e8214309ba650e201b987411209060e401300a82a7) c2h3TRRLRR

set_option maxRecDepth 100000 in
private def c2h3TRRL : E19B.Tree :=
  c2h3N c2h3TRRLL (c2h3U 0x10e4ca26c824f02c8e4a6800f0ac046a268843146ca16e0e52190421a68ec9c16a424884512a5bb034482b6591804a230708a0420c870b5720dd0495d8a46a12c012a03120c51b285b839286140869a3b2705a508321144a96ec0d0a09ad64601288c1c128090321c2d5c837212756291a84b004a40c429146ca16e0e46184121a68ec9c168c2084c512a5bb03418265b91804a230702a0204c870b5720dc449d94a46a12c0128834c390ad059b0350a2987b2410a3606c065e511230841900ca038016287) c2h3TRRLR

set_option maxRecDepth 100000 in
private def c2h3TRRRLL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x86cae02ca6e4ac8eca4ac26880625c01209083070a0288861054e4a038022400b) c2h3Z)
 (c2h3U 0x1c5a150c559d159c120dcc9099408c616ad09cc259d1610023149d38c2ad68c07239a6b580175d103560246b2cf0cde18145eca2900d9e2410c230c95b852bb0148a2b071396857900d1411208c089108848227644820a801e0ea) c2h3Z)
 (c2h3U 0xd9d60191d56051e1580d598c490848c125ad6900c9e0f9710340ba5c995027dd005723604198a5138407248a316d409a2882a11cc24ad44d75013d4902b1a45a4c6408a94516237b546c4146168af042c88981181ed64d0aa1369605038ab4a11d9852823817b90246a5101911090a10129028346104222ce160169) (c2h3N (c2h3N c2h3Z
 (c2h3U 0xeca022cec6a64424688a6402c8b601141018a409088908244ea33020c18401600c) c2h3Z)
 (c2h3U 0x1898815dd18d405918c4d510c054898c9242856de4aa048c233814dad47e01301698a32547920017a054211110489208887c241822810c0b006b) c2h3Z))
 (c2h3U 0x15c8d8589d60c01194d9d9c10105508c842dc56a4da08cdc840d9a13052bc99f8a0ba415239806339110c07284f70345a2090c500a1d9668b3c0339cc05b50aa19e4a026b14709a352b88490c694536a2e674286d9055e0ea48cc844b4ac153a580963025954a7068b2129a02dca28147084442c0206184098070169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xc6ae28a8c08c06882a464c2064b8031c1025018c80a4082881470e1300a205200c) c2h3Z)
 (c2h3U 0x4578348674136850764650125122334612a39b54787bf014ec634a4901314200c81e615852ea152c033c0955829a435482719860b5a32894806ed425708a07044a0861cd42d1a69f11050ac3a05b54943f2036597281ab345d8145ce110881860825222418213008c02a12a) c2h3Z)
 (c2h3U 0x12bb243b1030ba829bac200a21a98910b45839cd2a3619185813426b90764722140a2ed06856d3e42242dd1a8548db3c110952059bcb432b81875238a149606c4330636ed0052b4c68640c411a6e15c9a68c43c10d35a04ab2909840a75136b896cc03998ac148606025404a02842480d002614a) (c2h3N c2h3Z
 (c2h3U 0xc4ea4c0c8a8aac0ce2a268860642469720f42ad1360a05c0944e2a5ae74901c9200ad31bdcf0122a149067583b91208b841621085012c80a0293c4483800d006208b) c2h3Z)))
 (c2h3U 0x845753261362762053703664024411538a01243659b17d2801068cb4336e32a410e49e11684188aaa0b98434d0da111454060549137ab8226a090e0c95664b244940611a42c969c488a2091b54d8aba00cb3413a60924781b220680d4f64330a603b0c0652805a1ec9487920cc5b1882d1388f1217b265a0138921c093c7110640c3202141c80a402a1a8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x128b33b1081b8a3b228232a29189920dd4b013c1cbc085b45891723a099204bc932091210449407004602502260a801c04b) c2h3Z)
 (c2h3U 0x37106677603462455623754204112352706a4b39515b14096b248d4f06304a052dd0ea00958604c09128cd23d9c340f1507298a4361b07c2261a01083050d3280c4c430820609804a0aa) c2h3Z)
 (c2h3U 0x5862401734807134626713162053254163754a8b095a9a00c144b2708e2b4f101828a54e11c569e101da4c5283092d28503b49a8506125a50610a124d48276b451214c1a9d244a168220c284b15209dad142853067a491285a084310301cc209047c840622421213002a12a) (c2h3N c2h3Z
 (c2h3U 0x11819d481589a195d048c1054d04c89e59006ce966b2034c131a00d2bcd520c328560b174993e40b8214053c9012c80a029105202340a204606b) c2h3Z))
 (c2h3U 0x2bb0131a0918233ab932b0a18128a18239dc312d0981c4080a6514b72341b8406f2c31456a8582301915cea4a040c04140398a2d45cb2056404b5678a92313fe58140320902491e6444282b01600c80c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x170467550476656245303213412564ba027813a44243a014110c100ada260444829815010c06401602c) c2h3Z)
 (c2h3U 0x635063718671755845864421504223318267a0539b8aa518147704d2e29120a2246962dd080de91433b542849920bb5282703685a924b8ba45096e4072b42d0a48326ad054d9c09d71033d11c4a582b43e08c9806547231b78e10d6011210c500aa3698084848228814212a) c2h3Z)
 (c2h3U 0x28aee8cc48a06b0ec4ecc6446202a904e03356c8ad0f800660ac1e8d196be0853c15848a1ab26b005b09a4623715b12106e370ca5340e4cd00e86180ade55d119050a415839ab38f1488ab72439105736251105083048a029108c443e32018814210a) (c2h3N c2h3Z
 (c2h3U 0x10cec2aec20ef08a8ac82644a68640a93462ed1653450250ee4819469e638849ca2930dc53cfa043403b92a1865a0e017821505281042c80b0080c6084222241f808b) c2h3Z))))
 (c2h3U 0x49428c2b3c39ab3b11ac02b00a389a01211b885ad1cb140a6c20170b5a3962814d44020f6b472c5029a48288516e241d8452115a1d34010ac8a540e4658a39271b14881870e4336d4a820902948418de52e051a04a881d4395b20a24062a145b890761144449674d0042b229483991628e49c6c5210641b90cdb52a08220a251063794b81464122a0750e56c828881886916e241d84509121dd34010ac8a510e6548a39271b1482190e64336d4a820842885418de52e0518848829d4395b20a2106ba90483712614203910b091024fa01500c80860622c8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1e14d951d9d4c1d4190148910c8c46288595c12ce8b40a5490b2b985a5164188432ba610959560c5f050830508888424904484222a016001e06b) c2h3Z)
 (c2h3U 0x3a82a338b298a8421bbb2b121811a0923a859944b538282854b19023a877c5030e90c24612b4bb41a0a2841dae4d5f802c52382d8c349bf50542b7436108597d6033881501209006b6481861048444a2820ca) c2h3Z)
 (c2h3U 0x3b0a829b081abc3a8b22311ba19130a2835cd29ba0c1175a02493678b51204671032a2f0d456685c200e826d9214dc92898443b5582490aa7a22870a64931285552212ca816274f30acc416c095a128dc555044a430da851cbab50859b5401286734ba053a01091048d0088281c4884223e4149) (c2h3N c2h3Z
 (c2h3U 0x18094d4115d49d1184c50d8840c99659c0d4492a25948144d3a0310dac70640ab1672459309682078130c1028a4080c6085743800a209804a06b) c2h3Z))
 (c2h3U 0x4030b882b4112c33baa19b0a1882292190b049d4122b9ab40616093a8247535680a0a366c9450e75ce0069ec1611a4ceb1810d3d82c231c9d6301547a0b839212bc588696a24c0f30764b01d882c550e60c8142058b3d4492a1cf2481b4270689a53b648c3684e0d12b476c9154ae1c52818ced121295c38a501b1da2415972413b6a02de40cb2e48276c145bc816e89d5a0050ce98621a9538835cc1d2046352a7106b893a408bc012a1156a109208c0460248038249) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x802a0c68eac6eaa6c4a248028650a2612ec49746a500692cd5a41e28ec3050a81cbb215d1a68024a3b569708a3a941803411105028a1088882464e1a211809407008c) c2h3Z)
 (c2h3U 0x3b13ab283b22a3a310b829a9080a1991524b1828bc3e90a88647ba3215984405290c14e7364ab8808c24ec856a11e2700e38add011a44c5300d6b735912a8068c00f803409241124e948485024603080a20ca) c2h3Z)
 (c2h3U 0x6071552075365427746632431043215b9258074a1365f5008cb7152e046cca810422dd8c91656dd01383540cda11b7d90425a4687310970e5210a320744f68dc4861c52ca1814e5c410a52939da0c4b38b0b05a3167980b4714069821091042cc091e6023802502240a212a) (c2h3N c2h3Z
 (c2h3U 0x1da2521d596058051d408c90cd08549821685cee67dc24144bab18d85469818406851a739b9f6890930ea6c37411a50a050e25581eea7c826250c8192dbb4c102c81a90235b67982039f090448224a04424142c02242121861600eb) c2h3Z)))
 (c2h3U 0x30a83aa438b439a9a23a80ab4b411a009914d0da02b19392fc12b2403a195681dd820a540f6832703c700aa46d0158c9c97d0915a01d0cab40eea1025a07b419381e34044357006af2c3464488416e521a8c5bc885d14c0bb1aa0c0902a9623b705842649214b0248ed6724ed1089a9ed2164409ba0a458d3a904a18e54129a623b70584264520b50248ed6724ec9098a9ed2164409b90a5c0d3a904a18e5212103b9a2548714422420926b5056c4e024550c60a582dc9e02543cb2d98d1013a01ca903482b1751c8035111083048e523881440e000e2c8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x382ab421b3a009b09a10290a1a9289d21485c3d1ac807310452896ba38a05405241091022ce851038021a14210c08605404c) c2h3Z)
 (c2h3U 0xce4088ac8ec4ca2ce860a82a426756d06e0a922ed1a02ad8e1d41065da320141a883524bbec4a0283150a64797d88c180967110308482281440e38812409208a) c2h3Z)
 (c2h3U 0x2019c515988d9c9d40d19508c4c95042a1419c84ee579e20549d8c3a02b324c0151ba7260934635480102f568d2a6c8e804524ae00dd95910909aa35cd040bb1102c84120ba6953642053209061014c44a209107004302901ae0ea) (c2h3N c2h3Z
 (c2h3U 0x119c099150d81049cd440cd4849916e1908e455ea6da2235398d82c214a040ca807b5491629ce20d805569090c02a406102a21060c405203406b) c2h3Z))
 (c2h3U 0x657837645471563506458076024313122610294378ab34086136e80a4c6308a8a226dd0094da051514244ad1083b21a662707543896b10a4ca4c0ea870d237409949404ca41e196ad321184bda029318c22a18897b402536814543090b34420ec869985c1d14e25ac429328b03a29c348dd0265150123907865ab4c8261e0718104903089814212405402a1a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xeaa2c6c20ccee06426808a4846b841129091006ea291080c41824818406405200c) c2h3Z)
 (c2h3U 0xa8e66c08ceac0ca82e42c2a840664c950af660431ca4819d2a40c862e3d300d0bc81c295a4684211038674529b90621981118300ca209088846805742060c802a08b) c2h3Z)
 (c2h3U 0x3820b23b2b1a30bb9abb011a8291920a4c103a9d8b3aaa0274190856ba35e130108ea16546d2eee108c589d612a6dc329053cdc2b18a03c44309521a30b78477c461803051028d986022a020c14404a0360ca) (c2h3N c2h3Z
 (c2h3U 0x192a193a33b01a2a3a302b0a89195c4ba0d3012d102c0729481a5b3692208782140331d0c094089080a4642421220a804b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRRLR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x1849949d4591d015c58118d4c50c8aa1441d0da4a89a1803219428dd3cc62140197b2584a3994419e071090a10509108885c023012209204c06b) c2h3Z)
 (c2h3U 0xa2e0c84e28c4a4cc26482a6a80648ad6743210f524422de8c996405e9c80baa31dd0c843d461047ba23659017a6c03809445180a8494061048824813e0e008a) c2h3Z)
 (c2h3U 0x7054646263532178756840642135401326a73b594210543500cf476b24802a86602d528c25d8855784e142b9d84b2527709825873b069a44ee129242ca150e86a6823290c19d48660ce826032a49895bd2460190564931b2a748c02d82101500ac08a109c66a0450248129) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x12b2a0033a129b280b92b21990a084b43a2dd1d1e8607862a954103a46303e0d0329108828605204904422a025018814404c) c2h3Z)
 (c2h3U 0xcea8ec460ac64820ce208a466a249430e476cb21192206ce4821e859654aa00b23c2949854a8406638b194a70595610b811668d008223042121a01500c609803408b) c2h3Z))
 (c2h3U 0x559c115c99180e158d8cdd4c905410851461ace5ca8bac245b98d432a48149844943082a67b52d1014296d4eb012457200d81469ca520ce321805c154a318a9c4428a045963b21734a8252a482e60d566bd028e959c42d208d4a01d4d938aa3401c810a3a824106b97374207c01221140b8064053a4840c204c169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8e8a28acc8c442a60ac26865b01043025018c9684864052822220c1440e000c) c2h3Z)
 (c2h3U 0x1a1c9d450e01954d91c958c0985108c4128985e166db38a11c93502438db5c1310643b51792a88a26100a6f34364cd844a551e2c98246a24094100adb9a34d3e01244807921365a86e22226a4f0d53611484242a52059cc95c9081c3509cba5a843e0318b2639a514788605380343d300e009448a05024c019008a16a) c2h3Z)
 (c2h3U 0x6537423471658225700560463151342720b3168a546e3240ed0409476a2dde11010e8a619c558a4181b3a9558240b2e812920b3168a546e2a412d0409476a2ddd112d0e8a619c558a2184b3a9558240b2e4124386219ba075a8125d126204c040c29420a1480a204603812a) (c2h3N c2h3Z
 (c2h3U 0x674105763367754646523143212057b2830459a1978b016c410ea8335215242190cac415ea61240b41021d48bdcf51827b2431098a69f010d601111043024c108848485c04062ba0540ab) c2h3Z)))
 (c2h3U 0x43b239342b1c10821ab2aa423b008189211ad4893a5c0307c901a318206945b12d006c1512684ae2431c01c654c12aca07ab0143028d194a5909520527403891ba1c2a0944097122eca3b501942acdca5904941c01c394b5a285105301380247a659b24c423362ae14648c40880d15aac8c6240928d038c22959c850da1214583a276b092440a39214d881228423011410a0641c8) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x463563567057746201543422318364b1059a7a302898094e4b2089080660251021418210c05a02b) c2h3Z)
 (c2h3U 0x1915d5d99215599e145c0c408d1048c8d9e0ae4429617401b412a0849dd356482618054b739a7c488451752082ea70508304c26adda10a181034085213c9db4272034b0752986a171010d8097a0c40a1082224415208a0680340ea) c2h3Z)
 (c2h3U 0x2ea0caec68c0ca8ace6ae68402842656e42152a708c0f010c2629ed055980601099042cba5d302824123948675b05eb0450548a20772cbee0496e1c418a92576300c0d03491abdaea48175209b4861a5b8123411301082af054048442820e18811410a) (c2h3N c2h3Z
 (c2h3U 0xe62c6ecca808cceaa4a828460426166cb42508f347400ed82115ca466ce40435c810aa53c659083594a6b02189c06114030c100cc4488283048836a28419001608b) c2h3Z))
 (c2h3U 0xcaae2900ac4d06ec08ace64a086648422e36d120684a8e4941c6da24c10951c92442149abb058950244075421a3b864704600ea8427570c8e08a1c6e5480d1a11b908b8dca918234237209b935287610434440b0752c0e8a568982460ea5811d4ad13044d9403d0b1aa22d052b2807a6135445a095a39181042d008c080660428214c189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6e48c8c08e82cca2caa460e8427c05241088b008428186b244820c18412806400c) c2h3Z)
 (c2h3U 0x1e1181410dd159d944c4c980d484929a494212c5e364143aa341054d9c6f809395742b618a8dc511409121084c04ab884260246034410a02606b) c2h3Z)
 (c2h3U 0x2c8ece60ae26ca300ace80648a24684b742f247080c13105466c928e19dbae2040839a3154abb0c01378a0245b1675108362e6d08b412ecd126e81219c8c659d22425081c493ab3a64114285736b19a7628130144e82d726bf4909e4a8c591601d61209b0ac1384a5b6304a72618b903a5754093479204d00a4080c30a2a01c012404618a) (c2h3N c2h3Z
 (c2h3U 0xba932b09333909a029209a9a558109a43ab50862068274a0539ba1ac21881501267018b0881469040a1c01300a804b) c2h3Z))))
 (c2h3U 0x1591e049cd821d44d8a1099408c50150dc8426e8d51864f04459082a1d4b0aae0071209ba3546193a1105620a8752c2ab401c40a6e8d51864e44410d82a1d4b0aac8087ba942653012741116f5284ca6024e4222e9e50994c049c440bdd49231a80936081b7a9246350126a10374f248c6a024d2214ea5842de08641032d1cb085bc10c81065a93610b78219010d0c500a8a88067620920580341e8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x715664305256742373450264321198256ba7310938c11881501209076a049208486024c042839002b) c2h3Z)
 (c2h3U 0x62357465357607652146003143521425a9b18672037ca444a3015276e8d00c290566e28d9c91fd8514b5ac103a1d2dd0459413572b6a880c04bae1019006c0890281460259003202c0aa) c2h3Z)
 (c2h3U 0xa2b00c3b43ab1b1c32038aa182921118d2cda10c033957a18674890b51a358f421654068d30eaac6821a60add294c161c0c500c2c9dba12176281a4592068373acc40ed16a740428af98282d1589e60c52430105a990cb3c522b4488204a9b35673e6850f1742c6a084a2102950c9c6e242965988041d3daa4909f822894b0852a7134de434714096252ceb24848952c26a1cd95990541a8cd3b2582c20582173904a5865940358093c4a0292050848221811206a249) (c2h3N c2h3Z
 (c2h3U 0x18401d5191d5959119d0c808d44c850ea60ad441e6390a2590b844d1acca21283b26a7154998424388140322115cc40a089207800e008603206b) c2h3Z))
 (c2h3U 0x2c0b1b2a3c32a38b9a428341a10901929d1034c5a0aa01c803a26098b41540388064352d0ae96803021526d9e840a0e4c482a4b5bd08141c985092b4376a180395030c090f6352a47d9205811e2c6a548fb22089c2a4935381cf4215b162307a983f01242e87124174a69c2456c498c1ea60fc0290ba41c905d29a7051586103b24793f6035403209044e048285d826021200e1c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x86ac0a42ccc64842c68204a8a79014a1018e0088881254e2c022821419007000c) c2h3Z)
 (c2h3U 0x1a38312232b21b92b092a9899204c590ab39a0454901ab8215674308a8c038a1441108a409047104882841c007e04a) c2h3Z)
 (c2h3U 0x123023b3b2031a31a94389a88928121810dcad2339b81a023b9a517802471501506a24e0d734e4a01a00ee5895e85bd2030c95301a3c5af02824930612b7a8730340a336f4d0048e38620ad02a15d8c5b28512a3154858c3b4f08a4319a0b26756aa10d8412031a0e009028304da28422802614a) (c2h3N c2h3Z
 (c2h3U 0x5d8c5d881161544dd880d159d04cae5611809e8679a185a41d4932885012507a13864520b978461805338d008888126024142441860d004a06b) c2h3Z)))
 (c2h3U 0xace0ce2a4eac6e8aec6480ac68424820614b6e2708d2536090296dcc611a4a6c0a1db522c489015c6203b6a48591202b8c20f30d4204a6856d8068d8a55ec050ad25051b14bad80a15a4907a23410b9652b29036502c95206a5588a2ca05a9240d4ab10c3949835d22c14f02c72930b6a45829e039a014811050128888147082e6190189) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x6654272406176561542301332545087324ab19a346418114212051030c086e5884143202181500b002c) c2h3Z)
 (c2h3U 0xc180d19d9618511d951d54490480cc9a506d4e9c09d1580404b8db2291c3f90885a3769421b87c980952a0d66e50d38e028965c2cd921f08e02015bc2d0c9c3d11817b059826a47f42238091030a1044c24a404da20c1601140ea) c2h3Z)
 (c2h3U 0x10cea6e42cb04e6ace08c008468a22646a8e536102cd2d0625006294ad8da5209095242db03cb49218265879a4b0169042530b4840f6c6d1c82541aa4c9ee05881032934239d048b46038b492537061868a053f4109102900680a2882141a21180c410a) (c2h3N c2h3Z
 (c2h3U 0x190c4055d9d01d4dc5414d0890c499a25d0c2c86a4d9092c15d0824b3cd811219b243a08769ce1078cd50120303081264048241839012806206b) c2h3Z))
 (c2h3U 0xce804e4a912c90c2cae6cb0e62a2608454aed13686045ff5015eea58c10854568045a5190b3a81b7cc08a906b4371251d900f42d1246a809ca500c0624aad5d149460391a8a535c81b684841509ba3876494c80832b50076ec9ed500ed0625698813ea600dd41c93202a204424519836ab204604a0b68714c2e52a58911d92a440a0d5240a22cbb158c5019b5058059a68427b144a08d44102500a8588227162601280c2209) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe2c68aea8ac0e6c02a844862c65f030a504889080c4c042841421818816003200c) c2h3Z)
 (c2h3U 0x1199c0c55cd9501c1940844c94910ded4900e8626358a10db013d1ca448f0a431b524986a78ee059b13089060c0c8c06404821240b004602a06b) c2h3Z)
 (c2h3U 0x6143727865523467061080545342213328590b7a1679c890e17069452acefd089ad484d28261a32055992300cd2bbb6122a243b9617585ce2154f36250a6c8f3c322a5196ce01c5e1051250429cb935b3e08a7b24169803571210df030510248284844484302880e201a12a) (c2h3N c2h3Z
 (c2h3U 0x2b21bab3281aa238bb0232909899124d39085ac34db2a045807a196328dc451c2d241181012b006822141300e009804604b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRRL : E19B.Tree :=
  c2h3N c2h3TRRRLL (c2h3U 0x4eca86c28e6ad0e90e6a0ad0c4002a68424973006ecb41c25118ae15068e402e4a038d9182a4d405890409752a38b160df08882f0c05572a13a03295902cca05c234050a5cc01bb2d07054472b8541a3900b8a80c36460a935016141125d4a8e2c5837a2218bc30155ca84e40c95640b3281708c814c75122a5680094910946a02d925c2d0a8015229cdbc303412403a56724b8906e059d6061230419010a0c602c207) c2h3TRRRLR

set_option maxRecDepth 100000 in
private def c2h3TRRRRL : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2804c6ca460aaca8cc860a4628259014112090e6c40a2089050a38025001c00b) c2h3Z)
 (c2h3U 0xcae8cea8e6244628ac0642ca98094052031f0c42a2461804c02a01600a) c2h3Z)
 (c2h3U 0xec48c842aca84e8ecb00c062468a27020a4f2d49699a811c5499202e4d56c12183b0c12d4d95760417362a549b04de508b036414c68eab029289c656cda011184611d58b202bca030342916b3a50873b00399272108d06a044441224220c08a109) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x12c3304f04ec246a886a2a8618c1405203108c02a0890474048828418207e00c) c2h3Z)
 (c2h3U 0x9cd94185159d50c9c11448d84d0815880e12adc651c094c138a0559ac9c3101492a367b05944027841409302d00a8081280c4424142441f806b) c2h3Z))
 (c2h3U 0x56274631757306587254658014302132427a953681b036d8104b4270ed6926e2121e4ad8c29610d930440309a3d2c917b604796843510b2334a0870b2428f7406c101a0a519ee940ca714248c3385a2951b1248712a63548b93184896620ac90e546a08a284ace1d6410bb91243493aa58981a4086298173a4b6034c04d42524100a9e26023102840380161a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x8c0ececcca6028aa2648420a685809601051006c40b008a459a2c022220c06800c) c2h3Z)
 (c2h3U 0x2b398b2b39312382c9c33a18901a29085ab491a50c41c5400a962734b15886981012374ace8701d14281a48dd2c56219a05832c99250c41c2c00819b5a674380e4c06562912ceb4f685088c6d2619d69ed0613d82d1a3448b98068b750a4368917300b1841421311088c1e24222814812206414a) c2h3Z)
 (c2h3U 0x6ead080e0e8a42c8ce8ca248ca62640a27014d684ed6ad01642dc8e9921a952041c8252935bb72a04912b46753a85ef2814e36c106a52dcd0520124ee8499d981c02a451b93048b33340235091a48766d8603803121050c40a048904342602181ce10a) (c2h3N c2h3Z
 (c2h3U 0xd9d595de1601918d4485008d054c964aae0c411e72e021404ad0a59bc8d806ba9650837429c100a3276cf410a93b04312c600d658aa52012d5a1cb43a904f100e02ab63945879ec01b601191060b268505084824444302c00a80eb) c2h3Z)))
 (c2h3U 0x43687035854601576276546312542310215678ba93422b1a14052a768c303e624298c852e25c04f4408512c9db2408f98506a3124b980713d0857471280ec4244d84158c411e26ac8686814c53a882598dd0c89287a51403b1ba189811409240a809447004c223e128) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2b9b0b93b1ab031abaa10822b09921c128d4b03a4d619060b81a925748fe1255012110e0c3aa4068044420618214809404b) c2h3Z)
 (c2h3U 0x21ab3c3ab3b2c329820388900a21191a04312cb89dc0bc08b673814a2097c7500852f14162ad08e242e0c81da865610c04dd2b402194bb7e18878150b364a282a069245088ea29084181841420d003400e0ca) c2h3Z)
 (c2h3U 0xa8ec0aceaf06c8a2a60ce6022448648272ce5690a0bc541085d0226e8d578281289239c0354aef4845127439b6085dc888366ca0f1294bb5108ec195c852a576190193cb022d40ae91213842ba590675b61438413b100ec2081250448241806805410a) (c2h3N c2h3Z
 (c2h3U 0xea86a820cc6e088ace2c460a4268550326f6a80d362c01625e92d8c4a5bd0443018d22cbdc8720a3a59480167b9ba0638290c1006c40b925084a024412408c05808b) c2h3Z))
 (c2h3U 0xdc58c950844991c18159500c9054d9500624dee90b38032820c49bdd21668087549ab0632424c1146512ce0368870488e8a25d8052d0e088d1c14b380da21c0a23a82976014b4381238214413990068c280c4a440a0700e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe620ce8eaac8a6c804a642426c9809671180c0289082448c20a1421280a201600c) c2h3Z)
 (c2h3U 0x73437658605177016154641520324230598ab643217a04c8752162a4f08eec98269902e149c5db9221449a3dad083c8224b96173a05247ec0c3402a97126cf18412ad14d82a0a5e2e824cbc305909a2bfa046760a48519327b40698096111410a0d26a8085024420a11812a) c2h3Z)
 (c2h3U 0x398832143b290318ba0b2a2901a9a092141a84dbd337180a2485309b76a6e30128506a12f74cdc60189214c25eda9b8c02a593cb5082c3a509251234ba8769748114a246974f0d2e9021ad0a5da84215d28288a921dd43cb3a404915243ba789674808b881501060e389028444844423c020614a) (c2h3N c2h3Z
 (c2h3U 0x10ace30acae210e88ac62848a44606472ecb096152f508945d8e25282e69051098524ab15c506023192a834607b9f6017811483109024e0098080a51040c2f812208b) c2h3Z))))
 (c2h3U 0x313a30c4300a2b3c243a938299b2a18991048d3240391a88d50291a6480725311aa034a566ed1220299121d4d0a6e2858582053a9a14dc5308b0409406b7a5219817e269127456280ca2c84c2d808625d50c4f89201abd30d9240be1160357a61b28417c22a8e7403056b22c44491ce8060ae5458888c4b92b0821d0a0106897256104a314020a0492a6356ec2d815014a4c692dd8598262541185c8bb0bc0345ab340912871700592c5674ae8102f405a58ace95d2005e80aab14dd009ba0b900e5629ba0134717201b841409281130c209086105c62c8) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x13b930842b3ab23aa1a309a982110d0a131842dbcd950883a952104b78eaa03901403245090c048607a845011404a03204b) c2h3Z)
 (c2h3U 0x3ac323913829a033b30ac0209a89a114a8982395b42f9112a2103b58694804214e6d2308174b004228ee05c18a529ed0163c129d0b5ca38501676a283451b080001d8b3405208a4060256048838010a0c40ca) c2h3Z)
 (c2h3U 0x159599d49a1501c8d50e1cc905048c0d52ea49c6015d0a125930509cac2be14165b49a72810574148f6c54062b30af82865e89186d6015e0321b953258c282bc06245981067ba25720c38034412091a0c80a5090470043e0e9) (c2h3N c2h3Z
 (c2h3U 0x6146577655843370625343210142b106732459895381090a6416d22f2fda0256d805d0e8a6124428c14d8521b4be2145460ab3871998203960118102300ca048888604d630a2a01240ab) c2h3Z))
 (c2h3U 0x2eaae0c28e0cc6484c2a6b0e0486284a60474e930a2c7d8a815a0ae81d064d2941011bd24c28b1f6260568b2a0741934a484b4276920d0e5e4608e0085296e58fa0c0ad0d9a48343979142380124a5b963e8282086ecb0523654042890de0255a84f1843121c384ab509e304627065ba39843b801d9b1209044e0084a428412260026189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xac86068ccc02aec40a2286a6845c010f291084c62058041840634021420a12400c) c2h3Z)
 (c2h3U 0x3b2bab1029bb13a1b09908a032a1d4a0abc5b1935c502a9145876b236b8903c0121310c8508287e041840609408a04a) c2h3Z)
 (c2h3U 0x14d1981cd101c54d1d5d4c4049588c909c56e0da825746804b502392c58b36508623ab154708656a02c04950e2b36e511422694c2c4991c82209cac39305d0b7918879ab162053872c119181076c489046045024902c022808c0ea) (c2h3N c2h3Z
 (c2h3U 0x1d84d81cdd5c505956140d0891848da82086e50de7fa30438148b1d5a4cc4505a42813096b9ec1a1a0149b10490280c54042430824623006806b) c2h3Z)))
 (c2h3U 0xe92ca48ce2e8ca4e4c0c308a04266a868030d6654b22ee24102da04c96a45dc283840db1952c8bb510706b18325a91768614d06b24162e43844ae5e8058921488888a31c4a9058b90e09239a710624852221228cb3064036e438150e405e98a11488828d34a9c100db90e034b910a76284522206381f640d804303082901500c4188) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2a066cecaea88ec8460c46a8225a014091030f4c4090481861058040634822200c) c2h3Z)
 (c2h3U 0x3867657561067404375532140423126b82617a935484b402c16b26542f10e60459c52a254ac208a2411b2c0d05a4c34340237081965ab7dc123209185050c6ca025103402300c201a0aa) c2h3Z)
 (c2h3U 0x10735768754604548766443251223016890724b51366e848d122e8164a6cd90895e41204a9ad9a9092b0c5158249b341a0246a95b73016662498114092050c0e8092045023019e0620aa) (c2h3N c2h3Z
 (c2h3U 0x11c9805559d814cd9155900c490c4acca252855826ba18049d5bb10ac49a230834b05a92619c81259014052410bac10a0c68050830215004606b) c2h3Z))
 (c2h3U 0x10a8ca6ce8e0ac8e2ce10a68a028644642cae094566308ca122601c54e9891281240510db4a2c1a5f2427b6a198432550244524e0c28774a92440e4ca91c22c58df0684a9dc050a13a800c49362815b7403180a5160c4628b529fc1321ae494de841300233a95c0ca1b527e026041583a6b794fa00fe291049408828145023102c0072189) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xaca8ea2e06ce6c82806484a6c25c8130103ea089208446105084422601500c800c) c2h3Z)
 (c2h3U 0x15d9188dd54c1d44190150c5084c99c54c902ae1a3d88613a4500b5cac8c025854b963a07290e01dd29241085012a828504904442241060e006b) c2h3Z)
 (c2h3U 0xd95e181dc59140d91c558084d094c911d4a46acc21e4d085c1d2134838bbe8604905b76283169306030d665412e8f28a415acc6a611c1c189452939d8434a3b70617029b8a36145cc063917208c88a206024442841480b002c0ea) (c2h3N c2h3Z
 (c2h3U 0x402ec8ca0e64ca6a8cac6802248654032051090c0c5ca225801601060a409200b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRRRR : E19B.Tree :=
 (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xe6ce7082a6caec8a00a284804426c632c50a08f7440c429e14806d1a688890b9d58942a34d171149a8b24765038c60a98034c1025018c08b9486040610a04c03208b) c2h3Z)
 (c2h3U 0x388bb90a93223b12b02299019aa0948821d342dbd94099210436a58b7b24234d2030a46e8f50145aa406095cd1ea024d34840a91ba3d40316a9081257347a8053809405203130fc082441822821410e0ca) c2h3Z)
 (c2h3U 0x33a3b1a8ac33c321202b81b200a9918a1455a81b920ca3360282b51a930464e0c03134e8b64c62a7d3006dd194ea0814a240cdd22b11bc02974423b79041586246a604f4816b2c4705688254ec52429da14e07024932bd58c02550a142b5389a6075320c5a7148100a52044828211c0a8026149) (c2h3N (c2h3N c2h3Z
 (c2h3U 0x876576545607041326524332163540a9b821a48491c0f2809806205403082422141241120c40a207802d) c2h3Z)
 (c2h3U 0x1d8d1098c8118018554195054cc488421ca996e5250a18282091cd3dc47d24106723b48a19964065d0d2030c1030a806202481a015209402a06b) c2h3Z))
 (c2h3U 0x3aa3092029bb1a33bb202809190a2992a348c039d1b7c409650324b8a138b045620492ead14606019a1d480e6e84c21030a31384dd4296010619a30b82564382145712a409288144c00a609807004a0c9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4a088ec42ccaac0c26062886a453010a5042ec892081251022221418214403800c) c2h3Z)
 (c2h3U 0x1b3821323ab22a11b38b00a810a29918c5ca192bb040da40b6704a9538189912077034ad240908610a04149e69acd8ea224bb4280dd21c3810528ba109473683002b813048e645083801501060c20b001c0ca) c2h3Z)
 (c2h3U 0x1d8d80dd1d0d59d99c411454914848c0160de926d85864094094db02b9d30d8068256a7b19346f8c08e271416ac92de14422e4115884e9bca825c509cb3a012e506272650b483a963804d8814033010509408066144602421ba0ea) (c2h3N c2h3Z
 (c2h3U 0x685461477467405675032512413231a539476b029a30c0e86cb014365276106d145e688d8266a300dc9c152b03cec08519a324b86078d00d1d3120880668044c3402242121840a80620ab) c2h3Z)))
 (c2h3U 0x10ea8c6c8e6aeac6a0e0e8ac802284465740264b0cf24b2422ac408e15da496448559900c2b3c92c850ba231058769259051230764a8ce04bc42864e0ad15d809784a0cd941a2b3812f052912b385476025e059c0ea605903022881440c2032108) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x10ac26cece8e82ca2e0028a4a4648696ca334f06542e80ee5c8d8522967f5015c9398b422d4fea010956821ba34a0b007b61098c8081280c44843028418205402a08b) c2h3Z)
 (c2h3U 0x625061772504737366543451240312a543690b81262a490f63340c50a90309101e92ca254c61791238b12584d29c3022191675438a0b866185841405109082d00a8083e6203500e00aa) c2h3Z)
 (c2h3U 0xce0ace206ac4a48c8608ca28642756a064cf308c24892ad40c99e2518491133d0c22959830409467a184523b060812589d501221042c22a406103821500e008a) (c2h3N c2h3Z
 (c2h3U 0x261650246357423541330425616b25408179a9c225184150122300ce009b480a44641828814802b) c2h3Z))
 (c2h3U 0x6871503456570244655367244201361237b52a84013934fa012ae4d702940637202c0d8a9d246111c9224d8b3ad041a4f92086325a14b9049d1416a26ce535009362222c85e594d01264123990d832d4a24b80c49827365b0a45300c6d44816b0e292849124286d48e1d2488292d8450b39a2480e05a90463827148e191421082c568a86805083042301221a9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x4c8e2046ecaeacc628caa402649901403211085060a0485053c3c020a0a204600c) c2h3Z)
 (c2h3U 0x9c1919cc19459188d4c548114c50848e6d01daa23e484021cb8ad135c7b9027628a391b508f4605821441108c08bc25204901140ac05803206b) c2h3Z)
 (c2h3U 0x16717567688532048547124350361247ba216958047310234d2416e628aee9421c124688dad5de281051448a2b9b34a501b891274036576c6114d24ea80366ee4c085c192a0e56ddb88c425c85291b3bbb1127850169a23b658223901241085018ce850230815409200e12a) (c2h3N c2h3Z
 (c2h3U 0x367071630765465754102544321234815a03b769945a015030bcc1092084862030828225014406202b) c2h3Z))))
 (c2h3U 0x2ace084e900a8ace642c26e460a842c6916c64e2b3433121122d8c9e685466240a459b138acd0cc44448b36279a1519888291664ce2b3433109122cc99e685466210c25b193a8d48cc28884b6327a9511985050966c4ea35233092212cd89ea544661214259933a8d48cc22884b3267a951198445c013e101300ca1460a038026188) (c2h3N (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x39b2a42883339311bb0099092a2a1d105a18c4b3cdd428516a9b037429ec8431e9012a8080c64450249031020a08603404b) c2h3Z)
 (c2h3U 0x347724356064556704211250241363b086394521a7bd20942b164086ecc65405624904dedaa081018118acdc23540e103506472318a9804151c410230149ac7004302902600c201a0aa) c2h3Z)
 (c2h3U 0x22bc1ab380c38b1a42b2303a081229911bab525c4908213a125061327b4893fd420f14c36b2086782808ad5ce6a0191034092985a3b54c12b8312170645b3a824ec620936c2546a10b3cc1180e4ae96105519815b9d281234c2c628489415a2703b4505056c2114486aeb3850a9806612d4c9488890ad49c3a5b12c704a486ba903175504035889352c108608064c01a004c02a1c9) (c2h3N c2h3Z
 (c2h3U 0x9d1584059c1851895c0548d14d0ca8a18052d65e6905849228c01dbd4c6058504a689b712978093a27451108d008c081848442838011404a06b) c2h3Z))
 (c2h3U 0x1451d81cd8d89195949dc88d0054c51ad0c5e4a940ffe02432994d05b89dbc010719648ba3240b208082b4530e6c7c24062ad1c0a585501c22424939b050a9b3811b94a526078136e243505050c40bb048241810a06c0160e9) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x159d1c51618195d80508cc49508ec5209940e5e8f2504b02d2158c1d21424742b961503aa4004dc950426025084603042a825018213002601a06c) c2h3Z)
 (c2h3U 0x4e68c0ac68c4e6aacea0c8286425042e80ca735155902258cae91d422b300b248929d05bc5854089b476315028ae84390165508902283850832020a1860e008a) c2h3Z)
 (c2h3U 0x657413874364576650758053214231264a187b032968922108a246d6e12e7a20aa5940c85d21ca4211a00b5b9452b1681259107b284365a4261060b72f4842d08461d6108da46c1cf84558ac0154b21b77046216587a340961803545ad00a088908448226044a038212812a) (c2h3N c2h3Z
 (c2h3U 0xee2ac82ac0aec8c02a02a86644846af4d702924140550018a6de144d2781063951aa5b00ccf916043126790ab58e408dd4522309080a4a030821418213006805208b) c2h3Z)))
 (c2h3U 0x437260645741657885306745134023215896a4320b1303114e1648d34a265d2222c2850da49d4c4c423450bcad811982883527608149a32e51032c946e3610a62204aa590e00946cbec054b8d2b059c1179803b7204a6589330e610902406aed745a022902e9a55c60cb2041b0aa5485943986032b410397528630a055a014c0c049408ba52038024220c1a9) (c2h3N (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0x2c680e48ceae6ca6c8a4042a8636011050c1029012ba284850849021808c07400c) c2h3Z)
 (c2h3U 0xb0c8f0cc602ea8eaac86a68242406c452c816b4e26e7ac0240ee0559c92254840bdc9b52c0141b4445b9a80346276e468144a12f66c90fc85826adcc090596138981b82315c48d449118725968a03b17f2223841105083028c24b0055a20c1a009410a) c2h3Z)
 (c2h3U 0xea4cce4acc828e04c2608a428a66902e417346ad6e2124aadc18550dad0522153c05a9c8b59034b349021a7656b002d8216c4b0088885253040a22221810608a) (c2h3N c2h3Z
 (c2h3U 0x6537465374105675600415312422389347602b1a9050152374a068ec51cd10901e4a06ad5a548453011caa38d44a8052912748635b09de02bb6108881868050844643021220c1820d00ab) c2h3Z))
 (c2h3U 0x1155d82091d818c9040d955180d50484c95e484e9ad20a79a05aa48b4519023728875b3961084247650926b48d640f08f4a069ae10ca45411f9240c24829bb1526a24423a6874951b53845012462c90af4a7c891a6c5692081d4c110b0a9b814d45a8609489b3a56012752408da1b405181060c208c03440a2034169) (c2h3N (c2h3N (c2h3N c2h3Z
 (c2h3U 0xec2402ce2ec6a6eac086848a625a0141118f060c029108a068042424423205800c) c2h3Z)
 (c2h3U 0x526267415062467013423515432681a3b7459928605c63211108b008982a02481c413002c01602b) c2h3Z)
 (c2h3U 0x2ce90f006aec2e8ca6a020482864a470c6e4972a02e76601c9690184ee5db484412cbd1db0a39c1c0a4b2735691076e290314724ce0b6cac505268c82196c5b30818d9524c1b833ca05110832a54b9678e027c8d04290287064052022814811401a10a) (c2h3N c2h3Z
 (c2h3U 0x657310736742765646450312243152a546390b1795a423881601157028a0a9204904483800e008c02b) c2h3Z)))))

set_option maxRecDepth 100000 in
private def c2h3TRRRR : E19B.Tree :=
  c2h3N c2h3TRRRRL (c2h3U 0xa10c640ca4e8eca6c2e0a6eea8c864024287356c20a84e21d2821d44d282ca44324443a89a5581488648461904327a5b10a890c3208654eb62151124ee9805509c439883c0a9d2059488630878153a4b02910c6082c12846f4b6214920582508e9d6c42922495d180aa3c0761125214a830b960f4214a429507612c1e8418a6acc4151e03b05112a0d1c05cb07a08a2541a38b0960f410da0150108507ac063022c01a0208) c2h3TRRRRR

set_option maxRecDepth 100000 in
private def c2h3TRRR : E19B.Tree :=
  c2h3N c2h3TRRRL (c2h3U 0x9732657835661438468058975743061402132175b6439a020b1940e1055362c8615f200a56182852cc2b61038adb21cd01058aa00782a9b16430af50124b0c14296615a88040e256de8901a4d008145cd3a3185598021950ab73840a92415268056cea214e1816ad048c19e429250048a93d345a04d490386149ba0570888512c4a2770f40145090a8e5a02c5d421a0c52da091833c8522a0901527a68b409a52106c293740ae1108a1a4944ee1e8028912511cb4058ba843218a935b2147060a03406514ac2f61212c640c9a42851d6c120513b28121c50d84f064a917682405b04005502d012e8621819010a062327) c2h3TRRRR

set_option maxRecDepth 100000 in
private def c2h3TRR : E19B.Tree :=
  c2h3N c2h3TRRL (c2h3U 0x43b2a3bacc3219322bb392a19001a8008a19144885b3d2a01112428910b6547a02224251220f56ca8044460a2441e952d808889144882a5b3d01110928910547ab602220c503216cf4a8044290a0642d951e808850940c83d5b2a011098281907a54b602212450320a96cf4044224a064151ead80884314084db3d2a01106428109b6547a0220c250212f56ca8044160a0425e952d80882914084aa5b3d01104928109547ab602208df8105482a460418406246) c2h3TRRR

set_option maxRecDepth 100000 in
private def c2h3TR : E19B.Tree :=
  c2h3N c2h3TRL (c2h3U 0xf14b2cce24b02cb0e504ec2a686800042a8642076cf4a92032120840ed951ea4064211081bd5b2a480c83021037a54b690190484206a96cf52032048840d51eada4064064081db3d2a480c4488103b6547a90188850206f56ca920310c2040de952da4062124081aa5b3d480c4128103547ab6901881830076cf4a92030920600ed951ea4061210c01bd5b2a480c23018037a54b690184483006a96cf52030848600d51eada4061060841db3d2a480c1481083b6547a90182842106f56ca920304c0420de952da4060920841aa5b3d480c1121083547ab69018219f021a81540c203200e306) c2h3TRR

set_option maxRecDepth 100000 in
private def c2h3T : E19B.Tree :=
  c2h3N c2h3TL (c2h3U 0x6f0cb24ceb070ac48ec2ae48032ae9304612086430eca628413401a3808425d6190e802c6210854ac3db18048c02109578463a00b1504214b316ec601228150c9da26e8001c442a1933c5cd00038842105974863a00b0e0420b5370ec601218150dc9a62e8001c282a1b13dc4d00038445437629b8a0007060a86ce57314000e0a2dd94c508268032705884bac321d0054c4410a9587b630089816212af08c740152a10429662dd8c022500a193b44dd00034881432678b9a0006909620b2e90c740151c10416a6e1d8c022300a1b934c5d0003450143627b89a0006888286ec53714000d0c050d9cae628001a143db298a104d0062e01b09758643a00a58828152b0f6c6010b006c255e118e8029540a052cc5bb18042a041327689ba00065108264cf1734000ca106c165d218e8029380a02d4dc3b180426041372698ba00064a0826c4f7134000c91104dd8a6e28001918209b395cc5000322876b5314209a00c3c02172eb0c874014710412a561ed8c020e0085cabc231d0051a8104a598b7630083408624ed1374000c6210c499e2e680018c2085acba431d0051701045a9b87630082c0862e4d3174000c5410c589ee2680018a2218bb14dc50003130431672b98a0006251530c84a620e0083848421daa6d5000860908433d5caa0010a1210687ba9540020c3e0612409404c03a705) c2h3TR

set_option maxRecDepth 100000 in
private def c2h3pre : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205141085480256),(450,1,205141085480196),(452,1,205141085478996),(456,1,205141085455956),(464,1,205141085025876),(480,1,205141077161556),(705,1,204754538423616),(706,1,204754538423556),(708,1,204754538422356),(712,1,204754538399316),(720,1,204754537969236),(736,1,204754530104916),(833,1,204726352700736),(834,1,204726352700676),(836,1,204726352699476),(840,1,204726352676436),(848,1,204726352246356),(864,1,204726344382036),(897,1,204724339434816),(898,1,204724339434756),(900,1,204724339433556),(904,1,204724339410516),(912,1,204724338980436),(928,1,204724331116116),(960,2,204724189558356),(1217,1,197538993366336),(1218,1,197538993366276),(1220,1,197538993365076),(1224,1,197538993342036),(1232,1,197538992911956),(1248,1,197538985047636),(1345,1,197510807643456),(1346,1,197510807643396),(1348,1,197510807642196),(1352,1,197510807619156),(1360,1,197510807189076),(1376,1,197510799324756),(1409,1,197508794377536),(1410,1,197508794377476),(1412,1,197508794376276),(1416,1,197508794353236),(1424,1,197508793923156),(1440,1,197508786058836),(1472,2,197508644501076),(1601,1,196995411567936),(1602,1,196995411567876),(1604,1,196995411566676),(1608,1,196995411543636),(1616,1,196995411113556),(1632,1,196995403249236),(1665,1,196993398302016),(1666,1,196993398301956),(1668,1,196993398300756),(1672,1,196993398277716),(1680,1,196993397847636),(1696,1,196993389983316),(1728,2,196993248425556),(1793,1,196957159515456),(1794,1,196957159515396),(1796,1,196957159514196),(1800,1,196957159491156),(1808,1,196957159061076),(1824,1,196957151196756),(1856,2,196957009638996),(1920,2,196954493056596),(2241,1,65597598033216),(2242,1,65597598033156),(2244,1,65597598031956),(2248,1,65597598008916),(2256,1,65597597578836),(2272,1,65597589714516),(2369,1,65569412310336),(2370,1,65569412310276),(2372,1,65569412309076),(2376,1,65569412286036),(2384,1,65569411855956),(2400,1,65569403991636),(2433,1,65567399044416),(2434,1,65567399044356),(2436,1,65567399043156),(2440,1,65567399020116),(2448,1,65567398590036),(2464,1,65567390725716),(2496,2,65567249167956),(2625,1,65054016234816),(2626,1,65054016234756),(2628,1,65054016233556),(2632,1,65054016210516),(2640,1,65054015780436),(2656,1,65054007916116),(2689,1,65052002968896),(2690,1,65052002968836),(2692,1,65052002967636),(2696,1,65052002944596),(2704,1,65052002514516),(2720,1,65051994650196),(2752,2,65051853092436),(2817,1,65015764182336),(2818,1,65015764182276),(2820,1,65015764181076),(2824,1,65015764158036),(2832,1,65015763727956),(2848,1,65015755863636),(2880,2,65015614305876),(2944,2,65013097723476),(3137,1,55776886875456),(3138,1,55776886875396),(3140,1,55776886874196),(3144,1,55776886851156),(3152,1,55776886421076),(3168,1,55776878556756),(3201,1,55774873609536),(3202,1,55774873609476),(3204,1,55774873608276),(3208,1,55774873585236),(3216,1,55774873155156),(3232,1,55774865290836),(3264,2,55774723733076),(3329,1,55738634822976),(3330,1,55738634822916),(3332,1,55738634821716),(3336,1,55738634798676),(3344,1,55738634368596),(3360,1,55738626504276),(3392,2,55738484946516),(3456,2,55735968364116),(3585,1,55094389728576),(3586,1,55094389728516),(3588,1,55094389727316),(3592,1,55094389704276),(3600,1,55094389274196),(3616,1,55094381409876),(3648,2,55094239852116),(3712,2,55091723269716),(3840,2,55047431419476)]⟩,
   ⟨[497,15],[],[(530,3,204687527728131),(532,3,204687527727171),(536,3,204687527707971),(546,3,204687522812931),(548,3,204687522811971),(552,3,204687522792771),(578,3,204687428441091),(580,3,204687428440131),(584,3,204687428420931),(642,3,204685666833411),(644,3,204685666832451),(648,3,204685666813251),(770,3,204653454578691),(772,3,204653454577731),(776,3,204653454558531),(1042,3,196441190519811),(1044,3,196441190518851),(1048,3,196441190499651),(1058,3,196441185604611),(1060,3,196441185603651),(1064,3,196441185584451),(1090,3,196441091232771),(1092,3,196441091231811),(1096,3,196441091212611),(1154,3,196439329625091),(1156,3,196439329624131),(1160,3,196439329604931),(1282,3,196407117370371),(1284,3,196407117369411),(1288,3,196407117350211),(1537,4,195827296785456),(1552,5,195827296396611),(1568,5,195827289515331),(1600,5,195827163686211),(1664,5,195824898762051),(1792,5,195784633443651),(2066,3,48007120770051),(2068,3,48007120769091),(2072,3,48007120749891),(2082,3,48007115854851),(2084,3,48007115853891),(2088,3,48007115834691),(2114,3,48007021483011),(2116,3,48007021482051),(2120,3,48007021462851),(2178,3,48005259875331),(2180,3,48005259874371),(2184,3,48005259855171),(2306,3,47973047620611),(2308,3,47973047619651),(2312,3,47973047600451),(2561,4,47393227035696),(2576,5,47393226646851),(2592,5,47393219765571),(2624,5,47393093936451),(2688,5,47390829012291),(2816,5,47350563693891),(3073,4,37085305525296),(3088,5,37085305136451),(3104,5,37085298255171),(3136,5,37085172426051),(3200,5,37082907501891),(3328,5,37042642183491)]⟩,
   ⟨[1008,15],[],[(1041,6,196441190519856),(1042,6,196441190519811),(1044,6,196441190518851),(1048,6,196441190499651),(1057,6,196441185604656),(1058,6,196441185604611),(1060,6,196441185603651),(1064,6,196441185584451),(1089,6,196441091232816),(1090,6,196441091232771),(1092,6,196441091231811),(1096,6,196441091212611),(1153,6,196439329625136),(1154,6,196439329625091),(1156,6,196439329624131),(1160,6,196439329604931),(1281,6,196407117370416),(1282,6,196407117370371),(1284,6,196407117369411),(1288,6,196407117350211),(1537,6,195827296785456),(1538,6,195827296785411),(1540,6,195827296784451),(1544,6,195827296765251),(2065,6,48007120770096),(2066,6,48007120770051),(2068,6,48007120769091),(2072,6,48007120749891),(2081,6,48007115854896),(2082,6,48007115854851),(2084,6,48007115853891),(2088,6,48007115834691),(2113,6,48007021483056),(2114,6,48007021483011),(2116,6,48007021482051),(2120,6,48007021462851),(2177,6,48005259875376),(2178,6,48005259875331),(2180,6,48005259874371),(2184,6,48005259855171),(2305,6,47973047620656),(2306,6,47973047620611),(2308,6,47973047619651),(2312,6,47973047600451),(2561,6,47393227035696),(2562,6,47393227035651),(2564,6,47393227034691),(2568,6,47393227015491),(3088,7,37085305136451),(3104,7,37085298255171),(3136,7,37085172426051),(3200,7,37082907501891),(3328,7,37042642183491),(3584,7,36333972579651)]⟩,
   ⟨[970,57,7],[],[(1042,8,196441190519811),(1058,8,196441185604611),(2066,8,48007120770051),(2082,8,48007115854851),(3074,9,37085305525251)]⟩,
   ⟨[1985,57,7],[],[]⟩,
   ⟨[1929,120,7],[],[(2065,10,48007120770096),(2081,10,48007115854896),(2113,10,48007021483056)]⟩,
   ⟨[1986,57,7],[],[(2058,11,48007121015811),(2066,11,48007120770051),(2082,11,48007115854851)]⟩,
   ⟨[3969,120,7],[],[]⟩,
   ⟨[1953,106,25,7],[],[(2113,0,135967994688801)]⟩,
   ⟨[3873,232,25,7],[],[]⟩,
   ⟨[3873,226,25,7],[],[]⟩,
   ⟨[3969,106,25,7],[],[]⟩]

set_option maxRecDepth 100000 in
private def c2h3start : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2h3T : c2h3T.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
  have hc2h3TLLLLL : c2h3TLLLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLLLR : c2h3TLLLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLLL : c2h3TLLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLLLL
    exact E19B.Tree.all_node_of hc2h3TLLLLL (by decide +kernel) hc2h3TLLLLR
  have hc2h3TLLLRL : c2h3TLLLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLLRR : c2h3TLLLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLLR : c2h3TLLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLLLR
    exact E19B.Tree.all_node_of hc2h3TLLLRL (by decide +kernel) hc2h3TLLLRR
  have hc2h3TLLL : c2h3TLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLLL
    exact E19B.Tree.all_node_of hc2h3TLLLL (by decide +kernel) hc2h3TLLLR
  have hc2h3TLLRLL : c2h3TLLRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLRLR : c2h3TLLRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLRL : c2h3TLLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLLRL
    exact E19B.Tree.all_node_of hc2h3TLLRLL (by decide +kernel) hc2h3TLLRLR
  have hc2h3TLLRRL : c2h3TLLRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLRRR : c2h3TLLRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLLRR : c2h3TLLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLLRR
    exact E19B.Tree.all_node_of hc2h3TLLRRL (by decide +kernel) hc2h3TLLRRR
  have hc2h3TLLR : c2h3TLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLLR
    exact E19B.Tree.all_node_of hc2h3TLLRL (by decide +kernel) hc2h3TLLRR
  have hc2h3TLL : c2h3TLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLL
    exact E19B.Tree.all_node_of hc2h3TLLL (by decide +kernel) hc2h3TLLR
  have hc2h3TLRLLL : c2h3TLRLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRLLR : c2h3TLRLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRLL : c2h3TLRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLRLL
    exact E19B.Tree.all_node_of hc2h3TLRLLL (by decide +kernel) hc2h3TLRLLR
  have hc2h3TLRLRL : c2h3TLRLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRLRR : c2h3TLRLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRLR : c2h3TLRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLRLR
    exact E19B.Tree.all_node_of hc2h3TLRLRL (by decide +kernel) hc2h3TLRLRR
  have hc2h3TLRL : c2h3TLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLRL
    exact E19B.Tree.all_node_of hc2h3TLRLL (by decide +kernel) hc2h3TLRLR
  have hc2h3TLRRLL : c2h3TLRRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRRLR : c2h3TLRRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRRL : c2h3TLRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLRRL
    exact E19B.Tree.all_node_of hc2h3TLRRLL (by decide +kernel) hc2h3TLRRLR
  have hc2h3TLRRRL : c2h3TLRRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRRRR : c2h3TLRRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TLRRR : c2h3TLRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLRRR
    exact E19B.Tree.all_node_of hc2h3TLRRRL (by decide +kernel) hc2h3TLRRRR
  have hc2h3TLRR : c2h3TLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLRR
    exact E19B.Tree.all_node_of hc2h3TLRRL (by decide +kernel) hc2h3TLRRR
  have hc2h3TLR : c2h3TLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TLR
    exact E19B.Tree.all_node_of hc2h3TLRL (by decide +kernel) hc2h3TLRR
  have hc2h3TL : c2h3TL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TL
    exact E19B.Tree.all_node_of hc2h3TLL (by decide +kernel) hc2h3TLR
  have hc2h3TRLLLL : c2h3TRLLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLLLR : c2h3TRLLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLLL : c2h3TRLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRLLL
    exact E19B.Tree.all_node_of hc2h3TRLLLL (by decide +kernel) hc2h3TRLLLR
  have hc2h3TRLLRL : c2h3TRLLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLLRR : c2h3TRLLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLLR : c2h3TRLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRLLR
    exact E19B.Tree.all_node_of hc2h3TRLLRL (by decide +kernel) hc2h3TRLLRR
  have hc2h3TRLL : c2h3TRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRLL
    exact E19B.Tree.all_node_of hc2h3TRLLL (by decide +kernel) hc2h3TRLLR
  have hc2h3TRLRLL : c2h3TRLRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLRLR : c2h3TRLRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLRL : c2h3TRLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRLRL
    exact E19B.Tree.all_node_of hc2h3TRLRLL (by decide +kernel) hc2h3TRLRLR
  have hc2h3TRLRRL : c2h3TRLRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLRRR : c2h3TRLRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRLRR : c2h3TRLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRLRR
    exact E19B.Tree.all_node_of hc2h3TRLRRL (by decide +kernel) hc2h3TRLRRR
  have hc2h3TRLR : c2h3TRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRLR
    exact E19B.Tree.all_node_of hc2h3TRLRL (by decide +kernel) hc2h3TRLRR
  have hc2h3TRL : c2h3TRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRL
    exact E19B.Tree.all_node_of hc2h3TRLL (by decide +kernel) hc2h3TRLR
  have hc2h3TRRLLL : c2h3TRRLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRLLR : c2h3TRRLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRLL : c2h3TRRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRRLL
    exact E19B.Tree.all_node_of hc2h3TRRLLL (by decide +kernel) hc2h3TRRLLR
  have hc2h3TRRLRL : c2h3TRRLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRLRR : c2h3TRRLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRLR : c2h3TRRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRRLR
    exact E19B.Tree.all_node_of hc2h3TRRLRL (by decide +kernel) hc2h3TRRLRR
  have hc2h3TRRL : c2h3TRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRRL
    exact E19B.Tree.all_node_of hc2h3TRRLL (by decide +kernel) hc2h3TRRLR
  have hc2h3TRRRLL : c2h3TRRRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRRLR : c2h3TRRRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRRL : c2h3TRRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRRRL
    exact E19B.Tree.all_node_of hc2h3TRRRLL (by decide +kernel) hc2h3TRRRLR
  have hc2h3TRRRRL : c2h3TRRRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRRRR : c2h3TRRRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by decide +kernel
  have hc2h3TRRRR : c2h3TRRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRRRR
    exact E19B.Tree.all_node_of hc2h3TRRRRL (by decide +kernel) hc2h3TRRRRR
  have hc2h3TRRR : c2h3TRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRRR
    exact E19B.Tree.all_node_of hc2h3TRRRL (by decide +kernel) hc2h3TRRRR
  have hc2h3TRR : c2h3TRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TRR
    exact E19B.Tree.all_node_of hc2h3TRRL (by decide +kernel) hc2h3TRRR
  have hc2h3TR : c2h3TR.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3TR
    exact E19B.Tree.all_node_of hc2h3TRL (by decide +kernel) hc2h3TRR
  have hc2h3T : c2h3T.all (E19C.rowD 12 6 4 4096 0 3 2 c2h3T) = true := by
    unfold c2h3T
    exact E19B.Tree.all_node_of hc2h3TL (by decide +kernel) hc2h3TR
  exact hc2h3T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2h3pre : c2h3pre.all (E19C.preQ 12 4 4 [4,0,12,12] c2h3pre c2h3T) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2h3start : E19C.startP 12 6 c2h3pre c2h3start = true := by
  decide +kernel


private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hA hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 4096 0 3 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun _ _ S _ => E19C.card_le_big (by norm_num) S)
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        ht)
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x0, bx0, hx0⟩ := hA
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, ne_l1_l2, ne_l1_l3, ne_l2_l3⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (L.filter fun a => x0 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx0
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx0
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx0
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have wsnd : [b, q, l1, l2, l3].Nodup := by
    simp [List.nodup_cons, ne_l1_l2, ne_l1_l3, ne_l2_l3, bl1, bl2, bl3, qb, ql1, ql2, ql3,
      Ne.symm ne_l1_l2, Ne.symm ne_l1_l3, Ne.symm ne_l2_l3, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3,
      Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm ql3]
  refine E19C.solveW (by norm_num) (by norm_num) chk_c2h3pre chk_c2h3start chk_c2h3T L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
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
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 2, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
    | 3, _ =>
      show l3.card = 3 ∧ l3 ∩ b = l1 ∩ b
      rw [il1, il3]; exact ⟨cl3, rfl⟩
