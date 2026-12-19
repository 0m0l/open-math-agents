import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1

-- Step Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H3: hypothesis H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1
-- Credit: @aren209
-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1: a complete linear
space on 12 points with a 6-point line b, all other lines of at most 4 points and one of 4
points, s = 2, no 3-point line missing b, t = 2 and u >= 5, has a proper 12-colouring of its
intersecting lines.

Proof by slice-specific E19C Braun-tree catalog (`Dset 6 2 0 2 2`) and phase-witness chain (`P = 8`).
-/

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

def unpackPre (bl : List ℕ) (jb ne x : ℕ) : Row :=
  ⟨bl, [], exts 12 jb ne x⟩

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


private def c3lN := E19B.Tree.node
private def c3lZ := E19B.Tree.leaf
private def c3lU := E19B.unpack 12 11
private def c3lPU (bl : List ℕ) := E19B.unpackPre bl 11

set_option maxRecDepth 100000 in
private def c3lTLLLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10eaace886a0cc02eac88e02a4864643897641108c089405043020c807002a00a) c3lZ)
 (c3lU 0x37567518360826424565770120414632358a9243b760a7ad00b5128476ec14f5601a1c6a42d50e9e2409bb155aa00cd2e086732b45a9018a6a10b8051f08186144824482882420260a9) (c3lN c3lZ
 (c3lU 0xc88a6ee60cc80aecc8e260a6428424bce120311081850c41232029008605400a) c3lZ))
 (c3lU 0x37584275474671127056865123650243871b2a5463088b280f7126028ac5126300c62d8a9d6421e2208995cbb042d4411416ba05142789890183c2100aa049407004dc2601280320a9) (c3lN (c3lN c3lZ
 (c3lU 0xac4cea68ec4e8aa62ec0080426a82478215c3208c04b0084828423205400e00a) c3lZ)
 (c3lU 0x5674566448503657610765430242311323b58940761ac18047c1b105060a404c04243822280b0029) c3lZ))
 (c3lU 0xd19e0950a04dd9195d618210085054cc8e616e9d8085de18c24ac5d33900bbc2984b763210a986d4071c4d0228124823c020a1060a8094069) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2ec4eaace0c48c066a8ce6a48608225441211109024a208dc6084a030603200a) c3lZ)
 (c3lU 0x317568750465046774275632022313451a94703568b2b5c4134912f646c2b684814a015d28d866da08285128b39dcc5990891ba89504736adc00f8e3210d008146443201841480980a9) c3lZ)
 (c3lU 0x4662783045376571676504545123412305b97103286497820d901489221044a4081440638017a029) (c3lN (c3lN c3lZ
 (c3lU 0x705461662657435365325204113492365b80a71c79209411160c20a0499a70044c2a024203402a) c3lZ)
 (c3lU 0xa46f0c06ea4e2d02c8ea080264c8a652051f0c28a8090264041230802601c00a) c3lZ)))
 (c3lU 0x701650546673543547665875243231120a1069328457661811405109042a089048227101820fc029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e6c8c08d0e60ca48c2e8a28642064b841303090c029208186e821408603200a) c3lZ)
 (c3lU 0x8767515036645027564837640352421132167a894b05b084238f1501202a04680448414328086029) c3lZ)
 (c3lU 0x10ac8a60ce28eaed022070aac24684064922174470acf244362d52a4c8581e05064248b15d401bc36098a4126853b098d80b181910502288286065650828802c089) (c3lN (c3lN c3lZ
 (c3lU 0x26cee08c8e62c8e0aa2ac08c644a643b190830248848226045024280d004e00a) c3lZ)
 (c3lU 0xac6ac4eee28c8c6ca248866a241885411120c028306405804282a215e00a) c3lZ))
 (c3lU 0x12a4033b2b9b02b232a98abb89a00911a3ca881955c33be8500a75b2819368040b1811048c20bc248c22811402601a049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x642e86ea8ce80ad04a08c0c464a2287e850609084504222482301c20a800e00a) c3lZ)
 (c3lU 0x9546173857314066156645700152422332b18540a769be0b010e842a1752778144094062ae591ef628420901bcb52c5d15046b45a901827b6a823cc510b03042841220619016001c0a9) c3lZ)
 (c3lU 0x67526761036744586270438530241215318b079564239fa92074832b6ce514246409a6adcd61068207031040d1aa3dd020d0a9072b56134a0e14584151b024a088866804602422140a9) (c3lN (c3lN c3lZ
 (c3lU 0x37645107864223155076602462134350186352a947c7aac170b060c2090481845423009208c02602a) c3lZ)
 (c3lU 0xa6e84ce0b0886ce4c8a224c60462a9c0101500a9088f248842430622804c00a) c3lZ))))
 (c3lU 0x7636547174815067607143560422153329103b78452a69ab00286d524e16ad3d420245892169eda52820a04ad9439b34044897263480a1b6688898674091806025144c02841280580a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec62ac8c6ae28e0eacac4a82468605441203108c0aa108444842881f202c00a) c3lZ)
 (c3lU 0x219599c50e119d495cc0d011d01448d886d68991cc6425612c2b0542390cdd5b2505a2867903b4ab44907402f1724c9564905da116448e82ac1140a145bd2c83557218904651832a799e0b580370d060ac091082822204601a0e9) (c3lN c3lZ
 (c3lU 0x644a6acc2caca4c8a22684807809421301090d40a2088468825013e0c200b) c3lZ))
 (c3lU 0x310831433c2830ab1a20c1baa9a0992015b29a49400d48b411796485302ba91c31206d36a9504f1806048de006ada563a088dd4b8a8219347f109943a10625b89121138094112051a0a409048904ce0380c9) (c3lN (c3lN c3lZ
 (c3lU 0x28ac30eaaec90086ceb220644c248a7e0d1208a041238026214410a0c808600a) c3lZ)
 (c3lU 0x208acf0ca8ac082ccaee264402846a740322098086e6845404183081140d000a) c3lZ))
 (c3lU 0x161c0d919c80d9d5118941c584850148cde9246d4980ddb6122a4394818b5bf7c20983761425b073b819240714ac28efca180c96ea501a05f3c120b559384a1abf4424342b58960177f0063103024ca0a0275440a2881280920e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe84c0c8ea2ce6cae8406c2806a46a25c052411aaa0284870049023005201c00a) c3lZ)
 (c3lU 0x76456523400387566176875201413223415704698b3abb40a38790068847204884122c021420a029) c3lZ)
 (c3lU 0x5874360647045453765470610312122356915a20837b973a0012268f0d6a529301115e4c04aa2e73d400bd841254ab4e389069742a5380b9cb0290d6c4090483062248834020c10a0a9) (c3lN (c3lN c3lZ
 (c3lU 0xe0a62acea8c8e6ce0ac802486042a4714509100ac40ba860448211206201c00a) c3lZ)
 (c3lU 0xc24caea68acec0840a6c4a686280252111810430289088e081272641804c00a) c3lZ)))
 (c3lU 0x3c3a29c33028c0a33083a3229180a1129a54a905bc18bad69098057b3214a750c2030941264cf6e1d241880ed2456a1cf9484a840d9a513b97094a691307584b7540a588140527284c4c04183042881820c9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa4e0cc8aef0206c6ac48c62842846a1841301012a0283862040c2882141e600a) c3lZ)
 (c3lU 0x376406573704825160667425504213312523b1a89047b248446c8a0f257516642a151e6ac2184ab581a28a11d84c3b59a02c20351a98b47b2c04d8096c3120a109028a05084341840a9) c3lZ)
 (c3lU 0x734107665204352756766470504321321601a8794532942e00ec34a805367281600915ce1ac2864e98128b4d93d241c9f181412803a759b93c2138032e901488485059044212400e0a9) (c3lN (c3lN c3lZ
 (c3lU 0x7650252476865045637160413145232938076251bac7081770b085070c40a809202241440a209802a) c3lZ)
 (c3lU 0x47565718504776525602231343141798a635b40c364891d300ce409088a441430422221806802a) c3lZ))
 (c3lU 0x313ab221bc1ab2a433a30812289980914902c1d230bbda01c9581b0a437674c01f809405211102c10b644a2448190049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x40eccca802aac8cc8aa622846047881209026d00a408288124dc38216000a) c3lZ)
 (c3lU 0x86710533655074637564536742042131252b86a47139bff007301088ae280c44441a214184130029) c3lZ)
 (c3lU 0x74566724676512450767330813253024186943a7210ba1608d80b1050c0c10a807684060b0054029) (c3lN (c3lN c3lZ
 (c3lU 0xb0ce8ce206ea0eac6acac4266842085301085012c04a028506185e211402c00a) c3lZ)
 (c3lU 0xed04a628caf0acc08eec0280486a265419024f6080a48220c1881060b005400a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x398993b2a11083b2a3b2822918a1cb98325a9456250c27930645b2a8c4a183803405370c4089082c4a041a28820604a) c3lZ)
 (c3lU 0x675147304754737645860325243102561a365472b189a90451601103085048b98860504482036029) (c3lN c3lZ
 (c3lU 0x10cca0c28ec86ea0a6eace06442a862581f421300c80a206024482441c207000a) c3lZ))
 (c3lU 0x20049d8da20559c14959519d1500904cc9028e1c8566e37484c33d9c8092a461908b726493a85080720a462d280af7119a221026885cd62e36c0481ab25bc0cd46c109b0231789a568d61318210c0c9ca407004622241481060e9) (c3lN (c3lN c3lZ
 (c3lU 0x658764754075837506614022131234569521ab3047c5862384f030d004c04183142881821600a402a) c3lZ)
 (c3lU 0x2b98a333ab989bb2b00229b38229098a1154bda018ac613881b23a4086795c25085e489208905803041180e008a036049) c3lZ))
 (c3lU 0x4730547685748164536067551022132345a42618b3077bae004a6032f714cf719016d24c8681a1eb302142d23b18d83cb28824a3b8967017a65098114672089043822500b008c01a0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6c0acac84ca280e6ca42862a8407901445028c08a108a084243238e0d000a) c3lZ)
 (c3lU 0x339a3a1a2b8432a028b8b433900a99219028a434b9d5dc804a14a372096b8b92093805370c18a028a04c020c10602a049) c3lZ)
 (c3lU 0x73420763560146567045782650431213224a36785b019b6e00af68c3465213695028d05896c1e66b18085aa50b141bcd91c05139b84a27697831190126d01281480a5044d01420a20a9) (c3lN (c3lN c3lZ
 (c3lU 0xa208a4c68e8a4ca8e0ce0648c0462a38050a1043018ed050430813208a04c00a) c3lZ)
 (c3lU 0x3a313022ab0ba9290318091aa09a05099343adce1d424259ba417360c3c02b82149cc02b106402822241e010605204a) c3lZ)))
 (c3lU 0x65787105724675684012165403261432370b358126a97182912806f4d7024e1c4a0124dd84aad5c581c200bd929b44b7d02c1065749823b70401dd13205088a088a46204c014402a0a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x38647057657152686742304521323414805672a39bc5490d4ab205050c40a305103022481600c402a) c3lZ)
 (c3lU 0x10428e68ea50eaec060ca8cc8086426a43e4902301482443032021215008e009) c3lZ)
 (c3lU 0x159d89521e19144e416159dc8508cd040a10c1c65ae8a3d0a12bd58841b21497055172a3b6948584008d825203181048b00818608556230069) (c3lN (c3lN c3lZ
 (c3lU 0x30138baa39a9908b239aa1082329d28ba1b05946368c0a15734602b8c6d141803409204c84a487320e009805402c04a) c3lZ)
 (c3lU 0xa02c8eecce48a8cce4202402a668a4781164d1a0c20a8050222211408a07000a) c3lZ))
 (c3lU 0x4863743675462560195760470211353247021b35469a79a4a1d0d050830642228214190122064029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3aab38b02a2a9b021901312218988951b5a2bc86300a1a25631409b8c660178ab501204a5090460849046432011804a) c3lZ)
 (c3lU 0x704653065328746845687176122533140b4567912a83bed20568caf2345077da20812dcd8a6962f8a81023d9b154ac5f1482237689b45a0bf0885c030c06085104a030229018807e0a9) c3lZ)
 (c3lU 0x10c4732206f0ac68aec8a0c4e2808a4426af68546d22144da00990695cee264c1522bd0c05b121d062a07a2103b6598a34508d08f362a075148899cc226c9869648112c9da1052b43d190a4a9035472168a3a119851481326a088844302c00a8092109) (c3lN (c3lN c3lZ
 (c3lU 0x10c80a8a2ac0ec2acae2ce2086446865a8146d11090884270025020a0a209400a) c3lZ)
 (c3lU 0x10486cee0ca408cc2c6e8aa604226a4990122109ea088706025102441a014200a) c3lZ))))
 (c3lU 0x43606024507653776146425852114330268a04b179326c640782148104ce008888124603b4142029) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x74504661376457243632151243505a9b8721436c4e941811641182c02a088844a032029007e02a) c3lZ)
 (c3lU 0x1a833a2bb130b1b8ac08319a891a013aa1d5928c34825740e089652470a31ae60c5883048a409106b8502206124062049) (c3lN c3lZ
 (c3lU 0xca808c6c6c4acc2426a2488a618a1511202c02a046404883202901c007e00b) c3lZ))
 (c3lU 0x118a15d199c14dc0d51519e0454c8c810685d4e4212da07243182c4dbb51243a0a48b0a23561798cc059a41103089014c106084e6380130069) (c3lN (c3lN c3lZ
 (c3lU 0xec24c2e6a64c802ca4086caa8427f090230148248124602501b01460c800a) c3lZ)
 (c3lU 0x55376021677652532602313444156b9805412a3c2ea099352c100ac8270045022208c06804602a) c3lZ))
 (c3lU 0xf068ec0ecc8a84ecc0ea484606a4a8263867481108e0045040a3a024801c009) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xea6ec6408ecec86a60c2e02a4c24a87c4d32101289051048224218410a02600a) c3lZ)
 (c3lU 0x576263746874714256350076041323521b80352641a7bce0d08d6a4212e7571c192420d589285ef382c45b2900c9bd5c7052b1043672985bcc093f8104282244440a22820616011c0a9) c3lZ)
 (c3lU 0x7406564583567575180674433120214329b536427a0899d4802ca608e57533c6809e4d9486c2926f1502b9a410348d4f6222a32746b51909d644324112100ae389042861881120e00a9) (c3lN (c3lN c3lZ
 (c3lU 0x10ec6aecac4e883106d20a280486a2658054091f0d00a2084281861230808a00a) c3lZ)
 (c3lU 0x23ab221b38a832193a8b1a9010a1d812c9c2353e2210a1b629a83475c401159014812030610188ae7204522c014804a) c3lZ)))
 (c3lU 0x2bb91b283232a28433ab8ba9899220091cb201539ac5b910910b34961a82574202b8073010a1018a206d250804c034049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2ea6470ea20ac4ea8c2ce80ca2866459014a6a8084283860851026021210c00a) c3lZ)
 (c3lU 0x2219d0948d9505940d59c15d80504cd0888294c6119e6d51515184c13a28dda91a298b13564027b4434087142ed2b6169c6119cc526882e2ca8c12cb1820bd5c5a51225a673982b04ae2231e830690149108244181a008c0520e9) c3lZ)
 (c3lU 0x43b23a82b39280b43ba9b31a00a192099483a35591a8cac0f0b810a326795954125857421300d0064040a28c222038049) (c3lN (c3lN c3lZ
 (c3lU 0x125643654076036262045134235109a567183b4c76213d43018a048306804243281140d008e02a) c3lZ)
 (c3lU 0x4f0ca8e4c6cc2e86aca000266248a49ec111902480a40622821218214408c00a) c3lZ))
 (c3lU 0x426778616084764350351716315025324a87204b659383b404c650a175229014a0ac251aa08c56111115aa33c98094426083567423b80a984a0472411a100aa3c8824904221500c80a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5164645045646602560321254313259b078a613c62c11b074808a86085404222301180d206402a) c3lZ)
 (c3lU 0xec20ace40906c6ad0c8ac8ea8a4626403a01411085060c2089084223e1c8009) c3lZ)
 (c3lU 0x23bc340a39ca9b3a9a02132b82b211908a149c3385d0d29258968021b7453a404a1276c8ae40354a09202a25ecc99529090c338458cad1252720c3708b1952a4a4e415d43205028a088243202c021218c0c9) (c3lN (c3lN c3lZ
 (c3lU 0xc2a20ac6cea0e284ac4e80ea86862458b920304490484262051048644838000a) c3lZ)
 (c3lU 0x2c8ea4ecc84ae0ca0aec20a86468625d0d09085043031028420a1420e802600a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x16572362053526467443215640137a48230165bc4b00da01411182c8491080a5402761280c802a) c3lZ)
 (c3lU 0x3b20b41aa022b38308bbb2a1811a892118dcd384311ad39160382647a1b59a44245b290828508066124481421140a4049) (c3lN c3lZ
 (c3lU 0x108ec10aeac2840ea8ce6826402a486d08506100aec293080c4142241060a800a) c3lZ))
 (c3lU 0x142b83232c1c30bb2022b9ab9889a0291283d431a148c46c081065873a4928b7094c4e61433691166121948dd00626e19c0558b2c81943d45a04a34097852ba689e071049022c4498082871a4a02c01240c9) (c3lN (c3lN c3lZ
 (c3lU 0xc04ae4cceca62eb0860ac628a280447a014411110228388067a440a25009200a) c3lZ)
 (c3lU 0x56247705436236586714764132415023740982135bac1e381a091028845044824182761480a8029) c3lZ))
 (c3lU 0x786389307226457166540548124503321a450b3968717a5007562e06c9124f3d0152aca00d85d5e8a01d01c0ab925cbd00858563b10a92477a017851209180d006e241814413008c0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2a0d0ce62a6c8ac28ef28846c0a4265901421091006e548222821a414211800a) c3lZ)
 (c3lU 0x1a0c0961dd96189c124545a18510c8148e54ee1928482bec6248da381942d5808462b14876950ab75084f36c81063456d601adc5808e6952df031043b2c90a55dc105258372a149b0b8408d831440a0894088271626005802a0e9) c3lZ)
 (c3lU 0x1019cd5d4c59a1d192015cdd4840550c8a6c0568990e19ee88389ad0235c94ced00b836a40291598782005486e370b2c8645064e809d51ae583102b213c04d59ccd5106892ab7145097a86148115098e6025204182902440320e9) (c3lN (c3lN c3lZ
 (c3lU 0xa6e48ecc8a0e6ac4c2ce0082644268b3d1006c1888284460212210c06803400a) c3lZ)
 (c3lU 0xace6e0c86e2ce80a88cea204a8264658034789208146025843402880a204600a) c3lZ)))
 (c3lU 0x736032075406162775651748124543203a90438721b56f32020f69432ca46de9441c2e9245588dbd190218d02bc314b751213410a7568296ea223c051410a090285048242839c0640a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x26556767624550124501426143334b926a51087c5040df1108502888a8444622c02061480b002a) c3lZ)
 (c3lU 0x70342865264651863607755451143230202948ba3175b1608d181024c0a8a08446044903780c2029) c3lZ)
 (c3lU 0x12e862b0c0d0908e6cca8ee2a40a8642472a2840cf16725a094418922dcea61341208131cc55ba437805a368905714b90e04b410da884481260234021c086070089) (c3lN (c3lN c3lZ
 (c3lU 0xa6ce8c4a244ac6cea024082ca8670c9034f8485082246041222811804600a) c3lZ)
 (c3lU 0x54356371660205465602411435320872165ab34c33109837640b0084859040a2842181420a802a) c3lZ))
 (c3lU 0x322822b232ba83c0b3b232a0919189900514db0c2a3bfd304251a9387b46794309849405280a209025804601500be049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x766363455601847275026401215343254638ab9120c6642d8215d1204e0084a8142602121060a202a) c3lZ)
 (c3lU 0x465077352730675601352346312064412364ba892175be9083211109024c1e8c0540288262190029) c3lZ)
 (c3lU 0x2876340360261475476575861035214321a69327b540a30b00352046f690d45d409e9ac108d6267f1825c920b2d1c3d0e1844910a653782a282198112e300cc028885844501120340a9) (c3lN (c3lN c3lZ
 (c3lU 0x10cce6e8640b08c4ecaa024062a828658112e9102a0498082255010c09404600a) c3lZ)
 (c3lU 0xce0ecea48a8ce24aec0c6264804826b8054212110c0f888421140b205802c00a) c3lZ))))
 (c3lU 0x582703817656176264750614413423250053468297ab69b804c6124370b48d2180ac4a9901d4e5aaa4105cd3289bc23352030625839a47b68810748132100aa108226405082820fc0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10e8ca4286c0aacf06e08c26c06a4483407208c2095c8826104882422241a000a) c3lZ)
 (c3lU 0x431ba2bac01a33a80b1c2c231082109a90ab5c1539a04ba8e085194036ab7ad518174cf12a82075a6281491ae60c286ac8c83b28218c4955680e052891b47036ace161205038d0ea108a06404902880520c9) (c3lN c3lZ
 (c3lU 0x26ea4c6e8cc8ca84a268a4207409283140d02a088c06044602501bc04600b) c3lZ))
 (c3lU 0x28647563643517607874256135012324265910843ab8fc119811103024a4e4a84142901c0070029) (c3lN (c3lN c3lZ
 (c3lU 0x90e6accaa0e3086a8cf0624648c402ba09006c109408826024883b406201a00a) c3lZ)
 (c3lU 0xacc4ae04e8aac6462c0682268c4b83d2030c094069052030824418604a00a) c3lZ))
 (c3lU 0x78146525608439654267560701334152246157a2908b7ff900b500ec92656f8f10115ce18642ae0160444b92528d833f4c02156927a0b837f502564a8285202901c01160a208c0700a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec428ec6a4ae0cc68a0ec068a824625d832050488446202421500e009c02a00a) c3lZ)
 (c3lU 0x3487560786574137063554762105124329458b3672a1ba9600e472348d161786809ed4aa58204ef1500841ac90d3b5dd625095a6073812bbc0485821090d58a023242c018206200e0a9) c3lZ)
 (c3lU 0x2195d158c210dd0a1c5e05584d094c81991e882246d672230c859428b9d34eb0c1613a49b20859c4113d012030308144a045040a36c290069) (c3lN (c3lN c3lZ
 (c3lU 0x3617527650682347646545214323014265307189bc7b9114090a1044c20a4088450245023e1c802a) c3lZ)
 (c3lU 0x8476251747563704846363102351425a0935b67842c43909083070ec482252041220a1421140a802a) c3lZ)))
 (c3lU 0xa92e210c6cef0caae82aceca4084864631620ac64952ece0d141d84ca2ea5c6c120944a35059ab778144b9a3587026748069810f888424444302241220d001e089) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1baba32909b0903a3102a130a9a18291b5c0d3a62b18150263b8a174c56283e451110889288124b040a1c002601c04a) c3lZ)
 (c3lU 0x537641656043756504570756034122312408a65b1937ad9480c4096f134a368e208da0116ea44ad143050aa3405b9cda182119a4b830625b2d007a38c0490255040a38009208c0640a9) c3lZ)
 (c3lU 0x6ea44d00ae90042e8c6cec50082a264874c720899061042826012203401a009) (c3lN (c3lN c3lZ
 (c3lU 0x6caf0a8ec0c62a0e6cce882442086a5421209180a109224da34020610c06400a) c3lZ)
 (c3lU 0xc84ae6ac04e862a0ecace06a2826485b134210848c048241c24814407002a00a) c3lZ))
 (c3lU 0x546061273285708147715648123043652279a58016b38198107356900a24f059810ec4a5161daa0a28220832994c3dc1240c6ab571243088088154072411089e262049030421208c0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xce02acce0ce6eacaca8686028424865c0129b144b008506205024c006202c00a) c3lZ)
 (c3lU 0x7548736850646750367754511043223128576b41a920c04a02804f7512ac77f8486848dd9026e301844a4bb154589ae05083572836a0914c080479414ab01489080c7002242180700a9) c3lZ)
 (c3lU 0x3a339ac032b4018ba42313aa019228990da028bd4491c8d2a8056723ab981a3611942f241090e009028c8814320212049) (c3lN (c3lN c3lZ
 (c3lU 0xcea6e0aa84e680c2cca0c048622a685653180a0890283450830409808606800a) c3lZ)
 (c3lU 0xce4a0a8cc626ace04c08c08682624a564b1050a08c083880658032008c05400a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe8c6a6828aeeec00ac8ec42a0464827481113024f0c8502902221c00a804600a) c3lZ)
 (c3lU 0x1ab3884323b14381aa392ab090291a0a1aa355898144d51710546ba103298aa2e1020c86f30b754bd89195e60840eeaa33100a81925d33c54e424510324ba687a9c4492090769028845044823c01280980c9) (c3lN c3lZ
 (c3lU 0xca402cea4cc848a8260864a6c3601093044ba485080a54248843011806800b) c3lZ))
 (c3lU 0x4756583620671758650364250314124239562730b841900242a2920e507751fc424cad9d4426a23b860b28249b9455c5e0a1239716a80458fc087c2b3009046044d028813006401c0a9) (c3lN (c3lN c3lZ
 (c3lU 0x60a4aed0eac8c6e82aa4084c2268065811301083044a0a8846045d826002c00a) c3lZ)
 (c3lU 0xc6af04e0c2eac928acec48420846a27405281052caaa1084464020612401c00a) c3lZ))
 (c3lU 0x240637546635785460167072531021342ba8907542367d7a0114eb7224860fa9411e9a2e44d081f4a810931d4284a3be44846813290ba477ca82514102301ccd27002601841300a80a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5660316375657467251305422413a671984b502c5a82584140513ac08a1098066048228c0d002a) c3lZ)
 (c3lU 0x160753657475161458566703234032412498a063512bb9b900108af7462c57170425612c0e849ae9a420a49ac3955b5cf4813495b621708b6e823403089050e942601c012404e0380a9) c3lZ)
 (c3lU 0x2573640765135765268460401052241330a1b38924579b902380d7c092085040a2141120b0046029) (c3lN (c3lN c3lZ
 (c3lU 0x8e6cc6a8c06a20ce6caee024a48642992d48081260454043040a2a025808600a) c3lZ)
 (c3lU 0xe8cc4f0a8a08ac2ca48c020846a6265c091b3044a1086080648430420a0c800a) c3lZ)))
 (c3lU 0x2650507166207454763355763142432018456a17293b7410824ad0206e936e7d900ac1a04d29d5cf2a0301a43c9528b902505641978b0327002a181160906082480a4422121dc1220a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec4ad0ca884ece2ea0700862042648b84111100ef8482243024214809805400a) c3lZ)
 (c3lU 0x783726756543691408564056403152132619a0b42837b281258056331408a88424c024408601c029) c3lZ)
 (c3lU 0x1d21d408a1500dc59591c591c410d588c8ee81619c4a627c2439caa05409341a80c72a1395864093621da41526c808124482821500c40a8069) (c3lN (c3lN c3lZ
 (c3lU 0x9040cae6ceae208c4e86c246a206a4910cc0491088886063a4c024418209400a) c3lZ)
 (c3lU 0x260846eac24cc208c4c4a82a6087c012451090129148425404ae32029000a) c3lZ))
 (c3lU 0x1322a42bb01ab1a83ab38bb10189920923ac18d123583d24814928a605b737ea30359500aa048a0620218168052026049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ad0e0ac88c826a0e0aac084224e665707090a809604884301180a405204c00a) c3lZ)
 (c3lU 0x3740268735072356474375611045162237425910b683beac02e492a216d077d54041da60c4a952fda108a14adb5039dfc21112459b6a073bf822382118f0508186445102900680340a9) c3lZ)
 (c3lU 0x2bb400a0baa3b2aa1a3abc0311a11b00940d9a352814d06c01a20568794b1a1d007409240a049408908287a205a034049) (c3lN (c3lN c3lZ
 (c3lU 0xee2cac8c40ce4c84aa40a682668380b5d1220c20b0060828210c06803600a) c3lZ)
 (c3lU 0x26ce08acd0eacea040a844a8064268350120500ae688142121981420c402600a) c3lZ))))
 (c3lU 0x63174806157485617684856524321320781564a392b6b918170a744c328ed42182e19c049528db426034a398142d0b644600315849a76269a581803405208c20a106423041480be0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa6c0e2ce2caca8e26d0e820884a6447909297060e0084282450448813002a00a) c3lZ)
 (c3lU 0x56741067425785637304746503342116202874b6951ab02a80f62529500a76094425ed0298c496ad1c052b3a101cdc5723408506972ab14ad232125d082c0890481242619010a0e00a9) (c3lN c3lZ
 (c3lU 0x8e6a86ae04cc2c2c4a62480a878414152090a0c229088903c607002c01a00b) c3lZ))
 (c3lU 0xd0b062e0ac80ae482ce4ce700248646a92d47624e10b24b0a0e6185081d6a02e1042ba311cd08449c08984536ba2178d10515a320ca80806448414212144038089) (c3lN (c3lN c3lZ
 (c3lU 0xe240a8c2eac7046cea02886c04a4269241109082d62a084884143900a403800a) c3lZ)
 (c3lU 0x52787545487876460635140615332123602871b5a9c3512588164ac10b008448285801180f008602a) c3lZ))
 (c3lU 0xc4e08a2eaacc60cea0cc64a8620488625481068e46908430380218112094009) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x860a0ccea2ca68b0708ec2ca4486025809141085030c02a8082471c1a20c800a) c3lZ)
 (c3lU 0x2b9b01cb8c3202b1aa9b233a920900a11c1534b985a2de8e00a2135986047bdac0322118104280c6d852420611202a049) c3lZ)
 (c3lU 0x11d955c098e19015520dd059c4c900c496159ccae406a7d40c3b515ca80a435b4549a07435b82168e8394f22ac708173d10611c0acd6462a76a0654812dbb40a4b108ab93251087469b203994108500aa046d250842432004c0e9) (c3lN (c3lN c3lZ
 (c3lU 0xce2ca0e8c60aa8e6ce30260448a26499014370c0a2088448838221810c04a00a) c3lZ)
 (c3lU 0x3a8123b120ab2932b298b02190a1dd0bb42a01961d8c043825a01697c3f141805409202d32a4068030c0c60a805804a) c3lZ)))
 (c3lU 0x61475408745607386237564202321531497638a405126d820b533088c08a108c244422410c094029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec4a020cc86ca8c0aea4e862a6404298095010a0c0289084463c38014a08600a) c3lZ)
 (c3lU 0x322b0abb9aabb323840b0aa98901221900995bcaa345b010c340615a8b92b6209981140b18096c6204142c0206052049) c3lZ)
 (c3lU 0xce8ed086d20ce6a2aa08c90e204a4662528e05034a6d2c1422906d64c21899899115cba52b0c035f1322a304187b6996c215805533208c089408a010c0d8086089) (c3lN (c3lN c3lZ
 (c3lU 0xb0e8c640ce2c846ace08c2064a42a87428f148c08224422881820b006400e00a) c3lZ)
 (c3lU 0xae2c2c68a26c0e8d0acea60248a486590162d052c40a1080a1060c40a209800a) c3lZ))
 (c3lU 0x656717407031654486415753023345221a6074b1389586a43068c36e1134b0d0830dc055aae4921988c01c33dc90aa4321091695a4b0728862071995241022c40a086804061280ca0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x32b22839aa2303928b0128a1b0991388322cdd46341816b9a3124870c6a06388f621050d4083049024421812811404a) c3lZ)
 (c3lU 0xc20640e8ceca0a8acec8a48ca864224078034051110c0a1848242836608c009) c3lZ)
 (c3lU 0x168539765840507646273426032431521508719634aba6c8c0e0a90c336474d50c0de51840aea29a2111ba4b0815c5534421a72108b6954a544613590a0c106025044882841820360a9) (c3lN (c3lN c3lZ
 (c3lU 0x6ac0ef0864ac0caecc4822840a62487c03205108be080c21811409204a02600a) c3lZ)
 (c3lU 0x2c0ae20c4eacce8a2a04884a6640863901241025018c408827b020c10606a00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x128b2b9a33a388119301b2128a9a25b8849a954624448097b83526a1c46885b6140901468051242420e1880c205804a) c3lZ)
 (c3lU 0x29bbb312c3b32c2182b20a10009a10a995ac48091d23d28c0130a97862145a790237190c4c04a40980828282142034049) (c3lN c3lZ
 (c3lU 0xe2c0ac8e6eca868c08aac486a202645c010430289028d076440a2120a201c00a) c3lZ))
 (c3lU 0x1a594c49dc941054e051d019c0c850c996269885d4c122b31430922cb9d45c3262076b2a0453898aac101290a5562ed1510a1a8a0051ed4e27a110b94da45301c44421150b32a74968a6651aa940501252230419014803400e0e9) (c3lN (c3lN c3lZ
 (c3lU 0x46c0acecc8aea8602ea4c2a80468643909241024e9486052044220a18203200a) c3lZ)
 (c3lU 0x635467067455732140754606103523412792318b645ac1d019823744c808142301280d008c04a029) c3lZ))
 (c3lU 0x65787015456543740652073404131622313462a8570977a44412f16a94246f1080ec5d28ca0195e50293b455a98210bc9046408623a597b790027b15409082c808684302c010a0520a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2a1b0939b12bb0312280b211aa09ac33980d124e2b94020536178b49c5d20594ae208145044d02121300a208c06404a) c3lZ)
 (c3lU 0xe2b0cb0ec80a610ea2ceac82046288446906ae025752d5c548164c6ac919ede0a8231c5cd083adbb112b3867a94251b740a5873600c8052824818214409800e089) c3lZ)
 (c3lU 0x3239b21a832c0ac133a3833210a821990ac310da183d4c8805b5316a0874298a4a30294c164b2f288904e0596ea409261108d18bb1022dc4b90517651a9b480298802bc012250c095670040c2902481880c9) (c3lN (c3lN c3lZ
 (c3lU 0x40cae8ee8ca4ec8066a822620846ca5285102c20b5880644241422209202c00a) c3lZ)
 (c3lU 0x1327874605846585376715642313024802715349abc3ba21441109084c108825a040c35628802a02a) c3lZ)))
 (c3lU 0x874664025056485130377467301322451347ab2956106eaa088b425726ec0dd103100a9ae24dc5b998205b0c4d229936b11437462b01a986de0a941114ecc08225202822501900340a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe084ca48aece6a6ec8e022660842ca5415022c409b88065022c022421204c00a) c3lZ)
 (c3lU 0x32c3ab90231a33380abaab14209901920cda42b190b8589132371502946abb10027805283049030d528a048442810c049) c3lZ)
 (c3lU 0x34a9c380a11bb323a282bb13128a10198985122bc30dc5f84810b6842579a82b083104c02b808146104ec242118032049) (c3lN (c3lN c3lZ
 (c3lU 0xea02ccae24c88e60a4a6c86404ac269221085050cb2a0490860854430200e00a) c3lZ)
 (c3lU 0x704ec0a20ea8cb0cce864826a402487c010429108888247864382501480e000a) c3lZ))
 (c3lU 0x39a82a332a3a83c18bb232a092118990058d3ac4a1b3f7304271a5349b6878c309849405220a809025804601500be049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa6ec8c6aceeca0e8c0aa20846862245cc5102b008186082822501a804a03400a) c3lZ)
 (c3lU 0x765043645768577035743616123152042ba617380295beb80204296cb52e77d2026ea50da1c14af8860bcc21009dab5f3045498a06b5312be401b1290c0d00a8083080c6664903100a9) c3lZ)
 (c3lU 0x766310734054767175260765203542134b54a1890372a188a1484cb2702f7439122945adc0d26289120a93020db9d4cfd0702579368140aa2209380338d030c0494062045804602a0a9) (c3lN (c3lN c3lZ
 (c3lU 0xf0a6c8a24e04e26cc208a2408ca6847125082c4ea107004a02281c011809400a) c3lZ)
 (c3lU 0x80c46e0a4cc26e0c8acea2a686840438a150084881248246041432e2c015000a) c3lZ))))
 (c3lU 0x61736857107364547615864002534223156942a0387b6743409166ec4b220d102c2e4e28559c91ac050a513c9b02dc3560899401a38275b6a0107d89022a0485062044429020a03c0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe0eca24ca0e84e826cae68206468ca582161118eb008444a04422c015003800a) c3lZ)
 (c3lU 0x15d91e10415921c14d949948c80d88504e95ee4c491a2b1246193248528dbd614893865041a7b2abc9024cb30876e3557102441a151ceae6b01208b1cd42592855d089157a68430b2abe09350124ee008848604343201c00a80e9) (c3lN c3lZ
 (c3lU 0x8c4a46082ccac462a0624ac88740d281172c40a029848287004a021409800b) c3lZ))
 (c3lU 0x24033c122b2b8ab81a3129b319009a0a901b2b9248c5442608207b86a9351914c078096011b28c054042821c06404a049) (c3lN (c3lN c3lZ
 (c3lU 0xe6ca8110c4cac4e6820a842068a642d045028e4a8145104a032029018603200a) c3lZ)
 (c3lU 0xcaea8ceec0c288cb0a6600682a24645e151210488425404a83082c008607000a) c3lZ))
 (c3lU 0x84ceace8caf0690612e42cca26a4642092f670048ac2ffa5024e8842d1a1dfc2a034285594a18bbc36040917ba85627f8680f26c2a48156ebcc91e108e85642dd8991400bb159aa53fa2605a12839b6707ca2c1c1114100a8608065022221bc052109) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x686cc8a4ec8aa82a0a4c2086247805403209180d38a806042620cc09200a) c3lZ)
 (c3lU 0x303a0c031a3228bb43a09aab299102099205449ab8b15ab8649318b507462b9108946f2ca961056f20900c9194662dedf9423c00d91cb22ddf0c45a23068b419b9e0c9601111022c80a1e9204702a01440c9) c3lZ)
 (c3lU 0x1602856484537706276374854532310213720816ab459ad111628071344cb3a922100ede194a6a7685804b5c239a8d4bf0a419b40a567329e0131805241089022c40a287864180d00a9) (c3lN (c3lN c3lZ
 (c3lU 0x80ecae8b0ce6ac80ce86226404248a7841405022e9280c5283400c80a407000a) c3lZ)
 (c3lU 0x80e2c6ecc8caa68eca1086a40248247421103018cca9046043082321a015000a) c3lZ)))
 (c3lU 0x23b39b2288433100b29ab03900919221a8b829b4da54375a80b85a6207143733421a470989206104c02a011410a02c049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeca40c24900c8aeaceec62068a246491030f8c8081280c61454032020a18400a) c3lZ)
 (c3lU 0x194d141da09c41558dd1090e0508d8814560864ed029e51b06380dca931c559d608297450638ba994c0b0d2e620956b6710601ee24e8509acda060d58394ab1a58820c518736042baab0119b014050490226205802d61240a80e9) c3lZ)
 (c3lU 0x105764756656745564634073342213012402a65139b794b20588111100ab0082c6205c62500b0029) (c3lN (c3lN c3lZ
 (c3lU 0x57267051672266546441330125438b20794135ac704a1501225048e0093a8c044634028209402a) c3lZ)
 (c3lU 0xa60c90c04aeccae4e06e2284206468b45120500aa809364a02602181880c400a) c3lZ))
 (c3lU 0x11608d91c5d41c1858e5d509019490cc4929ac0c61e4a07b088141a5b8cad40e21538296ab071481a428523566ca08f03081565c62c818d2040a23830a1dca9440b1144a90812736b81402b959404a046405802121240c60b00e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca4e8aec2e0e8cc80c8aa628044a6274411a100aad882470048210c04603200a) c3lZ)
 (c3lU 0x686276357670504654733651304541122395874120a6bfe815077452ec20b7f424a46ca8d1d816ff04549bda2b0d016000468641970b3a2c0201d881647108c08a209024b01c002a0a9) c3lZ)
 (c3lU 0x2b2021b43a93301b943a302898900921a949c385a8a55160549547a2031b889a03d209191060ec482250841210604a049) (c3lN (c3lN c3lZ
 (c3lU 0xece860ac0ac46eca2c80408428426a78e3109014d04a1062024820611209800a) c3lZ)
 (c3lU 0xe8c6f0caa2ceca400ca8602a4468269a9540b1208227004a018214411807000a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x38aa13b2313b1b301a82198aa90a22bd944b500e2518837a185b0246c48119d07091048a206884302421e005402a04a) c3lZ)
 (c3lU 0x3b132a43a1b432a31c1382a08aa1918900591d3c4b2a531824796014b328aa9884ad1522096a474d10926101e948d86a4a02a118ba85b44d4b205761b54a3290a9404b811501221006c20b006442821bc0c9) (c3lN c3lZ
 (c3lU 0xeca2ec4c86a6c62a8c46c68240240a9901205023018cac54038025211410a00a) c3lZ))
 (c3lU 0x75026547675763040653175204134122374620895a1b8c6830d0336ea74091dd032a4e142dc8523b02c493b5d018a2c7204a0a9625873418ea059713089064c40a048822281c010c0a9) (c3lN (c3lN c3lZ
 (c3lU 0x3a92a433c031ba8b3a31b1a008a1912a5184ad8b9362a68278560923a14c5ad03809441236ac041830819016008a04c04a) c3lZ)
 (c3lU 0x10bab23b0ac2abb2132bb3800198a121094a09d5bab461680924931ba5786c2d00d9e081860651044828823005402a049) c3lZ))
 (c3lU 0x7656541325872675364750603421041325a9760123b47b78054490af672c0f7d80596c48128de5e7a0944ab389d2013c8411789352a60b17bc813501221091042bc844443821400e0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2a6c8e40c84e2ca2640864ca82a74370c0e0098486081850824c14208a00a) c3lZ)
 (c3lU 0xea0c6826c826c6c290cf0e0a42044aa870a97424cf26d0430d6610c06ac9ee98615cbab1885425d2083b796513a084ba4087803064e1c5202c01480b005202a089) c3lZ)
 (c3lU 0x67475623742586104604576310431253252b348910a69b711188326cc08830610520484188052029) (c3lN (c3lN c3lZ
 (c3lU 0xae46ce288e0c6eca40e8a08462a246daa5140c0249046025018a11404c03800a) c3lZ)
 (c3lU 0xac46ce08ae4ec8ac6ea2824602a847805481203120ab894250841206400e00a) c3lZ)))
 (c3lU 0x4091b383c2b28339432309a2aa018a11185d0993a2b4b9789087a6b35190472d02a54026ed168ae4e05100649cd6a2dc5c08b42a0c9059bb950b0a50367428b972802b841280cb4b0064250821810604c0c9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x30a3013931b23b299292a19820a893c2d20dcb1e2a206489a673251bc5008d8c1403111028d00a366404a038014a04a) c3lZ)
 (c3lU 0x560164270378374485370645413206251598a1426703b218087148d624b2162d8226d6858dd202c7a2415324d8c2b9d8a444a460379b128ad0883421281043014b6460258044803a0a9) c3lZ)
 (c3lU 0x39b431242c33990b23ab02c2081aa11908c23a9905d4c2183067b0532a9849301e1a8150ec40910610222092058034049) (c3lN (c3lN c3lZ
 (c3lU 0x1765646237354061513246014325018942a5b76c6e4c1841509091022e169a024808a06403802a) c3lZ)
 (c3lU 0x32b0112a10232b28bb081a9a18a1581c523b094e1b422742a380b915c38225803595060a109088a06022c814203a04a) c3lZ))
 (c3lU 0x2b9b02328a323abb88421ab28110991b21a0dc853b12bfb20c415976b20a87a209922f050a80948814520482444112049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xaca8e40ca6c6ac280a68242c4609805441203038d10a2084240a3cc0a200a) c3lZ)
 (c3lU 0x3232a04b2bc02439b093abab0a919900a14d09a5833c5470f0654023ba178bf40c982944128111088484270e490250049) c3lZ)
 (c3lU 0x756188764536400352675567342024113736582a9104a1b043405181028cb2a4080c30a0c4058029) (c3lN (c3lN c3lZ
 (c3lU 0x6e8cce282a8ce0a0c286c08a6a44427e491050229028144242121c008e03800a) c3lZ)
 (c3lU 0xcae66acec8a2ae0c06c90248840a625815481102a809406661841300c801a00a) c3lZ))))
 (c3lU 0x472567346526010864634570011323452275108463ba6c2380042ac8f7506ce45040acc662959daf0701bc902a58b43630c88614b923a75666095ca9006a5090250422406204c01a0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8ceaa0ec8c06e2a88c0c620462a468580325cc04a204e041228219014212800a) c3lZ)
 (c3lU 0x4339bab0b202b402a14921bb101a10a989d20310cc3dcc649102164ab3597aee90290ca2f726555cd04466c9cd5022aac102d2ca4180bd9572091145b72a6803ace02b501256e008c080c4a42881901480c9) (c3lN c3lZ
 (c3lU 0xe28664caeca0ca8c864024a28788120314102cf308464824481880e001a00b) c3lZ))
 (c3lU 0x357650716487606347272454402321153a09547b18238bcd0188117884280c6084903060c40a2029) (c3lN (c3lN c3lZ
 (c3lU 0x4eeacaa6eac6802a8c06c8224847b83411060c2085050c4c024823404600a) c3lZ)
 (c3lU 0xac86308e4aac4010aca6e04c8264629a8b110d008506144482601a014210c00a) c3lZ))
 (c3lU 0x27675075344658325806457116341022312ab54783607d00a560510308903098085e4282c0160029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec6a6ca8ccac4c0e2828448206a7889205140a2291070047c2c01a010600a) c3lZ)
 (c3lU 0x764035407283671256475674125340213739865ba024bd9300d208eb063657ae211525c4ea0ac2e124834c2883959d5c90c47a35108426bbc6129c81030a4080a62055628220c0e00a9) c3lZ)
 (c3lU 0x65347567862703105642765122143403981742b3a509f184150328c46a0f3ce4819ca0d406d26508b020092cc59b54c11225329b7180469cc0e1125082c04a0898083062055a08c0a9) (c3lN (c3lN c3lZ
 (c3lU 0x8ac06ea4ecc2ce490ca0a24680486a38c10148248127864482601500b002a00a) c3lZ)
 (c3lU 0xecc02a8c2ea4ee44c260a48a6629881267018c288146804123081b00c800a) c3lZ)))
 (c3lU 0x3398a423b2aa03ba322a9a3290919900c4dd038a29b37ed009ba24605387727601121090c409028284824243cc232049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x657137536724046622243145035197a14850623c59181c21205042b0081280c6d85041300a602a) c3lZ)
 (c3lU 0x3527606716258176643075711402243534a37105869bb5b4406b4410d632f6ba80548de2a50186ae9144831d5a9420da3222271a605834bb24423815028f888422302061240e00920a9) c3lZ)
 (c3lU 0x68f04d00a868304ee6cb0ac2c46a08256f40927024acf28c086d21cea54192d12535c8811a43cae62434179a0528b95a45189130092068050423e1881420c4089) (c3lN (c3lN c3lZ
 (c3lU 0xaec086a86c8ecc0ace2ea420664284b82120cd8a4442a024215012409403800a) c3lZ)
 (c3lU 0xc8e08ce860a68cd0e2ac80a24a264659554090a2c80a0270044222408c01a00a) c3lZ))
 (c3lU 0x602743657861463675042745543112302462913ba8578430821633446ea910a108609426d0e99e0c8a09ba5482c135c11103b1406a23759852047809211105060c84b0064053a0c80a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca8c6e2a8e8ca8ce0a6c264a82406540b121084c20a028448187d020c06200a) c3lZ)
 (c3lU 0x4753865863072363787641500145224313480a651b72c0f810d1627214e8580b012de884210d6704e00b3da1a84510dfd8061402385ab69c010073e0c8461044242811410a0920580a9) c3lZ)
 (c3lU 0x754681255461903507168247312026354243908ab675a5d2403174e08a46d4b46809868e62dd1695892130d1cdc23ad2b12286a07921453a541c188140d102c726801241180a80940a9) (c3lN (c3lN c3lZ
 (c3lU 0xb04ecae860ace2aec06aa28640482c782514108880a6c652041830823011400a) c3lZ)
 (c3lU 0xc8c468ae008ae2c46eaec04a6224c6994d421090a208826183020a805203400a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x7238646567576061073454150331242432b60a5719c4b3034210c100cd5480a68023818809202602a) c3lZ)
 (c3lU 0x675643708376465205725413053241261846103a52b7a50415020eca5568748c8269645cd1ae0aa184602cb89a35c154304cb5810967234a8401ba7110308490488278044820602c0a9) (c3lN c3lZ
 (c3lU 0x40ceac2ec86c00a46ecca826084462b501285018c368884483021441280e000a) c3lZ))
 (c3lU 0x65747624257387074461630530451321239620ba81548b884450ce6973403104418eadc416520a2b819012c8b5c239c580168059b3a762187400f803594b008a08186204482c21220a9) (c3lN (c3lN c3lZ
 (c3lU 0xe48a0c48acec06ace026e260a268449245082da485080a61028811806201600a) c3lZ)
 (c3lU 0x392a20299b2ba88a319332aa008b102195a085433992e104601945b086237c228834ad042c10a04908312248144070049) c3lZ))
 (c3lU 0x74563215756060573273460601434221514a609527b87b0a04f56104b2826f5128081a62ac5cd5e1a10d2b84b1a40dbd74122630194b75a7ac823c9926110270044428212811400e0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x216474526507645830764316450322141692a3b705c5ea51809441221103014ca638020a14413802a) c3lZ)
 (c3lU 0x18a11cd8c19e1589055d49c18051504cca8cae52145c2dc0e02cb184255895761923028a49175bb8a32028ad456730172060a4e81e06d196bc899344a0951d83dc709239671540a8bb8c115d492130848908224a00c203800e0e9) c3lZ)
 (c3lU 0x6974756307856035741361761022524431b83650a49799b0a1a0555288260818812409406800e029) (c3lN (c3lN c3lZ
 (c3lU 0xc84e2ae80ca690e08cae40a6c248463c35241102a029805083042a021804e00a) c3lZ)
 (c3lU 0x6acec2ac0ea2caa6e2ac8246484087601107090c02b0084442427a1a008c00a) c3lZ)))
 (c3lU 0x364854674605671781510467152233204a90437821b56f920252f007682acded44249c22cc5159bd99029883b4d41237212135170968a246e4223c051210c090285048242839c0640a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6175405577253655362306142143698a4273b15c53083849410fa080640a2181120d406202c02a) c3lZ)
 (c3lU 0x704365476755463774864061521023312507a4b13268b1c04d409241034e868284603081c0112029) c3lZ)
 (c3lU 0x63785674287425661503068501234143225790468a1b85204db850508185084904262282120c2029) (c3lN (c3lN c3lZ
 (c3lU 0x28ec2ea0ecac50ac2870e408c6642a9821386e0081280c51048825803402a00a) c3lZ)
 (c3lU 0x433a9303a13299b09380a1892aa1cd391da80a461c1a00a2b6759813c2e2434cd221012e0098287042229012411804a) c3lZ))
 (c3lU 0x2a42bb13b0083a31aba32ba3082191928d988453b4a2bc1a4093a52b46871801405b0107ac408826085101a014408c049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8ce4c0cec28caa686020a864624b86129ac08b0081462058040614c12200a) c3lZ)
 (c3lU 0x86462576057547105036326403435112251283a6740bbe624506e4d72a8217d8418d6c825a91e2fa031251b94b0da85f70435876023b194bea055d2528101881249044a3102221880a9) c3lZ)
 (c3lU 0x436062157676745736540425214312306b412987a53a37420685734ce2a14511424409d1acd6a8e10882c4dd0a1b1503058541062973aba140338051110c2d00a0281868045036c0a9) (c3lN (c3lN c3lZ
 (c3lU 0x68cc620eca6046ac8c04aa2828478f150500ae0080648232824421208c00a) c3lZ)
 (c3lU 0x8cac60eca628aeaec0c90406824264b809783024a108624444181500b001600a) c3lZ))))
 (c3lU 0x329b4213ba2ba02383329b8a899228091d38094a5b1ab5f49465ba3029841668909046a08ed536d710529459ecd0a01af04a32d8a03d499338064ab4926817306ba069843501221084c8061e1901440a20c9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3231031a2899102b331900aaa18a392501cc30ae25510a04931b8527c4e3098094312c6d0281444815012409802a04a) c3lZ)
 (c3lU 0x74356761673526073654785125434201841a6097523ad0429a2100cc809028186104421f408a029) (c3lN c3lZ
 (c3lU 0x284cac664c0ca8406846caa22954b090c80a129048604143202c403802600b) c3lZ))
 (c3lU 0x3912032b9ab323b1842ba38aa0189a90958b242bc901c4304301b359728a690204740532b050c129045804482c0034049) (c3lN (c3lN c3lZ
 (c3lU 0x8cac0e26cf06b0c2e80ca60a48482659016c9030a208425043101a209401a00a) c3lZ)
 (c3lU 0x80ae2ca648c80c0ace86464c0226a4930109102293c8426a044441224818200a) c3lZ))
 (c3lU 0x64757364164736565360773013252021420b79a831647d20398134090a0a209047d020a08c064029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xceae0e28cca08a0ca6c8660a482624582170d042a109408884c043218206400a) c3lZ)
 (c3lU 0x7254507263656847817650651043123248a7642501b3bc89038090e6c8085061244822819010c029) c3lZ)
 (c3lU 0x39324230298cb8ab418903aa1a8901b211438dca2b504f24414b7639821059e2823121089046a0471a4844602a00d0049) (c3lN (c3lN c3lZ
 (c3lU 0x26265762670576541451434033129321b47568ac7a207803415301048c409ac42229026015202a) c3lZ)
 (c3lU 0xea480c28aeca4ceac42604a68629183044e269508885084c029006801c00a) c3lZ)))
 (c3lU 0xcb06eac0a306eacac2c8e0a820488466494112562ce6ed68268c92422dc59bdd043d0adc2311cb8ba01743590a28b6705013a8116cc408307002222180c2094089) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3921389aa3ab301882c0b01a2b09121ba2dc4d0118e2445425a387641b0c564a9c472211089106103822481240d001a04a) c3lZ)
 (c3lU 0x3382a1a401abb2bb2338b2a29089019923b1218d02c5da4411392a5806b41b3a22303100ee008845d2428304248064049) c3lZ)
 (c3lU 0x23ab31c3b292838c02391a2b109809a292a0dbc9d4134a812858914b6037a6a821ba010c9006d6241438022410c0b0049) (c3lN (c3lN c3lZ
 (c3lU 0xea8c8c0cec628a80ce6ac044662842b939082c048424a04484123402260d000a) c3lZ)
 (c3lU 0xca8e0a86ee468a4820ce4262860c4b8056031208c083080a55c4a028822400a) c3lZ))
 (c3lU 0x7632467102156843017465765413202538a6534972b183b4808f34656ad01081882a2d1440d9e60b30245318a294d841a260b3568174a0283e489a0114100e8848227342481820520a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe6ca8e06ca8e460ca2eae02c428a86585d3010a0d0042a28820614212409200a) c3lZ)
 (c3lU 0xe2a086a4eacec08d086c4aea46c084623281043018e1684850822816408a009) c3lZ)
 (c3lU 0xb0486aecc92e20aa8e06eac40c2486642c76a28f120512e606ca52820dd468ea811420533cad8d17501a0346b8927191c323879084d806084244121440c200e089) (c3lN (c3lN c3lZ
 (c3lU 0x8a64ca0e82e0aecec86a402264c48a7479006d80a1082460234010a0c208c00a) c3lZ)
 (c3lU 0xec4aa86c2cc6a10cee80e084a8626439a3204e005044604123400c404a03c00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc20cf0ca8a8e2106c2ecaa846082645811441209006d8aa206143401240d000a) c3lZ)
 (c3lU 0xd08682accaaec8c0e708ea4004626a4831652c206e8b54e11a8ae584c1d16a9a23321cc5892d05450c26ba20134859aa8183971402a027084904242a0214046089) (c3lN c3lZ
 (c3lU 0xcacc204accee8a8846a2048267901441205091028aca83462058441216000b) c3lZ))
 (c3lU 0x56956483714684701563657003415222389017a2b5648f67007485162ac0f1b068169024acdda2440c45cd201b42894851841452968b03790e20baa5409012c428184901060680540a9) (c3lN (c3lN c3lZ
 (c3lU 0x4208ecb08c4ce6a0a88f08ac6022465501203085028e6498041a1060c20b000a) c3lZ)
 (c3lU 0x10ceea4c8204c8ea086aca0c2a864625c8b221150b008306102421220a401c00a) c3lZ))
 (c3lU 0x33c1382b32838aba1ab11b2280a18a119138d244adb03f2222261a9487b037e241417068a2c4f4edc45848eea56011df80891a855c3c8a33ee1062809a4653b17de02d987409210e008704222421480980c9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5637431720605465222016435314405a96371b8c55211d0106eaa08126044884303021180d002a) c3lZ)
 (c3lU 0x657564867413547016753407143232062ba321965748b80940f5256b026c97702c0820e9d59246ed8515c1d2c80a3b5d0094619ba850374b7410da094210c1006c048a07922240580a9) c3lZ)
 (c3lU 0x2429b3b983318aa1a0433c2b0929011a0db1a2bc940d4dfa244b7512908369bc04d905202c028186b41c011208a062049) (c3lN (c3lN c3lZ
 (c3lU 0xe4ceac40caec260a6e88aa02268846590149d242c20a088c070014807002600a) c3lZ)
 (c3lU 0x20c8c70c2ea2e60ae8acca48604642930109104500aa789024c042428618800a) c3lZ)))
 (c3lU 0x1cd1404819d50919c56604d95848d50c8092e85d58c21c1c4205b94a8a4353a7484265b9704a1874c708a536e09502ce94e055a06c25e90dd218258bc9453229b9b2841084a567b39742309881451220c04a408122901140ee0e9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x65035767541660245324101334523450b8176a2c54911e011210188ea50645038024421203402a) c3lZ)
 (c3lU 0x745086578623512750463065312014342a8536b09124af1202e260550c8b765854015d1aae4c4ac88a25a3935289c8597112348517960b2b2a223481129014f5088440c10609204a0a9) c3lZ)
 (c3lU 0x392324028b328319ab2903ab80990a11a2d5bc8931c049f5023b580a624196b485533300cc2080a6c0406184098068049) (c3lN (c3lN c3lZ
 (c3lU 0x60c8c4c2e4e6a06aece908a420a428742110305100cc9684838026214413000a) c3lZ)
 (c3lU 0x3339aa3132103012988121a8a98a518cb2b940261c02954916b3a280c3402be831450309208485184242140e008c04a) c3lZ))
 (c3lU 0x2eac70ac8e0a90848e062ecc6c840a2470d28f6a5406ffa209ed6084e5829c513139c050a935cbde0a2715b4809a3675a0e5601083051028d3284838821400e089) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xaf0cc4ea6ca62c480e00c0288a42665f0300c8284444182841e011404a03200a) c3lZ)
 (c3lU 0x75437864265340105753637163510224865ba910237bf380366eb411242d7d1046dcd42a6049afa2048a9bd312044dfc04913576a42809bf806313108504888884470e4a02501c00a9) c3lZ)
 (c3lU 0x465038657534761064575687213023124a1396542b07a14033841099006f144a044824210a064029) (c3lN (c3lN c3lZ
 (c3lU 0xacc88eec08a6e0e26ac8c642804a265901405229042a9684864051040a1a000a) c3lZ)
 (c3lU 0xca0c6a12d0a62ee4cc8e4862442a087803409241030b0081c6045d228822200a) c3lZ))))
 (c3lU 0x72060635756176764506425314324230175a8421b93665248980b50128098081460243036c0d0029) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa8ce0cacec6e0248a6a4c62442806a98112050a0e0092284859c44234028200a) c3lZ)
 (c3lU 0x61065844737453624256607845233210113527ba4689b070c15068b60e52d5f01a028ade0d8516b5830bc52d84a09b57804c16279a408b5abc08b821409203014c0291084c7a40320a9) (c3lN c3lZ
 (c3lU 0x624acacac80a68cc8a468202658034052410b0c80a2085456a38021820600b) c3lZ))
 (c3lU 0xad2802e50e506c620eac8ace62a8844074c436ea681324e6428a104ddae4237cc04b0bc15185a4168902684795ba138aa321802d40a108286044a024219e064089) (c3lN (c3lN c3lZ
 (c3lU 0xacc04c82c8c0ac4a4a208a8664639014e5208e0089082250838225001e00a) c3lZ)
 (c3lU 0x3a321ba9b32920a02ba83109189a0b01c93c5d261a04a152b046793ac3608d9016a304884683850845034012411204a) c3lZ))
 (c3lU 0x65836587840376471026765310524134216432987b5a7c5049831686a0898084454026010a052029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2467576540460654160324215313935876ba120c62701c2d202a409104922a021418814607002a) c3lZ)
 (c3lU 0x140868657634565310176745273043221ab038574962bd1060368eb52c7016de0614921c2685aee78684b83520c12dde9070ab218540396bde0a590108300ce2a8505404902441160a9) c3lZ)
 (c3lU 0x657253864757650601735624143203412067ba1345299fe0c20c926b162e53f8144d0296dca25a7e814933cc229d0dcfc01395124a6783b9f6017831441281104f0a84419008c0680a9) (c3lN (c3lN c3lZ
 (c3lU 0xce20acac6e0e8ca8e2c6e86402a48652410a1006c6ca8291070041214209800a) c3lZ)
 (c3lU 0x2e4cc4824c280c0aac0a6a68428790f0908607004844424382c822421200a) c3lZ)))
 (c3lU 0x726310476677645457352604541320231270b985431673e911c012090328888246d4502320148029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe030c8ec906cae02ca8eca48624a605881501241030e2084845040639a0a400a) c3lZ)
 (c3lU 0x630547810276542730667564125430213ba025748369b1fc01068d44a036f5a6c00e2c19451caacfd081bd202dc30cdb3620b16879a2403b58521181042a8090882449e3042681500a9) c3lZ)
 (c3lU 0x1d9961589cd515cc185600990c1104848e49cee145829940c880ac353925cb3e131580b71264a397e26028d0764ae152f8484a698d62c51e58832081a5ab9434cbd061a013b268945978063803555208c20a9090840a0a40380e9) (c3lN (c3lN c3lZ
 (c3lU 0xe0cc48cc8ca6a62c80624a2a804781128104500ad04a408224f831222400a) c3lZ)
 (c3lU 0xa2e408a8ac0f0c8e2c84cc68426406ba01405109050c4881248236628803800a) c3lZ))
 (c3lU 0x47642355678572456047105301324132691a63b8520487621966af402c9130f40b18ad168c641e1f81303c9add43214390153b981a0726486601bd89207030a208144602c01421240a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2e4ac0ea68c4eac086f0c0684622a8564d110c10a8084258223012802601a00a) c3lZ)
 (c3lU 0xe40ca6e60a4cca8ca80ead02288046643c812109207462281180a4092070009) c3lZ)
 (c3lU 0x13239bb3a2b39832ab010a4c008a29191b2db840c9a5530121329168a0547a6a2132ad050f00844818448414182160049) (c3lN (c3lN c3lZ
 (c3lU 0xacc4eca68a4c6e0a08e280826a462c5e6101900681480a5082881d004c03200a) c3lZ)
 (c3lU 0xcae68eace10a6682ce0ca4820244a69821141092acc4604143021a011802a00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc284c2802ea84ce68a06a0a486e62c594d480e008a046040a3022d008603800a) c3lZ)
 (c3lU 0x135647136860577155604847024321235a78b6204913a7d440ac212744f094d2810c258962de929ec502d4858bb1a452b8843675b90241aa7f045a92d004a040626013408c05802a0a9) (c3lN c3lZ
 (c3lU 0x86eca0ac6880cecacc2ae42064a42878114829e864050429022220c05401a00a) c3lZ))
 (c3lU 0x9e0dc5914c9422191d4601d100c49894d91486ac24e225188185c892543ac4418818a04967b3589a23420d24eb076910c462919e0e56c821b8890cb521945b844910a9703a564218898075c012cb12090c8a08125404184060e9) (c3lN (c3lN c3lZ
 (c3lU 0xc608ea2cae6cc8ace08a882a4046265601105061018db0a4040c22a14208600a) c3lZ)
 (c3lU 0x467465316430554767557760021132243b4308192a76bfcc202a074d0e853829820e1dae902547062095a02c993c3560240552a764839b0c1a807bc140303044c2181140a80920620a9) c3lZ))
 (c3lU 0x465175407636224735073643122654102950a6b874377fa00eb447120296f14c224e018ad069de218249c238ab5813c31182130a74b568784229405119022c409208888144a03c60a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xce6a208e0e846ad0ac8ea20a486c6254413b0c8090882481260442808e05400a) c3lZ)
 (c3lU 0x10e84b2c0224ec8aec0c28cea6064a64282c10e54a872d3a4310ca6d9c2a06dbc840a5b04952c3db680ca906278315bb6a2190c0d9280c6043402220a807404a089) c3lZ)
 (c3lU 0x1c03b28bab329a31bba29a83120109a09138cc29d05a4c48441b5a3278649987019421240f0a8842901c013006c052049) (c3lN (c3lN c3lZ
 (c3lU 0xcae8aec4c8620a80cae4a044e2682c76550a0c0294088c83052022210604a00a) c3lZ)
 (c3lU 0xa8ea2ea06c68c022cceea02644a4887959605082a2049038010608c06203400a) c3lZ)))
 (c3lU 0x5672416583240583765607560124321433284076a1b96d520854082d3076adc2180ac244de1299b7c28392c8b5021c36e82472591a684306db029516c60a048828184883802502220a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e62e8acce8ae8ac0a848ac2460427281105018c08a208827521880b404c00a) c3lZ)
 (c3lU 0x2b99323c28192b833c0b22ab201890a11d2018acc313d872c0a79821604b3b0c4a928115aa089248c0602444230086049) c3lZ)
 (c3lU 0x591cd8c9d9c921582150191c0d14448c8d06e559ea0a03c4c48ba8324515c3b1881530498b2a6816303e4500a9808184122a810c0d0062069) (c3lN (c3lN c3lZ
 (c3lU 0xcad04e068a6ca648e2ec028640a482d8494112210067c442821812209207000a) c3lZ)
 (c3lU 0x2ac0e82d0ce4c4a2484686a026a9c111050488888247e040e21211809400a) c3lZ))
 (c3lU 0x3ab32a02b1c1abc3281a3b1898a1090120532a1cc0dbbfc80a31679a245087900358094212811408d082271a48404c049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeca46ac8482ace0ac60ee08462a8463c1b2209404843882060d00a206803400a) c3lZ)
 (c3lU 0x42b3ab239baa1832a4189b0281b108a114a40db83291df11603ab76901548a4c1c5a1d481042c408827204061120a8049) c3lZ)
 (c3lU 0x72885006174632513607471501354432281b695320a7a1a4914486f22b6c14247019662804ad1e86062541da2b814b50b0680b76a834591a140c98a7541210a4081860440a2281120a9) (c3lN (c3lN c3lZ
 (c3lU 0x6515670713517573664800342254321371846259abc700f1b8504302884861050848242412201e02a) c3lZ)
 (c3lU 0xcae4ec8c0ed08ac28e1068620a244a781124100edc882262041430221809200a) c3lZ))))
 (c3lU 0x1d99441a1dd4d105a08419cd1014c854ca11685ee49819c1604b8da12c5183540e290153a264b76a41c08b44e0c2730d003094118ec69e09a8051344d9a05138b4c0a10a7158963246a60d5c01339082a8086080e6044484120e9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa4f08ea4e8e8682a60cc008246a6c25f8101280a4424282222141060e409800a) c3lZ)
 (c3lU 0xe1551d9d9d14c581161a141c40c8c4891a1cad284e42aec0c4130b9cdaa555980aa13240597689ea2b18c170aa0481845042416008604c069) (c3lN c3lZ
 (c3lU 0xca8ec6086c24cac04a264a6289c63185018a148886082c013010a09204c00b) c3lZ))
 (c3lU 0x72605365752654581036674743112403273a9b6054218a048928102300cc4298082873414801a029) (c3lN (c3lN c3lZ
 (c3lU 0x6e2ccea90608ace4a08ea046a2862c5c273008186105c028224422809405200a) c3lZ)
 (c3lU 0x11ab31b9022ba23390a2b089182993da85418b2618085547b016a298c2e1078114052091a0c08a8494067209802c04a) c3lZ))
 (c3lU 0x375640851426066708553447120432361a19543206b87d5900f564c0a8630ff7082ca960e4519dfb602295581c320bbfc620a03b87465197f2981601082a365204844183081440e80a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcee0a6828caecce40ca040a64284863745089030c10a222901a010a08605800a) c3lZ)
 (c3lU 0x3c0228b2b8ab322c3809b9b2190211892ad011b3c0a4dde908a0698374125ac709812ed05468a372612268e1c951842ddc0638c8245b1d15c11881b98675304aba2099121006c74a0298068050a2480a20c9) c3lZ)
 (c3lU 0x20ba9b333b2bc3a842b420118188a19124558b2ca0394ec8c13648a1052b79b118056aec7002933ae2050c29da2c4a675420adb8a3401d14c78122619807435a9d3023e488a081652048431010c0d00380c9) (c3lN (c3lN c3lZ
 (c3lU 0xecec026ae8c06a6cea68c082644a82594b481224c208146085042121900e000a) c3lZ)
 (c3lU 0xa4ceec64eac0ca270c08a024688a265cd1220b0080c50428824414a13001600a) c3lZ)))
 (c3lU 0x298324c0bb8323232baa3a39911888192c5d391b4882389e009b5432018766e9481060a1092088274043e2881840d0049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe2ac6ec4c8a0ce68eea4684a824207409181060c10a029047004a22dc14200a) c3lZ)
 (c3lU 0x75669504876515374254637001423236102741b9a583b33049b854308228186085020c20a800e029) c3lZ)
 (c3lU 0x37568746055634605645160704211223332486910b57948c0968701882281456024819005202c029) (c3lN (c3lN c3lZ
 (c3lU 0x41723701466635725725045363142b849107635c72509849411386c048a081242222817009802a) c3lZ)
 (c3lU 0xa4f002a468ce8eb006ccac628486025c01211105060a2089080c53a2c804600a) c3lZ))
 (c3lU 0x1a19d4dd4ca1019489911e45c10c4494d858e421e9149d71860a9d4035a13bb030a51b82a346707b623182f501280b004e0242188144112069) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4ac2acec866cce410ea8008862424a77510a0a0298086842228410c0c201a00a) c3lZ)
 (c3lU 0xac8eac6102cec90b064e8c800486a2643971402e0080c4283082222140c6009) c3lZ)
 (c3lU 0xa06ce8ecb084e4caa0eea2682406c2487c09082a665024143802181500b0009) (c3lN (c3lN c3lZ
 (c3lU 0xcae8ae8ca4ea4cc080ec2264046a683431203048f888228144061601120c400a) c3lZ)
 (c3lU 0xa4e88ec2c60ea6d0e0a6c02a84624c9c271409085804183022a824413005200a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x90ac6eae0cce6ea810428064c248a27b490a088483059040a22412204601c00a) c3lZ)
 (c3lU 0x7102ace4ec8e6a0e408caa840a86422c7c2d241180a809407100e008a046009) (c3lN c3lZ
 (c3lU 0x8e6ca42c62ca48a6acc600284206a85e191049024842821e005204c03402a00a) c3lZ))
 (c3lU 0x736541065786862157234706203453241b0782691a438beb00f3714ca04871bd500a1d0e6ad58631288100ad434d9bc6c114975a2b684018d0223809654c025081c01241120b008e0a9) (c3lN (c3lN c3lZ
 (c3lU 0x8c6e02a8ea0c68cc8ceae2068a44427809533204a208828144883400e404a00a) c3lZ)
 (c3lU 0x3b2892328a3ab12232b3bb00021198928b109bda52c4e128126231b7a4859c250197c089086080e4302221120a8054049) c3lZ))
 (c3lU 0x9825763706154646737026540453122313061b59a7827b0282c147168e4b2f304441ed5229884def030b3c29180a5cbdc02368571043ab978e027d0b2110a0a0487041424819008c0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x28ce0a2c4ac4c84c246a86260a9a110a1044d0084266041838e1300d000a) c3lZ)
 (c3lU 0x1c3222b3ac3b332c41ba8a2800989192135d210cc039dce0c28b02759163ab9a107b6108280c5184a029020a0c8054049) c3lZ)
 (c3lU 0x673856057124772435604756452130321185a43902b79bd10284f4b3620c7330c06dc1158e246a6e140c9ab23d80d44db08560b75392a419b008bc01211085028a088764904483c00a9) (c3lN (c3lN c3lZ
 (c3lU 0xe6d04a086cac80e2e4eac20448a6287230d628186044882c019008605402c00a) c3lZ)
 (c3lU 0xee2c68d0a46ce0c0aa8ec02a46842698b9605102a4052031010c0c205402600a) c3lZ)))
 (c3lU 0x1c1851608da08d51d9dc52140c9005588da1ec854c269c7e8820131c8bc55b8e95018a6704b35971b2804334a616cf0e061406d51e4da821c44221289c833da538c150864350b72197060a3441102c089d461242424803800e0e9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa0866ec8c4ca820ae8c4220a6847811481244c2098e60851044223206800a) c3lZ)
 (c3lU 0x85354658460260543467621704221135302b3a685719b20603cb130100aa40548224218122086029) c3lZ)
 (c3lU 0x3b2a040a39a2b42bc031bb32118a99009240813d49ab4748c0a835921406b839141809022d2088285049031e2c0064049) (c3lN (c3lN c3lZ
 (c3lU 0x398bab393123a101aa92289b201893045598cabe360262068a3b1957c6c02d88542124100ac40a208187161880f004a) c3lZ)
 (c3lU 0xc24a0ce2a4cc4ce2a06048628a878050f8a2294064052448238021410a00a) c3lZ))
 (c3lU 0x654256753765876345816071233144021458967023a7a8055249105012c0489080a6105e2038029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x548176505764265617321425033493546ab8021c68a0588160310cd008488224f422814201a02a) c3lZ)
 (c3lU 0x26506437654735607867428141532130229867a0b514bf6c80b30164f46c37d8a40a1dad6904c2fd1415b280c9d4395f125096501382ba7bf2485811189045022b0086080c65a0340a9) c3lZ)
 (c3lU 0x22923033aa933b98a429833a009a909a14591bb054a8d07a10a57104b28969fb0258cb310c1090458040c228160032049) (c3lN (c3lN c3lZ
 (c3lU 0xeac0e82c8cac220ce90a82a04866645a03481174c048c082850228424809200a) c3lZ)
 (c3lU 0x8e6d0ec868c0aa2cea80e0468a22465a534048848286084a230416010a09800a) c3lZ))))
 (c3lU 0x275665726736146048460575103425123b480a2561936c20c9809546c20a02884680270128092029) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x420ea08ceac6eca8c2a4686c6204a49211141022c80b2085e5044302880a400a) c3lZ)
 (c3lU 0x7667435586608153742670645033412217a42b096315af03098114ab104a0292084c510284230029) (c3lN c3lZ
 (c3lU 0xecc2c640a86c8caa02846462a988143d140e009128484c030428a25006200b) c3lZ))
 (c3lU 0x786012705462734543665857520432311b4708a561398fec09a0108307c8848225044c0412388029) (c3lN (c3lN c3lZ
 (c3lU 0x86ce6caa8cca08e2a910c42a0428467203149014ed082840620c18406401a00a) c3lZ)
 (c3lU 0x5750475431665742633406212153109725b4a68c30807c0128113aa209808506424a43040c802a) c3lZ))
 (c3lU 0x75467563764065766351054713242012324718539b6a7cc341909601044c408125a6290228070029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4281b3a38bb292b82130b08211b1229c03b4a9895a6195c0168b079a235c34b418194e320480660850423010a08c05404a) c3lZ)
 (c3lU 0x36746551672528706370534621504143225a1364b809b87440248f500b6d3720941e4da90616c2f512404d9b1523ac5e7224701ba365429bd241988113100af068282881c00620540a9) c3lZ)
 (c3lU 0x3b040aa22b8baa923aa3401391831918a382b54c5a09cf68090a23b8519679f100b805420f4241820c1880d00a6068049) (c3lN (c3lN c3lZ
 (c3lU 0xcc86ac620eace668eace00824a86443cd120512882262040a31024818404600a) c3lZ)
 (c3lU 0x3309aa2b013322bb9aa921892180b489c53a285e2109893b41a28657c3c0b1841481209103024a2290488845e3c004a) c3lZ)))
 (c3lU 0x84260726305176764585736453141230292457610a8b73c509821481140e0081a4143102ec122029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x23187674426780578561565403142324765389ba10c59981405221018e4a8145301060d00a202c02a) c3lZ)
 (c3lU 0x2b81b242b2342a333a83ab0a89011909a0b3cc129dd25ad805721a6980b34b5802b821044e168884603201c21180b0049) c3lZ)
 (c3lU 0x576456074067660214433552023112435b83052a914793e412560a6e3134929081569e1064daca56888cd118db8422ca804996a75b0342195608b947210c808386045203802480e00a9) (c3lN (c3lN c3lZ
 (c3lU 0x43a931abb9422b1a3030b2098192a0955c3ac881b163c68173b1502984ac765838096050128f442831028824214800e04a) c3lZ)
 (c3lU 0xc08caac8e68cea810c62a2e04664249c8120307c94080a5204063102a00c200a) c3lZ))
 (c3lU 0x536757267026106645735586041432312762a31490b585068034af2084d07088b01da2d502a44a138a81cb8b14252dc1c0e0a9b4510682780c0e1897208c4043040a30224412c0580a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xacd06ace6ca0ae8a082ac80624842656011cd012c42a8081441831026012200a) c3lZ)
 (c3lU 0x8eca4c0ae6eaa1024ce68cac0462284875270489108e041830821209408a009) c3lZ)
 (c3lU 0x3b54c0992281943aa32a3abb0a31180992a10cc1b385d2a80c4521938607ba55014c12a049086085043f008c04a026049) (c3lN (c3lN c3lZ
 (c3lU 0xcaed0aeae420a86ac6084426808c247821411301042ec891052022609403800a) c3lZ)
 (c3lU 0x674855637265170350646231014245345369a8b217c3b2078215010c0c5a32829018214408c03402a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2608615276730354647565341043122671b3a82945c48323501211029006e8c9108424701c001a02a) c3lZ)
 (c3lU 0x504836747032863872547615211054326576108439baa858094ed64a863315062129d8ad50c626a0c223a52b4c1d80d214147a465938b01a428194212109c064e1221140a40920700a9) (c3lN c3lZ
 (c3lU 0x68c0aece8a0ceeca2c46e420486268b481144a8e92050242441831006803200a) c3lZ))
 (c3lU 0x703542757218456076146739142633520951683b7a048ab0a0a3516c8640f1150498c92a61d4422e1093a1cb10c505c34092b95738a26418b40a5903409044e008c051048238027a0a9) (c3lN (c3lN c3lZ
 (c3lU 0xeca8aea46e8e4ce082ca246c02a68584102500ac20b866182601300a805200a) c3lZ)
 (c3lU 0x33bb3ab209b28a21ba803b2282a099891134a4580d2be102413649b801a75c20445f090910608a08502841420c8036049) c3lZ))
 (c3lU 0x7426837064565275765186415321042321b05397a847a7220e48b462d360f020c0426a1ac914de7288123b01d458cbd541883a4b6502197a482988141100c9406485a63100980520a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xececa4204aceea8626102804626ca85c01267110a0898454041240c1280c800a) c3lZ)
 (c3lU 0x153668127437416705768560403152234437802b69a5b7a4c10143286ae4d6e4906e16a500c5dae01180124d9c52b3dbb2229140b32a785b6c40788171894083480a2841220a80520a9) c3lZ)
 (c3lU 0x2595940918c11a16091d855cd0c844c9426184d6c91c26940c13da84c09b24d1170680a1745b9299c0b1901441205082e1088882258015e069) (c3lN (c3lN c3lZ
 (c3lU 0xce4cea6c6cc40a8ec408aa62862568b141014d008848628184503041b000a) c3lZ)
 (c3lU 0xab0e6ac0caec6ca0288ac20648682459114a7240e0080c41838022810a0d000a) c3lZ)))
 (c3lU 0x7645546041363876087465181233205247689a4b51326f54084957002e6caded810d0288661dadbb9812b11883c54db74282a360541287b6e240da031210449108844f238024810a0a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe0ca8e630e2ac8608acf02c046a84659056010f2c1084850244438020602c00a) c3lZ)
 (c3lU 0x56733087626054561372687442114320549857ab2013b1a503421301086c109404c040c27a1a0029) c3lZ)
 (c3lU 0x10c652ce6aa8e20cac8f04caa082844626a6f16324d490be5121041cae4e9a1fa822da1b3c4950c2c5024218ab36509904299c530249a050848430211404c02a089) (c3lN (c3lN c3lZ
 (c3lU 0xcac846eb0e4ac80ee6c2246826a805409203085060aa06404224141da12400a) c3lZ)
 (c3lU 0x3426501673676740640123455123890136a725bc305038b3104e0494048845038024a11802c02a) c3lZ))
 (c3lU 0x25676431075684656427753143253012a5094317b82786581889405300c02a404502b6160118029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ec8ca8ed0e4c40a2a60c046a286429e490148905104a038022416010e03800a) c3lZ)
 (c3lU 0xa8e606e0aac20a8ecc90e4ca40c8242671030bcc08a20852680520406308009) c3lZ)
 (c3lU 0x7456156348076560347558762310321421086a729b43a25c0082166e4d15345590168c5020ae5a7db1039923055c0ad195017512ba80634a3088320909104693c6044222a02501c00a9) (c3lN (c3lN c3lZ
 (c3lU 0xe0ca82ee06ecaa8c86ac86240a82447881211044c5aa047004a428212810600a) c3lZ)
 (c3lU 0x60ce8ace2c8aeac0e86c8248a046247405241181028f0a8244a017009204600a) c3lZ))))
 (c3lU 0x546073627046786351254476132410352307816b4a296879016552cea2680ce62116242ad18c9dac248384d320c11db59098b51268a70946a4125421205050a088167c209804c02a0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x48eacae206aec68a0c4ac2662480853010c5022c40a0898082451e24223000a) c3lZ)
 (c3lU 0x2b21b3a2b20c3283ba02c29b011892118d404b218ab956c04a4972b580a16ace035553028c80a188443042822601a0049) (c3lN c3lZ
 (c3lU 0xca6a88c6c42cea02864046a8c344121110508afa08504121480c406203c00b) c3lZ))
 (c3lU 0x2b90128b84389b3b2b0ba2b21a08292194d5a4302b90c622a084a5716293b8ae145901601052ae840c302190086034049) (c3lN (c3lN c3lZ
 (c3lU 0x28608eacaca84ca68e4ca2668421a11421140c4092068051040630a0fc00a) c3lZ)
 (c3lU 0x8eac0ce0a8086a2ee464c46204a2c69111045028e1c8c082258246032024200a) c3lZ))
 (c3lU 0x354606723740685276835615201541423025736ba8417f2a4029460b0f36d00928182269d04cadf99903954c09b285c002a0b378a6951047c44614090d6c8082480a30c2a01220380a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe862ac48c6ce80eea8e0c04628aa427971208c806145084221840c20a801a00a) c3lZ)
 (c3lU 0x33a839b4441b22bb09213822901a1908a91cc0b5d382dbe43009a154236b8bbc44468e541036cb5bc2a82989c4ed522f0054412b4d883a1de50a281a90673425bc60554112cb024c80a109088067200b00c9) c3lZ)
 (c3lU 0x428823b3b22a82b230ba8323918190a1941380a2b1d5ce38887a320598b419dd091a01022c3c6805022521a01480c4049) (c3lN (c3lN c3lZ
 (c3lU 0x5236674066504675310415324132019b46873a5c76123a93028c2090470040e2441c80a407002a) c3lZ)
 (c3lU 0x64565610523607366402425313410367129b584c4324183b484e0094050245039020c0c806402a) c3lZ)))
 (c3lU 0x19280baaa429b93b3b302a40b0a1218193d32a1c810dba34098b569a347106fe0178090d1024c04a809407380a204a049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa0ce2ace48ac8e2ac042c802648a64782148f340d008424502222181140e000a) c3lZ)
 (c3lU 0x1d409919a0d5c98d1619d80504c04890d5c5294260cae77c325024d9ab0945a30c43129a50b674b38129305022d528a080c680260218034069) c3lZ)
 (c3lU 0x8eccea64ec00ea8c682c0a8402864624b8b5540c0884225022820618201a009) (c3lN (c3lN c3lZ
 (c3lU 0x8ceac0ea2e04eac8c4ce80642846a639172410a0c80a2050843028408a06c00a) c3lZ)
 (c3lU 0x268ca4ac06042c842c4c8a0682a72191210c1006e6481240a3821500a800a) c3lZ))
 (c3lU 0x736566415781758360465751243422300487239a65b83b50152470ec096b070e001ae06890d660c15001d8ca132bc4041c084501b627a98361c1883221044c04a0885048824213e0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe26aceb086048ca0cac4c4022a6684990109e8685804504243082c022213000a) c3lZ)
 (c3lU 0x24606357455736214504760613503242109528673b1ac0a819843109014f844602500b008a02c029) c3lZ)
 (c3lU 0x571712403547315867065642634235012548923ba167a354118212051030c08828187a8446034029) (c3lN (c3lN c3lZ
 (c3lU 0x50a06ecea6ca28e480eca8024286c6581150f2c0b008246204901a006205800a) c3lZ)
 (c3lU 0xeae4acece0c6a20c8a608068286a425d13209024a8064048421418807804600a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2c8eec460c4ce6a08aaca468028643c01049024a0493a68854024208605400a) c3lZ)
 (c3lU 0x19cd05501d619609995c110d8048cd504a516e81ca04eaa62028dc34839d154dc0450246b1a783aa72482b2916ed4615264808dc06612d5a9f4823d1ab024dc0d398246129453b087aa4269436a049208506805403021980c20e9) (c3lN c3lZ
 (c3lU 0xcc8ea64e680cc2aa684204268b901409221083044c72a0c78011410a0a800b) c3lZ))
 (c3lU 0x9da1154195d5ccc4921941d8c5084108c4aacd41a25e1748894db9a028d34868915760b2813a490b120b0f2c2476951da205cd15a24828642250340cada01d14800916b79301245a8cc10bc010c8a088a08067944600520380e9) (c3lN (c3lN c3lZ
 (c3lU 0xececca8c70a8e60ae82c00682442a47b2548100a8888506084461480a201c00a) c3lZ)
 (c3lU 0x10ea4ea8caac0808268d0e82c04664a3881231140d1ca404422841a00d008a00a) c3lZ))
 (c3lU 0x8674545731756608456350762130143225b9487a13267db42077014cf2a84fba821a2540ca9c51f41823448538a95a3e029030287b451a97d241928110500acc6a309083401120680a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x613465505136014562053426421304968ab2753c5e183c170c0a408a056048831028422a10c02a) c3lZ)
 (c3lU 0x1591e1880d89d1d45519581e0c0854c50aac520c1c996bd290b02c8d4195bd754a16387ab12594bac94106ceb5632416f92090858d6c225eeda40b1abc85a10c5d828105621a7b943bb4143441399022c2841422408607004c0e9) c3lZ)
 (c3lU 0x602353764710576575604426451201323693521480b79aa605301089034a209c65084a0412248029) (c3lN (c3lN c3lZ
 (c3lU 0xc4a2e106ea08ec68accca8624a802650c1014c888424444123a625014803800a) c3lZ)
 (c3lU 0xc86ee804ce204e0caac8620a6a264858034789208146025843402880c202600a) c3lZ)))
 (c3lU 0x2137453807467675455660270513223413017b469a5273f880413429076acdf70424a106959c2dc9e011dd28130c4bba28441962b03a847747023750c088124842061a010a0c206c0a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc26ec0aec48ccea6068c0a08824264b8417190849028a844224409203400e00a) c3lZ)
 (c3lU 0x6257542167547307645640734310326127463b029158b2a0a5409281054f068604c0228188032029) c3lZ)
 (c3lU 0x7618478065244753037687624325011233972b14065893b901481209051024c1eaa0540182062029) (c3lN (c3lN c3lZ
 (c3lU 0x7601434605487656347562532012134059b1832764c615812410230189208ce4284143122a007002a) c3lZ)
 (c3lU 0xf0ac2ecaeca488a60e06c02a8644629ca331100ca0450845028826004603800a) c3lZ))
 (c3lU 0x43432bb02c22833b1ab8a2b201189a1092081355b9c4bd7190480327b51a671c2e1947481210e0044842420c198032049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4c0ae8ca8086ae2ecc60e266408a2c580d0309808606d450842230212401a00a) c3lZ)
 (c3lU 0xa8ed020468c10ea68aec50ca46022a6851110a0a3c98064216010a0d0086009) c3lZ)
 (c3lU 0x5762843604206716755643574321305124825167093aa1820d4032411210889088e6620514058029) (c3lN (c3lN c3lZ
 (c3lU 0xc604cae84cd0624eac82a426a609a0144118100e8948226024883780c200a) c3lZ)
 (c3lU 0x6ace0c8a04ca2ec60e8a448208a266550103100ab688828144a441820605200a) c3lZ))))
 (c3lU 0x5775026763474705656023153024114323b28079614a690888c6216b2550ed8d019ce8a186d641b40163184148aba536701c17905264a386b002d82170b044a408124e04142841900a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc80aecf06c902a0caa68c246a648241901441018c02a0488883042c2221d600a) c3lZ)
 (c3lU 0x76160487722630645547845650343221102a67581b49b068259016e1012a10888842414206138029) (c3lN c3lZ
 (c3lU 0x620ac4c88c2ae6cc84a04a86639010a1043018e7088c58040a28214812600b) c3lZ))
 (c3lU 0x3439081a8c3a33b28c2132b2a9a120118bcb4280921dc93d1025467b08a918d782041286370ad5022440ae1901d646a09ac23d59cc2b120c64582b584321a679878a21501089014c108c046e2822501b00c9) (c3lN (c3lN c3lZ
 (c3lU 0xc86eb0eea6c0ad08cc2602404a824694c100ae2c89084250231016008605400a) c3lZ)
 (c3lU 0xe064cb0c864ace2c0a8ce8204286a65811026d8aa2061030424813009405200a) c3lZ))
 (c3lU 0x627365075452061876355467043231142a3251b908467c021384f281030c206044501a2114098029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xac68a6e0acaf004e28e6c0284842c6bb29407050c104882821c01140a404c00a) c3lZ)
 (c3lU 0x3a2a8c3830b29223bb3aac2000a1b1119cda43d2b100dece00437082961a5bd3405369092a109028a080c442430284049) c3lZ)
 (c3lU 0x218994c50d41991dd415d948010850c84d295ace61c4a58288054a193c2d8b4942c2501738946a9e2850474a2d0f681375091e06e480d91677206513cad8c01a4fa4051659b0a24386a605dd852410306124282881420e00260e9) (c3lN (c3lN c3lZ
 (c3lU 0x42e6ec8aa0c6ec0cb04e808462a2469947600c085104823802582240e009400a) c3lZ)
 (c3lU 0x7457766240646541652310541233a6305492781c3c149843501038e8c9204223021900e001602a) c3lZ)))
 (c3lU 0xca6c8ae8ec2f0ac700aca2e24846068464cb356210eeece0a6e1d8850d41be1c00bb429ca05938c302a78659304b2718505c81141014a2080c47a290188086089) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x656015673462064563205431321469375b08a21c5a8899112c7028c04a205a045040a21814802a) c3lZ)
 (c3lU 0x764502601568772735634746315420312753a029681bb5d0150772b4802c56c6018c91d442ea5aca2055058b24139ada40162a154069873ab800fc01222a089208827c41120980700a9) c3lZ)
 (c3lU 0x14dd8d20dd59c1015984d9e500490488d40a069d94d265a4441a1504b2dc0cb780c0216948a73597409da474a0c085023082301c012402a069) (c3lN (c3lN c3lZ
 (c3lU 0x301a183a2b31a9309b10a8822a118ad5b3c9a14639841b9634205a81c78903849501024a8463a4443401881140e004a) c3lZ)
 (c3lU 0xcce6a0a8c2ce80e26acea2a04846685c8130103ea088605044502a01900c200a) c3lZ))
 (c3lU 0x856274670151373567674260105343242a07923b6548878e0016253506c8b0ecc4159d246880e21d180a95c9850ba343611270a8396125486820784539902288282845040c1420e00a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec20a88ca48c6a804ee6c08464c262b74309100cc809208504142240e803200a) c3lZ)
 (c3lU 0xc8e6082a6c0aeacac8c0e68c4a2042469403089030b9286054420c0a402a009) c3lZ)
 (c3lU 0x240687395736567574134835114532620ab106378429a6d141202cc0a1092062051030828407e029) (c3lN (c3lN c3lZ
 (c3lU 0x10620ca0ce68ea86a8b0ce802a4c2465c011d9026a0888483061044242832000a) c3lZ)
 (c3lU 0xe204a8c8c6ac6ae0c6f0a6c8a042843a01105051022cb46083602060c201a00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeceecca880aeae6c2062c0286a68445c8d341030a0285052044221410a0e000a) c3lZ)
 (c3lU 0x367127560745625887430576023154321a6527108394a4201d867090908684448430250228112029) (c3lN c3lZ
 (c3lU 0x20cac406e6ece80ae8aac864a204269a011050290128a264e5803100d003400a) c3lZ))
 (c3lU 0x534687070584747265627561122301534a50692871b48714089712e2c654110e0925ac55e8c81228402b91845c8b52c5730439b8460a5178a8309221104c02a408bc5502121820460a9) (c3lN (c3lN c3lZ
 (c3lU 0xe8ca0c8a6e2ea8e0c68a80224ca6465587060c188a064032028821415004a00a) c3lZ)
 (c3lU 0x763410664304556857343867521342021839a4b70612c1f202037248cb50f80d014e6e1c50294b02888a30905cd41be0c0510786312495ac1a08b805481038a109808605563082c00a9) c3lZ))
 (c3lU 0x73026174065762568640354712054331231870425a6b7968448506162b2ecf0884a186c91e4c15e010350cc58391b23c6032b68273145a0792035821411386c80a089104420d802a0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10eca68ca20aeec0c886ca02a24686459874192408606025403082140d002c00a) c3lZ)
 (c3lU 0x852623761045761074678653105342243082ab64175368b520091374a46cf706a02d966a101c86e05081b5a13d0ac05bf89038976b021a5b6442d8192c6c029048a04903081120700a9) c3lZ)
 (c3lU 0x10a014dd99589506158da1c144c90050c981ce06949265ac503c15b4818d24cb883586ab49102397f1044ac33156e0730e2066e8dd94205265421d5abcc1b020cc7085792a548b136992107a08c048c08227b044224406801c0e9) (c3lN (c3lN c3lZ
 (c3lU 0x8ca0ee2c806caca6ee8ac624a4068438035012049088c06aa18414213005c00a) c3lZ)
 (c3lU 0x657336252760251576405124314306a921b7385c3a1c18052b2c02b0085864051048c12806402a) c3lZ)))
 (c3lU 0x6847316754054777564430550212321368329145b7066e4d010b74d284206dd18052898c625c15b62501a4dac03095376490b9a340625816e0851a8d0226304483021140c206401a0a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe6424ecac8610eca28caac80626845a011050c09b884474048240c21406200a) c3lZ)
 (c3lU 0x714605704632563427568706352120143947132865bab15220ca96042f0756224119ce522e8842bbaa005c1934bd28d87510b9425830167b0a223811103084c028487541a809200e0a9) c3lZ)
 (c3lU 0xe8ccae86210aaece0b0cc26a2046846846f28b6d5043256a42ace1e4589520fd4009b4adc5201432a10a12504b39678f7121849296b0082448844411807002a089) (c3lN (c3lN c3lZ
 (c3lU 0xa6c8460ec2e08aa904ca8208ac2466580358ce0082481847022821412209200a) c3lZ)
 (c3lU 0xce2aec2c40842ec84c08a468a2674d9205022e209088428145062120a400a) c3lZ))
 (c3lU 0x752315640646206450873657042325131791530642ab78844386d2809026204884143501840a2029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6574651056526736470341232415a76948132b0c64509a2d440c809104322901841600ca05402a) c3lZ)
 (c3lU 0x6745563703574801665746540322411321a54739806bbe43038372409406105204c222811808c029) c3lZ)
 (c3lU 0x18a1d5d91008115a194c4d9c004cd08496ad9440e1d263e943582c893253c5131602039a67b841a1e1a00b0f66c352926c3180d4a685da12888623241382cd98d0b0c20a4387b5291a0808dc93141024b0084846022a2140460e9) (c3lN (c3lN c3lZ
 (c3lU 0x10aae0a0ccec30ea6a868c684228446182141114108cc028c08146085043b200a) c3lZ)
 (c3lU 0x2a8c6ca4eca08c60cc0e4048824a663a394808425084503401221140e008e00a) c3lZ))))
 (c3lU 0x736580475816622315567407031245432134529806a769e70050e212cb486d18a20ee1d1584a69aa9422d1cc123d8333608ab46230798516841079e140520ac0224423009805202c0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xaa8ceec0ceb02c070ec8408226a4649b4348102cc1044840628823011401a00a) c3lZ)
 (c3lU 0x1b830c333a2a32c1ba293a30212818909931acba45085648a2341a0b92785aaf111a01089022cb4908502320258206049) (c3lN c3lZ
 (c3lU 0xa0c42cc64648ac84c06828aa27609181076c04a109485204c030428209800b) c3lZ))
 (c3lU 0x7526107567674576453464034313205210b13985a2748b2a0990160101a8a08145cc430302260029) (c3lN (c3lN c3lZ
 (c3lU 0x4aec8cecf0280ca0882a4268606a44d5090910249048ea60248443034001c00a) c3lZ)
 (c3lU 0xeaac6ec42cc8a8a06c0862a46825c532050a0a8862058434012206403800a) c3lZ))
 (c3lU 0x266557074656875407105264013433122a61704b8359802422f31608542a6fb41c0526cc2994a1f782a5c8a11b2d03c000381078924635a7fa02bb25083048c4081268041c1900460a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xee486a0cc0ac628e8a0480282a46c479c3425208a108287002a009405800e00a) c3lZ)
 (c3lU 0x2142a838b1332bbb2a3822b218211898903a18d2c95b5e1448b7a34906528bc083180545ad00a406203141c00a202c049) c3lZ)
 (c3lU 0x33a88382a3193a32c3a2b11b921a900989d0a84a4133ce68a019ba34208569d50494052030a0a089208d6660310188049) (c3lN (c3lN c3lZ
 (c3lU 0xc20ace6b088c80cea8cf28a464206258031090a1044d0082c6ca32015001600a) c3lZ)
 (c3lU 0x1b012b8bb11239bb2320a992180ab1c851238ade21920164a29503b7c3b211805488d008c081a4424303a615004c04a) c3lZ)))
 (c3lU 0x2520c99955804d1d9cd41499c14908c450e91ed960245d90960521dac3934b981125849230a1b76de20dd1508902280a6804601280c60b0069) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x72745608164536756285513410322456a30b81729c563a1a01105091028c308ce60254021811202a) c3lZ)
 (c3lU 0x25436154024707657650347503163142286750294b3aae5811074a024972f66e602e00568a5d8ecfca014d23830dac5a0841264a9850371b0f01346ca2098880651021420a1220d00a9) c3lZ)
 (c3lU 0x8572043174647530386450260156232142581769ab0394ca050c2054736e9295028a116a45cdae4e8251bca5a84130ca401a50381a6b92494402754d0a0c0288886062038021a0c20a9) (c3lN (c3lN c3lZ
 (c3lU 0x1256056674626373720424331515b610749a328c74a4154d0a0c309028846023202880d202602a) c3lZ)
 (c3lU 0xaec6eac0eca08ae2aec862648486025803209181030e009405104ea32405400a) c3lZ))
 (c3lU 0x741664032568376856782047501234123167b0a9823481a80c1152e4c36690188198e049e90166088435892cc051bb41508306379a2185b8280178112e4c4292058043031008a0580a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe2ccb0e0cc6eaa808a86e02a644864381f541220c809206083022440d00a200a) c3lZ)
 (c3lU 0x651287056783256837560644344011232460159a7823c07281805060e009d84a224423020a106029) c3lZ)
 (c3lU 0x6576456354315585674636012470122349b578a6201a2a02780328111100ca785a040a144094029) (c3lN (c3lN c3lZ
 (c3lU 0x86ae4ca80a48280e0cac60468c46a23d510a082480a6084063802422300cc00a) c3lZ)
 (c3lU 0x10e46a0ccaecacec24608a20a882646586178901280a4504062141420a203800a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeac8c40b0c8cec0e4a62e62482a0487821285042a1084880672a4904441c000a) c3lZ)
 (c3lU 0x20340bab8329a33a2992313b11880992a24c3dd09932d4ab004978ab13265a95501809022c244da3102842601a0144049) (c3lN c3lZ
 (c3lU 0x86ac6c4a2a6cac86c42c004242086a9e071088884502301e011409204c02a00a) c3lZ))
 (c3lU 0x158756570147550604673163024314322530472ab6918f02510d60834eb251ec429e101948c66a380260249bb0955ac6d03863291ab45078ec059d1328100ca088a46204c014402a0a9) (c3lN (c3lN c3lZ
 (c3lU 0xc8e2e6e8a0ec86c0cf0ac042644a629aa9110d4080640c2421820d003401a00a) c3lZ)
 (c3lU 0xbab3ab41392308233aba32a182289190ba300dd449ae1620376410ab9835c2c2078031e4c40a2091088861805202a049) c3lZ))
 (c3lU 0x657601745674734362058652453122031a592b6874107c8490c9224a74116f8c8312c59ce8a141f10944995c280b523e1068721b534a9867c00598094032051410a0e0093646028a0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe8024c28cc0c4c2a4aa46086a629881213108c4ea204303402841a209800a) c3lZ)
 (c3lU 0x23829b4329a03b0bb0c0ab3a0921181a92c0d918323cdd438015b470938a2bac621c11280a029408284ce250124032049) c3lZ)
 (c3lU 0x4537647865871062623754612032514321a8b3905749acc218c102891e7004442842301a0062029) (c3lN (c3lN c3lZ
 (c3lU 0xe26c408e6caca4ceca80a846284063881049023014c428246083f010a08c00a) c3lZ)
 (c3lU 0x276186751456847565614533212034582936b4701c3f909411221042c8084474042829e1300e002a) c3lZ)))
 (c3lU 0x56854636287416067521307504215234384695037ab1736224090ce274b36e102c11ec414da4a1c904c49bd235c100b990925671a928430728033ca9211044a428145023800860580a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec46a28e4cc0a90ae327008c6284a659352088486104a84442842601c001a00a) c3lZ)
 (c3lU 0x86543074657262635716507302121453497265a1430bb269091730888908447044824282a0218029) c3lZ)
 (c3lU 0xb42ba03ab1c3a82aa1b3323918120918a3990b054adc469104265879310a831023441014db080630428221814206c049) (c3lN (c3lN c3lZ
 (c3lU 0x68ec4c8a084ca6e84e4ac286a261941403085030c048828286c052031e00a) c3lZ)
 (c3lU 0x62ce00ac8e28ccae2acae4a82646805811403108a0a8446404882841f202c00a) c3lZ))
 (c3lU 0x2b1b82328bb23ac31840bab281109921a029940dca353f42064159768b20a79c08d237048a809448285104a044210a049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe0c6ecaa60e8c82a8ec0c280a442647a214111cc85080a7004424280b001600a) c3lZ)
 (c3lU 0x684735376540567483013546122037241065423a978bbf2033903420a106ca19016010c0a4054029) c3lZ)
 (c3lU 0x1d51994121d2215850c059d8c804cc90956485928c21e7e0d0200dd4943b2d10122489672b051a88e1539016a2a188605084141240c800e069) (c3lN (c3lN c3lZ
 (c3lU 0xc6c400a4ca6caa2c4ea8062882478412051b8c80b0082254040e2c205400a) c3lZ)
 (c3lU 0x6eca8ea4a82c06e80e84c82404ca663203131044ca6a0861038026009804a00a) c3lZ))))
 (c3lU 0x747655406776560320153652014322431a89471623506b2430e2164b092d4d9c1c08da6a011d45a3029142c8db1bd03650340534619a8b76c2035b23489050c4050429020c1180460a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8c60c8ace08e682ca0ecaa24064482788126100ad38a024c03040a209404c00a) c3lZ)
 (c3lU 0x32932bb2a1031c3aa0418ab38812189a1549435829a3d818118b74619a203b000aba81558c2081280c4062301240c4049) (c3lN c3lZ
 (c3lU 0x8ae06e86caccc42426a24808a7885449030a089206205043d20a806400e00b) c3lZ))
 (c3lU 0x32bb9b2a2b02a1c138831342891a021894c5abb2010d45c8092b84519360a8c60174053010a1048d98a0484227002a049) (c3lN (c3lN c3lZ
 (c3lU 0x10e68e48c40828ac6eaca002662ac485ce1202a0450241c24823018405202a00a) c3lZ)
 (c3lU 0xc40ec406aac690ec82aec862a284047901441221088c0c4a04123d412802600a) c3lZ))
 (c3lU 0xacec08e02ca8c4a08e6e6cc420462a685219166c04b008a05084824302c0009) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x7254068683570736551451340612432b623a184759c63621189014c80b5280c4062841240a206802a) c3lZ)
 (c3lU 0x736124576480653764520046014235321601357a4b98bda9406a54810e36d7ad242d09d618066af220a25598c33a905dc411b172a648903b72819e8511306044243025020a18804c0a9) c3lZ)
 (c3lU 0x406483751670865436546478312502213831ab0674529f148170324e8b4c13e4c4124e18296c865018259c4ab90d204c0302731829450ab9c2489805301023018d52a8010c0b40680a9) (c3lN (c3lN c3lZ
 (c3lU 0x10a4ceaea8286b04cf20280c8642a64fc9920310484444235020c18212801600a) c3lZ)
 (c3lU 0xea02c4eac2ca4420ec068648826b3c9025012a0285482850446241808600a) c3lZ)))
 (c3lU 0x8556717643456673545670403022142318913b52406a700069803789024c10a209400c20b001e029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xf06c28e8e4acac62e0c2002aa644689d852610188426104221500c80b000e00a) c3lZ)
 (c3lU 0x74653046548787656306751312352120486410572b3ab598107092d6e0a436c203114ac40e269ead11414b2853a5c0d8e02ca8b62493715b36053603044c80a089028604283b408a0a9) c3lZ)
 (c3lU 0x3a29324338932aa841bb21b099a811209a2d90b84b433be40a547b89031267f884942077304ecc9b1050daa6c5c1625ae012bb49d0dc024b48426381ba745299668c4e4c0682b7132c9184d5c5a02e68a57a214290398dca34b14227150329ab649600c5251120a0883051e4603802220a8149) (c3lN (c3lN c3lZ
 (c3lU 0x40cc4c6248c06ac8ac68a22a8065809241105012d80a1082247c32028a00a) c3lZ)
 (c3lU 0xcea6e8408e2acac60a4ec482a026847841103038c20a8e44441226019014800a) c3lZ))
 (c3lU 0x68ec50c26eaaf0c28cb00c22a08484674a7362cf0410bac12dd82085294e15d425c2493d0328c2da4439b2480651784d4812840d6e2b5106e1114a41e8612ce161300b1abc50214c27244b265a713908810099813044ba484843040624215002a109) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x36570132064667545520541431239a0835b1672c6148182331cd008904704062a01820c404a02a) c3lZ)
 (c3lU 0x67458335760276247160645521054133263054812a97c120a5805122a7868044241420619008a029) c3lZ)
 (c3lU 0xb0ec24e0eca50d0af26830ca048c668428730e20d74b4bd92269160c9806e8f3200492a3b1d58d2e44890524763ba1a5c49138d012a028448285024484240e2089) (c3lN (c3lN c3lZ
 (c3lU 0xccaa86ee80caceac06e2884a2606245805409203181060ed090222c13008600a) c3lZ)
 (c3lU 0xa4ece2c8ad0a60cec084a286046a285283049014f4482240a2181281120d000a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e6c10e0eaeca8a4c82aca280826447405301082d52a088a468024402a01c00a) c3lZ)
 (c3lU 0x990c611a0a15d014d9d21d440c84d90961ec86a50d42a3cc143d90cd2182d4798110732ab9856a8d3017486af042d349240ae90d61c865a92480bb28490a1d45458826750921348aa8b103ce091050829808605204c03402a0e9) (c3lN c3lZ
 (c3lU 0xa08c26c6ca0ceaeaca8c02468048625429111042c109e468022221409200e00a) c3lZ))
 (c3lU 0x42bb92a1bb0139aa32b3038a818a12190d94b250438ac660c4205b97346818ca129502172e6ac51900b899425c612ae3181643d81a14b50c5e026b80a52139478c401de0b1050b09108244844602c01420c9) (c3lN (c3lN c3lZ
 (c3lU 0x2c0e86ccae8ce6ac050ea46a8082463805241029012f3040c20a1881060e400a) c3lZ)
 (c3lU 0x38b292b3229bb2093a9b33b8012098a91c21d3b095a86130c4382a7910654c2810d571084a068c082840a2a0218092049) c3lZ))
 (c3lU 0x467552746366826063710250013134452739086ba1427b6890c12290b4566f35051d28820e5ac5eca055921ad38b483c54060347b16598a7b0807f410a042441a2882221841300c20a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe48a4eacc6e2c8ea402c8a064629505209051022cb884236028421218200a) c3lZ)
 (c3lU 0x21805d159d95c994a11d4e0d8c85090c06c284d9d524ae34409a3482c5d0bd6182c34102678ab9b9900ba01420c429108886085802b610c069) c3lZ)
 (c3lU 0x20899d519221cd141d8421950514c0c849d8e1644a81269a9255b81ac90a44c152093012587ab496ea08eac2168475134940ada9500e609e552122d25941b884cc8421925ab7831469a86492131050c1028db040610a08c0540e9) (c3lN (c3lN c3lZ
 (c3lU 0x10c6eca6808cceac02ea4408648a2643a1b481140d008604504284062c019400a) c3lZ)
 (c3lU 0xaaec88acee62d02c0e6e220864464a9e011c703090881248845026021420a00a) c3lZ)))
 (c3lU 0x3a43028a433a029a889bbbb219010a2990549b25940ab8684843a56b8729070b08ce030865374ae121102c59ce89215bf42103cb418925ab830c80137b5a692870408d901240ce28187084142302061240c9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa4e8a46c06480caacc0c4228a687c6930101699060225020c1440a408a00a) c3lZ)
 (c3lU 0xd0e4a88e0a26a8c0cc4cea86624620a491210c2c02a1082859c340224070009) c3lZ)
 (c3lU 0x329b810b3809b2b21420bb3a809aa12194d93b29a450489d006a89b24350784f22145b184c049408225203102c020c049) (c3lN (c3lN c3lZ
 (c3lU 0x76326427751805765486154024313272b1398a065c6d41384120908492e60454048839024207002a) c3lZ)
 (c3lU 0x28ce0c682e68e2c8aea0ca4604a648310509100af888064122501600c403c00a) c3lZ))
 (c3lU 0x21180ba92a41abba334300a3b2891a0191c33d904a28bcb4113b9a18274507de063c010c102ca089048507b008a016049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa2c8f06ac806acea88ae00482644c63959220c8060c5204121840b008a06200a) c3lZ)
 (c3lU 0xc0ea8ec026a8ae468caec4c0462a8206588101300c81480a7104e6248128009) c3lZ)
 (c3lU 0x150dc9915d911d44c261d59058c9448c0a681d6e0c524d53045891a034abd17a4096253a0718b919448c853006a3574021801ae69cd20568d93010adb4d0439d1d1507961b43205aa1e0e1921210c02a0884460443034019e0e9) (c3lN (c3lN c3lZ
 (c3lU 0x690eaceac0c2ace0aac8e422480686550108c92088281866a2901c010605400a) c3lZ)
 (c3lU 0xf0c420a46c80e8aeacc6c68a208642504302484481a7864504282301600c800a) c3lZ))))
 (c3lU 0x41b42c3301aa32a00a11abb00389290a181543dc8b21b371240689a7b51436c40d407536e82ad0d841a15025e0a9acd9b0311905d0ca2c3b6002a7b2194386a56ba053d6121100e8186044823802220a80c9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcc8a46c044c802ca6c0646a828a3c69181016a0288450229824415012400a) c3lZ)
 (c3lU 0x30b842a2bb29a9a3b339a81b1900a11208a53dcc301956dc4017049a2b563ad3805141018e529284a02241821140c4049) (c3lN c3lZ
 (c3lU 0xecc6cc6808ac42a6a024a8482790160107cc04a108c08225424883a009200b) c3lZ))
 (c3lU 0x437646762610775652574304521033412804a9352167900225a01411062da880664029011404c029) (c3lN (c3lN c3lZ
 (c3lU 0x50c68ec08ca82cceaec42a6a424087803300c808488306185042e615012800a) c3lZ)
 (c3lU 0xee6ac6c0acae6e8a6e02c20884a424786159500ab0080644242828225004c00a) c3lZ))
 (c3lU 0x6426723558749076547601361325013244a23857069b7d6845b01083049024c3a4842501140e0029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x64ec804ecee8a0caa287020a6824c6590124ee008605084d042432018411200a) c3lZ)
 (c3lU 0x10064ce8a4e268e08caed08ca28a460643831203180a4090271c4c008a046009) c3lZ)
 (c3lU 0x3aaa3b41b43a029b303a8b2a01a108911a43398158ad4b4504b79802536a49ea886761442acf293711085c18ca5612a78a20832dc8a13c54e9412b71538a60429e8807d5128102860448823210a0e001c0c9) (c3lN (c3lN c3lZ
 (c3lU 0xa30e08ecae0a468ecacaa6c804248634112050229b480a6285402500c804600a) c3lZ)
 (c3lU 0x4566156055461166022034523134264a95031b7c45019861586b0089080a6084502320a804c02a) c3lZ)))
 (c3lU 0x688367375015462176652074024451332b423019a765766630d08a0374f24e54c405ca4d6ad1a1c198415b054c38a2b7821897b2345618076e03bcc3209024b0081450c2061a01500a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcae80ec2a0e62c86ac2ac624844a087a01107090c0284470042427a1a008c00a) c3lZ)
 (c3lU 0x17630770816438466147563525052413220314856a79ae8888e7562a5308d695019ca295acd242d2182031cc0955abd97284634917b5082b4240d48130107ac40a109202a41c01060a9) c3lZ)
 (c3lU 0x6767745636503075657540310241224133528410697a95023096c2a5147212a44281e0654e9892538545398ac485a14a5089813697a052b940033c99301044a4080646028212c04a0a9) (c3lN (c3lN c3lZ
 (c3lU 0x2e0ce86ecaeac02268ecaa846048265411221109044caca105403061900c200a) c3lZ)
 (c3lU 0x8c2a6a40eae26e8c04ec204c28864a761b0a0a409884443201501060c202c00a) c3lZ))
 (c3lU 0x653706264758614706345726103423251397461a28058469116c0725482eb055061824e9d2c54a1010c23929885b4d42208c51938a2b470842113c092d5120a0258040622808a0620a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe8c226cac6280aeceb00c048486a625d1328088442434022221410c0b804a00a) c3lZ)
 (c3lU 0x678540635275421764076654105132432734b8296015c1009341114f0a0a22884850580310288029) c3lZ)
 (c3lU 0x47368746325690750457613401643212589b176503a4a463206c912204f6b4885418d206409ed6910980813b2a4c59d21114a9725410b68a40123c352028828484884421d010c01a0a9) (c3lN (c3lN c3lZ
 (c3lU 0xae4c8ce2b0ea684cc6ce268640a2495012050509088224ce30223819012400a) c3lZ)
 (c3lU 0xace8ea0860ea2ceacca6060244848638033c8c449106025200a409207002a00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa2ce826aeace028cec60c082446648bdc121100e8126042821240a806205400a) c3lZ)
 (c3lU 0x527465237065334567810365014214236621043958baa840c982f480c40430318282244184142029) (c3lN c3lZ
 (c3lU 0xec48048ca4e2caa06826ac2649969411204c0288458040c2982221160c200b) c3lZ))
 (c3lU 0xec6d2084cb0ae42caed00e6240628a4686b2c8f1425720c56150aa1c258ee180a900a91d3db44c8a1517146ba2508990e282cf2496a63411c0446019c9524e8635848b8b54a9a14048905186b0931574a90802b821457180f008c081848824810c109) (c3lN (c3lN c3lZ
 (c3lU 0x312ba0ba30433c1aa1bab0a8319a091539a8c5934862f31210a965283b7c524a58294413928c080650824814406201c04a) c3lZ)
 (c3lU 0x46850561478674718742373120425364b81502637ac2e4598096010c5030b168a058008a06202c02a) c3lZ))
 (c3lU 0x6472605176434756506502340714133222457b6398017e6423436ae924c06fb080d065a2d4828dfb814cabdb141a00bf602520ba18645397de017b83409044c4083849022410c0e00a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x84ce2f086c0a6eaa808e4a624c86025c012091309808608188066d240c22400a) c3lZ)
 (c3lU 0x68138562178630764612575005424332151a2079b463b4c523142412e96c7698686ca14284dd92c4870d2ba48c58135c60e0982501a7364b121a26ea9302164d718342a61d50c409ae9860943b5a518cadbf0610786ba41395b7e0a3e8511104890883045022806401e129) c3lZ)
 (c3lU 0x20a9a8c230843b81a3aaa333011992a0909cb53a28414e42d08104a29765b9c65800712ac43749294941ea2d258c0566212082134da8d1bce21483164970258a9c21a18cd30083060445024222811a0260c9) (c3lN (c3lN c3lZ
 (c3lU 0xec8aa8c8c6eec0a68c300642062844b403209124ec482841822218207000e00a) c3lZ)
 (c3lU 0x3b2928231a128b290198108ab21a34b9d42a10de1f4423b846a29510c4002782131cc489026a04122421600d008a04a) c3lZ)))
 (c3lU 0x2a33930ba438299923a8b0289a91821349bd8d102a43a9cc08b9256037a475190112c74a8416ee66300a81cd0615a5cf2600d4a3d82931b861c0753a296108474e10b603028c08a108425742480a208c0c9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeac8cece4046a0c8a702c2460a4868358104300ce169088a04282c014405800a) c3lZ)
 (c3lU 0x458762657350766635044187130242153269358174bab29024f1722b484c165e045c542ac8e252c1908bcc2892031dd9903298b50a23461b30063449110ab894058041430410a0860a9) c3lZ)
 (c3lU 0x6527543476564770450766313410253121b75302a68994208d481209054f068484282601a0092029) (c3lN (c3lN c3lZ
 (c3lU 0xe8d06a80a6ac0cae8ac28422c4680654030e0e0084482858043035a22409400a) c3lZ)
 (c3lU 0xeaac8f040c4e2aaec08ca68026246858094411368c249040c38026020a05800a) c3lZ))
 (c3lU 0x20d499d44d9159d2141e15818501084cc80e1aae5055dc2d210d4bdc2031abdd0c29052ba734167e2107129012f508a04222822240c801c069) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xea2400ce4c8a068cec88a8c6a240265805211088c8091270047c2842220c200a) c3lZ)
 (c3lU 0x18095991d50c9a21d14d815c50d444c881c8e51a06c16fe88c4125b38ca9d5cb0b834ab6021597bba075805501091022e408288124a038e069) c3lZ)
 (c3lU 0x65465474371584547674360123231520240157b698aa0a08d80b1050c0a808144a0444412378029) (c3lN (c3lN c3lZ
 (c3lU 0xeca68accc06c4aa280042a426887dc122083261040e3082841140a805800a) c3lZ)
 (c3lU 0xc0eae88cac2eece088ac6248a064265441281111024f068604301a809204a00a) c3lZ))))
 (c3lU 0xece2cb04aec6a70406aaee020848c6428953064216ceda422e8c8426192ddb20452918c84323db64089145b78036a965c107f2108300c84480a4902501c8038089) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca8ae20a6e4e08ec48a6c064624c2a99392810448426485023040a208c01600a) c3lZ)
 (c3lU 0x1764624567643264580537072345032113428ba57096b09180e1456ca27315a034160eda5c906ac08621a405cb3a90d570981738ba52694aee119811409043024f4482220a0960680a9) (c3lN c3lZ
 (c3lU 0x8ca42c46ae84c06066ac4822a9785048c02a089108644302521280a200e00b) c3lZ))
 (c3lU 0x2c21b0223ab283b0a9b3923901190a18a89304dc2a53c120e006594138a7b8b4161659104d008908463022240a8032049) (c3lN (c3lN c3lZ
 (c3lU 0xeac8e6826c0e2cca2ae0a208464a865a8143d14090882264032020a0c409200a) c3lZ)
 (c3lU 0x6755714065747656252314230134365148207a9c37c012031410a100c98481267450a2880c202a) c3lZ))
 (c3lU 0x64547862156705237660345312531204413a8072b597d8d014811130448c08226404303ac04a029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6045505627657167846583214301423a5298170634c2e53144118101cc04a108ea60230822410602a) c3lZ)
 (c3lU 0x6750465102476713434862570353124268b09a237154be088462e4a12d0976e8609a6042d490def288352c3024b8d9deb046693874a0b12b7601d467109090a029308486105802a00a9) c3lZ)
 (c3lU 0x605484375185760764645367341202123a4902b56173a0d4212e41146ac973f0b016e5d28da0068012435c923d1828d052420512364b89aa084259012050c1012e4a8a033010c0540a9) (c3lN (c3lN c3lZ
 (c3lU 0x6eca6aec08ec2caa8c04428440a86638a14032409027944602280c802601a00a) c3lZ)
 (c3lU 0xceac80ea6a908e0c2ecc6260624844b4091110e6c40b0482881258025001c00a) c3lZ)))
 (c3lU 0x2871573064868647803526530412315249b126754830740c09b854028326105204c024210a04c029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2b93a2b11b310018aa011aa0b18a5a93cc3018d62d043048539b2a61c58055e0d1610129028c05904222a004a03804a) c3lZ)
 (c3lU 0x6752677106264153750473154503143227314a6b8502ada8220a3687124ed66881615298c0ae5ed6901b0d3d9a29045a20131349b26058ab6801b8094213c2c40a1449022813004c0a9) c3lZ)
 (c3lU 0x1a3b2b3a1a0b32ba930412309290819a25834940d1acbf4a05972b863401984145303048c02a808245b8250086062049) (c3lN (c3lN c3lZ
 (c3lU 0x39b88133aaa3312319028922198aad31c1083dce3b144ab657198320c7022985b481304d208846024141c00b002604a) c3lZ)
 (c3lU 0xc86f0cae208cceaea86c042a066482588126100ad32a044c03080a409804600a) c3lZ))
 (c3lU 0x26488456176352706354047503145321260ab78943158864a0e68ca1172251089066e05491cdaa208700d1ba35c102c3e0c134b8721569a8800e1a9900684260451044822212c0540a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc03070c0eacea4c8aec90a846806225411301089024c04ab284864011c04600a) c3lZ)
 (c3lU 0x605776506576456486753014231104232429713a85b0c16189809421094d00ae2608444304112029) c3lZ)
 (c3lU 0x4678017684537632862165405322015431904568b723a5b4406e956b24c034ca092a59e06d408e9c11415c50a4b82b53902a2b81a497065a72053211103084c08be042610c08a0380a9) (c3lN (c3lN c3lZ
 (c3lU 0xc4b0aeca8e04cf06cc0820842686a25473300c08a4090282422821419814400a) c3lZ)
 (c3lU 0xce2c0c20eac8a8a2a0c888044a66427c013650188848488306805020d200e00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e70caec0a8ae4c90e02c6082842a474112a7140c42a1040c3081120d006800a) c3lZ)
 (c3lU 0x71460624853032466755864752304312154910823b6aa5b3010ec92756a434da20669086de180e9e0c231dc2a00953d3e09436b854102a7a7c119811421048dc482241227020608a0a9) (c3lN c3lZ
 (c3lU 0xc0ea62eca0cb0e8c864e442886a6403a01409060c1088882262058035a0b400a) c3lZ))
 (c3lU 0x1c423830ab223b393182a293012128998c0d2035acb9c464221748ab3256089682c0b753042ce710904a944ace51a022420302c0c95b1d244a023126987a0b5387e02d785061012a1088242220a1300d80c9) (c3lN (c3lN c3lZ
 (c3lU 0xe8ac6cee8ac0aaecae6020682264845e450a088282859040a30214808c07000a) c3lZ)
 (c3lU 0x456268572017587345763540031463212130469a7b82c1a3059b1208c04a0268046041814a0c4029) c3lZ))
 (c3lU 0x6021810645827364577513865433241023b1540976a2783500c936e7420a4f02600a1da468d501dfa601448d5b9ab03be2c038769ab405177a3818030a1050c04a2084864213e0c40a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x460e8caea8ec0ac4ce206a28024684722115100ae468884283800e009403200a) c3lZ)
 (c3lU 0x7643751656304677502896440151232433679b410a25b3cd0090c2a1452e76bd8426dca150e85ad9a50229b493c058d8b4887390b21468aad4909a8712101844a4142500e003202c0a9) c3lZ)
 (c3lU 0x1591e181d8991d461495941d0084d0cc4916058ca6e81979a24b55a84118a4c0302097a358b42197a22594d210c20a025024501a009602a069) (c3lN (c3lN c3lZ
 (c3lU 0x68ae6ae4a0ec4cec820ca864228786d601012d00a104984223c020a08600a) c3lZ)
 (c3lU 0xce460ca2c0aeac8608c4aa088264247841517028b008a262025020c18804a00a) c3lZ)))
 (c3lU 0x3657015706502756246753542413410326897a3512b06d7104d256268e150db220564ac50c1e29b6241244bd299085b6b481032b854a9766d4581a014110c0c088a060637809408a0a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xac8ace06ce60cccae288a680422a4478054211d2c0281868444826010c0a800a) c3lZ)
 (c3lU 0x416387753658604757586540023412231036a217945bb0a1a1a990429028244c4428304260032029) c3lZ)
 (c3lU 0xc2b8322bb33193a293b382199012188aacb8982545b40d80c38192546a708c3015181060ed090850440a20c132046049) (c3lN (c3lN c3lZ
 (c3lU 0xc260a4c024a6eac2c484a6206c89881223140a409244f840638021410a00a) c3lZ)
 (c3lU 0xc2c868e860e082cc2ad0a0a8a62444789d301060c409206305082440a205200a) c3lZ))
 (c3lU 0x35670761526768046548023420341315273406b25a1978a823811668c04b004122901a41180c2029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x108ea2c4c60a4a8c0c6eaa0c464828635172410a0c2090888468023008a06c00a) c3lZ)
 (c3lU 0xc8c8e2ae8c6aec0c270090aea64204847522ec6508b6da40e4d0841e1ae96f781c212bc809b5d5f002924597103b6abe0033841421203190e1c14410a0a8086089) c3lZ)
 (c3lU 0x7476826727506156334574065011324325746a2b1803a108c10e4b42760c94150c096051ce5aea7f890ad1a1348b85d090e059b42673180a0606390145d2a0c02a045203081120860a9) (c3lN (c3lN c3lZ
 (c3lU 0x4eca2e0ae80c86c2264ec862a0448a7821409113084a5c8825404062220b000a) c3lZ)
 (c3lU 0x4e6aec0ac4c06c90ea2ac08622a464984f600c80b004382882141500e009200a) c3lZ))))
 (c3lU 0xabb0233ba31b0ab241aa8b801129899234d281a10bdb1a421375b849a6106a40532cd030c80a1082456040a1060a2049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec704c2ccd04a60aaec08086a862425f4102281280c48842428623012804a00a) c3lZ)
 (c3lU 0x22b1821bb39ab43a30438ab2900a90a11dc0951b2382d5b4069b4875a6213ab810d8112e4b0084242841620a182058049) (c3lN c3lZ
 (c3lU 0x8c62a8caae40eac4a26c806825851403288c80a028287641180c203200e00b) c3lZ))
 (c3lU 0x995dd1a014dd0982055d914c10c5484c9c85aa6c14e2486485b22bd49018c8f4917089246a31b8fc9036272f14084b17d046c21d0e5a9463d201a83c4d98a1348b181018743265ab91012349b044a108c064050422c1480700e9) (c3lN (c3lN c3lZ
 (c3lU 0xc3088eea46cf28d0ae8aa6840c4263821441203088c96a4062031020c06a00a) c3lZ)
 (c3lU 0xe4c48a8ecaec08c2468c2a06642b4111090a3044b3484868054240c01a00a) c3lZ))
 (c3lU 0x6381744203785640576965840512124333894a57b2067f7a012c349650e06feb2010595e0eea41f248830a14b982dc3f59087a2063b51847f32054ca82881642434019012210c0700a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8ceac80c68a02cece6aac624a4208658034112091409048c86663101280b000a) c3lZ)
 (c3lU 0x3118a2c19a833c2b3021bb1382a09218951dc013b0ca5d890414a609b3827acb190a48c30740f772a30252c158688e2dec444ab00c255b9dd4848792b3a41085bbd019866c80b0065052040a28210c0c80c9) c3lZ)
 (c3lU 0x1941595c90e185d811e14a1cc84d10c480995e2c268d271320042d10b5b9a4e03415ab463789029cc6816d2642af0093a0c26469c80dae12739209539a2885b4ca614104863b5a721990183811509221042a089408063040fc0e9) (c3lN (c3lN c3lZ
 (c3lU 0xc480ed0ec02caeca848aea026266485a014d31288888444243102a024810600a) c3lZ)
 (c3lU 0xe4ac6eea080c884c6e8ea8c64a02265803601181049024c9c46231020a10600a) c3lZ)))
 (c3lU 0x70264506372446518685735613523142047b60521a397635416150432e6c8ec2a0a98c41e4916dd55012a41338d581b9888298b7042651a75ed40c13082566eaeb9a08dc0969a5061d3b0141d130c85a3b8848258b79a12036740505889220a106804183022481280f6129) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec204eea6cea68ace4a0ca206848427803425358a2081458040a2060c208c00a) c3lZ)
 (c3lU 0x7256065415745468575326073021326419b21350a768b34303841594c029282882442300e0052029) c3lZ)
 (c3lU 0x3293b102ba2302b39bc23409a018a90994305aa1bd48ca3a414136b987a0594444390107cc08ac080662051030410a049) (c3lN (c3lN c3lZ
 (c3lU 0x3b23a9b10a829383431b200a9a20911b1cc10852dbe3a50a34029b51876c72615ca911304494044238026020a12408604a) c3lZ)
 (c3lU 0xe46ace0648eaceac802ce20a862648580349cc409085023c022420a0a207000a) c3lZ))
 (c3lU 0xa8c0a6e20c4b0ced06a8eaec206864824e2a750128c4fe10514059ce26d09d48781ba085c2c9339a0d21a3b08629547be0a988144f030a04902850490318222089) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xac4820cca68a0cacc620468862a540319cf008508064c042426814203200a) c3lZ)
 (c3lU 0x3930231b80cab3c23a932a32a98920091cb98a3052c160050804316a7b258bb2919803089014c4088462e3c00b0052049) c3lZ)
 (c3lU 0x75647834065342502615765721316023459a1067482ba1281988140d030a026103e8112086054029) (c3lN (c3lN c3lZ
 (c3lU 0xc20ea6cec8aa908ccea0886a4420427c0111108300c9028987c443022204a00a) c3lZ)
 (c3lU 0xa64ce26a8c0cae4c80aae0246248c87ba1012c105024c420610c08a06203800a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xee0c64e6c084a8cacc2ea802a24686582160f190d008444c02a025014203800a) c3lZ)
 (c3lU 0x1674074685683045653327475320214167601493285aa93501209085050e3498048a2c016004c029) (c3lN c3lZ
 (c3lU 0xea88c2aa86ce66c2a4e6462c4024a81a0112101300ccb864038021420a14600a) c3lZ))
 (c3lU 0x462037567172866570463715153240342391b25076488df00ab224e806d751a5091d08c6a19426368320b2a4813d9d46302c7108b4a53928ba01b885111060c1082272c4822900460a9) (c3lN (c3lN c3lZ
 (c3lU 0x1036776561755485601464522043123207a84513b9c51641103089030d0085e4844283242821c002a) c3lZ)
 (c3lU 0x33c3922983bab1a32c31bab102a21891092cb23dc051e1332015946b708a3c26621b8504303084882241a1500a8064049) c3lZ))
 (c3lU 0x368375610745740473465387021612532290ab7163457ae2240a56e82d274f4442ad852894c1e1e50253c1d5b292083dd04607b3164a8597bc065d072090a0a808584c02421280320a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x22b329b18923020233190882a1298d14822b1c5e2d188182a6347590c5e2854031a1054d00a6a4c043040c10609804a) c3lZ)
 (c3lU 0x58246730785410867362765410235134250b82a43761b8ec03818ba460846025014208a04c016029) c3lZ)
 (c3lU 0x60751605553445775746602342323101641852ab93069b3043362f508a40d3560442e95e12458a57a20c1925038cb2cdd023763a045b8219b8027c0120509094082881471a4e008c0a9) (c3lN (c3lN c3lZ
 (c3lU 0xc8ae082ae0ec68aea470ca264860c43409205141083030c04a6a61052019800a) c3lZ)
 (c3lU 0x48a060e2acaeec06ac84a2c60884265813501088b688846024c042410601c00a) c3lZ)))
 (c3lU 0x826457786554106174701267305213324123ab65709871692168742cb0124e10342994662c900dbf8585082b921dc3389032a7649218b3571a03580562b050c408982c011210c0860a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe482e8caae0c8e4aa6ec6ca0424287a01501030c5a4a022820619412206400a) c3lZ)
 (c3lU 0xac48c0a0ca6ecd0c68a20ea46028468438053c2e009108a052048444803a009) c3lZ)
 (c3lU 0x5604172448576063230645673210314257b306124a588324258054090a2b384502441c010604a029) (c3lN (c3lN c3lZ
 (c3lU 0x75624372435201676506354213140a74358912bc6c01da6918100690288454448a43031005202a) c3lZ)
 (c3lU 0x2ec80ecaac90a28cee0a26a40684247281103044da480a44241834822207000a) c3lZ))
 (c3lU 0x8556026750367575473466183401423128271a496b357aa8438094031f0c80a1082441424c10a029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc0286aa4e8a06acc8c46a206c483191045022cc0b0e61052026005203800a) c3lZ)
 (c3lU 0x568445763786568742173860023143251021679ab345a6720d024cf35668b4cd818600c9d52ae694943304193aa55cd29186921b0354678bf008d9b1402a026c014206405802a0160a9) c3lZ)
 (c3lU 0x3a42830b32bb1a32a113ba019901218a895c82b9b20c4fb910964517a38b2a25209181012e8692084846035010c02a049) (c3lN (c3lN c3lZ
 (c3lU 0xa048e8502c8ace0c8eae26c206648a5301043038ad482244842420a18811200a) c3lZ)
 (c3lU 0x4e8a6106c0e8ca2ea8e8cc2a2804647241024a028c86205563082840b002a00a) c3lZ))))
 (c3lU 0x547663726543850146256078011243253913745062ba66a844102b256cf46ce81862ea40dc8551ae01a59824390ab4b63032861903427a56c0063751084c0aa208904a018810601c0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x9321a9b832a33933b02290a98a1da14828bc35624c01a540623718bc4d083534a048908684c03402a021a18804604a) c3lZ)
 (c3lU 0x14d9159c9d4da0981d01586140850c8c526049acc1296bba049bd8834922d5762299147b628a30aea073e2509094858031020a0a808601c069) (c3lN c3lZ
 (c3lU 0xca8e2c40aacc8ac42668a80427845429012e009088304143a62181500c800b) c3lZ))
 (c3lU 0x1ab23ab032400bab19aaab3981092190a12318cdac53c407009185a4670b28e46053330449048828504604182c80a4049) (c3lN (c3lN c3lZ
 (c3lU 0xe0caf062c4ac8ae506ce882042866a5a011c103e9026084904603042a025000a) c3lZ)
 (c3lU 0x24ee80accea80ca864ae6a68c264043a011110a10449088c082267858028600a) c3lZ))
 (c3lU 0x7562534767453156535076301346202414058b9621737ce0398134092209048a07d020a08c064029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2b3b31b8239a00c2b32aa0092892191c08354d92a1e18198ab170429368c363158a7411140d00a4860246040c09805204a) c3lZ)
 (c3lU 0x846841752745476650265645321320137b9120368a4bcdc0064ceb2150377a5900e042d66990ae6b022a5993c50835c5308894a6b01372bd04913010a1049014a4081256628a1180a9) c3lZ)
 (c3lU 0x11d59d81950ca0d9d059e14200944c48d040c9a56de9271308389504dac324df251b0a963485719f04a122f66a514093c89046414e92c9a253908c20532d8c91cd220540139a528b79ee0e365518094088c8123022281241180e9) (c3lN (c3lN c3lZ
 (c3lU 0xcb00e688ca042cf0a84ec42260a864d809110a248425aa4143402900c407000a) c3lZ)
 (c3lU 0xec62a0c4ae6caa8c8c84642a8027901058c40a2081480a6105ac2c211200a) c3lZ)))
 (c3lU 0x32c21c02b3a142b10b83b1ab01a09189215b509844abb864c08259b61403a6ec18372500ac08a028304c015808c062049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x104ace4c06e882c0ae6ac208a62468c5b134050a080c5884422c022812409400a) c3lZ)
 (c3lU 0x1d9d5a0d00955a15095dcc5000c98448d1098166a0eded39114dc0aa531b859b2124196b852703b5602fd19221084a048606821420c80b0069) c3lZ)
 (c3lU 0x56301637536407544073686512402532189572016b3a95661144522100ada8806302248150092029) (c3lN (c3lN c3lZ
 (c3lU 0x470160535326554666235410143276a4b810395c79409a8111104485080c6365c03080a804a02a) c3lZ)
 (c3lU 0x8ceaeea6c0c2ec6a108ca0626484483b6100ac8881444228221818404c02600a) c3lZ))
 (c3lU 0x655683186750760147365754403213224248b5a1793083e91120e714842b709046292141a6dc8e1308659cd0312c20c0a0a8904a735182b846131a01497028c2084a3022441880e00a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe406ce2c0caeca8c8aea6a028268645a0143b144c048825803022482140e000a) c3lZ)
 (c3lU 0x10cc8aece6ace26ef04080ac6048228a65e831110249204583081840a800e009) c3lZ)
 (c3lU 0x654073254576695831076421123463205326748105a9a3d00d370b44c8063495412e61689180c6929823b5ad04c121d2310610235689a7ba5020bc413010828228144244121f80460a9) (c3lN (c3lN c3lZ
 (c3lU 0xb042a4ac0c86a10eac8628406ec2685c011030f8a4098081271048422220c00a) c3lZ)
 (c3lU 0xa4ec8a2eca0ec6aec480e064248826b9a5402a0264451029014808a07001c00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x413aa13380b89a2b9ab430289a31a112cb4580d121e2325447860529a13c4a4698c7501230c1060438020a15012201c04a) c3lZ)
 (c3lU 0xae68cc6e2270e8c8c30ea60420a448a74086caf17234b081c2486ea1d58e921031a0843d5934d3f2058432109a7b5a7400f8053088f8610520282224142114089) (c3lN c3lZ
 (c3lU 0xec8c046c8caf0300e88ec02aa62684584f2110a0e008905603042c022218800a) c3lZ))
 (c3lU 0x63451772546207656408863401341225345306ba1879891802470d432b68113a602e80dc654a122d48800a453ac935c3b841576b3109a248b102345cac09048305022061901600a80a9) (c3lN (c3lN c3lZ
 (c3lU 0xa04e90ec06e2c8acc0ca62648084a27c2118084881270e4c02a015009406200a) c3lZ)
 (c3lU 0x33a2c2192833b2b93ab2339a09902a118992cb245d00e10190235946b8a01c203112070a1050dc8822814424412038049) c3lZ))
 (c3lU 0x70610367453846476437756550124312203145a2b8977a8a04ec4b4077308f4c908e124682d5d9e0909138c4d322d9bd1142a582b147039798215c0114f0b09808508227004182600a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xaec6c90c28a06ec8cac0e0442648a634e5108c10a4890428221415009803200a) c3lZ)
 (c3lU 0xa11d59c598d00850e1c16054c5409098ca15c1ad28e6dfc421d8d144a3385aa32415683b09a24b0c34973083464ac16dc6828961d80652ede0c20a11d45cb835b80a825ba9806371b86149841207090da280c4142300c401a0e9) c3lZ)
 (c3lU 0x1ca09590c15d8d05961581d9c10c4850c986ad64dca12682b003cc1a32d90cce5403b06a21584797ca4140e46ad69032d1405580e46292de67a3213b00a52cdc4c71a0a6b580793429982c161d1030a093058008606405202a0e9) (c3lN (c3lN c3lZ
 (c3lU 0xcec4e2ccb0a60e688caeaa208626845c01207178a109028c062058041228800a) c3lZ)
 (c3lU 0x658785468346573470156431223160206237b841a5c3c05d8054092c1012c40a029088905a622802a) c3lZ)))
 (c3lU 0x76465764510671370567844325013324240758b619a36f0920c12e5708a62dcc6428ac4d5a5d01bd8c4305ad4c21b8b760d0801592376ba6f4191a0142114ec508826084842c00320a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa0ae828ecca4c84a6ce0ec02644268b80334d0b0a8082451044242812208600a) c3lZ)
 (c3lU 0x7827553605766350681464270341421232a47856b139b188c181f281140d20608442250184064029) c3lZ)
 (c3lU 0x28343aa30cb9b9b1a3a32a302190881128c4992bb025c39e00b3a69520817848c03209105091022a8497840c242182049) (c3lN (c3lN c3lZ
 (c3lU 0x4a62eec80e48ca70e0ca80264648c2b8e560911090844243025022210609200a) c3lZ)
 (c3lU 0xb0ac6e48ca62c10aecc0e02626848a5a4d5030a089045028216011802a01600a) c3lZ))
 (c3lU 0x46506820173607452537446712343502194638a7102b78440d80b501044c80a104503e8206034029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x621654747407543738606054321532127813506b49c64a25959405082c026405a030228809400e02a) c3lZ)
 (c3lU 0x11d5988dc615d189a158dc10c8451408dc5022c964eaa64a239a94c20d3054490648ba9237610bed029901403050a228488145e4118092069) c3lZ)
 (c3lU 0x57368675386054065267185441204312365ab1240973a2f105341024876cf3f044a42285ed4c928b0495d03109cbc251904a0b62a485379a22035421251088c4ea809105803020e00a9) (c3lN (c3lN c3lZ
 (c3lU 0xaec6ac0eac2e8a68aeca2488646043821411006b0081480a6025ac2c015200a) c3lZ)
 (c3lU 0xaec6eacc6a0ec8aac2e80486228404790148105100cc308424063e421802a00a) c3lZ))))
 (c3lU 0x2b9332bb2a381c101b33a8a289a211900c4b8a3102dd3590923051a9864b263602da054090a09028888606204d6118049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xce860c42aecaec6e8c0ae208a46428782375100c8484a040620a1840c209800a) c3lZ)
 (c3lU 0x6834056875245467627063710543212135a810394267ad603545b084c80a028448285203900e0029) (c3lN c3lZ
 (c3lU 0xc4ac2084ac8aa4c20a8c66246994143d202c80a2080a7002901a20c405200b) c3lZ))
 (c3lU 0x11b3ac30338a382b1b38ba0a0a28119a959c49502b8b475640a79325b84018a8c21a1140312094e7004180a4092070049) (c3lN (c3lN c3lZ
 (c3lU 0xee8c4ceac40290aec8a60284c60a625809403205181060ed05043020a603800a) c3lZ)
 (c3lU 0x32813a1bab12109bb309a109a82a298814d3a34617d006258b7490a3c33281505042c2095088849044823e1a00c404a) c3lZ))
 (c3lU 0x653405867607157347644361423252019b53047a8617f90452ec05746308f9980812da0dc946a00a415099284ba343f742248539a20b768044858114093010828a050245023e1c80a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec8c60eea6c08ea02cc8a046a4226494f1209104c0491082870208a04601c00a) c3lZ)
 (c3lU 0x73505642065467867143572142321530416b0953a78b95210f476850c0337691218d26ade040af1106540a3492bd9de410c732086b495abc609980b421180d00a206404822841760a9) c3lZ)
 (c3lU 0x293401babb1b8b0422c3212aa0909a0190c59c92a303cf0b002053794b68a9c260988100cd00a224604063d408a038049) (c3lN (c3lN c3lZ
 (c3lU 0x7256356464356160750421241335a63081974b2c744c170b030c248982501841600a204c01602a) c3lZ)
 (c3lU 0x10c86a0a8e20c8a886caee02a264c46589b4253009406105802a020c10606200a) c3lZ)))
 (c3lU 0x1ab2242bc30a283b38331a2a811a1118892a0434d3d9b710c2360854197ba75010de071209105404182c022808a074049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x84acb02c2e10eec06648a6048c64a83809352a049208825044302880c402e00a) c3lZ)
 (c3lU 0x29b3b80b2b0232ba18ba43b3101a0911aca0ab3985c55a144406a3981b542b3c82980515ac02a4060c5802220e0034049) c3lZ)
 (c3lU 0xc8a608aec02c8e64cb00c48e4062a6285c0109e9088446044423302481c0009) (c3lN (c3lN c3lZ
 (c3lU 0x8ca06ec650e8900a2ce86240a86ca25605048d8aa104603402a01240d003200a) c3lZ)
 (c3lU 0x6c0e082ceace6ec6ca6a8a8244806254112091030c0e0098087a4a029412400a) c3lZ))
 (c3lU 0x7563075647025854756307164031241234b5170932a883484824f712d468b065015a4a81c5522e0c06223d301dc492c170948b2971a534082402b82161d0829048905024e02421500a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x320b93221aa33a81b1a90a1289810ab58549c3e35844781205436abc64039901601023014c40a908245a041234e04a) c3lZ)
 (c3lU 0x4acf08caef080a602ea8c86a622840c65803418a409208144e6302230188009) c3lZ)
 (c3lU 0x8662543043476670164575020231514233a612b48795a38161aa34051088447004381840d0016029) (c3lN (c3lN c3lZ
 (c3lU 0xad0e8c6eec0a268c40c4a046a846283d0b22105086081448420c1440c20b800a) c3lZ)
 (c3lU 0x8f02cc06eac828c20cea64a6246a085403121044c888607004502b61c011800a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa02ecac0e68cb0cc8ea6a6482840265c01109012a809408226785060c209400a) c3lZ)
 (c3lU 0x1d89812195c4dd508555a0d81480c50d099e16cc92442a81433c2305c9a90d432126ba01574398a9a0658054033b0c8082a640142086058069) (c3lN c3lZ
 (c3lU 0xc4eca6a8e0a2ac80a462c88247b3140508a84864258041828410c06401600b) c3lZ))
 (c3lU 0x1c9d58e18110d9e15891941c40d054488e99d6c82065242088950ac84231dc830c6760ba91538490408eb1674e092251c8116da608c0569e408218d5b2049bc2c65015614a02789b58fe00fd43281014a086044b03100640580e9) (c3lN (c3lN c3lZ
 (c3lU 0xe8cca6ee8062cad0c80ea4a26284047809403205120c3080648439a26005400a) c3lZ)
 (c3lU 0x10eca8ace2cece202728ac840264684b881441316c0c8428306802481880c400a) c3lZ))
 (c3lU 0x46516563275064726437057123543201950a36874b27c5c0090ac0522e76fb494056a00c99d2df61243b09cc05a2d3e621250297a36b187d441523108300ca049108c082874a1840a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6a0cca8cce8c240cea428268a0659010c5028c10a0888286072619005a00a) c3lZ)
 (c3lU 0x2af08c6e42caa8ca80ef0c6648ca02462f572c6805158b088c96c19065e2b2601d121ab8cc35dccc0198b06752413bb308615662a84ed3762105842d228c9d6e0401a009acd4395dd24034b029671a38b82087601108d00a2089047a3142c01a0109) c3lZ)
 (c3lU 0x8426545624670471405370360631352122418ab073659ba149e0b1110848445203042c00b8026029) (c3lN (c3lN c3lZ
 (c3lU 0x846ccaece426008aceace026248a46943b0c0c40b2080c29024215008606400a) c3lZ)
 (c3lU 0x656553868647256747081412330425193085b61247c401698214c130100ca4099660440a2a021802a) c3lZ)))
 (c3lU 0x622451770562865643785206314504132a796b452031744e00d004734a296e85a028224c92dd59c8a81504c193db22b8148268451a29b7374080d4213110850488f24184062881280a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2a0e4cc68ec6ca4aa0e8e486c068225411121049006f0c8124422220d40a800a) c3lZ)
 (c3lU 0x432b9c2c338312a3a2b29b0b8112099a0aa5c1c900b3d912148b54a01679299622bc530a090488878014808606401c049) c3lZ)
 (c3lU 0x466280715861732547630657035142432871924b0a3692ce21014c3692e65111c02458a16cdd2a38b085a42d498903c1d510780a349256193822b9c340920481c5044122501300a40a9) (c3lN (c3lN c3lZ
 (c3lU 0x8463517474576476205300652134231ab428139056c6684dab1405102c0274048820612811401a02a) c3lZ)
 (c3lU 0xc8eac8aee6c8ec8a0026c06a4842265f0308501889045040c2241c813006200a) c3lZ))
 (c3lU 0x57860645347147584556436012332621045a1267b0897ac20d807301048a808286204424181f4029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x84c002c6aec8f0ae48cc66a248a0265881209150e008448124bc28226004a00a) c3lZ)
 (c3lU 0x674583681032764256470675123043512805b1326a97bf801b12305100ce46908890510488228029) c3lZ)
 (c3lU 0x45060276766757253560144313253014240931576b82a10251a09501042c408146a6190160038029) (c3lN (c3lN c3lZ
 (c3lU 0x65527453567046128066741320312542375a409618c742c3a01099045022d6881260431003400e02a) c3lZ)
 (c3lU 0xeacacce06a80ae2caca866482248641805421301088c50a028a02901c013e00a) c3lZ))))
 (c3lU 0x6584537671004658743655670214232312768a4b30956bc640a0716cf4922d488c00a91a145e4da50b004ba410d9b536806803a9128b4756ca07194b014a105044824183202060ac0a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xecc8ca8ea8c6c80ae20c606a6442285f0509102886080a4a02121c812205400a) c3lZ)
 (c3lU 0x8506574753468012754682732163312406b817204395af8185a014451210909088a048234023e029) (c3lN c3lZ
 (c3lU 0xe2ac8ca0c448c4c46a80826a63c41209121082a3690870049040a1440e800b) c3lZ))
 (c3lU 0x29383338b2a9c31022ab1a3aa1880a1195bc4d0a3299460c402570b841a3680c891241103018e0e9605102a00c4052049) (c3lN (c3lN c3lZ
 (c3lU 0xec4eace8a6a50c0ec0862028648a643b85419042c0244422821213010a0e000a) c3lZ)
 (c3lU 0x56437436614368507874602151543222a9318b5647c36585c5930082442228a2442301280e001602a) c3lZ))
 (c3lU 0x4d060aeae8cac48acec260a00868264257a1045018c08886442248150032009) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe4070ca2c6ec04f0a8caaa208462649601016d62a104843042a008a05802c00a) c3lZ)
 (c3lU 0x5766774050851240433676520125132430278659b4a1bcf48197100ea04882620504448302290029) c3lZ)
 (c3lU 0x15891d1a21d9451c8d41d04c4c0c9914928d5e041a49b35051053ab498da4fa6045a769b081349f2c05903048af060258014408c02601a069) (c3lN (c3lN c3lZ
 (c3lU 0x21566870675784346275604241533219384a765b02c783298b5408c40a026105804222441060ca02a) c3lZ)
 (c3lU 0xe48c2ca8c42a040cc206668a42a990f0a08507004844424382c822421200a) c3lZ)))
 (c3lU 0x2059d95cd410810dd6211859c0904d894ea1cd52da449dd2853c51c90320dbaa09836a508247196da0358e341090862858034010608c058069) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe8c4860ce0c08a2eaec86022ca6446927500ad408848126804283021180c200a) c3lZ)
 (c3lU 0x1686572439046776253465754321230145ba6128703b1b82065128eb56c3675142cd9c68a6012d82181598a454ab055b4141a7b8054963b5e461403281109044d006084903360ca0a9) c3lZ)
 (c3lU 0xc4f06e8a0aec2ea80d062d0806428c46a930b660ce34d8b08a299640d2c5d963115309cba05c14b1106b783465902197004d4b9300a1090a6022c0124086052089) (c3lN (c3lN c3lZ
 (c3lU 0xec2acae890ceae06ec40c044a286629e510248885084a038020c16011603800a) c3lZ)
 (c3lU 0xa2ce882c6e2c008ecac6e0624aa4649c59301026a025022301280e009408a00a) c3lZ))
 (c3lU 0x745665710848515743638075203623421b37a6840291872b0077092054caf0e14824610d681cae1ba884d2c11d820bc32124279ab65340886c245805692c0852018814211407002e0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe08acc904aec408e2a9064c2206a8654112051c0c04b1a8606405204880a200a) c3lZ)
 (c3lU 0xac908a6ec42a08cee48ceb06422460a924101300cb208845044ea118054009) c3lZ)
 (c3lU 0x32a03489c2bb1a31bba2823b118a28110a1d8c33d284d314843486950127ba6880d8114052291807004da284160106049) (c3lN (c3lN c3lZ
 (c3lU 0xce8628c46ca4ce00aacce0468a24863c63210a086043202c01821500b001e00a) c3lZ)
 (c3lU 0x22a9843a32b1b3b922a00898120b29939d94c50aa36215093210568b97ac408939014032acc047004701c012211804a04a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe2c6eaccae90ec06228ca46a8284065809405221042e029204503cc1120a200a) c3lZ)
 (c3lU 0x1ba4032b2a3c12b812330a1b890229189c3b5cd02118d3889098201a34675a46131211082f4282481842841418c0e0049) (c3lN c3lZ
 (c3lU 0xeceb086e0a8c2eca06ca802a6268445d312c100688280c44440a3080a405200a) c3lZ))
 (c3lU 0x71526496840163516762570805321234451076b9a24889d280e290ac6574115e440e0aea5815d21b4840591cb438ad449904140b87569328ab023d448908284a041a20618208c0700a9) (c3lN (c3lN c3lZ
 (c3lU 0xae6c2b060e68ec0ce8ad248204a628590148102cac660850446019010a03200a) c3lZ)
 (c3lU 0x3654746405763857664306510225112347438051ba92c12c08e832b4166d1838832d48e58629d3058924883dc52b2160c10c7084b192536bfe04d1ab014b008848706804424242060a9) c3lZ))
 (c3lU 0x677672160253460634547580051324132091b52834a678661146c30ea8416f04c0ac5d4e188291e58e040a053b2d993ca1882570b98164378e213a69501090c0281448810e0c40a20a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x182b3a1328bb2b4391ab0090822999253c20959cab62ea22942635708bac4d4252831109048f861058040a34020c12204a) c3lZ)
 (c3lU 0x1854955a1d09a155950219dcc0d048c90460929c18e56d4894da410d4b2985be0b048a095613b2b7a0634b9300c02a249108c044418410a069) c3lZ)
 (c3lU 0x63560478461244756750326715422330113ab809624599240d849421091006d008846103aa034029) (c3lN (c3lN c3lZ
 (c3lU 0xeac8604a6ce808eca48e224082ca647581204e388848424441140d008a02600a) c3lZ)
 (c3lU 0x68e2ecae0482a6c42caec24648a8075012070a0c02a0884440c38017a09400a) c3lZ)))
 (c3lU 0x2065777061575652646340373410142329b3012487566ed1084ec74093036dd6052c0a9165c4d9b890a4a3d90851ac36b20c24b680a53976dc01bc01083014acc9227004421500b00a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5167270136578674485314065132342a0473956b18c50929c012cca028507104a040a14209203402a) c3lZ)
 (c3lU 0x74065620553476756307152631241042332b645a8917b15025a011090129208547864482600a8029) c3lZ)
 (c3lU 0x8623672506734540867641570112324355091b264a838234118cd222d006401421281140b001a029) (c3lN (c3lN c3lZ
 (c3lU 0xca8c206a6c488c08aa4286a604c38c1205109012b0080c6b840618416200a) c3lZ)
 (c3lU 0x2048aee702a46c80c2ce8a8c6042a47403209141024f3080a44c2840e009800a) c3lZ))
 (c3lU 0x41b1388343b8b29a820a3239228118a9928a401b4d5bbbda201497ab608357f2451209014ea494081850a0c8046032049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xf0ac6880aca6c0e82ca8c4262480e47209052c10a0486064052e2821900c400a) c3lZ)
 (c3lU 0xa80bb029b4229bb22a02a0ba13191810ba840cdb521df344185491b36027a7681b901209043030c208447d01060ac049) c3lZ)
 (c3lU 0x219914a11d900d9d8945214c14c04c8851a04292c9e564b9119d1358ca382d0722257318624b0aa24442ea47228156d14c81d699080e05e6898b03c253190acdd10121165a23849b0a1a047803481178e109048882240a20940e9) (c3lN (c3lN c3lZ
 (c3lU 0xaec08ca82c86ee06cd0ea6240a24487c01121090a785104c440a30418814200a) c3lZ)
 (c3lU 0xe26c0cce0aeca8ca804caa488066243403141090c20b8a85048441821406600a) c3lZ))))
 (c3lU 0x431b380a928b42b92032b0ba021a10b992413ad1884b358490a0596b3241863813154d221012c108883822140a4062049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeace66c0ac0b06eaa8268206848442dc052cb110a209405804222141280a400a) c3lZ)
 (c3lU 0xd5a14099cc61cd591594811c0905890c5ed50c409a62ad0455942d3b20c8563087594a876b310abe0354d3028d00a188443402842221a0069) (c3lN c3lZ
 (c3lU 0x284ac0c68e6a4c464ca28a0629811245103088b088c06025b444806200e00b) c3lZ))
 (c3lU 0x284616278447547063570365531430221029b8731a648b0911a015010348828286d8406320142029) (c3lN (c3lN c3lZ
 (c3lU 0x8ceaa2c802e6eac108ac6064c46a843b430188146045084c02881840a206c00a) c3lZ)
 (c3lU 0x45475887168254607543603625211343295b8a1746c32471b2540908281868040624a1900c40a802a) c3lZ))
 (c3lU 0x75633636258465870356170402411254368401532a977e0508b712c0e9464fec832298814dd26e0005222c1b0815cbbe00940814b97265a7fe01da8b104c209104c42600b00520260a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeac8aecaec8c60682a8c0246802644b8034210450189e860c50228211405200a) c3lZ)
 (c3lU 0x231289b43a83281233a9c32b81a108a1914dd21bc300d66a2807182b63a45b9b4417464b2e208d71e820d2dc982066ae348214228dbb1d4dc38287b85923a160bbf049986e0082842240c2e02121300980c9) c3lZ)
 (c3lU 0x6314577455467604573065670123324212b41075638a987804e6a90216d533c25005d6d8e6082a7748120541acbb10cd7844439a60b27819d7049532a508a080a4c030809404602c0a9) (c3lN (c3lN c3lZ
 (c3lU 0xcc20d0a68ec8026e8ace28204a646a59016410b6c02a048c031022818804c00a) c3lZ)
 (c3lU 0xf2ec62ac2702ca80eceb006448a2847c33301048a8060824218a1501240e000a) c3lZ)))
 (c3lU 0xb993a833293432ba04209b382a19190a0a33a94d05c39744283172640ab96e608770d012a209028184902c007404a049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3a1331b3b9b030aaa1298829a10a1d2133d882c6238217391a0582b4c56143405281130a6c9808127004d040a0a204a) c3lZ)
 (c3lU 0x22bb041b22821b2c1b0ba33a908982912390a4d841d2cbb8541876a45032bb3f0a0a42c8f0156762a11124098ea055eb3c2090c9aa4035bd9c44863587b4102ab3c0a9c01110a2280c7c421810a0700160c9) c3lZ)
 (c3lU 0x676255074804633662587417023453121587a493210b94c21388f221050c408306085224142c0029) (c3lN (c3lN c3lZ
 (c3lU 0x8c4aeca2c4ce68c0e6642a280a69c01145023018b108486ac0c207001600a) c3lZ)
 (c3lU 0xe2460ac6ecaca08b02ec88ca0642847c01085060a5c9204884262a014209200a) c3lZ))
 (c3lU 0x3428b93b2a022b1b2b982213a009b1109a541d833a90c1341c03a9561287482483096c0553026b045030289a461ed16058c43b2d9524018c0908a423a98705618200399014d3224e008442481a010a08c0c9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x21354560736564056206213544136478b21a905c6ac41b074808b06105084222281500ca06402a) c3lZ)
 (c3lU 0x31ac2322c3381b2a83b3a10a80b918921b28c213d01ddd702d5b478a12630c04055c271410909084c028c260182130049) c3lZ)
 (c3lU 0xe4a0ac86106a2ace84acef08c82624461501211083048c0c8906402a0176009) (c3lN (c3lN c3lZ
 (c3lU 0xca6e40ad0a06ae8e28ae0088262c447479084a2091280c60429020a1440a200a) c3lZ)
 (c3lU 0x80a64aec8ea628f00ca4c2c460a4269423211140c40b0e8304142c009805200a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec6ee8c8e2700a84aeca2480a624c7883601044c78a0458011410a08c02600a) c3lZ)
 (c3lU 0x1342228c1c2833c3a3b228b90190b2129b2885994c5254b00e7510b23984aa9601bb89050830468242224144122086049) (c3lN c3lZ
 (c3lU 0xc8a28a6ca8c4ca480c26c064224a861e071408c05102a012210c09408a07800a) c3lZ))
 (c3lU 0x2b023439b22b93430a9922801890210b9850a3193dcc47a8308b1052649738f203d25063496ca11dc072152cc058a9e3c00d3028c91dbc2474019a98312045b78ba02d811407208fa08424501480c408a0c9) (c3lN (c3lN c3lZ
 (c3lU 0x6e40c88caece8ae428a0604826a462d8cd301030e0292049042825011401a00a) c3lZ)
 (c3lU 0x293b0bab2133a330abaa3380019920a908a4185bad34e1641118403b57a96c2c8159c90306065104602a025002c01a049) c3lZ))
 (c3lU 0x245775342647618653067704032131524816927b53047baa20b46f7202c84f7d42208e55ec5811e4a2848d5b1bc0213d244403897a6b4527b4819d450124222c220c13010a0940680a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x24ca0ac08c2a8424ca0ca86462873c3025018c02a0486850845408c03200a) c3lZ)
 (c3lU 0x1b0ba328b00829ba43a3342c011a8921938a1c95032c5d2242a6794123b05b88288714a40f632d7541998965201eceadb0322435380a94ddd106246157a390b8ba808d8b32409086205424183102061240c9) c3lZ)
 (c3lU 0x5371475676753744650068560232411239523a7641809b401ba8d420d008506024141681060a2029) (c3lN (c3lN c3lZ
 (c3lU 0x8a8d0ae206e48ea64cc842c66024a984141118100683056c2a22181120d000a) c3lZ)
 (c3lU 0x10d0e8ca2cec4ace28ae020686842a658e941130090481262054225020a08600a) c3lZ)))
 (c3lU 0x29c3291a3930bab203422ba8013089921dc8ad3841a139a382407291a385b71270164d4862e112e64c0914e5e02c5a9c81413a4c01d10adb972123752109b846730419cc32090149082321901600a800e0c9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4d0a690eca20ccea4ec6a68220484790124109100ae8087651032020c18400a) c3lZ)
 (c3lU 0x96832667284350761754206551403341243a69705b28abd060a70e2556921650c810c06ea55a1ec989835c8d18293a59212891b57a26403b22063c0120b1109cc8305024284140920a9) c3lZ)
 (c3lU 0x9cd1d5989d5e0d901e005518044c8d50a588c06ea1d645c0a0dba1954ab0422805b3241a6978593211bcd130482240c2882301600a4046069) (c3lN (c3lN c3lZ
 (c3lU 0x3932abb2134398289b43a09a2a118905148bdab041e371a142971b65083c6e2c3a09501051022c8086081244440a1bc04a) c3lZ)
 (c3lU 0xe4ca6c8ae0c44a8e0a0248ac8267ac5038c129085804484243021140a200a) c3lZ))
 (c3lU 0x43120b82a2ba32b8b320abb01a8811a190c4a3d59b02bf0c081ab408975637a681508300ce029e8444418290224112049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x33b19922b38bab002a028a119209d2b43848921e322c0b6845793201c68461e1910302488482220614c1300d20a804a) c3lZ)
 (c3lU 0xa60ce8ec24ace6b0e4c0e6c8824048a63211083044c36a084c0284242168009) c3lZ)
 (c3lU 0xc2a6a8e08ad08c4e30480cd0486e026a40d134a2696f44e406d18de42056a3ca609403dd20b4acfe1812ba198046578b61a3c01111085060a3c6c041214404a089) (c3lN (c3lN c3lZ
 (c3lU 0xce06a68f0aea6cc8c2c608242404a69205103050ac080c73848244409406200a) c3lZ)
 (c3lU 0xac6e6ee8ca68c826cc080842042a64b8032110c8fa080c40610a09206203400a) c3lZ))))
 (c3lU 0xb82343009bc28a1b42a32a3a91a10091b03a4ac51d8b668a234907a582166cb14162a48f40730d9220880c566d9e91aea50412d31c8db834c488ab92408716569e145c01083018a8082472a4942500e00c9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x104e28a8ea2ca04cc8820e02a6c86645a1d5410a086062049040618813004a00a) c3lZ)
 (c3lU 0xd85e14199dc1508d194da09514848c0522949006dcdabfcc83d2b4d901c257e98063721548b0aafb222e1674ac53095f2240966a11ec4dab8a445cc53a180b156d190683942a5b70abe131809481014c20a4088254e2980a40e9) (c3lN c3lZ
 (c3lU 0xc6a648ec24c80ea02ac868a643a99405042c0282458044843020615412a00b) c3lZ))
 (c3lU 0x83576154756547237080736521401643283406b1a2958ee05988110b044e2c4902c01a0114032029) (c3lN (c3lN c3lZ
 (c3lU 0x10e8c62e8cac800acf08a60282a4466546d180c80a0a9208147002a01180c200a) c3lZ)
 (c3lU 0x6ac8cec68e6a2cc106e0a0428a42847665108c10a809408221861300d001c00a) c3lZ))
 (c3lU 0x8e0ac6a6ec40eacc8a02c50a240268865445208b268884a040a2901180c2009) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6782654876745510637361053344122b780a942536c6087188972304490449040c2c02140a401a02a) c3lZ)
 (c3lU 0x3c2b421a033c13028ba1b3291a81089a1504dbb11a8c5ee6823b7a4806259bdac042136ceb07457b120850e95a6082ef11410db84b142d25c4242b3278019465b9c14544128103ea108c86023082601a00c9) c3lZ)
 (c3lU 0x6753064578478544060152634011253321095a328b76970814cb6f09424073e408eac9da60c5164f80d3dd09ac34924e501609876b4123a9e600f821785012c48a024222181600d00a9) (c3lN (c3lN c3lZ
 (c3lU 0xe2ca4e2cc2aea084a60ec06a862c845d290128424822482261901440e001c00a) c3lZ)
 (c3lU 0x2c84acc82ac4ce024a4682608a7409125090a049188607c20a805400e00a) c3lZ)))
 (c3lU 0x1a5cd594210d1d5958c5901d08150844ca29180ded485c4150303d41a148db700a237126584b0a77204f4093a3014c80a049184244120d0069) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xae02cca08b0c868ce8aa6648244602d88103100aa229406085204d610c0a800a) c3lZ)
 (c3lU 0x1c991d520cdd919989425405014cc848528d8925c6e02ac91411a80d2433ccb2134267b95a310495c0784c2f0b277496b00e00d62c5aa5cac801623a98540b14d9c02a594ba106283b5e039b1348100c8a05084262841c008a0e9) c3lZ)
 (c3lU 0x5786047650387127465673320131242450165487a29395f80351d0e0c80a04940828620212026029) (c3lN (c3lN c3lZ
 (c3lU 0xaee8c68c6ace608e30e400c644a22a9ec102301482850422420a17009804c00a) c3lZ)
 (c3lU 0xeae260d0c80a8c6aec88c802424664b81138706880a49044442225013001c00a) c3lZ))
 (c3lU 0x195891d5c9951a15c18cc614d084050c820d6c9e4592164845d3829b40ca42b42372439b5a180816412c16b46251290a80ad686d908224e120154ad8bc118324290299b07842a13582e017c011030850609b87044482c020a0e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6aeceacec68aeac2840e004842682a77c1028c02a1088c4141241120a204a00a) c3lZ)
 (c3lU 0x76543103824654675065760701521342337a195b0246c13c00208c7364b15807081d080e9862d702e08159ba30c052e068603405697ba82c1102531a8888146045604901840a204c0a9) c3lZ)
 (c3lU 0x34aab930c23c30a3138b9b2800992a11a0b549c22b95d2082161450a23b97a5b00bf810348444062502221601120c8049) (c3lN (c3lN c3lZ
 (c3lU 0x8e40c062a6ce8ea0a4c8aa6248c2407809281006a108428246605021dc02a00a) c3lZ)
 (c3lU 0xec2c6ceaf00ca268c02a808668444a3d912410228448284482121240e008e00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x680aae02690ccee2a88c2c2406a4865c011310c0a5a8a062050241414402c00a) c3lZ)
 (c3lU 0x3412564872657074765314080312532640746913b582a4b4400ec92636b054968419428609cee6a1c1132d009439dcd4381207ba8569432a8d015b0a88449240c2a02501c01300620a9) (c3lN c3lZ
 (c3lU 0xacea6ce680ecac82c80a8082264464b999421006e4082450220c0c207002a00a) c3lZ))
 (c3lU 0x474657376251268360770564250134132902176b3a548c2a21226a174ed09180c428d9e1256c4a2f8a0990b5285a44c5e114b78329405a68ba20b881409354c428184841880e00260a9) (c3lN (c3lN c3lZ
 (c3lU 0xac024ac0ce8cec0ac4e6864820a6843a014051410889b448246041830825200a) c3lZ)
 (c3lU 0x2c323b23b293ab2093891a11918a1a8803d14180b2a4e13822427865b0931c2500dc01281120a409108a080a6361c8049) c3lZ))
 (c3lU 0x36405472570367465206746110532123420758394b167b480d746ce21052af544295e5ace88611e1081cab50b91845bd90464b96327051a7ac087a8156501284283041830819002a0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x299238b11b2aa2b103b02118a89a59504a2c0b9e2c409765094b183ac5e01b481354e008a484846240c28818212804a) c3lZ)
 (c3lU 0xb3934402a3b2b2a1b821b1381929a1088a91a4835d3dcc24162a19b87304b9643360a490d522f7288441e85a6d0e0ae49048a3c1ac90355b9019203965b1478b88017a4b120d008844443042a01d002c0c9) c3lZ)
 (c3lU 0x43922b23029b834138bab2a182898991231a584ad3894d3381ba02851793699830982f211180a804581601140c20b0049) (c3lN (c3lN c3lZ
 (c3lU 0x8e6c0caae4c82ac06ee8e026244c68b41f060c409888243102482221420d000a) c3lZ)
 (c3lU 0x2aec08aea830c06aecca66c48420469821181049006a1094453a4842420e000a) c3lZ)))
 (c3lU 0x34763706476346576034155710452212314a38076925702815512e8b64c26e00828a15e44c29adbf90334980c5122bb7e062b27086a15936fa04d889327050d008606804421180b00a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x13132a2b318229028980a1a12b18c5ba9a083156290c116985ba0472c50033a4b501090c8062041c3041501280e404a) c3lZ)
 (c3lU 0x84575263661557053724606312431042089b5a23674b1e1312051410a09808288166d842410a029) c3lZ)
 (c3lU 0x28d0ace6e8caec080d02eac840826464a8b0640ec357254684c2d5e460a920d8d04d0ac3931da47012185b61a740398621439014cca048706202181900a2016089) (c3lN (c3lN c3lZ
 (c3lU 0xca0a4ca26c8e0ca68c80282646a550121f0c0a409288846a044218215000a) c3lZ)
 (c3lU 0x13657564760650643187504323451223a795628b04c38931c4b024a047004902c022818c0a205402a) c3lZ))
 (c3lU 0x2b23b3908bab2b0ab8031a43811a0921acad83211c53bc00548b7149230a67e60a3725018a088848704c041219000e049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ca8cf080a4e6a288c0ae022c84a6474b5202d4040a3042c022812211804c00a) c3lZ)
 (c3lU 0x8eca68cec0af04ae024ecc680642248a783d3008824462902601a01500c8009) c3lZ)
 (c3lU 0x6360102870526587446776434025323110754a316289a3481442096c6af5343490814e85d25ae28a8910d4a5b9c02b51c10a5a39641b082a100c5a0112f090c029808486085502a00a9) (c3lN (c3lN c3lZ
 (c3lU 0x4ec8e61062b0caaec880e20c8a2446780370cc408248184b021216005402a00a) c3lZ)
 (c3lU 0xea6d0802e8acecc08ee8a4268a062458091a0c209048c049e31024822414200a) c3lZ))))
 (c3lU 0x268064865576374104563247015431322689a374215b6bd0c143d302c02a04890860640288144029) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2bb430b931c322c3b01a91021a0a89931da8bd2144e2625454a307b9826c4e0ab881547018c10a029088602d020c03404a) c3lZ)
 (c3lU 0x3229422b02a3b9a9033b3a0a81909b210d882c1b395256a20324791b36a58adc20799500ac087004a02301220c206c049) (c3lN c3lZ
 (c3lU 0x2e6ce68c4ac4804846c20a862b809541211024c04ba248841210c07804600b) c3lZ))
 (c3lU 0xc4a0ce68c82ea80b0c90eac4268a4064334a8e562c110a944a26989d0ec564320d59a03b4ad09484070b34752a916887c065941421091006c8065a38012208c089) (c3lN (c3lN c3lZ
 (c3lU 0x4ca82c82ae4eaa42c00426a8c669bc1407038c086105202221120a405400a) c3lZ)
 (c3lU 0x35647653166050642502154243139082b143576c33085c39340a069805044822a01220c805402a) c3lZ))
 (c3lU 0x6540476063741564365677041232305124089ab251737d4039823409110a048487e010c094052029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca8e846c4ac0840c2842860c6a2b8a1203105018e4c9024223201d001600a) c3lZ)
 (c3lU 0x234576256457137030674567061153422517349a820bbc61318a710881866050241430420a0d0029) c3lZ)
 (c3lU 0x3293ba02a3390c232b32aba009a10981185b24d3ac11cf4580179482563ba9e63032451210828c08228146b850404a049) (c3lN (c3lN c3lZ
 (c3lU 0x8ec2a108c8ac6aed0aec6a42464281803221180ca0a0460845034028213e00a) c3lZ)
 (c3lU 0x1222bb132b8923a32a89b0982192d934ba4051e22e0050a34267918c3ec21241121089012a189025d428222406a04a) c3lZ)))
 (c3lU 0x1158e18555cdd40981621914808850c4d2a1ced51a449db29151d82bb24943a70e036a524870196dc0c58ab440910690508320106058034069) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcaec6aac6e08ac2e20d08248684064b911085043028c80a4063654010a0d000a) c3lZ)
 (c3lU 0x2ba1814429bb38842a42a2b230a091981143d9b22848da0a801b4260a5897b4a503841012c10b2068046020a1dc026049) c3lZ)
 (c3lU 0x4b9ba2a31a31ac03398bab0300918912a3a80954c235ca99403a5097b61286403c1c4b1309048a060422809208c064049) (c3lN (c3lN c3lZ
 (c3lU 0x70caa0cce6ac0c2ea8a8e048428264762d050a8092084650249018408a03200a) c3lZ)
 (c3lU 0x8c2aa046e6a0a0c8ecac4402c84668324113ae089045404822060c80a405400a) c3lZ))
 (c3lU 0x6157876435676357257805400243134125a80137926484090816a34e6930507118128a62cc05960ca124012dc8ba1b41e42249ab6832701828807e3110254048838424209202a01c0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x612576057356464757042541233176a5b804129c66511a53024c049806804223281060e009c02a) c3lZ)
 (c3lU 0x583653747205384766016368014321254873154062b9c0f1098b36409405203021140c405802c029) c3lZ)
 (c3lU 0xa1032698745571647673544540162353208b3549a216a415001706a9524c34826021da414492ea8fc60433ca809255d1f8a089a73201b45a3d108e009368c849046040c2a025020a0a9) (c3lN (c3lN c3lZ
 (c3lU 0x2ce80cae8e866caae90ec6a404862258054110c0a786045404a040a19412200a) c3lZ)
 (c3lU 0xaec4cc8a0eca082acc640062a468843b51402c8882452028422210c0c201600a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xaecae8c0a068ce2c6ad0668024842a5c011050f2a4490282862041814808c00a) c3lZ)
 (c3lU 0x7857516316256708437512060253443217b84a952630aa45423169524ac6154868408da26ad1d6aa870833a5d11cc2d4b0e057841923ab0aac18a6eca2175251550312de18d0064969f860d08245992bb53a0618ab59123640a9c08be8511106092085042821804c036129) (c3lN c3lZ
 (c3lU 0x8426a804c64ccac04ac62a28878b5443108d00a406182821c011206800e00b) c3lZ))
 (c3lU 0x672573564780567051657423413203412ba19526830491304312ceb685427184815894c5eac1264404881aa433894d4800253a5086912b48f002b809621180d00a9645034010c0e00a9) (c3lN (c3lN c3lZ
 (c3lU 0xc42ea4c0ca8c06a68eca6a88264241411209024c02b2088464040c1060fa00a) c3lZ)
 (c3lU 0x6aed08ac0eecac08a628c04422a68655272108a080a6c041830815009404c00a) c3lZ))
 (c3lU 0x650540236576817374567186430123425064b21378a97ea883120a486c356fc0c040a055d2d8e5fa120c481b0a513abf318186523a7041b7c222342118105ed08a048302901600a80a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x133383a2bb1332aa0a81a2898a11d10bcac35a1e2c380358467210bac50303935241082c08a8049044620c1c802a04a) c3lZ)
 (c3lU 0xc32aac8ecb04a8ae04ed0c060462684836292d00f46b6a21189065a1c294ed4222a9d904a530c5d80c27b3209a4681bb0183971402a047084904242a0212046089) c3lZ)
 (c3lU 0x32aa3b2a439228043139b28b909a18b010392449b58d4e0261843b7a219609b0243c0138105102292084880663c144049) (c3lN (c3lN c3lZ
 (c3lU 0x74864053783538716456306312152247206a34b815c62ac147510308881280c70848222219004a02a) c3lZ)
 (c3lU 0x28a0c406acac8446acc46a6028834213030c0c02a049b861050426004e00a) c3lZ)))
 (c3lU 0x7160653560474656178438794325122308342ba56109747048e4d6a734208e91181ce69962d041c11123c859b210ad39412449167a325b07500c9901421211084e0480a5802821760a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec6ae288f0c8a4ca60f042864c026b4050a3050c8082881274a21413009800a) c3lZ)
 (c3lU 0x6837547540365065147765681223140326817b92a340b2e063429140c04a028c06403b404c01a029) c3lZ)
 (c3lU 0x563704671847786569643505142231032201b89754a69401311410a100a9808288166d8504224029) (c3lN (c3lN c3lZ
 (c3lU 0xc4eb066caea0e0e882cac8202486a6580909496662048245031020c0c803800a) c3lZ)
 (c3lU 0xe8ac4ce4108a02cac8e6e02c648a427c99225102b0046040620a1140c204c00a) c3lZ))
 (c3lU 0x1d518a15d9414519dc9d8151840c4cc90929c56408dadcb38205abb0d1c14bdc2449b6a28051747e408d4053a30188d0824540412244068069) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4eec6900a2cca0ca806640c24846a29a9540310892058041834020a0e204c00a) c3lZ)
 (c3lU 0x25470863456631026876557410325321421a054398b6be510327634c810eb7f2104e6c5a9201d6fe410c3cd19322885fa18154b321087a6bee123224c1e8a04602882501901480c40a9) c3lZ)
 (c3lU 0x41a0833a2b3a8ab23380a3ab128812191d8a2c983c13502c101b580792a64a08861083044c12b8c4484242221300d0049) (c3lN (c3lN c3lZ
 (c3lU 0xe8acece60ea8c0828a6ca04686a2245c2d301042a029806805122480a205400a) c3lZ)
 (c3lU 0xce0a28acec06ca8c8acee6a42084427411281105028de0a0480a23009604c00a) c3lZ))))
 (c3lU 0x3120132c332a2a3b422b8420b818989191053c8c1aa5b2a601738b40152696d05038054d92029408a0624308114086049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa280e64e242ec06caa8cac64a828065841205018a089028346105cc09206200a) c3lZ)
 (c3lU 0x743654023788567038672415021632154170a235846bad488374410826eb356d0849a56ae01cd2c10a09ca95c3b2085731215209b7a3164b0820b533088a209088146041c405802c0a9) (c3lN c3lZ
 (c3lU 0x8ae6ccc60a8c4c24260aa284879092a1014cc683060851030225009802a00b) c3lZ))
 (c3lU 0x8d10a02ecc72c8a8ec80e26a20468a64542713604ce925302452c9e96601a0660450bada4311cc6dc01097153248a686901368116cd008a0442418250222094089) (c3lN (c3lN c3lZ
 (c3lU 0xe6ceaace406c8c0ce428a0288a64427c0f3210c0a109406405100a809403200a) c3lZ)
 (c3lU 0xa80e46eacc8628caca2c086426a52a1012a5c92088259044242810a02600a) c3lZ))
 (c3lU 0x376476505465647810634755104322132170562ba9837dc303a010f294082881458040e284248029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xac8e6ca2d0ca08e4ac6e2446868a03a050a0c1094088268050444233a0c800a) c3lZ)
 (c3lU 0x747601560651842636752730025344321a19b4320856b784a0148c247370b7a8845e46cd0a015ade0983a53109dcc2dea111b7860123495bde027939441082a8084270041420c1c40a9) c3lZ)
 (c3lU 0x465865457246071706274635021413352a164850b273a061236901346ce2b40821529966c6080e80812cc5829239b0d000230625973ab849fc033e8310506094081c5102240d00a80a9) (c3lN (c3lN c3lZ
 (c3lU 0x10ec2c0eaea62ca6028cc80826448a65b0b405070c208906401a011404602c00a) c3lZ)
 (c3lU 0x4c6aceae8cae0c286a2a86046285a41405103088c3a78020612409404c00a) c3lZ)))
 (c3lU 0x33aa0409a29411833b2bac2311808aa191da312c4bd037d9803b42685790a6fb281043024a1e9806605044821500a8049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc40a68a6c2a4ca80c4286028c4a7485111022b8a85082454043826004c00a) c3lZ)
 (c3lU 0x6457067248530477426653163121520346348271b59ab69410e6540a3370d695221c8c22a506dabf20c085a4a95431db12881647308b529b3041980532100ac40a084a02d61880680a9) c3lZ)
 (c3lU 0x546716072743573846250654033245112837504a6b21984e012a36950c60f279a016e0529cc09a609a0155c329a480cb8290a0586729b149804a145d10288486081230822619008a0a9) (c3lN (c3lN c3lZ
 (c3lU 0xa08ec6ececa06aca24e8e2486a08625c09140a8092080667250420c18209400a) c3lZ)
 (c3lU 0xea4ec0ca80ec2a42ee82c28068466c5c8130103e9088606044502a01900c200a) c3lZ))
 (c3lU 0x2573141365576480421705670431532260a6587413b9863280e30c8744a170f24824992dc20d6a1f48145ab39500ca43784198157b064a387f007d188246024e023014408c05202a0a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x82eaacd0ae0cae8c86ec0042648642bd89044a048606104063020a205a02c00a) c3lZ)
 (c3lU 0x19959d44d96190d19e011cd40550c808849160ec1d86af7086a142985b38d5ee08dba103549862c1401d809411241121082f84850428066069) c3lZ)
 (c3lU 0x617368751025637762185640025324431438219b567aa60341740a528ce274b828a1c1a92c8e569c050a49050bb1c5d370899420a17368ba6e10bda1006a0885061044828422203c0a9) (c3lN (c3lN c3lZ
 (c3lU 0x10864c28e8f0e0ca0aa8c6a2c6842065a01129082c209808488067522840b000a) c3lZ)
 (c3lU 0x70e20ec8cb00e6ac6ac8a4a82042847821209014c08bc45022320a805800e00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec6ea80ac8028eb0c6c862c04684a43c112051caa0270048442829005402600a) c3lZ)
 (c3lU 0xc408ce2b0e82cc8a10e8a4aea62864406e2096c724b5501a04ae1ce4169069bb400c395b02d21d25481056ba291347a7a503841421381006a0888461017c0c2089) (c3lN c3lZ
 (c3lU 0xc6ae0caece4eaca88604280264a6249a01456d008248186083022b01c010c00a) c3lZ))
 (c3lU 0x11e1981e0960cdd45951918a0084c8550d41aa26d0dc6296885b02921c48bc4a602b456398201a8a2a250f6428d274114140ad21caa4054e1ca0909bb42d4a05c4f142029386a51b489c22511f0c09408826104a84422480700e9) (c3lN (c3lN c3lZ
 (c3lU 0xec0846a28aeacc04ae8cca02e264469803669184c808185102141420a200e00a) c3lZ)
 (c3lU 0x6048866157750467530764525310132426501b23798ac0f104d4207164ae98341492a5c962c0c7058252cc20b5d19060e032572318b0a46c02055841481032e0e9803102c01421280a9) c3lZ))
 (c3lU 0x5670165467753560183175454023212435609ba7812478a83167450e0d28af21032ae10c496419df10c0a1dcbac0313c7188730a96182b478c1199010d7028c02a4060c5802221240a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x76355461627371164002213344551849327b0a6c4c0275a9042a308c480a60445028224811202a) c3lZ)
 (c3lU 0x1d899d60d8dd565005d810990c0850494cc1509da26eadc8c829b395404a5db8184162b5a49870afe1a5821647110a9084842808a07001c069) c3lZ)
 (c3lU 0xce6d10e8cc8a6d08a2ca0e40026244a684ac7571280332204adaa5cd0086263c08a29bc9500b44c6096ab68419507398a0abdc1218a20806430302244094052089) (c3lN (c3lN c3lZ
 (c3lU 0xb0ec68c80a0ec8c248e4a244626a08d851102c209046084903102e614801a00a) c3lZ)
 (c3lU 0xc6e8d0a60e4c0ae22a8ce048a2866c5a4740890889051448221812208c07000a) c3lZ)))
 (c3lU 0x657358604565720623405417032162341b30a96485726e6288506ed6a9432dc8150ad805e94e51b681658ca43539183710152b8069a13456d801bd0d043030a608826023101c00940a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xea8e42c6ac04ea8a0cc6e06462a4829d6109100680c68441222810a05803400a) c3lZ)
 (c3lU 0x10c8ec62ad00ac408eca846e4620846a3841481202c2e7002842601a0158009) c3lZ)
 (c3lU 0x3ab122c0a8343a9231bb298309a011a108cbda91d30244e604b40286135a9820c05851209006ba25104c009804a02c049) (c3lN (c3lN c3lZ
 (c3lU 0xc6aec286c86e464cae0a00846c42a29f8102301482481244824623012809800a) c3lZ)
 (c3lU 0xcea2e0a2c6a2c08cce906042646884b91b024a848606105804063400c204c00a) c3lZ))
 (c3lU 0x28b834380b232241ac339ab211a190290abc21081d4b3c7c014b18a93627580284321110504889082868e4501c0132049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6cf0a8024c0caec4e86ca0844266a834b9141006a2090c44431028420a0c200a) c3lZ)
 (c3lU 0xa8ec6ec6c8e6a8d00ca2806e264024a49883105050f4841422213008c064009) c3lZ)
 (c3lU 0x3c39bb23a8a28b032039b22881aa091190a19042dcbb49c093b5807a69143a04124534f68c306b42820c68e5da0116e880310dd21b41384d0f02612534b9786aa1c027e151090429408a858020a0920700c9) (c3lN (c3lN c3lZ
 (c3lU 0x2aecce2c06eae24c8650060a486482b409332c20a809408144504060e404a00a) c3lZ)
 (c3lU 0xe480ca4ca08ec6aec026e260a268449443088b9284882462048410c07002a00a) c3lZ))))
 (c3lU 0x10c08c8eaec6ea630a10e2cca26404864826c9712e0a4d5d189585ca1028e5ab2302cc03598d13b224420a371b625946aa845c110a100cb2a640488150092034089) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e6ceac2eaa60a0eca48e0886c2264561d0c0d008908288063a024215008a00a) c3lZ)
 (c3lU 0x31b980a1b232b443821b2b13809228929acbb0141d20d5e8484718b2936059a049974502ac20902884850282130016049) (c3lN c3lZ
 (c3lU 0x8ecaa48ccae8280026864c2a65f8104482841840624a21413210c0d00a400b) c3lZ))
 (c3lU 0x392b4333a9a824398b22313a09810929d9c3b152c8243d860a48502b637985b0a9811405300d62a8025810c086034049) (c3lN (c3lN c3lZ
 (c3lU 0xcae8a86ce0ac602c8906e0422864ca589b30086060c5804504221481140c400a) c3lZ)
 (c3lU 0x1020cae8aac0826e8e6e424660c2ca85601006c80b528284641840c80b001c00a) c3lZ))
 (c3lU 0x1e14d1814980d9141c559d19c8450c094dd9692ca440ddd614305a8c211bd3fdc20749612385b071f83085277410ae2fa60a21148e405e99f8c1201ab1453d8a3fb4287a2435609817fc443405202d088824903e421811202a0e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10e8c640ace82cc4a0e8ce2046a42a69430f0a8c08244442141840a809206200a) c3lZ)
 (c3lU 0xbab3043a2822ba1b3aaa34190191889250941bcb05addf61065370b92a84bb882560107a9088824c04143a014408c049) c3lZ)
 (c3lU 0x3a31a8333c1382c2a09b42c30118a10a1b1c8c55a013cb54c03b29a7648509de2b0284174ad2713b85429c244a0d52e6a8a42dcb89d43214e91422b58a0617439da0b14cb014a408268185203081441120c9) (c3lN (c3lN c3lZ
 (c3lU 0x8ecaecec6e8a2c60a0ca00426424869f110448c282848842422216009401a00a) c3lZ)
 (c3lU 0xcea62c6ecac02ca908e0208442866a586d403210d0068834022211410a0c200a) c3lZ)))
 (c3lU 0x3602687478450761604554324512013324a76108235b720581881203105060e3444a2c0112098029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcec4e06a8ee6c4ac02ac88042a686258117830249088a043026020c0d404a00a) c3lZ)
 (c3lU 0x8652764376567021436850474101325238762b4a5931b300538112031ccc60a04414290122038029) c3lZ)
 (c3lU 0xcae604a800ac4cb0d0886ee28062a6425a01197048c3080c602444340288009) (c3lN (c3lN c3lZ
 (c3lU 0x3a309b3812a11b132b10a9aa1a00d89923b0542e3a320b71046a8523c70609829411105042c809408144243b20cc04a) c3lZ)
 (c3lU 0x653654626053516074402125343120345a1b789c3430580558b210e009608902a024804603c02a) c3lZ))
 (c3lU 0x1c841a1594d1d5d01a18594c94d0050c8a684c1c9592204ca058ac1481d2340890803179a5b86480e2c44d5122e0a87018582e8940e605da028a142901dbc8d34041228ba239514078060c7841103024e2a9145404901a00580e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6722458613504075365660541432321653ab298410c6a4e1e1310902498484840c28815004603802a) c3lZ)
 (c3lU 0x6705435223607567506465171320442134710b9a8652c030192051030a0c2e9106402121c8054029) c3lZ)
 (c3lU 0x100961490e15585ce1915d18058c0c84929941c48ed228a22108341b94d25c512c21709382a64591e385903411024e682121300d008a01c069) (c3lN (c3lN c3lZ
 (c3lU 0x8ec62ec0ae6a8aa0eecc80246a8446370b030c408228184902141a01500cc00a) c3lZ)
 (c3lU 0xa84eec246c8ce806aae82c640a6825811403024d008ea62049044430601c00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe4aec0ce226c06c8ec82a28086a64a59054030f8a8081262044434018200e00a) c3lZ)
 (c3lU 0x4527764200655833587176641035342128091645a723a6a91007654a82f1352103262dc10c6996981443c4a155a80b54a00e78942ba5061a9401bc012f08428246084444223061880a9) (c3lN c3lZ
 (c3lU 0xc6ae8a86862ca4624e8cc4082c604a3a0111f0a0c109808286c042422216000a) c3lZ))
 (c3lU 0x43ab0a02328233ab4b98b9c3118821a91052a30c9945c748249b5a86327418e7047704a032d4e91a608a289195cc42e39410c9aa15040bdc712247906ba834218e0047601120d04af080a48218811202c0c9) (c3lN (c3lN c3lZ
 (c3lU 0x68ceeac0ecc0aceaa62e804824682654ad240c40a0898070022217004601a00a) c3lZ)
 (c3lU 0x33ab8b3a9a3339b0b29122b8182a10909c49b80922d36160947692ba85304c2a02b8092e5110c1298054040c218106049) c3lZ))
 (c3lU 0x6867543206175604362757450315124324738b10695a7b22240a56f22c874f38429a616c480de9ee0315c0b503994a3c604a9a65031b2847be02dd072090a0a808584882421600320a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xac8282c0ca40244c66604a826c8bc010f8a2294064052438021410a08600a) c3lZ)
 (c3lU 0xecac30ec80b0c02a8eca82b082646440702952c5606ad4561182e6151c8c6e8ac0021cdc30bd2dd050406b3a291745b9e309841681103028c048825102760c8089) c3lZ)
 (c3lU 0x2765401765307604547234650156321238016a93745b9bac08d0692e435613351111a14e45eac26d102c50b281a5b94de08c2a9641750839ae01b26d102b008508225044b02821c00a9) (c3lN (c3lN c3lZ
 (c3lU 0x208cf0ae687048ecaa0caac4606248328114102500a99c8606284502440c200a) c3lZ)
 (c3lU 0xca4ecaa2608c684aceec062804846a3881261006d328484c030420a0a809400a) c3lZ)))
 (c3lU 0x675602446376257440731556401315322b2370491586726884c0f71424b26e490180e86115e499c884533c581489a2b9001a1762a38095b6fe02d8116471889408225204902a00580a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x21b2bb308392a2b182a90901a0a1b385acc118d62a1c0a508137649bc521434212130c8c4093c6084904062440a204a) c3lZ)
 (c3lU 0x873520466635677862031574102414532a294b563078b1b208e974042d12b63a2122a452dc80d6c84123ad31cc590258809494a53672810aae10d034c9aa049407002a02500c40620a9) c3lZ)
 (c3lU 0x72083648170575465377642653142032191203578b4a850609805421281140d008f831024210e029) (c3lN (c3lN c3lZ
 (c3lU 0x2928b21a1929383a2b00b31a8a11c1bb125852ce374508b70923546ac6c883b154230c050849044428816005a02c04a) c3lZ)
 (c3lU 0x90e4ac40ceae8ea8ce4022662a8c605521006c088508226024143102ec18200a) c3lZ))
 (c3lU 0x140bb200320bb2322baabab0a991980a1415b8cb201d3cc8112085a1b93677fe823c011089048906024ec330182052049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x7364108665546775438685243211320904673812abc690d1809402c04a4098081268843021416e02a) c3lZ)
 (c3lU 0x70624547563854863065614713205142365a320b1498bf6491d0108488262e3102c01a0148070029) c3lZ)
 (c3lU 0x2a3133bb2b3a98082b21942b818911a20982d8b3d4c24560355a8b31794029fe047935240c028c062050845030228c049) (c3lN (c3lN c3lZ
 (c3lU 0xa2cf0826aeee26880c0ca046c4a2469f0302885082444426021c19008603200a) c3lZ)
 (c3lU 0x10ae864cc8aea00aec8ec20282a646c547530100a8988224822a024811210c00a) c3lZ))))
 (c3lU 0x6cea80e86caaccb024a0c4e244286681861480b006025404142c020c1ba009) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xac6eca8e2d0e2c6aaa08824604c469a01125012c209ca48431022820607000a) c3lZ)
 (c3lU 0x10cac4e08c62a68ccb04a10ea0426828648f356c207055ece42de44a80d51aba1c01ca0133d8c557134045b7623a108ad86213480c56a2715e8ac12815ceda04abc948c05122b09bdd7819063215a80b79ac0231a4b1050a091082441c1880c4092109) (c3lN c3lZ
 (c3lU 0xc6ace80248ceaac02848ca64278cd421210c1092060450834022a1160b000b) c3lZ))
 (c3lU 0x1d915d909dd589018d61914401484c904cc62500969ae20a08d490a33ad9c4654051695b0783a28dc0e3b51403024c8443028820612804c069) (c3lN (c3lN c3lZ
 (c3lU 0x90aea0906cc8e48e2c60a0ca6826245c71203084a048825064882c022819000a) c3lZ)
 (c3lU 0x6690a4e320caf0e68caccc428a280478815012030490244e040639c05202a00a) c3lZ))
 (c3lU 0x382765065476710547276536410234312a6413b879027c6251281110de0a0460841409204e038029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3a9a83210a1b3ab3b2819108aa21b90c518322de315805469a1b2037c60a1164b1810148e080653048414409202c04a) c3lZ)
 (c3lU 0x1c132bbb2c31a02333a13828822898911b184215ac8d5df2093510b284697b7011414768cb304f5c00e5ced25940862f401c1900cc2db525ea0299a01547b326bce033a994051208246205483020c400e0c9) c3lZ)
 (c3lU 0x3724562804610653567701770154324231b306a4257997d8050c2f48047733da48060ae8dd18267a481104add1ba40cea8485a6842917309b705152aa888428304c031008606401c0a9) (c3lN (c3lN c3lZ
 (c3lU 0x1932190bb3b3282b12028a1a289920938455cab6381908b32971a450c7a123ce100aa0691050428825014809203c04a) c3lZ)
 (c3lU 0x61563757354560642632540412139581b067432c4046182148524100af188c02a214204c01602a) c3lZ)))
 (c3lU 0x3392840992ab3a8233b1ac232180892191da30ac4bd03929803b41685790a725281045022a1e9806605044821500a8049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc60ae6ceca06ec8aae82c82a4428047881441205030c08a225203d81060a400a) c3lZ)
 (c3lU 0x23ab33a2bb1bb230ba294a84189128a01d42a34b91d8daf40c69125ba7308b5c01ba01449090d008608064303ac054049) c3lZ)
 (c3lU 0x668473502675162875403667012512443476b1a52380954611470e960a4c3288c0506d661ca982548944305c98a13d4ad12261a578342b993c243b294c10128828144241060b008c0a9) (c3lN (c3lN c3lZ
 (c3lU 0xac0e26d04ce0a4c8c8eea8024a6826590149d242c40a107002241300e002a00a) c3lZ)
 (c3lU 0x4cea28b0c0ee8aa110c8c682064a625403181058b0e8c06104881300a406200a) c3lZ))
 (c3lU 0x7675457256277630310545661043234219502a48b36784e828c6213048b6f034492e0c1da569060f0165cab8253141c2901682367a4905184601da1158b0609048c06202841300460a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcc60eca08e288ead0cea6a426824605a0144112109100ac129086203c603400a) c3lZ)
 (c3lU 0x4862405623584607366774151532302146107b82a935c0108282e1651346b801105610caa442df02120d8c9904253ae062096139280a475c0c40bc052110489088303660d00a801c0a9) c3lZ)
 (c3lU 0x10ec886ca2cecb2d0a28060ae04a4264860ad0e4683734b00e90962c4e819e958192295c0d1833d2b02a5ba21376480a3e0357850429108a080e428218122092089) (c3lN (c3lN c3lZ
 (c3lU 0xe8aecc8aee086ce68206a20a462844d91168d060c20a4044222218205803400a) c3lZ)
 (c3lU 0x465787256265046074165312013524319ab2503784c3f485a011110608ba64850238020610c05402a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa6ec82e42e0c8ece6c2a8246a4a609501285018c04a028c04a030817608a00a) c3lZ)
 (c3lU 0x42c239b2b9932381b8a922830120b2918ca328bc59d05452216a352479b10a881624210d6f52a94882c209ecc652816938514bb281920c5d430a1521a8746b30a82063ad142100cd0882448420a0a80160c9) (c3lN c3lZ
 (c3lU 0xa8aeea0c80e62ab04c4ac06c2848643897441300d00a206801441221180e800a) c3lZ))
 (c3lU 0x81623563270574076054667304135224151b0723649a8b3c014964ecb3063103020409a52ae0d61ae02138dad1b484454a011a93502648b8b91092e4a0290461054042818213005a0a9) (c3lN (c3lN c3lZ
 (c3lU 0xae6c2ec68ca0ea0c6cae8428048a643501289044c1ea403021501280a406200a) c3lZ)
 (c3lU 0x32a43a3a98bb11a0a339a933109810aa03a88194234d610c085710328496ac21411241181022f008284242a01600de049) c3lZ))
 (c3lU 0x87763556047261326447856002413532174186b3a50279a5212826f74d0a4f40a224521ced4189ea0585100cabdc21bd50a869a35b8720177e143b85403028c0864021808a04c0360a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xb0ecc2e68864c40eca028a2a6649e250828c081255028812209404e03800a) c3lZ)
 (c3lU 0x3b012328329ba3cb418b3aa118109a920d4932858c1a5c54c0b715049683ab8858141114f0a0c40822814608424330049) c3lZ)
 (c3lU 0x83428bb0239b3423a9a8b23a2919019089b812dc24b4d28284265917830b9a2462ed686a035312a48c00a55e0c6ad25b110cd1083b1a2dcc4038b80917a53429800638055012030a0c10bc840c1240960c9) (c3lN (c3lN c3lZ
 (c3lU 0x8a062ca0ee688c4a08c4ac064a826438411ad012c2089080648244830225400a) c3lZ)
 (c3lU 0x576673562645500341042453113265a81403b29c3c223f1106100e8828284424242c81840b002a) c3lZ)))
 (c3lU 0x7531645781546601854066730413322255b071264a836f1300172f46ac308df2300c986815ed21b6c4825ab98b04d1377842ba6398027156e1025c4a83069050426020c1500a20160a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x58764627838574324065123103162544679ba52081c53813109085060f448284984222822301a002a) c3lZ)
 (c3lU 0x6461705758435656024347763052431127b148690253b16828b665290e2c16350494e50409ade2c201c4195aa0bd34d8c034a6297b85314b0a065841723090c10a8048421c1c008a0a9) c3lZ)
 (c3lU 0x233ba29a8843083829c2b391009119a2312b21d05c0cc17b00b7a0426983186750184f0b0b004c0424288212128114049) (c3lN (c3lN c3lZ
 (c3lU 0xea6ee2ae402c8460c8c2a0c84a82665c59281104a049806024a431004602a00a) c3lZ)
 (c3lU 0xc6eaaeca62aa0ea0c8e8c4068422865405332c10a808608065c042810c09800a) c3lZ))
 (c3lU 0x35686018476453462275687020543121320b345187a977ee018035c489086080c4383202060a2029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3b1b0a822832b3a992029121a098d28234918dc6331183a725b64081c620999534050a0e088845804602c020612c04a) c3lZ)
 (c3lU 0x11bb0322bbb4aa1402328b2a28a09181905490bc2a35df72c0a10326587b4aac3858051210c0e0291088847c1420a2049) c3lZ)
 (c3lU 0x46052657567407305444312731205326114923a65b87a3703012f0a548277458261da4aad0205682844d921b8ac84551a04ca61b8729043a1609380338100ce548285084a020a0620a9) (c3lN (c3lN c3lZ
 (c3lU 0x10aec0486a8acc4eaea0e20c6224864975102500aa284842061820e009804c00a) c3lZ)
 (c3lU 0xe2c0c4ab0ec2a480c8a20a0284666858057a101ac4091088840625020c06200a) c3lZ))))
 (c3lU 0x1ba32c01b0babb10432c20c3900a19a12b20d102cc59b5d06483645b107926b80598096469608124282901840a2034049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x471615641623650365233014542018697a235bc4d109811443220d00acc43821218216011402a) c3lZ)
 (c3lU 0x5467176084057473513645580223436219a512678304ad6a8102960e5526b5b91204e59e82e116ae8e03a1d435ac80d6c0e056304ba8971ada0d14ab044d0084280c6042482301160a9) (c3lN c3lZ
 (c3lU 0x6ace08cc8ec624a08a2442686b29d042a4090482a58047040632014811200b) c3lZ))
 (c3lU 0x2b38b3ab822409a9b33aa3b0012199092dd28133a0c1c38098713429b86a590a033c2d0508908426105802e020a106049) (c3lN (c3lN c3lZ
 (c3lU 0xc8b12a6030e84c84ecaea624402a8c73010e101298069c50214412804a02600a) c3lZ)
 (c3lU 0xe02c8c80a8d08a4aeacc464a246062988142100aa229406084d613010c0a800a) c3lZ))
 (c3lU 0x58476021754365405477553631642203137528a109b47c8a119012808848428286045f024801e029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6cea0eb08c4ca8a0c2e6c082a6244874f1202d0440a34022821418804c02600a) c3lZ)
 (c3lU 0x1756073264763580511056744230631429b6385a7420bc9880264caf751296f70044e615ad028aeda8839c2858b4d15e55088619024ba73bc2891601051024d4c38020a1320a80860a9) c3lZ)
 (c3lU 0x281c3a3329bb8b0232a2a33a90a099101bc2d89501b4ce5a802163a907b849da505821014c10b0268044220c1f8026049) (c3lN (c3lN c3lZ
 (c3lU 0x2239a9338930303329809a29a128a8c123984dd63c5106b3a0429751c7a8c1c1b2851204243082501901460a206804a) c3lZ)
 (c3lU 0x345647650867514746368011232253406482a31957c4498554b014a228186104242c01300a809202a) c3lZ)))
 (c3lU 0xa6ecec8a0ae630ac8ce2aa10248068645234b6104e6ced04394051eda48e9bd08620d159ab04bb84106401a926853b72801d48930101296a890620504450086089) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4762471605736365625231314045ab970842163c485818054492110a0c0295041432e2c009802a) c3lZ)
 (c3lU 0x3204290811b23ab2b3381a2a39a889901321c8abdd045a2a04b92605a4718b3f089901204a8084c58046040633a0d0049) c3lZ)
 (c3lU 0x5037462864578371675256041203452319614ab5872094e521605028cca9102a0250106064032029) (c3lN (c3lN c3lZ
 (c3lU 0xc2690aec66ec8a6ce00ac042a884463f4100c8988244282842301820e004600a) c3lZ)
 (c3lU 0x6e28ce4ec8e0c46a0caac04a8866225c69210b0081468041224422219800e00a) c3lZ))
 (c3lU 0x653858747681001653656741124324032a5b8964037183f02295236b0640d031440dda6c04a2920f0888badc51483241b0d0b15608279a482e123891205140c0290868047c3100c20a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8ca04cee906cc60ac2ea4624a284861803429205180a1080c5403201180f600a) c3lZ)
 (c3lU 0x73687206516748764052835442130123584a05216397c0c603c01209032a4098e5404a0414310029) c3lZ)
 (c3lU 0x3c8c28321aa322b28238b8c2909901a3151a0430d93cd18a10915ba462870a33411280e029208185cc2141120b0062049) (c3lN (c3lN c3lZ
 (c3lU 0xa6e80c42ac8ceaee0ac640464822a87593220e009088a085028c14404a02600a) c3lZ)
 (c3lU 0x8aca48ce6e8c0aec028060c6628424be0b0510249405044c03200b808604c00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcec8aa8c600e2ec4ac6ce0282464a878d95032048244a038024213002a01600a) c3lZ)
 (c3lU 0x3b121ab9201ac2030c233b2b8188929219b4aba40855d550c362ba1058943a820278b904484272041240c2c021420a049) (c3lN c3lZ
 (c3lU 0x8624ca2ca2c6e84ca68208a65305091048e0091082c5e228823005401a00b) c3lZ))
 (c3lU 0x8586736740547516287046730151233427205ab341988c470021504ca68f31d4c42dc9a405216a3f1845231abcc100c851c0b580942a173902289a47129090c8040a1120e00580340a9) (c3lN (c3lN c3lZ
 (c3lU 0xea4208e6b068ea0a8ec4cc026a8424788162d0428448225022821b014801a00a) c3lZ)
 (c3lU 0xa20e6c8caeae088ecb0c664c8024247405141091022b168884824702281a000a) c3lZ))
 (c3lU 0x756026503427380757641665413104223a639724581b7d9102728ed0b6414fba08506880d6de59f5908a4594b1883d3e108324935a18b607ce063411205028d40a9a82440c1a00c40a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x65014773652766347532254114035b76208a394c5390160108ac04a808428185c042833604c02a) c3lZ)
 (c3lU 0x23ab23c2193b22833981432890198928a1b8a3052dc4dcc42215720483ba9bba0d4e9406b0c43377018a1842cc9d652e70290b9ab14d5c25c204a56b703a4219bb405582160f140a109825103200680320c9) c3lZ)
 (c3lU 0x375068558701378536467465214014232b2704a986319ae6054032c1104b3280c4280a408a058029) (c3lN (c3lN c3lZ
 (c3lU 0x8acec48a00eac6acece24042a2686498b5600a4080a50646020c1180c805200a) c3lZ)
 (c3lU 0x763556536201646450014223135448a792605b3c40611d89050a408124642a020e14209403802a) c3lZ)))
 (c3lU 0x6014770534806264564726355231243013240b19678a73d810914406f36cae860626285018dd6dbf2440b52c05b9ca39244817234986a507464914033010c0c0886062050425e1a20a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4c6e2cae08ea24ecd02088a20846c47441211106acc83050848241422215000a) c3lZ)
 (c3lU 0x548373466503478650637185012422513a62485913b0b2c047c1b2409046044602882301a2150029) c3lZ)
 (c3lU 0x2b23b293a3a8b19b0294383281089219a05b143a9c8a49e405352198ab76064e10fb310888c4602540428414248052049) (c3lN (c3lN c3lZ
 (c3lU 0xe6ac26ec40ae8a40ecae8084c866243a1d1208825044504282421c806403200a) c3lZ)
 (c3lU 0xc4068e6c42cac4ca802a8a4066298434050908a081c7c843020612402a00a) c3lZ))
 (c3lU 0x3ab23a2a42c33281ba8218b38109911a09a3d2db140cbd84140916b2543a775602fe151089825204422a0248144070049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8ca2f0a6aea8c60ec4084064482c2a7e0d0c088252045026021219404a02600a) c3lZ)
 (c3lU 0x4e8cc4e6a810c8e8c6a2ca0006842a265dc1203024a0482240631809404a009) c3lZ)
 (c3lU 0xe1c41595e1a199d15501161c900484c8d610c0a685da39c8c451ab8d9324d00809b5823a09761a1f007881408d6241430428a19005802c069) (c3lN (c3lN c3lZ
 (c3lU 0xd0260ee4cac8e084a8a6c806ca4264390168d060c20a408185423101a003400a) c3lZ)
 (c3lU 0x40c6ec8ae0c64ae28aaeca82602684548114102300cc56b088a042826009800a) c3lZ))))
 (c3lU 0x3b113a02b409b2832a201bb2009a109a902548ab145bb67a207ba69508231657421a0f190c109205042600c20a4058049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe6ce028ce4ccae0a4a68aa024862847a0152b054c0484264038022409208c00a) c3lZ)
 (c3lU 0xc6e70e4c80082aec468ca6ec02a8a46258cd520a02830418250228092026009) (c3lN c3lZ
 (c3lU 0xe286c0aca4cc8c646a82862a41c81203109024b206085404062841140fa00b) c3lZ))
 (c3lU 0x5d4e01a15109d9099818dd14900c44c949ed2a158c42356881582b39ca0c448b008901524b3a681341108300cd468184a8310284248070069) (c3lN (c3lN c3lZ
 (c3lU 0xc2ecae28ad00c86a2ec6a846064249809411281140f0683042819805404a00a) c3lZ)
 (c3lU 0xc90ea02ea80cce6cc8ea664246a8421601006c209808505404824183122ec00a) c3lZ))
 (c3lU 0x5066807523571676625544671243014324530628b19a7c3a0141112108504291e8e0700428244029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x45676502745166446520133452319ba23704586c61881609076d10a044a034029018410a0c802a) c3lZ)
 (c3lU 0x67538861423063486746753201453252110356789ab2bcd0c1e0d0329108a0520450302188144029) c3lZ)
 (c3lU 0x670524025356477546459817134610232a7340b286519e50456a82c12471538e04ad509d8c26a25b24134a0a9d583c4f9112730291ab546950125a81110c2085054049e3022480e00a9) (c3lN (c3lN c3lZ
 (c3lU 0xea8cea8a02d026ce068c80664c2484bc27110a088c054049821218412804c00a) c3lZ)
 (c3lU 0x536416560534602225025143316483402691b5ac4509186b700c109844a044428225013001c02a) c3lZ)))
 (c3lU 0x3aa2b241bb2c318b00ab8a038819212918c98152b243b8188886534a1079b745019c052e2a0890289061012804c016049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x87654042653785187465223115036244780b61a523c5b509281045030e409108ae49021214205802a) c3lZ)
 (c3lU 0x46364785065877042612765423011253441a83275b09b40c02366a114e8536c140592165e8086ec6140dc9389d42a3582221b2437a50698b6622390124109e8686104243081a01500a9) c3lZ)
 (c3lU 0x55e0d8dd585d1418211d5159188c088c562500ee9c9a5ac4210abd5824b1cbb390a4537802b91972309403281061014cd890421218202e069) (c3lN (c3lN c3lZ
 (c3lU 0x182b2a301b13112330920881aa9a51180bac325e3a8303970862b54ac768a180b41118085472c4422c011209808604a) c3lZ)
 (c3lU 0x4b070e2ea6a08c0ece48208c46428a78e9402e0091054040c30a22408603200a) c3lZ))
 (c3lU 0x467364706775650342054612053142321b21895364a78743088f0d56a32070d425091da02d66861f01638a85131ca44380162a56b89031487a01dc8b045030a609046102841c01120a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x26387546235674060615545103132241498a62b370c39213421181044cd882232828414203400e02a) c3lZ)
 (c3lU 0x4c60aecc0e2aea8ecaae8460608824625405339082c20a425800d00a404c009) c3lZ)
 (c3lU 0x23764716509852466705637401312453224793106ab8a6491158d012c0236029005404a038026029) (c3lN (c3lN c3lZ
 (c3lU 0xca90e406860eeaceac82a242ac60649484c0284883045042836629018801c00a) c3lZ)
 (c3lU 0xecc8aceac4b02eac8f206280468a2658052091f0c40a2090281861250808a00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xace20c64e046aecc8eac8648208a42721112100cc049d870048228422a04600a) c3lZ)
 (c3lU 0x39a3229b039ba304243b0a9a808929a1159c03390cd2d27184b347681a902a7c20b6d1102a2491052040c1840a8046049) (c3lN c3lZ
 (c3lU 0xa6ecc20484f0ca0ac86ca4826a80643811221184a089208827524a006402a00a) c3lZ))
 (c3lU 0x576474327560460127034657031512423320695b817a87a242b2410d62695108426094290d86de2c860b8a031cad954580a1238b16974058a008bc27300a085084d028413006801c0a9) (c3lN (c3lN c3lZ
 (c3lU 0xeced0c0c2aa8ea8e8c660026a482465c35209180a028487004c229026010600a) c3lZ)
 (c3lU 0x3462158756727046576346000141253320ab42156798c1f1200b02476f4c983a2202144cae9d1b074422dd190ba4b46088095ab31279486c1100dec083880650241430420a0a40620a9) c3lZ))
 (c3lU 0x687657434702576846026351051132234365248ba91779e2440696c352ea4f384181646e9a10c9df02303541249dbabcd02369b3481750a79801dd25203048a9080a4821500e00320a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5461325663745650600214521343a3025981467c5c129d5100c8886084223822340e004601a02a) c3lZ)
 (c3lU 0x341aba0312a0bb02b1b0b90b822892119d909a8253b45c31826042781b5a9b842076d102500aa2884450842211208c049) c3lZ)
 (c3lU 0x187064253786545032667564352042113427b58a01399799017500c4f22a9327012d5e10a4c69a66a602d0c35bca104af4816b1a8974532998889481043030e542a020a1680920260a9) (c3lN (c3lN c3lZ
 (c3lU 0x4ca06c4c468c2a8cc2868aa6205a81105018c2080c5104824482761a800a) c3lZ)
 (c3lU 0xcf0c8a4e808c8aacc420e0a628646258e3409014e1080c52044420a18811200a) c3lZ)))
 (c3lU 0x67121782145674036576573534043212031a47268b96dd202d486256f0b2dbe104c229dae5049bc8c092c0ba581cd3781092475a0b31896ee183811441108c2e8c02a02481700940a9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8acf0c0ce862ea86a08cc642460248b089061014c10a4092e4c238021205800a) c3lZ)
 (c3lU 0xc6e804aec6e08ac50a82c90e2a4862047941088c1082842440a2f220c118009) c3lZ)
 (c3lU 0x23ab2a443b028b1a20b2bba8081912131d3b4d8a1418488a029470261385a8474038193e0c4090449021420a04c026049) (c3lN (c3lN c3lZ
 (c3lU 0x8cc26cea0a6ece2820c4a0e4a82864782f441280c80a407084142121300c800a) c3lZ)
 (c3lU 0x46ec8c0a8ae4808aec26c2064a8e24791148f2208a08425204502442181c000a) c3lZ))
 (c3lU 0x238b1842b8321aba43a2b232a91908118dd12cc009a3bc9c0101b8a7623497ed013085028a049408906e241413010e049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5732675634056157640213443215b3642875910c67a015690169848428304823102a020a09802a) c3lZ)
 (c3lU 0x4037674361085665776456355212301240542a693b18bea80b8812110488446084f230612808c029) c3lZ)
 (c3lU 0x604574657103450465276237213053421b2390716a549ff03122c4e96740b458c218252ac60c968a9049240d33a9d851410c72013a94b65a18033c012830489d480a4a040c2241280a9) (c3lN (c3lN c3lZ
 (c3lU 0x377268551074562630467415203123493681a254b0c722e1a0108b045030d5882242430220c01602a) c3lZ)
 (c3lU 0xeae06a8cca280a68ecac0c0246248478056e101ac10a0894018213004c02600a) c3lZ))))
 (c3lU 0x1890d89cc0191d615c5858561404d090c855eca1280d9adca10b391dc4822b4c20613a2b8465096b428c2d1536ae680d085102d94dca8611ab08331a2b85140cb37054837b5a290146b208d82115af008828444904222301240e9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xace2c8ee0a22c6c48ce704046286a8b30103ec20a0499050448228825014200a) c3lZ)
 (c3lU 0x3076286646551746678230455411023328791b53a624ab1900b31626548c159a29141a84deca26b2c50db80b1a14ad5604823167a20854b9d8155481211024e408ba52040638020c0a9) (c3lN c3lZ
 (c3lU 0x6ac48ec68cac2c2846a20486b481209124a2098081c7520c80b008602a00b) c3lZ))
 (c3lU 0xe680ac280aca8cea468a4c0e42e606483c010168c08287a2450244218148009) (c3lN (c3lN c3lZ
 (c3lU 0xe8aa4c28408accec4a206c8a462790307cc10a208886085a03042900c200a) c3lZ)
 (c3lU 0x1a033a992b33baa0ab0901aa10a1add1cc3b012619890418ab062793c31111c01244b8a6204844424180f002c01604a) c3lZ))
 (c3lU 0x200e18dd951195cd51a1d405849500848c99e52d60e81ff540315ad1c0c823b9321278350b1a64802640033168c74aeffcc04d254ada8205f9150209535c01cabe8221792a3451680758263841209083024cb890238405400e0e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeacf0604806c4e2eca8ac280842a665a111090e664052048830420a19005800a) c3lZ)
 (c3lU 0x6283537643625705648781541512042310536a2978bbc4161441103088aa090443e308250190029) c3lZ)
 (c3lU 0x321abb239b3aba031c0a282b01289091a3281c3cd210ce90628730a4915b69ce0a5b07050c8086052041c28814802a049) (c3lN (c3lN c3lZ
 (c3lU 0x18ab1132b3812a329a2b21201889b0390ca29c5e3d089865b49012a3c7210b4412091050b0c20ac658041c32006804a) c3lZ)
 (c3lU 0x6cea04ce4ce488e2cc280a2648a78c1024f064604182281b014808c05200a) c3lZ)))
 (c3lU 0x357664285347012857863542461503122816b0947356d6131841281103014d00a2e6104e0098029) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6254877615236067306540433121524a517809b462c46b05559281006c208c080a2321a009402c02a) c3lZ)
 (c3lU 0x437576157660853803446678022231145065138429b7ae63090d6b42e5261614452584a922c1d6d00832c1d9200d3cd9d064329a1605b48b3c08dc1b024a405804602821541220b00a9) c3lZ)
 (c3lU 0xec08aae0ca4084ac86c8e26c24668420b881111060c0492080a6183c6034009) (c3lN (c3lN c3lZ
 (c3lU 0x36717266625640754345240135318260ba41593c730c1409205130b0086e6505044822a018802a) c3lZ)
 (c3lU 0x563605175722317756241433640505a6783124bc388a1c0328106894081864058040c33608a02a) c3lZ))
 (c3lU 0x628315707876037826415675541432023a4325b0786182d82152e2605096b055044e49529ac60202868539c4820ab140a0524906a81b2358200a348120311494089080c6785020460a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2c06e08ad0ae6c48eca844a8620c427881441105022c2479224407004a01c00a) c3lZ)
 (c3lU 0x54735367473036706556158406412221336582701b9ac0803984f410a207084222141c00a4092029) c3lZ)
 (c3lU 0x8e0ec6aec8ca10aea464880ca604682438032091f0b0088484862448201a009) (c3lN (c3lN c3lZ
 (c3lU 0xae866c8a0ca820eaecac80c224846658371408c06285024442842421a005800a) c3lZ)
 (c3lU 0x6a4e0cea8c8e08ac208c6824062ca4711100ec08ab47004501441220c206800a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xf028e4e8caaec4260cae2c08a642865809333084c02a8094058846041402c00a) c3lZ)
 (c3lU 0x1cc5941e061cc98dc94515590948d8050e86da55c922a84325a31ad48b8454f8610a6b7491325a95089726830ed4a14de0919ce1410ae6aa728228b159bc52054d44454a206b8319a7a0c982141130084481268052e2701900e9) (c3lN c3lZ
 (c3lU 0xeccea2c6aec0e826caca80866a4824381f241120c409806a050430214807000a) c3lZ))
 (c3lU 0x21c9949d8d805a15204d581d00c5148c91ec29848d6123ee24492bdb5098247c468248971053ba8de8c1516c246a8131ed0a268dad01e0563d0b0459c80b1252c750687910682b4538e2059565202c0ab006102281880860320e9) (c3lN (c3lN c3lZ
 (c3lU 0xe0a2ca070ac4a84860eca486c826025809105082c40a2080660453a3c009400a) c3lZ)
 (c3lU 0xe6ac28eaf0e26028c926c0448aa6c43e611108885024903082821a004603a00a) c3lZ))
 (c3lU 0x85643371426645072674075601521433210b95478a237d070130f4d62086af9cc122a41cd5ac91f31810c2839a514b3e3242871439065a27ca429c5310d0a0a802601821300c80260a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x82eaea4c02e24caca4c46260a887403305018a129406e851018205402600a) c3lZ)
 (c3lU 0x1b2382cbc20b3a9b0833a28b090122919cdb38d1a12c5d785883a59b17260ba10a167449120ec36d6062a2c18dd4652e903812b821d48c5dd6058149a3857062b9c0a3449202f2485080a41218814201c0c9) c3lZ)
 (c3lU 0x767630462175650575467304503413221265798410ab9b21318096d10229808165042241480a8029) (c3lN (c3lN c3lZ
 (c3lU 0xa6f0c62e4ace08e66c0882c02864a58210890429966224c040c21814806400a) c3lZ)
 (c3lU 0x24614664770625564250312514336a32b798514c3e0d1809346c04a809305804684122180a202a) c3lZ)))
 (c3lU 0x5915c211d559cc085885da0cc880514d2166c5880e9dcee901c0310bcd5a39c960189764b35a071b2804334c16e906e46181ed40d1a2a45cc4241b0253c590ab9b16029710b8435672a0c5403104c109aa6244482180700160e9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca6ac4caae4e428c60086224c86bb194030608826445a01420c809403200a) c3lZ)
 (c3lU 0x3392b3822b2ca13441ba8bb22188992903c2d0231489cb32e05b190a42763b24491a01405130c0890288486062025e049) c3lZ)
 (c3lU 0x61cda0de02619158919551d9410488c4c6da4a9d214e129c01485b2d1c0a44a30157b2930684a93433190146d082c9082228818414201a069) (c3lN (c3lN c3lZ
 (c3lU 0xae44e106c8a428ceac8046a22c87c013c501aa109088264884500b006800a) c3lZ)
 (c3lU 0x8ec6acce62082ecb0ce2a42a06464898110c3028d6488840a30228424803200a) c3lZ))
 (c3lU 0xbb4b9b0a81ac2b923b41b8a10122b218d14c2a0398dbfa60487a5214b39079e40d4210daa80940830806610502328049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10c040c4ae2ec8a6c8e8ea6a28246c05901601098c02a044c043040c36a11400a) c3lZ)
 (c3lU 0x10eaece1028a6a8c0ea464c8ac06826443a014b3140c4098082881470004e009) c3lZ)
 (c3lU 0x2bb080243b0abb233b283219992118902c33a0859ca9511c8052a4097638ba02903441091022a048a058440a378046049) (c3lN (c3lN c3lZ
 (c3lU 0xc2068a80cc8e6acae8ed0a46820642544118101300cc20b4a6044180d402600a) c3lZ)
 (c3lU 0x86cae2a8c0f0808a6aec802ac64244738d042a029408288146304c012209200a) c3lZ))))
 (c3lU 0x246052067603765378716154135344022a586409b3716ab08209752a50e26d59140152a06d8c9db20a42cb95b0218d3600511b90a3457866ce093a41121014c028186205cc3020700a9) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x86ea206eacaec02a8cc9040ca862645821714a809408124822621280d000e00a) c3lZ)
 (c3lU 0x2bc1bc2b2322a000bb3312b908119920a8428bd4db2157e8c0b0a79834162b05103a2145cd004223082901600c20a4049) (c3lN c3lZ
 (c3lU 0x48ae8c04ac24c662a6c642808b815441089022e0086852040c3c60b001a00b) c3lZ))
 (c3lU 0x106ce46a8d02a8ead0e02c0c404a866284024a73568f124429485ac12a4de20205091a0a84c5b3c4508521635487a0b8d204be071810189205102c00b208c064089) (c3lN (c3lN c3lZ
 (c3lU 0x40c6ea8cac70e8c40e2ca28a4606843891203104a0490273844408c05202600a) c3lZ)
 (c3lU 0xca6f08ae026ceaccea08a42846028653010950228c080666c50218813001a00a) c3lZ))
 (c3lU 0x64ace6ce4090c90ece8aa8228a406247921600a1058047a3082c0206094009) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ccb06ace8eaa0e88c0c282a4046625809125083050f424a02281900c800e00a) c3lZ)
 (c3lU 0x1b3a02b3883a920c2303a1b290218b1a9510a2bc3485dea488167802a9453bd619188105ec408286304843042c0122049) c3lZ)
 (c3lU 0x33a9033b28121bb2ac39b0aa20818a1910c932d5bc1a4bd405046219738a56964166a3572c08e536882610dd644ae9a7b101bd954b200c1cfa01576b24958a139e00178114093c2c40a244a021813004c0c9) (c3lN (c3lN c3lZ
 (c3lU 0x80c2e8cc80a8e2c30e4eaa4620a4669481221108e089a685054041224404a00a) c3lZ)
 (c3lU 0x5364525603615602240216143435a0716352984c43051c2b3809448906104c02421300a401c02a) c3lZ)))
 (c3lU 0x23b3aa12884300b38139b1ab0099192228cb21c5ab85372b00b8a0627145370f50184f0b0b004c0424228212188114049) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xae6c8eace82c6e0ca8c04284260a47141087018c028608147b024220c0c800a) c3lZ)
 (c3lU 0x2b9b20bb323c2b9a8232ab3801a091109ba4a9955c30d5fa02168570a249bb4f104d1603254ae76ca144e1e4a95042ed6c2849523b05a8c5b184112b70a56493b27023a58c2090259040a3200c402c0160c9) c3lZ)
 (c3lU 0x80147236653524685037468556302241117b0946823595b6004d502b2e8172e644261685ad1cc25c4810d1cb5a1403cb71300298b615a4796c245091042c20b1a8c05044884500a60a9) (c3lN (c3lN c3lZ
 (c3lU 0x6a2a608cac84aa0cacc08484262782175100c98884242220a1060b406800a) c3lZ)
 (c3lU 0xa2e06e6ae80c6cae6ca8ac482480247c01089012a4090288455c4a222420a00a) c3lZ))
 (c3lU 0x15da0d1d95c08158d899d51445080850cd0c9a5c206ae18681085d11bb24ac2f9035b19a04286784b20317446a8122f0a200d25ea1440eca0c081cab53dc18a042c091894b1253a76812027181051028cca91063050434001c0e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x48ae0ac08ececac288eaa62c2480647c01023018a148a06205d220a10c06400a) c3lZ)
 (c3lU 0x6ca0ca8080cf0ce6828e44ac248642a07891441202c209046045023e800e009) c3lZ)
 (c3lU 0x3c2b38b12c823a1932833a298189190aa013cd59a28b5333823248ab01675a64700c94106562f34c4c419280e2c85e6989840d04a1b2c395303028a3021457b9a54305ac340903480c19016010a0a80580c9) (c3lN (c3lN c3lZ
 (c3lU 0x108ea40c6ce2cc90ea0ea8202a6484c7032e1c9808605022421481240d00a800a) c3lZ)
 (c3lU 0x82accf00ee86ace6c0c8a06a2284645d8502286080a6304483022880d002c00a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x65637462603741652620514153341b825a64930c46621861497208d08a042421501240c803802a) c3lZ)
 (c3lU 0x50638024657764278138765443121523010893ab7524a65090912ce0b442752510a1259d42884ea49215d0993c322cd36148890ba452671a90095821441209104d10a406202061ea0a9) (c3lN c3lZ
 (c3lU 0x68c080ec4aeac0a8826ce2a460426c9903089030a2065a5042841c00a206400a) c3lZ))
 (c3lU 0x8d951c5d821c15a0dd1585c8150d08c4adc0e94a251a32f001a5c00a93b4c6bc046a1b20839548d54154c436f012871828210e56c429e1a34d0134b881c5212c6880a06b2a5137498ce4172e290289082470044821818c1300e9) (c3lN (c3lN c3lZ
 (c3lU 0xe2c062cee08cc8aeac6aea486482605803501014c80a409206242121ce03800a) c3lZ)
 (c3lU 0x33b3a0a83b22b2a2b091a11b10218188943d1a30814ae12144306a72b9854c2820ba015390c08908466404823040a4049) c3lZ))
 (c3lU 0x54365600445068275613524702611343238ba91642507b6428a90c04f7522f404c2ad095cda025ed04c01c8d2bda133c40382103569b7487ae0398a7500a109486044c04123022880a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x26176315640573451604324516234238a1b7596c5e911e491210848a24063022341c010c01a02a) c3lZ)
 (c3lU 0x13b2402a33b828b32ac119b209a992010dac53a1318cd7b9446512ab79348b95203821140c04a1090870047a244186049) c3lZ)
 (c3lU 0x6275680357654456057630120143221342851a6703b49b06022ca07344e9135c845e8d26184ad66b02890231ac4dd3cd5019861b390427599201794b480c04a1045038022c0c40980a9) (c3lN (c3lN c3lZ
 (c3lU 0x8ce08acec6a2ace86c80a24a6462805821501089006a1090849440a3e204c00a) c3lZ)
 (c3lU 0xa8c0ca4406a8a246ce24606c88a3a0110b0c0db080660844230422205c00a) c3lZ)))
 (c3lU 0x39b2c3a32bab203a2b2081ac2108109995bb1952c0a038681496304b8257a714438c4871634a12e24862e06880d965dc010a013dd30a9a4b880d05ab7092683470e039881405150a669086805020c80920c9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xace84e8c082ea8cae6410602a4c6483c01174a0c8c04844483802220a809200a) c3lZ)
 (c3lU 0x12706765574604533246675835420113291a87345b60b1f181148a6c2f61363a24202da4e9c54ac39485a41b09482d58128114b9a260537b18189411049006c80b546080e202c01a0a9) c3lZ)
 (c3lU 0x3b2a2b3880c2033823329a1b182119290b4a395ad041c1e6402603579481a8f0681a0119c9408304284063022480e2049) (c3lN (c3lN c3lZ
 (c3lU 0x3923130989b3b20b8432802a1192298bc3049a925d636823180693542bac6c847f2109088848224821415010c0a403a04a) c3lZ)
 (c3lU 0x6e8c02ce442ac2a48ca4a820c687109062c029208587c442820a09203400a) c3lZ))
 (c3lU 0x695176554720637852506746013341224738b641a9027a1301c2d092a024c02a0248214160046029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x82cb0ed0eaaeace8a06c00648462483d49084a048904123102c20a806401c00a) c3lZ)
 (c3lU 0x64576641235430625574700605124133240b3a967218bf030322a8c0e77457cc452455019ceacaf988940aa301bdd15f310c81540637ab2be6215ec111102292081250c43008a0460a9) c3lZ)
 (c3lU 0xd5d95085a1d18195da1500c88500c48d6ad08d8066168860204389b54925c9960639825104b76a38c085690e206b4d46180a049cd42e51a8ea905083b5ca2c1d01406096ba78531289840f4212150429b26805403080640580e9) (c3lN (c3lN c3lZ
 (c3lU 0x8d04aee82ecaeca08c904620466482b409222ce4a0881230418212805800e00a) c3lZ)
 (c3lU 0x86acce60e8eaec266ca0e04a8228465a53404c088844a230422816010a09800a) c3lZ))))
 (c3lU 0x129b2838b881241bb2322ba2309928190514b242d89b60460a0926458b316c04c19016010b0c08a2051038e064052049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1a3390b929b03ab2300210a89a29b84d210d9c362398079ab8213064c4d045c98a049225042822701c004a02c01604a) c3lZ)
 (c3lU 0x10cb0cec08a4c8aa248e6610c026426a492eac61449035ca840dee96410a1ab8c0a1d3c0b5a1285702b09465a28b317ade463993244c04a204883080a405800e089) (c3lN c3lZ
 (c3lU 0x64ac2ca8ea08ec602486a4c287c1d0a086064058031028622814a12403200b) c3lZ))
 (c3lU 0x3b423328240baa03b1a01b3a809a9099119228855bc4c76a80a031b56872986b421a0f0d0c108a0484320144118062049) (c3lN (c3lN c3lZ
 (c3lU 0x2c8ae4a20702804ac70ce08ac464269a69481102d008824442141a403200e00a) c3lZ)
 (c3lU 0xa0c2ea4ea02caf0a6a6c2620848c649c0138106ea0488850848425013009200a) c3lZ))
 (c3lU 0x7546682558642763176307051324301424b769802a137ca423c092210829208127d00a4046038029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec8acce6ca6ce80a4240864228a7441339084c088a285468050242420600a) c3lZ)
 (c3lU 0x233abb2c009a1b1203381232812a18990d01c22b3d90de52a09034856b712bca4c1a59403104c048823801300a8066049) c3lZ)
 (c3lU 0x7677460250531667480632450153123422648910b53a96e5030ea640334c939c611ea5860ec9527904c2813b45d218cf309470428b3561a95610b9c5621018c088124502422140a20a9) (c3lN (c3lN c3lZ
 (c3lU 0x4ea66cace900ec02aac8a82c4068265881431102d0085e4883102821600a400a) c3lZ)
 (c3lU 0xeca62c0ce8a8eac6c4608844a22748116d012c088b064042241438221800a) c3lZ)))
 (c3lU 0xc8e606ec6ac2d0ea900eca2624a48086464cb374210eee0e0a6e1d8850d41bc9c00c3cb5212d9b9b302089764a52b3736505c8124101492080c47a290188086089) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x346723661652767045152453041317b36294a50c5601d88541110ac089208126663801500a802a) c3lZ)
 (c3lU 0x1055a1dd91d1954199209c0e41444cc8909ed204d41aad4450a4bb50992c5d918a09a35014b627b471036c84750e2b3692086d0a244159ceb040512451dac8b3da780918a46b97523b4c1c3e8885082651044432010c0b00680e9) c3lZ)
 (c3lU 0x6055672056032485374681561243431028169304ab7294f08549246ec37012ad10a1e6e90194c655201cc5a5338289ca62122085ab317949420a584141122100ac0892068235c0620a9) (c3lN (c3lN c3lZ
 (c3lU 0x106e8cac08ac02ec8aecae2464820a47851204a028286105204ce34019003400a) c3lZ)
 (c3lU 0xa6cec064ee8ac2a0eac8c04822a486761b0a0a409884443041501220c202c00a) c3lZ))
 (c3lU 0x437661675086725837240548152302431b85792a4163835601684c602b513040d018a915ec0e62109845b2923d1cc0425184b351a02478684828998105100ac08a665041120940380a9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x28acc8acec8eaea0ec8a00664628245f2104881280c48440a28225419006200a) c3lZ)
 (c3lU 0x676062753562837474605631015424312b71865230a4bfe50316c412294a78188141d2da0c4a57038c0a3514b985c0e03091a943b078612c1002b8c7621018c109082882501900340a9) c3lZ)
 (c3lU 0x18a9b2383cc1b0a3a30abb2932288111dc2b1920bcd527910740329b15a6a4ca24e50c96b407349544120c856ae5828fa09229bc158548d24130824631ab059a442258114051030c0c425b820a1440860c9) (c3lN (c3lN c3lZ
 (c3lU 0xa0c4e8ce8c2c0a8c8a286644a207807441108c109c060252048827c0a200a) c3lZ)
 (c3lU 0xa82ce6caca806caec0aee06424846838b9404a0471040a2821c005204c02600a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ea430aa0c68ee0aca48cc280448663181059022b0e8c06104884421300a400a) c3lZ)
 (c3lU 0x20ab192313b832bb3821aa4300990929a52bcc31a590d4da40a5796834b12a9b4400474a8cf71354625196c0ca451e29c4480bd9c495022d4888416b587423a9a79029a16c087004302e018214408c04a0c9) (c3lN c3lZ
 (c3lU 0x8aec4c2cacaca08426a0866843825509082c02bd048446020c12204a01600b) c3lZ))
 (c3lU 0x1d99d591809561c640cc851141148c4d89a1d0656c82a468b438a049932d5c68160764103a9b259182926ec25080b7321c4a011e594ee06a3883818832d94c53c81068173459286ba9160c594b405030c80a047204181140260e9) (c3lN (c3lN c3lZ
 (c3lU 0xca204c2f30ece68b04aac8624ac6841841421219180e0081280c41440a36600a) c3lZ)
 (c3lU 0x3816570467578646355640242531231a9154238b06c305158b940324094060846038022421204e02a) c3lZ))
 (c3lU 0x1e1941911cda05608994d9c105408d0c49e60490d8169fc2052c820b14559ba51155073a869b4176403a4134b1626c8fd4070906da61d4c1fb00ca8b5821549c3eb00d6709328a14b7e20178034093d0e008a084850246408c0e9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x804b0cca068cae6eea2842ca64086254411090a1014e008da58042230613000a) c3lZ)
 (c3lU 0x23b3a2b9aab201c2bb0a330290198891214023d309dcdde1242371086459bbb604d8095e120288485260423010608a049) c3lZ)
 (c3lU 0x7205698426138713305715744130256423980524ba769cd280eb70c340873384512ca5814628d261098418490dd3ab49d128ab3046785219ca249841429014f068a04901c013001a0a9) (c3lN (c3lN c3lZ
 (c3lU 0x6eacaecd0680ce860ace2088242446b359024a028e080c60449012208a04600a) c3lZ)
 (c3lU 0x86cea0eea402cc86a40ce240a864287c03044ba484842841420a1180d006200a) c3lZ)))
 (c3lU 0x1d519c150dc5959d260c119840508cc8959ca128c066dd60d848bb1da2c013ab1a2b4286137a95748304814c304b276e304896d9e4d22841d10511b3dad1480a39506229a681745b3754047c2d291102a029104824501880320e9) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc8a20aace6af086e4ca4006842642c93c5030a089108a084260245812802600a) c3lZ)
 (c3lU 0x7516357475436246058606720221133456495187a230b34701734c82e0a71660c122c15a5d0c4ac99481bc8a9035a559523034b6972018aaf8443c952409082a21501060c802c01a0a9) c3lZ)
 (c3lU 0xc2ec8a6ac46e48e8ce00a8c684a2406342120508301899086074a05402c009) (c3lN (c3lN c3lZ
 (c3lU 0xe490ae06ccae64c0c28ea2068a46249a055a90126402901060c406205803400a) c3lZ)
 (c3lU 0xc8a6ece60a8aeecaca2c2448640269c032809407004c041426e1a011209800a) c3lZ))
 (c3lU 0x41ab4310333a823cb9318a2280a129989501a1345c8bbd9188a982407b5167382719a3600c40a0449042428814c01a049) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e8a608aeaec2c68e40ec06c22846a55170a09808704882842222180c204c00a) c3lZ)
 (c3lU 0x33ab428a43c020ab2130ab8300a199a91402a139dcd35fe80574b1a063598baa06be3114488280c4c03022881180a4049) c3lZ)
 (c3lU 0x28321433c328831a1b13a43a99080a2919a8d04943b250328183065a971248f8427411203128b548824c00b008c04a049) (c3lN (c3lN c3lZ
 (c3lU 0xe840aa6e8ceccf0246a80c26206484b421203108c0cbe081251044208605800a) c3lZ)
 (c3lU 0xcae2e46a8ea6c0aace4c846c208463481209006c20a8255a2301840e002c00a) c3lZ))))
 (c3lU 0x2a1b323c00a3ab1b2832b2ba0119089921a05c53ca893656802b68a05194765ac4161b12083080c4a43401820d0068049) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc84ae2e8aaec0c868ac6266c408a4310b050b0088881263c4422821600c400a) c3lZ)
 (c3lU 0x7186876307651604635542710214532433a97150b842afc150b0842e6d7415d026228502d94ca6c1824ac9bc5590b256e02914382b60579ab8033c1d0c0a6098068050230420a0a80a9) c3lZ)
 (c3lU 0x423834a899833b3aa132329390a128189b093dacd041c5d910b27601a94538290618109a084468054043e3102420c8049) (c3lN (c3lN c3lZ
 (c3lU 0x8b06c0ea8620cceaeae8c42046a4827901026af048442841220a18214811400a) c3lZ)
 (c3lU 0x75465633461646027603215254137b08a135462c348a1a1d180d404244122221281060ca07002a) c3lZ))
 (c3lU 0x8756315445668507064567370323121248934756021a7da3418e9012c10580446282230124118029) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca288ec06ecc6a0aae88c40a2648265881662c049205803041480d402c01a00a) c3lZ)
 (c3lU 0x4826157175046866785124655312033244b76513a082b6d500b632ed440717b4b0095d82066ad2f094810b25281dc4df009219560a73842ba0123281029016c04b586020c40b008a0a9) c3lZ)
 (c3lU 0x7576453056825160572763640423411322936587ba41a10302682b74e050d404426e528d619c067d881ba2858c91d3507085492781b6503a0c093c6320908488858041c2a01441300a9) (c3lN (c3lN c3lZ
 (c3lU 0x4237150874856658276476153420213b5324791806c76a83805611089022c088305e430804a01c02a) c3lZ)
 (c3lU 0xea6ae0cb04cec80aec82c824642860b881603049030a049205082881d602a00a) c3lZ)))
 (c3lU 0xae064ccf0acae088e0c6a4a88c46026434092050a1050f308c048224210e009) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x48caec0c28c604e8cea6e06a4a4282785b500b008a043040629422212806400a) c3lZ)
 (c3lU 0x433c30132a2b9ab29a338a8100a099121b89345ca851db48880a12b893574b67013a65488c1090260229012804a01c049) c3lZ)
 (c3lU 0x233aa3923381c3028b2a14098099131aa5b8329c20d4cc1848b391246a70897d089a475208304843102281c010a058049) (c3lN (c3lN c3lZ
 (c3lU 0x84cec46a8c0eaea62d00806a2c42685ab1140c049086085204522061140c400a) c3lZ)
 (c3lU 0xaecc800acae6c8ecae6280824a264659532090a4a8080c70048241424402a00a) c3lZ))
 (c3lU 0x22c3b0b23ab8a309c1a02b391811a8921ab8540db14c47a810278654b9138814020c4f432690b0c620521e428c958623408a0943d5b2c9c452811ab78506392888027809014ad26044a044818c1600380c9) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8c064eac4e0ecaec6ac2e2a68406843a03410d008c08304ae24421814211400a) c3lZ)
 (c3lU 0x286465370765417062738546154303221398210ba546c159000eb075296c382da02e05a41149cefeb0102bc51a4b58e0b580b1860954723bfaa094112210890448f260242821410e0a9) c3lZ)
 (c3lU 0x3b2a30818ab29a3a03ab438c1021a90918d4b85a41a9531540a5102739b68a763a072a148316cf4ac70081604ee51da9b8c802459b3d0cad39150b016435a972a7426190161c8488248124221460d008a0c9) (c3lN (c3lN c3lZ
 (c3lU 0xa6ecce8eacca0a82ac06a8042662845421256e0092481848444828810a0e000a) c3lZ)
 (c3lU 0x32a1c382b22c1b3b3c20b108a1990128a45b9d3284e1e8c125a0b789613c45143a0100cd2084481248440a2f811402604a) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLL : E19B.Tree :=
  c3lN c3lTLLLLL (c3lU 0xd0a19e59c552019955215d89440c84d096906008e5ad9ed41214c2bb589d33420657a9380b21467040b803068b988444502061220c20a4069) c3lTLLLLR

set_option maxRecDepth 100000 in
private def c3lTLLLR : E19B.Tree :=
  c3lN c3lTLLLRL (c3lU 0x28eac8b0aec2d2a0ea2c6d0e046424868a52116e9426d14648ae959d20641a10c8018acc21535b181823a9614052b8688225e430149084282981821500c400e089) c3lTLLLRR

set_option maxRecDepth 100000 in
private def c3lTLLRL : E19B.Tree :=
  c3lN c3lTLLRLL (c3lU 0x32429abc3ab39a832a30230c89180a11923c489502db33a182931758064a266c225611141028aca920508422112094049) c3lTLLRLR

set_option maxRecDepth 100000 in
private def c3lTLLRR : E19B.Tree :=
  c3lN c3lTLLRRL (c3lU 0x1ca15d911dc15008d995605500458c8d099006e9660dd8f40602329dc9540b4a809b65834297a1692117cc532080a50843029020c0a8062069) c3lTLLRRR

set_option maxRecDepth 100000 in
private def c3lTLRLL : E19B.Tree :=
  c3lN c3lTLRLLL (c3lU 0x6053549738647152766726043142025132a5904b761867328142110305100cd98a024420e4016029) c3lTLRLLR

set_option maxRecDepth 100000 in
private def c3lTLRLR : E19B.Tree :=
  c3lN c3lTLRLRL (c3lU 0x26076458455821447660675314503231293a1075682463243140b211060f448a0228118094052029) c3lTLRLRR

set_option maxRecDepth 100000 in
private def c3lTLRRL : E19B.Tree :=
  c3lN c3lTLRRLL (c3lU 0x4567783713498604026125460312523542906a84315b688a80736a0ed0494d0c7024c1daac9215a00a24524db81b0ab4214256a0821349b6641834f1006c0c91084260214812402a0a9) c3lTLRRLR

set_option maxRecDepth 100000 in
private def c3lTLRRR : E19B.Tree :=
  c3lN c3lTLRRRL (c3lU 0x864073412175388568057764016542332a2916b4378069dc10494f0ad2076c77802d5aa5041e0da6e041c285bb24d0b4ca0808b12a4796369685538d062a028286204484061300920a9) c3lTLRRRR

set_option maxRecDepth 100000 in
private def c3lTRLLL : E19B.Tree :=
  c3lN c3lTRLLLL (c3lU 0x189ccd21d4065a1d590d5a09d50484900c6a0a411ed959bb00b2418da813d33e41c0b8763a459166a81348111102684461052040c3ca094069) c3lTRLLLR

set_option maxRecDepth 100000 in
private def c3lTRLLR : E19B.Tree :=
  c3lN c3lTRLLRL (c3lU 0x42b02a33b29a328b2bb4202b88119091a5404b3918aa346a014038b216a576470078513a8a0488243040c1421140c4049) c3lTRLLRR

set_option maxRecDepth 100000 in
private def c3lTRLRL : E19B.Tree :=
  c3lN c3lTRLRLL (c3lU 0xe62cca872c810e622ec8a06e40286a4a4774eca80432d0403d226e84815cda0006a4c559083a9b4000b03298ba176462c00f8111e2e02908884504448288224089) c3lTRLRLR

set_option maxRecDepth 100000 in
private def c3lTRLRR : E19B.Tree :=
  c3lN c3lTRLRRL (c3lU 0x7156657826564425307657343234210172ba0139468667880ad0e2865612d0e18164188e9e06da30321a894483b55b48054a483b56910769409941112100ac40a2091080c7860720a9) c3lTRLRRR

set_option maxRecDepth 100000 in
private def c3lTRRLL : E19B.Tree :=
  c3lN c3lTRRLLL (c3lU 0x3ca9132a01bb280b9c3b223309a082911934254a818bb3f3880145376ba8266630548510304894083e4422601880d0049) c3lTRRLLR

set_option maxRecDepth 100000 in
private def c3lTRRLR : E19B.Tree :=
  c3lN c3lTRRLRL (c3lU 0x15e2541cd495cd91619c05d9850c80904edda50e28855a42a0401acb53da0b24460b5697214a3068e385d0122108904483e482448250142069) c3lTRRLRR

set_option maxRecDepth 100000 in
private def c3lTRRRL : E19B.Tree :=
  c3lN c3lTRRRLL (c3lU 0x2bb083209b2a0bab3cbac19312180921a83091ca52bdb17d00915836072b4687805403091048d7088a380242224218049) c3lTRRRLR

set_option maxRecDepth 100000 in
private def c3lTRRRR : E19B.Tree :=
  c3lN c3lTRRRRL (c3lU 0x90ca02eceea8ce90268c6a0c46028a6448d4764e130ad47051e605a808d51a86085c3a8903524b4fc0415804a7639263e829281104dc2a1442441822207000e089) c3lTRRRRR

set_option maxRecDepth 100000 in
private def c3lTLLL : E19B.Tree :=
  c3lN c3lTLLLL (c3lU 0x8053674364764605540627212102315347950a4632b165b2102ec13145686cae0a0e811d88566194c060d92b251bcc3230a8207435698ba636099881120c367004482c420a18210c0a9) c3lTLLLR

set_option maxRecDepth 100000 in
private def c3lTLLR : E19B.Tree :=
  c3lN c3lTLLRL (c3lU 0x4567736257826407536145000312423152b8a9376540652460375126ce8a0ca48a0dd522442ad998110c85398c232db19034207a314856b632055bc1408c0422420a1181060b208c0a9) c3lTLLRR

set_option maxRecDepth 100000 in
private def c3lTLRL : E19B.Tree :=
  c3lN c3lTLRLL (c3lU 0x40ba32832aa390c283ab243c018931921da128cd338431de00a2b80764395655441040d728a62ecbe6820dd86ca41518fcc051025c0a9cbb2d9207a98b32601465d1410aea209908426805044302140580c9) c3lTLRLR

set_option maxRecDepth 100000 in
private def c3lTLRR : E19B.Tree :=
  c3lN c3lTLRRL (c3lU 0x756461549803370275263667022144135a65b901243766ce001473082ec56cd560082da4c515e99a28120b182c154bb33501a9758b612406646412b91028605244121480c205400e0a9) c3lTLRRR

set_option maxRecDepth 100000 in
private def c3lTRLL : E19B.Tree :=
  c3lN c3lTRLLL (c3lU 0x47257364150210645387046603262354120ba53764986565800c4f7468b22c88a046c295cd9225958e04133d9d228cb2218259a03216b7865c19196908488260844443025022201e0a9) c3lTRLLR

set_option maxRecDepth 100000 in
private def c3lTRLR : E19B.Tree :=
  c3lN c3lTRLRL (c3lU 0x11a8c48323d3ab3b2bb22b3a8a1a11180caa0945839b3328115942180b376665012e029108284a04143202901ce070049) c3lTRLRR

set_option maxRecDepth 100000 in
private def c3lTRRL : E19B.Tree :=
  c3lN c3lTRRLL (c3lU 0x18339ab2233c2ba88443a3398a9200919328d4905a1bb1e81236928417b05662287493166ae024c68509968cad245e1968819b0cd402293b300431483b0a69576540278034112090c095c6605024880b00c9) c3lTRRLR

set_option maxRecDepth 100000 in
private def c3lTRRR : E19B.Tree :=
  c3lN c3lTRRRL (c3lU 0x100c9d9461cc2599d1895591d44850cc82c10e1d464a99e6a00baa31041cdb3bd10b9a81724356675881560c68f1224cca5014e0091a45e99caa03a095c4d01ab384601a7503b869266e889403148d0061044442824220c1b60e9) c3lTRRRR

set_option maxRecDepth 100000 in
private def c3lTLL : E19B.Tree :=
  c3lN c3lTLLL (c3lU 0x91485367074656753461547005122342301538ba7462646a2148762e050cac71062e19e8c086519120a5a3d1281b44b1f4114367b8052a96300355e121100ec043082842420920580a9) c3lTLLR

set_option maxRecDepth 100000 in
private def c3lTLR : E19B.Tree :=
  c3lN c3lTLRL (c3lU 0x409e558901591cdc611d558d8d140c48ad468d09e6019242413a058ac49d32826426b49a7381064e49873416e304a8c88922ca0d029d8658c10652810c9b25bb1b04ca50893b721663a09380360106100cb5482842620a1a00e9) c3lTLRR

set_option maxRecDepth 100000 in
private def c3lTRL : E19B.Tree :=
  c3lN c3lTRLL (c3lU 0x2091895de0d915d8d9505a2414c04c88514d229ec18659324930b81d15cc23254326243a1089756468616a648cf2102c5d088540da9d0a618f11828123d18c4b3241304b8129073566320654032051d8e088124143020a200e0e9) c3lTRLR

set_option maxRecDepth 100000 in
private def c3lTRR : E19B.Tree :=
  c3lN c3lTRRL (c3lU 0x4213b2833b2298ab2bc183b218a0a9181309a02d5b94b2c82c08236541ba76570504c8eb536602c720318a840e125ed92304152ca381d8b32a068573a0b924186520599014a088284482864040a3361880c9) c3lTRRR

set_option maxRecDepth 100000 in
private def c3lTL : E19B.Tree :=
  c3lN c3lTLL (c3lU 0x275460365087945614476736131023425a40853b9712639c00e496b0c1342c5e804498de26e8118db401454a58983b31a6400298b613a75632c41191044a0263c16010a0c80860520a9) c3lTLR

set_option maxRecDepth 100000 in
private def c3lTR : E19B.Tree :=
  c3lN c3lTRL (c3lU 0x1d9c6104e5a0155c0d914591805488cd095d900eae485909c4430521cd892b203480b8a429357663e68104a34e8c172c689229c4d9166e018f1213ca9c031525b1d241513ab90786262c2919c9223014c2024410607002c01a0e9) c3lTRR

set_option maxRecDepth 100000 in
private def c3lT : E19B.Tree :=
  c3lN c3lTL (c3lU 0x76102539a848253756716476134425230a25639b810763188054ca73162e0c62900ec6116a40998bca059c0a2cd0313178c0327650984ba62d0c0c48a049206105023082601500be0a9) c3lTR

set_option maxRecDepth 100000 in
private def c3lP0 : List E19Cert.Row :=
  [c3lPU [63] 135 0x4217530eca800bc0086c2a61d9500174010dd04c3b2a002e4010ba9876543003c4021752f0ca8600784042ea5da150c00f04085d4bb2c21801e0410ba9765483003c0421752eca870007804ac42a61d950016c0158d04c3b2a002d401b0a9876543003a4036152f0ca860074406c2a5da150c00e840d854bb2c21801d041b0a9765483003a0436152eca870007404ae84261d950016600dd04c3b2a1801ca01ba0978654300392037412ed0a860072206e825d9610c00e420dd04bb2a41801c821ba09765438003902375210eca860071806ea41e1950c00e280dd483b42a1801c481ba9076584300388837520eca9060071086ea41d950e000e20d90854c3b2a002b80b21a0987654005681621530eca86006c82c42a5e1950c00d8858854bb42a1801b08b10a976584300360962152eca906006c0ac42a5d950e000d80d95084c3b2a002ac0b1a0987654300354163412f0ca86006a42c6825da150c00d4458d04bb2c21801a84b1a0976548300350563412eca870006a06c6a421d950c00d3058d483c32a1801a50b1a9076854300349163520ecb086006912c6a41d9520c00d2158d483b2a1c001a41ba210987654005381742130eca86006682e8425e1950c00cc85d084bb42a1801988ba10976584300330974212eca90600660ae8425d950e000cc0dd0c843b2a1801960ba1907865430032a174320ed0a86006522e8641d9610c00ca25d0c83b2a41801942ba190765438003283752210eca86006382ea441e1950c00c685d4883b42a18018c8ba91076584300318975220eca90600630aea441d950e000c60990854c3b2a002780321a0987654004e80421530eca86005c80842a5e1950c00b8810854bb42a1801708210a9765843002e0842152eca906005c08842a5d950e000b80995084c3b2a0026c021a09876543002d4043412f0ca86005a4086825da150c00b4410d04bb2c2180168421a09765483002d0443412eca870005a0486a421d950c00b3010d483c32a180165021a90768543002c9043520ecb08600591086a41d9520c00b2110d483b2a1c0016413a210987654004b80542130eca86005680a8425e1950c00ac815084bb42a18015882a109765843002b0854212eca906005608a8425d950e000ac0950c843b2a18015602a190786543002aa054320ed0a86005520a8641d9610c00aa2150c83b2a418015422a190765438002a82552210eca86005380aa441e1950c00a68154883b42a18014c82a91076584300298855220eca906005308aa441d950e000a60d19084c3b2a0023c0a210987654300274144212f0ca86004e4288425da150c009c451084bb2c21801384a210976548300270544212eca870004e06886421d950c009b0510c83c32a1801350a219076854300269144320ecb086004d1288641d9520c009a1510c83b2a1c001341a29108765430025c145220f0ca86004b428a441da150c00964514883b2c218012c4a291076548300258545220eca870004b06a48421d950c008f0549083c32a18011d0a921076854300239152420ecb086004712a4841d9520c008e1549083b2a1c0011c1,
   c3lPU [263,504] 63 0xb748642130e0174006e8261d950c026400dd4843b2a1804c401ba9807654300984037530e0ca860130406ea61d8150c026045ad219084c3805b00b1a09876543009501635210eca86012902c6a601d950c0251058d4c3832a1804a10b1a987605430094117420ca8653000e212e841950e4a001c415d0832a1cc1003881ba160543298007089742c0a8725000e10ae858150e60801c20dd0b282194c003824ba165043928007045742ca08730400e086e859500ca6001c0a5d0b2a01c94003812ba165403982007023742ca86053000e032e85950c24a001c055d0b2a184c100380965a4321098700ae00434130eca86011a0086a421d950c0232010d4c03b2a180462021a98706543008c2043530ec0a86011821e841950ca6001a423d0832a1c940034827a106543982006902f42c0a8653000d111e858150e4a001a213d0b02a1cc10034417a165043298006848f42ca08725000d089e859410e60801a10bd0b2a0194c0034147a165403928006824f42ca80730400d045e85950c0a6001a063d0b2a1849400340a7a1654309820068134e20ca8653000ca129c41950e4a001941538832a1cc1003281a71605432980064894e2c0a8725000c90a9c58150e60801920d38b282194c003224a71650439280064454e2ca08730400c8869c59500ca600190a538b2a01c94003212a71654039820064234e2ca86053000c8329c5950c24a001905538b2a184c1003209,
   c3lPU [15,1008] 54 0x18150c86ea6003f003282190dd4c007d006540321ba9800f900ca86043753001f101950c806ea6003e1032a19085d4c007c10b0543216a9800d41160a86434d3001a812c150c86a5a003501582a190d4c3006a01b5043216a9800d2116a086434d3001a412d410c86a5a0034815a82190d4c3006901b5403216a9800d1116a806434d3001a212d500c86a5a0034415aa0190d4c3006881b5430216a9800d0916a860434d3001a112d50c086a5a0034215aa1810d4c3006841b5432016a9800d0516a864034d3001a092d50c806a5a0034115aa1900d4c3006821b5432106a9800d0316a864214d3001a052d50c842a5a0034095aa190854c300681170543216a9800cc10e0a86434d30019811c150c86a5a003301382a190d4c300660175043216a9800ca10ea086434d30019411d410c86a5a0032813a82190d4c300650175403216a9800c910ea806434d30019211d500c86a5a0032413aa0190d4c300648175430216a9800c890ea860434d30019111d50c086a5a0032213aa1810d4c300644175432016a9800c850ea864034d30019091d50c806a5a0032113aa1900d4c300642175432106a9800c830ea864214d30019051d50c842a5a0032093aa190854c3006411,
   c3lPU [123,133,774] 5 0x5d143b2a49809c01ba1276549800114036344eca9300022404e849d9526000430098d13b2a4c0008501,
   c3lPU [7,1080,1985] 3 0x130eca97420602608661d96d2840c04c08cc3b2dd2081809809,
   c3lPU [1055,1120,1920] 0 0x0,
   c3lPU [63,193,1856] 3 0xd74ea86421202b006da9d50c842405500dd33aa1908480a901,
   c3lPU [63,193,3840] 0 0x0,
   c3lPU [497,517,1033,1794] 43 0xe52ca9477004b2001c9a5528ee00962003932ca51dc012c200726549a3b8025820e052ca8757004aa01c09a550eae00952038132ca1d5c012a2070265493ab8025420567530e02ac046422c8ea61c415808c820a1cbb2c150010888413976528a00211088730eca436003e20850de5960a8008424209bcb29450010844439786521b001f084286ed2b05400420a104dda54a2800841221cbb4290d800f822143765982a0021030826ecb251400420510e5d96086c007c094502a193b4880e4848a04532769101c88914086a4ed220390922810c95da440720a5402a1933c880e288a804532679101c49150086a4cf220388a2a010c959e440710c549c3b2881200d10c984376521a0018118a24953006ec02c2285492a60c1d8058434c239b290d000c04c512a49803760160942a5493060ec02c11a611d8d486800601628954a401bb00b02a152a948307601604d308eca6434003007144aa6100dd80580d0a954c2183b00b016,
   c3lPU [11,28,1000,3600] 42 0x248d9505c2e80bc82581c3b0aa49016902b038761542902d20324c6a82e17405e212c20dd8552480b4415841bb0aa14816881926534170ba02f089610e6c2a92405a10ac21cd8550a40b420c932a18b85d017824b087631549202d045610ec62a85205a08608d9505c2e80ba82501c3b0aa49016502a038761542902ca0304c6a82e17405d212820dd8552480b2415041bb0aa14816481826534170ba02e889410e6c2a92405910a821cd8550a40b220c132a18b85d017424a087631549202c845410ec62a852059086861d95248c00a90350c3b2a49018152051ba65439870028224374ca87300e05044680e61d1498409883501cc3a290b0131051b6a543987002812436d4a87300e050246824e1d14984098435049c3a290b0130851b65a4398700280a436cb487300e0501468260dd1498409823504c1ba290b0130451b654a3987002806436ca947300e0500c68261cd1498409813504c39a290b013025,
   c3lPU [543,672,832,3168] 35 0x134486210eca06a4426890c601d940d4844d1218c383281a9049a2431876050352053448630eca006a40669084c21d940d4484d2109c03b281a8889a4213870650351093484270ec0a06a20a69084e1d9400d440dd1218843b281a510ba243180765034a117448630e0ca069412e890c61d8140d2815d1218c3b2801a501ba42130876503492174842700eca069222e9084e1c1940d2425d2109c3b0281a482ba4213876500349033020ed6a8640646426041d96d0c80c8c44c083b2a599019184981076543b20323053020eca8656064606a5c421950c80c09854b8842b219018128a971085463203024952e210a86c406048aa5c42150c980c090d48bc032a190180d0a9178056432030191522f00a8c64060312a45e0150d880c061548bc02a1930180c1,
   c3lPU [74,97,145,166,1876] 4 0xa983b52176403d061752c2a50e86076062ea4985cc2140e40954c20b9281b01b038,
   c3lPU [14,249,259,517,1808] 3 0xe6553080cb60830228a5952c5ce00fd0454932a589bc01f908,
   c3lPU [11,504,529,1042,1548] 0 0x0,
   c3lPU [63,352,386,1090,1793] 5 0xd814c32a3d023c2036504ba982703d440d408a730e3608a280d4a6861d81010a501a3b2954c0801b2a0,
   c3lPU [11,21,993,2584,3328] 3 0x2f7530a60840784485eea60d50080f0860a054c1932d820106,
   c3lPU [21,259,745,1050,2816] 2 0x18a2ea55cd040eb0251a4c3b5a80822206,
   c3lPU [25,69,1992,2092,2114] 0 0x0,
   c3lPU [392,515,884,1281,2181] 4 0x42b6a98170503dc006ec3752a0900728225e05950e88011b4038c4b2a1d8101f608,
   c3lPU [52,76,98,937,3089] 3 0x1730ec0428b4096028e61d808516812a05032a1bcc5d102401a,
   c3lPU [641,776,1160,2062,3696] 5 0x9aa4c3835102250413549870a62044a050f74ca92206091406041d950a68c0fa02c083b2a154981f403,
   c3lPU [14,521,532,994,3090] 0 0x0,
   c3lPU [50,489,548,1544,3075] 4 0x48ba923106703b0304b530036ce8082030d661c1058a81280e49b2a08439581f00e,
   c3lPU [131,252,265,774,3200] 4 0x452ba9176303b41054c730e360a08a02a114aea45d8c0eb042531cc38d8282240a,
   c3lPU [448,636,641,770,3329] 3 0xa48c77530e009e1084918eea61c013a21528124c3b18826043,
   c3lPU [321,386,1728,2051,2364] 0 0x0,
   c3lPU [1036,1042,1505,2053,2570] 2 0x1661daca9041410892dd4c32381827019,
   c3lPU [42,84,153,164,194,1799] 27 0x12861750eac40bf201d96282504ec176203b2c052498d82ec20a9846173b5205b82153082c6eb640b702124c2ea1d58817d4033ac504a09d82ea4067580a4931b05d4413508c2e76a40b68426a1058dd6c816d0421c85d43ab102f9806578a09413b05d280caf014926360ba482629185ced4816c884c520b1bad902d908ba9156403720590837522ca08e640b2084841aa61cd1415a304bb10c1aa0502a4489762815304a054860240d530e68a0ac981e58860d5028151243cb140a982502a2301026a9873450562c0ed24306a8140a8521da4a054c128150983b2a449180d029061,
   c3lPU [98,164,263,328,400,3777] 27 0xa90ec5742120da4810ead6025d881ac1821d2dc48339035828984765ba32106903130e2a0974640ca050ca41862d69019c09194b00dc52a03380c987510b43a2065014690ec5742120d94804ead6025d881aa1809d2dc48339035428084765ba321068830d0e2a0974640c9051ca41862d69019a09394b00dc52a03340c687510b43a2064814870ec5742120d8c80c6ad6025d881a91818d2dc48339035228804765ba3210684310ce2a0974640c88509e41862d6901990913cb00dc52a03320c867510b43a206441420f136c68b40c40c441e62cd9528188148852a1cc3b5830019,
   c3lPU [42,76,240,261,274,3718] 26 0x2a50dd4806e0204a05d29b4100a483f92054872310a6907d210648e3300b560f6106608dc582d281e410881c5d3b22903b818980243571ba075022a8ce03125560e6025a50dd4806e0202a03d29b4100a483f520b4872310a6907ca10c48e3300b560f5105608dc582d281e210c81c5d3b22903b418680243571ba07482268ce03125560e5026590dd4806e0201a053a9b4100a483f3204b872310a6907c6104c8e3300b560f4906148dc582d281e110849c5d3b22903b218860243571ba07442286ce03125560e48250dee26880581c0c410bad4b2458037089,
   c3lPU [28,37,232,2096,2114,3972] 27 0x26496c1530e12d1420c9298542e425220ba1934da885049422132a648790b0908248cb4f72462011d045884d21ed668232052d4980c3a1304540919824706b3a08880662496c1530e12c940e09298542e425120a39934da885049222312a648790b090424c8b4f72462011c844984d21ed6682310552c980c3a1304520991824706b3a08840664296c1530e12c540ca1298542e4250a0a1b934da885049122321a648790b090224ca94f72462011c444858d21ed6682308554a980c3a1304510998124706b3a088206420eb56930610c248c841229d96c21048a1952b400db841083,
   c3lPU [7,138,388,776,2418,3588] 26 0x2024dd9692c42ac40bd0c32a4811854809085b243617a0a698010b6846c2f414d280216d0c985e829a481ca5b43a905052448b651287390a0a288272970cea4141490a2d94609ce42828a109ca5c3b2905052418b651872390a0a2823162ce865214140b022c591cca42828150458b21b948505029074b269830a509e482e9652d0614a13c885d2ca618c29427908adc4b1923d004e0c15b8936247a009c142b71264c8f4013824448ee551e028268260935421dcb804c049123b594780a09a05824d490772e01300a448ed525e0282680e093521c5cb804c019,
   c3lPU [97,131,156,2084,2120,3857] 26 0x50d5da4a2e82d2600a1ab3cc15d05a4a0943780a625b0b2888574acf0280616110a50dc228996c2ca1415d2bb42081858422698501324ba0ae814d30a206857415d01904d5da4a2e82d160209ab3cc15d05a2a0493780a625b0b2489654acf0280616090924dc228996c2c9145952bb42081858222968501324ba0ae4152d0a206857415c8190c55da4a2e82d0e0218ab3cc15d05a1a0439780a625b0b2289744acf028061605090e5c228996c2c8945d12bb42081858122986501324ba0ae21530ca206857415c418841ee8d61a42b0291083d59c2b4856032,
   c3lPU [60,467,517,522,1030,1033] 27 0x68b5370ec02187400d2966e1d80430e401a54adc3b00861c40675432b98010c182086b5370ce02186c010e966e19c0430d4021d4adc3380861a40765432b89010c1420436a80d0f5217e481968852cde242f48432d10a5b9cc05e904215b40687a90bf140ca542966f1217a22194a852dce602f44210aa58343d485f8606521a4b37890bd090ca43496e73017a110c91969e24042eb8019322d3c48085d68032654a789010bac80215304eac68171840d061c0996682da901a40b8132cd05b4a03487102659a0b68c08630e04cb5216cc810e05c0996a42d95021c388132d485b260,
   c3lPU [19,28,41,98,2954,3137] 26 0x6ea41da14c835c184bb2d1c102086a8244798b5201a30d2c40373080ead461a1841d6a600850ec33b0224bc5a900d186952019b840756a30d0a20f4b3004287619d411261ed48068c34a500cc5a03ab518684907a95802143b0ce908870f34b6c421989414ddad0a2680329225590b2a049b864230937642b08150c6448f064b62152c18881520de696d884330a82b9b5a144d0065144a2b165409370c82612e6c856102a18c491ce096c42a5831082a439cd2db108660d05763b4289a00ca1894436ca8126e1902c25d8d0ac20543185239942d8854b062085,
   c3lPU [133,266,642,769,1520,3075] 27 0x4eca37530681ca9009d96c6a60d03951013b2dd0cc1a072a10786a4329b500e3090f14c865720a1c6111e1a8d0a6d4038c143c531a15c82871824786a3249b500e3030f14c649720a1c6051a9e150ec424383043543aa18dc8070604b687543a9120de81868431520f6c1b8920d04a2a5c1ac371221a10d4483db06e2283412a89706b0dc44868435300f6c1b8860d04aa61c1ac3710a024c0bb5d1186d04ca8697213b040d8093512ce4366801b01181261c5ae88c3681654349389d8206c029a896271b3400d804c0930ec374461b4072a1a485cec103600cd44b10bd9a006c016,
   c3lPU [500,519,1160,1792,2312,2688] 25 0x2a00dd4bc19077c405401ab978320ef840a803536f0641df041c08eea585503b6025230d992bc4875842a461b3257980eb08348c2764af121d608a9184ec95e603ac10d230995abc4875812a46132b57980eb022082d664af121d5108105acc95e603aa20820b1d92bc487542204163b257980ea842082c656af121d50481058cad5e603aa08b11a2d4dc080742486234a59b8100e8450c46952b70201d08616ea50ca1c40398252dd4a1943808730495ba934287100e6054b7526850e021cc0a56ea4c921c403980d2dd49924380873019,
   c3lPU [21,42,82,97,1923,3084] 25 0x49dd33c228087da40b1a962405370f94416352c84a0e61f28426ce99e114043eca05d0cb12029b87c920ba1964250730f92213746cf08a021f6302ea4589014dc3e4505d48b21283987c8902ba937610540f6861728630eac041e8922e50c5e194803d12245992548832879230862145a7b030f04490c4294b6e601e0862d24c61d58083d0a45a498bc329007a14483b24a910650f226104c28b4f6061e04920985296dcc03c08c5a1c8c3ab0107a0c8b43917865200f4189065695220ca1e42c20859169ec0c3c052410b252db98078098,
   c3lPU [21,26,38,41,1008,3075] 20 0x41876320b9a0ff410830ec6561521fe811205d8c82e683fc84240bb19585487f90448716320b9a0ff11090e2c6561521fe21121d84c82e683fc24243b099585487f84451876320b9a0fec10a30ec6561521fd811605d8c82e683fa842c0bb19585487f50458716320b9a0fe910b0e2c6561521fd21161d84c82e683fa242c3b099585487f444a29871056340fc4195250e20ac681f8432a609c4158d03f04654c39082b1a07e04c,
   c3lPU [51,69,88,138,148,3852] 20 0xa98765b321010518175268ea10c420628261ced58090440440dd4a1bac013081860987b3562014101084930ecb664202093006a4d1d4218840a505439dab01208804811a9437580261028c150f66ac402820110a521d96cc8404116050c9a3a84310812a08a73b56024110050343286eb004c20498229ecd588050401214c23b2d99080821c0a91347508621023410f476ac0482200606a450dd60098408b043d59ab100a080142,
   c3lPU [60,963,1029,1034,2065,2082] 20 0x24ba9876510109c00569530eca20213400ae9261d94404264015d4a43b288084c40298765401a3107410530ec8a207420e810a25d950068c41c84144bb22881d083904287965401a310711050f2c8a207420e210a1da550068c41c24143b4a2881d083844b98760154a3106c41730ec208a7420d842e25d805528c41a905c4bb08229d083510b87960154a310694170f2c208a7420d242e1da405528c41a305c3b488229d083450,
   c3lPU [261,274,522,529,1052,1251,1792] 21 0x4dc20839b29088a809b814073652111481370208e6ca422288262d041d8c94444c04c58a03b19288894098b104763251112417524862caf021e24114426299ecc4344420a84c53b1d886884ba94231657810f0a08a32114cf6621a1210564229d8ec434225d4a190b2bc087830451980a67b310d05082b3014ec7621a092a09040de594429425410a01bcb2885244a821043796510a44945082072eac2146228a0500e5d58428a45140821cbab085128,
   c3lPU [7,26,276,289,546,1068,1745] 17 0x32d4394a01d891d0050387942ab61218040b4f02d285623e60016a1c5a50ac47ca025b4299380d08e8a0418a056b37211b11042eca1271482322129ceda04a55045c4125b2c19380d08e8604180a56b37211b09042eac1271482321129cdae04a55045c21521084b39c2885502054617a8239114311264b42ce09022460815059ea08e4450a4499528b3824089142,
   c3lPU [63,480,584,656,1104,1288,1540] 16 0xab07891236512b840a80536ed430253009500a6ddaa044a600dd3844909b2895a2045209b67a181294048a4136cf502252806d60c82851d849c815ac19050a338939015b38201a476127104b67040348ce24e206ad581cd08604942155ab039a1408928414271098653a11290484e2130cb46225204905c25a14e844981120b84b42d1889301,
   c3lPU [23,56,74,162,193,292,3724] 21 0x3b4c5a9250189994065ba018273413122021512e8d64625e40a1ec2569850c4b480b2a0dd014c389586087193a2b6041230a10e2c7648b522420845a62d49280c4caa04add00c139a09851050a89746b2312ea044f612b4c286259404d506e80a61c4aa302b8c9d15b0209145007163b245a9120842c3316a49406264d0166e80609cd04c18802d44ba359189730272b095a614312c602a683740530e254981d464e8ad81048928380b1d922d4890221,
   c3lPU [42,112,156,1153,2066,2240,3876] 17 0x45a9b103a0c88e282a10b723548911a490e8d174460b224c9090424dcad5a04e9208ac1ba5854b09c21178351a26b041364124cb07680f2226880e16cd881d064470c1500db91aa4488d1487648ba2305912628480326e56ad0274504614dd2c2a584e088b9c28d1358209b10925683b40791134206130ca74e82421811a596068d1c2c4c0229439cb250ad896007,
   c3lPU [25,259,1156,1288,1538,2282,2832] 16 0xb3741062a581118036602ec4930a2660154a6dda1004c45a282848d4139b2094441529b6784013116860a123144e6c8251084e48502de2984e92250a3ac4b1d908f241392104b78a613a449428f0b2c76423c88514adc420e584f8a222958b841cb09f1249046258a1b31340a8628cae1516427811641194a286cc4d01a18a33a8545909e025,
   c3lPU [389,515,636,1057,1216,2113,2336] 17 0x58ab1a143c8092c10b156348279012581124cb0e8760221f011d8c12454ae0464483b1824a895c08c888675089b1a3213f024cea1123746427e02a550e1842e884bc035301ca0a95c08c510a60394512b8118a108e0b316346427d0491c16606e8c84fa053a9a34085d109740695304218a6b1382252a6085034d6270429d40c90629ac4e0493a819240d3589c08a,
   c3lPU [88,168,1296,1568,2103,2816,3264] 21 0x2995d3b084c0a340c532ba761908146814a6574ec330028d024a4215d05ae85094214842ba0db50a128229085741ba61425025008d2e2b74288910a011a5c6d6851121140234b8dd28a22412319b504a7614041846336a08f4c2808288c66d411da850104904323c8add0a218420864791b5a144304410c8f2374a288604825611c5ae8508a2104ac238db50a114220958471ba6142282427720a94ec28043084ee4151e9850085109dc82a3b50a0109,
   c3lPU [448,648,1200,1799,2320,2592,3136] 21 0x24328558b990aa88448650ab137215510490ca156264e2aa206de2915a4c8454c065bc522b49188a980ab78a4569213153012412690b56ec2a0190824d2169ed8540311049a42d3b58a80615123469ab8714e0a8a2468d3516e29c149448d1a6a1ec53828c22c8d5b8190a604c84591ab730214c09508b2356e6402981244d6c1a90a605281609ad83524940a502a135b06a498214a05232d6148650e29007065ac290e09c5200d0cb58521c390a4019,
   c3lPU [41,146,870,1027,1104,1164,2208] 17 0x29bb21580c48b1e00573642b0189163a0094036a506ec2c2841610de85ae4057d041b2d21583cc0aea0140a1b528376161220a906f42d7202be420d5a90ac1e6057480c5d1324a9b88a1814698b254a13714b00a76c0852b4e22b4a06d48d866811c5610c3958a502b1c8ab21136b04295a7115a30364a6c33408e2b0461ec8528158e455888cc39d8a32900a7015,
   c3lPU [35,221,769,1090,1408,1584,2624] 17 0x2b51c00a3c90b1c0856a38017492163808c50ae87743228a4414919e02c4e45b48429233c00d9c8b69045317a6b840916b050a62f4d690122d60912cc9a861d645240914d1d83b2428b480a29a3b07468516900c5750ea86c022cc828aea1d518c045990351ca8d8313a0ac128a3951b0267415824906960a4ec322a0448c41d4a291ac590851883a9425358b2106,
   c3lPU [30,100,168,963,1104,2192,3073] 16 0xb35472810a6171441360eac290742c28229865cca142c5b5025a9a39408530b892090b7561483a16121142d2e650a162da411cc951a6ea005341149aba1400d30b86204617932580b16cc10560aec308742c181254dd0a006985c29020b3c992c058b650820b5761843a160a082648ad3570029908a98c414a1d245b91851b082943a48b7130,
   c3lPU [259,352,1220,1568,2110,2432,3073] 16 0x451890372b6174a208a3120e656c2e9421e2d0c5681a45c9883c5a18d28348b9308a4056821b3915260935040a68ec22d0a426a08150dd845a14455c01ca2bb08ae250ab80395476115c49116420ecb4722e08462c841d5a8e45c10490a4d83b4518a020518975a4b620156122312eb568c402ac2246588d5d2280590288cb11aa3c500b2049,
   c3lPU [69,134,268,760,771,1344,2432] 17 0x122bb4c00dd0a3e00a421093658716f8414842072cb0e2df040515a0c9e6e855502292505b98c48ba8248a07246b13515b0452962f0c60a42ce08549281ecc6245d40a4503932589a8ad81294b1768305216702208b0c64f3562a98118902adcc6605d212525b8c318128b34229a02746b15315a842c4814f663302e905292dc5a0c09459a094d013b258a98ad411,
   c3lPU [49,385,1296,1632,2240,2350,2576] 21 0x20338945d498c14884067128ab9318290880ce251536630520ad2a548e1d8460204da54a91bc308c0405b4a952376811808060a8c24f53062fca20151849e6a0c5f94202a3093cc518bf2824b8a523976117c4129714a46f2c22f88152e2948dda445f101b2bd4c590818bd098657a98b120317a128caf531620462f424a610c16dc8685e02c4c2182d938d0bc054984305b217a1780a552ac0e864362ec126a5581d08c6c5d822d4ab03a109d8bb043,
   c3lPU [193,261,518,1154,2107,2180,3840] 21 0x3dd01c2a3090c84607ba035846121908a0f7406a90c243211225501e2e98c863a124aa03dc53190c741495407ba863218e819152ae8420d6318a822a55c9041ac63148454ab90a0358c6288a79b486521318a4c14f368d0a4263149429e6d196084c629243c4db2108528c41a0789b62410a5188320f136c42814a310622a5ac9d5060c618b054b592ba0c18c3150a96b2547183186290cf054086a323081919e0a900d4646102a33c1521828c8c204c,
   c3lPU [387,517,1212,1344,1538,2116,2568] 15 0xe4b72946c2033e481c96e690d84067c883a90d259cb00ce8224926ba3810519b042ea4356872c033a049249acea041466c08885d2149b3c0cc32010ba49236781986202ad648612f0308b01d4d18a02ae4659303a9a341055c8cb250851a723b9601940c5086b363404e3241861469ccae58065029421ac8dd0138c9051,
   c3lPU [60,146,1027,1120,2081,2184,2886] 16 0x83a24501b6919ed006a0ec855712355840a8d6d20419c6a30445192280db48cf5803057642ab891aaa20474b69020ce351422c850c2a5d585da42581a92438d30d32a042538601ba71a450349646cf00323448468592c9cc26068104d98292438d30d31a045238601ba71a430356846cf00323444469852c9cc260680849aa343d5c900c8085,
   c3lPU [28,168,704,819,1120,2128,3456] 16 0x7241530b9a61b5014e482a6172d436a026a14c50a6c186cc0354298a14db00d98059041328ba651b0815208265174ac361024e1c05256ca86ba031c380a4add10d7405581963207ba18e2910ea16c874422f0511c051669ac8c69843380a2cd35990d308567b83145a921ac094cf70628b452358125caac05914e466023395580b22c98cc045,
   c3lPU [19,84,202,1058,2177,2872,3076] 16 0x5702964ba131bcd0056709520e2a3519020ec091c699467300a8394b25d098de58023b84a907151a8a81166048e34ca3394045d91640aacc5f204cb0421d92d08dd284b8a602475311ae4834a3650c872e370818c500962e59c6d902c83421d92d08dd184ba8602475311ae28342b650c872e370418d040962e59c6d882a32cd4085b90c500d,
   c3lPU [35,898,1260,1296,1537,2096,2114] 16 0x419b78a60231bd4108336f140c4637a810692d625809c6ac840d25ac483138d590404528a976b3181102804d43706b2336025009a86ce16466c029428a4b38518e1218285149607a31c2428946a0530ce236442528d40a5a1c46c882c4d039daa308c30916b205137a481c0035628ae55210637c065ac8144e9d207000b58a2b9504c18df015,
   c3lPU [73,142,322,1029,1792,2305,3312] 15 0xe750820ad362f4a068e6e151809c6d9141352db80c218df224a47b98510631a444542c8e11726a32c8868e6e115809c6d90c1352d838c218df214a47b95810631a442542c8f01726a32c84490c6daa54207189432548141d8a8e21242431ba695081c6230c952104762a388451296c5c9820c6b011a52d893b0418d6013,
   c3lPU [52,67,273,332,416,546,3226] 16 0x1a95b3642071b9600170f4c42b26386901a8c5e140a50685021a3103c50ca8caa0161a4b8370921c90c1492ca76205038e0856a59ec9060c6c402c54ad9b21038dc7004b87a6215931c2c817462f0a0528341812d1881e2865465300a8d25c1b8490e4460749653b10281c6842152cf6483063610160d681ac851c5f9048bd24ab1c580c6029]

set_option maxRecDepth 100000 in
private def c3lP1 : List E19Cert.Row :=
  [c3lPU [131,172,208,274,2068,2081,3658] 16 0x5a947b302181c0b006130d4a48e2375480ee9d224184868a8250b3d94a9820c9501461b5a870921c8860f09647522ca3890449a629ed04146d202d2ca3d9810c0e038003986a524711ba641674e9120c24344c10699eca54c1064980b20dad438490e4230874b23a91651c4422c5314f6820a368816a4d2c1c85a06088490b4a459ba80c4019,
   c3lPU [194,259,832,1121,1566,2592,3200] 21 0x39d895432848eb91073b12a685091d7210e76254cb0123ae4108e0596ea5d07542811c0b2d5cba0ea848238165a9b741d50884ec1309746a3a60449d8262d28d474c0493b04c5d21a8e980553b416a87291d0320a7682d14e523a06214ed05a1e8a4740c203213d8cc2d0e713006427b9185a1ce2500c84f7302b439c49104a0d9eea547305820941b5bd4a8e60a8412836ba7951cc14824f016952ac39424449e02e9255872844893c05d4a2b0e5085,
   c3lPU [401,560,591,1216,1792,2368,3073] 21 0x20cc15d3b18f2888041982b7a631e51080833056ed463ca2094a1ec186a5078c142943d8350ca0f18245287b06a9141e30444af076035283c206095e0ec286507840a12bc1d8548a0f0812896ba0452171de85112d74084a2e3bd09225ae810855c77a1141cbad0310a0ee41883975a026141dc829072eb4042c83b904a2695cd1842c7689444d2b9a0b058ed12489a5734106b1da24436a85472ed03b02a06d50a8de5a0760520daa151bb4c0ec0a2,
   c3lPU [352,711,1200,1544,2432,2576,3136] 21 0x2c5c983d3108f982458b9307a2611f3044b17260f442c3e608566189ead0407c4062cc313d58a00f880a598627ab1041f10130ed406562a83dd4121da80cad4507ba8143b50195aa08f750130b18479a651ec228616308f2d4a3d8448c2c611e59687b088cb3895d402a0f510c96712ba85041ea2152ce25750a803d4424d40aae5861c7a0161a8155cb40b8f402a3502ab968711e80526492d6a150e3cc070c925ad4229c7980d1924b5a843d0f3019,
   c3lPU [56,161,212,1034,2113,2854,3200] 16 0x6b0152843a7200c808a36ec721443fd8428a0c5d652d87f300b058a9421d3900540415b76390a21fea2150462eb296c3f9404ea61c98105478a0290d8539cb2c0fd288b10a85764321f84912696f054c203ec846c4e41ca29187d1049588539cb2c0fd188b01a85764321f82912876f054c203ec446cc641ca29187d084c2a4d15b8818f500d,
   c3lPU [82,139,224,400,2053,2306,3640] 17 0x2cdc08139a51065402031b56479a20aa088d0574e12a2411405a60a944edc081a42503ab5c9a0c1004445283b7a0964204882f30824756c040501a56e0409cd28831a00118dab23cd1053046482ba709512086032d054a276e040ca1029d5ae4d0608012212c1dbd04b21022419784123ab6020240cec12b5064363c85221c5428a50ec7988654bb42289858e504c,
   c3lPU [111,385,529,1312,2208,2328,2624] 17 0x55bc3081aca103c04ab786103954207804032c870574e3a5822da8865d0c147e3025b510cba01a8fc6020a51923876b1d89116728f14a40c42d212ce51e29409885a4109183cb5c2510a4141230796b48a21482514a8ec40762424c122951d882cc4849814d995020b2c0f6288810a652794b2105090214ca4e936420a0a2d1a54c1c848384a45a34a98138907092,
   c3lPU [386,524,529,1400,2057,2816,3204] 16 0xa37062b849121f08546e04d7092243e0898c9c4126a2c7c3012d9b43d14820e8403ba84706219521c58175080ec432a438a82d08e6a1d458869215a11d4c3a8b10d222645083ba271218182c8a071744e243028551a9c0a04ec858233db504a94189060454675b82019a1fc086a8d40e5027642c099edaa414a0c483012a33ac5900cd0fe023,
   c3lPU [97,259,304,896,1232,1582,2576] 16 0x7a8b49621501dfa00e173464cb083af006dd14c822a4486c845ba2990544890d9044631a89502720b1108c635120a4e4162122a406d4d9c88942445480dab1b9112844a56027943181f50134ac04f268303ea016ac98500e15c888a455930a041ab91114475a32b06491210112eb465608d224202141a6ac5c914c8800c834d58ba129910015,
   c3lPU [321,414,612,641,1538,2082,2816] 17 0xabb025954490fc101576042ba8921f810552c8a216e63b7011e486116982c8a4283c90c252b059148488712ba540632210230e25748a0c6442026e004c9529d87bc028b9b20145ad11345017364082b5a2268902cae08534764050c0595c124a8ec80a1410389d2db248fd41120713ab56491fa8122c76a9524e03a9016144ca5ec1a884818c28994db835109029,
   c3lPU [35,194,413,577,1136,1792,3200] 17 0x34389aa5d148e6a103456b70a1281ff41068ad6e034503fe811048dc2da25489c242091b85c34a913844618a35b7409215050c3146b68e1242a092d868e4a1d147a4090a1da843b4d11280a143b508679a22500ce940ac27056455029d2815860cac8aa0325a8b1839451022284b51630278a2044480c2af0952463c0848061649acd288610500c2c931da510c206,
   c3lPU [97,574,704,1537,2051,2336,3152] 17 0x35ca280d4191158886b945018a3222b1094b7082124ec41d42296e1040a5d883a8213cda985324104488279b5306a482089094a64ec1302839c641d6a6e1850c07d8c43ad4dc320980fb18440b79261a53228290816f24d42a6450511e2e94e485907c888b5bc8252c191111096b7904a853222220aeb5726842d03b82444a54e2d81e887044894a9c5833d10e085,
   c3lPU [504,550,641,1600,2116,2305,3200] 15 0x4ad6802752e47684095ad00c6a5c8ed0443db18d124a91c81287b6312a495239014af30657408246d084d86481ed2288d20a043ad0da194919412a902751648b2308226c32416e91446903021d6852cca48ca0554813ab0a45918409a4067b3198222e02b60c4722ea9045804e9019ec4e6088b806d8311cb8aa411600b,
   c3lPU [140,326,633,896,1281,2177,2312] 16 0x76a8354b09124b880142904ae72c4930802852149ce589260852a45c918b3923824b21508796a32450454a9165262ce48e052c8541e25a8c9140922dd0993cb41214c071580634a9b23a940e2b006c953647524228ed25808549021232a09c4d85111f4228a3b4690215240828ca82731614447d049c285611ae4c8f0513850aa435c991e092,
   c3lPU [577,896,1153,1358,1552,2210,2320] 15 0x6ce84152a304ae820d9d0829646095d02229c03c90b592a8094538079126b25500b12a296f440c4a48a225452dca8189491235b894a52c01240986b712945a80248128ce130876a544a00e19c2610d6ca89401a32d249d80bc12702965a493b107824e04a54f23060cb6460064a9e460d816c8c00abda2c1b5490926013,
   c3lPU [112,147,1036,1057,2053,2072,3906] 16 0xa734192658b262540ed42b3646104c0a226ad4c9e184097942300c194ad5a11722840172ba9568254448d146480f6b24b8851698660add0c90104d1ba0c932c59311a07a6159b2308260311374a64f0c204bc6118420ca56ad08b894208395d4ab412a1246a832407b5925c228ad433056e864804259529e04a4c0968152994b3d400d92c026,
   c3lPU [69,187,578,1537,2054,2240,2848] 16 0x4938b52a71625d82092716b44e2c4bb021014dc66d8a09b2882029b8dcb141365086b905843a7126a8c10812c24b4e64ad1421025854a9cc95a24204995c3b28934424a687301b5292348294d0e6162a5246903291a42d4a0dc9190a52348592c1b92320c70ba68913522662a0e174d0326a44cc52219d4ae8050c9908a433a95850a193210c,
   c3lPU [11,104,437,546,1537,2640,3076] 16 0xb93054126782752114096ca330464e640ae40d50499e09d444505a328cc119398829b13208675a262a8100cea7343644594221244a9ec15893a814d9890433ad1314c08076539a1b222c911083254f60ac49d20a9cca442d5909c20c59aa100b3d493741264590b3187223e610c92a16630e447ca2100ee885a5e09b0a12059d10b4bc1360c2,
   c3lPU [104,467,526,560,1029,2068,2081] 16 0xa185b304926251a0142b1660924c4a3200aa1c6d80e549ee0144a850a3b59932b008905a1476b326550124ae8d403164f242249d51a8062c9e4444dad3120c039307009ba56241807260d00a9654072e2c471482d580c92a4609d2842a15d01cb8b11c4a0b506324a9182749108c204e6b3704ed089ec1205a694c8f0923da040b4d2991e0a4,
   c3lPU [352,700,771,1154,2053,2082,2240] 16 0x70268b4391527fc00c070ea854364a704180e1d49286c94e043c211ad0c859339107842351a90b267210d5664930ae24f990085e610ee81497a8810bcc259d0292f50891356a74b822328a1226ad48f704465122858e562d01c9ca08d0b1cadc203939409b063592781a2440a53056d48ea204f0146c18d65ca068910254c15b53a28813c049,
   c3lPU [13,259,772,1538,2166,2568,3201] 21 0x53149c3a0a8134540a6298374150268a414c530e682a04d14404a69d521ac096a24094d2ba435812d428129a54786b025a830cf4a42090724ecb019e9448120e49d95033d2881241c93b2909a06532487b242483340c6a490f64848866818c9521ec90908d900acc31a393e1c0b201958634727c341640330ac68e4f86401ace2a45d14930a40359d448ba292612806b3a98174524c23136d0a65482e4e03226da0d4a905c9c0544db4192d20b938098,
   c3lPU [14,277,536,1537,2066,2788,3080] 21 0x5b00c39a49513d580b608173492a27aa816c10e2692544f54822e595288dc092a4831a4dd3a90811b4828b9564a237024a8a0c69734ea42046d10a2e551a88dc092a1831a5d4ba90811b4228b59431a07227e310c10ea8743644dc60a2d524c681c89f8a43042ba1d0d91371428b54391a07227e250c10a8e743644dc48a9e410ed61889a844c24b19580bd12c083a79403b586226a0930926c5602f44b010e9e50c2d61889a814c24993580bd12c023,
   c3lPU [424,543,704,1296,2096,2120,3584] 21 0x40823acdb191469048104759b36228d2050208eb3664c51a40640a9946dd0ca2c424815328da39945882902a651b43728b1020742970b2ec5112100e852e15e58a224101d0a5c2bb494448160b94a78521286888c17294f04a250d10982e529e0854a1a2082d3095a4c394242405a612b48972848440b4c25690f25090855021e5acc84a08a22a043cb59189411425408796b2132822830c434166ea8500192188682cd5d0a00314310d059aa3940061,
   c3lPU [60,133,146,1027,1992,2116,3104] 16 0xab2987164329b420c34e407691253280a4ed90086294a5d0085d14c38b2194d9106a17203b489299205366c804314a52e4050858e26c294a0c0532a5b89184494080997086a4135b29444449670ce0b22524886454e1a8091ca4108828b5d1241b94720690786a4135b29424456870ce0b22524486544e1a8091ca408880ab5d1241b947106,
   c3lPU [41,69,200,306,578,656,3852] 15 0x14a6ec43209654a280e5168422dd8a8c41215884c1abd15088132a9174058629f0c10294c572ea653a1429ee601184d4a6408db0d28149c394b8038537621904b2a4940528b42116ec5452098ac4260d5e8a8240d9548ba02c314f460014a62b975329c8a04f73008c26a531045186940a4e1ca5a018bc1b4d02da143181,
   c3lPU [7,322,772,1220,2208,2305,3610] 16 0xb6a4573209828ca40920d430e566509086d00629589e4aa8c85a00c53293c95518840625378b1a29c26080c4a70f6345384a259c4a8210d4aa048cb38954021a95408901762b85a342900e002ec56b14685201a2a56c8e005d0a9828d4ad91840ba153049453a29b186728e06884a20d66f345440c514e8a46e19ca38162128831dbcd151029,
   c3lPU [133,162,321,804,1216,1563,3104] 16 0xb289a4357128b5006b6042ed53051290244d6e9811e0a5488489add0323c14a9080a4197538b229f12014832e6b16453e2224d1d8828614a942849a3b1500c29528482071968b54329302840e32d70a86526030ec82451a15caa8c81d9048b242b955188b8a120649532ac0e17142408d2a65581a2e495c5a100caa02a5c92b8c320195404c,
   c3lPU [11,101,552,592,1072,1096,1926] 17 0x12cd98a053b15f940529b1340a762bf24130e4214a87657a441d8aa61452ccaec8410d821bb2d415c90125b93140a762bf180a57226814ec57e282609c42950ecaf4483b514c28a5995d888210b43765a82b910264cb752f02856e051961ead24c80ad4063b25084129c95911832a154760982b0222ed482104a72564260c86951d8260ac048b390a182cd415701c,
   c3lPU [41,50,74,81,131,228,1944] 21 0x4b2a5d10843962c409654ab210782c58402ec15730468587010ae8e1d96440b060115d1bc32c80960c016954ba210872c5480d2a956420f058a881c582ae608d0b0d025951c3b2c88160a02b2a378659012c1402cb29744210e58a5019652ac841e0b14903b0855cc11a161904ba2387659102c12057446f0cb20258240688650dda140aba03510ca1b3c029574052a1943768502ae40c543286cf00a55c81486a50dda140ab88310d4a1b3c02957105,
   c3lPU [28,243,261,266,518,521,1920] 16 0x7321b0489562cd880e64216912ac59b082d8d1648421cb2d205b1a4a90843965a20b36459210782cb28166c92a420f0596481a1cc85026acb2444343990a485d16488403281a9b7652c70900650352f6ac58e1100ca2866dd94b1c14019450cbdab16382491053a428672b2891220a74904ec56511244168d0a19caca144882d1a413b159424,
   c3lPU [296,448,584,672,1033,2200,3846] 17 0x490d3c05b2996286042037158a9b2d508280462eb15365aa0846ad1580c9e4b48428d5a2b01b94969083587301b629a2ca0c8b0e6036d25459418a4944118dee0af82a49288231dbc15f05272891503ab62d008ae5122a0774c5a010e5485018dee0af81a4a90a031dbc15f03278295103ab62d004af052a20774c5a008d6acd9c09224b380aad59b381424967013,
   c3lPU [449,642,772,1156,1282,2057,3696] 17 0x5d118ac4b38167128ba2318596702ce23156642b12ce059c2a2acc861659c0b384c33aa54c195816c04c7654a983b202d809531560eca68458411996686c0c9d0b581632d48d81b9216b02a6532140a9872cc04c4268b412cf0570094850d6825da0ae011b2cd085993a16b01c65a910b37242d6034ca64209530e59805884d142a59e0ae00a90a1a854bb415c013,
   c3lPU [321,386,578,641,2107,2820,3136] 21 0x5c18ba54a9016a620b8317a495202d4c217062f528a405a9822ce05d2a5408b529059c0bd24a8116a510b3817a945022d4a10b300c486f565b52816601908deacb6a482cc032193d596d488354b21980762d88486a9652300ec5b1050d52ca6041d8b62062c3c8210b5d1640e0587902416ba2c81a0b0f20428d745903202e9e459508cad85205d3cb0aa1195b0940ba796514232b61183749250e0ac5681906e92609c158ad02a0dd24c3902b15a04c,
   c3lPU [44,73,82,138,145,1827,2496] 16 0x3241075a6892bd821749124a20ce5770220066adc8d58b5e0211a083ad34495ea10ab4892510672bb410103356e46ac5ae811ed0e69458a0b42423da49d28b411684449a83217b4562c6830460ce35308a5b9052dd0e69458a0b41425ba49d28b41168244a983217b4562c6430640ce35308a5b8852e8e1c805158b008c218cc1302dd16d114,
   c3lPU [240,578,797,1027,1344,2113,2592] 16 0x4a0689321b52ef8202a14684cf705db0205428d09dae0bb6025d081923ac3175888ba1032457862eb10940e8d0643725d2049600526e98c8b9c052c00a4db5191738062a940b156832e49105528162cb065c921051420ec9e98b8a140a2841db953171424a63b70245182e01154c76e04a8305c021a4e08582dd68b781549c10b03dad16f026,
   c3lPU [22,37,268,1227,1584,2082,2305] 15 0x68a210ed4525fb0125daad40d204bed404bb5d281a4097da4019478653ab22f9120566f2a0d1425ee2106521d94eac8be428159cba8345097b84485a370169422f47010b4e602d2845e8d02da12964085cbc9425b4522c810b9792442a1073469582ec34172e42700ca85e0640a85c0d1a560bb0b05cb891c032a178150,
   c3lPU [104,152,161,529,1472,2096,2319] 15 0x1134824ce7606118122690499ecc0c2301454a35988129834248a946b31205306844072c4b6e9146090500e5896de128c120950da1843b2c98132015b497380622e65082b692e70c045cca0a4c6de948218c0122498dbd29403180242b325084a6912f6449664a10952c25ec88808de616c698bf82a011bcc2dd0b17f052,
   c3lPU [273,772,1029,1482,2083,2568,3088] 16 0x1a49b073652315108349720e6ca462a11180eca4551e0c49502ba00cb155997829041657092ab82e2502c065722a8f06249815d04258aaccbc12820b3a84955c1712418b543926710310424d6a86f0324061c2c121ead42588cc305211b244d028d9800946b53478192030e0e090f74a12c466181908da1268146cc002a59c3b529024985016,
   c3lPU [38,531,552,1540,2144,2445,3074] 16 0xa5384097b612f8a8112944a036e65fd48150826de8da0c7a8852c1a04bdb097c4c089a42501b732fe940a80536f46d063d241cd9486d2a40c7220a5d498c393298d421783ba609125314680f1674c1224a628b021cee4991404c60a82343ca9598816f14259172a06b383162610f6724c8a0263034119e254acc40b78612cb8950359c18b0b0,
   c3lPU [22,176,265,1642,2051,2060,2496] 16 0x96b4152a8372e5820d3682a5506e5ca8414aa5ec190c4c4a8825bb09ca95418c5045b7a1496823326908cb308166f446492059c560e92ca4bd208ad8c51cbb0118440525a97b0643131262168ec272a550630c12d5e8525a08cc99422b4c2059bd1192281761583a4b292f44236a31472ec046108150ee815c6188c8828aa13051c5c8990045,
   c3lPU [30,41,224,1041,1160,2178,3876] 16 0xb67a2493805316520e316744d20a608a0526da1c4c940c312831a8d40395c97024864b892701a33264850764c20b2e85f4906012d8568a4ccb101dbb51249c0298b190781b3a26905304302972d0e264a061854194c6a01cae4b80a435a449380d19931428b3261059742fa2830816c2b452665840cc42d519e288ca842954dab98834194045,
   c3lPU [7,41,176,1036,1985,2136,3104] 16 0x3a028576b9131f408c26850e136a61e808c28a15dae44c7c82318a14384da98790217209b843a5306448214964ca70e5e488a1d008e6ad84cb10a182b2140bdd192212a15749038b62ea41424e1370874a60c4906812c994e1cbc891423811cd5b0996114350642817ba3242254a2e920716c5d44286e81e508da0cc03258843d29932197062,
   c3lPU [14,261,274,1048,2057,2292,3586] 21 0x1d8a32d3c4918e5803b1645a789231ca80762ca94f124639482a5d90e0942cc4240d4ba31c1285988441a974368250b3108426d695250e2a650e00dae924a1c54ca1a01b5d4a1438a994320952810ba43632e511750a8624d2e644a06548602e90d8cb9245d42298934b991241952108ba43632e45175086a24d2e644884ea0995c2504c08c41d4312b84a09811483a8652709413022512d60434eb085dc20e5ac8069d610bb821cb590853ac2177023,
   c3lPU [23,76,137,208,352,388,3864] 21 0x84d5a9942397e8a0ba89367124533110420856b06f4c65610aa4104d49a2cc6c2090cadd183241748245491b308762321044ed0a0697342616085826ad4ca11cbf25005449b389229984829042b5837a632a884f20826a4d16635105c656e8c1920ba2125248d9843b11904222685034b9a130a8420d356a6508e5f8a828224d9c4914cc14104a15ac1bd31952429704135268b31a4822f2b7460c905d08912a46cc21d88c8111314281a5cd0985221,
   c3lPU [73,152,336,769,1073,1734,2576] 17 0x41498baa5d31a2d005304a76b9823438108a2e60d5172682411145cc1aae24d04810cb2505c1b919f8241964a0b873233f044f1572620c4a67a031e2ae4c40994cf4055ba8b01c94219d805b751603982433b006e1123468ca4671422840c992d5e0cd89250819325bac19b1223b59a46217033421876b348c4e2066842ad60e4509c18cc8165ac1c8a103b19902a,
   c3lPU [45,276,536,963,1288,2564,3074] 16 0xa29614083b534d14169406ae324c696241262c8e8559ccf4445148b2041da9a6860b4a3057192634b0a093056742ace67a1222dd9652840cd2408bc930a01c5a9a64a08a40357912634a9201136474a2ce679211e485900e2d4d3230452182bc8931a54500892b3a516733c8884f6cb283406691046595c0d2e848d18584b2839a5d091a3070,
   c3lPU [84,194,273,1806,2053,2066,2152] 16 0x7b8a90145323419016f152028a64682a00425ce90996cd62500d8429924d39ab490230b15764a834a9032e30c8a7564669105c268852d960d5218530c215b9a81a942101973a4265b3585416210a64934e6aca40c82c55d92a0d2940bc8c3229d5919a241079a214b658354460d430856e6a06a48855184aa41e2cd404c4c5a9d132039a7089,
   c3lPU [194,324,644,1282,2055,2488,3584] 21 0x3aa015cc18d1a7460754029b831a34e8a0ea80531663469d122c68c126189cd0a12100abcdd41b1ae421b1a30948627342828402af73506c6b9046c68c261189cd0a06100abdd4c1b1ae40957042b9813a34e4c0ae08537027469c9415c10a62c4e8d39240d9d024c1339a1222025179ba38635c442367412904ce6848480945ee68e18d71088d9d04c21339a120a02517ba938635c41242cb2974f006b418485966d29e00d682890b2cdd23c01ad049,
   c3lPU [504,581,770,1281,1664,2177,3136] 21 0x4180bcb2d5919ca2083017695ab23394210602ecb35646728201160c5daea4d8c12253d9832cc09a482204583716ba936302894f66c0b3026920481160dd86ea4d8c06253d9b284c09a480a175684320a936084926f00ca95646a10885d5a0d082a4d820a49bc02b25591a8412175683240a936081926f00a8d5646a1028d5928660adcd78134b0941dd3a29a20233564a9182b735e02d2c251674e8a68804cd592a604adcd78074b0945d1ba29a200b,
   c3lPU [163,321,530,608,1244,1312,3073] 17 0x293a09cdd341aea809705236b14834d4112e0a46c369069a8112ce9946609cd7cc033a1298c8541ac908674253109a83592094ac33668e0467e0a295866cdd008cfc124885c233ad19b380a910b84657a336700ca407122ed686c4e0142dce685890d4984285b9cd30921a9304528b9673014332412a5172ce0628664814ad80d2a145cd908515b01a52c0b9b2106,
   c3lPU [29,131,168,208,304,584,3174] 17 0x44a32dd1399a3b0008a46523b71355500f72042914ac66e8416e58c9d0204d950085422b195b89aa98079b01284a56337210b36c468e1026ca404625196e89ccd1b804c523291db89aa6803b902148a56336c21572c64e81026c98066a1158cadc4d52c01cd8094252b19b508a9b62347081364a034432caf06806b4c10ae8595e6100d81421558ab4bc201b0184,
   c3lPU [274,800,1344,1692,2179,2624,3104] 15 0xac1425672e86e642158284ae4dd0dcc82449180d5a339b8109892301a4b6737020b30c068374e46dc382246c8e9941cdb034448d91d2b039b60645b162a9803736a09508a432ec1746d01256c58aa420dcda82342290cb835d1b4045b516a29803736a05490a522ec1746d00a6d45a8a420dcda813242948b835d1b4025,
   c3lPU [76,148,263,1848,2084,2128,2184] 15 0x1734426ad0e86e700ae6884d5a11cdce00cdd109ab43a1b9a029ba21356847373403561126ac8426f13018862e551ce8dda41310c5caa3d19bb481621b894573a376884c437128af466ed106e8224d59084de160130c5caa39d1bb2822618b9547a33765024c37128ae746ec908986e2515e8cdd920bb121a80dd49ba1c0,
   c3lPU [19,97,912,1058,1104,2254,2305] 15 0x4ed6b4720827058209dad68c2504e0b025421bda89349c0508a8437b52169380a096ac940e42726fd205ac969d02604df204b592d3a48409be4059ba2853704136845137450a60e826d08916e918e081e4de904add231c013c9bd205a73651490b236a2514e6ca2813646d4492e8c501e4960dd81c5d18a0394ac1bb034,
   c3lPU [51,133,200,265,324,386,3598] 21 0x10cd8329d239bf920219b0563a4737f22043720cb468e6fe28086e415a8d1cdfc485d21b394c029b7860ba43627980536f0a0ec8715202566ea106066c194e91cdfa9040cd82b1d239bf51081b9065a34737e94103720ad468e6fd240690d9ca6014dba300d21b13cc029b745056438a9012b37488231360ca748e6fcc80626c158e91cdf9880c5c832d1a39bf2a018b9056a34737e5214286ce5300a6dc982850d89e6014db92832a1c5480959ba241,
   c3lPU [49,82,162,193,284,2144,3843] 14 0xec1e2508558de24852d899203c49b6488a5b1324708936c90872ae2c857146f9120e55c592ca28df2221cabb0a15d41be4283957614b2a837c849660f12842ac6f0a416ac4c901e24db1442d5899238449b628493571642b8a37c49126ae2c965146f89124d5d850aea0df11449abb0a59541be224,
   c3lPU [56,161,335,1041,2144,2944,3080] 15 0x12e8a74104367260525d14e8204ace4c092438a9d015c9c8604487153a0b29390c056cb0f42486071d482a09426dc4d8e3242541284db98b1c64826a01b57398438a848d4036ae71287150891ac1c4e60a8e21122358389c9451c4222a8019743b2638642950032e8656c70c84ade8210da484e104a5bd0421b1489c2092,
   c3lPU [387,545,592,1072,1090,2412,3584] 14 0x11c60d6c2a48e6244238c1add0491cc484560a437b81238a812ac1486f1624715015d0614ec28a4e61443a0c29dd0149cc284650a347b82138a414ca1468f1642714818424aea1d50ce584c08495d42ba19cb094706a5b192433940340ed56a32468728065c1a96c4a50ce500b03b55a8949a1ca015,
   c3lPU [131,196,262,289,546,2589,3168] 15 0x4a8d6130f4674660210acd5c1868e828842159a83b0d1d050898a725b463039e921314e4a96c6073d2206628d582dc8e72090cc51a835b91ce40aa9703482b1539432152e0685162a728621e52d42098c4e10a83ca5a8143189c2148729a5631b08392160e534ac276107242a006690c95e18e682900cd21a93c31cd04a,
   c3lPU [81,104,152,162,196,263,3636] 21 0x2a381930dc49d398054730621b983a728020486acf51274a4210daac085624e3c40a1b5d100acc1c78429824637a10b3a3015304c8e7436074602691c0c986e24e9ac052398310dcc1d3540b0243567a893a4a10e6d56042b1271d205cdae8805660e3a212c1231bd0859d140a5826473a1b03a281294e064c371274ce0129cc1886e60e99a005921ab3d449d2308376ab02158938e5026ed74402b3071c90a14918de842ce89054293239d0d81d1209,
   c3lPU [13,88,176,196,262,2337,3722] 15 0xa8ec326415074e0524a1c0ed1a84eaaa021c50134ba89d4510849035a67b239e8c0810c27744ea741105c9a4d528600e22123542d939a049cc4145b89a130426390822530e0768d42754d00d22809a5d44ea18824481ad33d91cf260048613ba2753a04824ed26a943007108929a16c9cd024e610a5ac4d0982131c8211,
   c3lPU [76,145,194,290,321,564,3595] 15 0xb221086e57472e60081e9056e18ce1c8812b5809cc239d590420a7451b8363871404b6c06330e87562101229d4d84ace7430025439ab0d91ce850691084372ba396b0120f482b70c670d44295ac04e611ceaa824853a28dc1b1c34a0a5b603198743aa9092914ea6c25673918252a1cd586c8e72280521bc4d92b1d2380,
   c3lPU [41,50,74,81,100,903,3096] 12 0x706542ab1893ad480e0ca497431275a881d8150aac624eb4a03b02925d0c49d6920765042ab1893ad180eca0497431275a280c1950aac624eb3201832925d0c49d6620360542ab1893aca806c0a4974312759480d9410aac624eb2601b28125d0c49d64a0,
   c3lPU [35,462,517,1033,1584,2568,3076] 12 0xab1986723043b3240649317402ae762442e8594de2410eb480d5c8c3391821d98a032948ba01573b112174c2a6f120875a206ae6059c8c10ecc30194c25d00ab9d8850ba6513789043ad0828702134acf675c4450c6026959eceb848a18844d2b3d9d7051]

set_option maxRecDepth 100000 in
private def c3lP2 : List E19Cert.Row :=
  [c3lPU [25,76,114,1034,1925,2054,2113] 12 0x4762b1a9833bb44002eca965152772841c995224286cedd0403a3158d4c19dd920071654b28a93b9220ec4a912143676e4201d90ac6a60ceec5003b0aa594549dc89076524890a1b3b711156cb12628407688a29ad624c5080ed094532dc498a101da0a8,
   c3lPU [49,73,138,228,276,296,3843] 12 0x986340ba5173bf120ec77054a292776141969ce026c50ef40c32a49c389581da80c286340ba5173be9200c77054a292775140969ce026c50ef20c52a49c389581da40c826340ba5173be520c077054a2927749414a9ce026c50ef10c2d249c389581da20c,
   c3lPU [69,138,208,1820,2083,2120,2180] 12 0x16590724a3b3bc940eca0705752276d20459425ca92ccef2303b29841558c9db44261590724a3b3bc540cea0705752276ca0585425ca92ccef13033a9841558c9db24265190724a3b3bc340cae0705752276c60594425ca92ccef0b032b9841558c9db142,
   c3lPU [14,51,1029,1992,2072,2561,3104] 12 0x9187564ab23c72088030e46b37478a4082605d592ac8f1c422040b91acdd1e288209871564ab23c7088810e246b37478a10ac05960ca91cf0892200bb14ad9c1e0114b0615832a473c214880e2c52b670780252c19460ca91cf0832203b094ad9c1e0054,
   c3lPU [28,37,70,137,266,480,3603] 12 0x872b561a3043c72090f64ca3468078e2121d58ac4e810f1c2443b2d909d201e3828972b561a3043c6a092f64ca3468078d2125d58ac4e810f1a244bb2d909d201e3428792b561a3043c6608f364ca3468078ca11e558ac4e810f19243cb2d909d201e3228,
   c3lPU [76,296,448,548,784,1139,1284,1672] 12 0x14b98a5027300b404297314a046e016804a028ede45940248114051dbc8ab004901b28165703940071056502cae069200e206c06149d0e9801405580c293a1b5002809375b124608900300c6eb6248c130006014a5e90c160580004314bd2182c30800085,
   c3lPU [50,69,138,1064,1232,2144,2841,3074] 12 0x32b7a861590012c08764f50c2b200254101d0862d68e4019501db88412b4d008284053942186b700a485086ace3365401c89184ee491d6a00310302390c5ad1c8031a037b1082569a01030806b28430d6e01450a0d159c66ca803892318dc923ad4006106,
   c3lPU [7,642,800,1216,1282,2146,2460,3584] 12 0x13258076a49004860264b00cf4920090a2d8ca1285e4005208db19420d3c800a40931520876a490044a062a410cf492008921ac8d2285e4005108b591a40d3c800a2098914a70b2350120a312294f6046a0241266105e82c8d404818cc20bd5811a809029,
   c3lPU [324,416,567,712,2088,2180,2816,3088] 12 0x4219836ab75009084843306d56ae0121065880e291ed405a814b101c523ad80b501056942a83710149040ad2855062e029205509a5c6c20c032212a134b8d81c006441b12850469a300e8156250a08d27401d0268d5aca1c5240088551ab59438ca001109,
   c3lPU [26,52,69,208,262,273,643,1896] 8 0x68230a754b9027900825214a6ed604b04298d25ec805408e0228323c4918d810c02326ba80714501f802ce36072904a03a84210a4d82d5c406d0210353a98a4c00c484,
   c3lPU [168,336,389,524,656,1044,1288,1635] 9 0x291d5b8b4c0179025032ba1769802f1046ac0f31649405a049146acc1c9a40ac08a9834bdc12501680a54a13b7026902b012cf128a25560052019daa4850e1400600d21d48843ab1000019,
   c3lPU [38,280,416,522,560,1796,2081,3282] 8 0x298750b1a340088500690d4f6b24071026d205498de400d920d4d8a29338401a1411b63a5279080240d144cf30760a20581326c9e8e101580c824dad420b01bc818045,
   c3lPU [145,269,630,896,1027,1296,1544,2368] 9 0x14a1ad33d8c01bc2098a647b1230043808029570cea5208228096582acc51c0fc4220093b4c52981e828924a7685b1003b04214a270d64e803d280550e98a2dc0012420bd15ab48240140a8,
   c3lPU [140,162,292,328,1111,2104,2240,3584] 9 0x4a3881c32dd017901a91352b846704a620546820f16b2090c06c1624c8699c119482480bd5ab41018281851623ab407044442d64807432ae07882668e18ac15d0018c830a385c492d013181,
   c3lPU [69,134,153,776,1027,1096,2058,3380] 9 0x22bc8c519358222a06708231a94b0504c0d46e029053609c940a11d8eac1640d11141b2d3d814a01d2210158627a34904c42409263704aec05c381a950e005e6c08031533c918a458005052,
   c3lPU [38,531,580,1104,1160,2068,2529,3074] 8 0x86743921b0a02ce0008f524b162c0454102e6051a95cc00a029b148ac5203824308a7b812430950402308034af6c652064430a00e56dd284140855d3cc30a11802900d,
   c3lPU [497,584,1048,1572,2068,2082,2561,3136] 12 0x52361708ba401d210a4c62e1174803a222811eca1854c10a81503a59430a98214829a52073681b04c605344a0e6d036098a0884d9255ea2c0a88609cba845d2302910a13b7a29540604620c42c692af5160542304de5422e9181484509bdd14aa03023086,
   c3lPU [44,85,536,1090,1537,2057,3040,3076] 12 0x4b69317a8202aa20a6d09720f4203542011ae4c5ea080aa4829c325c83d080d48815a7b60329804a225722c10b484607042808c515e62ac1388332850a193c481f103157ab60329804a12572c210b4846070228084d15e62ac1384332d00a193c481f083,
   c3lPU [225,414,515,1033,1072,2065,2120,3076] 8 0x563b0719428059600e8414a327160aea0065cad1aa0d407c90531db848a1402c70064205a9138b056d0012e4974d06a03d5018ad69c42250151a0195abd00c4a02a320,
   c3lPU [38,269,896,1064,1235,2096,2306,3076] 8 0x247b613895063480e950a3604720c280484d952ae42009c24302b9d415a082f26085301a24b7605c49025572d0e80a0a89124ca961c412c16910bd0a94c25b0010160,
   c3lPU [42,97,148,592,672,1072,2565,3522] 7 0x16ac4820e7300ce06120866959cc016184559902bc32481212405367891b2a064230ea5261709420444462dd1aa414c8178860c384d311da031109,
   c3lPU [622,897,1029,1282,1552,2178,2308,3080] 12 0xa58967b2430670a0a833714c46e0361042961a5ec90c19c182a0cc5d311b80d821975246a301b01c9812ea4c94603603928182d6090e468158a8305a9421c8d02b1308b02a53794105a1a11604b46f2820b42c1a482152cde818028b4902c259bd030031,
   c3lPU [49,455,521,592,1050,1120,2060,2082] 12 0xb016748a25906da0160c2e9144b20db20184120ca6adc1ad8030a04194d5b835a8015074a632980692202ae094c65300d22408d9d0602ad412b8011bb20c055a82568016759802ab405a6402caf30055680b4a821ac8d2695c01309443159a4d2b80260a8,
   c3lPU [208,388,580,776,1060,2076,2403,3200] 12 0x38790b641a5070c0470f216c82b40e18069cac4e561181ba09539589cac32037411b58a40136270688156b148026ce40d10251c5a6296cc815941238b4c52d9182b2818256b07394a03e42504ad60e734807c8455ae610428dc108452b5cc208539821089,
   c3lPU [13,262,408,1034,1041,1764,2178,2816] 12 0x91b526a874006d0a049206cb036e0de122dda409160681cc20c8dab1543a0036830249063581b706f0516ed2408b0340e60848e1145ed824138a091c20abdb04827121ab4267319850460a4f1536a046c20c010ead09d8c6614118193c54ad811b0830023,
   c3lPU [52,289,1037,1490,1568,2065,2312,2562] 12 0xa74b60283950671400530d6ea8260722129d1ac0a0e5419c30014b45baa0981c844b57a438960206a511276e4308c0a0e4a108ded6411a841c140daba51c4b0103524893b2718460507248846eb7208d420e09041159ca0ea4414854022bb141d48829068,
   c3lPU [262,401,578,1288,1552,2072,2561,3300] 8 0x25ba3196487034640152826c50b6018a212944e2e5c081791445348128b9a03908aba895310274078064f3448b6c2600ec0a84d9e5610a8012014d21dc03c92b03a023,
   c3lPU [176,336,517,546,1030,1089,2148,3976] 9 0x4b90d59b4200368127912ba3680406d022a97420ce71202200d09e0e542d84110251243c9a858b022029ab89563420107a03942406cb0e920e806868098d61e501d00cc38821a95cd02e00b,
   c3lPU [74,140,529,1334,2144,2192,2564,3081] 9 0x34dc290d2038096809a75b043821068c800ed7465228a0dd3015a0ca4682dc151c04d2839b459203c340b91a372086503a611350af64c6020f87028952de6018c0f0c0b8c01a535ca83d141,
   c3lPU [140,266,784,1092,1203,1544,2240,2596] 8 0x165a9b04782075202e72c1682a50062025a9e5040acd414120bcac1dd09020351607a389216b540762826ce5520a9160f84141ae4869e10c038344a1032bd458831049,
   c3lPU [292,328,531,1029,1048,2058,2068,3808] 7 0xed2b560248602c8304c1915eae241f8c84118aa5b4d003b182723145b960a076302e82064b31740c8232259c6acd0080c844acb3d0da190019086,
   c3lPU [140,276,321,560,580,1061,2072,3970] 8 0x523768b09140148a04e1729062ac0e1121586c268d09c100315c89285342382c0523216b8a075907e09526574cae8020f80aae594dc810600d809cb59825389403c00b,
   c3lPU [7,44,266,560,1048,1505,2065,2820] 12 0x698ba25037108b11029504c7612a112209a62ac940dc422c240a51431d84a844842195b274368008651031524e6ca16108a08654add0da00219240c514b9b2858422427491b086a23082128810ae4d5366100249d26c421a88c2082a2043a9354d9840052,
   c3lPU [21,50,300,386,521,644,832,3288] 12 0x97a63b50812093440472f740ac9010e809e26c8c1691824480c24b1538d82847821063a17245b808d00c52eb08d407611200d1e98ed4204824b1009cbdd02b24043602189b2305a46090a02692c54e360a11d08658e85c916e0232030cbac23501d844403,
   c3lPU [92,133,194,265,352,530,772,3752] 12 0x9675b4a0812093221440297306ae116409c1ae44d692024420c3a34950d8284b811b015826934709500c560f1294a6c10a00cd9d6d28204824a883100a5cc1ab845502206b9135a480908826e8d254360a12d046805609a4d1c252030d83c4a529b042403,
   c3lPU [28,35,100,168,977,1090,2178,3120] 12 0x710a25468b908d410c56a072e29412a811c068951a2e423484359281cb8a504a90482b0539174a094c1062054a90d721198122c814e45d2825284180952a435c84650457b03a962810824148f661524d021048196dc0ea58a042088525b98549340841106,
   c3lPU [28,35,112,966,1568,2113,2568,3090] 12 0x85a6120b7340a32410ad42416e68146282ae50059609c282842481dc0abd104f501ab4901658270a09109261702af4413d204c2129ae454827094150321c5ac884d111270143698b509821260914d722a41382a0a9810e2d64426848938821b4c5a84c089,
   c3lPU [84,131,200,814,1184,2072,2081,3138] 12 0x8a6312b07450ad5010d462560e8a15a601a106816e49c28308292085bb4d18556016481a05b9270a0a20a84216ed3461554062a492dd94042a14801a3c0dd349053241201365498ba0a4423134496eca0215064010de06e9a48298a09081b2a4c5d052111,
   c3lPU [131,317,322,546,656,1104,2144,3840] 12 0x2ab93478150099110557268e30a0132211902ae144e482d40532055c298c905a80667b435981a00a4910cf686b2314014921049699e62c0c2ca05092d33cdc018594068b312465a900b0491166248d4b201609126c900d5da842b8644d9201ab3d08570c4,
   c3lPU [28,49,67,517,616,1034,2470,2576] 12 0xb85629174a309ae0170ca522e946135a01d65028e2d842aaa05391b04a42d85a5106817b9a05420baa02ea9214716c21553029cc9825216c2d2483438dcd02a105d481293581ba7060b82a0f6052b06c3416c424a54e06e9c182e0683d904ac1b0d05b089,
   c3lPU [22,259,300,536,546,1033,2320,2757] 12 0xb186402597a0a6b016308c04b2f414d5016d1cc49aa2427a505389da012b48594907b204a915680be904b686e24d51213d1829c6cd0095a42ca283d920548ab405f442278459ba1600b8160b4c830e76121782289e1526e85802e0382d30a439d8485e04a,
   c3lPU [161,321,521,1296,1664,2065,2446,3168] 12 0x2734ab905180c080a4e6957202b018100de682cca0518271223cd0599420b04e24237b6841a5920a84486f6d08352a415088ad0d6269c5802b90a5a1ac4d3b0805721206548ba13720ba0a80ca91742e641741485ee28a40d182f81a0bdc514821b05f032,
   c3lPU [97,290,476,529,672,1792,2624,3120] 12 0x825a19376b40a30153420c6a84f016e026096864d9ed028c034d0831a923c05b805130a29476b50ac814c12947642ae1790244c28a519ed42b203304a51d892b85e405b84532601790c0415708a64c20f218081a09952cc28642c005c132a59d00c858007,
   c3lPU [11,145,226,517,648,1282,1568,3164] 8 0xab7645281930cd60129002b56ec419680a298c52c9d40324c042495b00d1b86392036759248a0b0c520295712e460ac186086c850215a8dc2a1a00244ad5b8b1843141,
   c3lPU [119,266,536,1154,1568,2192,2624,3081] 9 0x31c810a53ad86b9049381a50b4720d4a08d420f0572861a4c12dc84d1a254024980bb5d109a8248612848b26437a5010b85028ec5572a1021a061195c662cd008280c0825ac3c9b5106708c,
   c3lPU [38,138,261,536,641,1065,2051,3284] 9 0x2345038995a8467005876294b1a30b6c0496a0d0e247215940809ce694612c379a0125cb840d29867260128b75a09460ca48530e694b642c1b85824d29895ee04368a43289045ca3986c142,
   c3lPU [261,322,756,776,1030,1161,2072,3584] 8 0x529173846b0bb3013168024d4ea19a48014e84a1dad02244154392b09a5807182259210ba38640d104264ec15728301b1481669e2c4900c380151c25d02b0b9063023,
   c3lPU [162,324,522,545,1036,1089,2152,3984] 9 0x3b1954c5aa0047806b62950483710ab00ad7240a90e6215600dc12a596e0c43502903d234ad9c086a0343254ba068710dc0322064a952ed61c805860149a8de503180ac0a83151cba063013,
   c3lPU [134,208,282,352,546,1540,2068,3241] 8 0xa750b1486930e460214526ad68e2148921ac21d0ca69438920ac9bdb2450087321191620453ab80d220a54d16ae12861681305ca18d66c2831022cbd1a40815b06f043,
   c3lPU [99,414,517,800,1064,1092,2096,2368] 9 0x4dba8210b41873c8064b7a921053091804d44ea773028192a02cd19e016a4826d014820d413adb06b8810a98521b4730e0d004f48b0c632014d808c5eae51409835240a4500bab5c906d2c0,
   c3lPU [104,137,270,546,1089,2051,2116,3504] 8 0x82516a4b37909c680cf16a349260114c05e02c4d196883b928433dd4891a8070218a9b071536480ec4290a528ce62141d484515e258288c43a02905c8d213c2b061015,
   c3lPU [35,133,474,1284,2057,2100,2688,3074] 9 0x13a824db0c187a6401725b69a804094c2096f5024c12a19d180561909c2ae43a220ba948c5a35005e41187425b90a310f24c086d4a520f701b4910c6d8212a55c3c120da38b41d029051211,
   c3lPU [289,322,645,1036,1568,2296,2308,2562] 8 0x91650b4327a0beb00542092f6d0a1dd44014e86ca61902124155b9acb0a1007b412752109ab4630d082264e80b572301e0c419685e2e4c103200b4a3dd082b41876013,
   c3lPU [162,324,522,577,1036,1057,2152,3984] 9 0x339954c5aa004b806b907413625809f00b36e0286ca5013e00d51c618aa4c035829228bb4151c806b0343245ab068710f20322064a952ed61f00588414da9225c3b00a892831d24c3876013,
   c3lPU [112,168,293,532,776,1156,2755,3088] 8 0x7051246b9380f8a054c6e29360501cd088a420529ed4c3da052b924349d0d84c409125486a0b730d2224b62d27481041d406a9d260418ad42c80cbc482891d3587a00e,
   c3lPU [100,161,290,404,603,1029,2054,3584] 8 0x791a6405b380df210e922c76b5001ea22041e148ead182c418109a5cd304387d828241963b5a080f4a105342c80b7061bd222421d48ead902c21828a1dcd303c07d428,
   c3lPU [22,133,524,784,1272,1283,2432,2624] 7 0x49662cae13015f011d426920ec483f412195cb0c2ba007b8222ba861457030e304336062914ca4188888a819e6e104c3a910d2838dc349a07d124,
   c3lPU [153,386,644,1127,2058,2068,2336,2624] 7 0x1286d750e42a1ff20299410c8661c3f38011bc8832c52066610b28a74569300eec1170548eca7201dd4409ce4055aa10332843dd4aa08194040301,
   c3lPU [26,49,515,788,1104,1282,2114,3213] 8 0xba2815307960e858093162a74ce41b0a82d428a18c524328e0344d899523a8781a08431520ba970fa1c04f1486d2a021fc288152d8a8660c208322558bc92b41860026,
   c3lPU [321,430,784,1072,1665,2057,2144,2192] 12 0x35064b9871210b8086a0c97302e4217009c288ee552044250238511dcac20884a02243a0b98715106888487417302ea20d108a006ad194e4411221400d5a31ac882242231796a058b1020a8462f2d410b620414a2441928c9d44000ac4883251b92880013,
   c3lPU [73,246,801,1048,2177,2368,2576,3104] 12 0x5346b189a70115018a68d6312f4022a02aca01e5a851444b0259403cb520a88960296305b78214110a092c60b6f024822140ae2484118dd440202dc49082339a8804031ba4956280310e41837492ac410621c828a0e52ad5c5843086141ca55a8bb08610a,
   c3lPU [407,864,1160,1552,2096,2240,2312,3076] 12 0x901834b5a671154052030696b4ec22a8065681c98c6d0472214ad039318a588e44162973081b5a11a844c52e610374a2350866dd88c51420409054dbb118a2c008120928b4a67095111809451694ce122a23012456c92240da8458150ad924481d308b029,
   c3lPU [14,280,965,1057,1282,2057,2100,2562] 12 0x69270458a1b123900d240e8b143624710126dc4ca2980482480b11d2a3d8488b48849b17328a601208a02c546a8f61222d12209c051aae54440541a5ac0bc9350840a2a4b5978203111e12504e208d572a2201a0d2e145e49a842031525cabc101888f052,
   c3lPU [39,88,140,145,1120,2114,2208,3860] 12 0x5ba4607192311a580f220a7654d0218a099e86cd4092449920bc843190d228912285634a8b7192104414f2308b6d4642488256ad181c648c468e038c829d95340861826a71b350249126282e130c64348a2444a14d92a2dc6484108538cc22db519092109]

set_option maxRecDepth 100000 in
private def c3lP3 : List E19Cert.Row :=
  [c3lPU [14,25,545,1477,1538,2100,2306,3080] 12 0x739ba682541129500e7356d04a82252902d25c4d6298049148212c8c31d8388c288b4917358a601244a084a330c760e230921a841160e6dc448545a3c092cb500850a2ba54976203111e124d4280b0736e2241a2d1c60965a80428315d2ca3b101888f052,
   c3lPU [23,162,200,268,289,336,2192,3684] 12 0x14890673a5211cb0080e4d362a7421d409a86d624090c49a40cd11b8822b40944188190b326a541068152309604d46a241025062419ce948471c0023934d8a9d087302a61b58902431265035246e208ad02508606242cc9a950419050cc2581351a890209,
   c3lPU [70,162,800,1057,1540,2084,2496,2587] 12 0xb2957130468134a21652ae2068d0269422c0e11da49444ca48581c23cb1288994886734ba091251308a0ce69752024a26112216c49c291a44b88a42d893d023489710c8527163940a12c1290a4e2d26814258231518a2c4e69c4a8382a314598cd3895068,
   c3lPU [74,196,441,770,1601,2051,2060,3328] 12 0xa6814357b2913f4414d028a6f65227e841059e60ec0944f43020b3c9c581289e8504367280b19a13a848f3634a070842710890d9c822c6684ea0a3cd8d029c2109c4124506371b28a1364488a0c62f651426c851d58e600ac684d0133ab1c84158d09a016,
   c3lPU [545,904,1086,1281,2057,2144,2576,3200] 12 0x7ab98413265147208f5730826c4a28e409a4502e15cc84f122348a05c29b909e242629ab847153144288c535708ea26288508495ae0d029c50862092b5c1a5038a10c223a185609b414010a47430ac172828020dac4a140e69c4b822b5894281d4b897043,
   c3lPU [134,363,400,524,1665,2053,2072,3074] 12 0xa21945b83671454814432a9706ce28a8821cc52568098534604398ca2d0130a68a03289746b5a114a8a0b36304f480c291110ca251dad68452a182cd8943d2030a44244375612b80a1364a086ea2c5701426c8c10da066c1d684c82a21b448d83ad099034,
   c3lPU [41,352,1072,1089,1800,2142,2208,2561] 12 0x17852b4639014c9082f0a568d26029920992ae00e45484f9423255c01ca8909f282ba9870231651464497530e046c2a28c889d5a82e09064540c23ab505c10a48a8182713a54908b614e20ae274a92170c29c40dc86010eea584b042b90c021dcd3096083,
   c3lPU [67,84,104,133,521,562,832,3342] 12 0x5239478061a153500702b64d4812256300961d064298c5245003ac24d599309c890b38a671520414f04363309464a0e282046c8e51e0186854b403c0ad9352048954c0b5874190a631489402eb0935664c2712424e299c5481053a10b0cc25192838a0411,
   c3lPU [13,131,392,577,822,1092,2114,3712] 12 0x21735846ba014b050a48d30346162a208485cd521ae8052c0c292348c51858a88112a849701b6513a850480ce757032285084aa1241c6d944ea0c12033d1dc0c8a141181b2435960a1521c103648a72c142a4340e02e9659c844c0341c05d4ab390898058,
   c3lPU [145,172,276,577,776,1104,2688,3363] 7 0x128d706e434a25c8c066e0d099c14579092a1d8c8153b0ae206953b6a1870415a184c4b6287410e2b01294a2c4d029d8558233c28d9d10230aa01a,
   c3lPU [196,352,386,545,656,1091,2096,3852] 7 0x16a08ed12624259280601a48e916c5a0544b1a500c3958ae0891524b6703981660b0ad3027694402c80a9d256e0c06885880d1b415a0bc850b0019,
   c3lPU [35,100,200,1090,1429,1568,2208,2584] 6 0x22d0188568dc5a4a058a492b541b8b890258ab924603115e6810552c6b62e02dcc08e8a5a11d4405b09421abd4dc0b00b510a,
   c3lPU [41,112,131,321,1614,2053,2066,3456] 7 0x16c680e5230a2ee8800d89165c6ac4aa08d1233cc180d8ba32039106b8745a15462014e8330a5662e4a816805ae1d24c5914822d598b014c0b6211,
   c3lPU [101,529,546,896,1184,1370,2068,2178] 7 0x631752c0e4a26a9028c1d4a46e105bd0400cb55994238ad82874513a8906b16101256734820aec2e88306615ed0818c5e846245d0131ca88bc089,
   c3lPU [71,224,296,336,545,1156,1792,2714] 7 0x8ae56c152302cf100ace4151e9845c610130c523a81d8abc01843697a205117d208eb4c30772042f2406066d0e9581c5cc12105ac3b0a51899422,
   c3lPU [69,134,268,304,672,832,2083,3288] 7 0x122c4f60b486262810699d214248c5ab020a9ca5034590b160292157a8630b158c03506c8164f222f9408695180a24ec5ea80893c0534aa18bb424,
   c3lPU [56,141,266,292,656,1792,2659,3076] 8 0x769a048b51218698068a4d31742e2c5142c9521a8de40612243dd118244a888241149b68215a731823801263714ec483005428ed4425da0854088dd1cc02093b0bf054,
   c3lPU [134,292,449,608,656,1096,1538,2107] 8 0x79ab541386218fa014642e92b6c031b200482e9660dd05660225ab51400c98c1b00063871ba94518b40966e05490a3231211181094de26e841a02dca930983c20a1205,
   c3lPU [140,336,522,704,1033,1168,2115,3876] 7 0xc2137094a64206062614d882adc46005120d33d8491c0c50a11670458ab321940d08eb500d22462d40e0e016865d2c8648192c31d3c8a058c8031,
   c3lPU [49,402,592,672,1312,1551,2068,3136] 8 0x19a50638b471992104b1432e096632e22020d096a5ac45dc1420c4b52b9810808221a0735248961882914122684ead02fc320588c292de54650343043d212d898a9062,
   c3lPU [196,275,352,546,656,1030,2068,3657] 8 0x4b968517a218e3110c2a616f4483344306094de926d86485445105a9a3488a50a186452a79b301841140b0252e6d5632c0e298611c08e545f0162539dc8c301084025,
   c3lPU [44,88,388,530,776,1154,2403,3092] 8 0x35b9874126013b500a9730e54602216222e5a0c15e90461b0092984bdd0b40cd409035167a9b8419050246d6b0f4292318815405ae0caa5c660489d349082da40bd089,
   c3lPU [25,74,290,392,552,1072,2369,2710] 7 0xb40c9304f6622b0222d14c069d88652820b125d49b840d14441572b63809a16c8180c291374e64341015aa094dd2c406783239051aa448b0ce025,
   c3lPU [26,49,201,259,578,1940,2060,2592] 8 0x527a9b684301a9880a240f16946c2e700908ee056825c65e008b85b42995208888240b2791a8351a68c032a914ce4063490a1a516282dcc868a1115434980da28a40a2,
   c3lPU [11,373,392,524,658,2054,2624,3328] 8 0x1807652934b1ad140cae1752830433e0a29c866c194e053c0c5bcc092031a8d2620674a381205b1aa94162c14ea72482c90a2c6a5d5900a05fa1111dc38d0234886418,
   c3lPU [134,266,373,536,1042,1192,2177,2564] 8 0x8b794a602351a9880a0f569262d0332121a010e855ec85d421450124bab1888982279ba31054281aac80b1692e6420c35cb02250994c6e9c681214b2d015b9a089c222,
   c3lPU [38,168,289,402,1117,2058,2561,3328] 8 0x51786923b401ad1812ec6516340833a181a0ead00a454504184d22b039d908d7340467a8321b501a65813620f46a84c2a89812c1e16698846212140dd03aca1b087230,
   c3lPU [104,448,642,772,1153,1544,2117,3378] 7 0x432f0d40a6822e2221651ec480d86d1280cdc182a3510d9211b2950473a8117013134076e824d0344250d61ec4269086480e24a95bb401d0d8019,
   c3lPU [76,371,552,704,1033,1792,2177,2580] 8 0x95724861a0b1b9804a54208f6d2636e0284e62de9900848a483d83118a4d28b3482b38a690571218480ca26048d71342982609ed246940e06d0455b9030a51ac8d2086,
   c3lPU [352,386,672,1300,1544,2096,2253,3074] 8 0x25839b6a7141b68424c91216ae34374c069ed86540a0c63908ab15ba1cd40890206a1b6920734515640736508142e6a288098d0856581e286c811d33824ac11d8d3013,
   c3lPU [26,98,164,268,1312,1552,2513,2566] 8 0x94b672083511378114f6a86250d223e0a24119e14aacc6c20485c52b18a148dd4051ab079423581b8806b66f14c0252334886c095058e61c6a104bcaa1d3410d8bc029,
   c3lPU [268,306,448,1092,1544,2058,2725,3088] 7 0x1712a48074c237d4066c80dd618506f20194d285c1a3088c06834b792a15061900a2c254eb670802dc1264e9a04092dc6c021cb13828d5c20d0019,
   c3lPU [76,152,274,522,560,1251,2069,2368] 8 0x56193a40b871bbc002c8a1274f643830225848c2d612856b802d5ca409bb00c66048231759b0a41bea1174126c9042e35d41290ac640d9d44a180981433cd25a89e109,
   c3lPU [100,268,448,663,1314,1544,2624,3088] 8 0x3b581a024671b92034d632a1084630e084ad5d0e6028449405535c903a41a8b08093b81a7940251c08828ec6142512a27c128985254229ec6f024d239cac100d8d5029,
   c3lPU [41,965,1027,1104,1184,2144,2570,3076] 7 0x168b1464c20e37e441d0a820d866c70a844d2084195ab08e23094105237a6b15e260b74490e720233848a5c28610d5ac6c88c32d12481db88c5112,
   c3lPU [28,292,392,547,584,2057,2816,3270] 7 0x16e862c4b140369841e4a92cda0545a28812a55831bcc0cf501018b42396751bc8602d144a6e0923850a15eac840e51860208d025a98b3c908d112,
   c3lPU [265,760,770,1036,1296,2336,2564,3201] 8 0x8ba295104671c1084476f52802ac36d10ad00d849d624518c2303a5095c1c8e114435b2a76810412610d4c92b0e60242b811a028ad58e4506b022acd984390a50c1043,
   c3lPU [133,224,266,289,336,1590,2060,2115] 12 0x4a82b7536011cfa0109402a4d26e39b202920add4d80473d8024500a9349b8e6a808137a4b26591cab0007450b2ed623912228a505ee0d5871a24042b1c95a538e24091837a4b26591ca70061450b2ed62390a20aa505ee0d5871924402b1c95a538e2209,
   c3lPU [14,67,120,273,448,548,776,3730] 12 0xa7849b012631cf2414616e30c52a3b24126290086d5d875c2224c0dd1b02b8ea8217284b60a9151d30125610a92d46e3a20155e126c0498c73a902185b8c314a8ec50438a4021b5761d68885303746c0ae3a9084ca12d82a45474a048d842a4b51b8e8405,
   c3lPU [13,164,208,867,1072,2066,2120,3201] 12 0x249b7856a311d74085296f0ad4623ae41144cad921e40783040923ca835418e66045312b6487901e0a10284f2a0d506399411e8588d4261077944324380994ad0ee218a532680741b1da428e34c46a13083bc621a11c04ca5687708c51a93403a0d8ed114,
   c3lPU [22,49,73,610,1452,2058,2564,3088] 12 0x5a139b468271db2806280d304f4a3ce40568c66d1a09c76c60188234c13d28f38818ab105364921ca620112476aed483c8c06286c14d92487294804149dabb520f228141ba78093651d82a1496ce2a06503c440d06ade024d94760685235b8a81940f1083,
   c3lPU [7,50,104,386,521,704,804,3228] 12 0x60b19374a521eb40465568a2c10e3c25011ad428a4de0754809c0b2cd13d80f48422a371896b451e50824c06834eb1238e08602c64dd29487ab014955a28b0438f054016b50a293781d4a02902cb344f603d110828dc625ad1479220db01a0d3ac48e3421,
   c3lPU [7,41,116,194,328,400,2113,3724] 12 0x81536b724901dea414d264e802b03c540982c8e11645c7b280a3c955b08428e942228697134a5b1c4824ed28166344a3d5044614dadc924077990354993a00ac0f130206b238459171ec602e92556c210a3a488a09a5c4d296c7110933ca0598d128f5211,
   c3lPU [7,146,489,1048,1668,2060,2320,2561] 12 0xb64a58207911dd8816c950a40f223bb0818524c14aa1c79c2130a481a95438f38225419827360b1d0884a83250e6c163a1088651e8eda0087a1282405c9bb0d28e424219473ab68021e8460901672ec34a39088a11a681d4c487b02a4234853a9890f6034,
   c3lPU [22,37,259,312,1552,2082,3012,3080] 12 0x179ab4563081f8940ad7243014863ed208e680961185c7d2408bcdd22b1840fc46056b29180a431f688473440b08c2e3e91064ede29459007c848d58342091ba8f808a47613520a891ee1132770f4a2c803e4146ac219048dd47c02523b18a905448f7049,
   c3lPU [416,536,1096,1156,1792,2308,2755,3120] 12 0xab9061743582022255720c2e870a404444ec21c952a44800851d84392a50c9001094203a56187b1f805484074ac316e3f00a509d4eac20587f813213a9d584308ff0252345a71b9801fc02c468b4e372103f8054624edd016987e8070c49dba02b50fd00d,
   c3lPU [126,321,416,657,776,1033,2320,2592] 12 0xb5096a3142720b8096a12d46248e41700a098dea456c0824424131bd48da810488250198b426a720700aa03316854ce40e00d2a4540ada1c80b022548a815c33901602a954b320716204a0952a966402ec40940a91c58c26e087c2425238b184c590f8482,
   c3lPU [289,392,529,832,1096,1702,2256,3328] 12 0x3175a9842b021101862eb530964042202a9d2c640d8947dc02d3a58c819328fb80330529768b1a20422860a52ed037440844a2c18e569c5080022c5831cad0ba1000437249a05683b20e038e49340ac71641c06904a4e99ec2083006a0949d3385c10600b,
   c3lPU [67,84,164,200,268,401,1594,2081] 12 0x73259b6a8101efa0140e526ca9023fb2006c8de15258085620018d314ba42907c0437259b6a8101ef60014e526ca9023faa02c48de15258085520180d314ba42907a04347a950862b212a81152064962ce40d0150dea54218ac849a0544819258b3903205,
   c3lPU [11,56,69,292,464,2208,2312,3606] 12 0xb61749258a01faa036300a8d526442d2224961069ec0c7d240b12cb81c0a59054606b32095781a214891406ac52e370419085ac5d24962807e9808dc02a3549910b288295841a7b031f45024cb2e070296414982d8c8255e06885124051ab14b8dc106221,
   c3lPU [19,41,290,769,1496,1568,2068,2570] 12 0x378249501a6213140a74f683304c412204de10a54069884c3029d5ba0cc131048417563802b9a41f2508ead060573483e4912c1cc6a58a10858520d29b4148238ff0862639b4150a721010b60e2752c50842c1906958e0a411c7f823131dca0a853908045,
   c3lPU [13,38,74,530,1057,1988,2128,2600] 12 0xb158324097a22320502e48cb5206442406c614c9025e888c414093a32d48191088169231574a8b21e260ac16854f0724384622c0a99d2454868889abc0d24db110c10369321574a8b21e160ad60854f0724382622c8299d2454868489ac38d24db110c083,
   c3lPU [21,104,560,1048,1446,2114,2572,3073] 12 0x4ab5678291322d22094b6cf0522645a2411a08e4285d4881a05a01acc35391153014628390a1752205816860b30d4e4454a0685d0994260c8a0a83a01d410dcb1131416135b427a80224213428e4ca1306450341d0c2a086e5889860b0a9da13d40112089,
   c3lPU [119,138,385,524,832,1096,2180,3586] 12 0x41a689327b0227240834d0724f6044e441ca58060d6e88d414394b0409add11a81864579821ab021aa40c8af25035604354409428e1d25848ca5012851bc24b091949043285701b9a2305408650a0e3734460a414de12804a6c8b89429bc205094d917118,
   c3lPU [133,154,268,521,1379,2054,2320,3200] 12 0x809217b54632334810124e36a8c6466880515cc229a6c8ec240a2b81c534d91d8282b15630489a21e580562a6c0913443ca8016d1cc5a2a48a92819348825bc511c24405b437168a922a46064d20296f144708911ed5a240e848d82a23dac3481d091b034,
   c3lPU [73,322,644,769,1203,1292,1600,2432] 12 0x6ab1350479223f440d56260a8f2447e84244d628191ec8c430489ac05323d918850a2740859136225050c6f14b6240843a09289d016244d88940c31bc55a890210e814719a305482b23c450e3346a090564788625aac8421cd48e8324b55900c39a91d054,
   c3lPU [44,328,388,599,1248,1544,2072,2592] 12 0xab4059761382198055680b2ec306433005521a4e84ac08bc812a4349d0905917901163b9075a842291042c7720eb49045220669522c5d8c08e2814d2a458bb0191c50171346b5a29023e244e268d6b441247c4850dc4a1966c09004521b89432c85920089,
   c3lPU [56,81,400,673,846,1312,2057,2576] 12 0x9b071235a84235809360e246b14846b009e85580ed2248dc423d0ab01dc2491b88267a8091b25423d048cf501236a4847a08a864941cee1888a4250c92839c5b111482a234b859601240829446970b20c2481049a5eaca105408b202b4bd5942288116403,
   c3lPU [97,322,388,704,1210,1541,2320,2592] 7 0x127024960d4a41b1000ea5611ed849342415a4c3b09a812580c3b09786215424901264a936c02f048cc21605ee810a4c91084cd5a13c180a92104c,
   c3lPU [13,161,378,1284,1538,2244,2305,2592] 8 0x56ba07243812578200f509256a264a9241a55ec20528c8d220db22cb898411214119183564ab272525217032744ce8041490590229d48c649410a3dac90d4301927211,
   c3lPU [224,322,571,772,1060,1424,2120,3584] 8 0x86ba395421025f202d46ae3712404ba2055a10ee806487d40a5ca80d23c1312d805b07a6952483258882d30a14826564a82154caea58521c8c82a45190ba85a4922045,
   c3lPU [21,385,515,548,648,1097,1296,2290] 8 0x7649520a13b259c0124114f6c8a24cb0121650dac680891d80528d8439b1492b90889a123b705626320843290e6d56a4c2031206e69589cc8c1a0384c151a2d88fd144,
   c3lPU [58,67,200,672,1033,1092,2453,3584] 7 0xcb42764f2084d1481a50aa1c6c1499a811534ad81b8c1263400951a72648b26261062550096cb24b4c09e0085a4e9508b9285bc29b12548927160,
   c3lPU [56,388,584,1379,1552,2116,2185,2320] 8 0x713240a69b82614050f46208b2564b8a0991c2468e1489290303423cd291d9132059124a7b806326a1250a8034d67244d0058690a19c26d48500a8b3c02a1c9512800e]

set_option maxRecDepth 100000 in
private def c3lP4 : List E19Cert.Row :=
  [c3lPU [134,276,298,578,672,1104,2144,3597] 8 0x26b7139580a252303250168274ae4d4504dd52809a604858641ac5304b90d9330c10931567ba4221a130d02f480736a4902451a89ecd660497818bdb0249540a932013,
   c3lPU [22,74,280,352,1105,1708,2081,2240] 9 0x35983a142c890ed00a86074392511c58052f144ac21684eac010a84e59421c9cd0853828c4d9a3132a02967342a518b1fea054562b0e12684e0c0ad0dc6601a889b9808514309dcba136203,
   c3lPU [89,322,530,1191,1288,2096,2184,3136] 9 0x10832bc24d1935a047325149ba601cf4033704e34c0684fa412058e8add14084c80c32584d091a93d3049508a7b62412206036a52d4870204d8911680a05a5d2c9e1060dc3295498393b114,
   c3lPU [141,262,400,634,1060,1154,2065,2116] 9 0x3a14084adb512fe009246ab351701c7810f26d62b0548506c02068c825195c9cd4059c2130cad010f90828106a53794280e006210e4972ac4f18042128dcad5847ca843aa5c48190d13f301,
   c3lPU [39,274,296,388,522,1241,2208,3076] 9 0x24bb10541da929a40260547891b31cd402b67294430ec50e50161aac9c4c2482480b5c092984d393b842712645803ba28468168f300a64c2444c0594c1c5260ac9b9304b20c5a815193f244,
   c3lPU [74,140,373,776,1408,1554,2082,2624] 8 0xa0368b5421927b80282ceb3641063922406e4208dd51892440c508192bcb5908818805926b7a412890136a02cf44870509025094c4261da89d140a32850c1c95941083,
   c3lPU [22,259,741,1096,1424,2082,2128,2308] 8 0x728614ab905287c011496a21246c51282022945e52c8c8644450b2183dca913e6024673580b92a28061082f504ac0724e08620c1cac655909990500d2b44921d8e508a,
   c3lPU [82,200,304,679,1049,1120,2058,3584] 9 0x413d9cb28d212a9045179462a3b01e12030b27642c8f452211151d8c4262e88dc20c3db0498a51147814287541ba90327ea086c0e30548b65185106d59cd0a2407c0a0d44820a931d94510c,
   c3lPU [74,141,289,1064,1538,2054,2800,3073] 8 0x493b6a280511f6b0074a2ed7284052d442d26948e1804a420a2a03d11c8dc0f41823978ba12406282230f53602a6d08528452e595280c8609108912c5581a30b949013,
   c3lPU [50,352,549,592,1030,1064,1664,2251] 9 0x338c05a1d4a92cd00148b072369a2938216d04a742f284e6c02050a5e8d96ca6c88423cb18150a94c90458b793041a228f028a64e81316343d54049d06e98e1648ea088ac39a053148fc111,
   c3lPU [164,322,522,545,1033,1092,2152,3984] 9 0x2c895d233c00ea806b970143625822b00b742e046a9303de00cc5a0a815e50a2828a28bb49451813c03216b9a4238702980383404a70ce924b805885418e9225ca500a9398a05acd414e013,
   c3lPU [138,274,485,592,1096,1570,2068,2816] 8 0x45712689b0329d80274d2f6281043ca0a02e4a920595c96c04a04b298dc3d140803a2865b1943728c822cf24b7500265348252e8da1d46408e01c2033c0995cd14b019,
   c3lPU [161,259,560,581,1044,1538,2066,3432] 8 0x3a1b70629542a2510c10734a8256450340dad624a841c760613854a129b0d950098753962810a429c1188f4a42700d64d0228e9585e010aca780ccb8da1c132d13e00e,
   c3lPU [14,21,176,193,336,530,2089,3972] 7 0x86f036c4b43ce109a848d1e1640a223051c38b2d9481504484678215b9a324c884f56cb26904052d089c84118ea560a9a0c1b2548d82c3952403,
   c3lPU [44,784,1030,1120,1168,1288,2074,2501] 8 0x579b6a18340241c000ec2a9251463b6880d65c52a0188a9b009bac55b20c81272214263a0815792a841232ae814506c51880e19c24ae8d14a78189d89203d4c2943023,
   c3lPU [168,280,290,608,641,1073,2058,3524] 8 0x63129b7a08423ec1030616492cae3c580ae254dc68918a690a14529b8db4815220c29b1568a30726240d4c102af72684e005ac95a45d0c20aa006bd98154b0aa151007,
   c3lPU [119,140,448,552,642,1600,2058,3201] 8 0x308625471b92ad42051626d214e8556441a2c85c0e9649d288214382d89cd1494181b97a6483522a462041471228f6c400c06268add9410c9188c25899303d2c8f6109,
   c3lPU [14,21,146,164,1091,2116,2561,3384] 8 0xa98264053b71dcd0050348e16ad24098125a2d450c828909c054b89a0415a942340b41562973a82a660966e50922cb455cc0aa54211ced84a40e04c0b9ada053156181,
   c3lPU [26,291,644,1072,1537,2054,2592,3528] 8 0x74903a68b5120e620ea87003536c5409401ad068dc960ab9215d4893043aa0e81143846a1b90522aa0c8f04ad742860494152114ac1e5a849e8288bdd024ac3194a045,
   c3lPU [22,162,545,648,1048,1216,2193,2412] 9 0x12b9a4b458912e00597a32b14861d380568054a2712e3fa80821868d5e6c8aab800cbad9b2051130502809326a1b74298a029202d66eb04560c42da288d00564a8981294b45a0d39936103,
   c3lPU [25,296,524,641,848,1127,2308,2562] 9 0x449b0250d9392bc80731b2680a4928f820ad51286162455b0205ae521d4a8c77c602ca33840d9511e8485138a02976b2b0b00c25569072e04dd2428602cdd1a54aa2444539928cdb01010c8,
   c3lPU [37,140,226,641,1168,2096,2116,3339] 9 0x33c152c8259945340546321809a72b0640ac2716853404a0c41c91628c5ae4ab982234815d1a8b8eb2121350a26b89422c40c56d52a870e04ec5415a6d288205ca788a32d3c81c0a1103016,
   c3lPU [261,274,561,718,1064,1344,2057,3076] 7 0xc3052eb68657ec011ee2699480caf4c020b53a9c48595d8a0b378501269a2b912050276ac80f256d242689d058e2d4ad240ad589a404931591a0,
   c3lPU [37,84,524,672,1120,1168,2251,2832] 7 0x15072a80ec36597010e5ead50a058b23015a1339d4c029635022941b5a08672c480d4ae026904d6584489d2025586c8cac883043093d24d9960032,
   c3lPU [152,231,816,1036,1664,2057,2564,3074] 6 0x4d941e90a24af4a0152081cadb3962850057a6b923142d2a80b084c6f42165a11408e8059d26d4b39242190844d3ab166148,
   c3lPU [97,270,704,800,1096,1281,2053,3250] 7 0xd14a6f2843658c8609e96da404d0ae10a542a118cbd8169211b0168a374252da407509224ae76c5b0541cda4500ad60b582a2b8d18345ca16a019,
   c3lPU [52,76,152,337,552,1058,1600,2695] 7 0xd27568a50e25774022dc5164e980b260848a3453a959968c08371450b82692e1240e16c2708b525aa421ed8e2490284b7c3022b1854d93c16e409,
   c3lPU [38,73,149,168,352,386,578,3852] 12 0x87a61354b092e518002e90c6b5245c6140da86152c81cb6c180ba855b142496e82182b30a756192bf02436a094724d059600c9e984d52c24b926058ba431ad4917145096a1854b2072da8606ea156c50925b90850acc29d5864afa093da8251c934165403,
   c3lPU [25,224,321,392,658,1537,2081,3150] 7 0x170c864f4a25acc10daa40551e08ad9120121bdc8ac5166124b36479250a82e2245430ae7649205c04512a5856e08dcb9842b3d20928449961034,
   c3lPU [52,290,448,1296,1569,2139,2208,2308] 7 0x10cf2742816a5812209a5ea00d144b7a065d3a83424919733081692453b07a2b4510e6312940cb65b0831e9214c2c858b38464a883b24195972085,
   c3lPU [14,377,770,1027,1092,1160,2114,3616] 8 0x45732a68b92f51208ca617504e25e60501ec4c919624bc148132439858d4977214617ba0835922ec1490b34e624c805d428915c26cc6288ba04a3522c180cb9173092,
   c3lPU [50,84,134,1049,1344,2051,2192,2860] 8 0x35b98201a46300d00f68a3204d145e180a4c2852c9618bf9604d09b03da9217e28164b0275a8912b44856642b20e9505f4905255aac04de0be064328823d1c9417b04a,
   c3lPU [30,137,296,772,1649,2053,2208,3080] 8 0xb490325a8612c1280c620f31456861644269e1588050cbd42103c9c215d2b1841c03a920718b4530632126a248e116c5f4509e505aae0c94c106204db5412a0b9810c2,
   c3lPU [430,1042,1281,1664,2177,2320,2626,3104] 12 0x4b2750a91362ea890964ea14326c5d51114a52d84de00c290c294a5b0b9c0185214071ba2598363104120e3744b126c620814a26d9d054c0bd82c144db3a289817b0549b065241a7830e093360ca4942f061c11408e1c6e6958c300c811c38dd4ab186015,
   c3lPU [38,56,530,608,909,1091,1296,2058] 8 0x375b649a2013019002f5286d00a4606300e825c58952cb6450404ad31398d98b890561ab98023730f042150a736e42c62a0459c11686e48cbba50438acb581519890d0,
   c3lPU [25,266,304,385,515,1168,2130,2732] 8 0x5901a24b876311a00b24d096f402637005ce6d9602890b7a823512c83c0a197e444460a278593130480d00f722694ac631014e9e18501648bc8a222b041538cd989045,
   c3lPU [67,152,778,1042,1508,2053,2128,2178] 7 0x7160f2d4a2862e8806492c1d68e0c641412dc8bd31a0174230492750863b12fe4422eb074052966184446982551ece0b38188293238d45c984029,
   c3lPU [140,262,1154,1344,1545,2170,2305,3076] 12 0x619b27805342ec640c33650e0a685d8c4011ead6458e0be150023d5ca8b1c17c29010942856b7331444821284b0d6e662885194409e2cea4b90d03288143d9d497219084693a0127b30614308d261424f660c246e095268c580c6812dc12a5498b018d015,
   c3lPU [45,70,81,162,1940,2096,2240,2306] 12 0x12b8a6594033258102095306ea4c64700486e2996500cc950400a54c1ba93191a011a9304875b230c8c0e1074c4b36864112120adcc59424c7a05385a98d213418e403a19304875b230c4c00f074c4b36864092210adcc59424c790503da98d213418e203,
   c3lPU [156,265,336,800,1072,1731,2144,3076] 7 0x240b746d30863e60162dc84daa40af48139892d5cb2017f812b57362a108932d0142694f0d6a0465441aa00865d16d8ca015141da4d030a993026,
   c3lPU [11,200,534,641,1408,1600,2072,2405] 7 0xf4a4d2286166590c2cd51d8aa244b321445a93d1c8a3199422b681305a942320818087024b56d25d08a15a86011c8eccc0582531bc1058a9970a2,
   c3lPU [168,322,546,592,896,1333,2059,3584] 7 0x30eb7472c4662212e44c2a159c8ca422403129a54b899b20c60328a1945b2d21882f140b664c864830649d90168c6cc584319248855bb419a04c,
   c3lPU [95,296,560,1472,1544,2081,2320,3076] 7 0x1062852b4e1663a9025690cac41d8b15012cb5d438811995882b0768a14392338845436a468ce10610c0926cc49da814cc9415cb2c12039d19a0a2,
   c3lPU [208,280,324,686,1096,2067,2624,3200] 7 0x12a946e250c6724829a496e040d0b42904891d84522b9915027084613ba29318860108a734ed6465d085c4ca56922c0c989094a9843b20d99b061,
   c3lPU [126,131,289,1216,1296,2065,2208,3586] 12 0xb469a75301230721168d34ea062460e412e421054d8a8d0204dc8420ab1951a040594a26153b0733e6112944c2b660e67cc12c94c5e82258cf14459298bd404b19e2843794a15b62833a4126f2942ad6506748160d19d66c4a8b28c441a33ac8d95165184,
   c3lPU [268,321,386,580,1035,2054,2296,2561] 12 0x826947b315a348c4104d296e62b46918410ec581e1688d1a9021d8b3842d11a3510483b296071a34484890764d20e34689051259d6c08e04c719024b3a8591c098e310076598ba4313424440ecb371486268484ac04e59e14a8c2812d809cbb4295185015,
   c3lPU [21,131,553,592,1382,2240,2305,2562] 8 0x2790185634b33982036ad0e1449269f0219cc04a2516cd04183c3055a14a99826806415b0872a92c8921720b42c70e469922050c996e42a0d2a0c58c24d302919a10b0,
   c3lPU [81,140,163,400,517,832,1120,3610] 8 0x2468759ab303532400e6964d303458e412a0d185e6c94c0c808c349d2103d9a78c0349b2507186335088637448cf3006a2091d054a0258e8d208358c9c3ad21019d046,
   c3lPU [70,140,280,896,1265,2068,2307,2592] 8 0x69ab87453134d810b16e14c5262665822c905a028de4b0b0234d192a58c39aa60297065a38b422f4a085608352eca66a502aca04d95e900cf904b1d14dac3a01a2205,
   c3lPU [69,518,656,1120,1419,2081,2324,3584] 8 0x4572a1b98362fb090d700a68f43268cd01ce4158a2c68cf1904dd12bc1a0815924874a298b350132a45072ec37040a86a81606616c90e9d8d401c35a893c9c051a502c,
   c3lPU [14,84,328,530,548,1154,2752,3129] 8 0x6824915a30735d208e8210b72c546b640ac98e41e9160d31809ab8d9320549ac1819142a85730632e20b5662a84f00c5c040dd6ac4e61908d5842ac9b2504138979043,
   c3lPU [56,76,97,133,1104,1830,2321,2624] 8 0x780b25639a43631046414d2a90e26ae0296c51ce82248d80e01d42b905a4b1af188981503a2647336184a2e0692d05669c2498a5d160c284b5045289a5bcb01518900b,
   c3lPU [19,37,70,1036,1120,2128,2474,3585] 12 0x305b4268791342a20616a84d0f2268524101e8ac55a60d69a0343d881caa51b231001a9b25374635e608814e562ad306b4b01a2dc40e5528d914800cd5929ba31af2847a280b59614310282ce812643750644451ea082d65850c4060b3824990dd4191094,
   c3lPU [37,352,411,1058,1156,2114,2208,2820] 12 0x2837514a06931b820506ea3480d263702012d48d9e284d7308025a91bb4509ae608a6824b719532dc8a14d04962f2a65b91222de5a81508cd992845bcb5282119b3248061347b9a853604600c268f3750a6c08a02496291ac4cd002a0492c5325899a004c,
   c3lPU [133,273,448,560,1059,1092,1160,2830] 8 0x816729b3a5434b820d524636ea086c62819525c0c4ae8c9c482ca050b93459ac8605092436a81b2bb0a082a652d516e5fa10500aa2d8e5c4d984933a28c1c8151b2052,
   c3lPU [69,270,691,1033,1600,2432,2568,3074] 12 0xab7402839652bf0c156e810472ca57e1419c814612e68cf41233902c0a5cd19e814b745809163a36aa416e8b1202c746d54428ac20d451e4d9a1251584298a3c9b34140b57361a2983682c016ae62d45306d05418d15ee42048be03431a2bcd840917c058,
   c3lPU [63,194,897,1168,1312,2128,2562,3073] 12 0x2ab7409638536f210556e8126d0a6de41121a8065d6ccbdc44243500cabd997b884ba423061798346c11748460ce33068d810258e92ca054c7a2404b1d25c10a98f444368a5749b023644906d14ae972046c8910c52a5ed8160db0a418a54bd832c1b6144,
   c3lPU [37,148,195,524,608,1033,1408,2362] 8 0x7b91028643a2b9c0136a94c625006a31000d916ac649cca60249405aa30d39b8a8084b3675a9103014036742cb124086c6110c9d055ae628db301142a3503d989b5406,
   c3lPU [52,347,388,656,1036,1570,2816,3136] 8 0x5ab0728639136910434c5217086a65a20628ed81085d4d5410dbca05430a99b7806690a754328b2b700a0ec316a65486e1205c19528ee0a4bc1028da04ab1d411ac0a1,
   c3lPU [164,200,784,1408,1544,2192,2319,2656] 12 0x6892401b75a35a884d1248036f4a6b51056190c0ac5e8dca112c3218158d39b9421163a45b27803208242c748b64e10641045a092d69e404ba94134125ad3c881752818a2714359b63440a5144e286b2d66881451e46aca180cdb81923c8d5943181b7031,
   c3lPU [41,81,263,1034,1092,2120,2562,3504] 8 0xb29a471538037268068c2e40b7506e8c21cd6468209acb59605a9538489b21982889b3a6217805352508b35048636e06e0a05e0e68105498bb8614d01a13b28d9ab08c,
   c3lPU [44,88,532,994,1545,2051,2096,3136] 12 0x4028a356b712ed2105420aec93665c6411020a8d5adc4bb4441500abb24d99718848b175a3926435ca2120d6a2f046867d4122dc568e4990d7248485b28bc11a19f484b621395a40837422252e316148ca6d0416d848e569020dd048948bc5852329b4085,
   c3lPU [13,35,145,200,1092,1848,2068,3202] 12 0x39ba6704182349481072cb44962e6be804ee699c10608d24a0449b2d1258b9af90172a3416095830e5090e146cb64926d89092c980562a5cc9120c8d413db2029b92067a23416095830e30900f46cb64926d85090ad80562a5cc90a0cd0c13db2029b9106,
   c3lPU [39,194,1153,1344,1568,2308,2649,3074] 12 0x7b048659a21360828f6090d2b4426c10316602918dc48b68c82cc0521b38916d18852749801ba6374260a4e9302174c6e84a2e251c094c58c50895c4a382918b18a10ab082745961336a1616104e92ac266d42a22e505e98c08ce84a45ca0bb518119d08c]

set_option maxRecDepth 100000 in
private def c3lP5 : List E19Cert.Row :=
  [c3lPU [15,832,1090,1153,1544,2296,2308,2561] 12 0x7a02935b648380a40f4052a76c90701442150a4dc05a8dfa1242a14b980b51bf41476854a0923137c44836c4a13086e6f4889da1502a48c4df10a0db12c8421b9bd2127549b80a213378244a2d250146966ec485d526c22884cde08928b490451a59bb111,
   c3lPU [97,137,400,1072,1600,2142,2817,3200] 12 0x5241a7b396838aa08a4834f66d30715409a606c11c968e2202b4c0d823a951c44035a68b49327137e508b4d16926e426fca0814d06ae1da4e1912029a0d5c33c9c3222542730b9816384248a84e617230c708488dd600a851a4e08521bac0150b249c10a2,
   c3lPU [26,41,98,517,1108,2060,2992,3073] 12 0xb72a0418596392a112f0c7640a9470d40ade881061658e4a444bb41d902a51c34823021b956847390290ea9036d524671c504e2410a86d58dd88302b9c0b4da11c61033012b956847390190eb0836d524671c304e0250a86d58dd843029bc0b4da11c6083,
   c3lPU [73,112,280,423,529,1160,2240,3840] 12 0x75b0248316a383028eb604906c347060494dca11a806ce640629b942350859cc80ab86a274953138c88970d44e926a271910a12c40de8964e020a425881bd2949c04126b58a239147396488d6b1447282e72c909ee2514084e8e51063dc4a28118d1ca20a,
   c3lPU [13,26,52,515,1000,1281,2308,3106] 12 0x28690a7b514379120e80b0c5742671e204a18269ed450de4283a042b15d099c784168391a7b5203849216c81464eb12739211a0c669ed480e12285b250193ac49ce444018245379ba3961228064cea3152734218061094de6e8e5828a01b13a8c549cd046,
   c3lPU [290,518,769,1089,1408,2203,2368,3108] 12 0xa9825b0643139ac215304b6c0862735822d0841d4da68e51285a10839ab4d1ca248b76248013a93904616ec490207527208a0c982545ea10e788a19304ab8d421cf10c36b017294a537a0e06d602f2494a6f41a11d6448da2ace282a23ac8931c559c504c,
   c3lPU [146,769,1089,1282,1568,2097,2638,3200] 12 0x6829153074a39e830d0522a6e09473d0528a1814d06e4e60c451430298a5c9cc18483692507a4b39225106d24a14e967244915248061a9ece708c2a4900c533d9ce1146b87a13504237c150d70f4260a846f8291ac04a61d528e2044b58094c2ba51c4085,
   c3lPU [76,137,296,448,1300,1537,2163,2816] 8 0xa52790813b43aa90520ae2916d4675102916c5e298c08dd9483d90d182c4b1d328281a0b236954388430cb00e83247474882a11c69ae4c08e89031dba50c12c81d0086,
   c3lPU [140,656,811,1048,1093,1154,2308,2624] 8 0x7209851a36b3a38412b566d08e027662809158c22c6a4df440da0a933cd041d88305b8a36019723870227134ae284c075c38252018ed449ceb038283218953cc1d0034,
   c3lPU [42,82,225,518,648,1092,1312,2333] 8 0x6980ba735123bbc0096e1264c2b477320011dacaa454cede0158d4132bc981daa405163a2b94783ab4416326a4e914075e209d6509a0ec28e13008b121b852dc1bd403,
   c3lPU [76,304,963,1050,1184,1540,2312,2592] 8 0x2974a186b053b5802c8a717234e475a0446da2508de80de4035acbc0853121df805931a2b650843a805297526a5020c71409894c6192c1e8ef012c8b142982539dc015,
   c3lPU [168,263,352,400,641,1092,1568,2650] 7 0xac57429300e74f401a24c1c56e88f0e400ad349c20159dfc01a8136057b293c11090ae4974d226766091048255e18ecedc109d4c010a3da9c1482,
   c3lPU [52,97,290,392,656,832,2073,3270] 7 0xb4032f0c4687028815d820e6c508f0b1002bca1d58b11d8608719356a084b3bac02812f4b0566c749440658d42d2288ef280ad0341d8a3c9e0428,
   c3lPU [25,76,148,289,450,608,1184,3591] 8 0x7893045b6a13b92210f20696ad42772421421cd066ac8e8c4402c1ba48d591d18505491b30a6283c10608b362740c507820a08da86152c24df8191930d422d849bf02a,
   c3lPU [98,200,524,915,1600,2100,2113,3074] 7 0x1567242ace874a420496add024e0f2a9041a0590b52b9e4508258a0364b913c6a09226e40c914a7190604a14de98124f10a242d35b891a01d9128,
   c3lPU [98,193,262,515,532,1424,2178,3117] 7 0xb21664c914e72d9011e4d68a2c58f418411ad3a30dc01e7288401825936ab3cc490685610cf2a276c521e5082ae0d94ef02c50b832dca191e201a,
   c3lPU [11,133,262,1057,1090,1544,2172,2944] 6 0xca6d50601d8f0a88195ca28c0339e14902819537b6a03cc42451226af6c14798845aa4901cd62cf2088b5148239adc1e4092,
   c3lPU [147,164,322,545,1312,1664,2844,3136] 7 0x36d2ae810647a102acc9c0521658f2a048d315a821bc1d30c882b96a710353980e10a72d620f447901a1e52cd6040a8ec024d3201dcc38a9e902a,
   c3lPU [30,112,162,388,704,1833,2113,2564] 7 0xb6f40d2902679b20215c4e68ac10efe0842b8c9815d21ddc023a124968b75395110e9174c122a47a5242404e2d4a990f3a220ac1049b5bd1e3442,
   c3lPU [112,146,164,276,546,1985,2120,3078] 8 0x9257634b0a13d50432a4ec8774027aa04449cd21a56e8e4a140b91a344dad1c941848532b1076a3ca0528b064360cf4794066246810add58e8006c0cd0125abb1d000b,
   c3lPU [35,56,140,208,534,2208,2889,3074] 8 0x23a509b418639cd008a2e0d147647218811a8049e4ee0f1ac02a53c0cd9181e8520586107293ab3aaa214f00572a2c67594122906c195e4cf58c15c922983d409ea124,
   c3lPU [21,35,385,521,644,1034,2296,2310] 8 0x2a70845b91338fc0124b0e02946c73f004e958a1d006cf4b2058924bb41ad1d754007612a4359b3a8888c2e8b125606789106d01d449aa0cf51a0403a9a593489eb242,
   c3lPU [35,69,522,1036,1793,2054,2177,2424] 8 0x680b54a73123b4920cf50696a0327ad04a182d169c4c8ed1483b5421da8849eb214b475206389a39a30896ea04c7314734609589e452e0e8f384a32938ca59c51e7092,
   c3lPU [73,112,145,168,545,792,1312,1734] 12 0x65b4309a7213e1208cb6861344e27c24095daae048250f7c122bb55c094821ef82239a67b052413dd028734cf60a8427ba048e69dad40904f74061cd3b5a82109ee80a1379a256b403db00a26f344ac9607b600c2890e1585e4f608285121c2b38c9ec103,
   c3lPU [84,104,152,164,305,832,1408,1551] 9 0x3c04d2a095b1f5902a915043876b3e9105416ce4268b27ce206684150de1acfa421055bb10a1ac9f3841982430a67b13e50453048740ed627ca0495008669e18cf88610814c2b1a3d1ec0c1,
   c3lPU [69,134,276,322,385,524,547,1272] 8 0x673218b459a3f7c0130042f6c68a7eb40019d0d486268fce021a0b4902bdc1f8c023419620578b3f1802a92f0656c027de48205d5ac288d0fb412281439b20d49f1700,
   c3lPU [492,517,522,1072,1600,2128,2592,3081] 12 0x5a982361b473fd204b51246c368e7fa2082a60c986d1cff28105449930da39fe4823208567ba913ec6206500acf75227d8a400a159ed28e4fe8890b029a3cd459f311128b7a9546013f820604b0cf694727f42485940d1e6a2cf9848943dd4aa3009fc083,
   c3lPU [146,366,769,1156,1544,2184,2564,3344] 12 0x12398b760a5403082247370ec14a80608508e62dc1a9500a20a11cdc38352a01421093625487ba3ee580126ca490f747dca805a5e96cd020f99280b4bad59a041f32303b50678a91240018276a0ed1522480028648c2dc55928ff828c9183d8ab251ff031,
   c3lPU [74,84,140,146,312,1344,2816,3111] 9 0x250901c4ab39ff2a05b6347219a8408502c02b086534e7f09825042ad95e090192094c053db28a2022112980a76b15440441306134ca824e7d4605a2c41668d08f80702039ac548959fb0c1,
   c3lPU [7,322,416,608,642,792,2058,3284] 8 0x5146928ab7040cc02a832c5156e081940650de02c5948fa21414d21bab0459f9422a895421603740a8426caf016254880d026486ad1d820cf78193a1d4dac301200031,
   c3lPU [289,546,924,1216,1282,1537,2067,2088] 8 0x578620b9a343e9808753168ea0248121102a6e08c5158f6a18010cd1bb5a29fa424b678324a5013fa0e04a94e6361128141905e91960ac0d038230d3a32c1598207045,
   c3lPU [13,22,35,56,193,776,1098,3748] 9 0x3a494085ab52029408b629a1073540f2204a15692e70282240a140ea48591d034808dac13a03519f285023a5491b6873f102270b4e048c32805440652dc980d68ff280c941d3083ad9ee411,
   c3lPU [11,22,161,194,290,321,904,3180] 12 0x3976ba284104174212c43746e1087be8091d966a0ec08f6d00ab94b58518a20a9105792b60a31441512054ce216b06882604565dae8a104105b082b10dd1b8421ef60217659a83b023dac030e52d6146288294421e4ad828c51052484d33885ac1a209411,
   c3lPU [25,38,963,1288,1552,2320,2568,3077] 12 0x378ab1459204191406f17428b240832181a1eac51648106250343dd0a2c9020c4606ba43210958416160d56864032b082c2a290d8a006dd4f804a4a1b14085ba9f008c6ba342109584160e0d56684032b082c1a290c9a006dd4f802a4a1934085ba9f004c,
   c3lPU [400,630,1154,1284,2180,2306,2568,3089] 12 0x3910ab6745841a890722174ce8b08350a26050d681add050a429589a4c33d1ee141981453a06b7414250a5628730cf47b84866104d682d9d05064290d9a4c3b51ee0c1984153a0b67414150a4368730ed47b8284e950ac061e5060249d2a5900c3ca0c029,
   c3lPU [164,200,269,1890,2066,2088,2116,2688] 7 0x24ae877520c7e7004925ae81e04d08a4835b990d22cc1fa481a39b1876240420831473702e4c80841052a0e59d4049107a08b13daa0cd01a0e190,
   c3lPU [41,456,529,1153,1792,2305,2688,3102] 12 0x76014a23b593ee488ec029446b727dc9092268c49c1ad07112244d1893b05a0e2227a89503162b426248f512a0624d684c4892a6140c58ad09852254c2818935a130a25a0172b86394240c8b402e5706d28481899cd0642ea08fb022b39a0c85c511f6043,
   c3lPU [7,137,194,266,321,948,1120,2136] 8 0xb265409138742bc014b2d66500e27e280a95a6cca005cfc5009dc3a512b00a1460874186a9235b420c04e902d52476a84180409d21864ee909a090123c30c9d5a13411,
   c3lPU [142,292,328,552,580,784,2163,3200] 8 0x29a754b0183424c04b728cf0026483d804aa5d16c060d092812cda3b4009920f501b87a653419042a8136f14ca6292085501414dc86ea610fd94081ab90dcd421fb181,
   c3lPU [15,529,548,1092,1160,2120,2180,3378] 9 0x32c48b9d021218380b581973a0424306800495276ecb085cc21e8ad8060d150b1414d13580c1a2a162425b37802149a42a3803254086d6f0808605648290dade1010a0c0daa511b04a0c0c2,
   c3lPU [14,200,296,537,548,770,1090,3476] 8 0x594a0678312437481526ca29040e86a182299d4502e490c420a10d3dcb428210822437b6580a1940f043692a0502cf481a00c5a5294dc2090c8381cb4025158ba0a032,
   c3lPU [281,522,532,1064,1104,2096,2120,3462] 9 0x510b2b9a44821c340b216753489043864060ea2d1356486cb00c1d58662e890d950012dd4bb21c217281576b10239a841a2c1064c208b572850380c0a865e15ad04060981548c3b2da080a1,
   c3lPU [14,137,259,360,388,1621,2240,2320] 12 0x123b450896742d8412c6a21094f68730206dd4c91a6010ce01109da2844b3a16a2069351084a7b43941162ea648d30086680ae0285e54d88ff25019458ab4a53a13482ab42378109640284516142f2a6c47f8a808e2c55a529d099415d211bc084b201222,
   c3lPU [280,548,704,1092,1184,1554,2060,2403] 8 0xa31b6259474308134062d64b28e8608248412a5acdd502048ab1b80a4945a1e08a7846013952b43a112eca1572430682c21842a59d16ce107842b2983c0a55ca03015,
   c3lPU [11,84,164,1036,1073,1986,2144,2192] 12 0x8ab1056973443d4111668a0252ce84a810d1d96268ac4ffd00c5d082b4b9a21e90883b450129674252086e8cb1345627fe40500a5ce2ac550b1142013cc1d58aa16218467a92308b13f840a8412e71562a8584a1081e60eac550b08c23b549184589fc105,
   c3lPU [37,98,898,1281,1600,2368,2561,3102] 12 0x97625a4b1384324612ec4b5682708648a019c9692c4e10c89803392d5a09c219128710923a584b3fa1a0e21246b50967f43201951e4eea090f058032a3cd9d4121e0a89438b217650400123287164e2ca08002252a4ec4981e107028a549d8b103c20e049,
   c3lPU [63,592,672,770,1120,1168,1284,2241] 7 0x64f128b61428170208de6116e80502d0432cbc00a5d121d90865087ba4219422c10876ce02530a825804416248dae910d0c4082cc1935d221a148,
   c3lPU [42,71,88,770,1042,1568,2144,3465] 8 0x41028b7659a44c580803256f4b06894a41902e9c54a0d121422b104bd41a0a2321116854a3720b44416128e14264cb68842921d90e8964051004a11bca825b5421f031,
   c3lPU [194,380,577,896,1160,1282,2066,2181] 8 0x6b573980a1245b84100e8d74632a8b288025a8d45d0a115b102d10cb25843a2a604617859b034a45284228ad241674e8a08895a4e9c40a111390321ca9403d8d221023,
   c3lPU [14,290,536,832,1090,1296,2292,2313] 8 0x2a605389b74467c008e316b460d28ca808dea502c5a1518b405bc9a03410aa26488418b705a9624529020656290f2ca8c0a0854092628ded17940ca09b054392a2e083,
   c3lPU [52,137,268,517,1281,1642,2067,3200] 8 0x50719b264384492814128e6ac5628ba1120e9c825186d1c0e015bd42a1b08237182301b89456a745a2a1220e470ad688d8340c811d5a46e91a8620825bac4d13234086,
   c3lPU [44,49,148,280,896,1160,2578,3397] 7 0x10536c7408ae8ee28246dda28d141189302a39cb0509422224859236048a714741c0af74c2610528e4308961c1ae924d1c03113ca00b52c5a2804a,
   c3lPU [289,344,608,655,1216,2088,2113,3584] 12 0x3257a46819b43f20864af48d123687e4096500dac85e913c0a2ca01b5938d22781275936a41b08466a08eb26d4821708cd40894e02d865e91ea12129c05b0bcd23d422639b0a4158246e828c73614830a48dd04a1164499ec0d1e01a422c8933859a3c032,
   c3lPU [29,584,641,1266,1288,1540,2058,2368] 8 0xb90563487a247f4404c17275082a8fa84214490d82a6d17c124b8129da50c236821ba068543792472640655680e2b2c8f0c414a922c40da510092304dbd0a29922c121,
   c3lPU [11,485,560,578,776,1052,2088,2306] 7 0x172c2a71480e8af201ce958a52c051d54035abcd1809423da0457469a2830144b12052ca76f08348fda019255ce2ac491aa41298cdc39532230092,
   c3lPU [152,273,416,840,1071,1664,2096,3328] 12 0x894a3561b0244740912946ac216488e80a4aad50c619d1dc424955aa18b43a3b882971a325046b4550892e3464a0c968aa10a8c5e6d882151910a518bcdb1402a322122486597ab3147c188490cb2f47628f83084dae26895c11a02a09b5c4d13a8234052,
   c3lPU [88,193,352,388,1064,1168,2103,2824] 7 0x16854026cb12917102cd4921ea4192230124590d4b29ba43502635b8497a104848852950ca02476904a09e5412286c8d2012102bb1c094a5a3008a,
   c3lPU [42,84,164,261,392,518,2656,3219] 7 0x82b64614d2e92a032d42a449d20d2038045d28b13ca1a49608248b9706513490a814e2c50a13668fd48202d268c595d23a24038a5d3491c24640c,
   c3lPU [291,476,517,530,1064,1600,2065,3076] 7 0x124af0c3468093ac02918481e4ed526d405b9ca89430524c8a0751a639084b4971050ce568a614290520852c9d8d66291aa40c2d01c895a3a482a0,
   c3lPU [26,290,328,400,1072,1281,1734,2085] 6 0xd8822a4551d235803ad45a48831a50a107941258a63b49b410426ac9017528e88a2e8e5411ca0527908a54083b594aa42209,
   c3lPU [21,161,610,1048,1092,2113,2446,3104] 7 0x12250d746a0e925c00da6805d609127a80c5900a3cd1aa52403530ab4768124966200b46e42c930944c05d45a08250ed128a80c29b593c82243130,
   c3lPU [50,70,88,273,292,673,1156,3850] 7 0x1264374ea8c09323020966e99c50123c480a1d854a93422b86001832a46b75489082a0e429572c6942052a6d45c1a10928c028a29b04bdc1253214,
   c3lPU [408,591,1120,1156,1792,2308,2592,3080] 12 0x8a1497b36024a510514292f66c4094a2066009d8d146929c094c013b1a2d0a538116b317528904494824d662ea51280929046d40e4986a1d1e8915a81c930d3c23d12103629a4715848a14406c5348e30a9142848c12259469d27019118244b28bd24e031,
   c3lPU [100,304,448,546,649,2208,2816,3162] 7 0x16c4ea27281096181144c21249e9927a821b0d5ac23c925750184301a5b69244490809363446cae95908564a0dade8052aa02a84dd18923425410c]

set_option maxRecDepth 100000 in
private def c3lP6 : List E19Cert.Row :=
  [c3lPU [104,137,343,1072,1156,2084,2690,3136] 7 0xea02873164c8c64216dca298050d2e3804182cb0da15242508148236a09754b6814ac4f3162614968c818c1609d24692c9841403289a54da581a0,
   c3lPU [137,261,400,529,770,2051,2788,3096] 12 0x3ba685410274bea80774cb08204e97d4820dc6e4129492f2212b09d24dc03a5d44183719b04a524bc844ac26953700e97508628dd96c05252a0a4451bab580a4a54128540976a283b4760a486d2b16540296c12950259e8a0ed1d81921b4c2d9500a5b02a,
   c3lPU [164,581,1120,1938,2065,2082,2240,3080] 7 0x26b1720c84e95a412e5591e0840d2f91429dcb200b9422814860b74a513824a0250d71484ea632984486428d1485ed92d0861bcb245810d260109,
   c3lPU [26,679,848,1064,2096,2114,2184,2305] 7 0x4b16d2287497780056c1d2a60d92360202a34dd438926250404b6289a3174b8888284af06136c8e50516e44d901ea1308863a1435d2c81a5704c,
   c3lPU [21,100,134,208,577,776,1298,3241] 7 0x2d314560ea88e2841a81e05652cd26d020a1c93d832c259a0270a651498234c1280a0830d4e73698a411e851ae14a4d2ac2132c0bd05921a5e604,
   c3lPU [14,49,265,800,1554,2082,2516,2561] 12 0x170b2438a564cc940d42b60472f099522101d58a2e68d322408b815a1c52b2664606a1b50239784ca89080eca517346991105194c285ee491994423281d0bdc92332484639807a52b48a1514ec07304b6898c20d18e241e94ad2283453b184c12da263043,
   c3lPU [19,46,88,137,448,770,1120,3732] 8 0x3097658a21b4d524172ce84b07428a6420249ece285512248084b52598bc12698422a1986340754b50826eca82105349a2085218856a4dc133882acdb9a08451264045,
   c3lPU [126,289,400,577,1157,1344,2592,3074] 8 0x57498a236b148121112e36a0486c9b64112e614d89c693644450adc214b1822f809184b59370624d6c1054b630ec872970c21590642c8e9d331824a5082d993c268288,
   c3lPU [37,378,385,1284,1539,2054,2208,3136] 12 0x25679a081b44df4204acf35003689be820e6902d61c85194089cd205c2b90a328094027698b5a14dc920804ed370b429b9221d686092c0e5339483ad0c15a01ca6728881b935027464da42903726a40e8c9b483092594ea05ed2d84a124b29c50bda5b08c,
   c3lPU [25,266,336,1057,1090,1920,2284,2561] 8 0x6089b24a3154e08282b4500ce7729a8851229d46cda4136103428dd3cb02122e10576a24981b034ca1244a96d2f50269bc20d4ec668a1d912c80b520ba9485b4241007,
   c3lPU [70,148,293,386,832,1104,1288,2618] 8 0x23b140956a8487900270f74852ca89b0114d85268a2c138600a0310cadbd42588c0a714809625b4d7102cb048f522769a6104e115ea5848137250105ca432b8d2630e0,
   c3lPU [56,777,1027,1044,1600,2514,2592,3080] 8 0x610382795a44e8a414864b236c0e95928121e54a8582d3494220d4b831a95a73124829630471a54a2149524ce62a1169c82846ade0e55019108462380c1535caa71085,
   c3lPU [37,148,195,416,584,1281,1540,3130] 8 0x875439a021b4976014a2c166e9309c2a019068966dce112500ab1cd8a3c102779403a2914056784ab209564ea70280c9c6110841daa150e53b18122905b38d44a75106,
   c3lPU [11,50,70,81,1701,2068,2178,2400] 12 0x53a078921464c78106b40f12428c98e820514c82ea25d3c28809dbcc12b52275508a3489025b674e8a04f2c3508760487d1224ac04e1d9692920c20a9905d44ba7831031b798256a44ea6107491204b6ce9d0c0a5d86a10ec090f92414d809c3b2d252218,
   c3lPU [26,133,262,896,1160,1393,1538,2569] 12 0x706a91542384f3180e0d432a84709e6282a4816e1c50d3b42241b014b8aa5273842a920b5871434ed04906c124e2a949ce08a116882e59c511922422d015cb38a232247ba915604324a8184f752a2c08649502888655ae10de93702610cadb421bd26e02c,
   c3lPU [56,98,164,464,1295,2120,2562,3088] 8 0x3a052b681744f1240e056a728c309ca2065d0a8580ee12bc10a9458523cb0a79320462b0391a574ee5036e32046a90c8809062805a6d094d24910bd05920a9cb26b211,
   c3lPU [197,262,642,1096,1841,2051,2432,2568] 12 0x618539b4a24f70c00c30b2769449ee14051a6dcd40a13ac120a34d9ba81427581453204b869a146e150a640916d3428dc2604ed518269c93d03109daa034d3927a052514a69b37024ca0594620d0f284a9380a94529ae4dc093280e518833c4a12a4e01a,
   c3lPU [123,133,448,580,770,1184,2054,3585] 12 0x6941258b0a34ed220d2824b701469da42151ce82605ad37c482a39d0448b5a6f8883a94b7602584faa2075296e0c4b09f5422d269440c9a13e20a5a4d289813427c40c864a9507b124685210c952ae16248d0a2201d4eea48592f08a403a9dcd10b25e10c,
   c3lPU [138,324,524,786,1030,1145,2305,3200] 8 0x348b61759a24d9441692c0742ae49220916a0086e5d0d1b4112bdc81c3120a7c81459b8a4213074ee5414c402b707289f8682e5209944e9d310521d243015ba8a7a094,
   c3lPU [13,200,321,772,1155,1312,1552,2166] 8 0x27068543ab94fd810b2c30696e549aaa006d00a61d8e92650423091c4dad3a2da015b473912a064e330140a4d7306e8982420d24559cae293e9052dba098531427b10a,
   c3lPU [75,268,289,386,1685,2054,2128,2208] 12 0x57b32816494bfa00f20d6a430749cf02141ecca059252fd804b835a90c1d273a08407682b9a154fea80e05668c2b509f51822c09591ea4d33a145b511aa3c8822a422047682b9a154fe6800e5668c2b509f4982e009591ea4d3391435d11aa3c8822a222,
   c3lPU [76,148,795,1472,2096,2184,2308,3584] 12 0x4a09157b2834e908494122af64709d21054ca12d868253da11299425b0d4827b421560297b138a50080cac052f62750a01016c48d166981d138515891a2cd3382270a14580ab712964c80c48b0156e24d2990184c5009a165e92981318a01342cd3a53025,
   c3lPU [296,407,521,1034,1572,2114,2688,3328] 8 0x5b4809732164e5060934ea6256d09860609459e68c2e140406213542980bda2c45092857643ba14fc4a10206d2f44b69a01c2a562c1d890d2382c0c559483ab227f04c,
   c3lPU [84,680,1048,1216,1312,2060,2451,3584] 12 0x7ba205691844ba80cf7440ad2290975015e012855a4c9369213c0250ab491a6d241a4982b603514f240d493056c062a9e48149c22ad5244d3e031138455aa498a7c06164ba759801347c094c974eb300628f8125e514a184ec13f8133ca29430985a7f025,
   c3lPU [14,180,328,529,546,648,772,3459] 12 0x46b8512a39049548048070a2cf3699a1801cca69216d93d4280123c2b509da3c8444b70a6592814f10514760f2a8430a02061dae144a8e41253205201c28b3cda6646017329a485b64f48a1248f0ad42768f1110edc29964a053c21431d83caa10c280418,
   c3lPU [28,134,352,580,784,1072,2130,2729] 9 0x290423d5b0ca89d002654ba19387511808d052814eb62a1e411ec15249868d43280a04c1b50b92a85441065b19a378250880b0034ea46d36a0d00dd502acc49a541082d814a32bc0d281103,
   c3lPU [38,89,580,1029,1120,2081,2368,3722] 8 0x169425ba07352034116cb41262e4a3c6424ad1e1828c5470c231da512838ca8d1818b9071354265182514a2e0916d26a2c4304189261e94d4505828b81a3414d282094,
   c3lPU [21,97,259,530,1198,1360,2072,2308] 9 0xb9504ac1b5a97e009654b821a7052d8032e636d440b0a56a00ed24695c18940c603b1ac1200dca8a88101965b7a348528c022e9374b0640a4ce021d8e46d142949160381dca152c3291281,
   c3lPU [22,261,266,400,536,739,1164,2057] 12 0x2048371ba965378804090e63752ca6f081a50084dea2d4d4a034a0091bd45a9a920a852671493b5330a02b4640d0e92a62112a149d8524ed4cc180ad181343a4a98824b10984325a752ca8162129064b4ea59482dc8e456920143a285b918cad240287430,
   c3lPU [104,176,522,592,1044,1160,2073,2502] 9 0x22b55b91c4829de006b049a875215318416c1294f04a2a628804150da26ac94e3803d8b41549a2a8d520748069a315250aa036e30c53486aa34c811e1824e944942980b3d1902a44da93121,
   c3lPU [81,170,274,545,1312,1538,2051,3012] 8 0x6a051823b97540920a764d214e82a6520408d2a45ee194fa0a402c89bdb5229540c895041b637a51c80ac68eb025520a700d09ad66a0d0054f00e2b4a10845d3a8400d,
   c3lPU [41,580,1284,1690,2055,2320,2592,3136] 9 0x420b835a91ca8f1c06b192874a5353c3400ad43076e92a0c606585d140ea094d8a145593380c9aaa312225a3190b7485441c0a0434e86d12a4830581065d62ac9428522559b40abc92a1062,
   c3lPU [74,100,262,546,593,1216,1544,2488] 8 0x69b5834210753f808068c51432b6a4300850d8a62dc2943600dd0a4b04392a8da04a730654291854500a277450ea0d2a4600ce05d2980a555220a1d14bd842a329a412,
   c3lPU [13,74,228,1089,1848,2082,2128,3076] 12 0x6478109ab2551150152f016a4628a2e8059d20426ac95444c053cc05a918a28b9018125430a9765465047340a30c4f6a5ca06a580862cd5d4e90300daa33d414aa42038215430a9765463047520a30c4f6a5c6069a40862cd5d4e883058aa33d414aa4103,
   c3lPU [37,56,82,480,546,580,769,3342] 12 0x6805972a43152950002a6ce97512a3284240c529adc9544c481b493858d242a18810a3187b24965310836ca712e8144a82046e0165ca90c54a34010a9b3a5d44a8c61080314a6b725512920ad24e163490a8520568c61ec92594c2208b29c4ba0512a0411,
   c3lPU [152,231,770,1072,1344,2128,2592,3084] 8 0x3746058b91252b20348eca117224a558051aca9405ce55390a45a8993d2482a6211746b59a130254a41316c4b402e72a9c45196c48de924153088c325cad09812a5109,
   c3lPU [28,146,261,1408,1546,2054,2281,3088] 12 0x4a0b87521965328889416f0a432ca650910ec5699e025551a021d8d2b3c04aaa32041ba290768354e4a08e364a71520aa491106ea481da0d53918238da91c5482a9224a28453906b15502a106f496ca522a8050a8a10d641ac55409841bd5a32948aa0122,
   c3lPU [146,385,610,784,1117,1664,2308,3074] 7 0x50208e6b536a7e821ea24090c6d5544603d281a414d8aad88818274506a9b559050d25410a8276aac4a146a01a491cd470851b5ba510cc02a60a8,
   c3lPU [140,208,261,312,521,1792,2662,3200] 8 0x820b57341a6554842f62c4a81472ab90485aa114c2dc94f2051041b22c8dbaac40309a7b481635508304369450f2ca6aa4285d8c902256e955841b2ba118c4dd2a5013,
   c3lPU [7,28,41,146,224,1098,2180,2897] 12 0x563120b7498564d00632ceb48560ac5881924c29e2c955830229b0905ba4c2b2580391675a42b0562a40d28614f164aac141215dac6810c9459441db23ac0814aaf22457b263a89405484450ead6340864a2c620dad1d6040a5578922db931d44a02a4122,
   c3lPU [262,497,515,644,776,1037,2184,2624] 12 0x759816a034b56b840eb3034c0696ad7040c6a0ac19e554641214ba289d5b02a882231a820b679551902852e8a6356c0aa204aa12c0c559c95a3105425809ab392b4610b850137a64956684570a02e74c92acd049922ca45e8c14d015324590cbd1829a01a,
   c3lPU [304,521,660,1029,1258,2051,2072,2592] 8 0x604ba93871256b300a2d6740e492ae250192a4c861d6d5bc225b52013ac1caa23406902387b5a156430252e6030a974ad851125c058d62c9558a0853c0d9ab49282051,
   c3lPU [56,84,146,328,784,1060,2062,2785] 8 0xa13475b2869561a00e127690ad42ad304142c48dda2a553280b0ac4d39a012ba4111b04856239a522813242f094c60aae500d96886e4d20145082d2d9c1020bb2b7103,
   c3lPU [120,133,262,548,704,1092,1312,3603] 7 0xf0cb5668042ab660060248ead5d1484a03d4b00d9421ab8908819032ab5475211414ed22165068ae2222a594d2c1c855d40644a28939855aaf190,
   c3lPU [88,168,304,615,1154,1292,2368,2576] 8 0x4b97516830256d802716b4048e32ac62116e0c05e51a956440cb9342051ada8f809026984a3b57572823464336090aca18606c690161a4dd5984a1184d3c0daa2b8091,
   c3lPU [14,162,324,393,529,704,800,3192] 12 0x9b2875403a65614093704ae8146cac280aad498e45d014bc8155929b48a382978844573a980b6157700a8a6f3500d62aee00c6ca1d500e99583020dc12ba051b2b06028b52639174052ea05164a6d228e0a5d21095cea602d855da02929bcd40358abb403,
   c3lPU [14,21,168,289,344,386,580,3634] 12 0x74158a0b362511208846a320f74caee300d9d160a46c15944248d91d3a2832b188142501b768a9579082432cb068f56a8e0265056282cd8944282411a8c83dd32bb4c0a67458291b0564909036474e8a0cac5204c9406dda2a55e22080cb2c1a3d5aa3409,
   c3lPU [56,145,200,1033,1188,1874,2054,2144] 12 0x3b9a24701855135016347012aec8ad6821e6805098d61555009cdd12380c2a89980ba13809576456b210f520284c6b0aaa40601e9ae508c54d9109abdc0130d22be20c4013b796a5857a40b0e14d728462a6c484dd6e00986915f0862081dbcb52c2bd105,
   c3lPU [19,194,380,546,897,1184,2306,2624] 12 0xb8745a2390154f81170e8b452602a9f011964a9e0502d4b44432c953c2085a9688482b09165a3757f013056122d4a6eafe0149c250ee9a154a3041384a1db542a9460496254b3018a568815366050b4ec2af902658952cc42295a2034d98142bd30abe405,
   c3lPU [13,273,490,545,772,1072,2054,2584] 12 0x23951b7480657b9004722b6e900caf71020a5a842d14d5fc40c14d3085a29abf841b0a13479856542d01614628f30aca8590065816d2288d54a421328b854a1c2b348119650b48a235528884cae2152870acd105921c428d6494384a3240b851ac9287054,
   c3lPU [84,147,200,322,644,1325,2072,3074] 9 0x135bd044a89aa5a202683547a910577403374a4e80c26a06281a8c415209e55bc302c301d148bdabf8415176a23480b5724c148b6ce10426af8904c85a92c1661491184ac385310d9ac0222,
   c3lPU [265,274,524,529,1090,1156,3040,3096] 9 0xdd19232cc02bc806a9b0517382657b00b572a026e50caf600ec866a1d914160210c82d5993b40a83034950ba37286150605495647020cf2ab809914482e269d95b012a0a815cc3d32b6023,
   c3lPU [26,290,469,560,776,1090,2208,3084] 7 0x8c522e70174b1e805e94d2d840a563401aba0d91c8452c560140789b516a3588842470a2d2e940b0c8198d6091ee86561101a2d1905cc30ac1029,
   c3lPU [38,216,268,522,1072,2068,2913,3074] 7 0x17348070ace2b1d20592965c80e0565a2238944a85359aca4098b1534a097659280b472e0a30568b182140e499c52ae162041934c22d0598ac8013,
   c3lPU [76,262,280,522,532,1027,2193,3936] 6 0x215da4ac4d016105443ab49598a02c20a44108653ba2759a145487364af0c0b300cad09586a61c164814d922b0d44b82c9025,
   c3lPU [25,165,194,296,336,560,584,3843] 12 0x1b7082365495971202f6104c6a92b2e2204cada5e294167c3045d0839a12cace844098b67a32545870281136ce744a8b0e032adc208d952565a4853d84131aa4acb488432b6978a5059e8c0d7420e684b2b39110662d9e8c95161a0a0c4db39d12a2c340c,
   c3lPU [232,261,290,518,545,1092,2180,3864] 7 0x10ea8432d740b1024a15d0865ac29620489ba920cb5d02c405235724196b0a5880a346930aec024b400d10421cda4ae966809ad590bc481a2ce00b,
   c3lPU [35,69,265,292,322,1424,2177,3688] 7 0x33665490ecb3d01926815e06c8d6414224d03ac0959ac82828297ab41650582429052f7482ac0b04849ad60d25c481681088da821c93c32cc206,
   c3lPU [28,231,265,274,2058,2065,2336,3588] 12 0xba65147802359eb0174c2a8f0046b3d501d922428494d68a483b24480d11aad1488764980a12535a28a0ec93003446ab45122ad9451e008d679c055b0aa3c011acf340674890a12535a2520ce91203446ab44a219d26028494d6892833a4c00d11aad1248,
   c3lPU [273,328,416,630,641,1162,2081,2192] 7 0x1646f0cb5202b57011e6168048d196a4823055c1abc922d1902475b098a1235a701964ce091432ab49411c5a4ae90e0160a02c0dd4ba8321ac800d,
   c3lPU [23,152,304,448,592,672,1792,3177] 6 0xe2d805649d16a5021c5b00acb922d4a023b8610592745a9208770c20b2e48b5240ade18d148245664425bc31a29480acc882,
   c3lPU [168,215,352,584,896,1538,2564,3344] 7 0x84f5260c30ab62085c859682e50d63404d93d498340aad842182165a0b49358c81306b64834ec0b5c8c06966dc210d96b110d33a41ca8812d2109,
   c3lPU [14,67,274,448,1104,1154,1833,2100] 6 0x161d0eac986561540535a0bc2904adaa40b49870531a65ad404320d68b4506b50a412c9e0e8425964942211dbc288352d9244,
   c3lPU [240,648,832,1310,1537,2057,2576,3200] 12 0x36a84b129075b90886d50962412eb721089a6d0dc60296dc12134da1b88452db8222365891b70a5ae44846cb12360f4b5c8896a2dd88c25168842ad45bb11c822d108373a2059b41859608ae7440b36290b2c10e285cad2541961812c50b95a482b2c3023]

set_option maxRecDepth 100000 in
private def c3lP7 : List E19Cert.Row :=
  [c3lPU [207,312,529,608,1042,1184,2688,3136] 7 0x10ec692a0374b1641195226e89c4169c123b42a0548992ca81465b238410a95b8c10ed286a11442b658108d2a5ec20556c2821924d3d8428ad8304,
   c3lPU [26,44,322,644,1044,1058,2248,2865] 7 0x151268436ac0b6e019e85508e1ae563a40b8d229945b4ac7441189ab6573425aa812cb16934e642b6020da152ea5c8c56c022a2b11dd400cada007,
   c3lPU [19,88,304,521,1185,1862,2058,2144] 7 0x12b06094e36cb8f040a6981ce1055714422d9b50c4ba02e1814829705ab4165c100a0952c42eb06b7c252d0d61c9a6856f046439285258b4add02c,
   c3lPU [152,194,291,672,1064,1104,2320,2637] 7 0x6ea4d683014ba541204a80dd16e5742420b39a54102dae74814b731960a825cc80d6611482a52cb94610e49519ec2057201a01a953b420dade016,
   c3lPU [162,322,522,560,1027,1048,2145,3972] 7 0x14c2a904e072bba04adc4aa0e55917682a52918258bc4ae504c430a85216795d80590134eb6c648bac05a9d850e14a6d7500ac32d495ba09adf00d,
   c3lPU [50,76,168,208,608,1031,2084,2841] 6 0x959e2810ee5742c02cdc11b83522f15407396b2805415d6a40b4028f6c472bc06119ee4a128415708c13c0cdd1a2b12ef142,
   c3lPU [207,308,529,608,1058,1168,2688,3136] 7 0x86e0312a556b9a420e9c0594a1257041451b882b144a2e0818ba7436582105dec106528b74030ebc98126129ced80497528444a3d59b010aea308,
   c3lPU [189,864,1030,1281,1664,2051,2564,3104] 12 0x2ab791804655e5220556f22108cabca42065611c2ce897a4280cac23d81d12f484838954b1067a5dc8a0712a9602cf4bb9120e462992d49d799091c8c535a293af320aa468395107b5c622548d0722a0f6b8c428e959ee40a11738291d2b3d849422e704a,
   c3lPU [81,104,276,450,522,1033,1552,2725] 7 0x8cb56e65002ba74024ed0085a9e17ae2040b13d59a282e2c029ba082365475db2110ea8c247740bc60615d02ca618e9754095123cc30829af4098,
   c3lPU [69,240,832,1096,1281,2334,2561,3104] 7 0x60b522d0964bcd841d1948e6028578301391c2cdd300aec482618b07425a95ea504742ecb08536b808894ec9a06429d72041a182d4c10bdadd023,
   c3lPU [35,176,385,530,1112,2057,2178,2916] 6 0x160d1d8668ad7ca425481a13c30daf84063456812a79b5ee80ad6f0a802724b842314292588e05d7800a9a10b3d5ac82f600e,
   c3lPU [67,388,540,1033,1282,2066,2305,3808] 6 0x1505825e28ed7c098120b04c3d59af81280976513b28a5d006292eca366550ba00a92049cc295a57d0135c0939d02cb2fa025,
   c3lPU [164,208,273,536,774,1131,2096,2184] 6 0x2056cc11a5e97cf00102cba35d41afad004a3651b02875ef8082ca72e41496bc5a006d915ce2a417dac0523d981428caeb414,
   c3lPU [266,276,584,896,1168,1344,2073,2278] 7 0x131687442caebfb800425e0aad14d7b31021db014d38aadd4287298a01b5435fa8426960c5522eab748c09e6a02c514d7e910995d4b2a4382fc121,
   c3lPU [58,194,292,672,1156,2432,2645,3080] 7 0x1086e4b2c34c05442e4c59d20a817c280a81bd30c594ae44218419357062b600806084d236f4a6b784244d50981e6297f8819b95b20ac842fc089,
   c3lPU [137,196,296,550,1057,1096,2387,2688] 7 0x6924b50c162c0d8418d2c0966a057ba482a4bc58b185302482369b05a87215c482824914a720ecc00860a19d16866cd7605811a3c5ac8b52fd01c,
   c3lPU [50,70,388,808,1060,1745,2120,3074] 7 0xc87614ea304c128106d216a40d9d81c80c25d182b8c92f5821675a01894235f300b21156c6ea84bfc40e02558d085e96f806c31850adbca2fd00b,
   c3lPU [25,82,938,1057,1096,1168,2055,2240] 12 0xb6a495837015fdc0174c92b06e02bfb401e04096ace5971d0838c012d59cb2e391037ab0846152602c0874f6108c2a4c054118861e56902d81122145b9a02d34af32418b20971634a608428c250f2b4816c08510ae1cd0169a5798a0c1584b8b1a5304114,
   c3lPU [168,208,304,584,1048,1796,2180,3171] 12 0x52936b0418a602504a526d608350c04a06e96090c5d81739095d2c1218b832e72115923b64018a602304b2476c80350c04606d6a1084dd81738855ad42109b832e7109324675a8b1060a02c648ceb51602c14054d0995e2ac41828071a132bc5580b0500d,
   c3lPU [14,67,261,584,1153,2057,2944,3188] 12 0x2b34a9158676044443128ca054e6bb8884acd2865619d811090c4a3029539aee211059428b13a65e82516b460e52d02c104881650ae04e997a08c5ad1813cb40b04112532496b187060c1502496f210ad4c142894c926d861c18304c0925b84c2b5305092,
   c3lPU [336,416,577,642,1092,1153,2310,3640] 7 0x112820cb646ec1a300409d950eae583884c3b21882dd12fb0c87ba631528495da1196f46ca24912bb41285508de2681981806a8a1943c85330300b,
   c3lPU [82,193,298,769,1344,1716,2065,2184] 7 0xa642f014972c1e41066de8d4811982c30192a345d380afa84489563a107b45d300c4e0b0d48722b94132cc9a1e9502580006d145a84b9b22ff007,
   c3lPU [22,25,867,1284,1552,2320,2564,3208] 6 0x219688d26c05850681d58c4a8313b090c4865a3249b01614160756330a0c4ec2429026a19ced0958402604d43b1da12b0802c,
   c3lPU [44,84,483,1560,2096,2120,2688,3328] 6 0x2a48595e2c0d854035490b2bc59830a805304b2178a9661680c609642f14d2c2d0140ed085e2a598590301da10bc534b0b205,
   c3lPU [69,74,134,137,819,1104,2208,3084] 6 0x11a966de04985d2003252cdbc0930b9403465ab98712616d006c8b5730e24c2d6000a5961d0ee98496004932c3a1dd3091c0,
   c3lPU [81,98,783,1044,1064,2072,2084,3264] 6 0x1ed80d6849258595045b01d2894a30b2900278b43a965610460ed606b42492c2c6821ac0e944a51858c803945a1d4b2b08130,
   c3lPU [11,148,274,385,780,1030,2562,3185] 6 0xc561cac29a58716018ac13d8534b0e2a051829740a6361a19064d7228af50c303094609e50298d8685419358ca2bd430c0a2,
   c3lPU [13,131,786,1034,1041,2072,2561,3300] 6 0x28e59e0144918812451cb4382892310228a0158b3794661e2908a4602d72f4c305068056e0de5198789422918835cbd30c121,
   c3lPU [292,552,963,1029,1288,2058,2564,3120] 6 0x10ede0589658684c51a5bc0934ab0d0942ba18095476620118086f702c4b2c341628d1ee049a558682a15d4084aa3b31004c,
   c3lPU [44,729,800,1034,1281,1540,2096,2310] 6 0x1ae90a1e540d8764035d1243ca81b0ec406a49b78230561e940d4972f0460ac3d1808c15dad22a5868511183ab5a454b0d062,
   c3lPU [273,517,536,642,1142,1792,2440,3073] 6 0x12988c61642d86520253109c2c85b0ca2063a08b51974622182c74170a32e8c442849cc56e92619878249398dad24c330f029,
   c3lPU [57,966,1034,1089,1168,2060,2144,2177] 6 0xe6d588421e988f001dcab10843d311d00832b90a147561d421047721428eac3a4418ca6e805d1587310311cdd00ba2b0e520,
   c3lPU [243,780,1044,1281,1568,2088,2320,2562] 6 0xa62ad5041d989e4014c5d2a083b313c40293641b0a586251085268c3614b0c4a111ce592c682158924439ca358d042b12448,
   c3lPU [408,524,641,1044,1282,2151,2816,3200] 6 0x10e26e84099d8a32021c4d588133b1462072a35409168624890e5468a122d0c490a09ce9524061989128139d22c80c3312230,
   c3lPU [84,104,435,1089,1552,2114,2592,3084] 6 0x82c695261d98a9a049423d89832b12308a28471b035662460840374a930ecc54b024921ec4c19589144512438d81ab312284,
   c3lPU [41,88,524,915,1029,1034,2148,3088] 6 0x19c66168ad18ac84030bcc2d15a315888367b90528a4626a808ed4104736ac51480dade414a29189a6023d30411cdab144a0]

private def c3lpre : List E19Cert.Row :=
  c3lP0 ++ c3lP1 ++ c3lP2 ++ c3lP3 ++ c3lP4 ++ c3lP5 ++ c3lP6 ++ c3lP7

set_option maxRecDepth 100000 in
private def c3lstart : List (ℕ × ℕ × ℕ) := E19B.exts 12 1 924 0x43210ba98767e02190d854c3b3e810c86e8261d9f20864375210ecf884321ba980767c22190dd4c3833e090c86ea61d81f02865621530ecf60432b1a098767a821958d4843b3d210cac6a601d9e8886563530e0cf42432b1a987607a0a195d084c3b3cc10cae86421d9e50865743300ecf24432ba1987067912195d0cc3b03c850caea4421d9e30865752300ecf14432ba9187067892195d48c3b03c450caea6041d9e1886575302e0cf0a432ba981760784a195d4c38833c190caea61c581e0a8657530ec20f0343b210a987677021d90d04c3b3b410ec86a421d9d90876435300ecec443b21a9870676121d90d4c3b03b050eca84261d9d60876543210ecea843b2a19807675221d950cc3833a890eca8661d81d42876552210ece9843b2a91807674a21d9548c3833a490ecaa461d81d22876553020ece8c43b2a98170674521d954c0bb03a250ecaa61c419d0c8765530e2c0e8543b2a987610741a1dd1084c3b39c10ee886421d9cd0877443300ece6443ba219870673121dd10cc3b039850ee8a4421d9cb0877452300ece5443ba291870672921dd148c3b039450ee8a6041d9c9887745302e0ce4a43ba2981760724a1dd14c388339190ee8a61c581c8a8774530ec20e4343ba921087671c21dd490c03b38d10eea4861c19c6487752430ec0e3143ba928107671621dd4940b8338a90eea4a05d81c528775250e20ce2643ba9287160712a1dd4943b08388d0eea60841d9c3887753042e0ce1a43ba982176070ca1dd4c1388338590eea609c581c2a8775304ec20e1343ba987210670721dd4c390b038350eea61c9841c16877530ec420e074b3210a98766f025990d04c3b37412cc86a421d9b90966435300ecdc44b321a987066e125990d4c3b037052cca84261d9b60966543210ecda84b32a1980766d2259950cc38336892cca8661d81b42966552210ecd984b32a9180766ca2599548c38336492ccaa461d81b22966553020ecd8c4b32a9817066c5259954c0bb036252ccaa61c419b0c9665530e2c0d854b32a9876106c1a59d1084c3b35c12ce886421d9ad0967443300ecd644b3a21987066b1259d10cc3b035852ce8a4421d9ab0967452300ecd544b3a29187066a9259d148c3b035452ce8a6041d9a9896745302e0cd4a4b3a29817606a4a59d14c388335192ce8a61c581a8a9674530ec20d434b3a921087669c259d490c03b34d12cea4861c19a6496752430ec0d314b3a9281076696259d4940b8334a92cea4a05d81a529675250e20cd264b3a9287160692a59d4943b08348d2cea60841d9a3896753042e0cd1a4b3a982176068ca59d4c1388334592cea609c581a2a9675304ec20d134b3a9872106687259d4c390b034352cea61c9841a16967530ec420d074ba3210987667825d190c843b33a12e8c86601d99c897464330e0cce24ba32198760670a5d1948843b33612e8ca4601d99a897465230e0ccd24ba32918760668a5d194c083b33312e8ca605c1999497465302ec0cc94ba3298710666325d194c38b033152e8ca61d841986974724210eccb84ba3921807665a25d1c90c38332c92e8e4861d81962974725020eccac4ba3928170665525d1c940bb032a52e8e4a1c41994c9747250e2c0ca54ba39287610651a5d1cc1083b32712e8e6085c1993497473042ec0c994ba3982710664b25d1cc138b032552e8e609d841926974730e420cc8e4ba39872160646a5d1cc39308322d2e8e61d884190e975264210ecc784ba9321807663a25d4990c38331c92ea4c861d818e2975265020ecc6c4ba9328170663525d49940bb031a52ea4ca1c4198cc9752650e2c0c654ba93287610631a5d49c1083b31712ea4e085c198b497527042ec0c594ba9382710662b25d49c138b031552ea4e09d8418a6975270e420cc4e4ba93872160626a5d49c39308312d2ea4e1d884188e975306420ecc3c4ba9832170661d25d4c190bb030e52ea60c9c41986c9753064e2c0c354ba98327610619a5d4c1b908330b92ea60dc858185a975306e4c20c2b4ba98376210613a5d4c39908330792ea61cc858183a97530e64c20c1b4ba9873621060ba5d4c3b1908303ed0c842a61d97c1686434130ecbd0b4321a908765e45a190d4c03b2f12d0c86a61c1978568643530ec0bc1b432a1098765d85a1950c843b2ea2d0ca86601d974968654330e0cba2b432a1987605d0da19548843b2e62d0caa4601d972968655230e0cb92b432a9187605c8da1954c083b2e32d0caa605c1971568655302ec0b89b432a9871065c35a1954c38b02e16d0caa61d841707687442130ecb70b43a21908765b45a1d10cc03b2d92d0e88661c196c568744330ec0b61b43a29108765ac5a1d148c03b2d52d0e8a461c196a568745230ec0b51b43a29810765a65a1d14c0b832d2ad0e8a605d816936874530e20cb46b43a29871605a2da1d14c3b082d0ed0ea48421d9671687524300ecb34b43a92187065995a1d490c3b02cc6d0ea4a041d965968752502e0cb2ab43a9281760594da1d49438832c9ad0ea4a1c58164b6875250ec20b23b43a982107658e5a1d4c10b832c6ad0ea6085d816336875304e20cb16b43a982716058ada1d4c13b082c4ed0ea61c841961d687530e42c0b0db43a9872610585da1d4c3b1082c1ed28c84261d95e1694643210ecae8b4a321980765725a5190cc3832b8ad28c8661d815c3694652210ecad8b4a3291807656a5a51948c3832b4ad28ca461d815a3694653020ecaccb4a329817065655a5194c0bb02b26d28ca61c41958d6946530e2c0ac5b4a32987610561da51c90843b2ae2d28e48601d956969472430e0cab2b4a39218760558da51c94083b2ab2d28e4a05c1955569472502ec0aa9b4a392871065535a51c9438b02a96d28e4a1d841547694730420eca9cb4a3982170654d5a51cc10bb02a66d28e609c41952d6947304e2c0a95b4a39827610549da51cc390832a3ad28e61c858151b694730e4c20a8bb4a39876210543da54990843b29e2d2a4c8601d94e969526430e0ca72b4a93218760538da54994083b29b2d2a4ca05c194d569526502ec0a69b4a932871065335a5499438b02996d2a4ca1d8414c7695270420eca5cb4a9382170652d5a549c10bb02966d2a4e09c4194ad6952704e2c0a55b4a93827610529da549c39083293ad2a4e1c858149b695270e4c20a4bb4a93876210523da54c19083b28f2d2a60c85c1947569530642ec0a39b4a9832710651b5a54c1938b028d6d2a60c9d841467695306e420ca2eb4a98372160516da54c1b930828aed2a60dd884144f69530e6420ca1eb4a9873216050eda54c399308286ed2a61cd884142f69530ec6420a0fba4321098764f85d2190c843b27a2e90c86601d93c974864330e0c9e2ba4321987604f0dd21948843b2762e90ca4601d93a974865230e0c9d2ba4329187604e8dd2194c083b2732e90ca605c1939574865302ec09c9ba4329871064e35d2194c38b02716e90ca61d841387748724210ec9b8ba4392180764da5d21c90c38326cae90e4861d81363748725020ec9acba4392817064d55d21c940bb026a6e90e4a1c41934d7487250e2c09a5ba4392876104d1dd21cc1083b2672e90e6085c1933574873042ec0999ba4398271064cb5d21cc138b02656e90e609d841327748730e420c98eba4398721604c6dd21cc39308262ee90e61d884130f749264210ec978ba4932180764ba5d24990c38325cae924c861d812e3749265020ec96cba4932817064b55d249940bb025a6e924ca1c4192cd7492650e2c0965ba4932876104b1dd249c1083b2572e924e085c192b574927042ec0959ba4938271064ab5d249c138b02556e924e09d8412a7749270e420c94eba4938721604a6dd249c39308252ee924e1d884128f749306420ec93cba49832170649d5d24c190bb024e6e9260c9c41926d7493064e2c0935ba498327610499dd24c1b908324bae9260dc858125b749306e4c2092bba498376210493dd24c399083247ae9261cc858123b74930e64c2091bba49873621048bdd24c3b1908243eea50c8421d91f1752864300ec8f4ba9432187064795d4a190c3b023c6ea50ca041d91d975286502e0c8eaba943281760474dd4a1943883239aea50ca1c5811cb7528650ec208e3ba94382107646e5d4a1c10b83236aea50e085d811b37528704e20c8d6ba94382716046add4a1c13b08234eea50e1c841919d752870e42c08cdba943872610465dd4a1c3b108231eea520c841d917975290642e0c8baba94832176045cdd4a419388322daea520c9c58116b7529064ec208b3ba9483721064575d4a41b90b022b6ea520dc9841157752906ec4208a7ba94873210644f5d4a43990b02276ea521cc984113775290e6c420897ba948763210447dd4c219083b21f2ea610c85c190f575308642ec0879ba98432710643b5d4c21938b021d6ea610c9d8410e7753086e420c86eba984372160436dd4c21b930821aeea610dd88410cf75308e6420c85eba98473216042edd4c2399308216eea611cd88410af75308ec642084fba98743210641f5d4c3a190b020f6ea61d0c98410777530e86c420837ba987463210417dd4c3b21908207d50c842a61d8fc0a86434130ec7d054321a908763e42a190d4c03b1f1150c86a61c18f84a8643530ec07c15432a1098763d82a1950c843b1ea150ca86601d8f48a8654330e0c7a25432a1987603d0aa19548843b1e6150caa4601d8f28a8655230e0c7925432a9187603c8aa1954c083b1e3150caa605c18f14a8655302ec07895432a9871063c32a1954c38b01e1550caa61d840f06a87442130ec770543a21908763b42a1d10cc03b1d9150e88661c18ec4a8744330ec0761543a29108763ac2a1d148c03b1d5150e8a461c18ea4a8745230ec0751543a29810763a62a1d14c0b831d2950e8a605d80e92a874530e20c746543a29871603a2aa1d14c3b081d0d50ea48421d8e70a87524300ec734543a92187063992a1d490c3b01cc550ea4a041d8e58a8752502e0c72a543a9281760394aa1d49438831c9950ea4a1c580e4aa875250ec20723543a982107638e2a1d4c10b831c6950ea6085d80e32a875304e20c716543a982716038aaa1d4c13b081c4d50ea61c8418e1ca87530e42c070d543a9872610385aa1d4c3b1081c1d528c84261d8de0a94643210ec6e854a321980763722a5190cc3831b89528c8661d80dc2a94652210ec6d854a3291807636a2a51948c3831b49528ca461d80da2a94653020ec6cc54a329817063652a5194c0bb01b25528ca61c418d8ca946530e2c06c554a32987610361aa51c90843b1ae1528e48601d8d68a9472430e0c6b254a39218760358aa51c94083b1ab1528e4a05c18d54a9472502ec06a954a392871063532a51c9438b01a95528e4a1d840d46a94730420ec69c54a3982170634d2a51cc10bb01a65528e609c418d2ca947304e2c069554a39827610349aa51cc390831a39528e61c8580d1aa94730e4c2068b54a39876210343aa54990843b19e152a4c8601d8ce8a9526430e0c67254a93218760338aa54994083b19b152a4ca05c18cd4a9526502ec066954a932871063332a5499438b0199552a4ca1d840cc6a95270420ec65c54a9382170632d2a549c10bb0196552a4e09c418caca952704e2c065554a93827610329aa549c39083193952a4e1c8580c9aa95270e4c2064b54a93876210323aa54c19083b18f152a60c85c18c74a9530642ec063954a9832710631b2a54c1938b018d552a60c9d840c66a95306e420c62e54a98372160316aa54c1b930818ad52a60dd8840c4ea9530e6420c61e54a9873216030eaa54c399308186d52a61cd8840c2ea9530ec642060f5a4321098762f82d2190c843b17a1690c86601d8bc8b4864330e0c5e25a4321987602f0ad21948843b1761690ca4601d8ba8b4865230e0c5d25a4329187602e8ad2194c083b1731690ca605c18b94b4865302ec05c95a4329871062e32d2194c38b01715690ca61d840b86b48724210ec5b85a4392180762da2d21c90c38316c9690e4861d80b62b48725020ec5ac5a4392817062d52d21c940bb016a5690e4a1c418b4cb487250e2c05a55a4392876102d1ad21cc1083b1671690e6085c18b34b4873042ec05995a4398271062cb2d21cc138b01655690e609d840b26b48730e420c58e5a4398721602c6ad21cc39308162d690e61d8840b0eb49264210ec5785a4932180762ba2d24990c38315c96924c861d80ae2b49265020ec56c5a4932817062b52d249940bb015a56924ca1c418accb492650e2c05655a4932876102b1ad249c1083b15716924e085c18ab4b4927042ec05595a4938271062ab2d249c138b015556924e09d840aa6b49270e420c54e5a4938721602a6ad249c39308152d6924e1d8840a8eb49306420ec53c5a49832170629d2d24c190bb014e569260c9c418a6cb493064e2c05355a498327610299ad24c1b908314b969260dc8580a5ab49306e4c2052b5a498376210293ad24c399083147969261cc8580a3ab4930e64c2051b5a49873621028bad24c3b1908143d6a50c8421d89f0b52864300ec4f45a9432187062792d4a190c3b013c56a50ca041d89d8b5286502e0c4ea5a943281760274ad4a194388313996a50ca1c5809cab528650ec204e35a94382107626e2d4a1c10b8313696a50e085d809b2b528704e20c4d65a94382716026aad4a1c13b08134d6a50e1c841899cb52870e42c04cd5a943872610265ad4a1c3b108131d6a520c841d8978b5290642e0c4ba5a94832176025cad4a419388312d96a520c9c58096ab529064ec204b35a9483721062572d4a41b90b012b56a520dc9840956b52906ec4204a75a94873210624f2d4a43990b012756a521cc9840936b5290e6c4204975a948763210247ad4c219083b11f16a610c85c188f4b5308642ec04795a98432710623b2d4c21938b011d56a610c9d8408e6b53086e420c46e5a984372160236ad4c21b930811ad6a610dd88408ceb5308e6420c45e5a98473216022ead4c2399308116d6a611cd88408aeb5308ec642044f5a98743210621f2d4c3a190b010f56a61d0c9840876b530e86c4204375a987463210217ad4c3b21908107e950c84261d87e14a8643210ec3e8a54321980761f252a190cc3830f8a950c8661d807c34a8652210ec3d8a54329180761ea52a1948c3830f4a950ca461d807a34a8653020ec3cca54329817061e552a194c0bb00f26950ca61c41878d4a86530e2c03c5a54329876101e1d2a1c90843b0ee2950e48601d87694a872430e0c3b2a54392187601d8d2a1c94083b0eb2950e4a05c187554a872502ec03a9a54392871061d352a1c9438b00e96950e4a1d8407474a8730420ec39ca54398217061cd52a1cc10bb00e66950e609c41872d4a87304e2c0395a54398276101c9d2a1cc390830e3a950e61c858071b4a8730e4c2038ba54398762101c3d2a4990843b0de29524c8601d86e94a926430e0c372a54932187601b8d2a4994083b0db29524ca05c186d54a926502ec0369a54932871061b352a499438b00d969524ca1d8406c74a9270420ec35ca54938217061ad52a49c10bb00d669524e09c4186ad4a92704e2c0355a54938276101a9d2a49c390830d3a9524e1c858069b4a9270e4c2034ba54938762101a3d2a4c19083b0cf295260c85c186754a930642ec0339a549832710619b52a4c1938b00cd695260c9d8406674a9306e420c32ea5498372160196d2a4c1b93080cae95260dd884064f4a930e6420c31ea549873216018ed2a4c3993080c6e95261cd884062f4a930ec642030fa594321087617c52ca190c03b0bd29650c861c185e54b286430ec02f1a594328107617652ca1940b830baa9650ca05d805d34b28650e20c2e6a5943287160172d2ca1943b080b8e9650e0841d85b94b287042e0c2daa594382176016cd2ca1c138830b5a9650e09c5805ab4b28704ec202d3a594387210616752ca1c390b00b369650e1c98405974b2870ec4202c7a594832107615e52ca4190b830aea96520c85d805734b29064e20c2b6a594832716015ad2ca4193b080ace96520dc841855d4b2906e42c02ada5948372610155d2ca41bb1080a9e96521cc841853d4b290e642c029da594873261014dd2ca439b1080a5e96521d8c84051f4b3086420ec27ca598432170613d52cc2190bb009e696610c9c4184ed4b30864e2c0275a5984327610139d2cc21b908309ba96610dc85804db4b3086e4c2026ba5984376210133d2cc2399083097a96611cc85804bb4b308e64c2025ba598473621012bd2cc23b1908093e9661d0c841847d4b30e8642c023da598743261011dd2cc3a1b10808de9661d18c84045f4b30ec8642021fa95432108760fc54aa190c03b07d2a550c861c183e552a86430ec01f1a95432810760f654aa1940b8307aaa550ca05d803d352a8650e20c1e6a95432871600f2d4aa1943b08078ea550e0841d83b952a87042e0c1daa95438217600ecd4aa1c13883075aa550e09c5803ab52a8704ec201d3a95438721060e754aa1c390b00736a550e1c984039752a870ec4201c7a95483210760de54aa4190b8306eaa5520c85d8037352a9064e20c1b6a95483271600dad4aa4193b0806cea5520dc841835d52a906e42c01ada95483726100d5d4aa41bb108069ea5521cc841833d52a90e642c019da95487326100cdd4aa439b108065ea5521d8c84031f52b086420ec17ca95843217060bd54ac2190bb005e6a5610c9c4182ed52b0864e2c0175a95843276100b9d4ac21b908305baa5610dc85802db52b086e4c2016ba95843762100b3d4ac2399083057aa5611cc85802bb52b08e64c2015ba95847362100abd4ac23b1908053ea561d0c841827d52b0e8642c013da958743261009dd4ac3a1b10804dea561d18c84025f52b0ec8642011fa985432107607e54c2a190b8303eaa6150c85d801f3530a864e20c0f6a985432716007ad4c2a193b0803cea6150dc84181dd530a86e42c00eda9854372610075d4c2a1bb108039ea6151cc84181bd530a8e642c00dda985473261006dd4c2a39b108035ea6151d8c84019f530ae86420c0bea985743216005ed4c2ba1930802eea615d0d884016f530ae8c64200afa985764321004fd4c3aa1908301faa61d50c85800fb530ea864c2007ba987543621003bd4c3aa3190801bea61d590c8400bf530eca8642003f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3lT : c3lT.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
  have hc3lTLLLLL : c3lTLLLLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLLLR : c3lTLLLLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLLRL : c3lTLLLRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLLRR : c3lTLLLRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLRLL : c3lTLLRLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLRLR : c3lTLLRLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLRRL : c3lTLLRRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLRRR : c3lTLLRRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRLLL : c3lTLRLLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRLLR : c3lTLRLLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRLRL : c3lTLRLRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRLRR : c3lTLRLRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRRLL : c3lTLRRLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRRLR : c3lTLRRLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRRRL : c3lTLRRRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLRRRR : c3lTLRRRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLLLL : c3lTRLLLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLLLR : c3lTRLLLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLLRL : c3lTRLLRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLLRR : c3lTRLLRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLRLL : c3lTRLRLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLRLR : c3lTRLRLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLRRL : c3lTRLRRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRLRRR : c3lTRLRRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRLLL : c3lTRRLLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRLLR : c3lTRRLLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRLRL : c3lTRRLRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRLRR : c3lTRRLRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRRLL : c3lTRRRLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRRLR : c3lTRRRLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRRRL : c3lTRRRRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTRRRRR : c3lTRRRRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by decide +kernel
  have hc3lTLLLL : c3lTLLLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLLLL
    exact E19B.Tree.all_node_of hc3lTLLLLL (by decide +kernel) hc3lTLLLLR
  have hc3lTLLLR : c3lTLLLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLLLR
    exact E19B.Tree.all_node_of hc3lTLLLRL (by decide +kernel) hc3lTLLLRR
  have hc3lTLLRL : c3lTLLRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLLRL
    exact E19B.Tree.all_node_of hc3lTLLRLL (by decide +kernel) hc3lTLLRLR
  have hc3lTLLRR : c3lTLLRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLLRR
    exact E19B.Tree.all_node_of hc3lTLLRRL (by decide +kernel) hc3lTLLRRR
  have hc3lTLRLL : c3lTLRLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLRLL
    exact E19B.Tree.all_node_of hc3lTLRLLL (by decide +kernel) hc3lTLRLLR
  have hc3lTLRLR : c3lTLRLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLRLR
    exact E19B.Tree.all_node_of hc3lTLRLRL (by decide +kernel) hc3lTLRLRR
  have hc3lTLRRL : c3lTLRRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLRRL
    exact E19B.Tree.all_node_of hc3lTLRRLL (by decide +kernel) hc3lTLRRLR
  have hc3lTLRRR : c3lTLRRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLRRR
    exact E19B.Tree.all_node_of hc3lTLRRRL (by decide +kernel) hc3lTLRRRR
  have hc3lTRLLL : c3lTRLLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRLLL
    exact E19B.Tree.all_node_of hc3lTRLLLL (by decide +kernel) hc3lTRLLLR
  have hc3lTRLLR : c3lTRLLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRLLR
    exact E19B.Tree.all_node_of hc3lTRLLRL (by decide +kernel) hc3lTRLLRR
  have hc3lTRLRL : c3lTRLRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRLRL
    exact E19B.Tree.all_node_of hc3lTRLRLL (by decide +kernel) hc3lTRLRLR
  have hc3lTRLRR : c3lTRLRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRLRR
    exact E19B.Tree.all_node_of hc3lTRLRRL (by decide +kernel) hc3lTRLRRR
  have hc3lTRRLL : c3lTRRLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRRLL
    exact E19B.Tree.all_node_of hc3lTRRLLL (by decide +kernel) hc3lTRRLLR
  have hc3lTRRLR : c3lTRRLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRRLR
    exact E19B.Tree.all_node_of hc3lTRRLRL (by decide +kernel) hc3lTRRLRR
  have hc3lTRRRL : c3lTRRRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRRRL
    exact E19B.Tree.all_node_of hc3lTRRRLL (by decide +kernel) hc3lTRRRLR
  have hc3lTRRRR : c3lTRRRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRRRR
    exact E19B.Tree.all_node_of hc3lTRRRRL (by decide +kernel) hc3lTRRRRR
  have hc3lTLLL : c3lTLLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLLL
    exact E19B.Tree.all_node_of hc3lTLLLL (by decide +kernel) hc3lTLLLR
  have hc3lTLLR : c3lTLLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLLR
    exact E19B.Tree.all_node_of hc3lTLLRL (by decide +kernel) hc3lTLLRR
  have hc3lTLRL : c3lTLRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLRL
    exact E19B.Tree.all_node_of hc3lTLRLL (by decide +kernel) hc3lTLRLR
  have hc3lTLRR : c3lTLRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLRR
    exact E19B.Tree.all_node_of hc3lTLRRL (by decide +kernel) hc3lTLRRR
  have hc3lTRLL : c3lTRLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRLL
    exact E19B.Tree.all_node_of hc3lTRLLL (by decide +kernel) hc3lTRLLR
  have hc3lTRLR : c3lTRLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRLR
    exact E19B.Tree.all_node_of hc3lTRLRL (by decide +kernel) hc3lTRLRR
  have hc3lTRRL : c3lTRRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRRL
    exact E19B.Tree.all_node_of hc3lTRRLL (by decide +kernel) hc3lTRRLR
  have hc3lTRRR : c3lTRRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRRR
    exact E19B.Tree.all_node_of hc3lTRRRL (by decide +kernel) hc3lTRRRR
  have hc3lTLL : c3lTLL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLL
    exact E19B.Tree.all_node_of hc3lTLLL (by decide +kernel) hc3lTLLR
  have hc3lTLR : c3lTLR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTLR
    exact E19B.Tree.all_node_of hc3lTLRL (by decide +kernel) hc3lTLRR
  have hc3lTRL : c3lTRL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRL
    exact E19B.Tree.all_node_of hc3lTRLL (by decide +kernel) hc3lTRLR
  have hc3lTRR : c3lTRR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTRR
    exact E19B.Tree.all_node_of hc3lTRRL (by decide +kernel) hc3lTRRR
  have hc3lTL : c3lTL.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTL
    exact E19B.Tree.all_node_of hc3lTLL (by decide +kernel) hc3lTLR
  have hc3lTR : c3lTR.all (E19C.rowD 12 6 4 2 0 2 2 c3lT) = true := by
    unfold c3lTR
    exact E19B.Tree.all_node_of hc3lTRL (by decide +kernel) hc3lTRR
  unfold c3lT
  exact E19B.Tree.all_node_of hc3lTL (by decide +kernel) hc3lTR

private def c3lcodes : List ℕ := [4, 20, 21, 20, 21, 20, 20, 20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3lpre : c3lpre.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by
  have hp0 : c3lP0.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  have hp1 : c3lP1.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  have hp2 : c3lP2.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  have hp3 : c3lP3.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  have hp4 : c3lP4.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  have hp5 : c3lP5.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  have hp6 : c3lP6.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  have hp7 : c3lP7.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true := by decide +kernel
  exact (congrArg (fun l => l.all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT))
    (show c3lpre = c3lP0 ++ c3lP1 ++ c3lP2 ++ c3lP3 ++ c3lP4 ++ c3lP5 ++ c3lP6 ++ c3lP7 from rfl)).trans
    (show (c3lP0 ++ c3lP1 ++ c3lP2 ++ c3lP3 ++ c3lP4 ++ c3lP5 ++ c3lP6 ++ c3lP7).all (E19C.phQ 12 6 4 8 c3lcodes c3lpre c3lT) = true by
      simp only [List.all_append, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, Bool.and_self])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3lstart : E19C.startPh 12 6 c3lpre c3lstart = true := by decide +kernel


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

private theorem card_sub_one_le_erase {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    S.card ≤ (S.erase x).card + 1 := by
  have hsub : S ⊆ insert x (S.erase x) := fun y hy => by
    by_cases hyx : y = x
    · subst hyx; exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le x (S.erase x))

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs _hB hf ht hu
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 0 2 2 (L.filter fun A => 3 ≤ A.card) :=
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
  obtain ⟨x1, m1, x2, m2, n12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card)
  obtain ⟨bx1, _⟩ := Finset.mem_filter.mp m1
  obtain ⟨bx2, _⟩ := Finset.mem_filter.mp m2
  let S1 := b.filter fun x => 1 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card
  have h1 := card_sub_one_le_erase S1 x1
  have h2 := card_sub_one_le_erase (S1.erase x1) x2
  have hc3_x3 : 0 < ((S1.erase x1).erase x2).card := by
    change 5 ≤ S1.card at hu
    omega
  obtain ⟨x3, hx3⟩ := Finset.card_pos.mp hc3_x3
  have hx3_2 := Finset.mem_erase.mp hx3
  have n23 : x2 ≠ x3 := hx3_2.1.symm
  have hx3_1 := Finset.mem_erase.mp hx3_2.2
  have n13 : x1 ≠ x3 := hx3_1.1.symm
  obtain ⟨bx3, s3⟩ := Finset.mem_filter.mp hx3_1.2
  have h3 := card_sub_one_le_erase ((S1.erase x1).erase x2) x3
  have hc3_x4 : 0 < (((S1.erase x1).erase x2).erase x3).card := by
    change 5 ≤ S1.card at hu
    omega
  obtain ⟨x4, hx4⟩ := Finset.card_pos.mp hc3_x4
  have hx4_3 := Finset.mem_erase.mp hx4
  have n34 : x3 ≠ x4 := hx4_3.1.symm
  have hx4_2 := Finset.mem_erase.mp hx4_3.2
  have n24 : x2 ≠ x4 := hx4_2.1.symm
  have hx4_1 := Finset.mem_erase.mp hx4_2.2
  have n14 : x1 ≠ x4 := hx4_1.1.symm
  obtain ⟨bx4, s4⟩ := Finset.mem_filter.mp hx4_1.2
  have h4 := card_sub_one_le_erase (((S1.erase x1).erase x2).erase x3) x4
  have hc3_x5 : 0 < ((((S1.erase x1).erase x2).erase x3).erase x4).card := by
    change 5 ≤ S1.card at hu
    omega
  obtain ⟨x5, hx5⟩ := Finset.card_pos.mp hc3_x5
  have hx5_4 := Finset.mem_erase.mp hx5
  have n45 : x4 ≠ x5 := hx5_4.1.symm
  have hx5_3 := Finset.mem_erase.mp hx5_4.2
  have n35 : x3 ≠ x5 := hx5_3.1.symm
  have hx5_2 := Finset.mem_erase.mp hx5_3.2
  have n25 : x2 ≠ x5 := hx5_2.1.symm
  have hx5_1 := Finset.mem_erase.mp hx5_2.2
  have n15 : x1 ≠ x5 := hx5_1.1.symm
  obtain ⟨bx5, s5⟩ := Finset.mem_filter.mp hx5_1.2
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨l3, hl3, l4, hl4, ne_l3_l4⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨hLl4, xl4, cl4⟩ := Finset.mem_filter.mp hl4
  obtain ⟨l5, hl5⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => x3 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl5, xl5, cl5⟩ := Finset.mem_filter.mp hl5
  obtain ⟨l6, hl6⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => x4 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl6, xl6, cl6⟩ := Finset.mem_filter.mp hl6
  obtain ⟨l7, hl7⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => x5 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl7, xl7, cl7⟩ := Finset.mem_filter.mp hl7
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb bl1.symm xl1 bx1
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb bl2.symm xl2 bx1
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb bl3.symm xl3 bx2
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have il4 := inter_single hlin hLl4 hb bl4.symm xl4 bx2
  have ql4 : q ≠ l4 := fun h => by subst h; omega
  have bl5 : b ≠ l5 := fun h => by subst h; omega
  have il5 := inter_single hlin hLl5 hb bl5.symm xl5 bx3
  have ql5 : q ≠ l5 := fun h => by subst h; omega
  have bl6 : b ≠ l6 := fun h => by subst h; omega
  have il6 := inter_single hlin hLl6 hb bl6.symm xl6 bx4
  have ql6 : q ≠ l6 := fun h => by subst h; omega
  have bl7 : b ≠ l7 := fun h => by subst h; omega
  have il7 := inter_single hlin hLl7 hb bl7.symm xl7 bx5
  have ql7 : q ≠ l7 := fun h => by subst h; omega
  have e13 := ne_of_point il1 il3 n12
  have e14 := ne_of_point il1 il4 n12
  have e15 := ne_of_point il1 il5 n13
  have e16 := ne_of_point il1 il6 n14
  have e17 := ne_of_point il1 il7 n15
  have e23 := ne_of_point il2 il3 n12
  have e24 := ne_of_point il2 il4 n12
  have e25 := ne_of_point il2 il5 n13
  have e26 := ne_of_point il2 il6 n14
  have e27 := ne_of_point il2 il7 n15
  have e35 := ne_of_point il3 il5 n23
  have e36 := ne_of_point il3 il6 n24
  have e37 := ne_of_point il3 il7 n25
  have e45 := ne_of_point il4 il5 n23
  have e46 := ne_of_point il4 il6 n24
  have e47 := ne_of_point il4 il7 n25
  have e56 := ne_of_point il5 il6 n34
  have e57 := ne_of_point il5 il7 n35
  have e67 := ne_of_point il6 il7 n45
  have wsnd : [b, q, l1, l2, l3, l4, l5, l6, l7].Nodup := by
    simp [List.nodup_cons, qb.symm, bl1, bl2, bl3, bl4, bl5, bl6, bl7,
      ql1, ql2, ql3, ql4, ql5, ql6, ql7,
      ne_l1_l2, ne_l3_l4,
      e13, e14, e15, e16, e17,
      e23, e24, e25, e26, e27,
      e35, e36, e37,
      e45, e46, e47,
      e56, e57, e67]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_c3lpre chk_c3lstart chk_c3lT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3, l4, l5, l6, l7] rfl (by norm_num) ?_ wsnd ?_ ?_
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
      refine E19C.wantS_star (Ws := [b, q])
        (List.Nodup.sublist (List.take_sublist 2 [b, q, l1, l2, l3, l4, l5, l6, l7]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl1 cl1 ?_
      simp [hcard, cq]
    | 2, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, q, l1])
        (List.Nodup.sublist (List.take_sublist 3 [b, q, l1, l2, l3, l4, l5, l6, l7]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl2 cl2 ?_
      simp [hcard, cq, cl1, xl1]
    | 3, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, q, l1, l2])
        (List.Nodup.sublist (List.take_sublist 4 [b, q, l1, l2, l3, l4, l5, l6, l7]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl3 cl3 ?_
      simp [hcard, cq, cl1, not_on il1 n12.symm bx2, cl2, not_on il2 n12.symm bx2]
    | 4, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3])
        (List.Nodup.sublist (List.take_sublist 5 [b, q, l1, l2, l3, l4, l5, l6, l7]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl4 cl4 ?_
      simp [hcard, cq, cl1, not_on il1 n12.symm bx2, cl2, not_on il2 n12.symm bx2, cl3, xl3]
    | 5, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2, l3, l4].toFinset l5
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4])
        (List.Nodup.sublist (List.take_sublist 6 [b, q, l1, l2, l3, l4, l5, l6, l7]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl5 cl5 ?_
      simp [hcard, cq, cl1, not_on il1 n13.symm bx3, cl2, not_on il2 n13.symm bx3,
        cl3, not_on il3 n23.symm bx3, cl4, not_on il4 n23.symm bx3]
    | 6, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2, l3, l4, l5].toFinset l6
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4, l5])
        (List.Nodup.sublist (List.take_sublist 7 [b, q, l1, l2, l3, l4, l5, l6, l7]) wsnd)
        (List.mem_cons_self ..) hcard bx4 xl6 cl6 ?_
      simp [hcard, cq, cl1, not_on il1 n14.symm bx4, cl2, not_on il2 n14.symm bx4,
        cl3, not_on il3 n24.symm bx4, cl4, not_on il4 n24.symm bx4, cl5, not_on il5 n34.symm bx4]
    | 7, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2, l3, l4, l5, l6].toFinset l7
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4, l5, l6])
        (List.Nodup.sublist (List.take_sublist 8 [b, q, l1, l2, l3, l4, l5, l6, l7]) wsnd)
        (List.mem_cons_self ..) hcard bx5 xl7 cl7 ?_
      simp [hcard, cq, cl1, not_on il1 n15.symm bx5, cl2, not_on il2 n15.symm bx5,
        cl3, not_on il3 n25.symm bx5, cl4, not_on il4 n25.symm bx5,
        cl5, not_on il5 n35.symm bx5, cl6, not_on il6 n45.symm bx5]
